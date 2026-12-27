import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130307900334251) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 3408201) (lf 15235113123) (lf 15235113123)) (node (lf 68723570810925) (lf 16107864148) (lf 68723570810925) (lf 68723570810925)) (lf 121510330785989)) (node (node (lf 1302663) (lf 141303419363505) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 3383707) (lf 1400875) (lf 1400875)) (lf 106115691421857) (lf 119311307448473)) (node (node (lf 118208171548823) (lf 70927023841377) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215908654132681342992) (lf 14630469639) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13490512067) (lf 123709890928797)) (node (node (lf 12684861595) (lf 3162391) (lf 12684861595) (lf 12684861595)) (node (lf 66524279119897) (lf 102265856147496) (lf 66524279119897) (lf 66524279119897)) (lf 13758980293) (lf 141302345490641))) (node (node (node (lf 73733) (lf 13429788191944442740780) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3408215) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971885) (lf 136354072559706) (lf 139100905971885) (lf 139100905971885)) (lf 119311441748119)) (node (node (lf 1204243) (lf 1040471) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 11274616837) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 1558297154291458074)) (node (node (lf 119307280507029) (lf 141304358969537) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 10200743953) (lf 12148170915) (lf 12148170915)) (lf 57729796874249) (lf 53332690001999)) (node (node (lf 6375858207) (lf 3277089) (lf 6375858207) (lf 6375858207)) (node (lf 106115288703145) (lf 116560312827956) (lf 106115288703145) (lf 106115288703145)) (lf 14027448523) (lf 15772459235))) (node (node (node (lf 40134926082057) (lf 139104127590573) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745435815) (lf 3391845) (lf 11745435815) (lf 11745435815)) (node (lf 11732696719620923834398) (lf 138554169589866) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 66526426882133)) (node (node (lf 46730922074131) (lf 1711438235534458940) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 15033171973) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 990912328639266970)) (node (node (lf 50029859676187) (lf 9482770504547611443392) (lf 50029859676187) (lf 50029859676187)) (node (lf 103915996995733) (lf 14630469649) (lf 103915996995733) (lf 103915996995733)) (lf 972888033719779464) (lf 140202833862815)) (node (node (lf 53330676293663) (lf 3309867) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414164371881812010) (lf 125356808634426) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 114912858317001) (lf 13134568226422339960868))) (node (node (node (lf 1417349) (lf 16175194319) (lf 1417349) (lf 1417349)) (node (lf 89464347826474012186542088) (lf 3408249) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 17114325167) (lf 66526963769369)) (node (node (lf 117108525703317) (lf 8658083935) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 10200743943) (lf 7449600047) (lf 7449600047)) (lf 117111747322053) (lf 68725987057693)) (node (node (lf 120409073868947) (lf 3211529) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416508055) (lf 92369177608216) (lf 12416508055) (lf 12416508055)) (lf 129207314768067) (lf 53332690018337)) (node (node (lf 7084274890716363292816) (lf 3522875) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 855786745484361882) (lf 139650862661696) (lf 855786745484361882) (lf 855786745484361882)) (lf 14295916691) (lf 15973531814)))) (node (node (node (node (lf 9518817198302440767492) (lf 1071986469458493610) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3539273) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557187741) (lf 119861129461846) (lf 106115557187741) (lf 106115557187741)) (lf 119311307415701)) (node (node (lf 1695903) (lf 1153054011731837136) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 3539327) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691323553) (lf 136904298930329)) (node (node (lf 14429642899) (lf 70927023611969) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 15301640199) (lf 132503030849705) (lf 132503030849705)) (lf 118211393151171) (lf 139103053717661)) (node (node (lf 14832378013) (lf 3375385) (lf 14832378013) (lf 14832378013)) (node (lf 66524279021593) (lf 117659019165736) (lf 66524279021593) (lf 66524279021593)) (lf 14832771277) (lf 123709890896033))) (node (node (node (lf 1122437) (lf 132507057873069) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 3391835) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697948) (lf 128657893703776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122609976631495)) (node (node (lf 10134659219) (lf 8658034745) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 12482723845) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033746499) (lf 122610379350227)) (node (node (lf 119309428007063) (lf 141304224751857) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466515) (lf 12080021521) (lf 1466515) (lf 1466515)) (lf 99135754527527676485861384) (lf 69825498701855)) (node (node (lf 12819112095) (lf 3227941) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280873) (lf 125356405981236) (lf 136901614280873) (lf 136901614280873)) (lf 13893198023) (lf 1859779))) (node (node (node (lf 7379382255801213173892) (lf 9298240007368015970476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368227) (lf 3539301) (lf 1368227) (lf 1368227)) (node (lf 106115691405471) (lf 17047617662) (lf 106115691405471) (lf 106115691405471)) (lf 53332287348761)) (node (node (lf 46732801155093) (lf 14020102025498287898684) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 15704342533) (lf 15906250925) (lf 15906250925)) (lf 55530505150531) (lf 53332555817037)) (node (node (lf 50031738707987) (lf 3195139) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973625493) (lf 15301640209) (lf 101716973625493) (lf 101716973625493)) (lf 58829979623499) (lf 140202699612367)) (node (node (lf 87045020344130017658339344) (lf 3309873) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1414164371814563866) (lf 138550948364346) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123709085556937) (lf 129757741859012))) (node (node (node (lf 1679533) (lf 17114718443) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 3506553) (lf 92919941079177) (lf 92919941079177)) (lf 35738356162593) (lf 136903762043093)) (node (node (lf 7822122132367603810436) (lf 14093889002892771967038) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 12080021511) (lf 16040468655) (lf 16040468655)) (lf 7822338331541218279556) (lf 105181121517887267174711324)) (node (node (lf 1286173) (lf 3260685) (lf 1286173) (lf 1286173)) (node (lf 12819161239) (lf 109961363914776) (lf 12819161239) (lf 12819161239)) (lf 1053962173263995074) (lf 106389051217826615441096736)) (node (node (lf 8265006124671490523280) (lf 3375425) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738222026781) (lf 123158724870216) (lf 35738222026781) (lf 35738222026781)) (lf 14698569923) (lf 57731139051561)))) (node (node (node (node (lf 1204359) (lf 68726792478821) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3342673) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021045) (lf 16107880534) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573217428)) (node (node (lf 139273) (lf 1153054011731607728) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 1089543) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728441) (lf 9150593986187843240088)) (node (node (lf 31338296188951) (lf 70926620958785) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607917) (lf 1966087) (lf 132504104607917) (lf 132504104607917)) (lf 7896134315035445444742) (lf 9298167940976811278492)) (node (node (lf 8117414157133615939732) (lf 3490073) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416622745) (lf 128654135607336) (lf 12416622745) (lf 12416622745)) (lf 15906611405) (lf 141302345441441))) (node (node (node (lf 73735) (lf 139104127639757) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 3277149) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (lf 999917878962176198)) (node (node (lf 10403111059) (lf 17181909208) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 13422362629) (lf 3288703013) (lf 3288703013)) (lf 14161584323) (lf 121510733439131)) (node (node (lf 119307817394313) (lf 141304224686273) (lf 119307817394313) (lf 119307817394313)) (node (lf 11363464596172608667668) (lf 12885426193) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119311039013063) (lf 123710025195735)) (node (node (lf 14966579355) (lf 3309863) (lf 14966579355) (lf 14966579355)) (node (lf 136902151184537) (lf 138550545711156) (lf 136902151184537) (lf 136902151184537)) (lf 16040714439) (lf 1876069))) (node (node (node (lf 630801) (lf 69826438324303) (lf 630801) (lf 630801)) (node (lf 57728185999399) (lf 3457387) (lf 57728185999399) (lf 57728185999399)) (lf 17114341567) (lf 53332287332425)) (node (node (lf 83418980840616371454885892) (lf 139104127525053) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8707709976289488486564) (lf 16643981317) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 68725718605909)) (node (node (lf 102815008792731) (lf 3285391) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163571348) (lf 1966097) (lf 846777897163571348) (lf 846777897163571348)) (lf 120410416455883) (lf 9371954918371161194702)) (node (node (lf 123705863954589) (lf 3473717) (lf 123705863954589) (lf 123705863954589)) (node (lf 103916399583387) (lf 117660629778496) (lf 103916399583387) (lf 103916399583387)) (lf 8265082710607389065360) (lf 129757741613220))) (node (node (node (lf 647185) (lf 140203773485231) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 3375485) (lf 101716705222821) (lf 101716705222821)) (lf 70922862469153) (lf 123709622509721)) (node (node (lf 1237015) (lf 140203773386943) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 12885426183) (lf 12819226791) (lf 12819226791)) (lf 8412670172896167501956) (lf 123709890977949)) (node (node (lf 2214830101) (lf 3211535) (lf 2214830101) (lf 2214830101)) (node (lf 104465954029718) (lf 123155503644696) (lf 104465954029718) (lf 104465954029718)) (lf 5436448837) (lf 106390194929469984315408416)) (node (node (lf 11208532131) (lf 3506497) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 136352864600136) (lf 68723570860085) (lf 68723570860085)) (lf 51132995510293) (lf 61030211084331)))) (node (node (node (node (lf 1597587) (lf 68726792478765) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3473749) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557138589) (lf 123159932829786) (lf 106115557138589) (lf 106115557138589)) (lf 1761367)) (node (node (lf 1187977) (lf 1728691) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 1089553) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 1794139)) (node (node (lf 84628054252196339615170568) (lf 141304359002337) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855301943827497320592) (lf 16912449543) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 57730333745223) (lf 53332690034775)) (node (node (lf 4228128799) (lf 3244315) (lf 4228128799) (lf 4228128799)) (node (lf 16711688377) (lf 139649252048936) (lf 16711688377) (lf 16711688377)) (lf 5436465223) (lf 9445746397716005126304))) (node (node (node (lf 1122439) (lf 132507057823917) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 3440993) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956079) (lf 138553766936676) (lf 69823350956079) (lf 69823350956079)) (lf 999917328870719638)) (node (node (lf 14161240211) (lf 140754200232120) (lf 14161240211) (lf 14161240211)) (node (lf 7315365933) (lf 14362001413) (lf 7315365933) (lf 7315365933)) (lf 15235342531) (lf 120410684874907)) (node (node (lf 7969822186296669536392) (lf 141303956119745) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674136010772) (lf 14227767313) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 114912455598217) (lf 123710025162959)) (node (node (lf 8191210140627843104918) (lf 3506473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638710399019) (lf 116560715481146) (lf 34638710399019) (lf 34638710399019)) (lf 53331750412361) (lf 1603340847951945796))) (node (node (node (lf 1286289) (lf 140203907735787) (lf 1286289) (lf 1286289)) (node (lf 57727649128457) (lf 3285391) (lf 57727649128457) (lf 57727649128457)) (lf 12819325087) (lf 48933972287513)) (node (node (lf 99516339626131) (lf 139104060407996) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 17046683653) (lf 4228259887) (lf 4228259887)) (lf 125907571876035) (lf 53332555767885)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308723) (lf 16912449553) (lf 12819308723) (lf 12819308723)) (lf 129207314784459) (lf 9371954918370892693662)) (node (node (lf 106113677893785) (lf 3359035) (lf 106113677893785) (lf 106113677893785)) (node (lf 855787295844221098) (lf 128655746220096) (lf 855787295844221098) (lf 855787295844221098)) (lf 8855446076609772716176) (lf 16040648871))) (node (node (node (lf 9961593105864873607174) (lf 141303419363565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 792726454291169416) (lf 3473789) (lf 792726454291169416) (lf 792726454291169416)) (lf 96718788228421268288176160) (lf 123709622493385)) (node (node (lf 10256777031044682629126) (lf 1153061708313116862) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1450033) (lf 14227767303) (lf 1450033) (lf 1450033)) (lf 47834058006599) (lf 139103053766861)) (node (node (lf 6241361941) (lf 3326223) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542169) (lf 136349643374616) (lf 35737953542169) (lf 35737953542169)) (lf 7315497029) (lf 123710025212065)) (node (node (lf 11476983971) (lf 3424579) (lf 11476983971) (lf 11476983971)) (node (lf 35738221977629) (lf 119860995244116) (lf 35738221977629) (lf 35738221977629)) (lf 1531274456545656852) (lf 1630362445917274154))))) (node (node (node (node (node (lf 286725) (lf 130307900137643) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 3424585) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570810909) (lf 136353669906516) (lf 68723570810909) (lf 68723570810909)) (lf 121510330785941)) (node (node (lf 1433735) (lf 141303419347153) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 3408255) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744829) (lf 136903762026649)) (node (node (lf 14429659287) (lf 70927023841345) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783085) (lf 14630838362) (lf 106114751783085) (lf 106114751783085)) (lf 118211393167559) (lf 139103322218701)) (node (node (lf 14832345243) (lf 3211543) (lf 14832345243) (lf 14832345243)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (lf 14832738507) (lf 123710025113761))) (node (node (node (lf 172037) (lf 132507057873125) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3424599) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971869) (lf 138553095848026) (lf 139100905971869) (lf 139100905971869)) (lf 122610110881991)) (node (node (lf 1543675923) (lf 2039929) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 11275378728) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 12765570287955624935450)) (node (node (lf 119307817394327) (lf 141304358904033) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 10201735192) (lf 12148170899) (lf 12148170899)) (lf 99135164195684672269221896) (lf 69825498701911)) (node (node (lf 86441664369572614550798358) (lf 3293473) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288703129) (lf 117659824472116) (lf 106115288703129) (lf 106115288703129)) (lf 14027448519) (lf 15369789635))) (node (node (node (lf 79791760605864921497911300) (lf 9298240007368016167116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384615) (lf 3424613) (lf 1384615) (lf 1384615)) (node (lf 11732696719070832476190) (lf 139653681234026) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 48934106603545)) (node (node (lf 46732801122323) (lf 1711438235534327868) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 15033475168) (lf 15906218155) (lf 15906218155)) (lf 46734143692867) (lf 999919527894007962)) (node (node (lf 32437539397651) (lf 9482761497348356702400) (lf 32437539397651) (lf 32437539397651)) (node (lf 99517816152213) (lf 14630920282) (lf 99517816152213) (lf 99517816152213)) (lf 972891882211819656) (lf 122610245099727)) (node (node (lf 35736342732825) (lf 3457325) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414164371881811994) (lf 128655343566906) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 123709085573321) (lf 130307497681093))) (node (node (node (lf 1679493) (lf 16175194287) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582280) (lf 3424633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 17114325151) (lf 66526426767385)) (node (node (lf 117110136316053) (lf 8523735135) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 10201653272) (lf 11879702699) (lf 11879702699)) (lf 125907840344261) (lf 68725718556749)) (node (node (lf 837756402579759250) (lf 3178765) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819259559) (lf 98966247473176) (lf 12819259559) (lf 12819259559)) (lf 981897982156300482) (lf 70925010313297)) (node (node (lf 8264866511433774596240) (lf 3277119) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1548349) (lf 116561655005256) (lf 1548349) (lf 1548349)) (lf 14698602707) (lf 130857051930790)))) (node (node (node (node (lf 1204357) (lf 1062978719843958954) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3162443) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472891) (lf 123159664394326) (lf 139101174472891) (lf 139101174472891)) (lf 121510330671253)) (node (node (lf 1695919) (lf 1153054011731837104) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 3309953) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744817) (lf 136903761928345)) (node (node (lf 14429708439) (lf 70926889590881) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607919) (lf 15301927012) (lf 132504104607919) (lf 132504104607919)) (lf 13893165251) (lf 9298167940976811344076)) (node (node (lf 12684861589) (lf 3408153) (lf 12684861589) (lf 12684861589)) (node (lf 11511308769138242289688) (lf 119858042454056) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 15906513101) (lf 141302345474209))) (node (node (node (lf 1220741) (lf 139104127639781) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 3440987) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401632412) (lf 16107962464) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122609976631447)) (node (node (lf 10403094675) (lf 8121032793) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 12483338298) (lf 1417261) (lf 1417261)) (lf 1450199766641705027) (lf 122610379350219)) (node (node (lf 88520954912905) (lf 141304224751841) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824099) (lf 12080783412) (lf 12550824099) (lf 12550824099)) (lf 114912455614661) (lf 52232909938767)) (node (node (lf 14966595743) (lf 3211559) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280857) (lf 128654940913716) (lf 136901614280857) (lf 136901614280857)) (lf 14966972619) (lf 1859747))) (node (node (node (lf 7379454313395251101828) (lf 9298226494919463764140) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1433767) (lf 3359083) (lf 1433767) (lf 1433767)) (node (lf 140200686117051) (lf 138555109113976) (lf 140200686117051) (lf 140200686117051)) (lf 66526426882121)) (node (node (lf 46732801187861) (lf 141304224653533) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 15704563818) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 68725987057755)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 15302008932) (lf 103915996881045) (lf 103915996881045)) (lf 58829979639883) (lf 140202699612319)) (node (node (lf 87046201075363972919820304) (lf 3375413) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105016045559979) (lf 139650460008506) (lf 105016045559979) (lf 105016045559979)) (lf 132505178579145) (lf 129757741858980))) (node (node (node (lf 918828892453732484) (lf 16040943823) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 3539321) (lf 101716705222823) (lf 101716705222823)) (lf 70922862583857) (lf 119311441764505)) (node (node (lf 7822230218758660702340) (lf 141304358887647) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 12080701492) (lf 11745452199) (lf 11745452199)) (lf 8412634141899923931268) (lf 123709890978005)) (node (node (lf 1946378261) (lf 3293453) (lf 1946378261) (lf 1946378261)) (node (lf 104465954128038) (lf 116558433779736) (lf 104465954128038) (lf 104465954128038)) (lf 1053962173398212802) (lf 106390194929471084095537184)) (node (node (lf 1335331) (lf 3408193) (lf 1335331) (lf 1335331)) (node (lf 68723839311931) (lf 125357748158536) (lf 68723839311931) (lf 68723839311931)) (lf 14698569875) (lf 66527500509225)))) (node (node (node (node (lf 1335431) (lf 59930565189709) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3375445) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021037) (lf 136353804124246) (lf 139100906021037) (lf 139100906021037)) (lf 972894631594852500)) (node (node (lf 270353) (lf 1153054011597390000) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 1106053) (lf 102815948431523) (lf 102815948431523)) (lf 106115557105825) (lf 9150562459341049888920)) (node (node (lf 48930482233367) (lf 14167680482238421270592) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607913) (lf 1966215) (lf 132504104607913) (lf 132504104607913)) (lf 1646665) (lf 9298154428528259072156)) (node (node (lf 1302559) (lf 3522841) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 16107503656) (lf 16711622837) (lf 16711622837)) (lf 8707854109071898132676) (lf 9445746397716005191888))) (node (node (node (lf 188423) (lf 139104127639725) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3318163) (lf 1368103) (lf 1368103)) (node (lf 35738356244527) (lf 128658162139236) (lf 35738356244527) (lf 35738356244527)) (lf 999917878962176150)) (node (node (lf 12013723795) (lf 17181909176) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 13422862408) (lf 7315267629) (lf 7315267629)) (lf 15235326147) (lf 121510733373595)) (node (node (lf 6789122479188201341064) (lf 141304224555201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387141674337476644) (lf 12886089792) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 114912455614601) (lf 123710025195727)) (node (node (lf 12819095703) (lf 3408169) (lf 12819095703) (lf 12819095703)) (node (lf 136901614182553) (lf 139650057355316) (lf 136901614182553) (lf 136901614182553)) (lf 16040845519) (lf 59930430971973))) (node (node (node (lf 237573) (lf 69826438324271) (lf 237573) (lf 237573)) (node (lf 57727112241161) (lf 3309933) (lf 57727112241161) (lf 57727112241161)) (lf 140200686117039) (lf 66526963769429)) (node (node (lf 86321931657363) (lf 140754468831452) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 16644087928) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 51133398294557)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (node (lf 828761849185206420) (lf 1966225) (lf 828761849185206420) (lf 828761849185206420)) (lf 129206509478091) (lf 8265145767599913156766)) (node (node (lf 106113677910169) (lf 3506485) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911276699) (lf 119859653066816) (lf 105015911276699) (lf 105015911276699)) (lf 8855378520966094717072) (lf 16040878279))) (node (node (node (lf 385055) (lf 17114718415) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 3391869) (lf 101716168319113) (lf 101716168319113)) (lf 96716463925156082222497824) (lf 136903762043081)) (node (node (lf 47830433718291) (lf 140754603065566) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 12886007872) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 121510733455565)) (node (node (lf 4093911069) (lf 3244303) (lf 4093911069) (lf 4093911069)) (node (lf 104465551376534) (lf 125354526933016) (lf 104465551376534) (lf 104465551376534)) (lf 6241787981) (lf 123710025212121)) (node (node (lf 11476967587) (lf 3522881) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 138551887888456) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456747122756) (lf 59930564976683)))) (node (node (node (node (lf 1597603) (lf 68726792429645) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3490133) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472885) (lf 125358956118106) (lf 139101174472885) (lf 139101174472885)) (lf 6376054807)) (node (node (lf 1319057) (lf 15168323762) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 1187973) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 52233044189211)) (node (node (lf 84628054252200188107210760) (lf 141304359002305) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827497287824) (lf 16912539772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 48933703852101) (lf 53332690034767)) (node (node (lf 2080595991) (lf 3277083) (lf 2080595991) (lf 2080595991)) (node (lf 12416524441) (lf 102266661453876) (lf 12416524441) (lf 12416524441)) (lf 6376005711) (lf 9445746397715736690848))) (node (node (node (lf 1237127) (lf 139104396091597) (lf 1237127) (lf 1237127)) (node (lf 11342766243) (lf 3490145) (lf 11342766243) (lf 11342766243)) (node (lf 69823350956063) (lf 139653278580836) (lf 69823350956063) (lf 69823350956063)) (lf 1777753)) (node (node (lf 7748434236364146507923) (lf 2072701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 90673421238059478307651620) (lf 14362386518) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14161633475) (lf 999920078253867210)) (node (node (lf 7969822190145161576584) (lf 141303419248833) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608667668) (lf 14228267092) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 972891882211819716) (lf 140202833862871)) (node (node (lf 1318945) (lf 3522857) (lf 1318945) (lf 1318945)) (node (lf 34638710399003) (lf 117660227125306) (lf 34638710399003) (lf 34638710399003)) (lf 53331750395977) (lf 1603340847951945764))) (node (node (node (lf 1417361) (lf 132507192090831) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 3482023) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17114325179) (lf 66526426865689)) (node (node (lf 117108525670547) (lf 1153060608667254972) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 17046741118) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 68725987057749)) (node (node (lf 102815008776339) (lf 3514795) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416606375) (lf 16912621692) (lf 12416606375) (lf 12416606375)) (lf 120410416439491) (lf 9371950412022486253726)) (node (node (lf 123705863938201) (lf 3391803) (lf 123705863938201) (lf 123705863938201)) (node (lf 855787295844221082) (lf 16107700288) (lf 855787295844221082) (lf 855787295844221082)) (lf 14430150867) (lf 15973761222))) (node (node (node (lf 1302673) (lf 132507192107217) (lf 1302673) (lf 1302673)) (node (lf 828755251310133384) (lf 3506557) (lf 828755251310133384) (lf 828755251310133384)) (lf 96718788228421268019740704) (lf 136904298930389)) (node (node (lf 10268893331) (lf 140203706269886) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622121) (lf 14228185172) (lf 35737416622121) (lf 35737416622121)) (lf 12027664488512300269574) (lf 139103053766813)) (node (node (lf 6241624093) (lf 3178773) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023605) (lf 138548666662936) (lf 66524816023605) (lf 66524816023605)) (lf 7315628109) (lf 123710025179345)) (node (node (lf 12013854883) (lf 3457347) (lf 12013854883) (lf 12013854883)) (node (lf 68723839311925) (lf 123159530176596) (lf 68723839311925) (lf 68723839311925)) (lf 12544200349672429617172) (lf 1630363545428901930))))) (node (node (node (node (node (lf 548869) (lf 1071986469458690250) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 3457353) (lf 1351717) (lf 1351717)) (node (lf 106115557187765) (lf 138552693194836) (lf 106115557187765) (lf 106115557187765)) (lf 121510599237829)) (node (node (lf 1695879) (lf 141303419347121) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 3441023) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 136904298930377)) (node (node (lf 10671546515) (lf 70927023808609) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849709) (lf 15033171975) (lf 132503030849709) (lf 132503030849709)) (lf 13893181639) (lf 139103322218653)) (node (node (lf 10805813397) (lf 3227927) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023593) (lf 109962437656616) (lf 66524816023593) (lf 66524816023593)) (lf 15906480331) (lf 123709890961617))) (node (node (node (lf 303109) (lf 139104396091627) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3539287) (lf 125906229469349) (lf 125906229469349)) (node (lf 7084401006900703232156) (lf 139652607492186) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122610110881943)) (node (node (lf 1812111379) (lf 8658034793) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 12080021509) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1597507) (lf 1558296054712582170)) (node (node (lf 101715094462601) (lf 141304358904001) (lf 101715094462601) (lf 101715094462601)) (node (lf 1532083) (lf 11274616849) (lf 1532083) (lf 1532083)) (lf 99135754527523827993837576) (lf 53332690001951)) (node (node (lf 10805829787) (lf 3359011) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184565) (lf 119858847760436) (lf 136902151184565) (lf 136902151184565)) (lf 14966989007) (lf 15369789603))) (node (node (node (lf 110512261243017) (lf 9298240007368016167084) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419427) (lf 3457381) (lf 11745419427) (lf 11745419427)) (node (lf 12953575611) (lf 16644964472) (lf 12953575611) (lf 12953575611)) (lf 53332287348809)) (node (node (lf 29139004497941) (lf 14020102025498287898684) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 15301640197) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 1810525)) (node (node (lf 50031738724379) (lf 3162371) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447589) (lf 15033171985) (lf 103916265447589) (lf 103916265447589)) (lf 972891882211803272) (lf 140202699612375)) (node (node (lf 53330676293661) (lf 3178801) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834534455803985946) (lf 16107651130) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132505178595529) (lf 125909316706469))) (node (node (node (lf 1417373) (lf 140203907735759) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678565896) (lf 3449251) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371810785588751483038) (lf 123709622509781)) (node (node (lf 117110136348821) (lf 8523735103) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 11274616839) (lf 11879702695) (lf 11879702695)) (lf 125908377215173) (lf 68725718556701)) (node (node (lf 981871590655615122) (lf 3195149) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819259543) (lf 102264782405656) (lf 12819259543) (lf 12819259543)) (lf 1053955576194228418) (lf 53332555735073)) (node (node (lf 8265006124671624773776) (lf 3309887) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738222026805) (lf 117661166649416) (lf 35738222026805) (lf 35738222026805)) (lf 14430134467) (lf 66527500738633)))) (node (node (node (node (lf 1335429) (lf 1071985919098699946) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3457357) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665325) (lf 125358687682646) (lf 103916399665325) (lf 103916399665325)) (lf 990910679573217476)) (node (node (lf 927837191354318982) (lf 1085498367919390896) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96218878664867) (lf 57349) (lf 96218878664867) (lf 96218878664867)) (lf 106115557171377) (lf 9150593986187843240136)) (node (node (lf 7895918115861830975622) (lf 70926889590849) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 15704342535) (lf 106114751766697) (lf 106114751766697)) (lf 14430036163) (lf 8265136760400524181660)) (node (node (lf 14832345237) (lf 3424537) (lf 14832345237) (lf 14832345237)) (node (lf 12953526453) (lf 123156577386536) (lf 12953526453) (lf 12953526453)) (lf 14832738501) (lf 141302345441489))) (node (node (node (lf 1351813) (lf 130307900350669) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 3490139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298010295745849426076) (lf 136354475212896) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 118211661586583)) (node (node (lf 12013707411) (lf 13872528070709319761976) (lf 12013707411) (lf 12013707411)) (node (lf 3288703019) (lf 12885426181) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 122610379350171)) (node (node (lf 119307280490633) (lf 141304224751809) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824083) (lf 12482723857) (lf 12550824083) (lf 12550824083)) (lf 119310502125765) (lf 69825364451415)) (node (node (lf 10671579287) (lf 3227943) (lf 10671579287) (lf 10671579287)) (node (lf 106115288604825) (lf 16107601972) (lf 106115288604825) (lf 106115288604825)) (lf 16040714443) (lf 15772442819))) (node (node (node (lf 237585) (lf 9298240007367613317292) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 3391851) (lf 1384489) (lf 1384489)) (node (lf 12953575599) (lf 139654620758136) (lf 12953575599) (lf 12953575599)) (lf 48934106505241)) (node (node (lf 83417800140907063963435012) (lf 141304224653501) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 1966085) (lf 15906218149) (lf 15906218149)) (lf 46734412161093) (lf 53332555816989)) (node (node (lf 10404368998033204142098) (lf 3227907) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 6936804533563976614036) (lf 15704342545) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 58829979607107) (lf 140202699579599)) (node (node (lf 88521357631641) (lf 3391797) (lf 88521357631641) (lf 88521357631641)) (node (lf 103916399648939) (lf 109964048269376) (lf 103916399648939) (lf 103916399648939)) (lf 132506252353741) (lf 125909249589412))) (node (node (node (lf 253969) (lf 16040943791) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 3187075) (lf 97318121824393) (lf 97318121824393)) (lf 35738221944865) (lf 123709622509769)) (node (node (lf 7822230220957683957892) (lf 141304358887615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 12482723847) (lf 12819226795) (lf 12819226795)) (lf 8412670170696942895236) (lf 123709890977997)) (node (node (lf 4093878299) (lf 3326221) (lf 4093878299) (lf 4093878299)) (node (lf 104465954128022) (lf 117657945423896) (lf 104465954128022) (lf 104465954128022)) (lf 1679437) (lf 106390194929471084095471648)) (node (node (lf 2617548835) (lf 3440961) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 128656283091016) (lf 33539064504365) (lf 33539064504365)) (lf 8043744303020015894674) (lf 1925227)))) (node (node (node (node (lf 1597575) (lf 59930565189677) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3391829) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021021) (lf 138552827412566) (lf 139100906021021) (lf 139100906021021)) (lf 990909030104334484)) (node (node (lf 401425) (lf 1859795) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 139269) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728433) (lf 9150593986187843141784)) (node (node (lf 48932092846103) (lf 141304359002361) (lf 48932092846103) (lf 48932092846103)) (node (lf 7084346957107568115856) (lf 16643981319) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 44535120453701) (lf 9298167940976408625308)) (node (node (lf 2214846491) (lf 3162395) (lf 2214846491) (lf 2214846491)) (node (lf 12953526441) (lf 136350717116456) (lf 12953526441) (lf 12953526441)) (lf 1695823) (lf 8302034753247350751392))) (node (node (node (lf 319495) (lf 139104396091621) (lf 319495) (lf 319495)) (node (lf 1324080283297005574) (lf 3375457) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 35738356244511) (lf 16107995236) (lf 35738356244511) (lf 35738356244511)) (lf 972895731106496662)) (node (node (lf 14161207443) (lf 140754200232120) (lf 14161207443) (lf 14161207443)) (node (lf 4094009381) (lf 14227767301) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 122610245066955)) (node (node (lf 7969714099905612644488) (lf 141303956250849) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387141674337476628) (lf 13422362641) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 119310502125705) (lf 140202833862875)) (node (node (lf 14966579351) (lf 3424553) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405299277976) (lf 105565599039546) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8781650092566125297862) (lf 57731139018789))) (node (node (node (lf 368645) (lf 1648378493627121710) (lf 368645) (lf 368645)) (node (lf 26940786647049) (lf 3342701) (lf 26940786647049) (lf 26940786647049)) (lf 140200686117023) (lf 53332287332377)) (node (node (lf 99516071190675) (lf 140754468831420) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 16912449541) (lf 3288719403) (lf 3288719403)) (lf 112713432342723) (lf 68725718605901)) (node (node (lf 102814874558611) (lf 3416479) (lf 102814874558611) (lf 102814874558611)) (node (lf 846776247694688404) (lf 16643981329) (lf 846776247694688404) (lf 846776247694688404)) (lf 120410282221763) (lf 9371954918371161194654)) (node (node (lf 123705863954585) (lf 3522869) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911211163) (lf 123158187999296) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609906966672) (lf 16040878247))) (node (node (node (lf 647199) (lf 17114718383) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 3416479) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96718788228421268288241712) (lf 119311441666201)) (node (node (lf 47830836387863) (lf 140754603065534) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 13422362631) (lf 16040583343) (lf 16040583343)) (lf 43435608825923) (lf 139103053766869)) (node (node (lf 6241394717) (lf 3260687) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 128653061865496) (lf 1515577) (lf 1515577)) (lf 7315529805) (lf 123710025212113)) (node (node (lf 12013838499) (lf 3547567) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860061) (lf 139651399532616) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456747122708) (lf 1630363545496281162)))) (node (node (node (node (lf 873787397950718084) (lf 68726792429613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3539285) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472877) (lf 128657491050586) (lf 139101174472877) (lf 139101174472877)) (lf 12617996333166656798742)) (node (node (lf 1450129) (lf 1040505) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 10200743941) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 51133398212635)) (node (node (lf 84628054252200188107194376) (lf 141304358969585) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1482931) (lf 17046683655) (lf 1482931) (lf 1482931)) (lf 44535120437257) (lf 69825498701915)) (node (node (lf 4228112407) (lf 3522847) (lf 4228112407) (lf 4228112407)) (node (lf 16711622825) (lf 105565196386356) (lf 16711622825) (lf 16711622825)) (lf 7449731147) (lf 9445746396616225063072))) (node (node (node (lf 1368199) (lf 139104396091565) (lf 1368199) (lf 1368199)) (node (lf 11342766243) (lf 3514795) (lf 11342766243) (lf 11342766243)) (node (lf 69823216705583) (lf 16108044394) (lf 69823216705583) (lf 69823216705583)) (lf 53332287348821)) (node (node (lf 1220629) (lf 68726792364093) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 14630469637) (lf 11879686315) (lf 11879686315)) (lf 15235375299) (lf 999920078253867162)) (node (node (lf 7969822190145161560200) (lf 9482770506747171569856) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447603) (lf 14362001425) (lf 103916265447603) (lf 103916265447603)) (lf 7969930299079227113608) (lf 123710025162911)) (node (node (lf 35736342749209) (lf 3195179) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064422427) (lf 119859250413626) (lf 33539064422427) (lf 33539064422427)) (lf 12396576851988690042896) (lf 1603338648727093284))) (node (node (node (lf 1679505) (lf 132507192090799) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 3252619) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866543) (lf 66526963769417)) (node (node (lf 117110136283283) (lf 2089087) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 1187847) (lf 4228243499) (lf 4228243499)) (lf 125907840311491) (lf 53332555767837)) (node (node (lf 120407194820755) (lf 3547567) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819308711) (lf 17046683665) (lf 12819308711) (lf 12819308711)) (lf 129206509461699) (lf 1843297)) (node (node (lf 123708011454621) (lf 3440955) (lf 123708011454621) (lf 123708011454621)) (node (lf 855787295844155546) (lf 136352327729216) (lf 855787295844155546) (lf 855787295844155546)) (lf 14698586323) (lf 15973761190))) (node (node (node (lf 1433745) (lf 132507192107185) (lf 1433745) (lf 1433745)) (node (lf 828759099802173576) (lf 3539325) (lf 828759099802173576) (lf 828759099802173576)) (lf 96718788228420168508112928) (lf 123709622493337)) (node (node (lf 118207768879251) (lf 2105473) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416605737) (lf 14362001415) (lf 35737416605737) (lf 35737416605737)) (lf 113812943986883) (lf 123709890928845)) (node (node (lf 10805813403) (lf 3227925) (lf 10805813403) (lf 10805813403)) (node (lf 31339638497305) (lf 139648178307096) (lf 31339638497305) (lf 31339638497305)) (lf 100344827939109294114947140) (lf 141302345490649)) (node (node (lf 15235080355) (lf 3490115) (lf 15235080355) (lf 15235080355)) (node (lf 68723839311917) (lf 125358553464916) (lf 68723839311917) (lf 68723839311917)) (lf 119311307530437) (lf 131407546245323))))) (node (node (node (node (node (lf 286739) (lf 1071986469458690218) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3490121) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187757) (lf 139652204838996) (lf 106115557187757) (lf 106115557187757)) (lf 121510599237781)) (node (node (lf 1433759) (lf 132507057660081) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 3506559) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744825) (lf 123709622395033)) (node (node (lf 118208171532435) (lf 70927023808577) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 15033491552) (lf 106114751783081) (lf 106114751783081)) (lf 14430052551) (lf 139103053717709)) (node (node (lf 12684894365) (lf 3277079) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023577) (lf 116559507521576) (lf 66524816023577) (lf 66524816023577)) (lf 14027432133) (lf 141302345474265))) (node (node (node (lf 565253) (lf 132507057873101) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 3359067) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808194401697964) (lf 125359358771296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 119311441649815)) (node (node (lf 1812127763) (lf 8658034777) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 12080685108) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033730115) (lf 1558297154224209946)) (node (node (lf 119307280507017) (lf 141304358772929) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466531) (lf 11275477032) (lf 1466531) (lf 1466531)) (lf 99135754527527676485877768) (lf 69825498701903)) (node (node (lf 10805829783) (lf 3391779) (lf 10805829783) (lf 10805829783)) (node (lf 101716973658265) (lf 123157382692916) (lf 101716973658265) (lf 101716973658265)) (lf 16040730831) (lf 1925347))) (node (node (node (lf 6198790635083801870468) (lf 8855504637150434525356) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419427) (lf 3506533) (lf 11745419427) (lf 11745419427)) (node (lf 106115691405487) (lf 16913399932) (lf 106115691405487) (lf 106115691405487)) (lf 66526963769431)) (node (node (lf 46731190542357) (lf 1711436585126035516) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 15301910628) (lf 12685025453) (lf 12685025453)) (lf 46734412128323) (lf 53332555817045)) (node (node (lf 50031738740763) (lf 3187075) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447573) (lf 15033573472) (lf 103916265447573) (lf 103916265447573)) (lf 1663051) (lf 122610245099679)) (node (node (lf 53330676293657) (lf 3211569) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414163272302936090) (lf 136351925076026) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132506252353743) (lf 130307497435301))) (node (node (node (lf 1679517) (lf 140203907735727) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 3473785) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 119311441764553)) (node (node (lf 6641530511650192507012) (lf 8523604031) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 11275395112) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 105180088500219139439820828)) (node (node (lf 981886983952629915) (lf 3244301) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12013854871) (lf 105563317338136) (lf 12013854871) (lf 12013854871)) (lf 1053962173398221003) (lf 106390194929471084095537232)) (node (node (lf 8265006124671624741008) (lf 3350935) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222026797) (lf 119860189937736) (lf 35738222026797) (lf 35738222026797)) (lf 14430134419) (lf 66527500738601)))) (node (node (node (node (lf 1597573) (lf 1941613) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3211601) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665309) (lf 128657222615126) (lf 103916399665309) (lf 103916399665309)) (lf 8117540287063797563540)) (node (node (lf 1187857) (lf 9445818464107209818288) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 1105925) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171361) (lf 8265118743802991411352)) (node (node (lf 1253401) (lf 70926889394241) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 15704580202) (lf 132503030833321) (lf 132503030833321)) (lf 14430101703) (lf 9298167940976811344028)) (node (node (lf 14832607389) (lf 3473689) (lf 14832607389) (lf 14832607389)) (node (lf 12416622761) (lf 125355600674856) (lf 12416622761) (lf 12416622761)) (lf 15906480325) (lf 123709622460577))) (node (node (node (lf 1613957) (lf 130307900350637) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 3539291) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 138553498501216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122609976533143)) (node (node (lf 14161191059) (lf 141303956054201) (lf 14161191059) (lf 14161191059)) (node (lf 7315234859) (lf 12885991488) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 121510733439179)) (node (node (lf 119309428007061) (lf 141304224686305) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 12483436602) (lf 1482805) (lf 1482805)) (lf 110514274869385) (lf 52232909938719)) (node (node (lf 12819095707) (lf 3260711) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184553) (lf 136351522422836) (lf 136902151184553) (lf 136902151184553)) (lf 14966972615) (lf 15772442787))) (node (node (node (lf 368657) (lf 1957999) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 3441003) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575583) (lf 139654889193596) (lf 12953575583) (lf 12953575583)) (lf 66526426882073)) (node (node (lf 83418980732527781374738436) (lf 141304224522429) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 1966213) (lf 15906349229) (lf 15906349229)) (lf 55530505183301) (lf 51133398294605)) (node (node (lf 87421711769747) (lf 3252619) (lf 87421711769747) (lf 87421711769747)) (node (lf 846777897163571364) (lf 15704662122) (lf 846777897163571364) (lf 846777897163571364)) (lf 12175328513094859710530) (lf 140202699579551)) (node (node (lf 106113677910173) (lf 3424565) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399648923) (lf 116561118134336) (lf 103916399648923) (lf 103916399648923)) (lf 132506252353737) (lf 1062975421309026468))) (node (node (node (lf 385041) (lf 140203773485263) (lf 385041) (lf 385041)) (node (lf 101716168335497) (lf 3219847) (lf 101716168335497) (lf 101716168335497)) (lf 70922862567457) (lf 136904298930391)) (node (node (lf 7822230220957885309060) (lf 141304358756543) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 12483354682) (lf 16040452267) (lf 16040452267)) (lf 8412670172895966150788) (lf 139103322218715)) (node (node (lf 6241361947) (lf 3162383) (lf 6241361947) (lf 6241361947)) (node (lf 101167016493206) (lf 119856968712216) (lf 101167016493206) (lf 101167016493206)) (lf 5436448843) (lf 106390194929471083827036192)) (node (node (lf 1306066984232058915) (lf 3473729) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 33539064504349) (lf 16107765832) (lf 33539064504349) (lf 33539064504349)) (lf 1744981) (lf 61030211084363)))) (node (node (node (node (lf 1335443) (lf 68726792478797) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3424597) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557138605) (lf 139652339056726) (lf 106115557138605) (lf 106115557138605)) (lf 990910679573102740)) (node (node (lf 663569) (lf 1859763) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 1187845) (lf 129205167038635) (lf 129205167038635)) (lf 106115288670369) (lf 9150593986187708924056)) (node (node (lf 84628054252200188107210772) (lf 141304359002353) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855234388183685070992) (lf 16644104312) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 48933166964805) (lf 1826911)) (node (node (lf 2214846487) (lf 3195163) (lf 2214846487) (lf 2214846487)) (node (lf 12953526425) (lf 138549740404776) (lf 12953526425) (lf 12953526425)) (lf 5436465227) (lf 9445746397716005191840))) (node (node (node (lf 581639) (lf 132507057823949) (lf 581639) (lf 581639)) (node (lf 1324083581831888902) (lf 3408225) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 69823350956091) (lf 136354743648356) (lf 69823350956091) (lf 69823350956091)) (lf 999917878962077846)) (node (node (lf 12013756563) (lf 16711876792) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 14228168788) (lf 7315234853) (lf 7315234853)) (lf 14161600707) (lf 122610245066907)) (node (node (lf 7969822190145161576596) (lf 141303956250817) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1387139475112755220) (lf 13422960712) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 119311039013061) (lf 123710025195679)) (node (node (lf 14966841503) (lf 3457321) (lf 14966841503) (lf 14966841503)) (node (lf 1531963) (lf 109963645616186) (lf 1531963) (lf 1531963)) (lf 1712209) (lf 59930162274341))) (node (node (node (lf 9887797121271134814212) (lf 16175194347) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128485) (lf 3162479) (lf 57727649128485) (lf 57727649128485)) (lf 12819325103) (lf 66526426865737)) (node (node (lf 117108257235091) (lf 140754468700348) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 16912523388) (lf 3288719399) (lf 3288719399)) (lf 117111478853827) (lf 68725718605853)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163456660) (lf 16644186232) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206375243971) (lf 9371954918371161129118)) (node (node (lf 123708011454623) (lf 3277113) (lf 123708011454623) (lf 123708011454623)) (node (lf 102816351084699) (lf 125357211287616) (lf 102816351084699) (lf 102816351084699)) (lf 8855446076609906933904) (lf 15235342503))) (node (node (node (lf 647215) (lf 9372026984762365821102) (lf 647215) (lf 647215)) (node (lf 828759099802173604) (lf 3441021) (lf 828759099802173604) (lf 828759099802173604)) (lf 96718788228421268288241696) (lf 136903762043033)) (node (node (lf 10256777027746147745798) (lf 140754602934462) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8781505959783715651750) (lf 13422878792) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47833655337027) (lf 121510733455517)) (node (node (lf 4093878293) (lf 3293455) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542185) (lf 16107372568) (lf 35737953542185) (lf 35737953542185)) (lf 6241755205) (lf 141302345490653)) (node (node (lf 15235063971) (lf 3391811) (lf 15235063971) (lf 15235063971)) (node (lf 35738221977645) (lf 117661971955796) (lf 35738221977645) (lf 35738221977645)) (lf 1531272257522401300) (lf 1630363545496281130)))) (node (node (node (node (lf 1089541) (lf 13429720636300764741676) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3359063) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472861) (lf 16107913306) (lf 139101174472861) (lf 139101174472861)) (lf 119311441748167)) (node (node (lf 1712273) (lf 991319) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 10201636888) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 1558297154291458122)) (node (node (lf 101715094462613) (lf 141304358969569) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840499) (lf 17046757502) (lf 12550840499) (lf 12550840499)) (lf 57730333810761) (lf 53332690034719)) (node (node (lf 6375596055) (lf 3211553) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 109963242962996) (lf 16711622809) (lf 16711622809)) (lf 6375989319) (lf 1876195))) (node (node (node (lf 1630343) (lf 139104127590605) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 3375461) (lf 11745435815) (lf 11745435815)) (node (lf 69823216705567) (lf 136355146301546) (lf 69823216705567) (lf 69823216705567)) (lf 48934106603593)) (node (node (lf 29138736029715) (lf 1711438235534458972) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 14630821978) (lf 11611234469) (lf 11611234469)) (lf 8338874188302428700867) (lf 999920078253801626)) (node (node (lf 1269787) (lf 9482770506746634698944) (lf 1269787) (lf 1269787)) (node (lf 101716973740197) (lf 14362484822) (lf 101716973740197) (lf 101716973740197)) (lf 936859236700815496) (lf 140202833862863)) (node (node (lf 53328528793625) (lf 3260715) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638576050203) (lf 123157785346106) (lf 34638576050203) (lf 34638576050203)) (lf 12396644407632502292496) (lf 1603340847750348836))) (node (node (node (lf 1286277) (lf 17114734831) (lf 1286277) (lf 1286277)) (node (lf 89464347790445215167578120) (lf 3375481) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866527) (lf 53332287234073)) (node (node (lf 99516339658901) (lf 8658083951) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 1187975) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 68725987057741)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819308695) (lf 17046839422) (lf 12819308695) (lf 12819308695)) (lf 129207314800843) (lf 53332690051105)) (node (node (lf 123708011454617) (lf 3506491) (lf 123708011454617) (lf 123708011454617)) (node (lf 846779546229620890) (lf 138551351017536) (lf 846779546229620890) (lf 846779546229620890)) (lf 14295916739) (lf 15168225446))) (node (node (node (lf 1695889) (lf 141303419363537) (lf 1695889) (lf 1695889)) (node (lf 828759099802157192) (lf 3359103) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691421881) (lf 136903762026697)) (node (node (lf 10671562903) (lf 70927023841401) (lf 10671562903) (lf 10671562903)) (node (lf 11215841098488869093392) (lf 14362402902) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 118210990497987) (lf 139103322218709)) (node (node (lf 10537361557) (lf 3277077) (lf 10537361557) (lf 10537361557)) (node (lf 66524279119913) (lf 98967321215016) (lf 66524279119913) (lf 66524279119913)) (lf 14027432139) (lf 123710025179297)) (node (node (lf 12013887651) (lf 3260743) (lf 12013887651) (lf 12013887651)) (node (lf 68723839311901) (lf 128657088397396) (lf 68723839311901) (lf 68723839311901)) (lf 119311307530389) (lf 131407546245291))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45468437029603e44cb8a6f1305352e5508d498486351e1ca83709a8b217c47a4d438a1a18e26a0c70711a534fe5308d3194ea29ca695c66f19af24e445840039572000c5688113022200940118cd7155a0e646958aa5066e274c4ad8a1b1a7234c2695c9bf1a5534ee1ce8d3a9a7b19a445a4d3b84860dbc16f850d18ed34e601380230bed34de33488b09a6b19bc699c91f116134c655a8d2f8cd222da696c9211a570e944594d298bb618d2693c6731161348e0e38d21937e2ab2001cab90006044c08880f1004a008c6908aa1113a2b646918aad08a234945528337004e00940118021139a274c4aa895b1366286c13085f70fd6339a692c31d071a0db2691c1bb004e00940118021038e2b0439d8d1b156a17dc50a8955136609843f58acd1562248c33685cf0f35348601380250046090c6818aa5066e274c4ad8a1b113a17dc56c8ab51a362b040e38aad1a3f0e5468ec45106e1346e2ed86650e7618ca68cc9250941345e18984a29a2b19943194d1391fa34364d78acc800b1774686400381e200140018aa10466344c568839d06e20dbc44b88b30fba23b46774d13913e000a688c5610d85343e49688b29a1b1bac35e49d592ba2752685c3af1a130c4c13e49af90be23ca4a8c74f10ce023211ac41d00d5000e002819b0006000454680f9130e25444d782349a0f29d4682c9cd066d340e18e838f06dd34062fb8cff92b6286a67ec5f7148b291452d8a1899f70cdc67cca1b19ef28f44e94cf594ea2852678c3a9116d337e64b89d094ff24d456649d9950229fa236c7450c71015636588c2800b044c08880f100aa001444f8ad1046611b467847f58b8e1e62236ccd9154a11b44e589d312be256c4ec8a1b19be2ab40e383e50fea2b0266fccd9154a0e641b8843111660f0449683f115a91fd61e08027004610dc56c891f116219ec66f42df951e007c03bc329064e0072002c00500aa08cc088819b01e2014c54a8001151a2ae43fa8ad101f233644c18985130e2a944a5894f12a2265c4b989af0296281c4e5895f13b201dc03c82df07820fc41f28ad5155a33ce4968cd1873222ca03bc003151a01dc11b446999a222ca002c055046604440cd80f1004a00840028ad108d209944d98955139a11b2678caa9064a0dcc22d8cef91422b62236ccd9140e2a92234c23308d20b5c66c8aa500a60094011800300022a3419b8237139626ac4af894b13b2265c0a5846d078133b64af89d8800b227c0024ceb871a0dba674c85f0fc127fe48d88d2800b044c088819b01e2000454680f9130e25444d789ff0009281e0128023066d13ee1cc88b488d310c4234837107322ab2236c2f903760f8c23683f1155a2b541cc892d0945001655c8027004a008c010800500062a3411b807705ae13ec13289b3137225544ad8a15140e17dc2928ce7956a33965588ce38a0e3372670c4e50a8933461d28337154926fe49b8acc877f256c50343319056235216dc67f1161015602a819b05b626fc1de83bf0466044c08880f1004e0094011800300022a3411b89af12a2261c07c889f15a233645528331139a274c4aa895b13d6286c45085f715b22ad466888b311620e6433d8aad038e2b02668c8fd124211d45564ccd913e2b42525c3a5135b24dc45947f58fce1fac5628ab10f3e093e28387de80ab066c16d89bf077a044c08880f100a600041278ccd029a338455c82db0466015454a80250046000c5468237135626b44a5894f137a25cc14580790a96227c5688cd9154a0cc44e589cd13a2274c4af895512b2256c5258a01148a286c6688027004a008c3de85f7158a2ad43cf84e50fba1f24427880f0fe9338616d800300022a3430c80f9130e25444d7823699a333445584cdf8bee2ad266ec5db0cce18d266dc85f11213346013802119a1333616d8997129626ac6664cd9863a0e4c1b74cd7838e2b045668cd58cde334e49a88b099a314942cc8528999f141c33987df112a18d2666c003151a08da4dfc05500a6000c000814b0512266c52c89be99970fc41994cc989a21ef2663c6891169331620b806a994f160c6534cc38bb619a43194cc18f9a1f2c2c7883900d532fe3e687cb0b1e13a2658c5b1196132f643a85b1011932ee14f880c9973215c4064cb790221fd265aca7119672a045254cb185ea0232657c91d11e532b63d5801c99570fec48188c099530a641f04ca78b0a234a652c899079e1af2651c865122e23ca650cb7101922e9a636cc6d0011327e05e85f4993b117c3a788fa9937063c1ed4c9982c21af264bc9591489325631d863118a1324e3d3889a9923255450a85f498ff00241098c7e991f1be40354c8d882a31f2645c32b065a0072644c807101a0b3c2c2806a92e325c4643c05712cb252c4b24c85928a0022641c7ad0ac2202a640c00918ff015c4a28a6d12c531f6419883100d531ee2af87490d7531e618f840507b531de44b8c5a98eb0fec4604c738a0e18c2638c4d117d113f627e8c6f8ab612fa636c079129229bc4b84c6b92e201e2634c13f017a02ea633c95714ed319625984af1009318e2f285e70039318611e87de98bf040c31a4c5d8a0e316e12187de98b31f5c1b94c57842e0d4a62ac0e30c25314e6298c0b0cba2f92629c6470c962fa2628cc5118a62fdc3238bfa98a7194c3208c0a98a3300c609863d1859) (q (ReplayFast.packedGroup 6 0x3c423489bf12b30dd44594763942a29d451b44699572045400080f118c636dc337866915822ad43b1846912b22ab2234c4691a7125662188025004600840e3811d1316358c4aa8d0515491d8e3378ac10cd22ad43398ab10ec62ab4013802312b217ec234ca1b12b6274c2344959804a008c36286db15aa235c1f1841b08162a94554833b139e0f0c4ab89dc8ec7009c0118021038e36cc08e89091316263c56c895512b2285450285fb0d8e1d8c55e85230bc61d146da4d019a02274a6dbcc63116136ce01380230042071c08e898b131a25544ab8a1513da17ec23b86c50db60f8c46b8ad498c7348455c8115004e008c0108c630cde19a45608db3156936d627986389b67071c08e898b12aa28542fd86db152936c61c988b698c70454011802118c60094011898b12aa273419b88b707262a92631c11d038e35b208ac11518c536be0b083e09b5b20dc0354d8f8836235a666cd8f14d5318e6668c6315a1363e13089bb92ba26ea666cccd1b1d26d653289b4999b2ae40788ccc9b570bc42324da987f62a526c5c33b1afb35ec4614ce79afa2b62666cce71ad9000e67e8cc8800300040018ccc9ad713943e44d4d906e224a4a5c83b1b310eee2288d248007000c000811501e2252c2188d63154a3534556839902260dc455483bb12a20df46b54d7b98ce273a6a6c431027e0de44a883e307762aa4677c32507b5252e0008003022a252c1ba8cef15b235f44594aa186f20e0c5528aa10486336269dcc67142d33be4508000952b362c56a494b8042008c08e898d12ae27b44a58d6f154a262c4aa89cd004a0cda089c44502252a3e12187dc94ff0c9422d83da9297252c556892119dd252e47e813f08ee228456c891515aa35ec1f5845b1551045631d864f0c922b445608a7f1161000655c81150002252a546c5b11121265e69284511529252e44e8ad9152e2a3c6ad846108c60234088c74d00a721cc47940019a760454029819b00022a3407c89831296265c0a6814b000603c447e8111086235341ba838106da0c745524d4d8002014c0cd8a8d01f2260c4a5899702960eec2188ab9000603c40118021023a25444c88aa512b60c746928a6906da2ab4456838f1a9a2a8456c87e70fd62b145588acd1b4f217c6d2c79f1b0f141c3ed411182220e241c08aa11ae62a92088c8fd0046008408e898b131a25544ab8a7313da0444556889d15b2249c228891b1582349456a8aa51b070fc402a411191fa11dc1f58ad5113a04426bfcaa11ae7090c6814d3b822a318e55c80f11b062a5644e8ad8822b014c0cd8001151a03e44c1894b132e052c00180f115a2318c21883bb1ac62a9408a895106ea0de46b98aac92a300940118021023a0cec16fcd9f131504565688c6308620004029819b151a03e44c1894b132e052c4c2894f12e62ae454b8a8f152a18ec08a88b507322ab42198d4d00f22b642ca8acd11ea254447b41158002014c0cd8a8d01f2260c4a589970296318c1dd802501e22b442188d63154a008c08a833b139e255c53b814d0d322ae447e82df155a353456c8d7f123e2b5402a8ac098c72b44029819b00022a3407c89831296265c0a6814b1572000c0788c631b0e0dd469d88b29b270bc40464d9192ae28e269dcd87137f26fc55683831a762a826c3c0270046008408e898b131a25544ab89cd142a27b451c8a07154a33646b182f11b0e3614337866915822ad436385fa9b0f23f46c38451127224b456c8ac115aa1c74365876a9b0f23f41db8aad08ee0fac56a891512562b642328ac1036e1c74661876b0d8e2ad2631cad100a6066c0008a8d01f2260c4a58997029a1a640a58ab9000603c431d811518c60e6445a82df873224e44908d931b222ac455a8cdd09fe330c2d782df0eae113c1b64c638c762b4455c8c63116136161c988b498c72ab431d83b711fa361c6318aa5140e0f944e78d8508ed318e547801f19b2358c178824908ca318c0db86329b0f23f46bf8d8715aa358c1f58aa508ee281c6d1cd9f13d536861d288b49b3f29d44e64469804a008c2344d9d8e6218ca6cdca751481366641e806a9b2f29a46caca3d1321364632d86551b21364e32f86631b232b0449c8ad09b1f18ec4584ce78cbe19546734d8d8a0e18da6c5c929159936264ab8a62932b29b44ca4d878c7623bc6c1863315a2176c48f8ab50caa2b026c2ca6513d9360e32d86611b032ad468d8ac09aff246448a8ac10cc22b426bec91d159935ee1f183fb07d62a945548d75863e0f6a6adca97151e23d447b874f0e9a356a088cad9122e2b32001c003022235d26bcc32508160f6a6bbcd51154135d6556889f15a20e646b9c9bf116535c624883da9ad311446774d67862612826aec41107b5044e192836c822335740e38ac10006044c0888025004635a45688d6715aa35b46b78aa51ae20fec19d4d7193a6256c50d8d39156a19ec4584d6f872622ca6b6ca7f1581359e6b38cee9ad7090c5504d67952e2a3c2308463011a1cfc6b34d69913e000a6b3cca315993596273806a9abb000c0e38ac11aba33ba6b1c31d07260db26b0c3eb1185357e4e88261136f25644db4d5d913e2b4448f8a97151e23dc47a873f0e8221d40464d5b811a219c5664d5992462b326abc7430abe1b0a6aac4db0c19354e420806a9aa30ebc4594d4f8db617ea6a6c19b00a6) (ReplayFast.packedGroup 6 0x28e44c8894e92f72044460494f80820dd45958add152e023c1c6831d1666071c488811d023602f4051835507c611dc23e819d05f603e44c08985128e253c4bd897301a201e40bc85b90ee139961ba88ad12220e345994e5b9c8e2c9c7248b5704222cac5398a41040a2d3c72d8b5b102239943328b47121623041f18e5e9ccb399459d8e511c260f8c59b88c70cda1b6c5a34e658cea19ac59b8e131675396e50a863b1cb62c8c33a866b166e2cec2688e65017a17da732c09b0132040c0994e5b9c8e2c9c7248b570fce08445958a41142a081431d8b4f1cb619945a38e5f1cb2398e05e8e61863a0d4a72fc31d069d39661f1841b1cb22cca72dc10f0fce08445958209041e081459d8e5107c6106c5998e5d1cb6394e56f8a9b017a394c1a984a506420c8c00e4e5d9026134c3dc4e5b8fce18ec72c8b470cda2cdc26885f69cb30e240e38911115a298c534895712b627b44c8847d04aa0472728c05915360d3c1ab832301d139267238b27148228545a7863b1ca2393c59f86730cd22cdc59d87e90f72203c4088b5b16a6392436285f29caf24a44594e05813e02747024e559c7a2d4a729cadd152e023c06080c7190139467228b3f1c9f1ec4726cb531c97228471e8b5e9c9324a44694e47840a027404c824304f139163398669166e134459d494994de2522721c5070a7d39060e3847c9c7f07144b8c97100f138f604f809d00ba016c42f8e2d1c77212c4464e39856a0ac423e4e37875209fa71ac0c5066938ce06485f69c630dec1f283329c5f245c5a94e2d813e027448b8cda9c571b1c2f94e2996a6217c4474e2792c6015a712ce0116ad388e1088cc89c43199c7034e1f9186387653b8957139e0cd270dc44b093d38661218dda9c2f18ec3458b231c2b03242fa4e138fca13443dc4e1196ae383e44e8b5f1c1b248c5a94e0b913e2d5a704c43107b132164a38c849c0f227c59f4e05901e380e4498b529c0322745af4dff88a212826fec3fb121a230a6fdc0c9066937e629f8b369bef29142f94d578bc6355a6fac283050e1a8434f8145029215342a48c809be708446f78df199be1eea6f7c0c904220df419b4a0b94da282a214c4af0b0213ba213c42900ca109a6f6c1f106c20d4a6f5c5dd0d7935064988de9046a20ec6a04de991ae2354384894a9a9b17346a64de7872a3796121827c846b107c11a4de38b16161c3e44de18bc6176c3894ddf90c6377612387dc9bb70e541b54dd79bae3766381883f11a5375e6a988d311aa1c1411a4dd5994e158a690c50f1a41374e2c8806b0e0a212a6e8c58d09d1373e2f2850d0fb618e44318861021602326e6cc270cde30326e5cdc917d219bc5f24dc98ce61a146054dc78b1a13ba6e2c8631121370e04d809f167e2d1c337879a9b83217c5a94dbf80b6017404f884b112536f65fa87e9187536666cc8c349b6f36cc41f88411b6d36ee016802f15661fa45638db98f3e1f326dbcc8f00d636d620f88d69b67234c46a841d191d36a61be80410239367660b8669180d36665f787e91725323e37d8c8e9b17114c43388f89b0321942e288909aff114447b4d7788360d426b6c5050fb535a644a86129a5319ac6944d678e721e4a6adc1890b2236626acc3130935353e26c87cc9a97224c17488889a730c3413f4d2384760dba502ca5b1409348643087da9a2f203c3e44d1384920dba686c7190ed5339e67388ac9a0b217c3ee4ce799ea2982672c2cb00d52b061d588b2952b1e9c3ed400195a22a54000895892a308cc1b74001952a2b441ba8001153a22dc33b895115712a565688a9500022a7455ac39f11652a8642c8cae952b2b446b68d2111fa2a845528001153a2b043418ab5152a0fec36d8ce495832b0445b4ce5804a008c6c54ac180020e7c54e4a2394ca288a50fca81143d2a860008a9d075622cc4a88aa095630eac45a4aa19572000454e89cd8756045633b88b680030004568889f0229265e3d0889a822b2ae40008ad1022a03c44cb838115622ab45508ad908a2273447e8d5a939b009c0128023066e27344e9895512b6298450d88ad0bee2ad45608d4a95630e0444e8ad9004e00940118021066e27344e9895512b6262c50d811d0bee071c6c0499780022b445588aad01e2265c5524ac18fd63392558c00115a20e1c55c8aa5022a03c4011802119ce2a8456c8ab1023a071c560873b1a192ac6558891115821cec6894ce780022b441c38ab9154a04540788023004223f45508ad9156204740e38d5915812ac60138023131626444aa895b142a29a42fb88ad156a338c55887eb1afd2a86000889d15a126fe1d08d6692f30e8468b4953804e008c6a7446980f2254c4bc400188d203c4000895115422ab44df8aa506fa35da631c95514821ef24dfc0f108d200045508aad1ad2358a4afc3f1078525464508ce6800311a40788001022a26fc458895119a22ab24a8c025004625440e38ac10cf62ad46b78aa519f634e24a8c0270046008408e89891316257c4aa8a27142a35bc552895118c60f8c56a88d70d8a17ec55a867b0dea2b0455e87190d4126fe4df8d6c98c70fec4a849bf937e22bc6918d210042008c08e898d12ae27b46318d6306da2a94192895107ca2aa2631c8fd086211dc4508ad9122a116c56a83eb155126fe6918d211b622a946d48950931f178c6ce44699572))) (q (q (ReplayFast.packedGroup 6 0x3c2a728ce511dda22c2728ce511e171aa404f8eed0136016402e87110f3638467808e109e13027c04e880f1022223442b8b4e9e0f08f43ee4f058cc622b2781c3fb11853c0649a8b529d6310c421b8eb099c3027c04c8ce09dfb2d4c729c835013e02747294ef58bb618c2776c6a91dda1d743c38ef51b862d5c77e8dc11c0133de3cf82250f99286e50d8cf706693bfe26085f29dfb2d5c354889d11e62d7a77ace6f113e2d5c76c8eed0f0e227c5ab867b0d5223dc3448b2316763bd477dc45b165d3be600b801b0bd93bd6599863b0d8a3bd42fa8a1b147a274c6b78b2b06f23bde1f283349deb0324779cd6f165525ce4b980789de3217c22888f89ddb016402e870d0e221aa47768b570cd22cfc73789151b8223ca777c8351c913bb65a98eeb913a2d7c3548ee9922e26ba773c1091959298e0e389110ed6298c4564ee5923635fa51dca3d14753b8e2ed8c729dc300640b08e5a996b32d43fb43d79132158464183d70d853b7e26f87c89dbb217c4a146a98d522d4a76dc355040a1eea76cc921013a026c228839909413b5e1f188c29d6b0fc446146a98d523ad459f8ed7123a382a76bc6a91dab027c04e8cda9da723f445846a99d6a1aa403f807b0eb21bac3ad4ed194fa27541994ec381c604f2747c09f01321f947474eb59d6a3b0c5af86a90e2e1b1444e8b570cd23aa459b8ec516463a445ad8b5f168e240432f8b53116222dc49b839316662cac767c1c71d9b0fec765c76b1d93230c763cd31146d3b1604d809902060e7c09d4ec38d5201fc03d86f50dfe1d5a75aceb516a537fe04e809b123637fa760c32507b13afe05e8eb29d7b26d451c4ebb81ba0d5275cc09b01320dd41c38b23020619ac09d4eb7820634a275ac05900ba1cec3a28e2d0e213ace26086128e2708443dd46a980ba016435487130e761d1438647138e261aa459d8b5f1d5e2d4a758ccef165d3abe04f809d113a2d5c4948ea9116222cc4498e7f166e19dc1c9880f106a2c9c5918b2b16961fa46f94ead813e027444888cb11193aae04f809d12522242754c09f01323a9e28386730a853a9633988b69d471954750c1c70ed53a7e06483369d3b08441998cdf19913a564128b529d1b040c1cb813a9b231e9c402495b820604ea389c6a900ba016438a87310e251aa659f8e6f00ba016435487150e6a1c4a354cd91167e3a543548e0b0d8a256c744c9151165256e1cf895a9c2f016c54d81f50451256e59d8b3f16461a3c74483751c2e032450d895b13a60cd41cc83251d191aa63548e9c825304bc09480ba9d3b226c59f8c930f3e3932656cadf15361ea46564d91967e1dcc6c84e9b813602641ba838702762c8a74acb3f1b233a547054a639b22298a74ace911d293a66108833a9d2f08443de4e9580fe01ec02e80590eb21c54749c91511613a463bb88b09d1f151459b46a9967e01fc03d805d00b21aa4389875b0e1a24643b9889f11622d5a746cb3307ca2cba745c35116553a26595889f07262d5a743c07b00b202e40b24e85813e027442c8825111d3a0e26885f29d031cd43cc4e7f813a026473ec39d1bc939ee2f581629cf31bd435d4e77873a0dba73ac3e311b139ce7038b5692af255c50b85f49ce30ea44594e6f91422d7a736c2490fc539ae12487de9bf3027c04c87e91bf139a64508b3e9ccf1f9459b4e658dde235a72fc92f16a5397644e8b569cb715943614e49922e2352722c91711a538167228e0516ad391605e82090c76393c59f86691c8a2cec7248b4f1cab027c04e880f10222d6c5a98e539252224a4f9ca8908ee25764ae89f29ca324a45a94e4999fa1efa723c93716a508267028b57040a2d3c04e80991c9208245998e471656084459383af04fd391e1d28955167e19bc33b86691c8a2d1c7288b3b07c6106c5ad88110db61ee44638c6798ce290a4aac09d013622845af845112421282104c20916a525161c98e5e841338145ab87b11c962cfc33b8b230cde2d1c0e38669167619cc59b8e451c9225144aa8a011316081431d8e47164e0844107820900820e0c5958529023a0e4c2dd8e529c8f027404c8e469c9338145ab82050f62027404c8b531c962cfc3398b370fd22c9c723c39d04fd38163d8889d1caa2d7a4b1c375070a258c5934a418e76264647e88f292c7027404c824304e925167248b57113e25124a7c4cf0f71251e486897a928b391c593821116562cfc72d8391167e396c7248b571c8e2c9c1088a73148208145a7894f167625145ad88111c262cdc3368b470db6242c45f4945840a29047238b270422083c1048e49167e396c4a78b3b16ae1f9c5958a15169e18ec02c8a9b132202f41a380e9014225145a3866d166e384c268880f0be62d4c362892f11b5251672e8add152e023c70284cb001225144a3896300ae396636e85f49c0b1ee42f9880f0d8a23624c8ca411c92391c593820504222cfc72d894f167638144c88b469c0b2d5c3368b371c262d4c4978e0493232d3c5208e4916ae391c59387e7040a08441078b3f1cb6253c59d8e5d16460dd4595863b15ba2a5c0478e6514c629a44ab895b13da264473383e3083639642088b330182031c59781c71222015c23b847d12c610d412a89470236260407c4e67863a0d524a7cb23167e2c9c5ab87e7165618ec2f786670cca2cdc5a38e6514c629a44ab895b13da) (ReplayFast.packedGroup 6 0xec00e405793ce015a03cca3300f1268e51989a292d329644b4494d94b22532004ca5d001126a652e89a8930b29744c2497d94ba25f24deca6f13792606536898092ef29944bb499d94ea26720f7ca7503dd278653a8a2893b729d44ed496d950225b24e1ca81144d068e4fa81a2934f27d44f0499393ea264a4baca3d12e9269651e8a2c8afb296c2be44ab94b612aa15dca5b057515f6506857c895727ec255499d93ee12aa4bbc9f9095525d64fe84aa8577270c15d41ef934e07ba4b6c9a503dd068e4ce81a280f325dc03c496992ea01e202bc96d00ad259e4b38056929b25a402b4009929a002265dc7af19753a763f48e9c9dbf1ea476f4fcd8f521f226e7c0151b9d356e04d8d5a9ec700fc7b14ee18bd63b826f6c3271bd936fe04e8dbe9f970ecc7c94f61807e3d827b8c3271ee13d3e1cb8f4e9abb0c7c6ae4d8b924a362a6efc7ab1bbd32f601f8cbc81ef00cc07b4301812a0c0265cc7a719710bfe04a82fe8393024c0e441cb8126072a067c023019d034601180d0842b009410a40f9806603e211bc035046d3f263d58c608b7f025c2df45bd812e16f2021c0210085033601180cc9f230afc7c84f95925a3e527e3c09d1f8d3d2604f8f489d8b19dc7624e85922e3a126e8c02f1ba1371e0178dc68baf027c2eb4511807e1442276c02f09d9012e01c804a8bb3027c2ec45d1813e17422eac09f0ba9174e04f85d281cf00ac07340eb805603aa074c02b01d103b601580ec862f027418b4315813a0c5218dc09d0635078604d81e083cf026c0f340478072011a0f4c09b03d1012601c804883c7026c0f14cb1807e32c2086c03b021913a601784e881df00ac0774319813a0c62118c02d0461079604d81e489df00bc27744eb805e13aa278c02f09e108be016822e845700b4115422d805a08b2114c02d04513dfe04d8f7e9e5716047954429805e10a27e3c2bd06313f160e3837908ed3f0e0c787151f8301a42174fbf8abe1aea7dec50f0fc53eee3cc879303be1a4a7dcc5b30b4a22427dbc88b0b4e224a7dac55f0f4e21ac4024a5194b629427d9c4d91b713ec640186c09f5f0ccc4e7ca65139d293653a8a4c82fb05f424e4fad83620f6a7d5c5cd0f31356e46a8d5b11ad3ea6413882900d53e9e14b83d89f4b143c2da496f92de01e27d1c2c305453e8639d88f69f3f1b8420188c29f3b07cc1ec496b80ae28cc4b54f9b8d962fe23c7c78f11253e660ee849e92932524004496580ae25944e34f97817a0cd27cac40b11a93e4e34588b89f2307cc1174f8f808a04ca7c6c1fb03f20f627c5c2a307b13e2636588be9f0f19cc45c4f85853e0f62775c32d1dd53e0e3a288fa9f03178c44d4f7f834a05f40f14f759eea22ca7bec3251ee53dee49d85cf11213de62e2853e9eef138c3e44dad87c20f640c08c88908b20e46d64843908601a44224f75926e30027b9c24306d53dc612483729edf019c03288469edb177437a88d71bd63dae35d82cf0302329c0354f698f3e14143ef4f67836606dc6614f6594ee28e437088c302e61daa735c7ab1cd53d8e28885a30b6222327b0c45919613d7e17782a29ebb1c24383806a9eb71c0c382806a89231244241836a9eb3019c03484249eaf06dc2324f55923a22c27a9c63d0be53d461a9834f031603a27a7c44f01fe0db27a6cbc307d62f6265fccbf1e9700bc3e64f498b1617427a1c90f1e05285653a8a150be53cd67a18f35123a217c77488b111ea1d3c31187e11b2700f46c94f4790ce3d1622e88f49e871d346514f3d8422194479e4f41805600bc3094f3f8ca23a0a79ec4d114893cee23188f69e730b1c2124f378bb619a43084f3590be3aaa799cb1701193cc60d986389e5f1af435f84bb0ac93cb60c086c092df29b44b74f2b895e1592794cc210cfe2f9a793c02b0316252a792c02b005e1852791c8fb11e6112c4a14a5794da295a790ca7316ae3c7e44f89ae9bff0dd46ff4a458be629143de4f1d88b60dca78dc3d302c53c6648a88f29e2f204445f4ce18cfe338277dcd3b0be5285e5328a169dc70c9444d4a73935e29cc5a9891d1cdd29ce5398b52948729945214a73935e027c04e889110be39ba4d7ce510d522cfc2f189af0c7229cc44d83670fbd370e77e8b5694e72cfc3548e510bc626bc31c807f00ba370c65649af967e29cc4d7498d94ca2632539ca7316a5399e49b88b09b871e9c73349af935e2d5c3548ee30eba3c046e14ee3967e26bc5ab8e510bc61aa402c805d0e2a19a466186310212178c2868cad00ee226a501ca65140526be59f89af1c013ae63338ee29d5b2d1c3758b3a9917027c04e880f112529ce72885e30d5201f402d8a9b15be01fc02e850d14e6226c6458f130d8615944128857100e07fc1504a738fa63ab24d7cb530d523ba45ad89af168e242c53949af96a61aa449189ae94e72d4c42f8a729ccf00640588e5a94e71aa45a98b5b168e016402e87151cce3ae45308a7514e61b1447d88f3124a2ccc6b08efa9ccf2d4c04f809d10be223478b87a70fb6208c2838e6716953c5e71e879f1e2d3ae642f88fb08a22ccc75c88ad0c7619747718b369e2f39442f1889b0d523c5642f88fb06c61f72789c07b00b23c4203bca9b15be01da788c32902c53c3e3cf8f0a9e1b21a44794f0b863a226a776c3ad09313bae05883da9ca32d4c7288b571dd6)) (q (ReplayFast.packedGroup 6 0x20ac46c4e3587de38d21f9c931159d0abe1f988c1055e0f0227cc5b909f2149a87bc43721e143d606d8190a1e715fc2e850f187d643be0e38476a1db2cac0088015002628327cdc6db1f35410631d9040833b1e7c6b54199833a066408d45238b7213e429150eb87860cd44e789dca1d3004c4fc50e7802628ca872c9db0785438e53d8a3b0ed541ae36f906aa1bb19ac86e50e18622224a86fc5b90edd4376081836d1a520dc419383290c1a12b401e50db8cd21a0c5b650d9912e1f7286bc4e50fa143560818138a1a7274c6ca8118a1a3139430650cf8666418c866c2071901432e0658338a193030c2fa44c792de131c63550c7818e0472862c6c507c6235a861c8d711aa210464744c79c4e131c4a440a7814e03e23b2c9d31b2a33fc4e88a050192195402084d11d0636a43b28528a18313043e650bf8f421f2a85ec79f209e143465f50bb92de31ac4b980091c4e421426350b983f20a8284fc3e5213d42de50d85f4a16b0c9c1948a2ca167040c85750b18bc642b412486390e864252857c6750a0e18d2856c2490a1e4252855c091012a0992854c13f0d79131e26385f2a14f2c8c7628b3ea14b13442fd50a38df636d2844c3b12111428634588b0a13f03247e28da306690a563d78295100d42761f281c108ed426e1f7909981960cd284bc1ab093d425600a80110079424e3cf88230f9542463d0882f0f9d423e0208528a11b1e7c3e54f6b91ae234c7b586bc9edb31f446a4f2d8dea235c46982cf0bba3c947b68f2d105620fc035818103161b0430a8ff18b563caa796c6f511ae234c16785dd1e4a3db4796818b00d6329c36080ab1fe13cb616785dd0dea3c9430886150cfe163c275806b095e3cb2845c8570fb5422633b88b4a10f13042fb50858dba1b64643508386fe418a67cccf90bf542062688a170be541fe0648cfb20ed41f636c906aa0f71fa46645079820604da83bc6551c2941d60648b608a2f040c67145158a2e14543b34ebf9b36367c3de8ebf066d41ce2ed866b20e3040c3194ef7817a3bda837c66b0c1941b61028e308d931b24835c5bb0ecd41a63e687c9059a08a2833cde30ba14196081836ca0c70fb4830c20d0665417e1cc8bcca0bb27745158df50781416e0c7870ca0b341645fd863f17d1416631e864517c5415e36385f4a0ab25f44cc50538b621442828c39917b5413e3cf87daa09b177c26f84bea0971e7c3e450498b461742823c43f087a25c2822c89706d9410e4b28300a08322d41cc839f16cd0aee10783e705fa0a0c15d503f8d0640f61cf88b4a077052464050398d0640ca81bc09701261dba81acc27181a1c6460d4b4396860054008801313e940ce1d888b48fef270c6598df50fed40c660388a117ed40be61d902d9142303215dc815057540ae65384bf0b1e163446949a1839225344d05029974a1c645d15027942e28aa812c3e515d5408e811902518321cb460550258e3a1c8c60450239862305c38c8c24a0430a44404501f985a1b2c610501d8e9a1d3c00a501b8b4a16bc2a15019853e36b280bc53711194056072841906a1404e0d88164a02330c43658c24a01f30ec3f38b98a01b139c3e7500b85de0bcc1015009848e1f8a803c29f1f52201a802cfa91009400e04585ab2003203456f82a09fff1f9c5314ffd8b5e16ac25f4ffb807e00ec31a4ff98b4a175a7fbc1c70ed93fd67f78ff39886204461d4ff18362058a7f7c7b918753fb67028b4a9fd730f44088c349e9700b47a54fe9810e1d627f3c02d00560d4a7f2c7af0eab0c8444d47518eaa02243a84fe3810a02043ac4fe18bbe1eb444d4fdf836a04327eecfdd1fbe19743318b709fbf2fa43308b689fbb30b45bc865f17e13f6e270853c9fb3135c29e4b179b9e2c5a7ebc7a90fb53f56190889b03ee0d3a025c0990095373e6e78c0b0c9e2dc27e9c7ad0f5e00727e8cfcf0e2218327e7c613031a18327e3c3230bc2226a57dc6a90de62bea7c8c10906d9375e15e88069b9f191c3308b6c9af328f43238a64963f27d43658a3c963712bc26d8b0a95ef005c1918af6962f30b4609864916f12c4e01d803d06e12c3e01f803d0fc52c2e4028adf10992c1e51981f906d52afe0f98abe960708446654aff900a2b7c426858f0b22185a57dc6ab0dee2b7c0354af781ba2bce1a98351059608aa577c4eb0c192bae1bb8ae784220cca571c67f116d2b7e40282c310192b5e0e3838308f92afe15f8228953731943d084e70ac62012549c7a91b9d2a064998dd6803b2b3c00e4a659576299252ecab714b9296e5578a5a94b32b5c52c4a3d958628f2519cad3146528b656d8a2c94532b2c5144a279566289a506caa7141927f654f89fc93f72b1c4fd49f9954627e24fbcaab13ed27d655f89f494eb11146bc408d953602324f3ca9b13cd00e6014803894df00b47c84a6d85c63f1a025c0290095011e0148046809300a40244043812200c4021408d9526023200ac0150119004e009808c80230044046401d96260072532caff0039297657d801c94b72bcc00e4a599636007251ecb07003928ce58b801c945b2c7c00e4a29961e0072513caf700392836575801c93fb2b8c00e49fb961600724fccae7003927de577801c93eb2c0c00e49e795be0072041c08300390206040801c807f00fc00e403d807a007201cc03900390216042801c8077) (ReplayFast.packedGroup 6 0x481a862c00f001a002c00e476584221d9419b4f4b80c200a40168ae784f609fc1728318867b003c006800b15ce29648fd800b001a003c5738a59067a476455b88971e9622c44598ac70c7619cc33b8375156627f426880c9218a476c1ce8aa2a18b291c5248cff13aa0cd486285faa4130ecc45a5201801e00340059202a3d323d43a7874d08a602328f2c02b00524352573c33d001e00340058ae706ea22dc459867713fa0de48f28a5a95cf0cf4017802915ce3c6e33985070a812b9e44b8f4b158e0cf48ec8ab71566134457389d113a6325c67f8f1b23d22a8c1ce88b70c7619bc2fd86db158547a644b8f4b158e0cf48ec8ab723b72acc26882111b761ef278dcab3112e3d2c563833d23b22adc007800d0016032454f8677116e0ec41d98aaf13f20fec74e4ae7912e3d2c563833d23b22adc007800d00163c6c0648a9f0cee22dc1d883b3155e27e41fd8ae69e37225c7a58ac70052003c006800b005a0cd419b83fb0422296c55183af04fe0c4c00e433d801e00340058abb1e360cf452c920124122adc18e8a0d241627f432180c923d22b1c5678935116222cc3428ab309a246dc2fb83fb143a296c4ea83af23b60cda905cf1b0d1222c4006800b001e480c78d5205801a002c0079204a413226433d8f40a4034804903c31d154d48061ba800b001a003c78d9201153e1a24902c8b5240724d400e5201801600340078f1b06f2296c1acc93919a10cf678d892b11663c6c495835911ae0cf4030805f064a0e6421243599e362aec495920111621dcc4508adb06b223da900cf1b23ff24ac45951fd827a04e40d381e49e372aec78d91e0a3f724a400e51f98c7a47ce0e38e1523e31d8c3b551db842227e278dd1db001600340078f1b14b247c448a889900be018c8f988f50b6621d4046874b0e1a3d0433f85111166225c8fbc35b0fbd47ce005800d001e3c6c52c91f111e206dc44b91f30b5e47d61b187e2a3e7225c04682f10fb947c648a8f1911ee0bd443991ef88c602328f5c44b124223da78dd1db00be018c45d871111321c547a0867f1576478444c889700be003c00591eb0fb6144404487490b5223ec78d86c2a3d7003c006800b10be00728edcac315762264007800d00163c9455b863d23b629648f58a5b230a00728f6c00d0016003c8f288b2a3d70c94555800d0016003c18e8a0d156e1b6c4878d6114ee285c2f99077153e0e7c8f48ac709a2449c51351e9912e3d2a8f3c4d3099632028f2c9370039478e4508abaa3b72aec8ed91e191422b6a8efc86b200147762d586c0a3b7018402f891511ae0c741928cd10849476644c86691e8107a60f481e10efe06a447b51d7826647560d581e4a3a719948ac51d184261eea8e7c82f105a01aa8e6c3ab2397038c1a851c980ce019442551c78842108c0354ce591aa234c3e5818f19c9471620984151eba01ac2c788d2a3873cb437a88d711a6104c20a858f00d547063639076a37f33d42fb51bd8c8638ca8ddc1590d8146e64118888a36f190c06491b5943617da8d9c5cf0a8546c63218e14a35f0f6c16083e0a35b184c60351ab9aea0f7c1768fa2a35308943e551a78422455a8d2c3ff038611f28d1c1ab03c146861c98cd906d602a422c810ca33f0e4c1c88b16a33b116c1ec519b968e004c0088a3c98ff082c63f508b8f4e422a8ccc401103a23028cbc39306d5167e01b8c870b3d46561f886d1216d464e3a6919190e623ea8c7c921211146364938fa08b3f167c0d0c1a118d5462e121839d04f5462605f8334a30f0fec1bc8faea30b24dc6684d658c22184c0c78d64998b40546625001912e40028c1c013002a00ea8c0c1df027945fe27487d0a2fb215c3ee517b840a332a8bcc02b005e185a6b3c5c71acd45de331864d182545d633d84faa2e7139c3e451718b9a1e728b7c4ad09d1434e188888e953b24bc46b4001804600840008a0721a62a7283cc1df20f1269e4d38a7ca0f30e5c83c516d86f237ea8b5c92b116145a61678424a2cf17743758610a2cb1c1446b51638e7a1ce484a5161806200d4584821104c1457e0648da89aa7026c04f89af0f31072e41f8d52832f065c0e5515794861eea354c6a922ad4576015802f156e1bfc30b46a98136027c354879ca2b71bfc8acc5db0c213a360ef86711d19455e04d809f0f354556132826105ae0c028a9c05714214546353869f029205143678c80a1970fbc865514f86fe0ddc5ee514d8bb64342639c66d18e5452e1c190f69ecb28e47b2906b1c4d3b1e76388bea2931b1473a51478706071c23d51458c1a450e257858109d5450687e8614a1df10dc877513f9d8e1dc289ed0e31d6935a633f84e51ad21f3289dc4c11b7144e60e281790ed544de2ed86670c1944d63358610a267177437a8610a26324a4615512f9af63ad2896c37d1bf544ae2728612a2533ad47638766a13f0de484f51278d1622da892c329064e296a891c67318e544864e18a34a23f168c2ea511d8e3a307a88cc92d2231446e79b90fd1bd544664948bda8edf1dbc35d511790461f224bec97d019d445655f880aa22717ac888c3291135443e3cf88350f9544163669104a21b10dc885c3e51f89442619391078f5e226a882c1450d41440e0208524a20306c405d476f83621b022b9c76f0ae61daa87fc24b0fc543f60bf80ab01cd43ee4ed89eaa1f3)))) (q (q (q (ReplayFast.packedGroup 6 0x23dc312868ea4f722d43398fdf11ed4806218845b213e2aaa8fdc8b300160034007920123f629628fec05f005600a48fe5201801a002c0078fe7141a2c7c55b8aaf2572228453292c724da27f258fcaaf001e00340058fe7141a2c7c934878b157627f493d8adb1166480456181c70e4643144948a5924363b3293dc00f0016003458f878b13fa3f9c5068aaf247249ec7448a58a4f72b0c94f8ac7001e003400583fb243649ec75a897b159e27dc514891d10b24b2622d88f4a4f7071c53d8a7d147625747e2876b08624afc48e8acea47319ec48f88b4963f00bc0158b1f2472176c937c6650c2548e6007800b001a48445194f4188c61184046921510de49ec4794f25887625c258fc00f0016003451992c913fa2abc5618b1f24220034005800f1fce283495c929f158e0cf41b6836f08623c9452c83fb1f8a27b46c488ad0fce090c5514b1f9586003c005800d259227f47f38a0d155e4ae494f8ac7005200b444f8a65163e10c41b48f2514b20fec7e289ed1b1222b43f3926e9e4b10c42ed92b9253e2b1c007800d001649547a08f2513ea199c3628ab30fca22b45318a6b0e3a257456d910b08b627da58fc00b001e00347f392c91586227c532810b0bb627f455781c7259629a451d8b1f14b249547a08f2513ea1894362876b0e3a2b6c5678dfd922e23da58fca611a620034005800f141a2abc030805f117610bc91c8b1f1bf94b2e95c929f158e0cf445687e71ee62a8a91cc3fb0bb62b0c94f8ac7067a003c006800b14c229ac698895d12f63f1451492cb13ee0f6414e808d0abe1d0c91c8f02a597017c00583b7086e35840b18adb0d8a1d146f552c9a59219ac9084123867a017c09181e503520db2964d1e524214b166fe8a588f17017c0158029207e1a0c09e813922f2069c3c59261125a079295cc375001e00340058fe7141a4ae44fe837d06f22a8c9108a5aa5734b1456d92b915a60dd4007800d0016228453292c78cee4792962c00d0016003c1ba92b915a63f9c50692c5155e0ddc95e8aa2a58b0dd495c8ad32587248445952c189a21b6c2f952bf8e2e23da7f3c33d1fcd4af6014802d23154ae61ba8029005a4ae495dcaa3048609ea95cd2b9001e00340058385256e296a95cc375067a003c006800b1ee60db44fc8389153e227c0818a64a4874acc92152b788a2489295ac6bb0b662012959c86f0e9223ea958c2e706314abe1cb810302254ab60818671131d47be23091eea55707843cd52a9810e0432952c00f001a002c31d92a50082289c342867f15862adc953c1c70192045a952c119023603240e3924715854a8e19e802b005a4a861c98352a53f00bc0168db8a53b230494dcd3113d54a6619e87e306e618b4908529787c62abc030805f0862116c230846308ee10ac04681c724322b0a94ac92508a223d21d6c63b001e00340058abb1af2193c1d68a9ea52716642df4c8189863202948c33d00be018c38886ad0e961d2493c808ca51f1cfc479528d867a00ac016928b88220d5290ac73f242949f6007800d0016196c3208a9f14ca49f439d920711e54a2636888c2a50f24a445852858da217d2830c3f720c10ac61588474a507243c36d8eb4a3ab04d48ea8632a5030a741f0527f92222b3c79a8ad29307321c4c1527d8ce200ac01481d5020204d293dc00f001a002c491801ca4f30a7422e83e0a4ef0fec4818474a4eb0a8c1ef50cd841a433284cc3f9213149ce49188f2a43f00bc014921ea4e315142e7801ca4df09ec55141ed83da3202936c3fb01921b6c32a90b6a4372b0c007800d0016486c58f47218e42437a935c2ef07c149a6334924c943703243218a1b1c29429632c90a4a4cf19bc8b5526587c62352931c2111be20cda3b2c0c90ec9498602f802f0056018c30991790bba1c4292fcac324ae007292ec9371171496e108907aa443488400e4e1d9c3a230292cc85112dd0eb61d69180a4af00bc01485cf0cda151292ac02f0056494e37a92518bba18526acc9311ab1493e0178029243e36ea8aec00b001e003452e867d22b949362ed8f40a497003c006800b0cde1a243428abb13fa2acc924c4d1236d491e007800d0016297433d915ca30300ac0149180a48b1a248c0521b801e003400586db2436177452e5243853a02328f4c91b23d149060218118a47b003c006800b247948fe0649194a47b249400e523ba476003c005800d10ce007291dc08d001a003c0058865003948e6007800d00161b1435d8b1e867b003c006800b067a007284ec4310e2e23ea21ac435213948de48c88f2879b0f34150523592362352919c73511ed48c649988d6a45f0fdc199522d8abe0232914c29d100d486e007800d00161b1436d8f2514b90cf690d800f001a002c19e8a33112e227444f8adb14ca217c91488fb23261d3c046922b84961f72914c00b001e003419e8a33113e299444e8adb113223bc230846306ca18e4287808ca44f215c6c3521b801e0034005833d1466486c912c89d15b5486e6a284632436002c007800d067a28cc43288f30e9a4842911c4511a894886014802d2415487e2e78544a43b06dc0d883dca437118404652198e7e328a90bc86710ca48563a0808ca427227c5195211913e2aea907c89d146548368f28a64a4170c4c13f520790ce219404651db8cde24e46d051d98fba0b9418a433d867a) (ReplayFast.packedGroup 6 0x10c52e810f0d4a258452c925513ea02340cc83e307ca27dc3649269248e2aec704cac30e32071c3b586c522f222bc46b46c980160034007810f008629744b08a5914ee27b492a8467065e023494f833d00c2017c0318a33076a090c3648ac3038e382442388d51282116c53f8373035a0592704c24325720cf40308029001a00b413c82f9061211ec1518e088d934a7c03080632402236446b892f108d0666005800f001a007451c89ed0016003c006804314ba043c352896114b249544fa929f158e4ae454c8a91003e486c95e9269248e4a1c4fc8abb158619fc10881c71f8a2b5c38c8ab31b760b64364876b00821c843dd86cd148e389c6ca819912dd486e53b89ed0016003c006804314ba043c4b08a5908ce0cbc04692b9067a00bc0158029005a28cc1da824304f20be423e84750376071c2188ac306e64804497861523a622547ef87dd11a6341e43d879892c3119c197808d12c2341c53b8c749a0f0234197846712c24a7c56392b9001e00340058d89159e341c862ca33115a227c3f290c514c9341e45d929f158e003c006800b257a27e48d38dbb0cfe493c930496191764a7c563800f001a002c4078811159e28a442b87a7151e1e9c42b8061001e0ed4934908b0fba092c18a888d1ec614c42e792608d4b002c007800d253e2b1c04692b914b60e641ca8a3313f21f9c10888ad14c2367c19983e32572003c006800b011a296c1cc8a33253e2b1c1ca89f90fce22b45308d9b0d4a29644b09225101e48d267dc93111a9258694f8713158d1a9695c800f001a002c046839914664a7c563839513f21f9c4568a6113c2367c6cd8211160627dc22287bb0016003c006929f158e2c0c4fb83e3067a203c45e8811159e28a41ed83d910ae1e9c09f829d100a151c35289f502be48b2021d29f158e023495c800f001a002c0218a5b07320e5451989f90fce09664568a611b3e37ba021c0c9253e2b1c197810f011a4ae40178029001e0034005846700860fdc9108d9f13d629844b089f9076a0bf456b8cfd1586289c34292708087032494f8ac72572010c1088cfb019209642fb4cfd89a233f492d4259a572032494f8ac70086084468389eb1316119c046832f021e09341da800f001a002c2688a27066e274464b8e150d8a48ec34288af1586486c0e38a59023a235c46983e3101e11f412c87baa4774a7c56392b90086119c046832f021e09341da800f001600342688a27005e00a42a28acf0b9e2b0c936928714b13c6e01780291e3546fe34288b080874ae4551896114c229a46ca804292c3003c006800b011a0e74519824325724a7c56388ad113e1f94532889d159e289c2838ce915b5010e064929f158e2a640178029001e003400f800b1b3e0cdc84c820b237e134c26884cb190e289c91d896114ca010c283811d0a82071c3368ac2a4772a64548801f1c4e321c642896101e64902910c3f704260cea907c10b0e8e18ca900c00f001a002c36286ff2589083e17e820f04b947f63ae921aa3db0f94553833d005600b48f1c3e306a946360858372a18b289c333924c8247100c062833a811b048c19e808d15b611441b6923d11ea23dc0da923a811b003c006800b003a0234091800f001a002c907925d0ce6478a74bc45123193a2633e9180811b048c04691ed15a50236091800f001a002c0469221154502360468acb9fce2a9a046cab3218a4ae494f8ac70fca22b453389b714c2366c0918211163e1eec94f8ac704222acc3f2833d001e0034005880f1d122b2c4088a5912624adc1b6836b0466092c12e82f91f6e12840d3808c9d13002c007800d253e2b1c55984d114ba1f94559800f10ae1e9c84587dd0466097413082f900823d8c54f8e238cd6479258fd29f1d2e2b1a1a6c4c50f79048e007800d001600741a68aab155e0034005800f1fce28341f2812314664a7c5638b1f156e4ae419e8e23144e3a2490092cb06da0dac5308d9f204a0cd455180c9047e47f454f5201801a002c0078123146647bc9124e89801e00340058123146600bc01485c50a7e140c908434d867a00bc0158029001e0034005802d1d120d34506924b14ca388c51392571586480493d85c50a0614fa900c00f001a002c0918a33163e2adc55792b9067a4b2c1b68a691b2a480293dc45908ae0232711c00f001a002c0918a33163e2adc95c929f158e00a401687e5115a29846cd8e232575492e007800d0016048c909521581e22542744c33d1d12485456d845b122e0db447a88f7036a481a90ac00d0016003c091920ea407171c4445201801e003400580f102064a9c4fe51ff838e045a744c00f001a002c0918a331d12489276bc81115953a26005800d001e29640918a33163e2adc22d8e8925962b0c53086db1a623b5a8fec0ff01193a264918e889c474a7c7118ac68247003c006800b02462b0c8fe91ff14b147f60918ac3001a002c007920325722abc58f8ab702462b0c006800b001e3f9c50683fb23f74a7c563924b11713a2619e845b11ea0dac47b82f32429048e006800b001e3f9c506929f158e2c7c55b802b00521d748fd8adb24022a7c96391fd0d16048c55d8ab30266134407f8e8914b21b6c7a98a1714ee3ad456789f7123a481c9645201a3f62b6c3ae800d0016003c7f38a0d163e2adc55792b9067a043c900836d24da296448a927b116a)) (q (ReplayFast.packedGroup 6 0x2b0c8c08aaf06ee2a8c90f8f4a805700ac55d802915a6003c006800b06f2190c3248a5b14ba2b0c046c93922e900ae0148ad306ea18ec007800d001649a49638ab713fa192c1bc8ac314b624e445c402986ea18ec0158029001e0034005837b06fe0e0452d8aa3153e43541d6402f803e18ec017802b0052003c006800b011a0fcc51986570cb6194c3208a27153e2b0c5328103026a141c31b87830a790fce046801f0c960fcc561464b801e003400586550c7a2a7c532839f258d0fce00f863b07e648121fbc63b001e003400586590c7e483454f43f3811a007c007800d00160e7c4fe86590c86289c78d8a64811b4a7c563801f0c76003c006800b14ba45e4362804314b21b2404688bf14ee0fcc5699205073a27e48d3924f159d0fce005800d001e007c52e804314b218ec8bc86c5253e2b1c04688bf14ee290c1fb8aa307e600721fbc2110fce1eea1f9c6c90c76003c006800b243e0fcc559408d803e002c007800d14ba1b2431d929f158e2b3c04682111546487c5598cd314660fce325866314ca2a7c1cd8e22811b002c006800f003e29740218a59011a28a431d917907ee0fcc56d49478d92003c006800b127645d4519864f153e0e5c74446c9808618ec93040438c7645e4007800d0016010a1fbc6c511762b3c1fb8aab09f344bc66543f790b2116c47a88fb12464a421f9c00f001a002c44e88a115a649a4532408d8c7645e494f8ac7001e0034005881114b2010e56786ff249a2b0c55d8d790c922b4c54f89292079007e007800d0016023400f8a9f073e28cc021922480bf1e9c43692288087002c007800d253e2b1c046801f153e0e44506839b13f208441cb8aaf073e28cc95c87e7115a29846cf8e3113ee34c419e806100be116c567885f1a8a23ec48b8a59085e0fec8ce8a7f202606c40218ed71181010e22d9242805b21a447a401f811a010c553800f001a002c1c98a33244a2b3c00f8043154e0cf4015802d06aa4ae4007800d001602341c98a33253e2b1c1c789f90fce22b4535895d071a217c94b8199922e23d200fc043154e0cf4015802d23c6002c006800f14b2066495c808d00862a9c1c98a33253e2b1c1c789f90fce22b4535895d14ce28145308d31071a2abc54c801f128e28a41f984f9234a2b5c460881b0f6e0fdc6438ab30d4b283c2ccc041211e4a4c29243f78f4e02340218aa7071e0e34030880f159e215c8ec83f689f3003c006800b14b202340218aa7071a2abc95c839314664a7c563838f13f21f9c4568a611a62251c51482f9159e215c460880f09f20fdc51344f9801e00340058a59011a010c55392b9072628cc94f8ac7071e27e43f388ad07e609545338a050f6e423c29285990d4a13e452e46a5a53e2b1c40d81992572003c006800b011a010c553839314660e3c4fc87e7115a29846988a99003e230c8fe86e522a616fa27cc00f001a002c0468043154e0e3455792b9072628cc94f8ac7071e27e43f388ad14c234c44a38a290f4e0cf444d85db24210fce007800d001629640468043154e0e3455792b9072628cc94f8ac7071e27e43f388ad14c234c44a38a290f4e299c4db833d00c2017c015802d1182203c567885707e60be41fb8ab30082098411983550856226c40383cb25310fde95c800f001a002c0468043154e0e4c519929f158e0e3c4fc87e7115a29a451d838d155e22342db85cf1586071c8fe877087e74a7c56387e704ba08cc3ee4199a572003c006800b011a010c553839314664a7c563838f13f21f9c4568a611a620e34557819914b20aee40e83fd11810666007800d001602340218aa7071e27e41c68aaf05fa4ae41c98a33253e2b1c3f388ad14d62574533928d155647b415d8ad708ea28a45618431086e2b6c434891911e9010e087800f001a002c0218a5d033213e44f68a7707e62abc4b083f714b21a94364801c8d4b003c006800b257a491c4fc8ac305fa2b5a1f9d29f158e084c04692b9001e00340058399072a28cc4fc87e7115a29845338d9f136e420c4fb83f3233229621f9c445067a017c0059255081629d40b281ad034a0dcc119825d05f20fcc24f44f9811a4ae494f8ac7001e00340058d8909f2296c1cc8395146627e43f388ac89f3273c94f8ac70332084c95c922e8333002c007800d0086297494f8ac7021e4ae4352896114b20664521898d136a280c6c490c50016003c0068a5d248e2b0c00e81c7253e2b1c007800d00164af44fc821124d22aec54c8a91003e4a1c33f92a5156636ec07a80411b522c7c27c826104ca031426782d712e10666005800f001a010c52e810f0d4a258452c925513ea28e47048199101e2b3c3649269248e24a455d8ac3038e1c643b5921b8d8a234a364ce09001e0034005921b07c60f9436489f69c1327b4005800f001a010c52e810f12c2296419e87a71136176c55d8e09245a48d41b984311f8a2b0c9239212a46b002c006800f021e010c52e896114b2119c197808d00c2090c12583b5062a2b3c41288571252222a916c00b001e00340218a5d067a043c4b08a590f4e226c2ed925500c604340448563159e209442b88049c13002c007800d0086297419e810f12c229643d3889b0bb62aec51c83e31c12484a900c1ad02193826005800f001a297419e87a71136176c55d925513ea02349238e08833328e4005800f001a) (ReplayFast.packedGroup 6 0x16c3d5879f0f4e01f41518f2107c601748f68b5b11ae23644238929122e38928f6c89707c60fec1f88b33165e11141ec51e9813a0264121839b04f947960718610a3c711148f1817f18f1478e1c68350a3c30c4c44551dd883e2a7a6f8c7e9042237c481251d9873a22ca8e7c411063e0f628e3c01901d1471614f880aa3030d4c1a7818b2301470e18f834f234b1034207806aa3070c843d28353069e1f2c3e6818b0b1e4606167806aa2f30ea41d58046a2eb176c334860ca2c716440c7806aa2bb0c7c8e5512f90c21ce42da50dda18a1c14567894b21ab104c46a50c591ae234c20a894aa1872a7c21188d6a163173c33c8792a15b09043ee494f9036253a0b9d06b0ece1dac2dc817312e142563a7908388aa23da80cc91b202721d4803c45311e940164908d509ff73f9c5ef8907189d3f9e47f890d17c13f8e19187a706422c3c18f9001096a1f6a7d4c5cf12761e723e0c027004a1f027b5c7dd1ed61f6a7b6c85721161f747b5c501049200fa7aec05714aa207a7adc0dd01ca05927a8c5dd23ba37aa3b1c7630be93d2e05a8fde9e832c8c0098015002227f278dc1c50dba1daa778c89906d60dbc76bc1b302193a2605780ea9d03062c0734e2d86a602bc5614e23813a026413c400b8016470a704c00b238933160058cc49bd3002c8e34dd38016458a6ddc00b2305072e00581ca9b6f002c8e74db380163db2672c00b19c935960058d649b5b002c7b54d858016430a6bcc00b21b9356e0058db29a83002c8564cc180164252647c00b2161323600590069913002c80c40838016020a63fc00b1fc531f6005900495f7002c57d40818016020201dc00b00752c4e0058b12810b002c042403d801600f258fc00b1ff500fe005803e961f002c5874adb8016356a569c00b1eb921160058844959f002c7ad4acb801636b2563c00b1f512b0e0058f509577002c6f44ab78016374a4a5c00b12952ace0058d40955f002c6db4a8180162a0211ac00b04692aae0058c8e954f002c660406b801601aa551c00b19112a7e0058c7c9533002c6464a919c5a2d4a514c09f01363a024fcc18f03060f724fbc00b112e00f401f87de93eb163c275496189d618524a3c68101cd23262c08562879b0b041e648b98dfe1e2e49788d28d9323c431c464b857e0a822cdc18903c50fde0c181648343166c0d0433d86a20d541d4822a80c71e9c3f14061871e08aa021c91911a500ae1fd88c88053134c2658c7e803f173c29f400f872a11147be400d84160cda005c02b23c2007c47e800f001a002c0218ac3005228cc4888acf2446296a014c029003e23f403092bd19a22b3c42f88f523de118418a8d80808700a400f88fd008646fc56940438086007c47e800f001a002c3258acf14b63b9422883f68053007c19e8aaf008600a43258ad3248e2b0c567890915b6018c77486c90b4a1742364c043003e0cf455780290c962b4c9238ac312122b6c56788fd00c24af442f88f51122118418a4029956600ac007800d001600a4909464b803e010c56788fd120e244456d8ac3243247bc6fe83f7a42e23d2014c01f11fa00a455a8a9e80530034005800f2546283494f8ac70052032495e8cfd13f1010e00f800f001a002c52c833d155e24344878ad31586010c33d8685156e192c5594043a53e2b1c006800b001e007c52c833d155e24345698043072628341ce89f904220fec1cf89fd121e2b0c4818adb159e23f41fb8ab3230e29dc3258a5d22f21b144638811145221647a088f48c97003c006800b003e296419e8aaf121a2b4c021839d13f20e4c506839f13fa00a494f8ac709f7032467e43f7803e002c006800f14b20cf4557890f1586487c5674043803e002c006800f14b20cf4557890f158624345698fe7141a0fdc1bc8377153e2a8c344804287ef0034005800f003e296419e8aaf121a2b4c7f38a0d11fa243c561890315b60fec91c91fb156d0fce342925c867b002c006800f00560fcc909402b803e23f4007800d001629940158ac3159e0fdc52c890b121e24045698a5b15b60e64228833d240e23d21fbc00b001e0034532802b1586007c1fb8aaf121249fc56d43f78016003c0068a65159e00ac561801f07e628cc4828adb1dca1d3c90391e887e7007c47e8cd08057003c006800b0056007219ec33d089e042c1b6402b801e002c00683f314664894006800f001600ac52d801f11fa1cec77843f3801e002c006802b14b6007c47e866f09f500ae00f88fd253e2b1c007800d001600ac52c890d15a649a43379257156e36145598a0d07f6010c4fc83ad86ee3a72021c01f005f23f41ce88b88057007c47e802b15b6241c569866f116100ae00f88fd1f4248648f74029803e23f4007800d001618ec0148a9f005628cc0178a6523ca0e5c557890d1222241c52c8acf15862b6c93e915c805f003c006800b005628cc0148a9f003e18643208d7914ba457452c890d14b6251c567402b80522a7c31d801f11fa40f2014c00f001a002c0148ab70c86196432a8a6524be289a014c63b003e23f401488b115a500a6005800d001e010c52c86c9003e193c48688ff14ca296c74b8ada803f003c006800b003e18ec0148aa700560e4c1c88a3313fa196c3278a5d249a2992015cacb0053007c31d800f001a002c017837500522b4c0158a9f0f162adc1fb864b144e))) (q (q (ReplayFast.packedGroup 6 0x48b45ad89011dfa1b6c45f8a77142e48bc59b8ea91cd148be3548f3f168d48b67898cf3166548a659d92258db622fa911c8af06d9487e34188b6a40f0acc15c847ca32f1aa45a386530cc2197459d8b230a2e2cda86fc72721bd3c4e7898e69232e2d5c73f8ea9164e1fa459b519784121f9c3f28b2718ba2cda789c6a9168e119c46e807d00f601fc44e88a116ae3c8459f90a71d522cdc32f8ec5232e11949038b3b24263c4c2f18a391686285c90bc6c71d05484e104889aa40f08242ed8ee2a3db262c08e4ec59d8a1aa45a3890900fa01ec02c807f064a0ca418e8b2f21da039c21b909f1e6e2cea8cbc6a9168e429c59f8ea9166e197c73f8b2700820e0c0e389090f62016c90380f1023626344f68a391e2647b45979197221a43bc1b0824916560f8c115834ea40f01043548b4700fa01ec03f8d6306e643b411982110eca098459d89b30bb619a475f4f138d522d1c4848b3f214e071c78951fd86f249b2743c32500f617742f085df1d0e279c1f081f906d60dcc1cf810ca3df17745a151ed84123b8a8cbc6a9168e242423388dd00fa01ec5978465221a2cac8a9c31d232d3c4e3548b4700fa01ec03f85e30bb62d0c59d871d0caa1b1c3b54f018bc63b8a77ecf0916a53bce408897b0f760f8c102834e9db307c41154e9b9d522cfa74ac89b1d1f17ac2f489e69cab179c44d4a29904a234a354c6a9145125964b282fe8d533c043544e1580fe01742ee85e10bbe158c65d89e69637137c58d4961802e058a354c96116761aa433d86651ce538361ff86e51185354e37184cd0be525866a98b5f1cba38344b04e0f8136026402c813d027602a40764e0d8d123c043544e0b873e22da6a9ce0d1aa6258435486891c1528a65ab889f1c1d25864b08a291d1e2d7a708c993023128a647e8ed516a525867078b2312c22d6c04f809b00fa01ec03f8e111d1e2d7c44f8b5714e63b643cc8a2916661c5c72a8b431c2a284c50b89c314ee1a849448d61027e0f8c53f8b2e9c2b190c70a8ef29d1f22847074e8b81920cea64cc5eb1931397e26087c89c1f2cfc7078b571e0247f268bca851506285c69885f3117e130468b4e519a764a12726c2090d7a226c18f8f129c1f383c6a98e009c0b0fac4604dff87fa11d24b0ce5f12c137e62b086ba92c325845ab8e0112c22d5c44f8d52995b12c444d49618d5219bc59f89611dfa3a54726496191a61bbc728420984122d6c74591531c0a2cec3cf8b4b23da2cdc2688df916ae01749038e8b1d1e08245ad8f2112c22d1c3298b53195a22b45308d9b0f72203c7228e00995b3a2c6568df916ae37fc5998e9b070e03ec5914dff9bf22d5c1048b5b1bfe38028f6ce8b00ba1e7c7029207013e02642a24e8b9d1637e45ab8e0704122d6c6fc8b570c3222745af89191aa53a2e3cf87a71fda381459d8b4b1bf22d5c44a809b013201f403d807f23de2c8c9098e8b0266227c59f839b072242cc59390ed166e47b474e4e8b9d1632b2909ccad013602641ba80fb026547be02e879f1c0a481c6fc809f0132043c3488e430d2d454e72f86a89dcf0d4c0548ac29d630acc23a4e219232235a702c8950f3e3c84710861100ba38147148df916ae227c59f8cad0152338a710c05d0f3e38147148df91c422d5a702c79f1e42225430a8b4b0c1a1e9c7024ead82c20f7a4d7ce51135e191c3208eac9c7720443dd42099bf22d5c7038e3b0412225477386329d1737e45ab80fd1c0d08263cf87a711763ac45a5863b1bf22d5c4b08897169e3fb410488110f76325c5338a79115a25ec1ba83e323da3a2a758cb4b1bf22d5c04f809d0132016c02e87e50fce2d4c59b8b270f4e1eac75891531b7e22343ea87d304fa09e429f822f240e0e8433c893c9c7737e45ab8e01117638ec8a9c05b00ba1e9c3cf884a9d631e9c8f74e3b9c762d4a757d1530b793aae50785bc9cab01f403d807f0db61b445a38735168538ee04f809d111a23ac4494df99bf23ac2711c6d1117d37e66fc8b530f62395431d8a73013e026402e87a71fda082471e8e3b24262d7c3e98b3b240e14fc59b8e4f09a22cfc3378b471d5e291436d8b5a9bf31ec472a805d1c4619fc7148df89c471ec402e92071bf32d4c3d88e55013a02643d387ab1c761f543e98df9164e388c457827c9c77027c04e805b00ba3aac71d5213912a19fc7148614a4231a2c33f80ee9cab2d4c72a8eb18f3e2d2a72ac8b1126a2d1c48e8b5f12522d6c49b889514e6395459d8611116e0dd46568f0916b62ccc4b0807d00f6016c02c807f0156035c06e8b2321da10bc0e383fb18ea3ac4906d29b08ed3956458809f013201742f7879f1696481c5a98929126a15145ad8b47166e1b6c32884d116b62d2c4b087a7169e395477d88bea40f12cc2774e859dfa2d6a729c1610d81392e64b8a79117d38a625984ea9c37027404d8e1a92c323f47148b5b1d0a2d5c53988d31d2a2d4c7148b5b1d0a2d5c4b08b5f1ca63cd47258b3ea40b12cc4fa49619c522d6c7428b571ca62d2c47e8a7300ba1ea44588fed12c22cec7278eaf167d388e02d8e71045e388a4b0c8950cfe25828fec66f0d513a167008b531c522d6c74291ef8f3e38f2714c8fd013e027402d805d117647bc5af87a70f3e212c7144d53967e1cec6a951fb8942112c21651ef91fa23fc4808b57168e1aa43378e68a3db) (ReplayFast.packedGroup 6 0x39bc8534b2b965601fc03e807b21da027404c8b2f16ae0dfc1bd8b271bce2cca597c07f00fa01ec8768e07165e2c8c1bc924b16652cbe03f807d00f643b48f78b3306ee39fc5934b2b80fe01f403d90ed1c0e2cec3548b470db62cac5ab8e9b165e386c83b8b2319b629dc4e791ef16660fec1998205246a0e7c7075235841e2d2c104863b247147be1d88e0f12aa19dc59f4cdb9c0e2cec3548b470db6490c92688bf118e2ccc5af88fd19b5386e03f807d00f643b47038b3b0d522d1c36d88bb143a285c4ea8a77248649345998b5f246a24845938e1b23de0f8c1d8912d1645493648088bea49746145a952479df2226a74dcb2b16ae01fc03e807b21da381c59d86a9168e1b6c1f888c714ee285c4e786a9168e491c328863d1d362cda923cccb040a1aa45a386db041e2d2c1049238965701fc03e807b21da381c59d86a9168e1b6c1078b4b0412242c3298b2b165e484c53b8a17139e17cc66591e98982385e10287cc9657381c59d86a9168e194c485807f00fa01ec87686db041e2d2c10488bf14ee285c44f889d167e41dc2f98b5f1646130422d91e902063dc48344077a48e01fc03e807b00ee2d5c18e90ed16562c8c7038b3b0d522d1c329890b0db622ec1078b4b0412016c02c83b707e2484c2168a77142e273c70b8333040a48e686085f29c2f01fc03e807b21da027404d809900b20dd41bd8b3306521264076836502652cae70b831d1655385e7038b3b0d522d1c48583810192491c67cc3f11c3901de194831d24721aa45a38e0716761b6c1078b4b041201f403d807f21da385c03b8b230caa03243e684c119f248e459380771646381c59d807f00fa01ec876924b225901de03f807d00f643b47038b3b0d522d1c36d88bb249a2ccc9218a77142e273c03b524d80b203b404e809b0132016c1d8813306ca0c942168498a487243c01540779c0e01640769239164e2cec087807f00fa01ec87686a9168e1b6c45d8add013a026c04c808f00b6016454b8077073e0c9485384a50266449c597842d0c7a17d41b28b3707e2432406584991aa6433c1bb8b32a473381c59d86a9168e1b6c02c809d0136026403e807b00fe38dc87680ed24862ccc1d78d5104fe09f447e8205117e29dc4e7923901920ce4925c3f1248f0c94597524380fe01f403d8e3721da381c59d86a9168e243c1fd8c7514ee273c9218375076649b45915243813a026c04c827f04fa081419c80c924732c8c1b38132a46b38dc49083af23dd38de1078b4b013a026471b4ed181c60e9c1a94e5d87f63b42703ce07246a090c1048e5ca46b2d7c703889d1cfe2d5a71bc2251c6d484e1f888c0a32f1a0c743c3b3116d381e7438b57041e2d2c1048e07242601dc193831d22b3137c8344e078bb6381a743ce870cd22cfc737cb53246a39ba81cc0bd1b2a0472743c8b71c9e2d4c7aa8e871cce2cca743cb5f1d0e0e4c5954e8796461aa45a381c712020dd41078b4b19c22cdc32f8b27008229cc65583fb14ee29f44c6895d023a43bc23b80bd165e10c43088f371d0d393e3418e0a9c5f248481c420f9c9e2d7c91c820e935f12d4800420f9c9e2d7c4d78e2f041d3c4e0f9822a9e13104446c4e3d8d0218426dfc0e30c29083e5a9820f16b534fe14f8806841f393c5af89af124a2ccc6df88fd16ae083c59187b11e12227c59f91e9232e38f48458b270a1a0e1403b88ad1a7e3c4a6dfcb57041e2c8c3f38a91a3d22c9a4d7ce4f16be2a446df46478d522d1c31d86530c8e26bc59d8b3f01c64562789c8bf04123c4c44d523d81c60d52236c5e308d948ee1fd91a723f729dc46051ef813a026c02d805923f6128a7f6c23b06d53c8600b80ec9b7f36fc5a94f138d522d1c03e807b00fe1b6c36591ef16753aa623b847d05b20bfa734c47708fa321c16c89c705fd385642c89251b83112c47a4dbf9c9e2d7c3d8809f013a224442c8dbe99b70f8c70d4b4f9236363a4f3c5e70bca279a107ce15169e083c59b8e4f16be043c3d88dc10d52082404f809900ba1f6c6c385010d2213bc2a24b4f841e2cdc7908e4f16be1aa45a3809f013a01f403d807f1c2a2d5c3308ea91cd23c4c1248243164e1f9c5a790ed1fda325c53388ad16a623f466d4fed8422393c5af809f013a1eec5a9880f1dab217c4464b4f8f6208245a78fc713cd2d3e2ef84d7169d3aa670a8b57041e2cdc75485071c0d3aa67278b5f10d208243ed4e159c9e48e45af420f841e2d4a5a7c60d1fda1852107ce4f16be082442f820f151e2c9a107d23b1daa23f47278b5f246a2d5c4928b33070e3c145348d9514ce26dc5308d3119ea1aa45a381c7122e2d6c42f865f1d520104107811b023a09840518211165648f459d92431ac23c5c5978b4f063e385464952438d522d1c0478a970dbe1b84920c94d12fe034291ec6a9168e197c9604ed59c9e3b545af523b9c9e2d7c3f28b5724732d4c91ac91d1da948b62288dda9e270dd41c4838707022c9c5998b2b08a20c747b94ea98412393c5af82331cb939a61048e4f16be39766828b529c9f39747548e69167629cc7898b330f62016402e8e4f15de48bc723922ca45f185c30885df09d5393e7898b331c8e39a459d8669167e393c5a9809f013a215c448522da07236840734aef803217845774efd8032039a754ce69167619fc7898b331c8e22c2734c6a9168e)) (q (ReplayFast.packedGroup 6 0x14ec3458046a583016454f88069a0f21e4683522592024892874c059002a43a2737c05906de1f7c73787dca57b178c361846d0d764aee0c190f0a57331144858c2aa56f24345ed4fad836e3eb2953c0590dfa1c0403552a58652005c66c839301522bca951c6f30d814a7e405880505de0a8294cc80510121ebc94bc2ed0541430e02c90c311a54a467fd8c4aa51b016427290d10f921f347e78591059a01aa93fc3af24b9440644b8895036a440293ec5a9096a158a93dc01b0aba0a8a938c10906e549b610c900aa4d3021c04592618a22497e00c810ca4af21d447d50f1835a43c292ac79711061e52897c50f0b8e44ba927c15907bd492e2818630a4870924042523983be1e6a91ac2f904f948a643288f28ef31de424f521580b2222c44483110b9a2b3c11a88da820f041c0405205836602ea900cd3b117d43ce2d090f2a3ff05747b88080a3e70af418a4a15942a28da8f7c8a11745474611e827aa38b041c0ae80baa34319bc318519d87320daa8b9c55f0ac214428adc5830ac9452e5e082111701443636186bb0306058a87bc0650e2943c60588162a1df016447b8e6f11e542f602c80111b7542e67cd8bfb0da23062853c52f0a66164a83ec91d188d418682a86c30d76060c2c48714a0ab16842bf85d4a09b10a436186bb0306163438a5009820218ca801c65523e53ffe11f836a9f2303241bc91fe9edb07940f38185008a04e278fc18b085d3c6e0da8e4c9dab11847474ec587ca2f7a74dc74d1d2b21bc4794e8f90e223d2742c059002600540088a589cff15042a1858709dd39ce40788051fd539be0d98cb09cbf084483f4e4d85e601f2723c10b0c6501f602c807c9c8701643a7901d0026004401e803b06e51d961be87649c4b0e147124a638cc2298a71fc81523a138de1948f908e1f01640bf806a8e171c2c033870e8ecb1fa43b24029804a00a2712c6611ffd386e19291a09c1f24248a54e03921243ba700c90f21ed370e48790f09b4f369485e4b1b89662c6a531c38714c51c8632287209b270ddc8304d79906e45ca670c5db1af1336e484910c9983194483e45238c8a148a5adc5b320052d5e3d38f6c96a7218c85641a1812e06825a5c9031e052d1e3d5900896871ebc8e2406390d2018a59fc66522b52cee192919c814f066c0534b378f464132599c2eb21710f363e1920483ff07fc1e6464b83e6192a591c5410b461512548c0590026004400a8a5a92ab35b432346a981624802323c059002200540098b0e841f090c5ca4209873e0e6c5c4889f1729023e06b80ba80ff01646c9407d8026330203bcc4f00bb228460a405980b22d6c1078b4b1c02370a02dc9931439016602c880f0c8e2cec03b8b2300ba2d5c02d8a9080bb017459b807b873e449a03bc08f00fe01f403d807721da1aa48fe8b46813f102c46b408f9666023c9258b56813b1b6c83f408f9666027c04e808f16b601644078cda80b701644078077049a083c5a5820900b61f2c11481f1113e2d0c59f464780ba2cdc1078b4b041235aa047cb3316a6027c04e808f1262224a03bc05d166e191c5998077074a3a944aa8b3e96bf0e34228836a80ef01dc5ab4b4380ba2cdc104824e80ef191c03b8b3294e70f8c05e835093cf1b6c7a9464793ce18ec3238db116ad191e3548b470cc2191c59149e793ce2d5c1078b4b00ba2cdc539889d16be369c5a94a739ce6279e18e820f1696017459b86a9168e29cc6708393167622cc752912711fa2cfc59181c7164e279c51c8a171d0a083c5a586a9168e082402c86db101e397c7a94b27802e087c56149e78d522d1c104807d00f601fc4f3876b0d8e3a545a149ff931a26d408d921504c101767008b5716a6023c701891d16be082453989ff16662c9c289805d11422cfc8538e071d8a226a700cb53011e027c04e8ed51c01381e25885db09d1357e195889a95bb070471f49ff95ba27fc7238d5e9c07027c04e88929abf027c04e8e029917176c44d49ff96ae322c5ad8e011e3e2b744ff4c8b80b238945a989251915346640b897099b72d4c44989251c012cbe30f88b0965701041c18264964f083c5a582090f922b760478b5293cf1aa45a3807d00f601fc38b871916863a3c7264963864a116c1b540cd863a040c1c8836e8137005c073408f841e2d2c4078835011d02660208d5f1d3d023e5ad805980b22cac0478b5714962d4a047c059165601de04e809b113a2d7c1c684511a322d4a02ccb2b1c0e2cec3548b470db6083c5a5809f01322ccc4878963165e29dc50b8d8900b22d5c32988ad113e2cfc2f984c119ee2c9c3f58e43166d01665978a7d12ba29ec51d8a71138629dc50b89630d522d1c599890f16560cbc03b8e0716761b6c45d820f1696082403e807b00b6016403f808f043e0e4c4f38b3f0c7a17d405e835108560edc44d8e8f16861c6478d876b0d42071c0e080a5019a41540a549e78412279c44d4a978cee3d52047ce37164e2ccc59d86a9168e082456e808f152e336c1f1889b1c1e0d4c1d58b230caa071c56b85f50be61dc43b5847705f60bf40638571190e0682707cb3b0d522d1c02c80bd068e02bc2fa80e90ca2449c59b4cdb96761aa45a3834f06aa0eac05e8b230caa17d2597c6a9168e2ccc4878e072451258e5958b33041e2d2c5978b57070a2c9c1128962965f2ccc71b8b270706) (ReplayFast.packedGroup 6 0x30249b786cb115a29849bbcd3111860f8c1a85177913e4dc49c0917717a211449bb5381a7064df618e87e50fd630345c4879f071e46028bbc139021a00648bb937d0b524e042885177913e45dc9c1cbe526fa4e06282937fa66a42f29bed37126f945de9b88139021a0064289917726264df647d936986d21f82989c5a30a2145de09c889f16da4dc44c883871e0a29a46ca88a322ee043405480f1063a4da49898352a6e74c146055369913e04e408680b5063a2db49b88991070e3c145348d9514c2366c054820526e60d449b48bf719923c3c6065373914645dc1c380f126270e3c1af8b8911f2010408d8c11038e4c4a9b4c89f0272043405a831d1926303c5b6937113220e1c7828a611a62366c28984670152006445183e305960d149ba90bd0b6a4da460a88f3119e246434a8610a6d33bcc4608c0d101e304411281d9862a3d8a09cc31d0722076409c936901fe4dc49ba8dbb26e60214124937b8f561f729bcc20506a54dce9b480ff02720c741c881d926ea36ec2859372a6ef23e44928c10a6eb092c230836aa6e707649b480ff1fae4dc6439887521794dbe47e88f4a6db066460853678a164d9a9b5c94311e54da60ec8391063a0dbc09c8249007a0db4231936300fd4d9e43987daa6c3012c09d4ce78f52226a3c8d01d0bca18e209cc391063a03ec1b7836d03b2118c03f846101aa227c451824310e6339c9b08895261e25540258791027204cc479877f0d191e46025813902661e44346536181aa03ec18e839106de090c00b831d1e1e2bca673c5e71a821d3431c41d999ce0e4418e889d113e305c83280cd0206092c121824923ae00f42f380d5216602ec02581af0266323c23281d902cd475e44e889f182e040c28685e50c7206dc03f8ffd8b663f5a673c391063a227444f9367182e419406681030496090c124844508b201fc6478d4126c22e645f08c251a52301c8eb8a2d0f52179485986350c722fd431d86711ffa1fac61884c112221b1c67385f2a3af03341c8831d20ca11641258d41088a090c08185e701aa42cc31a86390176012c338815523ad4d9e1c8831d08b6258c9b2c36d01fe03ec125824900fa00ec9b1c50b10e63f5a9b0c375182e2e648328385088a2f829afcb99176633dc61d535d88b623ea9adc30911194d6644a87d30c690c5e2c8892d062e127c24d8189076201ac16183dd07b23dfc0d2832d0dde059218bc591059201ac0c189f907b60b8c1958317104a0a8a92cc85324b14d5e1cb8112a6ab115447a535381be0d429a8c24306dd4d3e20c841700d54d2e9a586bca69b17746f5934b8d7605642ac806aa69311d49a3cda306654d1649b8d26a6870e7c1ce8046a68319a477a4fa788263e9a710c6ff1c414cfe33f933d873a22da8d1c79d23461e4a99dcabb26564cda99cc67f1ea9360e4878d82a66f235446987071bd10a9616082a4a66b118492b533384321f32998cd3100a94cbe10b834ea65b235c469932b907637a2994c7dd20a61f7a14dc29b00254c9e37f8042a64721d447a5317a64610842119316a64722641aa93230c06072c46c532587be06bc0b25323913203941aa5321843a423298fc409080e01aa98ec415082601aa98dc8d711a610540e553198a9225c298bc89500d640360e5900ca623245c9888abb262b104c56953139246302a988c9172189437649790dc996b25ec4088cb4a61f176c987889d182d4c3e2ed85e10bbe299444a8249261b1f74985c85f18214c2644a887311f616bc3f153078e7e4642982c92318214c0e222836aa60322846074eb185723ac2158c2b505614bfe47a88f705de16cc00852fd87aa4a5a97dc5cf0cda18d42a180fd008d4be606b8e3ca3bb30b43638c2080b301648ee516380b2458a8bcc05922f1470e02c91c2a1bb016486e50c580b243128c1c0592305002e02c800a9c1301647044de980b237a26e9c0591ba536ee02c8dba839701640e54db780b236da6d9c0591b65339602c8ce49acb01646b24dad80b236b26c2c0591b093cb602c8f2c9ab701646ad4d4180b23502647c059191d323602c8c8c991301646444c7d80b231f2009c0590025004602c8010802b016400a501d80b24072569c05915a5211602c88449ec301647b04acf80b22b3a565c05915952b1e02c8ac69e4f01647934a9380b22a4a55dc05915752ade02c8ab6929701644a54ab380b22aca557c059155d2a0602c8a80846b016411a4aab80b22aaa65ec05919792a9e02c8aa6808f0164023404980b20122658c059196101ae02c806a954701645514a9f80b22a7a54cc05915310fde1ef83d9035e0fda97bc86125eb14143f052f39142313a978c05900fa004400a8013007e1f82977c85f1a0a1f6c282807e92b70e6c4ad52ed904a2022975c0590dee1bcc03552e98bb619ac3094cc58722038c66252e7859608ba972c05904ea093c02452e383020592970c37923114b7e4918fa0a5bb01646f488d525b70b341aa50e780b200548734f3380b21d243a58f32a5b3016496c874f0e9a004296cc0590e9e1d34009901d14654b5e47a8e4d06e54b5602c8ad310914b4e44a92d18b1e164430a518180b208948d487cd0b1e46028d2c0592349331602c91cb06a63314967c2cb259b063c21552cb859e0b341ab51399c024a6c7024eaf8ece44e475752c78db63c5a962c0590a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1043d5824903d64ec45f083870cc613cc4a8843116ba2b6418e88ad14c2299c53589db136e28144ae80d10a4a149c15880f10ae226040c98459179626c4101828107920f04053816d130526c633188ad14ce26dc02081eb113a2c745ae889f182e081410f8ccd04ca30ec16b823709a226c460380791a2a16e461849818f5616fe65887dc856b1eac124838f1ae6085c0d990bd05ce4b92068c3870cc622b4535895d14d236545338a05136e2c745ae8ad9182e0cbc0208d970a4a149c08d80bd098215c40e181c718620ac4713894d12fe03440608c07261e49ba068cc8509860342158c2b105fa0992131c89d027205d45be8e55113e305c9d4850f27622f841c3850717ea198c28684f312a210c451681090bce35cc3198b990fd601044568a6714d229ac5028d95147625742928527098215c49d68c0709a23c3c61d41ed8386431a07cc04101f211d41318b2b056a07b207cc2fd1c4e015c4c08a1101f201d42df53ad8082179c58e8b5d15b2199406e8c310c2a071c8a385b90d8a046c08e876b08ee0bf417d819f02ee25c29d4ce55113a05d444f93a9182d33ae08485e70c71254672a889d02ea227c60b831d12a22e641c782431ae604249c48e6e92a322740ba889f182e39549d688a9114e229447e813916fa0c74675879f275213cc287850d0a0e2fd402093b117c224446188c49106a1f243e584c1040a087c1138525145a2b3c504810911b626ec1a2895104c133ae44e8175113e305c72a8ceb27534ea49dac5e70bca39ac51653a98c7206cc9d48c4899d705d444e8c3b113e305c72a93ad114e229447e813916fa143c9d98c0719d61bfc618891117c24ec622793b099d7227c0ba889d02722df447e88a5114e305c72a93ad18764ecc603930f0a0e143467589f5266d33ae286831d0c1a1854313866501ba30c45168911049233ac5f053b3913a227c60b850717ea010427984d10a4a28046cd8cf51c2617cc407921a9a2b4c3c68a53b180fe0c741c6844d217a0dba9d6c31d1ff60e34227844d18924eb428793af80264e729d6d3a90c720dbc2f385e52757092451653a982120da49cc93a7a7121f8a72ac89d02ea227c60b831d1caa4e9c0849389113604249c4810b0bca28b412493a1a7421f8a9d3cf710c724e962f385e51459395618e850d274a0dcc7b887d71caa28b29d2c31d021218b49c4889aa74721b443590bca74331249ccc86110c642f2548c89111120b2418a4175863a05d42318a9102160dcc3a788fb27271d3c0858463010e3dc43ec87910c72179c040537d90be23ea548c17508c6227c5488c1518224a7e42f8198952305d4231889f15222f4469281b51822464642f892511f145de2b0929e9523227c0ba846302722db4451890d22ee2a4438b81b10e821d2c58b8c0b1812071c365876b146e34c46b088c317760f8c6ba5177913e4c2a548c1751323118c47d46e7863a0e3c7b9417582720c7444f917707764644218845b08c22a449cc8b6d15722cf457e8bd117764e7c6b983870b2a21cc39f80471712264491b8c1507d605d49d0847513d634c44ed8d611c0a0abc1e1857b02de253451886e70a0a2f949be8f048dcf21cc37387e727261f6a373c73f10e61d744568f050c76196c5f28bf70dce170c7ec8fdb261e1a642da8c930ad14e8643982f91822248c2e3889082eb0fac5308a6b1a62276c4ae8d611c0a0abc1e0847508ee05d42bd82d5037a25c29cec50d0a1e004401f539b84921eac00988731f7938960c381e095234644230845b086245dc1dd8139113e2a449cc8b6d17a2302c6b98b8918224e6c42f88f30e2e4e7460a933b17ee4e7c3a48c090d8e38929cfc0150022004c532539d870e2eec9988c090e924bc29cdc387113e2eec21888ed11de3ba460a83eb1b864cc44f58c091a62276c6b083c30d8a1b6c09f92f11ea22fda9ccd19108c245dc9cc88ed11de4bc428787910c7222542f392430fc54e668bb919108c24e6c9cc88f2a737464423088f10e9a4bc2548c8fd260e4e64479874d203a466c4888a90a73332c4439885f0f224e5e008939580260072983cbd11222302a8c8c31d22ee0dcc8c8824b260e01f28c8c31d22ee0db41c78373077604e444f91910e2e092c03e88730e9a1d245b68b89181223d49c08c0b17a2228c4a18c150d9638965318e25271e4e4e3cf8c0ca3230c748bb83730496464403e53918496350431c538f8fd634844aa8be4a71b028c07c41e38832078a854cd6107861b14854533187d6370c99889eaa527063407445298a4a4a4c2945387808e150a18cc27d04f60b1418c537f90de23ea8bbd17702124dc49c393890fc6143c317937ea71742e446153898f561ea401d5387a2ee04241b4824b232636ea9c2cac301d2019411553839a623e226cbc389008222b46cb8118a60b264c53e4ccd8712010466688aca2ef227c9b8917726fa2f949828c0d0f3e4dbe3ee936d84962552982d37d17ca0c743f38b8918220e3c12192f726ea42f28bbd17726e24c142308369217a16bc3f053058272227c5b6936f17a245dc08680b5016202a49b8831d26da30549c18c0b260a23d29c1c71714c61b1436586db18122fdc3a486c10c2a324c7955381922e30429b7d17702720434054889f26e22db418e88a308a238641c68d7717124dd460a8389217a1cfc3a48b171816) (q (ReplayFast.packedGroup 6 0x2645cc82431152028c5d9889f182e301c09c90b502ea28b408480bb24e24d4409f843107360e545be8be11ff603244888c49186243745e583e521d505d644e90b5180e090c44f8c170f56093c0ba8c3b02ef086465f4175913a227c60b82430f56093c5fa88a9114e23f40518bb309a205d4078810316fa03242fb8a1d1326275408b833503760f8c2378be1072a128c1898c4882eb22743d588a9114e028c5d993511ee20e6c1ca8b7d17c203242fb8a1d13aa39ac54783351ec20f945e54139913a090c44f8c170f5203e628687de813322a445388a5014622745d9889f182e093404c80f10206042c084938916fa011c07c823306d20d84125824900fa350451681391876456460380c902ea12fc2d687da82eb130426c85f717ea28740208e108273129458e8b5d15b2084409c8d9b1b3e1ef43dd8333066e13042bc82b902ee02fc25f8e270aba321462181ef1dc60a1c5e5413991fa262c4d9826104ba010417c8bf50272301c0648117037611c42508be082733ae433385a51fb103e644e889f182e02640849389021631249cc87dc8133227444f8c170132225c85a850d0c721f7c85a850d064e225c47e835b06c6092c6e98c311222242c5f08c49189e40ac11a8adb09390266126889d113e305c05188a3013203e409c8be1076a24441b78c31049609246e98d43145904e644e889f182e04e412487ab1ee2113c22680130a1e0ad431c4139913a093404c80f916fa22a40518bb3113e305c51687a90a1a18e431a813906e6092c6e98c31189205d46718c071a4200543a38c250d8e41fc10282111f6630ea0bac89d1862242c6278c4911462acc34b4139913e227460b850d12a23f5a07cc89d113e305c859804b01f20e5c1b6836f23ae4eaa07cc8fd17c23fec4888c49186219c43198635026a1ce439e850d03b61e0c516894b1ee2004c0b680a785ce223a04cc24d113a227c60b801701760264859804b014e2f844888c310ce24ab43198635026a06c49ce81db0496059c22b9270814f0e5c09c836e8133005c12688fd113a227c60b80a3014e0264938836f035e111423f844d00224e7467587390e8630c40b3890b030603e204cc89d0146227c60b824d002e029c5be80191152229c4528bb3046604e40ba86390c664e4428387d90fae053c5fa82b11a2a301c064809919fa129e1028cbf18750ac647e88a318621a5c4858c49189e252c4458311091a2b4c46d41758496005c47e81b11ba6004461885a50b66242c6248c4f02ea098e4a5888882eb060c0c088d68273092c47e836d022606bc647939102ce374c0c181811862242c07cc8d7189d029e4518be1076a24441b6836f186206bc1258dd32721028e44e889f063a04e40ba8b7d182e029c38b8263274a028c279850f0c4618bc2868507163e35cc5fa8b990cc61fac0208389130210c40db93b100fe4e745f0836f08ae17c4618873101f223f47fd8c49056202ec59f8167180e060c0c093b311b620d461d42b1913a227c60b850717ea1fac33180dd06920364603894b2766423461d40f9913a30945e5838900821fac33180a1163a2d7456c889f1e0a29845338a6914d6276c4f089b7140a36544ae85250a4e0ac42b884a7017602f406e8d97023a301c0e184c301f1129e2b8813f02ce0f243538169094e165c7138a0b190a0a1c2a745f18cc624440e38a631e0a1b145338a69140a3654292811d098202f42f8860f180d26063178d7317320e242838bf500821fac331850d274a188c58f831d06e634941258dd317c235046188911038e06c478280bb207229a2051c89d02ea227c60b8263274a029c38b813916fa0c7419789830dce2e644c08a2d021249c431a8d250466092c6e9863b17c230c448881c70146338c6038e39002206c43a380bb184a02f436391f10be938e638b87430b6630946d286c7201e298a4c0c175113a029c3d48981036a38e47fe90bc9c73092c9d04981913a05d43d4889f182e098c9d289830dce2e64053871702722df418e832f06e618d46928233049618ec5f08dd3186224440e38fd70b6600543a38c250146338c60386c714c61dac8078a3709b2278425f85470d3d028e5be8c31038e244431d838917ea1fac0208f05199a29a45358d9512ba047408d8e39014626024d8c7471849260e44e813902ea2df444f8c17014e06dc4c1807f0e7230c433083690496323c6128243008e16941ae826312a210c438b8b1d16ba2b6418e88a30c6a3f5c3ed8a2d0f4e1e7c5798af7188630ec80780bd180e1a5c363853f0bea298c2608a1717c22914222820517960d3c1f1905c930722740ba80a704c625443f0498197ea2df47828a691476365431d8b5d15b2228c6188697038e298c2f7811d0ae605e49204951836e16cc17a8387802200545164263814e22740ba889f182e09243d582631ae61b9c31782b582da1f8a131c89d02ea1eac12480a7113e305c09c8b7d063a2e64068826317ea198c0208e6b09e6143c311862f0c520dcc1b781b700260bb41018205043e0d2461d82b5148e0efc29284c109a246b215ac7bd199213048d64263913a05d444f8c170a0e39aa0b6c5b3036e0bd400940d18fd639ac2838bf4814f22740ba889f182e04e472a93a90a1e141c5fa8263056a2e643f58175113a227c60b93a90a0e2fd409c8b7d1caa143c13182b51732) (ReplayFast.packedGroup 6 0x18ec09c850d0a0e189c85a8bf503862e643f588ad14c2367c158824b049235043eb8a2d05aa0db41da866b0252056c5e59025094e38c216ac50d216a09640d78bcb1dee02ea158c63b17662f841bd850717ea2e643f588ad14c2367c28690b50c4e228c1b78373076a09643358bcb204a38c461d81ef840a07ba0e1c89d113e305c09c850717ea143485a86270c76028c5d980eb17c20dec04c8b5d15b20934121935106e60e6c2188b7d04b22f2c1f282b108ea442c23b8c310386199460380c9066a272c4e98ced19fe0f042fb82ad05aa13344b242b187ca0dec44e89ed13d6273c6c489db1c620cd445683c30782081405e87e5027e0a0461d80bb0f3e080c51642598a1e3d8422b845925e104e6051889d176603ac5f08099113e305c09c80f1020604243128b7d2712096462d8b9884b318ec1bd889f113a305c12c8bf50fd601044568d9714d203246ca8c07023619940e38c3084b318ec1bd889d113e305c75c866d180e30c40648f91131633d46cf85f71bde3a7c2608e17187504e631d80a3113a2ecc0758be106f6026444f8c170c720ac461d813917ea19d46718b7d180e229c5cc900f04b104e644e82b11876227c60b86390c7604e44538b9882db05b44a848a7848639ac3f08c7712a20dca09cc0a3113a2ecc0758be106f602643f288ad14c2367c6cd889f182e228c1268211204a04e46648bcb0466301c1928d29076a0dba158c89f113a305c31c87170c76028c5d980eb17c20dec04c87b10f3e1e0c5cc82b1216634a43388bf5180e30c43f588ad14c2297c5348cf51a62367c4f08a3b1b2642646608c491a42422c3ed8c43109e229c454ce4d0fbd229e56c8b5d12d6294c71389950e2e2c740c98747184a1b1c78190c90d4220843fb814a8563227444f8c170c72028c07588a305611e0e3cf8c5a85631e7c3ef8e6b0fb6092c1218dd312a20ed471b8a2d20d2136426f869681d71e0c075889a8273028c44e8bb304220dfc44f8c17115a33345308b7d1b36040c6948cc9180d03ae051889d176603ac1218b9906fe09241198099056204e444f8c170f4e1ea43cf87d5188628b461d900f0212084431a863b115a29845338d9b136e1eec71d825d101e313c17c893111151e0e44e80eb048609241258099056204e4051889f182e225c19290b506ce2f2c31a86390c76374c6188d210f0626c403e4783913a2e643c1900f0fd641a426c8bf48f0722745d98b9906fe22b45308d9b19ea367c3c18c3b20d2130426f8e2b180d1e0e10887bb16060ccc4078c4f07c633ea075c099056204e407588970fbd03ae09c889d113e305c19b846f0f060e1c226886301d64e9c1b94783827221843f0446f8f561f8c430886300250cde085844f06e504e644e889f182e143c28690b502f638645cc813906e649c40858dbb1bbe28b20bdc50f089e11349d74139913a227c60b850717ea1fac0518bb306fe143485a84f30466092c6a087d71e9e2df43318f050082333453382050422281461d90c10a4903e658e8b5d0bea17dc19b833502f61b1c0148c2518761e7c7c040ed8a1a1f8a04cc89d01323122075c32904961134938409981f2026445388fd113a227c60b80a30272313c7fd890b186211bc07580ed21660e5c0ef8e8d0316128c189804a88df02f400b801902120ca423780ef00ca22943c1850725f522961ca93508f072fd46038bb3173208a467e81ef187517c622283da88df0ca408490b3072e3a349a8804a8273227407c8c07013202f445488a701462ecc44f8c1702721b140c685f501da03bc50e801902120ca485989d5066e08140f78c3b04222e641cd935083df1e7c65f4139913a03e46038099017a22a445388a511fa028c5d9889f182e04e45cc846f11b60f8c0c5833501da03bc4e889d3002e42cc64b8cff17ea496c2fb8c3b09821e7c8344139913a03e404c88fd113e305c0518243027205d40f7839b01de062c46b40f9813202f445488a511fa028c44e8bb3113e305c07c8be11ff624446248c310cca1bfc86e860d179613041f2833513a2325c2ae88db101e20d47f7455d9e4e234a07cc89d01f230c44858c491566313a237c80f106a498c61d419784860e5415a40f9913a227c60b80f9020642cc69483971d1a143402590b526a103e644f889d182e199404c88fd0146065c121839508de03e485a81ef1c320dbc00b81b3089a039c0098185031a1ce43cb41efa16a07ba237c8970f561ea40f7c36f021228b20cbc0a3113e227460b88fd013207bc33280bd115222945d98b99032e1eac3d387a90f3e28b42f88c4f0dfe234c306858f15dd065e44e80a3113e305c04c88a9114e22941588b9911fa07bc5fa8b7d21fa199405e8bb31a4211bc3ef87dd09e6065c42b8c4f0aba17c430690690f9a087495345f198763fcc931455d90ae010405e84c10c1614945008a091b36367c4c98ff5066e36a410281bb211a21ec3ce419780821d7423388bb0dfe29d4489860d17962a2c26089a30a4a28045048d9f132638d46d48197023111be125824900fa374c72342b1913a31220f7c50719c63ae408581090e7242f49c4824b0fbd026644e889f182e02645cc824303de0ac42378c4f121630c462486650626379c83c8049049e11fe671847182124e22237c2b11566312215ace6f1c310ac65f08ffb12222cfc61841ef913a))) (q (q (ReplayFast.packedGroup 6 0x424194801108c24b5a3c8c2090e9a1d3c3c889b191ea260e23092f08f2308243a7887510be40749cd801c84131e4410489828f23005c675879108c2118c9ce479199d60ca447d87d924e1082610488fb24ae070c7b881ef0c721e4444c8995807a0dca104c46108c623b49cd939d25e202143d4820906d21f8a4c1c11111ee23cc32b846108c6217c9cd8981802200724b2c3270101254608186710c6e3e844798463196122ae09f8a7e8333219c0cc47e58cce492a364c23f06e5195e2308463002905d63098fcf01cd05b611f8370827304e404c889f048605b44b2817488df1854090860c86f7140463b42ad873625420bac89f027202640ba816d17ee1334121824d08de48b45e8837b055a1e9c3d4879f181e299460686c90cae11849cf88ab0cba2f943f288ad0cc62db41cd80fb26a123c639f9236915705d404c813902da227c121922d17a209342668bf7055a1e9c607846f0f5229943cf8c0d0cae116c5dd83e508620dec9878a6114d6367c4ed895d06660cd41e18475040a02f409f82f901760d7c13b465781321b2444f837301f602a49b88b6d11f623d438b898106f6227c59e8ab907f625ec4088a7714f629f470e8a43139e362451d895d018a0ccc1098657115630444918c0b038e15cc7344657913e4c3c45687b90c763aca156c099027205b444f82ac88df026409c816d113e1eac156c243261905b612182ad01a205b43d5939b08c221d47b8846f0fc505b612182ad01a203e4230939d0fc211849ce816d10e6070c47880150c72176c52e42ad86520c9c156417584860264051889f174605d444b8329064e283428687e310ea070c3c841758146026444f8ba30486265406887ab0f5203e45068461273a260a09cc0990146227c45185ef02ea2e8c32b82431362297c3d5813901f1297e04c80a302ea090c4ca49b1814605d404c8243112e26566828bac82eb026444f817506ea0dec1c08243132a2f445b684511a3e376c4a8889713474dc43ee4995848626545b3810306de31dc2869124932b090c2288ddb1c6e0c9c63b850d1625260e675874f02d9082600a85090f2105d604c889f02ea195c9858099048605d432e889f0cae09343f087dd0a02225c3d58a650d924e7c23093751bb623d41048bd116da4dcc8fe8981a7023052364c463020a0dca32ec87325e9195e1218507049e39ac63b87e1112a03e40e186c882eb17bc04c889f114605d447e84cd0cae23d4121887503860dcc7b8837111320ca41cd88f71f42407434b8b1e8caf090c451846108c64e6c9ce87df0273118c230939b273a05b444b8138899b23f4266846108a2118c983939f10e64a3a266c8fd1a8a30420bac2430132227c0ba89810cae118c1b981050999195e0ba889f17ca2604121824d0132195c1b9836b26e2082408680190fc214442d788fa8caf227c32e8bd10cae090c04c845b17760f944c187a70f3e303c60687e509a222b45308d9b19ea34c470985f312f6304440786c51c8a30524c1c89f2619260644f82430132259644b930c92a3118c489c0ff06e1229e2b088048cbb090c04c889f08a2347c70c80b3099b4e249864175813205d4121832701a24e6c23087ab10ea1f8c1b9846f8c5e495a158c0c9176a46545ef417582ea0ca4156cc7703df143401f41c382164dc20bac2430bde026445180d101f211849ce816d02721f7a0b6cceb0e9a004209cc7a9112a090c06880f908c24e749c48b1f06de18e41cd873b0d2d03e6068837324e24dc49c480ed007503ae32d865716d10346231918c8133028c44e889f182e2b645d98b5d163a026444c85db0bc617949d28c07184a07ac12480eb06de0dcc1ba843101f2141c0bd825917ea2f845e5865707ca03445cc817507362df406483351396274c6cf8ced138633fc4f583c1078617d42fb8475055a1a6c34e84c322a10346051889d1766227c60b8099274a092444c80eb06e603e40bd8be104b22f2c1f2850717ea0dbc1ba85db180e179444a80d11d3a30ec09c88fd1ff6312441a8ce51eb2235209ccc0717ea195c4568a611b3e07bc71840f9913a227c60b93b5013103ae44e889f182e02649d28249021618b42378c488133227444f8c1702720264085810901d6092c1248d4100fa28b47fe863081d7026444e889f182e04249c481030216028c07588a301f205b4287850d217a42d41b583b516a631220b6c89d113e305c04c810b02124e249d040f982124e241b2835f1cdd026609c80a3113a2ecc0758be106f6026444f8c170c6a18cc2868507216a2fd407c836f06e610c40b681c31b3e27ac53082b1115a3c1432b865d16fa301c61884cd01ae4dec51644cd85aa2cfc0dd8c4f094f0fec23b42b18fca1f743cf8c3a8387227c44e8c17027218cc31a850d216a03e41b981b708620dbc283850f01462ecc0758be106f6026445182b1273a28b422b82e703862f2c4ed83e51c6227ac19a820508ee02f40dd82d5009209e41da42d58736012c09a42b18f56004c22b82ed179641b410141c38862004422b8bcb07ca0cd463483c281f3227444f8c17027218d42838bf50a1a42d431980a3176603ac5f0837b0132228c1258243049235046e98b99145a06dc0d88c310fd602841b680bb0cba22b41da80bd14c2035c67a8d9f01f2301a09cc0a3113a2ecc0758be106f6026444f8c171146) (ReplayFast.packedGroup 6 0x2ebc4088df0a82b19944c75413978210dc5eb5411a28613ac2c686baa81f2f2421b8bdea81b08445d8540b8616223aa04c01102c5501e00b822aa80b4f7c4618f171e99500e17682e705a149d622b832524e9500614b880aa79f06dc9e753ff91360cb41958b1e921b24346178c4b12222f7a486c90d17ba243c616490d921624345ea53c7863e4f1a9fec1b32179269e9f089a6a7f72f1c75a8baea7a317a49e853f991363f941918080a7a300642b093d0a7ef3124615890917b54f2e9e58c48a7eb1bc403553f385ce09d29f8c18d031e0d529f7c38f1cc12a069a78a80a7db3c443615165863a4592320c65b0c822db29f5cbad1d6a2f12557c91b155d4ade62292b7188d4fa61c88e60a74f0c749d353e7836606bc040832901754f961f889a79d6a269c1e053e3982a227c62553e187e20fac5ce53df978235845eb53dda69e0d42053c2f5014d4f6e9ed8c2f12122f7a9edc90312022f529ecc93721a54f5e53b8a430f7230d29eac0991e654f4e193832901094f469e486c2a79f02240d78f2b0d854f3618892e8a7972f6c4838c44a793060c0d78162a78f46941aa53c594ca228451653a58bc64e927dfc5eb1f7e00429e1c1af010217ac35e53ab99324eac35d53c1802216ac729c5eb1ca53aee1918ebaa77f17642da53bd90ee191a9ddc581095e13a29dcc09918954ede1e18bc6a76b037406d842705a201aa987c5e9261d4ece1f283c2a75f04d41af813ca75b0e1c450939ea7573cac2578084a75302645e38bdd185a2de41e190fb1c05452e8a58b9aa74f0e3457953a58e864e7485e8634a74318cc77a90bd0212142401f539b978e33e45d7538f8ef61df44475381895a14429bdc67b0cca4b929b9cbdb121e30aa9b5c22d05a14d4e3288c0aa61f17ac00e4981802a2602986c0110132439a985c31d1aed4c1e3a492fb8d764bd62f485eb01094ba6498888ea5cb02649728c4ca3af02ac8eb52e59142304a948c5e90bd6020a947cfeb11814a36033806908554a2e2ee927386564072937c6230a21498e14c8202a49f117422f80129ffb3ff4623524b9fd6311a807d00f188d490617a82ed100d48e649d888ea46f06dc0d786bea45b118c2308012a3af05fc0b15125a18231348928c4ea3a30c9c44d51ad913e30428c6cc01178a2f6c5d68c2b213e2dda8b8c45126d545969a79151871a0d3a892c90b18613ece7d98bfca18344948608c4aa24b23fc4828c2ea1d70e8c8e550c79a3e4a42860c9011859426604c8c4ca0db0ea4997503b87520d3a81ccc4f182a1c8c6174fe79fce3032815cc4918221c8c615501d8f56226a807cc49120230aa7fecc4912062f6a4f3c9e7182d3fee2ee889a93cf30c44f38c069feb304c3918c2c9fdf1b6c6154fe78e46309a7ecc8a118913ece36d8c269f4331247b0c8a118213c167828f6116d619245fd4f618c7a190c5b84f0598162fdc32a8b6c9def4c7446c4eb3a572311a757cc75117e2f3c36d8bd49cd302646224e55882a01aa71cc58709d138c6035855918f938ae8d2924e9c2f06cc0d683e09c27019c034842c9c2308441bb82609bf324ec91c4ddb8bd237e2540c22507420d5a0dfc93322ca2a020cfc1bf0ed6067c08d438780260e1a6e7c93b22e136ee2c3858d0f39365e22684a09b27108441e88d49b130c7c9454d298bba3d4479586c09a3f3f9c5ee890318993456035934f26a5333610b91d098d321a447d4c61912e0d4a629c79f18c12cfe3d388691b0d05de3cf817694d719ac53080e30c2216345698de913cb08841ab444180f227942204a6181c64ba252fc79f0fb922b60a2903a8fd7141c3f04755885214fa09cc74f0271183e75c8ce30e9e1d3485e45978e7649ca2b7c7ab0ea9133648b933a82731d3403e40a389a23bea04cc89f0146026409c8a5f17462ae459e8b8906fe133459f885f14d61c5c94a8bd118d2333447a89171246305460583fb0c1e30343ee87db049616bc9cf874b18121b2c7818a7714e229ec4e78d89138628ec6c983350d3e298445687670fd615bc2cb8eae94c3228c31d8c5318a24c3c946460f913e028c52f8ba301322cfc42f929517a204e45c484cd14d631a466688f5122e30541fd892306fe228c3f3821115d648ec4e88d9f139e204464b8a6114ee303c3de88ad1186130431d8c531b9e31443628b57261e035c3074ccd90be1184231939f0b5e1f6a634c89f0146297c5d1813917121e7c60682110fce1e9c6078a6b01322cfc42f84cd06fe31a491d87bb182a292448b89d511ea409422d8bba98d3203c4088c15122e392447a83e3086211842319349273e0be42d2888e94d7026459f885f113e297c26681391712028c5d188f31dd2249460a8bd114d61e9c3cf8c0f181a1f9c408923a94d7227c09c8a5f1712026459f885f11f61184231939f271e028c5d1935d17763ba460a83f111e624945e88431124613341bf89550fb6314c28588ad14c229ac698895d18ea11d440782f91ec52cfe44f8a5f18212c4e3cf895495df03ec1da4adb86520c9c4fb4a8b8f3e4a32534c1b1064a0f847d682c10545297e52f809894cf30ac3658c1e94c71b447814a5f84121e463a7874d0f2223bc47580f91c86225c32340f98e9e1d34506824b01f2225c19381ef0fc503e6125837301f218bc5a34a0d8652004412592708f2308243a6874f0f22)) (q (ReplayFast.packedGroup 6 0x53f2a7ccbf32a2253e2ab7c74511e551de60a947717a235845dd556d81fa00eaab5cbd51ac22efa97ec8ef25fa1b0aab4c0e11c79559e0618028aacb1bd42ee88d711a610446f4858f0b0a558ea139250aac32a7c37d8a999532235aaafc6112a8a43f4694555d87c6236a330c6610cb62feaaadc2971d5955660b080849f631a043064e3d8bba38f2715c1591f6238aa29ec5d50a79555e56f934caaab06140c38350a3cb1a048f25553958e50aaaa8c32b07bd425e0db9096aa9f0bb41ed4e7b8d7639ec35f554d851e0f62aa5c6f5157628a4469894b1e4e0604aa4cd2924a1466e00a919aa0432b1c42e9020aa8f005c07455458bba18326acc431086e35645ee554397ca1c8c5f451bb812e024c3b84d59846a0e546ac4fed864e3fb2453cc890bba229c5198829158e158497591ba9c7f4c7ca954c679c7e319c8cc55418dbe206c45f553f881a088418f834eaa7b02142b2542b8f5e53cca158012a2ef006c3d69176a8572174a15553b8f5a158456f54f9976e35845e65205865a53e490280109c570c7c715806aaa730e0c7015531941e54c2a9bc15f235e544a453cc8914661eb44534c898f5e0cac6445535865a53e2792c4391e4954ce22c845721cd54c663585bd03821db29a6d2eb269954be41385590b9613843798592a1d300448744fa78b96164a72ad52b1f4e3952a96cde911b154ae1ed83d902b20a5c035552995564d2a6ffc2fd1bfd3c4e15f8f129e4b383479244d389a6206c3dc55278816236aa92c6eb2161198e1088e3a81d703ac5b5866317c5548e9d8836caa4303749284c558d023152a8fc0fb0075547606f835698ab177462a551b83061b0a8a0d51325d64502a7ec5dd01ca53f2a8cc3f10781545e1bf838916c517c619285f0aa2b4bac7a85513a5d637aaa88d50b17e5543e2b28e52aa1b0564217550b97c61b6c5f454eba9d64c1aa84c7492451541e1e9855b0d8554162098aaaaa07116422b8012aa030cac1f082f702be004a756c32d1d5953fe7848227155553f69758614a9cf0c7c0b094e7193153ee2f486bd0d7605642aa806aa9f3058464c91af07b61b0c97593f5031e160c38a44fd89fa021268ac3a31a29439e00890e6a9ef22641f054f593f21c529fac6ed27e953ce2af885b100953c6306861501c61a52a77d1af25d553b64b789c5060153ae2ad8084a9d3156c00a50f780d243daa73c6c30b064694a72cd7507be0bb415154e3859610baa70c7a30f4a00eaa6fc5e9002a057c36154dd97ba0fec5d754db8e462fdaa6cc8990d6246baa6bd1a5063e51d2a6acc4317562d2c5ec54d3807e00ec31b54d19726311c61a8bc5175a2ddc108837d09f1533e98f83dc9ab724b46ad54c58e921d2ca624911988a30ac4888bdaa99b21d487f54cb873e5212a64c5b310ed531e5f98c05172e30e4617876516f553169918014a917522c61454c387b20b8c24d54c1a7b6313c618890f17c152fe31f864316d152f65f58bfd0cb22dcaa5dc313072a1262a5cc3b506d924164828c4d17ba24246164905a972241c4828bd4a97330c44888be0a96f0a8c17582ef0fc552d65d08211170d0c0e203828f060552ce11f82f6a96316942d9888ea56b17a43b792b5287e0052a57c91d1e8d52b67f788bea957080444d4f8586563e121e8c3d11015524e1959492a9531d2c196816124f24f02a53c1c51d51502e433892528155296729801ca947057c1f054a1865a226aa4fc5af0b661f8aa4ec32b0f56498ca4dc2470025526644d949786565252a06d40d172d5256041808501024ef27ddc93b1f7508e644c88950471524e14f83e0a9230c7c20290eaa91f2f5c4088bd8a91b0c7c44d4239802608e4931548b8db62ffaa44c15f0e6e1afa931d2630025521e2ee94270c215216a2c810c9fd3022c7f4548384960daaa40c5dd284e34a4795947f8112475aa3ecc670f7151ee18e83931cc2226c0fb8af2a8f318f45225353a6e6311a82cd05917ca4d4c5fb5477a88e30527f7cc011fde311aa3ac355069e0eac074547391321b043b78f10a467247c919547191864f845e58b9b16962ed2a37c8c327c22efc5cd8f43176951469f09451173551b607f90bca8d72f146b08bdaa8d3178c39886baa8cf2b6c44d411f86d6047c1b95465976e10dc5e6546380fa42f41b8464f8bd6193aa30c0b10075517e5e48bbf0db62ee2a2cc1b528b1517616082029feb3fd4626545b835a18e2a2cc1ad0d7d069639b86bf034a1e6295ac55f25690c0e18182d0a8af0c741c7834ea8ab0604788544f9c9a0dc2327c89906e601f4a27803c8c8319046098c030c862de2320c64117ee193c5b55453878e0f0c16e828aa8a30fec5da417d830205f2a27c899048a0dcaa26c90b1d09512e44c900b2521512681b8b44a88f302c36d8bf6a88b191c5a38b0ea88702a401d54378e6e50daa20c3a106a550fe40282ef101550f64388291100d50ee0ae808092cb0ca44b2543990d24b92a1bc6bf0f2a06940b1543591f650bc35d543384420d3aa18c7311de950be2d68f2aa85b075c7d4542b8f5e50a614d8806a847054c0ae942300d52bbe1b9836b15de00eaa13c6bb283e1b02a12c8571b21508e14a8080a84322641b9836b07223d2aa0fc1b123ad5076431830b2471506e1258372a83330b45bc86551805505e5e38c37187e2fc45ca8c4b17ba) (ReplayFast.packedGroup 6 0x3114799c9252c9e542479995bb2c75593e49288f72a1256eab26c5b70ed14cae48b8d9315564cac72251178f42445ab25d1d9073a22dc47794630d1608fc1b8836b06520432b24c1c721c5591e230963c82db0e6c0b6478f875e1e3c93f564597c245b45be4d4b926a173c6a5564397ae45b45b95623a7ee588ab20c8911e933d244454e8f88a63a3a92ec3b10d164972b1fd1b116f958e600880152c7158f648e963b90ce23d2513c011002a004c513563980262972b0ed61d182d58de1f2916d204a2d82b02c2c7111d56364949604aadf1a2c7aa54978b1617529d2cb71121e2d9a4d4cbcf121e2fea10ace2712ce32144d480c3066a0ce41bb82149cb3032c72c4f2592063c924d3c32f134d3bc62f18ef0a4e30cb4a4b4f958e8e4e9207cc46101f123460db88d0862f0c5c7ca42bb92060aea535c3a714d5478e1949270a06f103c8f142ed90d255bc3d3802d022223cc3a782ec9bb324bc6c98acf265906fe49981bf1bb208d2176c07f0fc6191c176880d2482161493e4173a06e05ca9ebcd9927ad1e3e49d878e9c5738ac03554ed8bba5632902c161240950dea449436a663243c998453d807214f289cc901227145ae33d916aa9cb0254a765497912e525aa61c44729854e8618f94e494d3176c9d040f990ea03e2468c08714d10c5e4688316a5bb01a496e4e438e9a390a8d5c31f235542463d09090aa371d24a8d44fda5ea13f2a40c60b29014f0e0db93c28c9f17a432752638656498a27dc65909f556e600d817685ab0b5409b4a6b8bb629aa7c8c6551f214af63a292bca42b24ec90a4c8f8496323aab4c6f72ad140860329020aa2321c4a8855a18e8256829e6c83d279950c63329430a7834f0464c53d1a7a2376a836c32120d94be62f092f89cdb1eac73650798ce241e24a8c73b12a14b562c892d4a4db1e94936408f8bc2023a951c5dd2545478e18e91e29a83092c6a04c8d8f5e3232aa2c7a52b71515637a9544a8972254a25530b871a4c2a937c5af24dd49ee045927a9af31e7c6bc43cf879e51527a5c62b1e95232625788c8a2c70b3c8b156358126025423e50bf905642fa392c72503821daab19c4631cb558c617f8478a9e7208ca79562f814a514ab16d46517d22f345cf909f16d158ae5f48bcd173e336c5b456078f4220ac3e496070f9558a644a85e9197d589eafc86bcac4b1614423562398922f145ed84372319575eaeb8bb2ac4330d45d68b7717de1d945c955ebabd630eab0fc8931f6e1742b0ecbd11212302ab0dcba7173a24245d9561997f6240460356179ac24a6c70056158bc618cc3d0882311361f2c05981f529a557de6038be1176657dc62756138b0a1f22a2bc22528ad460e10f9182ac2316343e4560f8d1248228f4c0c90c86285c4e78e3323d20ceab06c6891c15582e9dd9114ac13087c65f5607a77650fea1f864b101558161d988b2ac070eac89356018766449a819c9390d1240ca3c7c31304fa09fc0f892e7045e128c166878eabff0e74a6855fd97c257d45d955a7abf20d441a9928d2b4d57ee165806a9de30c742f585e91de2571456155f9815605fc0744c9f993e0d42afbcc312beb47f45be55f3979a2d9c06490a4abe316442c48892abdf1b14aeacb93178a2eb45ed95a506ee5752af6c0190bd656d436155eb97662fd45cc876516f957a65eb8bc1175230ec5fe8c2716e6579e21b909e834b24ac3778e6511a637a42c2858b034a564aaf2d2371cf54cae99588d6abc71ee4af0cc0109a22fbaaefcbc9180a313c6178b7b17be2ec4aeed40f213d576e53b898d2b595646ac88b7aabb3164442655d7980e305c50d8b7cabab30446008a1b16ed574e04080850106396a29ec03f010a14f232bc31d113656a425e86572576358aae8c1831e212c9e1908b26ab9f510c57955cd89a22fd2ae5c2c5058e0d52abec0112af957264908d7e9cc7081473151b786fa46daae3c6892079000e2688351069e02f41028002ab8b07c401e55c391422e22779cd9b1a623bcaae0d47d258d56fe16282cb093d36b62ee86f51b5956f665190e6a5771aec95d86c2aacf032cab355bb88a6115487355b9908208743e755b7979e2e7474f8b66ab6b16b42b255b3839623643e782cb084956c661481c716e956be11293eeab5b30ac6008bdb175a3e445bb55ab9ede2362ad4c0890032156c0b186c2ab4f0b2c0c0806aab4b2f6c1f28bacab4716c42d684bf010956864939082ab3f0afc64150918dee4bac6db9091057e201aacec55f15bd45c68b888faab37157c58555998cae118c9cb55978742085c1ab53dd87424f72742c45308aa3a12acac015272d564e03385911cf556466028c1523622ec2aa5c9172a95563e22f80812a6b17aca9a54f38f4253caac6c22725d653c2ac5c5830d8552a642c88232951331618e8cc4ab1337ac92881af23ad5606ac08deaa9531e8492088070c961f3a453cf3310ce117445394a92b0f0cb4a77551b8abe5614a8d8c7aaaaf157caab5585958e53caac1c6950c2556068eb9250aaff2fdc60592c7182955f6009801513f553be35694eeaaf700642b25579a4a22bcc1a9821b25d5522ea458c409cb7502400a8e5aaaef118447a557597ae38145e05573a80a517c7d9948b102238145e792c717a955c60ee8798aa2311746448082a7c34f8446052b58f5a158495a54fd80ca)))) (q (q (q (ReplayFast.packedGroup 6 0x322404243d187a254d4b1483d12a6a08e4b309653195222a4b6e850124e2525444d94a30d6249ac43b48a9aa6a522402f8015002600fc4544ca984720f44b3096532a6a4e5465496d30a2132a6b699271292a226ca9486b1195221da9cad5352912017c00a9394acc30f44a9a893f2d125b6445996dd0a0249c4a4a889b294621dca2594f72cc205641ec834529c55b763ef87db05e621dab6cd6d90a2212d42f486baadb3175c1e882392d12210ca9a96cf2da717a477156cfa4e25254276889b2a5221dca7b96612896056435c83d90b2657eab44d5352912376c454803f2cf732244368012915322a4a2253958a225114436939487a30f44b33c7a7194a1be47709628994b3264b1443d1adb63df411c8c9907a2329444c85e9292a528c43b966128960f6420991cf0461528e3ee824703f2528c97852a99ed6092495455298fc651140fc94a2a5533dc41b58877073e4aa297dc6f9263a2aac37d8a9f052e59ea72ac8b70a6a09f2652c89b0d761af497d927087a3329444c8e551062156446c83d10d7d329644d9529194a20cc46c4f7d873a3df2b14c7ab2c171ea400e5561953e0f5a97dc4b502be193e3ef8e4d0fb508e63cf8f010f3e08e449f95350c9e4eac97d82492d9d193e11c893f25f6428432754d78f3e535c10f94948c9f54d43cf864f1ed6021ca448876a5f722c455a868e96271e7c28896d9197d08e63cf82390112022c9d594ff2ac2141458985a725f65b6c9628c9909c65b3c98e8f8ca5f71e7cb43823d25f555863cf96db277953fe2d685a90fb54ef664c86bb0bd25714b1453ab8fba16c43ef42398f3e582c11c93bd29fe4eaa9dec79f277a2aaca8294d909b249c444d53bdac2605640e587c92d1223629d5d561105642fcb6988cf157e599c40542398f3e5a1cb69961302be05649de81cb04721f24b5293aaada720ac87c87c92d13138c98e560b8f3e5b4cb6e968929fe582ab6ec79f2db72aaca6c8ee2ad131e7c64c961302b2072c3e587c92d124e04b6cd5c50fbd584e35f8f2f0b02584ab05c82b217e582c3e456d38f3e56e4b438c992da653ec4209688ada7144401e87dead7f1b0c0b083d32da6226a4c0c45d249e26027ffcfff217a5afab07c9352c1d3ffe1ce8ffeadaf16a429d550d80d21bb49a55501865654041ec83e1058e5432b6aca430f7108e6043808b2522086411c56d38f461e9404256d1acde5a02b67c4fd09b20212b66c737291136be1968dae8913171c3998891062212249fa8798ad971ccc39b957c8f1f24d43c7960f009158e66028c3917e62ec45cb84fb16f555f67a090e92afa289cb1c84fb21d95b2618a82bd058e0f62b63c2cd045d5b169fa94faa9ef5984a7b86bcad87021c04582ef1c9a0f841ec827902b2538ab60c01b20d1598664c8299051e53ec041464faa6a2654086864e8eff24e466b844507321dfc250966105ca518ab5fc325073a596403f836cad7b012413f56bbaa0a1f242c2806aad734fd49a54995ad4a0c9477187a329c22652a82c7cd059a1f22a44ce6502be54d4a4980809ccb021c044965683c324ac3778e652a0a027c20a931d0b16329c3cc879329121a240f056b7889623dab28c0892ca12d365e283f117592c36064833895932b245868b4d12e15ad65628b09169225c2b59c59110915ac601f803b0c715abe1d789acad5b0224043815f0102537c1518583299d0c5e4968317013d59fe081839f2cfe4192b55c46528c55aa6184823f04f95a9e44b8372a58f1b6c96356a58f4a357aaa7d54f07bd5a8e449888905d20c52b50c9292a0a431437d894a975720445d554d5821642f2a45c8c31182522c4088fb2a58f535496396a117ad57ceaf98bd6a20f0cac88356a1917e2d2ca6a881117515a7e49491d8ad3b5a745f1865516d15a76328865f16d55a6e1d98114ad33150c2a085870ba95a5e5df8bfb17aa2dc45d383e522d95a567018b62ac5b58b45db569399b201fc6b1569180fa0c62af5cc072bd630c2b47ca3b13a55a3615183dca2b71b0c8ad86bc9f0f0e747c345d98d7616d437c85d8ad1715042598e7e9f2b1d0c3a380131f293ffe19284571ffd0b7e16f8f90ad131f2446c84dd26395a1e37d8aab0396088c3e55685859608c2afad5f517c15a0e174827cad030b3c2174d238206348ab10d62118555586ab09504acff01fc1b7567d807600f41b7567bacce5002b3ccb991cbe2df2b3bc3b10d1d59d61d89126ace711640828d62aab73c4c11582cb1d5938ae2088e2b2ab600f401d8cd89c572aac78488311c55563e3a5958eace320dc7bb566f80ce59baa6bc7cb0f9a163ca6b966f80ca2122b36c065044e2a9ab35c3a9230159a618f91a523860d4411380df00d553fe3d0882b29fe1f2ab33c6b307b9599682c807b1e093c7603e90bd064a3c7297ec80d25ea4bf2b31d1af054557d6afa8c4eacc30c941b5565f80f62fd2b2ec8a116f9596e3a5845f11ed44fe89f802aacb30c9473b550591a6541446a551188be596293cd511065a058493c565982be524c043874b2b1e595e2b094deaa2321c414e95110f5a158440656558e924acc2af886f19764bd498386c321ee57641ea8808aca743dcaec4fad865a3eb48d78f1f01755946043815f0d7a1b0c2c18fc321ee1c541ef818d240a59442b2801b054559462b0829f0101593e34288b6ac77) (ReplayFast.packedGroup 6 0x6c1e785e304e624e4b6e882f91621a14288427386060cac11c8273105e5274043815f10ee0f7c0fc87dc905f0cac0f881f30fba0f4c1ec4273879e027c2f18303003608e4b6e85110d0a22dc00b81e1105e09cc8d2840f068a45e437685c9293a50dc795854484e7006cb6e8511002e09ccb42949d010e21dc7b54273865608f43ee887705d2402c1e982732d8520be04f86850036005c0f094d72da21f2c3e4821d29c614ac9fa81870f290f3e93983038472027c0f08d5f2dba0c5c0f7803f0d7212b425a85010d8a4fd4a6f86c3010e16fc181809f27ea0a3c7608087079e0dcc1b5839f24d10c0e147948d05ca0904834924b108608b46cc82d106060f8c7fe8c47118629dc52195e3186908e604f823903c2540ca44967a8473027c0f08d5f2a1a5ae441796cd089208e2417c5bf2a6a22a41e8882f0ac200544368b0a8473027c0f08d5f2a1a5234b5c8065064a08e42df88a92d0254aa11cc4592d99027e11c96a1013e22543d587a709fa058464c83170d8643dc0458551214d13f644a84fd1a210c5e0b08ca91931027e18b94cb013d3e767ce8c049e5f3f0c7978fc180ce3f027cecc2f0c7a305218bc2391abe027c43094ff0fb61b0c2859558813f027c22c85be847308e40458317112a1ea43d587a7010a058464c86c30b063e74902d0f7214f1c54151818f1d593e7611c8317112a1eac3d4808502c21b0c2d485ad20aa1e7c64c8dc70b061b1444b809f15564c7475682bf1dd71f841b4835d048602ec1a788b7258a02f431d8d99180217d450c8c9717de2eb461a8cc904222e4a770c55f10d632ea18bc317299608e2652c5ad0b5239b218bc09f04724bd418b889b2a0e021211cc239112a1e9cb148ca502c232a6ac58ee08473027ca8182388d6314d413c4239813e08e422485be847308e404f85bf0d625b746548d5f8bd217ac1e84ca982be5234b2886c3096a49c2358c15f1cca02042f586b08b7f193c03f85be8d63523435e86c31f86160c2b0871507a20634196954f240908e6b33823887a70bd443b4239813e08e41958f811f4108e611c83178bd6528211cc3d10bd2226c35c83d30df61b0cab086b0813f027cb5095351952178c27e8d2124e60c5c11c4ca9813e5a84a9a8d11195221849d587db0a16490a688c7a90f564f12654d18519510c5e49b96a12a6a0c5c1e885e90d7243dcb56864f002a140418588632c8132a6b5082390656377ca51801310ae057c8d783db07c207e46548067031e3cba654d153085d08e6b509535062e0f442f486b9047212d4a6f86c310c605643ee871505ca16442c4888c8d731aec35e815f0c9e176625a803e862f54d4a4488a910ae2b1c3238b0f02b24a446884239ad4243dc3ef87db007a218c72685e90546057ca468fc307b9027e11c8317013e54d4b148f00813f08e418b95352c52027c2ec86b92da632a49d5801b1b8e0c5c7c6823d263e16246af8e3f8a0a4b126afd00f1abd32a6b1492f5292a4134637c50b18dd1ae604590f727561ae4b5987cb0f9207c42c682a329e91ae64358c89209e142c58745d984720c5ca9a85d90d720cac00d96dd2552144235cc5d904720c5ca9a809f21ee5acc35c86c5292a5ab42f48015291a492c80796dd0a0231249808c47186a3c5c5f78a77148608bc4018d9927ae38ec26894b490070ebc120830704ed1ae63e587c92dba12b42c69271007e4c7c7ce45d9813e08e418b85d92ca622a22ecc317115220b46db8e3f02b227e444c88030d850c5e18b8593925a354204fc239193232942ec8ca92d12525493886b929fe027c282926a813f027c42184ed0b25357e6238c3524960f8ca4595e127ad164e9d58f8d263e164c2d385a30fb51ae6b448c99275653fcae28f8d277a1f34271931e8bb308e404f8c990bb222642f48d5f292a3bac42192fb2dba528c3ec887705d2512c17794f707b21ae4202931f080e429c11883af04f94bee11c809f1abe3bac42185d90bd232642eb85112d9d3bae2ec85e91932357ca4a889925522c4a6afc5d90472027c64c94892cf617a41e845d999321aec2ec94990d6312d4b6e45d9847232646ed934b080e3e141e8c03d007e1f7a04fc92d013d08e611c83d10bc61ac42ec95352ca6413427e8eeb1f6a357a775c3d10bc61764a9a84fd0472413435896531dd6357e6af90f7292a07bc25f85830e2a52dc4fc4eebaa6a178ca44805f002a004cb5845d987a21ac42f182390df24c7497d850f0c6218e43398eeb09fa176297dc6f90bc64bec3d38ee109f94bee37c92fb1f023b8419581ef2db91ac62f18c991dc613f63d487ab2d610f461e884fd112e1ea43d5808502c254d464c91af155513f61e8808b011208e4358850512aa169cb3094d92a6a13f400d8fc91b8e4b1227ed2f5209a13f2a6cd6db2cc11ac61e882392cc25b4c2ec9535186a5364285803f24e2407435883db07c23f0cb6cc1f922a5536611c85d92da64fdc623953501160224a6c85e929d2413425f54d9a4e2021444d86b107b60f841f1828103f21f8c4278cb518791766b69808b01121be455584f129b2226c195832d24e2568c28594e90bb15b4e7da92fb2ca559861e896612d13022c04485e929d21aeab30c3d1193254a604294cb84924eaa9cacc0717ea2ecc5cc8b7d09f630ea935c2491cda3dc41b585ad299532a664c886b1bb6)) (q (ReplayFast.packedGroup 6 0x58ca0bac5dd203a08b4a2a860d0c2605d437990fd065202a415487490e9600448cec46128350aa600c919d0bba456caf6808b195e0aa418d8843276943661c9839f08b60c9486c88af23d6596ca508f1ca1b31774a2a860d02ea53bca9a46578bba407490f80490cae1e7c787911307a222cc26f906927ae50da32bc5dd243e407432b9143116e181469486bb0ede4c1c35493811166193c47790448caf177490f94990092195c3a4874b116623bc475946304964364a4154a188c24c8a32bc5dd203a467499a88b3122a2474421949d0636528418e94fd15ee195cb3e54a1884e4dac8a0501d864e40729b5c2a926d55226a44910ca93b090c18c549988b63b8c19287ab06da4dd43548e90a91353a4652953ca89f118447d544b86ee2d82a1bd141044609fc16487d0a28317748a053d78e921d2c4779463047e0dc41b583291fbd4f163a4874b00294ef62569410a72f17743a4886f0abe555c36187ad2ab14e16b488e4d2d054d2e06b8612a61f1a0c1d588b6a60319fc67852ffa28620241e6d143079a2032005c00b28a94bee2ee86f52aca235c0058e810c294676490919d23d71d24029519da3d64bfc44b92a91242004422988f51c9a46728f5d2a91242177497d874923d623cc2d6910ca5ff4bfc2ee91d0a5ff444c95485dd25f61d24042855b23d6443297dce2f25522484ae4845107321d1447a8fdf289d4aa6490874b210549c6191889aa15b21b4856526b90d6566a934c5110c9d490e65f9069045201a4274520584860e747378f72a2f353fc25a864e98ff090c1ce87dd07a2357c3ef8cb1096a0dc463f92ba9e5f4e145794c7f91661df445b49a390da203211cc09f047202243a5845f02be596c8f58c69246624544c0832b07b60f84b6c8f2e9303057c22f874b010e0224ac78e910bd20c7c35e8f2f21ee5a3211cc09f04722474a5795090913217c9784239813e31fc11c832508b6268c244801902c226046d783db0e924bfc78e891526ea49e41c98eea9347116c3d58f710492268a244c09f09121d2478e88750106395612587a90fb931fe04f8921089647ac99194c50e924e5a5a3c01b0026144443a8b4694b70ea472a4a598f560cac009924f10ea528a51ec875010614047eb49fdaaaa07924c0c09f0d6e005c2f581611932004436188730abe154478c92048d6f117492b4489813e582c1e893670b7e495c00a4239813e247c39a923300a6260204fc09f04721ea43d587a70912057c0db91a089131adc8c284890d6e5a8411c87a70f561ea444b809f18fe1d0cb3f89fd0022115c50649fd8f561ea49c48a3d007a29740418a5b14b227f466c91fd21d931fe3ac8fe918fe16bc2d285b302c24f043f08e9121ee090c18a92750eff458c44644898d6e08e43cf87a9013e1cc439989350efe58347ff8d6f09125b2c28888631f87092c3f04eeb9f823f0ca874ca78f3e225428386732d1618d445b8125824a011a35bc2390f4e1eac3d488970d6e11141cc94832cfa058474848cf95563f0a3bdcca71ca51ade11c87ab0f52225c44a809f0ef61adc3e985af007e4bc43ac81610c5e188caa780bb116e0d1c0c5967f01dd1ade3bd82390f3e1e9c3d587a9112e225404f86b7011616942d980850fc205849e08e910d8a371c121835d2ab622cc49f88cf1dd51dee11c87a70f561ea404f87310e66122428886b78d6e01fc1e987e08d6f1adc97887e101060bac6d746b7a9920bbc6d780828913027c11c877b09121ccc3cf87a70f561ea444b8685116222dc49586b70fa600fc97881611ca6553c7f885650a8a45e47e046b78a8614ec01c84291ca508e635b9185047146860438081065a3a42853d677116538c66ef801289e316342784d11857a0a8a35bc09f0472078435b8ddf002606dc0da8f7099df203c84646b7813e08e40f096a11abe523435b8857211609cc71881591a221cdc6774d118b7e344497846b7813e08e446881e10b7e1adc1e880110ee636ba35bc1e1003200547d68863195224d43bd8890847308e404f8ee311321adc85391a1010e06dc1f0949303f221dc3ee51a180260a642df83e0a14f4c3c7714fad8eb207bc3274cef836e3eb41e885610ede3f0c6774fad836a06dc7d64e91acc60f82688c86d053a20346d78561007d32a617482e50fb91dee3bd878111611dce17582ef0fb912263b98e908473027c0f0c5af0b661f6a04fc09f03c208e444a87a90f561e9c3cf8ca9126a22c434286891a225abc5258489062e020c040957c8913021443084892a69344649a88b10cde22cc3d387ab0f52225468883172789344649a81e10116021443085c72a6a2a441ae835f2cb132a611c87a70f561ea444a8ca9062e0072654c09f03c208e43d587a9112a02140b0953519321b0c2d685a90fc20d744598787116d20be6548bac847320bca65823899533004585cc3516ee2e4c27d8bee9153143c8d0482f84724bd477143cfa97e17ca181cc072c7e305a11cc09f047224d418183cf0036377c009815f22b6178c45886850d73144473543cf813e08e41818d5f062e0f44b6286b9079e537c25a882e879f24d418283cf1b8920be417864f02be0c9422c83da905f08e46af809f06060c5c35c83d12d8a24d4163916311260f3e3c288b0860724d442b908b04e65ae4b6285e3105d09ce14b8829100d08e604f82390606) (ReplayFast.packedGroup 6 0x376c35d86bd0ab2054c5639422a49f177435e90fd24a145a68a184eb1012161c8b44eed9dda20228b4c2e3111943ee5d793b721f63f1278ec45b1e394246187822104fd3c76192935d235e219c432815f1e393f0e02581329e232494b5b4e55ab1223ea704c1cb00d6236416587ca998b51348cd4aaf861e09fc166888c874f0e9c8c0416d88c205b24c1cf6f22d11ab670488d6800b1ab43a2800518d2260c9e88cc51caa2abca5486052c293956356800505da33143d385dd2a36248c3a28c6913064f4443494111caa1bdc97586f3158e17444038eed857a223272ad58918d1331635680050e8a2abc3758cc4955f31a43d385dd18f61af40d785be930721a43d387450d6e555c64e92f0800b1ab43a285dd13061e7c002885f1f06348486c85be800b260c3cf86ad0e8a17740028aaf1caa4bac37a93c92a0a4aec30286329cab1e7c2ee889b0d761af4a179437016e56040f7945a955f1e7c2ee889b0e8a5a9419696b109be5262002c9830d5a00143a28aaf1caa1bd4a524e559f061e7c2ee889b0e8a1aec35e928f035e02dc77692f0955f001455749838d5a1d142ee853d10be43643568e550a7a217c7c18f110de617744c18f158e8a022c2878ceb29113c4629e8e550d5a217c7c187450bba1aec8a195889cab1ab43a294a29b5b05748ad4aaf8e8a1adc0ba85dd193a3c8c97886f5296d00163a285dd282a0014a1880b1035a143c2868cbd007e518c9278f828d5b177455786ad0dd61cd40028c7b1bb631a40d7851100fe018a356caaf10d21e9c6d692790d5a1bdc8488cc52b0a4e043ed46ad955e1ab493c8c6927a221a43d385dd18f62c6a6d6caaf10d21e9c35685dd1caa31a49e894111b5a546c58d4dad98d25624662c86911e631a43d3817525d61bd4ace8fc3128611543234aaf8bba3954662879f11363c5455786eb1b5a4f2435d4aaf955e33143cf85dd1136395435693c90d761b0c37b92eb1e22541426f8964a7931e7ca7f8f2b0f9259bcb5d4aaf998a1e7c72a86ad02ea177437a8aaf0d76505ca7f8f2a998b395435681750bba331437586bb2286562447b93bd924639a2662ce5502ea177466293bd282253347eb4cc5998a217c29e4cc5a9ae1bd437981751caa1ab42ee88fb0a7a43649e49397198a1184a4492f0a793177472a90d929b24f2286cc08921b1536647d846104864bc42d487e0a793395447d86ad02ea177495d86c3279206bc8eb80b726a20e6cac154d782ea395435685dd0d76450cac488fb299b217c73454c58f521eac04054bf9dd239a2a52c17522e150de00d81f52b6a16143e754178bba1af4a78958102a656ca947c5dd0d76022c0438f2b2b01331666280dd2b053f0e43a925711e6114c4a14f4da49634c45268c47251e3d3465b95749b5b24646d64e558a7a1d2c3a4885f25e239542888fc2a7af2494809539781323ccca0b4adf90ea09043ee8adf0fc149e63a4874b168e1e7c9cb84df286d1ab693c86aca6cf1d243a5864698df1ea4637801494b31174ac3808286570cac4fb46ad8bba1ab47a2914326ce1d243a58a591c624e0442f864f25e23f5c714808302c24a8a7a2c79f09be5a947a2889aa6cf1adca08914326cd296635687490e963fc452c93810c9e1ea43cf93d729491ab635694a2a96f1aec64c8eeca9471adc9ae845b064a21cca9b8f1ca93317743cf96a50f92541444d92d529f63d1619683d09ddb53fc3d594ea83a7074c77646ad82ea17743a4874b0e6a14f442f8f4525e223bc35692510c1a1a54192824b023d1dfe61f8c371022312a356d2eb0de61ab414783050ba21dfc1ee53978e6a1d2c3a481750f3e54143e694370c9e53b411493c5197a090452f453d82ea39a218bc099185905d60ba85dd15c60c5c3d3886919260d6c3ee431782ea2b8c18b853d10e619741ae88fa8a7b0c5c0ba85dd0cfe22c499c891f15c64e5c26b915b0a7a057499a80108a7b19fc2ee901d0a790c5e0ba867f1162245499c8317123e1d2433f85dd15c62a2c45888fd272e520430886c5267e36c41cf94d0a72f19fc2ee860d0de617549a18544862f05d433f88b1123e4ce42ee927324f24e5c18b887326b90c5e2ee83170a7b14f426b8039007e5a6229ec5dd0c1a1bcc29e85d50a0214ea9cbd2790bba49cc0ba867f11621d243a588ef11d64bc451e832d02c253bc694860c82eb17740ba874519864d04287850d272e518c3d38c691ece16faa31d2bb0aca456c03390f0a72f1d149a0850d0a1e19a42ee927324f20c5c58f52798bba324c43487a7220e49e41969397161e4f14b2b54378e921d2c93453678f524d9ca6f53d78de638a432753c784821f828fbc1c508ed3d167a292f0a2b30c7c9e3840d057e0f7a86cc8fb035e456c3619001896a3f5a58dc5110fb52b7e3d485108caf247445942a990be32ba0bac5dd203a05d43d388691926444c7718b0f0ac2400456f8ed52c8e4bac48a8b1b2ac505d62ee901d0cae0e741c981750f3e444c8ac83d082eb195c2ee817522860aa486c87490e964e048fb80670de64a8ca439409115e52828fbc4eb1c5253349e250d9a77a50443d491f711350aa68a185dd203a3b8c3d48e2928221bcc3a4874b1ca6020c78e417587260e741cf85dd203a43640ba88af23d65284154874b278a00449dac48900390aa6a5091eb0bba450447b806900ca))) (q (q (ReplayFast.packedGroup 6 0xa3697586ab204107960ba93d4815b14f4002808f2a5e216414682d12ad214f40478859000a54bc14682d12a9602b421381e509ae1d2c0f3845285a32b1c0358291860a222a146c53d2a9602b4213800503ca135c3a5808f051a0a440f382d108a7114c58742d1800a14f426b829102ea54bc42c85dd158e01aca159017287a020c308889701521b22148d2f92ad2554c041428daa5e2214182942b00d6020cab481e708a507960ba853d011e079497586ab20424f520f2c17527aa079476a808e83cb05d49ea88ef0a7a552c05684270e960014047952f10b207941468ac700d650ac148943d05a21e84a52822c88a7055c87a428d811e02b429e88590bba1854a1380db0ac2377404141e58bba2214182942b256a01ac04180db0c2902b60ba853d011e0264453408f8a7a02b442f808e82c700646d6408f811e14f4aa5817526962432056c53d2a9605d4047890d0e921d2c79980ad10ce3312056c74b0e9214f4aa58175121a23f479988f508a63312047c08f015a14f40f286f725d61bcc0b1860b051a0c7496d95cb10be14f400285dd289e23ec44693cf0b8a396a0b1c1e525d61bdc047853d02c621149b341638a72023c0f280ad0a7a217c18e86f30dee14f400285dd289e23ec2318e5b02c6037432e90fb06ba55e20b1c6f70bba56a42e28c550de64bac88681632ba65134358821b0a7e181c9f780468a73079497580ad051b3c7429e4245858a22320f2c08f015a079412294810bba1af400291e50d763cac3f286a90b5250bc2728e6d1ae61974a1a831d06ba2bca122c5dd015a1aec0f2942f26b9079629e885f015a395405685dd296e177435e815f11f61174978408f815a001429e954b0bba091427284e1011e362c49281e5051a1aec36186f725d60c446c09409279e23da146c925285e3cac2e28d8111120c4442541e59e2214f2047c53d10be251c0ba853d2a9602b414686c5011e494447d408f848a0a3430286f7128e520400284e109ae02b42ee88fb279e079423093af1cb614bc29c93d30b6a1acc32e948906d2023a146c245128e14f4aa5800502ea02b42ee86bb0d7a3cac09f87e5051a50d421893e301322964616428d800a09144a394811c790916056853d0bba0a344a38245124a4d2c432935b0dee1bcc8418e5aa6b714f42ee86bd232206bcac0534b8a7a401e49288f29b5b36b472d4245815a14f49be8947048a1b1480381750a7a552c928c431013230b45d78bc718962f745bc93fb2536442a87dc2430cb9401e0028681048a1bcc37b8947051a02b429e85dd200e396c231937ca00f1714282853a9f6306bc75dd44d0d8529665ee94dd21f62de24a3c0ad0a7a3c4429e80ad128e3c749754947851a02b429e954b0bba1aec35e815f29d2251cada85ad00d23f0400982a31675251e056935c8d631714b6b428d8a7a02b4433944e848b02b47d88004815b001429e82450e921d2c00880ad10ce3fc414686b109c234a4729948702ae01ac1828ebb202d0a3612287490e960044056828d0d6314f49758305000a219c230824b0fc20bdc29582c311190a3629e87490e9609140088867200e1d243a58245002200140568d29016202dc0ba92f90d9102b612280ad051a0c8ca9080dd25d64b6c9b3428d82ea1d142ee8005048a02b49a58b170a7a1d243a5801110ce006400b87172a960a3436286f725d6296442283050d622232146c53d000a219c00c80170bba0a3492880db284e21142b287d100d2172c9ad8228815b14f43a4874b048a004443380050bba02b4191952101ba4bac30992db060a092c4a38ce8815b14f43a4874b048a0044433900701591ac62db8099185a2ebc5e39129189502b629e87490e96091400880ad25d60c1400b801910ce00140ba85dd26960ca423086c926ea092c6749443076a0bdc3098a6f0d611b2623086c8928f14c444640ad848a1d243a5801124a202a4056919c851b006429e954b000a0584729832d08ba0f6c2b285cb0b0a502c7e0424582ea4f54002894709ae0a3429e88670106091400284d701061d142ee91e52999251e3a587490a7a251c9e2807d002600fc6745367844e1f424a3c0050a7a17749b3828d24a2001462a87451fbe17744a394271e1652e425e8082928f117418f836d06e60d1c17583d8851b05d49ea8005128e135c29e886701065054122d2eb060a0a34230824505ed505629e8867200e251c00284d701061d14a0a94cd9fbe52e62308245064e0dcaa0ac947000a135c0418ff10d02521c29e88670e92552c22e8299048a54024a3c17527aa1774002853d128e4d9e35593d126cd401e49290068d931b24a5c5367a82e34141238082928f1d2400285dd128e5054928817f0d82159425e84b526cd52ce1bc8cf8a94b0c24a5953678a7a219c3ed4ebb859e0b3475d47e78fce2e4a57dc7490e96004443880050bba1e9c6498afb015a4d9c3084e41977e2d947208bb4a6cf14b43ed4b0f8f4e21a49b38ddd161d4b6e8b192daa6971a049a554a38112157c88646c988c21b22a4cc0ad13ed516e3cf9504a89b16a425a915aa49f019c2aa808102c53ec62ee8fb1249d50de22e954ca8631e7c44d4b4d969a311a6eed3d11bb9508ea968de925b515c62bb85710ecd505e28084bea82b019c2708946a7a31ea43d58082928f1774306894724a14a3ea8890e6a4f3) (ReplayFast.packedGroup 6 0x1ace0298647891256522dac66108da0f5400286b1011e247447685b512aa4bc444a90fb209a418471f45b58d62198447685b5112a17a42f595290c8d16d600283d50d6211b4047904d18de247483082390cc2248447684310e4a39b44a390f7259a233c9e985b5010a15443598715031a0cf405d80fb2319233e008915b119e44324a3c843000a08e435e86bb23ae233c042855102ae01ac587947b084e0c6e18d936a919f004492785648e4b00141ea823908da2474358808f209a31bc49085111d7616a49e991d7221a1aec95d801721ee4b3419e872506de1f5c8894725873e0e74417466187aa1ac404788f711f624744a3446d87aa023c48a88f708c60f54047891500a63ba4358959487ab1c9404789830cc21ac404c83d514b2439c467846d036628ca52cc5e3000a0224959886f0abe355c63d94a302ae43dc38a9593253128ce7c18859188926060648e1e919f198404c8c2d000a300c4c18c4b0db60f545e38725011e31a443487a705da143c28384312b762fc45ee89430ca235841f58a7714e2285c67683c10502201c4118e83186d1986330872507aa233c95e85510112178c78a48cf8e4a143c330c725011e1ac404c90e71b16260c56f8c708ab74e4c06843d581321ac40478a5907aa156c641928e8ab70f5404c8a590e4a39a4799898110ca156c7c143d594b2026439286b1000a1984947886f0abe355c9599655197605640b083d5119e28ca330c08f0d621c9404c800514b239a479989810112178c8268c6f0cc21eac690498181321c942f186b1011e00144c090e694b30264358808f14b138f60af915a9bbf20e44464ddd8112178c2878f150aa24af2641c86f29e63c8a2adc5e3011e5afcb52855b0cc1233e5638c828cc31ac40478005010a326487b82a329ce233c75646538cc22dac3298b709b5f43dcaec91769b5b08f46824d8b8bc606cc0d78ebb08d92bee0e1939308da3dc48f181ee9303057c4c0801b22b51c963928afb013221a46c58d751889362e392808f0d6231526bac55f0f4e32e4ace8b330fb933165fd8bcf1742442c5b54c5598d221a43d384630c8d2bee392808f0d6231a443487a708be23cc323855f1dc2567497e4725813258ec3924adf95be31121f6cc850012389c4cc828307da05341e34adf90be401a392c08f0d6200146288983013230b45ee8c4b18061b6c638872515be2f1c6b08a77142e17d42f980bd0982118c873887322e231543f28afb06ba4bda62ac79f18a92bee18e84630fca43ec5a392ee8e4b023c4c18c71086200146288099182630b45ee8c0318961b6c3588afb146e1c9461f8b55162a2b445d78f0314ee29c450b8ced1cb2432456f8bc708c654648738285050e0a0c2ca90ba98e323ec76e88f695bf023c56f885f26b92bee625800518061b6c67a8d310bea3c0c46188bf1ac202f45d783e30efe2f1c18f835515f6087c87392f52861315678587cd043e4bd25a3c7ab15e52c3e47d8463114e53649834afb82be117c1ed4aef843e357a56fc9831286023c02986b12cb65652537c2bf0545296662289172cb656f2156c783048628f41568cbc947b090c52f4983811e52fa4a3c8732b29229e3d5823d27551f9e62287e718691f965f884d1186d1d565fd8c71184d1d261f590a88e8b2a9c111806a8d9341543aa46b1811e4cd2355c3e7190d19762f484b52219023e3a4874b011e4f140088013276918163cf864e8a7b21648dc408f811e1e9c438922a854f1e9c856408f811e0a9c4909012875b126c250931f269e0b3c0c3842c854f1d1404793d71822023c9eb889f1889023e3a482a710ce023cb1e891d05e20b9c45887e12c8214c46e241758db651ba047c2a710ce0a540028745054e1c5c047932b075a377c51e853d18a202646098c4b2ae629dc511824b02ea33a407884f30c3914f6433845d02c236bc6ba82e3234a172c44691630b0a394a1d6c2a7011e4cac00287490e8a2b7c29e82d101322fc45ca87e9185a2fc4625877f09a2570461f408f854e1d241d68ddf147a0064302808f049611841948aee811f377c433830904824f1c32e82790a661184a52808f111919764338a6f045e0bdc16688ef1115181600c800508ba058419681991dd6553a1d6c745054e1d2c3a48b4725222b7c1d6846103324e5a29ec099186d114e04c8bc6875b1174192824b1dc61ea457742d18132300a153c74b0e921d140028e6904720a9c16883ad051a30d45e28bdb175a592c5c99025139e528453b89152ae6311a1d6cadf1b310b4673482a7000a08e43a587490e8a30045ed8c35178a0b441468c35175a592c5c98211204a2744a508c97122a492c3dd42d197de2b7c5c9828d17b656941d68bac854f21d414ac79f24550a361c9831d26e905d618e919c815b235c4c188d2811f0b0c1534005800a14f4047873512465492047c53d011e21640568991011e05d4002853d015a0a34229885925d61bdc5638605052a54ec2ee90e700225ac416846058b8a157c77645398f4e2552229c5dd011e31ec0ba828d015a14f442c927921ce3efc6ed8013217a00fc23682d1913e4e7a146c08f015a0796043808b18d21e9c2df40ad82ea023c05693d50a7a249474740ad82ea4f54047853d051a17740568005011e3f940f284d715f6020a0f2c5dd1fca0014a908a3c815b023c29e81e5015a)) (q (ReplayFast.packedGroup 6 0x30948738b9883cf24d4494879f07a23f1c191889b0bd642a405c80b5015e59ac52590f521621f644fe81e7254127f61d5960313fa3f0a0f3c70b0f3e079c0c88345116e4db434750f5926a24a43cf83d10646226c2f590a9123a02d4b3587b114960cbc04485112c0636c4b398d630a5a10c4825880f21ea228460a8b6d17a2302c5c48bbb070644e287acc4f17c230c4612935f21cf2df45e583832661436650a876aa177022c18a50b18fba4eac43180108c0b413c4308604a1531e7c1e885e724e123161f588c4a0c31cf433786329fb3016c08e44d98f3e1f244318861235259b426c84dd002a012c0358db107260c74aaa90611fb22a4c08581b71ac5418607f9060a137413c42f9083a07a30c20e6c0ff039a418606f8132a07b228460550218bfa18249f34fd99dbe13643474fd3914230c27dfc73b0f253c7e8d78f1f07b51ab637f86ac9f6b19a499e4f83a86601aa7bbd0990a2611b46038c3b142e3e0c6248f7718623efc1088fb49f7f285c61d8c070a2611b47c18c491eee30c45218cc91b7a3ed65cc85f70be6032436d8b7d2b1a313a7bbcc490a260cbc7bb8be10f1e40cc9ca4f839892301c32c8b7d0ca230c47bb903317c13dde7bb8513180e30ec2338a431f06583c5cc82111b7a33227c1c9cf2c893dde1fd83e5189e43745e54f4dad5e3122196c22700d50cae196832a9e77184c2a288950bc221fc7b54f33939e45b46034f239b520bf40628c869e3b47746014f15a172308c61786c718093bb6b4e8be90cb22dc2761cba91836309c739c6c7200531ee46a88d308262b3a57fcc8507f2389a2f6c39f063a3bb461e85ed0f4e31ea2f6c5ed188e1b2c3d88eed187a0c741cf87190eba39cc00b801b0f5e3b0c8e6903f01c61a0c1f188fd06a6230cae28a7106d612444e1893f0d3e23b42a38afe9d871ebc18e86190d32491a739c7b10bda311c3658eed187a0c741cf871915e602f407180d518023f4c31e85f5142633d44e18a370d3e151c4508c4910d239cc76145ed8bda3c5455845ed9e3a3bb461e831d073e186434c87b10d061e9c44d8ef915e6035406f85ed153e12ec40288691fb13c767768c3d063a3c463d392049ddb3c4467a8eed1c153c5648a8fd89e2322846248f11122a2b02788c8a1189228dc3f6831d073e1ec49258c47051a3b0c80288b704864d4409383189d87580c18e839f0eba1ec40258ec311fa4dcc81e83bb08a204848a98ded15e53b0eb018bef0c8a1b2c38c8f890ed629dc0dd8a171d063bb47618c009ddb18ec345868317de485c6004eeb8a5a13a4288860923a53b86a7f85649dbb06d43a94ead84fa09ec186822e9cb71e7c5478783089e32c272ac50109b214fa6f3c06b03963dda6eec0451baf0c4c6f34d8b8b961704430858f1119355e8718f888ea71d4c002875899771d343184c83990617d2183c241060e09f22e0c5050b8214fa641d0b90d8e308a4f2d34f13ca01aa63dcf73048639ba638c2fb0866451a637c8d30b161e72516c5df0bc228b262ac31505c60b9c1ec4afb961e1f2404582e915f62222587c7c91f6e224c57dc53720cd2b7e49588d511a629663818de8946724d462442df97c22df416f964493230c7c1a891c301ca0b340354029805217da4c1c90f07f6119c197805528e2251e0028bbc919f0de41fd86d114351d2e33491752286521a39ac92f21611c96acf91768d7300143a186232db911b660395cd187505763f28c02800b001439a815d123e48cc154846d23d65662358c8291bae222a323c2270f950f56634846118a905761ea815d01325424622415d8132191c87383d502b9198622d88f6842b0f9484d82148c8f001439a83d508db21d447943d5a77a001600288fd02ba47aca50864682bb1d2c79d408f90ce55da002c08f0d6205744348005209e31542828724800b0f54047800502ba0aa423682390d621e9c6348c5508c6157c7da959324d5057604783d5000a0aa4236823902ba1e7c9e486b90bc6226c35d86c30cc2574235cc00507aa11b40ae808f05524f243cf82390d621ae4ae4807b22263dac43988cf0cc2118c44c8d5f240a3dc4124945922a657ba467c79f12aa32f430246b982ba023c1ea82a90d721c96002879f26c64eac65f91132b891ae6002815d0f3e1ac42da86610bd217ac5894661800a11b40ae93c90f3e023c35d86c321ee5acc0a9961100d516d600a926882bb023c2da815d0bc6362c57d90d882bb16d40478f3b07aa16d4954846d000a08e448e866111da057444a8d5f04923dc48a980f101fe311c78295db2ae5057633088ed02ba11b41ea891d0b6a001411c808f209a418404486b90e4a518c8ff915a8e4b14043d4920525891ae64b2837b0a024b12330c5b5011e26420aec5b5011205742f485eb0d72020218dd3f128e9057633088ed07aa24742da92a9011211b400282390d62023c826831b0d8a1af43b7815d0e2b12d4288431b800a11b4047904d109e41641ea85b52552022411c86b10e4a05748ad86c30d7a1ea42a385551e9a1c544c58189037203c407f8f0b2b59057642181ad02ba054c6b18f71298a109c04084bf249e01ac18d8c7724091c961ea85b5000a11b411c808f0fb23aec8a981ad06e20e7caff46618b6a022404790d9112a17a458d45b5800a0f5411c86b10cc21c9447685b51bba4bc2392c6b1011e) (ReplayFast.packedGroup 6 0xf48548a4b16ae13f46138c0b1b96372456280a32ad52b164e690a9015e309c03b88b311fa22dc01e8ec918523c5c69d910c89fb292c057803d116e195c45988fd00ee048431d84fd17c2305c4e6867316fa11b42ecc1c721b113f652580af215200f445b8e57116623f403b812116ae18ec6ab8cf5142e28dc53b876b0ece49342db880f0aea13f4a3b940521161e9c42b850d0a1e187c44687dd19524fe403e44fd949602bc854803d116e195c72b88b311fa01dc0908b57142e29dc46182b907c618ec67a8a372892284c4e189d9063e08e41a884fd139a3b244fe85d90d3e152c78b87ef16122b145eb8f2511d13b2684587a70c3e52322ecd5b117b113f650b8a7719ea28dc606842b2afe1d4406f80d5181e13f42ec4d57949602bc854803d116e395c45988fd00ee04845ab863b1aae3034779831f047217cc64184d1017a2f941a8960307c63b242154ef3a8ee29ec51d90f52c0610aa6abca4b015e42a401e88b71cae22cc47e807702422d5c31d89cd0ce617cc6ab831f04723d4c2688bd716e63bcc60d4f53979a2da45f38ef3838e4a143b580bd26ee28da6abcd5709a22f345b4964929f1355e5eb8b732c924f7a5abc63b185e2f7c61c8c15139a19cc5bd8bf3038e1dac57bd0811471048672b865725e60484b018619015e395c03b88b311fa195c01e90a914963f4c4508c0708da42c47a982391426285c61289c314ee1a7c45f8547101e50947f945d9a116215c64685d918f9048632b90a91fa6292c32b8ef3007a195c72b88b70c7622cc47e92f302421dac0e3965c93ff4bdc85e4121863a42a430c88b700ee1a3c05788b311fa18ec32b803d147228dc50b8d311ac2228461d8c0717963c5c2fa8c43017a1e9c42b8b5704e63984902940680ef048490f8ae3009222dc33488b311fa18ec72b8657007a42a40578a4b063a48141219351112a1e9c3d4827d0d5222043f0926f1d76408c03b908313fe22842158c0f146e34c48f549ff97c22df46128ff3038e355a090c8b70cd2195c8549083149602bc854803d116e195c45988fd243e2b8c3348121063a408c31d8af7181a2f445c490db17ca10ac1c18041038e1fa44ff4af79496195c57b8ef391422f8257bc0af215200f445b8657116623f490f8ae30cd20484811863b11420c745cc8dbd16fa2fd41c181c700821dac4ffca39131a27fc731811c824322dc90f90a9015e0484779886110c6479400d8015063a2bda8f5cc0d1e2e305257bcaf70cd22bcc3039216a3cb2bdc8f288970f5659f28f2cae30cd22bdc8f583d09de7177457b8ef314ca15bc1e84ef38bba19a43d48fd7095a142ca7e8ef30ea63fec18f93ec9de72bdc334831d242e181cabc4121815e2bdc45b866915c6048458dd00114ca53fc58d4a658f5653149e8808525e1048605788b7243e22cc47e8e570cae42a4525885715c6450c2ee8669063a55e405e8ef31c361f54a46403d815e0e4c18e812114ca2bdc01e94c51ff64792779c63b246630c45f08b99187636f46278b7d17ea310c1c181c700823bcc8f652338cd240bc4508c0b17a22e2486d8c15181e2eec1c188112271485ea4292371ac547961c981211b6219a472b86572152479445091ffa022313a8f2cc0b182a1b2c604403d872602bc0908a6515ee36c4334921f063a0434b49836f10c2092401e850b1fad29961c98121243e2b8c0248db10cd2395c32b831d0d8a42a452586e7240a4d44b549091199a06cc9c4846527821d4403b8a6511424042532ca65181504861c98e570cae0c746d886c5215202bc5258f1523ca19dcb0191ff024248149a891d701624e228ffc8950bd2357c8f5c2492651048678a8239063a0e4c6d8947b02420dbc6b191eb049606bc23251eb9e2a08e418e83930d8a0dbc6b1824b1eae1af28f2d0a90726395c78a82390cae0c746d886c5015e292cad38ef123ae47947ef86250e8e323c1b751e5a1521b141c9831d1cae3c5411c8a4b2b4e3bc435e51dd95e602a47974fdf863a0e4c7f48f5722a6358c12495cf00323f7a8ebd3510d7a1b0431291cd8b563b728bbd08b0a1a45da8e1c8950bd217ac1e8823d265129963628c150d963024a7d8c9914c946766038a7714f6285c51d85f30ee211b42db8ea6a2ef422c3d38fe524e200fa886cbfb0eaa3bb42f9510b97fa3c5c5ff50f5a0b23054606944717ee2f940519476a16353042368be11796279c69d8d60a15324d46b741cd8a224c4c04581cca1371fa4268947c9fe73fcc62749fd9836308c4088c1c8b6b4a142fb84d997e6134461c41cd90c22a42057c0af0726460a057c79f015e00646b7893513fa36c41c9831d240a13648278a5f1ed61434256850b04961a3c02587c90b6a073442244d99ade24d4057887909b127f66b780af0f3e59b46bc84df0bbe01ac3e48fcf01ca22bc30a916309c70c741a8442b96da302c7508bd0815f02bc6b741e799523712057d0a90f3e0f44191966b2cda292c494893511363f1c05780b503ce211403587c909c60c8c6d883930d1e0d444fe96730855079e49a89290f3e0f447e38323113617ac78a90a9123a408c05a80af11fa59ac525806703ce413c84d8605109e21e43e483932ce6358cb3284e906a210c4b0183e3216223a45438a89147625743b590e71a2e2f3c0e38b6aa1cf2dec5cb8bdf2a722f22858cc4f17c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59f21fbc2bf1e121044034839313210afe05589150bda0c7c20888cb06620fdc6568ad3057e0a4c1aa8f8b0c06339a656c31b03e60afc7c58e9b20da1e8c65687c89d373e2c074806b067a16347e640ab8822235c0558e9b000a0cc637a809e8157104446a88d70b220cc418f801720da36cc03591ab01564b72836c065031a0cf274dc41111aa235c2c88331063e0fdc1618ad300d60c6c0c681f3067917b618f8411075645741a783510472037c06a8e9b057e01ac2f688d50b22235a7c5c085010602040084e9b863e104474d4f41886223a22f6c3ab08220c7c1a7835101aa037c2f69669043e072cb3e87a309ba1f222f6c92b125230ac20883ab139a24a48ae8239183e30442f68c349d374c948e74e8f863e10441d4906d28660d444c880dd01ca20c48d58165010e06bc15191ce99fb19a42838eb920365a62198c31f0822235446b8331039621040c193f1043e4e8258fd329096e1f7a52ec9211d1e3a6c84a801094b3071c32f8770944f108446a45718ae217ca03ec44500f927ee33c91b2882b24640218a5911a90e1e0e58841105610547c5407d864a0dca01cca9f11b10076363907e802b0044986401386263dea008c0130022005401c801c807f19fc7334039a30a12240088013002a00e49d6866921e900e6244910d073a42f403e8cd9163e0e1c9cf90e921da3d040098015002229740648039007e42f403e8605199e27ec67e8a26870f12244508386a2af1a148d94b1f873e12248864039a17a0054009807d00224c3458f959500723d0481f839f2cfa0dc448e8937064a1192326c6ff145100e6aca80110026005431d8b1f21ea4e7c01f80390c9a192451391b32335443600a8013002259f419296aa963f18ec0098015002200fc01c8a5d163e4e7c31e863f2336289c8d9801c963f18ec986959519a6005431d801100264c3458f85e329a6466c3ab8651123a349c5134fdb9c421bfc16780428b9317247ed510b8dfe184287ac5db163d436641a8e44a1630ea403b4d8d8cda3632840cc070db6313a81cc31d23013f4e26c85f287d359041f48a9081fb040407e8e3100753d265cf8bcd116219dc5b48f25000a2f9c36391c1142e29dc7818bf31e6a2fba0f3c1e71952218c7a44f538c5e06d43274f2597ea2e7c5e685ef0eba2da4b16809f17ce3bce363871d20053b2618e83a522a63494731c24923b9395e1d48077183d372e18e8d7308e248126e4c0470a89355e3c1850d04861e7c9d58a3d23c60f441938f7124da535267dc41b106a33ea659c5df09be18548b187ce988300145e98c1f183a2b1642c929491c72d040028b5c918b455c8fd44fd8cf6459a23cc39300ed0fa62e8806906290f9e032871082431e9ca464077807a42a40578a4b116e22cc32b8e570c7623f403b812109fa2b141f3902316ae2734339804907d21c745b78bd308f22ef21f4cbe116fa2f2c0e3919d1ac10f9e52580af215200f445b86571cae01dc27e8ac5116623f46ab89cd0ce601246e58ef307ce3fcc5f08c3b189e2df45fa846d1796231453b8a43142e1efc73190a487cf355c7798a4b007a195c72b88b311fa01dc05784fd215222dc0908ac5139a19cc0248dcb0bc61c5c39487271d922f7c61c8b7b17e61364620940f038e238c18e83e7196628741f4895d21cd32ce31d8e8287d328744ae8dc887cf569c5e48bf316322d6431d83e307ce31ac1428351017a17ec5098cb30ff6151c36143e797922f7c1f383e916f6071c56a8b590c76321c2dd8af70ee11aae1f486aa9d93395c27e8d571de6292c01e8657116623f403b80af215222dc56289cd0ce601246e5863b280a29dc50b8ec917ae3a0c5e64ec9815e395c03b8a4b007a22cc47e84fd1aae3bcca028a77142e195c85488b7158a273433980491b9618ec7648bb71d062f02779c5e322ed3b2672b84fd149602bc854803d116e195c03b8ac5116623f46ab89cd0ce601246e5863b1ac229dc50b847916e63a0c5b44479815e395c03b88b311fa00f46b08a7d12ba29dc50b83eb086e292c32b84fd215222dc56289cd0ce601246e5863b038e383c23c82f91bca2e147418b8e9b972f3c6038c0517722dac6b0843707d6585c0e38a7d070625745c38dc988f2090c91a4d57949602bc854803d116e195c72b8077024213f45628d5729b6301a6abc65709fa395c85481212072292c057803d116e01dc56288b311fa355cb0190b10e4643d26abce570cae42a40909039149602bc01e88b700ee13f456288b311fa37243918be11796358453b8a171aad372685488b700ee1a3c72b8657024240e452580af007a13f45628717116623f460b8bd117762db4b0b838317120c74778920504864d443d387a925ee518a6abca4b007a22dc72b8077024213f438b863b0bea02f418e8e611de2569c1a882cb259a1af2562c8b311fa30c4617956b14ee40f450b89cd0ce6443227ec12100ee22cc47e8e570cae22dc01e90a9015e0c7c11c90230c3227343398ec909fa2b1461744fd8c7613f45ab88bf14ee290c50b8d570e3a367423685f29aaf2fe45f38c1b16de429426880bd26f21efa5abcc4f0e3a308a27ecff30e3a27f2090c0af1cae01dc45988fd116e18ec01e90a91496048427e8bfb179e30145fb89cd16d6071c3b58a371a6235848858ec9177113f609080af1cae22cc47e88b70c76) (q (ReplayFast.packedGroup 6 0x47b608891e523d7117c22e8014a3cb044447b93230e9e00528efd69f189146ce11c85930e1546768e08baca15b036c0404d539ca2388a640c659250a17cc6a980c701823202848c29f2aa13f8e49d95708903120471243198632021c9c2486d8bc2177c040889509ca4cca14dc4d70a75091e00a8247053621b417b4f838f52143473fc6310e72314e31a8f530c612a060d3879484df0394380861084d318ec3208a8101d609a444a85e50bce02047c18e7f043e314c6d287cb008e150c43d826e9cff03ac31d8a810c8239fc134426f84de2dda7c1c5e70bca020444a8e7f043e314c6d287cb008e150c43d8c449cff179c2f28081112a39fc3ef823d008d196e56787932186234c2c5884684d31904540863b0c6a18c40da8269271238b2329c653283109a6075863b150219043188635036a006405482691cd109be32d8c0084d33cc488c8e2d1cfe1f84023826f04d23182798c79f1c59394e166822a9c5b07843274d8f96fa35de4508b6c9a73226471640638f4e21a472980629503190428380eb81d62de4601865917e112663d3858524fa12624c8c71d17f5213661d8c270e3a306a224c44900291ffe0f787db2b465b723fece6f0dcd192e3ee93ab10ed0f462f585e901010f3631c86330a0e1a5a0d7c1b71e6102163d3801522f2477a041c89706420c8ca4a405987420164042858f0b0a16440d7808308360d3c10b80810f52177c25f850b039d020e02c80850b1e16440d78cf70742020c11e82170f56080c18688430ffe1f72186c31304ed06be06e85e10c29020e0418059010a163c67b8585074202043d485df282e0f34071834b0092482c0d741cfa7621b9a041c05907420d441a780dd042e02043d485df113502060408082835f324c4214085874240549a78f8280b30e8444b832106460f4402c8085035e137c2c791c913ca038c1a181ce835f021402c83230642225c1e88899074233dc4218313035e16142c894170c2a038c1a196bc835f021402c8cf710860c4c8e483230642225c1e8889907424d3c4f2806b01c642440248501282e1f6c8bc8879035d021602c83230642225c1e8889907422acc687808519ee3dbc325884713ca0b34071830c8c97226444b85850b22505c325430d908e0c3413f82770092090428094170fb653fc43b80050acd02161d084df0b1e3dbc42389e5059a038c0e74083810a020c00a464b86460c8444c889713ee363c25f893303de53c20d7c4a303520eb202cc05906860c8444c80e501c603743d383a107a2073c0d7806b061a09fc0248501282e12663fe87da839f163c26b806b009234e20d7c7a7215a22642c28fe3097e505c3ec804904f501663d381cf215a016496881ae879b0e841a893dd22c6163c30a41cf913217842ef9441042e0f420d7c3a125962a049ee884d10ae3f8a02cc3a125961e9c4158a9f00b220c45698d7706ae565c4c88899064627dc325861509ae12b41e687df10d6099c72681cf032206bc24c46958c2e18542ed869498fb215c0338827111a15fc63e519b82a61b028c0c8270b9a22228bed31f0892127a8bbc24321e9459e3448cd2a2bb300c3688c20a233218c886c861002943ee3cc87970b9e1a4a6e9cdd30c7143d63d3917ca1db2db45c48be517ee13ec6064c7d8f4e31f2874c92119a142f660f8c11175a2ddc6158c470c921c640e390958d963b3280dc8b72686406a809c927202541fe3a6874f0a0e4f1c00a506d872241927dfcfbf1a361cec380810b25553e2e0f08f529edb217c6c34f5b92461cec47c4e9b871e54fc5698f089d2b2f840028bd29d1f118423190fb0029394e599880c92b70114838810312b606ac7b64cb1947a355c1218783196206cc1b7850d12c938ce3a7874d002938ae3c1879f240a0ca419381ef1c3722845e84cad8d761dbc3be8fac993f005439f8e949933234c3e48a6d8b1a3392465c65909a238ca41fc4630029200646b87051b6517b619783e5066617b4b1b94b48bdb590c5fe42c38b1e183215fc4d116d102ae15f831f1002179c44d879f10020c7c15f85e711360fdc00b80ab125617b4208883f119657e406c83df05861e9c9d042c380d20b0c3868f0891970fdc15f8017015624ac18f8411067a01a4032870d284520fe15f85e701ba3ed4a3d4801815624a460880ab125624541fb9023057e23f42f6831f082244644508c31184a2df40e386491002301c363876b14720e4c50b8c9e900303743ac43f7857e006400b80ab122a027c2ee83311932394ca908e2b1fe10afe05589290bda0c7c20882bf1e120fdc41f8393069e0d4407495f91ede0f7c400829f1e263e2c77185e50486386a41fc83f057e3c24420882b08220fdc2f695f927420e4c593483f88220c7c3acc39306a10fde15f8f09015610441fb81cb107e03944c88d89115e1f1c30b43f787ee0afc78480ab12520c7c2088759119629b46568e8f00d6211c072829f06793a3e2f6858f0b1651547478dc8995b02ac7848929195a211c2c791750c1a22542ef9328995b2a7c41880e5245d29b618f841105d607e47d1833d01ca2a7a465c0ab125224b453685ed063e1044457867f069e264402481f31e2620c415182eb04f91d6605582bf1e1224a448a892b063e10448e783df035e0e4c1a889911eb620c42c2858f0bba1aec8ba8fe90eb253242d78fd51fae) (ReplayFast.packedGroup 6 0x27e64fc8cdf173127e699689f919be2eca4fcc8d707c643141088dcd066627e44e88bcd192e1fa43dd4dcd9796337e04783151b9a217c1f449f98422235c1f1833319be08443df8df109822fd430a808f10be3ba444a81e107d121f6ae191ef205a22845dd8bd11be22f922c4cb810fd22eda0cccba717365a545ce40bb81760202094c199151a37f2082c163107a24a42c4887d020a23d4459848505ce476418a4105925247641388163104a20f455b908315a6162443e894b03061b1449488b3250e11e41ba8399062a0b9c1718ca913f2225444b87a914ca04a40825083925222cc1cc969f0b12058c41e83150116021c1738a0d27a232a22c4c92911660e742c4505b91ea06dc4794867802a1d4c4338cae9b9b3ee46514a1596ce2e0c27d8bcc8b13058c412883d22c6252c0c189291166373455a8cd10b120dd44588ad304e22adc3628a150d1e416c6c0c08f10be3ba46c08015036e23d282dc375020b416c817403b820a00ea82dd0832062416c7a488a11746397c5b6505bacf22eca50ac83d15a62aac1388825156e1b1440789291e6a28526e6c32507b611641ef927506ba446410087dc942b19ccaf5863b161e373450a8fc397ae2424af44a15abd628547a4cb8316fe2e045b08b87086e242484f4dcd979a2f8c4848f48942b37345d28ba116c61c742688a15264937363f482110f76291c5248cff13aa56dc2f68f3f17712c3e3398619174e2e345f48dcd17aa37c45df4589925235ba29bcfc30d1d058e0b1892911a623540c788b3116214dc03582c711261e14b0f867f0a62416c3ef835b113639ac6af41639252234c46a818f112a22c429b806b1bd24c74163889311163edc3c2961f0cfe4844298905b2116446443194c52202058a29bc9291166063c03495f10e061c1c2c4848d2d464474738842484e324a441a85371166234c46a818f058e1234035858d0b121f4413896a294db29b44694537906a24a444988b111a623543c295f1031e587c035853705961f4257dcb0f15f61f2a992cba7173a586c750530d8ce6141c89185b318a54c1e3398d270a0e24fc47581c30c6d4bf64908dc0a5f3077c49d84a2a5eb023c91052e7827e0f7224ac88d092a22225c8cb9110222e3a96ec91b1dca3d3c968d0b511e94b160ef8fa926c1365e1858d96a44335fcad092c495ff077c343879c801b00349108aff06750afe15f8b6a9daf454c76b8cd8a59b485c77149339266236a962c73f00292b7e861880122c62b7a814cba320521c8c0028bb295cf1e7c1d48225235209fc164822515cd4af63398ea70a0e36942d39698a577006c3d29608a5671e7c11291a903962334a8e505b91a6416c46a52ab8f4a08a257dcafb25530b1418a52a1862a2232948c3210646020252ac0df07220d42410ca5510414a3e00289190e19036606c80808c8f21043234e398a5638e2546c73f15194a0677c96a4a40f0eac87cc689116d42d62d98752a0230cb41a74e559caa14042ea85a7209d36763d0880b287e2afc98e911d21f12a363a08014945b26944ef49138a224c4c54647fd8b5e06d400a41d383a642d43fe8881073a4262440c2431ee64d440d98e6f27324e243d587e1021203ec440931300922abc117827a9103090c3f092f7002a0c24b5482770a665b1c44647fd871e01dc84c41d384861ea40e9838f063a1ff20e9c2430f521f7c28692e504861ea43ee91190fbe140400d81d3122611645e58bb317ea45dcb4f91d9073a22dc6278ff311fa22049f08de514ee01243418f7692272ecc12187a90fbe14343ee9119061a2df497283812d3e476449a95f6861b0e6c48941d384860c4c1ca8ead089e0c3402492e703a5265600d87ab26511f1633d8cd287030e04087969f23b24cfc1ce8c4f11fa24dc49a804917c230c41fd81c70f8a30ec8bb8de518860be44bd929b08f91f168ec8935126e2f84b4f85ef073a22dc6ce86690c76043c99f80492d5223f41c0918b1862071c62783fb267e2fd411182190f8a1b8436f89948f8b30c44618a7714f6273c51d876b20464bac3e24995945a30c40e38c4f07f62d7458e8ad90d8a40443e289d31b3e273c51d89eb14ee1c847e2847d08620b644ca8bcb086a484c4b792071c4d265619289952a6a265c46893c08f8b08142ee8ccb06762f2c05e8ee30f8a18521c0c38106f23134b578be0a4e31e843e487cb287e2afc936c8c90b5a201a935d3ab0fbe4ca49c096c0a14f006c00b95c50f95216e42d885d00293dae85388b08b63005c7358f6b0b6221da934d2172861494649588d2a49f06a40d3837292931b4460f44c9929213246435235863e0f7a919c8070b5a202a7dec86b1f79485e2f385e50101482e47988f51e8e06dc00a4e8b87f63a2a8f8c457250146ce28781e126813bc61c98ef11e1e02aca3d8fdf2c4d44c6044808b08c93b9e3638c2494b701dcb01831d1ae61b9c1218ee70366088423292b105ea296c3f04c7798ee4d4288ec2390e1602ac8ec8929175a08e488e870b2262476288ed21704721c2c8ec8915125223f48d986c523e2312488e920aa3e35a6c8f8522f97de3cfc61a521784721c2c8ec89291801482e5ed900316ed47c611c870b23b224544948fa09d874fdc76191f11e493b0e5b98ec317ad47c65d684d116ee2f6c2fdc0c9038e47c42fd51fb974a2f4c60c900316dd))) (q (q (ReplayFast.packedGroup 6 0x142ee86f506623cb449581fb28aa45d492986830cfe509c1a088d901ce072c42080e501b645047f494c91635039e37a85dd066207ec9299427068223642c294550d0604144a290fd0ef6039a4a2c10503f60cc437a834111b2177492994270b0a211c1668944868307eca2a86830dea17741989253284e3cb48ba892d020a23341fb87d113ee5484a9683410aaa226c04081fd1dad27de37a85dd284e43f40738f590ef73d44abd43f783160b2c1a5842483f70cc437a94811a5244cc79b867f03f61bd42ee8331290244cc33f91430d763cb44958f370ede1d4c4968005226234a434186a9115e41140f041fb8dea177426f84e70f3e4ca4704889b03f6055c4fb433187ee04140028c490ef60cc43348f608ef71bd42ee86830c1a44cc06b9273010212cc77143318dea1774aaf40e781ce3a04ad5400b800a0cc411c800b11ae1a0c98e877b25f53abe22f8014870f164c48a80ab1d121e7c9409069064a528422d838714d93a2698d8ad310824352640c73b11e52526088839f022a04464a48111001230aa088c5db001230042f18009183e485c2ed8009175a0444233889917c65a745f78b770192470450e899317260df4020811901e241446894be3875e266690b8fc90c3e22da088c00902222eb24a9c6c70e3a3b0a088c5db022200244a493f712a6178c6248bdb183e2ddc7798c0092a700244a48c2a87fb42e47288f028013252408885db1d12485c0f585e30bca226444a81051e2a4614a6083fd00122f545b88bfb183230bc78180c91dda3942004c1eb020a0ff4a608f152d3a00245e78b6b180e15747678c04801307ac08283fd29823c54afa800917be2dec0a5cb57200500260f5810507fa002438e8bd323fa2dba004c10529822f8cb4e81eb07fa3c548fd8c8110e20afc8e090c90be639644a98f0302ee32fc57084c314e229ec82f82050012270c51d84f913321a843b581c10295320608294c10e163c545098cf5142e270c51b8a770d3e1a843b5946f1d5e230c2a3813f0376203c1f18b4303220f7c96381f3154d0ff6a608f1516522ba45528b9d16c62e945d38ba1173e2ecc5d886550e3a4c9451c8a37142e34c464083fd118543b65dc8b65176e2e0427d8bc0857f5a7483b85f3057e2dca4a4cd2b12913f0e1f092e307b1252686292170222176c2f18cd524ce39ac3168f7104b22ddc82f8fc3188e3ff46008bad07f603244a48e1ea18b226444a9204992307b43698c911315420e32c8beea0bf40b45b3944b16c540b6816837d06f22e0a816cb9d07062dfa813c6d109f13f0e5e78b67179a19641584f498e9a48a2438cbcf17aa41dc5b342b1979e2d9c5ce82b117a521be43788710029044690b8899022247948c98f4924ae005412480d09e93179c2f288950c521d3c47594449e6b05441f04111a42e04444768f25a45a143c7364111a42e04449164b2fa42e2cbc7e44ee78d8e48ba6cecee7180d2f8e7928be2867f20ac18c9267217e367479a86690bb622dc4cb833f03ea5264195913324e13cd63d0882b0f9242fcb0393bb015644526cec7a110561f2485f84df09ba12bcb0380ab1b3939ce60f8b77003a2eb270dc105185537f6693891523bd37ce11e824e8b2724548f643198b261e0c121850f0f3e1f74b4d8507009204141ce83189b4710c48c64d81827253220bacbdf179e2f54a60817496b7152c98c4ab18f4e00b44348f0d036e1d4c5ad85af1cd927e65b2865f177d232e4658b609323409c34f496d8e0608d2494c30b25d121f63448ab08aef386c5f0455d93222fe2265cabb0dfe1574885441f9e4631aa1f6cba1179e2fec5c38bb916d60b7e8128da319b509c64508253a1da2e8a0b1d1c116d90416494816312960414862932d11ae107c458887d13f219cc8df868b04a6237481888a117462eec6058b6d2c3a579c5e84253ad3e24a4082932d1166058c4a588d7083e22c44fc868b237e19cc43e863b06ea0f8c8628169107a2094407827104a6023c18a8d8084a72b6458e8b5d176630ec6188c1718862f2c5be8be11732301caeb964504220b7c8db8f330192071c2bb86c71396274c07980f5099627741f68d951be60a1c08e825312d927e643e8929116222ccb4f8105265a27e41cf8271125237f4347939502534864094808f107d37f6138866f1e6a57aa4fcc87d125222cc1ba88b12d3e058c4a5810511ae107c1f1932d218a203c13888dd13f239cc3378b0f0cee40b47e18f491bfa2d9c5ce8765179d37f67a487e920be37f45d0505f921213443dc8a4913aa25740cc8fc52c6e2d92816cbe320be2424b164e73925222cc1cf89291166041446b83e3265a5a7c0b1827110fa23744a5841f218a203c81783751ce622845f24e739ce637348f78e9d1bfb37c45dc49f990fa24a4459837511625a7c0b1894b020a235c0c0841f07c64cb4862883b104a203c138946528262ad44fc866f1bfa39ce5b08b87171249245bf4dfd9b9a10dc5cd8e9d177127e6a0994650d1e2c3c7a489f919be178c36086bd0b5615943a387a922f127e64fc8dcd96ce2e7427d8bce93f31c7421b890917362ee47398b6490fb24a4458969f02c6252c08288d7083e4cb4862880f04e219a433f887d13f1337e5e98437177927e6b4f8929020a22cc0b1894b11ae107c458867b0cfe0dd4793883d101e09c44fc8cdf1875) (ReplayFast.packedGroup 6 0x2a6041967501065abc81980a9112e0d0407d88a48153001404f8243132a039c06d93ab1f5a090c06d87df0cba4ca2041c0a92d5e020c05b85e3049f0e74752901d009203a68c580e91bc902de04180b7009208861ce8243231637944ca80e9858a08ba05bc005016202dc47e91bf298102de0588083016e02a4002809f01d203be3428cd281d3577c6bb90311142302c5e891fd174502de002933d0d0a57da054c0a9016e02c49258083000a027c6238bad18022ddc0648bdb29662f12054c0a90bd60ebc07482e9049e0884077827f1006012400a8747224503be1d785eb0032005c0418005013e02c4117806900ca43dc2b280ef28e63a940248307238a0052174c9391aa1093e07483af015217ac00b80830162090c19488a504ee22dc354822f21ee475a110c0a90e86143c67540e9875e354424580e9034b225c7b940e98152036e1949204816f001405888fd1aa23ff2054c0a901b6006c05b8341000a027c63f80e7951e0224043887681b7006c1a081ef18b502de054834118b61404347933c81530d040028081114e08f43ee887705d20f4c0438081047a0d04054824f00920e7413e40a9810204347b84083800a42c467883a901520d0406d808303c21ae4b6e868f0a6a14046668080810702a405b8005034a1afc94980830bd21b0a05bd0b1000a039c05b806701d2020a0d2c0a921620014afc8083016e001405495f9010617a400d80db068233c485880b1209a505c3ff868e810742c404189450101036e1d48cf11ce242c43be86850f0e19bc02491c3199a020435d80b7800a155407340a9875233c47388005013e02c42f5832301521df43c389392b4e1af2054c0b7002e0c8c06d833d015235ca06dc0b1000a42c4738893f09061b9a05bc3a919e239c48588005013e02c40348221016e0c8c81d934f058e24fc13f8685009102de110806500d2001456180e901ce2794a398787127d02c606d80b115560cc42cd8421016e08841d4903b06ae0c8c94940b78662011c06d80b1155602dc2cd8421063616143778105000a027c0d2831d11360d04a3d8db11fbe4a94afc868f0fae1b2436141a5834a036c0588aab016e166c210831b0b0a0cc4002809f07260c74a3d901d1e5e38dcafc80192262456a0d2c0db01622aac05b859b08420c6c19887470e8600541c9824b254a0c7480e8f2e816f0cc405886f90dde1bec555810501b6001404f879f10821f2499081a51abe011c44d80b703c2175cb6e92bd095a374205bcd5f000a02dc25695a92db902de6af8ee1010202dc36145d79fd2078400a96dd095a25922cdc58501621bbc1988005020a036c04f96228b0b0cc405886f90dde2aac6ad892d046a0b241cc852f8946126c0d4859a863722642f485eb0636086c0404331820a00140bb8fa0834b1e7cb4340b1834a036c058807b02ee0e7c0828005013e225444c85e90bd60204124836f06d603fc1988ca52262527c49690a32bc90cc628883d32889069605880db000a027c80e833111360c740d24331873e001444b87a9068203ec1b6836f27860bc46878464834b036c80e80b1073e001404f91131a1e22cc45b81a50d76078465641a5820a14bc0734177873e04520abc105189102c606d810502ee33cc0d2892b0662055c0028019010617ac00c8017000a027c1c9858523ba02c48eb8cf08b0b00146b18cd9278636aa0abc331034a24ac47e8cf302ee17ac00c810501b6001404f8a650d821dbc35d80b70162055c3bd84ed0bae16143a18da3141916163a9868f267a16123bdc00515de1dec3a98f572446406a577cc8f199d299667981a51256001406d809f066205dc2f58019020a10a482a852f2b6a15942d585a90d7a02c431c858513ef090c3f045859c7e09c49ca452f8b0a3d6446c4331866205da0d2c177034a0cc63cf9112834b041406d800502ee33cc04f80ad1ce217ac46988d7059e5894a13947a82ef33cc06d83410662001404f81a502ee072ca398e0911b21f2c44d8aef1eb105de0d28341066214bca65810501b60cc40d2852f00360d040bb804700ce27dc2ea8a651f023a9c0fa8cbe94cb0cc40d2852f06825214532961302a616fc7b84a658662041406d8341034a14bc00d89f7162600147f485b093ef51a449591bf162514be1a080811abe1b043b786bb030238b40f08d850a1a14ba0bbc10501b6001418c81771abe1b043b786bb030207846c2852f92561d4a0bbc01b02ee0864453823d1f924ccc3ee852f10ee32a413c41a5820a036c1988005013e0694056892b13ee3dbc46c81810d7e1b047a585e30bd23fa40408f571ee127de00280db013e04140d280ad12560d0419894731f02226ca42877b0bd202047b8923708c90d063d487ab01010696198810501b6001404f89f701d251cc0d28945068127de0338f6f2a59069619880db000a027ca3981a5068302042f48ce6834b036c1988005013e51cc3d58f81290a0d040d287330e6e5a4a1a0c0db000a027ca3987ab0681175e2eb8ff9011239ea3bdc005010e3fa473d4331820a036c002809f066223646ad80e700ce15547ac80e90102020c3bd89458752315a3bdc105000a036c073855501021eac198925111b2027c6ad8f5901060d067c08ef086630414002858501cf039c8008a651dc107ee2868fd681cf16b443b95b5010e4f448bc40db820a)) (q (ReplayFast.packedGroup 6 0xab45bb4965ad3a3bb45fd4953855a22924a2d243096241a2467c2ad0d1d229e6178bdf038e2dea452d353217a2f6a43bced508c6327a42acfc71fc20202420d0811861200e889910901011ffe36d90768ef7001441181ee8e1f27e45db46c99c6e3fb404046b981b20d4232ec01510d625522f4c6190eba1c642f4902a8bd71e5c3ce873f0ba517a60028c1e8b0b038c9f44537828e25c228ac8d70e1236ca03ac07300ea2152156c2ad03dd13b634188b4855b2ad4156839f12c60c9422d9364855b001460f8915188e247c61586cb02ee304438c892117b623f45e28e0b0c761a2c457868317de30046b08a7714f6285c5118a3b0be6320c917876b0a2a02f40dd861d055a03c429b44839afa0cca19fc33f01610d0672e8f0283df02646228003989222846088177000504966899216813f38dc2f440038b0a31244508c11024a0264622809f0006044435c879f014607bc085845920c2588a0f7c5bf275607841a040a382f6113c3ef8e2d0681000e04f8585180204945f78b770cb231244508c11013231141c9831d1b9607bc051879f186a36646b784830005028e624809f03de113c4508c1102f6026462283930b0a30040928bef16ee19640518b270fbe38b490b834186d24e42051c099188a31244508c1123b6372c18e83930b0a30040928bef186a366400183e30836311c8078fef014613b20f7cc491142304404c8c45013e17ac0f7808b010e092c17a969302120d043ee45eb989222846088099188a19bc6d844ed98920c742c28c01114230449448f81183d07be62488a118220264622831d013e07bc232810b19b2092490b81af0fae226a0f7c099188a0e4c055893f1165027e62488a11822026462284ed013e0e4c18e8d631c6e18842f5409f989222846088099188a13b43378c2b03de1614600812517de2ddc32c8bad02221ae4064809f0f3e413c5c98e6b0fbe01041be9069049613042fb8a1d1326275408c8da9225a03c40e3863917b653241cc8113067e2d32276c1ef189222846088125013231146d881110d7218c431a879f1f1507be04c8c4503de36c45bb84ed18922284608812501323114088865d0d7302646228c49114230440928111175a1614600824f161519764508c110f3e355c80e906883df31244508c110a1a1614600812501323114337862718563dc46b181ef175a478c04f87d724862c2a276cc49114230442868585024a026462284c109da1e7c6ab8cbf040a19743138f711ac6490a32ec585180204945f786590132311445b8db106ea2eb40648d011d3d18be108837d1d7e26cc13045eb8682226a2f4c1ef0c5e3dc22c2cc49114230442ed8099188a19a40928bef1b6222dc5d68375073a0e641cf8b9317b62ddc2c28109198618d42d785e90f3e1e9c3eb8c351b32478c1088ebf036e27ac00a8457178a336c6f88c2b24ce492a2f4cc49114230442ed91110b09166e0db85be8b0b31241a088a11822176c04c8c450cd246cc62991d103dd049604c8c45024a31244508c110ce6141c2c28cdd0bb604241a080b68a6b1b2c1c3c3fb1e8635ec575412591ba144c04c8c45024a0e1c3398507167e349c69a8dfd19e23f2447e8c2b188e2eb490b85350b362a2c9254387824a0264622900517b658042f4933f23b21a142f54125813231141c3867f15c634cc2f48cfd024a338a1c3cb93013231140028c1f1802166c60890e917b617a4345868516ee30ac1c186c70bd635bc5d68e732baa233c1088c47070e30d22f5cc11000a307c615871918021b1c5bb81c70c76026462288fd122a22bc85e876b188e0c7451c8a37142e34c49428a73271517a604c8c4521d22f6c00288b11a6622dc6d888fd122a0e7c85e45858132311499e85848b370264622859b0bd22454490891f188e2cfc7f593071b49166e04c8c450ce622c40028c1f0132311447e89151242247c2cd8c471fde2f6c6158a7714f6273c51d85eb1726197435c83fb06ee2bac1998c35040a4c1c6d346b9813231140028c1f11fa245448f8fef12422f6c615859b14f628ec32e8bad072602647528c448cbb02646228c0118221c6431e876b038e01ec5bb45eb8a26001460f8099188a14d45d69601075233c45bb8ea50c76071c6868c108bd302646938c448b37026462288fd122a247ca568c468b0b026462288a118220c662838ca71cd6485c05b409fad360e741978c010eba2ddc18c8d0f188e403c7f785850092166c60f809f169a4fac53b89cf161a175e102918a8b370cbc8e08a1714ee003c9f54585873a3a9218ccc0116ee19541978c490eba2f6cb1191fd0472311c60f83191d4a254a29ac39d000a307c5f78f8914ee285c45b868b0cfe2ddc8e08c0089171774975860d0c2234a4270870e867b00146244331815202c40029197267a19fc33d8049063642c473883a9127e0ca66f2848b0dcd0c8e4ca8eac863702a4117d19704434cf433f80490cd208820d2d1190fc103eeb63822f00d2587a074c39d01d1039e13e827b132a0c3c11740db97c22ecc7f98c748153020c1d991270152020c1d98005013e036c07d80e7151e11940d240fb811609043ee87e10f525a6c28840db8152020c002809f01b6218c88c80e78766001412190c501fe0c3463b8f571f61036e0548083076602c400288b32c1a24fa054c0832d3602a205bd30d1b0d) (ReplayFast.packedGroup 6 0xdd460a863f0be617dc05e92451e2a22840028c4e9aa30dd49258077177534a6226844f0029320e18e9522870b0dd49258d29172e2f7c1c28377190534a61ba924b172235446948bd69aa32e441ba924b10222f64694c38506ee1dfc03b8baa9a1b34345c88b750706523c6868b7517220e243bf8375135a492a5d5cbab175134361ba924b172e2dec1be838919072ec403b877e96eb2dd44088b72978b24ec9a7849d09360774188806a977f2a3447c4bbb81321dfa5dcc5c511112ede492885f1b812ed65da81ad002d2ed6a3081ad00312e6e332850f0c612b763b3876b0aea2b725c0c58d09d51936497864c96cb39bc1b54ab1a1ea1ac45994aa981920ff24c1cdcb049d22a61ce8cb08e4b0bb455846b98ef6200c39287ca8c8f01ec323831d072640e46f39183008e019c2118e550d711c3e90288a92c1a0c9c18e804901d1107e0798bc486370ebc45b40f381e6107c5da8cd306362d940798e0a883f399c079c0f30d162d94342841e81e703cc33b8bbb156a247469445d7926e3daa0d0c3b1135903ce0828bc903422ee40798b6500921c3c854866f17362eec8d88a1d13aa260c876878f176a175c54549838e1e42a45cd80f316ca06845dc866f177646c450b8a77143a27540828bc9230a2ed4a288a8b118e251e1028cee8e1f2d9420fc31b230a2ed218dcbbf020a2f240d08bb908f247f45cd41a181e62aa45968aed1aea2e6c7278b651aee2ed41bc894717022f140828bc928a21f145df8d0d038e260c53b8a7b14fa263451d895d1c823f1417d831b0c7619fc3b8876b176e16ec79181a0863735dc5da89471702393c5b28d7517360de45e287c5177e34340828bc928a203cc4c18a7d12ba390417d8fc514f628ec53b898d038e011c18d8aa9165a2bb47aa8bcb08762f045db870f14b2437c2dd841e978322c4272819d110615124a3cc831aee2ed47278b651aea2e6c0798bc91aa22efc68681c7130629ec51d933d0c7619a43b58bbb0e461c644a3431b9aa235dc6ba8c83179235f45cd8bb501e62efc6868983267e2f2418d8bc090071e9c4014d7d9aea452c7278b9b16ca35dc5da83791afa27546418bc928a20cca6beca7d190635dc5da8d75173603cc5e48b4b13062f145e58bbf0cf63d526bbd185178935d623c8bc49ab30e4c18e82491ab1357e18e8d5ba03a226c3d480809ab30dac66c8bbd83660432079c0f317722ef46a8c67b19a62f125decbbf178a04145e486cb177a00f40798bb90d8a35443348f3722ea05dc88d8f95049643d4a404d51978a2efc0828bc90d962ef40028bcb11422eea69ac6831df934ce4018ddb0ac207843b7875299fb07c411440f38bde03cc3ae8c8328bd2f0e2f180b69153059478840f3977e22a48548bc4818303cc060898f8bee016c08c48a9977e33f45e18bbb0cde499c2f2894917921b445de8731131e22a4084810b1c622f125e1cbc30da22ef40028d2991422f2a67eccfd237d175627294970baa35ac3e880692555348e81c95af2306344e3d180809a1f24748ec4d0d921e2f0a67ec93517892f0e6418bc88b1350fc3e5431b978a2edc53b8099178e285c3ae87b106362ef436585891e7e1c3c8cb8bb8863745dc18d458994ee02645e38a7b1476285c3658f3f1772465c5b281c70ed61c6438e8bbb1796247469b4453921e1e7c5e087a7178620445c0858924762e6c23c845299e7077c1cb84a099d718fc6fb4947928e2f2a673d29106a926fe3398db083c70c4c49284510776339c4df81a703c5339e22883950935337698b821f01b9333e39e81011b19333605e80ba995b396c70c495b873619d44ad4c9f9232324643b8ed5191f2a3447b4c83820a2f12264c7bb0f72082c2644c7f8f521eaca214aff924e2bfa62dc66d1cfd315e338907097c7245447a4b4d81ba226a59fcfd90be9031e0638c9094b74cfc52d45ed88ce17b24a2c0dd128917ee32a85fa810b006c0424b2790ae35d242ec85d22d12c6e487913e96272404b0b4b07a42e374a577c1051ab12b0e94895ce95170de47454a738bc6470a29cc8690a7129561938d228e9b056c8d04735863a29522f2c5e51f05179e37f873487af0f5c19545e1864a47c22e1c31d20d90dee4348d9082cb0dec56d40dd8bbe0592040c0dd010105560aa8080829f053c040415b82b60202084c1090101034e069808081af035c04040d581aa02020b0c161010102e605c8080816702cc04041658bc2020205ac0b5010102860508080803300640b24017802e0592086c017021914260bb8dcb17c60e64658824e824b0c7409285090e9e1d3403f85e68a130c7409285090b86179e1b68e3729c23c2a2e1c46300fd142604485c3164e179c08480810a124dc482745e7811204949c845c3863a04948368103019a118c23081392721049644c81250132188490b85db02062c9c45b862d1e96042c07885e50bce226444a8b7918062ebc54580c9178e29cc07586531d2e2f741bc83e5066a272c6768ac308620da491683c10b860a041018219270d2b0e96f8c4494e703240028c2114e62f74772845118963fb48ca837d17292a2e002845b160e3f0a539c3790192001461083e5247e0cd462589d319fe36548e085f5022e30b436281bb12321e5a0f2c08b010e1d4c0f24a6581c21c042728616941b03246a949f9984630bc38c8c1493cb)))) (q (q (q (ReplayFast.packedGroup 6 0xbd617a93fc986723d4479845d15192eee4799577151926c6478905b1361247e6e68bcc8d672eec48f846108c62a343594beda4562efa5ddc91f17574c8c6474b7591ba07ba54bc7a7064a3b8c02f80dd16860a7c6529503002a385c7b848ff8f520422073c479073a090c073489d90ca13fe75788f6853713fc14d47d78e7a391a2f6c58d1c5113b61c891ca89b34834461447b92760c4c2e7889288ab247433085a52415114e4918f47151a23ca0d7c2ff08f5020e3a08454801322ec00484d90106354209cca8f062627dc3d48f6281f316bc2d486ba81073fac4078489152d002600488bb0272143456d81af01063fcc47d80f91c85020e0d788bb0bda042c7b8921708a604e42868adb035e17b4085837304861f5c7b8921706da021c287800909da144c7f588bb152e05dc23c839920c22dd45d5948f1a1a0fa404181c70cbe22bc20f8f010c6627f438b90948bdb06bc09c850d15b63fac6a08d8d06e5114e48088ff1a1a41843bf41af827222ec2878453002a11640d744539176115c0d7cfeb035e343466a8bba835f3fac45d80990efe11e40798083175504e600487e1101e3fac0048e6d242e114c50d889d1a1a18d431c81af0bda523c45d824b00fe04e42d28889127a05dc23c866916ea2eac8fe8bec943739b408483690f521f8a44ec1af0c7218d439c938f05ce0052277c7390e7a0052229cfeb001222ec2298d0d1eb63fcc66a84ee88a73fac00489f70bda523c736921709da144c40788bb01321dfc23c8bab03f61f6c3f0808315b604248228453049618d4b6488af111517b60048e6d1b46002473692171fd6203c45d86390bda34a422885a51fe622743bf89371111213644b91f48bdb002445d85ed06da0e645dd45ed912e1f6a299c24b2d4e43fa277c89d0efd002645d8bbb1fd6446427784d9021613b4289817708f200245ba8bab20c23434041841f064a11641b6837307321f64a47863523fa19a45f644ef917621347f544ed952e3fac277886109da1714282880f177214cc23c8c33126e01ec5d58d0d291e2dd402391fd0a8619fc5f644ef89da17b426c8feb117613bc2808a1a9867455c61980469723446403f87e089df13b45c884ee986724d48504b9180f62a5e45d8bba89df13b445d8b7509de2eec2f684d91a1a3fac45d847917562a5c99c8d50952f020c20f8feb11762fb436d87ff142e29dc4508f431fe62edca4744ef8a66011c7f5880f1176173c54b80990efe352c34289350f8a00542a281ab1b7613ba54bcfeb0a66011c45d8bbb0b9e1a1449a87c50a8a371c3c94a1b9fae213642f8d508bdb3fac2838e6b0bda042c6d245ed9176141c73592170c6a19cc5dd45339176203c7f58385073a2eea1c2c24325ee05947b993510366005488c82e72d524f1c299888c85cb012468442078e8e1d0c00a4083840e523c041832f0eba17b45ba82e50106081ca4785ed16ea3fac49b88bb070a0fc47f989011142136469b8bed0db626022f6cfeb126e22ec84484d91aa208561d892c2840f22ec041838517220fc43ae8feb121e329c4fe86cb00aa120c53b8a71004a0adc1088207139e270c6198b091692205c2f68a1b17da08542a6869f206a2a5c4264a1b8bda3fac3418f55143517b63ae80831176329c4fe83f1070a243c02a8a77139e0cbc5ba85ed05ca286a653c8bb000a3fcc45084d914362fb48fe817716e9286e45d8ff30106228426c838507e219a445b839f16ea336c58989ed0d8a273c7cb8f36810722ec6538ff311421364041948f143627f47da80a8810722ec6538ff3114213644808feb101e0c4c49b927f2112224c69b863b0b6e2fb404186db13fa1c748944ca79a1e3faa50dd69b14360de45ba4a1b943613b4b4d8b750cbe48fc7da8bec94371b2c1f886731436523c4878e1f267e2fb40648e8716e9286e7f5925d007e2dd45f68655247d0b967f5891d1a1a22ec00289fd0d962eac1f88385101e329c42f888911161f6c3ee82e50b4600546d584d914362fb499c918507d136ae42f8f6d027211541f44ca79b5604145d88c39281a329c4078489020a354460a4ca7820a30bc5cb8c39112a0e146538bf30fd236cc60294c71d3a04541d88ec49b67041461c8385076e34dc3348ebf123a24dc4f58ff317be0f940bb90e6994f1ea43d58ca70212338a6d5c7ab045a1ea40828385076e2e446d58bab09b20fc40848db319c6329a6d9c1770f561ea40848105175636cc49b8427123a23f444b8895101e13b46e08669198618d49ac850f0fae0dcc7b38f570eae0b9ca01888d25d643cca434dc197562fb474e95e89b6734344588d371a4e19dc5f68b750db644b44e98cff057d36ae407879f020a3544244c91d2942217c1548d451112118c2d284889b2324ec88c92031b21369e1cc811288ab11548c84da5a232368e0fd81089b23446400a830b111536362868d858a1e042c71881089afb0e6c6be40fd8a1a143c07e4d7d820631dc9a88d778a1a2b6a686cd0d184d35d640c88112d6935464508ff29a1b20446144385870a2eea5ffc6871f511366607881118190e161c2837500ee492a1c2c4d917220e141ba924b17560dfc4d6877e97db2ffc4088bfc89db2fb44088bea89b30e146868375249630e45cb8d51176250341bf877f24ba24dc0258bf309da1fa460284d91992291c67f9089180a) (ReplayFast.packedGroup 6 0xcbc1be80f3180e4e5406480f517c2071c59f8d9d108208e4b0380b081eb175c62440f3973206845be837d17ea03046318c171c7e31246218105189e03cc61d8dbd001208443318a4913aa048c07a40f3989204140d08b7d17ea03046318c170a4603cc407884502d203d68c28c4f17320df40208c310c8a2d7456c8b1d17c253040e383fb18ea29dc53d8a7d131a28ec4ae8d8d0e42129c56b80f505b20bf44b78e270c3641aa291ce3f189204146278c43173206845be837d17ea01040608c3118c6305c3228b5d15b22c744d989b9136e34c46ca8a3b13de46145f094c1038e0fec63a8d8d1f3e1c842538ad7102e206407a82d912e103ce71f8c49020a313c6218b9903422df41be832f17ea01040608c3118c6305c5ae8ad9163a03cc53e8a090f3e35e4825926b211a130426f823303e20814291822904b60aac162961f1ec623f449b86051f3e2f840c98c7505f63462079c9d5189204146278b9903422df41be832f18c61e7c825926b211a07c4102894519963d140794e3f9c7e1e841978c491046424c55f83289c7f2e640d08b7d06fa2fd40208c3b1b7a08446248e3f13720984720c23321e938fe5fa8c63182e2e6406081a116fa36f46248e3f008230c432283bf0a4e16dc720880f0f4e215c8c28da3100d39065cc8dbd187631245cc821103422df41be8bf5008243d411982611366366c3894e3f89e6422a0d0ce3f0342312271fc0c11c7e38de71b94c09c7f2f847278c4901820414627884108f22ecc1fd8e3f14ee230a71fcbb318c62fd40608a171eee279c3cf84c1196649aa631c17718c538de08293f69c33386420f4e2da30a312270cc3f11c3d318e6318e0b873226b40f74c6398c603046248105189e30c460384792bf9318e5cc8bf516fa01040608c310cbe19a42ed8c630c6a03c40858e0b17c236344c58d3118920414a608105189e181423c908b01b5382e3348e67189137f675a8bb29b1b071c1c1811a98c737f42568adb098213cc2ed866917322fd45be8041018230c432f850f18920414733847917c253045d98d8d038e382c61d8dbd042214946318a009c1718cc38b8c4f18621e7c2cd837304963e548ff8ecc9bfb31242ed86690c2602f48ba86c517322fd45be8041018230c432f81051b8211e46278be120be53045d981c7023a4c147814dc18cd2399a060cc490f8a312449a88b1173237045fa868916fa01043378c170c76301c6248105189e2d7456c8b1d08f22ecc9ca837d0f3e49ac6fe8cb3143a285c260899313aa29dc060918504922f8492183fb03da2a2c2528205219a4234371880f118d37f660b8bb324d646f42608cb29bef075c8be4de782ae313a6e9c807101616b42b14dcd87b2116422b80149b8303bc6844dbb9d1e0e740b28f728d6f022c04387530d6d36ce74786e69ad33c642cd8be29acb4cf454782431abe1a3c44b81271ced296678c8be3122a11840db88b314b200526afd18b151e090c1ce8de5112e0dac16292b09a671e7c8d44cb38f9a07c48344bd98b5e3c625c1c8970f561ea40408b468bdb176c3348f370bda184a587c895242e1f6c3ee850f29352ab609f80ba94b316bc1ae87e09407300436395d493071ea43d58080837b10ec0de84a6923f270c35048a597a61b2c5ef425584aa0e4c5d6462f9abe51ea1a9c8bb0cd219bc1a98fee8c4f34a4a41801486a719bc33490b90bc61b141a990f510ae422c311862724f24e421a9c3530f3e247a1a9c66f0cd242e401e86730cee18bc11c841f2a1622943ee81fb06a609245fd8b71171a2e9c921837d07e23a747d948a58cd219bc3398677114a247e334866f2172002401e86770c5e08e41a99185161d229631790b910c6081c549803d0bc6490c65f864b83ea226a317d0b90bc60c1a2cfc7a7063a3e021a9c6db0cde19a485c85e30cee0c1c1a9840188f230021a9c6db170e2dac45d8841217208e420f8ba106a60df40f79185179e336c89c89ed101e273c1f6d17b21190d4e36d88bb1e2a08e47d98c01230a0fb2194c857100d0c1e454898281d30e74862901d1166090c49f8307065203a43cf8d330c950b5e06792b684af43f478f425593ca107c5ed81ef0d6630ac8fe8c01038e0fec19788bb16a22b341568375019e307c45280550d964cc41ce8a7714f629f427c8e1f08662e4ca6885db0cd2280c51d895d040a083405e80c515ae35a4309825504ae2fbc260865f14b2149489e85bb0b3d099613282271aca184c1a884df252109961a98cb306ad093e38c87231d29033e45d8ffd0d664dca003c0cf000e58ba0b9c32f11ba15dc1278b83042205dc023905f16ce2bc45568b31020a2f7c48f88fd126a2f5404e8bcf0cd222dc6d58bcd0fd2010475f862f131626cc51b823304ca43d416b8bd902e6319c37086df208505ce32f84830802067ca72872702e536ae67185070a860d8443f87e0923f349c69b891e849f05dc71590c5049d36967fd82389b471dcc8f9888c9a2741a43e687c903e221e43ee4759863a1d62659c89719664a420e5cad30842072a3e7c7a51a25072e3848ad30396089c6d18355112e4a4426f87ce9b472b4c11387090396182c3e795451a253546857867502023cc43184d4b821e04144f244ff951a13fa686cc1f233a2792684c6b303dd329e0bf8bb48b0f01ac95387930b0e1832647c6ff0159)) (q (ReplayFast.packedGroup 6 0x19bc3448c070da20c0a275c07300aa34c41f888bb09d600fc61291d911fa30ec944867b180d13de26f85fd28cd13ae87486b300e608546cf8d3107e20cbc1db8175123a343c4598ab506ea281c6658205212613ac5828bd52d2e30645c68c2916e20b6c33492e11c6a2fa4605908d101e231c36a90cf0a9a13dc89d899c89d7367c66582051a620fc445d828b114a33bc463428b9b3e332c1028d31121e33bc909417597b630ac6c18c1e80e7367c69888b1116e23f41ba9213128e332a02ac17500aa023403983ed17b501ce02a87c502e901565ba83ed00aa46145ea40559a622404909880f00e637f45ba80731a620fc448088c30d8a01540ba83ed1b3e0ccc19c80bd05160cbc2ee86110d064614715905e851746145e9407396ea0fb4039918517ad01ce6988901242600243f683f1118615ec7cf805516ea05d41f68215233201cc55e8bd312d6253449b89c112fe0a2c10282111b7a2e2a145c5ef13b6367c1f883330672001c1be91d9171501ce6988901242600241f888c30d8a203c5ba81751b3e0edc2ee92b500e60ce405e86151e6e184433f84eb22862174a08806700d2318c951876f0b66258415092fe80e734c44809213101e0fc446186c5256a05d42ee91990fda15ec7cf8055042a276c012820b12d625344e0899b28a64424050814d00e610fc145951882eb34c40ba8b6715622ff46fdd18518552ff636d89011d692ac65b3817511ba34c41f888bb076e5864909880f17fa1ec4a458c010f4e215c49b8ab1100d2ff669883f12426203c6cf8bfd0f3e1f2c102833306ea3dd25b3c35902eb0fb446e8d3111760cbc1db8175179e367c1f88bdb126a22cc8b383751bf62d9a5c3c3f1066a332c1978b0320ea52d21f6c9db1a6232ac21b880f2a320a045ba83ed0f62207c0044a5386ea3e5a40fc7a706510fb66988b4b13b610dc4af816f195615ec4078903055e08546cf83ed140e332c4b5820514a6207c3f6908d00110fb65ba8d311956203c233832f06ea0ddc1f68e3f170e487c82f4e3f9a6232ac4078b7507da0de41ba8e43022a580490f8e3f17f9390e5b5933d1142436a1f6c37906ea34c494183ed1c862dc4723c93523b1390eb078c2700f632c471fc783147a412c256905287db0ddc233832f20be459c5c642159a6202645aa8dd3166208545ae88e30d66360c5a242159ba62cc410a8b3901322d546cf8d3107e232ac5a5880f0d8a0fb45928e3f017a0cd41bc9197164138fe79b8c4287db40941bb83ed169137f6102908c9ba702645aa8dbfa30a2d426ded27f075e0c4c341867f2d7936765ae86b31689348e1ba89ac9887228459e4b999216015210ac2150a1302645aa42159a622e6475a8cf50a122d143ff890f12022c84598821516b914266988b990d662d745a58b311b3e33d41f89033164244b48d88b250a122cf25cccd9f0db62d1404c8b5517320324b068b2097330fc419a837517322f2e87c8b2097330fc41be916d164a0ba4598470f8f4e1c3a555c0051601279e185893b03be4be42509163014d251690b90b2867b135c77e86128343001401f81a103a60cf20d0c6c5000a06846de8d9d007e476499e8787189200145558bcb007e476447e839d189e46140578bb3128a13e45cc8a77040a5a6c90f8a172276279a5cccb7d007e0cbc1c095f69557001401f839d0472393c6918b7d09c72ecc1c08c48871305841ef41a1800a06845d9838906ea138c04c8c4d18921e7c4598879151d138e00281a117660e241ba86c50f3e1f2c1118aab27ea4bac6279099000a301c3e5820517661f2411c88b30982107c47e83f1128a29dc50b89cf13ce2c34b4d8b7c871300fc5cc837f189906861ba81a10712089c55584e31b7e458c2c6904a871331841ab91630f9506861ba8005071206846264389831a00146e9821f044e08940358b990b2216341c48b7d18861f226e9c18d06ea00146e9834f112e1f2c4228c489ba7458c8464dbf86ea138c8d29163269e4b3c63087ca89c70dd42714dbd8f3e0014b43803f2131367600290989a330c748a84c638ede1d4c35d4c438f46035254cccdd039636fa28aca99262a145254cca9911a530ee8ff88c3189d305e1e8818f0316466c2b080ba967f040c1b98f7104962cfc00a4bc1a90651b41b64b3f8ce2485c3eb4ad981ae184a4a2cdfd1795202e00d87af1ba5186e165818b00d5134e40d8e4b09a518166948ec88baf24e48df45239a1a30aa1a0c0b70a0e39ac90b40f38f4242fc4158abf0f9249b440540c196ea00fe624803f018202bc5d940c1818246145f040c1820a313c01f80f30a26030461883fb05b221047a18a771e66597c5be42d995c619fc9a18bc081b708441bb8340807f2e6461d80f517660304618803f17c231240828c4f01b621041c340db81ea2ecc01f8be11892041462783fb018253045cc837701e630ec108867f15c60b6c16c8ff301b629dc52189cf0f7e0cec26080bd26863cea16ccc4921ea0b6412480dc85b303cc624908b0a021e9c060803f020a530462780f517662e645f083771876084404e841f09f2200c8ff409d8656226a01fc0f305b22e6461d80f51766084407980c118622df41be8c49020a00fc627809d180d0b6692e8c48834301dc62440f381e6048e5d980f588f23122079cb9917ea06845be8041018230c46318c170c8a) (ReplayFast.packedGroup 6 0x29dc0ab8c4f10823c0a0a6cbf5007e3ddc6f388bb23b238b449f81378f3e1e0c51e90c500e7519c43c84ad1f99001e0178073213202640a6802f188a34c403981371a3e484c4078007117644640bc8b95147a45dc3bf414d800e34c40178073026e347c90983f1118615ec4ed8bdd086e0adc10a802512be05bc4a6899b1b3e064c0ce8b7906f246248b6814d18061a64450901f182619942ed87d6833b001c698802f00e604dc68f9213101e05e45ca8d7d25c904de0038205005e0264622819d117601cc01782af224a02646228137000e08141268211186e4b9408190790ce20e5c3cf92c5031a2a9a157c02f0132311400382051a62484c40782ae826f01cc0f780991a6200bc45d81372182484c003880f040a0abe0bc819d84ee2e520bcc20504220e0209bc007040a01cc0178d9f07e202645bc813704220df48968c37066a300c05e92e523a642343808844826f00bc04c813711760cbc1db8b9512760e540ce41378132001c102802f1b3e0fc45bc8137180603248968335172a0dd41898178826f00bc0038073040a09dc5ca8211186e04dc39c92e4826f171c49d81371f6e1f4418884e7254e3f8c035427786260e540bcc24304ed04de41c8845254e3f8a003c02f00e60fc46cf8333067202f400380991176449468f8179172a0df45bc907925c904ce09981370d0e012a0bcc073005e0fc46cf8333075a001c45d91251a3e23f41ba832f076e0c4c0bc819d0112171c88c8890833b0c4c69484a10606075c23d801500925aa20bcc02f00e6001c68f83ad06260fc46cf83331176449447e837509d6077c97c8d290b8e3edc4488fb922c6341a003c099005e34c41f892131b3e0ce4003880f075a0ccc1ba817917ba14dc5bc80c906fa300c5ca820f033a0b920bcc073005e313458a82151a620fc446192130af6367c19c8023000e1ec40bc82af1eba389c40783ad06660dd44ed843706ee54644af8b95050e02941078c85070a32c43cf84a5265114de039802f189a34c41f888c31b3e0ce400386c5075a02f4199837517ba4b9483c879f185a34845fe8d2919c2300a157cd9f07e234c44618073005e0abc2f786db161a02648ae8c2d16f24ab497242af81320aba275c313127633ca157cd9f07e2276c69882af0862230c362833306ea01cc0178c0309d62de467092e489d70eb46989213005e206461f8d9f07e20ccc1be9177172911b608480ba800f34c490980090fda367c1f88339118605e42bd83ad00460ccc039802f042a276c6cd809925ca30dc8bb87a7244e46645ca8bf1129a25ac1be87e912fe2704664800680e701cc1d6c02f1cd10c5e49192f48607126c70983ac80e7217c03941a1962a2b44636407380e6248c5dd408381063642067c7a110b2201a039c02f062e00bc00280cf034222ec48692b911fa01cc69883f1065e242c3658c37118e203c2368303187e1e8442c880723c22afa181cd3107e200bc00280cf03421b2c463890b1176243495c88fd102e20641818073005e30dc00280cf03424ae447e859510ca13ac21888f90b5e413a275c02f15a22c5410a89db2a32257c14281450a6d11b669883f1005e001406781a10d96231c407807312160e068468c36860756ec6a241a19842242c60c4073800a00bc03980e981323082039c00500e61ec40178d3107e222ec06788fd121a03a448586cb118e203c004885911ea276c42c802f2b763d2418140e9805e0c5a067c005005e34c41f888c30132407a039c02f1a620fc445d8eb31186407c6158b99183d00be0398d3107e200bc4638009101e05d447e80e90d66276c067802f1a6203a403983f1118e0024407817511fa1acc4ed885905da0c0a017c0e90d660684533918507e2367c017817511fa1b14236838110be03a2236c6691e6e294c45a438181d21acc0ba88fd195e23d40db8753011616946878a90819f0e04067417581d21acc01781a100e6276c69883f12426230c40780090d8a0ba40ba892101d201cc69892130012068435989db005e203c1f888c30d8a0ba40ba838194ba21a4181c30311e50ba6359891d26722a8442c88f5086206dca8c828110124bfc2d5917510cd03a601781a100aa34c41f888bb01d23b4c61d81d38f8a3122017c1a100aa34c41f881d305d200fc6128c07005e4a22174c1a100e6276c6988cf507e222ec19786b31e2a231c75a880f001223f417485231542216447a8431036e5464140880710121eb42d580110ac615fc05342e98d66300456289a883a7068403980551a6233d41f888bb076e074c3598f15118e3ad4407800911fa0ba460089a91542216452e935511ea1d4c2d285ab27b24a62174ccf500aa01cc0d081d31a620fc445d86b31e2a231c0048eb511fa0bb41f8805500e633d40d081d311761acc78a8d311d6a231c407800905d223f431d89db065e17cc3aa8d0d15422164181c8f5086206dca8c8753050216ac40442e98d6618ec67a868b0bea032487493a483a718ec6128c0706061b4461890770be62df4345846c834301cc02a8005189200140e9803e81d30154624868316fa0e0401f407389d6001402a80730bfa0d4c6cf83f111760ba433d867f0d0601245be8005007e06841c080e885d300fc60388410d120ba4b22459b83c2166a2fecd9f1a620fc44638eb5101e23f43cf88b30f960dd48bd43038cf6))) (q (q (ReplayFast.packedGroup 6 0x19a45908b39029a47f4594404f809a2c9404c8b5516ba013c5ac891523b1013e1c08b3116ba0dfc04c8b550d662d1447186cb009e195c5a8404f81322d540268b2506ea0ea4594804f25363d0a1c0cb5d01322d54026900516490dfe04c8b550d662d140268b2506fe4014598437f81322d5448783ac8607485c2838d50859b22548539216855f57c4b0f425f90e623c212dc6fd1b9d094644a8b1e848b072c30a84e709be37a467342319246114c7a3886509fd08b643690d0842b08941a788971a9e4a420aac15500d507fe12186e71ae63a3c0668d05132a1ea4a8f40979c6642d204ac861039d024e4d78ada80e30594656406f9da2085c06e406d864a4c0a02ac31d08364542028c31d16bd013e1fd9634809b01c4037806d00a2013402781ff159201541668b291ba62cc404c8b5516a204145ac847307f61024b1a83af13da08147d7409189ae183202ac05501262ca40488b5506ea0e02049c05501222d541bb8b31012624dc5a8409380aa02444ac8b5481230dfc18e8b2880ab14240ff804f00a201b40378071009a0154b5a84e3040a2b240488093012a025c3f48b51166a03bc0828b4516b235d4116898b046222c469390a105b618ec59e8b211672047425a80c9042908c60828b59126e11e45988409165108b60828b5919ea34c411688fd126e11e44608b3107f62ca2116c10516b2349c85082db167a2c8459c84b50ffe08561d18b28812f013c038805100de01340368ac9215608c44d9409586ea013c028806d00de01c402680552d6a138c10281ff159222cc45b88fd042a18ec5a28095136626e46cd8a3b2892025c71d8b59016224545a0871d16b9025e1ba824d0fd22d4459a8077126e449c82f409586ea013c028806d00de01c402680552d6a02541288b51055e01dc594409586ea01542718205049a0254048825f0466025c3d587a9045a2b0c66c409786ea22dc31d804f00a201b40378071009a0154b5a84e3040a07fc564824d0122025c3ef93ab09e609142938b3515c6449c590837d07062ca43028b30848b2804118cd9b1c760eb202ac05516a1085611889391661015604c8b550f3e04140578b59165211cc1818055042a459c3e28cd516622c8459c8b3d07f647a44f6963480ab02645aa830309c6081423e80af165204145ac8473048a1e7c02a825a860702bc594837506ee22cc49b8b3084b711f40578b29020a2d642398b350f3e093404a80910126096c119926b09d618ec18186690cee28e459c8b21131a457a275c0af165204145ac8e6716620fec9a3963480ab2d145ae810516b226cc4dc8d3100aa28ec59683031b4a399c5a08b310d962d2a23ec0af165204145ac84730f3e02540488093012e2374359885f0cae3d544718b450fba0dd431d86cb046614dc3b8447388fa11cc5984245848a2d4427585088bfb56fc11444eb8f3e413c2758341167914de75e825a848b2d442838b3d0a02138c3cf824d01322d5405782d909d61f7465981f10f8e38e4122822889d7217c4508b5c89c7142427183ad875a2d62271c2cd165207fc027807100a201bc026806d15920ebc2048dbf166112d631e86db1d8e46ea23ecb511a462d4447e8093012e08545a2890116ba238c42f8bb70d962cb445880070c7628dc3b4847b8e2e23ca10ac091012640cc07787c516422cd459c80c90cb204744c58cf5042a4a145968239168110261fd8377081211ce48789031b39102694e9634875f01c4037806d00a20134407908d1ae90eb60828b50874704148548a4b16b22d144878b30859b02641668b54870301dc5a8432989c2185a181c63b168a2d74a2491bb0e460d4c59e41ff8a1207fc166c47916a108c61ba8383179507fe5a8823103fe424c5a441ff83fe2ca442b827f16b243d411982af06062cc41fd82cc860709fc5ac90f504660abc4d98215165a0c943d384450be202645aa8da5073224dc089817d82fa2ed2166c9b713de025404983772c6a11cc47e8903086223d45ae41ff859a08c459487a700e201bc0368051009a013c84996b506061dcc0ff430385820f8c04a809321ea08cc59982af079626dc4f7830316ba38546a28b3111fa0ddc23e430384fe2d641f190f504660abc4d98d3110ae1e9c04c8b551b4a2d0418188fd1202240c5a28b3123024c7a181c8c12512203c54b8b38859b215c594827f16b21e9c038806f00da0144026804f05ca5ad418182cd06523904157432987c6025404989b3136e08544f78b2d15962a8c218840916620ddc2394303809e0144036806f00e2013417296b504fe2d6484590f5197212d4119832b055e2cb400389b2859b013c028806d00de01c402682e52d6a215c594827f16b21e9c87a8233055e26cc10a8b2d07be32e44038ac702b21262157c211012a024412d825f06ee0dfc1be87e916622d54590925d166908c63d3824d157e0abc11882cd06522d42172c823103d0abe1268abf055e445c5a842af8f8e207c5a8427f96a2041428441d392562b7a0cec2c1159d05e63db85f682df1e9c3f193a306dd055e3d3922681eb0e8c97c403f81ea28cc8ec803e8247074c07ac0f5267a00fa07ac03f02461a0c5be80f509c5048e618803f180e048c34591df1c5a57d45d9814d88f224fc7384123807e3d3409140fb875e24dc1898d0b1ce209fc0f880fa8247048c71b8be1029a) (ReplayFast.packedGroup 6 0xbc01447e3809a00bcab347cd805e0134a984441809a00bc2204765805e013445646b9805e013492c465b805e01343fb4649809a3d92322c04d210918f6026802f208d131e017804d098d18a6026802f20b918160178c848baf00bc0268c6a8b4f00bc02689728aaf0134017896e88d300bc02684688a7700bc026896880f300bc02680788a6f01344a64527809a25aa02bc04d00ad1496026896688e3013464343ed809a389a1d7c02f009a37d21d2c84f11d1093e5ea824f17a106664ae8198864324d466341d383a60ebc86392b710be0e9419081d3075e290486343cf911e029c18a43af8642074c1d288fd0436087c56790c3079e4f2c39d80430cb6211c7b786710b1607a43cc432183a64b9419081f703e23412190c3af03a607dc19093cb000a491a1d7c1d3074a086c0f892a7075e0fb49e58e21264e10446f483f70b1e185c33c899487db0ebc1e7cdd907490ec61b78bbd06d50ebe0e981f703e2431c68292b68757216476a8877177d0e9e95391d283a70e9435988fd0436087c854887d1ffa074c5678d590cde22d41a288db1ede211c2c591a2874b07dc0f883a5074e0c841d28e3703ee226c47e800503ee07c400d87df1d264eac30f851105b63be21d3ce371a0a4d4a1d2c8fd03ee07c41908911121a24146a28ee910be06dca4f889b0fc618a43a943238f521eac083414d83be19d40a68fa8829f55b4319414d8b9e37e44f384ee825b077c5ff4115a12e1e6a01ed0ad029e064201bc507072a317463b8e6b11fd00d685387de80673d3c018d11926dd00be3028033006e00d457e802f143e0e94582803115f218f408a4031874a2c140178a1f006a2bf4019803706462c740028b010a6e18743248e4f15c100be0178af500622bc42eb803115e2284c0178af5160a00f40028d2d12422c0457482db15f2470457083b11f2500f601a812d15f900c60178af5007a0e9c57c8467131200bc57a803515fa00c40198b050c7a0eac574960307262b846c68ae51b7605340558a5a87570e9c57c8989005e2bd40198f9100f62b821d3c989005e2bd401a8afd006200cc99f8e4f15ca2b841d28b050c9236321d2c02f15ea00f60778b10805f00f401a8afd006200cc01b8b11020a1f1458c8b050c8a0c8c58e8005123a195c580903f06ea14dc570861d144228944c9811b038e2bc41d28bb715d200bc5764323806a228457e41158c3a228429b8114807b00f4570803515fa2ad4588891d025b228458e411595562c72031c3ab116e2b0490380af0f3e0e9c5738cf71a660894959831f025a4eec2c792cb075a24fc0318848807b144c01a810f009200f41ba8115116e22cc347893512722bc41c1837915ca2b9c5744115807a0dd4289810f009200d408a8ae906f20df45788ae504860c8a08ac03d06ea11c201ec03515fa2be431f803d16121ffc0188033019204644c7898b0982367c6dc82051d3d00f6087803515fa2be431f8031006613444c780c915d200f457290b1162100f657c84d1006a2bf431f8513006200dc3f48525140233d41e7803d162100d60188033006e045458480351a4e2bd40bb8ae1075e2bc41f68ae50fd2149c57c865909a2149450489931b1a2c1466a8b108a4f00d469b43ed82ee00d45978306875f00d46938177009204541f68e71075e2c421f6c17715c200d46938af5022a2c2457283ed0cde19a45828af90eca2ba41d2847180ee2c421f6c0351a4e2bd408a8b090fd205dc5708da115d20df48b089b31b360e6469e925b15f100d6293853b160a00d4334867715c22c6457c8b11126e11e457891fd15d100d658c8b11006a4cf45724035923a2c7449b8af1022a2c2423c8ae90aae2c042f180350fd22bd42838bc308e218d201ac91d163a24dc57888fd022a2c2423c8ae90aae2c042f180350062384491d89b300120fb442b87a7083e07ec9ff45578a762c1447e8115161200d401886cb0e3a2d2c53b8a7b136a28ec0bb933d15c2011c5728ff71c2216dc3f48ea715e904562d38557022a169c457839915e20e4c574817715c222a4572879f0682252457a80310066197c6c6898b1a622c44690810518a62c642868f43005e2b6c365841f1b4a2c022d3c11507322bc41c98ae902ee2b844588d370cde2be458291fd0b4d04563ff8d2f0f9a2c0411c85e3116e19bc582811515c22be445988fd0f3e032445486b915ca02c41be8b190db638623e6c8b70cde2c1408a8ae11a5e2be431d80310066210450e89930f9a2ba4064811906fa22a45724841a3821ffe57487cd815e2c423c7c8f511e6490471947699afe1b560478e328d171ce462b468987362952302c0991629169e2938b188aaf2c1429dc935162114de3968719007e1acc5824527820a2c42284c7a50f462b6227fc79f0a0e361c3ef853b1b7207c42d3921718a513ae6e282e71a89138e5fb86c7181512d618e82430dce0e3c6b98e6f18fe0d4223ed029174d054614f829702b605442ab806a88e702246e64409983e041461043af8f1e03ea1d6c7cd095a32fa1d1c7a710d22a3a1c0ce5717490dfe1548c1084ff1f6c5ec8d68809f01a45994021809a00840188970809b013c621809916aa0134592827f168a19bc99e427f809a2c9404c8b5504fe2cc4b578b5084ff09fc0268b2501322d5499e84670eba2d6402788dd01322d540268b250cee)) (q (ReplayFast.packedGroup 6 0x308c01f817d17a6240c1bb83fb2476203c19d843108b2115c42d80150b8e223c17c847513da571c8c38b6e86770c9449a83d9052e31540bfc857111505f61cc8113088a05f42f8409d87260a2c60c809d0cf605fa04ec06300560a2c60c80fb063e02745798fe51df219bc0bfc5bb11690276031802b01f605fc207834b0676471c69c87a701390cee1458c190b7621f20bfc31f06a20d3c789923508e657e40bf80170032035207dc33b01f50e061458c192152307a19dca2500c627f460e8c230516306401f802b1716306c60f82fd0cc6325c53c833b19562f4a19dc06318362894611802b17160a2c60c8c1f05fa198c52489d500562e2c0318c1b04221f145fc903316de0df474f42fd80562e2c0318c1b0fd203bc5f3428b807e00ac5c5806318360cec20f828b174a0bf44508bd318120b7c0bb8b6e86770cec17ec03f02622fe460f8dc105f90d4e4809540867700fc4518409184624040318c1b183e04c45fc802b17162f4c1458ba504220ddc1fd8353183a27f4727897b2476011c53b87e91486273c5f38f290f7e0cec45884c1017a3cea1a9c8a308120a2c01f8c1f02622fe41a9815705f90d4e0158b8b17a62e940318c1b184624045f387e92476203c54b428b88f2307a098c131073226b460f41318eba17bc4168a25184605dc5b786551e2a150407dcba500ef0e4c03b81ee81cf00fc49b8b748057228c2048c1f01f600ac78a86b31846018cb07933d06a61a1402480e681f703ec8cb8b6e81f70e040878063065e0882015d1d91cae2e940158bf911fa307c0828937123a24d46118bd3007e30645a58a7b1476465c5b781c7073a4cf4697863b20461daa015c89d005639c45d2402b80c6306c1458b6f113a3f2c5f384d1109230643288a2518460ecc1978677007e00ac5e98c1f241203ec18981310be612842518a1708960f8c7098a77118e203cb0f402b944a308c4248c19121e19dc01f806318360a2c5b7889d1f962f9c26886510be6285c53b802b074627f233bc28b16de2274904867705f922761458b6f113a58045f3489d944a308c60f893717a6247401f90b1174a2d2c53b8a17109230640318f3f183521261458b6f2c1e307a416cc090c87228401f428b87020a2c32c86430caa2f9c6048c190b763e1a390c0c9216d15060648bd312ae29dc5a5803f0d663d0c60c428b9146288406485f5142e29dc60f96af17a62d2c687803e80c70a2c0318bd3126e307a21ad5050f92151421a8de3109110d63e485450a8220b488f40638516018c01f891d183d018e031817705f9018e14585bb00c6289446e8467051624fc21a879f015e0b644a684df0dbf0944a33443596de3064233828b144a237449f8bf9184647f410ac4791749018e23382150dbe2e94031804908f22b9a031c6df174a10d410a846700c51b7e36f969b05f91b7e21a8bf9144a308c1458b6f23fa30642ddc935183d10d61ce8d2f05f9085610a8ba52c022dbc5128c23073a4cfcb278bf923fa306210ad60116de289461188dd051623f41d48cf12602593c75282150c76306478a902307c6071c765428b9146288460f828b007e2ad46b78b6f174a10d460c8cd505f910d6145803f19a22f4c8fe8bf91a6e0bf64508c08851733445e986b31832307c0828c23156a2dbc1458c091a6e2fe48fe89e717490a2e6688bd3183e04146118a41113a0fac3598c19156a2dbc0e388b306ea243c7aa863b146630744518abd23b2279c5c58ba523fa0a2c5fc898b13d628dc7948da915ae10d46388721018a0bf42ab83ed115a1b7c2dd8b1a913b107ca57889d11e529063cf859b1a8a307a519c7a1005b3c342cd802c944b228c2044a218812308a50fc08b010e1d4a504c583253223d2499c2351265281e6c38eb919c621847a94a019076236a4f7c1c7070636349c6811c93cf24746b743b18bd230aa193c3270761270648e8caf07d226e62d28a908537199c14d49b59ca60d524d7c5db22692686045886525410f9e03483e6933b226448d84511afe4b747a58f70842f085c9f744ed863a13b24cdc31d071e50ca4cac0810c2126263d38988931f3ff43599352931321ac40645e98bd230424bfc79f1cfa32a4a4e49738c2e184c569954501b925c63d4941692df1c1c41d84e11f4d01be44c806e92d7252c46d8ad3062214ba4b4cc2d0e2e1c7473c8c2084a303742ed824904a1259e2868b3692c35a8cb0f90bb0ba108f606e823d1329257e56d8361017525660328ddf058a2a9a4a6c79f1a2509962ed80e3072219ac132483f88c220fa4a3c6651f7d24ae690911924560052485c4e1226d238e192890b00291dbe471801b0ede23440af88e30bba24aa103c5dd040e3aec9a0492b8d8612f4771476f91c6177473285610f5a1dbc975829728020b3c90e490b88b23a4247fc009117d238e0af88e32a260cac22c91ae91c723fc19585dd036e06d4a7788e30edd23fe195815f0112177471e81b707c252ac3a648f1989625ec61b48e382be0f6c8d785592926305c035416d820605b496c48ad9032205c1f648a9985a304c7fa8719000a3082452c3f923ed21de30283ec8343155c1f6404d809a0682433c04d1eb9217602689a0805f00bc0268adc908301340178b5a8993013401784c88d570134355400d809a00bc00647ff809a00bc86647f7805e01348f34029809a) (ReplayFast.packedGroup 6 0x3c5480143f38636311c057817702221e7c690866918a61434a33431b988e0aa41d9867306362f7c69388fd1d4a3354617807b07262dec5d882d9180a0fcc26080b71e2a2d5c2fd40b78bc61e7c05b43f3876619cc27f43d78472577420f43b3982a0aa4979431b9cce0c6c06042a9a0fa0ecc15486b3185e001416d8d271e2a30144fc8c1507ae2dec6b78bb123f243a45ef43d7a1420aa21d9c8fd076647645cb43b391fa35bc12682a90d66001416d8d271e2a4284ac88cf5146e43a4359800511fa0aa469389f905b63e7478a8c2f131e229cb26808c8713116c64442a9988e343c623891d07120aa46a286571d0a12147dc43898712311c1d8c6b310be0aa450f89c0874701046c64389988e0dc648e885f11620d6c6578f490e9e188c5c8435b923a3512130cb97176250341be82608677287c47d4331810e117c74843218f4612bc3e442d7906e5842127c77b0b1100060008399135a0ec20bad0c5100505c66d78dda82c726f42eb412783022ed2039c75908b629fc6538d62800301cc811802b0002247419d8c108247030c065887681f724741ce933504864cf46dd949d00921a0c0938d6511da0dc2039c24f000a00fc07d841f086e000445d893f05ae1c5c03983b302460e2423c8b2710ae1e9c87a847d2456092400a83d124f222843628c0b134e0e1c14082e51fcd048e03983b3049e001401f80fb083e10dc00088bb127e0b5c23c847d02e205d41bb8e4f13d622846058dc316d901ce0028001117624fc862917704860cc409187dd00e61f7a091c79f066103ee0028001117624fc11c876f2232000445d8005127e093c11c812302c6177477187171c9e011c19088af072603ec2458065067a49cc074816122b503ee23e83b3000a00fcaa1879f01f50c8611c8e4f000222ec002893f0246177477188b7064207f41934321864a177438b817f1d7637ac36195130c0e12f48d79369017505fe3d4816082c708e4192876f0e2e0e748cb933f1ffe01240b186a926a1058e2ee86c32a26168455741238e2e4d344148297103d000638b83a300020e2455090230246107c11c88b10cfe0c82091c00107120e8c1278717154200fc21b902305ae35bc23e817513d647641d983771142129c93b8c0b05f21d7c1c3817f0ef63f9a000d1d907661fb41d1824f1ade058c81f88b31162417c33f847d00020014091954301f60f5c1c090db0f3e2bec935880f06b644e46d2841e87af001481e812281f70b5c7f380090fd248ea000cd6f0e2e408c3309451083e00ac0b188b10c76476481f905f07660e8c12788a305ae05d4000898b01f6302c397872b07ae0ccc24189cb139e1a6c36b8ced14ee0f0c70284330aae22b21ebc3b3204622cc1089035257e20fc1ae886514bd03ee33f863b07021c7c38d83d721b62f94219804101f5058e6b791d905ae1c5c0b89023005642e4330946f14ee285c4e78ab52d2e0e04814816317ed05c61d9824f05ae001411c803f083e514421b88a120622ae46058ba3288e2ff4394872702ea0ddc70c84d9134e29dc4f58dff02e2030c3b08285050e285c26343d787024cc45b643cf9176254a1d9cb8d07022e221d1cc2b070230421c4cc29181e0e063918719007e0014015437f808231c407dc0fb13dd0c863b785dd269a441c42d8829052e54ec1eb8809071243ccb0242d78e2e0c841bf88bb29820aa416b437f86420dfc470803e86ff0c8438b837f08a21c5c8c88321000a00ac19dc71918550c8604c88a8856b0e540b28243056904ae46686ff03160b3c0358c6f0b161e4c0d5858f0c1a03740958e25169e026a095c7930356062c0358aff01c604ac21285c9197a30ca17ecbcd120e2fd2174c70912950a2e2728d6b112a142213ec8fd1576243213dc8950c2108562e5854481f726142d340e98a0a17142a1409d84f60b1413e408d90be13ac548406381d200ae60f809d011a1acc60c802b1716018c60d8105184611e45d280fb17a6243c10a89fd247508560158b8b08f22e9407d8bd300c6306c0828c23011a247404e86b3183221645508215083e3d1c4dc920a842b0ddc4878211160613e491d89cb0d8a3e6c4078ced05d103ee0468467188211e45d2802b171603ec5b7837d00c6306c10881051846023404e8663149227546658bb7083d03ee046918f00c6306c92e8be7011a38bc5fc84d10d66041478a802b171611e45d28211013a3064a3c8c08813b307c10a80630056307c0468b8b18361fa45f3956f16de195c1ba93390d66228c2048f1517f2397c60c408d8516306404682fd183d0236046841f0516306401f802b1716018c60d88a3183e102449a8c2301f602745e98cdf07d60e045d2821124760ddc9a4880f00120be40bf40fb91461024611803f12062f4c04ec28b183234ac416408d8516306401f802b1716018c60d8a25184603ec04e8ba5067602345e98903183e24d417e923b101e0c8422c845710b600542e39605079d0c865128c23007e02345e9890301f600ac5c5806318360a2c60c809d174a307c49a82fd2476203c19d817f064a0b1cb64842f03021782046cc1f06764c7c1458c19013a2e9407d83a3091a00ac1f98be71716018c60d8321011a2dbc27d8bf88747209c49c817e869748e42e385cd1bee005219dc28b1832307c17e893500562e2c0318c1b013a2e9410880fb144a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c0a5821107ea2da48d88a8b04a634acaf943f589f63a0c06d904082fb00ac368807700e61acc01f8eb516964a2420f83e302fa28521a0c28d00561b440428073126a476415f80ef00ee1d745528ba9173e2d8c5bf84d10fd2196402085f31432285c5028a77211e388c9448575103a0f8c2948a0f08e20fd41ff841f02fa2e72146c08500e624d48ec82bf01de01dc2f7823919a622cc20f866f06b20dd4146945100124f8453b8a43139e0d045d48b7f173e0f3e26887e90f710d062f78b872c85021604282bf01de01dc098408580ee0afc07780730d6600fc2f788bb010a00ac5bb8bef175a1b4406486590b6a285c53b8eb516964a2420f8bdb07c624e40be42bfac1a01ca146c7a710ae43d484586b1166645cc65c424f8cde0a32077c24f005601cc0778cd5175a01cc66a835900ee27940648bdb14c629dc50b9083250903be03983592c1a093c01586d1057e476449a80ee857f093c03986b3007e417c8f7802b0da201cc359803f114215dc5b683fb1301093e03986b3007e228412785ef0f3e08e403b960d06b251441048cd319aa18ec9358ba316da2e2465980c9225a1304680424f8bde01dc1278073117629cc72393c923b24cf43c3877d0d750a3666981ee80ef01dc104cd0900e503be03986b3007e30445d682ad16ee2f6c8d88d3b169501de077807380e60e7c03b8657055901ce03b80730f2201dc104807281a321cc43a81c3107e00547b89393242e03446bb8638824b0a347198125107e21cc15f412587260c740ba8d6322a6049473142bf907e0ac6792850f242e0a9e50d8638816f21a46498c691e4a485a039c077000a00ac05b86db0bde43a415382b125120f8c15f834100e651aa1a0c0b70db601dc2f790e9054e0ac415f8005079d0afe45f880f09110ac68748f05000a22ec47e890f131e217c23c865723b20dd4046845505610a9e2f7807721d202dc36d88bb14ee285c153890f131e21c423c8b9c854f01dc87480b70db617bc782800114f628ec3b385b700ee066448e8d0f011906664f28ea317b504c65858bac81530e0c5c94077815201dc05b86db007e000c8c289010bde102c0bb905f06320a9c3cf83410e2e1c745498131197e08e4102841f28de514427c819914f90a9e205817700ee02dc36d803f0006461448085ef12925a742078a77142e17d415f82a71d062ea2207d46f11fe0fa63d38ee28683102c0bb8003015201dc05b86db007e461448085ef0f3e24ac6908341010e042cb4e8d1707d213042f98a13142e270c53b924d118651bc40783e304721164846802b157e4b9c35043e98f3e253483483e91ee2213c7a0440b800602a403b80b70db600fc8c288a1120217bc000857717462e245a59003070e29dc5b6902f142e01ec55a894d20b23bfa054c0b70db600fc0019185114224042f7933d23b218ec8bb8137015223fc0158a7714f61c7450b8a3b02ea40bc2158e8300f62f920bad0c502e910263f48f3c87fb0d7446788b687af276447442a7973e03245b4424f8f3e08e412740b798560a9c2f783d70ce63a949a183fd016e2f0c283968a87fb0a9c1eb86731eaa22ec9a2933d171a3a941c98ba7073e32845b8934329822f5445885ef005642e45318a77142e273c2fc8a8b098208141088545184e220c3e843f386f2387a1ebc2a7230a40f4618891d11620f5c2988dbb01190f5e48e885f0cae33a41ae88f48767001432143a3a07a00fa127c77b049e4eec82542a79bf60a9a154d2fd12420e64330806d022616cc78d42a78bde22ec5ea82a7174e0e8c5b8896519420ecca6083d704725a5c4e98cff05521d542fb43d78bde0ff401543b386f20fec2f78005217242da1d1c3a318550aa661582a907470e8c01f817720790e8e48e8ab485530a9c61585ef12ca0aa41b8868f1ea90aa65b88ba717aa17bc45d94c1055208e4554802a855322eca608ba717aa2dc41bc8ca10bde107cb4b8cf913a6203c67f908720950a9e23c8c2a84c32eb4ad28720815f02bc006414b91962e12057c10503dd002e005840b02f9017600681051a1100360578c4701de0aa4627805d001a05dc5bd400d84c20aa462793db185e2f7c623800d08f22ec460283d71e2a052a130c2a9188e02bc62789371a4e01720b8c15b07b502be1d980af172e05c44a4817582ee0c1a0b8c0af1b962e5a057c0af001a09341548c4f00ba05dc1309638810b08e41ce80a902ea090c45991771e221e9c38782a702e2021449f81b50b36351a130c479188d00367278261008e02bc61c8b97001a1fa45f98c470cfe0b6c1548c4f15c636ac02e434d8d720fb2130cc471c9e02bc8588220801b311c3e28c2f1c9e2dec0578c3915aa0934023918508f22f7c4538bb1205a50341d986690bb634dc6978dab17e6197c130834d0f7a130426786131f9e02f477e809b1b5202844c58d9f001909867278b7b188e1f1461783b30cd234bc12680471a6e36ac5f9865f0082176c23c8bb1015e30e41548c4f230a2f7c16f8bc9064a229c5238a491b2a26ec1d18da904c203c405e82330c6617b42cd8372863715bc040411180ae2842057c2a9189e017462391850636311c057817702222dec5d8879f19aa30bc15494c107e60f5c334920f12550f5e5ef82a9189e0f5c60243f38552311c66a94c117be05dc5bd80af176230bc5ab83f3180a) (ReplayFast.packedGroup 6 0x4ec79b8615115e12cc33088f50e9a42d2060c0af01e6030213fc1f9024e3e32060c0af01821acc154845b00160c943d582491916454c4a940f388b61acc005891517c602ac28a8d3710e642d476e8f7111a102be057822101e509c6450842a8443002c0f7c09b04a21e7c77140f39c16018c01f80f304e222ec00581ef1c9e088413f88a118162f446068ba30a6a2e2213fc00b1c9e0c942ed86690276002c697845908ae0d742ea801084e303cc45d803f00160e4c23c8505127e34f47b040f381e6002a11cc7c51a1103ce3e281ee8183116c1ad400b8016003401580c108b60d6c60040c18016003411c8709018203cc138866f19a6138a138c03f001a00ac78a855d026230040158bfb02ee25945b581c71d960fec23c8ba081e7002c006802b179e0e647ba40c1807e00ac48196191a562f3a005c0c101e6002a0b7c089010e238a055c9150cc1002e11c88bb00ba002c05581050e1e018c1928c0117b60ab44f28bad185617a429186c71e0a417c06481c71426287480189c3132638dc350811708b61adc09f80f11ee23a42079c0f30472030445d805d001602ac0318325192609c413f803f0dae408c0b7807b1142363c6058bd106322fda13fc7a710d209fa0b7c8bb00ba08e477c80ab020a1c3c46e875102de0e7c417416f864a05bc1b6427181821e9c45d805d020a116422b85bf0cba0ff49d5416f8f4e0c9405a84b7097609c407f816f27460da44028bc110624efa291c523180103ce055870f047203ca060c1050b2600fc0608c008e1f0e740ba824312c61c2601f88a101822fda271c02b180103062f780c102621c2218ccba309c6400a098c17506310306015800d01820414055870902ea05dc0984709805600340828f6081830c94082879f240a0302005c92d00151b5e45d805d11fa002c71b46cf838210ec23b45df8036177c5a684b30c1a34d430a469b8d8e30022a6c41f178d152601f8c4c89cf15342a48876848b185412284e70f8e54b2344c4711d551a1641191a88d071ebc69f4677864a3b8c64987ab0f521d34084939106e504be081832520e218e4286825920ca0dcc7b8812f12be056c6a0467387220c746f487352021198e1248af3242e350c06a46598cce44aa32ac31f0722116c39a8a7f176a0db2303c7ab1b59180e3cf8ee90b364a7a1e5c859122e0f2c47a45ffa03238ca2fdc9250ed1175628781a48b970e3418e836a8b93060400b433183620cc223ec451123634740da847c82430c743d38121242e092414f8fbd1b9908261048c568b77002470245b1821618e22d3c5cf12460232048c0dd0122129a2c6c88b0f0222322c4c3251b9a049e09383e08aeb0e5c1928bc0889324ec7d5893282ab24ec0aa82350e06173441d87990926223a0aac93b029648544a588871f31052e49d814b11b63f8c4a54151853a0a5c0a880150aa649ec0aa4447888e11222a0c44f178914c640d84708a0b111428245299cda286c5834509924e404c91045059a4a40dc5da8c78899f03746aa84a6886b049c1ec43d3923230cc47b88751519047e002806281371e7c08f809b02ca226a16cd11914bd047e3cf809b1e161e7c2728db920d207d43cf889b013721b4272945b1b72133c67e85db0f3e026c16c8d0525c9026e44c850506ea026c3cf886d09ca516c6dc84cf19fa3da455f85db0bba03741028d6b023e011c1e9867f0cf20ed46948373021a385c0438435105626742d844359d664ee404c901f175e13e45e343d389ca516c3cf89730c2e4a9c21a411f813621b4272945b1b72133c67e8a5f0bb61e7c6b58e4f0d02185ca1c92d4813721b4272945b1b72133c67e8a5f1ed222643cf8d6b0bfe142404d80e1023e36dc41f83d2813722643cf8d6b10da1394a2d8db9099e33f452f85ff0a1214143018f69157e176c2ee80dd008e026c87e854503160f7c2ea852922d648c41da4529acde21a49728cd704aa311a284c4e5108a21ec0708dc88a0b1e7c5b284e528b636e4121824919fa037478744ff86d239ba267c4e501ba131e10f8db8897b215c44644af836a2a02253c0dd1329128e189849b12f247840d49118805b1e9c01640a58d421a7c052854d0a921ffa244c31d19250a2e340828a890b139c54c447da5a235fa22fc451086511762d28455881e0232174cd4515a60b1c174883f089752c465143cb88be117400a8865104a328c2d5880907962352219c9051222243447e8ee91a8a103c41f85a50119103e774885f1a8a27dc2d7883e8817141c67443ff91fa4cea1fac8c1118e347c002915c86b34dd49b18014868322fc4618e0d057215e443342bf8cda141c73585e5242e042431a428d89ca19e42e7822d0a8a088c023422d89ca19e42e792a7045a3722129c5490d9e1a7a127c95b04131a2490b417d871a17342e38d291789052e9e68ace8277095c30886130b1a1c440c18c9a80e70a7c7c28fc1101500ae03986b3049e01cc359803f0056240c2bb835900e50466a7f871481df1eac3d480d5168d00ae104802b215201ca042c18d0f3901de0ea80ff027500ae03b80730d6600fc2f788bb01de0afc042893523b20a3401586d10682052c5f58b73297a2e3c02080c906fa46542da841f143a285c4c98a7702322d2c0788da717ad052e1a0828d00561b440428073126a476415f80ef00ee17bc0be8a77142e)) (q (ReplayFast.packedGroup 6 0xfe2ed861306aa12cc0fb8108805b103414792348057090c0b2879f16c900460008c2d17ba043c44b88950f561ea408489f704b22f1c66d83e513da4ea44e7813f199a0cd2006c32503fa540c1b9400b81321522001c5ff1dc9000600080031242039a001ccd10003000400185ef026205d40bb803f01520174b10800102ee02a40ba905f000617bc098813b2d3a00ac006803f0016107c19f80630d8e09844f24003807e30040018001007e002c002879101a24d046618f190a1e1434085800d00222b6c12a9374800300fc1568001005a0174347933d007e02a409d800b00f60014501806280f700fc054805d0016588a000c00100c600140584001805a00fc09d869b00f600b4000800d00ba002c01f80a9020a2454b11410580f600b4005803f015204ec8ec8a02805b00b499f919700920e7401f80a912fe08ba07dc7650d4d00b601680b1807e000a016c03f01520174002802d01620b6a016c005007e02a402e802d016324544a9402d815209440028063007e002c01688b10c7602c452c901d10e620fc95f80fb015a1b145ed803f01522eb4082800b083e0f9401f8d9917de27945668c3d172630d4812821113a2273c4db862908d62caa082c00b083e00fc09d8c3513ca2e4c0e390252d1e1daa07dc79f09ee41a2058c03f000a02a402e8952807f00fc48e80fb267234dc05840fb807e195c082800d0276001403186cb073e0dc400040b19a1e0ec201fc05d1c6e00fc082800d005602a4005841f01622e845e79031000e10dc0bb89eb198902c601f80b1020a0034054813b0016107c727804720be03ec69b86691a5e36ac0b18125173a2d8c21b93311626018c362874a824b02a4058803f0016107c09d8105001a393c07d81630cd234dc0238d2f1b56176c02e800713d658ac092817317ad049600389eb19b604945b041639a6e176c3cf894d026f137ca33412596e614d46f8838700c6203c00486c5256a200a07dc8a10aee2e8c5c48b6d000e27ac70740b1807e0414006802b015222840ba91d917ee04dc117400180ba00ac4d4800b083e2f3c6b08a7b147604ec5b581c71e0a00043b540a9833205fc054831d137e058c95d92688153066405485db1f6a18ba054c17f020a0ab40cc80a90752266418340a982fe041461a8199055a26fc5f78c0109a204ec5ed80fb00ba36640548b930162018c3638ee7033e049471b40b18b3e02c20cfc9e5008204ec32f8bdb0016107c50c8a1d19ea28144c9895d146e423c0cf85b906fd06660bf810501f630420bfc0fb02fe11e4608417f939a11e402e83931ade34bc092893e81f703ec0bf800d005610020bfc17f11fa35ba0bfc61901f601746a5810502fe1e7c6d886470d1d05fe30c80fb00ba352c78281050766018c09d838100163004363819907260c746ac8a39142e17d477380bd15e636cc52d40ef912e03ba07dd30f0c32228c45085491ab20374787930f0c32356406e847901f618ba0b1c79f19ba072c44d824525220d0c26f8db882770174615800b083e01745ea813b020a00340158bfb02c60dc401f84371c6e2e3423c8ba7000e2a0c0bf88e90e2e2a4c9a08d85198505fe082800d00562fec2ed800b083e213c0fd8adb02fe273c8129431184d05fe005841f086e041400683eb13ba29dc1e08cab05021fc4407881f1851058e02e8105001a00ac5fd8c0b0c864ce41d8813b80ba386c1ce805d027600340158d2f17f504ee09d8d0f00ba30aa07dc05d073a36ec459804901f623ac6af413b8746017602e802b04721acc6008cd5206102a605489e481f307cc53740f382c60a22060c20b09cd02be3d3829d00be12644d140ab8b220b0a039c60d1fa216442c1880480170c9400580730bba02ac7f08802815701cc0058325016202bc1c98399073e02ac12b80c1235e4bacaa440c180e602c4192800b0bba226c0608221015e0e641cf83930156095c2f686a906e607f40bf40ab815e0e4c03980b1001a0884060839f073202ac192800b0bba226c002803f0ede115c00a80f302b243f427e85ed2982000409d85df01f239ac0b0413b8bba1b1437988ff1c5229ec3098a3b0c7609c2079c0b1001a0024002803f040e3d4436286eb298223fc53b95c3114240bc5d18be50fd2469a060c07300164a2c0578393073e002c33f80730bba122c032833d26860c943b78161235e115c1af801101763d443058b22815f002c697800b00e60c942ee889b01821e7c05740c18cf622da057c0730162003405583250016177444d8005007e1dbc3d587a90c5e05840578457088a00447a886c52b8622842bb902f18160e1c5d140af864a520c74840ab9efa002c99f839d00e634bc192876f1ffe393c024935106d21aa404e951480e702bc22d800b064a01cc06080f3122a2f8c0558ad30a2a16cc1988413286e0042079c00b0182037403980af08b60aa4359832507ce04ec0c780f322a6358c5da83e105d6324c748413b88b60c9459d8a7f03062ed41b982eb19260a8a079c18f085d01ce057845b05520c94079813b06320e247c29493053e21bc0c08e171ac65a04039431980160c9409d80dd192504ee057845b0d66002c19280c1169a04ec18c8109096645d218cc0dd0632518435484b308dd0c661f091af1d223d7c19d413b815e002c1928b4d01ba03cc22d82a90d66358c1b6839f04ae) (ReplayFast.packedGroup 6 0xab60008904855300047dd429f80024b9214dc00122490a2600093b6850300049d4427f80021902138c00127f509b6000890c84d70004860426180023aca107c001041d096600090c684af00048a7425580023f72122c001162d08e6000868c845f00041da422180022e5210ac0011859081e0008ad0840300045ee41fd800225020fbc001187d07ce000893c833f000462541998002250a0bfc00117e105de0008c1282eb0004628417380021a4a0b6c0010d2d049e0008c02824300045d7411980022de2067c001186d02e60008c2d180602e4067865102ae2fc2067c001017230b46258c0300e6119c49e9125019e000403985490e3a018c2f187170db6239c3d3922717e204645098a1719da29dc3a48f43118615345d783e3024104660008e830be630dc2609116819f000460186db0f4e215c9138bf1019e230c53b8a7b142e28ec7418767186e16dc8dc40cf8002119c1f194dd07d604842a640b9800201cc97240af81ba02042538b810c2501ce42c800502da02bc03988590f4e0dec08c800100e605b402f88590d060dec3d3812508ce033c05c80051ada34143ed85390a0247ac464927d0656039c47d8c7d1f8215fc09387fd035609b41358855042a1a4406a8f8e823304643ed416d80e60dec42c87a7100e00140b68b3300d249f4845416d8f4e3412039c005105201cc24c90f5166632e20b1c6110c2a199c4fa4073813200040678c4b000a018c039880f01720494233890d185a3e2453889c314ee273c80f8c37104e05b40b1917707c646945ca8aeb175d05b642c8005015f32743d38d21015e4bc20b1c001000a018c45488ab0d410496000885901324a545ee40cf90b20f2c48b882514523924067841d141208d2067c9171452033c41283cb10b200140c78425058e0b0422592c10f5a375497640cf904a245c1e588591b2623548618a091bd102c6020915480e702e404c80010f4221644118805000a30b40398b79016217ec3c7843317ba245c0e38c4b203e05cc067888c820b0fec26c909d1d95033e000882310b21e843c78917189617ec5ee80cf05c60af4719831511f61a142188baf29ba0de426c40b18f4221644118805000a05b40008073162e2b443d08859104620142a387b1000a1fb40b18c4b02a2049480f8a2b134a35ac50b8a7b0a7a300c2f988fd124a0d045ee407380022b443d08859104620142a380cf0f6200143f68073020a3c7460180b118a205d40b1853d1896054447e8925145626945ee8a1714f60d042f9417590b2208c3d0880502e700140b640b1800a17ec058816d8afe16841908562816319d444682e3057a0c5402285430a8a140c4644073800230b43d08859104620140028bf121e6058c09280b10c76194460185db00e62a6c2d48cba82c7208c42c891711110546000800500c622a4625901f0d3d049608c904e819f208c06740b1800217ec5ee843310b200145f88c2d05da245c625901f016223ec9ae9073178e300c1f588c314ee285c2f984c129520572058c00105da245c62585fb17ba216446e8ad10e2e38cc477816d05a6170c5ca8baf29ba230c7658377016229dc0e281c113d628dc4e7906b0ece16e42ab853b07da278c83184431bfd0416411828a8173248c1d540b18002001469880070a9a08c4058901f1185025e22d8325012e506c04c8001024a025c002808b08b6162414c810502120bbc9ae873b02061c5c05c88fd00c6312c3bf8b79185a407c9c18a37188a4a545ee81c71d463fdc3b58c030b6e0a6c7ee41058002025c002808b08b61624177935d143e08c473440b9810e022c22d8325000a4b2496b82ef0b11025e05c8105259219840da8a8d012d0416192845b02e60f6c1f180b9000a04140a88201050209fc09288fd0132058c427935d151a38cca4f8edc82e70c94002845b0172041413f81510402226c0f981ad2612498a0b1c001189630fc65a8c36820b3a440b184348173116c192837304860c9422d8373024a00140b98843017207e408283e103624d7443c8660817300040928173108608c48e4880f064a116c1b6800500c63a447d1813f0172217c6a28bb707b2226c9ae88852d020f8c38b88d11c661d4c1c88347234a467c02392d31b163c5416886a11456269450b8a7b1fa602641fa417380020c9422d83730172226c0fe87a90faa1d349ae92f10b4a39a4093cbb72d92223205cc32508b600147b88e91017205cc15183d90302049a0b9c45b1ee20c940028065024f0064198935d10be04ea092c13b08b604940b98f71024d05ce092832508b6506a093c85f209e4d742d788d125e1049622d8325000a049409383d8824b049422d8325000a058c177935d02e6114c50f81090c561e8c771417380020c94002845b024a058c17792c905d605d41ed849126ba05cc4a14175800a0c9422d812502c60bbc9ae94610f4605d450f862b113505d60928005064a116c0b182ef26ba08c40b9c73b02e346b409841639d220a8c0328bb4824b116c192800502a20a6409241519c2e0412092c125046204ee04c813180023112092c32508b6001413f8963024a4d74330800110be4dc44a181ad1ae104960da8e330ffa42d4736410587b217241f040e7865605c2068c80702a22012058c00108a6385448640a980024ee203dc85f177501760008ad1178e30fc0a4814509cd))) (q (q (ReplayFast.packedGroup 6 0x367c4f0833522921a7a010c1c706f2262c4f58117023a22940cd802081f7085405385490e3a0dc410081f7102a204c103843701f62a0c474885110a61fc43f7832d036f0f041e486ab058503ee0538549040210dc1db82150e3a1ec416981f7026220544098207101e276c4f082ff01f61fcc0db86a1027e01741e088a103d60f8c1f28177242e0d240908983112e1ea423641b78d8a1a7446c83e3078903ee0538549040210dc10a871d06e2081c0fb8813102a0bfc4748a85149a27844ed83b70f620b4c098880f0ff61a7c14282870d8a1b3407d86a711b211c42528147077a175c0db82030b2a37a40bf855f12dd0bfe4f0871d10a2214c3f783450d9a0bfa1a4c371042a152438e8201086e276c4748a87147622841e0817707ca281c09084ed02320954750434590a2214c3f786a3028e05140d0432d93be269488282ff8d4e11c4161c1470bad0ac64f091048407204c40a847107820f0c3f98285050e051c3b285d7098a13d44bb41b78a9208042a6843706e2205440987b1042a081c09088a102ee0664366852707da27240db8d9f13b640941e093b304420a143f8828705fe23a43b28a89094a257422f837508e906de2a482010a9a10dc1b8821513d62a0c66d88e9023241cc35c8eb70326143c2bb4199886e066454188e90fe21fbc1e08a2d0d3d06664ed89e1075e0f02053c7b102620b4c4078917014e049c55d82e91c89029e3d882d30262245c10a85ef014e05d43288f4902fe217c47a905b00fe102a053c7b105a604c442f891708f6245c10a880f11ea23cc82d837f0332047c36389171e9238cc03f80a7081616dc0bf8af70ecd066648b8ee9253e217c50f81b7002a16944444053870a014c0cc809904050a9641f88730f220ac2101c80f08a220fc230813103c30d7c48b844b144e0c520ccc053253e04ea0b8c919175502de152820280a716a405b80531a8a04ea029c83f10e6014c2d7904f02e102de2d48385016e23b40cc883f08a2203c0b8904f0b4604ec699966d134106ae19380b506dd03be3d587a9063a0e44a8f935101dd02de2d48385063a064405b81998f3e05c20c8c791232623ec92b855b002902de1c285a9101e047c05b824b049204ec42f892311f60644846817083230c743ed81e10ffa00541b681b103560d241a2889b01ba12dc2b580a90a2206440049671065905c600480a8816f02dc60a889f033d02de00483b102e1013e3d38869100e0dec039831d023e1c940cc889b016e12ec161883f07aa1584027942085871e9c434880706f60c742d5937f0aa6329494b952d10aa0194947419983320b0c1dd8e33239916a6039813a87eb141c7358944851b245c36a8ee8845b08b41fa8845051508b6146822d1072435a1c2c09902410c5e432900685b301fc16c40ef8f3e03ba015c31d0b3e0dbc1b592f7062e06cc3cf87a918fe0054561835108ae0e14015883b2519167e3d5824916c900ae1c7917700560e14965806b1096108c25a4241848206922c9c2430ba90bc606682f10b85164633e810508a508262778208825704ac993440f92a2251a0dec9030379034634180d086bf245c207431786be0c5a215c89708550f4e22d83d2881b1ce420645898d321d6a2bbc6990ead15d634c870c802f1a6400b40198d3200622b5c6990e1515a634c8ef88acf1a642b445638d32159a2b0c6990ac5157e34c856a82cf1a640b340638d82018a2aec6bb00c5156635e80628aab50ec031416182c2018a2a8c6f300c5150e37b80628a7b1bec031415382a6018a0acc15900c5057e0af80628a771ad403145398d5e018a291c6f500c514162aa80628a071be403144ff8e8e018a27ec73700c513de399806289c71cc403144cb8de2018a264c6ef00c5129e37680628947157c03144998e86018a245c55100c512062b0806288f3156403143d187a2018a237c5e300c504162ee8062814b243c0824023804602921d0c3a1094504ae0958e2088d71f0426441e78116079a225c917089506f61bc81bc88bf2b6c4404453925e132a221c4ad1dd510d640895c0886720fc96b436592121b3a002c0050ca90c5e1b284fe816f1e4405b41238046048a0f1c31703c5009601287fe804f009c3fb442b8f3e2d1a20fc06922b110766948574847b176c11e40ed8f5203b2209c3251b9910362ed8b9a88030e3464143fd90c22ee21fdc79f17050fd63408a6487cf0bcc6c043cd90c235b21e5c7a71f790ed63638f3e8767176c32c43b190be297a1d5c70712150bf617e817e875324644d843a38f5637ca1cfc099040d04a648b8128873b12b471c41a98352120204ec09904410116022868700ee02721ccd11907110276121804501390496092809682cb1afc031409d82ca4d4404e96a913fd0e4e3618062813b090c0b28de5013a4ac47b94389848627dc52f8a8f0972225c4404381912e1eac12587a907010e1e3d187a502110e06084837282c703940b1400180020fd21bfc00108bd0dc6000843284fb000413e435b80021f9a1a1c00111510d060008968867f0004478433d80021a5219dc00107990136000804c866300049e54321800243ea18cc001192909a6000826881d7000407543078002194a176c00127350576000815c85d700043f242db80022442169c0010efd0b460009532858700048b842c1800256ea15ec00129b9) (ReplayFast.packedGroup 6 0x841db85ef004e048414f81eb032a0bfe3738d73048644c408582f51c6203b40844195840217bc1b88549032a0c741db8215040e203c110822b04d204641c182ff08de226c2b787a902120cec17d824b06de0c6c36288d907c60d1c70180bb13d604fc872431b9d4628e451b8a35142e276c4ec88e90fe217d41e480bd15590bfe3638ea3146e28d417f83d685f713fc24c8014855f1b1c3b18ea284570c741c885c305e203340818f570cc507ae498841b00aa4c2c10183a111b606342ba806904563b640669546832b0c7421884370dce170c100838d1a4a398c2e540278a92009c0f5829f10a62144427881510260854103880f063606541bd893105f6088410890cb08e2175c0c982af147e41ec0bf83fd1b0e34a41c08014855f33b41e08def07c6046446d86c506fd06564298851109e081c4e589d319da28ec1e083c911be0f8c1f283ef040211c449882fb0bae236c11081950d8a1db4204868883d7009c2a4880f053e0c6c157846f0a9207ac362832d147e284c4e5838b86f60e2413b8d7d2166088483d817e87131ec42f78119060e03242fb8def05d600dc110432d93b233b447483c111fa55720f5c21506fe046483b8a1313b233b447488fd03d50abe10a82070d8e0dfc08c91c11426287450b89d913aa18a4474837b1bde0f8c47e822111b600dc18982ae8637205410a8207101e10f421f83010d8e0dfc08c831b238221044c8431b8d8e0c6c5159104860310dc12ec201046f24c4101c8d511a6140c11a40278a92009c21b820112620ee414382850fe60854407829f04ee080c90d837e840710dc10085ef102a0854103880f02320c1c0648b0d13a2274c19689b719fe1b1c32285f7040626ac4e387b3044208dc180837d04b9009e14387f10fe620544098215101e0a7c01383e307ca0804498827711b61b14196837f023237bc74f822106ea0c4c297437f9afa0884204834587ea05fa013c29f076e081c1a2813f051227744ef8a43139e26941bd86a708ce09dc23790cb06662c3419c85370232030c4eb90b3004e0e2c0bf87e90f790d1614f8549068a0dec13b8333161a0ce41ba8119017a048c08184a515b60dbc124921701750dee10a83710402427c8128349823235f41104345842a272c4ec88e911fa0dc419686c50d8e236c237823500c615642d5857f09fe44644948014865b274c67f89cb13861a7c83b846f023235f48598221081205fa13bc205042209dc110431b8196285c4e785f90f6e432a17dc93123c10b0e1be8118840724c4577850311a507ae93283c0838b1c5c1a1846f113615bc0e0c7a901de042419d40218f6204c4010812715660b4a03cc8510fe20d14516807883632acc0934079878e0f040a2863c80431ec41698127014e04c4407802100f2035e2a4852311b204143d880d7031606bc0d1860d0362156487881410cd618e487e850d063506c62d581b122321d4c00a866b0c4a188c299824b21fe27dc426836f130608ba0d8c4ff053d06be2ae941f00c5068e7f88f2b28fe156206bc5490402153421b852311b20f8c08286150c22035c2ae8063027e06c488c829f0cd6188c08c828113ee0e0c11040d79fe216048a1942f0ab254b480b81811e7101e629188d907c63c2498e807902320a7c29181050cd626bc30684db01ae1eac9ff407986e208042a48079086204140cdc0fb028322840bb40fb9dc619dc3d583810f5212640b088e280f3048410a854911423f140bb89ed139e03dc57580890b260882010c3710402049c05385490262085438e80fb0a9a008403c843911d22a244ae854908720a7c07b80890a1e164c75b822102320bec8a34079824e03ec2a680a700f2165407bc29f0bb63b8c16887a90f560e043a6801480f3008409387b105a603ec2a68215014e152438e8371040207dc09888151026081c40780f7034601e42188325028200bc51b89e1053e1a842ed813f1dc60f848d787ab07020a8a0a0c63b053e176c0a08ee308fe09520a0c325033501e61008215038a152438e8371040e23a45428a83150e2a2452189e114762574017876d028201e423489c9142216f4289851b0a3e09543de8205035e04841fc82112c61050610a85490e3a050435041a3901e03dc38e8201040e149c23889c90bae064c21d81c1223223a45428a871512290c51d895d005e1f343b6865f0a36147c08c87bd040a068c0d7c411063e48f20d1c2010242045c10881ae81ef1c7410082070d8a1b3446c8f0908e20f8c2eb81930876070488c88e9022e27ca010c7b105a6049c07d854d042a029c2a4871d03ee04c440a8813109e214442987ef004207ac35382150e3a0dc41008207101e28bc4f0895d146e22840bb85db1dc61ea43d581090142338c0bf82030a6e11c44c385d70382068c07b865f005e1b1446c8f0907c6045c23b42038212338c2ed81690d9a00bc31d82551afa035c02591d483d723942a4419b8bb6317c0818c591dc500860fb87ef014e15244298851109e1ec4169812701f6153410a871d06e2080409888151026081c09f8021086210ec6ae86b90242045c4e283ed0d9a07141fc816b0d3e28ac51789cf12ba3a647544021824e203c010411782420dd412b83890441008609f82150a921c741b88201053e176c1928ee30f521eac0848ce3017602f44c180d70242046412a83790042)) (q (ReplayFast.packedGroup 6 0x13f41ed88990ab1056e0ad81b883eb18ec80480ea824717e425581228333085410083711d45060e34f91210ed5009648b90d905d23bba010c021019e1e7c0128549101e0664098908d0762217c3e4904f03ea168c0c141f592b222341338cfc83230a940c84199804a15241978052830714ac83340258042033c4078025024206640c1821f21190666012831d0241060e01080cf11ba49a414f4035824e0854183865102ea00d40bf402f863e1044784802f05ae060c2ba40258262008406780250a9a1e7c0d08d2112560c94168810b1ee2485c44d410f872615642c18ee080f30cac00a8e310ee60a1a02bca9309fe24aa012c021019e1e7c46e880f004a23f464c829a804b086401080cf021e049c46e821503ee081c14f8199004a1b6c2bd8300804b08640878079004207dc09888dd053e11bc067819904421e7c0938215040e24ac0a1810b09fe2a4c319863906762b6c33a84f31e9e05fc1008257086e0f9485b80cb018607d402b8f4309064f9453d80250fe6130c4ba41f5819e203c2b684e90f9101e60fb8021019e043c10c88dd053e066409382150e3a01e41298a2b13c2285c51b91c119820d1408c4199865e1e7c15582b3056e206415c819f0262443c495822919fa042c0fa859f1ee20cdc1ba84312692080203cc20703ee085438e819904022374087829f0042033c3cf8127101e1f2c102828b033e04c41f880071d6a24ac03c8a8314ee29c40c988e9139e270c21e90cb10821a7a145c79f0f920a7c53682dd12620a2a16ed269046e121c2cf428b853e226456d84ad03f65b743ef83e701120d9c9c84237a4d250c4735862d1ee1086610c813083330f940cc42198042033c46e8219044f1e7c14f8e5b048624ac0858d4684330084067880f0f3e043c54780cf1a6604840938861037b0dc410088dd042a06f42a682d11aae0a7a0dec437213e228408c8d7d02ed043e01080cf101e043c098908d0f3e23740de81f503e20a7c9d583371c6106f676f80dd15b650c20d0c8dd053d03ce16e80f2813f0a7c1cb8eb720e605ec04f41698bb641ba087c1690232043c0cf8021019e2374407879f03423a240fe8d79263a1f2446c86011e8906863cf880f03422b4c098910f043a1f2406e813683430a2446e880f11a623640fe8f59221e186c4d7814082d3043c0cf8021019e237440781690242072c99b81fd033735e4a9641698042033c0b481ef0a9905a60fb8021019e043c0cf8131040208541b8880f19b610dc1f288a113d627a40bb89db13b2176c1e0879f1af21fc43e48d2111d2137c2b28340821f008406788dd042a07dc103880f117604c440c881703e605a436288bd0d961b841f681a1021e089c090410f821e08dc1008215020a0dc41bc819b017a1854272817f037a37f419941bd838e274c6cf8a3b13d6437c0de8fc50872155a0cdc20106f208541b883351b3e27ac7008fc50a9a10c40cd41a1819e046414588dd117607cc3cf8d79211a1f24b0f84df058a2584035826701c226bc994416983ee205c40c813106e2080401080cf0bde0854103880f03420c0c09082bd1e8629dc4e7831904421e7c6bc908d0e8a1f24102821902d2137c19c80a112fa149218cc2571bfa120a181c8dd117607cc11341a191ba22ec0f981f7102e206409883710042033c10a880f06060684113c09b1a66089a0d0c201038e081c09082bd06f23b2c26c8e1f0e521c9c21c80c503410c0e08783710402095412283b31ad602f43e78121057a0fca113d08d1af2089a053c53d014d0c0636e8056851b4c4409841ab83e2086411781aa851312143394227844e258201ac79f0606141c01a428782c20f82142c46f28610976146813080af015c41042378c760c1c12a914d048905e648f8a1281f711141ec806d2986126c7c68d10814f140c035402fa46a553c07c402d810e03e423940278822473c6ae95f906a20d541c78f1280431ec41698027004217bc0fb80a702620854016829f005e0c1c02dc651068900be14f82150d8e152438e854d102a081c02d8a1319ea27644e18a370d3e1a843f7854b027e29d41b8820111d210e4017405b8d8e15343d883b50bea17cc0bf84c10a0e02f41fa8119019204842088d89096a3c4c0238f79082500b6053829f0f620b4c013854d004217bc407802d00b610c423780fa805b11bc784831f0ade226c29e85030f5201ac0b0841f005a035463f82fb0675016e3d88131004211bc16980270a9a0854407812102f227b451c823706e2080402d86c5025e046473a8fc4838b0c945a98457049608bc1b5412f88de04bc17d845701f5016e10a837f02323a8c38b907700b601320bcc46f0286203c50b89cf038a046412e80c906f205e474f41c5948642cc0bf8d7d24b608820cac9312a4d050e2f78215060e1944859817e809b17bc10a8119067603c47c840278f6200840fb80a70a9204c416988151026085440780270e2e0d0c38e87290e4e11bc0ca8121060201345218a17139e0e2a026c12108de07dc10389dd149e01341e081c507de0d32026c12108de0edc2f7821503ee081c14282870bae1914238816901960fbc144813f028615641c9804d0a06129403585652b6a168428793cd0632045c85b41c587921fec09f8547072506562a482150e3a17bc18e81c4804f203c0fb8813102a1ec41698131014e) (ReplayFast.packedGroup 6 0x2160358d1506a205cc042428fa5224cbc040421d82b208746468160843b12043d68804829f1eac78340e78ce213bc90b821d029d017e02f87a70d062014251848108f2111c00a931f01cd08b63d3886b04590a2e145880484e72014139828b88f201aa133cefb244908d641a8130845b128c40242238f3e348210ec6710bc9086623c855c83b30564031417987c6120a01ec03d026103ee369814502f217ca07cd48329aa0db2045c5cf1111020e491807a807b01b4010880f01160b4c11a803d00d2088c10e808301ba485c82581770962228427485a70a91020e04582d3101e020c3cf828f2095020e04582d3046a1e7c407802100da099c043904f10be152404184ef0281020e407802100da020c04582d3046a1e7c133803d2cda088c827885f033e076404380f904b202248258f2b01f6049c110812104ae0814209855d204e153207dc79f1dbe519a01ec235101e0084036808b05a61e7c13381d90106412c07d822d1af20944035828f03a239ac01e40fb901e022c169802100da1e7c11a826701f6217c825828b0a920224041829111320a4c3ec924f052a4e04b38852d0432166c3ca42958e7a187c3ca4293901e022c169879f0fbe0b340a04291901e022c169879f046a412c14787830fbe3c3c67e428f895a519a145c80f004201b404582d30f3e08d413385cd00d6074407d887f0b9e217c2a4808320960a1c0a0403d9dbe00f2143c08902161cf4703863908861e5a07dc79f04ce021c0448a8f062a222c44685cf0b9a1e3482580fb1c0e1f5a133d119151e48ac00a85c72552223211ac08b19de0b4a0ecc08b05a6203c0ec908c843312b41ce87d909d20dcc29684ae83eb1e7c88c904f245625548b741d981160b4c0368021101e0b2c0fa821903b2412a10cc80f004201b404582d303ea05dc165808701f208641978053045322842a442198112109c2178325045107d60fa879f057e34840a9873d0432412a114c2d11e690866085821909d2381c6a14219a51a3f0426e82d125761d320ecc79f22322a3c827922b12aa4e0428581d883eb1e7c1168edf0dbd063e00a911921fd044e12b8e9d02fe0afc14f408b901e020c3c58020810701b4010880f0106171c08981f5125e1bfc2648acf0e061c14430818f07fa223c067817f061e0b1c1628221053e049c04584ef1f4a143c6528567242e03b434586390232471c1b084fb06ae04820fac0210106171c036880f05a6063e04588610f3e28f444689590629044e01080830b8e203c49188651111020e01080830eea1ddc407811309de1cf40c78acf060a4464447418f82a60b4a089c08300420a7c0948a8d10be0a5416940838042044c0418548822705040898021101e063c16984c90e06158c0d6cacf125e033c15f815d09e2065456d81f5035a005488c829083eb225490b88d504920b2ca2e41ad82160afc0bf81270d8a315c3eb863903ea04643c284f30be6286450281a904420c3c44941a98fd2440a0cac01b0f52143490b84be831f044c010880f057e412c5498dd082a71e7c495411380421bfc38086fd05a6044c6f086650c661f5c1c3892a82270a7c041c83f10be020a07dd04b2702413a041c92311f101b6010880f0106049c03681950e021bf437f8de10cca1f5c6c8406d901e00840c78083024e01b4010893b0f321e5c2e3866501f5020e03680211276203c2f781130106236c0cf81a90f321e5c0be85cd0b8e18ec0908d29093e1274188830b06ea0e5c03580150232005c190854d021648fc0a981b88353203c010818f83ae3642041c11300da0084041818f03ae1e2488c814a831f00840418acf0622044c49d849f031e34a2041c1130bde01b4010893b101e0b4c0c780831b2234a40eb94bb093a0e3414f81d712760afc0858a931ee237442fe87d082ab129c265806a82270554010896d05a6203c3cf811282ab06542f7806d004224ec4078155057e1e7c495844f03ae042c6ab87991a4a3dc454985cd0bfa45fa0aac06d0042203c169844903ae077c0d4911902a9065603680fb062e0a7a0c7c0210b8e24ec40788611111044e0c7908d05ae57ea07dcd2900da464414f406d8042203c03682d302520a7c49d84ef089a0c2c07d877911b503ee11a85cd283901b6407802112761e7c6c8859b03ae06d46928f711a9217f43e54017804224ec4078325088a0654169801700da08642f883d902b203ec0358311051e0a4c1a5801507a216cc2d6855c81f71114192806d07b217c410c893b00d217340d682a3002a3e3427b848b06e61e4c2ae86210d5101b6222832512764c7c2e680fb07c2057c08986a909c611bc036855d03f2122c00a411392760db42468d4c802f203c0ca82d30042044c00b41f986160bcc447406da63e17342228325127601b41b9848f1b9e18943cc4113a63e1734a0e931f0b9a24ec089879903ae124c1144113a63e24ec6a6848d022606d46c840fba63e17342038445064a24ec0d682a301f607e41938373091e04340da8798835b0c2c177888e81f7101c15184ef03f21e64247806c802f00844078445064a24ec2f883d9002e0c4418582a31f1a03ec1b98497035a1aa400a84ef0fe9005e222893b093e07740eb8017088a24ec24f81d703ba08a4445808b064a3934177837307ba0064a304229927644341a5421f8b8e13dc3cc421982be)))) (q (q (q (ReplayFast.packedGroup 6 0x272c17c89d9074a223206bc0990016035c098411d83de002a06bc8351dbe443c6bc879f0136148c08288d91c120b2c06b8181035a207c42b855924de2ccc3f0400d80e604c2005c11d13d6002c00c838501320804006854d07ca010c10a813b122e3514774885f1576416c21882e91f8a391408c8f27135e11743a9411d8032002c1c28099040200342a680cf1b3e4094110809386be04c2030c3092c8100462ed81910f220a9456d88fb0a1a070c31c400d81320a34005c00b0022024c0068043003202641008121019e153410a8437053e018438e811d150a2a244e7895d204a336c110824f02310476474884f02c50186006829f0cce024c291811d00c1058e283847f0fb504766498adb09020a8a049c011001a0a7c23f8ee2801b0034008c5db053d0036005800d053e006408e809904020484067801106ee0de41a4401182fe006402182150a9a04841008011150a2a244e7895d204a336c1a440118032010c100854d042a1c7421b812111d2213c049803d1be2083c11080ed151e053c6be8adb021204640088372812715340b1819b0f4e088412582df01263adc08c41638486066a049d1090126226a08ec00d053e006402185ef1176148c08e871702d2095404c8119040e080409080cf0a9a08541bc81c707ca336c4f689f1139e28ec71a83330426058a0cdc7a701da519a0b4c523135e05a48a181ae81ef3b8c3d5819a801b0fa407b829f008602640e5866b1dc641cc62f81030b5e12e42bb800d05a21d320e5c0f700860264067801902fe0a7c0988ee3064a00f43d487ab0336042446885770b2604640908201045e08841b787e900821c4c1198a49137638420cdcee30cee1ea422b845902124e7431c40f780860a7c00c8523023a13fc17d819b0932026407b41ab8a4214743dc419b8a46145414e81fd042e209423c8ef682c71dac2b98294823b04742ac855d0cd643f48a1833c81bb11e403180b7843a057c42d404380321bfc0cd81291c420f4c7ed80430752246464f81631eb201ac423818b030e072c05b867909ca25ca05bc0dd0036226444a8f590bd619f40d5900b049202da0e5c61509be1f0ca3341a3906a1e2a0cdc29f027619942ed84528117164433e892f0dfe179c2e7879d03b607544a585890b66022a086c92f0dfe19e408641678c2a450c03141638bb6199439d8224823b04148a2855c821b173c8d1879d030e2a7206bc10503160604016c0d70c29006600c81d3005a04740868e20823b006419883ff0031043618e8de90e0e108c48c84150752163c2c5840f234607a43cc873f0e8220fc2198e4d2842497c08694430c29018608280610c210396652898881af018c7f8855880c304140d781a30c1900e60ca850d0ac616ac77a4019813200e400c403f845205da01cc039053e176c24440198262133414f8019063a00f403086c50dfe148c56984210396033c276899b044208541008119038e13342a4871d01ae00fc50340d7823208540bf825500821fa43b58a391486263408e80bd1db501860988dd900c2038c4d78177026213341144061826213342a480d700c2059c6f440d783ee13342a48215040204640e38207003205fc12a806107c610446f4854d0ada20ec21b8e0313d627a44f889db13b228ec6bc90df019e035c38e82b111d20a0442983c1028e155c14183ec80c3133414f819b063a176c46c883d129603940b1835506a2006c03042258c6643bc318403f8cce338c4c1803e833720d40e5819a842f216c9764019813200620e9c2db099a0ab2040c08104fa0b6a040c6ff11fa236c710894b066100b637f858509da19f40e984cf1bd100661008019051204641c182212b5e0894a2b87cf01ca40346f44019840200640168221070604642c280e309da1a041658de915a60ca2016c375003200e42a482c515a60c74016808101ca01ac0b3c3ab028102061a8861509c237a200cc01900731334098402d8bb60374037823b064d006618e8375045205dc2ed801911360fec29185db063a0dd45358049005a10446f480390c2a085c8a184db021215741b7823f05f500e618e83f7035e09d42828080805b176c18e889b06ea0d4414788d711b20394259894b0c1a19940fe40198bb6080418e837502ce0394071811900920e0c11082c515a60ae42088e9b1faa0d3c01c828f235600b400c42c58842266a15cc20102ce038c08c838304420c741ba82b9051e35cc107836b22620bd407642b98402059c0718119070608841ba83f71ae6088418e810b0572083c1b542b986d24fcc232427584763fb41b7827503660b9c23241678bb60c741ba8e6106a20b2c2088de908462b4c4d786110c2a046426d83830442085c36481092042059c05d425b83be19f412d42b784920c9a159ceb90c1e21d483f41ad80d62b4c308818b11b106863f682b70566153426486ff024e2b3c41e87030d8a24bc01e820703421dd42e785c7057205fc0ae8563044206b4187817711161cb431f884f0cb6284c2f941a18fda0adc567883d0dfe1c0c264892f11262224430856303420c1427781ac85732b3c41e86ff0e06132436287750b9e171c1498563035a05da15bcacf107a1c0c497879f19c90ace567883d125e31ea155c68b05a22cfa151c4d712e10a56374853714610a4e01e817f019e049c0ae8ceb079d0a4636892010b69) (ReplayFast.packedGroup 6 0xdf40948215003a029a094c09902420014001822102520a7c0b882bf024e012c0bf8e8d023213ec0df80ce8297001420d805502fa1134277814a82e32acc00241698fd2281c0bf4163938e455202ac005071a015420d89310006172c24d83111db104fe002841b126243ac80a896a804300141c68055063a000c01081ea81cb20d400289310f3e326206cc215024e05d482b4003800a036414f85090005029e0028931014d036609d8005006f0c4c01b8092816b075c22784a0814f080c41e894b014e36d2049c3951afa01246f2408f8cf21512001c005072a3b94001824308f9022e69480f8809b0134027cd29178101363d38f1324660394729402f8bb6356a013c481072500862cf8e52803331fc13d400b8b021582002c0050032180c09d40058032002c0108099024e0854002830702ea19440bf8131004b42cc44a8f6c800b006408f80210132085400581270d8e0dc40678201000a0e140988917253e217c774905b0e2e400c08c8025146e1d9c2db8454804b047c38b82150d8e33d44f083b50bea1a840bf80bd027e4bbc44a88970f561ea4a8f80ba800b026400c825d000a009c09d40058132006408f800b024e008410a86c702ee00140498221052604c448b80248043008400c4027906a009a002c00500321c9400c81e5000a0c7408f800b10d21e9c244804f0ad223344198a9f0542203425d80b501b235cc4da40278032245c047929f03c220fa002c31d0032002c208845b000a009a010c3a902e221cc41f40198016022c156813b0042006401780990402049c02680cf221e45dc55f82e4809b04842a482150e3a1b1c801811906fe0a7a017c13b0042022c0058099042a049c01781750ca205a2017c31d02760084412802f053e265c166810c805f006404c804d053d0066010813b003200bc14f846f132d00be01787a1104a2b6c240943f217d043642b8a5e8033008409d800b0132080409380cf003204840b1802f0a9a0f94086829f02d3055c0bf416384ae04be8bb8220821b45dc74e8220803304ec010882510ae1e9c24488050a7614e4a968067021a225400c402f904a02dc017850308f203745a183d0805f1784192931d21220f6c1ef83d108b20a5c00a806b094614f40ec40218276022c0058021106a026401a8099011608540058127025e1b1c15685490e3a080409d8021106a00bc09090030232443c8258205098217cc67a8a370ece16dc4508177044635f4110825702c6153419282d1046d00be2a48127042a1b1c38e81f7040e20d4887879f209600bc260854d0be610dc50989d919da270c4748253075e214c42881b6825f04ec010805b053d044e36c857080b711bc142815315b613fc0858d428043022c0058099042a049c010830700b605d2010c08b01320854005812700421b1c2a4871d019e0804156829f009a0484801837f0231013604582150a921c74156800b063a00a408c80ef1afa03341158249259900a610a81270d8e08040e382af033217640c180bd146e13040ae854713c2065428386a11cd604fc90b846c8043002c04c8127011600840ba846f0285008604c80cf0276022c0058021024e152410a8201053e11bc08981210052262c4f5804d216635f4097817f044237c42a6404d824211bc10a82010232013466d849905f615341688381038900a606781271b3633d46cf81811cb204641bc80c91bde3a7c2fb8221005205741d18c5d0f520282089c46f019e049c0898169063a15bc44d849909fe1ea4077807f2232042408c8d0304421fac0bf82eb02da0f3c3f48635148e13cc1df9102830342cc6be817f079e08820b4c46f063a044c44d838105f5044e2b7831d0382226a086c5030431035e547835a811704ec086808b0132152409d81f70342002c09390dd0a9a035c15f80eb1bb235f409082210226068c06740d78c76049c497817704fe18fc0bf85cf0f3a07540ed911904c5022e04c81690a9a152409d81f70342002c093892f03020cbc06b829f057e022c0678835221e412c0fa88db05960a1c0e8842481170afc0bf820107ca044c26882211afa022a0c0c09902763764090411384020f940894169a1ba04ea095c325055504763d48912821b209442b87a7100e24bc514819d1001035e7ac8a00815b057c27e855880332a7c00c80692a5902362378c728117046406483792369020622b82d110d6143c29483ca808713f400a4019953e0a2a005c00b11fa0064021807319220b6a021c01900160cc432682ac8033002c00c8370804b4a7c747883f0b8a023200cc0250086002c47e80190dfe38847ed86790256185c27286ad191e10942e781870f39010e00588fd00320cc415690dd0b9e043437f808b135e0384040894b1e72224a012c00b06e2002c47e80431d1200640128e211fb63d6421281870dfe43640b8825f0f3e174c2cd87988087009400583710dfe006447e8171008604a40564043a3d621cc619402580160cc41568025106a22e2012c01900160ab419890dd05fa23f404c82010242033c01e854d1be2088445c823d26f6252c37f910b0c1a06144fa879d095a21ec7eb400b8132002c02180250261010e005809b013204742a6854900320484100800b00860a7c06b816906ea0ddc658822082d3085438e879f024208d40988d79221e081469085d102c710dc1f283332692)) (q (ReplayFast.packedGroup 6 0x4b408f86cb040e0d0c0a886a1012e153466581450292084c060400f80e61e9c43480d6801b026410a812d0032047c3658121019e00840078201057a3d0c2418a710426082c4e1800d00c20d0c0a886a1012e0172030c12d042a047c3658f4314ee290c01e87b914fa2574241820b042614d41108207056605fc4a784c50262217c30381fb014218144e294a707d9003e04c8215025a006408f86cb0242033c006803d03ee23fc6338a7714e2290c4e187130f760884105806106860544350800f00b901862fd813080330264098801902e2026409682bd040206542a482150242033c103802101620a7c05f803d03ee31d470e8a7714f229f452189cf14a22574575833306ca08843da8213041635f408c8e011f8a4624062854d01e6139c0a38060817f1e9c87a8169041d018e407803d02ae018a058c29f003205c404c812d057a08040ca82150242033c05889eb01ba09348bb8d7d007a07dc08c8c751c3a319c0e380bf14ee03147548a4308d6271a06ec201019e04b4110814b247502c60678d31033607dc100812d02ae018c407923b025d018e42b87a702b1006614f8099026202640678021003203dc11087e902d211fc0bf4019832a02642a482150242033c09682070042018c01e81f718ce037413b8e3b118a292464b8403137629e41a98f170a4e1b144e4801902fe119c04c80f7255e0884058811881bb065404c8121019e04b42a683f10249018e04c8021019e065410a8121025a0374031813f1f1229dc52182770f7504fe10a812d0d96215c0ab87a7019e203c09f80d1044208440bc85f081bb02640678157032a0484096854d07e20374092c2771189037604c812d0242153400389b302fe00840678467032a085440e813f0442084404f811901ba049209fc313027d000e001856a8173000c05c41518006054204bc003012d066e001833e8333000c16940a9800602a20cac00305350646001826a830f000c1304185800609620c1c003239105c600181f2825b000c0cf40a7800610b2031c5db00c6029c223849902590376001819f024215341f8820701ba058c46082ed118a29dc05f8213148611aa0b1c81d0a6103761f886e1018a387a031c0dd014e4c7ca6783db052e0cac03584810a86018a06ec551104e0372096c4a3072504960208162822b19e42e78125025a4a9c16782c9112244640eb811482b32224879880480c3090c0ac91190b26018400a4159864a057c08584ff08b2493c0dc414b901e00243d38857100e1ac444582e30629051e5038eb90a0e338c191824105f503ce65b87bf0ff2214410580f2827f203c00484bd10ae31f48248a948033281c6718667003104b649d81250b9e4384953408f8b9e023a094c5cf1b4503de07b8122824b19e4096942d008e44640748f7b06160052012c5550371008609d8099004a00840ac885f022d00860018099033e049c01082150db6048410384670252237408f8073024a00f40fb854d07e2231c5388ced138617ec1a18151075e196c350859d2a32051c17084408253026409380cf004204a40ae813e8253009404c812101ee08841be814a804b000c04c819f024e008410a86db0242033c094826d04020af47818a77142e47f408c8159023e0ed470f848302fe1f8c2f9802502e9056600180990402008410a819f0242049c13686db1e0629dc50b815902fe057432885f282b3000c1008215033e049c8fe814b82320fd414f412980420264093812902ba033c09fc003042a05fc328819f0db60484091822104221fa45224123872a048a094c0990042049c094830707ea05d2094c003033e085436d8121019e04a408f8073176e00f42a683f1247e231c08c8a771bba273c5818220825304a409040f7872a03da094c003053615240cf82150db6033c09488ff14ee285c4e7829f06fe0e22094c1570281048e6eb804904860e64227830c81ef0ad43d4845e81cb24ec0ef8e8d1b2e082402540db9af6231a065c2310a99030e37184d2816f100c37280cb1c3d029e0ac8ac7016d008600180210132081c0cf80cf0242049c06d811f00e608c405386d1007a07dc2a6817f02ba0fc44638a7714f2290c50b87bf0f7217e42f9820b0426147c28c80cb0186139c2be812281b702640938121019e008414f8055000619c40cf8d7d02060884025808d1d1a1b4412c80db0401029e491885f00e61a1c2e784eb1122222454682c9156e1e4a046c4e308de18ca022c39b0089015666790b322322c3a022c005008900860018021023e0e14039823100aa02640cf8127023200f42a686d101920fc472888c680ab248c42f8c8104fd008614f8099024e0464010815702fe0484067917700a9008604c803d013204640938121053e0afc075802106f20df410080130441008600182bf02fe048406480cf00420964009805589f60882010c003033e0a4417684e308de03da00ec4e30119004e49d8313072a02d41cc400592760c4c12182b5072a004c05a87d30349000e04c8131000a000c67d800500060e3418e801d053e01542279119029604fc0104003803a001404c8003013e039409380cf0006026409482150242007414f837f0d8e029a00ec00508a24a7a001c0051566026408c8171014e033c090800304420df40948215024e0074102910e82e3026400281b10132048400182210422) (ReplayFast.packedGroup 6 0x8b469484010b96520c07c86a9049200541e8803b036a009a034c0030f3e59b2022c7a710ae04a44034025800600ac18e85cf0cf20114023808f13f603a401292a70c02182cae592db11361f4c4464025800619e418e85cf004a1eac1248e31249e12bc3ca859b1ee100ae0018243071e00aa022c00301360c74022806880ef44646c88f7b03060c2c188806b002a163c2e040719276075c27e8320800b000c49d8005022a00cc1c682bf0f3e0284b38854080d3038c1c8859f15e5019e25a80028063000c18e838d0b3e1e9c84583cd00621404032c03b080100ce001831d01de00ca030c47f140d017e36288fe80bb01441dd800301c637b49d3405b8006019c03281dd0832021202bc00312760e3403381dd09962f1410f8d2880973c2c0014025800619e404840239276000c2ed866504de1f5c0118d29089a1ce46b38a690b0e1bf410d91648047000c0be838d0bb6199413785cb178a01a4055858703f213ba010c32f0007000c09d40139f1222fc3688bfa801b11bc2718c568007000c006801301320484100811704ae0de442f886304420464104829e802700340018013013a0084a8b82c302410086001800d002624ec1ba808703be00846cb81150cfa096c025813d00ee038488c801500d6171c18890d30f3a458c97c400d8006003404c8201022e04841bb837910be088408c8d7d053d0036006801790be4a52006c0990006003404e812106fa04641ba801700461534192841d26ae167c430951f0a16413a011c0990242005c011803d03ee15240ca8215040e04b4909805f14e21b2c38e89c3075e4f94472865a8047003403040178132000c006809d02420df408c809f00410036091807101ed001e0a680e480070034001811f00e60e1404c81f7007a217c3cf83b1209e001c04b8a3d041e153400b892317da1144231835d06c6169c1ac81cc802f04b41f8821506861b2c4638a7714e2273c4e18333066a44140114007801a1e7c001885f0132047c7b68d21002e009404c8017023200343cf80031eda217c0968385023e085412a80070d9608040e380a4802f000c42f8597001a000c42f904f01321e7c7b6812d070a047c10a86cb000e0af41b88483040a005a003cd211eda2494003402584623d6c02d85bf0366346a00bc79f0f2241cc1d6400b9756166c479400783ce0b047199190800700340018099053e04b4090854902a6042c00b818504020af40038057024e017436889810231001e3cf8207025a1ec4012808d0016153431d86650232001c21b8127019227ac05b8cf9236a00f42bc8eb10fda219a00bc003053e00340a9873d057e026400b8079010e075c2278a9300fa016a050c79f22324dbc915904f02e6005428585af26261e4c3cd888903122112043c0131276077c1cb8d97010e022422780ff016a127409983110316107405340878f3e446400a87dd209e171c124850b1112547c42280d30265016e090805b0a99017639e80870f3e015433881d50202039c31b95b9075a012c0f8813514be3c840c6805d0f2d015e3cf85db0cca1794050873d0c66069c083864b0f3e423402b92548143088c7189269044638c488c86650bca176c3cf949901660e9c8e986330eea256203ec10b1ee2056a03cc1530cca176c49d879f03ae1cf43cb8633254e015c0d995be80b7049c096811901d648fa02bc701154d00963cf84e308de348402b802502be02b408784cb10ae208c13940258f3e0b6403c400b88de19c400540178f3e348427181531a52015c0eb810b1ee20092005ce7f01fa0232001c00d032a026414f812d0242152410a81530112016c365871d0006080415e8f031c3e120c53889c30d3e1a842a3816b0016049c05c81bd03ee008c110400b853e1e7c2ed896728cd000e04c82150a92016c38e829f001a054c085819301120484096819508ce089c69482211ee2485c03e8003024e02dc0a180a100164abc00b8a0d0231028609686cb0242081c2a68271000e13e491f913d14ee28dc106885d142e044a03ec29f001a054c08580891a523dc490b82270f3e04dc834405b853e016c006405f853e11bc0a9810b09fe18e42868adb0a0e18cc1138f4f00fa05b200dc15f02de006c087400b8f3e215c172882300be201455f94ff0fa23194005407d813609443cf81530146015c08584ff15b63dc431990690aaa182405d406185ca2afc84940198a861544035400d801a020c04c80cf024204b40068021053e15242ed8665081a0afc3eb817f002a092c00c820100c21534003843713d649dc17c807d044237c487a819880fb008433285db0fae44642068015049603b415f8d7d029e012408482790c665b1c2c64019801a0a7c15f8099019e008409180191276088408a87e902fd018619285db0cca103409587d705a203e400a838116a608ba02ec87f0f29006600680990042176c332840d0032153422387d7223200541c0830b21fe092c17b850d00fa0a6408440198042003420686650bb6026409080cf025a03dc11082111606274464b8e3b03ee1e9c3eb8d29031e00542868d4106162b6c1b982470211003e2228ec0801b026409080cf025a085400c811f0d9600340c3837100e600f45db80f70a9a08841f880db1605003604c8215025a006408f86cb0242033c010800d001e23fc53b8a71139e270c00881f7042a))) (q (q (ReplayFast.packedGroup 6 0x2ac00680cf0006049c1da83cf042a08840038066803302a404c88dd0006049c01980d71aa602f414f80ab006e01c406983cc801f026405580210a92003c008c191000e0a7a007c021053e0264054839f00060664018815d02fe45dc11080210a92215c067881b103a204440780ab08ce049c00686d101ce01c406882150b2a15341da871d0ca2284c50c8cf5142e03ec32489d91386281451b81630c7a282c52b88e90d3e1dac4cf80750a9e072425481a8801b047c14f809901520e7c0018011003a05740bf846f001a035c08c875d023e003c0c282010a92033c093807d007a0054110838300821fa41e780c3148e325c6ca83bf14f207b42cc82bb0221005604c80c1016e008c085859305a1003608f829f001a00460548099023e003c0c28201019e000c093821501721b6c01e88ff14ee29ec5218a17131a28ec14f846f0022050c08c81c71d461dc438b833b01e200540bf815d079e42940d587bf044202f408d820506ea017c05f801b125500560548099042a000c08f800f0402061405c81270db623fc53d8a3b053e11bc0a180110232071c3b885b71d461c5c283802b008e2a4c29f84291b8e1572008c0a90132003c10080030172047c0c28127042a1b6c47f8a77148600f4067846f0301003e04c80030156003c49d8057000e03b404f817700ce0adc00a8221008e02d4021801f05261b14046400f813202a408f8549019e000c0938215032a1b6c007817f02ba194400880491bae08843f4843503ee009c4078266802302a404c8003001e05740bf811f032a085405580a1019e049c029819704421fa421a81f7009e2b1c02680a3014e0252007c11f053e02ac050859f07a200cc001803700e2023c97b849901aa4e42001c00301361e7c05082511135000e001803f001e00441b888fd00f5004604c80a90006047c008803f001e080403980970a9a16ec53d8a3b0106026405482150d960312008c0110005003e42f80df200e17ec0568051015606d4124925f0191000e14f802d0032003c0018091010a0092016c061053d006600c8002804b176c01c80e911361bf4714400f801e0a7a00cc105012600bc80e802d01d61ea42a8854302c20334035400f813202a410a803f0232000c0078201038e05c40ca854900c2018c12a80191f121b2c38e90e280070a7c04c80cf00b2088402e804b004a05fc3f480a1030a08042a680850bb6199401e808b0982000c309405d813202a42a68549007e046410a80590442012c10081710706052c89c404b80b20a7c05580e30bb6012a02cc05900b9017e0118076807f00fc05280a1008a167c057403f80fe02642a4814101520264044806f044200fc0c280cf0bb6145c05d805f07d205fc2608a77007a1fa4b6a4089807e01bc077829e80df01bc01f805d81321524450802302ed00fe04c80e500b2022402e80b1007d031604c8343042a04641228ea0811702a4a3e8e04801f031404584450be2038400740e98006474a016c1050096407407587a902c200b2068c7a7011603442f840e78156001a00cc5db012200bc001901d0f52058400c400f8116003c78980e681c33dfca5d405f814a26bc2ed83e900bd00660668019020a059a037c05300de3b8a058c0e101d202c46be8ed8805f0244082889a800700bc00140ef8456000a029c0ef00050086010805281e7131c00140ed82fa000a075c983000503a6132800280a3014400140e79a32000a037c06f00050396276800281c70fec00140e18b0a000a06fc1e3000503762e1800281b74aec00140d784d2000a06ad1dd0005034e2158002819b107c00140c99586000a062d491000503066b98002817f318400140bb94c2000a05bc6e7000502ce68a80028163033400140af95e6000a056c3bb000502ae1c68002814f106400140a581c6000a051c0df0005028618e8002812b0d5c0014091863e000a045c4050005022620b8002808b0e440014009901e0114004408780060c741e6883f178101fe0ff800280bb0174001403b80060c7401d407780060c7401582430dce35cc8988e6f03662e4407792608077419417880cd22623d5c12492170206350c03f402385fe000a00fc003006201dc044844f08022f1401d84d50a02007a003c003063a001c011803700e20224430850f0e72054c736921723ba0242033c003063a090c0cb8313039e02544fb806725ee124408e40598006090c0e792f700b101c6001831d011501660018059010d010e42d8ac7111d0056001809f00ae0c7449d830b0622010c0aa806b064201c4249801509160594afc8350813f000c0be893b03be365c0218799094e05549a7831101e9010e27b80428017217c0054093820a01f2047c50708de13fc2d840878626024c043406580060e34032844f09390236046808e80cb000c3cf87c9269e378c26e849510c2019488c409d90be165a048c003071a0c741b78d250c72113c6a0408f80060c741c6817d055213f427b8626811b000c271893b08de0c741c6817d0f32075c88c808d01f22f14245912e811b05ec15340398006176c2b786650c1a02bc37e8038810f000c04a8138810b000c2ed88570f4e1994206826f0fae2b1c0c7850d285202ba03fc0030b860334124807f01aa4f9a027c003071a0c74013822d009d01f6244800280f3141c1d1921718b5009e001838d063a) (ReplayFast.packedGroup 4 0x29ec51d829f044615243cf85070c9e0fd404781190e3a3a8a002c00d000e24ec00080030142001405580ed01b6016c4228d9103ae0192006c0e7000d002605080db24d1001e00b829f013202a42a48003024e085436d80010142001c004922514ee285c2f984c101e649a2004c099000201a4407806d05ca215c08680d11665001e04c800100d2000c01a80d7106e02ca000c0a90132000c093800d0da2033c00382010012003c0bf815d002600540bb863f0be6285c53b8001117e0fac0658184802b02a404c8003019e00340038009001e05fc00981270da202740c28015117e426c1104013813202a4093821506e2004c69d83b4801f0024003800d0056003c00c81850b4e0dc200cc0a9013205dc01582010006049c36888bf14f628ec00885a704510046062829f008a014c043400f8132001c050800d00060fd415f85070232035c1b88e6b0052485c38b833b15260422004c0a90132001c1008003033200848bb80b9044200240bf815d0022003c14f4011813202a41cf80cf0fd2000c0cc80b90eba206c093800d0da2046406b8383008217cc0638a1902c62814352400f8132011406e80810075001e04c801b000e02ac46e8010800f02a404c800f0006049c00686d1117e29dc003817f0032006e00b8548800f026450b8a43001e)) (q (ReplayFast.packedGroup 2 0x1410080010006049c10a80b906e21b6c01e88bf14ee29ec50b8a231476001c08f885f209e13cc0068177068605d406280d90c3a1dac05e80f10376004411c82d4801b001c000885f00061e7c7b681fb01b62b6c93440078006000414f8009015202640008003000a080405c803d024e085436d8371117e) (ReplayFast.packedGroup 1 0x4ec0018001000a248c3cf800a80070a7c001800100120014000879f0b9e0154336850700f24e1a002c0a90132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h56 h58 h59 h91 h115 h116 h122 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z837 65),Z3653,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1499,(R Z4119 u56 56),Z1499,Z1499⟩,Z2148⟩,⟨⟨(R u71 Z308 71),Z2894,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3881,Z1004,Z1004⟩,Z1616,Z2264⟩,⟨⟨Z507,Z3267,Z507,Z507⟩,⟨(R Z1187 u56 56),Z3961,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u115 Z1775 115),Z2368⟩,⟨⟨(R u70 Z667 70),Z3422,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1391,Z4034,Z1391,Z1391⟩,(R u70 Z1938 70),Z2469⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2779 u56 56),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3718,Z882,Z882⟩,⟨Z1525,Z4137,Z1525,Z1525⟩,Z2200⟩,⟨⟨Z368,(R u59 (R u57 Z3011 57) 59),Z368,Z368⟩,⟨(R Z1051 u69 69),Z3905,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z557,Z3297,Z557,Z557⟩,⟨(R u121 Z1251 121),Z3979,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1818,Z2387⟩,⟨⟨(R u7 Z706 7),Z3472,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1412,Z4052,Z1412,Z1412⟩,(R u71 Z1988 71),(R u121 Z2519 121)⟩⟩,⟨⟨⟨Z161,Z2797,Z161,Z161⟩,⟨(R u115 Z931 115),Z3776,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨(R Z1559 u27 27),Z4160,(R Z1559 u27 27),(R Z1559 u27 27)⟩,Z2226⟩,⟨⟨Z425,(R (R Z3180 u58 58) u61 61),Z425,Z425⟩,⟨(R u70 Z1091 70),Z3923,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,(R Z2327 u125 125)⟩,⟨⟨Z584,Z3315,Z584,Z584⟩,⟨Z1301,Z3997,Z1301,Z1301⟩,(R Z1849 u116 116),Z2418⟩,⟨⟨Z749,Z3524,Z749,Z749⟩,⟨(R (R Z1450 u25 25) u61 61),Z4083,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2038,(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u115 Z2838 115),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z975,Z3859,Z975,Z975⟩,(R u91 Z1578 91),Z2242⟩,⟨⟨Z460,(R u59 Z3217 59),Z460,Z460⟩,⟨(R u7 Z1130 7),Z3943,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1730,Z2345⟩,⟨⟨Z625,Z3352,Z625,Z625⟩,⟨(R u91 Z1356 91),Z4015,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z1895,Z2442⟩,⟨⟨Z786,Z3596,Z786,Z786⟩,⟨(R Z1480 u125 125),Z4101,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2100 121),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2750 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3660,Z849,Z849⟩,⟨Z1510,Z4123,Z1510,Z1510⟩,Z2158⟩,⟨⟨(R u71 Z312 71),(R Z2906 u116 116),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3886,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1621,Z2268⟩,⟨⟨(R u91 Z516 91),Z3274,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1196,Z3965,Z1196,Z1196⟩,Z1783,Z2374⟩,⟨⟨(R u70 Z674 70),Z3432,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1395,Z4038,Z1395,Z1395⟩,(R u70 Z1946 70),Z2476⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2783,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3735,Z892,Z892⟩,⟨Z1530,Z4142,Z1530,Z1530⟩,Z2207⟩,⟨⟨(R u65 Z396 65),(R u59 Z3059 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z3911,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1653 1),Z2303⟩,⟨⟨Z563,Z3301,Z563,Z563⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3983,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1825,Z2392⟩,⟨⟨(R u71 Z720 71),Z3491,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1416,Z4056,Z1416,Z1416⟩,(R u71 Z1997 71),(R u121 (R u115 Z2528 115) 121)⟩⟩,⟨⟨⟨Z189,Z2803,Z189,Z189⟩,⟨(R u115 (R u91 Z939 91) 115),Z3783,(R u115 (R u91 Z939 91) 115),(R u115 (R u91 Z939 91) 115)⟩,⟨Z1563,(R Z4164 u56 56),Z1563,Z1563⟩,Z2230⟩,⟨⟨Z437,(R Z3184 u58 58),Z437,Z437⟩,⟨(R u70 Z1099 70),Z3929,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1699,Z2331⟩,⟨⟨Z599,Z3319,Z599,Z599⟩,⟨Z1309,Z4001,Z1309,Z1309⟩,Z1860,Z2422⟩,⟨⟨Z760,Z3550,Z760,Z760⟩,⟨(R (R Z1454 u25 25) u61 61),Z4088,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2048,(R (R Z2588 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u115 Z2843 115),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z3863,Z980,Z980⟩,Z1595,Z2252⟩,⟨⟨Z469,(R Z3235 u61 61),Z469,Z469⟩,⟨(R u71 Z1146 71),Z3947,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1741,Z2354⟩,⟨⟨Z633,Z3376,Z633,Z633⟩,⟨(R u91 Z1365 91),Z4020,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R Z1903 u69 69),Z2457⟩,⟨⟨Z791,Z3614,Z791,Z791⟩,⟨Z1484,Z4105,Z1484,Z1484⟩,(R u121 Z2107 121),Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3696,Z860,Z860⟩,⟨Z1514,(R Z4128 u56 56),Z1514,Z1514⟩,(R Z2166 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z2910 u116 116),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3897,Z1034,Z1034⟩,Z1626,Z2272⟩,⟨⟨Z533,Z3283,Z533,Z533⟩,⟨Z1204,(R Z3971 u56 56),Z1204,Z1204⟩,Z1794,Z2379⟩,⟨⟨Z682,Z3437,Z682,Z682⟩,⟨(R u91 Z1404 91),Z4043,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u70 Z1951 70),Z2480⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z3746,Z897,Z897⟩,⟨Z1534,Z4146,Z1534,Z1534⟩,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3915,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1675 65),Z2309⟩,⟨⟨Z571,Z3305,Z571,Z571⟩,⟨(R Z1290 u25 25),Z3989,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1830,Z2409⟩,⟨⟨(R u71 Z727 71),Z3505,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1420,Z4061,Z1420,Z1420⟩,(R u71 Z2003 71),Z2541⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2820,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z960,Z3806,Z960,Z960⟩,(R u91 Z1567 91),Z2234⟩,⟨⟨Z446,Z3204,Z446,Z446⟩,⟨Z1105,Z3933,Z1105,Z1105⟩,Z1707,Z2335⟩,⟨⟨Z609,Z3324,Z609,Z609⟩,⟨(R Z1318 u122 122),(R Z4007 u56 56),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1880,Z2429⟩,⟨⟨Z769,Z3568,Z769,Z769⟩,⟨Z1462,Z4092,Z1462,Z1462⟩,Z2059,(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2847,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z3873,Z988,Z988⟩,Z1607,Z2256⟩,⟨⟨Z474,Z3257,Z474,Z474⟩,⟨(R u71 Z1153 71),Z3953,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1745,Z2359⟩,⟨⟨(R u6 Z644 6),Z3384,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4024,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u6 Z1918 6),Z2461⟩,⟨⟨(R u65 Z821 65),Z3618,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1488,Z4110,Z1488,Z1488⟩,Z2135,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3712,Z875,Z875⟩,⟨Z1519,Z4132,Z1519,Z1519⟩,Z2170⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z3901,Z1041,Z1041⟩,Z1634,Z2276⟩,⟨⟨Z551,Z3293,Z551,Z551⟩,⟨Z1213,Z3975,Z1213,Z1213⟩,Z1807,Z2383⟩,⟨⟨(R u7 Z694 7),Z3445,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u91 Z1408 91),Z4047,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u7 Z1965 7),Z2485⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z3760,Z925,Z925⟩,⟨Z1543,Z4151,Z1543,Z1543⟩,(R Z2222 u123 123)⟩,⟨⟨(R u65 Z412 65),(R (R Z3103 u116 116) u123 123),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1077 6),Z3919,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1682 65),Z2320⟩,⟨⟨Z577,Z3309,Z577,Z577⟩,⟨(R (R Z1294 u25 25) u58 58),Z3993,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1838,Z2413⟩,⟨⟨Z735,Z3514,Z735,Z735⟩,⟨Z1430,Z4079,Z1430,Z1430⟩,Z2016,(R (R Z2562 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2834,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z970,Z3823,Z970,Z970⟩,(R u91 Z1572 91),Z2238⟩,⟨⟨Z453,(R (R Z3209 u122 122) u125 125),Z453,Z453⟩,⟨(R u7 Z1118 7),Z3937,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1722,Z2340⟩,⟨⟨Z616,Z3335,Z616,Z616⟩,⟨(R u91 Z1349 91),Z4011,(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z1886,Z2433⟩,⟨⟨Z777,Z3589,Z777,Z777⟩,⟨(R Z1476 u125 125),Z4097,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2063,(R u115 Z2639 115)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2887,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1000 u116 116),Z3877,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1611,Z2260⟩,⟨⟨(R Z500 u27 27),(R Z3262 u123 123),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1163,Z3957,Z1163,Z1163⟩,Z1751,Z2363⟩,⟨⟨(R u6 Z651 6),Z3390,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1387,Z4029,Z1387,Z1387⟩,(R u6 Z1924 6),Z2465⟩,⟨⟨(R u65 Z830 65),Z3625,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1493,Z4114,Z1493,Z1493⟩,(R (R Z2142 u41 41) u58 58),(R (R Z2725 u49 49) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2736,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z840,Z3654,Z840,Z840⟩,⟨Z1500,Z4120,Z1500,Z1500⟩,Z2150⟩,⟨⟨(R u71 Z309 71),Z2899,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3882,Z1013,Z1013⟩,Z1617,Z2265⟩,⟨⟨(R u91 Z510 91),Z3268,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1191,Z3962,Z1191,Z1191⟩,Z1777,Z2369⟩,⟨⟨(R u70 Z668 70),Z3424,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1392,Z4035,Z1392,Z1392⟩,(R u70 Z1940 70),Z2470⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2780,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3719,Z884,Z884⟩,⟨Z1526,Z4138,Z1526,Z1526⟩,Z2201⟩,⟨⟨(R u1 Z370 1),Z3052,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z3906,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,(R Z2300 u61 61)⟩,⟨⟨Z560,Z3298,Z560,Z560⟩,⟨(R u121 Z1252 121),Z3980,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1821,Z2388⟩,⟨⟨Z709,Z3473,Z709,Z709⟩,⟨Z1413,Z4053,Z1413,Z1413⟩,(R u71 Z1991 71),(R u121 Z2522 121)⟩⟩,⟨⟨⟨Z164,Z2800,Z164,Z164⟩,⟨(R u115 (R u91 Z933 91) 115),Z3778,(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,⟨(R Z1560 u27 27),Z4161,(R Z1560 u27 27),(R Z1560 u27 27)⟩,Z2227⟩,⟨⟨Z431,(R (R Z3181 u58 58) u61 61),Z431,Z431⟩,⟨(R u70 Z1093 70),Z3924,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1695,(R Z2328 u125 125)⟩,⟨⟨Z586,Z3316,Z586,Z586⟩,⟨Z1303,Z3998,Z1303,Z1303⟩,(R Z1850 u116 116),Z2419⟩,⟨⟨Z751,Z3531,Z751,Z751⟩,⟨(R (R Z1451 u25 25) u61 61),Z4085,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2042,Z2573⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u115 Z2839 115),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z976,Z3860,Z976,Z976⟩,(R u91 Z1579 91),Z2243⟩,⟨⟨Z463,(R u59 Z3228 59),Z463,Z463⟩,⟨(R u71 Z1139 71),Z3944,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1731,Z2346⟩,⟨⟨(R Z627 u69 69),Z3372,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1359 91),Z4016,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R Z1900 u69 69),Z2449⟩,⟨⟨Z787,Z3610,Z787,Z787⟩,⟨Z1481,Z4102,Z1481,Z1481⟩,(R u121 Z2102 121),(R (R u115 Z2646 115) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2751 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3661,Z854,Z854⟩,⟨Z1511,Z4124,Z1511,Z1511⟩,Z2161⟩,⟨⟨(R u71 Z313 71),(R Z2907 u116 116),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3891,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1622,Z2269⟩,⟨⟨(R u91 Z519 91),Z3276,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1198,Z3966,Z1198,Z1198⟩,(R u115 Z1784 115),Z2376⟩,⟨⟨(R u70 Z676 70),Z3433,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1400 u27 27),Z4039,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u70 Z1947 70),Z2477⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2784,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3737,Z894,Z894⟩,⟨Z1531,(R Z4143 u56 56),Z1531,Z1531⟩,Z2209⟩,⟨⟨(R u65 Z399 65),(R u59 Z3060 59),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z3912,Z1057,Z1057⟩,(R (R Z1661 u41 41) u49 49),Z2304⟩,⟨⟨Z564,Z3302,Z564,Z564⟩,⟨(R u121 Z1260 121),Z3984,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1826,Z2393⟩,⟨⟨(R u71 Z721 71),Z3500,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1417,Z4058,Z1417,Z1417⟩,(R u71 Z1999 71),(R u121 (R u115 Z2529 115) 121)⟩⟩,⟨⟨⟨Z190,Z2804,Z190,Z190⟩,⟨(R u115 (R u91 Z942 91) 115),Z3801,(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,⟨Z1564,Z4165,Z1564,Z1564⟩,Z2231⟩,⟨⟨Z440,Z3198,Z440,Z440⟩,⟨(R u70 Z1100 70),Z3930,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,Z2332⟩,⟨⟨(R Z601 u5 5),Z3320,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1312,Z4002,Z1312,Z1312⟩,Z1866,Z2424⟩,⟨⟨Z763,Z3563,Z763,Z763⟩,⟨Z1456,Z4089,Z1456,Z1456⟩,Z2049,(R (R Z2589 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u115 Z2844 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z3864,Z982,Z982⟩,Z1596,Z2253⟩,⟨⟨Z471,Z3245,Z471,Z471⟩,⟨(R u71 Z1148 71),Z3948,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1742,Z2356⟩,⟨⟨(R u6 Z638 6),Z3378,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4021,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R Z1904 u69 69),Z2458⟩,⟨⟨Z792,Z3615,Z792,Z792⟩,⟨Z1485,Z4106,Z1485,Z1485⟩,(R u121 Z2109 121),Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3707,Z863,Z863⟩,⟨Z1516,Z4129,Z1516,Z1516⟩,(R Z2167 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2911 u116 116),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3898,Z1035,Z1035⟩,Z1627,Z2273⟩,⟨⟨Z534,(R Z3288 u56 56),Z534,Z534⟩,⟨Z1207,(R Z3972 u56 56),Z1207,Z1207⟩,Z1799,Z2380⟩,⟨⟨Z686,Z3439,Z686,Z686⟩,⟨(R u91 Z1405 91),(R Z4044 u56 56),(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z1952,Z2482⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2788,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3756,Z898,Z898⟩,⟨Z1536,Z4148,Z1536,Z1536⟩,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z408 65),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z3916,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1676 65),Z2311⟩,⟨⟨Z574,Z3306,Z574,Z574⟩,⟨(R (R Z1291 u25 25) u58 58),Z3990,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1832,Z2410⟩,⟨⟨(R u71 Z729 71),Z3509,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1421,Z4062,Z1421,Z1421⟩,(R u71 Z2004 71),Z2553⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2821,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z961,Z3816,Z961,Z961⟩,Z1569,Z2235⟩,⟨⟨Z448,(R (R Z3205 u122 122) u125 125),Z448,Z448⟩,⟨Z1110,Z3934,Z1110,Z1110⟩,Z1710,Z2336⟩,⟨⟨Z610,Z3328,Z610,Z610⟩,⟨(R Z1319 u122 122),(R Z4008 u56 56),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1881,Z2430⟩,⟨⟨Z771,Z3569,Z771,Z771⟩,⟨Z1466,Z4093,Z1466,Z1466⟩,Z2060,(R u115 Z2632 115)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u115 Z2849 115),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,Z3874,Z991,Z991⟩,Z1608,Z2257⟩,⟨⟨Z478,(R (R Z3258 u123 123) u125 125),Z478,Z478⟩,⟨(R u71 Z1155 71),Z3954,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,Z2360⟩,⟨⟨(R u6 Z647 6),Z3385,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4025,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u6 Z1920 6),Z2462⟩,⟨⟨(R u65 Z824 65),Z3619,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1490,Z4111,Z1490,Z1490⟩,(R (R Z2138 u41 41) u58 58),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2770,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3713,Z876,Z876⟩,⟨Z1520,Z4133,Z1520,Z1520⟩,(R u59 Z2189 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z3902,Z1043,Z1043⟩,Z1635,Z2280⟩,⟨⟨Z552,Z3294,Z552,Z552⟩,⟨Z1214,Z3976,Z1214,Z1214⟩,Z1810,Z2384⟩,⟨⟨(R u7 Z697 7),Z3446,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u91 Z1409 91),Z4049,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u7 Z1967 7),Z2486⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2793,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z926 91),Z3762,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨Z1544,Z4152,Z1544,Z1544⟩,Z2223⟩,⟨⟨Z417,Z3158,Z417,Z417⟩,⟨Z1079,Z3920,Z1079,Z1079⟩,(R u65 Z1684 65),(R Z2323 u125 125)⟩,⟨⟨Z578,Z3310,Z578,Z578⟩,⟨(R Z1295 u58 58),Z3994,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1846 u116 116),Z2414⟩,⟨⟨Z739,Z3515,Z739,Z739⟩,⟨Z1431,Z4080,Z1431,Z1431⟩,Z2022,(R (R Z2563 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2835,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3830,Z972,Z972⟩,(R u91 Z1573 91),Z2239⟩,⟨⟨Z454,(R Z3210 u122 122),Z454,Z454⟩,⟨(R u7 Z1122 7),Z3938,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,Z2341⟩,⟨⟨Z618,Z3337,Z618,Z618⟩,⟨(R u91 Z1350 91),Z4012,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1889,Z2434⟩,⟨⟨Z778,Z3591,Z778,Z778⟩,⟨(R Z1477 u125 125),(R Z4098 u56 56),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2093 121),(R (R (R u115 Z2641 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2888,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1001 u116 116),Z3878,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1612,Z2261⟩,⟨⟨(R u91 Z503 91),(R (R Z3263 u123 123) u125 125),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1168,Z3958,Z1168,Z1168⟩,(R Z1772 u51 51),Z2365⟩,⟨⟨(R u6 Z653 6),Z3412,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1388,Z4030,Z1388,Z1388⟩,(R u6 Z1925 6),Z2466⟩,⟨⟨(R u65 Z832 65),Z3627,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1494,Z4115,Z1494,Z1494⟩,(R Z2143 u58 58),(R (R Z2726 u49 49) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2747 u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3656,Z845,Z845⟩,⟨Z1508,Z4121,Z1508,Z1508⟩,Z2154⟩,⟨⟨(R u71 Z310 71),Z2900,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z3883,Z1019,Z1019⟩,Z1618,Z2266⟩,⟨⟨(R u91 Z512 91),Z3270,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1193,Z3963,Z1193,Z1193⟩,(R u115 Z1778 115),Z2371⟩,⟨⟨(R u70 Z670 70),Z3425,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1393,Z4036,Z1393,Z1393⟩,(R u70 Z1941 70),Z2472⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2781,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3724,Z886,Z886⟩,⟨Z1528,Z4139,Z1528,Z1528⟩,Z2203⟩,⟨⟨(R u1 Z373 1),(R u59 Z3057 59),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z3907,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1640,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z561,Z3299,Z561,Z561⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3981,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1823,Z2389⟩,⟨⟨(R u71 Z714 71),Z3477,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1414,Z4054,Z1414,Z1414⟩,(R u71 Z1993 71),(R u121 Z2523 121)⟩⟩,⟨⟨⟨Z187,Z2801,Z187,Z187⟩,⟨(R u91 Z935 91),Z3780,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨(R u91 Z1561 91),(R Z4162 u56 56),(R u91 Z1561 91),(R u91 Z1561 91)⟩,Z2228⟩,⟨⟨Z433,(R Z3182 u61 61),Z433,Z433⟩,⟨(R u70 Z1095 70),Z3925,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,Z2329⟩,⟨⟨Z590,Z3317,Z590,Z590⟩,⟨Z1306,Z3999,Z1306,Z1306⟩,(R Z1851 u116 116),Z2420⟩,⟨⟨Z755,Z3545,Z755,Z755⟩,⟨(R Z1452 u61 61),(R Z4086 u56 56),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2043,Z2577⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2840,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z977,Z3861,Z977,Z977⟩,Z1584,Z2250⟩,⟨⟨Z466,(R u59 Z3229 59),Z466,Z466⟩,⟨(R u71 Z1142 71),Z3945,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1733,Z2348⟩,⟨⟨(R Z628 u69 69),Z3373,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1360 91),Z4018,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R Z1901 u69 69),Z2450⟩,⟨⟨Z789,Z3611,Z789,Z789⟩,⟨Z1482,Z4103,Z1482,Z1482⟩,(R u121 Z2104 121),Z2661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2752 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3675,Z856,Z856⟩,⟨Z1512,Z4125,Z1512,Z1512⟩,(R Z2164 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2908 u116 116),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1031,Z3895,Z1031,Z1031⟩,Z1624,Z2270⟩,⟨⟨Z522,Z3277,Z522,Z522⟩,⟨Z1200,Z3969,Z1200,Z1200⟩,(R u115 Z1786 115),Z2377⟩,⟨⟨(R u70 Z677 70),Z3434,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1402 91),Z4040,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u70 Z1949 70),Z2478⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2785,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3739,Z895,Z895⟩,⟨Z1532,Z4144,Z1532,Z1532⟩,Z2211⟩,⟨⟨(R u65 Z402 65),(R Z3078 u58 58),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1060 6),Z3913,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2306⟩,⟨⟨Z568,Z3303,Z568,Z568⟩,⟨(R u121 Z1261 121),Z3987,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1827,Z2394⟩,⟨⟨(R u71 Z723 71),Z3501,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1418,(R Z4059 u56 56),Z1418,Z1418⟩,(R u71 Z2000 71),(R u121 Z2531 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2805,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3803,Z951,Z951⟩,⟨(R u91 Z1565 91),Z4166,(R u91 Z1565 91),(R u91 Z1565 91)⟩,Z2232⟩,⟨⟨Z442,Z3199,Z442,Z442⟩,⟨(R u70 Z1102 70),(R Z3931 u56 56),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1704,Z2333⟩,⟨⟨(R Z602 u5 5),Z3321,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1316,Z4005,Z1316,Z1316⟩,Z1869,Z2425⟩,⟨⟨Z766,Z3564,Z766,Z766⟩,⟨Z1459,Z4090,Z1459,Z1459⟩,Z2051,(R (R Z2591 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u115 Z2845 115),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,Z3866,Z983,Z983⟩,Z1601,Z2254⟩,⟨⟨Z472,Z3246,Z472,Z472⟩,⟨(R u71 Z1150 71),Z3951,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1743,Z2357⟩,⟨⟨(R u6 Z641 6),Z3380,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4022,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z1905,Z2459⟩,⟨⟨(R u1 Z795 1),Z3616,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1486,Z4108,Z1486,Z1486⟩,Z2112,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3708,Z868,Z868⟩,⟨Z1517,Z4130,Z1517,Z1517⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2942 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z3899,Z1037,Z1037⟩,Z1628,Z2274⟩,⟨⟨Z537,Z3291,Z537,Z537⟩,⟨Z1210,Z3973,Z1210,Z1210⟩,Z1800,Z2381⟩,⟨⟨(R u7 Z688 7),Z3441,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u91 Z1406 91),Z4045,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z1958,Z2483⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2790,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z922 u27 27) u51 51),Z3758,(R (R Z922 u27 27) u51 51),(R (R Z922 u27 27) u51 51)⟩,⟨Z1537,(R Z4149 u56 56),Z1537,Z1537⟩,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z409 65),(R (R Z3101 u122 122) u123 123),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1074 6),Z3917,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),Z2313⟩,⟨⟨Z575,Z3307,Z575,Z575⟩,⟨(R (R Z1292 u25 25) u58 58),Z3991,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1834,Z2411⟩,⟨⟨(R u71 Z730 71),Z3510,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1427,Z4077,Z1427,Z1427⟩,Z2005,Z2557⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z2829 u51 51) u56 56),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z963,Z3817,Z963,Z963⟩,Z1570,Z2236⟩,⟨⟨Z450,(R (R Z3206 u122 122) u125 125),Z450,Z450⟩,⟨(R u7 Z1113 7),Z3935,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1720,Z2337⟩,⟨⟨Z612,Z3331,Z612,Z612⟩,⟨(R Z1320 u122 122),Z4009,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1883,Z2431⟩,⟨⟨Z772,Z3570,Z772,Z772⟩,⟨Z1468,Z4094,Z1468,Z1468⟩,Z2061,(R u115 Z2633 115)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u115 Z2850 115),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3875,Z998,Z998⟩,Z1609,Z2258⟩,⟨⟨Z481,(R (R Z3259 u123 123) u125 125),Z481,Z481⟩,⟨(R u71 Z1156 71),Z3955,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1747,Z2361⟩,⟨⟨(R u6 Z648 6),Z3386,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1375,Z4027,Z1375,Z1375⟩,(R u6 Z1921 6),Z2463⟩,⟨⟨(R u65 Z826 65),Z3620,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1491,Z4112,Z1491,Z1491⟩,(R (R Z2140 u41 41) u58 58),(R (R Z2721 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2771,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3715,Z878,Z878⟩,⟨Z1522,Z4135,Z1522,Z1522⟩,(R Z2192 u41 41)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u59 (R u57 Z3000 57) 59),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z3903,Z1045,Z1045⟩,Z1636,Z2285⟩,⟨⟨Z553,Z3295,Z553,Z553⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3977,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1812,Z2385⟩,⟨⟨(R u7 Z703 7),Z3467,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1410 91),Z4050,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u7 Z1974 7),Z2487⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2794,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u115 Z928 115),Z3763,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1549,(R Z4158 u56 56),Z1549,Z1549⟩,Z2224⟩,⟨⟨Z421,Z3178,Z421,Z421⟩,⟨(R u70 Z1086 70),Z3921,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1685 65),(R Z2325 u125 125)⟩,⟨⟨Z579,Z3313,Z579,Z579⟩,⟨Z1296,Z3995,Z1296,Z1296⟩,Z1847,Z2415⟩,⟨⟨Z745,Z3519,Z745,Z745⟩,⟨Z1436,Z4081,Z1436,Z1436⟩,(R Z2034 u56 56),(R (R Z2565 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2836,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3854,Z973,Z973⟩,Z1575,Z2240⟩,⟨⟨Z457,Z3211,Z457,Z457⟩,⟨(R u7 Z1124 7),Z3940,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1725,Z2342⟩,⟨⟨Z619,Z3339,Z619,Z619⟩,⟨(R u91 Z1353 91),Z4013,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z1890,Z2435⟩,⟨⟨Z781,Z3593,Z781,Z781⟩,⟨(R Z1478 u125 125),Z4099,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2096 121),(R (R (R u115 Z2642 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2889,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1002 u116 116),Z3879,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1613,Z2262⟩,⟨⟨Z504,Z3264,Z504,Z504⟩,⟨Z1174,Z3959,Z1174,Z1174⟩,Z1773,Z2366⟩,⟨⟨(R u70 Z661 70),Z3415,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1389,Z4031,Z1389,Z1389⟩,Z1926,Z2467⟩,⟨⟨(R u65 Z834 65),Z3629,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1496,Z4116,Z1496,Z1496⟩,Z2145,Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2748 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3658,Z847,Z847⟩,⟨Z1509,Z4122,Z1509,Z1509⟩,Z2156⟩,⟨⟨(R u71 Z311 71),Z2901,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3885,Z1022,Z1022⟩,Z1620,Z2267⟩,⟨⟨Z513,Z3271,Z513,Z513⟩,⟨Z1194,Z3964,Z1194,Z1194⟩,(R u115 Z1780 115),Z2372⟩,⟨⟨(R u70 Z673 70),Z3427,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1394,Z4037,Z1394,Z1394⟩,(R u70 Z1944 70),Z2473⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2782,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3733,Z889,Z889⟩,⟨Z1529,Z4140,Z1529,Z1529⟩,Z2205⟩,⟨⟨(R u1 Z379 1),(R u59 Z3058 59),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z3908,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1647 1),(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z562,Z3300,Z562,Z562⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3982,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1824,Z2390⟩,⟨⟨(R u71 Z717 71),Z3479,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1415,Z4055,Z1415,Z1415⟩,(R u71 Z1994 71),(R u121 (R u115 Z2525 115) 121)⟩⟩,⟨⟨⟨Z188,Z2802,Z188,Z188⟩,⟨(R u115 Z937 115),Z3782,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1562,(R Z4163 u56 56),Z1562,Z1562⟩,Z2229⟩,⟨⟨Z434,(R (R Z3183 u58 58) u61 61),Z434,Z434⟩,⟨(R u70 Z1097 70),Z3926,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1698,Z2330⟩,⟨⟨Z596,Z3318,Z596,Z596⟩,⟨Z1307,Z4000,Z1307,Z1307⟩,Z1852,Z2421⟩,⟨⟨Z758,Z3546,Z758,Z758⟩,⟨(R (R Z1453 u25 25) u61 61),Z4087,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2045,Z2586⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2841,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z3862,Z978,Z978⟩,Z1587,Z2251⟩,⟨⟨Z468,(R u59 Z3230 59),Z468,Z468⟩,⟨(R u71 Z1144 71),Z3946,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,Z2351⟩,⟨⟨(R Z630 u69 69),Z3375,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1362 91),Z4019,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R Z1902 u69 69),Z2456⟩,⟨⟨Z790,Z3613,Z790,Z790⟩,⟨Z1483,Z4104,Z1483,Z1483⟩,(R u121 Z2106 121),Z2662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3690,Z858,Z858⟩,⟨Z1513,Z4127,Z1513,Z1513⟩,Z2165⟩,⟨⟨Z315,Z2909,Z315,Z315⟩,⟨Z1032,Z3896,Z1032,Z1032⟩,Z1625,Z2271⟩,⟨⟨Z527,Z3280,Z527,Z527⟩,⟨Z1202,Z3970,Z1202,Z1202⟩,(R u115 Z1789 115),Z2378⟩,⟨⟨(R u70 Z679 70),Z3436,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1403 91),Z4041,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u70 Z1950 70),Z2479⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2786,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3741,Z896,Z896⟩,⟨Z1533,Z4145,Z1533,Z1533⟩,Z2214⟩,⟨⟨(R u65 Z403 65),Z3097,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1067 6),Z3914,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),Z2307⟩,⟨⟨Z569,Z3304,Z569,Z569⟩,⟨Z1269,Z3988,Z1269,Z1269⟩,Z1829,Z2395⟩,⟨⟨(R u71 Z726 71),Z3503,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1419,Z4060,Z1419,Z1419⟩,(R u71 Z2002 71),(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2806,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,Z3805,Z958,Z958⟩,⟨(R u91 Z1566 91),Z4167,(R u91 Z1566 91),(R u91 Z1566 91)⟩,Z2233⟩,⟨⟨Z443,Z3200,Z443,Z443⟩,⟨(R u70 Z1103 70),(R Z3932 u56 56),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1705,Z2334⟩,⟨⟨Z607,Z3322,Z607,Z607⟩,⟨(R Z1317 u122 122),Z4006,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1875 u5 5),Z2427⟩,⟨⟨Z768,Z3566,Z768,Z768⟩,⟨Z1460,Z4091,Z1460,Z1460⟩,Z2054,(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2846,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z985,Z3868,Z985,Z985⟩,Z1603,Z2255⟩,⟨⟨Z473,Z3247,Z473,Z473⟩,⟨(R u71 Z1152 71),Z3952,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1744,Z2358⟩,⟨⟨(R u6 Z642 6),Z3382,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4023,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u6 Z1909 6),Z2460⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3617,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1487,(R Z4109 u56 56),Z1487,Z1487⟩,Z2117,Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3710,Z873,Z873⟩,⟨Z1518,Z4131,Z1518,Z1518⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z3900,Z1039,Z1039⟩,Z1630,Z2275⟩,⟨⟨Z550,Z3292,Z550,Z550⟩,⟨Z1212,Z3974,Z1212,Z1212⟩,Z1801,Z2382⟩,⟨⟨(R u7 Z691 7),Z3443,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1407 91),Z4046,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u7 Z1962 7),Z2484⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2791,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z924 u27 27) u51 51),Z3759,(R (R Z924 u27 27) u51 51),(R (R Z924 u27 27) u51 51)⟩,⟨Z1538,Z4150,Z1538,Z1538⟩,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z411 65),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),Z3918,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1681 65),Z2315⟩,⟨⟨Z576,Z3308,Z576,Z576⟩,⟨(R (R Z1293 u25 25) u58 58),Z3992,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1836,Z2412⟩,⟨⟨(R u71 Z732 71),Z3512,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1428,Z4078,Z1428,Z1428⟩,Z2011,Z2560⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u115 Z2833 115),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z964,Z3818,Z964,Z964⟩,(R u91 Z1571 91),Z2237⟩,⟨⟨Z451,(R (R Z3207 u122 122) u125 125),Z451,Z451⟩,⟨(R u7 Z1116 7),Z3936,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1721,Z2339⟩,⟨⟨Z613,Z3333,Z613,Z613⟩,⟨(R Z1321 u122 122),Z4010,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1884,Z2432⟩,⟨⟨Z775,Z3585,Z775,Z775⟩,⟨Z1471,Z4095,Z1471,Z1471⟩,Z2062,(R u115 Z2636 115)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2856,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z999 u116 116),Z3876,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1610,Z2259⟩,⟨⟨(R Z498 u27 27),(R (R Z3260 u123 123) u125 125),(R Z498 u27 27),(R Z498 u27 27)⟩,⟨Z1158,Z3956,Z1158,Z1158⟩,Z1748,Z2362⟩,⟨⟨(R u6 Z650 6),Z3388,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1386,(R Z4028 u56 56),Z1386,Z1386⟩,(R u6 Z1923 6),Z2464⟩,⟨⟨(R u65 Z828 65),Z3623,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1492,Z4113,Z1492,Z1492⟩,(R (R Z2141 u41 41) u58 58),(R (R Z2722 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2776 u56 56),Z35,Z35⟩,⟨Z880,Z3716,Z880,Z880⟩,⟨Z1523,(R Z4136 u56 56),Z1523,Z1523⟩,Z2198⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u59 (R u57 Z3002 57) 59),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z3904,Z1048,Z1048⟩,Z1637,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z556,Z3296,Z556,Z556⟩,⟨(R u121 Z1249 121),Z3978,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1816,Z2386⟩,⟨⟨(R u7 Z704 7),Z3470,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u91 Z1411 91),Z4051,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u7 Z1976 7),(R u121 (R u115 Z2516 115) 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2796,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z929 91),Z3775,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨Z1550,Z4159,Z1550,Z1550⟩,Z2225⟩,⟨⟨Z424,(R (R Z3179 u58 58) u61 61),Z424,Z424⟩,⟨(R u70 Z1089 70),Z3922,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1687,(R Z2326 u125 125)⟩,⟨⟨Z580,Z3314,Z580,Z580⟩,⟨Z1297,Z3996,Z1297,Z1297⟩,(R Z1848 u116 116),Z2416⟩,⟨⟨Z746,Z3522,Z746,Z746⟩,⟨Z1442,Z4082,Z1442,Z1442⟩,(R Z2035 u56 56),(R (R Z2566 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u115 Z2837 115),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z974,Z3858,Z974,Z974⟩,Z1576,Z2241⟩,⟨⟨Z459,(R u59 Z3216 59),Z459,Z459⟩,⟨(R u7 Z1127 7),Z3942,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2343⟩,⟨⟨Z622,Z3341,Z622,Z622⟩,⟨(R u91 Z1354 91),Z4014,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z1892,Z2439⟩,⟨⟨Z784,Z3595,Z784,Z784⟩,⟨(R Z1479 u125 125),Z4100,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2098 121),(R (R (R u115 Z2644 115) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2893,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1003 u116 116),Z3880,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1614,Z2263⟩,⟨⟨(R u91 Z506 91),Z3265,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R Z1186 u56 56),Z3960,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1774,Z2367⟩,⟨⟨(R u70 Z664 70),Z3417,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1390,Z4032,Z1390,Z1390⟩,(R u70 Z1935 70),Z2468⟩,⟨⟨(R u65 Z835 65),Z3647,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1497,Z4118,Z1497,Z1497⟩,Z2147,Z2730⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
