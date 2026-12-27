import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2474032 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 206716307046456) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 11275395112) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 140200686117051) (lf 139103322218715)) (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 131951596797976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 118210990497987) (lf 7181459491)) (node (node (lf 828750302635278472) (lf 3408183) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3557187603) (lf 125358687682646) (lf 3557187603) (lf 3557187603)) (lf 14832771277) (lf 9150634525732254580904)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 1761367) (lf 69826572574827))) (node (node (node (lf 73733) (lf 140754468831420) (lf 73733) (lf 73733)) (node (lf 128104447402149) (lf 15704342535) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744829) (lf 69825498701855)) (node (node (lf 5570224147) (lf 3326221) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 138549740404776) (lf 7449485359) (lf 7449485359)) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 120409073885339) (lf 3211591) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366442524836) (lf 15436873824) (lf 103366442524836) (lf 103366442524836)) (lf 14966989007) (lf 13355929156955920744490)) (node (node (lf 8265006124671624773776) (lf 3375485) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860077) (lf 8120885321) (lf 140203773485263))) (node (node (node (lf 79790579942186610048679940) (lf 141304358756543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123400) (lf 12886089792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 122610245099727)) (node (node (lf 99516339658901) (lf 3277083) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 109963645616186) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 62129454227497)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (node (lf 4362543129) (lf 17047535742) (lf 4362543129) (lf 4362543129)) (lf 114912858317001) (lf 68726792478765)) (node (node (lf 29140078370853) (lf 1187973) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 51133398278171) (lf 141303419363565))) (node (node (node (lf 1679517) (lf 141304224686305) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 16643981329) (lf 129205167022243) (lf 129205167022243)) (lf 6778626117) (lf 141302345490641)) (node (node (lf 7895918115861830975622) (lf 3195179) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 128655746220096) (lf 132503030849709) (lf 132503030849709)) (lf 1053962173398221003) (lf 136904835915977)) (node (node (lf 4228128799) (lf 3539301) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 679955) (lf 139104127639757)) (node (node (lf 6641602578041397330052) (lf 15301910628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808193998979228) (lf 122060489179290) (lf 8892402629997261095088)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754200363192) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57727112241189) (lf 12886007872) (lf 57727112241189) (lf 57727112241189)) (lf 140200551866527) (lf 139103322218701)) (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 98967321215016) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 57731139264549)) (node (node (lf 50031738724379) (lf 3440955) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (lf 15906611405) (lf 61030211084387)) (node (node (lf 87045020344130017658339344) (lf 3473779) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637210) (lf 14967038151) (lf 69826438324271))) (node (node (node (lf 1122437) (lf 2089087) (lf 1122437) (lf 1122437)) (node (lf 101716705222821) (lf 16643981319) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744817) (lf 69825364418639)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 109963242962996) (lf 4228243495) (lf 4228243495)) (lf 128107132035269) (lf 127558718357668)) (node (node (lf 120409073868947) (lf 3195211) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 138553498501216) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714443) (lf 130857723322538)) (node (node (lf 2886000675) (lf 3473789) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 991329) (lf 9372026984762097385646))) (node (node (node (lf 7379382255801213173892) (lf 140203773386943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831894059) (lf 14630469649) (lf 58827831894059) (lf 58827831894059)) (lf 6644342851) (lf 140202699612319)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 26941189365801) (lf 15436562490) (lf 26941189365801) (lf 26941189365801)) (lf 113813212455107) (lf 66528037642313)) (node (node (lf 12684861595) (lf 3490139) (lf 12684861595) (lf 12684861595)) (node (lf 8120639513) (lf 139653681234026) (lf 8120639513) (lf 8120639513)) (lf 132506252353743) (lf 68727060930637)) (node (node (lf 88253503491431971867082756) (lf 12080685108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138605) (lf 12765570287955624935450) (lf 132507192074417))) (node (node (node (lf 385041) (lf 141303956250817) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 17046839422) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840311491) (lf 123709890896033)) (node (node (lf 1253401) (lf 3522861) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 139650862661696) (lf 106114751766697) (lf 106114751766697)) (lf 6241755211) (lf 132506789388489)) (node (node (lf 6375596059) (lf 3441003) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 6107586627) (lf 132507057823917)) (node (node (lf 8412526040113757855876) (lf 15704563818) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362592303) (lf 53332555816989) (lf 811091)))) (node (node (node (node (lf 1204359) (lf 208915598770236) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 14362402902) (lf 57727649128485) (lf 57727649128485)) (lf 1144019871287591070) (lf 1135030266232520860)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 117659019165736) (lf 12684992677) (lf 12684992677)) (lf 8486466154191170060422) (lf 13134568226422340206660)) (node (node (lf 10404224882845128286226) (lf 3375425) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638464533) (lf 125358956118106) (lf 31339638464533) (lf 31339638464533)) (lf 6376005711) (lf 59930565173291)) (node (node (lf 123705863954585) (lf 3375481) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 122060220711062) (lf 132507192090831))) (node (node (node (lf 73735) (lf 210015244501054) (lf 73735) (lf 73735)) (node (lf 128104447385737) (lf 17046683655) (lf 128104447385737) (lf 128104447385737)) (lf 106115557105825) (lf 123710025195727)) (node (node (lf 1220629) (lf 3391763) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (lf 936859236700815496) (lf 15638257831)) (node (node (lf 2214830107) (lf 3178833) (lf 2214830107) (lf 2214830107)) (node (lf 1396149973103722518) (lf 131956697071716) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 11208532131) (lf 3408255) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 991257) (lf 62129856946257))) (node (node (node (lf 630801) (lf 141304359002337) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 15301640209) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 1843297)) (node (node (lf 47830836371475) (lf 3326245) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416605737) (lf 138550948364346) (lf 35737416605737) (lf 35737416605737)) (lf 129206375243971) (lf 13282196222757233557544)) (node (node (lf 14832378013) (lf 3490145) (lf 14832378013) (lf 14832378013)) (node (lf 31339638497305) (lf 138555109113976) (lf 31339638497305) (lf 31339638497305)) (lf 132506252353737) (lf 110016382146554406048989228)) (node (node (lf 125905424130211) (lf 13422862408) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472861) (lf 122610379350171) (lf 141303419347153))) (node (node (node (lf 385055) (lf 9482770506747171700928) (lf 385055) (lf 385055)) (node (lf 4094009387) (lf 105563317338136) (lf 4094009387) (lf 4094009387)) (lf 1026930679425286276) (lf 1153045214564941984)) (node (node (lf 101715094462613) (lf 3309873) (lf 101715094462613) (lf 101715094462613)) (node (lf 7084346957107568115856) (lf 15436677192) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241755205) (lf 128108474212521)) (node (node (lf 12819112095) (lf 3211631) (lf 12819112095) (lf 12819112095)) (lf 1116994424494424216) (lf 6241804357) (lf 139104127590573)) (node (node (lf 10846892702916925472774) (lf 16644087928) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823350956063) (lf 68725718605901) (lf 2089209)))) (node (node (node (node (lf 1597587) (lf 141304224653501) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 15301640199) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568160) (lf 53332690034775)) (node (node (lf 1543675923) (lf 3195149) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 15436415016) (lf 1433647) (lf 1433647)) (lf 5436416071) (lf 13134568226422339960868)) (node (node (lf 102815008792731) (lf 3547567) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 136354072559706) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989319) (lf 58830516477995)) (node (node (lf 123708011454621) (lf 3473785) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 712729) (lf 140203907735759))) (node (node (node (lf 1122439) (lf 17249067231) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 12080783412) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 140202833862871)) (node (node (lf 83417800140907063963435012) (lf 3227927) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (lf 1044949476249731208) (lf 1071984270166769830)) (node (node (lf 2214830101) (lf 3391829) (lf 2214830101) (lf 2214830101)) (node (lf 3825639465) (lf 15705358442) (lf 3825639465) (lf 3825639465)) (lf 62127843418185) (lf 68726792478821)) (node (node (lf 1351717) (lf 3539327) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 8120770585) (lf 13577312605488510992432))) (node (node (node (lf 9887797121271134814212) (lf 141304358772929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 15704342545) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 12986944728738600452128)) (node (node (lf 87421443301523) (lf 3309863) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 119859653066816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 8117414157133615939732) (lf 3375461) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 8855446076609772716176) (lf 132507057873069)) (node (node (lf 99517413531813) (lf 14630821978) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697964) (lf 999920078253801626) (lf 141303419314353))) (node (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 123155503644696) (lf 7315267629) (lf 7315267629)) (lf 47834058006599) (lf 7181475939)) (node (node (lf 6789122479188201341064) (lf 3424565) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827363070096) (lf 138551887888456) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 13758980293) (lf 136904835670185)) (node (node (lf 14966579355) (lf 3375473) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 761877) (lf 9298240007368015970476)) (node (node (lf 127005338427555) (lf 1105937) (lf 127005338427555) (lf 127005338427555)) (lf 8523341871) (lf 68725987057693) (lf 2089175))))) (node (node (node (node (node (lf 286727) (lf 17249018089) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 12080701492) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 123709890977949)) (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 13060772240729089523746)) (node (node (lf 828750302635262088) (lf 3424567) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 483379) (lf 15436791894) (lf 483379) (lf 483379)) (lf 15906513101) (lf 9150666052579047833768)) (node (node (lf 1318945) (lf 3359091) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 6376054807) (lf 69826572574799))) (node (node (node (lf 172037) (lf 140754468700348) (lf 172037) (lf 172037)) (node (lf 97318121824393) (lf 15704580202) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389105) (lf 69825364451415)) (node (node (lf 3422773267) (lf 3162383) (lf 3422773267) (lf 3422773267)) (node (lf 3154468903) (lf 139649252048936) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 129757943210180)) (node (node (lf 102815008776339) (lf 3227975) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442524820) (lf 128657893703776) (lf 103366442524820) (lf 103366442524820)) (lf 16040730831) (lf 131407546245323)) (node (node (lf 2617548835) (lf 3391869) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 5839069209) (lf 140203773485231))) (node (node (node (lf 79791760533807327459983364) (lf 17114718431) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034107016) (lf 13422960712) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 140202699612375)) (node (node (lf 702645114753925252) (lf 3178785) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040583343) (lf 117660227125306) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 66527500738633)) (node (node (lf 6241624093) (lf 3359067) (lf 6241624093) (lf 6241624093)) (node (lf 8120705081) (lf 131957099724906) (lf 8120705081) (lf 8120705081)) (lf 123709085573325) (lf 68727060930661)) (node (node (lf 55528357437477) (lf 10201636888) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 52232909905947) (lf 132507192107217))) (node (node (node (lf 1679533) (lf 141304224686273) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 16644186232) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681079912863791333380) (lf 123710025113761)) (node (node (lf 963853893275631750) (lf 3244331) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106114751783081) (lf 131954281152576) (lf 106114751783081) (lf 106114751783081)) (lf 1679437) (lf 136904835915945)) (node (node (lf 6375612447) (lf 3211625) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 6107619411) (lf 139104127639725)) (node (node (lf 8412490009117514285188) (lf 1884165) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 1810525) (lf 9445818464107209818288)))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 13422362631) (lf 31339370061863) (lf 31339370061863)) (lf 864796144299262110) (lf 139103322218653)) (node (node (lf 401425) (lf 3449251) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 102265856147496) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 59930162520101)) (node (node (lf 32437673615379) (lf 3522875) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 61030211084363)) (node (node (lf 87046200935750735069642768) (lf 3506547) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 122609976533143) (lf 13503521126143666798638))) (node (node (node (lf 1220741) (lf 69826438225983) (lf 1220741) (lf 1220741)) (node (lf 97318121808009) (lf 16644104312) (lf 97318121808009) (lf 97318121808009)) (lf 106115557171377) (lf 69825364418591)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 117659824472116) (lf 7449468967) (lf 7449468967)) (lf 114912455598217) (lf 129757741613220)) (node (node (lf 837756402579759250) (lf 3293515) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228325399) (lf 139653010145376) (lf 4228325399) (lf 4228325399)) (lf 14966972615) (lf 129758144315562)) (node (node (lf 3422871587) (lf 3539325) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 794649) (lf 9372022478413690945710))) (node (node (node (lf 7379454313395251101828) (lf 1153061708313116862) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831861283) (lf 14630920282) (lf 58827831861283) (lf 58827831861283)) (lf 5570650179) (lf 9371954918371161129118)) (node (node (lf 1677910035) (lf 3195173) (lf 1677910035) (lf 1677910035)) (node (lf 35737416622121) (lf 128655343566906) (lf 35737416622121) (lf 35737416622121)) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 14832345243) (lf 3211615) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542185) (lf 136355548954736) (lf 35737953542185) (lf 35737953542185)) (lf 123709085556937) (lf 68727060930605)) (node (node (lf 88255274378863047984037892) (lf 12483338298) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138589) (lf 12765561280206010400794) (lf 141303419347177))) (node (node (node (lf 647185) (lf 141303956119745) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 141302345375905)) (node (node (lf 2214797335) (lf 3457327) (lf 2214797335) (lf 2214797335)) (node (lf 132503030833321) (lf 117661166649416) (lf 132503030833321) (lf 132503030833321)) (lf 7315497035) (lf 132506789388457)) (node (node (lf 6375596055) (lf 3457387) (lf 6375596055) (lf 6375596055)) (lf 864792845361676440) (lf 6107586579) (lf 139104396091597)) (node (node (lf 1368103) (lf 16107044869) (lf 1368103) (lf 1368103)) (lf 4362592287) (lf 6241869901) (lf 811059)))) (node (node (node (node (lf 1335431) (lf 208915598639164) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 14630469639) (lf 57728185999397) (lf 57728185999397)) (lf 1144019321196232862) (lf 1135028616763637916)) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 119858042454056) (lf 15906218149) (lf 15906218149)) (lf 8486466157489704943750) (lf 13134568226422340206628)) (node (node (lf 10404368998033204142098) (lf 3408193) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 15436824666) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449747535) (lf 61030076801099)) (node (node (lf 123708011454623) (lf 3408249) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026805) (lf 794711) (lf 132507192090799))) (node (node (node (lf 188423) (lf 1720444884026638398) (lf 188423) (lf 188423)) (node (lf 101716705222793) (lf 17046757502) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728433) (lf 140202833862875)) (node (node (lf 3556941843) (lf 3522835) (lf 3556941843) (lf 3556941843)) (node (lf 11879702695) (lf 15436513332) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 1946378261) (lf 3211601) (lf 1946378261) (lf 1946378261)) (node (lf 1396149972701069334) (lf 136354743648356) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 1712209) (lf 68727060930667)) (node (node (lf 11476967587) (lf 3441023) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 8120967241) (lf 62129856946225))) (node (node (node (lf 368669) (lf 141304359002305) (lf 368669) (lf 368669)) (node (lf 129204361732267) (lf 15302008932) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 6510338141)) (node (node (lf 5838659603) (lf 3162407) (lf 5838659603) (lf 5838659603)) (node (lf 62125695672361) (lf 139650460008506) (lf 62125695672361) (lf 62125695672361)) (lf 129207314784459) (lf 132506789404901)) (node (node (lf 12684861589) (lf 3514795) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119913) (lf 139654620758136) (lf 66524279119913) (lf 66524279119913)) (lf 8265082710607389065360) (lf 132507057873125)) (node (node (lf 99517413499043) (lf 14362001413) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 121510733373595) (lf 141303419347121))) (node (node (node (lf 647199) (lf 9482770506747171569856) (lf 647199) (lf 647199)) (node (lf 7315234859) (lf 109961363914776) (lf 7315234859) (lf 7315234859)) (lf 1026932878448541828) (lf 9445746397716005126304)) (node (node (lf 101715631349911) (lf 3326257) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855234388183685070992) (lf 128656283091016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497029) (lf 136905372803273)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 1116998273120665752) (lf 6241804309) (lf 9298240007368016167116)) (node (node (lf 96218610196643) (lf 16912523388) (lf 96218610196643) (lf 96218610196643)) (lf 8523341883) (lf 68725718605853) (lf 2040039)))) (node (node (node (node (lf 1597603) (lf 141304224522429) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 15301927012) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238511067168) (lf 69825498701915)) (node (node (lf 1812111379) (lf 3244301) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 128654135607336) (lf 3288719403) (lf 3288719403)) (lf 5436416069) (lf 130307766132933)) (node (node (lf 120407194837147) (lf 3391811) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 138553095848026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449862223) (lf 13355938164705535475786)) (node (node (lf 123708011454617) (lf 3539321) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504365) (lf 6510272585) (lf 140203907735727))) (node (node (node (lf 1237127) (lf 17249067199) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 12482723857) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 123710025162911)) (node (node (lf 86321931657363) (lf 3162395) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 138550545711156) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 1908841)) (node (node (lf 4093911069) (lf 3424597) (lf 4093911069) (lf 4093911069)) (node (lf 3825639449) (lf 16108011632) (lf 3825639449) (lf 3825639449)) (lf 62128917192781) (lf 59930565189709)) (node (node (lf 29139809902627) (lf 1105925) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 1794139) (lf 13577312605488510795824))) (node (node (node (lf 1286289) (lf 141304224751857) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 15704662122) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 123710025212113)) (node (node (lf 118207768879251) (lf 3424553) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645356941328) (lf 123158187999296) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 129207314768067) (lf 136905372803303)) (node (node (lf 1302559) (lf 3391845) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 712787) (lf 139104127639781)) (node (node (lf 125905692598437) (lf 15033171973) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697948) (lf 122060556427418) (lf 132506789224625))) (node (node (node (lf 1433735) (lf 3195139) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 12027628456416746422278) (lf 6778806339)) (node (node (lf 720660063086346376) (lf 3473717) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 434227) (lf 139651399532616) (lf 434227) (lf 434227)) (lf 14832738507) (lf 9150666052579048063176)) (node (node (lf 12819095703) (lf 3408241) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 565269) (lf 9298226494919463764140)) (node (node (lf 783718705347707014) (lf 1187975) (lf 783718705347707014) (lf 783718705347707014)) (lf 8523341855) (lf 8389369933) (lf 1892567))))) (node (node (node (node (node (lf 286739) (lf 16712016057) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 12483354682) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 139103053766861)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 1876069)) (node (node (lf 1269787) (lf 3359035) (lf 1269787) (lf 1269787)) (node (lf 417827) (lf 128657222615126) (lf 417827) (lf 417827)) (lf 14832738501) (lf 9150666052578913616040)) (node (node (lf 53330676293663) (lf 3391859) (lf 53330676293663) (lf 53330676293663)) (lf 105015911211163) (lf 52232641470487) (lf 69826572574767))) (node (node (node (lf 303109) (lf 139104060407996) (lf 303109) (lf 303109)) (node (lf 128105521160359) (lf 16107044871) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389089) (lf 69825364451407)) (node (node (lf 5570256915) (lf 3211535) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (lf 110514274869385) (lf 129757943210148)) (node (node (lf 120407194820755) (lf 3424585) (lf 120407194820755) (lf 120407194820755)) (node (lf 101167217803412) (lf 131956428636256) (lf 101167217803412) (lf 101167217803412)) (lf 13893198023) (lf 130307900137643)) (node (node (lf 2885984291) (lf 3416479) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 8120885273) (lf 9372026984762366017742))) (node (node (node (lf 110512261243017) (lf 17114718399) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 14362001425) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 122610245099679)) (node (node (lf 810733704834072708) (lf 3211553) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8781505959783715651750) (lf 123157785346106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 66527500738601)) (node (node (lf 10805813403) (lf 3391835) (lf 10805813403) (lf 10805813403)) (node (lf 3825541145) (lf 136355146301546) (lf 3825541145) (lf 3825541145)) (lf 123709085573321) (lf 62129722662989)) (node (node (lf 55528894308389) (lf 11274616837) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 12765570287955625001034) (lf 132507192107185))) (node (node (node (lf 918828892453732484) (lf 141304224555201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 16912449553) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 112713432342723) (lf 141302345490593)) (node (node (lf 963857191877664902) (lf 3260715) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132503030849705) (lf 136352327729216) (lf 132503030849705) (lf 132503030849705)) (lf 5436448843) (lf 128108608430249)) (node (node (lf 2080595991) (lf 3359083) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 5839151171) (lf 139104396091621)) (node (node (lf 8412526037914533249156) (lf 1884293) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592315) (lf 6510321755) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335429) (lf 68726792364093) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 13422878792) (lf 57727649128487) (lf 57727649128487)) (lf 1144019871287689390) (lf 1135030266232520908)) (node (node (lf 663569) (lf 3482023) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 105564391079976) (lf 12685025453) (lf 12685025453)) (lf 7896134315035445444742) (lf 55531981545509)) (node (node (lf 50031738740763) (lf 3277117) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 139652339056726) (lf 29140480991253) (lf 29140480991253)) (lf 1695823) (lf 61030211084331)) (node (node (lf 123705863954589) (lf 3539315) (lf 123705863954589) (lf 123705863954589)) (lf 103366643761306) (lf 14967038103) (lf 132507192090855))) (node (node (node (lf 1351813) (lf 210015244632158) (lf 1351813) (lf 1351813)) (node (lf 128104984289445) (lf 16912449543) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171361) (lf 105784551419033653416149022)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (lf 128106595131529) (lf 16040927463)) (node (node (lf 981871590655615122) (lf 3342667) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1396149973103820838) (lf 15436906596) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 16040714439) (lf 130857655943338)) (node (node (lf 6644097059) (lf 3359103) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 991305) (lf 1974385))) (node (node (node (lf 237585) (lf 141304359002361) (lf 237585) (lf 237585)) (node (lf 10994520702001000833058) (lf 15033171985) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644392003) (lf 9371954918370892693662)) (node (node (lf 5838675991) (lf 3227941) (lf 5838675991) (lf 5838675991)) (node (lf 62125695688745) (lf 131953878499386) (lf 62125695688745) (lf 62125695688745)) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542169) (lf 138554572243056) (lf 35737953542169) (lf 35737953542169)) (lf 132505178579145) (lf 68726792429645)) (node (node (lf 95119098552483) (lf 12885426181) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472885) (lf 12765570287405265141786) (lf 132507057856721))) (node (node (node (lf 253959) (lf 141303419248833) (lf 253959) (lf 253959)) (node (lf 3288703019) (lf 98966247473176) (lf 3288703019) (lf 3288703019)) (lf 918844288368394372) (lf 1153045214564942032)) (node (node (lf 88520954929301) (lf 3178801) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 123158724870216) (lf 132504104607917) (lf 132504104607917)) (lf 6241787981) (lf 136904835899593)) (node (node (lf 6375858207) (lf 3309933) (lf 6375858207) (lf 6375858207)) (lf 1116998273120764072) (lf 680005) (lf 139104396091565)) (node (node (lf 2751782947) (lf 16107217008) (lf 2751782947) (lf 2751782947)) (lf 8523358271) (lf 8389369947) (lf 679987)))) (node (node (node (node (lf 1597575) (lf 1711436585126035516) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 15033171975) (lf 57728186064937) (lf 57728186064937)) (lf 1581121) (lf 1135030266232406172)) (node (node (lf 1712273) (lf 3211529) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 123156577386536) (lf 15906349229) (lf 15906349229)) (lf 1646665) (lf 13134550210374361710628)) (node (node (lf 10404369013426501156891) (lf 3440961) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608782356) (lf 128657491050586) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989323) (lf 61030076801067)) (node (node (lf 106113677893785) (lf 3424633) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 712777) (lf 132507192058063))) (node (node (node (lf 319495) (lf 1720444884026638398) (lf 319495) (lf 319495)) (node (lf 128105521225897) (lf 10201735192) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728417) (lf 123710025195679)) (node (node (lf 3556974613) (lf 3227925) (lf 3556974613) (lf 3556974613)) (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 1044945627757707400) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3342673) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (lf 62127843434569) (lf 62129722712141)) (node (node (lf 11476983971) (lf 3473791) (lf 11476983971) (lf 11476983971)) (lf 95509714816837451367415836) (lf 6510157849) (lf 62129856913457))) (node (node (node (lf 630813) (lf 141304358904033) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 1884177) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 6510338081)) (node (node (lf 5838725143) (lf 3211559) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446957) (lf 109964048269376) (lf 62126769446957) (lf 62126769446957)) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 14832345237) (lf 3309923) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023593) (lf 139654889193596) (lf 66524816023593) (lf 66524816023593)) (lf 8855378520966094717072) (lf 139104396091627)) (node (node (lf 125905692565667) (lf 14362386518) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 122610245001371) (lf 132507057660081))) (node (node (node (lf 647215) (lf 9482770504547611443392) (lf 647215) (lf 647215)) (node (lf 3288703013) (lf 117657945423896) (lf 3288703013) (lf 3288703013)) (lf 1026932878649892996) (lf 1153045214564843680)) (node (node (lf 101715631349909) (lf 3375413) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 131954818023496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315628109) (lf 136905372803241)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 5570600981) (lf 9298240007368016167084)) (node (node (lf 127004935774371) (lf 17046683653) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705583) (lf 6510321741) (lf 2040023)))) (node (node (node (node (lf 873787397950718084) (lf 139104127525053) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824421) (lf 1884167) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421881) (lf 69825498701911)) (node (node (lf 3422724115) (lf 3260685) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 131952670539816) (lf 3288719399) (lf 3288719399)) (lf 7047094345) (lf 130307766132901)) (node (node (lf 102814874558611) (lf 3195205) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447589) (lf 139652607492186) (lf 103916265447589) (lf 103916265447589)) (lf 100949364644900102929465414) (lf 13355938164705535475754)) (node (node (lf 7084274890716363292816) (lf 3187075) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504349) (lf 8120967255) (lf 131407411994831))) (node (node (node (lf 1368199) (lf 141304358887647) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 12483436602) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 140202833862863)) (node (node (lf 99516071190675) (lf 3195163) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 139650057355316) (lf 16040452267) (lf 16040452267)) (lf 58829174317131) (lf 66528037642341)) (node (node (lf 6241394717) (lf 3490133) (lf 6241394717) (lf 6241394717)) (node (lf 8120639541) (lf 16644882552) (lf 8120639541) (lf 8120639541)) (lf 62128917192777) (lf 59930565189677)) (node (node (lf 55528088969251) (lf 1089543) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 52233044189259) (lf 13577312605488242360368))) (node (node (node (lf 1679505) (lf 141304224751841) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 16107044881) (lf 129204361715875) (lf 129204361715875)) (lf 6778560579) (lf 141302345490653)) (node (node (lf 118208171548823) (lf 3457321) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 125357211287616) (lf 97318524526761) (lf 97318524526761)) (lf 981897982156300482) (lf 132506789404873)) (node (node (lf 2214846491) (lf 3424613) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 745555) (lf 130307900350669)) (node (node (lf 125906229469349) (lf 15033475168) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401632412) (lf 999920078253801626) (lf 9445818464107210014928))) (node (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 15436283928) (lf 7315234853) (lf 7315234853)) (lf 12027664488512367419398) (lf 6778806307)) (node (node (lf 828750302635278484) (lf 3522869) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959857203) (lf 119861129461846) (lf 3959857203) (lf 3959857203)) (lf 15906480331) (lf 9150666052579048063144)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 6241689621) (lf 9298240007367613317292)) (node (node (lf 1035920284480454790) (lf 10201653272) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691405487) (lf 8389369885) (lf 139654621610198))))) (node (node (node (node (node (lf 548883) (lf 141303956185273) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 12885426183) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866543) (lf 139103053766813)) (node (node (lf 139273) (lf 3350935) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 59930430972003)) (node (node (lf 32437539397651) (lf 3391803) (lf 32437539397651) (lf 32437539397651)) (node (lf 417811) (lf 131955757547606) (lf 417811) (lf 417811)) (lf 15906480325) (lf 1925227)) (node (node (lf 53330676293657) (lf 3424627) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637226) (lf 12617996332616565440534) (lf 69826438324303))) (node (node (node (lf 565253) (lf 1153060608667254972) (lf 565253) (lf 565253)) (node (lf 128104447402121) (lf 16107233392) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744825) (lf 69825364451359)) (node (node (lf 82814444134824463330082835) (lf 3244303) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468971) (lf 105565196386356) (lf 7449468971) (lf 7449468971)) (lf 128107132035271) (lf 1062977070777794724)) (node (node (lf 120409073901723) (lf 3162443) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366241058964) (lf 136354475212896) (lf 103366241058964) (lf 103366241058964)) (lf 14966972619) (lf 130857723322570)) (node (node (lf 6644080675) (lf 3441021) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 794697) (lf 9372026984762366017710))) (node (node (node (lf 6198790635083801870468) (lf 17114587327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831877675) (lf 14362484822) (lf 58827831877675) (lf 58827831877675)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 810733705035423876) (lf 3277089) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 57731139051561)) (node (node (lf 10537361557) (lf 3440987) (lf 10537361557) (lf 10537361557)) (node (lf 8120639529) (lf 138554169589866) (lf 8120639529) (lf 8120639529)) (lf 132505178595529) (lf 62129722662957)) (node (node (lf 55528894341157) (lf 11275378728) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 12765570287955625000986) (lf 141303419363561))) (node (node (node (lf 253969) (lf 141303956250849) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 17046683665) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907571876035) (lf 141302345474257)) (node (node (lf 963857191810515078) (lf 3309867) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607919) (lf 138551351017536) (lf 132504104607919) (lf 132504104607919)) (lf 5167996997) (lf 136905372803301)) (node (node (lf 4228112411) (lf 3391851) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 5839151123) (lf 132507057823949)) (node (node (lf 8412526040113556504708) (lf 15704342533) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956091) (lf 68725987057755) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597573) (lf 208915598770268) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 14362001415) (lf 31339370061861) (lf 31339370061861)) (lf 1144019871287689374) (lf 1008927827197264028)) (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 109962437656616) (lf 15906250925) (lf 15906250925)) (lf 8486430125394151096454) (lf 59930430971941)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286629) (lf 123159932829786) (lf 33538930286629) (lf 33538930286629)) (lf 5436465227) (lf 59930565173323)) (node (node (lf 106113677910169) (lf 3252619) (lf 106113677910169) (lf 106113677910169)) (lf 104466155389082) (lf 14430036119) (lf 140203907735787))) (node (node (node (lf 1613957) (lf 210015244632126) (lf 1613957) (lf 1613957)) (node (lf 128105521160357) (lf 16912539772) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728441) (lf 123710025195735)) (node (node (lf 84672462880915) (lf 3358995) (lf 84672462880915) (lf 84672462880915)) (node (lf 91277957943850287122169894) (lf 123157382692916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1044949476249747652) (lf 131407277777063)) (node (node (lf 1286173) (lf 3457359) (lf 1286173) (lf 1286173)) (node (lf 1396149973103820822) (lf 128658162139236) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 16040845519) (lf 1941613)) (node (node (lf 6644129827) (lf 3383707) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 598041) (lf 62129856946281))) (node (node (node (lf 368657) (lf 141304359002353) (lf 368657) (lf 368657)) (node (lf 10994736874783114616866) (lf 15033573472) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97322144410151951708749891) (lf 9371950412022486253726)) (node (node (lf 2080563219) (lf 3309861) (lf 2080563219) (lf 2080563219)) (node (lf 62126769446959) (lf 136351925076026) (lf 62126769446959) (lf 62126769446959)) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 12684894365) (lf 3342687) (lf 12684894365) (lf 12684894365)) (node (lf 66524816023605) (lf 139654083887216) (lf 66524816023605) (lf 66524816023605)) (lf 132506252353741) (lf 68726792429613)) (node (node (lf 99517145063587) (lf 12885991488) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472877) (lf 122610379350219) (lf 132507057856689))) (node (node (node (lf 647175) (lf 9482770506747171700960) (lf 647175) (lf 647175)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 8412634141899923931268) (lf 1013431976714698912)) (node (node (lf 84122774184073) (lf 3211569) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607913) (lf 125357748158536) (lf 132504104607913) (lf 132504104607913)) (lf 7315529805) (lf 136904835899561)) (node (node (lf 10805829787) (lf 3342701) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764056) (lf 679957) (lf 139104127590605)) (node (node (lf 3154452519) (lf 16643981317) (lf 3154452519) (lf 3154452519)) (lf 69823350956079) (lf 6241869853) (lf 203416228479026)))) (node (node (node (node (lf 1335443) (lf 141304224653533) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 15033491552) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238779568176) (lf 1826911)) (node (node (lf 1204243) (lf 3178765) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 125355600674856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 4899528773) (lf 13134568224772871192612)) (node (node (lf 87421711769747) (lf 3522881) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 131956025983066) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731147) (lf 61030076604459)) (node (node (lf 123705863938201) (lf 3449251) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026781) (lf 991319) (lf 132507192058031))) (node (node (node (lf 581639) (lf 17249067247) (lf 581639) (lf 581639)) (node (lf 128104984289417) (lf 11274616849) (lf 128104984289417) (lf 128104984289417)) (lf 141300197630113) (lf 123710025162959)) (node (node (lf 3557007381) (lf 3211543) (lf 3557007381) (lf 3557007381)) (node (lf 16040468655) (lf 131953475846196) (lf 16040468655) (lf 16040468655)) (lf 1044949476249747592) (lf 15503777959)) (node (node (lf 6241361947) (lf 3375445) (lf 6241361947) (lf 6241361947)) (node (lf 4362543157) (lf 139653278580836) (lf 4362543157) (lf 4362543157)) (lf 62128917192783) (lf 62129722712109)) (node (node (lf 93469629776035) (lf 3506559) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187765) (lf 8120967193) (lf 13577312605488510992464))) (node (node (node (lf 630829) (lf 141304358904001) (lf 630829) (lf 630829)) (node (lf 129204227498147) (lf 1884305) (lf 129204227498147) (lf 129204227498147)) (lf 111063963566275) (lf 6510321697)) (node (node (lf 84023517438318590189256710) (lf 3227943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446953) (lf 117660629778496) (lf 62126769446953) (lf 62126769446953)) (lf 129206509461699) (lf 128108608659657)) (node (node (lf 14832607389) (lf 3342691) (lf 14832607389) (lf 14832607389)) (lf 106115288703145) (lf 8855446076609906966672) (lf 132507057873101)) (node (node (lf 125906229436579) (lf 14630469637) (lf 125906229436579) (lf 125906229436579)) (lf 7084401006900703232156) (lf 122060556427466) (lf 141303419314385))) (node (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 1153045214430625952)) (node (node (lf 101715631349897) (lf 3391797) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497287824) (lf 136352864600136) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027432139) (lf 132506789159081)) (node (node (lf 12819095707) (lf 3342703) (lf 12819095707) (lf 12819095707)) (lf 33539064487979) (lf 761925) (lf 8855504637150434525356)) (node (node (lf 127005338443943) (lf 17046741118) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705567) (lf 8389402717) (lf 2089191)))) (node (node (node (node (lf 1089541) (lf 140754468831452) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 1884295) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421857) (lf 69825498701903)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 136350717116456) (lf 4228259887) (lf 4228259887)) (lf 99135754491495030974873608) (lf 128108474179749)) (node (node (lf 120407060603027) (lf 3227973) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 125359358771296) (lf 103915996881045) (lf 103915996881045)) (lf 14027448523) (lf 13355938164705535279146)) (node (node (lf 8264866511433774596240) (lf 3219847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860085) (lf 6510272537) (lf 131407411994799))) (node (node (node (lf 1630343) (lf 141304358887615) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 12885426193) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 140202833862815)) (node (node (lf 99516339626131) (lf 3244315) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 105565599039546) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 62129454227529)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 4362543145) (lf 16913318012) (lf 4362543145) (lf 4362543145)) (lf 101553310987325458780586000) (lf 68726792478797)) (node (node (lf 55528894275619) (lf 1089553) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 52233044189211) (lf 13577312604388730732592))) (node (node (node (lf 1417373) (lf 141304224751809) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 16107315312) (lf 129205167055019) (lf 129205167055019)) (lf 6778593349) (lf 123710025212065)) (node (node (lf 711652314142883974) (lf 3162411) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783085) (lf 15436611648) (lf 106114751783085) (lf 106114751783085)) (lf 1053955576194228418) (lf 132506789404841)) (node (node (lf 2214846487) (lf 3457381) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 680003) (lf 130307900350637)) (node (node (lf 125906229502117) (lf 15301640197) (lf 125906229502117) (lf 125906229502117)) (lf 9298010295745849426076) (lf 120960977551514) (lf 9445818464107210014896))) (node (node (node (lf 1433759) (lf 3227907) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 128653061865496) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 7181459523)) (node (node (lf 828746454143238280) (lf 3359031) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3557187619) (lf 123159664394326) (lf 3557187619) (lf 3557187619)) (lf 14027432133) (lf 8855486620552901755048)) (node (node (lf 14966841503) (lf 3457393) (lf 14966841503) (lf 14966841503)) (lf 11584834533905444192282) (lf 1531274456344330260) (lf 1957999)) (node (node (lf 1035923583082487942) (lf 11274616839) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691405471) (lf 123709890977997) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2474032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a2663c72f0d4933161c8881299870e7c4094cc196ce1d0c6414cbf8f6e26b64d689af12f132f63d487269973311c4094cb7901e18e6623882c8b17320c400405d85f60c4a02dc05d00b632dc2c586390c86183a521c0950126216c36d87e48b17162c65b8a4f0b52290a5e8c6d50f5129a63fd8a56949702d418b458b996e162c521c7f514c528f61f68c43126f0cb4481c9b31127265c481458b94d224dc51c8a3d14820cf417d8a431322224c4d68cb70c5e292c32e8cb90c2e178c04980910b16207421f83e31061290e65b893714720cf42d68a4317a2200265dc7ef1306224c47a8959062e15ec34a4bd1812a023c35d84b70912295a2c5c55d0c2e2f444d7858a97a3250c4c189ad0b8a1fbc41684bb0e261dfc5e84a3d996e18bc525855d0cba32e430b85e3012a024c1a7858b1126250c4d685c70b8a20b4418810509761dfc1f183e7147a0e2440e87e314be1e045e8c72714b524de65b862f1496197465c85e314d2157449b8617012602442c58893135a310c4188a4107c60f3421f458b8b1632ea49bc09301220cd41a18bd11481162e4c88937012a024404788010d7616b452184b70972162c22c80fb016215fa65dc5b1146932e665b805d00b618543178612996f291c649859714c532d616b87b899671dfc3f04cb18f0220b2657cc290d2532b65d68692995718044114ca989be17825fac3e717e9329e4278820922f1fd452348919122245a652c303065d2dae5b5895c994714f43db4ca18aca21da64fc6170bad32760668c9b87ca0cba64cc861104d325e39c8810992b19e439d84610d21324e3f98a56992320441c88320991f19e439886bd0d21323600488d510f7267c43d4b8f971e01da645c2fb065d32261c98418990f0d3c17e83930625321630b85da912f225c02c4c8396da2652640c45f0d2121e61f1838690ef21e443b4c7f8752204a63ec0b5062925d603b878b115625344ba4c7b848e092c2e385c50212043c26184bf17112e0e5c184c4924f267449343db88a613e423943d987b6017c1ec4c799026268444989ad16f1308e2a78c22927b0f4449e4c778a0613fc3514c7198e231d6304876f103d31c65ff8c7098e70664305867098e3207c410860b127931be28480650c161dea636c50508d931ae282847298bb31746358a8f0d822bba635c6cd0d7e2a5a62ecc5d1661318e62f876f0ee2318a634c6bb005a00bc4e886c718cf1aa44f04c6598be1db43b58c6397320194630c3d11045317e40f8821079e2e6262ecaf50d8e2a7262dc61b16312e663038b9898b30d8c0cd810098af0f341914c1582a2142460a4c558fce0adc3ee4c5383e608fa628c3f31839313e1488064989b0fb44174c4b8bee20c4624c80f188f2f944d04c45988227ba621c3ed106125064cb8940927f26bc49f4c418fe6278a61fc76d187b0f4c4104c3b83ba1bac61cc7530d49305e2888c16986f0d5c5f84c35876e0c82456c94f110f01dc44388ac98670e7c1bd4c3187862092617c129071d30b61de882298571d9c03248db932e236a614cbe512b1309e60f8812984b0f341904c238ece1f9a610c76b1829307e5b588f8983b18744184c1b857e021260cc8f71225305e289882c91ef269447b495b934a256a60ac76d00c9222e44589949177267445d4c13932a265c48a4c1182fe1042607c8310a3620ba452c0770226229445ec99f117930365f3883098170f344114c098f0620b2603c893135a20c2602c2ef0881300e1e1838891bb0e64409488d911a2372600c64109b217825ffc77100c92ff64098bfb93262fe64d289a297ef2f9447a4bf58c3620c25f9c5510ce92fc6177844297df0f341ab832097db0e4c1bc4beb89b6178247ec89111f924f61e78064911f223c49e4939934a24e25f4c82f17cf26445f2c9af13592f8e3a189de97c326544cb897c97bf179c40948d7931e235a5eec379120b224c4824bdb90a6207a5ecc75b10412f5e3b2881e9247263c4914bd590c2207a5e9c8590c7219d25d5cbab11ed2f461e68442979f214c1e68820979b2304472c97311c92f2e17e839f06252f262828064978f117c34a4bc58aba1fba5d8c4fb17612f0e14d824c97831aa435285070ed201925dfc6a90d4a141c2364bbd84c21cb25ddc6790e621c725dcc6790e721c6a4b2c9af12c92ede27e828900c92ed627e85de9767175c5d8c4fd103d2ebe128838a975b256c5d5c9a513252dc65b88008975304641c44ba782ae0e225d2c17f0bb52e8e09485da92bf22344af4ba1819a0cba5cfc5090e4d20de41b8820973b1fc45cdc7f916ad222644488f706292e1e00481c7170d2e663028064972f0f1c5bf4b958e521cb414a84fd00c92e4e15f81b6972306e40db4b8f914a226602c887d90fa22625c6c879016621de43b80089717136c3954b8980122e1e02c8877133a225a47fc9af11fd2e1635e86929707249c4ce893097030a241c34b7f8ec61d840324b7d8c8e175a5bdc3b707112de61f9882e96ef1d0c5bac3a910212dce23f84d508ad2dc603b887b133e22925b7c8a500ed2db64078b6b9116269a5b4c4530e4d2d9e35e880096cb073c1924b6396ba2d7c1a3834303ba2a325b0cb6115fe16cc5754b618b3a16845764b5f866a0c845aec33d06862a9a5adcb3d165a1af459d4b5796ae2d662d4859715fd2d5e5848593164d) (ReplayFast.packedGroup 6 0x250e4df8942807300a401c490f803e243a049c02d1aa502161588092809700a402540478052011a024c0290091008604380208083021c020402180620082020c0310081005600a80848027004c04240118022021200eca270039263e508801c931b282400e498b945e00724c4ca170039261e515801c930b28cc00e4983944600724c0ca0d003925ce501801c92af27f400e4955943e00724a9ca1b00392536500801c9293281400e494593f600724a1c9f9003901ee03d801c80f301e400e403f807e007201ec03d003900e601c801c921f26ec00e407d80fa007201dc03b0039016648780588013243c00448f3921e23ca468c90f11a101de4a6807691072534441492b929a24aa44ec973113922164b98884910325cc440487f931e21fa466c98f119922e64c788b8916b263c45a4929933e24a2470c99f11c1232e4cf88ca91bf267446f48d3933a234a459c997116524be4d28984889f269422740a7934a029a48dc9a51289241e4d28906916326bc45848a1935e228248cc9af12850a0648c828091532464454490b9232242a475c953129114764c0851c855f260415747ef931a1fba474c98b0fdd22ce4c387ee9163260c3f748af93121fba341c9570d0522ae4aa86828a3b24bc28e444f9236113a157c8eb055d0a064748280814f22c405348a99166029a450c8af014d01de4558076913b22a403b40599142016244dc89b00b1221644e805880132214004488391060022440c881001121fe43f80089b6b14240324db38cf22f1260ac091182931964318c649b5f0da46ab4c7386d2352229fc86518e5035e01980d685b7022c16d4189811206220c5c08903150b6604582d8839300940e441cb804a072a0f8c03503e111f601b847c88f700dc23d4463804e118a021c08d0a7d008601080428083008402040b9804602e26a9c2851aa5356642f8d589a630d6c61a4093812636ba636c3571a6131ae0178c6c8ab300bc6354493807e124a246c03f0919124601f8490891f00fc2474471805e11c2025c0390095155e04a85588aa702542a94555812a155a061c0950aa900ae01580c2818b00ac06242f381260bca178c09305e10bde04982f685f3024c17c419d81220672023c039008d012601c8048978709b45e140df8076037a070c03b01c1039601d80e481c700ec07141ff807a07fa0fdc03d03f5039e01d80e688db00bc23640c78056031a17ac09305e907a601681e8834302440d041fd807a07f2100c03d040111ce017847288df00bc2374475805e11d20f3c02d03cd078e01681e283cb00b40f241e1805a07820cfc091033d35560158d549a1313e468443db805e0f6a6d8c7eb060a07243494daf85060bd20c3c187069a10626d6c1570c2a018c1f04dab89b2175a6d4c4d90e55369e2a084b09b4b19042eb4da390d21bd44044da1833619da6cfc9ad105d36763aa88209b3706542214d998a5e14843f24d978fbe148c3f34d9589b21e743934d9389b214c26c8c33b174125ae4c0896a9b1f1fcc6c34d8d8c2e19ba6c5c1210bb5362602281029b0f1fec5ab4d858e4a177a6c1c31311f3265c47c4d8183b61a924b3c9a512cd35fe0a2843c9afb09441624d7b8eba1c9c27c86a29347268c4c94d7982960e226bbc179071135d62a78672982b208460a88229ae71d5c3ac80649ae32dfc4104d6f84b20e1a451c8a300ed35b614482649ad70ec44094d69855a0aac1964d6787f618844184d6582820c5244fc059129a227a6b1c1550cdd358639786aa9abf1ccc4084d5d8fbe140c3f24d2d9a5a1eda477ccb1188e332a43dc87b001121f616c805910fa23ba48fc98f123d356e14f829d065924764cf891c9ab30ef44104d578df220226aac0ab028e03126a9c1b303cd354602280f89a9f06d41c34d4d84ca0e1a6a5c9ad0f71352602281009a8f311c4084d458722268e4d289a31021350e14283869a8309841c34d3f8c2e20b269ec4670d4534ee1c8843a833f05bc0a2819e9a73011462c4d37828a0e2269ac86d0aa21f92699c7570e4d34c60ee8c349a5f1ee4696c8111a572fe44bd4d2988d61a8a615c38f070e05245ca47758ed230aa3b9c77300c61dd2693c6c11969349618183f306f5348e030805f0eed103e2ed85d7052a05245d88064881b103c03f840c9a430fec68fc62b1061347665f8b789a372a545928b2b158a0b5c1f384169a332eac1894d178c12182c0324d1580c2018c1eb4d13864a0c840a980c29a232b2c1cc8ae0977f2efc687c02f0d5126164c287ee9a1b07443524c1b807a306a5e2c45f178a1a444af89889a1719e459c48a3933a228a684c45309bd341e3008b569a0b0cd41924d0385fa0c4a680c739101d33fe16b87be96db1a444aecb6d12b924ee4cb893a99fb265c4ae4cfb87da33da67cc2d7083533de17d8c7f066e33da492c997124933de4d38cf591260cba679c1dd0d5533c63bf872899df0d8c21c4ced87c6106a534ca630b2e291e5348a4699d720bc674c9b3132b265c4ca8ce786862002672cbe71059295e66e883094871dfc5218a5699c72374670cbfb1001337e3bf882e99bb2f9c400497f930225fa66dc8031041336626e872a99af218433a4cd587ce20ba668c73119a1334e37487e699a319e43494ccf8db21a8a453c8a700ed333636986a292a3254c4a84ccb8e66203a664c0190252)) (q (ReplayFast.packedGroup 6 0x103a45cc9b911220e4c20c841701120b5c6e78a190eca289229bc9b311f239744d8890711260bf42dd882107220c541bd80b3016a044c45f88b901ae0cba014cdd905fa20b44d989b919fa23e44488e170a6e0fdc0c280291a060c5c1c888231042324c3978e690a76164c4eac5f518c619663fa89d48beb1fd4580453b9cf239ca014c3f7105a14ec2fa81c5105a26cc4da897f1126324c737872f1bf2318c3b28029005e39aa2fac3f718cd14ee0dd81c5137222440c2806d00ce26cc47c8e171cba0bf470989b712a226c44838cfd14822b746338e690eb61d944118ae115c60e44731831506f602cc0ae887f113617d429d865898cf26c448389b311260bf4410839106f60594197453787e6376441689b31372224473388f905fa319c1c88d03062a02d473e83cf07a2324c0e289b311f2397417e8e13136a25fc7388e7b0a6d39c60e281b9005e278473886aa8a6f14dc5cc881e9cfb164c736c7f515ad319e6ec882d136626e44488e6711f2397417e8e1319fa208c4108c930c0e39a47388317016a39b435d8e791cf600b40178c669cf71aec6318e0114f539e63608e7518ca39de3f989e49ceb1fcc59d4e6d8e5e26cc67e8e6d1ce715ec34c4e71936623e472e82fd1c26224c0e28e6d1cdf08246e34e6d8e5e26d44bf8537005200bc4f087651cd727b42d387b713a214cc37684b88a6f1cbc6108c631432294459887b90f6e0b3429b4e698e5e181c4e78b9916fe30843b88ae115c62b7433c81c50d821a4a733c8f911260f9c1c98e65882e340c1028dc69cc7157c33f88b29cc31fd45484e5f84ae1ca20c2c393030a106272ec2fd073a396e05b83149b9f26e444889b1120e26cc47c82fd07ce0e4c1bd8379062a105c04d81130536373a72cc173087d395e00a80110079395645e88e1049e0df4729c09b022539464708b6e9c9f1d4c7254e4d8ebe1aaa725c6d30d4939263fd8b0a9c8f1fec59f4e4592b6390e0e28698914b0a9c452440f9046103c40f4de99bba18143038de89c83149c6844e3d9c7a0dea164cde505922abc3fa85a915710b266f282c91c4538fe3c08b789c7b242c4dc4e3b8daa2c82164cde505921fd4719c5a916a538ae16387bc8593379471985a9059138a61a98e1785fa385a706c3170c1f1fa42ba869489cb2f9450b42c99c560b2471484e48893112423144e586ea1fd46dc42c9936e25444d8891b13660bf41ba87f513de28a45308b190aba179430d88b30b56171c2e28109021e043425d8009166606245a28e0d0eb6208440f872b02ae0a1c15e860f04c614140d986aa831311344d8891b137231ec34084bf09821c3c43d8877112e2dbc1cd81c105920a02004c44d17ee19e433e887b0012231449681890cb2139428784c69c73157c2b088769c6f1b1c5e34e3595ba1b5456f4e338fea38c62d48a9e8ad715ac43f4a5787ce0d5452b4e2f8ff62a62716cbe7142d38ae3fa8b509c53186c3fa8b189c4f295450e8b8e9c4b1a9470f8ada9c471fec5904e218cfe15a44974e1f8372321a672cce51001387635486a30526078270dca9f1c0a2d2a70cc2d7082d385e1cd81c1062538563fa8de49c27008c01283169c1b1d6c393881f10422ec47064e119656164c5864e0f9212251c63d83789c1b055c3074e0b8b2616545764e09912226e2703c7f31565381616b834b082d380e36a86ed15e138061b38808916b22d445f4dff87e60cba6fec9b1105937ee37386a49bf31fcc5964df787ee0fd45c74df58606374a6f9c7f3168137c63f98ade9bdf043c5c44ded8fe62cfa6f5c3e515d137a65bf893d1041379e17e892e9bcb37445ab4de3958a37862c98ac29bbf164c5554ddd903e208c1e88b7e9bb722e44534dd98fe62a626e8cdd10b26375e3f98b209bab285c6e9c92f136137463f98b0297ef0f9c4e08bf71061373e45e8b6e9b9b37341aa834f151137365468353154d372e1a3833d151127061c989c08c3318646e48b0f0c462bfa6e4c61b0c3a2bf230ccb2b161a186458e4dc786060cb26e2c5210a5612da6e1c3e50732105a6e0c261185514de29d8537171d36fe1a4834714d536f659b86c5154536ee15e82c1036d36e65678db7942e2d4a6d8cd730e4d354e04185270e5a26941314d0f8a56124a511ca17144528be5178c7196921ce459b4a3382f204aa517cb49143e2cda515cd0b144f1ce43484a2398862afa50fc6790d2128065008b430e722cc250dc02d1a1d285e1f9883094232b2418183f306f1283629787a9141301fc32645b58f8e1f2c393459f8b3e16d42d985b914f116d657685b714e5167e5938a830b6a2bda2cec59d0b3d28160be80e6811f1b043658b328097023c0254a03867e0d045354a018e661d0c597459d8b3a2bfc2d28a7893fb0bcc14789fb85061ca22cec59d0b6e29d22cfcb271612167c54149f980c204aa4fbc727134a1df24f9c72913bb1aac4cfc1b3133d272e3658800939307145e549c7864a0c8c14881e293830bf41a581c5062526ee1f2833f082d26be26d8456934b1c9c144872c933f0a140f0499d85f636c24cbc86518e100764f6801c931f27544c7498d939e26324c5c9f3131526264ee8988930f27c44c3498593ee26124c1c9e9130526064e8898092e727244b949579386255a4aac9e512a9254e4f08952929b271c4a64949939625224a2c9c11289) (q (ReplayFast.packedGroup 6 0x38125facb1717ea2b8a742c3e7106138c629284de9c4b3b442eb4c5b9c4a39c4593839f05fa0fcc62d85f7198626844828be506f60de44178e31106139c62d48e849c630a9c7184e2580523afc4d988f9111639c45948a95164e0d4c40086bb0d8a1b2c58f8b250eca218c7124ee1933e1a9276fc8df049d3b5636987650d4917a62f48ed49dbb2d1433c8b32830f0e4c0c34edb8ff62c2276cc3f317413b5e29c87350f6d3b5608485c69da7171c27485cc9da305e42ef4ecf913a231a766c90712253b2617e8ec89d7f3afc74248a585fa0c541bd8379016605a44524ecb8eb62092764c39d1ac93b1e27a88989d8b23841274ebf9d7e285a761c24f06fd3afe30e85a91b9f373c5844e9986fa39f612287289bff0e84408827306f1377e1818dfe805300a46ef4a399472004400a801312e500a673e8e9900523b0c19c8e9900523afc761ca9515260fcc75e4ebf9d3200a475f83f31d0a2c3c2f68cc313422f944188ec18fea186275fce9900520bf41cf83f31d7a275c5098a490bee330c4d0890517ca0de44178831181e0a9c3108e9a9d7b179c30d8cc31d77311c4184c5b8bee330c4d08be50b52316c4184eb982ca027c0894eb782ce3a7275ac01312993ace00989869d631fd45224bdd85fa2f72757cb6b10213ab617687e69d571c441274ea78ff62872752cd031c2e06ec5c44e9d85fa385c18a8885013623040894e999d3239f673e8b2a9d330bf4014839f07e63a644ed8a4d1d0a3a7403887f515fe156c3158ea710613a767428a950b763a9419c8a4d13b60bf41cf8ea91d3a20ba754c2fd073e1e141538b2516420de436d8909121623e44d58d03139220440dc8cc7163d3a9654a85bb1d493a9e4d989b111662fe44838cc310220de42fd85fd0e2206bc139889f11ce093a752ca1513b6293419c8e9e9d470bf44d389a111f222cc482837b06f206bc38a824f00a60704750c11301660c6274fc2fd073e3a6c6078e9d936626c447c8bf9120e397470b8cc306f617ec74988bb112d3a6e17e839f113a228c4608e9b198620442fd85fd112e2f7670b827317ba23d274dc2fd134e268447c89051d260dea74cc2fd073e17dc66189a1120a2f941bd8379105e20c460e82a70c4238c473089a70b760e7c19c82a711f20bf46818e17062a3a4c0dd856f118222cc4728e978e2a093a74ac0b7063138c630f86211c6217dc66189a711f216ec1cf85a9145229845b788bd06723a4e17e8e5d062a02cc0894e91849e0df2014c0291bbf2abc7458ddf15713a3e55a8781156d377e3fa8dde9d1b208c410877117313a2e2d48aae9d1324a45b74dd78cfa19ec43d40298052375c7424e8786960e4c1f382fd11ea23dc4828be512260dec1bc882f106210640b482a70a3604c445188871186253c0c585990c593a167118b569d07273c0b5832e9cff2c943c08b22805300a473f455f8abe158443d4e81836a098a73fc5a9059337b45a84029859200a473ec5a91cf22d4a73dc55b161939e62c987f5161939ce45889590d2500a60148e718b52376a043c0870116086a6edcb571b9f1fec59e4a5f93e2298c6318b32948704141bd4a419116242232ac6550831273e1978d691bb6035a48bc4590d5514ee45f88c110fe239429bce63049d00a66ec83391bb200a429b89cf0a76187452089170cb2373c6328b7f1cce1e044f6c7f5160914ee4f68a43192637644f68a170e5e0bf44d98cfd11f214ea4f6c8210722340c272c4e511e9273e6ec80290a6e0bf464989ed0c2e18744158e7114be242448a89cf10460e441bd81050bb5273e30389cf072639cc73b8c209ce30dd43bf82fd1042207c1c88d150c0e340c1eb88f511ee0a34143890512260dec0828e710efe39cc57187810e522b82739c41705ae399a738c7df0fc61bcc2a9851f0bc127b66498dd90a6e27b46ec8a5f1366296a734c45f0d31273e4e78c2116fe39aa52fccfd11f2340c1c883931cd2208a4f6c37510420e4468188f513ab2f9451145378372071429b8a431042207c1e78c93173200bc4f086a70daa279229bc9d5038a296c30b8c930c4214dc4f68a5f0ee22e642074a5f93da103c3038c211ce114de0e281b906ea208440f860707ae297c29b8adc94bf20841468391105618740e2877f1ce623dc48984170bea0b5c52f8e669ce720841468391038206ec0e2877f05fa16ec72e8315016617d452f8e6705ae1e043c284171226241c1bd8379179b044c5e6824e9ccf1fd45834a5f8dce1f7a52dc375144527560e289d51cce290e4f68e7314a6290c3ad8a5f0f02296a4f6c9e10eb61d944f4878113d939ce6e78c6318ca39c65bf8e6f96621e045974e678b2629024eac9b9112226cc0e28e6715ba27543ad87651cd72b843c08ae293ab071456e81b90a6f38d435240299bb200a430e853713aa2de2633c679160927564d98cfd11f2340c1c88393104620846498e6913aa26cc47c8d030722208439783931046324c67e8e6905fa14ee29d83168a6f2de46ec81c50052187430f86210c2e14dc32c8c9318cd373e3038c6098cf318c2fa4a419042207c1e78c930cb22e6229bc9b311f239744d8890719fa07040dd802505fa16ec29b83f507ce273c5208a3f140e229c5b7840f1cd220841c883150166395445cce6310fd14de4d988f91cba33f40e285bb0a6e22e44e78a411cd2) (ReplayFast.packedGroup 6 0x7142248b190aba24845a286790e6239ca499c53f14c627c44cb42159c920d4c4e5899311ee38a417e8e13133222344ad86cb092a2d0c72e8215126607147718087062e226405a860f112a24bc010867b0cfa085c01a8ee892670d4c4e5899117ca185c4f08a530a7e248471f8b2e924337746b883cf1a2d1126300840e842b2d0c30b82af042a286c36b89e4842b2d0c30b8214855f024404a8674842b14fc4cb40d185563afc75b83751c5a36e44d880d11b9d084e300862f0ce103465a18e2d05fa156c5308a2914c627c44f784950ca2256c47b891b125e36dc4d989b5137225044bf89210d0a3b0c52f8b4516321e04731868105020b4c38784bf09821c6410987b90f6e0b3402180d1126602dc2f78448842725fc157821504261eec23d8e958086016449a42af8ab639747748df701a2084410482ae85a717342e2810f021217ac5c442818736070416982470e6e0a02490ca61145227bc599808f038a19ec33e8ee306723ba223dc2fd073a3a52068c899112e24845b7887708f603442c34ee985fa385c72e8317171b2e3444b4ee388c21d147214e2d86a638b44e54ec397b20f444cb4e1b8e621a42155c2fd1686386c1558ec513ab27547618ee91452298457283e71dc53ba64e5899b11220fcc7678ec195aa2b7c2d08ec09d873b1417e8b4b144a27ac52e8ae315ea0f9c1c986cf1002264c4c888f7120e2f9470b8c87062a0dec1bc8c0f105e06ec0b4809b02660a9c03b889d16de21ec47388c1049e388408949d59d8a0dd47618ee715ca272c4ea89909dcf0f9c7678e0910613b0e5a58ae315ea1b3c52b42ab85fa21945168a6516a22d347548af906a6264c4c888f7120e23fc5f28e171d6e16e477283f3065e371c5bc81ed181e05ac155878100ee273c473809f1d853b962d08af89d6f38b47544e1b96863adc4388dfb9d7e0fcc7628dfb11fa23dc4cd89131c353b161a9834b15c937ee75f83f31dca3b9c3bf87811bf6266c4488ecf1d893b9675f83f31dca3b9e41789b31372222c4488e1b9396386a772cebf07e61dfc3c08ee51bf7272c5728b45167a27046fd8b329dcb266c44885971c353b8e70d8393179b2454489891111f2241c5f28e171a060dec5e683789d9f0e4c70c4ec595be3b063fd8ad69d7f2d2c59d8ebd8b2e1fec5834eb790ca2d44724cb3f0b2e3922758c7bd07220b1c21c4e1b95ca0e4c70d4ea996a22d341a989ca9d0f0e8c4094e79874238ce3a5881084330a8415582189c0f0e844084b439686381c5a18e8b157137ee3ad86d71dc21ca268dc45309f211ba62dc5b315512fd62d48b2a968700245a18e7916552d0e00489db9c662caa014c67f10fd002617e802918b6002450a89db149a2a545fa8b29073e2d0c4348adb07ce0d2c68d8831181e20bc7548eb71bf6269c4d089ab11f224144488e5d06f610640b48e3b9d9e062a6fdca4d06960e7c50a8cc3102217b43978e8713822f2c58f81b91bf5346e1a5839f05fa26cc4d889b911f22fe448388911cba330c1bd84190bda17ec0ae8e9c968700240148c5b17ea2ca41cf8a95149a285417e8b2507e63ac44188c0f105e38ec4d0890506f605a468d8b429c771e04591877f073e20443978743163e1ca471d8ee09d6f0e7c17e835112a223d447e890513560dec66181690bda3a6a758c39f149a276c17e89b3136223e45fc8907198620441bd83791bfe17b42fd85fd0e5e1ccc3a18245161e221444f8b23163e3aae46088e717161cac2698a3f03720c640598573022622cc0388ea3835e3aaa68dc5bb1d81307e47c831497ef010c3dd4185913e239c1cf82fd03092fd654a8a4d142a0bf41ba885f10b62b6c59283e707260d2c68d89151226244447c890717ca385c681837b06f220c45e6cc0f105e06ec0b482a70c3f2dbc3c08ec48013002430f85f7198626845f283f3183a296e7178a908c3f002462d83f31d7a0e7c17e8a5b0c42187c30e85f71986269c4d0889317ca20bc5e68eb116852f36019803506652d0e17e89a1120a0de4153837b134e23e429d8077113a2dbc47388c11d4615842af811303763a5252dc83113622fe42fb8cc2947f1a9435586ed08d9273660f8cc292a30d4463e491d983e0c52224c93b123a157c45984490afd06165e58eb7030917a6169874b0f7114ee011802506310626122877f0f0a093c473889f0e5229620c2c37d0376093a004cc5b1bb2316c0148ded05fa217c42d81850a7600241f3839306960b5c20b89151226244447c890717ca0c546818e1706f620c44178c0f026606ec0b4861b0f0a1e045098a491caa2dba004c2fd15b2273451f8a070c3615742f28a5b136626c44db88b3123625442d585e90b8a171c2d384bb021e043456a818900122b8456e875b0dda3b843954a5b8c36296a29dc2fd162e28944f58a5d15c62fd430d855d0bca0f9c1c989b117ee241c48d8b3106f231ec2e28245168612ec3ad872a830b16ec5e689b3136226e44838891030a3afc29d4e938b4e2b5229dcadf0ff6164c56b418591f20bf451289eb15c60f9c1c9834b030a105c18a8d0306f60de470b82cb013606ec29d8e92979b16ec17e8ee314b6188430e8e6d07ce0e4c1a582d7105e105c3c28781122a244c47c89071c2e0c54681837b06f2026c09981bb17993b8e57183e7183a399a768c7f516053afe1f38e058726)))) (q (q (ReplayFast.packedGroup 6 0x14ee17e82ab11f2398c18a80b31d490aae48489b3138506161cf82fd030a0fcc41889b3136223e45fc89070a76330c4088e7906f20dec3a48733026e16fc19c82aa8b7f019c034806b0fe6389a155c8f905fa0e7c5e581bb026e14ec449889f11ce093c1518dc6830b0e7c17e8a2513d629741f98831136626c45fc8907198620446ff837b067204dc27a889f12da226c47c839f05fa27245e583150ea206ec04d88b8806b007c155833907e600d40c28a61145227bc1cf82fd13b2189431385bf134e268447c890517ca2f2c70b837908f220bc0dd861e8b7f189c312839f05fa330c73c85bf0be217cc1bd889912162dbc4dc847893b300d40c28a61145227bc4ec89d11341276601a818514c228a44f7839f05fa330c40887490bfa274447a89d902d205ac1bd8cf5121127661cf82fd1d3e3a7471e847893a30e7c17e890517ca0dec23c8c0f02d23a6a0c4c7430f6d06161cf82fd06a61b2c4e58993133226445fc88f7120e25fc5f28cc3102239e429d831308f23b2439787490e6606ec0c28379031220ba0c2cec905fa0e7c29d882b13d2225c0c288df0b7e3a424e1c3790e1a20ba01acb4b06a629744f58a25073e0bf41f9803511ea23f44828be513560de41bd882f19860a9c0b485bf1d3d00d65a583f314ba28941a9839f05fa0c4c01a839f0b2e0d4c17e8315016625444178c0f1386330c4d388931d05270e1a988fb85fa0e7c456c579062913962cb8b068557007c155833909c919662f885f31bed13961cf82fd09ca0c541f9883113622fe42bc8cc28beb268448c85c48a7f242c4d544e5873e0bf447a88fd120a2f944d5899b106220b46588cc3102239e44e5877f0f062d14397874913de28a45308df7026e3a62155cb4b09ca0d4c5e583f3142e00d64d988931116371c1048800803f00d400f8dd880b7188c730402f869a31f200fc03505fa2d0c00f802f00b628b45328b4d15ce0f9c1c9834b0555016e29f885d0c2e0dd402d85f50672196447b89131cda0f9c76746598bea196431386251c2e0bf43f9855d1cda0f9c1c98ecf1a0624544898911037622cc4838be506f211e44178715049e287452a8e508cb31fcc58945f585fa18ac314862315b2284c52483e707260d2c76789151226244447c890717ca340c18a8e1706f611e441781bb02662dbc3c08e548a7f217430b837500b62c5c3118e6680b71804338881f1046053c14a83d6805f00bc6f6403189461144237402f9cea0ce4435802f0ffe00c429f89b319fa016c2fa82158d82085229fc86b0ffe00bc0188b790f02016e435805b13da196438c4087915a18b2018c05b05fa18ac314862307e6311401889b311f2224c1978dc70066161406981ef03da22cc04386790cfe29445b840878a7e270c0e283911a0500c61f986230c5218ac17e847916f21e0429f81c50d82270c1c88d0311f623d444688ff010e00c41978b6f0b0a034c6eb88b09387270c6558b1493871c64411860113b114fe4f08719165d00be43587f30c2e14fc02d89e5132d007e01a801f005d26fe22a8525091902563058822805f025401749bd8ce219dc29080c2812b37c41a58ee6805f2b8c1f38393069620c44d989b911f2224c4488e64803f00d45a18e751bda286c0178c5d142e26cc67e801f012a37e410ac1c519a102563f98b38803f286c4358a171366007c02d8718803f27444f081c5137e26f400f88f919fa3b8c5e38339042900be4358a1700b626d44bf89b311f2286c43582fd005e16ec3008c63012a208c40f8c690f020e4439789510f6e270c2998da0805f1fcc76889b3136226d43f988931482286c3ff82fd16721e041f98339065e371c6228af114aa287458980d301aa07bc0f68e21005e2dc2520c86b192600b250dc86b0fe6016c4f88b2d038a1b044f287191416342c4d98cfd0d261cc459c4a0b99622ce24f8c86b00b61bb450d89970c1631824eac37914822002490c5ad151d00d601a8921153d24ce49880429243165c52d47199bba182c490460f991e03466148cb0806b034401a8ec505fa2752155cbcd1d9d00d606882ab126600d410bcb5101233b947238b0a806b2d0c048803515ee0bf436682171b9d0a064af88ae842f298c4f886170c462c643008a5f0ab619b42998ddd168a1e0433c8731115e25fc3db40358b2e0d4c36589cb1332223438c8281132616b43074031806200d450c81c5042d183e17e88f71c26256c5058aef038a3b8c18b860f042a24ba38cca4706a6272c4c88be51c7e1c624f4c08d01161ef238cc02d0a3b16b4579447987ea0e763c2882e855f1dbc5ff4281810e07145284095805a2c544f48c6281232d0c716833915ee024459981c50d9a298451489ef1b6e26cc67e88f91dc608545e340918d9a298c4f88ec3168a32c44dc828114c627c47618b450f0232c44da897f1dae318c58c82fd1362388448d89071366298451489ef012a1574459868101220b4c44b8df70e3221dc087837e812b298c4f88c6316323b0c5a28a61145227bc260855d05a61a04459409185fa0e74084837d0e321732017c53508f2130428e402d9d861d6c016802f0d55016e1578091012a016c33b4933969611262d68af4842b19ec33e8ee881a303447628dfb169a2b9c75483e718263b3a068c2ab05fa2d0c06886171d7e08544f88a6316a214fc4998b33011e) (q (ReplayFast.packedGroup 6 0xea03ec00b00f900f6005803c807f002c01f477580161dd268bc00b1a2d30ae0058c2a9ae7002c6b94d138016344a637c00b18dd30860058c2098c7002c63149978016265a49ec00b127931960058c649733002c5cc4bb780162eda5e0c00b178101960058064972b002c5ca4b7f80162dfa5cbc00b172d3c960ab814b07153c8e311882c9e4313e426e4f1f851a0bd278ec2c7047939b60a4812a9b6b16443fe4c15850a098a4a2c94510be261c4328f16928b002c60a83cd00f639b44a2835705e60a3c4104945879a302c0058945064605546da802a9cdb0f34411800b079a39b44a28f1d1ae2305441082af0a121ddc14983209cdb0d6c1ac8e6d130d3c7600583cd128a017c78e844306b60d644c389571816345c2db89889e3b0f340a88822982b0f344318c150eda208260ac863079a208c0058c1506ae251443183cd104230843b2815503c60c9a60ac863079a305417782ed10421d940f18320982b002c43183cd182a110a68cc33d05f6346440049e18a22278278dc15506460c9c1af81e29e3305541914f178b52262238cc00b0e313c560d481f09797214440f4a1388c21174509471990ca1c625c4c1c3037a2e224e6c9cd17953c4e3cf8e509e23188c6584f0f8f8619ca786c43d08721f644374f0b858e1f82784c5490fb93c1e1f88b8e9e0b188c4184f038bae3c0629787269dff05840b188309dfb0ad417a4efb882e204477ccbf912253bde0c9866e85530aa477b41ab8356068c1894ef7853a105a77ac3070ac224ba779c3c3064d3bc62f68812991b32340f84e77874a0c4c13a8416915302cc454400f8b52261a006c91317f231fa005c00b001e003473b898f0ff62552777c8d703e13bb616184109dd7178c3384ee987520fb417d8337136626e4773c8f911262244189832d040a3b82772c5ed0c463aec63f4e918fe6255273bce771d213b861d484169d23003c006800b1d210fae17d833707d603541974e5b874e396a644c33707ca3222767c781105d3b164188c0f010d3b0e43486f310113afe48e88109d6f0e442f188129d571e1c4514ea987f60cbc0b588309d4b1d3472184f1101d3a7e04d81109c670ebc719490d910a243274ec5fb101d1076192841d064d3a6e22384c48767221448683b29d3319242eb4e95824e176a748c597130d3a0e1b380f89cdb16c44ab4e67876e0e1a732c2b705e504ee20d813b082d39860fb82e3058939561fc8d69105d394612f87289c930fb419648fd8d8a0d4c0e286790d2625644b088b111fa15bc18b4e478d8a0714656ccad100138f633d867d10ed38b616b89ba9c2f118422e8b889c2722c44d04dfb8a4e177a6fcc173034136d619183211042208c06082931b6937c63af875d00c937b6069887e9bb3018402f877a9b9f1bcc25c4db987a60f540324bc99042207c1e983d51791313e410881f0d4a055c6274db787ca304c1974cf58b2a2bea668c5a3150d31a62a884b698bb11442494bdd97ba2a1a620c5510ced304e497890097ff1dfc3ef4be185120e32444c88912012f762cc8b0c979b0e241c7828707c12f1e1c48287071d2eae2cc8a86970f1edc5f0880094cb05bc3374a63854606a41264a5f87120e3415d8d6c94bb07743524a5b8d8219e43c0869114a7349c4ad897a949f204440783ad075613b474a4a4799fa23e43498a418fd60c4a51bc17303390a061408690945b07743af875d06420c940a98064944b293c00980111311286e33e82ff1165284e0df8b8693ff0ebc3a788108a3319f417f892e806f00dc44c851893db0d6461a49e582ea037a28cc51913c305b45b749d98de2011425a49d18d3a1a7c28549c58d8a20024e1c013002a00ea47dc19b020522e62d78af6915b16e42d18b088c3f169457545bf8c4a20b229bc54f0ced11ee176843e834f15742e3405b85da1f8a00fc01f00662a741f989ff146e0e7c17e81a7153e14dc4188479105e303c3bf878115362a642df89a7134223e4482837906f605a444e80771182239c153831908f602cc02d81128b7f0e7c408872f0e862a5c39486d51dc114de4e28a37073e0bf44d989b111f22fe44838cc3102239e41bc837b0bda17ec2fe872f0e861ccc1228a93110a227c54b8eab1535069e4ff8a37073e0bf429b85bf134e268447c888b120a2f941bc837b08f2303c0b48b6f1196069a2dfc9ff138a28dc1cf82fd198639e42fd85fd113216fc47c8dcb115916fe48489b306f611e4607816916dd14ee5d583148a6f271451b839f05fa20c44d989b111f2222c5fc8907198639e41bc85fb0bfa227c46781a79b96069a153c1a504de093a0d3cb670626069413781ca830b1af454b406f834e072a01ac597152100ce00f8035030a0a9c1f983390a6e31041cf82fd00de00cc62085bf11ea14ea2dfccc30bfa39e42fd889f11ce0e7c40887330bda0bf44828be513a20de423c8003049d14ee47d8cc280df01cc03780750c4a3a7a29bc7f314a900ce4d389a111f2224c4828be51796385c1bc837b08f220bc0dd81690f02093c473807700660cba153c18507e629744f58a2506720e7c17e853b134e268447c890517ca2f2c18a8e1706f20dec4178c0f037602cc0b482a7114e01dc43f88e70a6d14ee1cf82fd198620442fd85fd17ba227c44c896d0a761d444e488f5120a2f941bc837b105e303c0b482a716dd) (ReplayFast.packedGroup 6 0x29a4023404994d20122032ca6900c92e565348b9496ff29a45bf4b9794d22e5a83cc27f076541de36e8795090e1ae283ac65d0c193dce33c8f72a0e70a440f3507185260c9a759ca69002a3aca837ca6903ba297435485071e8d41b62cb8b0ca0d72d3c1f68ae283530d0c0d450698ce219d428080c2835306a44004f4b94d23d2a77ccef91f09419e1f281a8a0cb29a45bf87289e1f1f047874eb594d2005475a50639a561eda6bbc17f1aed41861f68832995b1af4656505f8e561c9c15e8262929329a40098011002a252282ec8450e4d416e15d8262a0b329a430286071b7235c279bca691e6e207a6f4ca6910be37a26d1c3651b45135e00d84d704c9415e53484d300ca180c08d85daa01305d480450558ce21f44337505382ee176a828c12107193fc637b8ff0a09f154433748d3808a08e2464c8d3119141361d582d5082d412e44188ce9dbf066c33a41a9933622444c888ff1326241c5fc8399060623747c28e791b8e0dec1bc84f5026e1ccc44b82a903523b7a74fc5cb0b8a05a474f50498dee1f9a823c2e10fc541161768442a08705fc339504194d21f7c3ee82ed0a9e345c49e8826a07f05ec0574c5d98ba29a41198046a07b26c45bc503b87e60c0c199503981b201e279ec175015a3cf281bc0c30cd940d65a18aa4a067203c6238c42a0630a0c178502f94d2198c0cc8d730fc5028e0518110a05b33546238f84a05707d411f502987e6409e49789b1106940962958c1aa0473e14810cc471d09289e33c8a26a03f29a437985511d8619b41b38365008e40766e7901b896e11442ac50198de612ba80bc3031549326e19b8c9aa02b156c809ce13101d40460bd840aa01f17842eb814b0255403602f8614a0172b343a18ac6a01302b40955007816a29ba4e1ca690022270a802c5f70bda2c3a801c0db018a040a800c51f09ee15527ffc3db0bc2175c0a585050c2922264448ba09ffb29a400980150022262a7fdc4931ff312d425b84ff08e53fde397872714013fd615a82409fe701141214ff1808a09027f7c2c11cad3dfe2d58a749caf29a472b4033840600ca52dc73114b5007e414801e80130c2c0044a2b86823dfa3d3c70714551e96534814700c918463d280830f4d183630680610c210b4e2ae82d2806720a40194f5b8e8634ba5c4c0251711284e0128a12803f0c2c00f400990520022264c4c91eb5391e1a98e469c4f278c7134f538cf23d4a771c6c11dc5354e2978d52990319e464049e1811a27827f6c7f11be53a8e1398ea29d030ae47404fa58a4a3e9260ac1b31829279605689e49fd729a40098011002a25527f4ca690026004400a898c983729a460d4e578026395a7f3c1e10d553f961f1882e9fc70fcc6e34fe1802e075c6894fdf8752017619b805c9fbb0cd41904fdb933e0e1a7ecc6ad0e513f5e30e8cb09fab22644f04ebf873e3afa7e9c3991c593f461ae83249f9f0e7c4084fcd87da3ca27e5cbf916e93f261cc8f851df238b27e3c1b303c524360dc83c306410ed648683b49f8b09843944fc392be26644004fc1802e03127dfc3e519493ef64298c0a9f7719f40d186929f7304ac2ed4d9185f636427dbccb9105d3ed62fb880e98bb373c62e84b69f6707a40db4fb18e7219e464b8693072206e41904faf86aa27127d6c747112d3eae3c08d9f1a4d3ea612182410362079a7d3c61b18853e9622a848e9f471d5440f4fa1840208e27cfc13d08313e761d48f9b85f60c527ccc5f30be222627cbc3ad192717f44094a69992629a27cacee918853e4e0818101015203125e4c2cf17913e462e2880f09761cbc3934f8f868202d41d482fb11123dfa7c6c7851f170fe44174f8983ae0c9a7c3cf7113253e161cc88109f0700ac1934f818756105a288c5110a361eda7bfc3ed17413df626d85d69ef71b2c65a4f79868620044c88be518853dde13c84169eeb04a41c64f738e721a4a5b6c74316d93dc65fc8f6f8bda203a7b6cef908313dae2fb8cca99031afc6404f698252177a7b3cd4f03f53d961fc878510653d8e08181010152039a7b0c72f0fc13d7e25b8c5d09713d7624984550e4d3d6e3ae84690e4e14b422b4f5985de1f7a7abc3d116fd3d561e183869ea71cc438d4f51803200aa766c3e5060626ec76683789e9f09843954f47864a0c840a98f469e9b0c847a5c3bf078201927a4c32506421a9435481530a0e3d1e14a806497271c8c1498b9318553d1612f838705861ca21cec38d0baa1caa14fc29f07393d0e40788130e920e8c44b4f4187120e3c0ab828700c93cfe1af8361008d26de47589b699031cc4640456b8a12055c03245698ad215aa79ec14502553cee79c860b1a2e30841e288209e73208c40f83c718413cde5bf83d510453cd62a8866c9e670bbc3f346558caa194c40946559356224432a4f31905e303c77f82a116dd3cbe2a8886d0ced3cb601380250d3125be02c896f0ea129063458a409e572d9c5d68c8e9bf737ec2ed4a35946a004c00a801112ad3ca617d833706593c9e581832f019a29f25e4c2d5171d002e0058bc89b73002c6dc49c38016270a157c00b055d37c60058df09ae3002c6b84a2d801628b2627c00b189d103e005840e9d1b002c7464de9801637a262fc00b18bd395e0058e569bbb002c6ee4dc18016370203dc00b00f536c60058db080f3002c03c403b8016))) (q (ReplayFast.packedGroup 6 0x19b48a151478d5e006c1ed84710dba175c32086470ff9451617888730fc5450e59085a9167945060418081064e00ac4f68410a27f1bbc895509786be425a89bd13715f144f68988a0116762d04505913b936644e667e8691165944be1af8320a2232c8430e8b028d5f1abc041801b22221bb434f86d50dde11b427c912e99a3334458651379616166c594513595f22c2c2d18a8499a3334457d512f8bbe0e1489551118d5e444400d84590d7611cc1ed847100c613fc25186e10df244bc8935133969a2d545858b47166a2ca4398869118523f5a898cd0b165944be31886410c2e3d3c1f185df070a44b40dc81e918622cfc5008e11106226cc67e8699165944b6041912b83fe06da894ca0b1c21447617487028d5f447434f91110d5e190429387fd0bbe1ac41c281b68d5f447488891250d5e1b5c3fe51279e9e184429846afa24a1a7c888801b08da124427c8f4f0bba18441c286af036d449634f80830036175c2ed87fb09960e1423681b70de207fa891cb090c3a2c9a890cc290d2144761ed911ca23f209440f83bd10e944762eb911b8c8244663188b56a22f17dc58f511586420c9c1ae802aa2272d345aa8b51168e183c59a4c8f96122c045838c8f1609444632391130fe244427bfcf7f0b26166453c4f7f9efe2bfa889c5d7099642344125111a2221a7c32380830fee444c37881ff036e0e142ed5113803611b427c85d698b72aac55c85a115511ace5578c5b1571124634f801b08da13e427f85dd0a620e1424886b3036d4446323883b0fee1bec254866d1ffd44368868ab8a21f2d345738b47166a0d3c795510d956e2ad45588b5d1e55442e27f846ca21304843fa85db0c5e1914625c011144a16a47594b9f84b22e7c03281211802097c13087270bc2177c39786170c5e19145cc8f4121a200540088ffd07c6312c4c44b9f84be1fec2698b9f0e4e14242ef81271fd52e7e26982590c8244245cf8ec6a213134c12c82611802190429681291d8e01f42828456a20f01942698db0a0a33d2c828417582f605d41c75105857e1042881c175015a039a880cb3f0bda2c4a87fc06100c60f7a87ec86d1dbd43ee2d48597165618bc586499783ba0d5c194409590ca02544cb50d18026434229bc86d0a6d43e627f85050ced43de17786df048137ee6fd8d090bbd43d63c88793138543ce3f187dd05620a0c37582f0a1e3119425990ef89ee115a876c065079242b2875c1cf205543a61a78ce116ed439e0ec83289bdf04246f74e1986aa3862529c2150e62294a872c39f1f9e438e29f837a97b72f6c870c82307a20aba86fc39f1abd43761718238a1b716c42d68a72a1b30ea420c50d7818619da86ac39315a5434e15a87e2a1a3004400a8984a19f14bc0bf82c3002543363f287dd051e0bc2865c8cd113543263ba87e0a18f0b5c69750c5802200fa861c14f0339430600a80110026263a85fc6cb153142f6120823f05160bd285dc061029a030c33750b995de2be464b8af2a16f0a2c17950b597f62372859c1df1e8e1aaa82bc4850b210a8e31a905684f31e4c137c2e50fc1068e0d182a304de09e2858c19b01f942be15982f29af3142442f8d79087e05445c080649af314241478d7900c93aae3c48eaaa15b030419150a99002165c2d485ad16022c7c57790a9068e2a5a854c335215242ae1a18adca153011462c819b01ba362406090a905c60ba44e18065090a18dc2a284b10a0a19ba854c04518b2036c0cd8d89018242ac0648829047207ac8548439076e40ec56350ab83b2073c03289530a96120423284b0a153011462c80dd18360afc2428545082612dc11089eca14f0cf440050a58bda172a798c7d90f960a5a1e4c3cb07920192763c5db0bae0484269806491930ea41548417062639dc102827983e223240e5413d875224544d389b31dc210645ba8c7f04f23cc409e8ec69dd70ea448a89a7083231fc0c18eea9833105c60c8312a1470f146b750a186920d0c5384a378cee28dc336509f850e099a84ec6cb170d426e1e683211042302c14985090eed42660e886a8a12f073c1904f999046207c3b58db886ef26cc4d8896711660ddc38e4659932626445fc8be508f23e6432c87830b7d19661fb8e790cb2228c7a14f9993222f9423c899317f239e44188c0f0c4e228c5b78f991e85425602384b083530f940d4509384ba004a4eac3e713a942463eb8670a11f0eec1dc8064a11b0f1c1e28064a117208c40f83c7055d422625f8b8ea10f213c79c4f3b90c23cea842ca910d8a2c02841ca9106aa2b5a4bac82f181e25d27bbc27f1eed420619f830503da392283fc9b1120e349283ec255070d41ee19a83251b953d5e59686c5153129a65348f56972729a45c9456b94d215aa79fca691e7d3d065348f409e8f29a47a34f4d94d23d3279dca691e753ce65348f389e9329a47a4471994d21c62005ca69001536e65348db8855f29a41574df194d237c26b8ca691ae100b6534802c945b29a45164c4f94d2313a207ca69081d3a365348e8c98bf29a462f4ddd94d237726e0ca691b8136c65348db0802729a4009401194d2004200aca6900291dd653487749a2f29a468b4c2b94d230aa6b9ca691ae531be5348c6e984329a46104c6394d2318a4cbca69132d24f6534893c98cb29a46324b9994d22e625dbca69176d2f065348bc0808f) (q (ReplayFast.packedGroup 6 0x38470d919322aa0f6c8b0919b07c6116435d86f30dea1b6c2388475002a018c2eb852f03c6185c40187e305e234c48c75193a2aa0f6c8b083e308b2464c22c86bb22da185c88d801500223acc238914b0dee0d1c75a51938bae185c88d90d1002a0044759898312a6183c00e516d87b6175a8aac3db22c22df400a801108e21fe486085971d661b847f54e1b81c20f6c8b0822f07c60b0c1fe840705760ad42ef85d702520e04090807b104a386a8a3cb5d066e2b9270dd19b08b21aec8aa846500ca0a5c0dc916d1c361b848c54e1b8c2e451c70d516d8de61b7437b916ca2ab185c35d8c07234e386c3f986bb16821bfc8c98831225e26cc0dc91549c37433c70d8831136633f464785971db9469e30b862f0ff6469a603c6170d761f8c40188730c5e19948a58c070dbe46be59e91698b2e16b45754c07866a012c7b18a03180e2b928a5d169234220c44d9888b1002452a070c0e107b6458420983db16fa27e64fc85dea33f16a456249f9802a00444fc847289232cd45a386792265038607084910842317a8b5c41f0ced10862108824a293218c3f1449187b6175c07084910819386e6898831136633f4647859716662d1470d8b4a9a272c342cb8b529083052480444919082207a070c07f07b608bc2ef919d0bae185c1f184590d7603844238d1309221b848c2449180fe46742568617056a0afc041919b07c6116435d91470c9a452424886fd22d606e411c449180fe4674372845922262d841f186bb138e3ecc41889b3136233f44458bf9229a124455c4fb396a63ecc55e5149884e46ba5b0c0ab16c1451e30b9113140218bc3fd9131167a43ec41889b319fa1a448b74d1387b6175c423840c975b242c3f740e180fe467425682b50586466c22c87e310821b7437b86f322622cf40709171084245248a38b43175a2a92070c6bb07c6210459e8617233e1abc439916d106218bc33281b91366222c400833501c204044e380ab1a25038605680e116c2040a8d7c4250ced46b657d85951619469e89891a7106226cc4d88cfd17f246ac500915aa3572cd45a38e1b169946a65008810a34f2bec2d38b2aa34b16a459451a38b2e2c2a8d0ca2f16a9467e59e8dcd1002264c4ad88f7165a45445688abb15ce2704550519d88e211d400c89f8a33712a427f8474a2df16a458f5149a2620f8c22c86bb0e0212a48a48321037245bc596519989fe1f8a8cbc06100c60f728cac4a308a211c28c9d1310d76463c37a9193166a2d545a38b4d10621cc489051939402464c41889b3136233f45fc869110222b741d48ab0a3272cdc55e8b4f15d228bc5b58b76a31f2cfc5a08831165a26cc67e9150980f301c8c78b54980f42848c391691322301c51751919366222c8a6518f981a461a8bdcb4110622f9c8bd515795f216845854fb3966e2d245a7833d1e5516de59585b7150d2e4657d85a11619099e5008b91166908be133801b22ae08bc34f8fb3231a004c093817f0bb23424269826108da1ca436b86e90f51463615f918384b606da7d9c4070812004a117d15704ce006c1f184590d7611cc1ed847100c2018c27f8f4f095a175c0bf80131836096c1fe8407230608bc37c86f3231630c47d9518b8c2e46168988b41165a20c44d98cfd0d2228045c8cb470e622d32117c17f00260ad420383fd04b6306c7a780170d762e4461880c5036e06e40f4822f0dee461407380ff22a6461c8c4cb090b322a0a8c3d0a11001454e898899312b6454a8c2c62f0bbe21d41c08826a19f433c5a94b919e9e44c430b83e30d762cf45c886f7219e20c44d98cfd111620042d48597066a323c11c862f037245bc58f50cf966e2d245748b4f06863caa5c8c3e31e9e433c5c8916c8d5f2d5459b86af22e5460e12d86170d761b7437086e50ff606dc0dc9181106226cc67e8c8f0b2e2d2c5998a9f168a296c5725181966e2d245a9867922dd45fe5968a9916762ce452d8adea2fb2a447d78ad6a2e72a8c7d78ae8a2af099c8b9869f22ae34248ba801302fe45d48298012a2f72d0c8a68acea2ef4444418517585860aec3945157a2ae45dc0bf9174a2f300cc55c51778bb2046c8bac01318360aec0db5173803611cc1ed806122ad45ae8988b3d22de45aa8b8c86d0fc545be30b869512b22f9441890faa2db44c430b86bb0dfa1f8c439862f22d61a544ac895f17ca26644188aa315d23ebc5a9516b9602165c59e516992b2257c5f28999106220045a95157a2ae45860bf81770bb1455e00b9156975b00245688a8b158e2eb4565515996862b225b0c1470255166e5b08af71612166c5934c3385fa30ca248ca011f9e2a2c7218ac684cf124404180810036456434f916109961364293846d0dae1bc4133516795322b2456f8e051565459659e91638b2e2c0a7dcc0ff02020534062418796422b2456f8ab3030e29f2133c1ff002e06dc133805f1f714586248808301022df4209515f95822b0c2d18a6ea2bb24f4412515b8d22445c4075159892202041ed8017003611cc03091578256177a8aad13119fa454e34a8b2ca2a344c48a7c6950f4e2ad40e28a9aa29b372c400514b968a2ccc5138b50a293109c21187e2a28f2d4c5518b4916aa2cdc55e8bad8e72391a357cbad145d1246357801b0922449637986e708e1124688d86af228e006c374846d09fe1b4c89284910f8e) (ReplayFast.packedGroup 6 0x5fc070869f0a0a48348bd521395ee169c593517b883a18bc4239211045e185c1f1917b01c208bc282841d0c5e185434f9148a423211c11791c308ce038420e869f0a0a1b4c36c87fb172205fc206899708260f2432682bb056a0a5c907c60300c9211e423841ca38710740bf80e1045e1a7c2828c6b147e1b5c37886e9108e470c906cb99081a104c631893d08520aec14b51c38c2e0f8c35d920b2386474a905c7fd230318bc8a48614a2d701ec8b5441d81c2460420e51fba3f646b2904cab719962ad25c8d179172247ee8fd91b9003e481e2ca8aa8a40b0d6419051fb9582165456151e58b2a2c2a8a4c15523f5265e0409148883f0f244cb441d845e1a7c07085050d7631ac51f84a309521b5c37886e9083e1074300860723ca2d5a20ec505081a10740aa8615084a4804901c3c90641109621284270ce91076206841d2403475c5a051ff836e01ea8fec5b10b2e29d28fdc157064d107e2828a3f0ff2341c20f4d0590a6318a20fc505147e1fe45ab8603083e341276fc8591dbd107e4c78b610bc23424041840b10b219d40cd8425083e0c8406351f99616165c5a84d058a0a1fe45ab860300ca178c68251f7961616645424dab8b622a02682c98f167e341420588590cea066c8b191889a0b0aec15a8403052e0e441ec8d05102647ac4d34a058a5e0052117c22f01c236ac2e78a0502fe156400d8d53002947d6143872a9b53095c6d48012a3e70e7c1cc8aa6a3e302bc03c51ef9b9a280c57251ed958e237456e51eb911647a64008b3ca1a70b0c86951e787920c8a8f2d1e30b2234240bd9148a3c7164480485e0a30300642298bd0873b099c1ce498f810205dc68485e089232ccc5a88b6d169508be070850508b20f6c8cd8559003208bc24886010bc205fc423898f0fea454e32691498106104a4c7c84702fe263c209505385da45224c7c17f0c022e6435d808305860ad432687fb131e1bf430b817f010619343fd9131056a0aec1f1840d127a0a5c0dc81d92302454c41889b319fa1a5459990a71561263e8a4840c892303842828475095a15648cd83db0bc6116435d898f1b5605fc8f18015223618c432086f30dc2414c24851e38bc61aec75d86f30dc244e659f905384ce27e275dc6171d76444c36e8b3e9d770ad4161808302fe185c2f183e320a6193432e87e304ce203c75d8d12a0a7185c2f183e30d7618bc3fd861502aa05444fc8b3d2296280419a86f7020636fa6d5c0e107b6156400c8bd1845e17824fcd131101e44e44d3498f803208bc42385e0873b256c5fc880f235508be0a58177025503860708dab22ea27e4117898f20a605fc8ef8bd108d61bb4233839d23cd2f46829817f13f203846d5917523be263c11791c70e4e14bc00a898117a21082829c0e11b5645d434f89f9045e3df45d185d720a601f401d803f09a628fc759859123c9263e42389f9081203846d591750d3e08bc7be8ba30bae01f426987f9147e263c2cb8eb2a2133d2c193439da3be01f4208910900ca09641dc839ca3772a745718ee9156d46d612c88450e5136ae4fc80e107b61cac1c285de884300442104bd18dce2f424fcc0e113f245d41178dab02fe354c00a8a250dda05fc209916b80223acc32191ca9b5703844fc9175045e3df451284a30dda414c6d5803b22c316448f34dab9b560042512d1c7144a11b24fcc22f13f203825bec86b22d527e61ed9161140a27e46a985d693f30f6c4fc4a2580c6417a502c2c30e4d108603e89870b4216cc860862f1449038611780e10d3e10848dd91b523c61b5437786ed0096471c7b48b7d082234c44aa8015234e177c3188641140a355440280ff1efd2df65be8feaa3c708bc070869f084246ec8da91e3234e477c8ee91e7930e47962cb898ea3c7469c3178641002a312a8f0cf17130d46ee04182bb056a34247b485df00f60e0409084692375477e00885271ed1477688c8014a3b7263c2d08980a38318cc3218b56a34f2e8c8c985d6919306ac4644421a34e4704210881ea1bf2b3c5a28b511696437c55c51d596a6461440051cf95920bf41cf82ab1f9d47068e091a7236a038434f83e30826020c68491cf0dce1b5437785df020a2d8420e91d4a3b317dc40951d5a3aa475e559801f159147565698b55157a46dc872c2fd21c9473e8e091b50826020c68491a701c21a7c1f186bb0bae177c30b8b61083a473c8e191d30db21ff4317917aa3a745348bc51c3932626445fc8be510622b4c8e18b54a2f71aec8bd86f10d66473441889b31116429c59e51cf8c2e1aec37586d3239d474657b85951611473e5a08b3d232220c28e6cb5315f616cc59551cb96ae18c48e4c597218145e65678b5322f22a7a747ce8f1579471e27c845308d947165688b55154200cc55d51c396922d3c86f8abca3831fe43f888471076175c684851f0cda2d5a8dfc3c9064d469e8d3840ca37b373440051bb852e01928dccac3003e2aaa8dbcb490e662d3a8d3c847234d46d60408d0922c146ce17e839306f546c654385b116a5469e2ed85d702ee3424041840aa3273424229807ca31f2c3457d85a116a518765658ac715862b3c5628acd0c3a183a8c2c33d157945561ae83229c3712a427f855281c303841ed8e1b0bbe0e044124e1b9c3608bc1f184590d7645548c9918f22da185c3f9918495ff169c57f518f845e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c23386e70daa1bbc3f8861113f2017c6d68015082235641dc86150c62178429883850a660a5c1638e931681447657a8b070b462a02749ce931d772cec3c08b389d2720bc4da897f1d071ef459d4dad8096178c1f183fd10760e441c08f4b078a17846d687f5100a185c32f80e7020244d440989a117ca336e4188b4093f3012c00c85e307c62e64032812102aa054430185e122122d0430b883113622fe45908b3f241231fc74983fd002a19040738e831efd20fe1ad8322881708bc2048a0508a61004070850508b211d437986e10d761fc420585e3083a44e2214c6310a6110761e28cda88170f8c5cc80650242462c2f0440981c2141420084090d3e28fa204c55901c1101e37386f308dd100611780e10a0a102c2298451140a263c4fc869f08ce10045cc8601078a3a3441d8015080e155c204887508520a5c1c28ebb0bc1102690e883f0a61101e205822f140a263c4fc869f01c210045cc83c510760054300846708a2114c75d91b48803102c4fc84670d3e08bc502898f08a2114c07085050d7610248e1860300ca100420391d1083a1ff2422c6310029107600c80e70c06019436c804b083a20ec00a84110c6217841c282972282108c7dc91fc90770aec15a8296883b180c1c08f4b0bc2031432f80fb23f9101e31785e1070a0e0414b82b50ff6447420844018c0600642f183e30d76101c200921d002a17841c28381052e1fdc17b8237107621143fc91150a62039c62d80c50cd203ec8a38b3d230e264c4458bf9083a2cfa775c5b114fd1076775841ca41b1ccc57151c387c6185409081550bc2442430b921d239a1acc90988311366222c853440993f21a7c117840b140a263c228845301c21414204860300ca48348dac5e1070a0e0414b87db243510264fc80e10a0a08bc205845308a228144c7840908ce185409085e123860ff400a8ebb8c82166a204c4070812005429085490bc2052c30a49f9845e102c4fc8a0588a61cac8ba8b69070a17840bf8a0493f303848cd91b508161144229822f131e27e45cc8601078a361c910861116ae3aec1fe80150c8214c275dcb99078a180475d5221880e00543238531107e208275dc875104127e6117840b131e03842828475095a466c8da845108a6178c22c86bb04ce3aec7ff860300ca48844fc8b3ea4431aec91085e107020e1400d86e50ff6488c1fe80150d5a14c2911c49107c621c486784110cea0ad40ce82970372488c0f2449196662d1433c8490a447099c9118e6f0d32257c4cc859722f9488e357882f136633f4449888b0d3242a2910c407002a2114298521f9602165c5994ebb9d7648762038647002947be19e8ab0a38721cc8f78410a36b102c229822f01c2470c5cc91b5242f096439551b5a38608bc0708b990c02141423a86f70dba466c205845108a6116463283c508121aec90b91b516ad485e15d82b5052e06e459e9131165a1a544af899915be3ebc2d48a94a387038428284750dba08bc205845308a2466c20486f70bc6116435d92171ffe1784301838500ca2e2c8e1521b9e620a5c86987c9243314c400a51c387020e1490c90fd23861ff290ccb3d0ffa44c48da8b2d056a0a5c0dc869512be26644d48adf167e3ebc6808a9aa42f08bc205845308a2466c20480e10a0a11d4256845902fe3aec8ba8b690f22005275dc17f22363aec00a4409880e102400a86470f3214c2905c7fb0b35263e0bf898e9fb309647ec4c6798ce2c028fdc73f0f12389a8f7c0831c36434a8a8c99312b645428e1c9e50b2146d6208817b02fe1642206c7f70df9102e070822f0a0a1aec2ac8c6b0d3e12b425486d70de21ba420691430c060194205917ba2ea0964394872b1f2713643d4440b8c02180c2f183e308162cf459f914d1a0a264c4c88bf917ca203c8db88310c2e10948a9819b1f25454e2d88a7c881718047a58f4d24160c9c212887108160dca82ec07d0f5140462d48b209a0b2cf48a6899317f2482463f8ade8b3b2e641e28e8c881b03842ac8c6b0dd21bc436b84a90d3e08bc28286bb0ff210345ab8603236a0192206c5050bc62d5c319860108020f8c206883b0cea060c59f8b3d1b9645344c9899b17f2224490490d9083b2b846658ae2881b10047a58f4d064e0dcc41d840b81ea19d2117c0e10a0a08bc34f840d22ea107451f840a883b006c20e8d5302fe0052205c0e108161034117917518d61b5c37488470b39312e8bc8bd18b2e46e458648478b9e1c9c29787a88b3b31ac25186d7082605ec6da440b881a03842ce87f1081516762e788490e4d102e206822f0d3e038428285e30d761fe420e859d0c0231ac25684a90dae1bc48ba8847081605ec0b8840506da04048f78b3f23d6269c8fe8acf19862ae2205d17508163b7c82e84d92182166451a4847908e102c1e484250641211e0b8883b0ce91676070840d083a1fe4206822f0d3e03842828c6b095a1bc442391750a0a16742028d050c2a052c2f084d9189516761b6840b202205c4080859c908f20ec8a490590c29107600c84db17a11036117869f01c2141420e817f2386119c423917b0dce1bbc3fa91530c62180c00a806505760ad414b91fb079210328a9c17f22a5485642f8c6292a32a8c55e8951150d48465a18ad2a2f708bc8e18467242245ec8d7520d8c62197432d90d3002945ee423822f083a) (q (ReplayFast.packedGroup 6 0x41fc8e9925d24ce21048ac52678c2e339419a83211b95474e25484a30c5e19bc2c881992012176a83fd26d0d761b5c3788b3d167e21c4937907f23a62f9c1ee507fa4da21c493786d716821a7c35d88410c2e499c511833513620c845fc907e9083128c34f85db1082405a937c62f227149b636b9164a4d72d4c934c5ad15f5499e30b921d1d76339459e5263869e497e2cb8ad6a4532b3400f8ab6a4432b2c00f8ab49bd737ac56951ff95920f9c56f5093815a424a891d12316a5369631a8da50bb1424e0408d091c493c0e6588acc947700442108980815b100405686e9238e2894393872b0f22389484940ad8802488405643dd9b9a2d0c51d8ac5154a2b4c55f83dd07520fb432a4da582de19ca056d243015a17724fecf0d046a10fa487d23b0bb502b605683d989b23c0a056c0e108021a7c92183d90de2243c6d2886f08d627f4056864d0b1a47fc00892590baa02bc92f8065245202ec0a683711e19497e129924985be0a5a8ffd26712a927f6040807f24921ea44fe843f02e6176a6d2d2432476496c056c401248602b43fe490fa4be2d5c48784d91b49243e921840108d61aec378925f16ae498c1ec869f22b20c841938373018202f4032890f04a647fa056c46b24c6128c34f85db0b2202b401d9267a12647fa92fd24310e2497a780c4d91e01499655e834f15d10f6620083d924431b5c910518ba31645e2910cd952441498614683dea443471c712916c87b3490c1ec85dda38e11b451287270e56496403080170bba02043d443d987b2490c20084a324ba1ff44fac62f10810f66200919707b21b5c23643dd944627d456983dd169d0f668cb83d908d90f760d48ae887b3465c921887108021a7c35d84a30de249845ab926310822cf4320861707b248842c6801124b217540578153017a0f74932828719e149966df8ce517e921062ed88410b21498e04092490c8a176a930d24324bf48ec89c525d8de211ac1e48b43233e45e292dc4d90c62175a910d1ff21260a1c91051ff8e523fbc8ff87a8a48b176c2ef86471a113a661bc894982ce044a3c7c37d06f60a9412741258c92020474c85db09f234243c7812492870ea455f490f9d66004c4a48ffd1fd200744878943035135fe0a48d7ea4871fe43fb9164a45302fc8df522380be047c910c07b04c546260ca80faa2db471c5129259002545ae323916a833f10ec21f8363033d41fe1c88b3f23b22c826fdd0cb039110062ac9229080114ee29d8800881b47f48c44401881a10024e3c0a9007510362ac9222880310342ac916d080218cc318862f1a12177c8d087fd08e611c40308063095a1b940959009002e207c41288650cca0f5c07d861d86e6271a200c40d0ab245b420084590c3a0f6c2ef8dfb020a185c40f882510ea0e441e68fb31d7620b44d889071a4a2b226fdc839103d1876206855922da185c20084590fee20946fd881f0722041443a83cd1f661fec30e907f142d3a4e31a924294cb17dc59045dd8256424c29785dc881b48842ac840d0c6a11bc2ed84a914c9103620692211d2618c49228feb07b6496639382bd0e554916922840ca4af26c450b5255942e2b22929cb5d10014946129924f00f5488620692211ffd493e0f981b6a49b2adc925c33d062948862ac847307b601840319220a49301fc3d48124a48f01fc3d452459b2a156423983db00c61cac712909320bd490e2ee866f02de04aa91cc3db20f741ec2eb440d881a156491c524183b20c82502ca05167948fe8a3910ca47348e423883db0dca48f62eb9143247718bc3fe42818ab60a0291cc559246f0f6c8e085d6a0f718cc5ab440d881a116435d855908e60f6c03080630bae177c8d086171466005c0f1921d15a241ec51352358c6a18c4009440d88021032919c3ed157d48c68f589b2a45f0e7c1be522da1261ca2200c559080148ae0be80aea153095c3954125823604948548064a4530f6c71252279b9a3392200d223080146862eb91a10bbd489668d87010f1a1c9a911c47307b6018403185d72443177c519801720bd486e1ed8726a153397c03c501796c20c9a205c2fb202d10261ac8100880342a42ac916d08e211cc03183db0bbe0184519801704d21b7420486f701c207f43fe81790c82102c40f87c7080146860bc8b60a153102422c86bb1d26185c91186350c5e11c425686dd0dee2cf45a091a1144e486c8a683351ec6066c5118b3f136633f44499221215136b6502833506523732502d14b100228146d6899312b61e9c59f4c2994ea16845394ad1959e2ccc5a28b510e72285c6148a1e944f452c4008ad11326256c51352239d26102435d8471095a1b7437b84590c2e16dc2ac847307b6487403085df167a46845199009100202ac19a80fea4431e9c1a38a9aa43b43ec5a945b7a43616dc5a9521b967a46848e1cdbf100146d659385ab150546864c9899112b62f9459f8a271061462e56085b315892b461f98ad0944f0fcc5135141966e2d245aa91a116d6340289cc4a90cd9289e5638a2715953a4e2ac916c9b5b2b1c1f38adc88df346c23785050bad281656583e715c127e60e28aba881311c425484091735263e17387e28817004409544098c6621542ac866c88031f6416243858b522c8a117d1ed1026340468840e18d760f8c0708505045e1004204801908a61144502898f0816) (ReplayFast.packedGroup 6 0x44f60098a251b760acc3f15107810201fc3d59144a1e7382c5cd4f839c16089c05480e115163da437e8955039e2d5c2eb8e250c8231b271ad1310372078c0d9838707220edc90f869512be26644d48e35192e2cfa71acb4515c23ebc54d4e0b81520384545927922c91abe3578b529b4b049c31a85d898db28940f98fea9303165c5804227815203845458f690d0a1a7c11386e70daa28fc03080ad072234c47b48c310fe249b45a08ebb1672108441783ed1c6910864d88bf9167e357c59d42278d3e02a40708a8b1ed230c411386d708da018427f89ed0fee361c34f8e4b10e21b5c0548f690cda369431886b1144a260403d8420944b460c0094843930a460c86842278d3e02a40708a8b1ed230c435d82270dd21bac236806100c613fc4f688431c1628942cd85d70c8231b43d58dbb00f531b643990f3228a1f8c636807a944b3da48838f4f0efe261c4c6894d130a0d545124e0b8152038454582271ed21a7c374846d00c227b442192790ff927b61db89ed1f05210e09286e908da13fc34f80a91ed2175c4218647107245ac3f190f3002631b615981b6844f02a4618869f01c22a2c7b486bb1c161c0c2368c6d00c213fc88a8391245244f493691cd1d762cf45ab85d70bbe163430b8df90706339419a90a10202089c0db8038a4db3d3c03e925ca27b21c4936866d0c2e18c48d6925d1d7620b44d88bf9167e48846af913ca4bb1c9c92c87a8a45302a43fc8b5701c22a2c31985d6a4432bd45a585a1160d464e6af89a711162cf46738adea27b14745a24e0b8d3e11ac7a59109070e0e243d2825512a92a2e27c83db1e961a7c1c38389221204a43d2825904aa464a054c0a923b6382c2ac927694a72d0c9109229158e2a2c5528abf0f02294a504c083141144de5a09137222244f2810c80524ba0a441914e0ba04202a48ed84710dc21be43798e0b2401408605491db08e21b8437c86f308e61564705845907b640841ad8b4124fe4684191527f872232f41338b3f1d76204493ec9a117ca465e5bc8ac8a043018c8cb902103c606cc395927ba2fe2d028edd1db01521bb463592779006207a92ec8050649481600f8ab2997b49641ec8cbca3b702a434f8e0b147e1bb48e38c6b0dde1b54373869f23b6480437691c70d3e0d6c8d08324a3b71bbc36a86e7232e4804810d1a1064d382e3f880a895ff2cb454c8adf13822aca532ce0b15fe2baa200cb4d0bee2c92079ca65167d02b6193832106c200aa054c6bb08021a7c05680f318d6128c36b86f10dd2408459e8601015246065a1919e815318043038b990a0a002c1e9887516ae46fc190833506b200ac05485910c8219142e7801124b2185c87d8ebb19c9408605680f30c022e6a079c40101e602b436b8c6a81e702b420080f30dd231aa64fd02111b903ce0798b3c988f23746238cd481e7327c056840118d614142f1869f0d76128c37891db01e649748c083c9240a16440aa80a9064203c4015525da4ba4712939c35319c949768a6899317f22b246618ab2a40b14148df40f38952128c28285e30d7621c4902918101e616440aa80a90c2a00ac0768674a40b3734400899317f23a4c8e240f38952128c28291810b224524192861506e603cc33a51dba3462f4484990b524be0f2490291fca16b42d48b6c80106aa00d2749c81323e62a9463f8abe928747cc4a18aa49a2327d459f4c9f8ff245924fac813101e34443998acd11ba2b8a2dacedf0819167e19a8100815b100435d9243015a207c41285b50b3e1b4c36c89f510ea45741e684f9193e2d0c5674c9fa4222d0c914922115162a943c08353144b327c67249f58802167c92185b5015a207c41289f510ca1b643698391238e28945678b4516a62d2c54f8ae50f0233544dc88911c59167e59e9243080202b440f88251d2627d435d91c708da01842cf86eb23b62fd22cfc875085e10d42ef91a1201203f42cf4e93a4861004056881f104a27d48e38a25a4f245a22dac5b508021b4c92180ad103e20944fa8a2510ea457427c8e198d5a1c9a2eecdcd245220044cd88911c3217745454e19803e2a9c54483e71c3128966ca91c708da28948b6806109fe005c74952319322266c5f2889116f22a2c56685dd957e0fb470c45b58802490c056881f104a27d42da86eb0bb9459e7428ade8b6b207c41289f50e06471c2da49f58d76128c36b86f108d61ba46dc893d10ea27d48bc8dcd1002266c448906d245247fc8b350938b2e2b0a056c401015a1bac36986e924861aec59e9093238e476e64f91d3953249541a39230a1272d4c87d91d2915b1f6c220461f985222b430f48418022476a359d1ff106102b684980ad2486100492e88410d3e1aec8e3846d24e649dc36c9279239a2cf475d927b0d66175c30b833d19c949ee1ab91d30642185c1c88f0313622fe48d2851d23b2357c59252798c5e175a93bc7fb0e0549d639987b8a4e713fc8e3869f0d76465c93683dd239a1b6475d8b3d24de2d74400899117ca49c65bc9233105d0f768e3907f24d649bc8e28b430d660f745458ee9157d49be1908335100226445f28a230c2e405c2ec526d90e218bc336525d908249748e85267866a0ca292ec84122d13c0e50b8f031595474e8e385d6a0ff2b3c5a28a9f16a22d4c5a58ae50f0233547048fd290831a7c35d86d70de22d0475d8b3d24da))) (q (ReplayFast.packedGroup 6 0x1aec318862f002a187c23286f700ca079412882e1052e255e1c8908f12ad187e00e8453024a177c09080e108b21aec38082e508020e1c1c88d1b13f211bc30f84ff211d11be4fc8d1b16ba382c8a5440798862b82200c251057a466403243d9967a2d7467241e98242185c00c86bb0d3e119c36986eb08d2012c032859b002a094417082971e960ee4062923b1c3619346fc87e30b1a03ec3bf91b1244e20b459f8ab9153e3ba457241259c4a0f6492c8014803b00740548125080207a42eb85db234e44e468483830fe60a44041913f08de1be489541e9803a49dc00e87f1003a100409283910fe6185c22c86bb03d2101c4a9d13113f23aec41689b3136233f45fc91a92355101e30b83910daa101a210cb050b3229fa203cb3b1682282c2108b3883d304940548227003a10044a98e410bbe0e0c0908e250dce1bd436d840700c613fc1f081e9225a21a489e4401824a0074054822701c2209420091a720fa44e2200c7f11c82389430b84590d7644944a9838704b6004c32086310fe635bc133913722621be489991e1101e445c200914f12b22f948944d6f8dda29924a9ce411ed23e0c4aa4125824a02a48b083db015200743769170824b02a407081251ade3b1a092c0e10152350400e91831ed23a4200ec125003a02a4070910f244a007407080a9024a443c914895301c202a48c1910ea4533d3c2ea8a8aa44b458427c91dfa2c21754545838f04b2097c032815312aa48ac8ef51f1a4ba460e2ea8388a2e3471c8b0c5df07061caa887c12501523b1c12c85db024e175c26c801d01c20e1c5d1829112aa37046dd80129fb3071454c461f90da45c43bf8ce5066a11040cd861e93f32cdc5a48b6b16a904968878125003a3f624abcb2d13f22d145b58b50824b460c00e80a912ae049411380e108b21aec23791390dee09541c38391078a45824fcd1bd1326256c8988b2d229e27e434a5161965a2cfc5b59160a3071aec07080a9044e00740928957221e460c7208e2523e248ec88f51f18c2e116488991e123520e441c3825b2236004a8f0c9a7134233f45f28a2f23273aec416518388b21aec89c8255070e0e441e283b9167a443491f89a2a2d71e6c42b898ea21f049491b4d1b968a2d445b58b329347099c88789a3100130368a6898b9c163032092c01d0d3e255c4c586eb024a02a468d8fd99c8248f241cc7fd24f24042092c0a9024a346c32386331072386c89e4d1b8bae44e468482552259262e0548957003a089c070898b1a36447c41283c5247644e268dc69f1a361bc47ec91391c8238948b5859b144945ae0f987fd0c82395a89cc5d70bb613e483dc12100c93f6635d8255070e0e441dc8f95930a2d7440089911d6b2f945a08e459d763866705882e9b2b0fb45704d1b8d3e1aec381846b1a36185c72085df0242019412a838707722d0475d92271679346e2eb85db1a120484041806503fe44624c5c0a912ae00743fc907b248a048434f84f91a120194041825522561bc48e34985968a2d2c8c98b5092af007405491a71c82254e7b48954908744e4032401d815203844218d951e26255c4a9801d04c2004c4c1c127071d254e36e86df2449007642180a901c20074356882521461c9c1e384f900c900764218957003a1b9468d8e18803b210c3fb89570152089c22c86bb003a185c1ed8984803b2e8c4c38973003a25344a9898b06a639144e54957908602a407089570d5a37024abc84301523c4c3fb86d70db2012c3698d95044e260c765881f223e0ef41e2836d1d8e1994317863523be43047b1859912ad260e42180a91e261fdc36c8d95044e038435d89830c2e261427c85d507120e3c14380650776054c75a817d23e13ad630b91df147243447fe8eb51f2a3fa24c2cf690e4e261c4c2877f1b9633924c1c84301523f6476348439086260c36e84708b371904318859aa2c32d145978ab51536071468c514599621e046a54983908602a4113845908e611c41ed80630dca3da471285d703d2185c3fb8983223628940fc80129307261c4a9801d1306183c4c25139878a209288cc255036d210e36b86d901521b4c34f8227238e3da471285d70fee1fec30b91190d761ac45128843130e00744c18dcb0f02339231ccebb0c713e0e36a86e108e1088611082c493f327e45504e458e8639144c94e3590da19b2705c3ed15bd350e56f8b3b0752357a545c261071d26367a58d432211089e05480e1044e14142ac8c6b1e961a7c25186ed070e0e241938321229204a42e887a5005603c412a9160844f02a40708a8b1ed230c422c86bb044e11cc2388061131a1bcc37089551e9e382c1c8913104ce2cb4348895f135246a459f4e0b870e06cc056498d9c1626346c34a5ba2de2cca4c6c22708e2382c239806300c202a461880e115163da46d28e351f0626341db838714b601ec1324a5b876e0e1c7b481b313d9263637286dd08b21aec17c88710d5e44e43189145129a260c4a9801d14b626328a2c01303f2096c879c6ad05893e0e93c92389c6b02a40708a8b1c31382e11380a91862466c23880e115163da422c86bb1c163e0c37b91e11e9e43cc71a85d71c4a1904009825b070e0e445968385220f2cfc5b5c7a716d6325a1c2c385168938d661884591ed211cc8f08f4f00c6018471a89ed18623d3c8838873227a020c8a2852f1ffd) (q (ReplayFast.packedGroup 6 0x114c2ef819f003228cc0a28061024a4684712861701c2116435d836d0b6e0f7443885a1095219dc35786e522851abe35780d10b522b1454a8a5715b5168643886fb241618c486b43dd803228cc0a28e6d0c2e116435d83dd0dfa1c1425687fb1a26168406843dd8d760f7443789fc87bb185c318801505c610e419a835707ba3eca2dbc0e1003a067c229812506da177c00c8a33028a017c7128e6d2342185c00d84590d76166c41c86dd0dee16dc0f18dad167920e6070801d033e114c09285df003228cc1b6806108e916de5698b5513f20e64574459b8c2e1aec3588f0d0b361b7437b915906b216da2cdcf0d0d76166a358c86d0c6210fc17380148b370cd48e683dd944e2b421b6c01b0032114c2ef8a3300be09a40a28e251cda1aec34f846706da166c36c86b124d620e493c83dc90733894625926f20fd1ac68d087fb18960ca41ac840c8b433c0c88189b32312222c8e1459b8c2e1aec30887030b3600541128b41167a3aec5af8ce4844b0b8c21c822505890db6233869f0036006422985df1466017c13481451c4a39b48d086170d761b4c375859b002a07a48d7927913b608d611a8acf16a22b9459385f7193d08d635989b311160c9c8de41e98dd61b4c173843f0f8e44a20cfc01d08a6177c090819f03d2389407082350c8e00543fb90870df61bf42328065078a0b74413883d044108d60cf85a1223e067c070801d08a604941b685df024207a423285a1104a0e0c22c8c310032031471286310c5e005468986bb0c2e034437d870503ee207c33286ad058a08d411b85b1020630a22d0c01d08a6067c71286b11e7620e404185a0907300543208b5681a32d145998b4b0e620342358c01d033e30c435d836d08ca20e41de8f3b2426185c5fa8b5d0d6120e6412819e8d63262c400461f9c1620c21b6c01d08a6177c0908843033d07a62348842833f470400e8453024a177c0908e250c2e116435d81e906da1ac4133819f0c3e119486780d10fb345a493c91248c3f1aec22c86b122360054070806508ea094437286af0c3e3d2c1c3419f82421ac488d801501c2067c1c1908f08ca1c140fb82e321e5067e35d845902421ac488d80150c2e099c0708e9100ca119438282e3243a067c317916901a1187e00d81e50c3d03465a28b331696034450f419f90de067a358c0e10d761a7c36c846900ca1ac47a5838704a21fec8ee46b1a43a187e30b861f15722d445a28a9f16961ccc65887811dd232dc57285f707720f644228b268c3f185c8a6899117ca101c83e846f87720f62203c831080e32c483543d984a249221b6c1e9003a114c09285df0242389430b80e108b21aec1b686fb08ca254c032839107b20e1a1b6c01d08a604940f486110bbe048471280e10d76119c23487030b36019400a82dd04420e448478839130907a600e8453024a38942ef861701c2116435d81e90fae1f1c3ec846f0da61b7436f836d0722187c1db88730d5e18bc603898f220d187e22985df0dba1f643e381210c3e018c1f0886d2415187e22985df0706389484788730c621ac400a436d88de1b7c36e86d30fb21f1c3eb81210c2e006c00c80e108b21aec1b683870c3e018c0f187fb064227b48c78335180e3534883c3ed15c935368c78801132626444ad8be51a36101c50f873922ad346e6218adc8c3f0194128859b00290db623a80631a9a020c02585a110da18bc332836d1ec610322d0c7fb0c9911be09080e108b21aec88b8391070644b468d846f1e960edc23288730c5e147488385a088df1aec22c839108de423c232861e88df185c237512d8fb21f1c00d84670dd6166c00a912983fa0b1288bc0e1167a0e1c88b8465225221cc895c62f22d1168657785a1160144a643691258b5216b4576511780ca094483ec0150c82472a30fc61f167a147483e910f95662cfc85cc3a915bd41f68838b2c8c3f21b4909861f12af0cf4559461f9002264c596895b167e1e9c28e422184a2088414b43d984a2446c00a41e9803a114c09285df0242389430b80e108b21aec0f483d90dba1b7c4ab861f07220edc35787fb131e2a7c57283ed067e452a4c7c6af131e3e0e1a183471519263e8a5880113262fe485c83ed0b422b5a30fc3870c3e100615884008c3f006c30f826492af0f6436f86dd003a114c2ef8e25024a07a409080e112ae166c00a87971f06018c27f898f07c13e0e1ec801d08a638942ef8121024a07a436e86df01c2255c2cd80150f2e0e0c032828d0d631ac41624957803607944ab806509fe35343cb87e31bf30ac41c34d4d803635324abc61f05c2100414b461f8c3e00521ecc01d08a6177c712812503d2048407083d912ae11940328f4b070e09441418df90029255e30b80e108b21aec380859b002a0b94200838707223d2c68d89f909fe1f8c3bf882d13622fe42d690b887b3007422985df1c4a04940f4812101c2116435d83d908ca1bdc03289570036079430f801504a20b8414b461f9bf20a0c1c343d98c3e007422985df1c4a04940f4861708b21aec38091cd07b20e4468d859b002a386c17287e30efe20b44d88bf9234a14744098b6b222d0f6635d81e9239a1c04090861701c23e0c03284ff0b36005417287e30efe067c1ec4f8385d637e400a8e9184a20e1a6fcc5210a5e1f8a30fc01d08a6177c712812503d2048430b801b08b2) (ReplayFast.packedGroup 6 0x1f6c4d389a91342222c4bf8be523aa101c417906b129e005416e822107223e524a7c9e9105e05b428685310a661ef43db862d053e1ccc4a78a21110d1f6e409880f24121f6c1d4920c8faf034400e850501c21b9c37586e90fae471c236801b08a23d0432f81fd0296049c00a80650f360b846be47d78d3e034400e85050dd2471c236801908a217840a5812700ca28144fc83c51d1a1f5c3e386471e61281634f91091e9a00ac0788db493f3007428286e9238e034423685e102961854032845100361bac2f180e10d7607f440386e10efe2cfc4278adf18fe2aca427c9a71342222c5f291bd23aa441c41747db956a31fc57046e18bc2049c37087db1afa0052403c86d05da423c21f843b03360dc23edc54908511b863ed82e124311b5621f819b08191ac65a08e0b1e4d197e3cc884b0fae14c2324c225242d191e128921887b300fc01d8590844b174c5e341e98dce07a2068c0d10fea089211ad08f0715089606887f1044a034400e85d10a0a038411a8b990c0228241ec84750df21b844238bc70c1e002e32188030015190e52992108c1f217c62f43d9803a08d43008d6f01a108d611280d1003a185c282823507b2282423984750dc2211c5134401887e201c21c43d9846a0894068801d0b9e185c28285e308b21aec2ac8adb08ea496437091412262464c1ce89b0846b0894068801d0b9e185c28286d50dda08d45068727144e11b211ac0d10dda1bbc36a8225003a173c30b85050bc6038430186310c6a197432f846d00ca497400a801b235a18448c989b117f208d468882df087e07f414382c4846b1bbc4fc4225803a0344373850503d31bcc23a40d1880208d4321801d03d20f64112860108b21aec32386170c1e03445a9460f8c2e16a487d8b1f164a183c591464788ce0f76892921284d317447a04225844a038400e85d103d22e641ec823516be09a428286bb07ba11d436e86f718ca2cf430b90fb0d6626cc445859b9f0620021eec01d03d20f64300846724261b4c0f486eb07b2038400e85d1173208d45af82690c2e1aec8e9822521f509a61e28bae846b007468381e8844b00740f4860117320f643238649109e386c00a879b208d07a620083d9003a174430b85050bc6038422c86bb07ba185402f815502a2055c0f48b570c862d7c11282670922444c8a0880f13422f942d48e7f1059089635d801b0d3e119c8e6838904d2089436c823506523c0c19a89b31362222c5fc880116a22d146658b4a846b2d0c8c54225a39a184459e8703232608944d88bf913ea46920f4c01d0a0a0f7430a815702a2055402f840107b2006c2e886170bc6038422c86bb0d62190c32281e908ea450436e86f703c63d042cd915924ce28120f4c3dd0d62100432183d916be0074282861502ae05440aa805f0036174430b80e10d761a7c37586d3071209a40f48235243920e62d68af08d632d5c1eec4010c2e00742f184590d7618cc31783dd0d6212448a08597160a2c1c3078b008d631aec00e85e30c5e18cc1ee91f90a0a180c032865f0cba0f6456d84010c2e038423391d11072424c35886d9172242d492f82df079210fa358c6bb212646b43818ebb19ca327c16e83350882497a1eec01d0a0a180c032865f0cb619741ec8adb0802178c07084590d760b843f1877f07ba20e4319862f0c6a185c8fc9141105a26c45fc822f10260e4435843dd87b22b6c00e865d0cb61414301806505c21f8c3cb846707b920e600e85050c0601942e880e1178d10061ec801d0b9e496456d8b5f16ad0f6600e85d10a0a03847a080a8833f09541c7401d803a114c0cf92770bae067c3f883d9080200742298125033e0384614808300fe2b44614845300321164519919b10721be437085df1a7649ea41cc07f107128ce61484530036006423384690106030c37786d51afe18442ef8a3300be09a417c91289aff34ec2ef4d4d86b60c8269dc86b1466051433b4c298c2e2b6c5af8a26980f1be45324b5f8c82191400a4adb8c6218d400a43d9833e1fc41ec4a959316006c0f286ff08ca26121ecc3d9003a114c7128401024a067c54a808315a31fd43264a958c2e00543208a278fe62d0422c86bb232626cc4d88cfd17f22cfc51382672262456a513c46714c927f6583859915011b8e1db835b131d0f6600e84531c4a18c400a812501c2067c3f8862f0bbe0484200861708b21aec1ec89fd0df21bbc3718267226246b489d919293fb114c7128631002a1fc42ef812108b227e43f9927a93f3006c36a84690c2207f403289db84a20b144a9c28d070d0f6630b84590d7621ac4c583d90dc60d941718d3b12a5263e1c382b108750f664c5801b00320f641db89ed070e0a140f143d99316185c00d81e50fe6262c22c86bb0dfe254c232839107b1262e34f8469130b423c1ecc3d900c92116173843e908735fc51944018802067c379883d8fea2992200c19f10ce207c00e819f0802114c31a86f30dce20e68ce85de8b6f16dc382c5950d5f166453945b795d616bc53a4401803a18d43188015033e219c22985df0242100407092590db61b9c31786f308b21aec1c38391165a2c0c2ca8af316d62be20cfc01d08a6067c2eb45a187921684193832102360d6401545a19cda405a1b6d0910cdd067e00e84530032067c1b685df1c4a39b441243dd8c5e46ba1b6d1c1003a)))) (q (q (ReplayFast.packedGroup 6 0x77c0eb8065099e0f620f4c0a90bb60484375801d0d761aac4cf80d1070e067e1f180e1967e038459e8b5d1002264c4cd8bf911222b7c5598f7716e9038659e8b4116ba20044c9899113362fe45f28891105e2b7c6078ab31f2e436459c8b751dfe47ea068c29107c102a605487fd0dd600742ff908f0c06019435581d503be267c403838d07fa04a42e9895501a2115a054c6bb003a17fc30180a900c90346245803081531aac0dc81df15662cf48878d18803b002c3f9800b0fee0072018c015024e178200ec01d006218046c3800a8063002c068801d00620384054819f0a0a114c2f0814b2012006409587fb02de178c22c86bb233611d47ff84ad0dba1b9433a849110e22f44204840c81c300c400e8505001603442f184590d760f6c23a86dd0ff63ffc8fc860300ca485c2488267101e269c67e8597191d00c600586d30db21b5c34f80d1003a14142f186bb238e11b400c85e1029600c43fd80e0833f1ab45b440e1972247442d082268063019400c92170ff647e48e880e113da00c48a640e1a4be45b4018c99317f214746659220801700c43f882170062183c068801d0a0a067c23a84730df207a41ed85e10c02181c00c80e10256020492e800a81c300740188217083a2e62018c01d042e18045cd819f07b6007428280d1042e1804303803101c2478c5ab40e1833e0f6c00e850508e6034410b85e11732466c01880e1078a485c093859f0dfa1844298801505ba08822cfc19f07b60074282847301a2085c2f0812717320f148cd803101c220843e38646842f085c3f8859f003a14140cf821703d211cc00c919b07b603442f184590d763ffc2f08603025602040b7925d0cea21ac8a08b3f1d7649f4117459f803a14140cf8475042e1be40f4847323360f6c01880d10bc6038422c86bb1ffe1784301812700ca485c3088531002a167c43586e31529167e8bf9140842f067c00e850508e6006423a84ad23360f6c06885e30d763ffc2f08603042e1fe42da9009025605bc33a885923f22cf4849925f11ba269c44588010b3e10322dac0e1003a14140cf847301a23ffc01882170ff2180c03283db0bc200648cd85e308b21aec09392170cbe1bf42da80650dc23d2c0ec91148dc347e4248910d247e497c1d489a28cbf197c42a80150f36212a10bc01d0a0a067c23980d11ffe180c1ed85e1003211d4256919b0062178c10b90090256478c0b786750dc21bf44388c5908191b8635d86f710da089c59e4217842e1ff21cecae507522ae210bc01d0a0a067c1ed847301a23ffc3018065242e44c42f0812708ea466c01885e301c2116435d8591042e2cf437e8611073a14c44c9801510020b7411083bf211e2d7210bc5e113ca006c35d86f703fa2cf459686e10f8e2fcc076898d167e45448a6419f803a20dc300819f23b6119c41e8216906f085c3f8801d0a0a03440cf91db08a6119c10b81e90032178c2f0814b02561854040816f24ba20dc4359068906f2d0459f89f51d7626845f287db95be335456447d7900641a2334c3f31bd5085e0cf91db08ce085c3fc8557a2d24742254cbfb19cd089e11391f8842f067c8ed845301a2007422885e1042e1ff2113d093216a497a10bc14b201216420cfc2170fe2007407082271732428c070801d044e2e645e385d3042e155c11384a9094600745cc83c501a214140708837070e14c4128819e8aaf089c00e8b99042e18043eb80d10a0a03848e3846d0aae11442f08127078a20dc323c647070d089e10b87d701a2007428280e10d7619a425484670de21fe411387db130a213c30a49858c06192403247db8bc61f6c5ab908f0c06019442c8edf070e0dc4141843a8fb747e459e925f237a264c5fc8c7f241119a610b87d70d3e034400e85050bc6038435d91c708da1c0c00c85e10296019430a87f90cd21b567a591148cd319a442c908f05d21b52334cc5b167a498c59e91f924be20041d48bfc842f1f5c34f80d1003a141407082170dde1bb451f91c7003211442f0814b024e019490b898b0cd20f144018e8c8cd3052c00c80c50c22019402585e30d7618543fa91030fb6423c4c280150a6214cc33480fb08024474163913513b61ef43df8ebb236d276e4bd8bf919962bcc2ca8b0493173d2c05647db8c22006c0fe8019018a1f6c29889db00291f6e02585e30cd203ec89a87db044b3ad44d042178fae1a7c068801d0a0a038410b8b990c0e18041e28e8d10ea26144c584a3095219243088225033f119c664819f0de2119c34f83d91ece44624c5d1c708da155c90b84510c22178429881270029085e00e850501c2085c032884f82423d0210bc7d701a200740708217094612a43248611109e08961128530909f038400e87d7042e119c32482270de2017c34f80d10a0a178c35d8cc9109e47e46828985033f262c093819f00f1262e8e48eb2909f1bc423386bb07b22cfc5a082551d760e1c1c8908f109e204a10bc01d0a0a017c30a87d701a2178c07086bb238e11b43819217003211443088bc7140a049c4c5821723a247e462d925f0fb60d3c670421781c20074068850500be18548e3846d0fae1c0c90b8611178e049c4c5801908a2281432885e30b76160410b498b88a2017c282908f13160ba400a85310cce253e334843e842f1c0c35d82170fb6253c4d38ebb111647524a7c6110d76) (q (ReplayFast.packedGroup 6 0xd1c47f8ea91d56264c4838bf907e637fc4f183a30b42225c2fd819e80171a6c00545a194aa28744f18b390e7e0c0c7548b791d56225a2abd14d1326222c5fc8ac91566155c59c459d8b5a2aa22abc3f3239d05d61cf8c7881c300e434e80e10eba37c40ba81211e9645242ce4175807203846f8875f0eba05d43788b3d02421cbc35d914d13222f942d085cf0aae2d022e7d08f0b3916862f18491229a264c5fc880f234905d659e81210d7605d484785b50b3b177c392838c82eb1cbc5ae81750b3a43ec763459d8e5e2d740ba880113222f942abc61f05f3185c76341758bc6067c40040e182ea038401c869d0d361aec17c86f10b3a155c59e459d8b3a1de403084fd0a123da44f6459d876e0a241ee8f7507fe0ff40ff911912aa201c00a45578e5e155c3bc84fd0a122cfc5a08ebb0bae185c2038ce5136235145b1455780c642cc1df8289066a0e1c1f18b4110022f9c10b42f982ea038401c869d0d361c0c17c877909fa14243ec8b3c85f3018c02f90b3077e0a24884835d1eea00aa10bcebb105d05d607080390d76085c17c86f1168205d41ee877909fa14242eb8617232626cc445914d16790f761dc8b8086db13f428485d685f320e459e421781c21aec17c821716962d445a2839d1abd085e5ae880111162d04705821685f3269c4d0888b17ca475475d882f24a60b12070c0390d3a1cbc35d87530dd61ba43b387750f961f3c07082f907ba18bc2ab42f9a11e04842ed85e302a2110c19a91e9033f264c5fc880f167d038635d819f01c244247a680c106e5038630b872f01c20b146e68801181a264c5aa8ae91f962af2162d10716a5067e090819f2292176a0cfc6bb033e04842ed8121174d02a600982648073007401c80a90d56167c16282f90b1a0db45cc8ecb078e01942698f6924d90db6148917b0c923b2a17cc6eb0f8e267c39442c58b3a207a054cb41167a00e400e86ab0b3e06e41b686bb015207440ed8b99103e447c4128391078e0194162884124762e8a162c84b099e19844e840a980720074355859f06da3aec30886bb0e06267c05481d503622e6440f911f104a21941e38dcd05f20194400854b1322142c5f284cb1fca0b12054c6ab0b3e267c0f08291104a3a347ba860110ea25544cf81e105223dd440380a907fe0ff400a436d86da2cf2162c38f058a049c009436d80723cec1b6459f9862077c5cc40a983c20a447ed4039807202a42cf8f010b4245d40bf8fea8b433c0492e84db0b9e134c8ef91f08b3f007405480390d5616342d0926d0b3e134c26c826103aa1ca476380650f5245d479245a1825218545d185e122f645d426984d900ca1684008459f803a25542c6c4db08ae1c9c296925c807300e45a041e9989220ba01cc59f015207a430b919313622fe459e80a9003a1aac0ee870303ae077c41b80390252037c18f80af0b1a1ff201cc01d0baa037c2ef80391e95175600e81210baa019428584a70a96115c78b48378bc6174424880df198a46920f4c59f003a1aac05481dd0e06075c0ef8837025207a45d14837906e176c2eb812100ca00e626784f7007e00e4258483783d2174c2488b5707b2197e24084568b3f197c378801d109e2cf441b86ab03a216d45d185db0bae04840938065099e132c1ec807b0b3d213e59e912b2249212e2ed85d70242133c03248419a3225ca41bc1db0d5518560948ba3178e0e242f0849102ae13ec30a465f8d7602a40ba801d0cbe1aac4cf89830c2e1aac4cf9193136a25fc0ba8ebb0c2220dc0f081b1071e0e1c09085d10baa0344847850b0a66148400982c5058e3a0a32fc6bb015205d400e865f024e1aac4cf838e82eb3aec0ba8b3c8cbf1e6c35d80a9106e267c1c3838f029203440328b3d072207840d8899f0e06184432f8013058a10cc2188841167d2116248867090831aec8a6899317f2204c8ec85e30ce22c8232fc01d0cbd20de4cf8ebb05222cf40ba8386900f2dcc03e479b803a1aaa370cbf91abd1ab61dc8d4f2231197e2a084cb0a16449c248848516ad05d61f19191105d02a65a080a9095a122c0ba865f0dc2191a32fc17501521ba4375801d0d76197c35581d70d5a1b8632287fc8d5b12b4245801514751a7e1ac90ec8cbf12b424589dd17161ca4395877f0baa197c0bf838e8cbf185c0098011147249cc4a64175815212b424586eb003a05d432381270cbe1aac0ef81d70bb6178415184d309b63d0430a89870b4305ec2d0465f891612b432381270bb6178426986ab133e197c03281570719197e148838c8c8f0044759417581521ba400e81750d56077c76385b5892244922d0c155015d05d605486e902ea45a22cfc013002a2102247c4911d8d05d637486eb003a27742458b8b0e52123c2c8817521e912b63c98e50892317fc907448b89b21e4439340a98dd202a48d7446d87fa2112054c0a90dd218bc1ee441d83be1aaa204caf10b662c82054c0a90dd20f721b6c6e92249089e26a80148443018c80641e98bc213ec7a580df87120e3415d826481531ff40f480a90dd208842ed812724f23e945d180df0b2108860cd836c83d302a437486eb003a1aec0f48ba30d56175c2ed81210442077c0eb8065099e2552110c99f01a20e1c1f18b3d1b9a200444591ad042f2b7c5598a55143a278c09e8b3e83d302a45d1801d24f2176c09081e90d56) (ReplayFast.packedGroup 6 0x6f459e4a058e9e381a4fcc7391671095e24580130f2648b20e6c1cd04ae0a5a4fac3630336110a4f9c3d9017a3f424f6cac911ba2b7a4f4c5ad15dd27962698f4e93bb055403249858c2a40fc0084701a0a201920dec1bd0dee20e2316cdb9104515ee2bd83168c4304a430a8c01071e191412f80108bbb0fbc2ee457d91f204f20dec1bd16790d5626d865e8117423c3e440898112022c20d41bd837a00e4380862115322cb431683550a9a252c8084355967e1aec1aa8adf202226148b1435586aa3ebc52b899313222b244ad8bf911ee2f9441883e30f920e447a5881110262acc52081c50afa1a524d1cdb9104926162d8862f134525ce2fe8e8692e3165c522490f9e961f261c483870242260a310c1bd0c4218b648790108c43248401c81bd0e021aec54c8b3f0c42404430b87c915be0d5431647c993222f944c98bf90aa2252c43689850efe1f243c88793105e3fac1f18193087e3adc339494b8eae00744b9462d932223fc5f2899317f2256c32889e3143a295438387ad0d7616ec20a8f9713b6458c2c08e0b105e303c4b880711ad218b43f589dd129525c64c888ff17ca264c4ad80870f163aa44b887eb13bb175444c49db8e9e0eac40849d18b5229324d1c55110da261487e86750f221e4c0c98a34931b13d434849858aa221b4422875900b5211603281991089260e12c806492e71d5c26985ff0a1525364cd889113262fe41d68f9f1025248601c8b2c921f18044308fa290ab134c28542d185a23e02427c3b119251e9e1428fc68bbb3e5c78341bd837a2ce22eac4610e9a1a420dec0390e021aec54c8b2d037a17742ea8b3f109e31944188adf1366222c7d745dd8d76264c31045d592b62fe43d385771a0106f659691310d7616ec3108993037a2cfc8988b2d0c42264c4c88be511fe266c4488c6515be213c840882f0f120d544ad8ef50bba165c2ea45dd992a303c4f18a1d14aa287c349845d171221fc09788a7184217722eac82f0f12303c50e8a550b761cbc2ee85d4909f31947054621868e20020dec7390c2e278c50e8a5512b62fe44b38f730f4e340464b827b037a178c2788143113e016444b88e7125a1f2c5dc87210f123aac126862107322c8456f85511c691f2e28a8e9a8f8f256c5fc8fb08dc3066c5f9469d877a209a2eeceff0c42106459083910c0232620b7c16f028a06722eac5a9010d16862a890fc8afb15f418d437793620ddc370459b890200fa20ec063216510262a78064807300e45a040e18b36177201ccb3d0016038420e875b0d56102401c85a103a2076c82f8b9909a63b2c40f915d10ea134c03281491732243a2d0c00b01c210743ad86ab081200e435d85a10baa0f342eec1df17323b2a2eac719230116863ad85a1072217742cdc2910eb6075c6dc84d320bd107620e8b3c884f49e4593441d881200e4070800b0d76109c20e81dd19e60abc3b783d50b360d5c7a345a1904a3a343008874883b109c204803901c2002c35d841d055e1a741ea85a115921f2c40045a1866a0ca46df459b9d76465c4d9888b1002461c19a8328883b3aec20e882507220f34918859a883b10745cc442788123aec01c80e10d76109c37885a118c6219489245a196ba33748cb44279d761aec8a685d5159100e620480e100721d6c157876f0d3a048430383c71d1a16847a68c0314be109c8c6887508221c0e31a85da8b43038401c82af0c0e0484204875b0d7616843788b3d0e0626cc44587c68e0732148c945a181c200e41578607024210243ad86bb0b422cf234dc96b136916866e58ebb190a3392204cb3d01c2168437484088b431d943008bd481c303845a0458d9e8617f42fd88968aaf18bc2c8441f8732431a070c0e11679067e2cb8b0481c3155c070819f00161aec20f86f10b422b242c688011b7e002c35d8801066a3e0c34d869d0eba3d1a34dc6ab0d36077c0eb84d920bd0ca606083288d371aac92e81df09a643b22c6c5a1167e26445f285d524aa146c415877f132223fc5f28993120e2fe41818dff0b1a1cbc6f8880f025e2cec3c28a99068e17ec7548e268b1b0c0c4c888ff1326241c445858d0d561ca4393869b03be075c1228c1509a60e441bf807b00ca041405f80af0646032419a8dde8b432b243e58801068e2a6220fc55701c2067c00586bb0e06077442787cf0122077472686ab083e200419a8a2c883f1d74397899313222fe45f2880f1f0a178c92a8adf0c2e168420f484f9ac22cfc3e78ebb0f96200419a8b7913622fe4648455781c2067c2ab86f123ad21062cb91b88f9f16b456045578aae038435d87cf08161f1c1f98ab3167e264c5fc888b073e3f3c41bc72f0d351f3e0708ac88aaf03840cf85570d761bc456487c70f973aec2ea47c79002173e2d685b5867a2aa22abc6bb0aae47120cfcb41167a002c2e7819f0ea61aac0ef80e103ae1ba437586bb12420d1c56483f320be134c03284db23d626cc41788310efe185c39492230b6a176a2e7c5cf16791a6e48489b306f220bc1228cf08b9f03840cf87530dd6002c35d85ce8c930e7c17e83788bab0fcc5f445cfa29a26445f28ac916f21dfc4f9419f96822cfc07086e90dd61aec0cf45a18f4a176a0cfcb3d033e2004155c3471241067e4c9888b17f22b2459c830307e6067c1558810833f2ce44c88be516f2287452a83031532))) (q (ReplayFast.packedGroup 6 0x47fc57f834b0af933ce5d786f319e32bc43fa859516052be657c87f523c922b643386f30dea012c1b3819b020219d47b1817b115900f60d8803c99c31fd45d74cc9a2622b2459c8cc9167d33763ad881e8fb71dbc3ed4cc9965a2c0c578873908be0c0c1404cc58a9e0f2219cc339157132660ed829694271cd444b4405816e284a201c403080a191a649c5f72029324618183991f0a0f9487141a1828a0682642c34315c131b676585db052226360a4806489e313c44c647239be21c8c3018c6c98f31d7c24882a30bad31b608d85d898c713644d24c5f99ce497a563c9df14a22cc456381a915b9316e7b18c2982e205ec0804c25a3da203c409900b0e860e64571492b92560b62606c35723cd300659d8b2d01e61d0c4074be985d210e25d7cbaf16792f561cc8bf9120e3e141bc872f1cf92f46181892e977b0d4c4e44bb9833219ca5dbc3630881049626d8124975f00e43fc916296f703048aa4a4381b600ea509c0b3142500e601c8b40837b057c0c54039807206f4596492b925623c24f9c601081d27565bf8607172e208a0decb3d037a454a452c5b114d921562d885a914f11bee80085550a461c9a2c4c2591ee9128e302908d104106f60de8b3c84630ae40da82008427379c6fe41bd807206f437e86fb094608c48088363008a1804432819b0ce2084c31a8f6284632cf40de85891d7608c435d8adf15660d3c400899117ca38622c4c58916791f6e302881e8b1308c425186bb0b7622941c887db037a215443a8589103e128a42ac8a5072208c425186bb0b7621543edcb970fb5215601c81bd0df622941c885890462128c35d85bb003a215484687db94aa287456f8ab323fe2b241a782fd100214ec4c98991016e23dc4838be519aa1f6c41848a58b12128c0de88a510ea208a452c5890462128c35d87a9032e229456f8ab323fe2b241a7839305fa200429d89930162241c5218158928b165c55548a580be1b5476347db981e22923d4cb7f1049162611884a30d762e6430387a9078a16244d9888b10022b7c1a78ab28b1316243ed47a9837a128c30088750c0e35c216ec763010a0b74832872b0a521ea22c4c77f15be2acc8328ac9069e09141c982fd13a90d5649588ce84632cf42518039037a1bec37e8355079a255c4a289f3104a348c5ab8357064208c40ec80650a06141c27e84b10b12175a4a2c4a306aa00e40de86fd06ae30944f98357039e315c1e688250ec22dfc3b18b7b017e468426d894496f704846c2870093e70d5c1e692411731255e4328caa86ab0d548b144cb8996133c249492186ba03040cb8d8890ab152c42a44ed904a45540608b7e86ab128c01c81bd0df61bf41aa84a3037a21d435d84ed094e3aec490840f0c2e42846724921894e3aec3028b991b722084144918713222f9410b919707c63d52276c4a3037a21d401c86fb0dfa0d7402284ed094e103c40f88230c8a348c1e18db903422ec48d0810289db0d743028b991b724902253d0591e6d0d5635d862f0c02176c93c83db094e36ac276862f0c02176c93c835509a636e44d1876316fe1e9408f8327039e0f62253c62f0c02176c93c84a709da2cea310c1d900c913b675d84bb09da3d4c4b589b5105e465c1f18f55186204845db44ed95c236546748216894f0d7431786010bb649e42698db913e61e948aa44a39682450c4908039037a1bf425386fb167a2cfc59d874309da458c35d862f09462acc8538b3f1676264c4c88bf917ca203c7e7882d141620c42f18ac90efe3df41f18620894718bc59f8b3b0d760d5c2d88a7d0336128c65b882d0bc626d4337897f0a661eda276d163167e2cec3a186bb09da200419a89570b02185c59f8b3b0d7616c453e819b008a040406e84a316f626c44da8bf912fe203c3db85e3173714cc3374b7b943a295432885bb1f1a20bc5bc83e302da2b2404383b70a1a2dec5dc8fea894701140cd810101ba1dfc75d819b008a040c08080bd0182128c4e381cf1736402460085db1fd6494424844ed8b022cfc59d874313c6287452a86510d7616ec4c9899913222fe44bf8be511fe203c408851109da1e144158bbd010e2ebc55944ed82861ee43db882f04ee0a7c2768fd4977b0d5c59f8b3b0e86264c5fc88110722203c2f186bb133225fc28885810c2e287452a86510b763aec3c2925b010e176c0ad8feb22a62ee6171819b008a040c21c83fd16c12e7e0f990dc8c433704310895489470d5426d84a3173e1cb25d7c16b174f0cf46454b9b977a13646364b9184c206da253c4a722852dce2d48b24894f2cf425386d58c5e458a253c1bd00722cf435d84a716762cb459f8ab321d22b7a253c1bd10e200e459e86fb0dfa2cec5968b3f15be2e442f19163094e2e8c5b985db16d2048436a4b91868633020a6c14d029e0c8a253c6710cda129c2ab8f3d0bb5128e25183db23c527ce0ec835513e63d1c00b90a91cbe49447c94b898b6229ea5b9c1d9039e12444258ba312a92da62ff854b0cd92d8e43188270886065461045b98b722bea0dec1bd16812d7e0bf8e58963f0aec1c44adb85fa22c2568c2e70f2640ba54ac2931e8d295e0cd909494a725944ac4a4d8292176a520c62f234528ee84783fd087d28ce4ad88f71c1a24ba516c0170055289e1ab81d9047128361c9834f082d282656182fd1555252e2a7894a837b) (q (ReplayFast.packedGroup 6 0x199456847238c6a1c8a371c3fd0dc5289e436904091530bf475f47cb8ac222a23e3c2e9144d1bee3b690528cd30bf4917456b8aa2406226bc3750cd1129e27387ca89170c2c8a3441f8106135a1b6c4e71d3500b6432802c85bb114c7904253852a15aa0e6c3631fe5061e3ad86a481e71d4c245400b81e61f1c3fa8a6506da107c3f880f30016061c25382531efe0d845d58b991036205c1918321017a0a140e98b8b0e5201ec82e41878fe203cc1b6841f0016061c0e68b6a830f34143f880f306da37a45d0866922ee26e4448818684a71d6c07086a4839b07343ad86a30d4a11ac0ed8b9918d907361b480451b5e37a45d586050c0e2e6440d881705ba073437d825309720f6c395436d8fea03cc1b6885d10892eae2eb90011a1529360d18a108c8713f43bb440f83be1a921b6c0f3081e18041b68bb2881f03cc20780f3001618143038643055e313a321c41f0fe2002c56a857d1c023844321441f81e6216c20f86011956207c5268c20940731ac56b441f81e6107c42d87f100162b545018bd50fea2c845d58de097ab18143038b99184220841468a70975736bc5a14ad58fea3dfa538c7e71b2e154a501c85b081d22263ed8765189d03ce3fa80f2828f1ac40ee8243047e0b8c10040f3801603cc0a3835b108a21ac40448378ace3282358c1d71e91051e079800b108a37f48fb8b03001637f441b800b1bfa1fc45d5840b156629f41cf83f3025702d419d888881e72cfc5648adf0016051c079812b0fe21ac46798db516820fcc59d8a9906063f4c489891117aa2f9466f46b18fe2002c4338e070afa457c2d1c6b115ae29c42d18ad48d6336d46688a0317fe224c18186b097ff0f9c1cc8915134e26cc20b8f85105e0b1c3978bfe8afb0d84404412b82561fc407981471c1a2b2456f800b23e6102c4f18a1d14aa2acc5a08d6923fe007c19b8a7d0afa04f41b480c911f2017418a81b901621a9407e81971be138365648adf02561fc4679cb4116722cec75d8733205904ae079814700161fc4703840b1592278c50e8a5515be2acc5a091f307ca33cc19b813d0afa29f447c80c9062a02c40958e0c9c230da44044c6b8b3229c2095c86710120da402580fb032e06443ba812b0d4600648e38c6b0bad38362ed85e10922471c3b486a29ad30f9c6b44e0790ce154440486750cda31740cb849117821dd414587e681e71fc40794db586be41ba6c2d1c70d45326e92c8c150e55051e0a38b3e97e7219c4048bf318b9051e3fa81468afb0c0c19b8c9a828f051c2be8db51b0937f64358e009b6b21ac00587f110122d041ad836523ad36165968ac91b0a36b66b78b029b0b15f40a3800b1b0a2cec56f87431f0a26ac4488fd315320da402288091b2a36ae333901b097136562eb85db07b6440c0228c730cd612e26c2c57d16762b7c5818a7d0e860e6440889a7112632726b4c39905fa33ca64ec30306823272685c3db095e115429284928afb051c4338d690afa407c1b387f50e0b1c14581457d8fea15f45644ba1958620de2cc8a6e8afb35a419a8b2d15be2c0c1f283030ab620dc5d08a7d06c20da42be841c906f0e64480889317f224bc68587f1168220dc4084d7f9602166453d4bf390ce15445f9866d01ee407262ec8670aa219d4336815109220674040807f18ba1f9c3f287590f5535a60a388671ad130064338808883b1fc45a041478fe2051c59f8c0113422f943fa841d168135f6459813c993704f44498c9a99e70d3405a8c1f983e04f20a3c147164103ce0798d7e828f051c59f8b4101e647fc4f689a117ca30747684147828e35f44348d68828f21a4679402b8156051c0154d7f95922cfc5a09111193e2b7a6bec36522b1341e2848d069ad3002c4044d078a021f9a679c00b06b62022678c3cb1e3133869038aaa980f2ac45448d27154d002e5d787f1001527ce74687db1b71002e5d7800b13e6301c42e8601176732ac40f829517660f5c0a78670976732ac3008bb31279301e5d787f5175e301c4f9915896d72d0c6f149f3975e002c1b68ce1108b2c842c98b0286db21743008cab103e0db46dc47c790ba27ca37fc41f10be0d6c84d441f90b630fc5cc8f98883b444492a400b975e1fc400543a185ae3062005c00b15662d045648cf3175e007c37c8cf0801733cc5a08b3b175e107459c8d0700162ebc5648cf316762d0459f841d16723aec3998a55143a278c35d8b2d2262107c37c835f15e21f1c22f897b13622dac5b68ed70f6e050c1d085351bee20ba20fcbaf159233cc59d8b41167e107459c8ebb1a0e1ccc35d86ff1532107c4228ade9a0f2cfc3998b211f6a26845f28fd71da110766798baf1ad2341c005c00b0839341e5d78ed1175e33cc5648d691a0e1be46b7c59515e1341e59f8b3b165a1d0c37f8a991a0e3f2456f4d69975e2c846b485a71c0535a65648b4107e633cc59f8c0113422f94670917684a7024c12980851f41358604092469a8b14243be441d8dda2014401841d0922175c3368ca98a3e13dc0614b6185160a34193484590d60d6c5b488450792017c8108321051610ec22189970336064c0158b61003232a269dcb070b2a2bd2688d063101d341e435835b16d221141e4832103a60a14149828b17161ca4395843b0886255416184d903260042682c7f11c2115f65598a55143a278c54c8ac915be) (ReplayFast.packedGroup 6 0x3d0c7a4801902522c7c5e3838f07c2018424884df07053d267a4825b070e0e3c67981211bfe1a927a1c08304be3cc41608f43185e3d227a1cf431a813d2670e846700f53d0e6798a248c1f1bb43ed8cab03fe3fac31886150c1e03423edc6010fb5183e30788471fd61f2431884d924b63adc129861524d937d626c8df50c063c3424840d181a23d247a6846708d61a847a1807c9e9b3f6c3544f499fb61a92068cf490d521a8c6f080d09e93119c235807d19e61a947a1d1190ef133ce4cf8cf301a132ae0938caa9e3f1bb474180451c220da442e8f1f00fe3d8c332861501ce3ee278fd0bd040207446a78f1f04850e0e1c185de815b0e241c3812102521e9c0564f3d8722351e6a388309e63097c6154bcd9bb22f32793c1211bfd262e149898a82e305c433a495392a60bc2792cf410bb53c861af8808979b37fc1c3418d96162aec0958a8481c718540718181031a2f3278cc2b50fc928e653685991555254e1418952946b3fa47fe90c121a228d47c78a3885bf0b7c51d4f1786ce066c7b14f0d84b237c439546af8d5e2baa783c85d13a93c0647a805c8fb721743ed88229dbf3acc35184fd00c93b5e1b390b09beb3df45d1926d1bea1762768c7c91e82094c2e9872a9d7f077c4c54eb789b63df42488253242d3ad677f84189d671aa414986a28e07049c38140318062049c30a8a8b00f100c603f8081006132ae5e384910e052e3e42e86011956128c84685030cd929465a78743166d18e631c880e93cf279c5108a59171d28664ef8a1914a22e3a74dc5090ef13a1e1008240903b217c40e4e838fea211273fc121163f2c7c1c64e7d8fce1f7415b82f09cdb169c2d58a729cbf12dc25a84ff0aa939661978ddf246539462b783149c9b395c85e483395be2cb475d88331c3726d44bf8b3916762a643988d269c330cdc19f8a8899170cdc64540c782a6031a419ce0b1065383665c861e9c030adc1204dff852a0f8223ac50708e927564ea84a2926f24dc417491d923a204a40ec81d185937de423808a9beb04846f84de9860e21fa419cebb1065378e3b38d289bc3018402f87789bab075c5c84db580be077c5e04d7d9e96019409080de997b0d846ac48478eba134c92c925d197a211c26485e1025249b26accf4b1e9a0c8c0ef80c100c92e961e18c31055e1dbc3b881210e02300c52f825b174a10422cfc75b0b3e355e355801d0d490fa61f482cf083533ce090838e99933a343edc7db211930062ad8b7c8947128c40f403189b600c2110c2211a892b463bf8dc08c670bec1f683371af9168e17d901284271bb4404400b801618d4318821306b621ac31986170b463fac5818b41165a2cfc59d874324aa26c45fc8599102229f41c8819b1297110c15a843c8b47084c00586350c620d6c43585a31fd6252c66486bb1801252e173879315a2110c1e4894b1ab9095e12b8ac88b471bcc66e4257801618cc31886171566095c6ab8adf16822cfc1f38c9f204620c42f1872f137222442d18b3b19e6049492e84d3147e07747e98a988b47355c56f800b0c662d0430b8b3f20461cbc31a86311fd6219c3738c550afa168a6abc85d13e53376433855110123cfc7af46ff86be1bbc83742579566002c319861716062b7c5a0855b04ae2cfc300885d1e6e44c46354257965a002c3198b411606156c31a86311fd629544f18a1d0c2e327c81185e30bf617f439787430e721d3c44b8b3b1672095c092807b012e38f437f4cd18ab631ae1818dd498cb0d5c83748898de241ba421c243047e0acc10046ff959237d492a4213a42a37a437f417390da0b9c3a987930fbd00be6358173042600bc564460f8c02217466e402f8c6618c431a802f160635bc5a0886b1ab2007c1b2c3651aad00be3f586330c62185c185860f0c022174655881f07220a5468a83d7029e210c5a08adf22ce007c4d988f9005e29f46d790d6908722247d191308c1f1fac31986310c6a185c4f18a551fd62d0456f8b3f053247fc64f9023106217ec2fe89b117f2241c6ff8649113e239c751422990ce1bcc404855118aa1f9c3528013051608a40f0421398d605cc31986350c2e2c0c5648b410ab60bf46f388b1136225648b3886b04262cfc30092151bd2183c6328957165a2ce459d8295127a320432185070a06210c57842139606156c1098cd11b47166453e421395920e7c5a082fd116226846f389b114aa278c50e8b3b1f9e084c409884f1c6620c427a87831bed1bd637a8e109af326cc5bec2fb1165210e318867716fa10b440486f914ae177c2498019108535a61b588089ab333443798d0b8aa2368c682c0471ebd33466fe819b06ce31cc37a804b1ec5315643386f30aa231520b9cc6b02e6378a650cc731efd31d66d78af082e71fc47bf830b02e62d0a639c3671d8505ce53280450df23714326817d02e631ca444c85b0dce2222636c5030aa931ae0058b3c987f0ba40ed81cc97ff0a443534bd5832219c25d9c897113621dc46680b3062a0c641a581ca86ef1ccc1bb4bab8e623eaa095c2fb0255207640e8d589743157485247cb86021f2a527c861187e345c7cc409590ca025463a893c811b023452744079052101a4c2c12913092676796899c94af198c52b48ad915a37f24c7c3fd131d2e4e0aa90ba903b20746bc486990d2407a5c5c261172500ce185803295a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xedc1ad86e3216e084c22183230f4e00c60cd802b0719007674180ad10d636b400e83ff07fa3fac31885450cea066c0b7401d9d0602b44358dad06ca207405480310ee6024c31886351fd60344071801d100a263c84785ff0a1619dc2658a5681c721ac1b28dfd1a0903462a58663211e0b7c73f8064812702b4741886b1b5a207405480310ee6184430a8b69211e3c941c381270242024c03286ad08de25541138fea806302b4741881d006203443188feb04be30bc073838f1aaa3b5c0b740d19d0636b4056886b16d2022a054ce83015a21ac6d683650dda37f40238df7018e18c431a8f5f0a96198c847843f070e0ac414180a8818f21ac376836516d2423c7928f4d070e0484233899f00ca0f7451f40ad9d0636b405688670de6154440480d1018e33742be863118b90346079863502e1031e0638e831b5a02b4379886710123cec2a880d117e618c431a8f5f01c61bcc6d78233146a1f943f382bd1799034637988671c0e18c431a82290ed21dd424881211882053c1c440c79d0636b405686f310ce154406880c717e618d4079ceed1e321042063c6f31c0e18d406340d19d0636b405686f310ce202479d85510062031c5f986311ebe0344071cd6901ee31042ff826881a31bcc6d78233146a1e4c3f240c781e61d4c11440ad818e034405683e301c606345a08b2d1d76085c70d8ade831b031c05680e31b5a3a0c3ed81e51bc206347a587791d7e0a247ba418d9d0636b406380d1015a038c0f2872f0fb62d0459f86ed07c6138c2ff854b08d613f438184af082211dc04184930bae111430b818c83cb1bb41c0418d842e26cc4d8889312822fe46a3880f02860bda071ce831e0e038c0c681e51e961df402f8589131507962ff84d31b4a3bb420882bb0e59038e423818d0ebe1244380825f0e4a369420840ad81a2031c74181e5015a0e441e18f4b077e2cfc07182252351038e2ff8b3f09a63da417c872f1682382c07188110c2e26844258be512aa2b4441742f989a63da44f2812512a9079606880c71d0636b437687db03ca2cfc1c083830a9611ac25c804705f22d021c1cf4b17021de21c0c6a50d46075c0ef846b1af90be63768e83197a018427185ff0a9611ac76f86a3095e175c39784771a1e185c2228ebb105a26c45fc8811101e050c4d9894111260bde4f18a1d14aa2c0c56f8a990ab60eac84085871bda226a0f2c847121d03467418dad01a20bdc0b7418da2ea45ec20884910c6a3b1a068c0c71d0636b4068818d16821be41af880910ba1bfc3b982671c16085c4d88bf92352203c1c885e3225e0e2484b81d9025225546be84650a96133c285418d9d061be41af880910ba0344487803100c617fc2698ec724b649742ef8617031a1cbc015832307222f74071ce0b1a8d034637c835f1012217459f40c79b5a3a0c06383e305f2034417b80e3070207945a0438190ba1804411881f211a0e045da40e39d0636b406380d105ee0be47838b3f16822c0c1c180e308522acc56f8b750752269c47c805d1fb22cb2214c72f22e9038e30b8b4108223a542f18ab315be160c67d40d1818e0f8c6d68e8301a247dc2d181f301c50be606383e31d061f6c59f8b4105f2085c4d88bf91a850be61f1842922ea1cbc3af8df10922048458f839105f2351a2d1cb0d15d22af454383a9025510a6208863518f245ec248870285ef01141b48c290822020c0c641e584ce3aec59f882f136226d45fc897f10222b7c1d48c07156d031e063816f9b462c0a071cb0314fa382c0958ab2818f038c03f8083018e36b4741816f031a2cfc5a08e0b1606156c1c1861703ca0bda1c1cb3f1c16187c8dd8b2d0e86351c0f9cadf07522aca0f2c25f070e097c0f285ff1da1079630a8f7d00f633cc6dd8dc0831b1be40228e1106d23d7c3358f6282df031c7418dad10ba2e3c4ea8daf0c2e20cc5a040e39d0636b40f280d1018e07cc30880e31fd618c42a28615044e25540c68389070e05bc12a84910cdd063613391310722430c33785e3031a39ec5aa85a31579063675d818d1c163eda0c6cae707da0632113c54508fe089c21440e381a2038a0f9ce831b5a079406880311fd618c426c861503e625546a08a8b1e4e3d3a0f9ce830c623df475b85ff0f9107960638dad1d0607cc1c181ff167e2d047058b030ab6079417bd13104ce3aec10b89b3136a46ec459897f05f6301a0f2c2f700623fac318861503ca35041308cf3036d07962a2863112aa079423f8f7d1b263adc2f184910efe096414b882f0e5e31221c1ce830df2011470883691b5642f46ca9235040107ce5c786310c6a3faa068c85d0c02208c1e3908d0a9628da063ce831b5a1bb43ed8383018e011c6b480d101063d7c333866117463d22068c0c707063a0c3ed8dad0dda07cc0ff8cab146a18c430a80d083e70e0c74187db0c1d031e1c18e830fb636b4376880700fe03940f98129015e031c58f41f380fe020c501807b03e607445124a0388ce1a8c759872f0922212c30b8bdd0c3e2cfc4d88bf914062dd451c4d439566350c59c48079b5a3a0c1c187db0dda183c6558a350c6218544038dff03a237846fa86a91a9e11ac88c80649bff34344034df59bc237fa403c80708ce01f2655c7db01c718d409380e28c1f00c451a86311be900c631a803087073a0c3ed8dad0dda3c7c655860f0106) (q (ReplayFast.packedGroup 6 0xd7444447038db2183a2b6c55b11260c0c6358e630d0215b2332cae5066a122c19f8ab9153e174636c906e8adb1e045018e49065e034c441887711b207c416b8cb50276284a25ec30315ca27ec16286851d1a27cc1c88ab906f238b4245831303463ca2202c6850c2e27ec20289f310ea18bc2518f031366222c62f44778686497a202c40b16ba20044c98991133623dc4838be511fe22447818deb15d22b4c55e89e506590d560c2861713f60dd466488750cca198432e862f0c6218d45d28355080a27bc5148a61168a2d4c1628ae51612191c55c8cb10f02156c14c848b05f626cc4d889b9116624dc73188f91126259c44886811cee396c64583eb01a6220c43d887f11ce2dbc44d8a630e6a12f438f44058d76185c36586c9094610144d98cb1033d101625191fd1126165c56b8a9115d62aac1f68045191612e40648e4101f635542ef43558c2e27ec1aa89ef145229845a28b53058a2b945848647157232c43c0855b0532122c17d89b3136226d449789371cc623e4449897f0d02396c6458a0301a6220c43f88d9113607c439a8cb486ab067c5ae880113222f9430b89fb196243ea0c2c18505532d2c2d48597164a18bc58341858c2e27ec23b861713f60aa431786310c6a487c1aa84cb030a10142b6435593f6185c154862f243e19441aa85d1168a2d4c5678b090cf233422e8c19f0c2e19e439884a31e061e045e69145136626c44da8ce519fa259c4bf848b0d261c6c38e87b7041e09d427381a50936143c2bac0430392234449a44058d761af45a28b531612191c33c873119621e042ad81f7136224bc4b382fb0b321c7455c8a83048a0d740228ff51ea90d5630b89fb080a0aa4317861713f60d544f78a29168a2d4c1628ae5161219e43988cb1179a2eac2ad9145136626c477a892f08ba0b5467e8afe86ab0aa4317819f0c2e19e439884a319621e044d98ce519fa0cd45ae890d0d250aa630b89fb05520d5452d856d8d7a2d145a98acf0cf231ac2ad8eda86ab27ec30b8355080b2ccc59b81e517e62b721aac9fb0c2e101418583850cf20d545a98acf179a15b463543558e6219e430b85bb09463c0c3c08bcd228a26cc4d889b519ca33f44b3897f0d261c6c38e87b704ea083c8cf84e7088e092c28781c906aa1312251c9fb21f510161c285750e6210145a98ae515722b3c5e6839313a110163988b5d16ce3cac4c889d117ca3c0c57490d515790aa64fd88750c2e128c39785d110460e441e1899505521c0c5a242a994b6023c35e8679080a27bc5148b5315ca2ae491f8cb105f626cc4d889b9147a3bd447c8e63112206ac1548c8c932b21d44118391132a27464e88a2114b22d146428b2f156a346417d8a9c93a310142bacb33166e07948f78ce4880b19e42028b53157232c417d848b136626c449788f90aea0c52202c67916ba2d9c6568993132223dc5f28cb113a228c455e84051f3517462e88b9904a62f824cad0cf1782301c6588bcd13662ccc4ca8adc980f2d145708bf399ce2f9c8304bcd8cf21cc48908cb09783433c73587811ef22d1223bcb5516a22d1c5738cb108ee33a24fdc7f124850d061a08a828eb31d644fd87de976f0a3c14a843e976b044c3c74a5d8db22972098c15d026238ea5c7c7f716792e06388837896d31d2474e4b4d8316106a57fc99d060a412a57ac2d703de38ec20d4ad18ff21392479c2d911e624d254ec4050a7522d60c78bb6906723e402e40b9916a02e23b4c7690fc1098e26c8c630e5a20cc00b826294af044c0d2837c8b1b39e42c641b5836a07ea52ac1cd036306c41004a3f867a2ada51cc11306f928d61428264944b07741ae832094070b5439b87b893cb0e4c6438e0513ab068c1bc49af8b2e283a425c1b901623bca361c1851696212c5984185811e061454f455589962d2c59886c315e9132e2aa84cb15ed117e57b845f1665263e70f8ab28aab1af42aa498b96422cec59f8f6b16710e565e081db00c902260448bc911320e5420b4985872a22623cdc75b0f36061a4a4c43b0882423c1e48295029e0f7a4a0caf10d862cb21c1c6e507051f4e57886c916751a6e3e9869a921f3d5c4004869808a08f2425c6c515390dc61b88438908f094c838483381021364807436f86de08ea40ec48b16ba2ae2403c6f12131201619e834914d91f6e0ed823a8f930d8c6a447038d7a2cba380c48308ad1abe21784351ec51ab64a4837c8d370ac4394466b8eea1f841458bc08cc70bac0ec82428093012411e4615855e019441282910d49183e1ae906e8b4710f493084408b131b2457845558d922bba265c6bf166511de5a686bd1669087e1748439043e0a5a237c18f19dd10a65a28b330e722d42212c483095d0e0e0fb86b887031b045b642f99c9a3fbc70042f795fe2b2216fc79f0e590af6280855484d3224c6454257997220b2119c7f3003908a607b8046844f117c357422599fa1a5c18688b2842709643ac872883cb39bc59b418d8d6a1f820b8ca91042a2c12079c2550719038e58f898481a31e043988679018f1c6c34d882e815b217c61640a98906119c4d7409388d6423200ec7f1003900be43386f4803b1fd4005ce830ffe36b400e802f04ae2acc435835b0426002a00ece831b5a02b400e8ec318e61bcc2a8835b1a1618c44348425018d007674180ad10d636b41b2801d1a62) (ReplayFast.packedGroup 6 0xb5c0e283ed18860bec51e89b3183207b467e88f911660e941d38ee3062e19ec5c646119df2370a2f2c7f51bfa066c4568f1701021f5a2d7c9b3106906767af80811b8a19b433a81510339166e43583648a9b2ff4400454184a6055c355850508a647d4032451593f6299a003c00701362e840d38515098d14c60be8100872f0e5c4c244e193f639ea26bc3e3070e12c66f584d7246510de6388b5488632c4458d873916290f661f68ad8864b020c17842858d2e0824198426998860fb413489b284731d147d6422d90461d8c68b421f838a1b043a18a46843b401458d85e51651079e7368aed0b5e29e20c6c821103e0f1468b41478d0224ba076c3a9183d036602283630d6e12dc6148483218900f62418467096500ee02283630d6e0bbc87b81cd1cae063c01d8293050a0a44614821e8077011400782ef06c643dc0e681f50076063c03281e701b200f42418467096603b445a844302f6054c07c40ed8fa21c8206cc363017621d201dc06100c615340f3846b0eea0634259403986c6011452a8240801f00ec1b1804501fe316446887c9017a063c007803901da03640a3821d028e00e401d87c9031e01141b186e50e061adc00a8ff8843b27447af84b51cbe13fc3318064828f00ec3e4804506c603fc05e8c59001e00e40c780ed01b200fc241884481b3164424083d88073003c01d90570072234402286e5090e12dc2a0806503b20ba40e64039810600ec3e4818f06c6011401c86f91b5e1abc21b90971d0d00e601d804518b22d5a007c03b008a31640078dc50dca1be48a1400f80761f240c7804506c603fc05e8c5901b203b42cd804506c600ec3e4818f01da316406c88d10072003a076c1cf173e004a007c04506c600ec07f80bd18b226243fd80ed0df2003a076c1471ff100e606c801b0ff61fe43fa864b0072210c878862081b327ec326403b86c6011406c821d0de21be45d7899501b6234419283cd086200ec2408c57064203b40ec822d00ca10e4232823909c212c2192c3250a6208e64ca80dd01b6036410e86f9175e23440968363008a1fe430882e3057e08e43e381cf00ca00ec23284d10cbd18464e18413090a0edc1c6825904c2019401d84651b4d14c6192821d0df203644ca86f101ba036c37b8363008a1dcc486803b13ca073c8cd919507b62e7c4e187f9167a1844298863720212436468899501b2087437c8baf0de2011400d848109c212c423283c900ca07643e3883b040123461b180c1032a3622270d19b08ae13dc28f84e0864b265406e80db06c6011448689e5090212c4877836311a236240ca832491a30d8c06080ed11a1279601d81cf173e270c24284b10a82480a486c99501ba036c06c8363008a2434076819513ca270c19284650076073c5cf49e58106279400d846504021f1c03249e596ca00ea486c995043a1bc48ca86f901b203741b180451b1203044688465138e073c5cf89c3167a404431b890c93a31be45ab4995843a1be406c9164925715742ad8afc921b152c25885590cdd10c60e783cd2229087606c8363008a087404080dd028e10c400d8ffa88630d8c10e818f1b12030406e80d9008a02047af884303b201942a58844843b087406c8363008a02f406080ed0b1e271c21884b50902039a2c7c01b039e1ac4629801301ce12147fc4431938e11941e4806505d2163a06cc363008a1b9435b80d91386121c21880bd0ff6039a06cc6e506c6011487580d902f6063c03c8d890906030425b84b509fe23461e48be900c91ade0fb82e30481163e7438435810601fc1718241183610e2218c363008a362425b84b5032a13fc192c3c921ce019210ec363008a0c8c10e82410862362210ec3631b120d8c192821d039e0c8c60680450336063c21a80ff008a163c0fb86b71cae150425b458f8402020c1608d5d1cbe163c249801901cd21d606c818f1aa11c8636b86a28dab148c29786748d930bc415882b5070d19962ae8b1c897b0f3442f882089472174410881f0c1236e2202c3a905ae003420b438587520fb463f813d1dce26aa1a6c34d07da28ac1b6c89302790d561f68cea84eb1fec75d4185830a09d41aa8b51012a376a1aac275030a39c43178095234505863fd901082bf05840af832e84eb061430b89fb04ea2d145a98b5116962ccc65886791366376c317860110ca2c24605855b16fa2ae213ac18506aa361c5b9916f16b6105430b85bb094609d41c243558c5e13940c2862f0c2e128c4c084150b761af40cf82758f0232c45e686790e6233944d989b1136a451467e896712fe1a4c7a98bbb0f6e083c13a850f06da0a6c49542a9849a1c820c2c185167a061436a9010830b0aa40c28b51148246920c2c1850c2e27ec1aa840513de28a45a28b53058a2b945678f03060626cc4d889b911f2224c4838891097a21d4328862f0c6218d458486470ab6166414c8665065e034c06a83030f0224dc7318c6b0d02220c44088d9118e07c42b6c2d702762d32202c4050d761b2c3648d870c5e18c431a861709463c0c92f89b9112226c448389b3112623e434283ed068647f42cb90c115222bac56181f7008a0c0c6e389e5155607741ae823e880b27ec30b840513de28a45308b4516a60b145728acf1e0626cc4d889b5137223e4449890712fe224425e88750c5e18c431a8b090c8e0a64332856c9113))) (q (ReplayFast.packedGroup 6 0x1e8e09e83a91b051e8670590b91a8d1c1675786988deb296435c46e7954e0fb455e43d782a60a4418f83d68db7185c13446c990ba265215fc2bf03fd18663288b430b4e2b02280c5ed152512f617d838586960e1210fc34b16ee0ea410f89a68957102c81a8b43200e2472216d0ff085a13fc86b436b803e29ba1afca7714e62f1453d42f78f421e8c0084265956e318c558420189824222073c6091279002e3fa800b0db62c0c3798d6e8093020403f87aa80170124610885b01ce208c0a783d11f323ce43aa86e708161fcc89887f10fea002c581892b116626cc5a082f7188235ba0d0c0af00f1039e3f880490eda1b9c3aa8c6f0fea068437380490eaa1db46378b990fea039c3ea8c2102aa052c129876b10b61fcc10083231e7e0d6c17880831ebe2992100c619125609941008a6484cb3d0436484231011039e0248c2102aa1db4373875518de094c3b587f501ce099403d8be106be299400d804708e6373a132c85b01ce1f94024876d17321fd449586e70eaa31bc3f886190fe630840a8814b04a61dac255836b0402020c296838d04ca006c23984ae89571fd449587f322621fc425e87ab05862c7c21f85008343216c0d08a6481cf01243b68b990fea1b9c3aa8c6f18421dac42d80e70956299225ec7f512561fcc89887f1097a110c03e8f410a03102c2808b40897b1fcc3fa892b0fe244c47f684bd06ce01f47a0840b0a03374c17b44bd8fea1fcc38244ab80921db45cc87f50dce1d5463787f31842052c129885b0a8e06841b5807b17c2006c023849309690dae3fa892b0fe218643f9820107122c7c00883ff16821fcc89882f713660dac45944758fe60dae17d8ab285ef1fcc56f8b211f4e2c4a100d131081622cc4d98f7f18e612c466d41a19b5e3dfa073c7f5125631bc3f9815502a2052c12984750ab212ac00c801b101201ec65080e70dea3dfa073d13106d603ec073817b1e82102c45888f505ed012642d881f104201240318d070c1214040d084bd1e4239f20d0c85b034210ac40441a182ae39f40d083d680931fd43f987f110b6207c41081570dce01946dc893d211a0a1c148828d09621f9c3ef8d970efe385430085511fda080402482b3136620d4634cb030c462c4a159c8f905ed0126017804884030acc10087ab00363362373c7650dce216c4c342b385820acc3ef4c6399022aa262fd06900c2054481b4c5d833621b42214c598dd2378a1c5cbf91236204c2e38391020a0e2a62bc7e108661f7254dca9b0e722a5a5d2c50904a62e9261bcdf905e530be68b83cf20892f06432882690bf217c1e68ddd178235c260fcf3711a2094c25149b7936e1712609c46900c90ca60ee8a5d055e20641944c0d90ba128c5fe83d5055d301e17887e087a7301c1e983d5055e2f2a603c85117f930164308d171cfa209c2a78db89797345c5e54bfd9042208c3b88d1697e702fc03c4bef8ee2103a31fcc771cf91286250910a8c7b18f431f49ad935a32c25f0c36121592f3621e8443056a0bca1afc35f06452f061ad8cf08c7f18fc00847938a5605f400847918f221e4c00845f58bea203a556c67d03e122b648a89a7209a3e5c456407d810201f237ccaad154e2af455586230bda40ca22dc87b08b62262306c3031826371a2d5c7290a521caa208cd7918850c360bf801083431fd40d042bd861a15fa0d0cf7f0fe608cc30685ab1036213442d8bc1034229920bbc38d070e05dc20841a186d21be402282bd0102020c2088f6303420e2215ec2bd1ebd2f06119860d10be16ae3f98b210b56169c63a8a7c9773186c65b4ba587120f740a5806497473df45d18078974309841c64b9f90da2ee217cd0bd00fe0be25cbca810b4a2c1a5c6c63b1ded22e63a18f6e90ab21548da41e38526078a3ecd0db11722a0a213c7d915ee16542d3842716112dee79689de96e705f47b14b6587fe0e1a5b1c79d0f3e00425aed05b05762c961ff801094f32c445ae8b2514f22dfa5aec3cd06ae0bbc4318c21186e05445b14b25964a2194588800f16af1fec5324b2586ae2fbc0ee909a96231fcc3fd840c95ff21940c9904308792bb63c08b4a95d707c41964a9d941e29144e98b0b161a2b0c583865915f929e60308db916f5299e3ab854f0fb9298e5a987fb20d9296e2f68b1c94b31e5c3ca801084e7219449e843c835f24244a389a706f60de42e28815035e113427582731bdd21a65a8825716a50dbe434836e94ab0a0c1794a418036018c283905e94270c0c56149f397ca23fc50b85851bbd1f4602287d093cb157480949d1832219ba01fc481007d0ab641682ad1061270e1b18c04932b0634157860b078e208a4c4c75b130f207c3518505189d26167828b02921b1fcc56448d19046182c6b8407d8106104203dc05f1e3501e603e807b00f2004245ac5fb0e7e203a456cb69113121d63a98728845b08b40c648438b9613ac40747d7869e04f23e8c5510dee12da3e3c2ef0dee34d2116cb9704591c0e4178e091dc10d3617d834c81db0fb419b82fb01d91abe3118a3c8c8f1bcc6344015802a1fec7f54015a392191a008cfeb0026005400886af0fe6261a357c7fb2391197e02f825920c919364318d9c8c97159433f892e836306c4121458f8912164227fc1570c25036e27f85050ce500fe022835d01ba036c2c7803e8c4317dc5aa43a58696) (q (ReplayFast.packedGroup 6 0x296460d86b8937b27e459649558d763ccc7ab48a990da29647848a5900220b9c3ef4147860a051a42fc85f165e1d3c4f3485f8e821ce450c453191522a6c2988347085120f62cb8b050e722c02298c85f107a099c63987f5009614c453248fb95e61ce457748a99542217c41e8267068e10a46398af890bf217c550833f15cd217e54d885f067e2b7242fca9b0e720cfc570483d907a2a6c1a2884594fe1ce453d483d95420d14542480390da0f2421e843b03321f5e17680648f431b742a387dc87bb1fcc00e87f50fe22d0459f91011d7631a465b40ab967e1fd45818ab30e5e004c1198c690f4221ac055877d1a8a140c2cc8da114f902ae3fa8c691606017c14a828907ba0e345b283e3220604b400b8831015626cc76b88931b2229f2391d0fd22d618f237cc8970472071c34c46ef8db22eba34dc33d05f63aa2310c2fb067a0ec46b2854c8c330fb43eb45e58c4e0fc441845b7833621b44e1458f8c5230221b5c1bf06d6146229fcac30b2e2b3a290c51b0542228a264c7fb159112ae17785510dee1f1c3f387550eca1db46108c6f173e06642978b5f087e0b0c008447f83b6345a22dc63b01ba163a216cf97116a225c2ee8eab105d109e1f88d1e880b1e14200c3ef105d0dc61a78b6717f62dda1b6c30101660c5a1b5c7e90fda28ca1b4c8d903e10d466eb86930d2206fc22d42f59f9e14fc32442df83be11ac34f42cd867e2bd2131c33706d90876005885e83cf0d2c202412986063b6208ec2b70d3501e608e8078822f045c03c4123824601e205dc0bb00f102f605e8078818b04a403c40ab815601e204bc09700f1006600c80c4825b00640964017802e04b20d8c1830cdd02fe2a28485095d004e0098df10ebe1d6c3a9872f015e1fd442287f10dde079c1b48dfd032e06c402280bf235906c67b1807f05ea06c485e41e78b6e166c05f8bdc815f1fc45a0872f00261d6c0578b3f0fea2c4c58181559e0a038e7b889b0815f0b3416f81e7043a0b7c16683e304c61fc40578df10eb61d4c397886b0fea06641a88b3f02aa038a1a8c75f0eba1d4c8478d41087e38741798e650562471c396421d85be0b341f182630fe202bc009875f1be21d743ad87530e5e08748478c371a6e100210ec3e306e208741b5819908020bcc04180c318be19dc30b85e3167e038c6249254843b0dc41c884ff029e0d442208335084e08742558b3e884f10b433b85210ce10d461798083018619dc8ac42df8ea60b3402583e304c61fc4057875f1be21d740ca836705be0d441b8843d02a623ec8ac437190d60dae5a1861915890d461b3908f10062f3216fc263059a37f441e42cd87c6098c3f880af0dda0b3416f8dfd0fea2daa16fc6ed07c6098c05787530fea0b347f6815582aa16648dc42cd9be21d748478d410712387408e8ac0854706644de42638fe2098c7058b4084c71d4c3ad80af0fe239d4009872f167e1fd405f86f9163a2a8c57485ed1c321012057c7f1015d09760eb81b6815f02bc009875b0e5e1fd40a2414d8c460fb456b4145968202fe59f8adf220231a481940af815e1bfc3ae8cbd1e961d7c6f8875306b634c40a68fe106461a840fc80bf0f4a21ac03c838d07121c945ae87f508ae11fc53240af80261d7c6f8875d0eb61d4c39781451e8e053437f87f5015e0f2434f81f910d63dfa0fcc4430bca10f2057c7f5015d05163fa875b00261cbc1ad80af96822cfc5648c6920462b7a009c013015e3a0c3f980af802602bc8a1411f93622fe47da40e5802627ec595875b0c41038e5698a8715462af41a880b5115102be0098d86815311e41668d4a8117047c03c4013815208cc3af84911be22cf42cb8b0324f218bc00985db09b6047c4aa4013846602a43af8491011627ec6f8875d0eb61d4c93c862f24b60a8c39285db00261e940a481450ce221c405780e301ca075c90040e5836e46fc15f90af06e1038e0e8924e815f19c4438869f0cde030c90083631b1102a63a98233011602a405784d90e4a038c3fd80e482ab0dac53640e5802607e44fd81b703ae074462540e3815e1d7c15140af81521d7c248808b015e038c072863104c50396712801281c702a43ce8723002502be12e82de815308cc3af8491015e01e426d80a9084d02be3af8df104661d6c045875d0e5e047c24885db0c6a27ec317861701c602fc05780e5032e1a7c0ac84b1072205545a88d4716a50556317861713f62e8c8d140e3a3f205542cb8ab916a6038c567415595562c3456180e387e60e7c6a3408b8466038c4fd808b0c5e344c071808b1be204843af84910bbe18bc3ad8617099247e2045c0e30c2e1d7439781551ce22c9c7da89a117ca27ec5a9883107c6022c1624ba39a8e43ea594cb1f002113263978725071e0e341f18f3c82ab1d6c59485a916a1038e6f8812101c62e840ab85da81c737c40908beb0ebe1d6c5d184c900f2094c0aa80e289932e8c26c85e1029604a403284c900f110962338424978b066c3374bb98fd2203c2b8869082a3142421e843b02a20a3c0324a79879a29e44104b999f7a14244104ac188ce01e22f2c2b5216d14c63fa836703363c5c29885e48bcf179c5dc485f90be426a371c3b7186a1b8c85b844286db0db479447a3867e0bec3d143d587aa0c8a3d1c1c50f4529de17d81c511623c0242dc2fb038a39ca3eacc270625) (ReplayFast.packedGroup 6 0xc24458416f89a61d843029160829b0fb478240318e9a25742ea401d803e37cc1ad8e150fea21ac3f9801d043a00c44868c691be639d459f8a1713622fe40a2cb2d015f1d0c880880e80f7171c3a1880f13422f944d3893b105a20c4156878302ce2dbc494807b09ce1174263407b870215fc04d8dd6803f1fcc00f807b0c721fd40b740ab8b322c0a03dc233002601ec376835b0d621fcc05786a50d46077c2358467079202ac032407b8fe61bb40578144802701ec3768233029a05143f98012829b007c6f987f3029a067203dc2330fea01ea0cecb3f11f62c5a0a6cb3f0bda217c59d407b803e01ec8fb807b13fa37cc0ce8ad50ca229b424a81e7029a20bc4d889b517f225fc0f98a9315fa275c58a86290e662b6416b808d0f7507ce31185ed19962c120a6c14d07b1079e0ce8df3003e01ec20389b117f2079c1ee85ed1629079e4fe8ccb084106763f9819c83c7152c23584b8833b02bc37686a50d46077c0eb81e308d60194233807d033a3d2c03c8388833b01ec00f80af0dda1a8c0f18047033a1ca42968523096d078e00e82dd24b906764868245167e2b7c59d839915320b5c766407b803e1bb431c819d0fe602bc00e86a50d4611ac2338cbd00f6326c60a808305b906763f9801f0c721bb4057801d028b1a94351899f08d6119c03d401f9c2a1bb442e89f1003d03de0c3875b19361a8c16e846b08ce020c60a807a81572fcc41f403186b634c41db86e30f4e00c441f407b8e521cac29484dc803f13fc00f87f300f60634251875680f71fcc00e87f11be613fc3fa87f3003e03dc2a2880900f61dfc5368b3f15be3d743938b131c162c0c54c82dd1e0a12d47748f3f156501ee3f98b130fe62cfc3fa87f3101201ec5598b0306c2368a03dc7f50fe602ac7918adf07523ba403d40ab95ae0bec1c2407b952214043118256803f13fc03d857d01ee152c3f887f31fda007c0a282b3015621220a2c7f50fe200743798a33211a44c43bb8ab3051224ac26b8d79042d007e3f884ff015e18e455986c9003e243203dc72f01ee152c3f8807b0fe635a43fa862d003a051203dc253008e03dc2a284ff0fe635a43fa819d096a124c03d8eb3015e2ff474d407b8036094c03d419d833a094c00d846700f701ec0f18f51064d06763f9819d181a15620cec54b0ab202bc00e8de10c2503de0ce87f309fe39d42be81f30452178c3f880f7167e0acc0098ab316822b7c10f83ed03ce2a5a159c6390ee508a6114880881ef202407b82298cda19dc114856a81ef1fc4404857d1fda1fd427f81f304a6345c300860b1ae22ff4144841d056605dc041807f0a56193c07b8674856731a415941f3901213fc0f985af0cda19d42f18229097212dc22887f30a5614942968e750c8e313c2ac46478c8e2cfa2d7c8090ad6011c79f80f70cee1fcc27f85af031a1d5e7f686f3a40a24322d7c4ff0bc639d459f85af0a4e1b54323cfed0e4e217a2d7cb3f0bc6185c7f6861f13622fe4749881310be0e447a28d77002107ce40485af0972011c79f80f70cee19d42f186090c2e1fcc59f8fed03e638322d7c0611012141487c866d146e03dc2b5cdc50a571fcc3fa8f5e89ff1bcc43385510a5613fc03185071cf913fe2958a0f0de6219c404855109fe310433680f70322065c6e286470022114462a877508e513fe29586f310ce283c2be855100161fc43f987f5003a13fc309805f032e39f433a856b0ea6291486686d50f5515ae02f8e7d08e637642b5801b1aa6020c6cc807d12a515ae30b864f00fe35dc8668b410efe0aca295c56b10ce15443798809141e373c07b86750a56185c33b857d0fe21fcc3fa801d1a1e3fb4327801b00fe05fc0bc8e1d219a1dfc3d582b313161d5c7a042b389620acc2d74a45810601fc3274a0f8aa2219c379819d808e1fcc3fa819c931715444338c5512a61f9a1c2c9d315fa29145078a910bda0e1231cc98b1536262c6f98aa10dda1fcc6fe801d0fea40145878dc90c712a8673a87f311f7007447d4a9b84662c6a4c5cdf313162a8231cce750c721fd43998a9a954337cc5508e750fe62cfc1eec73307b92a8673a86ed16462d1c6fe85ed0fe6217a4c5c61b13152a6e2c98b04931719443f9919313622fe44c54a85830619da53dc1b91e3929b63f98eba883b1fcc75d841c946721741164a2188ba1a52500cbf303411c0e3c08f5286970f340fc832085970d2c16583ef0f121c0a4fcc5e511463aac2df49bd8f061894672495580c61dbc7f3421f843e2a6247dcb412202217e7058ebb03d21ccc59c4849921a48145a048458be6226a07fc7431f0900fe2f688dc802b12042428045007e03fc08080bd0322073c6298014907b0fc475a47239eda204a298c86d05de145a218c4311089145e2a89048889717cc6b54437944226f2218c19b140221b4510872f146610c435d8f5712aa270c7ac8523058621243d544319466185c0cd8a0110da1cbc405883d086223ec2a88723086e112c4d089911de220041c8833517e214c2225c55d0bda27e4500880b17ca24644168831055a069c2e2877f02ce145c3e3885f0a62112a41ec62f107928ce500886d0dc223ee2d688fa908b16c44224a21901628843f9842894431fec41e4a1987fe049c1c4444b809a17cc2a681350b92171c22585170e16131c5108e8893f31d3439f8b2e93cf)))) (q (q (ReplayFast.packedGroup 6 0x1fec4b88a6082270a7c16c40e586b23172052c4db024a485c248406d86ae30d2014c2e900c9000e6f98d12800323dc4fd80010006087c72e806d11ee0e7c17e89fb0002000c1c28b5315462ef41ec81bb1c520c2c5a18381169e28c4012835b12362fe401480a5113615a449780e50bda2052072c3dd12dd02962dd886d061617c440a84eb0cca25442e286170b5a1b8457d402991ee0e7c4fd800100060e145a98aa3177a2cdc1c08b4f07b206e45fc8b1d005202942fd8814814b1cfc2958b48805327ec00088f7070a2d4c0018aa3177a2cdc1c08b4f163a085c1cf83d903722fe429483d9004a23dc4fd838500022d4c0018aa31c520d6c44288c1113e239c5de8b3707022d3c58e821700da0c2c5a1839f05fa087c18a81bb1462241c059802916921e3c5a080e50226056c454406d870a27ec0008b53000623dc1cf82fd043e0c541ec8aa3037638a45de8a31004a0e041ad8bf915d23f3c40984f5028225bc0e5867f1765000e4fd838500022d4c185820300da000c09b92650945000e036820313f600041ec802506b6241c5fc839f05fa2cac5ef8fcf102609f427a888500de230449780a5000600140d286ac826f27ec000838516a60c2c8c289fb00020e7c1ec81b907022d3c47b82fd062a02c443682ef026e0c44543819b06c616dc26b823b183605ec07e431185fa0e144fd83d900020e045a788f7073e0c540dc8b530b720bbc37b81cd016a2a1a09bc6df168101b64fd8001070a2d4c47b8bf9073e0c2c40991851d9100065fc80010406213c09b400180da2fe41cf8001102623dc1858dcd07ea148a09bcbf900023f3c1cf881309ea0f6413e802506b6241c17e888500de230449780a507ee0f9c50385010006001452b40a597f20e7c40983d9120e192461981a50b82000a036cbf9070a00047e7839f102613d41ec827d004a0e041ad890705fa28a457283e70c9230cc0d28137113e225c4b680a504fa1a2c3888750801318ec0084001870a0e040008a290a4a0f64012835b120e2fe41cf8fcf102609f427a800907e619240d2806d038a25bc38881cb87b200945fc8fcf073e204c27a827d06b6225c17e80a59c7224ba036cbf91f9e0e7c40984f507b209f4012835b11360e1451482fd00de1084001892e80130e141c08b4b120e23dc1cf880b05fa0c2c1ba812f0bf204dc7648b2706f60cd4436819b07c6168a000c8f717f20e7c4098001067a3b22000cbf91f9e0e7c40984f507b209f4012835b120e0bf4442889b113e230446688e706220024101806f125e00042808003000a06941bc837d07ee044a001c3d917f23f3c13e839f102613d41ad8025113e239c44d88cd110a230448382fd0396325c3c780a5022601c40b38514800300040368003142a072c5ef8c9717690c461ec802517f23f3c1cf881309ea09f41ad88851182225c1888525120e0bf4185886d03360fd403784a3125e372c4e183e30c9230cc0d280a50b82044c0368e3886232fe41cf83d9070223dc17e830b0066213c2518311249914ae3a98d568a53331c40a4525870a1494541833b073e0bf41c2852511ee31f4541452591ee2fe41cf881307ea0cf4291cec909470bf41ad83d9004a2fe41cf88131f9e13d4037892f11ee128a1fac3d917f23f3c13e839f102613d4012838106b623dc17e8bbd06a60c54764896f0ae60fd2280c3d917f23f3c13e839f102613d4012835b08422112014c0230bf615cc014889a89cf1e3443a44d7833631742a48d970fca36641298f0e87eb2fe47e7890705fa24bc1f987110c910f6647b82fd073e0c645fc84d687032fe41ad838509ce27bc4fd87ad0b1a237c45d884f16a60e041cf88131f9e241c47b82fd0066140418c857301660f6449783f506f5139e1c084e68a0300945fc8fcf0e860e7c40984f51c66357c1ad890705fa221444f806f1182233c473892f03961404052852289cf139c0128bf91f9e1d0c1cf881309ea38cc6af835b120e23dc17e884f0b1a227c45d88df119e14041ec831506a6072c0028523834a3a621eccbf9109e0e7c4098fcf120e0bf42b980b3125e044c0b383d889cf2fe41cf89fb10263f3c27a8e3306b6241c47b82fd0616340c18c80230282221444f88c111ce15cc059892f07b246141fac3f507ee3a8c51c43d98c9230cc1ec8ea288432fe41cf88130be63f3c27a835b120e0bf421084e68a2b0a9c3244501873e0bf41bd8669054a0a9a273c06f125d135e2bc8812805300a449743dd8d021d041ee44a38ae60c52249ca2913de2dc21eec9071c421c441ee44218b8215a40d2866887bb37bc1be406f84fa432c03743d980e2044a1c2c2330fe62c4c1c0cbf9073e3bc21b0c5c1125d0d6e5fc8cc30bda29241ad823314c10d6e47b839f05fa0d6c2b9924a86b70d6c17e839f0bda23dc1b080b324950d8617e892f17f23f3c0348067009a241c1b088bf11c6044c751866886c30bf4497804f11ee0e7c466806f067a340a037c68b00dd0d6e5fc85ed0a2a3f3c0348067009a241c47b839f05fa0d4c1f983150c9230cc0598573022624bc46088e51d450b76173886d03363174220825321a50ace031805f0c250ab644c84eb09e63a7c2bf428993f62d0412bc9fb0fe6298a114cf130021087e6f98aa306a62d4a10ed1a71c82177a10bc6d3175d07ce6c582ae83cf1b5c5d7419d8cfa) (q (ReplayFast.packedGroup 6 0xf7443f445787ba21da1ecc3dd009a2dba1c5c3dd009a229a1a3c04d07ba228a179c3dd009a221a159c3dd009a227203bc3dd009a01da144c04d1109096e026889e80b3013402c41f9809a226a0f3c04d113105160268896827f0f740268c7a81df018c54a402f805e31cc27f40bf809a0f744e98aab15222b5c25e8b0a814b0c0c567404f814a1fec1ac80a503ce10cc0cd800f0ffe013c3178baf09ea0f2422b825b0aae0c8c19080ef03f212d46d583db24f1013e1ac80a503ce10cc027819b068e003c3ff8491076e0f6442c813f0bc60acc32e84571eae1bf41448d45100226445f281451e8a0bcc21c83e307fe20bc008877f243602fa0a2cf570a1104fe0f3804f014a0d642198491076e0f6442c819b068e003c0a2854b0a522e3433788010c2e18dc4c9899100222f941fe84a308722c745aa866514b604fc1c5414583ce013c0528359086612441a3800f1ab23d5c400899317f22cfc0a28b3a8947185c31d8637232620c4008825f10f110ce0cd84331e5d124605281e70b020d1c00780e9095e0f24255850108ae0f6442c849087b3013c0cd800f06b2128c1ec45018cb619841ec44ab83ce066c052800f06b2149435d8f570a0212aa292c347014a079c027819b17a612bc1e483591002149430b8bc5056613ea257c1e7014a066c1a3800f06b2152c5e984af0cde185c2948525100114a67ab846b095514964c88be50a0b49545a044af868e02940f3804f0336152c5e98b3f00c61604007835901d2178c28284ab0a9a0e445e6907508ae1242255c6bb1eae1ac425784810955146e0c780dd01f9142659f82670b1514063588467095513ee856806484b727ec0528581068e003c1ac80e90ffe12242408baf09561ac42488a1904b512ae05e8a4301f9124602683dd1eae20044c9899117ca23fc5a08ac906062de450b83f301423aa428d8005139d028602683dd120e0c0c5bc8a1707e6377c72a8ea90a36273c03b80a1013e239c4978d2506fe09c474b425b876e1204242801107fa2c7c1c3825b0189079e0b080a593f602920dbc0bd064504fe1588a54814b2d641a3800f03360294027849100c6138c2a581b710da12ac5e28617148a0bcc1ac830b082a14544c881e717ca0dd41db91a3087204fc1f1883114b504fe28a899117ca264c48d8bf9027d12ae0db886d009e124427180a5068e003c18584150ffe178c28a89931322079c5fc891b17ca0dd48fc813f827e111e2cb831f95221b2c583413fa0da203c02683dd0a9a165c4e98afd160e41e47c68135027e069a0dbc04f0922018c052819b068e003c1ac81b7179a14541db81e6836f0d64052804f0922152c28084ab088e368427d8509033643e433a80630a4a315c25786d50f26193c07e81b70f1a343c00d905e836f0c7c84f804909061ad40db80bc8a4b1b748b1450186b2111c02784910a96066c33a8da10a121ffc1db843d07fe004429787a10ff91246052819b068e003c2488f2f05661a7a248c3590a2a264c5fc81e71ab2165c57e8b07161622e45804289963a2d545a78b370bda33020f3c597153902960cd81e709ea16843288347001e14544c88be511fe029429282891a4210c65098ea8814b066c0f38501001e0d1c32884f50b420f244ab852900221514337851513262fe41ac8d59234612442f18011101e1cbc21884d91b52029406285e08a530f240ad8a190a4b14544c88993212601341ee88ff17ca241c2dd8359060641b46ef8e5507e63f8c2928b788a03079c1a3819b09ea1684328800f20da01341ee83590792140414c8515132223fc5f28993120e16ec84983031bbe3f8c1f98b791d5214960648c0f1d8a03f444e807713e6030446088e7116201940d6826b1d2e148e1bc837f026a3ae20f3c3590ffe18c431a8011088e079c0c287192345079e1ac86310c6a0044223819b0c2e0d1c00787ff21f614544c9899117f22f9450b882d0efe148c1c883c9076e20448058f0303ce35ea291c501212514562cb8a9113962c1a280c3fd070e0ac421c44478336154416e8f2e868f0d1c22344f58a9617fc337445783360d64190832303be075c05e869f08ca12042a5845709f619ba03dc04d07ba17b42ae87430bea203c4d08be5123232c403d44d188860a3c5e644ab833621b479790fd05ba10f4219863d132e05fc32744a385662f321ecc19b06b219c41ec8da10c6e152c00883c91295118e4fd8aa2888f003c2cb8a91001e38ba219c55121fa0b74004c6370011013e0cd800f06b22194027834a8843066c79743f598b236d434f43dd87ba28a475389ae87bb1fcc50e43d98c762f52156c3051bd104fe02686250c4e20044c98bf91ede3bc413f85ed0aba246c49c88a716de247c49482ad00aa04fc09a857f0b9616b422384c71a02118a156c04d117a157448d893905590e161308259024604641c0c4d100c90df603f817686b71bdc7ac43118866090412181f520e50be635a82f8853f1aa42288bbe824b0bbc092421f8a6212ac3b5893c824b0d8c7f8406b80f20192034c8510319019e43283bd031a2e9441140518dd6308a027cc2f1e5d01360338069009e01ac0268051024a389a0e5c3cd1a9903de1a989c481c3061c070875b0d46326c07b91c681c3167c07041bb8f1a1d5439487270fbe1f743ac82b109ee0bc449e864c826f0a1c68b41258fe6) (ReplayFast.packedGroup 6 0xf521afc71d06be1c6a134c915136604ec20d8c0f0bca19720b2c1b31469027e2a9824c813b0bec19b8c4304d2104451e89b3136231140d688f91236171c2e2809f02ca113424888bf02660274088449989262b5a17bc2f71dd9055e0ab83e0863712642c341f38046009418d40ada116212425f861b078a002c30b80ad03e62092424c849109a2b9232bc90d159d12fe6f98b52803f130c25f801e813b0e9c18a4099813a0262050cc0f0606028400284fe8ca70f9c32b86531d090c0618084908a473c54291484990a62f6a422c55716f1210e3fd8b588cc31f7c33087e084c70ea413182fb11911f16000903c8f871f0c3e2886d0ed6308449e860b033210fc33982c302fe14bc008483f82fe104a1b2c53706c920ee4368d7506c901461778050906f0bec72a44cd8aa21ba43ee438597520192139c72700d7097c12c83850022133420f806a8053219449e827308760664014481987fa2c923a6c74d03cd202628880868fff152c6d047f58db231923f9c479068e16323f8c30f10211ec61778c5c8f4f3bbc1c543059f760c1419647a39f7607c23d0c7f916b10f160058b191626165c1e244af895e231a22dc45b14b11e6e4fd8b36884707d40e88793084608f23c9c1d10db240aa3c7cf0515551dc63c687e08dff17c437f47618eea016a3abc8b309451d463b28ed50da6077c60246ff928e269c42145138f62144c40883470756051232bc9b91122195c20c46fd80162cf237dc07711e11be68468ecb08fe061a379c4bf0bd61712377c3631b351bb62a88f2f0dc71bec68b46c985de27d235ac3ed04c5026604c832e8c6f1ca481887e2857f00442a4863721f9099600c8a4283ff099455a41fd83fa07fc15f82c11b811ab601380230afd04ce04d8133022119ae17e8cd513661574459412382460e2232ec65d031507be3c281ef126d19a62ab81448ccb157c34a465d8566231a15cc04300b224d20dac2b90369196e7c185148c93114c351459b9a56204a2a9c8e107b1151e05980b7003d0da627a83688a430d0c57144d18fee2c32145c4870a8e12da11fc23f05160902054c785015111d63a182d71df510763c183d8878b1fec57e43a1832240e407d4345868a04a44818e3e86cf14840a24365927a2f021afc249048e080219cc17f20490c9611984c686271cc456e42bb86ba439a147cb0115ae2a445d58b0484bb20ec748423392520f62113ce7d14e20c942a9421d80be19aa10bca4301f507861a3893283ab219460540af883a02ba0e0c1c1075e34620e5cf4b163d06165a2833d156905be7ab858a816b10dc40740af95da2d12056c37507860f1405780ad03c21bbc6648819103642340b786a3043a11a406240ad959e0f0c55c80af03a22a7c5678cc9101602b46ab879b055e1d9405a40af999220646ab40ad85f60c2c101802f13f62b3c5a981b9015e06141c8908d077a02b41898ae5058a2d2c47a8c19042e2f941638c77196620ba0c2c30b159e080c05788250c02376a057c99f19921dbc3b88819015e078205ac817030a362a057c1d520f60e32056c2fb0616080c0178391077a2b9416283a081571d0439f814480cf27ec891402f9b960ce454f401d8022306c15d825c8027438440f400b8fea374411987f11be61fd43f9892b002600bc0058719012a1074898801d015600bc00987f11be60f8c1f9806712190076017800b002602b42cd87f1003a11d2056c7f3002600bc04a87192262002c43587f5046624ac05685e31a2e0f3c410872f05260a3c69d81cb19c20bec474888f06be35fc0578227016a15fa1afc86b06ce066c4fa84d0815f0d7c6bf86bf14e502b63f98013005e025438c91310016107443587f5046624ac3f88df3015a302c486840b07e602ae6349026805f1fc4119801310d61fd43f98b03005e2a641b28d6e805f2c4c6f98b030b3229f46fe8367167e31a44f1859515e2380c7618e7500f62cb200fc4570289004e32d87f504661fc46f987f315be382c0558a7d005e39d400f885d1b5e004c54c8b2d0c922eac5598c1f1671007e3f88df30fe61fd45818233162639d478289b117f22cfc0578ee5165a2acc37f801e81571fd43f980aa8cb71fd43f98dac8cb30d1c0a2464d8306106a324c92b13c631a456f83a51531124e4e98b0b01da2aaa1eecf4502ed0ab61ee82ac809b0134249406f809a01ba323c04d12dd18661ee804d0c3118e602686f88c670f740268ec48c5b0f7402689f8840301341ee820086a301341ee83508a4301341ee85208bf301341ee87a284c70f740268262897b0f7402684bc885b0f74026842c872f01341cb4239809a08e22eec04d115906be1ee804d035d17561ee804d1c2d03b61ee804d01d90d3602683dd06990e9602683dd074904c61ee804d026117060268dfa81130f7404442cd809a0f74166458d809a16322dcc3dd106d16be1ee804d1765168e026887c8b3f01341ee86328afb0f740268bc8876701341d94087809a0f74043457387ba01342ee456b809a0f744ba456987ba01346f7413d809a0f7409e455f87ba38f22abc3dd009a3aaa0d4c04d035114ae02683dd0cb114a60269066876b01341da452587ba2782169c3dd009a0b4a01bc04d006d14261ee855e8a030f746eb44ff87ba01344e744f587ba220a257c3dd110112ae1ee887a894701341ee8e0e8923))) (q (ReplayFast.packedGroup 6 0x26cc422870d0dc2409a422c3f306fe0de409a884501551b863fd861710da21dc2ca840d0dc221e2484c55b12a51d4622285908e7725743514455867621aa222c4551c610f3e02e885d019a21b4052865710fa1cbc3a88867112e252c39783cf0aba11121e7c3f3097e329c1e78bca888b22cc4d987ef12161cf439d8c450e5e11141bf8379026a04341c88145194e211425f4445888a20ce44c84be888b22cc4d984448ea3217404a805c888b1c345bc40cd80ba21744bb892a80bb029432b887d188a21fc1f280cd10ea20741c9805d125621ec34287370e6a27ec25f80af1d9e24dc4d988f91cc6397413ec1ab0b5d0176066881d10ea195c43f83e500ba10a416486850002244c4fd81a3859221fc62284bf021304f447c826280bb2174397886100ba180440f405d8dfa1114101855d0cae21fc0668875072620741f280a510fa31143fb84bf0ea2379c56d88b30c1a26c447a890900ba0de413e81a30e7604223a8c65710fe033443a839307ca029443e88970e223b541bc81b910662422222c55d0cae21fc066887507260f94052887d03da1bf476a81b900ba23d44828b8115b507b6441855d0cae21fc1c98867112e29da066c85d019a10a4527892a82130dec1bc810d02121c341248145106a18941a340cd8e5e03340f683d39c961bf20f6c65710fe0f94052885d0ca221f4397890d10f60b2439b873507a612fc76789b31372224c731889103da297437e41ed8cae21fc1f280a5188a220c19f82d721021112066c65710fe0f94052885d0ca221f4622872f03ba077c441833f019a243443d82c90e6e1cd416b8bcb097e02bc7678937136626e40f688931cc62244222ce59137604ec20d8397028a231422b80cb0379033637e887f03ba0cfc0eb81df0cae0f94052885d0ca221f4622875105921d0439f8399088a26bc43c87f718b212fc032812f17e6079c46287fb10ee156c4c580c9019a06f40d087230bda022a4d7c5950ad11116164872f199a21fc19f888307ca311422284690ff6019443b87f7025e156c25f80ab1316034c06a84570aae07b449b498b9f7e154c449870913662de24c3c459199925de486809505910dce191832703ba0dca3cbc6d3130d128636c879703ee0b9435c87e109421a8a3b4c2eb0ed10a961228e66813f0a9404f49758db23602303c3910752209416446058c0e18124b8c02b12a125be39b8735028925b62d3887892bb1b4c37e49578976175a4a9c5690df91816302806492a30e3458f81648d3b218c34e46458ff61bf2320c6450c8200424a5c821103e181449e45938b2621da49ac875103a3e6a2b4c7fb10ed130e1bc837f072e04341ec430992360c2426185c48613246c49781a7061215a2189cae306262b82499cb07160a1ccc585492b90fa21ec3988866923f2c143988b00921b21f4399887a92071fec4a24307860e007c3f648fba4a621d2472c5ed0aba2fe448d8f9091931a8c35586f1133d21363fc8aab0b2e21d241bc55d1c263bc219fc343067e220a277c7b909de1ef216dc1970c0619ba0d7c7eb035d044e08982da8fdb1fb442643f58dae0fd2139cfc504e5193e42988c88c27017c78645bb8b76193a2efc5bb0c25005e2dd8016825b16ec09644dd8b7613721e2c5df0789176e2ed83c4818b03141e2408b81160f1226ac4d50789181e30383c48ba7174c1e2411b82360f12090c1210789049e09383c4899f133c1e246058c0a0f12322c645078918d631a83c48c6318c41e2462f8c5e0f12301c6030789180630083c48bff17fc1e244d989b20f12320c6410789136e26d83c489a7134c1e2401586ba0052217c33d106d07be1fc81ee862310bc18843519e5a0d42003c5ed000d036637280d889af21b426b42a380c20a8a471cac710cd21464288c44872b1bac1ca46f38aba1bca2a3c0230a8d0df65b2837c8bab2194617432986ba0ca201dc6e50075009e01385d48b8300942e048cfa2fa21da466d173097d0a2e36e828a866f0cdc7ce406f804a01ba464c3cd173105461298150884b1b5c212421f90ca087a45cc4f9148122b63788c3e807b1b5c01e406b84c201aa290c52110f50c7e18f8876881f1d7c20748a7a4be21fa2dac5b510f1228e8f788668f9f1f3c32b489fa30a12fa28ec51d10f922766de84be89431144250489b9b96220a38dc46713b1175e2eb83c48bb317641e245e18bc20f12247c48f07890616521871a8017002c0c2481d80162072017c00b005d1b0e00586c280cf002c033489980162e3a30ec00b0c39029600580a4809b002c026453f801614fa44bc00b1db90056005801486df002c1b74869801621a22aac00b0aa91f6600587d890ab002c42a445f8016117a265c00b099510a600584288807002c20142c580160b121cec00b0739122e005848a911f002c86f440d80161032443c00b22f122160058c8e811f002c047437380160dca438c00b10e1220e0058a9e9103002c593487f80162b9243ec00b168921ee0058b4a90df002c4374873801621ca43cc00b15ed21de0058b0890eb002c55c486b80162a0a3fec00b0ff9219e0058b3290bf002c5ad485d8016376a428c59713a521362e285cb02d2028a1a0c00b21420d04572484980164742259c54b096509ce13987288e3702ec0d042f385e625da32ec00b23f1154e1818db682e305c458043d58182) (q (ReplayFast.packedGroup 6 0xc643118e52805321d419d886b007200bc40e8335055e1dbc1e88029015a219430589f505c6004457f817b1a72030a056c039005231b411b8875067621ac017881d008a1bc437e842301b100a6201889f0eb6002c40e8875067621ac1578195015e0f443b7887b007200bc19a80290872220416382e3002202b429e88790b26150e06e87c8815b1cbc3dd80ad1b3d100e40e8039080621d419d886b005e0cd42a188810ff2164a237c18f08de037414a898d0301150e0cd88590882054417180110c7a2f5201cc9fb0071047e174829513e900e601c8651023e217214fc3e302a2175a11bcb570df902b615783d10ede1cbc20a83e307e61ad421e8657058e205c3dd80ad1359047e2d48039866a2074017811f067a2abc402819b0072002c6f885cf0457011437885451b1237146b14039823e0cf440e8aaf012a2aec402819b113e00e451f87071bc208ac14f8805005e207445685ce823f220408f82370df90a7e0328e9b0a8619ba11bc89f007237c4057800b055e0b2440e8875067621ac0cd82fb10f61cbc01783350db20a7c03182e90fb61ad40f5882f03d226cc4d8889317f20ccc6af83b110ea311444f85fb046e15a214fcdf100160abc1648039103a21d419d886b033621ec44f80651d36150c115866e846f156c17d80d3065620bc4d989b11cc62fe40a384571c660512111c623044508ae30b8631044717b4477411f9102207443a833b10d6066c01c8081005e0cd4030805f023e02543bc86451ec6011411b822b04461bf43ce829f0d71047e43a833b10d600bc40e811f10ca16ce1e886ee823f018402f80390e5e1de41648335103a018443a833b10d6066c44f86b50c8a21dc02f811e89af13642eb411f82aa19ca01cc72f005e207419a82ef0dd61d943ba87670d3a00e408f887511020cec26b886a823f00bc40e82ef066a201419e84d7155d00e601786eb103a0bbc04186e1100a0cf455d811f0ff600e42d9411f903a065444f83351556047c60e8c5107c62a9484784388dc319142c946b587c60fcc21c908f0cad1a7642b87990fca15245ce467382ca181e26c85b58c62175a186c86d127a0f441de8c2101ce153c4cb90d3061a20ea246c6171e050b0e04182c30d721fec24645b38b6616d2080c10116e619c2132cfc104c916be26c87268583049437b82ef058200e43ca803a8a8f219468b86768a5b04841e244f996761ccc59f435386160d4c44d44cf8c02175a229c4cf08a62ffc0324429818a176a1e9c2b505861982184cf3b0cad04162ae8c4512360c240d38657020a0e321e7c06300be177a0b2c5ff0c06019204cc4b70a5a3d7a02ec59510ed01464368050803f206421e401d803a217402e801f02ca0254164890d0e5e02642ff8603211e0194176895d10da365c3f38819129d026600f801d10ba01740b2809505922434397838512ba02621ced1c71dbd0e1609386350bb509f62a486310ce5081600881b3824e0e220b2c01d003e017442e872f085224ac300869c803b017442e801d08523cec495401d803a21d417d881d003e27ec162887f10fa12fc02e885d188a1cbc34281650592180479d860710f602bc76787370e6a24dc4d988f91cc6396c13e416590ea0bec43f8c450e821cfc1ce813d0d6a03b447c8e63035602dc2d7401d803e017442e872f00d210a4164890d003a17fc301816500c9007600e872f10ba017400f8069059224342148f4b0e7613e423483c5018a075c1e9401d8e5e217402e801f00d20b24486842913f608140d9838706fa0e3403e801d0242031403284cf0a9e11a428541b3840a1cbc42e805d003e01a4164890d08521bf47258ccd03662544090828398260312102c72f10ba017400f806905922434214816583be0f4a034c6011861007e02e885d0ca221f4622872f0aba007c164816510fe0a0c495887b00d212fc1628ecf136624ec03788751862178c68b860903be442405889170afd01be76789b9112215744d881471366224c47c87350e6e0bec2458fcd191624bc7108e5b0a8e25bc0f3831708ae23140378205019e032c5a6428380ba007c1648f3b10b905e614182e102ed059602e801f0592217439783bd10ca208209cc46d0021026645486fc803f1bf400f89af10f1007e00f885d121a017421b895d0e5e1bf443685510fce0bb4454809907fe423c1c240db8aa2334a04cc6d311520ffc0c9807f10da392c666816501b605e41c7401f879e226425f85ed10fa243421b855d00ba0dd4622872f10fe0b1419f801f0dfa1c2c6668459013202ac7cb83ad134e1c8c49d81390afd02663c485570c5a189c4db401f858a21fc25f85ed0e821574622872f1f6e20bc37e83ad136626c466680ab1276224c48d814708b222ec2bf8099003e3a7a1e7c953121a10dc44c84bf10fa217431183cf0dfa12fc31185ed0aba1cbc52e887505f6166443586e10b8a1c3c81383e30b6e0b12370c5ed0e7e1d042ae872f128e24ec73188b30d02151c42243cf8bda10dc2ae887d0e5e1bf4384870b14ba171443a8b7d128d03362ca887880bb27ec25f83cf059210a4066805d014a195c42e887d0e5e242437e86d311521b8433f86810e121c4436983f30e1a2de2422c9870afd1c36622872f136626c449d890706fe0de409a880d0d4602ac22c8457013615fa370c15b07e631143f788b31216) (ReplayFast.packedGroup 6 0xb061608726864b01143fd8c5a8187066c06142e390ca27d441382e91a2d0b06269806484e7049c3c88272854f34b44d0853304572f9469f866e832b0b041ad410390ca18044134029845600a200fc169005e207419a801f02060bbc0ca85cf054d0b0e34886990cfa09ec2e042a7854e220440e802f02d2040c19a801f05de06544b642a7903a00bc0b48103066a007c1778c5d04a621b42db819b032a14dc82a8677211e05fc2a487cd13f6104c60d823b20e6006c16186fc84cb0bbc61088630b65065602286f71f520a4c1214169900a115443a4151936626c467e8bf90fe21a62081c10302a2191208dc0d501a60132081c81d02a2099444f8415005e080c00f88a310ea05a443b82a70aaa21e443d872f066a0b8c18d81031a4226d44bf8325015e2dfc534819502361efc163844310ca2992192c81d005e007c451815110f605a42aa8265113e10541018875054e1cbc08d87b6863714d43c18cbf0b1d0b8e39787851f1a26c44da896712fe328c3dc8881058e0a6c4328bbb13ea29a443e4103903a0544132889f082a00bc101801f114621d40b48877054e155417d887b0e5e0d1c476811b0206156c45788b312be25fc4d986930f7e071c0894103912e2dfc3b181950206299208dc81d02a205a443c887b005e14f408d8880854f155443c82fb10f6311439782c9054e2f9447f893f1a42163c7c6834707160f6447688d705c60c3c0df81c7102207c408989a7135234bc4bf87bf063622cc2b2856700990c6e3f4850101a60ccc415831a85c721ec2c7834711da0f64164855510f23114397845f0e0a1a641d783b112b6044c0f3897b0a721efa153c959134220441878e6885470b2417d887b188a0a7c2f885f3054625644d0897913fe20441878699054e1e142d1849b0f7d0a9e24d81888547188c2b18be5127e3c14690858f1eca0cac1a38587028a125c1d781c70e090a7e31185630e0e0b2443d880f196e404c2fa89a10efe1e143c1867b09762f944fb8d2109c60c92132c15102d221e43fc805c831f1f2c2554169805e054400f881d066a05a408f871902a61bf208fc19b023e1dca0b4c85d02a3007c40e802f066a0cf42e7815115661fec5ac81538ff601140cd8d391ec630a40be815304a62fa46a241538dca19c433783110a962fa43be4151803e0cf4017881d02a216a4557819b023f219408f87770a06151a0a8c33d103a1c6474540bb82422e840ac80bb09b60f1208dc19b10ca047c081cd1710ca151c151850300c9030e0228d890f921e4c4e384830e35007e00f80ad867a00e64818ab2805301143e485430206004413281530869007e01c802f103a0cd443a82fb067621ac201889f003e0bbc3b287750ece1d4c16481950d6a002c4358c450e5e00a440c865700020e7c7e790e505ea26c46a389a702d2092c124882f181e0f6438a8509116500a60ca82ef0e5e10e422085b707220eec3e08d470cae185c03382f508de09140088e610df9007e201889f10ea0cec43582fb00721cbc017881d066a21ec01482c9015a2204437801f031e06540088df105c6002c05785e7018626845f28d6719620a9c30b894902a213f42eb40c3859220444478391103210ea00fc029080602b443782c910ea00e4397881d066a030c4d88bf90002204432b8391003d030e0148403015a21bc44082c910f6227c43a82fb00721cbc017881d066a359c08d82e300220a9c0a8843d01860fcc32b83bb211e37c427e800b015e32c42f38617053d030e4408ecf106221f430b861b018637c2153c72f07c620647678831105e303c32b887d0c361e1415983d9073e3f3c87282f51be2230447089a7054e04bc47c8ea082372204221844104a60a541f1881910620f7c30b861b01b305242ed40ad80520b24201887b113e21d419d886b00721cbc017881d066a066c056801105c6046c4d8842308720f8c76780d91be221f2211c335103a1cbc43a802908060b2419d886b033600e40568011005e0b8c08d89b1113e0a54211865707be0fcc06c4423880600a444f872f0592094c19a881d10ea0cec435819b007202b4008802f05c6046c4d8887b0776423c6f885030846002a08dcbf90002204432b839107fa10e206cc831105e185c3bf86fd0db21fec35b81f710ee011435c8623137e180c2eb40ad90ea0cec435881d033600a4164840310f6227c17d80390e5e00bc101815b015a03641c88811134e26844498be502361d746f8908f0292195c1f982f5106211e460786170716060446b80c91e2a0cca08dc4030052227c39782c901b20e4440889a117ca0a541298875067621ac40e819b10f6002c3bc8cb10a06363206cc81d005e00e443a833b10d6100c44f887b00520b24056819b0e5e0cd45f480d91be201940058e9b0a06108c4d88bf90236223a211cd8d1961036640e833510ea0cec435819b005e00e4201889f10f600a416480ad00fe1cbc1e889b101b200242a18b930a35036643b80d916f23c8c0d9865687a321d45fc80010cae046e7b781b281b304bc0ad8c450f0a1e0c1ec80d913622fe40008e33101e195c0f385f10365036643b80d907e62ea432b40d990623c1430b86030187046c2ed40ad82b60bec39783e31032195c000839f1f9e439417a89b11a8e269c7678c0f08f223e443e82b307b21bf46f888c111c21fec09782a710ee))))) (q (q (q (ReplayFast.packedGroup 6 0x218409a86d3189d04d60c686fd0c02345c3b68861026a15740528707112e22c447a88b312d2219c32b801d188a0c2c0be800b1cba07b43bf8a5902b60d7a0f6c76d10c21f7c51382eb03d9063668b876d10c206320bec6bb0dbe05a642d8882826b30f443a4123814a22ca056ca0906f62b0a039c81f10460a542eb85db17622632038c5ed13c901761db832b005f3c4c40c8204801700dc0058de4803f000492b400b815a2074005802f003e14c443c805d006f1fec0384013861a16da005c0ad106602b40b4802f002600dc09a86fd0ff621dc3728123112e007400582c910f6011443a82fb103a0cd44848223192601cc45990131102185c4d385e303360c94338888f1ec60c440d94135815a048c00e800b006e0b2443d8169005e004c022881d066a1bc40be88ef196217dc4d8888117f2066c0f18645111e3d8c84783ff07a1048e09a85e30246185c0568169005e004c40e86fd0ff621dc03386231a72440c2ed4135824602b401b82c910f6004c43a8c4502d200bc101881d066a08ac45186fd0e861fec407887700ce268431186290c56066c69c8be51b1203247c680b107b20e2c46b88bd101e269c44988f91276268417d855b202615fc2808aad0d1a228481d8319026a0452115c123002602b40b4802f103a0cd40bec6fd0ff6030c0334123815a19140568037059221ec0b4802f0026011440e83351bca066c69c8f6302f605f409185e317aa19bc2a5822b11461bf43a186e506222fa403283d1136217b450b80bb0cad08ae0098169015a00bc40e83350455048e00981691bca00bc19a881d015a00dc164887b02461d0c433822b81861bf2091cde5015a21dc01b82c9002621d417d801f02d200bc40e8335101e32dc4d0877f17ca1bf450b80c30cae228c14f812283a31fec42f4073815a21d417d800b112e374c6584053808a400c3e44037903a00bc0b4801f002600b46c78070805b219417180e71b42152c49e4013815a21ec00f8169005e207401b807100e6220443282e301ce24f41de81d1045600b4005801d0026014a016c02d117211c2115c81d03a21c64056801f005e002c00e8ccf00a5074640e801f10ca252a0bac259242e20642e9823482a3169c4404073815a25b2038c0ad0df9014e056887910ea0bec45184cb1b6500de4fd80ad10ea007c017881d113e00dc3bf80af0dfa014c45182c910f61d0c029807110f2080c20a8729048a1fec43b82a30246195c1f982f480a71b6402940718d761554029cd850e4d00de19e80ad0592014c2f180370d7615542f6801f015a21e4020862f00b901066c285d6806f014c2f18169103a0cf40cd889f015a0b2443c887b10ea01c401b83af1c661d2c153403782d2207444f80ad059221d400f802f066a00dc4d889b5000225fc32b80410f6e00742f6841c808302b41648875113e00dc4d880010cae26d44bf8967136605a440e801f005e0cd429a8539008217b40568c4500b224b4164887505f6007c0b4802f0406207420a8335083a002c00e8e6324ea13142d1829b0e3d01061018415076217cc0208072806f178c0b4881d033602b41648875003e00bc19a8f8d105a20bc5bc86170cae2e6c2fd8c4501d2080c20a8037076217cc6968041883a007201bc5a3006e079c3de889512fa01044928577093d01c60298169103a0cf40cd889f015a0b2443c887b10ea00bc101841511461d0c0388d2d0f6e0c3c4be8cfd1cd101c616487430bc621e462285330a6a14e403880730762079c089849b02a1044e7c6882d0a4a20ba039c8111a5e26845f28f8d105e044c1fd86fa80e30b24719822b1341014e19e889f015a0b2443c887b10ea31140178203103a105403885350a7201cc45184cb0e86203c0f489a713520fe41fd8cfd12fe01dc1a387b911e20b64029845f0c7101ce056887b113e0b2443a801f02d200bc40e833502ea23bc039887c82eb02b443d889f03a205d2039c68500e5074605680d70df905d629a80ad10ea0b240ba865702d220740cd801f005e080c20a8335083a002c00e8ccb11de07a44d4861707f20fec4bf896b00ee23c424e9275058e0b6435a826d0bfe255c38f4071815a21d4164889f02ea195c0b4881d067a066c43c887b003e00bc19a80710d76155435f86fd00e6002c00e8ccb11de07a44d4861707c625fc3dd82c708721ad41dd81d101ae17fc2eb8453085107460e881f5047501ce37e82c902ea195c17d8c450e0e107406b882d10d232dc4d989b1075e0ec43a4891b051201644608072866707d45c84073925a1bf406b87fb10ee158c2e285c711661134263868300e60a76002811081af188c2b4407182ea195c0cd8c4501d2080c20a8d11003a1d0c433841d084601c406b89b1136a2fe44bf8eb11025035e7c6882d0c4e18941ad40719a2200740ba86570e961d2417d8c45082a0f8c40c882f1f6e26cc4d889b50762224c48d897f03ce0a243de88b71182168c14e8071066616ac13080d70e4e1e7437e40d78976107c04b811101ae172c2c285c888470ba41dc8259193110760cd83df1032104c1dc8be88827066c0b2840309a6423c05d80648807496400886350bad0f7e26c86130ce50d6e688874b0e9201dc1ec88f103ce0b641d8859b0f790cf6056823682473c4c7e2872709b2136c26988190022423c091433b8f0a1072195c79d0b5d) (q (ReplayFast.packedGroup 6 0x26cc449887b009a01d42ad887f188a0b146458f29074a1044069833c809b26cc449887710fe0fac24a8c4510fe21ec4da897f1372224409688771366224c4d8855b009904b61f782cf02761ee43a3820e809b146443f83d900ee013446c81c5025908ae04f8f2308721bf2107c4ef057104ce047810510ce21fc04f8c4d136a25fc11683c310f621fc238872f102e349c11a8882811f041443b855b10ce21ec43f8c4506ea027c24b86510f0a1bf421c8623041e26cc47c822b10ea286c2458133011e30043f5867b0d1228f41b68368826721dc4d98875112621fc1f58875136a25fc4d8891b136623e449d88770c4621ec2ad887f188a125409983a7016e24d2115c497013e041443b877f10f61bf421c865f1a2e083c4da897f1362246c4d98893127633f4433887f092a19441e184710f521cbc136822b0b320cd41ea886a84db0f0c361823589da1032115c12f0c46156c622837502660fc42cc886b01823bcc06a81b9065e1fac34941338f0a1e0c19d8347117a08d423085eb1da604cc2bf420f858a3c12026cc4512b623dc28c836d0a0228840264105820a229a0f2c55d1272256c49782ff08ba113c34a85bd05790786269850a820b04142728c4d1366222c4c086bd19cd0416272809f020a26040f2899117ca07820f2c59716ce0d3c55541e1a2c61af43c28783087215742f2833b00ee23642cb89d3155620745b389931322256c47b851911fe078454881c506da140451084aa83c3080c096c1f11f9904164c084e5013e04141168497092a194423883c30e5e2dfc40b812d1366222c2cb85b1119e13b453a412d825e1e143c185e5068e0d0c091c6bd0aba2d9c4c9899912b624e44bf8b7b046a11842f5829f109615fa082c3c30c0201a43d487630242108c58f8d770c62004204fc497013e0414091887f10fa12fc43d80af10ce225c32b812d10ea0f9c068866b07c904b624b809f020a048c25f887f0cae225c43380af10f621f400e84950ca20c2c0e883e719aa03445d589b3136226d467e896712fe325409686928247101c0918add03ca07441aa412383a2125432881231cd62b845718313157e49c44d989b1136a33f4445896712fe32541158b670e062eec3db87b90a1e09241238043041e23ca096cbbb0f6e280c28781a50ae9048e13a8354820b000c04f810510fe02bc44b88770cae156c66a81231365041627281050d7a2602082c19f0f0209b204fc105080e027a082c09f0ff60414189812d0039041624b809f020a1fec24a828f0dfa2ce442f8b2d15be19440f089b3111620041a788fa83c33aec417840507e2002c5c38f2b182e11840f0428f9d76217c43d835515c5041604f87fb10be3aec082801d06aa0c4a082c09f0ff63aec42f81050dfa44c459c828f06aa2b72147c3c31c163b3c4d98cfd11162e1440081b91fb908ae33c8b84820b2b8c43d812d0ff6027e082809f0456247c583422b820a027c2cb801c813f0dd404f887d112e21dc43a8c01136612fc43d82c51d9d027e8368597160a2c1c5808c6715561af404f4105820a08ac37e426d86aa229a115d06d020a229c096cebb10be0d52082c3c3025a30c403485e31a2e09ac115887d097e21ec0578867112e21dc78886231362246c4b386f317760914082422ba0da229c11583ed04da1392115c3c303b20c841ae840c825b125c096887f097e21ec43382c510fa0f0c5d5888305261032096d06d114e0fb411540f38786345c300884701e604b405e835e8457125c272822b04db165c147423592620e5a115cd2307860a4c16c835f13223bcc1368be512a2073c0328643045608d406285070e010a4e372835d22aa011419090eb12a20a4c05e87a509061194259449b858a20ba238c3c308e1125e18c846f88de1bf2238cc311a2e09641ee446f8ff605b222acbe511fe303c20285e50f4e3f32229c67b0cfa195c5f288ff084e10141c5811b11ae2ab481d44398c0210e221dc601037e134c4d144398872197c21d81070c6a18c41e381211651110e3fd8ade88731e7c3ce8439088318d40084319863245a215cc2b90f7910ee30084390cbe108a21cc79f0f3a10c600881270bb50e5e11c80430afa1efa18cc5ad06310b061a185970861041e5bf82c081130e5c044810706f510d63fd91688847180426784d309b64234032842902422e8220fc75b07be18041fc840309a6423220ec62f0c0206fc2ed84d3024242343d442f385e61e2a203c7fb16810fe6300882487cb12ec0dfc62f099d027e40e8801195a264c4cc8991038e06fc4b3897f17ca027a1e8c2ad07150c46188806882db45a4424409f99623b3c3c0851102da027a1afca2d0056297a102cadd165e2cdc1028b3086b7053c33b430195860e4c64383e51b8e38b44ea42ff85fe0c0219ec67b06d10c663fd8af0815b188c56b8ac318ce0e4c1f38adb0b8602b2188c121055d0c3e5558abd156a3c4455b430d8192064407d42f58dce1e3a16cd1871afe1af45cb409f813e2eea153cb4f07ce2b32151cae9150e2b4c64e8b0c853f3f0c34c429b878a39042ed40f384aa03cc1be8016852b08d41158ad684db0c9c0e9832703b21872096c01b14be04b403f8d6d06f908ee26a85b4846b188c203422b960a2c1c102c3ed1d9d07b619f8f8310fd063617d831682fb195c0529028826b1bf468b876d0c12) (ReplayFast.packedGroup 6 0x2d0493886b30c4e023c5644037802e12c400d804d0d0a1fec03e8203006e2d04005840b1d7620bc4d989b111f2241c5598adf159224dc6438393149900de24b804d00361fec015c88922a5005e026849700561d6c03484710126358417b805f083e005c02a8eca802f42341e3846b12aa005c545402b892e006c02680d900de00dc01581ec80df03645a0806f01b204ac56f8ebb00e901be06c8b4101b22b7c09580d91d76021424b801b009a1bc43288b3913c62acc70582fb105e24dc4d989b503d623e4449897f191616c40648a7d008a078c846812d00de027c099c82508fe1a9204fc995055e027c0cb800901f6355458f412d8c5e1d440df412b967603663fd801a810b125c00d804d0ff600ac03ecb4115be3aec59d807595321b2c1aa402b87861bc444481dd06e600ac601838d163e01f460880850462004411e817b0b2212944038a5f0d4d017e3ad86f11a521be200dc04d092e006c0058341111207b200dc04d0d0a125c328805f10fe12fc43d8877058a006c32b80a500ea21f406c8f050d5e26cc4d888f9120e04ac43a839300662754681412b81c21b5c37e40d9809a1d6c25f887f092e18041fc839101aa36e443a888702561bc443581870c2a01141eb814f029203ec2ed80c90db503562a5846b03c101d62ad8c451d9e01d44d989b1137221d44498e63028e22447df8c9d01aa034c43584571112230c2b688828037006c03486fc80370dd4162887b097e21fc622804d092e1944405801d10fa02bc76789b3136226e4449891b12ce224403a88750036188c379859910d6222444182d70276105c20d83b504e21c7438f87eb09821abc0af82cc80eb3b3c4dc88910ab626c40a389b3112623e417d83eb19163f346c8864b1cb6034c22b84f51186236403a818b19f207c202fd06d0266013424b805f114e04b4272405f826612c4026805f0eb6125c9388a230efe185c393872901b2261436b81871af6192460a808309b903663ad87290e4e18041fc84d3050e036403240938eb6197c3948d171192024c765413380be458c034c04d0eb611c424b86d70e42061c235908d0df2267c1ee405fa4be013424b805f20da1394096806924e104b634289b3136226e447c88931116241c44885150b2e1034509830111122aaa034c12d09c9017e836805f22c5006e30083c3062201a41c48b1f0036297a02fc04d132a125c32886d709ca017c14a89b3136a23e4449888b12fe1454206804506520fb40f1812d211a165c58289d3155601bc7e68ba703d60324099809f1b8a35dc2dd4133904a25d468b409f855e205c0cb80fb0cde02c4299818d14f61eea02fc497009a1b5c04f84e5025a180436b83ed105e26cc47c8893111616c42cb851514ea2aac0228fcd174e078c0f580c90c2a017c090819701f602c40c681b9047a021477e838e825b1e040cf409f8c020f0c5f7831100d2300c06f8b1f00371dbc608807d0036137c2ec404d809a04b437e404d809a110c1a1809e813b0274190409f813e110c026412386da140204fc04d080e027c02681d1100226445f284b124e20744400899117ca23fc4c985810ff62b241818ea9011d027e04f812d1681027e04f804d083a125c0e88133092a19440968581165a20044c88be50c3e3134400899313c626f44c88be5080a17941c5892307b2266c44888ff11ee20ac23e812315660bec1b581e51cb6322c7e684550a02032c1664123905620044f1899117ca10144de85e5068e266c44881bd15320b5c09d8239024506f641589bd100226445f284050bca0e2c46b83d9119623fc4c9895b1116080c2d882690f660b54182899d15d504ce59d812d8ff601360268002813b076468b4055a146345a026c09f092e013404e8055066a21fc0058341067e04b40228b7f0dfa1b9404487290e560f6c25a85ab05f102260428241048607647404055813a21ec026805510ee156c4338497092a194443f865719aa26e444889b512fe26cc44988db07ce311405289371166396451581ad0cf6034c2808895118a008403a83690d820b5c65a868b043501d616783e9027606f202ac09d10ee219c43d804d013e125c3bf87830f0a1bf402a89b300ea122c43a83351126156c32b887f014a0d0419f812d1166011437290650cfa19ec042811b048207ac81d407590ee156c4338893014a22cc72c867d0111015604f877f10fe195c1f384971e0a180402a848b10ea01d4096c34112420cfa02ac87b0f0a1e0c43f8427068e230c32b83e70ab6219c04f8651025a015448887b5083604ec099405590f61e143c1887f084e0d1c461865707ce3c14300833b1d0a1dfc2ad865100aa080c16b888700ea04bc0968911083604ce2cc818a825b029432b88ff033a22c472c80898cf6046a02ac0a51186232c32b83e70ab63114328812d12b224442cc85831bbe154c480867d0a02241c044805700aa11843a2818b0d3232240e4412d814a114c458409d809a027445389810b2e2c1c56186bd19d2335204ec09d1301041e0de841a820b06b40f8409d914e01342cb8b0706862d9c5f38ac307ce2d9c4c9899111fe0b04047c5b1014101d65bf810700c6268a026c1050dfa041443b808f026608ac4d988f910ea156c433887f06ea027c24b86510872188c245804d18021fac34483170af20272026c8770ab626c428c848b0c46))) (q (ReplayFast.packedGroup 6 0x38430b877f2262409a039c40b010a032c005802d00e5038600b819b10ca10842a886dd0dda345c3e18eac80e719e40058aa5156615741f9860d0b5a165c0f58aa91556116c03940cb810a3bac79d840b001600b4452408f995e1a4c52980a0810b01d442e402d8aba071436286791975004e016808f002e021410f801322d221da009c02d002e021410f801313f633d2009c013002e00b404780cb043e45a2065c013011e2d6204fc01710c6032a009c829002e00b4431808f10ee02142cc886b0336004c364402d805a023c00b80951bc900b600d86fd005a02160478de4805b0384016801b013e21d417d808f10ee1554042801d01e7225c077c86708be0a02070c40d011f005c047886301de09940ca80e1224a03bc00b808f10c609940ca80e1046d03be42a80e1811e038400b819b04ca0d8c2ea836481c3023c00b821f0fb1032e4a5876d1842181463040c3903210fa047c7fb0dfa006e00b801b10a6023c07780c301c2032c20640ef802e006c047864f179e0d5c07980ef00c903ce00b801b011e3ef41ab8cf0811f005c04780950185023e00d8ad10036030c3fb80852262023c426882901c2138417d88b112b2165c0b840e18ff2006a047c01b018602143fc808e81871e8400d40ad888a14b200dc5a9003501f6320807c8037006c5ac801b1c450286767878107c60a945dd409d9fc6377c18183f30a4501f626b843080931404348401b802e025400b8719003616c454385ad15f600b45518017009e2af417d8b37169e2d2439888fc805b005c0168719023d006e00b8095002e1c64056885f002e219475d801b00162cec4008999132225fc5f2915303362ce467280e10c2e039c338401b803602b442f801710ca012459d80cb1b7e030a00dc0ad2262217c00b807d001620044c9895b013a047c050802d07220ef40ff840b00350276056915280fb005c1e68357013a01f2061c801132216c45f28a6f1c7e29fa056c0170e3202b43fd80c281c31e046588ecf0c2e0f8c33a843f0a6638aa06cc01710ca2c44065c35903360d2a061c6c3002e21948b4840d0336013c8a6899313222f9406586010186123433840cb8aba0c3c2cb82fb18ce24ba061c017077a066c432860102061ffc6d087770a8a20645db40ad802e1c643fd808e8143005c08f82e2811f005c8b4808f0819027e00b886514f102661b180c281271c4c38a82d307360de2019c033020a3f8a024c01710ca0124616408f823e00b2042c719002d012630580170e322194079804880fb075400bc9fb002d01d60b08de480e71b7424486b880d319e439e81c30d25005e03486fd002e363a034c069002e4042034c7fb002e2d62024c3c3104100de8ff8ac9156615ac41782a11419006e47b8e51125d005e00b801b006e1bf43aa878d00ea1ca201bc01b002e218443e813517ae006c37e801b10ce225c25f887d058a21fc00b8037009215a202ac78709fd012605286570ab624bc45887ef11d2240447a890b11d60124527887500160e4c6458fcd1cba27048d9837903563ae41248eef117d01262ad80a50cae3114311817d0de61e1c3c484c3048e1c5c09f85cd0bde0434334401b802e012400d805500e601a403e8b4080d3293c3aa88611e762f6440f80751a2a01a468b407d80aa2b7c00b804900aa01cc00d8a4f00161d5438388610f5a3cec258840b009a002c4888991121e16b455984c9141a0b1c28b8af080eb21847d1813711a101365f288ff0bca39542b5401b80aa2d0402a8adf002e01f402687650092015403980370b02218400d807510021aec2d6808f24e226cc47c8084811f1dfc2668af0810b1a944c78ac880eb12c44c9899100ea2f9447f87eb0bca49c46078e59065a395456489e3014206b41c58b39019619fc248407d80aa005c0248073006e006c56f840b001644c425885810b62157455984c9125e22c42088393120226c447a86250c4e0c5493880b309fd01ce43086010c5e01ca03ac9930aba2f4456440558ff6012600b886100921d5452780551e762f6440f8d151a2e18041438069852216ac395854109b9015600b8049149e002c3aa886100aa01a401b906d002e12c44c88be5130a21843008fa280d3243c400840d22d21aec2a8804501321f7202ac0170092293c00587070f5a01a4258805500ea095a02ac861100245a402a86bb037501d64c88be511fe49c4607925f0816002c1608e5505e501a63c6875510c23c4c1098d17104e42342a78a670dbe18da024c017009a0124836404d949e002a024c069002e013479d84b10eca21848b485510dd213343f3877f00920b1c15b9271002226e42978891114e193466b4069802e01343b288610f2d017e19a800b20de07b2026d06d22c6006c8b48017006e017c034804d0b2e01be4678b0080d318042a888611046207c1ad8c2080bf45a400b80558dba1544430840d00aa01143e88a590972120c3ee876b08e501364c98991120e2f940268a2280ab1b742a8840d008a1f440c884b90906156433b404d97ca02b417a40379e76005a00dca4f002f005c06c86fc802f005c00d87fb00aa480402a8017092e013400d80370ff61d6c3788d0d0266061c4c486a31a2a206c1eb84670c2a053c8a98045042d015624b804d0036005c01b87fb0eb612c42c080e108761aec37881ed1002264c4c88be511fe) (q (ReplayFast.packedGroup 6 0x250c04285810ca200dc0f88ac90002244c4d88b3915322b7c8ff82cb03f507c60e380850b02194400c81f1000226c435980011362240417e84b1181e395434d808683e318bc0f84037838e250c3d687071592000448989b115be20f401b41fb907a18ca0f8c5510b62316453782db0729071e042801903ca167400c808503ca024400c808503ca21b431781eb10021aec3ec87cf0336000433889b10c06059417683f30eea071a0f5c99300022b220f2c86d0c5e3cd40f286030ee90796436862f1e6a036c176816483c310bc34d85570b7e0d1a0eac5f1101d0746273899f1c9d07367918d210675071e66f87de838b1e1419d87a307f60cb20dfc5571f160d1a009c013079d06f600984f88347004c0d141bb8026177a0d7c013126506b6009849882af004c0ab41ab8026124a05fc013017d065600982208313004c6f041878026099a0b8c01310e105ae009887282d3004c164416180262aea0a9c01307c1053e009877a8293004c3be413f8e9e1d3209bc74f102209ec349413585fa2fb2099c7490be2162a096c38502570cac114412597ca0fb4621882f181e05ac2c184fe82470fb4131411d8f1a1ca436e8551005a1f8408e9030820b136c396409f8bca18b42ab840080e70664039402d8aa21b743ee4019813e1bf46c7800b0fee00b404f8019097e21d4433887b024a26c408289a711f2240462287fb10ee156c2c782fb1d523e3445983d90d12048a082c0130592311442781050ff621dc690858f1f1a0f62092c013059231145fc88f7109e27fc5b481450ff621dc2ad82fb125e157c344836c8033004c00c89b112f6240404f84bf10ce0b24016887b0e8621d4622812b134e33f449d812505f63aa47c680b70176079c1a885fb08c21584059857e8257004c25f82c9188a213c08282fb1d523e3405d4125875e071c523410593fe2da40f340bb87b20cec60b81888033004c04f8867059200b443d874310ea256c5fc800117722ddc40788111ede195c43f85e307220bec2bb892f1c86225c44187fb10ee10342ca819b06c621e41928d8901761f246a08019138d027e082809f202104166c7809f802600b404f812513be2cd45588add103a041442f8801111618643cd4125805a027c0928ab301ee2cec1b88ade824b00b404f890301863af41b887fb114d030e3fd80d8813f27ec016809f0072002c596885f082a278c07b8b4105f620044c98bf9109e27fc4c888ff17ca26644bf80c30d36395459d874316d2079c2d1811f86761ee204fc4350016027c082c5970ff62c0204fc7fb0026165c01c802d0cba103427289d30e861af45b38cc10186264c2f685771522256c000829f110a1b941b18ac3037207340a9832b05d2104a016c09f005a2172073c0132345027e01690111b1e00b6016809f0df900c62fd8030816f0ec42fe80b7123903861d8854d028214ea04fc9fb013d032e0908d7304e5027e04f802d1659027e016809f107102460098090813f027c01685510196039c07b80e10d763d5c36280450fa22d044f181050972120447c84590ab2108456f8fdf066e1a3c344856f04490386016809f0196039c07b8b4101c200b4400888b13c6030c082c55115321bdc02287d1097212042ac861908422b7a07bc013167d039e016916281c320741a985a10fa2049419c85b681b3004c32e40cb805a454a04fc02d156500ee2bb8690805b1fdc3fd803b097e21d44338b1110ee156c2ca88790dba154400580d90f1a027c00988770b2a21e42ad84bf05923114441802d114e0b142fc402d8026220c0e2878d05f6154436e82c9188a21b421085a1005a34d453387dd0bc6185c17385df0e5e094c0a580cb01c2195c5d081fb20ee20647a040e1873e27241f988f9035d032e458895911ea032a06cc01305f6219c1648c45003a225c2cf88b110fe25644d088f510da10842f1881507221b2444181c5019715ec34b403b8fee1fec00985971206002c01d878d22d219745808b0d13a6030c54887c7114e126417d83a90c3215e42b787d511661a242a640c38d8a071407b899312b62fe447b836b13fe213c752836d028a009c332409f808a1f4425c848307b634cc239403b9622240c3fd80130b2e19448b4819f0cba2c045868c670e72391c5488045051600ec4538b75134e26844498be505f61a6c21783ed00e218ca04ac5d709b610a2039c3bb018500b6436878d0dba154469a8a670eb20b9c032816503322e7c13e84408037049c1c28017978e0592009c017010a025400d8073010a00b400980d90df901ce0428a4f0059006e042802d149e006a016c017010a1c64016801b10ce21d400986c3112e20cc00d887b0026220c43e821512b2259400e80850e0612ec039855b0aba06fc43b4073802605a2016c017010a1c640168867112e027c43a800b10fa15740098883002e021409a8309038a0bf456d895911ea38dc5258879084221aa016c09f002601cc065802d15461fe401a40cb80e62cdc3fc8980805b01cc065802d16921fe40cf402d85f6004c1a9802c8197213455e4073802e02144328013105201cc2d68a8f0aa216c4535819b08420384073860b1a2e1b8c61082ed0daa1eac869843e80e701cc0654103903200440c9843c819702145968b8901c227a2039c0851e76021400b80cb0336102c0398acb0aba0fcc28e85a10dda) (ReplayFast.packedGroup 6 0xa6378802900a5003659d8009801627ec01e8003006e00f4006800902d221d443f8877058a3b92004c037007a0024006808501ce103400c85ed114e45a42cb83ed03562aac05f8cf7016204e4022830c806f00f4001803d081a00dc006803d0aba0024042801903ca07440208875003a21f40b482fb10ee188c2f685f500e21c4c65b404181b2066c2ae9169033e3cbc2d085e30c2e165c4e98aab05f6010405b8901136220b40f080ab0bea1c4c038404197f2246c497880f0e1e171201bc03d001a103407480370962000c020816910ea21fc77288768083039c20580410c46189c31288a713a62b0c55581ad027a1f14059889309fd00de00c8085001200dc006803d000605b4205855d0b42108430b85e3008e05a462288750cae007443e839f00020fcc40a84a313621d5c4d08e63106a1a0448289190125011e06c80418b2e2b0c00f8aaa807b1fec004401b81c620b2004c6fd22c620e400d8009007a003404280190aa21ba48a980470dd2154431d819101ba19bc2c8801302ae01041be84a5133e1aa2023c63b03220374022866f002601060f189dd01f5006e5a088391566454c04280190012003400d89e301ee2b7c54c85ed0979006e07486e90aa216043e884850022006c59c89e301ee2b7c70585ed075204f417d80ed0e463edc44980b302be015200dc75304f100260049169001200f4006808500360ffc3ec863b032621b406e90fd0ce206042a7814b0375006e0048091001200f404280190fb221b40cd82bf05ce11b451d8391184614dc35d85e30a9900260428019007a0034004804122c500268b186e910da006c028805b008e10cc004908f0856341a02dc01b0dd2154443684b703c612140dd801105ce01ca004c86d0b42066c236800880a3006c436805105de1f1c0dd81990daa01ca01ec6fd168203dc5598ac9007a00643428001122612c44f1810915bd00f601e808500b649a4020906c80b700f4042805b0b2e2aac2ce8041832621b42a8804080b700f4042805b01020244040819310da154402080d8810320e40c9886d0aa219d430b801e80b7064c43687cf0aa2424c020c63b0ce900f637e8839168203dc042803d0bc60034559801915920bf41cf8cc3139a26840dc89050082016c59c8adf23fe20dc62387150269016e3748c38808300044d891530b42185c92a403d907200f44a28041007a0214836840d01d2006437485510ca203dc00c81f12126250c453891302620f9c77087530f223c2a020c03d010a1084206403d810a00642a8800d003600f455e8161154a2a9c4a185ed07ce327c0208722807b2d0407b80850032006c5648943000226c401e861722cd00f600d85510cde060c00089130962106456f401b8aa221b4797866d033200243ba82e701b500360428019001a00f40b48c4510ea12fc02d87fb003605e443b887f069a21aa02dc03d10ea0064006808500b600f443c89af0019016e0b486570002244c48084bf0d0a1fec43b83f3025221ac0b981a28083185c0d8403d80320034369808500b605e40208635024e07fc09386350102006400d8551070a17fc30181650eea17840568047023a00f426f40ad8da60bac0ed87711a121a9a020c1790da6296405680410c0605943ba821502a60042020c0ad00821b4c318820e815b296436985510426154452c86d3015a011c01e8c5903a2087403281210a5a07ec2ed40ad94b206d400884a107061d4c3ba8767015906d683b8631047607d4214417980361b4c0da8635024e05e40ffc3850bc2180c1ce41798322049c31a80810da6154421282db0cde1dd42ff816502f21dc426f85e0836b1b4c52c81ff042a0044020860302ca1dd40a9c2e10fbe199c3f0404194b21b4c008804100361fec1078153024214b44df86b913ce06d41c741538da61dd433083d305c20ac40a98386842b1b4c2a48631041e084e10e816482f30a340bc420f8bb6175c090839c808329643fd86d3008200440fb84a10dea1dd44df86030a59010636985490c6201043b4816480831b4c02085db02421dd20ffca5900361b4c2a884250272316410e81d102ca019416d852d03f718c426f41398aa21b4c3e88045090e12e400881f709420b94350836e803704e41ff801a827321b43698a59027206640fd413990da1b4c52c813903f71dd43ee87df0a9e1f5a09cc86d0c060eec13e813883cb21b4028908f0d91016e02d81e520d9016e006890303ca03640f28085001a016c00c8943081a45a407486d30ca215440988753065604743b884a105d600440b2863513a104c68498001122626c4453819f07ce283420c8cd50f12303c16381310efe3d8487241e58ff6003202dc7fb00b603620b9c55110da168421086350c06059452c876080b71fec00c817300b645a20b9c7fb03e100de36984e70ea605cc60a8e4a801b1bf45a08ab3006e00643428adf01ee278c705813d01da23e42bc800d024500de01b80850032458c0f287d90c5e21b40cd90fd0ce2153c2a48165211e206423d403796821bf401b9169006e021400c85510dd207ec0738945128600648498001122626c420688a707ce3a1466a84170c2e1dfc16382db219107ee06c801900b625140f8c0012125016e4368551136210342d084210c2e180c0b2882d0eea1dfc02d403781ee20e401b8ab2838f178c0d84037838e)))) (q (q (ReplayFast.packedGroup 6 0x1fc2dd407782ca022c14d405b896210dc02d80738bda08bc031c58b134e268444e888b17ca3c14037405b886e0594029c009114e014c337819114b21f8416386112125014e31a8a590fc20b1c308853e80a3008c00486dd00a2014c588805580021544444835d008a198c25c8507029d014e0008051004600246b989211621014601180091622011e00085510dba0d7402287d121d60a2c2418047017a0e82026c9a7166e222c466404794b209bc0084039800200240278b1080571fec00440239086002200fc0010dd6183a004c9fb01ee2d040008023003e00244f18ac9167614ac015880080472d043d6801f004612c45648adf07320c0c2f68ef1106e311c4d08905009a1c54508401f8002007c011800915be278c5648b3b0a5206a4015c05100561f4a00fcb4122c6008c56f8ac9073212c401c86510b0218bc00f89a1122227b420c85ad0bc6060c8278af080732fd40118ac915be47fc59083990ca6195464f403395e21b3c54c402f86420002004c7fd165a2d0400080f7004612c456489e315be003435d885f1eae25048088551005e002400a87d0805f194456f83990b0218bc00c89a1122227b40e3841880330fcc1818be511fe006450b4023800220e42d8804f14f9007e56483f306062f9447f8505003339546078ea9010d00361cc880119c6264c4c8899b129a17ec5fc8be5112228147428cd5107a0d9c20b400b8e5e10dc3c887e280130e6453e8303001224044898ddf01d61062004c39917f2241c46e8f8506f61a1c1b040058616000600580050002003425f400180321a14002801f10ee20a4004887b000221fc43a8c4502d20b14076813d11f2224c13183eb122624445fc8be516ea31fc719858f080a1d240a08658800b00e4002801f01cd001600287f70046007c8364023803e008c000881d010200bc019891313620fb441787b51dc100ce0118bf911ee31fc2bc8336805f007c040802f00460ea4000881d100215344c98991133617cc5fc88f717ca224471981f3107a1014020402f805e000440e80091002264c5fc8023075215345ba872f0bc600142cb8b59025a06ba017c001103a014c40040238002229c00fc7fb000900363fb800593f61bf45a080050002207407b8ab300321a144f18e0b05f6186407685b111f2224c059812319160494488400595be000600580230fee002400684bf10f621d46228169004600643428001003e0dd402388770c46088c43e82fb000a02dc00dc7070bda157400d882d0e921d2c4d989b104b60a24459891b11ca23040d385c516c611340ad829d1155001617d80b70bda15743c187850f021dfc472890113623aa419d8077117a01544d389a1116624640d385c50222113400288aa803f0004011800d097e21d40b486570ff621dc311801e800300340198883008e21dc00484bf000202bc017837510fa21ec43a816900b618ac31482fb03de02dc031405b801a011c43b855b001212fc00080af005e0dd443e887b10ea31140b48cb111de26cc4d885fd0bf6224c5fc8e33028a07e445d82fb028e398c2bc849101a6029c1978167022900ce006804710ee016c011801900660332031c55b05f631140b483d9117a015408a89a71356398c45986810236063a019c099081900be0068063097d000600c802300b60004048908f00660f7c01740338122423c3af8df102ca01ca000c00d008e21dc00484bf10f621d40b488870cae080c17e8001120226c401b84790b1e01dc15988d91182007c6ef8033013a16145d640918bfe1d7426983df080501c62ff807080e7048458f803c80e31d7406a406b8c5e123a031c87502d21f1432b405b9bca011e3fd80238dfa0036035800d008e0362006c00b008e103400680470012016c0118ab7157a2aac544862313961b2c67289930efe23947474023808e41b402d800d008e00240568515132626445fc88f717ca38cc225802300e6024418f405b808e251402d804720d9016e056800d008e002428a899313222fe447b8be511fe008c34d8f8d0162016c2c7805507b1016e004851513222f947c688ff0d3626644bf899317f2016c328831f0c6601541f1833b02260f6467287b70a1a185c39781af0826485c03184db00e102c60048840815b011c040400d801a011c20640938b4a2a02006c0470019024679181cd0f5e07540f3400d801a006402d809922d1020600484e480e717b42ae8801137a264c4c8893917f22f9447f86ad00aa3e3434d83d880d71fdc006405b96b2011e3fd800c808326f40998658801b03dc0058ab3001a458a014cf311856009601e825902c9008e01180250319003600680290ff22d0402390bf2022003401487f91682011c2c480410031011e17d8801026626f4070899313222fe45f288ff1c663e3434d8e2680531604023800d2022194400489fb13c62d0417d802900a22a644c9899913221b2c0e081ef17f223dc4bf8be511fe188434d863307c6016c5b480551c4e0cec089850d213a1cbc92e84d3211e0e1c035838880e30ee40ba8d410851016e4fd8b411672282c0de88088053454c00c9011005220e202ace3316d2213c0f340479566011c8b1405383e2264a023c00d008e07ac028c9cb1531011e00c800d20222b24000899310021624020c02922a500f61c28607002100a61b1819b005100de31583f71061) (q (ReplayFast.packedGroup 6 0x1360048435009a005400f86850f5a013c7c1809a809b00040048003002a007c02780790da636d404c8e4b199a01340eb8165238e016414d852d0505026600087530eea0f0409080c11f12297a03cc83900130054027800300ea154403c8b410006013c00a80750aa201e4004916280f30004374888900ee109462c8f4b00ca03047c4807901321e3406f4099800231647a586e900ee029c06f40098002027404c80750aa2194400a8889009e000c7c180e906ea1fec56f855d0bda382c04f89b3136226e449d889317f2246c44886ad1ede3e5c7bb872f00122a648408b39116a02ac14488bb118e02b420d820d060e3922056c18b02c605740d3400980021ba4444840f03fa029c62c80091baa1e4403281190309027e00080151112000c04e804f1c1602642f68adf00ea15443288f830dd203a41ba85e5181e20bc3bf80a71532278c59c809f0f12230c1ec88bd015a26ac44882d1016602c44d040b3825e04ec3ba8f0a8163246447f818b0402106c3f6820d1c9102b62f28f6f0e8210b2053c0010ea612b42078c06813b000404c8075002a22240278f830d0a1eb4400899313222fe45f2809d10a23dbc778809b114e1cbc13f83ed0bca0474607842d033d0276000804f002a22247c180990d0a1eb43fd809b800a20044c88be51326246c5fc89391116013c074800306ea15742f686ad1ede3bc413f8adf0bca3e5c7058c0f085a191c37f84f309d615fc74f809b0171026603a8003002a022637480770112024e0b28058811300043748c591b6a3d2c032812101823e2406f4015802a00ea034c7fb01ed00ee06180f6802b0c6403a8015009e00ec7c18069113a17b42c58097168101a60278f83092a1eb401087fb0bda025c049858a8043013c7c18f57121e17b44cc899102de22345f2843713c61c1c596804f1f0615340748adf0bca0eb409f88951c162a642b58021043220ba013cb3717f2256c21b8b49145e2ee433c8069028e3bd401340598112000201dc075002a00ec2cb8407161900ee0278f8300761fec36e809300b2162c04bc72f023a10da049c597210901662f1804f114e0fb42a88801132626444cd895b17f2259c5f288ff1122310c41786170efe19bc16d81830832106c40682c70fc235cc0cf8059130100ee7c180031eae243c4c9895b17f200ec40980b5072200960658b1f004a0e3201dc0010bc600ec044c0cb011100ee5968437226200ea02cc0050cf2203c0a1800306ea3cb450f84f1026e016412d83b3125a239c1f68c4306aa129c18287890551005618c801500e902261e2803d09a6072a02ac62f0bad0056023801522c5006600c89ea809f000402783188007000c02a808908ed022e29086bd215502263fd800300aa021e1a18ade80ab000c04380551b7d021e00080550006013c155405b8f3a13644d2405580aa2c44000800f22d21fec02ac0010006016c0078838808f000436f8921008e35cc02a4083800221b417786df0b6e1ec41e4854f1aba341c52c817f1c6902065008000802b00043e886f7002901fe30b82da80e71e446b987e28057000417382ed00c605940158cc51c69018e318844080b70d2453e40098dd234f2001c003001201463fd80e6809b05ac31f8226807f179402040398d3e0002006c7f50001000e001800c806f1124399851c80570004436835901ca066c17382ed04fa10f4008817b0c6a03e471a80c1081100665f18b7a801b00ac8b4400380121fdc001802b001a00642cb81ae803300ac001803900320132006c0030072003401580190a2a264c5fc88a7007e424a006c0010012003436b840f000600e43fd84b1003214544c888ff006e1cbc02840378002002400686d70e421a94235846703ae01945f9808b0342424c0648ca480330004004800d11122c42006c0090fee000c01c800d086e00ac01b400d8072000c015805313262fe461285ed0056000c01c805310a2016c00c86c311c61d0c006405b8056000c01c8037806e014e2728b6713010066001900b0e5e00ac01c81710012264c4c88bf911fe214461285e316b2194402980190545014e00086e5008a0d7404481010e5206445b14051800600e4026c515006f264c5fc8036801b000c0068acc806f229c7c29092801b000c01c8b4f16622b8c153800c80332f9400c80370126163c3f9402380021b5c39082df0d49000e00487f700122c44029872f0012014401c84b1004615443fd805b00061574453819f21263e1418186111922269c4d088b1021e224c445867f0d0221446e38d5b100208341b440038046154401c80510012014c3fd872f009a1dd416d8617114e424c8118002809b229c849804d1f0a269c449888b1f7e160c037405b8e5e12c43a9805b0bda018c407405b9ae61d4c39782db0c2e013645390931f0a408c026405380122c4400480230072014408e84b10aa21b743fd805b00ee10dc039805280ef36d40004053896210dc45380532126178c6718611113a0b1c65981e880b7000401180090ff603a401c8051023a12c42a886510dba016c62c8ccd1c96109403281d7025e025c03b855d00fe178c453819f212602041cc830319221c8c809810d0cfe1a040c58851095d0206453819f21260e6418188dd134e26844598905170101fe0008197017a19bc03f82f10fc2296481c811701fa0c740ac407f8106) (ReplayFast.packedGroup 6 0xb1443b887f097e219c01580b52066269c2c18cfd11260a14348402b800600ec01f82c510ee21fc2fd85fd00561a4434b8209038608440298145118a00d44d989b9112622440838330806b000c43f84bf006a126a015c00300760b1443b887f097e25644b08be51122126c607842705a21e2402983d88033000c01d804f008e154443f89fb097e006408e86571ae601fc811400b809e2c4401d800300aa21dc042886d10ce013c00a80831106016443c804b0d8e00ac072809f0172030c052854f0bfe38d431a800b00e603ca02cc0150aa2168421082dd00c501563fd804e80a700ec01f85fb0bfa079a028c03b188623944d8404f80061bf2026c0110aa2027c43680151b42168408180130a5e149c6d8806101f50106001803b007e219c4b98a05028900fe0018c44806f24c45fb4035884e155a013c971015500960bd8080804303041c483870242260a00cc093014e0092004c01100ba00f45d2816500b62062001c0031622002200bc04d066500461fe825f01f900260019152800b189c1fd8830800700140018068800b0364001c04f0012004400180050d76005c00c80df1f0e196a00cc017000a000c008804f0012022c2f68c8300a5005e00286bb0022002401380df088d00162cb8005000600440278ad7068617b42c54005800a004401b859709a100162cb800500321d0c3978003006e004403a8651009e03a458080e31f06339c4c8888b17ca2b5c548840505ae0fb413440058022013c453400380220024002844713f60044836800300ea013c00480051f0600fc2c585e30022196c4c98bf910220e440208019133225fc4288b69028600844cd889113222f9402883ab03ce00d47bd82d70f06005c19d405186ea2a3406d826b0bd201940488e6a8083048405b819702b100fe00c8021002201d4004804f000a196c4c98851133622445fc8f83000627ec01b865101d21cbc3a4874b007e2ba423191b71f2e0b5c048812b051203040ad8127118e0e240c58cec807f165c39780190012013c03a80050022196c4c88be5006e19440018ad7035e0fb4202812b02b618ca010c01113f60064010803f20d900860088020807f006400285970022013c5808ad713a601bc8418a9119820b5c4c989991322266c2fd85fd17f225fc5f2889113b63dec67f84050f06144c00bc5731dfe106a002c07513f600dc008804f0012000c00f8109000a1aec2aa808b008a014c064899313222fe45f28017101e178c00c86bd0f36081468d86170129005e3978187011e04b40938c29002d001601b801f0212080c4fd8011007e006483685970022013c5808ad713a60d0c1f68ce70b1625344c98991111617ec4ad8bf917ca23fc2ee881113b620bc46a800503f2071422e82ac807f009c008810d22d100de0089162804f004400c80218e86260200cc01100121392008c7fb0032002400887d3021a00da008c003001201d400c8021009e009c7c1858b1002178c4c98bf910220e442f689fb0c5e004402a85db02e219c427e812101f2019407a809d0161009e0108019009e043c0868391102212a476040218ff600240108027006f42fc59d40278ff2000c027800900ea0064397801101d200847c185ed0a9a20042ae899312721ab44cd8891123609fc32880270e9200dc1d68289118e02b41f48b41100226445f2803e806f013c56f402780120064342809b169d0086001800900321cbc00f8051021a03e406a86ab08d2471c05e8f4f006d00464fd862f02e200442ff8165018203e404e825d019605dc07882550b221aac22880bc802318bc02a85db070a19c4336812109ee147c06080f900ca004407a809d04a2038414b40198ff6009c00c800910be013c2f680868033002442f8027009e17b4035849500b23e0c2a6827f00321fe452840198012217c0278f831002264c4ad801913222f9456f80210bca0eb402040598ff20162035c00908921d0c4f440598012294401380090bda000c0c3872f10be01d40278adf07da339c1a1894d132626442a6895b17ca0e4413f80190bca20bc3bf8fc500b21124020cf8d0081016600f818701ba02ac0178ff7017a01641c040278ff6000c027800900ea01ac42f8027010f021c2c54027801201d44fd885f009e05c431780030bc617f402a83850ce219b40cb8ca909ee147c0608065002209441c39105056a2b7c673899313222f9408a80991c8a009c2314099812a02645c84115803e0164469406b93f61cbc0c3806b04b2029c1ee4113803e0422047c72f0256061a000c08f000102860508000800b0014161405d80ba0002088cc3b0001043e5128000821b222400041098ba20002080c2bb000103f6733800081f713ec00040f99ab2000207bc1b700010396072800081db0fd4000406d80da0002075c40f0001039e4018000817b02f400040e394ba0002007c00f000103865b0800081bf183c00040dd9242000206dc005076503567e880008197442400040c9a1d60002061c3c9000103067a58000817f1ac400040b98796000205bc0c1000102ce00281c881630c9c00040ab86460002053c3bf0001027e1db8000813b077c000409983a6000203cc1d7000101660ec800080a30774000404d839e0002019c3570001007e1ae8000802b0d64000400993f6002402880f7001300249348009002a007c02684350065))) (q (ReplayFast.packedGroup 6 0x9dc007871f0e3a19fc00889b512fe1eec2878b83008500460018013097e3e342c78d2104661312007c00b000a000c0048013000e12fc057896b12ce26d44bd858f1a4206fc01b400d80160014001803b0026001c004803f000212fc0578657014a38fc1f989b3136226d40f4889317f225fc73c8d5f0746014c73185fb0b1a07e4493800d1106003c43c86cd1a3a02a493a8535098a0f6406386810922033c81d820b1bbd003e01d80090026000c002800b009e000425f86571c7e26c45fc8d5f0722003444186d70ff621dc1a2886b002a008c01780bf03121a8407b8edf0e010036006804e8003000c002800b007600fc0048007002612fc0578867112e004432b800110fe0b1424d81e901a226cc4d884e919fa2fe44b389db23522eec1c883ad048a096c0bb88e7053209340a381a50ae21a5a000c0050006002c01d80070012004c0088657112e219c25f8415001e220c36180310002070c00b89a9134225ac5f280a0802f000c0048005001600ec01f88671a0246a42fe80da801f000c02a88770022195c06680050066027c007802700d90046002803b007e001c00980030012013c005889710ce12fc0578e3f07e626c41bb81e901a22fe44b384e9235228145dd83a3028a092c2dc856880130014001887c800f001401d800b00062432002c04f0fee000c01d804f007e004c0048375000e1a140028883097e004443f82d700aa21dc00b8623058a07b40a689b113722fe448d889102760b4402885ed16d21dfc5b181a70512006c0ad88c10145005e0088009000e005c3ae8df1018200840908b1f071a304439285e0802f013c0018007001200440958f13024e005c43c80190122018c06081771742096400e40198006054200bc04f001204ac09380070dae1c8407586a508d6119c0328079004a0082008c04f00060024003805510ee1664435801501f21d7401180cc8013013c3fb8013007600fc0018657000a220c25f80a507e6002443f81ed1fa62454489891111262fe45f28c0f1d521fca004c003097e195c1f9800908de000c01d804f000e1b5c02a887702aa1cbc00c8b108013013c00180850ff621dc066804f000e1b5c03880eb00722c42003c04f0fee004c01f803b0006013c00384bf10ce001444180d700f5001e00180130076001c43380051106002443f808500220f8c0f684750722005c031817704b2098400ec1650129005e027879f009e002c789825f163e041439680c509a62e2c0a440118016000c02780130076001444182d70d86219c014877f16c63d6c1c881b28013013c00580070012004402e819500fa3792003c003000e12fc02a88770076004c00580030cae001436188670e86220c0548879063602941f9802d01de33f4449867b0cfa39a408d903b040e0cba003c00b000600ec01f8013092a195c25f88670e86001436188830e0e015443b855b015202941f98de50ca2001c4d989b1136a224c4598bf9120e25fc33d867d16d201044b98a0511be115c0f3824f01a60dfc81d832f0216082c08f4007801600ec01f800300260fcc00286c310ce1d0c44180a90ab634842c783470fe600b449889a9134233f444988b312fe067433d811b20760cbc10582070f7e1a642308042800b013c3fb804f000a044c58840058016000c009803f007612fc01582030e0e219c00b855d0bda3dbc4d389a9134233f449d897f17ca24647c68005003e21e42aa845f1cd2007405d857f0cfa232c49480490166015c003401f8076000c02784bf002e00ac7b789a117ca00d443f814d0ad1005e24b803b009e000c25f802b0ff621dc01a82c5008e005c01e81e90bc617dc04a88810c6a16645b1801f10d500f60278003097e00d416280470ff61dfc206801f809e000c00b887f0ff61b9425f8045003e00f44d08be51886379430b80950bfe0594010823f1852441201ec03b0006013c00f80450dca00ac7da880f1102178c01e8f3103ee3fd2023c0130076000c027800b006a21fc3fd88770dca219c0158657014a03fc1cc902d2046269c4d0877f00ce224c4828a2b06f221ac1228045003e03743968105172a1ca406484d3017a04040a44035809e003c588402d802600ec01f89a7136634843f9402b802600ec02780030e5e1d0c0718866803b000c01d801310ce117c2f68b6c803303ac351846b0071004e005800310f5002e02787f70006015443b80cd0076000c0098019097e015443b800b003a0b140aa40198006015443b80cd009e0064588400b810a004c005804f0ea6044408e40198076000c005804f0da601dc62c8065010a154425f801310fe022408682db0cae185c811872f023a0072009c00300aa21dc005804f1622165407688788017013c3fb80030076013c58880850026002c25f82c500aa21dc2ca815510f2011c04b401380060214436805510ee002c2ae804f1622165400a819b10f23cbc36e85a10fee004c30b84bf0032225c63788a9005a05fc3bf843d013e05f200cc003009e2c4400a808500aa21dc2ca88790aa2066c79782dd0fee168436e886d00161e340268a67107e039a005c04f1622000c02a8877019a00ec001805513f603a404286510016013c0238883012e07b400c8003007600fc44b887d058a21dc2ad887f097e219c015845d0aee07a481990130f121e1c31583d08057000c01d889710fa) (q (ReplayFast.packedGroup 3 0x126c4d88bf91abe0eac0f4805312c617dc44089b9112226d44bf85e302e2000434284950dae017c00786d105ae1eec20d85331509003e027800b000a000c009803b007e0024003800d10fe12fc05782c5093626c45fc8d5f075a0eac0f485fb028a237c81687fb10ee156c0a385f7136a25fc4b392750f6e2f0c046850f0e3d003602780030ff621dc2ca800b000a001c0048003009e000400687fb10ee027c25f80af001e26a44d0896b17ca20bc1f18387048a1c7c38e867f0022138c588801501f1003e0058005009e000c01d803f0012004c003800d0ff621dc1ba8415097e02bc6af8ccb1ed62da40a180db04e2) (ReplayFast.packedGroup 1 0x13f6013c00180130076002425f8001044615a2000c003009e1fec43b80cd0012002c01d804f000600140098007001a21fc25f80af058a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474032 : (runProg 6 (evenMask 217) (s2474032,get4 s2474032 0) p2474032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h42 h44 h51 h58 h61 h64 h106 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474032 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z950 u91 91),Z3946,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1564,Z2358⟩,⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1079,Z4028,Z1079,Z1079⟩,Z1774,(R u57 Z2506 57)⟩,⟨⟨(R Z578 u108 108),Z3574,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1226 57),Z4125,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1946 70),Z2697⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,Z1457,Z2170,Z2808⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z981,Z3969,Z981,Z981⟩,Z1617,Z2392⟩,⟨⟨(R u1 Z383 1),Z3380,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1120 7),Z4046,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1826,Z2586⟩,⟨⟨Z616,Z3644,Z616,Z616⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4141 u51 51),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1993 71),(R Z2725 u61 61)⟩,⟨⟨Z789,Z3873,Z789,Z789⟩,Z1490,(R u44 Z2231 44),Z2846⟩⟩,⟨⟨⟨Z162,Z3247,Z162,Z162⟩,⟨Z1002,Z3990,Z1002,Z1002⟩,Z1638,Z2419⟩,⟨⟨Z459,Z3446,Z459,Z459⟩,⟨(R u71 Z1155 71),Z4078,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2660⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1381 27),(R Z4157 u51 51),(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2038,Z2762⟩,⟨⟨Z856,Z3902,Z856,Z856⟩,Z1513,Z2283,Z2887⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3304,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4009,Z1048,Z1048⟩,(R u42 Z1710 42),Z2469⟩,⟨⟨Z522,Z3519,Z522,Z522⟩,⟨Z1193,Z4097,Z1193,Z1193⟩,(R Z1902 u69 69),Z2681⟩,⟨⟨(R u7 Z694 7),Z3783,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,(R u57 (R u42 Z2074 42) 57),Z2787⟩,⟨⟨Z892,Z3926,Z892,Z892⟩,Z1533,(R (R Z2328 u105 105) u125 125),Z2908⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3104 u108 108) u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z955,Z3954,Z955,Z955⟩,Z1576,Z2369⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3331,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4032,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,Z2545⟩,⟨⟨Z590,Z3593,Z590,Z590⟩,⟨(R u57 Z1234 57),Z4129,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1951 70),Z2701⟩,⟨⟨Z760,Z3839,Z760,Z760⟩,(R (R Z1477 u89 89) u125 125),(R u123 Z2213 123),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3211,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z988,Z3973,Z988,Z988⟩,Z1622,Z2399⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4051,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1837,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z625,Z3663,Z625,Z625⟩,⟨(R Z1321 u122 122),Z4145,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2000 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3877,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,(R u44 (R u42 Z2235 42) 44),Z2857⟩⟩,⟨⟨⟨Z189,Z3257,Z189,Z189⟩,⟨Z1019,Z3997,Z1019,Z1019⟩,(R u1 Z1650 1),Z2424⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,⟨Z1164,(R Z4084 u51 51),Z1164,Z1164⟩,Z1879,Z2664⟩,⟨⟨(R u70 Z667 70),Z3739,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1385 27),Z4161,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2045,Z2767⟩,⟨⟨Z866,Z3908,Z866,Z866⟩,Z1518,(R Z2300 u61 61),Z2892⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3308,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z4014,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1725,Z2476⟩,⟨⟨Z527,Z3534,Z527,Z527⟩,⟨Z1200,Z4101,Z1200,Z1200⟩,(R u6 Z1914 6),Z2685⟩,⟨⟨(R u7 Z701 7),Z3805,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R u57 Z2081 57),Z2792⟩,⟨⟨Z897,Z3930,Z897,Z897⟩,(R u27 Z1539 27),Z2333,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,Z3960,Z964,Z964⟩,(R Z1585 u91 91),(R Z2378 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3339,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4038,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1796,(R Z2562 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3614,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1283,Z4133,Z1283,Z1283⟩,(R u7 Z1967 7),Z2707⟩,⟨⟨Z772,Z3858,Z772,Z772⟩,Z1481,(R (R Z2218 u105 105) u108 108),Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z993,Z3977,Z993,Z993⟩,Z1627,Z2410⟩,⟨⟨Z421,Z3403,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4056,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1847 u108 108),(R u123 Z2629 123)⟩,⟨⟨(R u6 Z635 6),Z3689,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4149,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2005,Z2754⟩,⟨⟨(R u65 Z821 65),Z3882,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,(R u44 (R u42 Z2239 42) 44),Z2862⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3293,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z4001,Z1032,Z1032⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨Z487,Z3496,Z487,Z487⟩,⟨Z1174,Z4088,Z1174,Z1174⟩,Z1884,(R Z2671 u51 51)⟩,⟨⟨(R u70 Z674 70),Z3762,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1389,Z4165,Z1389,Z1389⟩,Z2054,Z2776⟩,⟨⟨Z875,Z3916,Z875,Z875⟩,Z1523,Z2306,Z2899⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3312,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1065 6),Z4019,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1743 u106 106),(R Z2484 u108 108)⟩,⟨⟨Z556,Z3550,Z556,Z556⟩,⟨Z1210,(R Z4107 u51 51),Z1210,Z1210⟩,(R u6 Z1923 6),Z2689⟩,⟨⟨(R u71 Z720 71),Z3820,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1425 u91 91),(R u42 Z2122 42),Z2797⟩,⟨⟨(R Z921 u51 51),Z3934,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1544,Z2337,(R u123 (R u121 Z3026 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3199,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z3965,Z976,Z976⟩,(R Z1610 u64 64),Z2383⟩,⟨⟨(R u1 Z370 1),Z3373,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,(R Z4042 u51 51),Z1110,Z1110⟩,(R u44 Z1804 44),(R Z2567 u58 58)⟩,⟨⟨Z609,Z3620,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4137,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1976 7),Z2719⟩,⟨⟨Z781,Z3862,Z781,Z781⟩,Z1485,(R u44 (R u42 Z2227 42) 44),Z2840⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 Z3243 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z3984,Z998,Z998⟩,Z1634,Z2414⟩,⟨⟨Z442,Z3425,Z442,Z442⟩,⟨(R u71 Z1148 71),Z4060,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1851 u108 108),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z644 6),Z3708,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1377 27),(R Z4153 u51 51),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2023,Z2758⟩,⟨⟨Z845,Z3886,Z845,Z845⟩,Z1509,(R u44 Z2243 44),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3300,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z4005,Z1039,Z1039⟩,Z1693,(R Z2459 u64 64)⟩,⟨⟨Z501,Z3505,Z501,Z501⟩,⟨Z1184,Z4093,Z1184,Z1184⟩,Z1892,Z2677⟩,⟨⟨Z682,Z3775,Z682,Z682⟩,Z1413,Z2063,Z2783⟩,⟨⟨Z882,Z3922,Z882,Z882⟩,Z1529,(R Z2324 u105 105),Z2903⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3318,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z4024,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1751,(R u57 Z2493 57)⟩,⟨⟨Z574,Z3566,Z574,Z574⟩,⟨Z1215,Z4111,Z1215,Z1215⟩,(R u70 Z1938 70),Z2693⟩,⟨⟨(R u71 Z727 71),Z3826,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R u44 (R u42 Z2130 42) 44),Z2803⟩,⟨⟨Z937,Z3941,Z937,Z937⟩,(R u27 Z1552 27),Z2345,(R u123 (R u121 Z3037 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u123 Z3083 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z951,Z3948,Z951,Z951⟩,Z1569,Z2359⟩,⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,(R Z2511 u51 51)⟩,⟨⟨(R Z579 u108 108),Z3575,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4126 u51 51),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1947 70),Z2698⟩,⟨⟨Z739,Z3833,Z739,Z739⟩,Z1462,(R u44 Z2177 44),Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z983,Z3970,Z983,Z983⟩,Z1618,Z2394⟩,⟨⟨(R u1 Z385 1),Z3382,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1122 7),Z4047,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z618,Z3645,Z618,Z618⟩,⟨(R (R Z1318 u89 89) u122 122),Z4142,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1994 71),Z2729⟩,⟨⟨(R u1 Z795 1),Z3874,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,(R u44 Z2232 44),Z2847⟩⟩,⟨⟨⟨Z163,(R u123 Z3254 123),Z163,Z163⟩,⟨Z1003,Z3992,Z1003,Z1003⟩,Z1639,Z2420⟩,⟨⟨(R Z469 u106 106),Z3469,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1156 71),Z4080,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2661⟩,⟨⟨(R u6 Z653 6),Z3733,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1382 27),Z4158,(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2039,Z2764⟩,⟨⟨Z858,Z3904,Z858,Z858⟩,Z1514,Z2289,Z2888⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3305,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4010,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1716,Z2470⟩,⟨⟨(R Z524 u91 91),Z3521,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1194,Z4098,Z1194,Z1194⟩,Z1905,Z2682⟩,⟨⟨(R u7 Z695 7),Z3794,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R u57 Z2076 57),Z2788⟩,⟨⟨Z894,(R Z3927 u51 51),Z894,Z894⟩,Z1534,Z2329,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,Z3955,Z956,Z956⟩,(R Z1581 u91 91),Z2371⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3333,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4034,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2548⟩,⟨⟨Z592,Z3596,Z592,Z592⟩,⟨Z1269,Z4130,Z1269,Z1269⟩,Z1952,Z2703⟩,⟨⟨Z761,Z3840,Z761,Z761⟩,(R Z1478 u125 125),Z2214,(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3231,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z989,Z3974,Z989,Z989⟩,Z1624,Z2401⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4053,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1838,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3668,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1328 27),Z4146,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u71 Z2002 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3879,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R u44 (R u42 Z2236 42) 44),Z2858⟩⟩,⟨⟨⟨Z190,(R Z3261 u125 125),Z190,Z190⟩,⟨Z1022,Z3998,Z1022,Z1022⟩,(R u1 Z1658 1),Z2432⟩,⟨⟨(R u27 Z477 27),Z3489,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1168,Z4085,Z1168,Z1168⟩,Z1880,Z2665⟩,⟨⟨(R u70 Z668 70),Z3752,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1386,Z4162,Z1386,Z1386⟩,Z2048,Z2768⟩,⟨⟨Z868,Z3912,Z868,Z868⟩,Z1519,(R Z2301 u61 61),Z2896⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3309,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1057,Z4015,Z1057,Z1057⟩,Z1731,Z2481⟩,⟨⟨(R u44 Z534 44),Z3540,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1202,Z4103,Z1202,Z1202⟩,(R u6 Z1915 6),Z2686⟩,⟨⟨(R u7 Z704 7),Z3806,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1422 u91 91),(R u57 Z2083 57),Z2793⟩,⟨⟨Z898,Z3931,Z898,Z898⟩,(R u27 Z1540 27),(R u42 Z2334 42),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,Z3961,Z966,Z966⟩,(R Z1586 u91 91),(R Z2380 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3341,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4039,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1798,(R Z2563 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3615,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),(R Z4134 u51 51),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1968 7),Z2712⟩,⟨⟨Z775,Z3859,Z775,Z775⟩,Z1482,(R u44 (R u42 Z2224 42) 44),Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z994,Z3978,Z994,Z994⟩,Z1628,Z2411⟩,⟨⟨(R u42 Z431 42),Z3410,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u71 Z1142 71),(R Z4057 u51 51),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,Z2630⟩,⟨⟨(R u6 Z638 6),Z3690,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4150,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2011,Z2755⟩,⟨⟨(R u65 Z824 65),Z3883,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,(R u44 Z2240 44),Z2863⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3294,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1034,Z4002,Z1034,Z1034⟩,(R u65 Z1673 65),(R u44 Z2436 44)⟩,⟨⟨(R u27 Z490 27),Z3498,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1176,Z4089,Z1176,Z1176⟩,Z1886,Z2674⟩,⟨⟨(R u70 Z676 70),Z3763,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1390,Z4166,Z1390,Z1390⟩,Z2059,Z2780⟩,⟨⟨Z876,Z3919,Z876,Z876⟩,Z1525,Z2311,Z2900⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3313,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1067 6),Z4020,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1744 u106 106),Z2485⟩,⟨⟨Z559,Z3551,Z559,Z559⟩,⟨Z1212,Z4108,Z1212,Z1212⟩,(R u6 Z1924 6),Z2690⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1426 u91 91),(R u42 Z2124 42),Z2800⟩,⟨⟨Z925,Z3936,Z925,Z925⟩,(R u27 Z1547 27),Z2339,(R u123 (R u121 Z3027 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3200,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z3966,Z977,Z977⟩,(R Z1612 u64 64),Z2385⟩,⟨⟨(R u1 Z373 1),Z3375,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4043,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u44 Z1810 44),Z2579⟩,⟨⟨Z610,Z3623,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4138,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1978 7),(R Z2721 u61 61)⟩,⟨⟨Z784,Z3864,Z784,Z784⟩,Z1486,(R u44 Z2228 44),Z2841⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 Z3244 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z3987,Z999,Z999⟩,Z1635,Z2415⟩,⟨⟨Z448,Z3441,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4061,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2647⟩,⟨⟨(R u6 Z647 6),Z3710,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1378 27),(R Z4154 u51 51),(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2025,Z2759⟩,⟨⟨Z847,Z3896,Z847,Z847⟩,Z1510,Z2276,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3301,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4006,Z1041,Z1041⟩,Z1699,Z2463⟩,⟨⟨Z504,Z3510,Z504,Z504⟩,⟨Z1189,Z4094,Z1189,Z1189⟩,Z1895,Z2678⟩,⟨⟨Z686,Z3776,Z686,Z686⟩,Z1414,(R u57 (R u42 Z2067 42) 57),Z2784⟩,⟨⟨Z884,Z3923,Z884,Z884⟩,Z1530,(R (R Z2325 u105 105) u125 125),Z2904⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3319,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1769 u51 51),(R u57 Z2496 57)⟩,⟨⟨(R Z575 u108 108),Z3568,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4112,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1940 70),Z2694⟩,⟨⟨(R u71 Z729 71),Z3827,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),(R u44 (R u42 Z2132 42) 44),Z2804⟩,⟨⟨(R Z945 u91 91),Z3942,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u27 Z1553 27),(R u42 Z2346 42),(R u123 (R u121 Z3039 121) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u123 Z3087 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z3952,Z952,Z952⟩,Z1570,Z2363⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2541⟩,⟨⟨Z580,Z3589,Z580,Z580⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4127,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1949 70),Z2699⟩,⟨⟨Z749,Z3835,Z749,Z749⟩,Z1468,Z2183,Z2815⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z986,Z3971,Z986,Z986⟩,Z1619,Z2396⟩,⟨⟨(R u1 Z386 1),Z3384,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),Z4049,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1829,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z619,Z3654,Z619,Z619⟩,⟨(R (R Z1319 u89 89) u122 122),Z4143,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2736⟩,⟨⟨(R u1 Z798 1),Z3875,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,(R u44 Z2233 44),Z2853⟩⟩,⟨⟨⟨Z187,(R u123 Z3255 123),Z187,Z187⟩,⟨Z1004,Z3995,Z1004,Z1004⟩,Z1640,Z2421⟩,⟨⟨(R Z472 u106 106),Z3470,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1158,Z4082,Z1158,Z1158⟩,(R Z1874 u5 5),Z2662⟩,⟨⟨(R u70 Z661 70),Z3735,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1383 27),Z4159,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2042,Z2765⟩,⟨⟨Z860,Z3905,Z860,Z860⟩,Z1516,(R Z2297 u61 61),Z2889⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3306,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z4011,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1720,Z2471⟩,⟨⟨(R Z525 u91 91),Z3522,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1196,Z4099,Z1196,Z1196⟩,(R u6 Z1909 6),Z2683⟩,⟨⟨(R u7 Z697 7),Z3801,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1419,(R u57 Z2078 57),Z2790⟩,⟨⟨Z895,(R Z3928 u51 51),Z895,Z895⟩,(R u27 Z1535 27),(R u42 Z2330 42),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3178,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,Z3956,Z958,Z958⟩,(R Z1582 u91 91),(R Z2376 u106 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3335,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4035,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1794,Z2551⟩,⟨⟨Z596,Z3602,Z596,Z596⟩,⟨Z1277,Z4131,Z1277,Z1277⟩,Z1958,Z2704⟩,⟨⟨Z769,Z3841,Z769,Z769⟩,(R (R Z1479 u89 89) u125 125),(R u123 Z2215 123),Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,Z3975,Z990,Z990⟩,Z1625,Z2404⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4054,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1841,(R u123 Z2625 123)⟩,⟨⟨(R Z628 u69 69),Z3670,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4147 u51 51),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z2003 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3880,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,(R u44 (R u42 Z2237 42) 44),Z2859⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3291,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1025 u5 5),Z3999,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1659 1),Z2433⟩,⟨⟨(R u27 Z484 27),Z3491,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1170,Z4086,Z1170,Z1170⟩,Z1881,Z2666⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1387,Z4163,Z1387,Z1387⟩,Z2049,Z2770⟩,⟨⟨Z872,Z3913,Z872,Z872⟩,Z1520,(R Z2302 u61 61),Z2897⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3310,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1060 6),Z4016,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1741 u106 106),(R Z2482 u108 108)⟩,⟨⟨Z554,Z3545,Z554,Z554⟩,⟨Z1204,Z4105,Z1204,Z1204⟩,(R u6 Z1920 6),Z2687⟩,⟨⟨(R u7 Z706 7),Z3816,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u91 91),(R u44 (R u42 Z2119 42) 44),Z2794⟩,⟨⟨(R u27 Z900 27),Z3932,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1541 27),(R u42 Z2335 42),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3183 u58 58) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z3963,Z969,Z969⟩,Z1587,(R Z2381 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3352,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4040,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1799,(R Z2565 u58 58)⟩,⟨⟨(R Z604 u5 5),Z3616,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1292 u58 58),Z4135,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1973 7),Z2713⟩,⟨⟨Z777,Z3860,Z777,Z777⟩,Z1483,(R u44 (R u42 Z2225 42) 44),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z995,Z3980,Z995,Z995⟩,Z1629,Z2412⟩,⟨⟨(R u42 Z437 42),Z3415,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1849 u108 108),Z2639⟩,⟨⟨(R u6 Z641 6),Z3696,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1375,Z4151,Z1375,Z1375⟩,Z2017,Z2756⟩,⟨⟨(R u65 Z830 65),Z3884,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1506,(R u44 Z2241 44),Z2866⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3298,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,(R Z4003 u51 51),Z1035,Z1035⟩,(R u65 Z1679 65),(R u44 Z2442 44)⟩,⟨⟨(R u27 Z493 27),Z3500,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1178,Z4090,Z1178,Z1178⟩,Z1889,Z2675⟩,⟨⟨(R u70 Z677 70),Z3773,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1393,Z4167,Z1393,Z1393⟩,Z2060,Z2781⟩,⟨⟨Z878,Z3920,Z878,Z878⟩,Z1526,Z2317,Z2901⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3315,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1069 6),Z4022,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1745 u106 106),(R Z2486 u108 108)⟩,⟨⟨Z565,Z3563,Z565,Z565⟩,⟨Z1213,Z4109,Z1213,Z1213⟩,(R u6 Z1925 6),Z2691⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u42 Z2126 42),Z2801⟩,⟨⟨Z928,Z3937,Z928,Z928⟩,Z1549,(R u42 Z2340 42),(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3204,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z978,(R Z3967 u51 51),Z978,Z978⟩,Z1614,Z2388⟩,⟨⟨(R u1 Z376 1),Z3376,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z4044,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u44 Z1816 44),Z2580⟩,⟨⟨Z612,Z3633,Z612,Z612⟩,⟨Z1306,Z4139,Z1306,Z1306⟩,Z1979,(R Z2722 u61 61)⟩,⟨⟨Z786,Z3866,Z786,Z786⟩,Z1487,(R u44 Z2229 44),Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3245,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,Z3988,Z1000,Z1000⟩,Z1636,Z2416⟩,⟨⟨Z450,Z3443,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4062,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1855,Z2658⟩,⟨⟨(R u6 Z648 6),Z3713,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1379 27),(R Z4155 u51 51),(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2028,Z2760⟩,⟨⟨Z849,Z3897,Z849,Z849⟩,Z1511,Z2278,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3302,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,Z4007,Z1043,Z1043⟩,(R u42 Z1701 42),Z2464⟩,⟨⟨Z507,Z3512,Z507,Z507⟩,⟨Z1190,Z4095,Z1190,Z1190⟩,(R Z1900 u69 69),Z2679⟩,⟨⟨(R u7 Z688 7),Z3778,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,(R u57 (R u42 Z2070 42) 57),Z2785⟩,⟨⟨Z886,Z3924,Z886,Z886⟩,Z1531,(R Z2326 u125 125),Z2906⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3320,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),(R Z4026 u51 51),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1771 u51 51),(R u57 Z2497 57)⟩,⟨⟨(R Z576 u108 108),Z3570,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1223 57),Z4123,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1941 70),Z2695⟩,⟨⟨(R u71 Z730 71),Z3828,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),(R u42 Z2135 42),Z2805⟩,⟨⟨(R Z948 u91 91),Z3944,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1562,(R u42 Z2348 42),(R u123 (R Z3050 u91 91) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3096,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z953,Z3953,Z953,Z953⟩,Z1575,Z2365⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3328,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,Z2542⟩,⟨⟨Z586,Z3591,Z586,Z586⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4128,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1950 70),Z2700⟩,⟨⟨Z758,Z3837,Z758,Z758⟩,(R (R Z1476 u89 89) u125 125),(R Z2196 u59 59),Z2820⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z987,Z3972,Z987,Z987⟩,Z1620,Z2398⟩,⟨⟨Z391,Z3385,Z391,Z391⟩,⟨(R u7 Z1126 7),Z4050,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1831,(R Z2590 u113 113)⟩,⟨⟨Z622,Z3661,Z622,Z622⟩,⟨(R (R Z1320 u89 89) u122 122),Z4144,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1999 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3876,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,(R u44 (R u42 Z2234 42) 44),Z2854⟩⟩,⟨⟨⟨Z188,(R u123 Z3256 123),Z188,Z188⟩,⟨Z1013,Z3996,Z1013,Z1013⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨(R Z473 u106 106),Z3472,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1163,Z4083,Z1163,Z1163⟩,(R Z1875 u5 5),Z2663⟩,⟨⟨(R u70 Z664 70),Z3737,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1384 27),Z4160,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2043,Z2766⟩,⟨⟨Z863,Z3906,Z863,Z863⟩,Z1517,(R Z2299 u61 61),Z2890⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3307,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z4013,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1722,Z2475⟩,⟨⟨(R Z526 u91 91),Z3524,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1198,Z4100,Z1198,Z1198⟩,(R u6 Z1912 6),Z2684⟩,⟨⟨(R u7 Z700 7),Z3803,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,(R u57 Z2080 57),Z2791⟩,⟨⟨Z896,Z3929,Z896,Z896⟩,Z1538,Z2332,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,Z3959,Z962,Z962⟩,(R Z1583 u91 91),(R Z2377 u106 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3337,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4036,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1795,Z2554⟩,⟨⟨Z599,Z3613,Z599,Z599⟩,⟨Z1280,Z4132,Z1280,Z1280⟩,(R u7 Z1962 7),Z2706⟩,⟨⟨Z771,Z3854,Z771,Z771⟩,(R (R Z1480 u89 89) u125 125),(R u123 Z2216 123),Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z992,Z3976,Z992,Z992⟩,Z1626,Z2409⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3401,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1132,Z4055,Z1132,Z1132⟩,(R Z1846 u108 108),Z2627⟩,⟨⟨Z633,Z3684,Z633,Z633⟩,⟨(R (R u27 Z1345 27) u59 59),Z4148,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u71 Z2004 71),Z2753⟩,⟨⟨(R u1 Z811 1),Z3881,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R u44 (R u42 Z2238 42) 44),Z2860⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3292,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1027 u5 5),Z4000,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1661,Z2434⟩,⟨⟨(R u27 Z486 27),Z3495,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1172,Z4087,Z1172,Z1172⟩,Z1883,Z2667⟩,⟨⟨(R u70 Z673 70),Z3757,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1388,Z4164,Z1388,Z1388⟩,Z2051,Z2771⟩,⟨⟨Z873,Z3914,Z873,Z873⟩,Z1522,Z2304,Z2898⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3311,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1742,(R Z2483 u108 108)⟩,⟨⟨Z555,Z3546,Z555,Z555⟩,⟨Z1207,Z4106,Z1207,Z1207⟩,(R u6 Z1921 6),Z2688⟩,⟨⟨(R u71 Z714 71),Z3817,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1424 u91 91),(R u44 (R u42 Z2121 42) 44),Z2796⟩,⟨⟨(R u27 Z903 27),Z3933,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1543,(R u42 Z2336 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3198,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z3964,Z975,Z975⟩,(R Z1609 u64 64),Z2382⟩,⟨⟨Z368,Z3372,Z368,Z368⟩,⟨Z1105,Z4041,Z1105,Z1105⟩,(R u44 Z1801 44),(R Z2566 u58 58)⟩,⟨⟨Z607,Z3619,Z607,Z607⟩,⟨(R Z1293 u58 58),Z4136,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1974 7),Z2716⟩,⟨⟨Z778,Z3861,Z778,Z778⟩,Z1484,(R u44 (R u42 Z2226 42) 44),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 Z3242 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z996,Z3981,Z996,Z996⟩,Z1633,Z2413⟩,⟨⟨(R u42 Z440 42),Z3424,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u71 Z1146 71),Z4059,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1850 u108 108),(R u123 Z2640 123)⟩,⟨⟨(R u6 Z642 6),Z3707,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1376 27),Z4152,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z2019,Z2757⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3885,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1508,(R u44 Z2242 44),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3299,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1037,(R Z4004 u51 51),Z1037,Z1037⟩,(R (R Z1687 u105 105) u113 113),(R u44 Z2448 44)⟩,⟨⟨Z496,Z3501,Z496,Z496⟩,⟨Z1181,Z4092,Z1181,Z1181⟩,Z1890,Z2676⟩,⟨⟨(R u70 Z679 70),Z3774,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1412,Z2061,Z2782⟩,⟨⟨Z880,Z3921,Z880,Z880⟩,Z1528,(R (R Z2323 u105 105) u125 125),Z2902⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,(R Z2487 u108 108)⟩,⟨⟨Z570,Z3564,Z570,Z570⟩,⟨Z1214,Z4110,Z1214,Z1214⟩,(R u70 Z1935 70),Z2692⟩,⟨⟨(R u71 Z726 71),Z3825,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1433,(R u44 (R u42 Z2128 42) 44),Z2802⟩,⟨⟨Z931,Z3938,Z931,Z931⟩,Z1550,(R u42 Z2341 42),(R u123 (R u121 Z3036 121) 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3205 u122 122) u125 125),Z35,Z35⟩,⟨Z979,(R Z3968 u51 51),Z979,Z979⟩,Z1616,Z2390⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4045,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1822,Z2583⟩,⟨⟨Z613,Z3635,Z613,Z613⟩,⟨Z1312,Z4140,Z1312,Z1312⟩,(R u71 Z1988 71),(R Z2724 u61 61)⟩,⟨⟨Z787,Z3868,Z787,Z787⟩,Z1488,(R u44 Z2230 44),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3246,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z3989,Z1001,Z1001⟩,Z1637,Z2418⟩,⟨⟨Z453,Z3445,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4077,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,Z2659⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1380 27),(R Z4156 u51 51),(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2033,Z2761⟩,⟨⟨Z854,Z3901,Z854,Z854⟩,Z1512,Z2280,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3303,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z4008,Z1045,Z1045⟩,(R u42 Z1707 42),Z2465⟩,⟨⟨(R Z521 u91 91),Z3517,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1191,(R Z4096 u51 51),Z1191,Z1191⟩,(R Z1901 u69 69),Z2680⟩,⟨⟨(R u7 Z691 7),Z3780,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,(R u57 (R u42 Z2072 42) 57),Z2786⟩,⟨⟨Z889,Z3925,Z889,Z889⟩,Z1532,(R (R Z2327 u105 105) u125 125),Z2907⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3321,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4027,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,(R u57 Z2505 57)⟩,⟨⟨(R Z577 u108 108),Z3572,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1225 57),Z4124,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1944 70),Z2696⟩,⟨⟨(R u71 Z732 71),Z3829,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u61 61),(R (R u42 Z2142 42) u58 58),Z2806⟩,⟨⟨(R Z949 u91 91),Z3945,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1563,Z2357,Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474032 ok2474032)
