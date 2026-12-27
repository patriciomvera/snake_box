import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2458784 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408153) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 116558433779736) (lf 127005338427555) (lf 127005338427555)) (lf 46734412161093) (lf 123710025162959)) (node (node (lf 401425) (lf 3490121) (lf 401425) (lf 401425)) (node (lf 7449485359) (lf 125357748158536) (lf 7449485359) (lf 7449485359)) (lf 8560226109437932765320) (lf 13208364209366475784230)) (node (node (lf 10330428900450345598996) (lf 3473785) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104465954168998) (lf 8265082710607389065360) (lf 13429788191944442740780)) (node (node (lf 1318945) (lf 12080701492) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 9150562459341049888920) (lf 2089179))) (node (node (node (lf 303109) (lf 3162407) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 119858042454056) (lf 97318121824421) (lf 97318121824421)) (lf 8412670170696942895236) (lf 53332555735073)) (node (node (lf 1220629) (lf 3424599) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (lf 6241755211) (lf 57731273269289)) (node (node (lf 7969822186296669536392) (lf 3506559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825639449) (lf 1531274456545656852) (lf 61030076833871)) (node (node (lf 3422904355) (lf 15301927012) (lf 3422904355) (lf 3422904355)) (lf 4228341807) (lf 1810525) (lf 17114718431))) (node (node (node (lf 79790579942186610048679940) (lf 3178801) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 126455917625396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023060679) (lf 6778806339)) (node (node (lf 117110136283283) (lf 3342691) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840787) (lf 128657893703776) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 15638241481)) (node (node (lf 6241361947) (lf 12482723845) (lf 6241361947) (lf 6241361947)) (lf 136901614280873) (lf 1540282755446259734) (lf 140203773452463)) (node (node (lf 88255274378863047984037892) (lf 12080783412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 123709890977997) (lf 3219847))) (node (node (node (lf 1679533) (lf 3440955) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 139650191573046) (lf 3288703013) (lf 3288703013)) (lf 12101424440460528091144) (lf 13134568226422339960868)) (node (node (lf 84023517438318590189256710) (lf 3457387) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366241058964) (lf 138555109113976) (lf 103366241058964) (lf 103366241058964)) (lf 14966972619) (lf 61030076604459)) (node (node (lf 2080595991) (lf 15704342533) (lf 2080595991) (lf 2080595991)) (lf 12819325083) (lf 136904298930391) (lf 811059)) (node (node (lf 56627600613411) (lf 15302008932) (lf 56627600613411) (lf 56627600613411)) (lf 401441) (lf 1826911) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 125354526933016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681079912863791333380) (lf 140202833862815)) (node (node (lf 1450129) (lf 3408207) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 138551887888456) (lf 7449600047) (lf 7449600047)) (lf 58829979623499) (lf 131407143297191)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (lf 104465886920854) (lf 5704933395) (lf 130307900350669)) (node (node (lf 87046200935750735069642768) (lf 12483354682) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021045) (lf 51133398212635) (lf 1794235))) (node (node (node (lf 1351813) (lf 3408169) (lf 1351813) (lf 1351813)) (node (lf 97318121824393) (lf 128654135607336) (lf 97318121824393) (lf 97318121824393)) (lf 47833655337027) (lf 123710025179345)) (node (node (lf 46732801122323) (lf 3359067) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 136353804124246) (lf 11879702701) (lf 11879702701)) (lf 7315529805) (lf 66527500509225)) (node (node (lf 50031738724379) (lf 139269) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 120960776315076) (lf 69826438291535)) (node (node (lf 11476967587) (lf 15704580202) (lf 11476967587) (lf 11476967587)) (lf 4228309023) (lf 53332555816989) (lf 8523849849))) (node (node (node (lf 7379382255801213173892) (lf 3424565) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 139650057355316) (lf 58827831877675) (lf 58827831877675)) (lf 127008023109831) (lf 6913024035)) (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464596172608782372) (lf 126459138850916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465223) (lf 128108474212521)) (node (node (lf 10537361557) (lf 14227767301) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740264) (lf 119311441649815) (lf 16040927441)) (node (node (lf 99517413499043) (lf 12483436602) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196298414) (lf 121510733455517) (lf 3326211))) (node (node (node (lf 1433745) (lf 3408193) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 12101532530700077006856) (lf 129757943210148)) (node (node (lf 118208171548823) (lf 3342703) (lf 118208171548823) (lf 118208171548823)) (lf 34638307680279) (lf 16040845519) (lf 13355929156955920744490)) (node (node (lf 86441664369572614550798358) (lf 16912449541) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124077) (lf 136903762043033) (lf 206716307046456)) (node (node (lf 56628540137507) (lf 15704662122) (lf 56628540137507) (lf 56628540137507)) (lf 5033746499) (lf 52232909938767) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3522847) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 138548666662936) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 3422724115) (lf 3375445) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 88520954912905) (lf 3441021) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813337) (lf 6107586627) (lf 15906676909)) (node (node (lf 725166411895472272) (lf 14228185172) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100905971869) (lf 12765570287955625001034) (lf 1711436585126035516))) (node (node (node (lf 188423) (lf 3522857) (lf 188423) (lf 188423)) (node (lf 128104447402121) (lf 100067638165556) (lf 128104447402121) (lf 128104447402121)) (lf 56630687899719) (lf 1013431976714764496)) (node (node (lf 46732801187861) (lf 3539291) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 125358956118106) (lf 3691421747) (lf 3691421747)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 87421711769747) (lf 10200743941) (lf 87421711769747) (lf 87421711769747)) (lf 66524279021593) (lf 990910679573102740) (lf 16040943847)) (node (node (lf 29139809902627) (lf 16912539772) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 68725718605901) (lf 1040481))) (node (node (node (lf 1286289) (lf 3359031) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 117659958689846) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489772093574) (lf 1876069)) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (node (lf 11363464596172608667668) (lf 139653278580836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6375989319) (lf 136904835670185)) (node (node (lf 12684894365) (lf 14630469637) (lf 12684894365) (lf 12684894365)) (lf 34638576115755) (lf 118761685827734) (lf 15906513073)) (node (node (lf 125905692598437) (lf 14228267092) (lf 125905692598437) (lf 125905692598437)) (lf 516157) (lf 139103322218701) (lf 3482023))) (node (node (node (lf 1695879) (lf 3391811) (lf 1695879) (lf 1695879)) (node (lf 12685025453) (lf 128655343566906) (lf 12685025453) (lf 12685025453)) (lf 110514274869385) (lf 1892455)) (node (node (lf 118209782145171) (lf 3424627) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579666835947542) (lf 53331750395977) (lf 1941613)) (node (node (lf 14966595743) (lf 1187847) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 136903762026697) (lf 16711876792)) (node (node (lf 88859811120685952352403462) (lf 16912621692) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13624729795) (lf 69825364451359) (lf 3326223)))) (node (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582308) (lf 102265856147496) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377215173) (lf 9371950412022486253726)) (node (node (lf 10134659219) (lf 3490133) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 136353669906516) (lf 16040452267) (lf 16040452267)) (lf 1053962173263995074) (lf 57731273498697)) (node (node (lf 119309428072601) (lf 3383707) (lf 119309428072601) (lf 119309428072601)) (lf 8120639543) (lf 1531274456545771588) (lf 139104127590573)) (node (node (lf 2885984291) (lf 14630838362) (lf 2885984291) (lf 2885984291)) (lf 1135011022429847708) (lf 12765570287405265141786) (lf 139104060407996))) (node (node (node (lf 1237127) (lf 3457325) (lf 1237127) (lf 1237127)) (node (lf 128105521225897) (lf 117659824472116) (lf 128105521225897) (lf 128105521225897)) (lf 118210990497987) (lf 1013431976446263456)) (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 138553095848026) (lf 3959873587) (lf 3959873587)) (lf 14832771277) (lf 136904835915977)) (node (node (lf 837756402579759250) (lf 12080021509) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 1540282755446358086) (lf 16040911023)) (node (node (lf 55528357437477) (lf 10201735192) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672799) (lf 68725718556749) (lf 991329))) (node (node (node (lf 1417349) (lf 3506487) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (lf 57729259987013) (lf 13134568226422340206660)) (node (node (lf 47832447000599) (lf 3539303) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 14832607389) (lf 15301640197) (lf 14832607389) (lf 14832607389)) (lf 11584825526706189451290) (lf 119311441764553) (lf 130857723101360)) (node (node (lf 8412490009117514285188) (lf 14630920282) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 516129) (lf 8265136760400524181660) (lf 3178761))) (node (node (node (lf 927837191354318982) (lf 3375433) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (lf 119311039013061) (lf 13208364209916567371814)) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015777091751) (lf 15101206735) (lf 68726792478797)) (node (node (lf 12819095703) (lf 10201653272) (lf 12819095703) (lf 12819095703)) (lf 4094074925) (lf 123709622395033) (lf 2072811)) (node (node (lf 100617059377319) (lf 98966247473176) (lf 100617059377319) (lf 100617059377319)) (lf 55530236715075) (lf 123710025195735) (lf 3227925))))) (node (node (node (node (node (lf 286739) (lf 3424537) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 117657945423896) (lf 127005875298467) (lf 127005875298467)) (lf 55530505183301) (lf 140202833862871)) (node (node (lf 663569) (lf 3539273) (lf 663569) (lf 663569)) (node (lf 3154468903) (lf 126457259802696) (lf 3154468903) (lf 3154468903)) (lf 8560262138234951729288) (lf 131407277777095)) (node (node (lf 10330428896601853558792) (lf 3506553) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104465954168982) (lf 5839167571) (lf 15906726117)) (node (node (lf 2214846489) (lf 12214255623) (lf 2214846489) (lf 2214846489)) (lf 68723570810909) (lf 1794139) (lf 2089147))) (node (node (node (lf 565253) (lf 3211559) (lf 565253) (lf 565253)) (node (lf 101716168335525) (lf 123156577386536) (lf 101716168335525) (lf 101716168335525)) (lf 8412670172895966150788) (lf 12986944728738600452128)) (node (node (lf 29138736029715) (lf 3473751) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719401) (lf 125358687682646) (lf 3288719401) (lf 3288719401)) (lf 7315497035) (lf 66527500738633)) (node (node (lf 7969822190145161576584) (lf 57349) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639541) (lf 121510599237781) (lf 61030076833839)) (node (node (lf 6644129827) (lf 15435874311) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 53332555817045) (lf 17114718399))) (node (node (node (lf 79791760533807327459983364) (lf 3211569) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 128654940913716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393151171) (lf 6778806307)) (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 136354475212896) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 15638241449)) (node (node (lf 6241361941) (lf 12483338298) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 12617996332616565440534) (lf 9372022478413690945710)) (node (node (lf 95119098552483) (lf 12214255633) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833775) (lf 139103322218715) (lf 3227907))) (node (node (node (lf 918828892453732484) (lf 3506491) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315234853) (lf 109963645616186) (lf 7315234853) (lf 7315234853)) (lf 99135754491495030974873608) (lf 128108474179749)) (node (node (lf 100615582834835) (lf 3342701) (lf 100615582834835) (lf 100615582834835)) (node (lf 846777897163456660) (lf 139654620758136) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714443) (lf 58830516477995)) (node (node (lf 4228112411) (lf 15704563818) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 123709622509721) (lf 679987)) (node (node (lf 30239724216359) (lf 15435874321) (lf 30239724216359) (lf 30239724216359)) (lf 11806195463340117327904) (lf 53332690034775) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447494) (lf 126454038577176) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 117111478853827) (lf 122610245099727)) (node (node (lf 1712273) (lf 3178833) (lf 1712273) (lf 1712273)) (node (lf 91277957943850287122169894) (lf 139651399532616) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829979639883) (lf 130857454854342)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 6107619411) (lf 130307900350637)) (node (node (lf 123705863954589) (lf 13422362631) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021037) (lf 52232909905995) (lf 1144052859522465978))) (node (node (node (lf 1613957) (lf 3424553) (lf 1613957) (lf 1613957)) (node (lf 128104984289447) (lf 136350717116456) (lf 128104984289447) (lf 128104984289447)) (lf 56629748359235) (lf 123709890961617)) (node (node (lf 29139004497941) (lf 3391835) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702697) (lf 138552827412566) (lf 11879702697) (lf 11879702697)) (lf 6241755205) (lf 15638257893)) (node (node (lf 50031738740763) (lf 1187845) (lf 50031738740763) (lf 50031738740763)) (lf 3825541145) (lf 120960776315028) (lf 69826438291503)) (node (node (lf 11476983971) (lf 16643981319) (lf 11476983971) (lf 11476983971)) (lf 8523341879) (lf 51133398294605) (lf 8523849825))) (node (node (node (lf 7379454313395251101828) (lf 3473717) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831894059) (lf 102266795671606) (lf 58827831894059) (lf 58827831894059)) (lf 7896134315035445444742) (lf 7181459523)) (node (node (lf 6641530511650192507012) (lf 3506533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363464596172608782356) (lf 128658162139236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6376005711) (lf 16712016073)) (node (node (lf 12684861595) (lf 14228168788) (lf 12684861595) (lf 12684861595)) (lf 1116994424628641944) (lf 122609976533143) (lf 16040927409)) (node (node (lf 125905692565667) (lf 13422362641) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196298398) (lf 123709890928845) (lf 3350935))) (node (node (node (lf 1695889) (lf 3440961) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 123157785346106) (lf 12684992683) (lf 12684992683)) (lf 114912455614661) (lf 127558718357668)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (lf 30239992635415) (lf 8781650092566125297862) (lf 13355938164155175485482)) (node (node (lf 10805829787) (lf 16912523388) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 123709622493385) (lf 136904835801273)) (node (node (lf 56628540203047) (lf 16643981329) (lf 56628540203047) (lf 56628540203047)) (lf 97322144410151951708749891) (lf 69825364451415) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 139648178307096) (lf 57727112241189) (lf 57727112241189)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 1812127763) (lf 3391829) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 101715631349909) (lf 3473789) (lf 101715631349909) (lf 101715631349909)) (lf 66524279136309) (lf 6107586579) (lf 16980484301)) (node (node (lf 1008894837821505680) (lf 14362001415) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 851282596235411612) (lf 12765570287955625000986) (lf 16980484317))) (node (node (node (lf 319495) (lf 3162411) (lf 319495) (lf 319495)) (node (lf 101716705222821) (lf 102266661453876) (lf 101716705222821) (lf 101716705222821)) (lf 56630151012419) (lf 8302034753247350751392)) (node (node (lf 83417800140907063963435012) (lf 3342685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 16712016103)) (node (node (lf 102815008792731) (lf 10201636888) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 1761367) (lf 17114718443)) (node (node (lf 55528088969251) (lf 17046683655) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705591) (lf 68725718605853) (lf 8389599329))) (node (node (node (lf 1417361) (lf 3408183) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 119858981978166) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8486466157489704943750) (lf 59930430971941)) (node (node (lf 47830433718291) (lf 3424615) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447589) (lf 128658296356966) (lf 103916265447589) (lf 103916265447589)) (lf 7449731143) (lf 9150634525732254580904)) (node (node (lf 14832378013) (lf 14630821978) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051498) (lf 999917878962077846) (lf 130857723298000)) (node (node (lf 125906229469349) (lf 14362001425) (lf 125906229469349) (lf 125906229469349)) (lf 516153) (lf 139103322218653) (lf 3514795))) (node (node (node (lf 1433759) (lf 3457347) (lf 1433759) (lf 1433759)) (node (lf 15906250925) (lf 136351925076026) (lf 15906250925) (lf 15906250925)) (lf 119311039013063) (lf 61029942616103)) (node (node (lf 118209782210711) (lf 3473779) (lf 118209782210711) (lf 118209782210711)) (lf 11437233557518980268054) (lf 12396644407632502292496) (lf 68726792478821)) (node (node (lf 10671579287) (lf 1105937) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 119311307448473) (lf 136904768684216)) (node (node (lf 96218610196643) (lf 17046683665) (lf 96218610196643) (lf 96218610196643)) (lf 111063963566275) (lf 69825364418639) (lf 3358995)))) (node (node (node (node (lf 1089541) (lf 3195173) (lf 1089541) (lf 1089541)) (node (lf 89464347826474012186542088) (lf 109962437656616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377247941) (lf 1843297)) (node (node (lf 10403094675) (lf 3539285) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 138552693194836) (lf 12819226791) (lf 12819226791)) (lf 1053962173398212802) (lf 57731273498665)) (node (node (lf 6789122479188201341064) (lf 3408255) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772715033) (lf 1531274456545771540) (lf 9298226494919463764140)) (node (node (lf 3422855203) (lf 15033171975) (lf 3422855203) (lf 3422855203)) (lf 1135011022027194524) (lf 14967087323) (lf 2089087))) (node (node (node (lf 1368199) (lf 3522861) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 119858847760436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007083520195) (lf 1013430876934635680)) (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691405347) (lf 139652607492186) (lf 3691405347) (lf 3691405347)) (lf 15906513101) (lf 136904835915945)) (node (node (lf 981886983952629915) (lf 12080685108) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297257) (lf 12617996332616565440534) (lf 17114718415)) (node (node (lf 55528894308389) (lf 11274616849) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 68725718556701) (lf 3162371))) (node (node (node (lf 1679493) (lf 3522871) (lf 1679493) (lf 1679493)) (node (lf 3020251173) (lf 128655075131446) (lf 3020251173) (lf 3020251173)) (lf 40136939708425) (lf 13134568226422340206628)) (node (node (lf 47832446984211) (lf 3359083) (lf 47832446984211) (lf 47832446984211)) (node (lf 103366442524836) (lf 136355146301546) (lf 103366442524836) (lf 103366442524836)) (lf 14966989007) (lf 59930565173323)) (node (node (lf 8117414157133615939732) (lf 15301910628) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834533905444192282) (lf 136903762043093) (lf 130857454665904)) (node (node (lf 8412526040113556504708) (lf 15033171985) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4094042145) (lf 9298167940976811278492) (lf 3227913))) (node (node (node (lf 1187857) (lf 3408201) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035269) (lf 108202919607636519910162470)) (node (node (lf 7896026205551422750854) (lf 3375481) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015777091735) (lf 123709085556937) (lf 68726792478765)) (node (node (lf 14966579351) (lf 11274616839) (lf 14966579351) (lf 14966579351)) (lf 4094074909) (lf 136904298930329) (lf 2072795)) (node (node (lf 127005338443943) (lf 100065759117336) (lf 127005338443943) (lf 127005338443943)) (lf 46734412128323) (lf 123710025195727) (lf 3211543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473689) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 119856968712216) (lf 127005875364007) (lf 127005875364007)) (lf 55531042054213) (lf 123710025162911)) (node (node (lf 1187977) (lf 3244363) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 128656283091016) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769480) (lf 131407277777063)) (node (node (lf 10330428900450345598984) (lf 3539321) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101167352037526) (lf 6107603027) (lf 16980484331)) (node (node (lf 2214830105) (lf 12214919222) (lf 2214830105) (lf 2214830105)) (lf 103916399665325) (lf 52233044189259) (lf 1925339))) (node (node (node (lf 1122437) (lf 3227943) (lf 1122437) (lf 1122437)) (node (lf 128104447402149) (lf 125355600674856) (lf 128104447402149) (lf 128104447402149)) (lf 8412670172896167501956) (lf 123710025212121)) (node (node (lf 46730922074131) (lf 3490135) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703017) (lf 126458199326806) (lf 3288703017) (lf 3288703017)) (lf 5436448837) (lf 66527500738601)) (node (node (lf 7969822190145161560200) (lf 1105925) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 119311307415701) (lf 69826438324303)) (node (node (lf 87650737709102135901454371) (lf 15436144742) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341883) (lf 53332555817037) (lf 17114587327))) (node (node (node (lf 110512261243017) (lf 3375413) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 136351522422836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638579237) (lf 138553498501216) (lf 31339638579237) (lf 31339638579237)) (lf 1695823) (lf 136904835899593)) (node (node (lf 85837127663781805736280084) (lf 13422362629) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 122610110881991) (lf 16040960233)) (node (node (lf 99517145063587) (lf 12215001142) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833759) (lf 123709890977949) (lf 3260675))) (node (node (node (lf 9961593105864873607174) (lf 3522875) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 90673421238059478307651620) (lf 116560715481146) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12101532526851584983048) (lf 130307497435301)) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 139654889193596) (lf 1499191) (lf 1499191)) (lf 14966972615) (lf 13355938164705535475786)) (node (node (lf 4228112407) (lf 16643981317) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 136903762043081) (lf 203416228479026)) (node (node (lf 56628003282983) (lf 15436226662) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 69825498701915) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 128653061865496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907571876035) (lf 140202699612375)) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 130857454854310)) (node (node (lf 119307280507029) (lf 3391869) (lf 119307280507029) (lf 119307280507029)) (lf 3825655861) (lf 5839151171) (lf 16980484325)) (node (node (lf 123705863954585) (lf 13422878792) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021021) (lf 52232909905947) (lf 2072701))) (node (node (node (lf 1105927) (lf 3457321) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 138549740404776) (lf 101716168335497) (lf 101716168335497)) (lf 47834058006599) (lf 123709890961569)) (node (node (lf 46731190542357) (lf 3440987) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686313) (lf 139652339056726) (lf 11879686313) (lf 11879686313)) (lf 7315497029) (lf 136904835916005)) (node (node (lf 50031738707987) (lf 1089553) (lf 50031738707987) (lf 50031738707987)) (lf 8120639529) (lf 118761551593620) (lf 13503584176538449985582)) (node (node (lf 93469629776035) (lf 16644104312) (lf 93469629776035) (lf 93469629776035)) (lf 8523341855) (lf 68725718605909) (lf 1040509))) (node (node (node (lf 630829) (lf 3506485) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 109963377180726) (lf 58827831861283) (lf 58827831861283)) (lf 8486430125394151096454) (lf 7181459491)) (node (node (lf 7822122132367603810436) (lf 3539301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11363446580124630417428) (lf 136354743648356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989323) (lf 16712016041)) (node (node (lf 14832345243) (lf 14362001413) (lf 14832345243) (lf 14832345243)) (lf 1116994424494424216) (lf 122060287959238) (lf 15906709713)) (node (node (lf 125906229436579) (lf 13422960712) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196232862) (lf 139103322218709) (lf 3416479))) (node (node (node (lf 1302663) (lf 3522881) (lf 1302663) (lf 1302663)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 119310502125765) (lf 129757741613220)) (node (node (lf 100615985488019) (lf 3359091) (lf 100615985488019) (lf 100615985488019)) (lf 34638307581975) (lf 1712209) (lf 15906726059)) (node (node (lf 10805829783) (lf 17046683653) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 136904298930389) (lf 16712007896)) (node (node (lf 88858040197222780681601030) (lf 16644186232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13356277955) (lf 52232909938719) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3293473) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 98967321215016) (lf 26940786647049) (lf 26940786647049)) (lf 117111747322053) (lf 8265145767599913156766)) (node (node (lf 3422740499) (lf 3424597) (lf 3422740499) (lf 3422740499)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 119307817394325) (lf 3539325) (lf 119307817394325) (lf 119307817394325)) (lf 3825655849) (lf 1744981) (lf 16980484269)) (node (node (lf 1335331) (lf 14362402902) (lf 1335331) (lf 1335331)) (lf 1135011022429913260) (lf 12765570287955624935450) (lf 16980484285))) (node (node (node (lf 581639) (lf 3244331) (lf 581639) (lf 581639)) (node (lf 128104984289445) (lf 109963242962996) (lf 128104984289445) (lf 128104984289445)) (lf 56630687883331) (lf 1013431976714764448)) (node (node (lf 83418980840616371454885892) (lf 3277151) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3557187619) (lf 128657491050586) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 15638257865)) (node (node (lf 120407194837147) (lf 11274616837) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 52232641470535) (lf 17114718439)) (node (node (lf 55528894275619) (lf 17046757502) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705583) (lf 68725987057749) (lf 1024121))) (node (node (node (lf 1679505) (lf 3424567) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 123157516910646) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1646665) (lf 57731139018789)) (node (node (lf 30238650343447) (lf 3457383) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 136354877866086) (lf 103916265447573) (lf 103916265447573)) (lf 7449862223) (lf 1925227)) (node (node (lf 12684861589) (lf 15033171973) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051482) (lf 122060220711062) (lf 130857723297968)) (node (node (lf 125906229502117) (lf 14362484822) (lf 125906229502117) (lf 125906229502117)) (lf 4228259873) (lf 139103053717709) (lf 3547567))) (node (node (node (lf 1695903) (lf 3490115) (lf 1695903) (lf 1695903)) (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 114912455614601) (lf 61029808136231)) (node (node (lf 6715326495144419672198) (lf 3506547) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579666835849238) (lf 114912858317001) (lf 59930565189709)) (node (node (lf 12819095707) (lf 1187975) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 136903762026649) (lf 136904768684216)) (node (node (lf 100616656707747) (lf 17046839422) (lf 100616656707747) (lf 100616656707747)) (lf 1613893) (lf 69825364418591) (lf 3490067)))) (node (node (node (node (lf 73733) (lf 3227941) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582280) (lf 116559507521576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7822338331541218279556) (lf 6510338129)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 66527500755017)) (node (node (lf 7969714099905612644488) (lf 3441023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136297) (lf 1531270608053633044) (lf 1957999)) (node (node (lf 6644080675) (lf 15033491552) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 14832853147) (lf 8523735135))) (node (node (node (lf 1630343) (lf 3440943) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 123157382692916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118211393167559) (lf 6913040483)) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405331) (lf 125359358771296) (lf 3691405331) (lf 3691405331)) (lf 14832738501) (lf 128108608430249)) (node (node (lf 1286173) (lf 12214255621) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 1540282755446358038) (lf 17114718383)) (node (node (lf 55528894341157) (lf 11275477032) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 105181121531399715726917660) (lf 3187075))) (node (node (node (lf 1417373) (lf 3359035) (lf 1417373) (lf 1417373)) (node (lf 4094009387) (lf 136351656640566) (lf 4094009387) (lf 4094009387)) (lf 57729259970569) (lf 13134550210374361710628)) (node (node (lf 47832447049751) (lf 3391851) (lf 47832447049751) (lf 47832447049751)) (node (lf 103366442524820) (lf 138554169589866) (lf 103366442524820) (lf 103366442524820)) (lf 16040730831) (lf 59930565173291)) (node (node (lf 1302559) (lf 15435874309) (lf 1302559) (lf 1302559)) (lf 12819341499) (lf 119311441764505) (lf 129757943038128)) (node (node (lf 1368103) (lf 15033573472) (lf 1368103) (lf 1368103)) (lf 499761) (lf 9298154428528259072156) (lf 3178765))) (node (node (node (lf 139273) (lf 3424585) (lf 139273) (lf 139273)) (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (lf 128107668906181) (lf 13208337187768711561254)) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 15101206733) (lf 68726792429645)) (node (node (lf 14966841503) (lf 11275395112) (lf 14966841503) (lf 14966841503)) (lf 8389107765) (lf 136903761928345) (lf 2072763)) (node (node (lf 127005875314855) (lf 102264782405656) (lf 127005875314855) (lf 127005875314855)) (lf 55530505150531) (lf 140202833862875) (lf 3277079))))) (node (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 123155503644696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042086981) (lf 140202833862863)) (node (node (lf 1319057) (lf 3342667) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 136352864600136) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443753096) (lf 128108608413863)) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855785096552431766) (lf 5704933443) (lf 15906726061)) (node (node (lf 6509830169) (lf 12482723847) (lf 6509830169) (lf 6509830169)) (lf 103916399665309) (lf 52233044189211) (lf 1925307))) (node (node (node (lf 1220741) (lf 3375401) (lf 1220741) (lf 1220741)) (node (lf 101716705222823) (lf 126455112319016) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 123710025212113)) (node (node (lf 29139004465171) (lf 3539287) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215841098488869093392) (lf 128657222615126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241787981) (lf 57731139051561)) (node (node (lf 1269787) (lf 1089543) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 11208532131) (lf 15704342535) (lf 11208532131) (lf 11208532131)) (lf 4228309039) (lf 68725987057755) (lf 140203706269886))) (node (node (node (lf 6198790635083801870468) (lf 3391797) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (lf 127008023044291) (lf 6913024067)) (node (node (lf 117110136316053) (lf 3424613) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834789) (lf 139653010145376) (lf 33538661834789) (lf 33538661834789)) (lf 5436465227) (lf 136904835899561)) (node (node (lf 10805813403) (lf 13422862408) (lf 10805813403) (lf 10805813403)) (lf 833265998702641304) (lf 122610110881943) (lf 16040960209)) (node (node (lf 125905424130211) (lf 12482723857) (lf 125905424130211) (lf 125905424130211)) (lf 860289795624386718) (lf 139103053766869) (lf 3293443))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (lf 12101532530700077023240) (lf 129757943210180)) (node (node (lf 100615985504407) (lf 3309935) (lf 100615985504407) (lf 100615985504407)) (lf 31339772698647) (lf 16040714439) (lf 13355938164705535475754)) (node (node (lf 6375596055) (lf 16644087928) (lf 6375596055) (lf 6375596055)) (lf 4094124085) (lf 119311441666201) (lf 2039929)) (node (node (lf 56628540153895) (lf 15704342545) (lf 56628540153895) (lf 56628540153895)) (lf 5033730115) (lf 69825498701911) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 136349643374616) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3342673) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 127558852591782)) (node (node (lf 119307817394327) (lf 3416479) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813353) (lf 5839151123) (lf 15906676941)) (node (node (lf 123705863938201) (lf 14227767303) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971885) (lf 50033349713947) (lf 8389501021))) (node (node (node (lf 73735) (lf 3506473) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 139649252048936) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 123709622460577)) (node (node (lf 46732801155093) (lf 3490139) (lf 46732801155093) (lf 46732801155093)) (node (lf 797232803100295312) (lf 123159932829786) (lf 797232803100295312) (lf 797232803100295312)) (lf 7315628109) (lf 128108608659657)) (node (node (lf 10404224882845128286226) (lf 1187973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639513) (lf 120960574849172) (lf 13503584176538181550126)) (node (node (lf 1351717) (lf 16912449543) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 51133398294557) (lf 1040505))) (node (node (node (lf 9887797121271134814212) (lf 3522869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 116560447045686) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486466154191170060422) (lf 106993846205060452603936802)) (node (node (lf 7822230220957683957892) (lf 3359079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363464594523139899412) (lf 138553766936676) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731147) (lf 15638012073)) (node (node (lf 10805813397) (lf 14362386518) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 122060287959190) (lf 15906709681)) (node (node (lf 99517413531813) (lf 14227767313) (lf 99517413531813) (lf 99517413531813)) (lf 4228358193) (lf 123709890928797) (lf 3449251))) (node (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 126456320278586) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 118208171532435) (lf 3391859) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835947558) (lf 53331750412361) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 17046741118) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 123709622493337) (lf 16712007864)) (node (node (lf 88859811084653856798556166) (lf 16912449553) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624713411) (lf 69825364451407) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3359011) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 100066832859176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 82814444134824463330082835) (lf 3473749) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (lf 1053962173398221003) (lf 66527500755045)) (node (node (lf 101715631349897) (lf 3359103) (lf 101715631349897) (lf 101715631349897)) (lf 3825655833) (lf 46734814781461) (lf 139104127590605)) (node (node (lf 2617548835) (lf 14630469639) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913244) (lf 12765561280206010400794) (lf 16980353213))) (node (node (node (lf 1122439) (lf 3309867) (lf 1122439) (lf 1122439)) (node (lf 101716705222793) (lf 116560312827956) (lf 101716705222793) (lf 101716705222793)) (lf 56630687948871) (lf 1013431976714698912)) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 15638257833)) (node (node (lf 120407060603027) (lf 11275378728) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297269) (lf 52232641470487) (lf 16040911055)) (node (node (lf 29140078370853) (lf 10200743953) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 53332555767837) (lf 1024097))) (node (node (node (lf 1286277) (lf 3473719) (lf 1286277) (lf 1286277)) (node (lf 1053944579064422562) (lf 125356540198966) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 44535120453701) (lf 59930162274341)) (node (node (lf 47830836387863) (lf 3506535) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 138553901154406) (lf 101716973625493) (lf 101716973625493)) (lf 100949364644900102929465414) (lf 61030211084363)) (node (node (lf 14832345237) (lf 15033475168) (lf 14832345237) (lf 14832345237)) (lf 11584834534455803985946) (lf 123709622509781) (lf 1071986469257216176)) (node (node (lf 6641602578041397330052) (lf 14630469649) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 516145) (lf 139103053717661) (lf 3383707))) (node (node (node (lf 1695919) (lf 3342661) (lf 1695919) (lf 1695919)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 119310502125705) (lf 13208364209916567371846)) (node (node (lf 7895918115861830975622) (lf 3539315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437260579116744491030) (lf 14027448521) (lf 59930565189677)) (node (node (lf 14966579355) (lf 10200743943) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 136904298930377) (lf 2089213)) (node (node (lf 127004935774371) (lf 92369177608216) (lf 127004935774371) (lf 127004935774371)) (lf 46734143692867) (lf 105784551419033653416149022) (lf 3178773)))) (node (node (node (node (lf 172037) (lf 3309861) (lf 172037) (lf 172037)) (node (lf 89464347826477860678565896) (lf 117659019165736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412634141899923931268) (lf 6510321745)) (node (node (lf 84672462880915) (lf 3408215) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 66527500754985)) (node (node (lf 7969822190145161576596) (lf 3473791) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825639465) (lf 12544200348022960848916) (lf 69826438324327)) (node (node (lf 3422871587) (lf 15301640199) (lf 3422871587) (lf 3422871587)) (lf 4228341815) (lf 999920078253801626) (lf 1720444884026638398))) (node (node (node (lf 40134926082057) (lf 3522863) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 125356405981236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486189767) (lf 7181475939)) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840803) (lf 126458870415456) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 16712016101)) (node (node (lf 1946378261) (lf 12214902838) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 1540278906820018198) (lf 140203773452495)) (node (node (lf 88253503491431971867082756) (lf 12080021521) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866551) (lf 123709890978005) (lf 3195139))) (node (node (node (lf 1679517) (lf 3391803) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 138550679928886) (lf 7315234859) (lf 7315234859)) (lf 12101532530700077023300) (lf 13134568224772871192612)) (node (node (lf 84022336846697872777953286) (lf 3441003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101167217803412) (lf 139653681234026) (lf 101167217803412) (lf 101167217803412)) (lf 13893198023) (lf 59930564976683)) (node (node (lf 6375612447) (lf 15436128358) (lf 6375612447) (lf 6375612447)) (lf 12819325099) (lf 123709622509769) (lf 811091)) (node (node (lf 30239321546787) (lf 15301640209) (lf 30239321546787) (lf 30239321546787)) (lf 499745) (lf 9298167940976408625308) (lf 3195149))) (node (node (node (lf 270353) (lf 3457353) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 123158724870216) (lf 4228259887) (lf 4228259887)) (lf 7969930299079227113608) (lf 13208364209916567142438)) (node (node (lf 84626873552489231146975240) (lf 3449251) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105015642742935) (lf 15101206729) (lf 68726792429613)) (node (node (lf 8191210140627843104918) (lf 12080021511) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107757) (lf 8265118743802991411352) (lf 2089195)) (node (node (lf 100617059360931) (lf 109961363914776) (lf 100617059360931) (lf 100617059360931)) (lf 55531042021443) (lf 123710025195679) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p2458784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27544ee85610c71305e029805501161c6c3ae4c1595161a9c5684c138d2a00a401589470d4e19ac4ad4c11864a00fc0834c0f981e2a0c3538a26981f1a6434d8a1a981b1cec27b875a981715e431c4c09887e1a2a603c7350d1530162ae855096432c843b44c038d6a1a32600c6b70eb92ffe27f848497f71d74149875297cb07d4182487f91d621fa5eac7370d152f1635b868c977b109c3494ba18e6a1a325cdc9610de625625ccc3430ee12e3e1a1876e96e31f5c48b879e96c30c2c3b84b4f9232230a450c8ff11412c9633e8b2504352d0658485389103246444e48479676230a417c6950d661afc4ae8b7112b120b60e987f18d8619a23e9c4310ced00060008965173600043d7896488c301943e587f08003118406c893d01a22d84000452186e60d521edc8cf123221e2000c0d108c2036449e80d70002008400f8b99030e25542b68949178a24e45e388990fa62134168837d06ce2ef2000c93d0002061c4aa8181175224e40118021003e00743b8876d17ae0cec34a8945126a0f6c10f8829105e1f343e9884711262204168846906fa13b44b4863b0b421734290894887b71a54010801f07b60b4442586b30d7e1f444ae895911922dc2000c01d003e041c40287d110fe20b449e802300421dc43b68bd706761a544a289351682119410d821f054610c4000461f830e041a230cbe5129a03445a7856112aa156c4a48565128a008c00f801d030e041c3d88801100a25b43e687d1112621fc29085a30c3e2544230860d17f52d3e068894d17aa2524011801f003a2d3c4b68ba112aa061c0838801100a1f343e8889310fe1db429086950d96187c2348944969f2f544a487b112aa1db434a86cb128a2d3c011801d171e224a5eac01f003a2cc42a884e517fe1f444028107030e25545d18bd512d92ffe3b686950aa2109c011801d10fe11945eb894497ab1db44928bd497fb0fb42264bfb884e15525fcc70f00c520c63ea8830905723fc4154bf786761b343b94bf5971a2ce25b8c02300422dc25f9c4190ccd2bfe3898afe977b2ef44b44be995ea21225b0c30b00460074190832b127224d45a381fd0ede257434a86d1128a2fa42188b6111ad2fc657a889497df18f433b4be98d2a07740fe86d10d8e25744a2895908622f0e31e867c9733007c00e8107100a1f44416887f178624e45f48bef173225b25e4c1fd0d192f0e0118021003a2d1c19b81dd0ede1a545e4821b178625125ccc78312820db45cc4bef8f5a1ec44b489550efa25045e2893906ce2fa25e2cb4703ba2f125f6cbdb10512fae220868a97d3008400f801d020e0b445f1880097cf0a6c03c4be586160cac5ef89349793008400e86950da22f225f1c90f108d2f8634e8768969f2d3c4a885f90a9d2f7e366876e97bb21ec5edc90f11892f665808826900f22fc4034bd78d961db25eac7ad0f6225a44aa86cb0d66173422683ed0a512f4e38f868097a310542944bcf8c062f362b0854e97971acc1044bc9843624d25e3c023003e2eea5e2c0230042007c00e8b47066e1dc43b7856d0aee1a544a489450a06147444987cd105221ec10d8bc388ca24d421881fd12b92f0635f876c977f106c0314bbd8efa25025ddc5030a392ee619b8302976f1f444164bb58eca211448c88ec9767103c2944bb18e32018a5d7c4470aa92eb6487890c9757156c3b84ba9866e1dc25a7c023003e2d3a5d3cb0110892e963668b7e9747155c5d0c6030a9d2e7e307855497371ed45cc896c92472e6c4914b9d8e3a1a325cdc7b517331ddc4b44b9786761dba5cac33b0609213e3ea884e97270ccc1824b918fa622625c7c7cd10f611942138550971b14745c5c8c911d6225a5c4c2cd170f22645c2c8bf10992e0e43d8b81921e224a5bfc3410ee52df632e8b7b962e212a5bcc5610ed92dde48c891696eb2cec47d4b73885e19da5b8c63d0cb92dbe43f88eb12012db627c8636925315b43b649238f5e25b2000c9290002248c03281f10fd6209647c882496d70d9c1a94b698d7e1dba42ec7d710b92d9e010801f05992d962208b4c96c71ab43b64b6188ca2d7e3e9888096bb15943b64b5b886e14e426a867696b314e43cf8b57914223fc48e4b558c8a1d925a9c50b0bd210dc29c4b51884e1a3a5a7c5050a392d362ac8550969723ec3b44b498e6a1d6a5a0c023003a2d025a3c33706092d162b08b438d661db25a0c465099211a259fc2b306e60b2259ec2b1061e079c166867d108a2cee48c88ce9673101432e4b378c7a196a59ac57b0ee12cce28287649663156c2a74b2f8cd619a425f871100c52cb63358669097e1072593c4e7164d2cae3a084e700f12ca631f86f30dc9236e48c88da964f0a7c03c46eb8c7e1baa592c8cf164724644134b21921e23f258fc2ef0cf22c7642b8b1b91d6235258cc1e903d62be657c8004962f1f444644b1581b20bc2589c4050a312c460f382ee96132c2444e4b0f8f9a211c1654b0d8f9a224c28d4b0b8a322c263eb88909607211416547e9800a06f458147df8fd21f0602787c10fbd2c1e3dd8004960b0014581c04f0f76241c3ee4b019232214257fc71500c52bf6220854c95f7101453f4af980ca1efc48487e895ef1fa40324af58f9e2442579c8ed123223ea578c0eb0aa12bbe0fe868e95db031c2964aeb83a619aa574c32d142d2b9e18c83231461) (ReplayFast.packedGroup 6 0x14e02a80530ca21c6c4f4863f0116022460b87590d661c7462dc7d313c92f2e47e876896a31a5c579c76515e61da2434c6950d6621a44f2492f84061a4a436c2030d1d1f563ea886c90d310c43e7c71f0ced0efe34c89e5169208563d889f484271edc4ee407b93d206bc03d87cd100221a44688c5b13da084c63a89bd0376270410a82df05b602841b283890f9e27c44ea86f3125e26e41958c7d01a203644e28303077e25d63d689f4925f15d42bd857d13a227744e68503080a16d428e848f97e21e4210ac63f035e31d44de81bb1382022c04489c9091e02843e789d5042a26e42ba857d021a27444e68503080a1a9c28e8891112e1f5c3e888ed1192162c32c89c50de22d1c0ee87590ede1c743428c68842b26f424780a10f9e27540d7806912ea014449780fd065631f406880d905b627141b28b4706060e743b78215030e27742b680cd00262f2a10ac32b020e08541f147cf8ac215942b489dd139a26e40c3803f0656041a247c1af05bd084e62d89ed00f61f3443d885306161dac63c89c106820cdc1a189bd138a26e424789c9073e0ae417882ef01b20774109821103ce27544f285650f9e27345a88464891f316c4f6807b0f9a214c63c89c1068626e419b89c5068226f43b5830b100206bc63d89d501b231f4050848f05c131f60818101007e061c4e6857713b9123e3288089091d31ee03d87cd10a6316c4f68c7913820d0c4dc8341137a1dac1858801035e194404485610aca27744e68187007e041c050848f05c131e63b5830b035e022404281bb137a0cec11f89c503ba0ac4177839f075627243c189f498ef0ae41784c7581120214366824498e71e4457acaf5118d316e03d87cd11a223f40d789e90c7e02240428c5b13ca1a5c3b4830b065e0cb43dc89b9137a277411d85630af207744ea89cd18e310c433e4c5b98b61da41858319065a31c44e24c5b8d2a316a638c9bd011202140fe823a98df1c7c33c407b80f627b4636c7b513e231ae3d78c5298d319e44f24c6788061962632c3f908521192631c50d160d317e06c8971873e0bc2495c777118b1dec30c47dd8f6a27c22dbc1e70cf9083631f86f5080e196203dc20d137a06ec4e088ef118a224c0d789e90c7e01ec2db87dd13aa15944e686a712551f763ee89d10ae22734353897098bb1acc3b74c3b90a224643ff497193d218fc495c6590de21bcc62e47dd8a0614743dec0a105bd16de4f4863f0ed60cdc4e287bb0cb21a9c4e685710aca27444ea85030b6d1eee0458089187516de4f4863f0ca2022428e80a105c2162c4e4848f8712305a03dc20d137a06ec4e081b3037223bc44981af13d218fc4b8892b00f6014449787cf13aa123c4e685710aee15f44e889dd1372101c1ff8503099a146c2db804f0fba1ef43dd8005011a033416f8337138a0af43b244cd92e224ac03d80a5015a2c12247c7cf13aa195c10689bd037627040d988dd035e27a431f89711256022c044840508060fe44e8856d0aea27744dc803f18be0c2c3b583370eb6271438e80d9030e04143ff87d710a222746318763057a1b9429e8005099a178c24787c898c70bcc17881e7075627945a489f498bf194402a805318be1c6c3ca82da98c31acc5a44c5d98ba27c262fc56d13ba31743db89f098bb022c044806b00d21d743ac87770d661d0a2c5c2b90ec908360d78089010a08344f28c5d13da1aec11f824503ba07f41858341138a2704158858a8f9f15942ad89cd080a27422c5c8ef11ba27a431f8651011602245a48c170eb61d744fa871d0de20eac372876505de21543e7891d0f3e162c3bd89d898bb08344f286b718b72d2462c48878a7e116c08147bf92121efa3efc7df00c91f2e06c853e891f123c3e5888698b31ebc4fa4c5581b20bca5ddc2b105e10836338889313d2022c044806b00d22eec10686f10de61d644f887770e85314605582ca977706bc04480850d2a1a5c34c8655048a27b44e683410ae215942be89c113a227544dc867b815e2eea106c8c5035e27a431f865907ea08344e6840513a219ec4f68c5118aa0c8c4e04c5586160b7c063832f137131464f4863f035e0fd410689cd080a274433d89ed0ed223ec3eb88cf0ca2022c044805500a6314438e875918aa1c6a62bc971125601ec17782f503360af406a8af898ab1c7c629c77713e9314633b843113aa155c627c7b913b931360c381048cf7022c04480850ab615d436689d513721d6c11f824508621c740ee830b06760d0433d89c51382235415880d90fa2215c179420d8ce2022c044808500d601a44ba86cf0eb608fc24082450e3a0774213830b0cf6233c3eb88fb0ed227b419d8565041a005c2294c4b86460acc1b382c89693022c0448b4898931d0c3ac4c478fba013a622c503188702bc28d4c418d46101432c4c3f971a1962583c7bd160d30f6218853898771bc43ae4c39815e0b2a61bc4050cb230d65c585189867092412685930b2204a4096848d09122c12618cb7b0cb50e5e1f784b108450e561cb805d072930be0fe8242985b12ec25b866698571ce4100868c97ab11245ea4c298982018c2e9871a984f12f420e4c25888e308c34585550e721cdc07980789847005c223868b0d1e1ce41034c21957a15845514c1f983e29fc2b08a7a983f15942bb8aa0983b12f42114c1b8e721d6a60cc0870116)) (q (ReplayFast.packedGroup 6 0x1762401c8ff100517662ec89ed0b3627c43db8c18989f18f434d8ca290fb23fc43e4afd8ab22bf242dc6450e3e315a3cbc86f10b5176610a87dd0b86313a10ac59b0116021c0288055042a1e5c31c85d898db10c460bc5390cee2e1658d88a28f2f1e5c62987970b9a316a590c08b011201a40358c9f191e1d723cbc2150b36022c043805100aa18e42ed47938d5a1a3230fc6c117e51176386808b01121afc3ae421593b2166c02880550b42085430d845d13aa30642ab855f0ac627b44e885dd139a26e4282832f0c3e27843c98796922f074c358866a913322645c282ca913b0fd428c479381160224034806b0eee1de43c987430d561d723cbc70d011602243ac461f8d46101428c8b211125117610a89d900a201542d0850b18da27b42b6857b0aee27442ee89b9139a1e5c4f084050a32224448c889d122e1ddc4fa85eb1906279464e871d0c3e2704057873108b9272606c831710d20eac64482f08f2f31b44f6805500a208542b685dd0aee27342bd89b913a2276428585a118fa27d42f58c7f13821e5c4e280d9062e21a41d588a5117e216417882b90efa27223cbc9b90b420cdc3b78c7b0f2e305a63fc0af18d231ec44888931232243c44e8917100221a429c89c5084e10c44f28c7f0d1626f438e8c1107b21e7a63ec21500aa014463689ed0ada31f2640c33716d131f63bb85dc964718fc32d42ed85da19fa3f5c7eb00c9235606c88bd886214fa3ebc6ab0ccd085602880550bb627743bb82148fa3142c2f188688f9b1c743ac460d917e22f22cdc60d13e2166c30ac7b513d9166e30689f10b361f3430a87708f9b18344f8859b0f9a18562b682128c1b18342cd806b00ce171c2e686148f9b084c2cd876d0d2a18344ea85e10b7e276428587cd138a2ea419d89c1137a1acc36586bf13ca27344f084310c7a14e444e88a30fae1f4446188d518fa32c23e6c50b0d2a1b3435986cb0d7e26f44f289cd13c2079c218863d0cfa234446a87cd0fa223bc45187650a860ac406c89c1173226e230bc76504362c8c476460d8c1a27d430b8c808b6f18f42db4cb3818e0492658c08b01121db434a86b30eb21afc4f286f111922782657c831043d32b619e81228c2f166c03580670b8e173430b4cab8c8a19da654c2b10591329e2138c7c969f02845a74ca58692031c1a5460d80a20154301860d0eee176a5a7c3f50a5923260dd8b3690a32d3c428459b80aa01442cd88c90c0618342ec48c9919208544ee4ca383761972650c5691731327e04580890eb5327604580890d661d6a2a3c5470611326e37886589933146459d8890992f15943b94c95815e0b3262cc63d18af079c33c48c993ea166c4e885e10b4218942fc89d90a0a31644f687710eda2d0c4f28c5713821afc46486cd137923264f289e10c7a1a540dd86cb139a101459c88c311921f5c3e888ed112e1d9428f82b1015e271419e89b890ab23fc42a4c5786162ea45cc8341138a26e44de8c570d7e278262bc1e707561a54282863d0d962734202803f0a32224444989190f9a214445488cf1052164433c867d0436133c395842b18ad324e48e88d391fe234a648c1bb05922dec59c4c8f8e0a1d0a646c0a10a3d322e38686689913229445f8858990f227c48788ee990b0cdc4e040538d2a014a641c5030862101429c8b090a310efe34a869b0ede26f4174834506820efc4dc80af1381166e035806700aa01442cd85dd0eee1862640c7ad13e131ee28186c50d5a27344f2843118f32d046344c4986621aa43b44c17814202bc16e89c090d3036429e47bb98f60b2a174c08b01121ccc382875880f7014c03d865101121ddc60b407b80a60efc03d89e90c7e27d410a89dd0af615dc2b689b9139a27440578503080a2ce44e088c311921f5c3e8889d11da245c44b87650a321684174461f8a7a1e7c06880d9073a187a174c08b0112021c3ad86370e3a17843cf853d073a0ba4068861f97722712029c07b13d218fc02989f50d9631244e6865b11861f5c467886880a701ec4f4863f0eee27c4379865b11861f5c46786cb00a62732240c5030a310efe1df86cb18f2187c1df857113a2140c03d89e90c7e022c04480850f76196c46188c90fae1f4446788970a3a0fd4240842716921d6c4f28c7d8e3a19da30fc3bf0aee277463c8c7d0bc6187a63fc089010a0cec6174c7d8d2a31e41df857113a2140c2be89b900f62d243b789e506161a6c4de833b068227144e080d905620b3429e8c7b9102211263cc3bf13ea15dc62dc7b113b90efe03d89e9139a31e44e8856d13ba316c34a83be98b7273422e850b13b227a403d863f18b6312432d88c30fae233c3bd805298b7273422e850b0c3f1e044ec445d93d201ec63c89d108ba15b44ee807b13d218fc30f8c5b13ea312432d88c30fae233c434876e9893022c044806b00d21bc43dd86b31891316e2b689dd0c3e01ec4f4876f0d6627945ca87d711862cdc379877713e12e56467877700a5187e03d89e90c7e022c044876b0f761d6c32d871d11861f5c46787b113ea2d2462d445d93d201ec63c89d10ada27742ba89b90c7e1a5434c86a713ca26f45a489f50bce1eec5ca87d70ffe230c32f845d0ede0c2c30f4b95913a14f406880d9138a07f45ca4c798c7e140c202851d112e1f44464865f16721a543dd4c7586821dba634c5030a35) (q (ReplayFast.packedGroup 6 0x23aa45fc96f11c922de4b188c0915f251c45f48ab927622da454c933115d22964af88aa9113256c4544875926e2292439c9431111219e4a9887480f324b44394037804a00da016c9270059006e00d8866809700940254047804a011a024c0250091010e03e8042808301f40204043805e010a020c02f008100460088078801f003c03c400d801a01e200cc995003123d64c8801891e7261400c48f193620062476c99d003123ae4d6801891cb26d400c48c19352006245fc98d003122de4c08018915f25e400c48ab934a0062454c9a1003122964be80189113262400c487593320062439c973003101be037801880db01b400c403d807a006201dc03b003100de01b8018805b00b400c4867924a0062038c071003100e601c8018809f219c027400590ce0012032c8b700c91f1e45b87c6902b22dc40a47e191ca1f823e2c8e50f891f0e47c87c2903b23e440e47f991f21fe23edc8f90fb5206e484881a9067241c4194821920e208240bc8ff102d21c64878c7c901b243c406486f921e22aa42fc90f10bd204648c8810834b24640d247e592321f92432c91911510a2e437828a84cb21bc132416990de05a23f6c86f0fd920fe4378864901321bc40447f5917e1fd204bc8bf012d20f645f88ae907722fc45243eb91d60faa3f7c8eb0fdd1d9647b8764907323d43b2481791e21d92408c8ed0ec9203e47987648c9f230432744d79112135a1f5c87307d5203643883ea8feb21d41f5428b907e0a2a3f9c83d0515099641d82648fdf20e413241a5902e06920b4c81102d1051640681448fdb203c0a240978fea025a3f2c7f3012d01963f780648fc31fb4032404f8fca013a3e4c7e1009d00163e480048f8f1f1c00247c58f8a00123e1c7c30009330631f889299231a9c648425d8c7a097261bc699186d30960088c24984700446114b1980662c6265fc03d19812f4e3228bd2984f0d1466c4b2b807a32fa153c03d1655038601880e083130204153407f80fe062205ac01f016906fe01081be838300840e041ef806607ba0f6c03303d907c601981f08813008c2044043803a010a020c01d008113ce04184f28167007c05944bb811612ea5fec03d17f930760158c268a0300ac60e4453807a114a225c03d0895113e01e844e88a300f4228444d807a1132210c02b0841012e01b804a855f022c28040cb804e032a066c0270199033e01380ce811302241574191810e0642023c037008d012601b8048964f00f459340f5807203d207bc03901ed03e601c80f8841700ec10542078076081a07dc03901f51076015841c8327021c0c9420980760822211c02b0845107e015841e884b00ac21241db8052076a0ecc02903b1075e01481d685d312c41744c9f9946327a1cbc02b072d2d563638772873701841cd48ef921e23bc5aa4cf389d2136c3ad44dd8eaa13743ae4cf1808a1212677c311162933b61f6868e91c323ac470484991fe212246ec90f11b933ae20b866e99d3142c5464ce7889213aa22ec45d00c9332e2188cca995710c46554ce585120a1c1774ce382860b2a3f1c04f116e1f8a670c5eb19bf142c29c4cdd8b4e2a3a3dfc7bf0009336e05082ca99b31b446694cd78e3a109c3454cd581b22802669c57d0ee5334634781dd05e5325e3688c969997332c33b4ccf8d8e1dba666c50b151d332e3af853e9993105c3334bf98e222fe2663c1fd0601331615c83b306a9330e1018308879705e40be8b3087930f2c03983c89983112c26c84e70ead32fe1de8b26997b0d8c3c3829904a532ee2eb85d500c532e62e885d300c532de02f8061072532d60be83cc99630b7c16d81550199328e3c0878914ed327e55d878314d12cb6596802b0cd512ee25d8500986f18f461b4c9d862a323e15c8c87873e0bba63fc6cd18e931f6477876488af115c22d862307c2087258fc645163d31ee0e3866897db2f742324be780762f9a5cac2ab0e7a1d6a599c027005614b2589c50516252c862b28bd6961706ec4f4c40500a924361388392919f0acc1588a4a9193156c2954893880a2ccc32c8b1711e50efe0dd83bf11911f9e0bc85548bbf18f431f8ad28b17162c6438868899b2fb410d445d920e1f9a1dfcb7b05910ba61f7849484bb19dc423865883431d94643853881bf019406f87ed11ca1ff203dc2b30591015628c8b8b0cb9014e5c1851880a3085402885c713a2014c4f285d908ba27840d082e900aa0efc03d41a1842a01442e389d108ba27842ec85c313ba014c4f285a113ea2c842f386cb1906273202ac21500a2171c4e8845d13c2176428185a10eda1a5436589cd080a2c2c5ca4051842a27c402885bf042501464f885d900a6166c045808700a201542d089d10bbe18e42bd8577137227344f285030862233c4f0808b01121afc3ae875b0de21c0c38e89e90c8a1dbc0d0890f113e234429f867701b21a844e2833b13790686449890d11ba23bc28c851b0f221b9c3b2840107ee068412e84cc919f022c044863d080a1a6428c88911126246448788cf10f619dc232871d007e26f4366875a98331cc4345405380a61acc04580890e621d6a5a4cbf10a31225647f889480a71acc3b685d900a62d2257acaf50cb52d265a48c18918f23fc4634c1993e2022c044875b0e6a25d25a4c5d900a62d244fa82150b86316a029c6ad00a627822ecc2150ef6) (ReplayFast.packedGroup 6 0x20ec434850b1c8f1dec4334b238aae14aa385c1bd16451c26385870900c539160f3864705e6036c3e14e438686390606382dc9c7f017c02e871a9c7b14fc5c2cb850cf938ee21886a1007e19f41edc3db08cd0f560f380d908621a8401f87cb1146229c5db88090f2e087408283d505e938e636584869c6f10d421b8af89c6b0e3c1c880629c670e7c1788e318f2e1d92689c5051a2538be28180af1c5b226428e445387da114a715c2f1161f2c3c4294e29837628ba713c1d30cd138963b082c89c4705c40c84e219bca1962472c9dd001e003447247e9836a1fa270fc643056a21c270ec3370601386e1b985ad1c330b2c5c3851a850b0bc414282f29c2f1434214853e9c2b07f419d82409c27028c15b82ca977f14ac2968159177d38462f086309c1f003c00880389c1b1cc43464e0b8aa238262728bfc9c0f0b34702cb7b1b3d380e3a6863a9c03106c3eb4d498de21c146a44dff8bd62a8a6fec3ed083937ee28285929bf302640654df78332096c1274df5820a20244534df38a3a37c65c8883898730c8461c4def88de0fb420f4ded8b7e14aa6f5c63f1921375646988a11ba937a65c3851c9bcf18143008d549bcb2c5c4074de3805e00cc4cf8de18376086a6ecc0af18211766043808b0bb218da5d8c7171761020604081bb13bd166e2cd8dd89bbf009c015894b0b9a14c22cdc0870116166c31d4ddd8b9a14aa6edc63f10213766043808b0c71375e01a80310a7d010e3ec8042916b16642c8812d025216ac58247e1800a193a2fbc7e115ee22d42fb85050f8210042d585189bab10c46e9c6770ebe14e2140c281050e08726e8c2c106a9373e0f38c6e9b9b19240f086789b970fbc258841e9b9336e422f4dc78a0a14626ddc4291b753716050852e9b87023c0704dc18aba14aa13fc27f043923d62be88f49b7f19a433686c5083936f61928c389b77143429c4db9910221e26dbc6ff188d36d62b487729b67140c29c48ff8afa23fa656c0eb0ad232b26d8c7030ccd322e3558c8a9b5b16a46d64daf95b618fc5664dad8252164a5dec1dd177936ae01f84649b53081434941ff83fe0c021b8c2b306e1338e3578bea86e30dc46714da786ce0d52628c2b306e231421dac3b7076a2bda6d2c6ff11e5343e15c8d0e9b4727040068011001e22aa66ec5b519b9368607583029b3f18f434d865c9b3b003c43a4d9b801e23026ccc08f0a1e14f26cbc71f15a9007600f801d0002040a6cac4190cdd364e20c852886df01ec1b78d9183622c126c7c4130a51363626c87529b172c6c4074d898c7a3242269c4d30a710fee22e83fb15ed361e31f8a429b0b02b40834d83880a11926c0c6b517d50fee62383fb0f7d35fe32186410f7d35be2f38d5c8c4321344038b91109621fc58b80af007e10146b78c110c4211a26bec1ab04a135962be8d649af7140c5564d79913231a26bbc8111186196a6bac5691a0535ce2b384410aa135c610184491aa9020603e8081043d35be20286a70a321d7c59c450785020a1c10c43fb8a0e0fec28c4d6d87ea19b26b5c4050cc135a62b286b89acf18fc5534d658d8a1db26b1c57d0d713586386895a9abf141c32588169abb140c29e4d5b8a06205a6acc2b306e2355e05882ca9aab0044006803a9aa700fc10e4d218cd6199c0d38d209aa300fc2344d4f8d5619a26a6c1bb0cc1352e06c8a109a932c8c54b4d478e1a19b21b7c2b306dd145e166875f0a2e19726a2cba711f12e260578b89188514262838509160d350e3538b389a830bc450b4d3f81a22cc269ec5130f8534ee2ad8b429a73156c3b64d3793c6268c3ef4d35837634ce5ed8be30cba2d3c1664d318aba34be075854e9a5b192c695c51110e134a60f281e115f1349e27687589a4b15742944d238cd6199c690c27703ad347e3868752985b30b4157436f86de34760db82c89a37156c5e04d198a2614440958af89a2f21844568c3306a5345600b81a71659344e05785a30a35344635f86689a1f0ecc1784d0d89ce112a685c6ad0d15342638686669a0f1aac34547ef83720da415282490fdd34162ba8d03867a1dc2680c12d160933fe1cf8a608d731ae43b649d9957a2a8c2f18ab090ef2764008800d001e219a204c409000a21da67ec84511f133ee3cb82ee99f30acc4384cf790ca236c61986e68fdf1bdc3f74cf5867a1dba267c4cf15ed22163b2884f11f1124624887c311093366285853c91f30d9c47c4c7d98fa336455785eb154133662f285e7153d31f65638aad0bc62aea637c2b905dd26d626d84e5090926c606c8540935b296c3798a5693532b443528a2e934b2fe4031841b0cd90806100869293431ad4345499d807a00e42a8499989ca114a4cac64518dd264656085a71569263656f86f315a126262ef89858de619624c0c63f0cb116de5688a2f15b216dc530497d8052009c16f408582f603da025c085009525e64bc8a17062e27da4bcc32b062a27ea4b9ca57123228c24b5ca0501b2294a4afc52d02ae14a24a9c0f1060524260098908925b017c09c4927807a00ec349492593f20cf4518491983762cfa487ca57067a2822484c0c1120f0b7c16e827503b123fe35c877291f30acc18f81bb059123de2b888f58d8a1dca479c1b9166d0efe34d83be8033253c00c48f1929623d2476c93f11e523ae4b588f091cb255c47648c192ce)))) (q (q (ReplayFast.packedGroup 6 0x3a2c5d489470ee21db4455840506160cec0578c4f10ea06ec750402780ae009c012800b0012001c075856302420cf4460ce7b11813a86466884f1d420b42762c88d1d8700fc6a8805b08c93b0635b8bc8971b1a9c2028b8d1bd13afe2bb876c9d7b10c475dc50b0bc614e26aec0d71ab905a609583a302d135762f68d5c9d731a6c21884051b553ade27f8e389cef00fc73b4eb5830a02b43f64eb386ce0acc1df4eb181e60c22756c38301560b42747c50b1d1d37a60dd8de90ec22ce2751c3f90c82197274fc1dd04813a3e2f5853c8fb31f640204e7788561192729ce8f1ca61dd2734c56d0ee1396636682409c9f18fc59c4e498b6a120270ac6bb1c29391e2818870927f140c29f4029801600240038029127e23026c8c1910c7100a601580290d7e19aa6a3c29b0411253e02b802700520cdc16f493f805600a43da8d4711d5015e00380090016015c74f493b991214fa02dc4c909e501661fb8b0480af002c003800900b624ec013802905be0d0c45482e11cd224fc02c896f07561eb4475838912860ae402b894f1c9217ac723405780ae15847274c1381b2357202cc00b000e002402d893b004e00a416f834311520d0443a80570ed639a449f802b0cd6256c02c894f01b239646c889570ada15dc4a589471826101473582f105723472735c03f10a6215c42c8b8110fe201c41d84811aa204147358d5c9cb324fc0058009000e0e7c68e40598016001c00480570ac21ddc72c405780b624ec49f800b0012001c02b82b910e6016475688ea80b3009c014838905c1015e02b80070016002449f839f10e60eac751405780b624ec02c8057004e002c004800700520b8473b88eb07323ab63d68ea38f0625ba73bce771d3b255c3d88ea29cef3a9c4b3805b1276009c0148e690016001c00482df068221d449f8b431cee22940f382ef10ae2c6c3bb896f132a1de445b4e7b8f5e3a8a734c05b12760c2c4be4e578a0a16b428d4d1d8f0621ca1bcc3791a39377e2ae852c80b7377c4b7805b1c9d377e02d89571b23002c00480071ac31ddc599c7b711d5016e72b8933127e0ac4186800b0012001c02d80190ac62ccc475837d0f6a259c7498e6912952cce3bb896f000e002c004805b003235842fc88671cae24cc6ef8505127e0eac2b182b1061a1ebc4b38771068a2d0c5998875114a33ee3b281e719f5358649f8e571266377c003800b0012016c00c856305620c343be87790ef6153c4a1896310ce03442828e330c7e00ac0148e7a9667002c00480070f5e259c3b68b430d7e3ab202dc05b12de1ddc0058009000e23ac1be8eb31cae24cc2bd8b331d3a252a02dc00b0012001c02d87ad11d5016e49f83ab001600240038e5712663acc299857b1d620d1443a8b331296140c158830d00b600a45a188a503ce0bbc42988710c7a35844ad4d5785620c341d480dd05e106de0db8d9086f70dec6ab45f38be610b429c4eb3801600240038e9f9d3e2302599ce57126615bc5994eb1804e00940038121024a3abe0b680fa9d5b256c31e88a49d571aec3b94ea987fe1f0a753c00b0012001c74fc7af0f6a25bc73fc77711d5395e72b8e7f12dd395e0058009000e395c73a4e7f801600240038e5711821ddc73f4e57800e00240058ea711d63a7c72b4ea79d463a7c7274ea38eee25ba74fc93f05620c340058009000e3a7c4a780d91d4e3a2c0578ea10f76226416588870bc2168442688af100e15dc7514ea7927e3a7c4a780d905620c340058009000e23ac1be8ea70ada15dc4a58947110f02bc2818e2f059621144268881100e221a753c2c301fa3a963b8876d0d9a0d1a44cc0af11323112751c101030218d274fc5611666252c05780fd127e0ac418682c31d420b2c74f895b0ee21db436383469d43002c004800706fa0d9c74d88ea9d3f1584599894b015e0b0c0058009000e3a8474f88ea9d4321345c880fd0016002400387710eda0d1c3688947080a14742828e469d3f0df474ec93f05620c347344e9b8efa21ca310c0af0c41195636586549d33040c61d82f29bd306ec3538de89d2f1c9422e43b98772035417846558056009427f855f090d0b3641c876510e22e4442788fd0a3a0b3432a87689cef00ac01286951cee304a6efc00700160024478856f1bbd3a562f58859107621a2749c55b16653a4631e81a09d1f002c00480070ac215ec2bb894f1152251c746c4051c5d3a2e0058009000e23c42b68dde9d131e5c1794e639cc62162743c505015e386a742c5050a353a0e2b3854e9d03171c2974e7f8f6a23aa73ec3ab05dd39ee6a3895a9cf31cdc3464e7789fe121a73ac7af118139ce3458e718d1e1ce41034e6f8c7a079c637885310ae2f6c5db887f1636196410e84690cf21bc43e6c2a109da1f32310c1bb0c420b326f4c40516720b343af8de8989f002c00480070d661b344528c4f10e939b61a287709cd713b42f085a1030218da734c76d1ca71afc729895a9ccf15b45994e659072398e41d87ca8f77140c05787bb10d139862bd8b429cbf15dc5eb4dbf824a04840b681929ac335846df4e5d8c8a068272dc67d01ae34a272cc8eb1caf1edc4ab4e55970e1462729c00b0012001c35986cd0d96229443a8d89128d394620383ff16092c264348b091885393e3d889569c9b191460b4e4b81ce046a724c00b0012001c06c82f110b2) (ReplayFast.packedGroup 6 0x140c61b4eeb94660ae45184971861a25c2774ca6d037628624b9c973142d3b9e186831f142d3b960bc83c6813b027409c49a580a200344d24ee38f6e2afa66eccdd152216b45574ee181d2153a76fc1f906013b761e0836714e92c3e5878b149db701440078011001a23aa76cc179164d386e14e89669bd303cc2a7496780a2259a012c325004926262828e1a842b0c5c10a47bb85621eea45ac6d513111c2e37b870a88b3141445a445788b2115a310c6a71bd100963538620804300840124101804204021eac31507a938de01a8e369c370acc70d4d29806634a2743c2b31d0d1eee18887ba9a6f257469b4eb3863e3aca1bcc31f06f138063878e0091e71a6c47947cf8c8a1f3a6d2c69b1b4932e639c8cb89afb155c6ee4295852a35f2128c1a904a1120e24184d9090d2296028800f001a00444524c099812249a76bc43f1341249e028800d0022003c4934ed582f60c22769ca2b03fa2b525f3c05117cd259e00789669d97202444d4e8985720bca362c6c516b933be19b876e99db0df4654c30d19513216676841c98ef2e042404c6b807e0cac10f4c61834e1a3a62dc0eb066a0c12629c01301952f7e4a38ed3002639d25ecc0af06220b2a5cec0c7067e0b7a4f8c3ab17f127b6355868c93cb07745ce49e1900e041a4e8ce8911b127361a28bde938b004c0674615873e31da109c6cd0ed9014630a89f100a2084a30ac61518a5270615882f2937b005c22549b98e6a300a4bac2f317b2086a411c2b119dd1f7600a80ca8c2b014462d41f1904607c2229ce3908a612122ecc63d0cf1166e0d381d881170ac416540678a1617ac61e405180a2274403389f10b3615b430a40878b72100428c4069867a1dca028c0510b3615ec4f680670fb9014603389f10c2a166c2ec89b900ce27c4045808700a215dc31b89cd12ea1784281806918d62714434889f1702146462283f5080a27044f089bd18c227924dec6bf0cd61dbc0e9830b07aa26f2635c50318c227946418c3d13c2227c35f8b810ede31146424bf18d5a1dba577c317015e0df41588b0f042927d605782d08beb035c2fa853c89a7135426949d5839a0b822ecc9d50bb23b2c4f6492b97e2395a2ecc06713e217643d489f4842b0eac58a406b8d622bba033c08b010e085431b859b00ce01ac63589ed0ac224aa10ac5c304293b4e16f8099128d3b46184822f06052776379865a80d301a4033806b0b6a16b44ee85fd10ed3b3e2818c6c9d9b220461e4ecb8ac2166a764c2b91b1517664ea86030bb13b1e438885316293a9e2138c189d430fd43334e9d824a048c04c80fa9d27031c2954e91890a114c2434e8b86da292a618c6a7037630c447c4e7b949629dc42d8a709ceb0c146a383029cd3055c60e8e67802a0332712c2df05b605547124e5b85b6394e1c2838700c538d616f82db0cd219ac0aa84bf1c4b09e40314e0f967622046e985390a821ca43af850d0a1e396a6e9cb3b1102374a6f3c3410686011a6e7c55b0a5135c6260815900c534f62888d3c828f167c3c4816b028e04e2332c7990a5e19941704d559c4a197265dc4ff0ad618c265cc6b703f61a32633c6fd18cd23b64e2800f001a00444764cb18f6a1ebc5724c8794ea321c52f4c4f8046008433048a99372003c008800d115130a61588e9097f30ac418682ee97ef05e407b4bbf82aa032a5d8cb3305de0bc40f380d914152cce5528dcf14cd2cbe2028c3e800f001c71a4aff800e379a4d2c0071c1d26760038bb08e13001c384497d800e2efa4b7c0071ae1259e0038d5492c7001c4d2406f800e01ba036c00700d900e6003803880e3001c038403b800e00ea4adc007133900f6003803c924f001c4934957800e32ea4a7c00717f1252e0038cb8928f001c6584943800e30a2499c00715fd23060038b2e80c7001c03148ab897e107a3f4c4b109250946134825089a30b74170834103b1101e28189c88203101c1ff87e880af14fc268853c80172cdc479800a804f07942838678804b06e4005c1b31609002606c8100800f001c004800b004a25bc73a802512de009c3d88e5f12ad00a62bb86b8804b1ddc0124027804a009c75389671d163a72013c947004a002c0048007118200a44ad8405004e140c02b800b0012001c4a788ab128624cc67a8d030d2a15ec4ab8c4f0d66230c46588a511022d7c2188c3d0c3a117a4a1c009000e002c4a788ab0052256c0138503015e250c43a83251719250e02b865586762f7a012c00b0012001c47587b50f6e259c4ab80250ada15dc4a58655128d00960048007001623ac3da89670f6e255c01289470caa399c478465580160024003805711d61ed44b38655067621d419b88ab067a22a418580270052256c49bc503005702bc5c64025800e002400588eb0f6e255c3da89670056009475b4655800e002400588eb0f6e255c3da896712fa22ac32a8321063e24cc49b857b17ed19560048007001623ac3da896712fa22ac3db89570f5a25bc3c1894305660df4734894b0052394c4ad4027801600240038019004e255c59980070016002400c8e9d004f015c014895b00160024003802711d61ed43d6896712de3a4c2b0865512962ea44a3877f1156258c1be863f17ee21d418f8c911a3b0acc68e4bf797ee015a013c0570052256c0058009000e009c454877712de1ebc4b385610caa)) (q (ReplayFast.packedGroup 6 0x10c46e98844a0234044809c7ad15a140467e987ad1947328c5248a8b131a30c4517500f8f0232c2806c6290eb13fde03a8ff6827301dc17481390b3d0e5e1f6844a82730e5c03981390a560a4414f80770f0240242b68cb0a0172b7438f8ad6a0131d64803c47b096e0aba802c71f1d9d0e5e3c48396a0031eac8028a909fcb0c8c1868a5c872f40041cb81751fc90e5e8008781072e32d42cf50058f5629fc55f8abd1de62a8209cc09b027114862909003907e1d92800c29f05223ffc3ac492d8842109400a892c9fff11ec25b84249ffb017c03083989ff70df451f4ff995a229245308a2f15b22634158830f06fa0efa7fbc17d02ea167c3c282e89feb0a4414f87589fe70f141e1800e9fe301d403b83cc8273052409c4c71955a2b646388a8a9fdf0acc2904fed85b60b8419a8f16819f0484091814f019d3fae32286789fd32a5c3228a949e733ce45114fe794ce140c5324fcf9f9e2a4a7f2c78107993f8e5458a2f15be2b945688aad15b229845098431116a079c06c831b1e76230a7f0cacb15462b2454084310f9d3f7e32e88b5148606ec5144d979b2e2b6a7eecacb0e3e2b22658cfbb19613f6e7dd8fd995c21ee45624fd781121d627eacacf15ae28b452f8a47079f0ac41e74fd19fa22a8a726c71f1c993f4e2ef8acb0c8a2b227e8c5e715793f3e2da8abc9f9b11e47e5c4b708393f2658c82ee9f8f18fc7104fc595ae16b45594c078d66301a7e1c4310a06117c5af88389f8306ec18f821a875f0ebc1d88af69f7f07943918678917f003c45f4fbd896e12f431d4fbb8f6a3ee63d68ae29f6f120428c8505153d302e27f8c0a9f6b1b0c79e49278ad6249a7d9c2c110213e9e1fa8fa69f6303bc2aa4faf8d62071c5964fad8aba3a4a6efc0c71bbd3eae358868c9a0304a46804f878536081a7bbc7b51e3f1ddc52f49278d5e3c8a48bc7a7122e0c247c38f768403184c30887a50f42249c10283091e3e152c1004f1381d6158c2a7495f962e19722acc5591e25032e296895f01953ea6297810d0a513e9e2d085289f430ce47d04fa59f3a3c7c1e187a31f021a4a21fc73f087d3e8e2a583089f430f140738306978b1cd45e24f9f888e00f248bc0f3122d3c7e7ce83091e3e245c7ca80389f3b0f147584f9b87ee11627ccc339009604727cbc6930e6e1ce40074f95888e1a4a45fc00d002222fa6c2c1851b093e4e05280209f231cdc39c89a49f1f24cc3cc4f8d8eb61d4c13980889f172edc43f821d08ce0a84276875a9f1320743e44f878c2603cc34485549f0b253c3ab4f838666331a7c0c4470892003401e4f7f82a2064200cc011001a003c00c4f7d866620627bdc5550892249a7bcc7b515ad3dde102896f0aa93dd60ab80cc80b7119402d84689dbf0ccc76f4f7380c6106c2944947928e033402e81d89ee313642254cbf811232fa7b7c56f1e5614aa7b6c1cd05bd3dae10283c30601245e39f874113490a0e21e855283df2b645178a49122e2b420cbc1970506096c0f74f698a06068274bc7271d2d3d9e06182dc903307f418241ef83de20640e04f65867a0cec0234f638ab615327b0c3331c493d7e197831913f5388e31d8e230c613d762b88bd69eb709ac12a4f59831a0f14073817e9eaf23e431e8bb49a1b1a34686868e9eab1abc604438d871a0e2c0314f5389121f7a652c2db194a0b827a8c5eb18d93d3e21881a09e9b0c5415d81df1cf93d2e7a58a250d3e2b227a5c6970d4a289a6b8cacf0d4a28b2028c0511ae1379e0288de69c4b01447124e5b80a2396a71ac0511c69001e028800695ff014457f499d80a22672384c0510e1125f6028897c92df01444b7496380a2258a007c051001d0036028800c80230144008495780a2255a4a7c051129d2cae0288b2a929701444a54c2580a230924a1c051128524ce0288932854f014415348c180a22302023c051008d01260288048964f0144593406380a2018a7a4c6b50e6e10fe21f86909e8f01444b3800d0022003c01e86909e8b05447204f438eee1dec55d49dd8c7e27727a0c3211c253cfe13b82e09b3701440088d9a9e7b01440e98e270cd612fc7124f3b96762c04790876105e53ce652a81e7157d394e0288e529e6f09d479ac15907313cce2a685550ace03d26cec05100223672798c051000e1c346644ed980a20c143478ed90d193cbe04c80f4899b13346cf44ef885e13bc23343cf861e079c34d863d0376197446188cd160220c442782ef04320f3c1644dc99b9214fa796c52b0a5e15ac20f4f2b80a2172c2e780629e53004c5a383370132241a793c051001e00340088872996332c45704f258f5e29ca791c0510832364c333866b12be130413b80629e43079c350867c8927137c1f884929e3f03c41844f1d80e601dc78dc44b1e33005407b409d82e6027278bc14f03213c56351840508bd3c4e21e854c9e230ab41214f0f8d9e1212410c71f1485206641088189e1b0f141e18da29e171b3c3ae4f0985521d62783c63f15e53c16077806c9e07244444a84809e031bc4276875288a7114c11bc051046e011a77fc17b02fa0c0a77ec5610a993bee102868c9df30ecc77bc8711deb246c3cf4ef3880a140c31e8c3d1de2227a4c2c63f13091e7620285030c7a10c434c8ef1113e234461e879d0ced3bc65ed8b810cb21e3c28c4eef880a10c434c825c9ddb) (q (ReplayFast.packedGroup 6 0x29ac1598a3c80fb020c03e89d30862119a865c631219318dc0c78580a18f054431b50c5877a0eec6cd4d9d801a3672861c271011143060f2872b0bb142fe01a80330cf9326e34a83f51936021285ec4ff0abe18c285dc2b110e142e60dd89dca16f289462b8a56a16b155c29450b39ec23ff483550b1865a0cbc4fb4ccb94de1c7c53840938572369c4b8816101262c62071c0e300710bb621882ed19951296230888f0949057e0b3815ea15f0dcc15983529c8b1924722427f83ca09fa070c0fd01c1057e0af8104894b119423384a509e542b62df8e92a15702bc19281029b97372c57150a9951210c455550a788a20fca852c1e710b60ac458e8e7c9b3700346cd502f8b8240ba851c2b11cf9423e38f8c16834b06c415a81e10349420e5118ac110b629522e3c7ad15b902163bd8084828f42545494085828e021425e85c7201d41ce1be8a44a09f0e9467f503f943e2a945538a5103ce3faa81dcd7b207d400650e81e7149d3ffe31e87d29fa3413c53a4b9f8e761e9a496c6450cf9171e35f903a828f1e0404285bf0b8e401209cca6314362a0c64e8a4c82271cf478440858272044c82587850ef602141f78781002e1e242cf83ed07ea1a5435f86cb0d9a1acc7e98147125a3ffc039907304122e7c1848c7102d63f4453a8a8915ae2aac5628a5f153610c42f382b91ed13f4680090830f563f44468908f158142868508a46828f0fbc3c08015028e40142b68634a1432a2454d8a2d159e2b140128a10926f2a145148aa714862a5c49b8a0c810b1dec042909f8f0240168138ae51fc71edc56340858ef6044c2ff87850272412c3c086b30bf21b3436586bf0bc2005434a87891fc6427c3b5857b010a0c0c8028c70a13f109402f8fd31f7a1dc40c890050686328a7f1c7810d661afc7e986cd0d960fd434a856d1ba6328c5d48e931fc5374e3d68add15122b5c55590431ba540167e987ad15ba2a2454d8ad7200a2aaa84ec33305b9426e54c8503155131565278c551401426658b8980a12f0e7c5364ac3a12e2b8c3d88ac2a12f1ebc3dc8ac6a12b28dc0dd8a1ca1270df4648509181b22702847cbdb116942162818c3c95d30c6457441138f12044a841c7ab15823ce44ca8abe8f77296c55387bb1419136e26d84e90eb1412627284e90d250f3e5688a2f14920f3c530503f95b228bc5458aad14c20f545095029a07e28b280cc3ab14b1390e08a81191ed9372e1d58a5c82271dec089460f94da286453783cf1495044e82586b30225182e01f84628227044c825908521061e0409c86cb0d9a182c3c28fd32051182e36590250d9a12f402f8dcb07ea3ff430585250ed60b72305ce430a56030484790190c1e182c226855101ea0cdc824508f8f0a390c34a8ba9204e3f8a6f6c2050601044e82590850ada37b4841903d204a017c25b863b0ee2044c711508d8f3e34cc48d508b942a315c5185019a032153a844cac9144e23e45204e058376381447c5087873e2962842d04b21061b2c21050838d7e412a840c2e105b60d0c066507f884e1f3a64ec1e7193941f61b6837d146531c653b8adf15b228bc5308d7b0572079c3228c71101d41ee1d28a629d2715bc74950798a9e41de272844ca0eb2dbc6a84cff99fe29da638cb1b18e141ce0bd81730b3d35ee6bd8a9c82d717fc0b5859ea0e3056c031416b82d618da837c0c51edd41b61918a48a0d70ccc16d50699ede0d2a833caa510d2282a832ca6714a20e7c5995063949a30f452c4f89857206820dfcf89037d418615c8a5ca02b4054525505f813200e20f9c1f3035941765558a9b148e19ec508505b838606b282cc5031c41415e0e481ad04d60b8282ac3ab1495414e2a8809912b541465558ad7187a2a22827c39f14bd3bae4678eeaa09b0ecc527504b8ef6403a649cc930f3d4126305860f0aa2254c4d281ff12b5411e53a83b314bd261682383b313093abe09289091d5e048223dc47d08f618c24c2c98514d9411e8238a56930b2614538504794b626b44c05045874a29b2821c3a514e941061a582dca07f06ec523503d8b7e140281dc6cb0849409635f9024a0730a5c148827aa06f295c1898a3e82731e2409c4d679ace2a8a7ecd0331fb140d65558a4714be208c50850338f6a1edc561503182f22692817c5c500c5404654d8503155504e63bd8781202204e2816c33305bd40ae53380d913f940867fa83c6a00f0cd416f41398f0a04e27edc1791a8f05d404f806c82733f6c3658fdb200e04e425e90210f02171c2df841f002e1b343598d471fa60f341e48179168e40a665190278f5a1ec45624ca395a2328c5724fdb8f0204e481085c70b7e3f6a803c139204216fc03b90071fe94096365841ea0431dec810502385723882810c139097a1094365900e82731e1409c501f9ca60b8280ec2670eb1406e36c83529cf729bc73d8a18a03302742cf501797fa1552599ca511666287a09cc77b02721afc8074931817a027a00ec01d126140567f38a6710d227f26d3c2b31b4d404635f8cb0a01301dc1e34b7191861c7c5b841398f1204e27fbc71f0f3d3ba63d68eda82731dec09c4dd59dd228ca410c8211481374e38f879f1baa247209ccff70f020f3409c85e105220a7c03b83c90d2a40242fc900d201e1b2c36686b31752404453a8acf15ba2b945238aab15ae28b454488f90e3e) (ReplayFast.packedGroup 6 0x2a6c53a909f04ba1e045558acf15ae114c544814905720acc52f8cef148d0526281863d0291114e2bb87750e0e114a75bc2b906e60c447174c5f85720c5c62f4d8b954a29045138a0b22ba2a0a2efd09f04ba2de484f8d8b22ae09742ef833706760cf475b8a6d1fce28cc50c89fd22b63afc5314eb79b16177c7b2833d06760cdc84f915706da40f45648aa51482289c50585030566456c8908a8307ea15dc75b503d9b16177c19b836d06760b948ab903d121e2a8c51f8a250a060acc6de884522c2204281ecd8b0bbe0cdc19e915706161e048aa902f8f5a29222efd09f1b16455c185825d0bbe29bc5368fe7149618f4817857b06860d143838a331dd628648498a62a05f299c537825d13fa40bc53185770f02114a817c40508620f543e58a19113e0d045c0867b1465177e84f8d8b22ae0c2c12e902f15922964552836d073e0ae4281903d0bbe2c5450583450e0e1eb46078ad90efe41622efc85310e2447c2ef503d954a0c2c2bb857b1506282c2028e2f14820d04607911b144d40be84f8d8b22ae0c2c12e902f14ae2a8c1cf82b90a0640f488983450e0e2894540843121e645863d68fd30efe2b42889c30b1546140c81e8a0901b22c54429885910e220ec7e9853f0efe10c42298a80a07b15dc2bd8a81141210c47318b14a05f444c8af470789fe302c31881171c7212141f6903c88a713fc31c863102a640bc0c8807500e6114c3ae875b0e0e1d0a889c63d213e15dc2bd87812225457e12e876ca2bb140c8adc3250055456633a853ea2271eb46bd8a8b155a284c53084312225455e3d687811539362e12e876e8293362c0a451558566455274fc1af1d3d45561b6863d22a602bc165884510221eb46bd51538f5a284a8a8c1af16713f0e15c8e311939085615c887110a60852780c27500c50526281863d101e2c5c20286991ffe3f0c32c871d1e01026e04d81490199453e34d89dca29b18f4260c405227d12e626084b90eb9452e3508a24a29321fc234514781e239d28a2ca49151628bc0128a12a2872b648a0c7b1157d44fe6f88518a27b1ec4535513b95a244e63d88abca26f29245458a2f1af62c2a89ac7b114fd44ce54e91318f622a4212ec77b04b944be6c587d281270e7c049512da1ee2842895ca9d155a226450951298b7e15b429443db87b619da893d05f120d44962028a8aa24709bc13882e0a047101481150eb801a43aa3dec1af0f7944861928e2ea23f1dfc88ec7ad15b1446e53782b9154a282c18d80d91cd62ec212ec78504b93abe06383430aea3aba88ccd3311a143563e580d9063643544535117943e28e418f82b3192144562bd8d02a2270ae47325107907620e2823c1bb1022230c59c4ef1880a1e725fac40505ba0b6c05081af17e9097612e909e99472f7c0d789dc8f3b00fc1d9831b1cdd0976825825d0b7e15b431885290e9a021212ec78104ba0bde56c87ad15ad097682586bf0f023f4c36686cb0d2a160c17b825d0ac22ea46518771061640fc3d68a7515122b3c5168a470b7b0acc1b38c9084bb186c7e9903f0f3a2aac5728add12d227bc5448acf0a0610c4805840504ba19dc37a86f711a22e042de84808f3b411c809903f1de22b7c3ce8aa69de33bc4826c7ad15593bc620288b511962d7c7e9843108be13b4778503f95363b263d68a9c85ef412c35f87811fa61b34365869505ee3bf42138ec9207e29d45448a2d21e6297a81fd03f208f1eb4545503fa0263f4c8238405207d411e5388a2921e6296a81fc6f3116a0974461871f167616da764ca6514f2293c8798a1c85ef0bdc53d8aab154e2a345519111080a40fc42388b498e3222c2794985889a247e0bc8537802a03d217bcfd305ee31c4883891f208e1f4c4688b1b17b626147238503080a14dc4074e47a09a29922dec5bd0a390bde2998fd318e2441c48f87d305ee234453a8a9b1c8e297a48fca1b150a29e45318a4d0a063b2442d42f78fa6234446c8b1b0f2e247c3cf82f70a061e74438853794ae0ae453642f794ca293c80082b905ee14dc4075107a2164434665871f0a0610c4514910714b54446556871f154d443e4108a48a21b2a1438f8a8a9de3140c202879d221a3bc451785a110f618c475c857b14253f767ee8ad0a21b3bb43ce898ca2172a5c38f8a9ca1eb29d45448a2d21ea297a82ccfd314de2b4c82c8ad6a2131ed454d45bd828616f282ccac9152a2a945418a590de6101415c9058a20f0ae46c58f20a20b0ae44e8510381b20c6c1794e2b81b602a4715510190c20d526adcd5b155143fe0ea866ca01301d480450fda0720f1a87dc26d04a943e60b781790245391e15c8e46a1ef2a6c5558c45148d43be8778ad4a1eb10c4879cc9d163a3c82878ca65200231bc52750ef993a2972876c2b910e10c9e193891880fb278c03e89caa1d7003c008888891e71bdc47950e9a1ce2a02004cac514be2aac0048a10a1cf2b2454990851545439603a80770e760f1c3d350e385720d52870ca25193a295a004c18700112cde0728038820318f459b81010cb122ce1918a408b7b013c45985bca1bf0c4c5dd50dd829e054416e4fb38a123ecc58350db8cba2dec65450d98566204286bc891188943563cb82f499f70ae467d50d390a60bba868c503149d239600888e48a2f2f6c5f1851710e1433e00980cca19b299c1598a388107))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2403445c78c8a1b9a17bd17d0f12171c17b514b981e452c5404937926e2b2a8a5d14b1591477e281912ea2bb2aac54d8acf1512291c516915d142145fe4548d9d21d60064457917f22ba368a8eec2710eb9476e314876ca3b309dc0ed51d78f5a297a8eac0171a45474e35f857b0ed939368bf88bf002200340078019115e22946ce88b70a0610c43508e4ca3a3362c56451cf908a32a2868d0d114a12f661588bd8a39b2aac56b8a89142228b41ea8a5ea39707541704b55868a2d52793d17f1e4e22bc47688bf1b3a22a44528ef121d525864b089a713ce1f7a8e4c959133e277c3ef51c7807a00e42aa51af81d60cf48d78da084870aac0fc82429b7b36f45354ebf9d7e29d28decad7159e18f48de51c58d9a36d28e1c8e50f6222fa8e0c75d0ea60a4c04450a1953628448508a47159e28b4544876322b546fe3798a42a37b1a6459c4db5868a36d28ddc3431b6946e61d582f0a36f29ac5488a07147a0d9c61c514594ee2a745638a49056645128dac33b199d46ce186831514292eee1868bba9d3302bc74c51b183a219a25f2c0eb17c946be5f38304a35b00e401d8304a35718f434c8bf49d53225440b8519057a0aec7544c798a0631e2664c70f199146a602e81d51181396e1a18e5aa3371b1c8264e5b9ca6396c16e81d50186018a042c66d010a19a28ccc78d2009465635f8db0a147287418f8a4f2002428a8b3c5df1535447601a8031006638f2889c6cb19a5404e3d888e49de71ec454e4de78f6e23922fec0dd01b62be217bc2f70bf9374e18a8e7c8bfb01a42fe91988bf7465c53b42f7a352374c3bd85fb00d217f417b45fb9de6191403485fd0bf61afc7648de70f0a444c56e4ef380d217f42fd86bf1d9233bc6f39113209a43d26f3c57709fe1dd46f38e909ba7374c8cd80690bfa44726e9d1a90ef601a42fe919500d217f46e9863d2025374e8d580690bfa17848b38cef0d2a1b2c3c28dd315ca2b447798a8aa2cf140c8b387ad14be0ae420388711422214c7648c9d0d9a28b28b3ca6122ce0ae476488710d9a214c64e8a2ea3571dec03485fd207d46a603485fd14921eb43bd8a46a34f13b431151a591a23c82809d013159d468e3db8a74a343282452b886990d2467e6448c5e8fef1fdc05951918de21d5287ad0f51555403e56187771fb1171e807917d23221dec2e3519d8ef23f4a2e3c5fd05ee17f4322919d0f0a171a8cec78515bd4646807917d0bfa464456c87ad23371dec56b5191a01e45f42fe9191233329dc3bd91978f5a29d28c8c77b201e45f42fe85e1207e46448cacaad23271eb455551918a06464c8c88ae5074a33e448d879f0f0a402a8c8c50305660dcc41c88111076211484291910f5a2a2c6b28ad0a327140c1599193232a33e4408889f108a421447c8a89184e28b28cac50305663bcc40888450f5a2a2c47c8c27145d464e28182b32326447c50851938a060acc1b98811108a46463d6918f9872284a8c6c7ad117d2fee36584ff17f5462e61c8a08a3131d6c25dc4bb0ea9461e3db8abca30b3114509517f801a00448bf518391f22e9c64e48af801a004400788aea3030d14667517f801e23c25cbc6d1172d45f63c0917b8ef640128bcd1351515457e8af8aaca2ef281c8bac7b11425445e53d8367222d45ce5f18c38a2e30d9c1598c3911f227da693c2a11a4d458e3659162a2df1edc53f51478f6e281a807c77b201d33c62bc84ff19e1403e034900e87470e8c6d3400b8d36002a176c69d05d93bce34c8ef288a70ac42294fff8026451a798c6c11e613f2634c8ffe9cdf0bc406e80db1f91313e34c8e6e8017313c00544cd8d361332852c31f21493cee0f38f3a9cef1a8473b50c18d3643027d7c0171f5d3efe3228fbe9f333e6408f4971856225c20d2c64903493d663048f58a2db1a5c3b4504f8c063c4a4b7c20512dd39a61a7904e8fd3149c73443ef87de1fa2028c27900a145ae1b38ca8a0cf419c52c5169951a280462f8a4ea2cf2ab453b8a131af6298415c8e3118bd44ae8958a48a28b451456840698ef601a28b2c7b114ed458e2be876ca2c31d7426e82aea2bf1ec45505157947a45563d88a48a2a70b2c890d0d91089447e1b39093a1b2211461c4cd595962a146488a2884bb3354546406984ba01a45bc909e90b72c7442d4ebf94be32745164dbd94aa32745114c638a1e318a587c1cd1c692bbe25e866688a702bc1888b0e80d3114c12e909f15de2a6c555850300d22aac56b8ebf19de3b245448a5f142241341ea8a2c80d32bbc53a8a4706ce0acc54d8aab0a062b5c84f825d212619540348a2d142236f43c2884515ba19144085093a13e2bbc5238aab15362b5c12e87811d7e1e1453a83670a062b748498645142243d488dc57b20b12bbe84f845315de1e0412e8ebf1d92444e677904d0f5a40ea826c1d3068238d2764c57b06861dd2034c57b00d12bbe84f825d0f022bbc67a8785209a3b2488e502f8e3e44ba764cec90f5a29da764cec90a060db48a9902f21270acc61c8845102219142e38ade95df09743c0904d15de447282cc3450ee93d96186831713f12bbe3b6857b0f0a3bac7b28a6514ee28cc5258aef13f93d961b68ec91eca40f63d68a609ecb140c8a98c5f10a62f8c4778c39148523d6137875c8e0f0d1447a45df8f6e2a42229d09f08a615848af44538bbe) (ReplayFast.packedGroup 6 0x333201dc03b0d6633bc63a876d19c60fb421d84450cce1c34099856d185a306c7c68735200904ce01d86b318ea33bc671876f07da19ac333894f0e1a1bc416982d7232a11141f8843b084e0c2c3b68c23171e46a432882c30ce215fc10b868d0e6a1ce43a3924f031605ac3c5813302b616845ac8a8b15ca07bc5308aad1af6284c01f87cb01b2227c4538bad10121e441ef810496b32d6465e416b8b8a05aa65ec7ad15712d6638e85830f1604cc65e839d232617ac2858b58842f00ec3598c7519de338c21d8b8f0eda308c2bf876f07da19ac333894f0e1a1bc416982d7035e109c1858651058619c40ee82070d120a6c60d91db0c5618bc3d3815b024e3e143c482172326352c5298a8f1442281493883ab21a9352e2f5850b0a72227c453886f0f2e164c6a58a4f0b5a297a6a5c3ab05ea1eb46a5421795162b9455d81ef14c22a745568d7b142600fc2d687cb113e228c5d68bb70f220f7410b4f859f0a07bc5308aad1af6284c67f90d49f0b464c8eb87ad142228b454d90430a064352684ce6918dd00ee359919b007633bc3b68ce31f6215c42bb846d1a123e127d8cf710896306c1038e789f0b1acc8cd8cef19c61db45c7803b0afe11cc60d82071372401260dd1eb1835338e7388d0681df341c39b923e80771acc01d8bd5253e03bc8f0800d1c3611048f58b79231124c61c3836281df1acc5ea919b235201cc07780891f622f344988ce3185a3e1294fc6b300761a3434787391f0203bc5e68931129e4a7a498c13112612f363028bcca53f1acc2208bd5233646a461691c0a53b1584802529b9d96041a7d8c0ef0d12081c7d8817d17714a662928fdaa52f180c31852959c162ff403a8f2ea52729542f28a52a51715442a6817b25154a369468f2ea5231ec452a528f8ab641dc9478e0b8ab6382c598528f8ab64a2c946c07502f62ff47b1528b9e5e03d429580150baa107a944c6cd1a7141de29680cb0132005459890770aa1484e2ba9212a50f111c20f52858a3a02bc4e68a12a5070df41b38ae50efa29da8b0d26722c21dbc137823301114a064348a60a4ff005c93ec1a71a1949ee3bc8adf0efa29dc28885130ec61d7c42f8bdb13e626cc4b6865d0cb21bd437b876d0d9a28bc0dd81b3004229246808ba919fe0dac1aa442f885610bc57c527999ba2ae456285a315350a0e3008282a4ef193443852758d761dba8ffc6bb23fd1ef63de851ca2fb11b420e844b0a4a2c8a24ad17d092949ce54e8d7b0a3949be938926f0a3549c62828503153d49be66e85a3157149b60e281f504813d1666381fd1db1049606483430aea3d14092526b8ebe483a933d2690cce01dc14992670ea549a633384dd0eba499e23c8c2ca4cb141455d42698a9e03a4134526386420df42d68898a24b2a748928ad0a4c33ccc54c525f862e283a92ec1d50cd1389e3588e26a1a723bc869525b93fa2f6451952538de2494c4d652598df21bec3e448b78022003400788b6a4af1b741a952558af218c2929c1cd0cd149464248ca8a49f0044901524d8d7631d2925caa114aa2b045038abd0572317c31f8e3092772a345328a4f04ba24ec8b45249907614fa923c7110ead471e0fb8bc49d0703a47414dbd9b7a2afa7d0cbfd0ccd09a600691c684a709a412942a780d607f49228fa1054d49160fe8faaa44f039c913493f806a00c449f8992a12f425c52b4f33950e10145664afb95222bec55e4439802a10e4799524391820744031436986d21f02920c63f034148fe35691e0a47b00c406f523ba4422a0c91cc6a31591445e88b8a388b1718fc2c54bbd90aa22841778bbd1b65487690e8a6aa4331af490c4c69957e2a4453f908515412dd65488c691541091634b823f048a0774185867916ea45b291bcabd0f662b3a21fc1fd087d48d619c8045048502064df8081137548ce8708a6ca4632f9c5938def0d253cfe5678d9f145901460288f3ea1232aac5088a4714be0ca48484ae79fca2b9c522522f839a19b2916cadd0c7e2b3a146c43b07e509461468250a45710c4533522983ba2f0a913c33506053f2634c89dd1f9206d4391872115f123a615681cf04891cb6474872ca44b29046d38a6ea447072c33452218d2e1a74540521f867e3cf290ecc8f14a9486e56d8acd0de62b820fdc1fb1f5548660fd8690a42f0c7c4fb4b558aea2d5288cc63d05623c840dd9118a42b18f49075213817614b2908c5751cd9483e4e8876307a9483615c89d0a2df3f4c8b7920b8f6e2af45118a6b186228f287ad0f515ad48268448a6ea40f15c4368876ca40b2744218875f0f95274621881e7063603644e88f209e8f1acc7a3520388964782900cb2d1a46075c030841ca3ff07f419d91fd9db2331a4a3c947120d3d1e39a8f46a3f70d0c47f4193a1ba064a8fcc73f088a1a2a8fbcc2b001d47d66bd91e4a3e7227c29c51f18de2353a8f7c3ab14bd47b627284e90d1547ae149828f0d19208e5568a4914c2208c5094117822e011a62acc551519461654e9185155947a6315876c8737017c1cd4b27a3c22f9c593868c807700ec01e868ea38f004400791c69ad735ac54251e7947e0ac452b51e5953a2a2c5248a2f1426456c56851378c7e44da8f1c33b198d47863478e1b0d1545f627184df0d152cd61a18b34985310c4614510da21a2a0a17bc6cd223501a68be82f70bf2)) (q (ReplayFast.packedGroup 6 0x146a738cc5d019a0cdc12e4193868632b46d0816f032539a67388d0a9ae735cc6c080e91f21393e17c885f17c60e746258367056606bc1a982cb048e386e05081ad1fb5308e5308c23155926d67488075136a37d631886391be3054c0c84bbf8b9a35f45df87989b931d9c7dd4db989161c8437242af855e01840444d7b84960d4a1b4c36b06d133fe57285e5157131de63b889e987f069c10b4b5994aa281c62f8a6a819b1acc67780cc8c3b2a8455585a7153d085e4838099128d033663f85a101361acc066861d042e1e0462e8f5d06160d0c69c89ad0f6e29545038aaf1542142c5ac88a70f2e317c3c18a6a96b31f2c2138c06935b28445168ac514be2ae45448aab030e1f4401f80d91be9085e2d080cd0c3a085a447c3ed1ce5187601d86b318ba2d0c2b884f1071e0b543ca8007238212dc29744f18f321c544998713019214bc2688017083d033604d80cd09e2085c3bd8ef30b46182e3d88aba819b026c06684f18f021ddc93c43f1a49629aa066c09b00762af45488a551446276c4aa86b3019a085c29991bb0ef62d0c3be8779140e2abc2b28c1f14d62b0428285ab0b5e2bec01f86a7057218fc66088390dee2d7c1f4c04f07bf223c02d425d819a085c5a1856518ba0c2c01d877d0ef61acc8dd8533013609745118a0714aa2a4455e8aaf183e29ac57d8505007e1a9c15c81ef227e225c31f887f15823a9c232425da2ea44cc0c387b1136627cc5178ad11576305454591250a0a00fc28c8891112e226c4328b1710fe20246a88465020e361430e84f1084e02942c88c1907d22b7c0108e4e83df2a4457d8518819b026c066877d2009033604d81ef019a47ec10b877b18fa45dc12e8aa1079329544348a6a84bb45dc8b28c7d22be21a43d88a60842f026c80241efa2f604ca07ccaa10a062a42066c6b3171e026c359857f0ed9026e01d86b31d922de46778c750eda1dbc2bb856d0616026c00a80171ce6109c07c89ad03de1df43bd877918aa04cc5ac893b0de21c543ca84d101420f7c1f8825d019a44945308adf15a249cc15c863f1be1033673984270bd6085c450891d0f3e1c7434681dd040e03342768c1a84bb2a8c50f8a5114f6359c3539022842f17ac6d940cd9146229c43f8797019a295c50b8a4d13f61a9c202860a83df1acc5bc8cef18ea026c00b89ad1ce6109c3b6856d0aee3b2401d82170e621a340ee87850f0e04cc62a81ef0f5a29845568a2f21aa284a10bc6b316f233bc63a809b002e26b43b6856d0aee00ec1e48a6104ba0d3c3c48216935b1acc39a868d040e0a6c60d91db0f4d18b66bd878102650f26359876d0ada2de41e487ad20210f26359876d0ada33bc63a809b002e39cc2138ec916f200ec2bb87ad03df2a245088a2d14be2a6c5558acf19c600fc3e586a71b72119207cc09b0d6633bc63a80171ce611142138ec916f2005407c876f0eda15b42bb803b05a60b5c0ec912304ee1d543ae87350e721cc427691db0c5618bc008879903de0d3c3c48133042e1eb45448a11145a297c54d8aab159e338c06c86a71b91085e4c6821683df0f240bf812703de48b461f87ad04b907be31681ef199a26b412e4ccd9d16297a4d6c9ad06da28445558c618a0608524d6ca6d14c6299c50c8fe720561a9c2028dc883df30fc0f7825c8c5b2a6c5278a9d14ca0db40f7409b8d661db42bb8c7516f205ac04d8c610d6633bc63a8b790eda15dc739816b88963dc403b816a81371acc63a8cef013639ca099c13324e22a3212eca8b224a28bc6bd8adf14ee2b444c686a705723f1a0f7c1ef10a6464c8cb9169198a0ae4281900283df217c66285fa81371acc60c876f06161db42b68c7519de2de4764801301f21a2c347871d0e6a1cdc70d81dd035607bc5ac825d0bfe1e241e4809b05c20d947fe84950c5a049c4d68c5599fe39a482a49ad935a30fe8eb8a60935b0334429885f21c617ea316c5ff0b3e18b40bf4931935a297a066cc6f20560bd204dc09b019a053c0bf425d80761acc3b6856d1d9231d43b7801316b22de4677830b0aee1e2c61f80a101360334498839d18aa39ac4c68c9f123a225442a8ccd04b926364c68ae4993f327c3cf4e6b95622ae43798ab4999b49c428e851b19c6494c2d682f512d725ac54f4c558f160d3c10b8ccd193e1e7c48e889510aa315412e8d4b9cae1474671ca89080a2b3a12eca4f04ba0bd262ac76324e23152666ca9f02660f7a64fc5eb23250f7e5588a8f14422ad41ef8a7c987f0b8480f838518592d665ac82e1071e001c616c4fd23812d6616a80cd02ae1e620f7c7350e3a1acc3b7830b0eda15b42bb8c7519de2de4764803b0de21d1c0f7877d0ef624cc38980070ba6062c1708637014217845ac8a61155a35ec611ca1310d229da5accb59149e2a345008a65057204cc4e44b59a4e20fc4734879f123a21546848a5714b6285c1ef8a4c87e329b45318a1914e20f7e31f84050d4e30fa0f7c6f1002638fc840827907320d3c3c4821723261eb45448a11145a297c54d83ab03dd085e5458ae5224a2a745178adf193e2b4435389810b5a232c5c88fb683df2b3c35380d9080a39ac17a403b8d6600ec00b81cd0eda07bc2bb856d165907be0f78d070e6a00ec0e68d4f0e1a40120f7c6b300760734335919b1856005c3b6846d165a34e47b8844b02d71cdc7c64133a4e2) (q (ReplayFast.packedGroup 6 0xc2c34a89c31306328462a89fb007e15342a885e10c0a03d43cf808d123a231c4018b39041a361401048678f9e234446b8cf916be28c42328ca1007e27ea420c01b146120de2f5908e906728a419d8a5a902b20fc6d3812b06a601ec0de8d590faa23e46fb883710662054420807f031306241f145fd878a0032283c811108a099e16183670592099c8b8909485db288447c8ab084cf462c54941658e9247a20a4c855102e18f491940ef9546468453640798a0a0152021c03f0949006647d8b0103ce0c744808b1b0d3e19e43b082f305de0594323867f1b9a22045db82ed01b2036c71b8b07008609fa008c6b10d1d003e86c86a3169500360078011001a006447580790eee22fa00cc0190f6a366a04bc267047d01e600c87af1b3500f62d18505171100de27f8f0e805b0acc285812d01a6028c70980971099006e1598f568033003c008800d007a00dc00c88af17fe23943d88d61117d0066008800f001a052447890eb10ee22a400c8b5510e900660a48877115215d4006800f00222e3400c803d11e243ac07788a508621afc4d288ed10ce22fc1d581e7003643cc790887311b21e5c5fc8da315da106c72d401b83ce1a8418a84310022003c0068079003600b43af87610c9219143238e7d116e215c42c8703176e2c6c41d86690cfe14fc2f981af0a0e17f243bc00f002200340a48b8d10ee00624add20f0ebe0f52478c00d001e00440a48b8d003223c4454887790ce22fc4d288ed0022003c006895b11d61dec43b850b0bd621a474d495b90ce4632478c1490aea2d0c452863d001a003c00881490aea256c00c8b43114a10c44d288ed10ce22fc1d59211173236746d181e71e422c745fc48678022003c0068e7f0292219c87586bf0eda15b46f348678f0221dc7a388a5001a003c0088149171a0064218850b134a23b4328863d10ce21d49088c7f1152368c444c7cb0562441a433cf47114a0034007801102922e3400c84310f0221dc28589a511da00dc107920f1e4222a44688eaf10e234746d141498022003c00688f11c9a22240a486b3114a01a443b850510ce259c2d68c370de61dfc45b496790ce0044007800d1cfd219e0078011001a23c40a486b300d221dc2828e4d1112229431e89a511da1b346ce918d11d61df47e188728293219c0a48c7f1b45052662c88770022003c0068e4d111223c42028967114a18f44d288ed0a0a0ac489f81490b4600645bc88e492cf003c008800d007a259c3474c59801e0044006803d12ce1a3c03448678022003c00689a5007a31644338e7300d13166008800f001a39344448d9d0d4e23c42028455134a23b42828d5511ca0abc2d1871d0a32224459d87b1117e3d1c62c88a49aab003c008800d11e2141472688891b3a1a9c22a89a51aaa23ac3be88731b12368c04d8ec90eee3c9a6c4c9a511da0ae418a8011001e0034726888911e2456c1b388a91b1215ec5a188a49aab003c008800d11e2141472688891b3a1a9c4d288ed062a10142d68519112e226c58b884f1caa368c0dd837d1aa9395644b887f11222cec008800f001a39344448d9d0d4e23c420289a511da026c76488a51152079c2ec8d510e3a13b47c64e4d801e00440068455134a23b401e80ef0d7e22947268da3209a36747508edb1caa465445b86451bce3b24454920f16f20062774c3f70f86496272ac0111c9a368c35f904d083a12dc25f8e549d431afc3868667083a12dc72ac061238139360078011001a00f4077806910ee1afc47882c31c9a16842d688eb0e1a1df43cc8cb7083a199a726c00f00220034478803d01de01a443b8505134a23b445286bf1c9a23ac386902b05623a8489f4e4d801e004400688f1007a03bc03488770a0a269447688a50d7e0df47268645165a22dc0d7919519520fd472a4e4d86fa269447682b10eca213c61c87b70eda22a42bd88e499131acc60c4b2183ce0c3c15880d9240a32244e049a5934a259c5a38da3001e00440068b21171a0064726856d0caa1db45a18d9d0d7e2294444863d200622fc809877d1dd1404e4d28967079a0c22801c011001e00343c087831a3a21dc439850b11093936006800f00222c845c68019134a259c5a38da311ca470c3bf87811e8e34747ae88b710ee229445786450a16178c7a74b8d8ab6256a590c00f002200344789003067626944b38b471b46408c45480af0642393400c901300d22c840078011001a23c443b85051b3a26944b38b471b4622bc5c690eb0d7e4802809c00f0022003401e89670d661a3a726c00f00220034478905520060cec45f9023115226944b38b471b4600f401b85331c9a03bc809917e9c9b14cc45f800f0022003447888a500d221dc2f58e4d015e003c008800d007a00dc63c8431115e404e5ff90129c9b01a443b800f00220034478803d006e16b42d188eb11ca1de47268bff8aee2ffa82ac9a512ce2d1c6d1902311520c84008800f001a1e047a387831a3a21dc45288730a0a3a1c1b388eb18722114408902b8c8a1de445b5023867a400e008800f001a46b25ffc6cb17fd3f1e062818f02393ec6286864b10e13e46562861b2009154e2af84410aa505660ac85dc9f0b12dc25e86369de724cc0648d7c990f321c53a82b914bd0abe8c482af1f19039607480e523ee00e225dcc1b23d61ce425d4ea78a9605ec8f04e8b815a) (ReplayFast.packedGroup 6 0x1e5c0f78ea1027213042f2929302ca2aca260cfd30eca1e5c7508817123a31543cf913309823f727fbc7b115813f2e7508dff8f6236f2411c3b31fed1ce655285eb156505266ff8ab0802b3bac42481492411004635f876d002a004435f870d0cd21dbc119c23320a9005600886bf0e1a19a413786670ada3f2c3b7823303ae470400b8fcc80231c3435f87790eba1d5438e801100e61ce439e829f053a1dec333866907ea06bc3be8fcb0ede1db4185926916f215b42bd862b02663f343cc801506ca03dc1848c551dd6438c1648845109a2ddc580885d10222e444118fe90a3214743cf80af140a27f42c38da6a1c729244fc8a3b146628e451884798bd621a2008c70d0d7e13743aa875d0ef2199c3bb8fcb0eda1d0c23c92690ada18ac00850d5853a0a3c3aa5055a4d241543344cc98d823322868c7af0f6a28bc3bb8a2ca11f28a43798a24a103104c3364bf79c3a2fdc5a350798b9a1e6223bc35b08ee165a82dc5eb0ef628ea0b2cb111441004635f876f0eda1c3433386690efa1e6465b9161083a05941f68223002141569338f7584de022204ccf75002a026483c90529fb7109c879428b83ca0a8c1454fcb92ce1c3435f876d2352374c9349267011139a604487569c9f1cec0064e1b8ef2442a6e4c0c31b91374e4a591c10f3213f40034dc9866a0b72691c8e30e0102f605e806c8e331c6492e4d1988d63f2a0b2c6b30e1a19a43338e6100522de404d8c5d068e4134101920103ae0fb413a826f1a0e1e640b2875c89af181c26b4d119a461dbc1a38d631cd2480422283969657287452790011ba5218e2f5879e8b1b1c0c68844d78c12003223bc83d10c5025e35b88cf03fa3a0452490550676025c18480d10d1e1a3421381a301e611dc53b877d196111de5568ad115be18fc1598cb10196142c7a140cba49220e204bcdc91d02415419d8ae306720c2c5688a49119e2b7c31f81fd0d6e0e7417d868f0d1a39e465c8b270e3a2cac0ba8a7705660d9c7278e1b09ae312c165918f035e028454e8fdb013e06b412a8097009211dc23880ca89af109c56f863f13e626cc4b6884b108a238442e835506a61ed4126824904962b947a18d190a2216342c784d71a0212a43724e1b86ce0acc1ce881710222184422835318960b2c12381af1c35393e1858e4ea0ab07f435b91fc9d031adc1998f449b9307f435b8dc906663b647c14dc995a2292435b81fd0d1e111c21d8a8b07da233c32a8ae30d462ab456f863f064637243b48ae511fa23ec5f1877d14ee0acc86c83670c5a142c1658abb01423a021f7c0171a1909463a9875509f20fbc12886eea09b39e43478d0d072e4752815c65d162e240428a80550ed22b8c0348abb0b4644545635023958e14540348abb0b460cf456c8aad18fa408c5688c8322262a2a811c33d16d140560b7816d06110ff63df83fd0f81404e58e8c56a0070ae47188c6e9f730ae41588a75070e291a7b9c50b0a0a2aac69c8a9a93eb0df44fa4f578aea0d0c063812096af2d5c0334b09947a2a845848a069e8f184c0064f278f622aba787c6d116b93b6e61b8c20817f02fc0364ea195b229845178c9d14ed3a6e80382dd120e07241cc40598a0a395c28c8087015a029402c4d2b8f0a124c37741c38c8e34aa04bc1c3012e416a73fcfb915c1396e2238e558a9a1804726c5511d4e1532703cf2b1ee537de302854f1be305b43194de78cd2199c0ea841b00c51f9e06485cf0a55123e72b85ad091d01c60fb81ac80df05f43f3406d80da01c4037800c9bb70c645304da38b5a3eda467c1fd0d6e3832310c0af03760c3c1588c9516f6188240ac30f1921193e54c85ad156d068e39c81a2881317ac55c41a38e6e00320a0c5570a990016255835506a605040d18409000a1f0c61e87c90492193a1bdc63f0efe28320b0c7bb119e368c18681330f36315446788170eca21c4430891d109e1e5c44f879f06f62d9c45291b9202a33941b3835500f630e40b081bd140a26dc40a8a0d1a2e3a5c2d58c46902b233c42783671872186c36a88149b4718fc6d187791419368e20387791acd1eee09988cf14ae293c4fd8a4b0f5a0c84057836714be0b2c3bc88451bb61eea6cec79b119e31f48af913325221e6c20391769b3729bc52c8c5f1415364653382b914a1362619a8da09ac34a5c5d186030b9e03cc6c84d558a5214ac20a8d1d8192018a62cc8ef11f92e3639a8d809713180c3d340378af2011401b4b55889a2ff400a80ca95db13fc5764b4ba1ba0642576c60315da4a5c31c80731be12bb627f87830abe180c87289a58a9e18e40b6800c92cf1c3441648f1834e081a476cc1b1f1923ae0688ba291cb063c49948bf818e22de2b78ddc887f0f0c1e2843f001922be364921e914b00c401989c1130521de285912e90e706ec2e68ddd0a5202841fa8e0690cf1df45258a6114b221dc3bd8a5714a61de431e8c7f14b6285c34d88a50d96219c527856d0b9a37743b884f185aa13c2433ca4d10ee295c52c869b14c21c7c31e8505080a22a4528856110e6219a454c5051ea122963b68b790aee15b452890d1106e10c452648778d7e1c348d486690ede252c169879890e71db443988758d7e295a439ca59149a10ac213851500d2294c530876d0a0a1df436687791496285c52d871f10821dc43bc8a5b0eda1b3450b877d14c2)))) (q (q (ReplayFast.packedGroup 6 0x292c8bb83670ac232444398a4e9b1700143668ee70d6630543bb8d8b0efa3a826c5c2b1000a1b3434a83ab17762c440688d8b0ac21df450c87791452208c48e88d320fe15426c5c0050d9a44da6bcc0050d9a28545188c9d1acf1df451948218c7a001435987770d9a1a5442b8b1b1ace2924410908a9acf214c5f180050d2a1b3435986cb0eee335c6b38a1711f21df45254d6790aa24743bb80050d9a1a5467e8a2f07561e7c38f8779145133f642b8b1b176e214c5ed863d03ce3c840dd8fc108b6367a66bca35143629345418a8b214a1de45424c158ef6001436586b30d9a00443be8eeb182a2a0453d8a7d150604e4285863d1c6130563be80050d661b340088c15144a29b45518a57159230a6218919d21e530563be80050d661b3460a8a671472294450f9183154930563be8eeb000a1acc3bd86cd0022305455992090a16308e422919d102130563be80050ef61b3460a8a31142e292c529850b0035305600880050d9a1dec3be8c15086218f47908a21142a142c6144c1591a22f8c60a850b14760bb45344c1591ae273641d8c3c910b18f47a7487d800a1acc410c7791041182e5248ad114ee28bc00d8ad88b172a8c5338a39143e006c55243c9950228d45318a1b00362a0a0a2ca9314ca287454a801b146d0096533850b22e9001600887770ef61df43bc876f0eda0c2c002855b0ada15d463e80250caa31fc2c5929122be3bac7fb87b1140e29ac01e8144804b1dec3bb876d000a156c2b68c7d0aea1dbc3be8025066e182c8af850b10fa0f24503487d8a161ec453b92811425182e3058aae81df2a8c077850b1561162e3bc877d0eee3d0c5688aad15be29dc5098a610a16162a012c76d000a15b42b8855b00221de43be877b0eee00947a18a4915a22ab456f8a7701da28bc285863f1109009663e803d004a44e201ed15f0a163c9a012d171227a455c8af82b319f220440d0889f108a109c89a8c3d24121a2c38e83a51ded00163b6876f0ef21df43bd8777002200142bd83430ad215f419e89cd18fa44ec0999133007a44f48b88c551dd6455c8af8cf9004a214c6ff403d8ef21ddc7a18ac70b463052012d1711dee335c7b440058eda1dbc18587790efa1dec3bb8011007a00142b08025066e31fc89981659ce2058443e8a6d02ca295a43ece7102c2315443e8a8b14ee284c8928a61145e2b645c3c03f189d21f6948913d02cb14147e98c5520060ae479c85a302c905868a58abb156229f45108a0514d22a3c5298ef1156500963b680050ac200f43bc877d0ef61ddc0088161228a21f43b187bb170e2ac45578a7d144228140128a8e970f14148984b039a7a1f2243ed13922621ec45118a7f140e456c51e45f38376455a0b0c6551dd6058487585f28f7728ec2828a368be744e47759171102245ea0b0ca4914ee13041b38b86800b00f43b7830b0efa1ddc0088c23000a292455680ed14262a7489292831c5d0016611877b026600f43b6857f0ede0c2c3bc877d0eee004400286551dd6438c0b085f3151a299c6b380af06ce204458145f3826617cc2f589c90f7517ce55a8a53028a29a20b0c77d0ef628045048a03140a17ac0b0400598461dec099803d0ede0c2c3bc877d002224dc00289f9140228244fb89ff220e18fc3539046828b051406c885310b221c441d863f1d1e2ac20a2c3b316290016008877d0ede0c2c01e877b0266308c0158779126e00145408a3514f218fc890400580221df43b7830b007a1dec0998c23005605144ac899f13be28fc5498aa3208a2ac40a482b3015e0d9c1338d791c5e00b442283f710ba22040028810828b00443be876f061600f43bd8133184600ac0a28a1522fe0d9c74641458ede0c2c61180110ef200f449b863f0efa1dec099802b028a28dc1f4d0d919f90516008877d0ede0c2c3b6803d0ef604cc611802b074a1a9c01f8779126e18fc2bf915b080a445c4df89391476416c6c585f30e3a1e7c1f48b7702520dac05685af030a05122f9c68d0d16077421385391f16228a1f4c63f0c363bdc3cf85f3123a1bd437b887d07d1362e6c588211d9d00ae5198a6514da28640158a6298471dec099803d0eda15fc3b7830b0ef21df43bb8011066e026c63f88671fa6452c81d83f10a0e299c5368a1914c64854537450785720854438885320c90fc64fe8a03141a27fc50582b9205d00f63b6876f0ef21df43bd87770022159472f813318fa00f419b8c230f620fc201ece5f0eda15943b7830b0ef21df43bd8777002236742838f4314922b4456380ed142628bc01e8a9c9b3b397c3b685650caa3672283c30b227645c43cd913d22ae04cc1598506a31701d40398742807b06ec01e5145802215843bb9144a2e318fc7fb5121a24245c22f9c63f219a45fc3539107137e25fc49c8a37146627e482d8405057e0b0432c88c316ee22043cf85f50be636ec3938af8a2ff28641598a149d1b27dc50e8a1f1d1a285204fc09f00d945ee42287b1236d2e1e5248a9d224a463c5c39284a2ef4a4453051759466299c5368a6f14d629a453185e318514596525925b14c9361e6c38a3e9b3b04cc63e90e31b3a308a8b0ca391d66287a89bc7b11445441e1598a6522b627f2076ca770566292201cc0ed007130565178ad1153a2b7c60a9136a1d744cc2828f268983499454e41659fa6315441c87651722) (ReplayFast.packedGroup 6 0x408c049c7b1157e2a8431e8431106e1de4560402b8efa00f400286b30d9a0044568809300221dec00286cb0d661a54015814921ce228c3bc8b1b1fc1024e5648a6d14ae438415c88530ef23052015c53317521ec461040158a2a00f400286cb0d661b340088015012635d41088a3f144a282418f877d00560acc61180e0842300540498d75007a1dec00286b30d9a0bbc1088a211476456c50242ef9482289c8ad8a0a8423001401e86cd002a024c6ba84050c7a084450a89f7015e147444888110efa45fa108c011000a1b2c01e86cd0a2a00540498d7523ca08444fc9155000a1a5401e832b05de06e40d9893912fe26fc31e85330efa28cc1d2877910fa290c1e7820d0bca235c4908839218219dc3cf82c10be210ba2f2c32b007e10145c8880716be14746c28e771f250f3e195803f1186232c5bb8b3b1722201c3cf90c11b0a17bc2f885f685df00fc49c897f0c7a10146cf84cd00aa230c46581e10b56168c5af877d00b639dc5198fb3111508468ad801b0efa27f2049c0150a2a00f43bd80050d961acc3668695002208440498a4915a228bc56c91e5224a06ec18f863d205508465588a9f14422acc51d840522b606ec5028d9f222a230c63e8ecc81271df400286b3002a00f436586cd0d2a00442c585eb0422445489d8093228108468e88515187a227c5f18093147e29b450480e185660c841334093987a228c58d887f113e2f6c21884050c7a22145e18465167208448bf4015807a1dec00286b30d9a1a5400887fd09de00543be860b0bd6162a00ac011000a1a5436686b30ef613bc3fe803d012625745208ac9134629645138ad920320ac4202877d037617c42f2860f002a48241b38861108a436c1aa8b010c8204b407040938022001434a86cd0d661dec27787fd012628fc512882114ad024e00286b3007a1b3400884050126285c518877d0036183a049c63d000a00f436691b30126292450a83ab03ce400c6b34093800a1b348d9863d080a1acc01e86cb0d2a004415883cf126a26ec51785ef07561d9441c8797107e1df4177860f06ce024c3bc8cd5085612343fa43cf856246cc0f38cfd1cfa0f3a277cab11442294c5598abb14760ac40f38b4e807b1dec00286cb0d661b3434a80110ec600f40998777098214d44a889d7160613bc4a4850514a6079c5958ca10f762d3e18a8cfd1cf92cae4a4850509de0014365877b007a1ddc35986cd00221df40b0494989de0014359877b007a2c0c3bb86cd0d2a293c29a84c10ec61d7c59588571636386c62b44ef8ef600f40998777098213bc3dd8ba90ac243aa277c77b007a04cc6ba84ef000a1b2c4eb801112a21b3429a87630ebe1a5419281bb12922ce45bd8c9492930014366877b007a14d40998d7509de0c943598b030d96275c00889510eee13043b1875f0d2a25244e7898f151e14443be8a6504ce0e9461887791096211454b910b162e2c6c42e88f30dea37346808da696072acc2828a9493af29f42828a7892a32ac42828a928a6b28842828a1c89df28042828a04807b14d468280050d961acc01e855b175241dc70580f101e613bc439c5cd1afa2efc78b8e0289df14d401e855b0022001436686b30d9634145d490770efa1dc4439854d0bc21de418587770d2a13bc8ab913d0ec61d7c3d883a514462af455f8ac103761c7c84644ef802200143658535007a156c5d48d050d6641dc3b88e0b01a20fd418587770ef61b3434a84ee90e72d546f7807709ce136403087131fad13be5458ad1157628bc509927b158e061c01f8801020900f629a877b09de2ea43bb856d007a335a277c5351a0a1df43af877b000a1b2c35986cd0d2a0044439856d09de25345518a9f13a6264c53d8a1f154a299c5018a3915420c7c01f81bb11f2061c425884d162e2edc403865d1f8231ac083840303c20a940558b0289df142c286850f156229f45108951147628144eb8a6915662abc18f88f9007e061c425884d176e21fc40384ee90e714d4682877d0ec61d7c3bd80050d961acc366869500221dc41858b4f0a1614342878ab114fa28844a88a3b140a275c55981bb007e21cc6998aaf100220a443d818709df04147e084ef01ae34a25a7c7630ebe2a8c53d8a1f154a299c5018a3910e606ec47c8aa11a66212c0c38801162e30445a7865c8a6b1df43af877b000a1b2c366804b0d661a540088e470aea3a346c58eaf0a161ff45588a7d144228ec5298ab30a6a0c3c88c4e8d8aea00140088ca10ee21ff42f08b310a9a042c295852d0baa37ba723c0050d961acc00886950d9a1d7c3be877b1af2362c94787790eee156c3b88d9d084e13c46ff914289e3001436580110b9a13c46be4dff9f96215c58d85b70f62420a6cec54d0aa24a2c0bd8f2f0a59362e5288a1f154a299c64e88571636315c3bb8779222135e63b1875f0a1629f45108a0514a627445594cd7955a142c55d4c919c8e2a7260acfd310e11ff600286b30d9a1a5400887770ffa28fc5128a571592208656890a50ef22b2a3fec011000a1a5436686b30d9630543bb8cd70ef620844ae8a4113462acc52c8a2715b206ec1d5877d14de482442588450f622c5c42e8ea3244a04ac0968b0101c30eac2998f4d177636f42b087710f8a0d1c3fe80e0904330543bb88211af218f400286950d9a1acc3658cd71dce362c50b877d1dd6)) (q (ReplayFast.packedGroup 6 0x27e48b589fc8023122c7a9400582c200540168777000a2ea42ad8561226500160b0802d1aea1ddc00a80050d961acc0088a9515b2156c83b8e0b0f6203c40798873157d00463be8161005a35d43bb8015007a001436586b30d9a1a5400881450ab641dc1fa8e0b01e203cc3bc887322763f4c0b29137145d05962f98165149229dc5be88f882cb44f43d8801b147900b63be8161002a00f43bd80050d661b3434a801102ca00b45368a1914d229bc5328a670c7a34144fe81f11baa0bbc01f84311282261c4e385eb106e31b47078a710e3a209c43c870518d6349c23341f182c2005453280050d6629bc0088a6d0c7a299c01e877b0d2a2ea42b687770ef231f453b8ccb18d900b60b28015007a1dec00286b30d2a00440168a93151e2a5431e8a8d0eee386c7a88a9c805b059401e877b000a1acc3668011042200b45588a211566006c51d402d82ca08440b08d0505ca00f400286b30d9a1a54008858b060e257456489a3144e282c8448a41007e06ec192884b109e0d9c1598bb70eca00b47e08c6b0c8635fc15181f0860f1ddc18343b9856620e2183c011000a1b34359803d02ca08442c5843102c20b9434a860b0bd60c1c2b687790ee23f4c63688371fba443c00d8832860f019c44f91390c7a33e48ab421182c2341401e877b000a1acc366869500220cdc5d489090ada1ddc3bc8bf718fa3f4c0ee914322be078e2188b85187905960b08015007a001436586b30d9a004453c83c9175215b43bb917882c300f400286cb0d9a012c359801102c2078c3be82111d5e0f240f180050d9a0044108877d02ca1acc1838a2514da295c6148aa2860f078c00286cd00221b2c025816104223abc3fe86b30efa059401e877b0d2a18f46c587770c1617ac27742ef8eee182a0f1c16502c2005400286cb0d9a1a540088a9314f22874527863d03c62a343bb8ca1153a28dc67e90a283c710c4879877d14c9059600a80050d662a5410881e302c90846746816083c7005400286b3152a05843bd86cb0d9a012c0088eaf0e721ff20b0c03d0ef60014359877d03c629645058a6f05721ddc56c8161154a1ce44e4416183c600143598161002a2a543bb8ad90ab61dc4278914083c7058400286b30eee078c433917683c7001435987770ef21df436586cd0d2a078c09c8a1b1516216c54241e38eee1df400286b300221de401e877b0d961b3434a81e31fa608441778aad14ee483450942ef83ce3f4c1f8831b05de10c453383b320050bbe7e98f2111a2235c60a883b0f963642108ca21143e286451784310bd63e220f1c0050d6600440b081e30ef21ddc3be86cb0d9a1a542ad87711b3a13c42138dfe83c71df400a803d000a1b340088a93143a293c5008a65200218f418d90030eee32420b0c77d002a1dec00286cb0d6600440b08a95251e1ff439c81658eee2b620b0ceeb02c2005401e80050d961b3434a863d03c629e450e8a01146e4254800832502c9078e0b0803d000a1b340f18a171082292a0f1c0050d661b2c008928f02c218f4775803d0d9a078c50d8a1f13ee10c473241e3800a1acc3658011251e058431e8eeb007a079c0f18a7b146a27fc06c830f1c620bca0f1c0050d961acc008928f02c218f477581e313f2274451c41e3800a058431e8eeb007a1a540dd830f03c6006c4fe41e383ce059601f861682c3005400286cb0d661b340088a3f144a2a045648a9314ae28249478b211545052656482ef150503860878306802b1ddc00a409394822b245138a6f063e16f2015c39f2005005600286cb002a2a2c89a80050d9a1b2c00a8a1b005627fc195877b14fa2a2c3598a8300222a0431e89cb128a262c01e86950c361df4531907b07921de4542910d0126307c5d48cfb1499024e31e85eb106e3bdc3cf8437086a0b0415f891d0f86228446985f521821faa015c0050d960054359803d0d9a0044015877d166a0f22015c0050d9645e400ac5150ef6005401580931576038459a8f2681c31dec3be8abb000a1acc36685150d9600440b08ba90422158479340938a2a005401584050efa00f400286b30d9a1a5400880e10126052419b8ba917be3ffc2b081af128e069c5a38e1d01e60f343bc8fd317ea015432e87950b46232c7fa8a0714462d7c2768d508293024c29980e10a2a005401584050efa0b0c01e80050d661b3434a801118aa46740a4861b0ac2219c3bc8771061605940f18a0b13ee33ec4fe41e398aa10141e78a2714de2b4c01f82b9200621c489f880f03c6214c43d85af0b561fbc1dc8d5108ca132469b43cf98aa0f3c49a89bb143228a415c9003229a204444981e90b5e16ac46186f7037e2ce21e7cc55080a079c01f879d099a271c4c38941199629c473d81b9079e08342f288d682cb28bc56c8a77170e284a0a4c0150efa1dec28a80e1000a1b2c366801112f21de40b2409381c2145400a802b007a001436586b30d9a1a5400881490422024c8ce80050d9a25e43be86b3007a1b2c34a88670ef20fc42838a1914de0f5453342118a2a00f400286b30d9a1a54008833717be1de47e98bf5071e166c7948bf6829314545568a2f15b2284c81d8eb90c7a0cdc43d8bdf17b64542070c515002a00ac3be803d0ef6001435986951942038459a8c7d01262ab45308ad914ee0ae444240e1800a1acc00a8ca10a2a00ac01e8695222a) (q (ReplayFast.packedGroup 6 0x423c611832d063e486c61486f30f6e2cd45604c239846423c1958c1e985346fc51f4c23945a0cac5084c1f941a1bcc5044c1189ae1e9a18ec2b9063a037a27bc6b509ee1d4a5a7c9ed21aa23c2538c6270a5211ac1cb4a6b8aae11242a64a67855a3c2a519c4bd083d27f676c830091ff158c57845fb8e522dca2f2c33d11fd08461a28eaa804b29c40128577183d0096012857b183d00960028a7514d629942fd802513fa012460f809b0ac228cc5338fe7188a226c4278b4f042241f448485e522c92d3e0128c1f013628cc2fd89fd14d629942b08a67188a2254488889b109e001453a907d12121e440d791f094d700140128a750f6e29a45354a7196860092537c33718b929b619b8301168e05e478c4a6382f203da2fdc0250bf629945318a698ada2d0a531ca6b000a29d42d38a690f021eac53b46b98ae21ae2525c1a703ad286665788cc938f034c05289878a3a3b2c081482781e203cc8fb45fb982216b45348781185d009660f8e5f104e01a45348a65004a29bc4e3898714c617ec0e38c29236a29dc5358a190efe44543508a710eee27f453a803f0b5a1afc5bc8cef14ce28cc622889117022cec4a0cfbf18f9033e2b480ce8bf7307c5258025000a1afc5a785fa904f009460f80ff8ada2f02012c0ff0caa03fc62b878114d2308c5258c7f1eba1b345a78d39004903fe61180ff0ada307a07fca1901fe292c5d48dd5185229ac5d48a33184634144fe8c570ee20c2c5378a6d0d361e045348941138e261c0028f5d14ea298c83e803f104e07940f08c6118fa299c30190771ac2153427c8bfc98c31a6c31e8bdb18ce3a8c6304c7d8862142c43d889f0a7e2d4c06b84a498c32f6c5f18da51d5a384c582482793fa298c01f8a6d146629bc34d8c231f82133441383f5167641dc9158bc281ff03fc60fcc2914d503fe1728c5718461dc41858a1914da29bc0028f5d14ea03fc07d8a331dd641f460f83be81ff315c6118f5d14de28643b8830b14da1a6c4fe8a63007e29bc0f382e512b6299c3018ba30a9a4394068842717fa3cec29688270ffe028410e83e101fd315e53b8005232d308e6118c2f838e29da611cc231852397c5354c29800a468a611ca6d00d229a4532800514ea16b4531850514de30dc60fc6f30efe29c2608c00514e92fde2ba8772977f1b1c3344517836a145c70f4b878d9e2e525c2c8cb172212025bec6030a992dee0fe830895ff316c78981f915fd145e3af87630a2d2d3e5bc8a67000a29d4172878114d21db472f856d0af6298c53289fd169e31fc04d8a1912b629ba5a7ca331dd6498a0e3d197000a3c92038c1c700e12cae0968b0c851b10341464b0d85721f0c3df87eb075e35ea581c4410abe39524facddd0b9a03146c7899d1c0e488c05d45f780ea17dc78249d78072274607a809e939715bc2958d8f0175272619c8f44937718f40f149ada536146a09fc01f027d033e2f980ce92a725e44d642458c7a09120b2c0ad02c9252628a926e902b14cc40a48378c8a20da4a3c6a719f925161728d08911f005c447425da49a097249ac083236d24861588e2a92130c844fa48938c8a36e2098c5cd197503069268e7080db030403640f5826201b2078c0f100d902de05b806c817702ec03640b9817201b2046c08d00d9004e00980f481ef004c07b4885878a2f9a43eca210b5a28720accffd02b218da439c0c50b9e1064298486795722b142f18aaa90b704cc55c8a5f206a284474a8aaa908347bc5724833814203440904821958a061c5084815a0ce418c29e8c3d01b227fa3feca6b14aa281c4348aa08b6b07340d642eb9f8a2a52141c5b5188504de09b806c83e7071c0f941938abe0a0a06fc6a51e0d006618e890111f6006458d8b0111023cec79080dd0ebe1d8472284d319ca1faa04ac7610862141444f88d1210a2d4c29f87d30cfa17b404a82eb050e037a067c0eb067a012c7ff8193019d1f7e218850b0f77191447791a481f7031c1a1804b024a03ec6508eaf0836390478082de81f73d5c1a18575196605b49098ddf01f51ec606390068f3b0ac431e830f0d3634d239cc1e7061e1a6c6f0470582561f7a09fc5930b2204fc1f38b048c830ac40dd8811239d185e15881bb1aed183e3568cf516c646043568d650aea2e3c6888d152099182e2ba87708bef111c72645f3867a15a46978af10bee254c2f945f78ad22bc42248d2f02fa46ba2f9cf9f0a96330a2f2c1af1c2916f60638dbe8b47156c8e290770ab62e9221bc1db099215b421b450783461a42278cf6513f60c8451844c98d761db221bc78105dd076e0ed8781000a0bdc80241db8f0201a40ed86bb000a2de480241db886e01a435d87810f120014278804909920cec0fe8e15185e0fbc13781da899340fc2648a49146627e46c38a3918c228c2264c4c914ee284c5729125155a3adc53044c98f5a1322278c0690f02001401490048993132450844ef8d1a089c3ad44c9a45a29d48088aab042a297a21bd24d00d10fc651e8abd14fe205452a43cf888e1a2a1e6c15504ea0b641c94307868a49d2177c0052009084653289fd14c628648ad8a6c8293052454a41f194222a6c0a28a8882cb36142d78b0d100105860b0921713f10586190832b142905165238a2d22b62b3a049c44d09b201d46fa403d952a024c541402d9fe61124497401593f6) (ReplayFast.packedGroup 6 0x4fc5cc8c28827f2fec3d9813f0d3206c466185690f1a109449884551fa61f341fa84050cae32bc67685a30a5a212c84780a1176e2cf422d87388f9b0df45fd87b3027e1a640d88cc30f1a10944988fd321b606ec8e2908e884b06c466184550f6626243e684251a5e38245784425931206c466184550f9a1ecc3c687b719962c9421289e70c063422592c05f09fa12f471149e79ec60fb404949898362330c4b0c56119a51f366818ba918521e342658e6b0362330c22a87b3183e41dc1908caf015e262401287ad0f0626322edc55b067a0cdc83b41b18f1a06c469b44cb8f1a34ca0d8c78d036224c45fd84310f663f4c28587b71996132c8478f2112b6234460f887105622cd461444cb8f6e332c285878d036224c45fd84310f663f4c17b8c1f0f96227c63f90bb185106c666984cb18520cdc5fd84310a6611543d98fd30bb61e3459a86551752307c8478c23229615b401f8caf00d204cc5ef8e6b035e05940d885e90bda25840f28b24836316b43d98fd317f644745cd8c83210a078c56589df113e078437d81b0899719545fd84550f663f4c3c6908f1846452c265803303ca07846b28c1f007e1f344ef87b70f5a26343c08e6b0a1631f443882b3185d1f3601f837d17f610c43d98fd317361bc437981bb13ce3184414887b11a2087c23387cd0fa535963d98533027e34143d984552296423c7e9878d195e01a40998b0b0b5a39aa265c7b308aa452c1618bfb08623f4c33e88d117b635942658c1f1a0a04fc65784051fbd132e3d9845522961e34611908f17f610c47e9867d11b220c46f182c30102235c5af8807007e38ec0af821d09960a8c3db80429acb1ecc22a914b0f1a2fec7e981e30a1634de7358d338f023422693c0bb024134463088f4699fb3cac65d4c7989fe3c2a5fdc7b318f12f362ab8b550a992ed62858af292df0ac45da8bd8904f15d45a147b38f1a3424669878d0f6a486c35987811cd61ecc534809b16f21e0c6578c291dd6330c01285ad06e6398462e8c1f0616226206ec42d01ba2c323d9c78d048634222edc6fd0df22b2a121c5db0de21e3412183c50786003440c86b31b1a301a121c5db04861154378896f0f661acc60387530eaa13948ed91eb1d820aba3d9c243104e330c3c6921b12de17843c08e6b0a16176c760908f18461aa43b488fb110214e42138da909ae1eca4b7c5db0f4d209e2ed878d19fa209c4c682010f4d209e67e8bfb0f1a2f344b78309104e1acc6884bcd8f1a03cc3d587a919962f3490d4cfd97f611243c68cfd001a0f146844cfd8f1a0f0c6844bfb8bb61bc45fd8d1519fa334a68ac2ff0d2533f603785550aa21804806829100192ffe300860500192fee2ed878d0f6e332c5c4898d168a3442348c6b703fa1a42121c6f11922090c27bc73709ed090e64882430d6a1e345fd843b0d161cd44c68d1519fa2ffc2f280469a2b1e3421d86b50d161cd44c68d118f52486a5fdcc9117f61e342f2881897f732446698243008e1bc43c684ff1a22345490d8bfb0aee29a40068e3902e23ef42114d1589fe1ad43788d149a2313fc12180470f1a1ad43788d11243634563a9878d0e6a1ea44c64d1189fe15dc5348e3919f714043184cd38f6e332a2edc7350bb5090e3c686f104860cec40cc7b5243511d61558754848707f47a486b5198e20640bc800d03460a44121921908ea1d5a659d221247113763aa84dd0e8531e656486f315a51a0640888911cad06c65c08058827f1d9c09f86811cda06c2340c33d027e39b466945db8f1a34220d8d08f0f1a486c564893103ce458c3c6921b027e2b2407e89df12b2267c5658c7917c61a041858345067a243c1a18ffb211e30a48f38ced05961eb447781b1014226343c08e6b12a2142c69e8aa324b21db4296852b027a12f46f78b7d0bb51a0663c878d243604fc5648acb0c1601a44a888ef0d022a8c6598d15174a479a659c60b027e03ac8e2804b1cea32b4090814f1942271263cc78d243631e43c6921b027e39b43c68cd3243531e6468885315923f4c1a2833d229642dc8708fdd185f1e0c0124681992204fc5648fd308621a04468867d0d2a41648a546819fa61a04657860b067a0d0c6884681970232445648431027e3f4c3c6851500d221c47358e57014239b4025914b1c7a03440908b99067a479a09fcac91fa62b2c37c86fb13be267c3c6857b0ad215d42be8ccb1f9e330c6578069192233ec28184311cd630bc6598c79113e228c0488b8110de2c6c7248591027e1b5c0cf868099a7349c34a8cd32295349e3058caf0f1a01a473585ad12a22b247e98acb0ee215ec2b4857d13b230bc6618c91113e3b3c43786d70b2134563c6921b0c1601a44a88ac91fa6423c49881e70ee215ec2b4857d13b2330c648914b03c534468f388709a131eb44c64cfd8f56332a67dc5e713b21e044c64827888e11244134ce5857649da66ac33919a90396223844901c9335607588189997332c55e496199aa2b2c37f896099ab1bec37991c88f6748dc3d98ccb8de62b02661caa70de62a8a659c133227e20e4202883b185d32be54b86f31525324654286f3150130be4ec90e89847308c1858c2f159e28b41968315063e486c4988a4718ba444c56b8a891a0a01a462bca9b19422cd4555886724f2320a617cc23211e30bc196831f243630a459a9186985f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec03e8a4f149a27ec52c87db10eb1dfc52d47db8f02294c4c1893d1386023c78f407d90be01042b08783004a00541ce879b0ada18b42bb857b057201f45418a95141621c43bf8ad31f6219343ed8a27233629041b384528fb703643c08ab313c625744d182b9007e0c6c58a8859100e20ec0818d5d00ae0294586877706da2b5a03ec783004a1e6c2b0856d0c5a15dc2bd877f057221c43228875233e2832020c5610f0600943cd856d0c5a15dc2bd804115022b2452b8a090862467c3e540418ac21e0c012879b0ada18b42bb857b0f02186c0028c290c7a01045c0807d0fb6293c5298a5f080a368a3edc61b0ac215b42bd85770f06009461480410f3618b415c87bb8efe305203ed0ed14990106002879b0c5a1e04429887b113e23443bf8875008227fc62f8a4c8083375c40a863d08621a6429f828700fa2d6c4b581670fd612943ed8041149e258452f404188620ae43dd87cb008130a600280250f3618b43c08a83152a29641758405057244fc3bf8fd2802b1e0c00a4b8b942a288450e8e8713ed2ad62d680db147e3a1c5044a2994fa28d453c8e8713fd27e677d8c1092c316b406d4875950a283446a8a5a80b316b402c43758eca032c3cb842719a1036e20286f31f6e2e2c4c0408f8b5a2e045d688ef057e01641ba86fb0f21005601289610efe15dc2bd856d0f02001406d801515ba2b4c55a8a85152e28342d6808f0d7e1dbc1858e87148631fc6778a2912b6296a047cacb046e3bb200ac0db004a25842bd856d0f020054559808f148231fc4fc82b914b233bc19b887493f3036c2b0856d0af615dc4b080250f022acc0478a41000a0bac54a8a8315ae1dfc3cd862d06da27e435f8cef1b36421c4298bad10be21c492b879093f32b245fd84051e061e42047c0050566023a06dc73518221e9c35986291835023e56b8a9524c6282a00ac005004a25843cd85610ada18b42bb857b0f02186c3388645002a0b9406d8c2906160cdc49c82b321b20d9c42288790596324404786a113f22a22047c67100fa023c61f8a88992328140578a8e987f023c4fcca7924c627fa047c645101e2c6c7df883910762d6c6eb8871086230f44a080cb0bda023c91e493992fe24e44df8a3b148e28dc4fc8a350b5a41f4350894117022eb44778791057e1bec02c4c298ce22584322861b0ac215b42bd85770efe005406d820f000a00943cd862d0f021dbc34a86bf1736307c70e8bb9187e2f7a60fc1f1147628dc51a8a3f179308dc2d68eec9737191488e820f0ce20b0c15990d903e221c44618879217201f45588a09131b250454040db800a00944b0857b0f3615842b6862d0f02036c32a8005145a28744fb887d131a436486b498d942a1dbc43acbdf1c3a2ee435f8c3e81b70cdc19d8a15145a45fc5108a1d24c627da00ac6450ce20014012879b0c5a1e0443a89e7102220e43b2898d112221143ff883b0f2e20fc185876b102a00742f087a70e7a1cec006815d167a00544fb88d5143500566eb8005004a31d48b4802b073e317c30a81eb03d240d44fc89b7140a005406d90af1ab216b45a9825b07f52cf652f89fb14a6293c50b8e8718ea28c24f3c0251dd60ae463f8a16931b19c441c883b102a17843d3871d0ede1a54366912f143521d63228671000a00943cd862d0f02263443a81e7057220e4407883b163620542f087a70e3a1dbc34a8fea90eb001452f8a4d13f6270c4c18a53149e1a842d6894117023edc20288750edd2636012879b0c5a1e04185820f0ce24734322836d136a29344fd89c3127a260c5298a4f0d4200fc4a085ad02ca2e045d688ef1f6e1e4416082bf1dd125863bf879b0ac215b431685770af61e0430d8a7b153e2a345018aa712c22a94322898d0b5a24c435f876f06161e0c0128e871472466c6778a1f14a226d60f3802a931b15844b7c005155525863bf8561027e1ddc555413f8f0600942b0856d151a1e0454f857714f6186c2d6896f027e30842028fb7112a24443c8837312c125be3c180250af61584501856d151a1e0454f8bf106163a1c4b0c09b147124c609f8eda884b1aec5e4400b94ae296c212823712c225bc4988a170c7e27ec4c189c30c3629a452c87ad14c21e047ae8a53149a26245288d79128221c45ed8bad0cb2319c1fc87831306270c3c68025199a0b043c885b30015250601f8940931315b43b68f5d14d21e0c5d1860321ca3d8c2268537079605b45c487490c712506468894092df1b343db892914a9258652b8f5d149a1a6452c8a6912631edc52a44259eba341452b8a5b0c7e03f411b8a4d0c160d141a18a17124a30c401287ad104e1e0c7fc42378f1a1ed490d8425192208dc8b18c1e8f671e343da921b084a3d74648423781fa1094648878d0f6a486c36587b30de21edc66584ff0aee2de43ae8775046e26d240cc50b0bda035c29e45599a221564741800c8f9b011493684ff0af233c424383ed0172038c09044cb8c0a37a2212c78d027e2062143c67d050e19da0d8c3351c8104fe3c681b11986132c7358425027e1f34498850512c124c63c6893118520df460f87b31fa625bc4b0ccaf0ab63a923e6c1b1198625845d2908f0f661e3421289310362330c5fd8fd30f5a26343c1802521e61edc2138b7d1995195e010821a8b4744fc28c82bb057a225c583887f1ced04fe0d88cc30ad2) (ReplayFast.packedGroup 6 0x79c5d889b510a6215c6bc8bdb10be2edc54f8a7b13a6264c5018c6706aa1444289803f0252195a03fc07f0f06009400e80150eda05240408a4115061ddc56b877f17f63f4c3668c31144d020600e863d029200543b680ef0f0600940408a31146a1b3450a90f3084e10c45be8a38810300543b686cd003a052400a877106161db4077813f00fe1e0c0128781068e0014085808117122f3c3bf839d01a230544298ebf046e3acc6a0410b8f021e0c01281c3002a1dc418585050a1606643018b89179e1534872839d02162ff429690f10a6a293c4a38a78838729f45298a21128e32720ccca7b20ca29444a38a1e810318f400290f50d2a00942c58817101e21c440883c910c22c5c5db8b1b10a62114218912f105e319c04090bf05da2cfc4b98287036a06f41cf8d571b4e04a468087c107f2133c1f54149802a2f5a077c13f00fe1e0c00e80150f02186c3bf87770eda1dc488a80ef07861e9c2f086030d96009419d82430d2a3f4c17281990292070a121caa5154e2aac37991608293142c0a441c394fa39ac6188a2082933f4c01281c302922b5c5138a830f6630c20e1c839139a0f220ccca41148625fc4df8a3b124a285451c8a350a1621c44a040ef89ae30441e280ef001904fe3c18eeb0eee1d8c03f801d002a1e0430d82e50efe1e0c01282b31482290c4bf89bf1476291c3b68771222a1bcc83e86950676249450a8e5f079204fc1e18b8922c2307c4a08bdb175a22d47d38790827f290c52386f30f02135c60883c505f63c342a784f922c218c431c8c1f0b9e064203fc0151685007600a807f003a0f0c1e284d7001a4454077c4f91be9007600e80770e76304200ec01d147e01fc3c1802505661dfc56582e50f022ac44cf89df002a186c0778c110f4e180c551876d0ee2142c34a833b121e289409f820515923f4c72f8871131904fe07787a70c062a8c00e8a3f00fe1e0c01282b30f022ac43bb8acf05ca00543b8890f24c62a4c88a876d182201cc1848f1901ee417c295852d0b964092077c71d003a28fc03f8783004a0acc3bf8781156200543b686950e7a1cd472f800d15923f4c54084cb10ee2a8a03fc783212e009400e8005159e3fec51f8a57061a479c3c08ab112b2267c4ef80150c361db47528b430d9a03f45648a2521c2214c42a8bad17c6217c0e1886b19da0de48578da703323404094812b025a16c43df87c30f22204c41a86f900fe093c15183e2803b00741ce80150ee20d04512830b1752295c59a8a090f022d0c72f8ac91502079c4ad8aa30f06262401289510efe0ae48698aca803b00543b88341144a1db434a8ba914ae1dfc00e87a70f061c740128b4315923f4c80990e0803b00545d48b350f021784301878301dd005600e809b003a1dfc3c18025002a15dc2bd856d0ac204fc1e183c5001a1cfc3bb842502c2090c5f882f90f25090e3cd862d0f0207c449b8243171628a41ba837b15262ac47438a3e86f718fc3538c31146e2ad451d4375940a280450486a7156909860028a10827f098400e8783004a00541ce879b0ac215b4316857b0e6a1acc62e868d0616077409f89fb14120dec801413f803a317418586b3000a09843c180250f3615842b6862d0aee15ec3c0813f149e29345188b3d22b6295a09fc015003a1acc39a868d05361a2c2138c5d0616001413087831dd61dfc012839d0f3615842b6862d0af624ec1e383750b0e0d9c229813e8b0f0e7476e845315550dd651c8d8701b20dd2130c01d0f0600542b085770af62fc4804834700b31ab439a8bc51a16088c1cb866a803b1e0c01285610ada15ec3c0801d153e2a34501858714a2016451c83111d0e25ba02cc561003a1e0c2c3857b140615b45468781153e15dc53d8015073a1e6c316861b12de36445288025154a264c4a689d30b5a4534610919b143e00fc350831b03ce2ccc801885310ae19245c08bb700b2086c130821c8b0f158400e8aa50af6280c2b68a8d0f022a7c2bb8a7b0f06009400a839d0f3618b430d877f154e161c6778005155616b435f89308b0f264c4a689d314724334057836718722114426885d10ca2e446d383530a3614742c38589049209347cd401d800a00720acc9ff146a0516159836706422262047c2b3223d01f654a8a79151e3fa451b8041856621da00ec015003a0f0c1e2800d09ae1dfc3c180250f3615842b6862d0aee15ec3c0861b0caa13e439d8f8d0d2a1afc3b58fd300fa01040478a95152e29e44e7898f151e2a4c50e8941173624e45ed8ca2811f01040478144808301045054145846e3f4c53e8a831502286c54285ad1d6624e41b68bdf0f2206bc57a408f846e3f4c04784050cb2232c5c88b5f1f6e0bac75c887c811f2b2455889df133e25645658a25011e250203eca9b15122844567814517ea2d2c0ac4041940a27fc5008a09142228342d6869901b500763c18025002a0e743cd85610ada18b42bb857b0f02010403e880110a621ec44f88d1102a00143ed82b911aa466c7b290351b3645a462f801d145226dc50285e90b5a39bc32383f7227d23563cd862d127a286c4fb88d5144d24f601282b912f22ec23edc8150f02293c5268a5313f6270c49e8a59086217b42f4853f01a61f6c50b86a1007e11941fb8d290cfa191443a47db841e466c36384f1167901f62b08783004a1e6c2b6862d0aee)) (q (ReplayFast.packedGroup 6 0x191e3c8877f046d10de55d8a9d098216b46218519142615f4892425d80ae1eb412e8781002a1e1421b425d80ae1eb43c08ad104ba2f8c5ed837305662b64034863d0b4e14a464d87728b4f1eb42b68fe280af1eb402b8781002a2f045f183730f1a0acc2d38069153a0c1c8c745a78f0215b4802405780ae1eb45e0879d001606763db8aae80af1eb45e0879d0016191c5f1878d05661e8493c85a70ab615c42ba899b12aa29545508a0714fe142c1888871167e06bc02b8abf0c8a2c844c88a230e062efa02bc50b056621c45f18311167e06740d783731c2603645e085710ab61944379885f0ce21ab433584131a1a07744e088591076015c40c8e17161a1f823d0cbc106e61eb43ce8bad0f221bc43d0800b0d7e41523d0cbad06e61e443788be30d8e333c1858b3f035e19a23cecb810f1a2aec802856d0ac215ec54e85ad2309191e3d6864700162f043798be3175a0dcc15986bf0caa1dbc67a830b16ce2cfc0d7858d0f6e266c5578a231582281c7a08c5120aa1bc43c885b11a5a0dba3c9c89d0ccd1dce3b9852b0e730c2c66d4161863e0b0c0b08a2523a6288a379c7b513d6199633287b713b5199600587ad13e5195e3c08996895712b42558790834b09340d2464980c201742ee425d8f02192453080150b420014366865700d209743b686650af64012332c78114920014572878914ee0dcc07680150d9a1db45098311253a44aa32bc7810b7e0bba324c7810caa0052323d1b50029190e1f6868a8baf1e6433280c9133916f632185b9857e20422dbc27502aa018a2d1caab14222d0433d44fb89f6105c243458996122a4229acf0513a10dd6690904c85a3031c0a441b7970635420c3c1870656041201ec55b1ec615440bd803c802b00148028a2f1cbe2a2c0028ae5036e29a42b68ad90d420b445d48a6101f6079c509803f06ea0c6c5e087e715a218f4267807d084e00542db90f30b42234446c80250f0e2eb44188237043a0f743c844cf89fa14d2168ce5f151628bc0db8a6915b21a840028ae5149224a435f8ad103760b445568431099e284c88a8a610b6e23445f18cec899f29a456c8aad086224a435f8ad10c7a06ec0028ae50d42186c4f9896d136600fc192837d08b60fd48948abb0b120b2415a8c6111a2133a2c4c43110962f8c58d84cf850e31f222dc6a117da367a168ca2f149206dc49486bf15a206ec0028ae514d22b642b68e5f0ee20c2c22d907707ea367c4668b17109e244c48c802506fa1e1c168823701421e442d0852a88b706dc5348ad912521afc568863d145e06ec72f8a8b0d4215b40028ae5222a29841be879d21b620a4468873908b616da0dbc1b716861624524806909822b640db8e5f145e2f04568912523ca06ec31e8d9f118644542678a608b132a740028ae500d22aec2d684c115b206dc72f8a8b145e27cc4b689b3175229842c48ca117822d845098ad1224a00fc31e8c3702ca168c37e8db68b1306dc5d48a9d000a2b940348abb0b5a130472f8a8b145e2b643508aad06ea10c45098ec90d7e449464c85b6836f2a740028ae51cbe2a2c30d8a2f0ac215ec556862d142606dc56c80690d420dd455d85ad0b12292467783370d7e2f7c5689125035e18f402a4589800a2b942d684310d4200fc4f989b3188a22445c09263167631f43b08286836f28bc72f8a8b0af6284c01f85610c5a2ab454e800515ca27cc4b689b30d66030452491f5015e0c9482685891a42226c44a83f51012213c48889c7130e0364530820324020df46c2890907ca06bc0db8d4f0b72162e37887908b132ab4524904d0cf60fd4690437594c22ab49358aad14c2036421881e70f9638f445387610f2e0dd22c3c7c3027114d62e58e228a4f01dc039861889e715dc5e044cf85622042212c0d701a62be21e4c43f23c50dee0028ae486f331dc6d94375955a440c53042438bc23bf20d5cbdb17021ef432e416981ae05a2092c3430aea04942de419994ea2b7455c8aab148e191428590d882b31a7c4778bca82930b7c0ea897d05b904e62f485ed0fd5042e4ab838f12ae0754170895703aa175c4ce85270cd902063da8a4680ff1f74629905280fb158477e85510c0a00f67978537083e14b200acdcf252a2c8a005c015178200f404d800a803b018c7958631096e14a2005c03d002a1dc41a0830b0eda1a545d48b350292066403f801d0f02001439e87330e92135c7e986310b421e0c01290f5046e01f40058081021501f61b687911222231c42a8659027210148b4403d8292066403f871d003a00543c087830efe1ddc3d0876d004a1a541ba8fd30e7a1cec36687450e921d2c00686310c7206342d08ea5072a090c80a82090356069c13d8f2b22ba00f403e82371dde05621bac73500fd0c3652f8ad7145a18f48098c9c849f0a7c8184199802a01fc5bc80db8c061cf439d8749134901fe00a878300fe2cd45d4814901b6180c3d38efd21ca153c04d898481b7052403f80150eda1a545d4801d0332001452f80db149e1dfc00541c3911a13ca06dca4d0f02294c2d680db10e906660a4807f002a1dc41a0830b0eda2ea459a8783003a1e04040809b021504fe4348a108217009415c878115662a94505850b18be1eec4294081804a0ae434a86710c7a00141cf90f5010228844fb8a1f01df142c763408186da0e7c31e86710572) (q (ReplayFast.packedGroup 6 0xf9c248440988122aaa332c66b07da2cb2323c4f919e618c230ec4f90019169e2b789f48aef042c297841b000e0b8229ec0d121bd14e62d6848089631a8c3b444a18d923cf21e3c0c7173a073c7b74371878e0dc2249c40b0a510dc61b889ea878f199400289ee86f71a943b443718f6a27bc3d7877713e50dbe3818db10e621e1437784b109263062193cab919c22aaa189c0631e562f42109c31305de15dc1094015802a0c4c17786d10aee2dfc5244313864e00546678327002a46d453082ef0d8e446c509836f0eda158455680d9000a2b9454e8a8b06160d0452482b106250c9e1b78a9d05de005489283270d760dc41858341068a1db419d8a491426158453082b1155a38bc1be837a86e3005493a832785de0c9c556856104250c9e1b7806909822aec5688ad90c7a2a2c34c9125153a0bbc00a8431000a0bdc3668c7f15ca284c0248a490b5a0c9c33d8055112206bc59d922904810dbe177856d04250c9e00a83450676284c4448a6086270df444342ed929e1c44837425da0ea312206ec56f0ac6426a02bc0dd00ae3eea0ceca87159a2a649308b390cbe1a548c8411b8236047c2bc804a81bb0bb43c08057175a0dcc06e86f10f2216840ce825d040e142c18982ff85fe155c3a3929684cf1ed44d5425d975a0dcc06e86f10f221e0402b87b50c9d067606e87b50566015c1768bad06e61bc43c882670b421e04379885f1356259455b864f0b6216cc17f819d04ba01cc608839d0efe42bc7f78adb049a09240968d2d1609067656a819d15b621c4381863d159909763c08057156e0bb442f832700ee1314608877f073a2b6c857824904b90c9e1768057001a32e4515832718362c9c34587a70c5229c2193c05717c61aac566831f12310bfe3018b890aae2e8c65d92970a9a14a40bc84f90e9a2c9c5fe42678b421ccc39a873b0e7a1d1c26b800d0c6e062c4a78c1481bb0bb43c0805705660b0c1b880dd0e6a1ed456a819d11de1e0455b873b0e7a003426b87350a0a2a645d1855702da03a431c84ff1799091e2b18ee0828f08dc3c840dd86e20bb43c08057056603740a3824717121ed40cec19d040d091e3c080570de6217c159839d07860f148578fef001a092c12684c5040e04ac0968d2d0f6a082e4d5896515f1081e3da8ab6828f03741b882ed024e051c3a9868d13f213e444241479d821b54176878117c62eb41b982c30d561ad411b82470f2216842d685b1040e1e9c60886071bda36a4102839706160c2459f8f1d1f52051a103c85f073a0f0c1e290af001a092426287b504b9049e3018b8907860f140168f7b05fe3e9206ec3710daa0bb43c08bad06e60d3c06e8b89040e049c35586b7046e091c3c885a10b5a082c81082ed1712082c02b8be306e60acc16184f909fa48c47f28b3f05960284297814684170bb402b8be3058605e47f28ba3028e2cfa093c2ed0c06217c5c4839d1fde049c02b8be306e60acc3a9875517aa0f3c8f5800d02f23f945d1854f05963f342b180a10cce027c8e38266840f0dc442f82ed01ba2e241ce90af049209347f7878100ae1bcc1b982b30f6a237442f89ab12ca2adc52e8ad51a5a04ac0968d01161a1be444940dd86e21b543c080570de6217c5f183730566082c47788710c9619341038c1515aa0374552420786e2015c159820b10e2192c31f86d505da1e043798be3175a0dcc1618327040e1aac11b8acd1562267c4ac9037144a1e442d885b305960dbc2d085ad0142028c549852b0ade2822103c7530eaa1a3434584f909fe47ac4de8206864f1adc5e287550442353c3da8acc84170bb43c0879b00ae2f8c1b982b30c5a082c19387530eaa1a3434584f909fe47ac2258397002e081c7f282ad05963cac6e2432780ae2f8c35586b7048e142c5548a1f064e2a8a123c05717c62adc51083271561082e3cd862d06e21b54176878100ae217c5f18bad06e61e3415982c3069e0e547f28b3f059606bc05085390f4e0e748578fef048e049c1058cbb0a5614bc2b784a1078e1d6413d84fd0c5e41c21e3c2ab055a0f1c0b78f8520e1082e2d08f2b0f2243f413d9039046e05e4156866d0826082c0d6809e8a731e6c316878109ae14e429586271e123caa29cc56f0ad6403415584a19af20c4e3da8aa881bb29644ae89a306262cfc16581af0cd21a543608a830ed223ec44080dd0bc21e9c1ce8fef156617b42f48b2a81bb14e46cc80dd0a790dc602b877f0f6a2b6a176c0572065097602b896513561bcc42f90af1fde092c0948704833b2aa43ce8ad480af169c02b8bad06e6191c3c685a700160974159837317c610dc2d087390c3a1dcc4c8819d01420b2c1858c5d0ede1b34176419d85660dcc5f184370b4e168439c83711eba14bc0ce86b318ba301c1cb84d900ee13bc7c6419d8f1a169c005825d05660dcc5f184370b421ce430e877300ae3f4c438850b03390dc63c685a700160974159837317c610dc2d087390c3a1dcc4c8878f00ae1bcc46e82c30e3a1cd47e982ed0dca1b9c32a92110942093412484f116ce0dc44388c470a16265c63147398ab6232439c877085db097402b8be305660b0c17690890f3b142c47747738efe169e21b87ad0b4e084a21bc7ad086e1dcc109c21300291dce12e8057175a0dcc3c6800b24f2191a21bc3730f5a015c5c0825d086e1e340059279175a) (ReplayFast.packedGroup 6 0x2a6c2828ce300a9179e7958b2289e3005c0e680cd021a002c0e280051cbe16341618015034e086c278458d80d242b4894856d0a772c9420f44f1a3263f4c8a584f101f61eb456b8ab91512402c4548a9a89e3464c231cd790f5a473210dcb471c3a4454531410d813603360d3900f05de03341ee821b021a3b8a1eec005201d086e1778ad7021b1acc5d040cd80520dc480782ef0f0207340e281af032a19c43c1877f0eee009406682830572043455c8a2d12d22b3c75f8add04360e7c34d81e7062a214c42b830d10be2edc3f787230e4208641ee835506a604b4094812b0db22bdc1fe8660821b403c1778783019a19c40e6877f038a06bc23140cda01e0bbc3bb8783004a1dfc3388781034e07340e281af168e0cdc6778ba90d9604341a0855b24f203341b684f0819b03348b3410d8ce20bbc3c08575021a49e48b382dd06ca13c4066c0cd19c63cfa278c23718e600d2231c7b7006a21446de4341968e38741e280f6850729543db800514bd099e5398a2b1f86297210dc21b201d08ce8308a728437230c58081a7038a0bbc10d87771d7e2d1c19b83011a0a0f145d580f6843707340e28005019b0bbc3c088cb1722230c580927922ce2ae45678ebf162633bc3658a88806b1edc5118abd1582453c55f40339cce417a018cf6700c500be54785e3152100a601789b300521ebc4d5402f84ce00a61a0821b134600bc014898a805f033401989930436268c0178031006a29a44cd823313661e0462e8997104e0c2c285873912ee14ec4538809189908ce066821b134629a42f340cd8066264c0178035131e03344bb8283133e1014119899b0d92228c43f84650d4e0bdc4bd4233931e0a0c4cf84050066264c2818031006a00144d78e491122220429d8d6f0e7208ca141c0cd12ee00cc10d860f134508ce32b89b2819b0334185821b18ba268a066c0331326263c10d89a3019a267c1418503005e00c405781030ffe22046eb40cd8066264c4c785030436268c0178031080a261c057897f019a49344bd40cd931e101401989930436268c01780350d4e119443d8b81019a1202019c21b134600bc018803508c6267c6b4898b0b1a25dc019897b0d4e08cc4c7840508ca220c4048187168a266a119c21b1a76268a019c58d12ee086c4d18033005e00c492686bb23fe25fc69c898309e208cc4c7458d8436268c6b4898b08c6267c019802f006217cc2b48ca1130625fc158821112f60c3c35381bb12e9118e10d89a316c615841a0c99b0f6e118a141c03b12fd086e37782831326086c1a0899f0d321a6c4c58f0f12f50d0614189930dde086c34a8d39131e00cc01780310d8a1dbc3b6898b061615a4350897712f646d48cd898312fe08ce1588e9884370a0c4c986ef006600d41a086450c7a269c4cf8703043619fc38e86bf0b1a2de43aa876f04661db21a0c033005e42fc46c88310436267c1a086a5068242fc10d899f11b21e5c46b8b5f0dde0a0c4c9802f006a1bcc5d58c97131e360c4c546f386160cec4524341a17e086c4cf88d716be0a0c4c986ef005e00d44bf86f31e1e0d044c58bab1b06263a379c6ef12fe42fc10d899f11a22f6c46c8283132619c44bd86f313060cdc5d48773175615940d7898f1672262a379c28313261bbc65089770f2e00cc018831b0f1d086e46c879710620a0c4c986ef0ce200cc01780310de625fc8cd897b0e0a086c0d7877313061e3e17982f5057200941d5878313651dce650833717562f7a382c6ef06162da2379c8d90f2e235c40386ef0de6263c3828983114a0c2c1878ccf12f51c163778283132600bc0188d75236a25dc855897a8de71bbc1418d1b13251bbe4d587af1366099e13386ee8da318445cf467b8c023c4a2a0c33917c9118e00289ae850719ec4cb850b006200d436887390a86227c5c086f31366002c4cd84630a82267c34c869b131625ec0028c7f1eba309c4d7897f131e0a0c4bb45418cf6265c2858031006a1b4439c8543114e1e5c40486f31366002c4cd84630a8200bc382897b0d42262c8b1818712ed1c163b7830b236a31d4452897e8da31b444d546f3806a00cc33d89970a1600c42f5854311462c6c5e989a70f5a1bca128c703232a16343c3825088c719ec4cb850b0a8200cc0178031006a1b444d58705135e1ce42a188a310fe2c6c5e1867d0cfe267c322871d134e1c0c33383f50efe26cc3d5899b0ea613b427f846313151ce62f585e30426002c4cd47058da200144d546f38ef226ba368c67b132e142c0198031006a1b444d985eb0f52150c4d788a30ef22c6c5e989a68da31b44377c777135d1b463b382668cf719ec4d587810f5e26ca33dc5410ce219ec49480688cf71e044d985e7933600143d589ae8a8300cc01880350d2a19ec4d586d1133e18f45e188d111ae2f6c41d86c9131e1bbc4cb8781193626cc894899b0bce1502377c67b13561b2c4c5803500661a54368899f1786235c41d80310a163af42a1899b0bd6002c10946d18cf61afc4d546c98a6624fa352cfc112f519ee3b3904b132e142c34a8033006200d471e8645134e1de413389ae89231ad460d41c78a06145406c83171826101c434889f114e228415d82bd038e2e044378797123a14645e382f50f3e00cc3be8490893f001455b44918f5e1e6c570900521ee1e2404d8ab915ae1644394871f093e)))) (q (q (ReplayFast.packedGroup 6 0x13c47bc89790ed223ec58087b51d7d056e7ce8ff3001a01e639e8b88805b158c2ab8cb10f021cd4346869317121a54213802d12f2045408b8ab7159a2b8454c864f24c201e208bc7690f6a24045678a9b151221fc78a4115a45a1ed46d74111a52e47042af86d30e6a2e2407bc7591fea022202dc015004e32c406680190f06180c0e481a7039a071417f871b1c7e13f47fe92970c6e158c0c890cf1f3a4102013c0cd0392252c3bc8019002a069c0e681c5035e005c3bd802700aa016c08881150e9a03da08ac77d0f32001c1e684fd098635f421041118936137c39b869281ef1a5402a87770ef21bc44998ef30e8a1d3c349842701ee063c86e830b022236bc3b488fd17b605dc3788d490c7e35aa088c47f145649845438a0f033a2f746d540f78c76151431b405b804e03340e4894b0032069c0e28dd30d1a39e48fb89330e8e18140c5863680ab1ad458140278032005406681c9034e07340e281af032a009c27f80f6804f1de47e9877b0eee1df430d86d32296374c3788ef3004e316c02a90b108fd0156014914b1fa6259455b8a2b159a29cc54c8ad524c22a1c50781150cb6141402a842b007e230c46585ab1f662d7c445805a81ef03340e4894b0ef207347e9877b0eee1df400c8015034e07140d7855f021a37dc318863b0c02003401380f718b60a7c7fa829116961d6c378811106161a54213847f022b3f4c5668ae315aa2b6c32d88470f9d03de0d3830106120b4c2a581110f31009e0138ab71532141408b40278f5e2ba45308a77098228bc4da8ad88033005406681c9034e07340e281af002e00640138cb112961de43be877b022a11f40ad807500ee3fc4044858701ee18c431d899909b604460e681c5002e1c4c3ca8423022103de2bc80f706120baa2c3c0770112252c3698dd30c8e33cc864893288fb32c43bc8fd30ef613fc369914b1ba61bc423e847f0a4f0cb4868447d956e2aa45718a9915aa2b6c543871f1151056e0668015004e32c43bd80170392252c3bc849b022a07340e2815b0f32374c00386d3098611f423d8fbd02e218620adc0cd039200540138cb112961de40e681151fa61dec3be81a7038a06bc37889330f2a056c0c790dd03160d2c07b830b001a0c24148839d053e1d6c34a847f156e2b345548ae315aa2b6c2f58b710cb511fe3b488fd17b6196c0bbc7af15a1056e65887790c6e149c65a861902ee05ec0ad83090b0d04560668015004e32c43bd81c912961de400c81a7002e045416b82d30f3224cc38984990b1a11fc27f86b523ee062c31b817702b5163682484f91e92432a08ac0cd002a009c65881c91296069c0e2811500ea01dc82484f90e6e022431b875911ca2d2a08ac027019a0054658877d022a1dec0e4894b0ef200640e681c5002e126c23f86b51ba624cc3ca82dd0b0f030c175447f834e073400b842107de112c34987450e921e642618006822b069c00b8305060205e47f88b271f2e1ad422540278032005406681c9034e07340e280170eee1e0c013873513721a4c2258f7100ee181c04490e50eb21dfc71f894308fe18dc2c08115066a3a6a013c7770f021e0c00c879b0c5a00540e681c5035e06543bf802709e32b8432784f0804f3f4c7a58f790f6a0dc40148ab9145a25a45678a9b155629d456e832d01be0dec16088fd12022f6c4378bb716361fbc79f820d004e0ffc72887c31a0216bc09c859289e32b84539836d09e10c361868ace8a77250c31b44f194562b345708adb24362b54639914e88ff01dc39d84f9011218c44a18758822f099c56a411188fe011c08b811105b9006600c87790ef603340e48f2b002a069c0e681c5002e1ddc3be88bf04361c4c3cc82d305d611e61828a6306010bae1758ab7155229745398a0f15c6118e285847885d71ebc5308cd714ee2b4456f831d145d086e7958d1d1e5904ce29d8528821b3cac0864019819a07247958019021b15ac6aa4019802a32c406681c91e56069c0e681c5002e006439a869308963dc403a80770c0e022431b877f1d261d6471f8190803300540e68cb1038a452c175810d02663de449187b51512297c00c8aaa82671e0455b8acd15522b54285863d0f06099a086c1c5002a06bc0e680cd19620bac8a5878103923cac30d82e50efe1e0c7e9810d04362b6c5548a8702662b5210dc0cd002a32c43bf81c505d63de43da8a8915ba086c55542eb94561ed4516421b86e200a43c0877f039a3f4c3c182e5038a452c0e48f2b0c3606bc0ca810d0266248c3da876915722b3c53a88fd120223ec2858bb517b62edc58d888105823a8c013858720a104ce014837108622adc5668ae1243629cc285914f118623345ed8b3b11b6220440888311282009c4498c3d0a7e0b042f6923c821b0cac1968e93141d00661b8802908620c6400c8768802b03340e481a7039a071400b82c30016005408680051cbe012c2c682eb09e2464c10d91d702663abc2314133a326452c09987ad15ae28b45678a890812079c4dd44f18016001416180150ac21dc45d4830b05ae475c2f38787004a1eb456b8ab9145a2b3c54d81e70c7a141401542eb802e0734066810d001607140e480051cbe16341618015035e13c465085610ee22ea418582d723ae179c33082eb0f5a28b45678a8914222a6c0f3803f19c61332330cfd322961eb432bcab9159e) (ReplayFast.packedGroup 6 0x21644a38bb70c1a291c6508a11007a00fc93c8457189d01be35f8acf0d9a28b40928ad70efe2b743228783004a2a243d2857714be3afc8798947084e291c2a6855500de32843b580130a6e449a092c00b0d661cd462e8bd50d1a12ec8c48227055d016636381251b6a284402c8a9b00161e04562872d2336291c689889b109e19543c18a5f004a0d9c5ec41258f021cb402c8a9b0a0a002c93c88670f7e414444f8b8118fe460489640598d8e1f0402c87810e5a1f04555850b0016219c363876720a2229c3cb91b52336297c09290348f871e0c53a47c18d8e34e23dfc6c700b11c3e3878aee8b5302a405883aa824b0e7c6174035839203d2017c78d0bc240cc80287b70efe1e043c18aaf15422b04012850b06da1efc77186450b521a5436586cd0d7e29fc0258a2313b208dc5e4920b005e04948a386a517b62eb460a8035116a319c3c882c107f216cc01045a98f6e1e3480285e10efe2b043df8ee30c8a1e04557850b004a1dbc18587c1147a020c02b876510a6213c3e1865519ea288c8a389351eba29fc2d486a48f8736f41a28b588f831edc3c690050efe2b043228781155e142c63a8cef144626d414147bf8f1a40143c08aaf0a16009439a86b318ba1e9c603830b0d1a109c0ee82f905064874429885900ae20ec51e853f171e03648a342e7819623441738bc28f7b2cdc09047bb8b9a3e3a27ac7af1515120e022833909ea018c241840b1e2207d40718d2689eb105427a8486840f2adc10387af15721ddc55d47b38d9e1f323d5c6b50e6a12447c647a9854a1b123d0c3370136134459a8bde8f3b1acc39887548e07373c38188c88ecf0d145fb449f8426127c65e472d8ece1cb4016800b155e00143db8ab8893f1d9c24f472d893e2ae2133c19d0e5907b6133882503d91e3e93e866886df1aac1b7476186362c423a7cd8115fa2d9435a87371d4d1d1677990788e7310c441b471b8e261e62008c24b04920042384c7e71c451c1678b816f02da0c0a381d28d1c1513462b68ba8807b156c01e87830aa201847fe80131e5e1342379c1e7193a39f4012878304251bbe03b873b1cd11bb6036852a8d0f01dc03992028d07093427845fd818e0cfc0e982de84f3106c13c45a994fe1a8455f405998ba1cd402c8d0709b213ba1f7c1f707dd167602e924704de23022bbc3c30bf915762ab8d608a930ccc7da4447819243fc03144078aa2034468743cb879a19b21b0cbd503463bec006435f8d8236521aec24b049a109213bc277002e076214bcaab0aae2b1213cc70f0cdd047e08f811d045a0d220a4c30506060774203413b8466204207ac6fb0df2045a042c5990b2a126c2d4817680e31124223807100da032414b81cd04f219ac33680730d0e1c242da835f21f501c6224844700e20d7459386ad0d6202140788b370a920d2c0a44085888e01c41ae809f06c20214297814d0b3a04ea042c0710892111c20d80f501090d767828d4680e311240e68f6d04f20b842bb807302f205f41e5835d1ffa153c042855d0d0601c42da820306951a0e02e82550dda353a14bc06d0a4a09e40bc817d0a9d09e60068be7052e16d2042c06303aa111c16f82e1203e15dc13582791c4e379c04286ad0d0e1a0c82b8d2b0f163e943d2834b0aba198e59b854e81eb027c0a580f505c2198c59346c9a32a2b72339c2eb04cd108e211880a880f0e741b843ab853e045a130c3d50f5a09820e3c31701b20eac2f58e8f080e227c45388a10f5a1d8415d8bdb17021e5c48e81c7178e0bd43cf85ab0b5e19cc36481bf000a2a22364c005159d06fe2028b390cb2098c0df46c58392045a35dc6a118d90dc664985d88417036418d82f482730dc4105402980520dc409c442580520dc421246a580520dc44a0466180520dc4586401186e200a4008409580520dc404a436986e20da21fec37100520ff2217c02906e210ba323c02906e23942021c02906e2010a0dfc371037d16361b892588b0f0dc40148fc88a970dc491e454580523aa2284c0291f6504061b88029020112961b8802909490ebe1b88029075d13c601483711a01137e01483711d2d1306014837119ed126e0148d3c88ff0dc40148e0e804300a41b8802088b300a41b8845888fb0dc471b4461805214221dac02906e20ed21fdc02906e20fea22ec0290f8d108e01487c4884300a43df42ff86e200a468b42eb80521f0a14fc029160d0a46014837115ed099e01483710fd507261b8802908b90676014837108c10196014837100c906561b887e2809f0dc4027417786e21f220adc3710f81045e1b88c46822b0dc4694411180520dc461940db86e22c62066c6a10fa500b63d68212804f2b3454c8ad50c7a1414133401993ba2b3c54d922d19c6197200ac1c9039a071400b80cd002a00640138cb10efe00b44a1805b02221cd408a91c101b6157c36941158c0618ac27f844d0a9904460d380cd003200540138cb1038a072400b877f039a00b44a1805b02b61e0c79a8f2b0b42180c0d78b89022a03dc276862b09fe13f42a7854d00c63b940bc8427089a055c1488b2705ba1a54185811715c229cc90d819d06da31ca02dc0770e7613e47eb402d8032033400a80271962180c0e481a7039a07140d7805b022213b427f84fd09f2018c0ad802d0c6a063c0a8814f208100b665887830f02155c2b1802d2296)) (q (ReplayFast.packedGroup 6 0x353491682190de20a843ce41c3807a2b3c0dd806f15361d7c282865d157223343c4884f11f200920ccc1bf00de00240cc41bf81fe297c0df8a2d03862e9452341c380de2a6c0048069093e141401e8acf15ae2a24158914d05ee49e20dfc06f153600f407f8ce3041e2e647ea40ff94be00f40378a9b19c62a2456780091422210418b80ff15ae01a431e8699093e14140df82bd038600fc0f384cd038e059401085ab0a3230dc44b84a92291071e73b842b10f22cec79041c3807a01bc54d8ce314be284407f81c3148e2e9451641bf807a01bc54d8ce31512070c0048069093e14145678ad70d3218f418b8ae512d201f4438914d102202b442985ab118639f43b081e9037d070e0378a9b015e0ac403e41a780de2a6c004849f0a0a2a245088ae5007a338c299843104c217ac2d181c681ff002403780ff0333030452340ff94be2844544806f153600f45678621099228b203ec00900de2a6c01e8acf15ae01a431e849f0a0a37ca037cf5d1512069c2ad876d0d9a00f454481a700de00240cc80ff0e063e442e5807d084e210456b8acf0d32297c31e8a1115ca28b418d81e703860ae453a87871e42402c46c83710f2e178469f82f48387066452f80ff15ae079c0378a1106362a240d38703007a2b3c31e800915ca3e4473e85cb10ae01f458d84271e41069e0cc8a5f007a2b3c07f8ad70c7a01bc5088aab034e483c51641a780121b343b6856d1f21066601e8acf01fe2b5c31e800900de2844572896903322b142688e5f0caa291c8148a89181e28b401f81a7155642a422d83f507f2100c894849f0812142c23f81a118da21e415a82b70e52119c21081c2834f06645628655145a00f456780ff1cbe303c54484d12052291c2b6806f0eda00245728ad7142241dc1fa8b251b3e37bc46188cd0a9a2ddc418884f0bc231ac47c8a750f0e402c1eb879e8333186c048416394da449a09fc4df022d03fe534809080df4844682806e81371394182817d17cd01be413806f01361b2c07d409b945a297c56b81e700122b9401e8acf148e27c43658947151101be2ba876c807b024407f803d151204fc54d806f0d5a0244004809b1cc2291c5088163073a21048f18a2d209a34841fa905d113620241ec8dd882c701bc0488bf106163984508809b148e2a6c356813f155600f40b18789004a0d9c15984531c5e297c1fa91b506e9058e048806f1cc2026c01e813f00121ab4572849f10b646d482682031a4248041fa83ed20ba342c448871d16ee327a037c09100122b9409f803d00de21045e080ff0af6404403491cd2336216a037c09101fe058c0048ae500de410c01e813f15ae42a40488069093e0c9c450891d0d7e094438e8c9e82c700245728ad7012204fc555803d15122b74805864501fe46d48088069145a102435d406f827e2aac00480910f12127c2858ae5007a2b5c8548a89064e227c5c091b5222a1afc07f8a2d19de1a8482e873900dd04fe35f8b7901230024802406f87ea1b2201ec00909e63e42004c06f012228b463a8a47007a481c54d800b0f0249e43968f73184e2844621889b101202bc3b78f0f172e0c2c004409180de00f400587810122297c677813f15ae1db467a85650ae2284493c90f711221e0c3bf8198827f01bc0488a5f19de083c01e800b0f021ae46b492790bca44b45c088b900161e0401e8d6910ce1ae493c813f15890246107803d01222b5c6b1803d1ad22aac005878110ce1ae493c8ac50e5a28443e888a1117604fe41091a70f5502463c0872d00de3dcc01e800b158a25a40f3876d0ede15942b8857d0616219c5559279153628443e880d9113e229c4508b8110de1e5c45d8821129214646fd859104160bcc311809102c60f9c1d382bb098e19ca037c6cb007901660d38208807b002c56287810e5a2a2401e88671556142c3bf8783004a01bc516813f0d2a1afc3598acf245a2b5c82889bb114e20ec0ee81e710120ee402c8a5e827f01bc3c180250efe2b74005803d15561e04396850b10ce04fc6778a47056607fc56b90a91cb907fe0058735180e3bec1578187888a05aa09fc76f06161db40378a2d0f0600943bf8add00162a2401e8aab0f021cb4285886712d2297c15c813f171e15d4523927915360d9c1cf87df05fe2b5c39a8bbc827f00f4037800b0f02254a037c783004a1e04396803d1556142c00588670d9a19543b78a5f068a04fa02cca47066e2d1c06880591422182c62b4059807e061a01ec03d0e7a344439d800d0e3a049400587830f46009402c86950d9a1afc1868d7501e62cc45dc90a080b300940928ad7007a1ccc56e864515121e04396800b00b100f60928ad715121e04396800b0efe1e0c56e80250c8a00f402ccd391ee61db43b79279153615a4508882100de28b402c865519c6279c89f406f861600fc4d680af148e0cdc4da8a5e807b049456b877f15ba19143c1800b0f021a5436686bf007a1e9403790e51aea07fc93c90a10cae06bc3b941ff97560bec598403d8d9a28b435f8695024a2b5c3bf8add0c8a1e0c0128a8900161e9c68881ff14be3f6c01e41ff959e28b46ba81ff148e428481488f91756176c42583f512bd07fe6ba833717722eac0ff8216807b184c2f086bf159e1b34516812515ae1dfc56e86450f060094544800b158a1e0452f8ebf073e0c540f390f310ae) (q (ReplayFast.packedGroup 6 0x1ddc38380450cd6088c09185791fb1066634584270eee0f043cd862d0f020e74141800b127606645238aab1422297c76e845283331ed40cc4283a2ce3f6401d800884c31abc5f98f230ae21c344938fd8833f05ec6f840659102134c59d806511ce1cbc34e84310cfa20440cf81ed18922dbc02142518d3a32aa121c871058201ba10cc63d17860a1c0f6421785060484005903c8423259452283730f222444485881710ba14442898355215e04ac12686608417351487741f18e3a068c77b85e10bd6091c55441ef8e1a322c35581d51ba5076e45f900e838f2a6428288ee83871aac6a78735169d06fe3c88fbb0f02193a0ddcf6b23f20032078c55f01e1069e1988d5281e3110435a886d1cb603c42a8419994ba283c5398a99156e29141888e86831300b409040478d8210642b584ff02c2121c0e8804682c315ac7958d928293120c91a800c8187030c460412f891216ac2c8403b807600b6005802c81f3018461640cf801a18046fa40c1831a039c0914083880a1a9c4c0406990ca37ea01dc7b700761b2c5ae80cf158e1454060806919ba1cb40178aa100761b2c8b1876f140e0c2c07c83370f0628f4041926281f3281c550851500d21cb407c895514aa2c2406c8c1310d231fc44f88a714463ce45c0886f0f2e082c5ba84810b22164c17983a9014a02b41f382bb084604ba060c5150182337407c802f00761b2c0678ac71686358c60384730f560f2463f8148819f1e3481340c18f1a427a01dc78d007628f40608a07200a0c843c0872d1d0e30ba060c03b147a14548cc80cf0332194435f80c12302058467a8abf0312288c52a88a705621e5c37941998a2a00ec51e9199019e1e0466e837d14fe2af40cc8abf0d6633d41838abd147a288c52a82b107e218fc3bf8ac0819f04942b48e6d019e1e0c0128dbd086e214a060c78d01824014092860e818314548cc81250afe2f0201dc0c10076030428a806919ba1afc8cc8c8118fe2f043c180251b7a0db44298bad0b164152060c515018201a455f872d19ba29fc55e81990a0a1a6428a8afb12aa31fc5118ca1140e07bc01f832b186e225c0b286fd0dfe21fc02783de83332a840178c82818314540608c5d024a2d0c1a1857e818314540604189805e31a20a4c58914a90486002800881ff142c2f58ef681230bc461d810280fb1b94373848b091a1224125824d049201f440888910122056c2d78e8a81230ed414885f11ded01f6160835108421e7c2f8829080df236c40886e50dce0afc01ec48d091209241d540098012397c048400981fe01f40cc8a8900de00f456780090182315c56b40ff824203fc0c488cf0291062607f807d007a2b3c02590291aea04840cc803d00de2a6c6718a89159e00245728aab0812062493c8c8306f22b5c2138c8883132a240378a9b01fe01f419e80090332127c01e8ce315ca15ec0c487750d6646f20c4c5051186070c465414995ae01f40cc8a8900de2a6c01e8acf00120bdc562927919fe320c8e28aaa80fb01bc54d80090332127c28280ff007a338c5448acf15ca25a450880490292291c0f8915b015e1474448889711362cec58b87d523fe2b5c03e91bd0c7a1a6415a82b7035e06f416382c5034e07745e1867908561cac210842f1086060c1d68188834f0cec72c414981fe29bc63f80090332127c5728a8900de2a6c56b80ff007a2b3c34c833719c6141431e81ab113e019c5558bdf035e195c0dd9278824301bc54d80090332127c28280ff007a2a2456781bf14ea05240d38ad7024207c419b91ab17be0e1400a81d8824301bc54d803d245a00240cc849f159e2a240a48a2d0d4e069c56b8ae5201622a4555804b01fe06fc53a833d0ad203ac6d08cad1cea0c1409083bb019e053c02c87a11389069e0a4806f153600240cc849f0a0a03fc01e81a703e2071c2f98aaa838f2a240378a9b01fe0cf401e8acf029228b4353804b245a2b740048199093e14146718ae5148e40a4585801924f2230c465857b038722045c88e8f106614720a4c0ff23fe03fc19d803d245a00240cc849f151201bc54d8acf15ca2b5c805869911522aac0e1856901d634bc2f0814883872a2401e8acf15ae1a640048ae52016070c52380ff067601bc54d8199093e14146718a11009202bc28e8891112e1b3459d8b170bb23a7c8de41c381fe0cec01e922d00de2a6c0048199093e14146718a89159e2b940d38ad720161a644548aab0356234448d8bef0bb2109c0ee8301073a1e7c1219004837f00240cc834f0f1506ee2b08ba8833303fc544806f153600f456780690f1200940cc8a47056606ec51690290d4e1e1456e8019119a213c0df85f314220c9464a41bfa022085a0ddc069119e076a0d3ca6f01fd066607f806f14de01a207fc0ff033200f45678a89034e28b407f800914be01bc54d8a110c42291c0488561155640441ea80c115ad069e04881a7037603fc01e806f1536338c2b081bf15721e140ed41bf9422297c55580d900de00245728e8f113e2e04926905c834f06ec07f8a5f00de2b5c03480910ac2069c55541bb81fe06662bd809081ff03fc0df8199042228b20ccc1bf14be00f40378a9b19c62a2456786a703320ac40dd81c3042e1acc70681dd038d085e5678add245a379400c41c7807a2b3c0dd830f056200245728e7d10a6215c5ed8871176e) (ReplayFast.packedGroup 6 0xd7600b878e82cb14140b2416b82d6113a000c00106b905a62f681688977142c39c405f80be133a25cc3ed22f912868488326893f3ddc19844938402245a189c56b062512263619242825f141409741a78d52069a00fc01f0b510976354825c884b000421243fd866a1eca011c02307f910fe011864683ff18440ff40b7887e02da241c54115fd11fe2b9887288e71cdc76b443f8d7a10fa236c3331e79116e2b78fc688af1cd44f6445389ea0c92123c605048d10f622a8cb2887322cc1224437a0da0c1a211cd71064d10664d48306882f0fb468c440982de3dfa1f8c92306790f9e2cf81f687bf1ed41ec41218d9e48d409043d9948e0c8c19341f181d60ce41824005800a07c20dfc005037d0f5e0028d9683b700140ed420b800a082a108c00504210abe00282ae838f00140e343c9800a2b9a09dc005027508ce00282328273001409c40dd800a03721e0c0051b5d0eee0028e7e8773001493043b5800a3cca1d5c00524350ea600290c4874f0014877437d800a356a1bcc0051b950dd6002907286e30014561434d800a3f921a5c00519490d260028ed2868f00146584345800a0d2a1a1c00506990d060028a2a867b00144b2433b800a2b6a19bc00506910cc60028a5c864f00145704325800a2a1a188c00515510bbe002858085cf001454c4253800a2912128c005141d09160028ad4845b00145664223800a1b4a10bc0db074e0bd2109c06d0dda28cc29641ff887a159c2a64027800a009a0f1c0051ef22b520a9c63d0a162ed42188152831304a408b41638f6a2b3a0a9c87105cd051e0028f5f24be2972092c00515522a1c54c8eed1599042e002900e811f00147ec4033800a3f64002878103ee1e6c57082e514220cbc30d80850efe2b5c56e810b0d9e13fc019808f170e393a019c08515ae01cc1e28c110e3a1b3c092800500e604845088ae1065e13fc367878314ea18243c086390c6e157c2b585a10c92051c5558a9b1e6a054c523906b213a055c0e2803282a70acc1b38898828f0f143c08303061205fc113814d09721772092c00515c205b40c590150606088c113822d11820914567401994be1dfc56e8a890d3a1da447e890111f62f6c5c08b1b00320f145c48eb10e3a07747f5401995121a7452f877f15ba19143c18a750c361e040fb8123078615dc39d84f9011e033c3618557159e2a6c00c84050a0a06bc28e90d9148e0284816412397121b4439e800c8243011436783390f0213fc2bc84d7018218e4318848702a612f409185dc811f297c3bf8add0c8a1e0c53a878103ee2844197808f17120f0c1e2857709f2033c3a985570abe1bc454d8a890a0a1a743b488fd11f62f6c86c8c41148e2b3c0e990b2811f28441978a5f0efe2b74322878314ea1e040fb879b1556142c08584ff170e1d6c3a984d718220ab41e28cfd153604840478a4682430ccc2508b4b0a75042e555850b0c8a2a24854869d0ed2240447d8b1b11020944143881900c9021639a8ec08077146428d80ad0c8d00be002896514e62b6c096812905f500b615c8e32804b042c2eb401b913e30f2005c4f1001500463c081f6801702142d2859480131b9c00886e4800b051c0c48121000a002401d8a9100360bbc7ae81250015006e0c480050012006c12980fd064e2a8401782130f0207dc012850b066e1ff2012c189000a002401d8a9104263d7400d812104a603f41a3802d0d6607fa00dc18905de0c445d58c5d03122a8418881211446094c55f801b11ee29fc4ad8217190200b200dc18915422afc1888327004a0c94129812114460cac07e8abd0d3618f400d8a3d000a002401789b5042e058c0ee87710ae2078c53f431183120c420b1cb470682058a192c18905de1e040fb850b0a0a2a845d58a9086230c44548412182420624192803b25122a42192c00503122a84192878103ee142c12980fd064e002401786550ff9094e0028189140e00241988253157e00ec4138a908663062450380090076484454842538312281c0048671031200ec5488575064e00946828b9904a500b60c4814715422afc53f8a3d08621e040fb850b03120c9c0128005001200bc02b91f280170014004802d1a360014004803b0312002c2ef40fb82560d5a005c005001214cc0c4832705de3b8c5d5800b042e0cdc3bf823722dd002e07d83310ab6002c002876d00121b343db8a228663002c5508147800a1edc00440fb8efe0484107800b05ca0c9c01287b71542051c50380fb04a736f451e805710a5051e2ad8327004a0b9407e87030b4232741b6885317822eb40a341a98352094a016c03b005a177a05fc0bf0a690c5e0da82fa84270c5c10943278f060c961098005062f1eb4004431180760482187c2b30256205c880430d804a29ca183c21315c50bee246848907550bde156827a8173080c4838baf01710bce21c8b3685a306ac47e42c789fe157c6fa42c583921f6425242b79036070215ac56f066a0b42157c2e105ba074c834428389fe1eaa103c4930dd907de3968206833313fc360875282932ecc37641238ae61b3c0a4411fa352470205bc7350d5e1a2c21d8261016e2bac0e98d1909de38d205bc1fb1eaa05bc0bc86af0d1610ec7d581f704c22fac0cc8707008a048c20b8d1908da047c87c80b7044e491c03141239f561abc0fd8f5502f205bc1308beb0332))))) (q (q (q (ReplayFast.packedGroup 6 0x19140e3813b061e15c440b900311a22114058886103d607a46548353035e098c36c81c10dea194c00f81170cee10cc0e441c18fe208b20cbc195041e02341738505061a0014129836707920cc41cf823306760cf43388777060e070467c90d9102e400c48d884510c232a41a98263032e1bd405a41c1861a0014129836706620e7c119833b07821b746458353035e49444304195811a0b9c282830d000a094c1b38331073e08cc19d8341004e02441228c8b035e32a4422885d24ae4362048c6451f85009e1a082e70a0a0c341b38331045a0f04320400586620c341cf8233011a0b9c085833b067a1bc404883ab045a0f043bb84cd0dea1bdc1838505102e21c44088861123a214c4618891016a0d943cc85a1129605c41a08315004e25140ee8005035e09bc6a1832509fe1ad43ae40058a0a0b8416d80a1068a147c0028c03076905c617382ad039e31e417083b9191902d61aa8353025604a436c824b022e1e7c2f781c881230c3404682e706761bc40488d4f016a20b41a0409183a60d04186808d05ce0cec04880b5866209143228fc30a0a159a048c1d3021607bc048832505060d1a048c08d03a6042c05a86f10fae1aac22a8090816b1bc42bf409181f21072046c33102160cec19e86f10a2a05c4192840704d60c9c0ca82c3038238043558d4f1c4e124c6f391a9039a0d0418a806d027a02342f382af1ede16341888e5304a21fe406c830d046600fc05a839f012107060ca840702e20c94198810b0de209140e08233105a0d040f381d5039a3cac749825112b60c442ab8d8f0dd9079e416834b070a0e1c4b141c186760654378810b0662101c135832702e20c940e0830d06da20b4198839f048a0d0418a83a70d42079c4298b1f10be406a0e0c245064a0cc44168341062a1a840f38783048a0cc419d830706f20f5c58f419586761bc40858331080e09ac19386f90df6194419e825306ea0f2415887ad060e00443c1830d072a0e7c02b8853093633b40d78d4f048a0e9c647834103d21b0c0b081c104f2018c40f813d0329126e186833d108a21741aa835302521b74126858d093604ea20ac1c1103a1632135c7770b9a41e43be8307099a0c3413585291bba106c1e68155000e122464588c104a60d0412286952149102e32284310195101e0b8810b0de20eac1e0808b8efa0c342668777060e41e42e6833104d6022c294426b8aae15bc188846304a1022e3be85cd0a56028404580c70417017c003408b861a0d941988253079232dc0458571083e211428583ed1602101c188417182161bc42b58589075608b409885cd20f21df427f85290c7614ac0aa830d082a102c0b88313000e16dc0c88a6704d609c412980bb068206b43ae87590d0a082a2c4c047021500d609580348b070fd489f458180720c222bfc6ab111e199a2bece8704a115ee3618c7a8a471e6c1dd44938826199a23fc6b1236111ce07e8147065615241a042f39a5e153c74182f288d71e0c186404f809e348a034c06911210dee125824d027102e619a8d890a96316c0758cb501710d7e3cf8ef71236144442f83550d060d4a1a6c2331df1022e12983310792022a17bc253069a0c7c7608340846f0d4c1ad8369046d0a7e39287270dae165409581290d8908de095829081f71b6407d84de830f0c3415f802e830721bc0c1848d0b21060e43788711bf60afc278400b801602f6100849280171e0c3bb877f0de202040c18f83017a061c005873f06bd002e39f8077002208dc567922d0846308c2398c1115ba25a453a8aab0dee1bd43b48a89158a142c47e88fb176a178c005418781021dfc3bb8183017a3e0c3c18011030e08dc567922d0846308c39a8add14ea2aac51686f70dea0bdc5448bb50ed20b0415f88fd120221bc43f829f001a08146f68da906120cd478d429f8022142c4b48073244e284401f8c65053e045c6088ac50bc636b217bcaab0e6a3e0c00889a1084e1da447d888105063aec562418781021bc40c18f830e6a341c3558efb0cce46a41cb846b1cd102f637883ab0e6a115c68386ab1df6080c33391a907da0bdc225800d1992018c05e89d683071ddc3bf86f1010215dc1e187a3078a060c0c383aa830715dc3d283c50f460f0c3bb877f0de202040c181879c4e3d5468386ab030d060e3788011046e2b3c27b8ec1145a308c1bd88fd17021ee4562805b09f21d64891827104de02847f681830c6e18e42918a9a801721bc44085bd058236b46dd82fb001508062bb873f0402112468a855486bf341c17bc4d91c4e1aac8d486ee8103094c3bb808084af19143908b7282c31b0c15692230eaa05840e882f682c30a6412b4047808e11fc4a7861e808f011c0b0871106bd090e47e824311f515d60f3910512590c565748331062a0d022b9c31106620c341e0850b2005026e0758af1013634ba2b8c2b322a515b635a89fc8ad3080c4fe4567802213341a3454b98b60a6c6c440038cfa0a1c0f680030a9515965ff8f128ac3157c576455da09e15720c1c5051a9505a60c181688ab7180453545418b06186229dc5830f1512662c185dc892f160c24c41f78b06125a09bc13703ed14d62e481f6826b04d40fb44f58bfe07da279c5f903ed13be2e281f689cb170c0fb44d18b8207da267c5bf03ed13363bd81f689931e240fb41538d32054a263c6a10d49) (ReplayFast.packedGroup 6 0x19e4835842b022a0d020a6c64504b20cf40ce81458a0a0e943cf891b10de04bc0c140b5867609143228099060e0f5c085811309ca1734173894b04b201642d085e10c0202d411686f5028a246c0f6879e828b141419e81830339044e04c834681f701dc39b86ab248a1d5c2ce808881ef17ac84240f580ea064c07582c68133042c02c84f900ee001437880110eee135c39d83ab18221d643a981990d561b0c07b806102ee09bc2ae9081089e125c275405982161bc402c86270132173479583470226135a073c6ab11ea353a059c603068d026608580590c4e18942f085a1000a0cec19e86f105ce039c279860317fe181428283071fea0d1c4a585d104b20aa43ac875d0e3a068c14c829d048a1914184830101d6026411686f50165026636186c103e60d0c04c847681cf0164002810b01ce03d43bb84d70e6a0eac10289ec81eb0cec08580590bc203d407382e70622140c31385a1067a1bc4183854102ba148c4a580b504b208b41e086f504f61df418683a505820afc0c1889f12361e7c38e87270e4a1d4c09c86b51b760c92073c10b00b2189c2d080e701eb004427283ba81cf0cec122864505ce0c4428185e1067a1bc400d83070a820f5c8c587530d2a22a419286c1075608b437a86f701671df418683a503063bd200dc33b0c8a0b9c28185e102160cf437887770f06135c1d58327061a1cf437d86f90332060c00d832480b300143788407033602cc05a80fb060e00443c185770f4e1cd439e800d02ee095407a84bd09661c3c664866d0d86114402c83f306120c0401c80e70b6a0d0a07ac407033602cc05a810b01f60c1c0028783002205dc79a833b0aee1e9c39a82450c8a1cf4006830d064e0b9c18885030b420cf4378806303ee04f40a6815701ea3d64128814504a627544eb83e503122244240819507ea1b0485341898b7214220bbc06100ba126207dc407033602cc29180b58ca20b9c18885030b42042c19d833d0f1a1ddc272894b0ba61df41838259061a17ac1d280fb04a60d9c15980b504f604bc36e88b1107e0d4a07dc777060e0b9c18885030676259c0ea81ef11820f5c0f340b3880e0b9c0cd83110a061684085833b067a0eac11683c10eee139437a86f7060e17ac13d877d061a0e940c182b305820afc48d879f0db21c9c392829f115a22c444a883f01660d5c07d81888167140c1b5836902ee10fc14887f90a3e05a4059427b902e22b42c886d71dee07b61d2819d8efa0c320cdc407000a042c378819d07561ddc18381b707ae252c1e0819b0996462c315855f0ea61d64156822283373c4c12282e709ca141411685a1001a0b1c1928699229a27a40d7819b03da0ee464c41ed848a08b4192869912960aa413e8777060e174427282e50cee17642fd84270a9a18ac7fa87590eba0a64111827b041e3b7c1b2838d03da094c18683ad061d06de17384e50a0a252c11685a101e20c941dc8f13036e094400681a30a320aa444b87590eaa21fc27686950d6e35441a041b781e603c419282e70b423c4c265855504a218ac2138519112e21fc0db8341055a30020dbc6a71b550676203800502161bc41a5894b033a06dc35580f10fae11fc6128c1c836f0034079894b0eee1d0c0cc81b70eb218ac26541b784de405c336419d800a042c3bb83070efa0c341d2894b04b20b9c2728505067617443c686510b421bc4039827d055210cc12283d70c8a10bc315855f0ac612143ae832504a21e7c34a86c30bde17c41a0819d11c61c0425484ad036e1462217c77700e610cc122827d060e17444a584e50b423c4c3be830d074a096417385050f1a194419e8df509fe0c94242879f0bde17c40ce88e30e02128c256913f0a320b0415f8897085e0fac09c448585ce247448d889519f2146c12980a108ef001c8e5434b800a042c1a5800d00f20d1a0f9c5b503e60d0a22ac62b0eb10d2e08586f1000a101c22a834b064e01cc0798477090a126425e83470aee19b43338eb11da20162242c18b029a05fc1e2847b8f5a0c1a23bc00501e6101c0858477031605340bf8201068d11de355845506961c3c24c445580c2017424c8011068d101e002810b0de2133c2e685cf0b963cac1d58047080e34c42ab814109961054219c6ab06c110562268bfd210214b40ea87dc80f315dc03c4407808e0c94193833b06220e9c20382b504a61eb418387830aee0c341ca87a700ae058439a88d1068209143508caa880f0c44192832704a20d1c30d87830aee0c343d38735091209141a08645086200fc26380cd0d42015c46b825316be07546b68464874f1c741c283d7060e0e1e2bb87a6870b1f5c1cb8d0686b712ec188434b89a213bc03142db890a139c74842af88f6138c26141d786ba0e5c13a806b03ad07ae27c84e90ea5079e34a86ab0d82091432281c198da0c92002c00503821df419340b1816238620e0c1c10f1a0d1a0e0c7830009065e27f91c0832b1e4c17340b58a0a013c2d78129016a2184456835b0dbe165a05ac5051abe205c32686dd0db613c423b408d90c2247405a4005800a0f24129830d011a0b9c19d819507560c9c1a380110a0a015c42986fb0ca20d9c198839f067a2fe40ee8457048a0e9c32281e921b215c442280b1082a33b20cac4cd061a0014129836707920cc41cf8233011a0b9c19d833d0de214140ca8197048a)) (q (ReplayFast.packedGroup 6 0x2e4c0bc8300808308b401c82450de2042c1d580530f32013c00287770e8603041928699060e0f5c19d864504a602343be810d061a13340208310818313fc3ac875304e21b3c044408d8072001408583ab0eee013c006830707ae1bc4029833b045a1bdc37a8799048a0c941dc869902de0304046877d196d02361388365071a018c04681730316055412882270452392a060c6f1021600e41d580530f320ee40b7822d048a0c9434c8253000a1ddc0278743001a0c1c1eb833b06ca1bdc37a864509ba1d6427e838d061a02340b982b304a208bc118856501820c4406e912e809f00e4002810b07561ddc18383d70de2014c3cc822d048a0cec039804f01320ee40b7813502eb07e4003833309fa3fd4180413583f21bc404c8325026a1ddc183879906ca1bdc37a877d02e7094c1738645061a0acc046825103e2477c188408d84a60c3415983a505ce0cf461c8849011a13320b7c22d048a0d0411180f9071a001c1868e0504a5026603987990eee13fc7fa816f0eb20a7404c416f89fe3fd403987990eee0a3c04cc099099a15042af83090c7603ac7bf41358d361a641a08325055631e2027c00502160eac3bb822d0072091402986f1099a04342a0804f02621a64192410d8f32155c6be852902aa02745fe831309fe11bc8ee409d9afa05542ab855111fe082c6fc404f82160eac3bb8307099a00e41eb833b048a191418885410a1617ac09881c08073013c1d5810d02de0744355826f00c21bc40858005029601cc0d4803900a604d403a86ab0fae12e41f684cb089613fc141809d0ead04d602783ab1a0e1cd41a340fb8e6a11ea04ec07505d21a2404e83bd01f60d8a04ec53b09ea0f9c09a809d02ea0c220b7c6f10216001402783ab021a054439a83ba82db01d407986050aaa12e431a41518d56052c0398ec101121d520a5c1a31d823bec00684f91eea1d5a086c04f23e20eaa07dc173061100e602783ab0de200e46a7406b8d56068c6838efb181237f201cc04f07560014029810b0de21aac3eb803917aa10cc07986050996155408684b880731f5c13a86ab01f601d41748039051a10441f6838500c601ac34787350296292c729853b09ea0f9a01cc2750fae03ec03a80f50d5600e427f8cc90b6e018c0a889d7039a21b463d8569097211c41a1819f023900e603a927f083a00e4086cffd07360ea4169830281f71aac0d18ec11a0e3bec6048397088a32fa07ac6ab008e38042498d4f04ea16dc03185e724fe343434389d703fa022400681a309f21d5a027c00500a6042c37887770f32016402782e70efa133405a80f501f6001c1c7810d09fa017c700811302320b54297840f072e0534199811b01f1053600681a31b51046e35b80731eb602243ac8685035a4a642c0411985be1c1431b8eff0a81044e1c782d302261adc2cd847903b1044e7a28dd281f7042c378804f05ce133400280530f3201643be80b50622142c3bb8307061a0e941b280e10d56322c02381d70fad038612982b306760cf411683c10dea1bdc07040f582161bc402782e7099a0014029879900b21df405a83110a161ddc183830d074a0cec1b2833d116e031c06283cd04a60e4c64582b304b208b41e086f501c3205c04640b58aae1d3c29484cb001a068c2198361040a36a47ca81331bde152c65b404f809e1414266404f80a61bc40858799000a19c4027838b04ea0e3c138830d1916094c11683c107d20d041a48c790d6e08f411f83390091013e28a86f100a6042c3cc8059067600143bb830706ca1e3405a84ff09fa0c94031838d000e04f40a5815102aa0c3412983a5056603840278341063e37ac11686ab19161f5c5258c84809f094c0278cc7049e3b02027c2b3064a0cf4185804e81c3094c1598777060e0e9427e8063027a13fc192878d067a038407a8305061603ec027c33904a202bc61c8e19108a2134257885d17220d4c28e825f080a013a07dc30b04a60c941a0804b068604742b18deb045a1aac82640f584a619c41a481fd05f2292c08d8c8b04a2456c11640e186120c0c10281fd06860034025811d0c5205fa05ac6f100a6042c00280b50eb21d740d18685202a18dc0be8ed4816b1bc408580530f32016400280b505560034070817d02f62dea070c63702da05bc5bd40b58de2042c029879900b200143bb91c101121d2c0398ff5040a02644628fa31b51026631b86311efe0464070405980ee13e439b87590ea609c435b808880a7001408586f10b42016427c8099060e044c2e684e5129617442e982e704b21414029873701f613dc3ac822d07820ee419282ad04e209bc1a080b5062217ac89f8481112221946fd85910efa061a05ac2e70a0a01dc5ff8ce70892125c7ca867b0aaa094473382fd22b60b8c12940538216044c27285cd05ce14144a5833b01320c1c02c84f9098a168400286f1048a0f5c32280b5029a17ac2f8831101ea0c943be830d074a014c1b2838f04e2094c3ae82b319f21a5440b88d110c219dc6d38353085604b41bd40538de2042c00280590226091419d8645016a026418384e50b42252c2e682e707ae05342f5831101ea1df418683250be2141412c878d067a060c1168161068219ec3508251065600fc0b2804f095212b4029846883070c9417384c5067a101434c89e90a3244fc0d7889105660b0459d82530cee) (q (ReplayFast.packedGroup 6 0x1b5407383c1004e1df4186802f048a13942e682e70a0a252c38a85a1000a0cf401c862709fe13e40ae83b9068206dc15683110eaa17ac38e84c11122146201cc6d501ce0f04013877d061a00bc122894b0e2a09642e682e709ca16843ae87530e3a1cdc01c82a917fe06da01cc33d00720c420aec94b0e2a17342d0862709fe13e409a81b70621039e3be830d005e091427285cd05ce14144a587150b420cf4645847f0fae06bc0ea80e70682105c12986270c561534159831f06220e941b385eb0592212417f4027805e09144a587150b9a009c64586ab08fe1f5c0e580e7082e39ca013c77d061a0cc41d98233005e091427285cd05ce14144a587150b421b54002822d0782205c408891d118622440138253071e05c41a08083064a1ad427f80550ea60c4438e8862804f0b9c28282330daa0f044088845102e237c1168331061a001419e82c302e60f246ac80270e3a068c0ae8008804f1c543aa82ad004d05ce34a86b70c2e0d02017c94b0b9a0b9c27285a10c8a1c7c0b984ff005e1df412c833d061a08cc0a285e10bd60c442af84cb1a5e37d2017c94b0e3e191427285cd05ce141412c85a10daa001440b886111be171c3be86d5000a1b94246833d005d05ce38f864509ca17341738505129609642d086d5000a0cf40b9881710c2237c37285c7091a1df4017c30d074a051412685f1005d05f634c8cc082e7252c38a877d064a1c7c32284e50b9a0b9c282894b04b2168436a8005067a0c341198145056617842f5825306220e3c7898c37045a075433687e905c105be192822d0d321c7c36a80050c8a44bc710831107ea42d41dc4135800a0cec192822d05ce0ee45c28082823f12cc24b402f861a0cec00286e704961b9419e8009091600bc1b58dd10271043611d823d0d9e012207bd0dd129d03ce289812d0a41016e2b18bff00b6198a053cbff04d1022619e81c90272029c08b40698e8207ea02dc5631cb5014e2ab835a807317ac0a240358b5e04a403485188037168474284e4800b001408586f100a600e4020801b006a3c4c02d80f70abe01d42bb812301e604342aa407580ea01dc27c873b0c6e1d643a981910d860174044410d8aee2ff42268079061219b43338017044a082207bc4cb252e048c27c857681673c4c02385571646132c6c7854d1e2e113427c863280b700e4378810b000a014c0208067068d00d603380b280371bc4085800500a600e40208067064e0cec1228645067a0c4402d85e100360b9c0238325086203dc18380110f06181c26b850b061a15dc13e873d021a0d0435081350dae1c8408f867d03ba0c240688543113e21bc2c885990b6600d208fc311023e235a09ac3250d4231b4188410d8d8611d207bc0670a45006e378810b000a014c01c804100ce0d1c28a805b00720c44378810b000a014c0208067064e091400885ad0035016e01c831106761bc4085800500a601040338327048a19140868135061a0db43d683070022142c02d81610d8620b4333866904a60fd40d782b321b2224442282cf0592028419082511ede14e4173405b8216001437880530072010403383270676043409a830d0f5a0c1c18880110a160db412286450682016c12982b3063e43643b28845107e0b240d786690d2a1b0419288770e3a1b643d3839d215d016e1a080110622091430d833b01ee023417383250362094406683a700ea13e402d816f0c6d0336195803f0d4210c42858645019a31b446b88d911a617b42f48b5f1062010c125827f054607943f9416f80ba064209ac06702690436033810d061a04d63c18346823f20ec66f410d8622019c19d82450c8a186c1a78395021a0b9c02385491d260c941a0825108621a84239803f068e0044285810f0f4e1c740668c1711ae23642f685e916be20c4252824b04fe0a2a087c57708122db2086c067069e0e5407bc3110a06145419d82450c8a20b41a0808d064a10c435080f709da13e41d380cd07b6235c01f8b5f1076094422f853f066a0fd4068922f1ce903de31b863105de0cd4721810f1ce9023641684ff0d82047a033c33b048a19143bb87990efa0c1c18683d7099a0e94033808d05ce141408683110bd61e7c77b891d0566228412980f71e620c92086c4cd0676091432287990efa1ddc18383d700ce02341738505061a0d94789825101c2043431b84fd000e094c1599092821b1ddc3178f7f081201cc8c580f31a3e1d6476890c281c33c4c2658f7f0c6902363bb83070efa0c341d28245008e02342ab809d1e26363c049408d864a0c442f58b570f3d019e3bb83070efa0c341d284cd048a17843cf891d12362284469808d008e0c9406e806706210376300810c811b13343be830d0eee0c1c3cc82e7038e0acc12980070722259c79884fd01f20c9434a80f7132a0c440ee8bff18b63fd42a38e2280831bc4085800500a600e41d58041009e094c27c8777060e0f5c3cc8365067608b437b86f5048a191419e877d099a0c341d282b301c20d7c282850b0bc20b9c18885570c61013e27c80770f321ddc3be8007071e3fc402780f90112088c26d82af0eb1013e27c807706660c04181808d09ba136c112804e811b0ccc27c822b044207ac027d02d0c6e18c4087870480831bc402983ab02161e6400287770072013c00687430082001c1c784fd0eb21d4c04482390456) (ReplayFast.packedGroup 6 0x28bc801802d11fa211441f81e901c219444b38a4906ce312c08d8c390ae20d4c6e18249056e1fea070d16d15a1037638c8dd2816b1df462a807f004a13343d78a9d14c22b7c53b850506320ae406e8ad10e1a322c3eb80b3035e0fd405a40dd85720c6431f8871005a400c47e80d103ba12c454586b50882154c3028506818332dc38d407f8ef2009403f870d0efa315406080c50f5e18b45568a6115be29dc56c864505723f0c7638871145e284c47e86c30ed21a7422984ff033201142bc82da818b0f244b38314818301fc3be8c550e1a009464586ab0fae06bc1fa84cd014e1ebc54e862d14c22b7c53b82b9016602d65248367189638b4422884d10ba20445c883530c9a192c28c82490b56007a059c96703dd029e18583c91e7a0c5203fc02500fe3f4c3be87af15a218b45308a7715b20c6415c8b5080ff01fc27f80250d6a1df462a87af15a218b45568a6115be29dc31f831905720c747638a2f142615e40228037090e109c21d8f890a02384204eca970c7e2a4a045c87111f901fe266877d08a61ebc6ed81a880bf13c416087e480b3094405783211c59014e1fb848d08521fd2012c77900a61ddc01283710efa13fc03f85cd0ad603046928dc10c7603140848187126624345a6846f0eb9014e3bb837108a61734029870d20f2016419d826b066203d40334059804a0dc43be870d20f232dc1b285cd099a1ebc524843715be03b402c8ad90d3a19145da8aad1afa02840aa82cb091221145808ea101ba02ca02cc3710efa1ebc53b802514921c3483c8c8b0d5603d40d783cd0b4e312c6be8ba70329014e1b8877d0b9a114c01280591fa60274129822d000a0cec183830d048a1a6461883d705660d0402f90790116133443b8053014e0c4202fc5cd004a094c3be830d056608b434c8933099a21dc02983111bba14a40a780c5115618ec31a805f0092005c3a6875117fe476408940a781ba038204ec45300b210f47e9802506e21df42e687af149210dc56f8a7701da0d9c0539079196e13345da8aad1afa155c05081550a520b2c20f83ed108a1f74602809d160203444b88a60814f2b442e686f1099a2ed45568d7d0aae028429482cb07ea42644254059804a0dc43be85cd08a6029c129822d000a0c1c18683c118620acc1d28341026241e40458059099a02d476083110e3a03fa098c6b7060e1df418683a5099a04c42b78557062206dc2f5850b1dee0684099c71d084e1a42098c9330b9a3774294814f115618ec1f687470d15029e1b88131099a41e402c83650b9a00943be84530f5e292421b8ad115be03b4351863f176a2ab42ab80b50a52298402f83f5014e436c65c8e28826324cc378802506e21df422987af149210dc5688adf14ee18fc6188a2f012e13340d48d7d018a017a08dc12b074504666188324822707e411f40c1899a15bc2e6813109fe18ec0c7818d1266150483c807709d2030203fc5cd00cb15ac27f8e230c76053c295405f8b9a00946be855700be0194386879902aa16dc711807f191613e45aa40658aae1734294813307da3672012c77707ba07040c1817f004a1de422984cd02ea001c02f806506760c1c1168113048a1a6402941138382060c01283dd02ea001c032814902fe017c27e8795071e067c266877d0b9a1de402c811905aa0ccc2978dd3081e0e5c08d814c80cb0f740e0818302ea001c27e849d033e05fc3ca839106ca13343be8453004a17343bc811305ca186c1f887af15a2284c53b8adf155a1a8c3b4863f0a1623f448088fb120a2ed42de885f11ba22043ea816903020e84032819c8303142c56f8a13030218dc2f08cdf19b236ec61e842d01a2000456c83571efa13c43f78a2e830306040c883e3202a0a843ac875d0d0a462a0e0c3dd0ad617340ed84ff0e11060e3bb80250ef2044c22981db0efa13340cf81a9036d00961ee85cd030600920dbc331060e09441868463062106a63d78ad114ee2b7c5308aad0d4618fc15c8bb4833f076c1ee855704161d120cec2c106a21bac246848b0ce5066e21685e919bd06565098a6114ee317c5564193896a125a0c1c00707121c5c20d83cb0a5d05d683c80250e2a24cc38980c904360b8484e827682e70cb4517411382e60c2c3bc8193000e0e3c2ea83dd030605fc16f8d7d002a14bc20d84bf096e1ddc0ec81750226013c3a18753046a1d620c1c19305b2031c1ee80070baa159c0b9830b0eee060a0c9c30b05ba03240c3c7bb0215060e27e871300be1c142ab85250c6e046427084c28293042c2e680150292155c188832502fe1de41e0822d07120f3429784bf0eee0c1c266811307ae17ac28582450d3231b20bfc5cd0f6206c42b780150292001a0b9c1db028d00f636a8005067a1b9401e86e682e30b9c28286d5000a0cf440788171dee238445683b70dce00242d7811082bb0cc41a6830c828b009c0b788230bc242f2017c2e70a0a1b541e0822d004e001419e802f048a0f5c07385e1217a00e2073c3a50f3e051448d824911ba171a01cc2e7186e0c92017c2e70daa0f0411680050ce203c41dc802f06820d2435b8cd504a2012428c8897162e197c0d7824106160ccc12982b306ce02bc70c402f87720c9417386d5045a001401c40278daa00142d084e50b9a0b9c282802f048a039c11680270d6e1ad41a08325077200e661a8082804f)))) (q (q (ReplayFast.packedGroup 6 0xc8c02c800f14f22a4c54d809d14ca1a8c1598057176a214c546904f0c06158c5c48a4f0a9e0e7429e400f80aa014c02c808106461e0c3bf80110a0a1ed40038acf245a29d40078a8880b31cd43bf86b50af213fc248875b0ea6135c13989430c6101560038053002202043bf878300aa0c9c1738251000a0c342d680af06e624ac3c84055800e014c88480110a0a1e0c3bf80810f6a001c567922d142229d419480af05660b32029c007068d00f67a58fd315e500d62828158800717b4001402f8a0a33a2015c39f056214145f1885f10de34b4672887119520d4c175825b0dc6092c0148458804f181c26b85771dbd009650c865a800f1ddc0038370803f1cc44f6401b89aa099a003c77900360c1c19d8027000a0094173833d00561df41868007048a0f5c266801f0bc217ac18890bd064a00bc116870d00cd00be28286450d3205f42028c370cb20b042d7806f1185007e282833b0c8a0e94002833d01ce3bdc3cf85af057e0b0448d88dd0079001e00d877d061a0c1c19d8027004a0b9c01584cd0a0a001c16180c1003e00bc116870d19161f5c035879904ea05b40c58392805f03c4192836705660154202834119aa016200fc01b06ce0acc01282e70a0a0c1c1d2802700560c442f5802f045a1c3464587d70f3209d41fa81510e3a05c43cf864d0c96247448d889510be21bc28e8353025e092400f402f85660c1c1d2863f00aa490477b81330681001e3be84cd00360c3419d8005004a0b9c183833d0056186c12980b3045a3a041a0800701e202e40178325076a09442d785ab0d4e020c46588cd16be3b0c446815b06d209240dc82a504c9001e00d802b04a63a041a080b3045a0f0401282e70efa1334282830d060e0cec0138005067a0c442f5807b0f32001c07c86950d6a0c941da8cc101062cbc01a82bf0582230c465806f1102014c39287271d1e062421287f680f717ac7408341016608b41e0802505ce14141d2833b000a186c4998795027a3724128807b10f6227c48d8ce10bea1e7c21384df0e3a222c4d0868b064a0ed409a86950b563b0a03dc3410a0a2f6c46e887101060afc1608325007a13fc35a871d11d9015631f83e880371de401287af153a006c38684cd0a0a1df453b8adf0056015421b80ed14920d9c03d8ad90c8a23bc0ac88110ae223f4517884501421da43618c7b1896463c34e81af06722a2c33784ff033210342bc80450f7a0b6a03dc7af00361df453b805514920d9c0768437004a2a7438684cd0a0a00ac64586ab0fae06bc1fa8c4b1c5a21345f180af172223f450985190ed227242d08a2f0f321aa413a81971515015601287af153a006c38684cd0a0a1df453b8adf12da00ac059896700fa2b640b98a2f0d2a1b04322876902b22a2c47e890111f6240c1608b81176e21fc58d888100762ab402a8a13007e013c0b282a518d6069c0d782630cda090c1fa867508c901562b1807a809f141401f816500aa097428c8e77094e013a02ac40107ee013e0c481168077095c32285050862014c842892d0bda045200dc7af15a2006c56c869715be18fc0128a9d0056186c3be8097099a141401d916d02e60cbc1968a1309060ff45568a8b00aa10c443d889f11a2025406581a1050e2d4c0b382c4807700943d78a9d15be2b4400d8ad90efa025c266850514ee1a5c31f896d005623f448088fb12062f6c5c0886f10e22c6c2de82c100aa13fc03f804f145e23cc7df80b5155a157c03d84cb1bea284c06786010076168404c40b591e61a5c10685050c7e026c32e851d0a32050c31f802105f610d43fa409b87fe10fc17584f10b5e00a46fd404f89fe00ac3678c7914ce1d4c149894b009e1d0a03fc63f0de21e5403f865b0fde06bc8358a2e80ab2e045ed8025153a13342828ad115b21a5c0158a8b224a31040d585190de20ccc2d0879900aa001a04bca770d2e18fc4b6843701da29248b688fd17b62f8c4388517041a1c2c6ac8461022d006e3d78adf15a218fc0128a9d12da00ac30d8097083205cc517876911fa240447d8bdb17022f8c43f820d0efa29dc3f788f91492133428280df0b7a0b0403f801b151644940d58519066a16bc509815b1d89006e27f86b50eba03e46e9800722461e64050801a80ff1bc44998659027a10fa03ec9670e1a037203dcd89066a026a02ac22301f100ae3bc807f06620de401282e7060e0cf4002833b00561c343be80c5061a08cc266850500aa09141eb86450122057409d8817068217c442288df105a00246ac825280ab0094173870d004e1334282879906ca1df4186833d191602cc0d7825300f6211442e886521b2046c66283530c9a192c09682490dc619842f78458805701fc19d8331004a0b9c18383c1005609141eb877d061a08cc02a8311099a14140e3891b02890156119830d004e0cc4281821502ba05bc12885e109fe4952015c07f07820c1c19d8379004a0b9c3be830d046602d418884cd07820cec1738505102e237c40888c310e2246c116800506620cf402a83251982020c34a834117aa32e4006824704a2051c03e89e5005502d611985030eca20e441f883d099a140c119830d067a17ac0ae812f0e4a1c9c11b82490dc204442cc85af025604fa03fc77900fe14cc012877d18aa02d426687af153a298456f8a7715b20c6428282b90122191447788110eca) (q (ReplayFast.packedGroup 6 0x15c1cf85ad10a62eec47582e6800f014c008800d0216001c03387350d56115c68381dd084e01ec3da80c50a1600ac0708099014603aa015c0530102042c00380670f6a1e0c05483670efe03b406280f1001a115c0ee8011008201cc06f80eb026a03d4490802b10a5026639a808513f20d0c0b583c5037501ee39a828309fe02dc2488c1080e71cd468386ab054e27e4141816b23f215da020c0530f0603043bf800d00e6003c19b804080cf001c029810b01021dfc008800d0f6a0314076809901ba142c32288ef013a204442980cb108a13fc02380df02b202c45c384d700ce03840198c3907a2044a033c0470d8213fc2bc8045181618c427d818f027d003e176800f02c23caa003c0530216020400687830f6a02640548367000e1cd4355845717aa2e240ee8be70402091c0bc80f501c22e8c429917301bd001e02980810f6a042c3c180a906ce02643bf80ed0c06004400680dd0c8a01ec06f850500ce43642b88be1108a02bc06582c901c21b0485e8c0b035e001c0c780aa80f71ed406e805302161e0c054877f01da180c00680471746155c0a0854d0196034407590e5084e1a742ba8b5500f602c2071c0530c0600340238bcc8177014c0068047028102ae4a78ceb00c5028e7318110813b1a745da408981ce1e44485885d122623841868331067a09143228893027608442898511075e108412683590b1e1ba2025c1230aae132a020c261009602240c680408113380435581a30ade3a740c7894f1182018c137875480e71aac130856f05da124c6a7835d01c6052c05d818d1f31010603982610d56012c02088f1209901062b786ab118201040bd845a80ff23c4596406b84a601ac186405b8c0a01cc3558d730ac60634074805b1f5e012c08e89c502ae18d2020c6ab008218d203dc00f0b96173c2444043808600fc0f282810cfd01ae173857d01cd01062e788c0801f0bb42bd89ca801b01fc116825301ce042c029877f078201040068783061a015c429800f06820a0c08c400f8f060c340428331013a323a006c07f01ce0dd4029877f00820cec129807d02160044116833d001e0914051834100f61a5434c832509fe15ac5c384d70c6218e467e85a104b20ab43ad8c0d0e3a0034035818d04a101ee03f805308d601fc073837500a61dfc02083c104a601f4008822d0216003c02b885301120cc44b8839f01a22e8c18880ef0a16094403d8e210ae215bc48583f5014214c42d08790811301fc073825300ae2344116805302161dfc1e08041048a028c1a08375067601f4008800f01560c9412b81410622142c218807b1c4215c43b28d77050e242c25583f9107e06f40da811b011105062ab86030aba050469884d916a902ae3bf80410022039c36784ff0ad62e542ae84d7062218c428585a100f6242c3c840a380fa039c1df837308d501ae3c8806b1222244c05180ab1092238416483171651033e30e80ce800f001c0bb4121800e048209fc007093104f600383de826b001c7e84033800e00ca00cc007003104ce00390a88263001c79b412f800e3ee2096c00719c5045e003922c8227001c81a4111800e1282084c00721e904060038ebe81ff001c82840f9800e3ff207ac007190d03c6003896881db001c56e40eb800e297a073c007064d03860038a1081bf001c54d40dd800e2b5a065c007151103160038aaa8183001c1ca40b9800e0e62059c007159d02c60038a2c8153001c53a407f800e058c03f810a8133001c15987c280ff1ed403f408f8aee13e42ae407f800e014c3bf800f00fe0204047869715ba02a404c86030aae2e8c3c1854d01a229d421382b306ce02c442988d10c2a2f0c52f81dd099607c416380188163155c5ed8be305960284591852d0bce172c1fa83ed055a260420f86f118f10266003863d00222aac28580988153001c3bf8add12d218f434b80810022186c51680a90ec6142c2888aab052e180c3c1854d14ea109c69a88f906ce3acc46888450dea1bdc5f7885d034a13c436c8358815318f4040809980ce45b2047c00703c501fe0038163000e01fc3bf834680ff001c04787b5000e014c9168099000e00440078783238e1adc042807f1dd6142c4388853190e02760ee8bc48133001c91680530102003c2118007145a00443c18a7505660a0c47c8a89108a2f8c5da8b0111fa2aac6248ba3142203440758615093d025e1598b6a80cf001c03340838c062bf203fc0070c361cd455582971712156c5d185f7164d01ee1e0807d1021003e003800f011d01ae1658be90f21003e035822d001e0914173807b064a014c003832700221dfc28285ad000a30da03dc00700d608b400782450c7a0b9c129832700a600443bf85ad000a01f403d83c90f060c341b9848f0f2202bc4888251209e0df203dc0070efe01f40028327002216b428284ff048a18f403d8083015e01fc12886950d3615e41a080450b06121a041c00700fa00442828681064d01fe0088505048a18f40548de5020101f6159846a80f70e0c2dd80b080d701ac003910880d7001c0b187b5000e003c56b8697000e014c02a877f001e3f4c008850501021da4033c8fb21b21f0a02ac00707b1003e0038055001e0c9c12982e700ce00443bf878300b216b42828005061a0ee41b98b490f21019e00383bb001f001c02a8053002202043bf87830e6a) (ReplayFast.packedGroup 6 0x27e40b583c505f206ea000c00f000e1dfc07680110a161e6c07886710166045c3518bb50ed20b0415c82bf11fa23ec48180eb17b6217c46e8881100e002c042865b188219640cd80b1035e06e406f840307f21ec4278802108ba03841b5818511ce00fc022810500020d5a027c77f0022142c085807b0506016408b802b01c20234075404d800e014c00c877f0f6a02a439a8b8d0196042c01d8b89009e115c355804d1a0e0a6c1e7807100fd013e01d80eb0572004405981170d461da447e88fb10e22c04282861511d6037a026c0070e6a1aac1e78d071c4e074c8e38069129e199405f8f80808b0d44373828909a61cba021c007003e1aac0198e0100c6032429a852f082600f410189d518563d6c2da4041801e001c378800b1c4e070a01ec137013e12541f391ed1d4e05ec901401f8d5600cc1b78295003d00ee39a8126806b16cc02a4033a352001a015c00703fa0ccc2b6401b825216bc1b58eb48033014c008877f0f6a037405480ed0c8a042c30d801901621a7c01980e10076006c065802b006a040408488571636015a01ac0e1019600fc06e869f0c361dfc07680110096031409980cd0e3a1c8c390803510f212940b488a7103100d600880c50a16037409980e101961a7c3bf80ed0c8a2cec440867d01fe22f40ee81e10bc20344212830907ca15dc22784f909d6047c0c98074805700fc34f864501e2037c624850511fa240447d8b8111ba2edc43f8b1b009e095c0268249054a00ac2e381a70dd219d42468467031231c200dc0e101621a7c3bf80ed0c8a03c4008879b09fe01f43608047018a18b401a801b0ed20afc16080eb120223ec4828b1b110205a47df847d0cfa19dc29f81dd0e3a034418483c31f1900ee3da803301c2037400c80b10d3e042c30d80530efe03b432280a901e20044059803b0196312447e890111f624145c08bb710fe2c6c3f78b0104ae013c08080df009603140998169008500ee05980e101ba02c434f877f01da191407880110f3613fc03e80c50a16006c01e916d01d60afc16088fd120223ec481890517b62e044378b1b110205a47df806b08fa037c5e1853f19be15ac0ee80d10bc20c241e28df480671ed400c80b100a6042c06e877f01da191405480110066010401d80eb02120ae403380348077001c065869f01e2004415a904f01be031401a87690582240447d89031636220401d40418152011c01880df01d614147e140338f6a037400c80b10d3e042c029877f01da19140548011006603ac0808fc310ae14142858b1b01be03140208066806702cc34f877f01da03c4008805b209e037c062916d006a23f44808903057e0b045ed8b8110de2c6c035401982161ed406e80530efe03b432280a90022011400c86c3011203ac09a82b90066032c34e808b01022ed406240818c064394040408b81be024c3b4403381c2004403e80ef01890066070877f01da03c400880b30d2e00cc03e801901960ae41cf876911fa240447d88ef1a5a2c6c580851304ae023a019c0b30d2e03843bf80ed0c8a03c43cd80c50066006c0754045800e1ed406e80530efe03b43228011067e022c45781d30d8617f404480cb01860b8c46080df01d604bc022408b82161ed406e80530efe03b432280a9002202cc04b80eb057200dc0658153018a019c06f80458a0a022c5f04037800e0cfc27f86cf0af200dc0228b87090e0fb447484d719fa33ea04bc00701661a5c19f877f01da1914008805b209e0ff406f802f019604b41688be08127141462c408f857231bc17880d501b500d601a80de811b036401640898d8611b4003404b811e012a040c0070aae15343f3894f1f4101f630180730ac101e67da80068063001c2bc84ff0d820cd40468cc9235203dc7128031026218ea039c2c70abe132a035cfbf0169019e003805b0ade180c6ef854d21ca2ff2020c00709fe031c7d685590bce01040288ff480b7001c06387b1036209d47b740578c06155c5d1854d0082024c0bc84430a6e01e4067405586ee1e42020c6030aae2e24653854c80570a94131821e80370ae406c876911fa240447d887116362c04440850f0a1a2c547448285076207a406d847d0cee26c4390801a801f0b0c003400d9022242a003c007001e015400680fb05ed003e00383c900a600443bf80810f06042c02a832308720c7c1ba80c1067a01f419d8005061a0d04190864500ae09444688121209e0c9418884310a16436440b880f1186242c43088df037e1e4408d83d3001e16cc0798097045a00242c386e107f20faa006c13d000f014c040800d000e039c01587350d56115c68381dd0082042c3c1807b061a015c4298c8f066201cc04c4041801a00ac35580530e6a001c0088bd50082042c3c18b8900d62c9c0bc8ba28083003401586ab17aa014c39a8d0701ca042c5d18b8900b62c9a015c00701ce0dd4029877f000a0cec040807d067a004400682450c8a00ac188850b1022205c485884511be06fc3c882c90596224c08585a10b6216cc0508047064a10c4295856f0816068412880d70b0a1b94374872304b61b12015c0530efe001c19d80e706ea0014040807d002200ac08586030f06010404490e50b5a038c173404180a60044003802b02161e0c05d806a8057014c00380e706ea1dfc002833b010201f4008810b0f06413c18683310112))) (q (ReplayFast.packedGroup 6 0x1a4c6d482f918210066029810b000e021414187830e6a01b4059801901623cb4054805108a9006603080f903b201d2007c053017a001a004c0530f06000404b83f100a61dfc1e08005002208b4003830d06da042c02c805b064a0cc4119839f00120d0418a86a7001e0c442b9850b03be35dc40b8e210372218448884ab07f213c41aa400f8ade180c007808d0a9a172c94340098ade001c02980590e6a01e435b91c70166190c29640078002091402980110efe0cec002800906220064003825108d6025c1f8800105ce16b4285864506da06fc24789111226242c48a80ad014a2254450881711c201bc0b48b53057e1c8c1fd81390492123437440078002014c00880090622142c122877f0676006c1988007068202442354007805e001a00dc001012e03f400c82e7000e014c00880090622142c08582450efe0cec32280050f060224186803106820db419286a1037e24445d68095102d006600080190662042c0038047064a014c00880090622142c122877f0676191400d8251028e03641ea802d0682009c18640198002025c0858053000e02241a0877f0676016c1288011048a011c19280090622186c3c1830d019a131c5d687230e4200fc350836d0a16191400288ef0f220b0415f85a100320fd4297807f129e19b405d80b500d639d403684fd0e0a3c64304863680330004218850b08ca21e4441888102d230f409c85851019001e04b800107e2014c00880090622142c08582450efe0cec3228005045a001c17385ad024a006401b8251003a0cc40a380d900460af415d80391222225442a88a10a8a14646098d5d16a600a41ff8216807300041f8809705ce16b428581bf06fe0e041e882fb087e371c44888db16022204594915905e9008e000809705ce0c441be80ef12220f440df401d8002025c029810b000e00243bf8005048a004417385ad024a0c4411680190d9e13fc5ca84d70f060134186836d091e028404e807100d204c486380b88033000400882e7048a0cec002834108d6025c1f8869b0b5a142c322836d0f222444489890b118e234c40b87ef10ca16f44c0820d1f7e0b0404d40078002014c0038331048a1dfc19d864500220024188850b0036051c12880d9005a11aa003c0970002006c128822d00a6004400483110a16042c30d82450efe0cec32280050f060c341b680190f222444489890b122a2eb446388d3102e23842de81690582224c00383410d361fbc26389811f7e0c941fa82910ad614b401180a1025206143f64007812e0004029877f000a0044122833b0f060c341b680190f22244c4708893003609440048311122a05a4116850b121616f448888d305ca042c10780071e56172c03482ad011e31e419286990862086200cc001012e014c3bf8783061a042c00d8251045a004400483110a16186c002833b048a16842d985b1000e0d0434d8019064a131c5ed88ef13ba260416083f900410066032810a800f0004029877f0f060c34172801b04a20024188810b000a0cec0088245041e01340038019064a012400e81af013e02740aa810f0e0a02e43d386370e92028a00ec001012e10c411686990a1619144ee8d771186233415f8b3b02d2095c10c401b8002025c029801100120c44285810b048a1dfc19d8645000a016c3c1813b061a242c1b687910b420262004c001012e014c08582450efe0cec32280050022180c3c1830d06da00e400e82e7037e14142d689111226242c48a8895100620ac470886502760224827807306820944192848f1b8e0cac01f86a10036021c05283f7001204ac0af859280130fc444986450012045439187a90439007601c805302161e0c3018047009e155c00e804b00ba1c442a690e5082900e604b800100a6042c3c1830d06da180c122877f067619140028011045a015c17381bf0a0a16b4485813b209e01cc01c40578002014c0858783061a09143bf833b0c8a2e8c068801d00fa0c9402586990662051c02b8b1d0c290076029810b0c06155c057801d0f0601e4123806703fe0bcc0498be7024500e60008038812f0004073405580fe253c055404f8aae02bc027402780aa1b0c05b8279129e01fc04b4007804e001a05dd22f000d02de4168006816b111c003400f9f5a001a005c00f001502ce1098006802b005400340b18436001a036c06d000d02be3f380068157379c00340a9a246001a028c051000d028e4748006813f41ac003409da05a001a04cce93000d025e80f80068127415c003408f9ec2001a046cddf000d022e58780068103241c003407f8192001a03cc0c7000d01d6170800680e30b74003406b85ae001a034c1cf000d01560e98006809b0ccc003400180021e0c029402f800e0cfc03c4003800e133c74940018f6a000c000832f01c1000e00185270001000e0018001061601e2001c0010a4e000400187b50099000e003810b09060f1c02a8053002200bc172820f01fa0004185877f010a3f4c91d87b50166037c06580c501ba04b421881ab113e234407f819b000614fa02ac10b0242014a027c5571c0d013618c80ea8033001c1e3856b040e1f9c0fa81c506260ab40864001800e014c00887b5009a0314285801901521cd402780cb0216000422b86ab1a0e0774213804501d603d442c883b19be1f2c2f080e121ca1e9c90f844b002e3e1a022c735010a) (q (ReplayFast.packedGroup 4 0x400182e70ace16b4004800b0772371c44a8911037e0db423580528017001c01580530506042a004c0070016014a001c001000e002435582611c0200cc02a80630216013c79583110006142c029873508ae1e0c683830d008a0cc47b780af0a5e094443484b90bc24392001c009000e1aac019810b1e56013c700806300aa0984001800f002214bc209803d01160fbc1a24011800e00243c3801e801f001c00482610992010a004c001000e0024128805300221cd43bf83c1001e0cc400a91c706820c6c0858783061a08cc1cf80ef06222e8c5c4817900250056000800f0662014c3bf83c1000e1cd4008800904a2051c0858783061a08cc1cf80ef0622020c2ab8ba31712247c059400f80a61dfc00387350f06003c00c8017040624bc4dc8f71089601dc00a81ad04aa09b480e40198002025c0298011001e0c44285877f0f060c34004836d0782001419d8251045a001c085808506820a0c1958325007e1a9c00c83e50036028400e80d3004600943c88911118e200c6338107030a0082012c0970b6616c40104023812e0cac4ee802511960f844f0401b8032014c0858007010a1cd400d8f2b015201443ac862709f20e1a00ec09707e21a9c01f832b0206200440287ff17b62eb43f7865b18ce00d40d9805f0041006e040852f07da) (ReplayFast.packedGroup 2 0x25c00080070006001435580530082115c3c181dd061a0db40df891110aa002419880a7191d002600380530e6a0014683810b00f6115c355803b0089001604b800100060b9c2b385050012014c3bf8783000a0f04186823306da00340df4009812e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458784 : (runProg 6 (evenMask 217) (s2458784,get4 s2458784 0) p2458784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458784 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z937,Z4021,Z937,Z937⟩,Z1704,Z2413⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3658,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1120 7),Z4106,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1848,(R Z2620 u59 59)⟩,⟨⟨(R Z550 u44 44),Z3862,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1370 u89 89) u123 123),Z2059,(R Z2779 u56 56)⟩,⟨⟨Z739,Z3948,Z739,Z739⟩,(R u32 Z1497 32),Z2273,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3498,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z978,Z4039,Z978,Z978⟩,Z1743,Z2450⟩,⟨⟨Z421,Z3719,Z421,Z421⟩,⟨Z1163,Z4124,Z1163,Z1163⟩,(R u6 Z1914 6),Z2657⟩,⟨⟨Z577,Z3885,Z577,Z577⟩,(R u32 Z1387 32),(R (R Z2143 u44 44) u58 58),Z2818⟩,⟨⟨(R u1 Z809 1),Z3966,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1536 32),Z2329,(R u125 Z3251 125)⟩⟩,⟨⟨⟨Z162,Z3545,Z162,Z162⟩,⟨Z1001,Z4057,Z1001,Z1001⟩,Z1780,(R u57 Z2496 57)⟩,⟨⟨Z457,Z3774,Z457,Z457⟩,⟨(R u57 Z1235 57),Z4142,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),(R u120 Z2685 120)⟩,⟨⟨(R u6 Z642 6),Z3911,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1416,(R (R Z2195 u44 44) u59 59),Z2850⟩,⟨⟨Z868,Z3984,Z868,Z868⟩,Z1576,Z2357,Z3320⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3593,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4076,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1821 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z496,Z3806,Z496,Z496⟩,⟨(R (R Z1320 u89 89) u122 122),Z4165,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1999 71),Z2716⟩,⟨⟨(R u7 Z697 7),Z3929,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u125 Z1470 125),Z2255,(R u57 Z2927 57)⟩,⟨⟨Z902,Z4002,Z902,Z902⟩,(R u64 (R u32 Z1607 32) 64),Z2382,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z947,Z4025,Z947,Z947⟩,Z1716,Z2418⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3682,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),Z4111,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1860,Z2639⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2074 57),Z2785⟩,⟨⟨Z761,Z3952,Z761,Z761⟩,Z1514,Z2285,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3509,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z983,Z4043,Z983,Z983⟩,Z1748,Z2466⟩,⟨⟨Z431,Z3733,Z431,Z431⟩,⟨(R u120 Z1193 120),Z4129,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1921 6),Z2667⟩,⟨⟨Z590,Z3899,Z590,Z590⟩,Z1391,(R (R Z2164 u105 105) u122 122),Z2823⟩,⟨⟨(R u65 Z824 65),Z3970,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1540 32),Z2333,(R u64 Z3265 64)⟩⟩,⟨⟨⟨Z189,Z3566,Z189,Z189⟩,⟨Z1013,Z4062,Z1013,Z1013⟩,Z1789,(R u57 Z2503 57)⟩,⟨⟨Z466,Z3780,Z466,Z466⟩,⟨(R Z1291 u58 58),Z4147,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1965 7),Z2689⟩,⟨⟨(R u70 Z664 70),Z3917,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1423 u96 96),Z2205,(R u120 Z2891 120)⟩,⟨⟨Z876,Z3988,Z876,Z876⟩,(R Z1582 u96 96),Z2362,Z3327⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3615,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1825 u44 44),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z507,Z3825,Z507,Z507⟩,Z1334,(R u71 Z2004 71),(R Z2725 u61 61)⟩,⟨⟨Z709,Z3935,Z709,Z709⟩,(R u32 Z1483 32),Z2259,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z913,Z4006,Z913,Z913⟩,(R u1 Z1653 1),Z2393,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3467,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z954,Z4030,Z954,Z954⟩,Z1725,Z2425⟩,⟨⟨(R u1 Z376 1),Z3707,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),(R Z2645 u123 123)⟩,⟨⟨Z564,Z3876,Z564,Z564⟩,Z1378,(R u57 Z2081 57),(R u120 Z2792 120)⟩,⟨⟨(R Z786 u96 96),Z3958,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1526,(R Z2297 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3515,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,Z4048,Z987,Z987⟩,Z1754,(R Z2482 u128 128)⟩,⟨⟨Z440,Z3741,Z440,Z440⟩,⟨(R u57 Z1220 57),Z4133,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨Z607,Z3903,Z607,Z607⟩,Z1395,(R Z2169 u122 122),(R u120 Z2833 120)⟩,⟨⟨Z847,Z3976,Z847,Z847⟩,Z1546,Z2337,(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3572,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z4067,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1797,Z2541⟩,⟨⟨Z474,Z3786,Z474,Z474⟩,⟨(R Z1295 u58 58),Z4152,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1976 7),Z2693⟩,⟨⟨(R u70 Z673 70),Z3921,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1439,(R (R Z2220 u105 105) u123 123),(R u120 Z2901 120)⟩,⟨⟨Z884,Z3994,Z884,Z884⟩,(R u64 (R u32 Z1591 32) 64),Z2369,Z3335⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3623,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1097 70),Z4085,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1829,Z2594⟩,⟨⟨Z516,Z3837,Z516,Z516⟩,(R Z1345 u59 59),Z2022,Z2753⟩,⟨⟨(R u71 Z721 71),Z3940,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2263,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z924,Z4012,Z924,Z924⟩,(R u65 Z1679 65),Z2398,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z973,Z4034,Z973,Z973⟩,Z1733,Z2434⟩,⟨⟨(R u65 Z396 65),Z3713,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4120,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1903 u69 69),Z2650⟩,⟨⟨Z572,Z3881,Z572,Z572⟩,(R u32 Z1382 32),(R (R Z2138 u44 44) u58 58),Z2797⟩,⟨⟨(R u1 Z798 1),Z3962,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1531 u96 96),(R Z2302 u61 61),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3531,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z995,Z4053,Z995,Z995⟩,Z1774,(R Z2486 u128 128)⟩,⟨⟨Z450,Z3759,Z450,Z450⟩,⟨(R u57 Z1229 57),Z4138,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1946 70),Z2681⟩,⟨⟨(R Z627 u69 69),Z3907,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R (R Z2191 u44 44) u59 59),(R u120 Z2839 120)⟩,⟨⟨Z858,Z3980,Z858,Z858⟩,Z1553,Z2346,(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3578,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4071,Z1057,Z1057⟩,Z1802,(R Z2562 u58 58)⟩,⟨⟨Z484,Z3792,Z484,Z484⟩,⟨Z1312,Z4157,Z1312,Z1312⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨(R u70 Z679 70),Z3925,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u61 61),Z2251,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z894,Z3998,Z894,Z894⟩,(R u64 (R u32 Z1597 32) 64),Z2377,Z3351⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3652,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1103 70),Z4102,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1836,(R Z2616 u59 59)⟩,⟨⟨Z524,Z3854,Z524,Z524⟩,Z1353,(R u120 Z2045 120),Z2761⟩,⟨⟨(R u71 Z729 71),Z3944,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1492 32),Z2267,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z929,Z4016,Z929,Z929⟩,Z1696,Z2409,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3434,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,Z4022,Z939,Z939⟩,Z1705,Z2414⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3660,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1122 7),Z4107,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1849,Z2626⟩,⟨⟨(R Z551 u44 44),Z3863,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2067 57),(R u120 Z2780 120)⟩,⟨⟨(R u32 Z745 32),Z3949,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1500,Z2276,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3500,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z979,Z4040,Z979,Z979⟩,Z1744,(R Z2457 u44 44)⟩,⟨⟨Z424,Z3721,Z424,Z424⟩,⟨(R u32 Z1168 32),Z4125,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1915 6),Z2661⟩,⟨⟨Z578,Z3895,Z578,Z578⟩,(R u32 Z1388 32),Z2156,Z2819⟩,⟨⟨(R u1 Z811 1),Z3967,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1537 32),Z2330,(R u125 Z3252 125)⟩⟩,⟨⟨⟨Z163,Z3546,Z163,Z163⟩,⟨Z1002,Z4058,Z1002,Z1002⟩,Z1783,(R u57 Z2497 57)⟩,⟨⟨Z459,Z3775,Z459,Z459⟩,⟨Z1269,Z4144,Z1269,Z1269⟩,Z1952,(R u120 Z2686 120)⟩,⟨⟨(R u6 Z651 6),Z3912,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,(R Z2196 u59 59),Z2858⟩,⟨⟨Z872,Z3985,Z872,Z872⟩,Z1578,Z2358,Z3321⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3595,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1076 6),Z4078,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1822,Z2583⟩,⟨⟨Z503,Z3817,Z503,Z503⟩,⟨(R Z1321 u122 122),Z4166,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2000 71),Z2719⟩,⟨⟨(R u7 Z700 7),Z3930,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1475 u89 89),Z2256,(R u57 Z2928 57)⟩,⟨⟨Z903,Z4003,Z903,Z903⟩,(R u32 Z1608 32),Z2383,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z949,Z4026,Z949,Z949⟩,Z1721,Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3689,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1132,Z4112,Z1132,Z1132⟩,Z1866,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z556,Z3873,Z556,Z556⟩,Z1375,(R u57 Z2076 57),Z2786⟩,⟨⟨Z769,Z3955,Z769,Z769⟩,Z1516,Z2287,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3510,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z984,Z4045,Z984,Z984⟩,Z1749,Z2472⟩,⟨⟨Z433,Z3735,Z433,Z433⟩,⟨(R u120 Z1196 120),Z4130,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1923 6),(R u120 Z2674 120)⟩,⟨⟨Z596,Z3900,Z596,Z596⟩,(R u32 Z1392 32),(R (R Z2166 u105 105) u122 122),Z2824⟩,⟨⟨(R u65 Z830 65),Z3973,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1541 32),Z2334,(R u64 Z3267 64)⟩⟩,⟨⟨⟨Z190,Z3568,Z190,Z190⟩,⟨Z1019,Z4063,Z1019,Z1019⟩,Z1794,(R u57 Z2505 57)⟩,⟨⟨Z468,Z3782,Z468,Z468⟩,⟨(R Z1292 u58 58),Z4148,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1967 7),(R u120 Z2690 120)⟩,⟨⟨(R u70 Z667 70),Z3918,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1426 u96 96),Z2214,(R u120 Z2892 120)⟩,⟨⟨Z878,Z3991,Z878,Z878⟩,(R Z1583 u96 96),Z2366,Z3328⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3616,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),Z4082,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1826,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z510,Z3830,Z510,Z510⟩,Z1336,Z2005,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3936,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1484 32),Z2260,Z3098⟩,⟨⟨Z916,Z4009,Z916,Z916⟩,Z1661,Z2394,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z955,Z4031,Z955,Z955⟩,Z1727,Z2427⟩,⟨⟨(R u1 Z379 1),Z3708,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1900 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z565,Z3877,Z565,Z565⟩,Z1379,(R u57 Z2083 57),(R u120 Z2793 120)⟩,⟨⟨(R Z789 u96 96),Z3959,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1528 u96 96),(R Z2299 u61 61),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3517,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,Z4049,Z988,Z988⟩,Z1758,Z2483⟩,⟨⟨Z442,Z3749,Z442,Z442⟩,⟨(R u57 Z1223 57),Z4134,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),(R u120 Z2678 120)⟩,⟨⟨Z609,Z3904,Z609,Z609⟩,Z1403,Z2170,(R u120 Z2834 120)⟩,⟨⟨Z849,Z3977,Z849,Z849⟩,Z1547,Z2339,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3574,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z4068,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1798,Z2554⟩,⟨⟨Z478,Z3787,Z478,Z478⟩,⟨Z1306,Z4153,Z1306,Z1306⟩,(R u7 Z1977 7),Z2697⟩,⟨⟨(R u70 Z674 70),Z3922,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1450 u61 61),(R Z2221 u123 123),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z886,Z3995,Z886,Z886⟩,(R u64 (R u32 Z1594 32) 64),Z2371,Z3337⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3627,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1099 70),Z4087,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1830,Z2601⟩,⟨⟨Z519,Z3839,Z519,Z519⟩,(R Z1346 u59 59),(R Z2035 u56 56),Z2758⟩,⟨⟨(R u71 Z723 71),Z3941,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2264,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z925,Z4013,Z925,Z925⟩,(R (R Z1687 u105 105) u113 113),Z2399,Z3401⟩⟩⟩,⟨⟨⟨⟨Z35,Z3489,Z35,Z35⟩,⟨Z975,Z4036,Z975,Z975⟩,Z1736,Z2435⟩,⟨⟨(R u65 Z399 65),Z3715,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z4121,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1904 u69 69),Z2651⟩,⟨⟨Z574,Z3882,Z574,Z574⟩,Z1383,(R (R Z2140 u44 44) u58 58),Z2804⟩,⟨⟨(R u1 Z800 1),Z3963,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1533 u96 96),(R u125 Z2305 125),Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3534,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z4054,Z998,Z998⟩,Z1775,(R Z2487 u128 128)⟩,⟨⟨Z451,Z3760,Z451,Z451⟩,⟨(R u57 Z1231 57),Z4139,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1947 70),Z2682⟩,⟨⟨(R Z630 u69 69),Z3908,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1410,(R Z2192 u44 44),(R u120 Z2840 120)⟩,⟨⟨Z860,Z3981,Z860,Z860⟩,Z1571,Z2348,Z3317⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3579,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1063 6),Z4072,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1803,(R Z2563 u58 58)⟩,⟨⟨Z490,Z3801,Z490,Z490⟩,⟨(R (R Z1317 u89 89) u122 122),Z4159,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1993 71),Z2706⟩,⟨⟨Z682,Z3926,Z682,Z682⟩,(R Z1454 u61 61),Z2252,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z896,Z3999,Z896,Z896⟩,(R u32 Z1601 32),Z2379,Z3353⟩⟩,⟨⟨⟨Z315,Z3653,Z315,Z315⟩,⟨Z1105,Z4103,Z1105,Z1105⟩,Z1837,Z2617⟩,⟨⟨Z526,Z3858,Z526,Z526⟩,Z1354,Z2048,Z2762⟩,⟨⟨(R u71 Z730 71),Z3945,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1493 32),Z2268,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z931,Z4017,Z931,Z931⟩,Z1698,Z2410,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3436,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z942,Z4023,Z942,Z942⟩,Z1707,Z2415⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3665,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z4108,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1850,Z2627⟩,⟨⟨(R Z552 u44 44),Z3864,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2070 57),(R u120 Z2781 120)⟩,⟨⟨(R u32 Z751 32),Z3950,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1512,Z2278,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3501,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z981,Z4041,Z981,Z981⟩,Z1745,Z2462⟩,⟨⟨Z425,Z3722,Z425,Z425⟩,⟨(R u32 Z1174 32),Z4126,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1918 6),Z2662⟩,⟨⟨Z579,Z3896,Z579,Z579⟩,Z1389,Z2158,Z2820⟩,⟨⟨Z814,Z3968,Z814,Z814⟩,(R u32 Z1538 32),Z2331,(R u125 Z3253 125)⟩⟩,⟨⟨⟨Z187,Z3563,Z187,Z187⟩,⟨Z1003,Z4060,Z1003,Z1003⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨Z460,Z3776,Z460,Z460⟩,⟨Z1271,Z4145,Z1271,Z1271⟩,Z1958,Z2687⟩,⟨⟨Z656,Z3915,Z656,Z656⟩,Z1421,Z2201,(R u120 Z2886 120)⟩,⟨⟨Z873,Z3986,Z873,Z873⟩,Z1579,Z2359,Z3323⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3596,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1079,Z4079,Z1079,Z1079⟩,(R Z1823 u44 44),Z2586⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,⟨Z1322,Z4167,Z1322,Z1322⟩,(R u71 Z2002 71),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3933,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2257,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z905,Z4004,Z905,Z905⟩,Z1640,Z2385,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z950,Z4027,Z950,Z950⟩,Z1722,Z2420⟩,⟨⟨Z368,Z3690,Z368,Z368⟩,⟨(R u71 Z1139 71),Z4113,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z557,Z3874,Z557,Z557⟩,(R u32 Z1376 32),(R u57 Z2078 57),(R u120 Z2790 120)⟩,⟨⟨Z772,Z3956,Z772,Z772⟩,Z1517,Z2289,Z3158⟩⟩,⟨⟨⟨Z88,Z3512,Z88,Z88⟩,⟨Z985,Z4046,Z985,Z985⟩,Z1751,Z2474⟩,⟨⟨Z434,Z3737,Z434,Z434⟩,⟨(R u120 Z1202 120),Z4131,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1924 6),Z2675⟩,⟨⟨Z599,Z3901,Z599,Z599⟩,(R u32 Z1393 32),(R (R Z2167 u105 105) u122 122),(R Z2830 u56 56)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3974,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1544 32),Z2335,(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3569,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4065,Z1022,Z1022⟩,Z1795,(R u57 Z2506 57)⟩,⟨⟨Z469,Z3783,Z469,Z469⟩,⟨(R Z1293 u58 58),Z4150,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1973 7),(R u120 Z2691 120)⟩,⟨⟨(R u70 Z668 70),Z3919,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1427 u96 96),(R (R Z2217 u105 105) u123 123),(R u120 Z2897 120)⟩,⟨⟨Z880,Z3992,Z880,Z880⟩,(R Z1584 u96 96),Z2367,Z3331⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3619,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1827,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z512,Z3833,Z512,Z512⟩,Z1339,Z2011,(R u125 Z2735 125)⟩,⟨⟨(R u71 Z717 71),Z3937,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),Z2261,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z919,Z4010,Z919,Z919⟩,(R u65 Z1670 65),Z2395,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3473,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,Z4032,Z963,Z963⟩,Z1730,Z2430⟩,⟨⟨(R u1 Z382 1),Z3710,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1148 71),Z4117,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1901 u69 69),Z2647⟩,⟨⟨Z566,Z3879,Z566,Z566⟩,(R u32 Z1380 32),Z2117,(R u120 Z2794 120)⟩,⟨⟨Z792,Z3960,Z792,Z792⟩,(R Z1529 u96 96),(R Z2300 u61 61),(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3521,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z990,Z4051,Z990,Z990⟩,Z1760,(R Z2484 u128 128)⟩,⟨⟨Z446,Z3754,Z446,Z446⟩,⟨(R u57 Z1225 57),Z4135,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),(R u120 Z2679 120)⟩,⟨⟨Z610,Z3905,Z610,Z610⟩,Z1404,Z2181,(R u120 Z2837 120)⟩,⟨⟨Z854,Z3978,Z854,Z854⟩,Z1549,Z2341,(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3575,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),Z4069,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1799,Z2557⟩,⟨⟨Z480,Z3789,Z480,Z480⟩,⟨Z1307,Z4155,Z1307,Z1307⟩,(R u7 Z1978 7),Z2700⟩,⟨⟨(R u70 Z676 70),Z3923,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1451 u61 61),(R (R Z2222 u105 105) u123 123),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z889,Z3996,Z889,Z889⟩,(R u32 Z1595 32),Z2372,Z3339⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3629,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1832,Z2613⟩,⟨⟨Z521,Z3840,Z521,Z521⟩,(R Z1347 u59 59),Z2038,Z2759⟩,⟨⟨(R u71 Z726 71),Z3942,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2265,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z926,Z4014,Z926,Z926⟩,Z1693,Z2401,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3491,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z976,Z4037,Z976,Z976⟩,Z1741,(R u64 Z2443 64)⟩,⟨⟨(R u65 Z405 65),Z3716,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4122,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,Z2655⟩,⟨⟨Z575,Z3883,Z575,Z575⟩,Z1384,(R (R Z2141 u44 44) u58 58),Z2806⟩,⟨⟨(R u1 Z802 1),Z3964,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,(R u125 Z2312 125),(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3539,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z4055,Z999,Z999⟩,Z1777,(R u57 Z2490 57)⟩,⟨⟨Z453,Z3762,Z453,Z453⟩,⟨(R u57 Z1232 57),Z4140,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1949 70),Z2683⟩,⟨⟨Z633,Z3909,Z633,Z633⟩,Z1411,(R (R Z2193 u44 44) u59 59),(R u120 Z2841 120)⟩,⟨⟨Z863,Z3982,Z863,Z863⟩,Z1572,Z2353,Z3318⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3589,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1065 6),Z4074,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1815,(R Z2565 u58 58)⟩,⟨⟨Z493,Z3803,Z493,Z493⟩,⟨(R (R Z1318 u89 89) u122 122),Z4160,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1994 71),Z2707⟩,⟨⟨Z686,Z3927,Z686,Z686⟩,(R u125 Z1458 125),Z2253,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z898,Z4000,Z898,Z898⟩,(R u64 (R u32 Z1602 32) 64),Z2380,Z3372⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3654,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1110,Z4104,Z1110,Z1110⟩,Z1839,(R Z2618 u59 59)⟩,⟨⟨Z527,Z3859,Z527,Z527⟩,Z1356,(R u120 Z2051 120),Z2770⟩,⟨⟨(R u71 Z732 71),Z3946,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1494 32),Z2269,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z933,Z4018,Z933,Z933⟩,Z1699,Z2411,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z945,Z4024,Z945,Z945⟩,Z1710,Z2416⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3670,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z4110,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1851,Z2630⟩,⟨⟨(R Z553 u44 44),Z3866,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1373 u123 123),(R u57 Z2072 57),(R u120 Z2783 120)⟩,⟨⟨(R u32 Z758 32),Z3951,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1513,Z2280,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3508,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z982,Z4042,Z982,Z982⟩,Z1746,Z2463⟩,⟨⟨Z427,Z3724,Z427,Z427⟩,⟨(R Z1186 u56 56),Z4127,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1920 6),Z2663⟩,⟨⟨Z580,Z3897,Z580,Z580⟩,Z1390,Z2161,Z2821⟩,⟨⟨(R u65 Z821 65),Z3969,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1539 32),Z2332,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z188,Z3564,Z188,Z188⟩,⟨Z1004,Z4061,Z1004,Z1004⟩,Z1786,(R u57 Z2502 57)⟩,⟨⟨Z463,Z3778,Z463,Z463⟩,⟨Z1274,Z4146,Z1274,Z1274⟩,(R u7 Z1962 7),Z2688⟩,⟨⟨(R u70 Z661 70),Z3916,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1422 u96 96),Z2203,(R u120 Z2888 120)⟩,⟨⟨Z875,Z3987,Z875,Z875⟩,(R Z1581 u96 96),Z2361,Z3325⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4080,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1824 u44 44),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z506,Z3824,Z506,Z506⟩,Z1330,(R u71 Z2003 71),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3934,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1482 32),Z2258,Z3052⟩,⟨⟨Z907,Z4005,Z907,Z907⟩,(R u1 Z1647 1),Z2388,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z4029,Z951,Z951⟩,Z1724,Z2421⟩,⟨⟨(R u1 Z370 1),Z3696,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,Z1377,(R u57 Z2080 57),(R u120 Z2791 120)⟩,⟨⟨Z778,Z3957,Z778,Z778⟩,Z1525,Z2294,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3514,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z4047,Z986,Z986⟩,Z1752,Z2479⟩,⟨⟨Z437,Z3739,Z437,Z437⟩,⟨(R Z1210 u96 96),Z4132,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1925 6),Z2676⟩,⟨⟨(R Z601 u5 5),Z3902,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1394 32),(R (R Z2168 u105 105) u122 122),(R Z2831 u56 56)⟩,⟨⟨Z845,Z3975,Z845,Z845⟩,Z1545,Z2336,(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3570,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4066,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1796,Z2511⟩,⟨⟨Z472,Z3784,Z472,Z472⟩,⟨(R Z1294 u58 58),Z4151,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1974 7),(R u120 Z2692 120)⟩,⟨⟨(R u70 Z670 70),Z3920,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R (R Z2219 u105 105) u123 123),(R u120 Z2898 120)⟩,⟨⟨Z882,Z3993,Z882,Z882⟩,(R u32 Z1589 32),Z2368,Z3333⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3620,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1095 70),Z4084,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨Z513,Z3835,Z513,Z513⟩,(R Z1344 u59 59),Z2016,(R Z2749 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3938,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2262,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z921,Z4011,Z921,Z921⟩,(R u65 Z1673 65),Z2396,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3477,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z4033,Z972,Z972⟩,Z1731,Z2432⟩,⟨⟨Z391,Z3712,Z391,Z391⟩,⟨(R u71 Z1150 71),Z4118,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1902 u69 69),Z2649⟩,⟨⟨Z570,Z3880,Z570,Z570⟩,(R u32 Z1381 32),Z2126,Z2796⟩,⟨⟨(R u1 Z795 1),Z3961,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1530 u96 96),(R Z2301 u61 61),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3524,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z994,Z4052,Z994,Z994⟩,Z1763,(R Z2485 u128 128)⟩,⟨⟨Z448,Z3756,Z448,Z448⟩,⟨(R u57 Z1226 57),Z4137,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),(R u120 Z2680 120)⟩,⟨⟨Z613,Z3906,Z613,Z613⟩,Z1405,Z2183,(R u120 Z2838 120)⟩,⟨⟨Z856,Z3979,Z856,Z856⟩,Z1550,Z2342,(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3577,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1056 u69 69),Z4070,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1800,Z2560⟩,⟨⟨Z481,Z3791,Z481,Z481⟩,⟨Z1309,Z4156,Z1309,Z1309⟩,Z1979,Z2703⟩,⟨⟨(R u70 Z677 70),Z3924,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1452 u61 61),Z2250,(R u120 Z2908 120)⟩,⟨⟨Z892,Z3997,Z892,Z892⟩,(R u64 (R u32 Z1596 32) 64),Z2374,Z3341⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3641,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1834,(R Z2615 u59 59)⟩,⟨⟨Z522,Z3841,Z522,Z522⟩,(R Z1348 u59 59),(R u120 Z2043 120),Z2760⟩,⟨⟨(R u71 Z727 71),Z3943,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2266,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z928,Z4015,Z928,Z928⟩,Z1695,Z2404,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3495,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z977,Z4038,Z977,Z977⟩,Z1742,(R u64 Z2449 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3718,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1156 71),Z4123,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),Z2656⟩,⟨⟨Z576,Z3884,Z576,Z576⟩,(R u32 Z1386 32),(R Z2142 u58 58),Z2817⟩,⟨⟨(R u1 Z806 1),Z3965,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1535 32),(R Z2324 u105 105),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z161,Z3543,Z161,Z161⟩,⟨Z1000,Z4056,Z1000,Z1000⟩,Z1778,(R u57 Z2493 57)⟩,⟨⟨Z454,Z3763,Z454,Z454⟩,⟨(R u57 Z1234 57),Z4141,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),(R u120 Z2684 120)⟩,⟨⟨(R u6 Z638 6),Z3910,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R (R Z2194 u44 44) u59 59),Z2849⟩,⟨⟨Z866,Z3983,Z866,Z866⟩,Z1573,Z2356,Z3319⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3591,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),Z4075,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1820 u44 44),(R Z2566 u58 58)⟩,⟨⟨Z495,Z3805,Z495,Z495⟩,⟨(R (R Z1319 u89 89) u122 122),Z4161,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2710⟩,⟨⟨(R u7 Z695 7),Z3928,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u125 Z1469 125),Z2254,(R u57 Z2926 57)⟩,⟨⟨Z900,Z4001,Z900,Z900⟩,(R u64 (R u32 Z1603 32) 64),Z2381,Z3373⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3656,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1118 7),Z4105,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1847,(R Z2619 u59 59)⟩,⟨⟨Z548,Z3861,Z548,Z548⟩,Z1365,(R u120 Z2054 120),Z2771⟩,⟨⟨Z735,Z3947,Z735,Z735⟩,(R u32 Z1496 32),Z2271,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z935,Z4020,Z935,Z935⟩,Z1701,Z2412,Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458784 ok2458784)
