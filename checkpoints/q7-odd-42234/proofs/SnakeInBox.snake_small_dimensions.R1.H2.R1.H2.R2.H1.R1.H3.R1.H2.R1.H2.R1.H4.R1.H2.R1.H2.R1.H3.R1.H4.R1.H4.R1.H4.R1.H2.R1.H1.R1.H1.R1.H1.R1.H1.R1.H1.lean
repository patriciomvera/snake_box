import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2414490 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3260685) (lf 548869) (lf 548869)) (node (lf 129204227498147) (lf 126456722931776) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 134705812644037)) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 6241755211) (lf 68727060930605)) (node (node (lf 837756402579759250) (lf 15301910628) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825655849) (lf 48934106488855) (lf 132507057856689)) (node (node (lf 125905424130211) (lf 10201137176) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 121510733455517) (lf 8255266907))) (node (node (node (lf 1122437) (lf 3211569) (lf 1122437) (lf 1122437)) (node (lf 7315365933) (lf 119860995244116) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 135805726957799)) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (lf 6863008549520194945170) (lf 1695823) (lf 139104396091565)) (node (node (lf 14832345237) (lf 12483354682) (lf 14832345237) (lf 14832345237)) (lf 106115288703145) (lf 1777753) (lf 811059)) (node (node (lf 88858040197222780681601030) (lf 117659019165736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705591) (lf 53332690001951) (lf 1153060609204256988))) (node (node (node (lf 9887797121271134814212) (lf 3309887) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449485359) (lf 14630518874) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 132506789404841)) (node (node (lf 6715326495144419672198) (lf 3391869) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9002857885867424759956) (lf 16040714439) (lf 132507192090855)) (node (node (lf 8191210140627843104918) (lf 16912539772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 5973286937) (lf 1135041811574325428)) (node (node (lf 1384489) (lf 131953475846196) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 53332555800657) (lf 141304358756543))) (node (node (node (lf 1433735) (lf 3342667) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 139653278580836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328513094859710530) (lf 129207851638955)) (node (node (lf 7969822190145161576584) (lf 1187973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135802102669479) (lf 12544200349672429731860) (lf 9372026984762366017742)) (node (node (lf 12013838499) (lf 786449) (lf 12013838499) (lf 12013838499)) (lf 68723570860061) (lf 122060556427418) (lf 16577781943)) (node (node (lf 128105521225897) (lf 12482838586) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421873) (lf 15772442819) (lf 141304157569216)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 139650862661696) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 9003074085041039229092)) (node (node (lf 12013756563) (lf 3424613) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 6241755205) (lf 139104396091627)) (node (node (lf 1286173) (lf 16107217008) (lf 1286173) (lf 1286173)) (lf 4362543157) (lf 135804653084887) (lf 9445818464107210014928)) (node (node (lf 99517413531813) (lf 125354526933016) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 139103053717661) (lf 1711436586065690716))) (node (node (node (lf 1105927) (lf 3473717) (lf 1105927) (lf 1105927)) (node (lf 15906218155) (lf 128657088397396) (lf 15906218155) (lf 15906218155)) (lf 125908377182403) (lf 128108608413863)) (node (node (lf 7822230218758660702340) (lf 3457393) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 31339638579221) (lf 5302214727) (lf 9298240007368016167084)) (node (node (lf 4228112407) (lf 14228185172) (lf 4228112407) (lf 4228112407)) (lf 864792845495992488) (lf 53332287348809) (lf 2007267)) (node (node (lf 100617059377319) (lf 128654135607336) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 122610245099727) (lf 1139544861982818492))) (node (node (node (lf 1286277) (lf 3547567) (lf 1286277) (lf 1286277)) (node (lf 4228243495) (lf 138553095848026) (lf 4228243495) (lf 4228243495)) (lf 1035945575395639430) (lf 128108541542568)) (node (node (lf 88520954929301) (lf 3506557) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 62128917192777) (lf 140203907735783)) (node (node (lf 106113677910173) (lf 11275477032) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 14564376728) (lf 974935)) (node (node (lf 10920724719606218145828) (lf 105565330604086) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7084410014100092207262) (lf 12986944727638820388896) (lf 1153061708850118878))) (node (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (node (lf 97318524526761) (lf 139653412798566) (lf 97318524526761) (lf 97318524526761)) (lf 129206375243971) (lf 1062978719843958954)) (node (node (lf 50031738740763) (lf 12214255621) (lf 50031738740763) (lf 50031738740763)) (lf 135802505322663) (lf 121510599237781) (lf 9372026984762097385646)) (node (node (lf 12013887651) (lf 15436226662) (lf 12013887651) (lf 12013887651)) (lf 95509714830349899919622172) (lf 1810525) (lf 966744)) (node (node (lf 8560118005452542083208) (lf 12483035194) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 1603340847750594628) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 1053944579064430763) (lf 786504) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624729795) (lf 9003074085041038983332)) (node (node (lf 86321931657363) (lf 3359079) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 15906480331) (lf 130307900350669)) (node (node (lf 10805813403) (lf 17046741118) (lf 10805813403) (lf 10805813403)) (lf 4362543129) (lf 122609976533143) (lf 9445818464106941382832)) (node (node (lf 6641602578041397330052) (lf 138548666662936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401632412) (lf 1135028616763637916) (lf 141304224719085))) (node (node (node (lf 1122439) (lf 3424567) (lf 1122439) (lf 1122439)) (node (lf 12684992677) (lf 119861129461846) (lf 12684992677) (lf 12684992677)) (lf 1026937276495052932) (lf 9076870068535266394310)) (node (node (lf 100615582834835) (lf 3424627) (lf 100615582834835) (lf 100615582834835)) (lf 11363446580124630417428) (lf 14027448523) (lf 9298240007367613317292)) (node (node (lf 12819112095) (lf 786439) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 53332287332425) (lf 1859763)) (node (node (lf 127005338427555) (lf 100067638165556) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 140202699612319) (lf 14093884496544902398014))) (node (node (node (lf 1679517) (lf 3342663) (lf 1679517) (lf 1679517)) (node (lf 12819243183) (lf 15704342624) (lf 12819243183) (lf 12819243183)) (lf 48933703852101) (lf 109412288176133265261609034)) (node (node (lf 88520954929289) (lf 3408255) (lf 88520954929289) (lf 88520954929289)) (lf 93696104703966975552176150) (lf 131955422757008) (lf 140203907735727)) (node (node (lf 864779649745649808) (lf 12483436602) (lf 864779649745649808) (lf 864779649745649808)) (lf 855787295844155546) (lf 104576584825608357357961290) (lf 8523800631)) (node (node (lf 97318121824393) (lf 119858981978166) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588483047582) (lf 7181492323) (lf 1148553160883421374))) (node (node (node (lf 401425) (lf 3359063) (lf 401425) (lf 401425)) (node (lf 132503030849705) (lf 138554572243056) (lf 132503030849705) (lf 132503030849705)) (lf 129207314800843) (lf 68727060930667)) (node (node (lf 120407194837147) (lf 589829) (lf 120407194837147) (lf 120407194837147)) (lf 9076626847213796245654) (lf 121510330671253) (lf 1657386792662171696)) (node (node (lf 24741763391523) (lf 16912621692) (lf 24741763391523) (lf 24741763391523)) (lf 139101174472891) (lf 68725718605909) (lf 720952)) (node (node (lf 58826892337187) (lf 131953878499386) (lf 58826892337187) (lf 58826892337187)) (lf 141300197728433) (lf 130307766132963) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 7315234859) (lf 16107044936) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 13208400242012120989734)) (node (node (lf 117108525670547) (lf 3359083) (lf 117108525670547) (lf 117108525670547)) (lf 12282388643) (lf 14832738501) (lf 139104396091621)) (node (node (lf 10805813397) (lf 11275395112) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 1108007568621101206) (lf 974931)) (node (node (lf 8412526040113757855876) (lf 102265856147496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244535) (lf 69825498701915) (lf 141304224653501))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 128657222615126) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 9076870068535266164902)) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (lf 134702591025317) (lf 13893198023) (lf 69826572574823)) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (lf 105016045559987) (lf 5973385241) (lf 16980549813)) (node (node (lf 8486285992611741450374) (lf 12080382004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117023) (lf 1144036915530023070) (lf 141304358953183))) (node (node (node (lf 1302673) (lf 3457353) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (lf 1663051) (lf 130307900334251)) (node (node (lf 6789122479188201341064) (lf 1105925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957911) (lf 1744981) (lf 140203773485263)) (node (node (lf 2886000675) (lf 14228267092) (lf 2886000675) (lf 2886000675)) (lf 35738222026805) (lf 121510733373595) (lf 17114783975)) (node (node (lf 97318121808009) (lf 128655075131446) (lf 97318121808009) (lf 97318121808009)) (lf 35738222010417) (lf 15369789603) (lf 141304224686273))) (node (node (node (lf 1450129) (lf 3342685) (lf 1450129) (lf 1450129)) (lf 132504104607917) (lf 1053962173398221003) (lf 68727060930661)) (node (node (lf 102815008776339) (lf 14362386518) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558581) (lf 1098997070629994644) (lf 132507192107241)) (node (node (lf 55528894308389) (lf 98966247473176) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 105180088500219139439820828) (lf 8389615675)) (node (node (lf 10994520702001000833058) (lf 116561118134336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 130307497681061) (lf 3227913))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129205167038635) (lf 128655746220096) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 128108474179749)) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497287824) (lf 5436448837) (lf 68726792429645)) (node (node (lf 981871590655615122) (lf 15435874309) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825655833) (lf 103367511432038939215151174) (lf 141303419314385)) (node (node (lf 99517413499043) (lf 116558433779736) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 139103053766861) (lf 8255266875))) (node (node (node (lf 1220741) (lf 3309873) (lf 1220741) (lf 1220741)) (node (lf 11879686315) (lf 14227865684) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 131407277777095)) (node (node (lf 117110136348821) (lf 3375473) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 5436465227) (lf 139104127590605)) (node (node (lf 14832607389) (lf 12886007872) (lf 14832607389) (lf 14832607389)) (lf 106115288703129) (lf 53332287348821) (lf 679987)) (node (node (lf 96218610196643) (lf 11275075624) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 69825498701903) (lf 1153060609204256956))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 132506789388457)) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9002839869819446395028) (lf 16040845519) (lf 140203907735787)) (node (node (lf 53330676293661) (lf 17046683655) (lf 53330676293661) (lf 53330676293661)) (lf 103916399583387) (lf 119311441764505) (lf 2023543)) (node (node (lf 26940786663461) (lf 138550545711156) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 12986944728738600517712) (lf 140204310388927))) (node (node (node (lf 1695879) (lf 3178833) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 1071986469458690250)) (node (node (lf 7969822190145161560200) (lf 10201636888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642841239) (lf 12544182333624451366932) (lf 9372026984762366017710)) (node (node (lf 15235063971) (lf 1187936) (lf 15235063971) (lf 15235063971)) (lf 68723839311925) (lf 999920078253801626) (lf 16577650871)) (node (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421857) (lf 15772442787) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 129205167022243) (lf 14227767368) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 8707908163813707907236)) (node (node (lf 801725406134829203) (lf 3457381) (lf 801725406134829203) (lf 801725406134829203)) (lf 3959857203) (lf 14027432139) (lf 132507057873101)) (node (node (lf 6241394717) (lf 16912449541) (lf 6241394717) (lf 6241394717)) (lf 3825639465) (lf 122610110881943) (lf 9445818464107210014896)) (node (node (lf 125905692598437) (lf 126454038577176) (lf 125905692598437) (lf 125905692598437)) (lf 7084401006900703232156) (lf 1135028616763703500) (lf 1711436586065690684))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 11879686309) (lf 131955623329876) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 127008828350631)) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538930286629) (lf 6375989319) (lf 8855504637150434525356)) (node (node (lf 6375858207) (lf 14362001415) (lf 6375858207) (lf 6375858207)) (lf 864792845495992472) (lf 6510288983) (lf 2007219)) (node (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 140202699612375) (lf 2089087))) (node (node (node (lf 1417349) (lf 3195205) (lf 1417349) (lf 1417349)) (node (lf 7449468967) (lf 139652607492186) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 131957033582760)) (node (node (lf 84122774184073) (lf 3539325) (lf 84122774184073) (lf 84122774184073)) (lf 34638441930791) (lf 101553310987325458780586000) (lf 132507192058063)) (node (node (lf 106113677910169) (lf 12080783412) (lf 106113677910169) (lf 106113677910169)) (lf 102816351084699) (lf 14564360344) (lf 974903)) (node (node (lf 97318121824421) (lf 12214403126) (lf 97318121824421) (lf 97318121824421)) (lf 9371810785588751548590) (lf 1859683) (lf 1153061708850118846))) (node (node (node (lf 927837191354318982) (lf 3424597) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 106114751783085) (lf 131957099724906) (lf 106114751783085) (lf 106114751783085)) (lf 129207314784459) (lf 1071985919098699946)) (node (node (lf 50031738707987) (lf 12214902838) (lf 50031738707987) (lf 50031738707987)) (lf 7010591510958326464662) (lf 134704738771141) (lf 9372022478413690945710)) (node (node (lf 15235113123) (lf 15704662122) (lf 15235113123) (lf 15235113123)) (lf 106115557187765) (lf 53332555817045) (lf 966712)) (node (node (lf 8560118009301034123400) (lf 125356808634426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 1603340847750594596) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 1053944578930204834) (lf 15301640264) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235342531) (lf 13208400242012121219142)) (node (node (lf 99516071190675) (lf 3408231) (lf 99516071190675) (lf 99516071190675)) (lf 12148170915) (lf 14027432133) (lf 130307900350637)) (node (node (lf 10537361557) (lf 1105937) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 135804653068439) (lf 9445818463007429755056)) (node (node (lf 8412490009117514285188) (lf 139648178307096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298010295745849426076) (lf 1135028616360984732) (lf 141304224719069))) (node (node (node (lf 1237127) (lf 3473719) (lf 1237127) (lf 1237127)) (node (lf 15906218149) (lf 14362083414) (lf 15906218149) (lf 15906218149)) (lf 8412670172895966150788) (lf 9076870068535266394278)) (node (node (lf 118207768879251) (lf 3506547) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608667668) (lf 14027448519) (lf 1957999)) (node (node (lf 14966595743) (lf 1106016) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665770) (lf 6510288981) (lf 135256306630834)) (node (node (lf 127005875298467) (lf 105565196386356) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 140202699579599) (lf 14093884496544365527102))) (node (node (node (lf 1679533) (lf 3375433) (lf 1679533) (lf 1679533)) (node (lf 16040468655) (lf 16107044960) (lf 16040468655) (lf 16040468655)) (lf 12101460473106039095364) (lf 109412288176133265261609002)) (node (node (lf 119309428007063) (lf 3441023) (lf 119309428007063) (lf 119309428007063)) (lf 93696104730988573316399126) (lf 5839167571) (lf 140203773485287)) (node (node (lf 864779649745617040) (lf 12886089792) (lf 864779649745617040) (lf 864779649745617040)) (lf 846779546229620890) (lf 104576584825608357357961242) (lf 7986798679)) (node (node (lf 128104984289447) (lf 12214599734) (lf 128104984289447) (lf 128104984289447)) (lf 9371806279240076607646) (lf 15504023779) (lf 141304359002353))) (node (node (node (lf 663569) (lf 3359067) (lf 663569) (lf 663569)) (node (lf 132504104607919) (lf 139654083887216) (lf 132504104607919) (lf 132504104607919)) (lf 129207314768067) (lf 62129722712141)) (node (node (lf 102814874558611) (lf 1089608) (lf 102814874558611) (lf 102814874558611)) (lf 9076653869361651826838) (lf 1098999269854716100) (lf 13577312605488510795824)) (node (node (lf 55528088969251) (lf 17046683665) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 68725987057749) (lf 8523849851)) (node (node (lf 58827831877675) (lf 138550948364346) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728417) (lf 128108474425541) (lf 3514795)))) (node (node (node (node (lf 73733) (lf 3522857) (lf 73733) (lf 73733)) (node (lf 3288703013) (lf 16912449608) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 131407277777123)) (node (node (lf 117110136283283) (lf 3391851) (lf 117110136283283) (lf 117110136283283)) (lf 12282388627) (lf 15906480325) (lf 132507057823949)) (node (node (lf 12684894365) (lf 12080701492) (lf 12684894365) (lf 12684894365)) (lf 106115288719529) (lf 1108004270018969750) (lf 974899)) (node (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 53332690034719) (lf 141304224522429))) (node (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 131955757547606) (lf 3288719403) (lf 3288719403)) (lf 98530627489893313900199942) (lf 9076870067985174806694)) (node (node (lf 118208171532435) (lf 3187075) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 14966972619) (lf 69826572574767)) (node (node (lf 12819095703) (lf 15704580202) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 6510288969) (lf 16443547861)) (node (node (lf 8486322021408760414342) (lf 125356405981236) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 105015911309487) (lf 1144036915261587614) (lf 141304358953151))) (node (node (node (lf 1433745) (lf 3490121) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 128658162139236) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 130307900137643)) (node (node (lf 7969714099905612644488) (lf 1089543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091735) (lf 48933972369429) (lf 140203773485231)) (node (node (lf 87650737709102135901454371) (lf 14362001425) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311931) (lf 122610245001371) (lf 17114783959)) (node (node (lf 128104984289445) (lf 131953610063926) (lf 128104984289445) (lf 128104984289445)) (lf 35737953509409) (lf 15772475619) (lf 141304291885296))) (node (node (node (lf 1712273) (lf 3318163) (lf 1712273) (lf 1712273)) (lf 132504104607913) (lf 1679437) (lf 62129722662989)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813353) (lf 1098999269653250196) (lf 141303419363561)) (node (node (lf 88253503491431971867082756) (lf 100065759117336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 105181121517887267174711324) (lf 8523833451)) (node (node (lf 102816082665643) (lf 117660629778496) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 134706081112293) (lf 3178765))))) (node (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 102816082649251) (lf 131954281152576) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 130307497435301)) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (lf 8855301943827363070096) (lf 6241787981) (lf 68726792429613)) (node (node (lf 981886983952629915) (lf 15436128358) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542185) (lf 103367511432038939215151126) (lf 141303419314353)) (node (node (lf 125905692565667) (lf 117657945423896) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472861) (lf 139103053766813) (lf 8255135803))) (node (node (node (lf 1351813) (lf 3326257) (lf 1351813) (lf 1351813)) (node (lf 11611234469) (lf 125358553464916) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 131407277777063)) (node (node (lf 6641530511650192507012) (lf 3408241) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538930286643) (lf 6376005711) (lf 139104127590573)) (node (node (lf 8117414157133615939732) (lf 589831) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 48934106603593) (lf 13651140118577370775602)) (node (node (lf 100616656707747) (lf 125355600674856) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705567) (lf 69825364451415) (lf 1153060609204125884))) (node (node (node (lf 1417361) (lf 3408193) (lf 1417361) (lf 1417361)) (node (lf 4228243499) (lf 128657491050586) (lf 4228243499) (lf 4228243499)) (lf 963883583311200390) (lf 131957033582820)) (node (node (lf 7896026205551422750854) (lf 3441021) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9002857884217955877012) (lf 8781650092566125297862) (lf 132507192090831)) (node (node (lf 53330676293657) (lf 17046757502) (lf 53330676293657) (lf 53330676293657)) (lf 105015911276715) (lf 14564376788) (lf 1040503)) (node (node (lf 31339370061863) (lf 139650057355316) (lf 31339370061863) (lf 31339370061863)) (lf 140200551833775) (lf 12986944728738600517664) (lf 140204310257855))) (node (node (node (lf 1433759) (lf 3342673) (lf 1433759) (lf 1433759)) (node (lf 62126769446959) (lf 131956831289446) (lf 62126769446959) (lf 62126769446959)) (lf 129206509478091) (lf 1071986469458690218)) (node (node (lf 1269787) (lf 11275378728) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 121510599237829) (lf 8855513644349823500462)) (node (node (lf 11476983971) (lf 15302008932) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 120960977551514) (lf 1144050110474928310)) (node (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744829) (lf 8634112179769926238370) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 1335431) (lf 1335431)) (node (lf 837765199746654370) (lf 14362001480) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 9003056068993060733092)) (node (node (lf 1220629) (lf 3506533) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 13758980293) (lf 132507057873069)) (node (node (lf 4093878293) (lf 16912523388) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 119311441649815) (lf 8892402629997261095088)) (node (node (lf 125906229469349) (lf 128653061865496) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697964) (lf 995415378645057692) (lf 1711436586065559612))) (node (node (node (lf 319495) (lf 3359031) (lf 319495) (lf 319495)) (node (lf 12685025453) (lf 138552693194836) (lf 12685025453) (lf 12685025453)) (lf 954875284410613892) (lf 135805726941351)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 11363464596172608782372) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 10805829787) (lf 14362402902) (lf 10805829787) (lf 10805829787)) (lf 833265998702641304) (lf 5973401673) (lf 2023651)) (node (node (lf 127005875314855) (lf 138549740404776) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405471) (lf 122610245099679) (lf 14093884496544902529118))) (node (node (node (lf 1679493) (lf 3162439) (lf 1679493) (lf 1679493)) (node (lf 11879702699) (lf 15301640288) (lf 11879702699) (lf 11879702699)) (lf 48933166964805) (lf 131957033566376)) (node (node (lf 101715094462613) (lf 3359103) (lf 101715094462613) (lf 101715094462613)) (lf 93696104730989123407855654) (lf 132505178595533) (lf 132507192058031)) (node (node (lf 106113677893785) (lf 12214255633) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844221098) (lf 1794139) (lf 8523800679)) (node (node (lf 92919941079177) (lf 116560447045686) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751548574) (lf 6913040483) (lf 1153061708849987774))) (node (node (node (lf 139273) (lf 3473749) (lf 139273) (lf 139273)) (node (lf 132503030849709) (lf 138554169589866) (lf 132503030849709) (lf 132503030849709)) (lf 120410416439491) (lf 1941613)) (node (node (lf 87421711769747) (lf 12483338298) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925158) (lf 119311307415701) (lf 1974385)) (node (node (lf 8338730055520019054755) (lf 16107315312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187757) (lf 68725987057755) (lf 7919566904)) (node (node (lf 8560118009301034107016) (lf 126456320278586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744801) (lf 1603336999258325028) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3506467) (lf 1597603) (lf 1597603)) (node (lf 1053944579064422562) (lf 15435874376) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1017924579749298371) (lf 13208400242012121219110)) (node (node (lf 117108257235091) (lf 3424615) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 14832771277) (lf 139104127639757)) (node (node (lf 12684861595) (lf 1187975) (lf 12684861595) (lf 12684861595)) (lf 106115288719541) (lf 1108007568621101254) (lf 1007735)) (node (node (lf 8412526037914533249156) (lf 98967321215016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808193998979228) (lf 1826911) (lf 141304224719037))) (node (node (node (lf 1368199) (lf 3522871) (lf 1368199) (lf 1368199)) (node (lf 15906349229) (lf 125358687682646) (lf 15906349229) (lf 15906349229)) (lf 1026937276964839556) (lf 8781695141208057757862)) (node (node (lf 100615985504407) (lf 3539315) (lf 100615985504407) (lf 100615985504407)) (lf 99517816152213) (lf 14966989007) (lf 62129856929895)) (node (node (lf 10671579287) (lf 15301927012) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665754) (lf 53332287332377) (lf 16980549861)) (node (node (lf 127005875364007) (lf 12080185396) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117047) (lf 140202699579551) (lf 14093884494345342271550))) (node (node (node (lf 918828892453732484) (lf 3408201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11745452199) (lf 16912449632) (lf 11745452199) (lf 11745452199)) (lf 12101460469257547055112) (lf 131407546245323)) (node (node (lf 88520954912905) (lf 3473791) (lf 88520954912905) (lf 88520954912905)) (lf 105015777091763) (lf 6107603027) (lf 131407411994831)) (node (node (lf 864779649611399312) (lf 589841) (lf 864779649611399312) (lf 864779649611399312)) (lf 855786745484361882) (lf 122610379350219) (lf 7986798647)) (node (node (lf 128105521160359) (lf 125356540198966) (lf 128105521160359) (lf 128105521160359)) (lf 1581121) (lf 15772459235) (lf 141304359002305))) (node (node (node (lf 1187977) (lf 3391835) (lf 1187977) (lf 1187977)) (node (lf 106114751766697) (lf 139654889193596) (lf 106114751766697) (lf 106114751766697)) (lf 981897982156300482) (lf 62129722712109)) (node (node (lf 120407060603027) (lf 14228168788) (lf 120407060603027) (lf 120407060603027)) (lf 9076653868811560468630) (lf 990910679573102740) (lf 1657386792661942320)) (node (node (lf 55528894275619) (lf 17046839422) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 68725987057741) (lf 8389615723)) (node (node (lf 58827831894059) (lf 139650460008506) (lf 58827831894059) (lf 58827831894059)) (lf 141300197630113) (lf 128108474425509) (lf 3547567)))) (node (node (node (node (lf 303109) (lf 3309867) (lf 303109) (lf 303109)) (node (lf 4094042157) (lf 17046683720) (lf 4094042157) (lf 4094042157)) (lf 55530505183301) (lf 128108608643271)) (node (node (lf 99516339658901) (lf 3441003) (lf 99516339658901) (lf 99516339658901)) (lf 12550824099) (lf 15906611405) (lf 132507057823917)) (node (node (lf 14832378013) (lf 12214255623) (lf 14832378013) (lf 14832378013)) (lf 106115288719513) (lf 9076798002144061472918) (lf 1007699)) (node (node (lf 56628003282983) (lf 11274879016) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956087) (lf 53332690001999) (lf 139104664527069))) (node (node (node (lf 684626317392527492) (lf 3178813) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719399) (lf 138552827412566) (lf 3288719399) (lf 3288719399)) (lf 118211393151171) (lf 132506789404901)) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (lf 6936804533563976614036) (lf 16040714443) (lf 69826438324327)) (node (node (lf 14966579351) (lf 16107233392) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 53332287234073) (lf 16443547829)) (node (node (lf 8486322024707362447494) (lf 126455917625396) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309471) (lf 53332690051153) (lf 141304358887647))) (node (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 131956697071716) (lf 16040452263) (lf 16040452263)) (lf 58829979607107) (lf 131407411962027)) (node (node (lf 7969822190145161576596) (lf 1106053) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 135802505339063) (lf 51133264076869) (lf 140203773452495)) (node (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 68723570860085) (lf 122060556427466) (lf 17114783927)) (node (node (lf 128105521160357) (lf 138550679928886) (lf 128105521160357) (lf 128105521160357)) (lf 11806208975238779568160) (lf 15504007363) (lf 141304291885248))) (node (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 5436448843) (lf 62129722662957)) (node (node (lf 120409073901723) (lf 786437) (lf 120409073901723) (lf 120409073901723)) (lf 3825655861) (lf 1761367) (lf 132507192074417)) (node (node (lf 95119098552483) (lf 102264782405656) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138605) (lf 121510733455565) (lf 8523833435)) (node (node (lf 129204361732267) (lf 12885688384) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 130307766132933) (lf 3195149))))) (node (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 129204361715875) (lf 138551351017536) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 9003074085041039229124)) (node (node (lf 12013723795) (lf 3391845) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 7315529805) (lf 132507057873125)) (node (node (lf 981886983952621714) (lf 15704563818) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542169) (lf 122610110881991) (lf 132506789224625)) (node (node (lf 125906229436579) (lf 10201333784) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 139103053717709) (lf 2072701))) (node (node (node (lf 1613957) (lf 3424565) (lf 1613957) (lf 1613957)) (node (lf 12684992683) (lf 126458065109076) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 135805324288167)) (node (node (lf 7822122132367603810436) (lf 3441009) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339638579237) (lf 7449747535) (lf 9298240007368016167116)) (node (node (lf 2214846491) (lf 1105992) (lf 2214846491) (lf 2214846491)) (lf 106115288604825) (lf 5973401685) (lf 2023669)) (node (node (lf 127004935774371) (lf 126455112319016) (lf 127004935774371) (lf 127004935774371)) (lf 96114251527134608588390430) (lf 69825364418591) (lf 1153060608667254972))) (node (node (node (lf 1679505) (lf 3522881) (lf 1679505) (lf 1679505)) (node (lf 7449468971) (lf 131956025983066) (lf 7449468971) (lf 7449468971)) (lf 1035941177349128326) (lf 1080992019110461608)) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (lf 9002857885867424645268) (lf 62127843418185) (lf 132507192090799)) (node (node (lf 87045020344130017658339344) (lf 10201735192) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911276699) (lf 119311374647448) (lf 974951)) (node (node (lf 31339370061861) (lf 102266795671606) (lf 31339370061861) (lf 31339370061861)) (lf 140200551833759) (lf 12986944728738332016672) (lf 140203773386943))) (node (node (node (lf 1695903) (lf 3375445) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 138553901154406) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 50031738724379) (lf 12080685108) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 134705007239381) (lf 9372026984762365821102)) (node (node (lf 12013854883) (lf 15435874321) (lf 12013854883) (lf 12013854883)) (lf 95507501207548606221221916) (lf 122060489179290) (lf 7986683961)) (node (node (lf 8560081976655523119240) (lf 119859250413626) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389105) (lf 1876069) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3326223) (lf 1597575) (lf 1597575)) (node (lf 1053937981860438178) (lf 14630469704) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235326147) (lf 9003074083391570215076)) (node (node (lf 46732801155093) (lf 3539301) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 14832738507) (lf 139104127639781)) (node (node (lf 6241624093) (lf 17046683653) (lf 6241624093) (lf 6241624093)) (lf 4362543145) (lf 135804653068487) (lf 9445818464107209818288)) (node (node (lf 125906229502117) (lf 131951596797976) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697948) (lf 1135028616763703452) (lf 1711436585126035516))) (node (node (node (lf 581639) (lf 3408183) (lf 581639) (lf 581639)) (node (lf 15906250925) (lf 139652204838996) (lf 15906250925) (lf 15906250925)) (lf 1026932878448541828) (lf 131407143297191)) (node (node (lf 47832447000599) (lf 3391859) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782356) (lf 7449862223) (lf 9298226494919463764140)) (node (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (lf 864792845495894168) (lf 5973401625) (lf 2023603)) (node (node (lf 100617059360931) (lf 139649252048936) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117051) (lf 140202699612367) (lf 14093884496544902529086))) (node (node (node (lf 1417373) (lf 3211591) (lf 1417373) (lf 1417373)) (node (lf 11879702695) (lf 15435874400) (lf 11879702695) (lf 11879702695)) (lf 48933703852103) (lf 1925227)) (node (node (lf 119307280507029) (lf 3383707) (lf 119307280507029) (lf 119307280507029)) (lf 93696104730989123407855638) (lf 114912791199888) (lf 140203907735759)) (node (node (lf 725166411895472272) (lf 12215001142) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844221082) (lf 52233044189259) (lf 8523800663)) (node (node (lf 128104447402149) (lf 117659958689846) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751483038) (lf 7181475939) (lf 1153061708313116862))) (node (node (node (lf 270353) (lf 3490133) (lf 270353) (lf 270353)) (node (lf 106114751783081) (lf 139653681234026) (lf 106114751783081) (lf 106114751783081)) (lf 129206509461699) (lf 62129722712165)) (node (node (lf 102815008792731) (lf 12885991488) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925142) (lf 134705007206597) (lf 1657386792662171728)) (node (node (lf 1351717) (lf 16912449553) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 53332555816989) (lf 7919566904)) (node (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 1603340847750348836) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 3309861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4094009387) (lf 15704342600) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 13208400238163494748198)) (node (node (lf 99516339626131) (lf 3457383) (lf 99516339626131) (lf 99516339626131)) (lf 12550856883) (lf 15906513101) (lf 139104127639725)) (node (node (lf 14832345243) (lf 10201653272) (lf 14832345243) (lf 14832345243)) (lf 101717107974313) (lf 999917878962077846) (lf 974947)) (node (node (lf 8412526040113556504708) (lf 100066832859176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 53332690034775) (lf 141304224653533))) (node (node (node (lf 1630343) (lf 3359035) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 126458199326806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 9076843046387410583718)) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (lf 101716973625493) (lf 16040730831) (lf 69826572574827)) (node (node (lf 12819095707) (lf 15435874311) (lf 12819095707) (lf 12819095707)) (lf 94905178124557991190806554) (lf 5973385289) (lf 16980549845)) (node (node (lf 6715398561535624495238) (lf 117659824472116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117039) (lf 1004422578034032798) (lf 141304358953199))) (node (node (node (lf 9961593105864873607174) (lf 3424585) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226795) (lf 17046683744) (lf 12819226795) (lf 12819226795)) (lf 12101460473106039078920) (lf 131407546245291)) (node (node (lf 119307817394325) (lf 3506559) (lf 119307817394325) (lf 119307817394325)) (lf 101717107957927) (lf 6107619411) (lf 131407411994799)) (node (node (lf 2617548835) (lf 1187912) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 122610379350171) (lf 7986667575)) (node (node (lf 128104447402121) (lf 126456051843126) (lf 128104447402121) (lf 128104447402121)) (lf 35738356260913) (lf 15369789635) (lf 141304358904001))) (node (node (node (lf 1319057) (lf 3277149) (lf 1319057) (lf 1319057)) (lf 132503030833321) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 120409073885339) (lf 14362001413) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 1098999269854716052) (lf 1657386792527724592)) (node (node (lf 55528357437477) (lf 92369177608216) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 68725987057693) (lf 8389615707)) (node (node (lf 58827831861283) (lf 12885491776) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 130307497681093) (lf 3383707)))) (node (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 4094009381) (lf 117661971955796) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 128108608643239)) (node (node (lf 117108525703317) (lf 3457387) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 8707854109071898132676) (lf 139104396091597)) (node (node (lf 12684861589) (lf 12214919222) (lf 12684861589) (lf 12684861589)) (lf 101717107875993) (lf 1108007568553853078) (lf 811091)) (node (node (lf 56628540153895) (lf 116559507521576) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956063) (lf 69825498701911) (lf 139104127525053))) (node (node (node (lf 756683911430455428) (lf 3277117) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228259887) (lf 139652339056726) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 128108608659625)) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (lf 9002857885867424759972) (lf 14966972615) (lf 69826438291535)) (node (node (lf 14966841503) (lf 16912449543) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 6510288921) (lf 16443416757)) (node (node (lf 8486322024707295297670) (lf 128654940913716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551866551) (lf 53332690018385) (lf 141304358887615))) (node (node (node (lf 1302663) (lf 3293515) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 138553766936676) (lf 16040583343) (lf 16040583343)) (lf 12175256455500821782594) (lf 131407411765419)) (node (node (lf 7969822186296669536392) (lf 1089553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 12544200349672429731908) (lf 140203773452463)) (node (node (lf 11476967587) (lf 14630920282) (lf 11476967587) (lf 11476967587)) (lf 68723570860077) (lf 999920078253801626) (lf 16577781975)) (node (node (lf 128104447385737) (lf 139650191573046) (lf 128104447385737) (lf 128104447385737)) (lf 106115691421881) (lf 15504007331) (lf 141304291786944))) (node (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 5167996997) (lf 68727060930637)) (node (node (lf 120409073868947) (lf 1089632) (lf 120409073868947) (lf 120409073868947)) (lf 4362543159) (lf 52232775721031) (lf 141303419347177)) (node (node (lf 99517145063587) (lf 105563317338136) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 139103053766869) (lf 8523833403)) (node (node (lf 102815948431523) (lf 125357211287616) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 130307766132901) (lf 3244301))))))
set_option maxRecDepth 524288 in
private def p2414490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df452b877714aa2bf458387970f9e1f241df83af0eb6274c4fe8a3305fe2a42583cb0115ca1e742b38a410efa295c3bb8a550cc61e8c39685db0faa1f4452789fd077e2c164e98b0385fe2a72580c93312c62b3c572879d0ace29043be8a570eee295432b8adf0da60f0c527834f0e560a5c14887a313a626e43ea89fd05f22a7257fc4df0a42145453c4afd95fa0d3c395872f0f52195c3e84afd868a0f0c56f8ad30f762bec3d486590e652bee39487910cc52b4e3d287270f911e765728acf0412080c38a8ad314821df43bb8a5714aa2bec57e879d16021f041df83af0f4a274c4fe873915fe26e2580cacf040608245698a410eee2954572877d14ae2bf438a834f15f20a5c14887d513a626e44fe8aff85f21daa57ec6570f8e1ef41a7872b0f452bee39487310cb21e8c3e0834e8f3b198c3cb879d15f20d143e2873295f30d3c39787ca95a7258c49988ff0aca2bdc52b877314aa2b4c2c2805495cb2b3c104896312660d0c5728a5715ce29543bb8a410ace2bde2d885af00d52bce3ac85db0e652bc6396866295db1fdc4334ae5959e0d0c101896311fe1dcc3be8a5514820dec5784ad38b061592567c96311fe2b3c569873106a62b945768a570ee61df452a8a4106f60de4578c56515df160c02a4aed95ca2b3c569873106a60d544b1893311fe0f0c1e08adf00d6199c5778a550eee29042d7856695cb2b3c569873106a60d544b1893311fe2b8c52b83c3078201ac232847115d92b4e5678963126623fc5698a5715e22b7c3358ae506a60d4414e829f15e6005a572c93312c62b4c52b8af115be19ac3328acf11fe2bbc2348a550eee2904238806b07822b941aa4af195a6295c5678963126623fc1e1835106aa0a7414f801708d219a45778a550eee29042d8856695df0dec563446992c623fc239846915db29043bb8a5506f60de402a4ad3959e258c49988ff0ee61df452a8a4115a611cc571835315cb0a7414f801695c71dcc52a837b15c92b4e3348ac70b0a1592567c963126623fc567811515a603f407f8ad915c22b7c52b877315ca29545638ae295c31994335823509220152569caed159f258c49988ff15a603fc042829f01e603e4520834d0efa1ddc5778a5714aa0f041d78ac700d627f45718665097212ec394872d0a3e2b3c3d14ad392c624cc47f8ad915a603f407b8ae1002e0a741a68aef0cca19ac563847114aa01ac3b98af095a723fc499871514821df452b8af7002e0a745694af795f223fc4998ad915ee0d345778af30cd52bde38a8af695f329043be8a570e2a0f0c1a68af7852e0a444e989b915eb0bf43b54ae192c624cc47f80fd01ee2b6c2398ac70cd629543b98ae095e7258c499847308de2904035877d15e30f0452b4aef826e258c49988ff04be01ac36c84bd14ae2b8c3b9877d14aa290407b8ac695db29043bb8aeb94aa2b9e1b8837713fa2b9c4dc4ae982de05b2573c7150fc52b964b188ff0ee61df452a8a4106f211ac02a4ae392c624cc47f86690cce17842f1801701fe03e4520877d15c3295c56fc6db0db201aa404c8090ffb01043f4c7e90ff92b7635a86148fc70c243b540038fc6000a56dc5e108e619a256cc5e10bc6005a56bc00300821f8c45d87fa905b233c4164aaf8ef6295c38a80f701fe03f44b1893311fe2abc03585af0aba11b4231801700aa0a740ff8ad3869a0efc1d78ad313a52abe3bd8a570e2a03dc4b188ff07822abc248805504520d3439582970f4a274c3ea8ad3955627f2557c77b14ae2abc38a855d0b562b4a56ac7d5152627f2569ca3314462b362938768955f1dec52b87150c9e2abc39b87a50faa27f4566855d15a316ac567ca9314652b3639b849108ee1034565c4f3159314843b44aaf8e2a258c49988ff159211c425d846d08c629442b087750ef61e0c52a8a5713d21cdc07f80f7002e015414e81ff06f20d343d483bf0466274c557876a9593258c47f85650aba16bc2618a570efe1dec3b989e914a2295407b8ac715820d0c3334ac78d2e1a5402a4ac588e22b0e2d7855c95831cdc3d44abf85220dac1a74abd8e621cbc54b4abb8ea20e843d74ab98cf22ade1b1878a956b1ce44dc873714461f54551830913f92ace236841495631e4c3e64aaf85ee0bf415f89b88fcf000c02b87e7117a2022556c80900ad2aae17f876a95531fbc4624aa7881e10343314aa58e961da2172c7d513fa2a4c51982e505ee0bfc18783110612274c4d18987137202e439c828f05e20bbc0cd81ad0f82293c3a387330a3e172c21b861685cb0b945118aa38ee22a8629b8a10953f02e428d4a9d8e8e1daa54dc74b0ed52a662908770952f06b431b42e58faa27f45498a33126623fc39b876b0e8e1d2c52789d30ee2148417287310bba177c00b80bd0a32146c3e0862b05e90b96399829b0532005c220851b0a2a0b943de863a952b29e43b44a938e9213f454882f705fe0c4418489d3130e26e414787690e72148453c80a109ee1e6c1604a918e921daa547c0a109f12a0e5418a8095130c244e44a8395062a240c68a8d93922a2e187899695132a0c18082ff031a266a543ca87146614ec5064a878a5614b45084a85939614b44e74a8385ee0afc540ca7f13920c244d84a7f85fa0bfc4d94a7d946a14ac5264a7994f229ee50f852b144529e62998527146529de080800500a9) (ReplayFast.packedGroup 6 0xd3a59cc377069d2cde14b82ee966b0aec3074b3388560152598c35b0f192cbe2388566965b1a9402a4b2b8d921f2a594c4410a3d2c9e2c387a09183230c46047ed8fda224a592c5990f612c8e2ca851896430a3c18a82ee963f16b428f4b1d8e961db258dc27b080120ae3fa882a96330e0c02a486f8e8e1dba3f9c7f310dd2c5e2718b15911622ac4364869918621a2414ca9110512c4e46788cc962316ac28f4b0f8b9a17b2586c29b16170a6400b4819916e206241bc7f7106d2c263a4876e960f1f543d0485b8fe6216a582c6c90e212c061c0840095ff1ce43ea83810f452bf6467889095f7126402a4af9883e17b257bc5cd0bd52bb61be805495bf123c56f4aeb8c1a182424d869d00a92b9e3068609093610b2549c4c115252b8e36f84c100d52b4e105866a95a3173c3378652956b1b043354ab18e8a1eba557c5cf0cee1942551c8bf1133233c44c4a9384be01aa32bc5df002d0b96248822900a903e607c8a510f021dd43bd8a4114aa295c172865715262a8c5698ab1155e2bb2558c0f914a22a4c17287810ac22902551c0f914a21dd45754a9381f229443ba8a5515462b9c07c8a510f02290454982e50eea295455787a8954703e4528878114821dec52b893312c62bdc1e086570eea29543938ab50f952a4e07c8a510ef6295c49989630f02290457b83c10cae1dd452a8a930e4e1cac3e58795069d2a4e07c8a510eea29543bd8a5711fe258c3c08a4105ca195c4998af707822a4c3ea8ad113f92a4e57c87a106f60de402a84910ac9195e07c8a510eea2954172877b14ae195c3de87c71266258c3c08a4115ee096457387a50e560d3232bc2e501f229443bd8a570f0229044b189330cae2a4c551465785ca03e452887811482195c549c4bd0ab9195e17280f914a21dec52b877514aa1e04520896311fe2ac432b837b00aa2a4c39387b70aba2b7e24887a0959f0d042b04a9381f229443bd8a570eea29543e687d513fa195c17287811482158407c8a510eea29541bb89b906121dec52b87811482258c49980fd00d61b7c54e8a4e8caf03e452887811482258c4998657069a0d3c12c8a92956303e4528877514aa1e04520896312660de432b834d069e07ec549c0fd00d5195e17280f914a21dd452a878114821cac3d48aaf0ac10b9607c8a510ef6295c3ba8a550f0229044b1893311fe160c2c2805506f2195c39782e515462ac454987cc95632bdc2ab81fb06a12a8e1e183c100d52a4e07c8a510f0229043ba8a550afe288c32b877b14ae0a5c4e9829113721f544fe82f915450b9632b829f126623fc14e80170e621cbc07c8a510f0229043ba8a550afe288c2b4877b14ae1c742d7846d0ace0d1c3e887cd09820b9420a841715fd195e07c8a510eea29543c08a410b06258c47f858500aa0de42bf877b14ae1c544998657069a0d3c0fd80fd0aae01ac54987d109821da454a85210a292a4e3ad8a948caf03e4528877b14ae0ebc1df89fd0cae274a44bc7350bb21cca419c6cf0f271f4c3e446578e2a2aaa232c83302ab22ac44b40f995be29540aa8a231526295c56780f908ca195c51944658cbe1984104820b0406258c49988ff0eb611a403584b908de12ec28f80170fa21f2404380b3075e1ccc232807f010a0cec0a98793024a0152234c75b078616d43e8415595be295407c8acf0406258c47f8155091e162402a415595be295439b8a9314ae2b3c07c86610cb60824105820312c624cc47f8ac10f4211a419f834306760dc41bd801700aa1194246873300d613ec3dc807f012a05540a04a9395be295407c8acf0412082c1018963126623fc3be8ae3148211cc238846b002e01ac02a80ff053e1614572465789b213f432b875d14f22a944e9465792c62b3c07c820311fe2b7c52a865706f60154247837113fa2a4c558465795be295456780f90cb6195c3d38aed956a1ea232bcadf14aa2b3c07c865f0cb608241018963126623fc2478055022e2bb432b83af078627f403584bb15261f2232bcacf01f2196c56f8a550406258c47f848f00aa045c576865f0cad2b7e07c8acf0412082c1018963126623fc3b9877714ae2904239847108d6005c035805515be03fc14f83c302460d3a172c8670fee22441724aed8e4e1cbc3d187bb069d2b961a7813f0ac12b7e07c8acf0412082c4b1893311fe1dcc3bb8a57148211cc57b801715ab03fc2b04ab1959e03e432f865b04122ac452a87a706762b8c3e58a569563258c49987730eee295c5208af70f912a463f8888a8f3b2bb4438465795aa1f2a07ccacf0412080c4b1893311fe1e7407c8a570ee61df452a8a4101fa03fc07b806b15b22b1c02a86630b06130c2ae40f98f3a2b3c104820312c624cc47f80f914aa1ddc52080fd01fe03dc57b8adf15b201542ae849d0cc503e6567879d06920d2c57280f90cae2a443d487a515e619643ea8a4f0e6627f43ae8b0495231c9c57d87ca8caf03e4567879d06962b9432e865715222ad43d340f9959e1e741a4834b15ca258c49988ff022e2b1c07c865d15be04e4548872715612a463d187b70e6503e6567820312c623fc08b80550b0e0d2456382090e2a24cc331872d15b21f4407c806b0b662a523cecae5159e258c499879d0ace29043be877714ae295457e8b0115221c9c3c987c895232c044998963159e2b943ce85671482)) (q (ReplayFast.packedGroup 6 0x1ccc35987e10d921b0c4b4896b0e8e1dd43c688bf0fee224462982f7063230fc3b64c5392d21d1c2e582ed0336185232ec65d041d314633c8964989f1de41ae878c989b14ac3b44c4b85fe2c72598c77916612c2e5858c4712b931262968768988f1d243b48c3b8a5a255a603c96b0d861c3a585cb0b129e30ec6038c170ed5311657e88be98871bbc466c8cd1857233c4514c1780ee01d417b82fd0606252c4a385430142038a585cb0b12ea30ac4b88c3b180e16542b48c4305ee30bc4a98c45182e1da2622c77300f201dc1ff8401072e0d5c3d88b750f19310e61d876a98832dd43d64c178a422c2c61587dd12c6305c61fc53f128d30f61d4895098772c2c3a289749873230443e4c2b980e017402c857f0b712c2e603807700ea2454023804311c216ac3ad85910e6e30ac3a5894f1872251c2a180b901b6025428d874712d2195c2208b0b0e6530e63a5894f12c614fc3b882f706222ee44a94c2b9856258a5dcc07900ee1f545dc4c378d6a17443094c358a761da2619c4c90a76170a3f8c4370fe130c604d82c4985f01dc03a82f705fe0c444a789470172150c0704c2d81722e32615c769185314ec4ab4c27971e254a5e1c53f1785309617b876a86530ca4050832e98471d1c4b445e58bca1cca610c9570a761dba603c0470086301c61085ab0b1930864b18975183f307c4ac44e38ef6138a0e1c1c30de1307e3a28c1a983b19b42f44c1b8a661da23f6c19f0e4a18543f688ae906322e44184c1991a6225645c8894905305e4156882915f1305e03b807501720c740704c0b80ee01d417b830d181530562ed8662982702e44a34c118a721dba607c07900ee0bdc17f8b0112a5303629b89569817251c05c80e08bcb004400985e496af148c5ab4657922a23842ee8656981301dc03a82f7062203844a34c0792b22574602c52716ad1416160894a815f1d24057850498071d24600c5270edd2ffe03d80790d861a243874bf3883e137a445c4d309bd1fc6359861289c71adc3d642b392d62fbc159894717e6256404685cf0a42255c20f8af911161fc443684e317f71c643b44bf38a422f1e2a18bbe856714841598bc717792f3e03c807505ee0c0c5e74bc780f201dc3b487710e960bdc188894f12a60ed41fb4baf836618ea423c1b30c6d1fbe23b856685771f4c3d142b392d61484159867712e21fbc15d884696231d6c58847ef8a422f1a159c357011a2fbc4b585cf0a421fbc4a5830d175e0aca3f7c35712d6173c15d85eb11121fbc4628bf3108f0e044a9831117f61dba3fac7f5108d2ff635e861295532aa444446f789921bda5f7c52117de254c0b7876917f71dc45fcc74b129e1d1c4b482f7061e25245fbc07900ea06b40f14bf58d7a18525f7c16f16ae25745fa894902f21da44a587450e9625d44a78b5301722fba5fac07900ea1da43a3874b12d2253c0d6831b03c52fce4b5897117e31dd433b878a97df2fa44a34bed86022c725f5c293052a005a5f4c3130ee12f9e3a58b7897cb173c5f1c66f0bd12026404805697c30bdc3b84bbb80f201dc18482fd1776254a5efc521170121be437896897bb0c24145835905592c1603d80790fa62c125edc73912962f6618487708ff71fec0204bcd8e722f325dbc77b0f062edc4ba4bd7929e0bf458e4bc18b2a16645e04b09929e0bf45844bd585ee2c225e9c3af07f92f4639e8bcd979a252a5e7c1eb035a253a5e6c72b0e4e1dc43b4830905fa0c2c3a2874712a6253c4a4897512d20ed40d68ba69797023c2704bc9883e17a25e3c94b178b0c343b84bc386221db25e0c55d12bd1f961cb834c80071f940014bbf96ae25725decb6912e92eee4a78bb9876a0ffa5dbc3af12a12ed61b1878c976717a45d8c8890fde23143c4445d883e17a458a84de88b707cc0fb85530aa2039c075845d08b62b5a5d7c8290bd5217645d885c871f10342468432871b0e3c027838c85bf057416f82c2964f1cdc3ec8baf16321a7c5934baf8e6e1e943d1858916a92eb604380c097570c6c5d4c1ad03d52c661c28b18892f125c2498606974f0c6c1764ba595be11d25d1c7c90f9a0ee45494b7f88862dfa5d0c49908592e7624c843297332e6435186a517392e7e5cc86a10d3e2e76577805517370e143d24b998f421e8c1c18aee972f04bc09d83fc95df16145774b95876a1f325c9c38105812e461858770971f0c3c3b84b8d8a86146a5c5c30f0ed52e262968b56967b047424e8b3c970f09ec1fc4b8586122c225c1c27503d92e063a3876890b322ac42c4b7f8d9618c25bec1b305e12dee28f862b0e652de6290876c96ef1e245bacb13117d2dce3a8839d0f6121c6467887096e32bf44424b6f8e92174421c861296db17543994b6b861a1db25b4c7450ed1129e25284a696370c8458d4b6785220dac15f4b65864209ec1fb480f86062c723f5c0570fd6203a5b1c35d06692d8620584468d7f1d3435f87ac96bf1a6c02a4b5d87021e9240dc7f510352d6e3a2876a96b32c4c4424b0f803e00745874b578e921da25aac69f16792d4e3ae83b516412d461888b08969f2aa44134b4d955221aa5a5c6b90b9a184a59bc3a9166d2d260d68632968f0a5c1df834e968b167c3a787b0968716cc5a0c6dd0f912cfe3a2876c907b096c03544a7894e1eb21b4c83d06d1221e4618886967b1a8402a4b3b8522) (ReplayFast.packedGroup 6 0x29ec4e6874b19d2282a675c6710f1533a661a8a22944315b45104ce78ee61e2a672c56d0fed1fa613380410fd2208245ec2090699212e45e884a99c70dc43d14ce185fa1dba66fc081022602aa66ec16702ca0d32466c8cd0de1336e3bb856d0f113366112834c8c231acc3e8460b8c161ca43084cd784160d3266ac18d0e7a2d9a669c3030ed530ae2d587d096bf04b4088814e94f729ec3b18a1f0e86312450548919856224253dc31b166e2d7c53d80b919a3260c29f8a22999f11bc20a4b5f86360a5c17681ad1702289a570c8c1114922ee1aa834d022a2b82354c69d16bd1a9e35380530d51207e1338057100e207a426c8bb109933362e6874d0d721852665c1ad05d9332614683a10669331e55d87af07362722662ccc50ea21d5c51f4cc5939e1d3c4ef4cc38e921d2c4e74cc194d21d3c51b4cbf83660bd21e6c051009e1aaa1e5c55d046a045456f805485e70f3403283ca85d70bcc39782ea96931d845a44c4398862aea423c5df0ec2211a65ec5890b0e01525e1c745178532ee0288053071532e609f83ce996f132435a86710ddd32d616182bf023e029a659c3b3016a0bba658c9ef06b6280a573cae7004e183222ec5cd08b932161c08c84915f22bc392483d806a20f2657c6d107821f2a656c023004e13e2655c28b0512271a654c3c70b6a1f32653c13b0a3d32962e685cf14c5201e45d88069947103423b4b718c262dc42f44ca18fa21f241d787e098a7258c6268c0a96af314c4b18c0b0afe2d5c4ac4c0f8faa0bdc6078bb99772253a58ac4df162a17b264ac3bf05e9323e3ba86770f11322e3b9878897d7238448a8bea988b19e420f8789169b2d3426f486b917221aa617c6d30f912ed614b8732911322e444442f985122ed417c8c2e98431dcc33c8b4b188a1e2242bc8b910ad302e4ae882912ea1d146058c210ed21d8c58585210a3202e44a3853f12c531be03d80790cda1c3c38986c10c7a322c4b54c21929e31bc41489750e8a30844b14c8b8cee2592637c043008e305c2c94c2f918a20c41674c1f982e2c72580c07900ee0bdc17f82fd12a6252c3ec8b00906b212441a4c0b92ba20a44ba8c5312c615fc60f4829905225b46298b0b181615fc6348963192a2562605c82912da2c2c021804712c6164c3ad8c0b0e961d1c4a789690d921f441da8953185e322a605c7690ed6148429f8c170a322f7e4a38bbd8172253a414cc530ad2302c29088290afe150c4b88947177a25ac3fb8769118a1d0c3a587471172253c4b4888918de1dc44b2830d0ba630344a54bbd981614845de8bdf12d21d7c6298c0b105215fc29086ed16161b4c64787d10fc2327e1da8aa4993b1dec3d74c9b8cc20d4a64cc18d03c520a6414894f0e96317264bc089020120a64b18959105232564b48b7b8e8e306a414c76318a632544ac8c0b0a422c2c02e8047192e02e44ab851f08822c345e688290e66159c2ed8476961b238448a8b0c905302e43b18c990e662dec2e586570ba60bc407f896505ee0c7418c831f12a2254c4a5894905160d644144c9980b2010c14b829b0201325e2a58c0a992b010c02385929927174c6064aa5954a253a648c75f00261104060851e991f1b4c6384bdf97be302a606c28f0e7a1cca605cb0b181a1d8c28c80b9128e302c646c9690e8e258c640c53f0ed1302e6068b0b0ec6146405c8947017a145447089150882255c00b85410ee20bdc6058313129625240bf8bf6981b30344a74c63864e0fda606c74b0ed21dac60b8c0d12b1314e02180470b1a258c629895d189b1d246264c5399022c2c4b18c6312ea1d6c6298c8b92ae322629d877098d31f4c3648c68990f0a843994c8586ee0f22641cc190f59320602180470b2131fe60b8c0b129d31f62a0877098f714641718732915322ac4544c798a6e1da263bc75b0a2931d62e9818d0c7e1832639c39b0f5d31c63ad87c898df25ac3378bef18db173c2f54c6b8c7e181a607c2f71776303c4a5480b9016015a634c7590f91319e34c82ba98cb258c631c95718c31d1461a4c5f851e1cca62bcb1d129d314e60b8c2f129e30fc4a94bcf86262f3c4a44c3f8faa2e5256cc6c911072e044b44881910622020b5c16b077e253c1d7895315071d2c55547f78eea19c43c4465d802603fc3f7416b8fee2c2c32e87d712a6258c0b586c315061f420b5c95302d60d3414b8291129e29fc61f416b80b60114107816b02d21ccc541c75d0eb6253c4ae82ff18a519763fb856912da1974396872f0e861edc3ac834d069e25a40f78ad9150625ac35a85d118ae25c42bf8c5d92c6306c4ac4c578eea19c43c48aa39546194a541c65d0eba1fdc397834f0e5a1d0c3db834d15b2156403c8077008e011433187970d621dac17b83f715052b6602e805b00b2011c022804302060044009820f08ea198c3cb85908cbb1fdc585805b00b2011402187d118ae0d341a78ad90206004432e873295b303fc56c873298b714cc3b64c5998aa253a3fbc7f718af0a5c148894f129631563a58af48fef1e6c585805d008e011402187f712960e543eb859118aa1d743ac894f12d20bf454e4c558fa21ccc56c801301fe159c1aa865f08ed2b6602e805b122a238432b8ad90dc91fde3fb894f12c60dac4a982ff187d314e2958b1c987f30a458e47f78f36258c1b5897106ae2c2c2b4875d0fa2))) (q (q (ReplayFast.packedGroup 6 0x20226c3cd81135d361639882ee9b0726543b54d8186161daa6bfc0eb15ad35f66bc85890b0e2b1c58c87a292bf257c007800b001a228222dc8491132116c3294d7b8efe1e145254d798f421e941c28ac69aef0a640dc4d759a6a21d446849959aea0c3c18489949aeb266c18589b29ae735cc180830b136135ce4ca82fd132d35c63bf877d13cd35be14682cc9adb07f43334d6b89f2102c28d4d698b6616d40074d679a8a104c28d4d65841622ea6b1c73f01460dfc1604d619ac2265c189897a9ac30c0c18089769abf268c29d899c9abb1da43a2874b13bd356e09c81029ab304cc0a74d578d520154215860e9aab096412e816c9aa706c431d4d5199e6198a6a7c0690976353633589150419352e3bc877513dd352666187689a8f12fc25d84149a8b00dc019851a97eb17443a68bf49a2b34546a1ca6f0cee29826a0cd3513b6138c4ec4d3f94de29cc5348d3d8d6a194269dc139020134565378d1514c134e615989649a6f329433b85e89a2b173c2f44a5d9a2a29ac33b8a5c9a6b1d441d087b09a67130c3748d3180ca16ea697c02500460b0a696c5e31a570a4c3994d2980c6017c2dd4d278df61bfc3314d258ef21dcc4fa4d238bc21cca690cd210a7615044c34d21942214fc4c04d1f827a031268ec5dd0c61058e149873302c60afa68dc2c1058e0a4c0c9403d80ea00f268ac6710cf2296a689c005000e0a8267bca4d0a7e262249dc93b146614bc4c34cb3989216442794c4989f204842794b0b852a1cca490cb0b0afa24824a2c0bd05dd25063bb877913cd24f613f822f0446199249dc52b0a7e261249cc8d90a56243249ac8a10ada2362491c40d084a248a48fc73f00220a5448f49338046009c27a492f937214ac4db492d854200cc01a82ea925301440804927806e00d431d49238cc62454358491382be244a490c5550b02245402a491f8136246e16182c10462064a48cc9cb05320a6c45c491788e6105248ac663045219aa489c225032124263a38c48802f242400b490d91f2247a47dc8f51235237e477891891bb23ac48b48db921a245246cc8ff1225233e48888d89187241c46748b991e6230a45bc8e7117122d647188b69167241445a48b1920222ca457c8e5116122b647688ae914323ec456487b8ec232ca035c8e100d5210e47088a080db237c43d4031804200c2014c8db0051006600c8842807f093468a403d804200fa015c0210079006e036802b003501ae46e806a801f003c035400d801a01aa005c00b00d5005e49e8016923f24b400b491b9252005a48cc923002d245e48f8016922b250400b49139266005a46cc945002d233e49d80169187249c00b48b99236005a45bc917002d22d649c8016916724d400b48b19232005a457c921002d22b649780169143245400b487b9226005a030c061002d017e02f8016806f00dc00b4035806a005a018c031002d00a601480169087236400b406380c6005a019c033002d01064218040904b210c412405790f6015a42fc87b10bd200645088008ff322dc3fc480d9172203243ac8c3115d21ce46188749073230c41c4805919e2012424c8cf10e520ee424883a8e4b22d4392481591661c92406c8b10e492016456872482b720540ad4057901a015a020c80500811ffe3ff8040900320040204ccb893a0152569c5e315a5116e3c1845a96e317345b84b3d80ee2cf22f2c0890bc930461868c109923003c6484ba3806e2e8a5cfc7d9173d32fe2ea8cf696971d345a542df85320b7a5b7c6b516dd2d7639c8b5c99670a6465f4c938ec2344a5ddc76119952e1618e8cb296730a4459c4ae38ec2324a55dc2f717752ad62958b84899700dc57141478bb62ad2037c06f028d099e3bf8aba834301c4133417b803a05ea016c02d034110ee017843a8847007c211403b80e6132a00dc01b007534663b98ab69a2f1dcc5584aaf8eea2aba68ac0791a2933561908cd498eb1cf463a4b61806e2d825ffc7d317fd2e860138ba0987f1d7461f4b9d804e2e725d6c0331759111601b8444889300dc2244447806e111a218c027086100fe018803e89a301ec26844cf80f6133a052c023014902a601180a8814f008c05340ab804602aa13fc07904fd09f603c827c850701e4141428580f20a120a9c07702a500f6018803c829f01dc0a74a93806e2a4a060c0330181030e01980c2837b00d40de41b7806a06da062c033018910b6013842c850301e41404199804a06620a8c07702a106ee01a81ba837f00d40df41b9806a06e2219c027086510be013842e886b009c21a4197804a065a0c9c025032506560128194832300940c84b5f80ee2d7a66fc02319bd328e2468ca2871f009c1c74d1584460a02689c29719950c1e0a2830707b93446238855c9a1f11c43344a7b94f6288a686c4430c75342e0c480549a131a243d14d07829a1002682c53b14151c2e38584b70e25340e17b8a9c9a03098c3784ced8a7e1dc2225c44b0ddd29ee53d83a9139a0ebc517875119d922ae23885db0daa198a44fc8ab113d2dfe3af8b7e99ff196c2b248279172209a5b5c53f16d533f63af87329137230c44d4cfb8eb21f2a67cc53f0ed933de3488663091a181a67ac139069d2cf63d18b3d0f4933ce345868d00a933c6101834c99df1ce43d14ced986a282a403c80700ad33a6114820e9007010443d880294f7) (ReplayFast.packedGroup 6 0x6fc25e84c30d66238453b8e1111d6002400380050f9a1c9c68087ed0eea1e0c46d8ce3115934063ce8009000e00146804e118d661e740048007000a1f5446d87750fda34061468289115a239c1b5834c94ef00840048007000a009438e8a770faa236c49a876b0f120bdc18088c711ca22a468081e2926b002400380050ad2157449a4a778f3a01240048007000a1f343ad88f909ae22842b381010ed60d3417e836b11cd238603586d90d9e013402586dd0012001c4808907037e00144598017097a130426186b311d6238402483af0f7e1f0c4768a77051a1e0c3f68dfd91c2002400380050ace228426b84d5121a23ec6fe851f1c1f150c06047ed8cde1d542e88021004a20343f688a711ca1bc454e826384c6383617b81e28fdb1ad42e887ec9c1713542704e05867e0832689c26f04c11e7647f8009000e001470287710ed21d2c46e8007000a002414788b70616239418688e30f3a237c17b87450e8e1d244888905121a344c0d68e0981720baa703c1a907620baa3cec009000e001418482ff0f3938160048007000a1cac01380230a4214cc701c4f911f5380610486649bff23ec656cb79195931ce3bf8c729a270ebc1da8d1296570ed459544db861605e42e785eb110a223c402882b0562136c3b74df3827e04e41a84db982760362666c009000e0014665c53711713086223851e9797019c2234b718f9616d42d983b700d52c3e01180211b711e7646e828f11cd14d640288be815f22d429184d3015e1e7429a4afb8daa353257bc4bb0ac9228e099815090a31cbc16082bf0f461e9404e82331995213e349869100a9212e028804f0d5d20861c3838900a91c863d187a1070e0e2457d45bd86f20dec65e805509361e8227fc0f70ac913761a7822706a9120e27c8a2e83f3090c0ac81f888972cec1a9825719d1108e39e818d0c110c161b1830502f2101220ec8871149101644488270bd61c841564249877e0d320e1c18d0d261a4415f82c3023e01520abc0f913d101c64b1800d00162362017c5db1795007e3b986790b9a1d3435c81570f5e0924017861316e230844498895003e122444388c1114e2bdc3c580710de2043c10f880307ae208c0d081c7153900be35c874d0ee6055c3d685cd0cf21074255802f114e229444488c10bd21e2420281c3109e10ec27f876883871224425842309ba1da2017c7730d721d340ab87ad0956107401787af049204ac2e6867900e21bbc40387eb10c621440e185e91522231c3c484850b7a00ea0e1c4ab080a120c21d859f0075055e35c85cd0ee619e446988d111aa222444a88c111522bdc2f48b0f199a070c3c4878b00e21bc410f8157091208f408787fd1006208440b81a11a3205ea20ec6b90e9a17343b98679083a1eb446988d5111222a422585e8883b1ae43a685cd0cf2107403888a7111217a42268768883b1ae43a68679083a1bbc448c44f0ed1107601786b90e9a17343b98679114e2294451888911822c4c57b85e9161e1e243c587af043e107408782490ffa37ca124c6b90cf2092411f8ccd11221bc26fecba30a2937ee1918b669bf31d6c2d98df78dba1f426fac135018137ce255812b15592cce27b84f902462cca576cd6315d92b762e88adc893f17fc301849e9a9b1cc46a64df1801a003c0194def8d8218ca6f6c7610e65154e26a85529bd709e4387483b9076232a40ac7f3102937a611a838a9bcf102c21746f5882212e4222407397ca2d64271407180e601c437a46bb8d761eba596c6a316591c7e20f8be48a07184c38f85028aef15dc1b0878c90130a6440446818d021e2a0e1cccd0cf2070c57b4de5881a378e246842e8fff129c27d47f98ff21ffa6f0c54309ed2d3e39b857f09ed0abe5a782ae9bbf313c61c85c29bbb0a6c14c88de9bb70e6c3d84dd9897211da6e7cdcf0ab9375e34386069bab183c48986689ba30a6c3994c2d8ec630b22b7c56f1ba1131e26386730ddd374e14c85e30e65374607385529b9f04e42b24809835e0bb2253c113010202921d2c7350d1e1ea210cc35f0f16086419943a38f620e8c1d2878d0f12170c253835f090e20226e6c7691b97365c4dc4dc98916133a6e3c94b0016003c00688b69b8b14ac51f4a218ae628826e1c0b90ec60bba6e0c56d0b32313c5ba87b090ef14ec50e45798af2200443b4dbf801e002c6dec00d115d36ee2a1876301720bbc5c682eb0e560a6414d84f3081600d26ccc7631b3136e605c80de9b6f14ec4aa45a3885213ca253c5a3094d36d63d287a30d4a2bba6d9ca530d6e29426d8c5d50c112c8e0b2820c905f20bc46882cf0f6202b45914daf85320a6c4674dad8ec6092c0d9851f0b52368a125c1b30886368a120c241049607226cac7631b29129e25385c29b57107c2f74da98d7228026d3c5e3040219926d2c13307f9368e007800b006921e62ea86930c1d15ee41382af0eda023429084f68083010443c857a87971e943d083cb0ac1368656387a29b3f12ec6514bcb8d8218c229ac535179535f639b8d7c9b3b35cc3b54d9b8ec62a7a6ccc5431b2b02e428c4d879b2a361c4e24d959b2a268c6c089b89b2b36545b48d978a7626d224bc497099d36563b4876b0616357a6c9c0b905dd1f9e0cf8bf4824f049c3f34d9190ba1fea6c7c5d10d7a21d446887ac9b1b10a420a4d8b925e1da26c4c3a50746)) (q (ReplayFast.packedGroup 6 0x64c19288b49997001447f8843158e0e2439c8035006e338c3d28ccb11be33343b58a9d0e8622cc2ed86d30c75338e00288ff10862b1c1c487390b12048447d88d9058214cc5f04ce1800a1ce44218ac7071223fc3d28ccb11be33345ad88ce999b0bdc18882c1013a22d2665c7d5033932b62ed87590c7523fe0028843158e0e2439c828f11ba1d2c47f87a5195a067456b4cad851e23743a587d515af2aac46f48ff800a210c563858911c723ec60d88d8833b233c002874511b21da40ce87e58a4224e43978d4484831d7c31d419d96b6306c17b8d6311f5012e0028061118633a43f28c9c80930d8c3c74023833a090430a402182ee05cc56b4009876a001e18d82ea800b00840048007000a332c00280070012008447d80490012001c00288ff127214fc471804b01720c740114b0f8bb61b5c70049118da61f2a482c7d30f9523ae39b8732804300843b848e5817e0bd23cec3fb07ee1c143ed404b80960122140c3b30185012e2a18b0e804b1f4c3e6402185ee01240258021004a2e04482879d11d623940d681e303d20944320828112221da2475c79d009200240038005061e1da446f874511d51e760248b81120a1d8417b879d0012001c0028bbb05de22bc189876911c61d2405c890c922301243ce87470e8a241448883b5177530062ae84c30cc52e1e31d85110fa12dc6317851e965718ec49ac2e70a3d24ce3e886fb0f9923e618e88f581722cda479c7d711df1c9c59548ed84b606e2475c3b51221239e1848a9c809323ac3a58048809b0ddc16240498ed6013447782ff11d5009e26a857109c1008e0248027004600842a180db09f2228c393851890eb190431947f984120d5200dc7f9003520fe12f83d0906b08241e08354905f083c1a944658d6e3272157c0e3025e0312035c2af0f150136026806b12221e74011802508ca239c1b582bd10030bdc5ad47ed836e18ea232c8eb00d611944884681897218ea232c2fd16b50d961a68255041d0b3e1b28680815f1f645c3404d91d601ac0268005000e002446d8911015e22dc17e82cf0ea233343b742cf800e001400480af116e0bf447d873712221d4465640af8e72338a026c06b122223b44758009000e001447f80af116e013423287ec809b00140048007074223fc3a8877f1b8222841ae8787009a313c2b4857311f624cc2908ce0809b1c9c47f877f07420a343a880490012001c0268005117e23045898837168a34d419a890d0b2a03942b0859309ce0bf441740af80d6244447580af0e7e23d429982ce8a3b0bdc62d42cf80d63572057c7510f3a008c0048007000a009416182f7064633e445a406b91d620fc05783b7077201ac2d982ce87bf0b0c1ef82c4859f23e43ab8005000e002448340af800a001c004883511b620fc2ca82cf11d6147439387cb11fe23cc2d588f91a3e24e4400874b0012001c00280af11f61cfc43a4901880e117a057c0230042002400380050ae624041f983ef06d6036405788b692031d2c0048007000a240445b82fd18b520063a588010e96002400380051202338445b48f38e9623fc0028007001201246ad88f3100221d4480c79d0046009461282bc9003012c0248801072523ce3a58009000e001455f887595ea22da28ec51d11d520d6475883508ca002400380050e720bf445b483591d60b3c41f887511f21d5c41a8737180223d243ac7d50eb62dc241ac8eb107e0b3c003800500121d2c3ea88750f960edc1dc806b0b6620d241fc2cf107e23aa43ac7430eb621d447c47ed8012001c002874b0fda37fa28ec74b0a3920fe0038005001220fc62a88b6907f1e740118025107e1c9c3e887c907ca0fa415e483f8f3a008c01282c3058a24041ef87ce859f23ac16788f30012001c002874b107e241e49c8768907f23fc47383b90eb616d43e6890110031cfc60d88f486cf200441f836692031e74011802505860fbc16248f398aa23aa470c5b10ab921d63b780270046002400380050a42149c701483592721db23f6c74b08ca316a392cc3511711476232876a859f0b3c36f825304ba23ac0048007000a22cc3aa8021004a14044728c2503c514063aa83e186021daa167c8eb00960024003800500d61b3c26184c1097a1b7436c88b3037e083c3f688e10012001c00280171166241c359879d00960134480893507c21ab439a8d2f11da1e0c0048005000e22cc3aa85d1002e0b3c3e6875b11f223cc43a889316dd0b3e3aa86b30012001c00283970f8611943928875106a224c16786130ede02b428085210a3a2432697c3af1a030dc41a64ce38f3a008c0128381058911963ce82f705fa34bc47343e18eaa174401380210012001c002802519c6236c39a860f0f461cb41b883810f9a23b445b839707c20f7c0f188af033e0bec30a84651add338e2e886710eea1d54479880d10ea229c4498a778dde1da42278612926b00240038005051a34041d788ac92031d5448385d10012001c00280170faa1efc47f88db1a021dd440688a7196e23ca470c9070012001c002801711c21f5447f88db126a1fdc46388a9196e22e2470c79d00960124013804d000a00944708101075e1f341a6872d0e4e0dc4356860e91c3002400380051bfa159c3ad88a109ae23e23f6c06b0db2241c0048007000a1b3c00b89010cde1b74459804d00961aac4758755041e) (ReplayFast.packedGroup 6 0x16644b14bd58a5613f45ea8e1e9c4313f41648e1f0e92309270fc07700ea016470c4e1d80f201d40d6831f03d5386e03b807500b6016402e80e101b60c9418f808d1b8e253c144836300d5386607180e100fe031231cc72d0c71385e2cf89629c2b1cfc709c0a109ed0b1e31f82c69c230e145634e0d86ee0a441a649118eb224426f1c66f0ca120365538de285531e34462886b101a1384154876c9c170bc447682ee9c0b1d3464e4e03841619a26f8c2c3057e047c6f84e0185220afc6ffc37306ea01526fec73d0526176416182bf0c12183408f849b1be308d402a4dc1853a0a7c46e46bb8e5a199211fc23f0d7521c6397834f06aa048c11380548a072bf443885029b77097c1e980670dcd36d62d680fb0ac136b62d584749b47127409180549b431e943d0837b16a9363e56383890f4935f60d586329af31f545a18d671ab616d46b7c3b90f99359e3ea86df1acb0edc3e5445b8f02116a6adc94f001a002c00788dc9aaf1f6413d87129aa30a542ed872f0526249c14782911a9a124420684110c6218ec0db8c75058f190435842bd858e1cac15e4d4581421cfc1604af795ee158245ac947001a003c00588b48e43011402183b5077e0e2a002c0050e4116f600285bc95db00145764821800a2082697c0051be12cb60028b2c909f00144274d29800a35f20e1c00503852cce0028b32879700141e54d1f800a36d2685c0051b75092e002824a99f300146d14cf3800a36b2674c0051aad338e0028d7899c300146b24061800a0182669c0051a5133360028d5092430014490405f800a017a019c005006524b6002892c80c700140314035800a00d2665c0051a8900de0028036924f00144934cbd800a359a59ec005167932d60028cbc8d53001435448bb800a22ea64cc00519e52f660028cb496ab00145aa4b27800a2c9a5ccc00517312c660028b18973f00145cf4aef800a2bba172c00505c92bae0028aea80ab001402a4ac7800a2b1a5e1c123022e0d4249cc49b085d16963be85a50f5923fe24684749143089c702479f822a0402131c2630f3d21462908bd88fcb236455a890c8f3f1dc417b8769000a1cbc3988035006600dc3a587450e8e1d2446e88cf11662434175863b0a3b1f1c28f4263800a1f92025c005006a00cc47f804b051e0bc43b08763116624e45c0404b800a23fc42887d5119e1d1446c879f002e1ce41c0805f00c2237402588ad07a6098c3d485690a3a2ce45e188c30d6e099c46b8881193222842cc8c3311712f0e00287390f52233c3a28063178619a42478c9908e92f0e002806100c6210c39885db058222cc37481210cce14042478d0b115d2ce6112820c8a3b21443ea88dd119e1ce41c088ff0e8a23641638b390142334c45a426391fe21443ea88cf0e720e0413182bf000a23fc42887d5119e1e7c39c838100c2210c0ce826304660b0428e88b1031a2cb413f811907ed012e00288ff10a21f54467874511b21e7c00b87390702210c1488b670582012c469886b19961ea40ce844b02262cb45e14ccb800a0234148805f108615a40908c991142040c1a98225197a23ec2998e0a993315fc59ccc1b11f5012e00282910e8a1ce402f884300961ea40908ccd11862ce41cb8c99168a1ebc48686b91166176c67e4c99800a1d14421877d11422bbc2bf818911f622bc2998c98967300141488b39069a332c0814ccd800a210c35b84e3193a16641cb88a1069a332e1128aee80970a440ce804b0d6e230a428c0050f3e1ce41c0806110a2332c190827f045e1e8a665c00510a21e7c39c838100c2210c5ae87a3033a08bc24e827f00aa1aac090818d058d2f0e28e88b090a31ce41c087a5000a2f0c39c838100be00d4019884311fe1004665828f05e221440a74ccb800a0e0447f84010e72210c5e18da10f3e017c01a803111ba1e8c596849d0d5608cc0f182bf058e22bc397814f01ae02846a28a7917d93266180876c978700141c08843009e2b5c200831511ba1d2c5ae8cbd11c52b5e39c8381023a1e923cfc79f11ff0c5446e874b064622d417b8cf911b1200608e814e8f3f1ce442187d907021e7c13d82790f46001439c8b550d32346c09087a48f3f00143ec873907022cf420046f98642326228ec01711861adc3a2866d0bce173c353851d16b60014461877b0d6e2ac41cb8745006a00cc17b82eb11ba0e841ce82fd115a237c45b829106e2012a28ec8d311aa222445485e90ed21bbc22888b884c700140ce88c30e8a1eac336806100c6210c398872f05220a3c45688dd0742098c5968b551162005c37385cf0d6e249c64e88b311a6222444a85e917fa2e0422688b884c7001439c851d07121e9414888ad051e23741d0872f0e621d143d5819d118619b401a80610062018c37c80170dce0f3435b8927193a22cc46a8501115222bc54e86f1031a098a37cc7450fb22b5a28ec005033a230c3bd87450f5600d401b806100c6127428e8731050e1cbc14788dd0f3e16242c288fb11b2228426a85991b1e22cc31d86370df21b9a3cfc0050f5600d4030803100c6210c5aa80550dce08cc1178927116614044578e0d16b51476002879f093a1ce4421851d00aa08cc40082be8a3b1e7c3a287390b12048447d88d90a3a0b020cec0050e72210c3478697158e0e2447f8ccb119e067467088df0242236416082c51786)))) (q (q (q (ReplayFast.packedGroup 6 0x11402386ab0f4a016c02c8bc91b5617340b7896912222fdc6424b0592c614ec477cc6512ea1c8655d877089b7258c29d8bcc80f731944ba896300f601e402d805900ba2ffc4b58bbf12d21d6458286c90c821c3c3e58957129219b429d87210e6e1ce44ac8dc717b6254c4778c3d176e253c3a584da8e43258c5df896918ca25d458289570a761b2432089490eb21f2c5ab87a50e42309e4078c268e43016c02c805d1b8e1c8455d8c568e3b31944ba86790e3a25b229ec53d19192f3e29f8b80901f1f545ae453d8a7a255a388c41f0ae62eca29ecd770bce1c445e7864d18ca25d403c8075008a14f44a781ad076a0c6c54b81e3051e0a640cb453d92c614f44074e17901e253a5e7cbcf18f91c4663289750e221f5c6bbc95317d30c4463e471198ca25d436489630a7a01ec03c87110c822fa44a44d39876a2e9a63fc2f706260c44186894912a6252c1da828f1775314e4b1876918361dac290852b12b231fc4ae4c3b8ae6322a614cc2912c518562e6861487b7258c3b587690a4214ac1ed4c0982ba064a603c7dd0e1d2fee208844697bf1a243d04bb58ec62ed2491c42912452ee6374866497630bbc6bb82ea972b1164336866296031d745ca4a9786362eea4afc5390ee121be3bc835b0f1512be05382c4894b129425786ee900b11cc2ae47e38c7e2a5a32bc65701b11bde39a87a08caf18ec31881d50c990f6e17f8c0906222f7c4ae40278fc625644b185330ee2258c1ed896d17f620144b48657004e25c4580894f0dee254c60483110162251a37bc96307b625b401389711602253c17b880512d2177c4378b57008a303c5e08975032e1d145fb8d8687b71f8c4ac853310de25944ab841f12be20144b485db12d6009c4b885cb0cde2f24264888d110e220445285c70ed21dc41ed8ad90e960bdc4a98bb912e90f6e1ed86f692bf2fec023805d100a25a42ed85dd08ee195c013897110de2d5c396872900b601640228595176215744ba896312be31a42cb86ab12ba1e8428c87d5016602f44a98947129e0c4454d4bfb97f6251c40289690bb621bc69c852100ee01d43b4874b0e921dc44a7895d05ee300e05c80d897f71f8c063854a97df0b0c03f8bd897ab104c2234bc18fb22d7258ec2f503aa0bba3f1c04710de389c394802712e221bc5ab84fb12ca13cc15985210fc521be2e98969100b1d1c3b485210552301a013cc53004d135e07f8352855330ec6054027804e301c0138729008e0aa44ac84f309ae389a154c2a909af174c44142a992c615cc154808d12ca1abc46287690e2a135c3c446af90d614165fd84e08553009c4b187310e52172c27b89590a6615cc15489470a0a0bdc18683130622252c4a4895305820b0c1b5835702de06344a889650ef21e343f188c512d622242a3c6770bd51416013872909ee25642828c0312b91416357802712c61ca427b89590a661cb428c876d163a1d1c4a78969017a195a26bc6770fc625aa154c077004e258c39484f712b214cc03a80e301b60bdc154865710dd0aa60138963016602c45ea895c804f1abc02d805900ba011c29085050ba617542eb85d912d211dc42187470aba257c5e0895d0a8e251c0138959012a0aa2013c94709ae175c2ec88430baa25ac3ba85d312d21d1c01382a98eda0a9603c807700ea016c17b80d90162253c0df830105fe0bf44a489530df2252a013c5710b96016c02c805d011a024c013876d1b8e219c15482a51009151e5e085050bae176442187310e52031c5f782f7061a0c4c4a58949031a0b0c04d854697df14142e989690e8e2de25e0c05d0d5e14142eb85d312d21d1c2ec88430a422f044a3876d0bae176442185d30e5a0174181894f017a3082282c5210fc614125e0c72d016630823f1c5db110514164b285210e621ca42e5896b1a722fbc33b87690bd61d1c5488969118e1dc45f882f706ae1f8c28246af8d5e25d43a28ac91781311e398872d06360bba603c9570e52011c29b854112b2251c27984f7012a103c71385d910852f064ab86af12ea311c4ae874500ee01d43b48b5b0a6e150417b8959128e038460b8bbc95b31d1403946af8f0e2b643578969177f2efc4ab46af808a011c2ed85d30d5d2efe611896295b3301c5df896d1782255c4b1853b15b21f5c4a98c2312d2326e3208c51971e2522611c53b17012b6603d807915b21c3a5dfc729177e13cc4ac8957184615cc4b14bbf8a42255c6118bbf00b6016402e85ab1c46257a611c595184623244408c3312c5308e3fb896b0baa31442f085e310861cc402d805900ba1e243c787770ef20d5c4af895101fe326c2b24c0792c6011c4ab8e27186a174c6114bb38cf22eca5e0c07b00f21c343de871297631cb402d805900ba011c2ca8e1712ba258c28a85190b322f04209895f08ee15842f18085108514c607f8564883b132420f86ef083a17a222ec5730a62117238ec07b00f219b433b8c0688bb107c22e85e90e3a2ec2713c40f085d2f4e03c807717a5389620789389c3f0ffc1d78392987b0a241458c3d129d1f8e02285df0ba6176c02d820f18a625944b586570e520d5c0238e1f12e21e943d486ab0fb21f4c4a989750e8a1f8a70fc73106ae016c02c805d0eea19dc1b1835d12a625441a6835301fe0e5c1d783a912be25d44a787511c3e234446087891c4715b44b14e1f8f62) (ReplayFast.packedGroup 6 0x1ec4b2804512c614ec5e84045804e01ec4b280590c0e01d4022804700ee1ab44b1853b00921dc45b48953181e25d203bc07b12ca19b4347807680b3258c02c895d0e9214a43b443058eba0a5c1df82ec82d70a3c3b180b906320bc203cc011014901d603d89650cda1a6403b405b851e2f645f780111c15016603d896512c6016c02c805d0a761dc403a8dc706161da44a487470c7e25a203ac9630a7601244a9877105ee13f4605807b12ca009c39e807512b2305c279894f0a860a3c4a383131292063430782bf0cda0e0403bc04312e101d64b1853b0092254c3b8876916f62da43a5896912ea253c63f8c1316a501263b8807b12ca0c24187894b12921da40c68bf8808701244ac804312c601ec4b2853317a1010e021895d0e92258c02489590a461da2021c079008601244ac89630ae614cc18288c510d605ac03a808d0a0901d617b807b12ca01dc03a82c3031a25241898301128e300c4a74305808601244ac89630ae6009c6458975054b1d6c3994079854a01e40248c5c80f3017402d80591b8e01ec4b2807900ea0c2c17e83090e8e25244a7895312d218fc5d542a5809225640b5c96300d714cc3b84043809225644b1805b00b20174299816b1b8e010c4a8829717ad010e0b5806b128e01244ac89630a661e1c022804306620e4c3b8805d00b601646e3807900ee01d402182f705fa0c244a7895305360fdc05582e301b105ae024895912c614cc1478aa480d701244ac89630a6601ac4a5828f1c2d01ae024895912c614cc143830d011e01ac4a8829718ad01ae3bc835d00d5012629e896912c6016c02c805d0e8e195c6e3804916d6251a024c16b0a7a0c1403d89650af606044218095054a012403d896502d60c142bd8181108614f404a82a512d21d1c03b807516f2038a2bdc05d00b6016432b8dc702d614f44b48747060a01e403a857b012a210c68181e3034a2ada2bdc30511de0bdc024c327063e254c4a7805d00b6016432b8dc705120d8c29e89690e8e258c03d89650e760124462857b156a302a024c05d00b6016432b8dc700f6259439d804917ce13da477c53d12d21d1c03b80751592038a32bc16b060a01ec4b2873b031a2fac32b882981421e3e19282c28caf14f44b4874712c632044a3416b8a7a25a43a3807b12ca1cec214865709fa302c56540498ad2322c0248c4f0f1e25d44a9895106ae05ac5e9465792c6257429588830a7b0c1403d89650e76016c02c805d0c7e14f432b8013085231d46e3882912ba1d244778a9b09f2152470e8ab795ea253a54dc07b12ca18fc02180a509d23874710894e91df25744b189570a76017402d805900f6259463a8dc70c7e1cec27985491c3a2c22414c07b12ca1cec021882909e613ec2a180a48caf14f43ac830500f6259431f8787004e016c02c804500ba011c32b81ad129e23bc4ae84450eae18c436986c90d5a108c57a8dc691df0c1432b81ad129e255c4b1853b183d195e4ab807b12ca18fc4b1807900ea07ac17b8c888bcf0d743c5453d98ca25d226dcc6112c511763ac8732860b25241828c290ee21da4189830b061e1d143a489471296254c26d8974860b25244a7874b07c10ace0b381b68553173422e407b8a7a251c63289750bce009c03b8075008601ec15487d3060a1d0c3a587470e92253c4b4895d01720acc586828f053611045c6851f01561ef432b42b398522f8429e8947060a1d2c4a7874912ba02e43a3896900f631944ba82a900ee01d407080d9056623bc3c88af2860b31944ba807b05521f5418248ef8eba009c02d804505de0bc43df83bf16461992376c15f03250f6e39c83770f510aa603d853d128e0f6c37687e111de0c744a7874b055123be03d83db0dda1f8429e894711de0aa43a1874b0e92253c47a895c8553017402d80590552314c6e348ef80ba016c02c82a91b8e01ec1ed86ed0fc231944ba807900ee0114021839307ee0ed462c42a980f60f6c37687e10a7a251c15487690a7a251c63289750e961d244a784db92ba02e45a943db92da31944ba807b0fae254c26d83da8e3b082c33244db89b631944ba807b0fae254c3a389691852326a26dcc6512ea01ec3eb89530a7a251c26d874b0e8e253c4b48e1d1852314226dcc6512ea01ec3eb830587b6254a03dc53d128e31944ba807900ee01ec18282a909b60c8c64f83fe89b714f44a382a912a6136c62842a992c6148429982a91c2a256226dc53d128e0c9461484db05fe253c1478c6512ea1d7429e89470ed22e043a4896912ba06b405c82f089b730a43b8430592e21c74632897500b6016402e8dc71576136c4a98963060a252429e89470ee20f6c55a85210e2a1d2c4ae8bbd1c350c1618288c5156e1c543b544db98ca25d402e805b00b2371c55d853d128e23bc18e84da91df01e403b80450086387c200407b80f6255a390c1a505d9136e54d894e80f7258c632897516ae14ec03d894911de309c4a5407b98ca25d44b1853b00b6016402e807b0e42371a03dc07b12b2258c29d853d128e01dc03a832501422f1c071407b808a01ec02385e718ca25d45ab84db0f421aac33689630a7625b42648027083e2c144a5880f12a62edc446888710b622942298b810ee21da4377843712d21d0c5fc86b3195a073c3184bb78a7a251c03d8c6512ea179c5ab84db0f4219b4582894b064a)) (q (ReplayFast.packedGroup 6 0x11ac02a4d8b85fa0c0417f89bd134e28040c68dfa99e30de46784d778e8e1d2c4eb4d69862e0a3c65649e793ce25fc17f897a93cf0c4418189c8931b26341888a028f031e0c3c089e69aa71e8c3d08587104100fe17b8d4f0eba354c1788a210c7610fc48680c30c660bb41da87c913f60bdc184830f136e2684320817f0fc205b439c803f0586032c0f14d538e620a6c14c807b0c7610fc4864d4f8ec20f145e94d4196ba08cc24e86aa99071af46418bf48d3f1e943d0869f1041081e103800c9a6f07bc0b64d35950e1da2697c74517152f760b7817f17ba26da694ca870ee1347e0d981a50c95340e1a98137020533e61b7836d00a933d61bd8cf386f20152674c7d319350ca615f832905892a8e2e78bf10cee2a8a671c9a1061e27ea670c8d1107223ba666c34917d5332617b82c31ae5331e36286c7001532f665e85e10bc622ba65ec6630cd209643628368804f009c7084cb5804e368a438c02710e132b60138df0993f009c7004c9b804e368264cc0271bf9001601380048b7b009c2de4aed804e2bb2410c027104132360138d2e965b009c596484f804e213a642c0271a51070e01381c29667009c59943cb804e0f2a640c0271a3d092e013824a98ff009c6794c73804e33a2637c02719c531960138ce098bb009c666400d804e0032005c0270015003e013800e98b3009c6b44c57804e32d2354c0270d512e8e0138c9896ab009c5aa4b27804e2c9a5ccc02717312e7e0138ba29633009c58c4aef804e2e7a575c02715dd132e01384ca85cb009c1724ac7804e2baa015c02700552a4e0138a9280ab009c02a4367804e2b1a110c22106cd314e29b8a0c98a3009c02c800b001e003401b858e8de717342f442658d12199a123c265048e1bca61ec0270b0215f402a4c298a8613e2613c0a10e7e047427b482d814220b22a3c5cf0a8d307e1188196982f01fc06180330a2a1054276843500a2029a609c0270056078a607c31f1b25302e3e5896d05e9300e0138cb50d592b8624d849d09f5108e013818d0e7a108c306849b1be125c6539839d1409067e4e9819f149d223e0138dfe905b009c6a282c315da20ae11881230721206e11a82330579185e04e83231a35185601387cb0f92254409f83c51b7d12b60138ac70cc90f5e013805515de119c2ae4369804e003c6de42fb804e1d84178863712e218ca168c52116d10b3633887f715c21bba158c56716221574156c1171609087628c81c980fe0302094c3c1069a09643e8410d827e33d2011c2fb033e1d542e681790bda22144478afd105a206c41586150c2e0b34168802303920ab415884ad025208741eb810d100e0da25ffc72f0e6218dc68e8bfd84ba06da5fdc57d0ac92fe6334866304b208325fbc6630cce178c5f5c25704192f9e0138d8f0f412f6e25c841108e92f6605e82f4830306046aa4bd7853e0a7445b4bd38dbe1f425c3c92f0e561c9c394874b0e921d144d889b7138a06b417a8df9017e371c36f8b86960b04d45824bd189ce15825e6c0f706a524be6e5892e97931af44df492f925e2da44e24bb7827e04dc2b0492f925e2edc2d989b70e92362a5e3cbc913612ede59589b10e962edc5e34b2b878e0f146e3492f979a0f1c1da83c51b8e2f4436e8b2b13661da4497876a97a32f341da89b3137a1d1c54e8769125f0c4429089791b2a24ba5e6c9b10e9637325e4c74b178d2cae39387290e961d1c3a489b1137a26dc2218b2a978f29fc3b54bbf8d9e1f225dec43711052ede1dc83b71b8d1dbe6b9876e817702ec02f4b7b89623722169c3a1051a0b4a5bac77319161d446204b578e561c9c09e813f05dd2d0e6398b7510dd2ce63ba8c41191d2c8e24784768a6b14d43c44b0d82760f22585c5670aba045c0804b09809e164a582c08502012886013800b1a5d15c65108a230ae2290255dc1a905d922ee013872b0e52082445d4ab5878a2ad255bc5b30db21f2255ac6db0f952a9612f86e49537009c006800f0016236a4bac66d0cc629724b8c13b152525b612e8059804e01624b5c0270b6a35a4006800b1ab600d401982f492a71eac4b5464f8c9e34da4a2c53f12c51b8e3a689528dc31cb465e46398536251231ac027022601522c7c6390c69162e37080690dc500862c580510b1d007600e802092d70a8c6c342198ef208624b4c77f1a81140e3a985029247103c49149658efe331a4b1c3110ee125762e78de292b31dfc6ed45778ef215da2b7c7850add255e2618d4e92a717445fe45e78ef2179a4a8c75b1685253e35e8e049297177c6a949498efe34d24a3c73f161525163b1894491df1dfc66448a18bc6380a441c6d3195921ae18d8e0684930a5c12448438bae363241ec2551645195e25c8bfa8bef17dc712457b82d2228229ec15f167114a60428df48a0b009c006800b001e22ca26dc027001a002c00788de80f7009c005800f001a249a03bc31f0e92268203ac09501150176013883c80b3003467c40498ec61cca023c3710f49011618a83b505d9009e013895680870a74399402792c614ec013804912a5009e02289630a7601640238971008619b402e802712d9017602389710086258c02c853b0fae31bc4414047808e016626d8974808f303c6448962804f19c44b58769004e017402387430e961d1c3a4894f12d225741da86d30fa2198c5538dac808b) (ReplayFast.packedGroup 6 0x100c05e80eb05f618ec31f86b30b3612f453781f500c605fc609816d04ea08420fac74514c219bc50e83d512e6243c38d87430e2a005420a8c17082e2e4c5f28a75110a2a444438899106e231c4528ad104321e2c26386f103ea0d843f44937876601741478315076228841784903801a0dd2479c85d0a3d219e0d988ce90bb02f4173856f109303ac31d48138006204c4c9481f8e8a000c03789930e8e29a4409c553102326bc3f9c3130b8b31f450e459b8dae1b54510456f8d961b3451040c78b6a02fc5b8406f8006348406383c700de1d0c14780bf17c20bba2a9c28f062e2eea1bac4410886002c01b41f18366177c00686dd1a19031e06380030e8e07c45a98a01149e25144c541f1818e2d4c001874903e20dd223ec00f001600344864403851e0c5c6d041f183e20f14063874308061efc3e0845b0886147a22dcc5100f6187428f44038e86031c0f883c500060a3c20182f105ee116c6388a930dba372c0388ced1169116e06381f116a60f1400185b318b201c426d89451169100e02e85b303e507c61478743018e0bbc17b82f516a6000c3a3874903e217140da80590b660dd64c28a33128a27ea0f8c28f0e86031c17782f705ea000c0f881b51bee01620f9c1b50496147a0f8c7470b89031e00187470e8601bc063898b149e14fc2a981f108fa02f41478315157e0dac1768b5f069a33741fb8255044600cc646820f18b20dd20f8c747018e27b42a98a4f12ce24dc4818003131601bc05e828f0e321c5c3a187150ade0bdc188831305da28044d387f303e206945338c8d006612842d98375087a298c2018a650ce2204c35984bd10220ac446388bf148622a444f856d0de2194c22d823b03e6166c40f48138e861f42201c7d708061f3a408c7430fa225b426084bd06ea0ac45318ce5148517162e2898a8fe70e0440787d510020fea2e2cced149d15be3a380c7149e000c676898a8aa71d1c0638a4f0006262c1da874709c314fc23ec9631401118609080a688071b443678c8c86eb1b643e841f1851e0c5c55d40c780de02f43a1849f018e03ac31d84430a22353c51041d19a421dc20b8c7150ae21e320adca1314362fc450b40eb8bbe177401940c780de02f417381b51bf23232037c0030e921d1c51b8985051e01bc4fd83b5152e268418980c681d331f4506406f8e9201bc50640c792761dc2037c74900062fa44c2403f89661112001c28f0e921d0c18c894303a2292c5c780b50172127c4218c8d0006018c0d985df0c7612fc506803f19f637c450f40218e7a061c1614003971e02d40e88743051e0c644a18a4b1086323424f874906ea02e44f280c70806177421f80210c760234050819b05ce06b44d0800313f61d244d0830f1b7e287a001c74307aa1f443a48a1f094224ac4ad88f70e361c6438b87150b2a16bc5198a79146215ac270886710d21fcc424887d0aa615bc2a885c30b8a03a4075847d00de2044409885d00061ff423081f102e2056a421c1b5078a0bb2010ca4b0bba250c5c780b5093e1d0c31d81ad0041127e36e86df1441008652585dd171e250c3a1863b05ce1f4414783191286292c5c780b501721d0c68e85dd0c7606d40e88c8d1bfa00543a484bb00421cfc421891a804316bc5188a33097612d41478b93147a177400a87170e2a287c2b58021093e23cc39e8d47147628d420b8bb2893f0b0c160891b093e0df25c9c739172537f63a489a10bba1d0c4fd8df1061e287c6fac7491b7f33ec5064b8f949607444a18319051e1d0c17882ef1b4206d40d983c7006a01742ee843f1b962e3c6df8df18e7e1cca6f1c7e10f91376e53c8770971f1d243a1894314960c6414782f1036a07440d9803505de0f1c02e843f1b962d4c4fd8da11bb614843a48b8f1341376e4a18a4b051e0c646d0874305de0f1c5a9803d013a05440704cad8e7a063c656860e9b97316428f4dc9942a33ee29b877094971d1c3a48a3712860c6414787431b260f1c1e285050b660ed450080b902d607446ca851f0a4210f401a81a5171e269a0e8c94306ea0c6414787470e921d0c00880b101262d4c17882ef078e017467d8a371c1616cc045851f0966130452581d7039a074415e82c3022a1ce463887e10722206c3864cfb99f6250a6dfc03d0a8a037a67dc09301620a3c0458b530e860c6417882ef078e06b401e8a4b81b204440a8494386ea0c6414787470e8a1d243a18a3f14d227d46c9816b017206d40d681b3003a00d4049808b007a04dc06c8c7f079e11ee0a68104803b1d143a38a69035a26bc0da8749147e02e44a189730e321c5c3a18715080617742208b8d0a36147c5178a1d0a42165409f8a5700ba31fc2618d471496347420b856b09be219c436886910922a4443e85530ade30cc0758a730c7a298421a85ed08f600721bac319051e1d1c3a287490e860dd451f8a691b2605ac05c81b5035a0ef41258dbf168f2a6428d437586320a3c1df830505de364c05a80b1146e06d45dd81b300b200cc21f86dd0bba36f467d8d1d0b5e12ec5a3837306d60dd41bb81030fc20d54693820e968f0c641248b470206013c04e820f057a198c2ff81929b7f0bdc51f89af1b260c3c1d48a089b7b0efc3e84dad852a0a4c4674dab863a2cda6d1c09d058136860d6876105e1363e38286ff046d0df61bf837d00a936362b0855d01ee))) (q (q (ReplayFast.packedGroup 6 0x220c31d8a3514721acc20e451d80221d0c00e8141039a00240e08bbb00ee030c033801508891076337836315722a8c46281ef15d21012004c1ad0012120c20e85df03e20f1436f887b0c7614445e9441d835a002424187e3078a0ed41ba8813083a18ec2ee80eb0a36214446f441d878a0dd442e851c801306b4398829b0532219c31d86df05320a6c39881ad0c761b7442e80091b96146c46f805f11f6150c45a894500e107360d6801d00061d243a189b7039a1cc414d8299116e110431d86df10ba372a0e6c0030e8600743a489b7170e06b415284830bbe17743f188b7078a0dd448141418e86007426c8749000605044db8747137a073420e82f719f626d220ec1ad090636845dd884310ba20440f883750c75073600181410e9600743a489b70e8e26f414d8299116e110420e4141803a000c3a587490e86171417b876706120c340a081ad039a27ec4c283b500122e9c44c8731093e211c50641cd835a1d0c0e6897f01720bc414c841d088237720e6c743035a0c141da8ba70c720a6420e8441125905062e2830d06120bdc26c801d00061d1c3a487170e861c5451b8a0113160ed405c8dab0c72303c175886b188e1cac14c892d11e6372c2058c59149e28540a58b9f187e05043eb8a6719be299438880d914b207340eb860c920708642da88128b8b1d1c2e28dc891e7003c21e8dca91cb0a6c1e281a917b120461e383c503e20dd44098731102117162e28df491330f1c442c0b505d521d63648874908f1c643a187150c661f2c320863f0faa28ec51a8a3d146615cc62245c58b8a00743a5884705361074433c441006d107614d8731035a1c5c3a181f511062af431d86410d661b7436f885d1b96246402f88b11186005c337841d00e1217605f849e908f06b426c801d0e86120c3f183c506ea204c408863b093e1f1c2634813843216cc00548118bba06b40758ccb05e20c7c2a547e389060bd45ec849f01d6207c01945c5835a00743a18299090607c41e28c0f0ee2166e29c85371301120e1e388e488f72f841784455863e00f406d401d8e8a287400189c5003a28241848c8914ad0d864b6863683eb174c3f140a98c7e18da00ec7450e8e29a40fa81ad135e00740548749147e1d0c50e83610a42150428d80b913250d860018745172227120fac01d0152000c3a289c50e8e29a43a48a3f0e8607d439882990c6e18ec32086cb0d9a26bc15c830b017e2d1a0fac7430e8a1d1c5348749147e166c18e8455132502a63a28003138a1d1c5348749147e1d0c2208daf143a092c54b89af061602a42cd831d03e9092e22183b30762240a054c7450e8e29a43a48a3f143a000c4e2830b088236bc3a181b508f6092a00ec0030e8a27143a38a690e9228fc3a1801d0152004405e829b10221fcc50e89af06160d841ba847b970a07d21b0c0030e8a27144d7830b0e9228fc05e8a1d0e862e340facc7d132502a60018745138a1d0c3a48a3f0e8e29a400e80a900df01bc4c940a981722e3418e885c803b1d145398003138a1d1c5348749147e1d0c51780a903ea00746d7844108f6264c05c851b0a3e14841b0447b8e8a28bc0018813138901be18685c4803b000c3a289c50e8e29a43a48a3f0e86007405c80bf01d6264c29c847b135e06b418d8a9707620bec50e8c8d0c7e110c530806f0c7500763a2874714d21d2451f87430fe626bc23d8993063a36ac1788d93003a27d223dc0030e8a2714185895e83eb1d1400189c50e8e29a43a48a3f0e8602f414d87f3135e0c2c0fa895f132507d605e829b0fe62044045801300220c746d58b85007a07d406c8c7f08f502a63a28a2f000627143a38a690e9228fc52b8533015202f414d87f3090502a63a28a2f0e8e29a43a48a3f00061d0c05480b9063a211c28f885d888236bc5be88ce908f1d143a48a3f0e8614cc00189c50e8e29a41b0c36109072e444d74361863a02e40d68da1000e120c14c8daf06c2207e220863a90270c344af4811853606d41d88bd88fe70c6c6d0471f87520d3a2cdc2f105da02fc1d8885d08862882047c1ad0636190404741f59b5e07d2241c7310bbe17740fac2f1017a233a047c2fb152d01be20f8719017202fc2cd899314de023c58b871e803b0074433403984a21c3a001c7470e8a1d24001806f132628fc53481f5007214442018810807301bc3a2874714d2204c3a2800300de00e43a38a69035a1d14408899280731d1403781f500720d843a38a690e9228fc0018993051e1d0c31d85dd119e02f4178845585ee17121b0c13f0986097c15cc00b001e233a01cc1f50e8a1d1c0378a690e9228fc3a181b30bbe00e420185530a220d8431d40398e8a1d1c0378a690bbe06cc0fa8749147e000c4c9828f0e8626bc50e854100721fcc21b84430a0e144417a82f1027e003412b816d02de061c15c82b714c2207c446885b08aa105c20f8482903f1c5c2f68af9082e120a3f9c5df03660a3c423863b09860d8443d813d144215bc6aa81870c990d86261813f04be00320fac745000601bc4c98743103e1d2451f874714d207d4221893706c11fa654c8514898f2a6428b41f58e8a01bc001899303ea0d8650483110b8907d63a2806f0006264c3f981f4843302f428f41f580de1d143a1828f0e9228fc3a38a69103e0c541d988f314e60ea44fa893707620e5c00189af035a) (ReplayFast.packedGroup 6 0x330c3a1874513be35dc27089c91af2277436f81f1185627444e98009011b174c4e580030e961d0c3a289df198635dc36f81f1185627442b6814113b61c6438a87d10b2a30cc43e88c110e61fdc3c48551172a2762004c74b0006330c3a1874513be35dc6bc89dd0ada05044ed89970e2e1c544ea86791766336c20b88c5111217ac004817702e626c404689cd0ae225ec6b08cec811b000c3a589d50e2e05044ed8cc30e861d144ef8d771af2277433c8cdb118a22242f5816f117e20dc38a856d176624744a688e90e3614cc210841b0d5e1dc404682f7057a0d5c1b589c701ce0cd2270c74b0006265c3a5800309c107c63a2874b0006277c1db89c903e2265c270c4e113a51b8631d858f0ba619320f8c74b0006272c001874b0e861d144ef8d770dbe07c43e0825b076e10744ea89d30282276c12b84c90a761b843a58003198635dc3a18747111a216c2298771086e279c31d84510166147a3a3c74b000605044ed8d770e2e17a45f2866d13b2176c33246e18a761d2c0018cc30c571dc430ac9c90612279c30a89b0883b174c31f863281cf039c6bf41f18e96000c3a289df076e095c12d8d770dbe1d0c0f886330c76274c3a580031aee330c4e58437139205044ed8717099214ec20e8309061e279c4d889970c7e275430a845310aa221c5f285e913b219b43324615882e107c2e2c9cd0ae302842a1873f09f107c63a580030e8a277c1e083b71aee1b7c0328cc30e521cc42288c710b56274c0f889c905ee0c244f389b10166024c160808b0a3b045408244e1861e07c20a0c74b00061d0c3a289df1aee05044e487d70d921f243a5800319861d144ef8d770d9205044e487d70e8616d42d98d651ab5131e39f82a48943000c66187430fd105c62da81708283000c3a58141083a274a228c5df0bba237220ec0030e9607c21eec71917e507c664489ca82f318ec0758b1082830f543a2874b0006277c6bb86c919861d0c17b8309061e279c4d889970c820504319858f0e521cc42ef8867012602cc04582c30582062408a817918d21f4419e839082f316d4283815101b90506001874b061e265c18489b107aa279c3a289df198635dc3a181ab034e050439885dd0c56237404980b30116147c09c81718b6601620a0c0030e960c3c4cb8d77034e06ac320830913620f544f3876702822754661874513be1b2438c87430c62272c1ba88670b6a11a405b8093052a31a44e38519011627741ad854301f627342b88171083e2d320a0c74b000635dc661874513be1b243a185d30c7a18cc318844102820bdc184830f1362265c21181a7052a23720a0c0030e96272c64489d280131c5c004401d85360a64131400982f217aa001c749003a00244d08003136e0c2c694401d8282002400e80030e961d0c1ee85b50b6607c43e087bd083225ac398807a883316d42d98405036a1064398829910ce18ea20cc1b505ea1f8c288894a880b0a6c00581b517b107c61ee85b30b6a07c405e829b00160f1460541f187ba16cc2da84050f9618541e28b2b061607c4646807b15321b82202c3dd0b6616d436f8c5903e2371c1b4830b1532332a1eec419080a0f7220cc011043210641e283c706e9106610c829b0fa218bc5ec4405880a1f4442e887b10ce147a202c3c5078e1efc0f88375080a018c2ee88f305ce18ea202cc8d08b50f7658087cd18e226541e3885d1526131a1acc35d0bce20ec19a42db8532017a0e6c0b9063a0baa0bac6d1120905063a38a4f000626f400489a70616322450a4009803a1d1c3a48743001228dc0ba81410b6a16cc5278505078a06a447288b30532303c69c84e11315050600487470e9228dc0a08a271b32262c50a854100062f144de41758e8e00243a48a37000626f400e8743039a05d41e283b518b228044288514848f06a417a41cd80061d1c00489bd003a1d2451b8141144e10f40e0812701d107061e283c7001d05d63a380090e9228dc50a8141144e000c4de8175003903a64c580e9142905d609380e91315049e05c8d99063e316403bc1a905d500260a0801d0e921d0c0d681cd0012287c03b87310e560a6c14c829710ea24344f28a3b141a05d421f840b024e11f41e28bd3150e16540748985063e0bac51985b7099207042b4857f1bbe28f20e0c4fb019e13ca093c743003a05040e680090e9206b40938a0c82eb1d0c00e8141039a00243a481ad00ee1cc4506863b0dba1b7c23e812780fa2614074c30d18f901f618f889880ef1d240a08743003a073400481ad01d234e44fd830900ee17744868a0d0ee215044c2831f0162368203bc743003a05040e680090e92287c4758a3d01d20704184807d00ee2eea03ec1cd06c60c243a1801d028200243a481ad10ea28ec495895b11ee1c6c38b8715072e0efc1e283c713ca11f425086dd0c7618cc21f863f124e283451a807d0cf22ae446288c7117e232c4448405115220dc3fa85e90ee205d4199833507ba114420c8247024d03a63a481410e8600740e68009035a070416d82f105ee01de03b80e913090b6e3a1801d028207340048749143e177c4758a3d035a21d451d871b0e2a10741cb83bf076a0b6c4f289fb05f60d6431f8a351572231445f8827106e2f7469b8332883b1d0c00e8141039a00243a48a1f0bbe23ac51e81ad10ea28ec38a8a97177627ec17b851d03ea)) (q (ReplayFast.packedGroup 6 0x28ec2cf8a5290db29cc5328c8314d51dd63a68cc08e37329452d85d114b1189e3b9877514dd170e38d829d00ce170c2ec86010c0621b457b842b06920cf407b873302da01543138d1f0b9208dc13a864a90db170c30186010bb21c6c14e88690b5212ec43e873310da159243ec5d9053a1ccc2b28627069205b2439c753198121b63b2834905d205b2434c0150aba211e231842c8b8700542e1884690b7000c6c048478aba16a425f84c3108d21666e28a5690a31ec45ac85e8908f191432685df034e18ec3b08843950e3522420c015086120ee3d487a106e21f7a413ccc50ed1204e2b98a4c90230afc1628325014d1fd63a187688fd329c453a8a6d15b2297a3f1ca25145e28a456c8a2a8ecf331454a474b946a28ec5f28a388e931d243ab8755146d1d264e7875313ad1d1e19e87a88e8b005432284310eb2177c475471b853a19e42ec86010c061c6457b842b06920cf407b845d0c9605b402a81d3046d1c662d78015085a12342ae47178a421142388c9bd136e24244da470994f21142357c9cb13b627644eb8cb713a519f60018d828cf71d645a046798b5e18ae2ae80150b87118c217448785ee0bf41788d5a84431d7c28d40db81ee1d8c3a1872f0e4e0cc42b085950b5a144c284807101b60d3c3d482211535036e00580310e861c9c447811b023e371c27b80db11f6304445a422185721dcc005806d0032356c084839707a21ec41ea88d111ae2304440822111f613dc04f80a3116a2dac6e342218ee615cc2998c5b18761e342e182fd090e088230ac05508d63172308c88f1799172612d83d0818b04d404280c485a71d44169456d80a2014c1c9455185ee1386001876a8943063419082bc88af174c28d8519097e2f5215cc00d057111460018768874f09bc1d883fe859b0e1c3508cee809b1ce4148804c82ef2bdc6518564828b36b4162414180062de427940098afe1cec64086f70d1e2cb408a811f15ee159465184fa8007000c3a5800880af1c3c384824d0446190c13e401b80aa0df46d140098282276c1d389dd0e8635dc3a289df0012330c0bb805713a6006c1dc841b13b219c44e587170e2a0b340a287d119b61fdc45286b313a215a444d865108b2238220dc6d30fa10b3602b814113b6330c004874513be05dc4e588c71152274c0a2c743003613241dc86110ddd015e66180090e8a277c0bb8d77028a27343a18d5b088614542a1897b00ae1cfc4d8830d0941015e0a089db19861d0c3a289df1aee00240bb8145139a356c2218057003635e44ee851f0a2a150c20d89d50cf22eb42948af313b20b344628c8f19b615a457b89d0859b05044ed8cc30e861d144ef8d77001205dc0a289cd1ab6110c02b801b1af2277428f85150a86106c4ea867903922eb44bd8717111212842f582f7061a05bc16189b082ef16cc2da8d5a828b00246618d7702ee110c6ad874513be0b341dc814488431cf43998293052a00da166cd77139605044ed874513be1d0c1d389dd0fa21acc36989d313b215cc26482cc874f1d144ef8cc31aee1d0c6bc814482ef330c3a185150282276c66187430e8a277c6bb81451af2277438b871502ee27544e98711139507c63948731058505de0bb81f08153174c0d380a882ef0e9c0bb43dd8ba60f7220dc5d30182127c00883dd8c6218ec31f81b6874f35dc2e985210e8a277c66180090e86034c05b80cf093e18c431d863f036e0acc01082399ae61dc20f8ccc30e86147a0bbc4d90a95051600d89d280af000c3a589d280371d2c00189cb00061d2c00d89d50a7605044e480090e8a277c6618d770e86051422184411ab616d43b8830913ce26c402b873d02ed05e614a829310cd05de2e989c906120c3c4f389b1132e150c0c6863f15cd051629d81451ab616d428f80b702e7279c3b841458ba61b742d987d10c7618c428f8b0d0c7e32840db82b3112d006e001874b139200240a089db0e8a277c6618d770e2e1d0c38a8c8905ee0c2418789e70c2a26c44cb801b0ad2050c4e687110ad627744e887390b5615842ae81450a3e02dc5108085093e11b40bc81a711b9051622184411ab636d42288d2b11b9050e2a18e148037000c3a589970a7605044ed8cc30e2e1c545d989dd00360f7407389cc803714ec3a580030282276c264894d11d21c5c43688691522216443e85e908ae172433d867d0035039e39c85430ae2028427b849918ae2084046c1890579015e63b8519088602dc510401b8286051400d40098e96000c0a089db0e8a277c6618d770e861b7c0f88c2b13a200240d5841d13aa272c02b89d30a761f442ca808d13ba1dc429d84c913920c244f3861513621ce4073887f0b8615a42b589cd0a86384a073c88910ae2f942298bbd13b102363a580031aee330c3a289df0dbe00240d589cb13a614ec0a089db00ae1d0c20e89d503e230ac4e887170e2a15b43158bb280af1d2c001814113b61d0c6bb874513be1b7c00481ab083a27546618d7913ba19e44e581f1185627443e8859513a615b466d8c39186500263a2874b0006277c6bb814113b6330c3a189d309c227246bc89dd001219e404689d48013000c3a587430e8a277c6618d770dbe07c461589d113a613844e48d7913ba15b40a089db001208e448e894d19b6231c46488a91102015c61989ca80af04ac252805710820e9a004c74b0006) (q (ReplayFast.packedGroup 6 0x8825d9ca57143a14ec6ae4ba7851e0b0a5cfc929176e257c5bec3b116fa2e1a5cac9ef13d627944f489f10b3e2b625c8cbc913792e3e4ef82fd138921466128400908f173c33b88508eab0c5448d435990820aa44238b17176e2e3c3aa876b06b22e4427b43598c560e5c39f892f02ee32ac17e80e513aa271c4ec89dd0cee0d625c7c641171e2e461748176971f13dc39f894c908f141c4208bb704220ec44948717108d2df629083b10b521d8c2a189371b8e2f1445a476d80061db2423cb7d108e2e1e2d48763001e002c6654b7d8ec2257c5bcc5a906ea288428d4b478e2e258e3b185190a2a2884424c0bd087a00da283c84105522edc1088397079e0bcc12f825b16d62de403485bb0c8a1d8c2ca862b082e1fa442485070a161b8431d840312c521263b1817705d2212427b861d0e562d1a5bccbb710820f3c12f825100d22c325b8cac909ed2dae0348b63994615725a6c40b08892d1e322863b081600dc0428b418aa20bc258bc5211ab92c365448c0690830aa41088177026e24a42d787c70f8216ac3e2805d15122c34007800b10812c3609b82e904a20f141db870f161a102c207863b0c892c360308089000629fc39f894709ee179430e85490dc210bc5138af294ff2f1c53f876a95e70c941604a898926133a494cde50ab917be51f8a6912122872154c2a9071e24fc579838f0ab90aa6494838f0bde08441cb825f04b60eac1e08251077615942ae80ff067a018420782a907b61ea4393892f0c7629fc3aa876a94ff29fc544474b945e306c52b42a9881e28dc2f784170b2a301c1548cc50c4e1d2a154c6270b2a09043aa82a895f32b34629474b8e961f8a574c28f172524a6574813712512ba6574838f0ac604fc579c8c9001e10c2574c38f00ca2b9e4948564957b1f64387474b8e962b3451f47838f061dfc3bd89ee8f0727d43c18a6e85d30204174484984421d7c042884892c7172c001896294bb16ac384462b9a9627cc3c18a6c8187021406182e901c50aa638d82a90f62234c468888911822af452e862a957b297c5368be314e12aee52e878a855329845178a1d14ea29a46a182a914ad2ae60018aab945a306c52a4a5b942e14dc5144a599a2a29d2494c431086a004c4944a37892610d251ac25104be0df41f28a3189261c3a513c05100a60e422f7c40b086108461088bb7001a28c44ba8a350bdd25d62ec8603144d258e52e87750f62234c4688889118217a43c589ff06c626ea3baca61138a29cc5048d1515522ae23aac96313be1d5453445ef94621dd40bb833d158208445db800d07820eac128825f002a17bc322842f0926301a2f7ca3104221dd45db800d0bbe289c1e08177067a2b04651855d0b2a0a741dd83ab04be00541cb8417085e014c2498a3702de189c326899502fe000c52c87b1178e25d446988d1111223042f78d1913fd28c61088775176e003412b825f00ba28c42ec86030cca1c5c52d4aa38006367254cc5070889296e008817705d213dc394872b02d9272652e89c914bd296652f8a6d15b229c2525ca5d0bde1e2c4f5835d1375290e4ef8c55138928de128825f0c821c3c0cc87dd07ca23941d88d2110d128c65188a358bc6259a518c065002a00440bb8841820201442174775842200543ba88410bb2180c513800d01fa04fc2b18ca308d610b2513c29d04b62836102816c93f70f041e1800c939329b43378a709343279c3b549958006282455589de920b1dac17b82be8e971ec44698889159a1d2a3f3c9a514b2296c4ea894f18321f9a313c627120925ae692877f13e5259e12f82570cc924164828a7492c71d343a889d68eeb00542168051091a1dd449fc13f026e158a3bac01102021592174c113020108461748775127e18043018211111b16a44af42119a22019c03483d30bb2250c14c801115ee1ccc0808763009e0844446495f950e11424adc71709ed25360018d8692870a646f6493f80ce0ba400a8011085e01440808af6908f19e469a47758eea0ba40348067002216bc562855d15ee118c25c84bd0202013c089811502220844423492b85162d8a423c015085e1764300860309ee1484423892b127e192c4a182991a91250e399816d0eba1eec0ea81d308020f2249fc7590c76059c399492b8bb2190c31e891d0e5e0a643e487d707912476399816d0eba06f2423cb11054a150c14c8bac8eeb0054423877491ef1d8c28a419f833e268a439c75d076a378a409c37d0e330c5415f455f802a004438c855e8eeb019c1748015002210b402881011192158a38cc10100a210b2315c5e90f12170e4098a2485d301a414e85c315ee0d2431585d90c02180c321863d02da1ccc17481bc8cf321cc3ba8a3e8c57170c33c862b0b52209c38c86410eea34d238cc71915ee0cf431585c30cf216a425a84c3053a23dc1d48cc507ce23a46a28d9c920b1dcc3bd8a6c92071cfc15f43e787d20f9c38748f7958201a400a889900a610ba474c93b10d123961918d4490d335843b8485987523672413c85908a11c662e1801510821804321842d00a6124c38c88690b52130c53c882707b62bbc465c9950ee1209e53c8069104d23262d48708904f22641d48826913309f4603488d8e6605b41748764851301a403382bf058a029c6fd831907a1008e52f893f12de299c4d689dd13860a24011487d94e6) (ReplayFast.packedGroup 6 0x345a00cc7790d662d1c45c8033006a00dc014806d0032157423883971622220c36187c3121a141400b87330ea610e414380710992114c42a885310ae20e457e8503114e0cdc19a86190b3a16843778243042e201c33f87fa97c7002440685f312ce08445f1813f12ae003c1544be3801220342f98211100a0aa25a3cd1100150aa629182a9085920365a38009176e24a45f180130016130c4064be3842200245db893f9bca15940808051009e389c5fc480d901a24fc2174b478012097c4068288959b2b344698b4712d61ec2566c8890bda1dac52ec9d50606262249fc05317ed0aa60298bf88513097c6b68bf680130844154860300122f8c49f85f30c020a24214817701fe0d1c45c87330e86253e03188e38ed214ec03842ab9832253a144c2110552180c0048be3127e17cc30082ab14ba0ea400188e308f62bb41ac8acd001e109c2b28349067a03dc1a38a790512015411b827504712b3647d8acd1219238e23d85a9001e002c4714a5d8c0217cc155893f14ba0f425f1c06904ae094465185310aca018419e80f7084e19e2576c00b097614c252ec6010be62ed4384447b95aa0d642ae42ab94ba0f0449f8ad508f60d640018ac3001e032e23e8acd11f5002615486010012032c37b83e50f51032e15482ab085610a40658009127e180c300821115da0f4c001825b04a201845d98aa31aba1dac29082f709ee078c04a802a97bb35742908d21012a13da5a3cb8f0ed52bb649f8aed076224fc5a3895e979334842284bb386fa2e7e14a8c3095db20fc4af4a4b851e0c5457682be8eaf1e342b98a2919d628aa155c0cb127e1d5c1e980691946002415486030c020e5c155872f0aba15942ca82e907be292a37cc9f514ea271418385e68557032c3ab82a904220e5c15585950df2292e5258a3516d7000c3158dcd15361ec446a8b2b91522ae43b582fd0d5d28d6001863f1b391be610882a90012032c3ab893f07a601a4651825b04be2cac51a825104b6180c300864b06421be45a0802b06fa109c030829501260f7a51ac0cb127e1d5c1e98069194600241548603146a15445a0c2bd05d21592595c6030be6180431d840b088a219c14a83df01262be66908d5c9537287461a8a56855717cc30082aa9497190c55149b78e2e14523abc7570e861d8c54a4757801224fc1088757107e1c22445c6e700f520fe1d88717170d1d5e3ab87088a4b114429289b70a5a149c50545258a4a28ba3abc93f001208441d88757107e1c5c424c519109223da41fca2116c2147a3abc93f06ea1c5c47b40cb801224fc154860104220ed4065842b02ee0ba427b85210eae1d6c6a44757927e0ba400483b7076a0aa430185f30c02084415587330b5e1f1c044807b15120a841be82bd09420f9e1f3864a81970edc1da862b0be6180406587c50e231574291c48d081a10b2269c37d0589032e49f841705561ccc2d787c70b560a1c6ad800f00162a6c03d807108fa1d5c46188b311f6148c2b984d30ba220544454009927e0aa42f9860100120bcc1e78069194620fc06587a90aca0454080829b009216ea065c93f00120f3c0348ca30422094412b82f30552180c2f98601019610a421580611496374416e8565174e03d43884a4b81360264388c38d0cf308dc02a40cb927e00241e7806919460bcc15486030c02032c3a187610ec60b742b282e9174e19e43888af90ed126de4a989b68a4b28742928a3e819724fc00483cf04b6097c03482a90be6032c5258b4d000618ec3b4876b0e222be657c830913f1292e0658009055224fc1e780691946094412d82f30c06154452580b905e20a6c2b2810105d2044438b80dc949700ac0f1894c908b0c2427040cb801224fc1e7825104b60bcc15486030c020a3c4238003108a0c645d382f10196078c3b48af913f22e2c4cf4845927e0f3c12d82f30c061804422484785e605ac422c845051e2fbc178484585ee074241fc93f00122dac1e745c998321b8a183ca6f0ce229ca004c93f055217cc3008211072e20fc214817701ca0ba42e487c10b5e1f1400487330c560a1c044810100c2237c46d8031006622b446c811107920d6c60682d5066a2cac06c8839116a211418345c98b92211a41fca5d107d24fe0338ca3127d19e633c876a907f20fc423c5610aba04dc651884180d20f2241fc2a90be6180410885c98eba0aaa23dc75b05571ccc2b0855d01120d62154c211072e105c1548bb7055605dc07f833d15820d642ae847b07560ea41d7895f0a0f189c2ca85a90572003c54d8d5b118622c43a8884688f70aa4155821102ee03fc1ac855d067a2b041a38bb708f6141c1e8883f0b9201a412880610816103c2dd824115121f7438786448a0f15741e08ac30b56356c007847d0eae241a23dc3bb12be16a43b1805d14422d021accca3081a018a155c2a9176e0aac39b8ac102ee1e84174811507ca2d3c0808b050a4202246f2855d0f820f3c179806904b616ec3b1847a85570aa45db82111082141c1ac8b9f07a60aac5b5492f8e7e385427b802b0136028c0f180610312109402a42ab976e2e7c1e980690b76165458b8bb7173e105c3f487db07a6094412d862b072e19143268bb300061ec446988d1111223046128bc914961dac55d816f06ae0aac0f18401125e00ac5e6c0d509ed2f2639f8e1509ee072404d8bbd90ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc002896702a200540368957027e003a0a8c00905ba0544002867f0be6259c5f58c3d05aa04fc49083d314fa130c5c385ba85e7130c37442dd89ca2e8216ac151000a19fc2f989670c0618040048ba109e2139461e82d505e61d4c1e9813b05ba2a8c31f84470a2e257a16ec3e70e5e0f7a16ac96705aa2534321843914fa258c4af42d5981a0b745d34151800a19fc2f9800902a215543e3866284230afc15e8295014d0546004800500da084433f85f30c022fac2c084f109ca30f45438d4912ce0f1c1da875d02a229f439985a105360b546ee847d0062038c5a888b488a729e411c4421916622bc28088dc87cf1ccc696829500bd0846002867f0be6259c30080090eb61ccc0368ba109ca30f428c813b010e29f4019406d802611cc229400592be0014001867f0842102c036813f0012180c2f9860109320f9c5758839159208421f3c06d000a1494001867f084210a42058595072e0f9c4a6864316d62b2442b43e7801219fc2108429093201b42c98123024204fc2d4800f04be2a2402e8525000a180c30083e5057a1cbc423832107cd1496002867f084210a4205806d0be618fc0e08525027e2b8c3a985ba838304fc3af85a900ba003c12f863a800b19fc2108429002a004c03680090c0617cc30084990b561f043e285af0e66070415080050b26048409182bd05ee376a210c0031a6a20fc210800300122fac2bf862b187a1394278867f00da04fc2ca86030c0212642b483970b522a24223880d0c96215c17983d30a0609d412b82371aba290c1ab87b111a223043c68a359436238e29d8a5490af1d8c54f8bc8901b04fc3218857129a20345d983df052601841e9442192be19fc31e883f00122fac2bf8c3d00da04fc30185f30ebe16a402e888b04be095c128863b046e10841c6880d146920fe33f806d0be618042d587c50b5e1ccc54380031a9204fc16483c511c6246241cc2f307a62e6458c83eb04ae08da406c83f076216a4006476f8e5e0a4c14a8cca8e93313c4e087f7137d1496001852488930b1415f8319014d01b6036840d0012004c22943e58242048c162406d8cfe00245f583e500da13942c084490e921d4c22388388ea7019c4064749979236544af44b7862e2e9a224c4f10c0617cc30084990c7e11241798dbb000636745d983df0e5e0a4c493444989ca17cc300895f0ec231ea036c3e500122fac278867f0c06180424c86430c7a253422482f317660f7c03682930ea511264a68499149615fc27285811072111c03384b310ad0f960048beb09ca160433f85f30c020d1c57e84b707ca112463b83e50e9234d22ceca6d143628f45338b6f14e1140e1be84a087cb0d1c0048c3d0afe19fc30185f30c021d64399859d076e140c33d83eb07ca08dc0b482148b3b1f841e4825f0f9112de004867f0c0217cc5f58afd068e139427885810c06190c31e844918ee000c543859d151212dc38180690f920f2439783df0edd167661e857f0b022fbc1db859d0a052fbe1a383c900d2097c12b825119461c3c11b85670f760e344a3810095fb0f143ae8afc8893112432b82a5192e159a5f5cba10011204e147881297d305b403045278a72149c4c24be5851e0b125f1c7d517312df6664876a968f1dac17b82c296630c645d34afd8a061684399475386b2159a33fc0090ea619fc09f8555051218645538acd8986003a21cc06700ca24ac14c85e31b4e10e43994a7d840200342f18d0e8eab0a3c3aa492b827604dc02f829b0115236e4f58b3113fd006624c84351bca10bc2c085670026006242ac37d05811d4e42a85950ea6002419b857f0c5615a41cb8417121a236c4af490d93921fa43c488c5117e22245898a5900061ec246dc417072e1d4c00483370afe21542ca849909ca04fc2d4805d115a000c3b582f70e362a2442b8c3d09e210bc3248015001e2df412f82571bd60f941f68d8f02de06240ef80e3159922b66f382210ade389c1204857879e1f7401cc25f007121563a980090932379c19b858109ca20e641c895e90a706b431d48398f8623dc28b8ca30276203603483d28f87145c58285668ea7002419b857f0c5615a420b867f027e1f1c2d587c50b5e2d3402e8a890ea616bc2d587c70f8204fc3e187fb801e000c006800b120d1f0e128870f000614aa3a9c5cb0c761c6a33fc0090c32004c20684528c3300242f4c499085d168614c829b00c514ae4e4876914fa17a454888c70f1229542958a3c8b3b1f5c3678dea8a070d1c651800b08a701b42b3434780ce04dc6518566866f0024121c499086908463b1804905c6146a036c117003304dc08040098422002400c82430c0217cc301896700da10a45db833715da018c0144337866e259c56a8d8d0ac2018c101833d068e199411b8b6d0dfa10e631086e8866f0cdc3e387c50cca0d1439943379b1a158410183470cca1f0c5b6406d8e2204fc00c8009048617cc4b38aed0422148c0364335911e0b12121c0191252090c0048211176e2bb46f2806d80da130c007802884870064004825f1bca01b633383490ac900664068be3085208445db80090be6259c20b86010c0610ac00c8957001600a645c800b0006253a00cc967072e15842ae8b4701ca0ba40808471115a13dc084804f022a14845f58ac10cca236c359877900320f3c1e988cf1496371c495883911a2) (ReplayFast.packedGroup 6 0x29ae2778b9c947b1f445b7855c8bd30cdc0028b990bd229ac218892902ee2e2c09c8521085e19140288b05192e28f46ae4ba78312240a54cc01f140929ae2f48431125229ac2d785ab15320cf421786450dbe06ac02987590f96252c3f082131a252e6619b864c971724a40bb85e509ed2dbe25e8ca2961b089c1624a6b925205dc27b85b105d10cde19b83eb14d614ac2468431000629e45648b4e928f1c9c3e543378bd20cdc49fcde51b9d0cde19b8947161a1b1c66386c5001a24fa586c729066e37943314947961a251c19b800514d614ac0288053091a10c43e0856514f234ec04284f7002214845fc8c471ab92dae28d807f19952d4627b8a7908e22cac0018afd03fa08942828d87102638546b08a9c9657178c1038664961b17a44a3833714d614ac0288053091a1f042b28dcf1a7600446638667041a01a41388b0c94d729ac19b4a6381e203ec531805495fb0154106809900c12b3646f8b8b115d2a7e3b189750e6602f42f1803294f315742f2856494d7379432486c11829251e2f4894694c7369c02f4a599166237c58188dc94970ba41624947800a0cdc3618de5085e1f0433186670aca014402985ab0e5a1cc441e8b0505ea210a48fc177169e179609c82e8866f251c1f58929066e00146f2842f08621594028873715822c9c69d8b05197602040448b4f0a42292c48f86410bca14243b2491f97c2247a525ca3d0c920c5c25b81cf05d528f63b087330c3e0bd24a3c7c1066e00144a348098b5216b43b189750c7228844048cca92eb1d8c28d49479bca10bc218805109322fec69d8b050272020404489470c82000c69a85a90672111c1238bdd1aba1c9c5c68d20848f1d8c12349478022014c0c980031792361c39f891f058a0c8c51348db9a421da2423c9e10a7627a23fdca6114de29d452c8aa9191d1f164f98a6714da277435e82668f83379421784990ab91efe4f7839b14050fae2bf8b9c868f09cc387433d8b5e16c43fd43398016040219bc005066e379421784310c920144029849917f62b0c470855d020216ac008800b150e084c368827104c206a46a443378c821d643648de5085e10c43e58c2b0fa201440298bfb0e0a2a1c2d885af02020044005821304c2187c0da8947047105461cc89fe80eb236c3c68c8f1961002600486b90d6e298a004ca650d7a29aa002c0050012126403a840d081625d41a383370c02180c0a88aeb06f23204283800f0672134419e87df07d6000c11b83490ace1c1e2d48d34867b1f043df84c4867301d40028975068e0cdc301800902a22bac1bc8507001e102c206888d0671054603a83370852180c300800512ea0d1c207840b081a002424c81510679141e12b8251046d0cf600a83970b26013c07b81210246159c19a85070b2a1f043138003153637343b487b114f223540e08b2a8673159c1a4833d046e1c1c19c4151866e002424c800500ea10342058975068e10a40a886430c06180400a8593009e03dc09081230ace0cd428387c50756003c2d4882f950e08e2283c3bb052e20ba0a8c3c102a2003c25a8567022e164a19bc075081e102c0048507066e1394322884712bd25d6207840d0cd2259c55383490ace04fc5664847838220363af85148f830f042d7800e8a0f01d4207840d000a002419b8c3d087201d419b8009187a139427884ef0816103400a8013000a126420b83470c3220343248277108e257c61e836d07520eac1cb857f00061c6c31387c10a0e159c1a4823702de22b42f6876911a62ac45c8876b05fa258e4e5853b13a517b644485ed0ed624364ea82fd137522b650e8a5710b314ec228484780120cdc03a8005081613942bf83470c32000c277840f0f8a20fe5da8d34901b002419b857f000a01d420584e5068e1864277840f002a126432087c70f8a0eac0db88ad12bd1f163ee87c507a11f1e14b8dec8c330d144af4439840619a219ccd8f046e00e437e8283898a003a0a8c3c10786003c2d786cf098901d6002800909320b745f584ef09e215fc61e8439050614ac3ed86190be6180c31f833912be2ed440687c7075a0db413a823702a20d240ff81bf0aa210040f1880101a201d4018480d8c0617cc0028009093201a4128897500c2054407f808b0cba144c399452b8c8610ba141c00917d613c4277800509320a0c1d486190c060cd45514283901a10e40048beb187a15fc27782dd000a12642b4852b0c3217cc301864b107220fc1018b0f0cca0a0c310815116d920fe41f83d1068f04fc1a3483f80d201944ba85bb0cba018241cc75f0e660a7c14e8cca8cff189c486452b852e14ac2f987330ec2192a295c2970776105c6f386470cfe1d8400187330b96176c313852a901b00245f584f109de001424c86190c060cd400188591019143e32b850f0acd20360048beb0afe001427786190c7a17cc21c82dd0fba1f144af87c7976a19fc5e583d08f8b01a454480388f8330f41b68291066a239411283530aae14a428b467f8cfe0f4409d813f0a2d19fe1de88f70b5200345c3443980122fac2bf82dd000a0ebc1e186190872190c3f0895f0a4b16ac1a28a9318e110e6002800917d613bc30c84f10932180c19a8003000a0efc6ce43df800629fa1a2c5ab18ed0cd614883348673259c10186650cd211c437442d5827628820a8c345067208da002c0090cfe)) (q (ReplayFast.packedGroup 6 0x373c10340838272180c2f986010f6e0b64041863f1156249c215832902ce18fc455811915461cbc0018bb31a5a22bc1f088dc82cf22ac08c87330c422cac55180031766059a194c1390c0217cc30183eb0f6e0b64041863f11560014493842b02321f6c194806514c624f46d28560865318841f38aa282332a8c5f483288133298c078865f0cf1020e1f582d90f6e04e430185f30c0200143258bef0856300404180990fb61f9408c873317ba1f6c001820d05422cac0068253184a0fe208cc765125a158428484f7023201546ac8275064e0fe2496c2e91bc22d7a3f2c79d03c20ff2106c0031a5a059e45c80f580c2253a04ccc0100ca24b45bc86e90fb61d942b086650e6604cc0b4820d04ea0ff2041cc17088e03d42dd80990e5e2fa40b38083010e002c6098b8d02a5059e15087e502d2059c5958253046e0cac02a85430feb027c27b40998e661fd4284800b09ee2fac04c8afd00aa197c129823681eb111c60b856105d213dc50f85430a52147c39787f5001603d460547f58fea2c1a50fc7650e662fa450f4c17925a1d941f38a1e980311c46004ac983fa254e13582368feb081c3fa42d992a60b6254fc033006a001a4a9c3eb027217cc300863f0ec22b8c4a942d987d604e42f98601000a000c5f7842b15920b62404c9e90b3e279216cc4f714f211c432b8c170ac2257c4ba880905b22a7a618cda91409305e5bc82e898272fac2ad8125181701540fe8269046d2e5668f8034927f0a3c18b82be8f6f04e42f987b7172a24fc31f88ab1816249e2918dcf124d304661283fe981710ac605493f972a1edc1f581390c0617cc30080050c962fbc215837d0fb630446ae8521150e348427b892d0b520c9c04a811f088e24fc1c9872f045a146c06483fe982315742b0847116f22f743cf4bef8a4610b415486630cd22fac028801117de019c3744c0b86fa2a8a5f9c115192d2e563db81390c0617cc3008a27071a2e54455842d17d21ccc3af8621150e1994113805501462f841614be98e5e0a4c14a83e7160d2e561c68a270f6e0fac09c86030be61804325842d172a1cbc149829507ce018c5834b95871a289c00187330eca24b45ca809b0f1e236a5cac79f15ee24fa583c0610fc924b60338b790b5a15823dbc3eb027217cc30080050f6e24b431f876112a60df41478315091a0bb4312866292a71ccc0018952925b1edc1f581390c0617cc30080050c960c6c583856d17d224b43998763172a11c43318d330ab92e565ca893e97d3019c0328b790dd21584332813d044e20f4175492d8e5e0a644964b958636002c0d4886b04de02c46094b0786fa12dc2468a7892a736bc14c829b12a622da49fc7f5040e089c49f47f58cca25b45f486e88f6f04e41c68ae3071a0a3c51383eb0272180c2f98601085a192c25b8a79023e026c2388391044e2e745dc43eb827217cc30083eb0f521edc58387bd022a325c3fa87328f7b15842b285af19451ede09c860107d61ea43d08be30be62b143db85b10b561ee43de87331656198c332848d0af62084030829b143d1ede56281390c020fac3d487a117c617cc00285610836157408a848d160a015441085e9044e0ce425687b70e660b6c2238b11143f2a1c297ca810ee10cae015832b03c5149e2938a1f0a5e260a1f5c3eb0b6215840028b07026a106c0338b63888e2c444af4b078b62019c5b148e18b62019c4708561091a328c3618a6292b7002c07a85e900a90fae1f587f58eb62a1c3fa47e589b62a0c6ad43eb8fca0fac4ad8139085617cc30080050e662c1c3f08a59172924b6606829b063624b25cacac50ac21f4420d82e9011225b436d864b001a2884281800705412c1e3e68a598b56257a3f2c3eb12b62b1454481390c0617cc30086c3165619943f28a590ac21ee4387805704f209cc1064a598d861994595894b160e31ca3f2c95b027217cc3618ac51656190c31e8601000a1ccc61587cb150e1f5c3f28a59052a08e23f2c733181a0a6c6ee87e5116d256e09c83eb0c0205dc174895a960f17a419c494b809e03d449fc0610419249e29182a917d600321f5c3eb0e1110161fc83fd064e2d7a1f5c5ab0e210cde03d894b124d04e620283eb127e0cdc09c86448c3f01fc01941398272187a3a2c32f1235187e19b8645080a0fac4948595066e001420b874508621cdc5608b8b02ee1e841ab811501ca1f7c64b81010c9a0e041c18a9707de0fc40088a43032e000c475861f172a33844b4461f8e6e1d7c2a187330056187c0f148eb93aa276456c89da8e8b10141f58929066e00142d785ab0eb2328c2b28a790e121cdc5608b4f0f422c1c08a85490f7a325c19c842f0c9a1d1447581ab00a632ec109832504c2076c0f84bef8202081c261856295fb2fac2358b2b0cca07f457e4beb8cc609643344405880a0cdc09c864497972f2c35c89db129227c25e5c9ed1292275a5cec1fd00c2068c0b64b9982fa05b25bcc0650dd2298a535c0650dd117a636d81fd0cc913ae19c80fb00bd0b6e14d82da827322ac2ed84eb1bca10bc3e0866317f6014436b81390671106e3ac841a89d7176c4558b9d08660e3c02986691b9e081c5fc4405866e00142f48b990f8229ac393843109d61cfc0bb8139085e19140288053160a34ec008821312be004411085a9080a2de43148623000609843b5826f1501) (ReplayFast.packedGroup 6 0x16ac2d78b4d0f7e177c00686df066d1efe2d5806106791ede39284308edf177c1c781b10019005e458801711862b64467475783fe05b2392c63f009218042f980570df91c46397829d0dd51bf63e38aa2839f073c13046eb80c2018c02f888a8cf3000c63c456392e2276a2afc89b0ca50d8e1b18cea8a1f082c1aa40578092001414880570e7e143c24c84f1187a223c66c8334873b27544ff839d0fcd144e148836b11c9143e38b80571c2a2f2202bcba100ad0f861f0855c80af1c5c02b84308a13193c5548bf089a700341c78d550893093c38741af801a06bc1c743eb8006306a02bc04900ae000c30085f310722a521c7ca0d0019015e30185f30c020124002838f0a620f6c14884490c8610b40288053092612bc1f580030a12257c2ae85a900ae1bac6aa806080af1f7402b88990e1e134c03045098a62228456644af85220dac6fd84ae89a7093c0b644498092180c2f98601000a0e3c29882910c9610b466a80511022000c4af8bb50e6615742b2851311460d0c3b582f713ce03840eb816d00610fbe3318beb0dd10fae002805b0e110e3e148848d071e223c3008603069a2cec19a80ff0c6a080c0ff8358873301a469842d381920fda09cc61f1c15046603382e881a328041cc89d680930124068857f1741034608c813901a201245d084f10c7e0b7424c86030be6180400182d31b0e000c5d984d305261c9446c42d3800618fc6c1895f0ebe1dbc3994119800a012416e80d112be1d641a28623185503461f5804905ba126409c86030c0203443218ba109e2257c2c080030232361c3b784d28233000c1f980030ede2d1a068c3eb0006012416e84990ad204e430185f30c0200145d0864b0b0213c461e87db12be0fbc13a850308920d5c11380d101cb295461a8a1a81a3192c13a80031a4a1e3446288c7117e20c44548b13106e1da43b58d2105ee0ffc0a585091486211c06885950231034606885190a2e195c287866901ca23bc35740d1815a034405981e30066066c0d182d314fa1aba284c1cd0c722e52224c7e507f20c9c0a78d5900ce2e5c223851687df000c1f783f38ed21dac69082f7150202e46ca88a301b90fbe00184b70ede1e3c4d043eb800a012416e839b92be016e3ad8345185613042234049827218041f5805b0f421ea4024863d0c7e0e6a11cc521047103d64f08c7913c501261f5800301ea04e402d86010f421ea4024842b10422c643ef86431b05012600187830be61804291842d00a20fbc321874b1a6a15942ae8dcf0b2a2fcc02480fa87df000c3ef83ef07e634d42b28a790aba373c5828bf30e66142406e88da87c3142439940f581ea04e431f863d07d6016c30087a10f520e6e00187df0702361a17ac761003a1cca07ac13907d6016c30085f301ea190c5f7842b033f1e843d48b190fbd03d630087a10f52180c2f9864b15de1bec6938665091a148c113882118e6047c5a780838a42232a02dc3eb027203d4321805b0106067c0018d9d02862be20cfca871ab9020e02d813901ea190c31e808307d60aa429180030c5603ec2ca855c81f703ec4eb83e1134d03ee07d8c83033e1da460d8d0481f726a428089d880b70fac09c80f50c8625341f5813901ea18f4321895f000a180430180fb00b6000c0a188da80b7000c21682f50b52111c6c380510ec60a3c02d8319062a152c513851b017a112202dc28f0ec6364c02d42f5885a014429187630abe158c5828c970a3e0bd4223806903710ca64f0839b13ed08363d8820d0f7d0b6602c8a2105d5083635e820c81eb03ec04183eb0272180400280f500060b64194465f897e111a194c95f0006180c291842d00a20ca432f87db153619e42b68dcd0fca053c19383f904de15742d4876b05fa356a33cc5230c560c843888b410b2a0d5c04c88d111821da455c8a5b0eae33ac529465f80062a6c55185230e22165404c88d1118218ac55c876b0ed20bdc6af8a5b16820c041ab8ceb13b5136e33886f08653148c0018603144e0ca453f43e78a46000c1948d86871b0df41908902865330945a0409992d202644f742a994d226bc28089de81eb03ec04183eb027200144af82a90c96000c3b1832905922c7414c829b01ea2462194c0b911b50aa62f98601000a0aa405e894300650aa63b182a918fe222c2d082f485b305dc1748b708573021401942a990f61d840da806105360bd2106c9ed0736280207dc08301f5081e38b8518825b04d428f411997961eb207dc0671946373a04cc4e313e1020e1f581390c0617cc30080830c7a190c08c842b1802081c04c80fb025a199459582d90ac230042dd812d0cca000c5a885091b3a2ecc106412d8d8e331c6ad82b906d20c045ad40fb813204e42f98c0107d6020c3218a890551026610381390be60464600842b07d6020c31e80030c86180c30080051512026407d8a630ac216b43b283e71b3903ee00186fd0df603ec2b0813307fa0df46ce40fb825a304204cc6430c7a01940de8dcf0fba059c37e865f013215842d6895e813303ec04c805f071a0a4c0b64207827217cc08c8c0108560fac04180030c86180c300820715120aa44098d8685530aa43ee816685b3252c63981fd06710aa63638cc709b60ae46978368840f04e42f980030c020b6c39987631a69059e02b8664823304e404185f30a460aa433186690d8a))) (q (q (ReplayFast.packedGroup 6 0x1bec20780050416223400781cf00aa10943a583478fba1d04001859514f616ec5da876b121a0d1c4df8b91137226c44e186770ae62dd21a3c2fd18f2272a0e7c1fb039e08da105c64903bb000c30184270e0e015400781fb1b1d06be00b840d081e068c2b280f71b9e102c00281dd0c8206bc148820b111e0dcc1b58493049a1b34387824f0c761d0c3b0876b04db2a3417f830113350936007827d06dd082e207834d04da0934105426d802a0e7410741af83ba190400b840d0aca373c20781a3035e03dc002826d111a003c366842100a6124c1a383948843077400b840d1b9e159407b840f034606bc320800504da33e433e426d802a0654207840b04da015424984250e821f1c21086cd0e1e0934127834d0e5e18ea210c015001e083c0db834d0e5e204a136c40f073a09b41058236873b003c1b78223069a1cbc14b82b31025077600b840d0aca373c20781a3035e03dc0ee82910006189c2ca8005082e1924446800f04e2082c1a68357111e1efc24984250e1e1acc3d688d111821da40ad8a5b0a6e28942848a2c83bb000c00b840d0aca373c20781a3035e189c2ca8015000a105c32488ad03ba0d5c60f888d001e2a242dd82710e1e1acc4b687ad0ed6234417b88c103c61da4015839d084a2ae452d878d0a12170a1cec43519f2342c1ef41dd835e192400180f7081e00140ee8055084a1d043838d35176a003c138840514fd077613b836f001e07ec1a68237052e07721b7c4b509861c3a1a1ccf91b050cfe5018b7313b1082e0fd8259146201520eec1dd07f229fa0d7c0f70c06190c213800300aa1c1c00781fb04da08dc44787248347373c6008beb001d047e30085f30e65036e6658cd2802f005c06d8645000a01240d181af0416015c08f420b9142156c218411f823e14ac246862082cf0a7466b411f802e192406dc1af0346005c02b8049000a17cc3018c0101b6190c0b38343091a29641a1855b086230040cc83550406082402a811f071e10845764199853e0cfc0308bb882cf082c52c800307de156c1a7829f03322f5a06dc6030be606bc0d1804900ae001406d847b02ce082e14e820b19ba05b20b3c00302ce156c1b7834e82cf14c46e78cbd1b0222da06dc5f30c0206bc0d1804900ae001423d816700060d0c246855b08620d0c2ad836f06aa036c101813d00be015408f808a86df0a5c6ce40db8686156c6008b6d06aa080c104805515da036c66943438aca0d0c33441678be6300430080490d8616c41ce866516562a24030857b04062db430a87b906de059a23dc0170c9510c614e850e884304f4045439d8b620a7c07f883515d906be3e08057034601246c6820315aa005c00285f30c0606bc1ce834d046e0a7414b827511662a0454e439d8aba11c42b080fd1b1a080c332896d15aa2b3c1b68b9d1732237c28288e71b8d06be02481a31b1a080c56a8017000a06bc1a6829d052e10820d7c1a3009236343008057159e0db45b687431b05068e3ab800308f606bc0248005073a367c2b28dcf09a61dbc2188ac10b7a0d0c37d8705034617b6383800c8347068c13044d380920e746cf8dcf08f60a7400284d3069a0814446800c89a71d5c3b7852b0926014c0d784310f7a189c02b8049073a367c2b280f71b9e165400b800308f60a7438d8005082e0d5c1a1839504f61efc4af85a9001a068c13086b30df61eb43b588d305ee0ffc3b4814f0a4207342f6816f09a6078c3948bcc8f7f2984537850914e90e760d787c080470e7401185090f7d1f9e00487ac8f7b11ec0d78049000a1ef407e87570ede3794561800d0da208140d1827104c11dbe0d780170c9105d639381748eaf06bc00b86448c4314c41c7c8b7000606620d7c04900ae18042f9860308f60a743998743071e190c31087a906f20dec63987570a46373c383829d035e3672310c0170c0217cc301847b071e190c3108049053a1ccc02b80050ede367c2b28dcf0fce07fc1a6822d06da222c3b281af096a130c603488b853a16a454487dd09a51f9e07b8c7319be1d0c41f8743053a2df23b7c29d0e661d0c3b787568c43012414e873311c218842d787b90f6f2a242694621853a15743ab8ca303fe01a448e438f809211ec00b8057000a188430085f3053a1ccc3a186030c96121c3ab8d9f1b9e1edc383838e8f6f347c0d187650b5201623abc55d0ac2123407b8054890f0a740ff8757069a347c243476f83fe0d34392c36d1b05188602485f308f60a74301801700ae00143de80fd0c4215742d7838f001a068c32546218f7a03dc30085f3053a1ccc3ae8743091a01540ff834d090f0db453f447b809211ec6cf85310006001402b88b703331dac019803505ee0bf417588dc802f0124002801711562c3c0cc829d041600341a5c0fd06a9066600b872500922c3c2ed88ab00ae10c46f2842f17f614c46e786630cd222dc01a80330c420d2c00184870ed5005e3928049002e1f046f28dcf00ae190429887b7085e014c0cc829d111a1dba3dfc9bf18aa27623dbc8b710b622ba2dec7370b79005e3928049000a105c3db817701fa03fc3df80170c9a1f043f3875f12bd20c627186b711991f9e2ca81a70bbe0a7439987370c4e22b43f48813001a1dbc10281db069a09841ab86b300061f9a409c4bf098618ea3f3cc411575005e20b847b0b2a005a3dfc759147a) (ReplayFast.packedGroup 6 0x1d400b84990a4610b42058567022e03f402a81d506f2320438186fb02da363a0eac023037b148c0ccc01700ea159c08b84990b25047e19a8291044a09a202bc6c3154d008e01180170932015c6f384e50c31015e011801709ca0014214839a8047008c32280230006005c61e84e500ea00142f986030852012402b811f090e075407f820b1a69047e21c82030ab211c40eb84dd03320d42011c017187a13c42c084e509de01d424c800512be047c6f385150e5e008c20685670f86192407e81bd03ba062419a41dd80060fca0e7ca170a7629420dec27719f210141a687030df605b60fd82828047257c03a801709ca126408f8de70a2a1cbc39688f70afe30f42b48005082e012402b852b066221c407f8559041610e40ff87fb069a0d5c67c8022823f257c00b857f187a13942778075093200142f986030c8610a40248bb503ba159c07f80fd023e1cbc10581ff02da073c0de87dd00d21eda105c0370066145a0eec5590cae21c428a41d58ace075c26e829f06b1073e13c8cf9046d047e0e7829f023d06d667c835080eb068c0ee81d50816005c2ca8569082e10a4272857f036a01d432280031a6a0d1411088ad0cfe1da44238d21074202e44754075836a005c2bf8c3d09e2139427781d508520774207840b002a004c2ca84990ad2257c1a2820b00ea1d8c62f4075915a000c3b582f70ed201d4320815b9abe0c044b140758c5619240c482bd06ae0df40ca88d1118201d4471815a8417165420b8857115a0a8400187330ed61d7c4868769108e28d41058b91167226fa105c35d05fa14244ec41b5800a005c2ab8c3d09ba0a5c148849903aa257c0da81fb06a233e41ef41dd83aa005c2aa840f17d606d44af41d5802e001402480570932155c43881d50866047c14f829d071d075624c855710e20b7461e81d709ba0a7c0ea41d7853a07fc1aa41d59996018419e80da839f047c14e8ccb0006241a0dac5a90b5a003a061ccf9039e0152055c79f1495005e0558017081a1572055c017081a004c05580c30aca373c3cf87a9158218046e78ae6835f0c044e641a3800605d63b4839d02a3282c29d8a228187296406140fb82a227aa061c017081a159405580131a76014420781a31b9e001407d80c302ea103c2058015086a1914326895f0b52003c0d5824104a6000c0d587690ed6148469082f7044224bc05c8a8082eb004c69d81110f3e19343ed87e48187001400b80ab081a373c20781a30aca004c3cf8d3b022203ec0ba804f00a2102c00a8435018619043ee824d00d21b3454485bb08920902061c0030c921dac17b87690a422e2c393872b0e7e2a0417782ed03ae06a45c380c282eb15443ce40fb802a004c20685651a76013c10981111b9e1e7c301842901f605d431f83e682eb000c2c5864b0e0e003c0ba85bb0ed60bdc5a08769150234840d48e0882eb09bc1fb81d504c103ee21486030c020054009840d0aca34ec02782130222373c3cf8a790b2a18f432180030e0e003c0ba80fb145e295c50489af061e01aa07dc62b1b062f9407d4195841a1eb20bac6430c7a09cc1fe83f70df609840dd82e105ae047a055c017081a159407b819507b606bc2078dcf0816001405585af001e05d43ac86df1ace18ec0da83de82eb19140ba8ce88157005c206856501ee06540d783db081e068c2058015000a077402980ab0c8a082c1b8864d0c8a000c1ef8c251925082e3d487270e560d34107825504b218ea055c01703ba014c206856501ee06540d7820b146e103c0d18dcf0816005400280ab048e0d0419f80690d9a16ec3af82410e66093c3ca870e867f232400742478f4e1ea437d87270e560d9431d420b9582109467940ab802e10342b280f7032a06bc1ed8dcf002600140ee84250c9202ac105834106e2232400785bb00060f7c19f82468417005c0ee842500a6103420781a30aca03dc0ca81af07b6373c00a80050f4e1ea4393872b069a083c03485bb0fb2004c05586490006082c58e833f8a160fca105c7d907bd077600b840d0aca03dc0ca81af00aa0de45608434835f18042138cf30f51065652c8017081a103c0d185651b9e165420b8195035e082c0ee87e300060e72134c88f06990776001820b0c9a109420b85950fd22724313840f081609a41ab888f19f21e2c3ba88bf16261eb40ee86b30ec2214a134c0f7084a0154105864d000a09a4383800f03f60d3414b876b05222a02134c2750fb61012105c40f0c02180c31f84270f8e000c5518291111e24120eec7b1067e138c2b141cf83f6254a0d7c1950c8a000c00b840d081e068c0ca858b0aca03dc6e78005084e192c3838055001e09a40e781fb04c2223c67c81a914fd065600b840d081e068c6e78565035e07740ca836b081a15941a0863d1b9e103c10584250e821ccc3af88c90b75082e67c87dc832b0774320863d0e0a1bec07b840f08160054002819505220d3410580530326083c12a863b0e4e1d0c482420b841601520cac40f032a10943a086fc832b00540ca8055046e082e0fd888d001d077607b81dd04160d1c1b5c36b0fb90d1e20b83570f7e103c3ee8cf9084a19244468346868706a4130420b8006190c213888f06850776002820b05220d340ee838d084a19243ee800314f60e763b48c1b15410e361488055044a1f74324838d0869082e0ee80030e0a)) (q (ReplayFast.packedGroup 6 0x229419ecc371aba113c37742d794de174453986b514ea0c1c37c88c106790aa615480f5871a03d40018769150e036e290876305ae0e6c22b85d70bb202f406d41c3831a1cf42ea81c30c1d0d660588032865b027415e42dd894a12ac45388950dc503d61c6873d005225ac05280cb0006192c0c6839d0baa21e4307884f027203d4555873d031a21e42ea860f109e04e4348866d0ed21dac19682dd05ee0bfc181835911a223046738357057a02742cd898286b30fcc5e5835918610fce3d6896506b316541ac8502873b1cf41ce873d0cda183c2ec85d70e5a000c3b4876b0a420bdc0f8861f08ae257a1cec00312d60e7400483f314ce29b450d8a710f8a277462188d3112a224437143f380060e7400487690a420cb413388d11182322c2b484f302a10cb64e5832d0a8225ea1cec9e113da24244f2876918f215044f1857112f90e36001839d07b60e3405280cb00061da454382cf8a4217543b1839b0e660a6414d80db02a20b3c624884e87cf045c2b343db80060daa1c6c003071a0e7639d8174871b000c69a838d14ce286c6118a54871b000c01480a512d6032c1b5838d0ed214841cd85950fce054446884f3118215a43a4439b8a423654690438f86ca30f43ff438d93da211c5c0436b8ed21dac1b4c3310a7626e417e89d2866326d417e89ca85af1d8c606413981460b5a052c0a50c86000c19882a9104e190c61281388663029432180cb00060cc43218b5b0ed20bdc09c8a8686b318d42b04139851e1d8c60685d70bb217d409c81f0866335745ad8d61065a0c046af432d93962a1429b85c4819717f401140a58c862532014c0cb0be217fc2fd80a50d22213c198832d00510cc607b8291111e0f940ccccff06a500a606580a5109e1a4c34880f707be33e40cc8d8d0aca196c2388473036a0d4c19f8df307560a74014419980060d62052c199019617ec2ff85f1014a0cc45da86270cda000c32585ef1ad224fc248849d06ae15742ca87e711a6234444a88c10f161672198c0a50522066406585fb0bfa17c432583310d5a124424e81a309e61ccc1f0876486630a440298cad05ee0c940e841f986da08a41a640a5819617ec2f88003107e066406585fb0bfa000c05286ad093a05d458b84f2814b06641b480cb0bf617f4336804f06da08bc114833f00060dac32586270662000c0fc8175071a13ec27980a5064e035c3ed8400871b002400185690f12231446388bf112a22a45898d5d0ed61abc5588d21039e362c1658bf486d7270c57a89dc86d3032c2fd85f1065a0f7a0fcc1f913890cb65da895e8333032c2fd85ff00061a1c321869d0d361aa437f870101ee0da467c836b071a0cb41488abf033204341d585ec871b0a5c38f432d99f203dc196813f0756068c61e856515ee003c23b436b99f203dc2b08003023a2142196c3f907fa05341964369800619f419a80a302e90d9661e856086c70f0c1df83c100160f041e1836283bb077456143639ab61414280836886bb16bc5df435985ba1da21a3c37915d50d062bf8174867f0a7c26b42cf88e6105433184c107dd07e65378a6914e61ad42e88307121e25cc19e88c111361fdc6758363059e34fc329810f0902200c40e882303f22b7444a88a70ed61bc4185823b03410cf644988a50c261bbc3b4844f14390b865bb87ae85af30f427d40cb8006001406587290e5a175c2ec81750ed22a1c29084570c3e13e2065c0cb000a0b5a16ecc3d02a10b5e001876902ea148439d84f30c1e062c61e42838ac2157407b846700a909a639d81a284b310dc61b419181fe2b5426e834f0ace30f4091848f0b25032e065864a8093244c024819080370c8c00d424f801a003c005847d0a5a22e2126c2971b81091e4b388bc8487195c28f4239801e2884610422188e21b1433140cb92be190c00180050196068c2b888da81971da46908d830ed6032c47c8d72841b13cc27d80a10a9106f63b18219037907ee38b84f283bb11b403141d588da003a0a8c1510a662a820dec72d002e147a0cccb3b06a6095c10740cb8ec63672061ca67135a281c1878a9c80eb159c07f81ff03f600dc21e816c809308c41a840178bae17640194005802e1264065857f086a001401180750186106c3ac87d116de1b743118bd3002e066402482b108521c220ccc16d05ba14544af416d801e03f42b340c3802e032c2bf802302da0124205858500ea10342b38b0500260404061870882db005c065857f093210d400b80cb15d60de42bf8585004601d424c86010be6180c31e863f19021f1c21687df0026102c257845304722032065c1bd004601d400b84990196379c272880d12bd032e00b81bd004610a402486010be6139441c895e81871d7c58f40238046030c12180168187030c024840b081a008c03a80cb05621c22065c0230e12005c0618049081a032c2c280750ace2c14205851f0f861d8c58b40cb8186012420680230331030e0ea8601002e030c5f185f300461264216840b0e120d143ad8bb50e661484148852e818705b430185f30c02008c03a80170932032c575858506f232043ef80c30a4610b426884390816162c2b384c501fa003a065c003004601d400b8499000a077402a80f702462f0c438834f053a0a7c2b3835908e611c410482dd1996017c00680ca83bb008c00b8499161105b630186010046) (q (ReplayFast.packedGroup 6 0x325c2b3865708ee14041a280131c1d17262eb8bd508ee0ac22e2cd99063600ac0a783a307ed170e11b80030046130425e82b11a6916762bc80cb000603d4325859b82ea1cec2cd8c3d06ca13ec2ae846b0c69166e0c58878846f08dc0d145939656256c030458b8ba234f211bc23712bd1226238891486d71d7443987d0846f03d401185790196000c3ad8c2b10e61da4244836a842b21e43078215046d15e607a86448aef27fc54189d4889311240d04575864205fc15e4573864221522b1c27507ed156e49484ae8aab1b441db87ce8a8f027c2a445398786064402f45318d3a1aa407b836484431754110452d891e159a291c6c30d0e148a295c56109f604dc17444af895e158210ac5d90429148e2ea89670cca14f430743e788e2148c1f38ac4873711c41cd452397460882287c75b1855142e3ae8dbc8a1320cc3ae806700d21b3c1e487ce86730ce400787ee86bb0f143e540f5804603d44af85ab0eb611641ae89330da208e4252c5ab027604dc280856681eb008c52c81a301ea1bfc25245018eb6090a07ac00301e913be19383fe89af0f042298060896b1d7455a44af85d213ea255c4330f92080c35d41398e7e013c09c44938e4e1cbc160447b864a11ec06f44878e5e1c9c04e8af288fb0c94071847b83be0af222cc5ab18e1109e00184270ed102ce0598032889b15fc3d287a106ee208424d849114f213ea224c85f1045109e213853f0a72288a213c9831836261a207c25502ca06fa202cc1916950f8607f8062874708c411681e2873b12f4374421190be205a014c32107021ce42bf8aeb0b0a062410840238052008c322439b922a10ca1c6c01f14a50da61b883ab080a0d3a011c02311590d7e3ec87a7080205345aa434986222a721a0c257069d087e582851e80e3003c0384195864206240f140238052087c01180030682121c2ca871b06921e0c0ba857f164e1cdc0ca88d311120e34565434982ea15fc39b8c9b0dfe00145654341804600a416c800302ea1cdc2ae8de515950b660018340843f008c00183410d1200140ba8737159506663b1831b021218e454f40e58e6e13ca011c0290006121c00180e5000611f400187690a9a000c25580230c4e066410f88d3111222540e7864f089a1b8a10fc7ad0d7a073a0ccc8f112aa285c35e87ad043e1722084c2990e41008e0148003090e068c26c80030a9a066401182d911a62344444889511821da4290853b108e2a1c6908a55149e23f44b0835f073a17341c683e101ea0da44dc85ad0ad215e42f384f309ea04243368727012a12bc25a8cca85b3000c16c8d3486531cfc10642d98006008c4b584ab0f5a1ec41cb86b30332068c22487690a76211c6908959129227f44e9832706920e6c68587311241008e0cc800300461da43b5853b150e348417b89b906120bf44fe89d30ec623d2011c1a3089200a40018459187a124c0118de509fe2e8a0ccc1a3095611240018a1b033227841d189b505b2234446087690ed603d42f38521150e348418483310b5a19b405c89f7096a21ac5c342d993c21dcc3d88949072e0ca44e5876901ea0c6c5438d210b5216b416c81a903990e8e4f08773142a17344aa892511e20f8443f88c511a60d7c35f87b112920e5c19489cb06420a3c50883490aee103c2ba83a287c322241c68492833311240d18003033226d43b4876b150e348417b830906621d8c05c8b3713ed0d265438dc31a41066639f829108b230f40cc868b08d600144508531041a13cc45c85e107c1066661e873f084e11ec02a83490272066401144598d1a1162255c029000612ac243c487142512ae00180e5034612ac00180290e36165426b8023071a37943368a91118e322c2b4855c89af16543b4848901e90d7e342835f19cd134e4fb853713f113460318476895712ac5d1868d0b2a00a40018175187a0d942ae81131bca13ec39f80f4896b178c110800d0d8e2caa257c5e108e610543f88c5c895716540d18003094a03d21b4c9e9189e26e207ac7690ed603d41b444a5800a000c249c76909131cfc2908a8f1a4105f60be8201046d121e61a8a4c88fb285461a8a4e88f70a44308805488b30dcc13b8203031208da0ccc291111e066222bc0fd09ba0d92229c5e3053a31920c8c29f032111260148648886730f46c6442d8ec623e2213c291111e0fca210c73910421ea2207c5771b110fce1a7834d01ee0fca0abc77f02ad0ff62f0891687e7080c02a439d9182221c34186f30912322a1c6c417183a008a1abc2250dd9087e3bd87ad11a2226c46088d311122ce42a3864f17e22abc244821f021e12a46c88900867b000c3a543078b36334216bc93705dd0b3e6b48a27127d0aa6187831112ed070e0e1818f15d60e920e1c2310d1e17540c3882108d62fe2014c0290e6a032c00181750afe2b2a07ac39b150d036e17b832d1ac1029644f88d4805303d453481c3005217bc06d8b80805303d450e8a690052242451f4029800600a405280f514d20b5c50e81c301961da463c82cf0e7628ba0e1c0a501ea00a40658003132a0aa418385d514861cf40c683210c1e070c348884f1b5a140c239812114f10c1e50e899514ea27d43bc8a7314d229bc18386b50ba20b5c0c68321071a194422c8357118a231c44a88a906790d5e67587f706ae15a453c82bc871b1ad444e889b112a) (ReplayFast.packedGroup 6 0x14e626b8539116e371c07f87568543004c00a82a11a451dae53c84f68ed3379433387659bca17dc33547578b5e2cba3a5c6d71af91d2638384110e151d0e36b866a8bdb159c2ae81170bd906c62ef829d001a27ec36f81b08e830f042bc443f8dba10fc3184725897e130c31846a38d460d52390c2030d1a199238fca190d6e285a296c0ff0a5a2b5232ec4bd097217c2296c52d0cb918ce385805d152618ca052c77b0ca2029464e471b806a00dc31b47118aba158407e870b082200da387c43f15651b9e2ee85df00650d8631b863104ba1b9a19bc361066d0d2e6d98a56836318cc0d8816506963142385c63712da18c2383c4bd097218c2382c633098218da341c68313211c0e114833e8e03174432946fd845a0d4a37dc02b03d91be6218860709220152170c77305c11a0e4c5898f003e2622327c64f1401183600487ae88631834119860683231a0c07e81910862017a341c06500ce1a0a348c06708d20f0c34882688def09743354033806e00cc28f40438bb2010a1a0c34106a51bb605f8a208dc7145428c86570d691afe2b38b230ac10aae15586e28d7712e42b3418b8316182235ac5290acd1abe28a86570ab90e5611a83948d5b126c21a45b18236053a29cc5b10a711aa6028804f0d591a96027818f158d093602c800f1442356c1268c948d471374107469d8b621a6e1e187cc868f1e841a387a28d270f0c34844d789ae0a7c07f88348d2303f4218868580ca16c429c868388e605b226bc6db0412135c2f084730cd519fe3bc877f14e9193e54c89fe851b1dfc1468d748c9717546eb4077863e01da323c00b001e003445c41398e7e20b2042c0850271189e14f86268c4315fc310462d8ec62122315c5ad170d10661e2841888b71d7c22d46198ef6186230bc37f0c2d070622081c08c2b000c30a40e7864a039a2f8c7610be114be3ad8ab685370a6c29742578da611642ed891112a21d6c3e485b500f6095c3358967092201745ed863a86d309bc1b446278e621c42310c91f01c90bd639b82f488331b7c20c41f38ec607ca22dca2108b518663a68c828c2f013c30b444b8522112a1f3c5af07cd021604281728a131f4c284411f80a6047a0e0c5dd0381031e31680c68c2b1df4592445588aa0372308c01517fd0ac62d582b08c071cec59941858e7a06120ddc73d0375135e36d84d6832b09d40ca45ff8e7e2eca036c06d100917d63ad88f28be71d6443a45f18bbe2eba241c75b09050e9e18d83a68bdf1ce46a945c98eba34e22e1c49d180506062ec81808b431d8c60745798eb22f4a2aac73917cd14be3b18bd88a1b0fb456b41738e7a05ca283c7d70aa9032e2ec80ca81cb15fc07245018e7e2e7a226c739089913ae18a8ae884331d8c10c41f58ec207d2010c2930041137e23f8900896f1d646b344a58f5625aa20fc40d11fd0f5e11a8cb487971a3c39a8db0871b1a6437b42218d0e08821a2c4910d55082e389870b099d021e28c85d50d0e1ccc304808702c2082a171c18d127d0b660c38c98855b2fac29e8668850b17ec3e840d38ac2159c2478477041a034a080c00b001e2c2c0118051091e04042b0426194aa2934527838d14ad08560408113014d07c62e6841f03e1084e1bf81210925083600980230acd05ce6408173104107c640a84de83c3107c58a41c380ce29aa0dec49d0d6106ee2ec8d2a830b063c0f8881b0c1d05d628c85150cae036a0b9c6a30b061bda06dc55d055a159a065c7350d4a061430740858e6a2bac3cb818f0c1d005e07a8175038615e40658735002e09a40f04023897a11da00bc175004603d40e185790e6a2f8c0658017037a0f2c2b0855d02e6021441780db0e5a1cbc3dd820d0f3204541c388210c1e0a141eb8463030e06ec109826109d5083639a87a9165a17fc10641398e6a13ec09c8b2d166a1ea206dc5610e6a2a1c3e88bb705d208545f98c970f5217fc06d8770842b1ccc2fa8cc90ee102160b98175037a158401180f5038615e439a8017150e15743ae85ef0be6075410a88970e6617c43d4879f010a2f847054215992e1684028847682e7008c0de81750ac203d40e185790e6a005c54383cb17c6032c10a852f031a05cc3e8872d0e5e183c5968799041b044c162417381961cd40118be3150e14bc1068545031a03145db82e905b22fcc23d817285b31e3c0b942158e6a17bc0f0c6010345074e0c684b6837b0b640ba40d3802a175c643401780461cd45f1875b185612940de85610aba0ba428081d3160a02142fd852900a2045400b84770f521ccc32b80150bfe0d1415080d3057906f601181bd0c95074e3ad8c2b0be602f417181d5112e00ca0decc710f361e5c2c18aeb0eb630ac39a8be30196062c30785c30a0e1cc42ec85c9037a085442481e103a6143417846018afe12ba2e1caeb0eb631c461584a50f2e170a2fdc067108117ce3ae83c50fa112963ad84a5185517be3ae83c70fa117b6033801308da04042b345e7862225e22e2c3a50ac208c42cdc11500a9070e0ba80f50b36191c011873517c6175434780cb0c1e070c33e459b800615e4065859a8b87141c1e4459d898212f420a806284d3019c03286e4846f149c22841758af209a407a864b000605d411b80f50b3a170c372825304ba0194552857912be008c06584af0afa30f42c0875b0f9a1f842e285c90e66))))) (q (q (q (ReplayFast.packedGroup 6 0xd8a066c57f0e6e1a5c1bc87a8802f257c0028a590066135c00b86db00ca116428783b7019a1f842bf8601100a1f0421585c50795033639387371bc501d63ea8c8480b709343ae8d5a8087199c111870c8067257c002875b14b204b4021873f12be1d6c069857f0afa30f452c80050522223c0948033075e05b4289850f023e0d3434886e509d207fc316821c8067257c021873f05220a94069857d111e1d6c2bf8c3d14b200140d380f5020200cc71385710dc613a419a82c103120cba021c95f0eb62964002812d0086034c2bf895f0eb615f461e8a59000a0ebc1b6816d0a1e1a4422885211a4231dc28c805b0cae01d4260840b069a08e4395826b09f20334169404392be1d6c52c8005008604b638b81748087034c2bf895f187a296400281a702020f7a019c73b0a62010c09680330bae10a42184101877e04020d3c75b0fc2328434887cd077e2a945498525097a147c2a186b4830b09dc0c481ec82db0ebc07a87d704f21f3c3e686cf0e5e133c0fc8712825b03fc296820d0ace12c43868223045a0cfa080c2c90eba0a5c28584dd0da21b3c07e824c81b72cb402a87a904621822069c00514b2257c3ad87170d5d022638b80e4810f028415e40839702141203dc27703da08cc3864049853a003410289fb0699008e3d087a5089a0f346f440198e6e16f43d240058eb2257c2d580190836008c036804900f61cec002863d0a461394043407b92be006412b80490bb60f9c2d5841b004601b436987590f8201ec2c08ba312ce116c09d820680f7176c1f3841b00da1b4c3ac855d0ac21aec23581370dfe164c03d404992be006401185ab00921224002c73b0836176c3ac8ac50ac214ac09b80050c65012600c895f0b561aa4011c6d30bb616ac3a0839b08d2116a00cc95f0b561d6400c85d300461b2431e850f16fe197431940238032174c39d895f0b561d6404186dd0dbe01240118c3d0afe0224303843101b6139428c408992be006404186dd0dbe01243ac85ab004630f439d80050c460ac428f85150ab2217429084e901a62f840c240238ba61cec399855d0ac22dbc0118089095e219c09640498eb2174c39d87330b56010c14f829110ce00cc28f842902da119c00780b705060e3c31f81d50afe0122041c7590032174c39d873312be16ac2878459010604042c0857d0afe0ce43a387e10c7e10740d383b906ea18c2080c50f0eb2174c39d87330b5615742b087990a5604dc044845b000a0772041c5ab0eb2156c650857f03a900664af85ab02021b24287801900ca197432087948033257c2d581b102021b2428781d7003215f461e84590fae1d6410c845b00ba133c19b843f078a094439485dd0dce1c3435f876f010208cc11a8519185214041958082843316ac3ac806908860a1410c85ae887f15f419b85dd0c3a11dc15843378a1e01742c085ab0eb218ec22086bf0ede325c28c84e70549075e08081b112be1b2422c87d70a1e16ac3ac855d0ac2379409b82e90d7612bc27a86410e7e020a0d8c10112be1b242d587590e82115c234845b0886147c28a8543192214a40e480c10ac20d94008857d09ce170c3428641154504060d8895f020216ac36e8759136e11043b78206820306c44af81010b561d6422e85ab0cba143c3ac845b0c661d1c394857f0f3106c64af81010b561d643a0843f0ab61b7429686e7036230f42be857f066e1a741e180fd0fc2075c67c81b510ce088c28f8515025e14845f083f6866f1b743ac84d109960cda0d8c7590ac21c4407e81b08ab716ac3a0875908d23284628857f0e0504064af85ab0eb204042ad8623136d156e2bf895f0b561d1c3ac850f08b21f841dc845b08bb110c4db41018c9a257c2d587590aba15846f281d50ab6117436e8623025a040222ec5ab0ac21d642878681026e0ed4174845b09ea110c2a185290a3d07562d585610aba1d643a08ad501fa0754019845d001a1b7465046a98d52122636987590f92106c2ed8c3d0afe12243a387e1077201ea354c41b0da6176c3ac8ac50ac2156c09b807a8c0f174c3838ca30c0e1aa437c465d8eb2019c32e46bb8aba14ac35d87290e0d1aee2b0852b026e1ca431943398e8e1d643e888730f2a0acc19c8c970d761b82011c01502c2008c248860e800b17f400247998aba01a40328ca3095d1e563ac8067026e0f1c35f8567002a177420887ec8e8f1d6436f85790f920edc3f046818ac215743ac87d1026e14ac1e48729035a1a0403d455b8eb2019436f85790ab61f241db87370fc11c3e52a861b90b2286a268c5dd0e1e003a024c73b0e660a440218429001e1a741e180fd0fc201240da82290c1d11763ac87370f1e11742ef861b09a21f4424887468f1f0a74131443f8e821f046f2843f02d91c0e2ae8ad503b9170e03180ff0ace12c425c858f036e09dc38682350e0510fe3ac85dd087d115e3a087590592142c1df82970dba115c12641dd8eb20772141c73b0ba6010c30384310e66170c141829f0e35077638385df03b91e360a58c628f17133c3864779835610723bac57f0e6e13ea3b7c0db08ee1afc0288b048d0b0a4419a8373044a0d4a32ec7d1026e1afc2b384111a390a1636e82848b5f2c2c0ea865d09a10f862d786d908e20e6c2b385e107c114e634284d70a72371c2f085af0db20e6a3abc00b001e00c2342c0670d09) (ReplayFast.packedGroup 6 0xd9a108c29106ee084210cc7b50e2a1eca108cd031c1900de509866f142d00c639a868f0baa3752007c3670f51002e0058450801b0ed4175400b801a003c005803111f614dc32340318a420034007800b006e28840188647049e15044ba88b51ab615c41084031806222d42a0864680630864290800d001e002c0188a2109e2154406f4219849e148470a8dc7001a003c0058037144225d462a8d5a842331546e3420d809e080c25642058fb234220ffc28f084507561478293175a219c0ea41f997fa18da0c0c1f5088206b431f875f0ba61c14066829b0e360a6443d81810dd907de1c086990fb233ba0f3c73b085213ec1eb860e83bb1cec2d141d78b3e165c4ef800513a106a60d485c883ab04f428a41c78a36145409e81c683a733d40e0834e83932e9c02a41c78392030427b80130b0e10ba0e0c29f0f1d05ee17e8cfa82ef20f437b4173827a042a0a2c731082904b63ea83b907f5012e049804a821716dc00285ba82030c9c04e80c900e502160bf829307021ce4408407386fa158c02a406580d2019413781eb00ba0fda038c37d011a0152035c2910582327c051823300a9016e2e98cfc80830c0c270402394a601ac22840198082294c02d80410032008c5388a5313b602144e082fd00d61db2020c1a30b2a0014001807114ea29b452a84e311aa235c4548881000a29d435b890b12de13642a68041143501c6011801900e601c2042c57f07020214560872d0bae17e40dd85010095010629d84c918661bbc2e3810b008101ce03989d318c2272a039c57f00e6318422884e1150e14fc4c08143066102ae08089d2810b15fc39d8381010a2b0421584291b3e05dc3028b2d0bfe012c6e780f7052602aa072cd9708a101ce27082fd06060c044dc898713460e0405084a080e3001452b807100e600145c08a6880e7001443b4071800a006401185d3148615fc39d80050702021456084291b3e05dc5968605028a03dc53c40418ce619d4020402380320f542ca8005000615340118a7514da29c40388a5e80d714ec50c40238032008c035805b14a501ae0358a4d07d62892035c06b07aa1654001854d03aa01c63bd86b709c601cc2e7866f09c2234c46888d51062222444d88a90bd6257456886ef038e086c25184df04761122035c0050679008e0118a5313b615fc6268a3b09c20c0c17e898f02862702011c595004601ac475841705a20392035c0190046000c27082f705fa1cdc2bf8595000a114429080e5169e188420b81771076126c31a823316ce26ec03989be804715fc00289df004613845c783030286264a011c005104d006600c806b00e204b200cc1d30032008c044c9d307d62732011c06d15060fac4fe4019800a1f7c2bf8737004611343d2801919ea03943ba8adf17f6257c2a184a680d7074c0358071800a0f7c3ef817280d702240388a2b140a276c17f806b14a501c60e98089038215dc1ef82a303aa000c33785cf000a1e0c2ca854d03ae026435b80731062234c46888d509c2222444d88a90bd6114432886530dde086c0e3807108fe101c0fb84a302f6084422f41d7800a26520eaca2907d629420e0c1c10e720f7a0e0c0050fbe0d1c0e087a506ee0f7a0e0c0050aae2bac1eb822906a637cc1a8862707a207041cc40898112074c011c0050fbe15fc39b8022828300640a040898112074e4ee8a83140d022600287df0afe006404441b18eb230ba0d3c75d077e1f320c8cc0513f105d64cd831312fd05b65c089d682cf00ec0d0882510c904b64ee8a671606281a094c14b09dd047e3688042818f031c241410190b2272a07dc859142503d604980f18e7a074a069c225041d03360d6841c810703ec4ea407193c614cc4f4406d93f22a0c4e6400588a200140a8405b87d628aa02cc2ff1515015e5c08a4e80930fe41ff8cf906fa08d408d839280871d741ae403384e20d0a00bc73f1051001652c8033000a005c36180f50092010c39f805b00b2175434382210c961a9465f86090cca015c1b285930a79016e03380d30b0230f42be8ba31b4e133c3868223045a08ac56d850100bd0166021873f002e012400280f500661b0c52c805b0b0230f45d1807100b22a1c03640719b4e1cfc03484710bda018c3338d4d013614f4586406d802e00cc52c804900861cfc02d8581174630f400280f500e2020a021c0170092001407a80330d862964066895f0a1e01b4021844700b204ec58840438d862b142388581187a0ac45d184b3008501660198a590d86143c03680050eb605d42a1844704722c4402c83c50a522f42069c8050aba158423580f11746298a066c73b0baa1a1c11084970c121994386853d04e2244a038c0330d86296402c87d10e5a17a202dc8050f8212ba02cc06d04a21f0429585810afa2e8c3c54049800a03d40198a590d8610cc02c80530d1a1c84267870d0e5a09dc1b187d0802f005c4af8a59000a1d6c09640178092005c52c8033000a10cc148805306e60fcc1e1805912be1d6c11c40598db211c456983e08093257c00280490eb629640964049802e29640198433019a01241d7836d0322059c1f0853900e2016c32382fd191101260198a590866033400b800500921b643498a21001e2d8a024c03314b210cc06687e1009e001465084ab0f9e1cb41ca884f045e08cc1e1839b009219143ab805903ce)) (q (ReplayFast.packedGroup 6 0x15bc07585df0b1e02f4058803f005601ec0cb81e8810b0c7c442407f8d8a1b1c005407385220d4a033c665097a19a2031c6650cd6124423a4061893213e202fc3bb0ff1016e0338069079d007e50c8a1b1426007c50a405187860f04005404b8466064a020c7250e1500d62ed849117b609da00dc3ad0015006619083810e7200d4025804100321a541b38697029a014404e801b057a15d42758291052a00a402d87d50f2e049402f83f7199a04dc1e9810708e61d0a02fc26f03b60764031813501b1016e20083fb04de076c0ec8db900c501061c0832104f61f645aa8b1b023a0d7a00cc321006a012c39c8381003201043ea805b10360af425082c1092615d427583450d5a0a5402f814500c2219c0ef8545055e11ea02dc0410faa0c8401a804b00320274049808500b62cb435680618e121d7c43386310b3a0d8202dc019006a027459686ad0126021401480410faa0c8402587390702016c030875f10ce105424880730202035c28d406180321c2202dc09300b60c841f6806116ce0afc6dd87530e5e1d9c4338241030a0172030c32103be0ad403080e119fa1512030c321019e04ec67e8e1880b7100c05c870880830c8401a804b0e720e0400c805b00820a3c0d684030aa613ac49f80c905f6076c200405b87020014407849d0b1a048425083cc808300d41c08321008218fc1e6805b05222d7424e807100aa09d420083f901aa052c3a9805d0329016e020863f06421ce41c08d41057d012e39885dd0bbe012c5c94041806a0104119818d00c21aaa020c38106420af404e8b5d093a015413a81ed01aa100201ac73907020c84020807f003200d4020873907020c8404782bd09420b04249857509d60a445ae8029093a01c408e8b1b08020f3413781db00c604b402d408f808200642308b5c806b006419080c1051e06b4201855309d6092c01a80bd030203ac05382410daa023c1e640c180320444097854b018104be3af80410e720e0400c832116ba127423082bd058215d4038873110ce047431b81cb08010446020873907020c8403fc29517260afc04b823300aa018624e8b5c80831ce400c83210082152c030875f00fe03040088013052a2e4c399861d16d5030639c83810642030408882bf02fe2ef2088c75f0526219c28d40c18ebe1ce41c08321018204ec09783f703b6075415f407f8ebe1ce41478403017a03ac399406180c2100c2a984eb00fe0a02030c7d515f101063ea801900821d843af805b8a4e3572020c7d90faa1ce41c0832100c205240b180410e620a3c14a805f10ce0d840338725192101061c083210e72058c3ec87d5003219b45c982bf0e66016c10a816f0b961774225861f0fe606742ca804111a622242f58cf7022101060018099132601044ef419d8a9614620a4c7390bb61ccc1b387970292025c2ed868f0d2a0064149819d10ce18c432a84350829061609f8ca68293176c3a583670e720e0419082bd058215d41488295033a219c03186370292072c0d5411194ba1db2031c5db00161d2457d4061803208da02fc73105260a5437540198032009c24d849d03f500d63b089370aa500a602f8034804f0c846b1837d0391006619087310e5e0a4c14a80190e36044401380290852126c425807101420ad41384029804e0064088873f064231d4353827b0052127427d80a1056a1bea014c0270032044463a86a710960c840388055014200ac0c2402780320444397829505261cc438d8321164e009c63a83cd00521aac0388233014206f43554027864210a424d83cd0d5601c411980a104e10066147872f0e7e0c84320863f0032126c6f38061004e0f3403880a109da071c13540278436009a030c63f093610bc32086a7058e248c0138625014200ac0ca4019803200a6248849d005100d60318061001500a614a82930e62098c20a88670651006631f8641052a0a3c14882930e5e0c841be80350d4e0f34355878704c601c413a80a1005606543148625028a0a0c1428479003200a4194821f0ac10a160338753029e0fda141c72f0e6200143ea84791a8e1f2201ac2950526009c05180a106ce015401581950c5200d41fe859103f71cfc0fd426b92761142088c027056a0a4c39780a306ce028404d85db06421c6c138811104d509de32a863084e3126c135c055037b00ac5c141118e5e176c3a580530922354420a862f005607a2013c5db0e7e0444135872f0e96009c57081bc84d71cfc19082c10ae60f5c13541bd8642206c28185730d621b046a8402782220c8440d85db0e7e1a3c1b380270d2a315c5c982bd092615d4035829504c614f427d840b0eca18dc36a81cb12da05240d5c125026e0fda088c32110361cfc0d5811104ee01d41b380270d2a315c27582bd024a01ac0ed83f7026e0f4a0d5c63f0c820c8440d873f0dae06ac0de881b0bb61cfc013869518ae124c31d8de709f50446320863f04e20c8400586d504ee0d9c013850d172604442ba8b3b052a098c2378d4c84ef18fc320832110361cfc0dec1bd04d61ac2138c32110361cfc0a4836700e206f4135c49b09f501460288821090d093e36686cb001509362ed8dee847719040db41f58632370a0c0c75f019a06040d681f5152604ec178844105b508e642c89f6845716d42d9800a84530f1c00542218bf61f2c26187cc843b126c279421b8146) (ReplayFast.packedGroup 6 0x158c5ed80c90a2d02de05b878d076604fc15085170ebe08f211fc43d199d041613a832718520374082823f0852102c2068d9b0cd20ab4150875f0c8a103c0f2423f8166099c04581fd0e5e002c4ab851883cf1cdc2ea85e10bc602540f3828283ab1cdc2bf81d50ed6003c2358b1880330e0400c87a88403161c62b857f04020a0202fc11500bd08f6208823c81831f2c0608662847b10f41f742298e7204841c482c0842f37cc2dc408d8142315c3cd808c816301a436780b083ff33d456041e79c4e161c27b41cb8526177c39941c5851e09ca046c325011906863cb87f506cd063e0e58a3a82cf01a439982b30e0905662bf828a82632d543d38c5704f204c20aac0a1064a06340f3412b81420c642a1818e821f190c18b81fe814b0f14114403b834a0e8a016c09f0249000601d85d10d721d3401680a509c6000444e889b112a229453b40a591a6235444a88a914ed00ee2e8877b0d721d3416e87ad11a6234444a889b0c2612a42c5402d8ef61ae43a681670076138c000889f1136231c45284510f121bbc2df82da80030554052812b0626206417d886105461dec35c858b0e02000446288c7112a22a45fa8b5b0de20b2c0ac81c5005900066738789021e085c240854f058e000422f403b91a22354460889b115211443c4858b0dde12042e0803a82cf02940aa877b0d721d344318865047a0c0c41287ad09c21864418839f11a20714460889b0342339c10b8700814b05542e8877b0d721d343d782e105562a7405288d311a2235424084a9112a230444d88a917ea114467387010de21bbc2e0821707b207142278166847b17443a6884d060604ac2d382ab059210ea0aac5d10ef61ae43a6815511aa119411f824505b2136a0aac6b911520554378823d17e90cb62eb85d901250cae3598009019b1d8406643299506277216cc55f1149018639787271c2a144c050806102710a8e16c82a315590c4e16c82a310150c0e15182d9100d0bee16c82a30fd50b1e15187fc80b3016427040638cd612ec03141ed858e07b206ec14b016e037216bc7d703020b5a173c3810e72003c1d2861685b7121401d42d9924a216449842d78a0e002a16ac15116d10b4e3e58c7112ce08aa168cb01023f047c11542c98d7a0aac20480a4858f25043c28a48858b0e04677421b819613ec21584291042086a161c4bf046d0afe3bd87b0856300ac5d442af851e1ce41c0871883931cfc0e440458eba0a3c02242a58b2a3662151c9611b6e114214fc0a7004d066e0cd847303810a7639387cc853717543618664853321645074295851e05ac4768dc2851b062414782c31a4600a2145cdcf02161572142c0a316590a0e04a84f8850300542f1826684ff02840c7427d848e1ba2133c6650cd212f423a422f869a0ef41dd800a83e700a416041cd98ae0f5c11781308363274c52b834b04cd066e0cd83410ac2159425d800a833703f45724135863a09f451d8c2d01721d8c6cc84bf046e04d40d889c114ca195c0cd89ab06162a720cdcc2d1b3212fc11b81cd03360c746e1801d053206c405c87631b5627c42a1886b024e18ac3748d7b1a9a07ca13ecb891431063e0f3818f0e76180c27c82c10852029a0f3c73b05860af439881e7014d032e62b83870e7e162462b8b2d031e032c1628731014e07d6214860e8197315c0c78589165a1cfc278860f019607d213bc25f05a909ce18c8d4484e317c43b080bd05ce177431d424b8c8206b42c74241849621641204263892a133a125ca4d0cee2942120ca170cee284a11bc3b10766002a09ac28f05ad004e3b189370205004600981350021004e15c8135002508ce3968d8484430bec17640c18976030210fcd2d005107fe0ff80f105b207d62eb8028822307d408841ed93e607b40028940833f1dfc4f48d71094a1dfc3d5878316d215fc39b85210a7e1dac5a7897d08d6027c1b3819e8437029c1624215876a0c6c1fc41f5800a1e0a0f9c00310d906ee3a8828c82e31d3c2d2405f852e017a081c28f03e9026e3698c148053026c01440f381e600a2076c0ed005102f605e8028812302440144095812a00a2049c093005103fe07f80288027004c08141078026041a008c011020503d6147876303ea02e40b583c7078a17d40b881f3037606e407a802884231d6c28d41bd864206f20fdcc590a2907e66908b8083db19fc69289f283d3048462b857f0136089410841df893a0fec1fc811d045e01520e5c4fd0b2e072c43e40a981520f720edc80f093a33ba0ebc0a1101e0c8c2f7881b18ad075604f858109ed072e0028a468393028459841b18c7206c20e3c6330e0a1c9417381f2837b0dfc1fb41b190ce144443d41ab93a6075c4e740d78e620a4c06b413188020fe40988800833b193c50341978d06264a0c0c5b30d9e31c20b1c6d90db6002a0a4ca4d14a219bc52940d7851e0a5443380d6828b176c48886d3036204fc085822112ae12fc2f8412f84e62af205ac00b016a0ecc5d8408b811600a2096c9f505162712088c78113de1e14522408185220ddc02683530102044c10841018f9a0ee400540eb934621644ce40e1811e1f2a06bc1f90c610356192832c819f14bc25a8ca90015030609f810a816309f438640a785260a540144097812e00a2047c4c3021501ee1fd840104a209fa01fc1ad0c822eec6d0813b05f6))) (q (q (ReplayFast.packedGroup 6 0x8ec441402f806a026c36185db0cca1d64002805f107a09540b2805317b600bc32081b712be08ac49a87d080bf00d404d85db0372019444185f31bca104425c844507aa114433e8d210ae2054201ac1b907aa0014346805f00c61d640a286ff006a093441e814680c7257c02f8ba30cda03040dc80650d86018c04b84510a4201b405c821102a2366404f85b308aa2d8408e84f480db020c1ea806d0a662a0c4e9408381f200140ca832901e6231445f80831506271a041c83711120f541ad812907be000c0a18571098e15a414385350ed207bc19980830b9a0342094c35b07aa1c8c0948571082e1da40f7833301061bcc068412987aa0f7a076c543013e35aa04bc1b9012e251405dc1f91315025e5278349130d024649c84fa80c71b0c0dc83d51746017c39885e30bc202443ad80630b661f442fd80bd040d02463ad80bb0b6a03b428c808b0a42024404b812880c7002c2f085e30d1603040dc80650d86018c1e280bd0aa208ca031c063027903ce4378cdb13d1018e00281510a42196439487691965017e5d181b90d8600144af875b08d205dc02f86ff024604f40b680510016018c22982090e621784079835482db14843ad85b30a2a14646908657087a2b4c05940638a421b0c234875b01820014028800b0fa2082445d80630cd610340f581508247176c091413d989605b2091c20116fe002a02fc50b027a017c11540c18d8605d43e9868901822f7c15d81230706072c58c41238fa603045ef81dd0d1205d4361800502460e2c1168227030212b42f08ba504c9030634487d30d861ca4393879305a603020eec6890fa605d436182cd19de155439c88210397072c2478bf6828b1d640a24017802e050a0dcc18f037e257a0c7c23913f901964af85d50d861a1c33180050eb60b4c3e98bc900ca01a420f81a30a861cec0f540658d861a1c03285d50cc6063c3ad8005045614f43e881b9083e002c305813b0c7a090a0dcc75b0d861f4434380650baa198c0c781bf097217ec05c851e831f1d6c23481e50412002c115846f097202cc28f40658d0e0a6a008c297000a0efc1028011000a081403483bf03da06e2008c01100ca0772008c6a30022063a102c3bf0eba0a5c2a882ee83db09540eec55106090046351820f009e004207cc1dd032a1ddc0f6861b01f1077600288ad0ee61c3a0e1c311132500ce10483bb0065005e2b8849903ba005c073888f105504a63b681290bce26ca094c309178a25fa080c1c30201010e3958129053a010c176825d0455010e3e48043045500de01b8a1882bf00140ca414584ae0512069c15f01a508062ed8209161e00d43a141f5893a08720f5c4f319661274247866280cb05940328cdc80d7223c03541e986ee208434a811083cf1ce427d821b0856181421041e58bc61c72064c5d90ba61cb41968359063203220eec73f01422bca0eac5d703e9072e3e58adf15e105d636187d30d12072c0ba87cb19ea0dec396872715be31720e5c6c30fa60aec0ba8946838712dc11541018faa12dc3ac867b020106fe3ad87d7037e08ac3688d64837f1f5c3ad8d6f05ad06f61c08739040904f6124850b041208aa070c81302e500361da87d5001a04f4070417982f214520dcc297045e019603283548343040c0cdc2a909c104fe12f813f0986002a00dc3ab0035065614c8a40831f01941a640258eba009428480a481b71cdc007409583ba13dc2798095013e10ac2ec80da81c31d740708b0083030dbc284417587860f0400586cf02ee1a240c7883302ea12ec39481810ccd063e344872d0e4e19940c0c33b0f4505de3ad8181195e002c115869a82eb1a2436180c10f9105a6154817482bb0c9c68341598fb20b120a7c419045504a614e8b5701c1041e2b581f0820b072c01440d59b2a366c2ca8437080a1eb2064c0f11c1503160ae81b8810309b42704075831e294a032c115002101361dc8128805b1cdc5938c8500ea03241c0804d01021e5c34783670d2a1a5c05184eb00ca0b9c06a832301ce0534016829f018a13ec06c840d03b206f43a9813702b2041a032c0a30c8a00ac08284fb0bee10bc205840d002a012c27b8321004e1524249806507ea07ac0bb81be80cb049403285291a9a0bcc28f41059a42028c5f082bc810303241c08ac10402315c040822503fa0abc0df80871a4200ac0ca8868810f0c8c043408181920e045608c5700ea2c9c39b80810e62029c33286690386103425e800b15920ad438b84f8810303241c08ac118ae162403a8201164e23946908081020a2f845c94105805217843328669038612f40a7800b1592094c15b83f681030e04560820100ea321459383e9172600a42f086650cd2259c1ce404d870201d46428b270e6e0a44082804d1076315c1018cf101020fa40f48b92809b0a44642868f06ce1a546b180a3004e0fa402683571c19041639b857f001e03dc0cd84fe819311445938d21016f2a1c64280750a8603240f3810518ae161c2bf879b016e080c21c820d04ce2f6c23782170a2a2034397827c820b321406480750e6e20ec05bc0b71299032639b81a0816f0c9c0f38c850e6e02dc56084f309ee0fc458c84250856123404a8669055a05940b481e50e661d7c32240b7864e079c0ea8075190a1cdc2c48c570b0e08043cd8275020a13c404a823f016e002c2dc896717d6) (ReplayFast.packedGroup 6 0x5940a3836700aa080c13a817d00cd003e03c83710f52003c0ee8125027e196c0e0801b1a01011e04c8117035620241d08046822f06c44f440ef80f20dc41d687a7069e03bc1b3406f80de271203bc10d021501ce03b873906ee0a4408c8b5507ca045c0394137823e06040b28054825301dc16680d2823f051c0f2407980f2068a08cc37719dd044e4ef89c502f62872082cce303220c3c602899e818f1d7c0bc40a586ce079a032c759018e0194052801d0fa2110442e851e80f301e40e340cd81ee033427d854709e5025639b84f3012a10ac2fe81fe81cf014c3b640c98e6e032427b40db82e21eb42cc8a32819b06546cf818081931cdc08f811909e502ae2f0807f18ba12b423781fd001502a614280c880f3138403c8bc881230a3c0bf809080f301e42c3814312bd01e603c828f05ee1cdc41081c50582240c0518055031205a2048c1a502120bc40f1813b04a20f3a03cc9e704da039c4af407585fe02aa035c73703d2062c2158c5716322b02031cd991a160b0c616404780061cdc30a814f00c6011c58c8371070a067c3d887af168a16540c28181091a048c58284f309f600240828074808f000c02387b1033e01e430a814f15821cdc0358091001e1a5407b81dd024a074a048c21910b21c7a023c615029e2b0400187370b2a167c0c28181092202440ea8075008e2cb407b8113033e13ec306840d0bee328c5b785fd0ebe02a417a8166808f053c0c0818500c6000c39b83cd1bca0b9427984fb0a86011c2538e0d033e2c14082860c80eb01d42328a388123053c39b800f074a044c6f284fa80f318540a7818100061ec415f819f01ee036c0e7845080d70e5c30a8063008e000c2ca87b1033e0ea400d851300a604f46944063829e1eac00187370fbe1e943d0806b0b2a1ec4031819f00be0502035c7a10f4a08d40c2818115be166a023c14f072e1eac0018737008e067c3d88595030a060409b82e909f613dc2468de50a922c641d28ac10c1a328c2fb85fd019a1d4a023c14f0e6e20ec00d83ab008e0fa403c854909ee07d403584a7030212ec0ca4079829e1cdc0a28185030204a40bb80f700d6075c5968079012106d609f818482a71cf417140ff8e7e1cc42f185e103e500e63ec83e30ea60f4c3d382630071019e07f806702a503fe39885e101fe0d4a0a9c2030872006c0a981b483d3174c63541e783ce198a05bc0b708a1079e091805483bf09ec5aa87d903cd014e0ef82fd00a60cc20f3c38502b90796091818483bf274c42c833083bb03dc0ca40eb861603aa0edc30d1309075e07f8180800f06b400341d5882237620e6cc2d0cbe3662063c0a5018d062e2e9863f0315034e0b2814700a901ce039834101a505160a2813d0015072e3d187a1028e2c62082c5430ebe147c25384410209047e0c285e5032904666cf8ca302320602052c0a50dba1d74032844304e2147a063c75d00ca37e43e88579018e002a012c7d3023e00920e3c05f09c102fe11580bf017a31dc21e800a83731d842ef81b3044106de0b5825b020503e618b80f881e7110407940018ce2000206bc72f01ad02a63bc80a88183175c06040b18ebe02c204fc7d5013d033e3ad80ce834f15342c841a18a9a16e20cdc54d0b1906562b28194830b15740ca41818ac2065207fc0ff032905de236819482eb15f40ca416d8b0206520b2c5850329054e2ac819481ef03dc0ca40fd81fa06520a7c57f0329051e2c18194828b16b40ca413f88e2065209ec5a9032904a62318194824b11cc0ca412388d6065207cc73f051903ce2f0823c812b1cdc04a40e58e7e087a068c797039902d618e80b4819b1d840e3409980060262021c7270085032606581e680c30c8c03040198e720062061c319052902a606680a88183029c06440b38fae2c02058c5dd103d02b63eb82d0813f0e040ed409b87ae077a04bc75b03f5020e3ea81d680e30c8403840778e721a7a035c73f00d5016618f8058804b30fc012406d8e6a319a034c73b03a901963ac814e80c707a407c403f849e00fa02cc0b900b1017e0288309031d01663b181ad1b420bac398801d0882207c09f851e80a721644dc40258fa6069c012405181ca26e201fc641035a1d84125841d1692104c398803e806b147c2598446806702e403b402f90d60ec45908d86800b257c0028033006a06e2002c1b9005e001401aca830155001601a8005034500d601a8845137100d642c8845136900ce01786c30a1600cc11540058eb61cfc6968005062e0a3c69180bd043e022c17782c1026e1472017c02f037201640d083d50cf900be0288069006a1b0c0178065000a0f044b382510512178423a848b0c921c32028c75b03721b0c11587d100a2014c052805880a700bc01a81b907aa019436184b909661924333870d044602c2028c75b0d8608ac3e88397005e00d406081b907aa03e4032805300be0794234850b00a2000c28f80ad00c61ca439885e10572187c05981530e8a2f1c061806d0cce131419d8203099a015409280ab0ad20be2036c0630e6200d40dc83d50d8612c4330870d0dfa02c2031c03503720f5436186630e42018a02fc75b0d8608ac3e881b907aa017c0c283c880bf1d6c0dc805f0a3d018e25880b080bf02e40cd4053805e0194324402f806a1b0c0028759005e0794587895f08d208ac1ba81230a16)) (q (ReplayFast.packedGroup 6 0x3043994033808a2d4c000873f01420b7c3aa402f80020c64147873d03920714050818700ce382c00ec4fb08520d6200cc0010646150c13f4011800202840a1816d02ea01c2006c001008e0722003c001062e1d8c147873f1a461ccc6e980e501fe02f407c808b022a00d2002ca0113fa2f3c4bf4001838e001400c800500a200040088d28800300340328000800b0f6c000800d0eb2014400283b500ca007407581ad152e001c03e8731093e0384025401d800200340328d2880230c340ed8b89130100364af80031b0e0004270805300b22f22000c001005e000400e8001153a03a2000c00100660142000c3db0002257c1da8199024e068a000c00f12be003400288ad002200fc5278a510002294a01fc005003f114429d81cf142a000450c4011800a114405c87630a4205446cd873b039a03b442780f2801b0014005c8ad009e114429d801e800b138402f84e1000a014c00680eb00a10016270805f0016138402983b50fae0014008805105ee03ac13d8215007e01245e4827b0fae02b4059804d06de042a005c95f00a21384005830d130e138418688591301002e00581a2805f26e44de8bcf12f1007618680ba8017138402f80530ec6000c17b80b91b3210b40318c2d097e08dc6e1872b003a03b40178145016a002c004827b007e1e32017c05f005e014a004c009034d0186004806080cf002441540578012065a02ac0090339007e004801e80930024024404f80120982025c00906d5010e00482ce807f00242b64039801204e201bc00913b900d60048390804b00244d6400f80121c3a006c31b001a00ac0d6803f07660212006c27b0c822eaa004c003006a003c012800d0e72002403c8037009e0e040368aff16aa185c474403780f2002400681f700f200940068151001200e40de8739006e003c02189a5134626bc4d48997133e26642cc85cf09aa06ea021cbed011100e603c81bd0fb201ca006c043001e00340278d86804b0024012828f00f20c5401c80790fb204a45e08159045212740cd403980f20e043ec88e51ac604c2012c0090086009401c4043950e003c02880eb0ee100e66c3800f806a003c384403780f21f64025403580f22c9c004400f800601e4004827b006a003c34c86431aae01e43ec8699041612541c6403580f21f6439c8381167a2c6a007c009001e2c9c03c400f80860024027807904f61f6401b81df001e0b5452b8a61143a28bc534815101ce1d8c05c842d10d60444096803509aa041a01ac1cb028a1cac28f8b850b422a4c00584b31579003e01b80430012013c03c8151001e0b5452b89c514c228745178a690ad613542e681e10eda014c153842d03e21e144fa400f80f20c9c0ef804f04f61f6400781cb0e521c9c02a8145023e2c641af815d080202bc069814b007202ac03f80b9006a2af201bc009009e00dc03740558d1201e43638beb16f604ba027c1bf00f1010e03c8009164e00243208079020209ec021805302a2013c59f8a2e809f054403c800904f61904021805302022cfc089404b83961a845aa80d31735010e18d80590561002602580790012003404f8381101e1f540af80430336013c08e855100f5010e004800d0aa2010a025c0790012003404f880f02be0c84021819b00f20024006880f0faa2bfc190809b076e0ee400583af0702084c11481210e6212842ba83cd12ae058c3e4404380f22bfc407808301a10036028800d006703ac270400d80120f6c03c8c3f0eba1f541da87cb0986003402182690dca023c019826f074e16c410a404380f21f5418d83b5008630fc3ae87cb0986033c25a816318de05cc099809b05de311c1fd857b0cd2123c58c400d80f20c6c61f8101035a0032016c323029a02740714023810e23940b0804a801322b40048023005a068a018c1550345008e0d1800900aa008c0a78bc900621c5c0644031829e1cd441d8095165a150c0664023829e01e401183a5163210ac091803080ab068c03c8bc900aa294c2cc8a19026a14ec0734055929a2f24004800300460f6c195805511a62254033800300aa234c44a8859142e2da402b8a87142a09646164067800629445b48a8700b230b412c8a4e80ab1df43d682a501b500de1838b68805b032c03c83810e6a02a43d440238d1e01e4035802c8033014c0e84009804601e40048381003200dc5e44047836e03140b54037838a068a004c05501f6015401b8bc90032000c023877f1b0e015c004895f00061144290853b01aa2852023c055008e21644f040578006016469a4055806e2f2400c8003149a055c1a589b910b6268c4af8059149e03542908056808f2f240238018806f068c01b8bc8808f01e42168a8716d100de05b80788033006407d8a4c8033068c00c807915f20f6c1c08055010e05bc033804711a622242288859039e00dc636404781321664023406794a2052408b8b5918d9006657c83db034601e419183810e722394050808701fe00b400c80a71a360d5c32686110d2e19a406b86f4803301e4642802d011a0062023c047029e150c064405595f201e41ed801b8a26068a007c07906e2006c02a800f0e521cac1238077028a04340478067041a029203bc1b5030203f40054067801e1cac03c8371009e03dc0ee8137027e01da02ac01b001e1cac03c879106ce0da407781dd027e002a00dc07906e2) (q (ReplayFast.packedGroup 5 0x202003c001000600141488018800b000400d800388a2348400484e1000e0014136800b0006041407a8000801700042708005001209b4003800315c600ba003c00509c20024005800708a219e4269830f1339002e000800909c20014136828f05ee1cfc05081c91236060c604816b12bd002600484e1000a0122004c1a3000200141478018800b2f2400280090006138401f8010800b003c00484e1000a002a007c0090006003c270801180262164013400f80660002004c1a31792002442180010142000c27082f70a86050c2b880110932029c1be80710816021c0a6802d012e07641db83f680130024002826a80130004001828f09c20bdc3ae83b5021206a45a98717017d0016000800316a602e44af400389c20bdc004801502d209b40018005020a00041478044800b13840048015000604142708009002a00141364007803a27e2001c00109c2002400a826d02d20bdc39f80a1039207141188067006a046c0018021007a003a001c00109c2002400a816904da028439f828f00060bdc48d864d0372001a00ac01f084e00042708009003e279c17b873f002a06340788153008601a4051802b005200ec01a401580021384004801f13ce000c00a85530806016c13b804704d5005600a80550622015a00fc0090096068c000828f0012006600b895e8017002c33c8013933a0c044e5400b835e267a004c1a31792002400c895e8013257c0008003115a002427082f70c9a00f40508543028615c406f8de5093202e41be80391c4e004c0138023010e035c156801e8013257c5e4800909c20bdc0d180010ebe02842a181430ae2004406e84990e62029c063837d00e21104020814d08f900265e480010062002c001c0030012012a009c025060200da001c95f0002004c147800309c20bdc0268169008b370c0db805b197202e43b08b290089013600085530806011c02d82768027257c009845080070024001804b89c2012603a818e803b0c3c4cf401583862822001c0090006001a007c01d01b1001e4af8005800213840b480c3036e040c00a805b197202e43b18c208007003c0d180010012043c4af8001051e138400180070482005c002898d0622262c4c9897d0d7a2d0a00bc01700010026004895e804f268c18089d28013002422840118002150c0138e15093215c2004c4e10026056c00081510a42138417b8d2100c2004470a80a10ae2037424c837d053e00242058c270a2a2d943a981a0802700043b18d2102a202e40098d99097e2e32023c0010ec20c5c0d6840300b202c4015809101790116000810302d606cc02e8093125500be3ae802e807f000439e828f0eba) (ReplayFast.packedGroup 2 0x8a234840d18001000a001c04040018346002400180150016257c0098001002201640d981928013257c0d180050006003c00b800d001100060958000802b0714000401383920002008c16b0001003e148800080170dcc0004009800200140018291002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2414490 : (runProg 6 (evenMask 217) (s2414490,get4 s2414490 0) p2414490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h52 h58 h60 h64 h100 h105 h112 h125 h188
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2414490 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3376,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1037,Z4096,Z1037,Z1037⟩,Z1639,Z2581⟩,⟨⟨(R u65 Z399 65),Z3762,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1213,(R u6 Z1914 6),Z2768⟩,⟨⟨(R Z627 u69 69),Z3926,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1384 60),Z2179,Z2898⟩,⟨⟨Z875,(R Z4020 u100 100),Z875,Z875⟩,Z1520,Z2362,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3546,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1077 6),Z4114,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,Z2625⟩,⟨⟨Z463,Z3823,Z463,Z463⟩,Z1263,Z1958,Z2794⟩,⟨⟨(R u70 Z677 70),Z3952,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1412,Z2223,(R u57 Z2927 57)⟩,⟨⟨Z919,Z4038,Z919,Z919⟩,Z1547,Z2389,(R Z3205 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3611,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1120 7),(R Z4132 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2680⟩,⟨⟨Z521,Z3874,Z521,Z521⟩,Z1318,(R u71 Z2003 71),Z2833⟩,⟨⟨Z735,Z3976,Z735,Z735⟩,Z1460,(R u60 Z2243 60),(R Z2998 u124 124)⟩,⟨⟨Z951,Z4059,Z951,Z951⟩,Z1575,Z2446,Z3247⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3670,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1158,Z4152,Z1158,Z1158⟩,(R Z1875 u5 5),Z2745⟩,⟨⟨Z578,Z3902,Z578,Z578⟩,Z1357,(R Z2140 u58 58),Z2853⟩,⟨⟨(R u65 Z826 65),(R Z3999 u112 112),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1491,(R (R Z2325 u105 105) u125 125),(R u121 Z3040 121)⟩,⟨⟨Z995,(R Z4078 u100 100),Z995,Z995⟩,Z1615,(R u121 Z2531 121),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1045,Z4101,Z1045,Z1045⟩,(R u1 Z1653 1),Z2589⟩,⟨⟨(R u65 Z411 65),Z3778,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1220 57),(R u6 Z1923 6),Z2781⟩,⟨⟨Z633,Z3932,Z633,Z633⟩,(R u60 Z1388 60),Z2202,Z2906⟩,⟨⟨Z882,Z4025,Z882,Z882⟩,Z1526,Z2374,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3568,Z88,Z88⟩,⟨(R u70 Z1093 70),Z4118,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1727,Z2630⟩,⟨⟨Z471,Z3829,Z471,Z471⟩,Z1272,(R u7 Z1971 7),Z2801⟩,⟨⟨(R u7 Z703 7),Z3958,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1423 u124 124),Z2228,(R u121 Z2932 121)⟩,⟨⟨Z929,Z4043,Z929,Z929⟩,Z1561,Z2419,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3620,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1127 7),Z4138,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1796 u100 100),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨Z554,Z3878,Z554,Z554⟩,Z1322,Z2028,Z2837⟩,⟨⟨Z768,Z3982,Z768,Z768⟩,Z1468,(R (R (R Z2274 u100 100) u112 112) u124 124),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z973 u52 52),Z4064,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1581,(R Z2461 u64 64),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3708,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1190,Z4157,Z1190,Z1190⟩,Z1884,(R Z2751 u125 125)⟩,⟨⟨Z596,Z3909,Z596,Z596⟩,Z1366,Z2156,Z2857⟩,⟨⟨(R u65 Z835 65),Z4004,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1505,Z2329,(R (R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z1001,(R Z4082 u112 112),Z1001,Z1001⟩,Z1620,(R (R Z2562 u52 52) u58 58),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1054 u69 69),(R (R Z4105 u100 100) u112 112),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1679 65),Z2593⟩,⟨⟨Z448,Z3784,Z448,Z448⟩,(R u121 Z1249 121),(R u70 Z1941 70),Z2785⟩,⟨⟨(R u70 Z661 70),Z3938,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u60 Z1394 60),Z2214,Z2910⟩,⟨⟨Z892,Z4030,Z892,Z892⟩,Z1531,(R Z2379 u112 112),Z3195⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3575,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1100 70),Z4123,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1743 u100 100),Z2641⟩,⟨⟨Z503,Z3837,Z503,Z503⟩,(R Z1293 u58 58),(R u71 Z1988 71),Z2805⟩,⟨⟨(R u71 Z720 71),(R Z3963 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,Z2234,(R u121 Z2943 121)⟩,⟨⟨Z937,Z4048,Z937,Z937⟩,Z1565,Z2424,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3651,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1144 71),(R Z4142 u112 112),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1810,Z2721⟩,⟨⟨Z558,Z3882,Z558,Z558⟩,Z1346,(R (R Z2063 u100 100) u112 112),Z2841⟩,⟨⟨(R Z789 u112 112),Z3988,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1478 u125 125),Z2297,(R u57 Z3012 57)⟩,⟨⟨Z983,Z4068,Z983,Z983⟩,Z1585,(R u57 Z2499 57),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3716,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1196,Z4163,Z1196,Z1196⟩,Z1892,Z2755⟩,⟨⟨Z610,(R Z3915 u100 100),Z610,Z610⟩,Z1372,Z2161,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z846,Z4012,Z846,Z846⟩,Z1511,Z2335,(R (R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z1011,Z4086,Z1011,Z1011⟩,Z1628,Z2568,Z3335⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨(R u6 Z1067 6),(R Z4109 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,(R Z2619 u52 52)⟩,⟨⟨Z454,Z3801,Z454,Z454⟩,(R u121 Z1257 121),(R u70 Z1949 70),Z2790⟩,⟨⟨(R u70 Z670 70),Z3946,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,(R Z2219 u105 105),(R u57 Z2921 57)⟩,⟨⟨Z897,Z4034,Z897,Z897⟩,Z1535,Z2385,Z3199⟩⟩,⟨⟨⟨Z161,Z3591,Z161,Z161⟩,⟨Z1110,Z4127,Z1110,Z1110⟩,Z1754,Z2645⟩,⟨⟨Z510,Z3861,Z510,Z510⟩,Z1310,(R u71 Z1997 71),Z2811⟩,⟨⟨(R u71 Z727 71),Z3968,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1455,(R u60 Z2239 60),(R u121 Z2979 121)⟩,⟨⟨Z947,(R Z4055 u112 112),Z947,Z947⟩,Z1570,(R Z2432 u112 112),Z3243⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3656,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1152 71),Z4147,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1852,Z2733⟩,⟨⟨Z574,Z3896,Z574,Z574⟩,Z1351,Z2117,Z2846⟩,⟨⟨(R u1 Z804 1),Z3994,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1482,Z2311,(R u121 Z3036 121)⟩,⟨⟨Z989,Z4072,Z989,Z989⟩,Z1598,(R u121 Z2523 121),Z3305⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3749,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1204,(R Z1902 u69 69),Z2764⟩,⟨⟨Z618,Z3920,Z618,Z618⟩,Z1376,(R Z2167 u105 105),Z2886⟩,⟨⟨Z860,Z4016,Z860,Z860⟩,Z1516,Z2351,(R u57 Z3112 57)⟩,⟨⟨(R Z1025 u5 5),Z4091,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,Z2574,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1039,Z4097,Z1039,Z1039⟩,Z1640,Z2583⟩,⟨⟨(R u65 Z402 65),Z3763,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1214,(R u6 Z1918 6),Z2770⟩,⟨⟨(R Z628 u69 69),Z3927,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1385 60),Z2191,Z2902⟩,⟨⟨Z876,Z4021,Z876,Z876⟩,Z1522,Z2363,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3550,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1086 70),(R Z4115 u112 112),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,Z2626⟩,⟨⟨Z466,Z3826,Z466,Z466⟩,Z1269,(R u7 Z1962 7),Z2796⟩,⟨⟨(R u70 Z679 70),Z3954,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1413,Z2224,(R u57 Z2928 57)⟩,⟨⟨Z925,(R Z4040 u112 112),Z925,Z925⟩,Z1549,Z2390,(R Z3206 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3613,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1122 7),Z4134,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,Z2686⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,Z1319,(R u71 Z2004 71),Z2834⟩,⟨⟨Z755,Z3977,Z755,Z755⟩,Z1462,Z2253,Z2999⟩,⟨⟨Z952,Z4061,Z952,Z952⟩,Z1576,(R Z2456 u64 64),Z3255⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3689,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1163,Z4153,Z1163,Z1163⟩,Z1880,(R Z2747 u125 125)⟩,⟨⟨Z579,Z3904,Z579,Z579⟩,Z1360,(R Z2141 u58 58),Z2854⟩,⟨⟨(R u65 Z828 65),(R Z4000 u112 112),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1494,(R Z2326 u125 125),(R u121 Z3041 121)⟩,⟨⟨Z998,Z4079,Z998,Z998⟩,Z1616,(R u121 Z2532 121),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1048,(R Z4102 u100 100),Z1048,Z1048⟩,(R u65 Z1670 65),Z2590⟩,⟨⟨(R Z417 u105 105),Z3780,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1223 57),(R u70 Z1935 70),Z2782⟩,⟨⟨(R u6 Z648 6),Z3935,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1390 60),Z2203,Z2907⟩,⟨⟨Z884,Z4026,Z884,Z884⟩,Z1528,(R Z2376 u112 112),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1095 70),Z4119,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,Z2636⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,Z1280,(R u7 Z1976 7),Z2802⟩,⟨⟨(R u7 Z706 7),Z3959,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1424 u124 124),(R u60 Z2229 60),(R u121 Z2934 121)⟩,⟨⟨Z931,Z4044,Z931,Z931⟩,Z1562,Z2420,Z3211⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3633,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1129 7),Z4139,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,(R (R Z2698 u100 100) u124 124)⟩,⟨⟨Z555,Z3879,Z555,Z555⟩,Z1327,Z2033,Z2838⟩,⟨⟨Z771,Z3984,Z771,Z771⟩,Z1471,(R (R (R Z2275 u100 100) u112 112) u124 124),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z978,(R Z4065 u100 100),Z978,Z978⟩,Z1582,Z2488,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3710,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1191,Z4158,Z1191,Z1191⟩,Z1886,(R Z2752 u125 125)⟩,⟨⟨Z599,Z3910,Z599,Z599⟩,Z1369,Z2157,Z2858⟩,⟨⟨(R u65 Z837 65),Z4006,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1508,Z2330,(R (R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z1002,Z4083,Z1002,Z1002⟩,Z1622,(R (R Z2563 u52 52) u58 58),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1055 u69 69),(R Z4106 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1682 65),(R Z2615 u52 52)⟩,⟨⟨Z450,Z3786,Z450,Z450⟩,(R u121 Z1251 121),(R u70 Z1944 70),Z2786⟩,⟨⟨(R u70 Z664 70),Z3941,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1395 60),Z2215,Z2911⟩,⟨⟨Z894,Z4031,Z894,Z894⟩,Z1532,(R Z2381 u112 112),Z3196⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3577,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1102 70),(R Z4124 u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1744,Z2642⟩,⟨⟨Z504,Z3840,Z504,Z504⟩,(R Z1295 u58 58),(R u71 Z1991 71),Z2806⟩,⟨⟨(R u71 Z721 71),(R Z3964 u112 112),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1450,(R u60 Z2235 60),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩,⟨⟨Z939,Z4050,Z939,Z939⟩,Z1566,Z2425,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3652,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1146 71),(R Z4143 u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1820 u52 52),Z2722⟩,⟨⟨Z563,Z3883,Z563,Z563⟩,Z1348,(R u57 Z2067 57),Z2843⟩,⟨⟨(R Z790 u112 112),Z3990,(R Z790 u112 112),(R Z790 u112 112)⟩,(R Z1479 u125 125),Z2299,(R u57 Z3013 57)⟩,⟨⟨Z984,(R Z4069 u112 112),Z984,Z984⟩,Z1586,(R u121 Z2516 121),Z3292⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3733,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1198,Z4164,Z1198,Z1198⟩,Z1895,Z2756⟩,⟨⟨Z612,(R Z3916 u100 100),Z612,Z612⟩,Z1373,(R Z2164 u105 105),(R Z2883 u64 64)⟩,⟨⟨Z849,Z4013,Z849,Z849⟩,Z1512,Z2341,(R u57 Z3106 57)⟩,⟨⟨Z1013,Z4088,Z1013,Z1013⟩,Z1629,Z2570,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3515,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1069 6),(R Z4111 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,Z2621⟩,⟨⟨Z457,Z3803,Z457,Z457⟩,(R u121 Z1258 121),(R u70 Z1950 70),Z2791⟩,⟨⟨(R u70 Z673 70),Z3948,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1406,(R Z2220 u105 105),(R u57 Z2922 57)⟩,⟨⟨Z898,Z4035,Z898,Z898⟩,Z1538,Z2386,Z3200⟩⟩,⟨⟨⟨Z162,Z3596,Z162,Z162⟩,⟨(R u7 Z1113 7),Z4128,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1768,Z2646⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,Z1312,(R u71 Z1999 71),Z2815⟩,⟨⟨(R u71 Z729 71),Z3970,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R u60 Z2240 60),(R u121 Z2980 121)⟩,⟨⟨Z948,Z4056,Z948,Z948⟩,Z1571,(R Z2433 u112 112),Z3244⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3658,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1153 71),Z4148,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,Z2736⟩,⟨⟨Z575,Z3897,Z575,Z575⟩,Z1354,Z2121,Z2847⟩,⟨⟨Z814,Z3995,Z814,Z814⟩,Z1485,Z2317,(R u121 Z3037 121)⟩,⟨⟨Z990,Z4073,Z990,Z990⟩,Z1604,(R u121 Z2525 121),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3756,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1207,Z1905,Z2765⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,Z1377,(R Z2168 u105 105),Z2890⟩,⟨⟨Z866,Z4017,Z866,Z866⟩,Z1517,Z2354,(R u57 Z3116 57)⟩,⟨⟨Z1032,Z4092,Z1032,Z1032⟩,Z1636,Z2578,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,Z4098,Z1041,Z1041⟩,(R u1 Z1644 1),Z2586⟩,⟨⟨(R u65 Z405 65),Z3775,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1215,(R u6 Z1920 6),Z2771⟩,⟨⟨(R Z630 u69 69),Z3928,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1386,Z2193,Z2903⟩,⟨⟨Z878,Z4022,Z878,Z878⟩,Z1523,Z2365,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3551,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1089 70),Z4116,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2627⟩,⟨⟨Z468,Z3827,Z468,Z468⟩,Z1270,(R u7 Z1967 7),Z2797⟩,⟨⟨Z682,(R Z3955 u100 100),Z682,Z682⟩,Z1415,Z2225,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z926,Z4041,Z926,Z926⟩,Z1550,Z2394,(R Z3207 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3615,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1124 7),Z4135,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1794 u100 100),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨Z526,Z3876,Z526,Z526⟩,Z1320,Z2005,Z2835⟩,⟨⟨Z758,Z3978,Z758,Z758⟩,Z1465,(R (R (R Z2270 u100 100) u112 112) u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z956,Z4062,Z956,Z956⟩,Z1578,(R Z2458 u64 64),Z3256⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3696,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1172,Z4154,Z1172,Z1172⟩,Z1881,(R Z2748 u125 125)⟩,⟨⟨Z580,Z3906,Z580,Z580⟩,Z1362,Z2154,Z2855⟩,⟨⟨(R u65 Z830 65),Z4002,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R (R Z2327 u105 105) u125 125),(R Z3050 u124 124)⟩,⟨⟨Z999,Z4080,Z999,Z999⟩,Z1617,Z2537,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1051 u69 69),(R Z4103 u100 100),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2591⟩,⟨⟨Z421,Z3782,Z421,Z421⟩,(R u57 Z1229 57),(R u70 Z1938 70),Z2783⟩,⟨⟨(R u6 Z650 6),Z3936,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1391 60),Z2205,Z2908⟩,⟨⟨Z886,Z4027,Z886,Z886⟩,Z1529,(R Z2377 u112 112),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3572,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1097 70),Z4121,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1741 u100 100),Z2638⟩,⟨⟨Z474,Z3833,Z474,Z474⟩,(R Z1291 u58 58),(R u7 Z1977 7),Z2803⟩,⟨⟨(R u71 Z714 71),Z3960,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1425 u124 124),(R u60 Z2231 60),(R u121 Z2936 121)⟩,⟨⟨Z933,Z4046,Z933,Z933⟩,Z1563,Z2421,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3642,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1139 71),(R Z4140 u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1801,(R (R Z2699 u100 100) u124 124)⟩,⟨⟨Z556,Z3880,Z556,Z556⟩,Z1344,Z2040,Z2839⟩,⟨⟨Z777,Z3985,Z777,Z777⟩,(R Z1476 u125 125),Z2276,(R u57 Z3010 57)⟩,⟨⟨Z980,Z4066,Z980,Z980⟩,Z1583,(R u57 Z2490 57),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3712,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1193,Z4160,Z1193,Z1193⟩,Z1889,Z2753⟩,⟨⟨Z607,Z3912,Z607,Z607⟩,Z1370,Z2158,Z2859⟩,⟨⟨Z840,Z4008,Z840,Z840⟩,Z1509,Z2332,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z1003,Z4084,Z1003,Z1003⟩,Z1623,(R (R Z2565 u52 52) u58 58),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3485,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1056 u69 69),(R Z4107 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1687 u105 105),(R Z2616 u52 52)⟩,⟨⟨Z451,Z3787,Z451,Z451⟩,(R u121 Z1252 121),(R u70 Z1946 70),Z2787⟩,⟨⟨(R u70 Z667 70),Z3942,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1402,(R Z2217 u105 105),(R u57 Z2919 57)⟩,⟨⟨Z895,Z4032,Z895,Z895⟩,Z1533,Z2382,Z3197⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3579,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1103 70),Z4125,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1745 u100 100),Z2643⟩,⟨⟨Z506,Z3841,Z506,Z506⟩,Z1303,(R u71 Z1993 71),Z2807⟩,⟨⟨(R u71 Z723 71),Z3966,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1451,Z2236,(R u121 Z2977 121)⟩,⟨⟨Z942,(R Z4051 u100 100),Z942,Z942⟩,Z1567,Z2427,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3653,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1148 71),(R Z4145 u112 112),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1823 u52 52),Z2729⟩,⟨⟨Z564,Z3884,Z564,Z564⟩,Z1349,(R u57 Z2070 57),Z2844⟩,⟨⟨(R Z791 u112 112),(R Z3991 u100 100),(R Z791 u112 112),(R Z791 u112 112)⟩,(R Z1480 u125 125),Z2304,(R u57 Z3014 57)⟩,⟨⟨Z986,Z4070,Z986,Z986⟩,Z1587,(R u121 Z2519 121),Z3294⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3735,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1200,Z4167,Z1200,Z1200⟩,(R Z1900 u69 69),Z2757⟩,⟨⟨Z613,Z3918,Z613,Z613⟩,Z1374,(R Z2165 u105 105),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z854,Z4014,Z854,Z854⟩,Z1513,Z2343,(R u57 Z3110 57)⟩,⟨⟨Z1019,Z4089,Z1019,Z1019⟩,Z1633,Z2571,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3524,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1071 6),(R Z4112 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1705,Z2623⟩,⟨⟨Z459,Z3805,Z459,Z459⟩,(R u121 Z1260 121),(R u70 Z1951 70),Z2792⟩,⟨⟨(R u70 Z674 70),Z3949,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1407,Z2221,(R u57 Z2924 57)⟩,⟨⟨Z905,(R Z4036 u100 100),Z905,Z905⟩,Z1541,Z2387,Z3201⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3598,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1116 7),Z4130,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1783,Z2674⟩,⟨⟨Z516,Z3868,Z516,Z516⟩,Z1316,(R u71 Z2000 71),Z2817⟩,⟨⟨(R u71 Z730 71),Z3972,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2241,(R u121 Z2981 121)⟩,⟨⟨Z949,Z4057,Z949,Z949⟩,Z1572,Z2437,Z3245⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1155 71),Z4149,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1869,Z2739⟩,⟨⟨Z576,Z3898,Z576,Z576⟩,Z1355,Z2128,Z2849⟩,⟨⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1488,(R (R Z2323 u105 105) u125 125),(R u121 Z3038 121)⟩,⟨⟨Z992,Z4075,Z992,Z992⟩,(R Z1610 u64 64),(R u121 Z2528 121),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨⟨Z368,Z3759,Z368,Z368⟩,Z1210,(R u6 Z1909 6),Z2766⟩,⟨⟨Z622,(R Z3923 u112 112),Z622,Z622⟩,(R u60 Z1379 60),Z2170,Z2892⟩,⟨⟨Z872,Z4018,Z872,Z872⟩,Z1518,Z2360,(R u57 Z3117 57)⟩,⟨⟨Z1034,(R Z4094 u112 112),Z1034,Z1034⟩,Z1637,Z2579,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1043,Z4100,Z1043,Z1043⟩,(R u1 Z1647 1),Z2588⟩,⟨⟨(R u65 Z408 65),Z3776,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1216,(R u6 Z1921 6),Z2780⟩,⟨⟨(R Z632 u69 69),Z3930,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1387,Z2201,Z2904⟩,⟨⟨Z880,(R Z4024 u112 112),Z880,Z880⟩,Z1525,Z2372,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3566,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1091 70),Z4117,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,Z2629⟩,⟨⟨Z469,Z3828,Z469,Z469⟩,Z1271,(R u7 Z1968 7),Z2800⟩,⟨⟨(R u7 Z688 7),(R Z3956 u100 100),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1418,(R u60 Z2226 60),(R u121 Z2930 121)⟩,⟨⟨Z928,Z4042,Z928,Z928⟩,Z1559,Z2401,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3619,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1126 7),Z4136,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1795 u100 100),(R Z2695 u124 124)⟩,⟨⟨Z527,Z3877,Z527,Z527⟩,Z1321,Z2023,Z2836⟩,⟨⟨Z760,Z3980,Z760,Z760⟩,Z1466,(R (R Z2273 u100 100) u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z962,Z4063,Z962,Z962⟩,Z1579,(R Z2460 u64 64),Z3257⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3707,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1184,Z4156,Z1184,Z1184⟩,Z1883,(R Z2750 u125 125)⟩,⟨⟨Z590,Z3908,Z590,Z590⟩,Z1365,Z2155,Z2856⟩,⟨⟨(R u65 Z832 65),Z4003,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1502,(R (R Z2328 u105 105) u125 125),(R u60 Z3062 60)⟩,⟨⟨Z1000,Z4081,Z1000,Z1000⟩,Z1618,Z2541,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3390,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1053 u69 69),(R Z4104 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1676 65),Z2592⟩,⟨⟨Z437,Z3783,Z437,Z437⟩,(R u121 Z1246 121),(R u70 Z1940 70),Z2784⟩,⟨⟨(R u6 Z653 6),Z3937,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u60 Z1393 60),Z2213,Z2909⟩,⟨⟨Z889,Z4028,Z889,Z889⟩,Z1530,(R Z2378 u112 112),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3574,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1099 70),Z4122,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1742 u100 100),Z2639⟩,⟨⟨Z484,Z3835,Z484,Z484⟩,(R Z1292 u58 58),(R u7 Z1978 7),Z2804⟩,⟨⟨(R u71 Z717 71),Z3962,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1426 u124 124),(R u60 Z2233 60),(R u121 Z2938 121)⟩,⟨⟨Z935,Z4047,Z935,Z935⟩,Z1564,Z2422,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3644,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1142 71),(R Z4141 u112 112),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1804,Z2700⟩,⟨⟨Z557,Z3881,Z557,Z557⟩,Z1345,(R (R Z2059 u100 100) u112 112),Z2840⟩,⟨⟨(R Z787 u112 112),Z3986,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1477 u125 125),Z2278,(R u57 Z3011 57)⟩,⟨⟨Z981,Z4067,Z981,Z981⟩,Z1584,(R u57 Z2493 57),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3713,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1194,Z4161,Z1194,Z1194⟩,Z1890,Z2754⟩,⟨⟨Z609,Z3914,Z609,Z609⟩,Z1371,Z2160,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z845,Z4011,Z845,Z845⟩,Z1510,Z2333,(R (R u60 (R (R Z3076 u52 52) u58 58) 60) u188 188)⟩,⟨⟨Z1004,Z4085,Z1004,Z1004⟩,Z1626,(R (R Z2567 u52 52) u58 58),Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1065 6),(R Z4108 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,(R Z2618 u52 52)⟩,⟨⟨Z453,Z3789,Z453,Z453⟩,(R u121 Z1255 121),(R u70 Z1947 70),Z2788⟩,⟨⟨(R u70 Z668 70),Z3944,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1403,(R Z2218 u105 105),(R u57 Z2920 57)⟩,⟨⟨Z896,Z4033,Z896,Z896⟩,Z1534,Z2383,Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3589,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z4126,Z1105,Z1105⟩,Z1746,Z2644⟩,⟨⟨Z507,Z3854,Z507,Z507⟩,Z1309,(R u71 Z1994 71),Z2808⟩,⟨⟨(R u71 Z726 71),Z3967,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1454,(R u60 Z2237 60),(R u121 Z2978 121)⟩,⟨⟨Z945,Z4053,Z945,Z945⟩,Z1569,(R Z2430 u112 112),Z3242⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3654,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1150 71),(R Z4146 u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1825 u52 52),Z2730⟩,⟨⟨Z566,Z3885,Z566,Z566⟩,Z1350,(R u57 Z2076 57),Z2845⟩,⟨⟨(R u1 Z795 1),(R Z3992 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2306,(R u57 Z3015 57)⟩,⟨⟨Z987,Z4071,Z987,Z987⟩,Z1589,(R u121 Z2522 121),Z3299⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3746,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1202,(R Z1901 u69 69),Z2758⟩,⟨⟨Z616,Z3919,Z616,Z616⟩,Z1375,(R Z2166 u105 105),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z858,Z4015,Z858,Z858⟩,Z1514,Z2345,(R u57 Z3111 57)⟩,⟨⟨Z1022,(R Z4090 u100 100),Z1022,Z1022⟩,Z1634,Z2573,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3545,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1074 6),Z4113,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2624⟩,⟨⟨Z460,Z3806,Z460,Z460⟩,(R u121 Z1261 121),Z1952,Z2793⟩,⟨⟨(R u70 Z676 70),Z3950,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1409,(R Z2222 u105 105),(R u57 Z2926 57)⟩,⟨⟨Z907,Z4037,Z907,Z907⟩,Z1544,Z2388,Z3204⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3602,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1118 7),Z4131,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,Z2677⟩,⟨⟨Z519,Z3873,Z519,Z519⟩,Z1317,(R u71 Z2002 71),Z2823⟩,⟨⟨(R u71 Z732 71),Z3975,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,(R u60 Z2242 60),(R u121 Z2982 121)⟩,⟨⟨Z950,Z4058,Z950,Z950⟩,Z1573,Z2440,Z3246⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3668,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1156 71),Z4151,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1874 u5 5),Z2742⟩,⟨⟨Z577,Z3901,Z577,Z577⟩,Z1356,(R Z2138 u58 58),Z2850⟩,⟨⟨(R u65 Z824 65),Z3998,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1490,(R Z2324 u105 105),(R u121 Z3039 121)⟩,⟨⟨Z993,Z4076,Z993,Z993⟩,Z1614,(R u121 Z2529 121),(R (R Z3315 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3760,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,(R u6 Z1912 6),Z2767⟩,⟨⟨Z625,(R Z3924 u112 112),Z625,Z625⟩,(R u60 Z1382 60),Z2175,Z2896⟩,⟨⟨Z873,Z4019,Z873,Z873⟩,Z1519,Z2361,(R u57 Z3118 57)⟩,⟨⟨Z1035,Z4095,Z1035,Z1035⟩,Z1638,Z2580,Z3375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2414490 ok2414490)
