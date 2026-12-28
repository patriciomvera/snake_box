import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2450056 : Store4 := (node (node (node (node (node (lf 548883) (lf 69823350956063) (lf 25233924184) (lf 548883)) (node (lf 6241361941) (lf 6241755205) (lf 3162383) (lf 6241361941)) (node (lf 6789194545579406164104) (lf 17114587295) (lf 3457381) (lf 6789194545579406164104)) (node (lf 11437512784544503578662) (lf 68727060930637) (lf 131954281152576) (lf 11437512784544503578662))) (node (node (lf 148439304618014) (lf 1441187619047702576) (lf 139104060407996) (lf 148439304618014)) (node (lf 14966841503) (lf 14966989007) (lf 3375401) (lf 14966841503)) (node (lf 11879686315) (lf 129757741613220) (lf 3506547) (lf 11879686315)) (node (lf 136901614297257) (lf 8855504637150434525356) (lf 138554572243056) (lf 136901614297257))) (node (node (lf 3557007381) (lf 5167980613) (lf 141304359002305) (lf 3557007381)) (node (lf 29140078370853) (lf 1777863) (lf 3359035) (lf 29140078370853)) (node (lf 16040468655) (lf 16712016073) (lf 3473789) (lf 16040468655)) (node (lf 1414164371881738266) (lf 17114718443) (lf 1414164371881738266) (lf 1414164371881738266))) (node (node (lf 10330573011789929414664) (lf 12101460473106039078920) (lf 3227907) (lf 10330573011789929414664)) (node (lf 12282306727) (lf 190221686226970) (lf 3490121) (lf 12282306727)) (node (lf 450611) (lf 61030076801067) (lf 139649252048936) (lf 450611)) (node (lf 68723839311917) (lf 132507057856689) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 110512261243017) (lf 69823216672815) (lf 140754200232120) (lf 110512261243017)) (node (lf 14832378013) (lf 14832738507) (lf 3293455) (lf 14832378013)) (node (lf 8560118009301034107016) (lf 7181459523) (lf 3342701) (lf 8560118009301034107016)) (node (lf 104465954168998) (lf 139104127639781) (lf 1867876) (lf 104465954168998))) (node (node (lf 13825851550) (lf 106115557171377) (lf 1720444884563640414) (lf 13825851550)) (node (lf 35736342732825) (lf 14966972615) (lf 3162411) (lf 35736342732825)) (node (lf 12684992677) (lf 15973810374) (lf 3408249) (lf 12684992677)) (node (lf 136902151184565) (lf 69826572574799) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 12080873621) (lf 125907840344261) (lf 141304224751857) (lf 12080873621)) (node (lf 1315079681447624741) (lf 122060287819926) (lf 3350935) (lf 1315079681447624741)) (node (lf 16040583343) (lf 132506789388489) (lf 3408255) (lf 16040583343)) (node (lf 1548349) (lf 17114718415) (lf 1548349) (lf 1548349))) (node (node (lf 84122774184073) (lf 8560262138234951729288) (lf 3449251) (lf 84122774184073)) (node (lf 12282355879) (lf 1024093) (lf 3391829) (lf 12282355879)) (node (lf 33538661834773) (lf 129758144315562) (lf 125356405981236) (lf 33538661834773)) (node (lf 139101174472877) (lf 9445818464106941382832) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 630829) (lf 140200686117039) (lf 208915598770268) (lf 630829)) (node (lf 6375612447) (lf 15906513101) (lf 3227927) (lf 6375612447)) (node (lf 1342130966160048171) (lf 55531981545509) (lf 3408241) (lf 1342130966160048171)) (node (lf 106115288719541) (lf 139104127639725) (lf 2064508) (lf 106115288719541))) (node (node (lf 1812127763) (lf 9445602264933595545760) (lf 141304358887615) (lf 1812127763)) (node (lf 106113677893785) (lf 1513271052884099148) (lf 3391797) (lf 106113677893785)) (node (lf 7449485359) (lf 15973531814) (lf 3506553) (lf 7449485359)) (node (lf 106115288604825) (lf 13503521126143666798638) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1252017190694215698) (lf 179225630400578) (lf 1157564759124410608) (lf 1252017190694215698)) (node (lf 15369314469) (lf 8120901657) (lf 3522881) (lf 15369314469)) (node (lf 62126769446953) (lf 128108474212521) (lf 92369177608216) (lf 62126769446953)) (node (lf 8389140541) (lf 62129856946257) (lf 8389140541) (lf 8389140541))) (node (node (lf 7969822190145161560200) (lf 7181279307) (lf 3383707) (lf 7969822190145161560200)) (node (lf 1384489) (lf 8389369933) (lf 3539285) (lf 1384489)) (node (lf 11363464594523139899412) (lf 68727060930667) (lf 1490998) (lf 11363464594523139899412)) (node (lf 864795044384964764) (lf 8523817079) (lf 864795044384964764) (lf 864795044384964764)))) (node (node (node (lf 1679533) (lf 864796144030826654) (lf 141304224653533) (lf 1679533)) (node (lf 86441664369572614550798358) (lf 5436465223) (lf 3277089) (lf 86441664369572614550798358)) (node (lf 3288703013) (lf 1603340847750348836) (lf 3359091) (lf 3288703013)) (node (lf 106115288719529) (lf 139104396091597) (lf 138553766936676) (lf 106115288719529))) (node (node (lf 3556941843) (lf 1613893) (lf 140754602934462) (lf 3556941843)) (node (lf 1400997) (lf 186923151458324) (lf 3522869) (lf 1400997)) (node (lf 7449600047) (lf 15638241449) (lf 3375485) (lf 7449600047)) (node (lf 7084382990303170461848) (lf 16175194319) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 12282224791) (lf 1695943) (lf 3162371) (lf 12282224791)) (node (lf 125906229502117) (lf 136903761928345) (lf 3227975) (lf 125906229502117)) (node (lf 1080969475564880044) (lf 9150666052578913616040) (lf 139648178307096) (lf 1080969475564880044)) (node (lf 8389107757) (lf 141303419363565) (lf 8389107757) (lf 8389107757))) (node (node (lf 1278107) (lf 1679437) (lf 3244301) (lf 1278107)) (node (lf 1333091880732491784) (lf 8523604047) (lf 3514795) (lf 1333091880732491784)) (node (lf 101167217803412) (lf 59930565189677) (lf 139650191573046) (lf 101167217803412)) (node (lf 4362592287) (lf 206716307161176) (lf 4362592287) (lf 4362592287))))) (node (node (node (node (lf 17314627602) (lf 8523341879) (lf 141303956185305) (lf 17314627602)) (node (lf 12684861595) (lf 7315497029) (lf 3211535) (lf 12684861595)) (node (lf 8560081976655523119240) (lf 139652943691934) (lf 3539301) (lf 8560081976655523119240)) (node (lf 11437512784544503578646) (lf 68727060930605) (lf 139650862661696) (lf 11437512784544503578646))) (node (node (lf 1433759) (lf 1441187619047702560) (lf 1153060608667254972) (lf 1433759)) (node (lf 8191210140627843104918) (lf 16040730831) (lf 3408169) (lf 8191210140627843104918)) (node (lf 11879686309) (lf 1062977070777794724) (lf 3539315) (lf 11879686309)) (node (lf 136901614297241) (lf 1957999) (lf 139654083887216) (lf 136901614297241))) (node (node (lf 10182836931263069331474) (lf 6778593349) (lf 141304358969585) (lf 10182836931263069331474)) (node (lf 55528357437477) (lf 14967054535) (lf 3391803) (lf 55528357437477)) (node (lf 12819226795) (lf 16712016041) (lf 3539325) (lf 12819226795)) (node (lf 1414164371881672730) (lf 16040943823) (lf 1414164371881672730) (lf 1414164371881672730))) (node (node (lf 10330573015638421454856) (lf 119310502125765) (lf 3293443) (lf 10330573015638421454856)) (node (lf 1384615) (lf 190221820444698) (lf 3178833) (lf 1384615)) (node (lf 3691405331) (lf 13355938164705535475754) (lf 100067638165556) (lf 3691405331)) (node (lf 106115557138605) (lf 141303419347153) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 11275534473) (lf 69823216672799) (lf 136904768684216) (lf 11275534473)) (node (lf 12684861589) (lf 15906480331) (lf 3326223) (lf 12684861589)) (node (lf 1400875) (lf 1876069) (lf 3285391) (lf 1400875)) (node (lf 104465954168982) (lf 130307900350669) (lf 1917034) (lf 104465954168982))) (node (node (lf 1543675923) (lf 141300197728417) (lf 1720444884563640382) (lf 1543675923)) (node (lf 1297054836638056472) (lf 16040714439) (lf 3195179) (lf 1297054836638056472)) (node (lf 15906218149) (lf 15973810342) (lf 3424633) (lf 15906218149)) (node (lf 101716973658265) (lf 69826572574767) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 1237015) (lf 13691846853) (lf 141304224751809) (lf 1237015)) (node (lf 1315106069726691365) (lf 1777753) (lf 3375425) (lf 1315106069726691365)) (node (lf 62126769446959) (lf 132506789388457) (lf 3441023) (lf 62126769446959)) (node (lf 4362575925) (lf 17114718383) (lf 4362575925) (lf 4362575925))) (node (node (lf 101715094462601) (lf 8560262142083443769480) (lf 3482023) (lf 101715094462601)) (node (lf 1433767) (lf 761885) (lf 3424597) (lf 1433767)) (node (lf 1387141674136125476) (lf 130857655943338) (lf 128654940913716) (lf 1387141674136125476)) (node (lf 139101174472861) (lf 9445818463007429755056) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 147339658756124) (lf 140200686117023) (lf 208915598770236) (lf 147339658756124)) (node (lf 2080595991) (lf 14832738501) (lf 3408153) (lf 2080595991)) (node (lf 15772016811) (lf 1603340847750594628) (lf 3441009) (lf 15772016811)) (node (lf 101717107974313) (lf 139104396091621) (lf 2080894) (lf 101717107974313))) (node (node (lf 1220629) (lf 9445602263833815416992) (lf 141304358756543) (lf 1220629)) (node (lf 88521290514584) (lf 114912791199944) (lf 3424565) (lf 88521290514584)) (node (lf 4228243499) (lf 16175145189) (lf 3539321) (lf 4228243499)) (node (lf 136902151184553) (lf 16175194347) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 1252030385236402194) (lf 13893181639) (lf 1157564759124345024) (lf 1252030385236402194)) (node (lf 12148121765) (lf 16711885001) (lf 3547567) (lf 12148121765)) (node (lf 132504104607913) (lf 136905372803273) (lf 1245208) (lf 132504104607913)) (node (lf 4094074925) (lf 1657386792662171728) (lf 4094074925) (lf 4094074925))) (node (node (lf 237595) (lf 7181295691) (lf 3211529) (lf 237595)) (node (lf 26940786663461) (lf 8389369885) (lf 3391835) (lf 26940786663461)) (node (lf 1387141674136010772) (lf 62129722712141) (lf 125356540198966) (lf 1387141674136010772)) (node (lf 1564735) (lf 8121147447) (lf 1564735) (lf 1564735)))) (node (node (node (lf 13691617436) (lf 1144019871287656622) (lf 140754468831452) (lf 13691617436)) (node (lf 12819112095) (lf 6376005711) (lf 3227941) (lf 12819112095)) (node (lf 7315267629) (lf 129757943210180) (lf 3391859) (lf 7315267629)) (node (lf 106115288719513) (lf 139104396091565) (lf 139653278580836) (lf 106115288719513))) (node (node (lf 29139004497941) (lf 4899512387) (lf 140203706269886) (lf 29139004497941)) (node (lf 1400999) (lf 186922882859028) (lf 3359031) (lf 1400999)) (node (lf 11879702699) (lf 16712081641) (lf 3391869) (lf 11879702699)) (node (lf 4228358187) (lf 16175194287) (lf 4228358187) (lf 4228358187))) (node (node (lf 100066162573463) (lf 1646665) (lf 3187075) (lf 100066162573463)) (node (lf 1368103) (lf 6376103963) (lf 3342663) (lf 1368103)) (node (lf 3691421747) (lf 1925227) (lf 98967321215016) (lf 3691421747)) (node (lf 8389107741) (lf 141303419363561) (lf 8389107741) (lf 8389107741))) (node (node (lf 4093911069) (lf 5167996997) (lf 3260685) (lf 4093911069)) (node (lf 101716168335525) (lf 8523603999) (lf 3375461) (lf 101716168335525)) (node (lf 103366241058964) (lf 68727060930661) (lf 109964048269376) (lf 103366241058964)) (node (lf 8523358271) (lf 25233924214) (lf 8523358271) (lf 8523358271))))) (node (node (node (node (lf 40134926082057) (lf 8523341871) (lf 140754200363224) (lf 40134926082057)) (node (lf 10805813397) (lf 7315628109) (lf 3244303) (lf 10805813397)) (node (lf 8560118005452542083208) (lf 7181475939) (lf 3441003) (lf 8560118005452542083208)) (node (lf 11437512780695877238806) (lf 110016382146554406048989228) (lf 1638472) (lf 11437512780695877238806))) (node (node (lf 1695903) (lf 1441187619047604256) (lf 2089087) (lf 1695903)) (node (lf 1318945) (lf 13893198023) (lf 3424553) (lf 1318945)) (node (lf 12685025453) (lf 16040927431) (lf 3252619) (lf 12685025453)) (node (lf 106115288703145) (lf 69826572574827) (lf 139654620758136) (lf 106115288703145))) (node (node (lf 99516339658901) (lf 6778626117) (lf 141304358969537) (lf 99516339658901)) (node (lf 55528894308389) (lf 1827015) (lf 3440955) (lf 55528894308389)) (node (lf 12819226791) (lf 15638012073) (lf 3359103) (lf 12819226791)) (node (lf 1414163271698956314) (lf 140203773485263) (lf 1414163271698956314) (lf 1414163271698956314))) (node (node (lf 10330573015638421438472) (lf 119311039013061) (lf 3350935) (lf 10330573015638421438472)) (node (lf 11745435815) (lf 1810525) (lf 3342673) (lf 11745435815)) (node (lf 417811) (lf 130857723322570) (lf 105565196386356) (lf 417811)) (node (lf 106115557138589) (lf 9445818464107210014928) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 13423018121) (lf 106115691372719) (lf 1153058409375531192) (lf 13423018121)) (node (lf 14832607389) (lf 14027432133) (lf 3178773) (lf 14832607389)) (node (lf 7181017131) (lf 59930162520133) (lf 3309935) (lf 7181017131)) (node (lf 101167352037526) (lf 130307900350637) (lf 1966192) (lf 101167352037526))) (node (node (lf 1812111379) (lf 7121298999747529801888) (lf 1720444884563509310) (lf 1812111379)) (node (lf 1297071879269629980) (lf 16040845519) (lf 3309867) (lf 1297071879269629980)) (node (lf 15906349229) (lf 15570878630) (lf 3449251) (lf 15906349229)) (node (lf 136901614280873) (lf 69826438324303) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 30238650343447) (lf 1630279) (lf 141304224686273) (lf 30238650343447)) (node (lf 11611218085) (lf 8120901705) (lf 3408193) (lf 11611218085)) (node (lf 62125695672361) (lf 136904835899593) (lf 3473791) (lf 62125695672361)) (node (lf 4362575917) (lf 9372026984762365821102) (lf 4362575917) (lf 4362575917))) (node (node (lf 7969822186296669536392) (lf 8560262142083443753096) (lf 3514795) (lf 7969822186296669536392)) (node (lf 1499303) (lf 8389369933) (lf 3473749) (lf 1499303)) (node (lf 1387141674136125460) (lf 1941613) (lf 139650057355316) (lf 1387141674136125460)) (node (lf 139100905971885) (lf 811059) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 1417373) (lf 140200551833775) (lf 208915598639164) (lf 1417373)) (node (lf 6375596059) (lf 15906480325) (lf 3490073) (lf 6375596059)) (node (lf 3288703019) (lf 1603340847750594596) (lf 3457393) (lf 3288703019)) (node (lf 101717107974297) (lf 132507057823949) (lf 128658162139236) (lf 101717107974297))) (node (node (lf 29138736029715) (lf 6644342851) (lf 140754603065566) (lf 29138736029715)) (node (lf 105563922088092) (lf 131955422773452) (lf 3473717) (lf 105563922088092)) (node (lf 7449468971) (lf 16712016101) (lf 3187075) (lf 7449468971)) (node (lf 136902151184537) (lf 140203907735787) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 10671562903) (lf 13893181639) (lf 1157564758855909568) (lf 10671562903)) (node (lf 15369412773) (lf 14564270233) (lf 3490115) (lf 15369412773)) (node (lf 864788446912544936) (lf 136905372803241) (lf 125354526933016) (lf 864788446912544936)) (node (lf 4094074909) (lf 1657386792662171696) (lf 4094074909) (lf 4094074909))) (node (node (lf 253979) (lf 7181262915) (lf 3178765) (lf 253979)) (node (lf 1333091880732508196) (lf 14832730268) (lf 3277151) (lf 1333091880732508196)) (node (lf 103366442524836) (lf 62129722712109) (lf 131953610063926) (lf 103366442524836)) (node (lf 4362592311) (lf 8523800631) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 385055) (lf 1144019871287656606) (lf 140754468831420) (lf 385055)) (node (lf 14966595743) (lf 7449731147) (lf 3211559) (lf 14966595743)) (node (lf 4094009381) (lf 129757943210148) (lf 3424627) (lf 4094009381)) (node (lf 136902151184567) (lf 139104127590605) (lf 131957099724906) (lf 136902151184567))) (node (node (lf 1946361877) (lf 55530505150531) (lf 141304359002361) (lf 1946361877)) (node (lf 11409866916) (lf 186923151294484) (lf 3408183) (lf 11409866916)) (node (lf 11879702695) (lf 16175145161) (lf 3416479) (lf 11879702695)) (node (lf 4228358171) (lf 140203907735759) (lf 4228358171) (lf 4228358171))) (node (node (lf 1253401) (lf 12101460473106039095364) (lf 3195139) (lf 1253401)) (node (lf 30239724216359) (lf 190221820592202) (lf 3408201) (lf 30239724216359)) (node (lf 434227) (lf 59930565173323) (lf 105564391079976) (lf 434227)) (node (lf 35738221977645) (lf 141303419363505) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 6241394717) (lf 5436448837) (lf 3293453) (lf 6241394717)) (node (lf 101716705222823) (lf 1576329145188204574) (lf 3391845) (lf 101716705222823)) (node (lf 846777897163456660) (lf 62129722662989) (lf 1572928) (lf 846777897163456660)) (node (lf 35738356211743) (lf 206716307161176) (lf 35738356211743) (lf 35738356211743))))) (node (node (node (node (lf 145138219417609) (lf 8523341855) (lf 140754200363192) (lf 145138219417609)) (node (lf 12684894365) (lf 13758980293) (lf 3260687) (lf 12684894365)) (node (lf 8560118009301034123400) (lf 6778806339) (lf 3309933) (lf 8560118009301034123400)) (node (lf 105015642742935) (lf 139104396091627) (lf 139651399532616) (lf 105015642742935))) (node (node (lf 1695919) (lf 141300197744801) (lf 69826438225983) (lf 1695919)) (node (lf 35736342749209) (lf 16040714443) (lf 3457321) (lf 35736342749209)) (node (lf 15906250925) (lf 16040927399) (lf 3375481) (lf 15906250925)) (node (lf 106115288703129) (lf 62129856929871) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 10470228117) (lf 11953940561512800755778) (lf 141304358904001) (lf 10470228117)) (node (lf 55528894341157) (lf 14966907031) (lf 3522875) (lf 55528894341157)) (node (lf 16040452263) (lf 136905372803301) (lf 3383707) (lf 16040452263)) (node (lf 1414164371210584090) (lf 140203773485231) (lf 1414164371210584090) (lf 1414164371210584090))) (node (node (lf 88520954929301) (lf 7969930299079227113608) (lf 3416479) (lf 88520954929301)) (node (lf 12282306727) (lf 761933) (lf 3375445) (lf 12282306727)) (node (lf 1482805) (lf 130857723322538) (lf 1474612) (lf 1482805)) (node (lf 139101174472885) (lf 9445818464107210014896) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 13423149193) (lf 106115691372703) (lf 2072701) (lf 13423149193)) (node (lf 4228128799) (lf 14832771277) (lf 3277077) (lf 4228128799)) (node (lf 7181033515) (lf 59930162520101) (lf 3375473) (lf 7181033515)) (node (lf 104465886920854) (lf 139104127639757) (lf 2031736) (lf 104465886920854))) (node (node (lf 3422724115) (lf 9445602264933595545776) (lf 141304358887647) (lf 3422724115)) (node (lf 106113677910169) (lf 62127843434569) (lf 3375413) (lf 106113677910169)) (node (lf 1433647) (lf 130857454583974) (lf 3473785) (lf 1433647)) (node (lf 136901614280857) (lf 69826438324271) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 30238650327059) (lf 179225630408775) (lf 141303956250817) (lf 30238650327059)) (node (lf 12148088997) (lf 5973286937) (lf 3440961) (lf 12148088997)) (node (lf 62126769446957) (lf 136904835899561) (lf 3539327) (lf 62126769446957)) (node (lf 4362575901) (lf 1974385) (lf 4362575901) (lf 4362575901))) (node (node (lf 7969822190145161576584) (lf 1663051) (lf 3547567) (lf 7969822190145161576584)) (node (lf 12282355879) (lf 8389369885) (lf 3490133) (lf 12282355879)) (node (lf 1387137825643986964) (lf 62129722712165) (lf 105565330604086) (lf 1387137825643986964)) (node (lf 139100905971869) (lf 203417570787378) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1679517) (lf 140200551833759) (lf 1711436585126035516) (lf 1679517)) (node (lf 6375596055) (lf 15906611405) (lf 3522847) (lf 6375596055)) (node (lf 4094009387) (lf 1603336999258325028) (lf 3482023) (lf 4094009387)) (node (lf 136901614297269) (lf 132507057823917) (lf 131956697071716) (lf 136901614297269))) (node (node (lf 1677893651) (lf 11880144576919061954627) (lf 140754603065534) (lf 1677893651)) (node (lf 1368229) (lf 186923151458372) (lf 3506485) (lf 1368229)) (node (lf 7449468967) (lf 15638241481) (lf 3219847) (lf 7449468967)) (node (lf 136901614182553) (lf 17114734831) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 12282175639) (lf 1646791) (lf 1157563659344281792) (lf 12282175639)) (node (lf 125906229469349) (lf 16711884953) (lf 3342661) (lf 125906229469349)) (node (lf 1080961229026328744) (lf 136904835670185) (lf 128653061865496) (lf 1080961229026328744)) (node (lf 8389107765) (lf 1657386792527724592) (lf 8389107765) (lf 8389107765))) (node (node (lf 221203) (lf 13826097355) (lf 3195149) (lf 221203)) (node (lf 1333091880732508168) (lf 1826911) (lf 3318163) (lf 1333091880732508168)) (node (lf 103366442524820) (lf 68726792478821) (lf 136351656640566) (lf 103366442524820)) (node (lf 4362592303) (lf 2039929) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 647199) (lf 1581121) (lf 140754468700348) (lf 647199)) (node (lf 12819095703) (lf 7449862223) (lf 3309863) (lf 12819095703)) (node (lf 7315365933) (lf 127558718357668) (lf 3473779) (lf 7315365933)) (node (lf 101717107875993) (lf 139104127590573) (lf 138554169589866) (lf 101717107875993))) (node (node (lf 3556974613) (lf 6778560579) (lf 141304359002353) (lf 3556974613)) (node (lf 1351717) (lf 1827033) (lf 3424567) (lf 1351717)) (node (lf 12819243183) (lf 16175145129) (lf 3441021) (lf 12819243183)) (node (lf 1414164371881738282) (lf 140203907735727) (lf 1414164371881738282) (lf 1414164371881738282))) (node (node (lf 48930482233367) (lf 12101460469257547055112) (lf 3219847) (lf 48930482233367)) (node (lf 161631296618535) (lf 190221820592154) (lf 3457353) (lf 161631296618535)) (node (lf 3557187603) (lf 59930565173291) (lf 1376296) (lf 3557187603)) (node (lf 68723839311925) (lf 141303419347177) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 4093878293) (lf 6241787981) (lf 3326221) (lf 4093878293)) (node (lf 101716705222821) (lf 17114587343) (lf 3424613) (lf 101716705222821)) (node (lf 1499191) (lf 62129722662957) (lf 128655746220096) (lf 1499191)) (node (lf 69823350956087) (lf 206716307161176) (lf 69823350956087) (lf 69823350956087))))))
set_option maxRecDepth 524288 in
private def p2450056 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1407c40eb81d60cc2290c1fb040615ba28ec3050625146e28d859d06ee165a245c3f509150f6e1ed83df06c9146e1b8837b0b29146620981d70acd142e0eb837b09f218ac20944f9818a174a27bc341081513ce0ae80c502d513560fa822089930d34205413b82761b62009c4c90025008627b8020800713dc001447b8a1611ea231c50b08c5118629284608937149424d44918a4a1242255c537095512a629a84a8890f14b424344d38a7a146a263c53d09e5130e29e84c288ff151c23f409989a6026224bc4d3098d08de27c823687df148c1f744898a420fba243c51d07dd11fe28c83ee846f135411b4099892e0262010c489004111ee2438020802711fc009447988f2004a231c47b0025000e231800288c3118400146dd860a147a302c34f0c091b6e1a6868e8db304840ac46d784b20cc2287c50f08551b561c3841c8da70f9c15183ea8da3036c126832c8d9f149c2f58684896714b4259448187160d94143831a873710741cd841e827312040104137827204dc0c0447d802613dc23e445d88ba000a366c1c90d9702fc0b546c9869e101a363c24906351b161b683668d87039c0c446c182c2080c0e046bf8b6e10ac0fd856e874303b40c7421d802e00541d0421b843a008c10d45458a8a16da35ec55f0b1a164c0a881fb04411aee00b801903e11ae62218404808f05e40ba808b008d15fe0e8857e8d6f0a44159466d82c219b2341c3550d05146e28d83ee81a3034418e44dd89ba097a353c6b708860edc3538621067610dc180832f8586051419746b785fe0ef230bc2d30c2d147e12183ef062616f428f44818a6a120235ac15d02d51ace21e843487af0db40a883d68d630dec12184110c520ada275c52d09d513fe29684fe8d5f111420446ad8406060a355c44f0c411aa606b83208d4f10fc1db84348d4b0d0c071832a8a2f0cd419545158a2e1452351c2cd0d430fe431f82b68d3f190415c469d83f610aa34dc36f0cf9121624280208d330ccc18d467b872619ea34bc37108211a561b6831c8b5b0fec1bd85ac8a8b0f4c287c5450a8e143a295c40b033a114a234c1a300dd1006234852b08011a4e0ad816a8c770b5c31d469184ae0d04169826a8d1f0b4c205468d807e05ba25fc52d097d19a61f883fa8ccf0b4433443ff8cce0ffa345c1fb085903de0a880f68d1305441ea468784860ada342c3a508511a0e0d684068d0303b4198467f81da0cb233ec305062919ee21f841c89a310fc20d446f88de13422d5c5ab09fd19e619d8449080d19de0c084bf08d2152c2154675860a0dbc189445d8a6e117223bc477004119ce0ad8182807700ec0b6467182ba072c0b5466f86de116a336c1f5030111d623a80128b5b16b4295466b83ae105232cc0e70cb1116e121831288b3116c22c466987f200fc333c53108da0ae2332c1df0829198e01f816c8a1b0c4c2d684fe876300841d8848909ee1432138c27504e216e2330c5ef0629197e073810683d307ac0f4465d85220a3418d465b81d60cb232cc1990311192e12c864a8caf0a4c125465585a61612329c3bb07d1194600280648c9f079c0bb464d8c820aea1cdc089052e0e6a26fc0e1031912c628b84de88cf119c258464b87720ca2324c36d0635191e21484718a8a11c429383fa8c8b036c198464381da0632320c4010c7f13a429441298252006a31ec0db0655119e233852907f518ee0d784088c7317ac29c463785ae102a25dc4bb085117e60d285f88917080c216446580421194245463582a203e2319c1970815129629684a48c63151423884af02dd17c61a185f08c5f14042e7462d87320e6a315c5ab096518a62d584ea8c4f039c195462585fe0f2421a462384ae0ca20a2c145005112ee25d85448c430cec202461f8c36133230ec1a90811186e29e84b08c17182c25744fd8a7a13f21cdc39b003512861c884a0892b13e424a46198682101230bc3530809185612b82c88c2711a4295461188d214ac1fd460f86ae17c2306c42d053e10aa305c4710a8a10b2253c1d1082911ae23584a68c130e7c00d4607868618160d984068c071054300c5290a7714f429d45c58b8a15122ffc335081517f616984048bf705840c045f982a608ca2fbc52907f912e623784b889df06cc0a9810683d307a400d446d88da13ba280c2bb0a02145c27645f582de17ce27784f9096d137626e84e98a7a13a22f8c1ad081517be2de84b48bdb149c2f5c5470a8917a618b85c307fd179e295852d0a2517960ce8406898311c426045e3866a1012270c46d09c117861c4841c8bbf06a422784068bbb095c19644d98a4a13622edc3ff0b83170425845d9832e06322ebc1e70839175612b83410659174e0ae81d702d51746149801a8b9f090c18b41e383ca078c00d4397863e0c7414a83970035172618f831d052a092a155c2ab0b910d8e182836f06c5173607183430659172e1f8842a8b93052401445c7888610d22e2c54709410ef61de843f0869170e27e85c18a7a14a22dfc553007e159a2dec46b0a0116ee23384e9057112ee23884e68907000c06384ba88ef120c22fc01308be11da22cc459000516e600184bb8026116429a84748723151c25d438f87220e3c00d45b787ea080c21545b586f616ce0ef84128b63090c2c245af890600822d6c4110b5711a429f45a981c60cb22d3c0e70659) (ReplayFast.packedGroup 6 0x150c335841305e20bcc1c1847908c6124424c80ad0db61614167805282e303140b886cc89570ba433541d385b2132209ac55f02ba112c224857d0b1a07ec0e586bd099e133426584b3098617ac0e981c1037e10b4306842b012a04d42d783a5095513de315816c898b0cec205447d896605b2238c06d00de021405a4469836a07a21ffc3410c4509e602b82d708d107a616c84f6833707ec0e586de8267066c2af813308e1066e0cd854b0c260fec2c7406386660e4c18e4053800a1944031803500a506f623d84988337057403085910abe163c0de848b085a10a40f981fb0afa11342c686850cd20ea42c5852908fa186c0e9859508be09e40f4819b007e0b440b780c507fe162417285d2833715c40cd8552837b157c0ae8061037a00fc16884c50bb60ff4294852f0c3614540b6816f0392072c062857d0b1211342c683ff05ca174c210858b06da0e9421583d3053617020dec55f02ba0be417d85370b1218c426285db07fa06f429482e705b6130c22f847d0b5e184421546318abe14dc2c48553059a161414e842b07460b7e19b8622853b07cc101829c837b05741fe85470a5213a430d84c7056e0b7c11c858b07120c8405f80b90d6a0da41b3826f07460b840de842a8b8311f42e0827f08bd174e1c484208b83109c23e83d30a0f0a1422f44ab895604420eac389064100ee0ae81d5007513161fe85c10b290186030856688fb081c10285ae86bf0584356406180c2164a0e2c5d30aa501862af806106be0714238c58f0de2075c0ae866b0cd214a429384c30bd6070416d842c86bf04cc0e2c15d03ae0ba433584c50a7d04ce2c786ef0b1e1bc40eb815d02da074c2c78471040a081c28c866b050a0bbc22f847d0b5e12b428382f9038a04cc31886e9070a0ea432341c58a5219a2099c4c3005a0714269813306bd1bc629f86130cd11bbe25c85330cd11a561a385e486bf0d7c088463183a616e22edc5db03a51316259816d09f218c224bc15d03ae0eac09a858d037e0cec26284970966150c35a84f9082602fc34a858882e300e40b846ed86c20442373c0390571103616b840c8dcb0c142b54065807a0192367c33d0c451b36183845c8c63162401f86ed0aa5160e2c683a50b1515e62c181f50af1174e16b85d2846b08d42694611826a071a2a3c03907fd01460c181370a8e01422fac243063116560ae81d5008205b225dc00504c111de199831c88e3031423386b484f7031418c40618ace1644030858f08ce157c29b85890b2605742ca827b08e205bc05f83ff059a16141fd852909d20af411c8337063d11c617d82f90abe14dc2c4815d007211c416685850c22152c1fd852905be162c19b86e085bf0bec17c86e905bd11c60ae83fd0a52149c27484d30bd60adc11c823505be162c1c485e10d9a0c8216fc45d0c6216ba13dc55f0a6e16242ca81d30b26057416f816f02da02fc0e481d50bc209ec2c582cd0b0a1b3c18f862304720e8c25d82bc85bf164c01f855308e210b424581f3053b07ec2b8857d0337066c0c5427b87fa14a429384e9098e17ac15b82df05ba10b4214807504f60a7423b45958abe074c2c982e505ce0bac22f83fb0a4e14cc2fa85eb08de0be417d85950b5e162c318c205075e172a2fac5930a4e14cc2f5846f085a10a42ca8207040a162c1d685ae8a6f057406283fb0a5213f4274861b09a6074c0b78307060a010401c858b08b211d41738245056e0c64166837d0b0a163429ac257067a03061d9832880c3157c2c885930a6a14dc2c486ed0aa600fc31880c1095e12dc30d85eb08da125426682bb057208e417285950b160cd4202831f063619541c980050b1a01841d280b7009610ac2db81f3031e15c2060c15d02de05b405f81c9039617842be858b01820ae427385eb066a0c742f283930ae216341d285b6818305740b681d505f60be417382db02ba05bc0b680c10392117c2f085af0b16081408783af038e10ac24b854e8a6f157c0ae8537095e12dc30d847f08da1334182858b0b2a0b942fa855305ae102431081b50dcd17d601f82b905960b3c30c85848b2b165420f841b0afa07241c386bc8a6f03140ae816f09e600fc2be85970aa514d62c8815d0a6a16243768553007e17d42a584eb096618c415c82e50a6d18c616582cf080a0d342c245f5866a1b9229bc16f017e05b40e485e10846162c1c9858d0d0a0cd42a5831f09d608e415d45358abe057406285350afa14dc1658409036a06742a98571007e18c424545378b22157c29a857d02ba1bbc2c5859505ca031429b8549091615c40ce840905ae19542a98243007e17d415b46ef860a121c2a586e50d0a0cec2c641d382ba074a376c2d70bc51bae16986188b2f0b5c2cb46e98612134a367c33307f61b3c2c6465d8cba0aca0c5c0570315074e0e980c102d51b9e2be81cb0d791b96216848b03f615c42f2857c8dc708e405f831e8dc30e2420d841d06360a4c04682f48dbf054411046d9840e11de10284768c170cec20345d3834610222cec0770b71165e0da84088a6f16442af80c50a6d165620d841f03d60e3a2a3c491090914f624584d30a9114de0ae84e90c36134c183815d02de1ad402080390392074c230841f08f20b9412282b68a6b07ec30584f3839613ca296c2ff0a4b0c0401442a185420aa4135452387f20fc41f9857881f3)) (q (ReplayFast.packedGroup 6 0x644129820d01d115e62cf83f883c7069c0f145218a4215e22d0c2ad0799167e166858485530aa42bfc2ad066107460e884148a0f1054208857f06e2129c2c04193832605d2064c507019110a621480810d4103ae07580288acb033405e456382ba158a074c18901d200a204fc09f005107460eb81d10ac912ae2258596850f085c25585a484970a1c125459d842e01822ccc15d039607022bbc0270431146e10b858e8877146c21d859889770fd42b844ab842e0fd42bb443b8b3e0dbc2d044338292050c1b3442989760fe2024c06d00de02140244223832205d20f1c01b03c6088a1f9c0cf0e2d0e861e0843a873302dc18e407380e6167210bc3f3042e15c2163c36f0955085e1cc818f842e03be17f83a1086610bc29280ef031e0b1c07543a18e3a085c17f83cb0a49085e10b843b0c3e0e8210bc215042e10a20c3c1870661187e02c83ac8153072c331406581520192106c20f041a00a21dcc33107720eec01445b387d20f9409381548a0f126c23c44f980b2085c1d0442981da00a41e486d68533097c14c8260820b041c082812302b10fc60918156875b0f241e5802887330fc42c94383875e0eb2111c04502ed023e17482e080fb077c267853f0a9618ac11185b30cca046c047807d0a0d0bb6110861f02d5087e2278616840f068c0d0800a83b7087c2f784f883b3107c20d839903d902561f885290a4e14ec2f581d905da02541d482f9085102561038095070604e40ed42ed8a4e17ac0ec85290a760254216860d05f604e42d782ed03b5044e089802887630f2c21b411d87e2172c30683b08233047408c408b81ae132c18f829501151cbe02281a702ed1c7621b84350c4a028438e4715831a0cb438a832a8deb1bd420d472d854a09da395c343065517761a285dc8e530f2c21d472786660caa392c2cd04860972391c33706551c86182847e8e3f085c38ec21500511c6e18285f689bb001426e45c7876e171a38cc69d0c720f4a38bc0e30209158e0b08562878b0bfc1e28434878f0f1c21b4715813e0aaa389c14700511b660b086d889930dbc264405382ce014a388c3350e210e361bc838c8db30fd436c449582ba1252029c42500a517a616685e88be705742f9471185be1722214c3f10851179e1fa85e68cdf0c1433740e587760392387c2030bf51c3606a80468e170b04202470980ae06540c6470783a21352382c1af0c6d1c0e1fa80608e0306d42ff469b83a20f4c34d84d48dff13a415b46fd8686101a37dc0b7008d176e2ed83fa8a1f0dfc23a43a5874a143c34442ef870e106a176c2ef05da117a178c2f104820ada354c36d0d511be619a840682e700fc0b9417b81aa05ea31ac0050c69192611c86488c5318a432343d383a2104a14dc29b053e0f4a200c4010a95169e19c85a68bdb0fc40ff86690bda10aa2f4c2430bd114361bd850c8183093406046f7862e0fb40b7466182a60f9a279c0c50cc213ca0bcc3550342101a096c46f0441022e0bc8175011604b21c0c17902ea0c7418f808b052a04b6096801a83b7104420a838103b611d237ac38f03de107a072c33f01ca0caa379c4410c4a1bbc378c0290602084c21c46ef88821b7e1e58685842210da047c42b0c1a023c09885ae8ceb0b3434245c387f6170c33a46d9840616dc0c083a30c891af60ad81808d6b0f04311463f850e09da2e7c1e70112107a280c3c10661105e0ef84168907091411f8482897718fc15d4099807e0262102c3c1086d07e600284bb0532097a04cc2430a02081203ac07503f20262102c0c5040a0fb42e746ad887e10e2048c44b080d023e047809108591a6e29d84cc8563058c269429985320ac234ac23b0b711a1612182ba8cfb0ba420a465188921882323c2e9057118c60ee816b0233046411043fd859a0ff2079c0f30c57077c1104611874a10aa1d6c3ad0271082e1fa820b0306025c21645f789a617da304c343081517ce01f849488ff0fec23f8526829705040ab407b844a01ec1104137829604dc1ea40c7818e07740b54209841204dc2e545e783fe06022edc5270bd61a72186c53b082213a4269830d056d174618384588b830414084813d02b108160628243040a05ba2cac1b7081113560a884d48a930d5c2054537848a08fc2dc438d818e19f21c5c38d0716006a136c35304d907b60f681ef0035144620e841b03da07bc2e8450b87a6179c1fd44cb81ae0c72264c305074a0c4c255c68909fa144224cc4ff09660c541f6816a892f065c0c4449583ae0ba40b685f30571124617f83c9087500d601a815f02d9119e2278694873b119c0b6438385da0bbc36c42f388da122214ec14b0441087e062869a840b17cc15d41d9840a0eac21541bd873a18220b8c2e7056d01860308566826b06d4099c2d70bfd02560ec8383082501862c9805382ba0184099855f026a16440eb8053089e15f40fd821f085a18342158497053a12ac29f85390a8612cc260846f0b2a07041118095015706f4055405380c204cc09a859103ae157c0ae84530b1a014c10f842d0c1a10ac1d5829d0aa606d4255853f0a7212cc26081c1012a16bc24382d702e217fc2c4429d83ae057433184b90a8612aa10fc549015b14ec255405380c204cc09a8453043e16342c8855f040615c40ce8053053a154a029c203040e075c0ae86630a1612dc25c8589092a) (ReplayFast.packedGroup 6 0x7c2013c347089210140b5834707260c7418d8449080e03fc013822908460b4c32b416b872611241a3816b0809009e0b5802706390e7e16986eb0682095c229842f08160b2430f83ad00aa06e21cbc6df0c4a1bc2150c349072d050620f8141083909a621e814280b706b406b84cb0212049c06b85c0804b0a8413482c9004a016a151c2d3069a1a4412b82df054609a2152c71d054a18fa0f7c5c50c6906f60f781bc82ab10f431d4123866a1c12042c1e70c5a0f840428176804f009c091815487170e2437a85e10a2202341c540d9873e0362239c6830d4e0302231c73305a60b7c12b83c904d1117e225860482af08c4119813f02ad117619a8730864f02dc193831c847b117411e845e87870f0c36b428b86ce0dac145827682e7077c0b944398c4a10e41d8852488570ae415b803f0b621c5c2a9440d83fe0fd42f5839108561af41d180db0e550d5e1ab85fc85e3056c346412188e602ca083c2cf0c8e0adc178803d006e1a52082c1050046041a066c0cd024215921f9c7470b1d0eee1e083bb0a01064e1a1872e819f079c0678192834b079c0d280cf02e906560da840c831706540c543e787460cb406d8676878f1d3429f43c5876e1b3a1ddc0bb06d50e3e1a18052870b0d3c39a425f88d612c407b86d104bd0a86150826886bb11141e383c50de104860908102861b0e3c21042b38352098a14cc35509dd09960ff815b04c90a5e1c984d08507113436a413b8276102213cc1ad04c504ee205835508a5040605c813b020105a61f482b30b6504f61f9813d07760f9a060c2630532065c06040b5835e09e40c5809b0169023e30183fa80ff113c2cb402d8a7613a433e8411056e047c03f828308ea118c009848f09ae1424016808f008605a4270829709a5023e000802f061a091a016c4e9056e0a0c263824304760e142708043005e00b4269835d011d138627486e708b1122620885ab04f50c8605b871085670acc00c815485df073c190426384c619e419d84c505960a642ef85910b1219542d2853f09d61a1a14cc299032e0bba14cc299035a0bbe33c83e485330a6435383e48533098c2c485710abe0b9419d83cf0a1e164c382865108920bbc1fa855305960b4c32a858b05ce0bac2d8800502c20c1436e848906f2138400984e505310306287865105a60b2c131833b0e0a164c2af85530ae2162432a85b107ea00140b083d905e613b418284b10b16030412f450f8b260cec2ef857d0ae207fc1fa859104c61c141f285a50a7e14e427585eb08560e8c36783d98b620aac15b426384c61d2419d80d508ee0f6424cc6170b91098e24c833b01aa0c7c20282630b91126606a847707b21c4223ec5210bf50fce09e865286fb0df428743eb818a0dec24c43e585d21642155c585059e154a14bc5d106120e12132c1df08f9083e31385a7041e0aaa0d8c01b037a1b1a0a0c29705e900261a281b100120fca079c3370635009e0b5831b004e050407983e482d70c6c36983eb01e7099432e407d83be07fc332807d0a8612cc25f846f02d603cc2f3438b871606aa3a7c54b0e9b184c1fd40d981b20c72265c339099518f631e81808e970efc10a474986660ca23a3c2d10aa51d162b881f503051c6e10b871a8e870edc2238434829f053c1ba83d48b6316c42c441f58ae207d42be4321839a117a085c10b038d06ae06a8320811706ac04546c388221642305c5710cda15f227bc4430c15105e0ad81df082d13ce18284f286ef077c1bb441789ee105a083c0290e26041a303c5630a7e12cc2b381df02d5161e07381a10e2a1b0a2aac5550ad115860d781e8816b11cc05a413d828204f419545558ac215522b9c149079915b622586068ac315a40ad85728ab3161c2b685610ab202642cd4741865a0ca40a383cc8e7f160c2c9473d865a1c4c19442a5854e0a941944639816e0cb2209c42d0c72104a042c08504651ade0ad866286ef056c35b42b58366113c1aa8406851b0fac1f2814102a909ae2c583770b1109a61358269051a0ad2054c57d0aa602a42b3472f836e18da337c5890b1a1614337858a8a9306842a446c983421b22083c141020d137e02b84de8d6f13dc20a41d3836a074a0b1c16308c10e5e1ca86c6802b005406c83968a7b058429e45558cc615521f4c3e907cf1adc1f343c784220f1a396c3bf086d1c5e0db86c88d4711241aa871682db11d422c803902d90e9602082b8840b0dbc1d241e583ca1cba0a1c3c1040a189421a8301028a0cc4014814306d610cc145872c8bef085c2fb4579842e15e21cec217073910a610b84288a17085c2854547842e151a350c2170d4519ce10b86a081330b3c04c43fd842e0ff22e1c2170b8517a610b85e88b5b085c2d64667842e199a2e7c2170ce50d7e1fa835e844f089c2e743f9842e0fe21fdc21707f51cee1c4831c8e630e2418d873106391ce61f586d305650e0606a83808e6f0a4c18d4735888a101a399c0d50b911cc6125871d81720da238bc1b7080d1abe0db81d288fb11f403e4693852e0a3c1f5466b818a0bb2179c2f3056d18be0d486ae8c57090c0bb8175006602fc31744838082120a2bbc0250aed085610a84368bdf16242c5837707a615f22d2c4a70af9120e01c848288e702140438176862f0c5c2f78692800f11cc003415d82ba159a130c66b0acd001e003826081d3))) (q (q (ReplayFast.packedGroup 6 0x3340358469069a0afa059c6970b1501ae0db834d016601ac0a240b38e760e2418d8249017202ca0dbc453036b0b4c2f1419d8ac20992059c36706d20a9c13b406b85b20d34035409b889606a40f3822f0466026c11380b280d707a416f82a304ae01ac3a082ad0591051600582a2824b06dc11481b5028a067415f8215036606a42c6858307460aac2c981250b2209fc0ed827a8453051411481b6851b06d431b42158746051410a42298e6a1cfa0dbc145074606dc10ac321065506de0a281b7080e1cfc21e83e5087608a40a281b708160b4c33741b7828a0e8c0db821507ca0cac1ff80b70e2210ec1ec84eb0a7e1b0a114c5bd0a821b0a10ac14507461cfc092c125087a1acc114828d0c4a0cba0dbc14505ae06dc092873e836f15f42c881b70202162c2c683710ae21a6c2af40f7894203da0a2c30107461cfc11486b30a5a1bbc21e8215051a0b140a2421587461cfc180843d0d66085429641db8b12076c2b343018b16163419a83410b22162418283e50b6214320ebc1d70d6d0bce2f582f18ae2164c39f85b6850b079c09f817482930cd4231409f8292027a10cc37b07a505162bb8219028a0f2c198427f8ab617cc2a8427b8aae17cc2b5410785d2041a016c2e9005908f60b0871a80231c540c4400780220a1413f823d04f6001a104c2170411080617d82010859077e0ef867c81ff00fc07f42c3868214ac30c42c184be150215fc2d304ae009400581b30c110ad636d82a30366002a12fc00508d6097c371863484f302fc178413b834204ea098c29f026204e2061c37f018617d2132c2d30c1e002c1a082570c660092107c339041e1962016c4e9005a191a0afc15f007205ba120c49f01bd08f6366823d062508a621e8436820b0fd40824065807a019210dc3f504c907c61fa867682ff05fc23e40a982ba02a20f5c3f50a7905e61668178818309e406041d987820d920e8c25305aa0b220dfc2d1007e1932071c2c906020bfc071417985ce0904339413f846604fc118416b80c20fd40acc1010ae104fe09f83f0824b10f4202411386821bac311843d073d04161a0825707ce188a080c1a300ae190a066c2570cfd00a6014808380aa0b22024c0830326012204cc243013101f60ad807c80930334007808305ae159c2af857d0092068c2b8815b02020f942c881050b1a1884221859300fb0fd403e410583be038433285890a7e0cd425986cb0b910406041800f0abe01240d185710ace0b5c08081038bc610f43818592820315f4013858d02a215c42d88589018a040418b83050b16040c13485928207056c0ff82ec8203072c2be40498ace15f404182d7098a18dc02484090bfe163402b85890ae203842c8843d0b260fd41c740e18b6a077c1f5853e819b020c2cb84ab036a113c1f285910c6e16342b3855f066a16c42c4809986f61222041c0830aa616142b3803f055603342af80990b120cd42e480b7065a0b04202844b092a1642066c1b3017b173416086088107159c04180cd0afa154c2c2858d007e0aac07f8591017a157c0a880990b12117439f83350b9202fc31a84a3094a13a428982bb0c920f5205ec083019a15f42c98553007e0aac07f8591001a02442c485b10576139c27684f1081a16f425c85710dee068407080bf020202f207fc2e90c521992041c02707ca020c2b3857d0aa61644332803f055618a2041c44f0d560b0404183470c72126207dc55f01321622041c2b50105019603282eb0b76124a071c1130515033607f8439092203ac394802909f203fc21c849101d60334221843d01f606e407183350bfe1724160863881d70b14180842f01d5038e2c883e5074210ec208853f09fe19ba066c0ff087210f41f2844301f600341a185cd01c6161c06682c50e520e840ac8103017e15f42c886070a0d03fe07f8431021a1a94082410d8e3e0964340410581fe10c4082843d07ca03ec0dc85ff0b22074429f84eb07b1041620182c1065103fe07d86250e3e03fc0dc8409057e03ec07f81b9080e0cd40a185c703e216242c5836f0b1903fe1a1870b0b9903ee222839681cb0d5c21e859281af038c2ee409188be1734048834f04b2145c3978257001a009c08281a10746172406b87310ac60aac2a9857d015215c40fa85670b1600fc25784b7039617ac260846d037e070408680e50b6e164a072c585087a10ac15d82e7047601ca048c257069e172406b872f01b6039c07d86fd012210f42b1857d01ca186c05440e5897a15c42f38592810f14b42d040278676009a041c5890abe16142a980990acd009e224802702d603fa013c0ff0c5a1124092841f03d605e4353852104360e1c20286a303b2158c04380830392009c2c9857107ea0bcc32580e5005208a425783910306060402580db01460b0c19642298452155418286630aad0bce2b183ef097202a2114c6e50ad1049607f838705ca112420384050596049411481a10ac61a9c1698593004e16242b883f50b1616c418282f2851b10dc0508434845303fc224816b82d617940928027070e0db40f8c58b0ace157c2c484f30af905ae0928449080a03fc013838706da05ac16986a70ac615c40f8858b0b0a1b742c441f187ea15620b5c2d708090496224847281ff112420d841d011a101407f801b024a0b4c39c40ff8892101c04680190d260a3c114828d0d06) (ReplayFast.packedGroup 6 0x13ac25f84870186179c3a2830701b6012c1e1806d00de11c401980a5013a0af411282c905ce1334192828b00e6130c085407b899e152c03d82250c1a080405540c1816605542a940b78abe02cc013858d016e040c2c440b78afa159c0e5815d02a219aa059c0310b2102c63758341089e0a3415f402f86820332015c02f0055015e0c5871f00ae0bfc0e840af866e03640bd40a787ca129a050c3110c99026607383c3041a1962044c47b09e901fe22387430a5a0efc342407d83ce0a0a03ac191031101c610b874f0d1501ae21f874b0a5a1ab41de871e80870aec2148042802710fc1c383b5045d0006000801280a3149c1c885eb004214a2026c11508e900ae01581828027004c123402586821bac16982570886009201fc3c1021a0e82018c03f00a2013403885670062164c03586af0b7e01d42b8821b056a15f203ac04d007e0144018806b081e1b241078452806301c42b3804d007e0ba403a80310d5e15f42a985bf01fe0ddc16585490ae101d601f804d069a01f42b886b500ea162a03ec03f04fe013203ac0510b1a0dc40268071007e022417480710ace013401f85bf014e105c2be4071807e01440ce404d807e0d0401f82d305d21624028858d06f600fc20786eb009a111435a84110afa04942a085150d12035c2af4051807e0b4c1a986b9081e087c028813b0abe1a3c0cb8567034616fc2a982070afa101417481df0a7e13ac25982bd02e608e405f80c504da16241f1832280a300fc1a982d30d720144060856680a300fc1a982d30d72164c10f857d0ae207fc0ad8104807f01f4028844f00ea00fa028c05100fa1634038835d0b25014601f807d00fe014203ac33b03290146028826b007e0b5c03e866f0b7a150403a85930c5e146203ac0510cde13ec2f5803f084a04041784051807e0b5c380807c807f01d42c6803f00a2159a03ac07d007e0acc2b3403f80fa01d42a9803f0556191c04c84f108ce12e40eb857080eb059c2c680750b1a01c42c94099801a154c2c2810901f5022e2d882ba80fb012404c807d0116163204cc0c10b1a01f603e857d05d216140d780990b121ac41bd82cb0822102c2a1834308de04042af87070ae10266091807d80e2164c17485850aa60aac05086b10abe16242be833505821692038c0710afa02642b3807d0aa60aac07f407d8132159c2078425079e01c4229857d05d2161403e858901c21ac42af82cb0b2901f62078425079e114c2be87170abe01f40ac4099881e10941e7807108a618ec1e7805180e215f417485850aa60aac358858900a2157c17486b10b120cd412f84ed0a8210540f0810680e30ba404c81a9015e14fc27580710e1a0f62038c135013202bc29f84eb09fe06a417485850b1216c4358837b057a0b2c18c80330be2187405f800f02fa08ac038409985d216142b380b10166162404c81930abd02ce09a80b185d20aac2df82b909d614fc13040af85d210441bd858903521c340d482e908220dec0998588814f11140da4075855601d2050c2e90b0a1ac42c483cf0142163c018857d00a203fc2b340a185d21ac42c483fd0d4214a411c86670a76159c354841080eb154c17485670b7e03fc15c857d09d60d7429f80b280cb0cd412f404d84f60482002c2cf000a01941fa8161014602bc05082fb0402029c02680750a9d02be1fa82f907520abc0f58145061e1512051c3ab01ba07c2050c5af027212141be84d90a3e0c1c3668251006e0b3c26e82ba811f02ec145408b88860cec1db84f70c960cac09e83e901fa05a2044c1d3022501e61ca8736808300e402085b88007000c1204069883a08740a04067804e112c0d481e7050a1bd4044814080a30144045800c80b7036c1d1872680a30d3c02d403183660e12009c01309ad00662c685850c16154c2be855f000a03da00bc2f30a4d002600c800903920f9404785908013014400c8009034e05d40338031016e005c03480a10426015403c80a28143095c1d6833080d302dc1fb806904ae0ee4228813e80d30b5402a861480cf02dc1fb8069015e019c0508231045a11441ee86ce815f0bfc296822701d604fa034c0af00ce0bfc296821101d60ec2033c2a9060501460d3817501a6078a018c25700cd0086261821702c216dc245820306be0824105829f00a2008401884ad09a61b040e381170dd9019e16a82c900ce05da00cc1e702ae00640f381a70c9e05d4033806904a6074405b857e80d300640d3864f00ce02bc00480b105aa0c0c30a4019803200240d382850832079405881e70c9e05d409581e3016e0a54148806904ae049c1984019801202c40f381a70842193c0ba804505ea00641478293051201a40f38009034e095c05b80b906620da4093c14b0ae608b2034c2d504a602dc13380690afe0742058c1e7034e11040ab8141083a02c409341e583ce07941864157889a07940a041278466049c0ab4299864e0cb213fc25705be0cdc1e484f90e79022e19a808a84f70d0423482c3057d08be21b8435086614b20cfc19f09bd08a619b8257065a02dc18f42278422111c3964223842e19b210ac36f0a1506c60f3822281b3011406c81b083df0e2418d82a50e7504260d9815306aa0a6405b810883d316341bd858883b70cfc33041b7878e10420a2c1ef0d39048622986ea8047079c14281750242008c1f8406b869a)) (q (ReplayFast.packedGroup 6 0x15f417582e70b1a15c40fa816107f217dc294852f0a4e14cc18384c30a2a0e442378223008607240e6842100e611d41b681c7095204dc0884047800e063c055404382c202c426a80770381001e01380070086014c2c98043000e0e1c023804d07f214a42748217010e149c2f585290986017c054842c80bf011c2b3857d05b602a42cc404d87f214a430d84e90afa159c2c4804d05720adc2418670809b159c2be83f90a4e17ac29484c3042e07ec2cc82db0d15011e01385930afa011c003804d00de167a026c00700860e1c026838b03de0d241ed805b849606aa026c3f90a5213a40038043070e085c29385eb040214cc23784c30b1202f4054842d0d3a013415b85350b61013617282eb05b610840e48221038604c40264047800e010c01380470b260d6c1e7805307f215f42b8816103fe017c29340538a6a167a021c027000e010c1c980530b260fe42be804300b6085c00385270bd61a7419983a301da0caa02dc00700860e4c02980070086164c29082170ae205841fc805b0a4d014e045859e8087009c2c9857d00e2162c2be8217000e176c2c483050afa0bec17c8217079e0e8c21383af07061194242848d09c6136c02985710086056c23f40538b1215f406980810b3d010e1fd8305042e14a429785310a6613f427484d3056212c42378163047e09d411b824f059a05e42f480430852014c0fc80c8813f067c030405386f2046418a4007800e009a01ac38906ce0d9405c824b03a9001e10b809f006a164c003838b0dc2159c19c8052800f164c1fd85270bd6001c05485ca800f0e8c2c685890afa027c01a80a3010216c42bc859f0b0a14bc00384b107a209741268331016e0ca2040c0ed0185001e1fe82cd048614a429786ff09fa13a430d84b105ca116c33a86f507da0c1c0408567018e06fc0208039000d028e2c6859307560e8c2c4857d042e15c40ff83fb0a5214bc29384b10722182c06d8331018609342c2872507a213a427e821704b619d422d802b07da1b3424e80b4813f009c2be80a30b26027c1fe873f0b0a0cdc06685ed0ae1027e10b85930a4e17ac04f40a3842e164c2be858d0146152c30985790152162c06e85888147028c2c940dd81ae08142af40d985d60e92069c3f90a4e17ac10b82010a5213a405e821707f2149c2f5860d0b9614cc237852909fa0c141d783830bee12142d7816508c20bbc11f82210852147408d847480bf17ac1c882010412047202dc5eb0722017c02d8180818b1a2406f40c384ae0cc2001c15f0005030619c8730817b09140b840b781ce00ba05ac1810c7a037c078802e81670ce42e440b183ee0a7204bc2170e42162a044c08903fa025c2e7408981120bf2054c0a90af901de03b8002815716242b8823d0b1502a60fd8592814f09dc1b540a58b2601462b8805107f5028e2be8217013f1cfc34e409d8b1616242e1858c813709642d44079811a0ccc23b807902510246184804081170cdc16f82570531021e15b82390d3102161ba837308e901fe06a81b080f703b4384406f867a0332036c44d0bad01a610b8527072219b2025c04b00aa06141d6864480cf09c4171401181da0042003c281000d01961ef8084804b0b34012403f81de00fa02fc4bb0d7d01661fa870e8093051c0434005800a0fca023c005050d00ee002851a806b001422a4031800a115a017c00506b1009e002858e804701643214013800a004c011858f0b220fec294853b014d00961218672804701fc2be4019898e0b84269830700e5002e16882b7057200f429b40058016001425580b28017001400c81a900621644013844b0136002c22f80228017162400c800500621644005825b03ce0aac0d4862b060a001400c858b0ada019a00cc00b04b60122007c4fd0c360e3401a803b0b71002e2c28005005e02c2002c06d001e017400285670abe15f4037858d0016164c0cd84cf096602a2005c04700da003c02e8005031e06e2002c0050b2601bc0058031024a09a42c8400b801e0174036800b000a164c0238197004a01bc2c6855f0afa00c42c8843d0286162c0a48589058e19ba002c047032e15c40b081f500da157c2be806f0b1a054400783f50032036c034869d0a9615342a784bf08de060c112805f0baa1614032800480d305842c683a3020a145c002401980da003c037857102c20fd40fa805d020a0062023c57d001e01b42af805d008e1b6c2c28335055600c42c880270b1a097c25a870d0151011e2c4857d00d2164c0fd806d0abe011c0ae85670396031417681510b1a01be01380b2808f15f4034859300da003c02e826304ca16340238571000b157c2c481fb0b0a16c4002404784c61634007805d04ca1624034859300da157c2be85b10992162c02386fb01720f0c24b85d9013e0a2a034c06d0abe15f40188591004e16340a880310b2210f420482d3004e1be40a184390cde01a40f98503039204b2036c0bd00da003c02e81ad0062164405485bf096e11b4037842501ca0aac045406f801e01740d680a9095e15f42b381a10ae210342c9406d812202ca007c00f0326154a007c00f0aa601b42b881f505ae02da036c0b300da10f40e2406d801e154c0b58592801f02cc013858d0afa157c0a88553035e15842c2800f0182164c0fd82d7016a1c142ff85710b1216c40b080a307ea08142c5807b09fe) (ReplayFast.packedGroup 6 0x9c003800900060004005800506da005c012800e80170024000859f005a0fe2004c00f000600041998732800b167c00a40038006004c1fd4003879e00042cf83fb002a14a4274853b05d2105408f800300161622000c0010032006c0068009002200141fc85290a760ba4283401b866e0f042408723065202ec12a80a68033000419b8009042e095c16f832d07460c9c1b685930e3215f2000c009003a0064004800d0001006600680090b2619a4294853b003d002600c800f0012001419b825705be0cb4193836d0029006600c800f0012001412b80230782140400a80bb0d89006600c836d00350066014802b000a0fe4007800d04ae006419b80d50639006600c859b0042168a00cc527072217ac36c8018805b164c04a858c8057003c0148191000a00ac19b8380805700341fc80138a5214ec0f4801280530024007401b85d206da006c3c5001900561fc860100250036006806f0a420cf410b82570a6a00a419680db002a00142b883f90a4e0e440bf4015801e0a8419e80150036095c325873d065a085c16a8055008a0e64164817b06da0bdc0e484130b2500a62f7853f0c260fe416880a4801b003c00683f90a5214ec19e82570a6a008c16f832d064e0db4009402387f214a429d826b0025008617485ac803f16342be82190b1100761fd85290a7617ba00cc0950ae9002e16882e90c8e00dc00540178b160dc42c6401385d21042008c33705be095c16a865b079214b401440018002050a007c00f004d00060008030801f0fec2948567015a001e00085908007085c1fc802d0a51000601d80270002001c00180d500c50006000800f000e0034001807d0155003600280090b3d001e003800c801f003c0098001032201b403280108027003c035800d80c200ec0078013001a0d2c1c980d08027000422681e7073617e2006c0d7004e00040078153067e003400985630b12162c18284d30a5215e2006c199033e003432f4013800211341d9838703b5003e01380038006001e37980008007164c000800f000601fc00380010006002402e859f00320fe2001c21700c2001c0cf801301e2003c10b85710b16159c0ad80d70672000c1fd4013801e0e24009835101a1004e060800e800f001c007800100fe085c030800f000e083c00040078b1a00141fc85270bd60bc400780010026079c2e982e50712001400383f90a5e11ac2a9855f0ce61a7c11c8037007a075405f80f30b0a05e407c823b029a16e2009c59d000f001c00985670ae2154c00783fb0a52186c19c82790e75003e2c6800f002e01ec00b800f000200740c880ed0022008c03a818d005e03a40f981870746172c0028400803b005c00080cf001f003c00b8217013d003e2c4801f042e162c2a9873f0ace00740ae83fb013a08542948527046a09f42f5800f0376184200fc017042e000404c8060803b162c39f83630e9a141200bc01700ba014200cc5290a4e17ac1c880210ae1005e00b857100320fec29383910bd601642db80db0746030c017802a8027001400940198032001429185270bd615c42db83a3068a188a00cc001034a159c2a985b1037d005e00b83fa8027005c2914003840614a4293861b0dd20e4402c863d013602cc1e680bf025e000a003c1a50003006400380010cf60a5c04680130039000601380010032001c01a859f000a0b2c12b833705be0cb41e487130092020a00ec6bb05e900060138019000e0004019867a8003001c0c7857d0ae2000401a858a8003001c009856702b60fe429484e901b214cc23785270722131c30d8217084a000400e801f03fa02240c186310126013c03340018b1a085c009856707f214a40ad86e909a613a406c852f0a2a131c30d803904e60e9c0a780010a8e0b7422c808505350006009856701b2006418582e505ce02440b68479057605bc0e4849b08c2000421080cb055e0f5a01cc0130ace056c1fc8529042e1ba427480d90a4e0e442978515007e00e42a3839d05ca0b9c0e481dd084211d41b68137027100d600c800707820b7c01a403f88c211642428085026d00ce14b839300f100660138007031e004c0038019006615c42b3815b0b3e0014165821707f6149c1c883c104ae012c07140338ace15f42c483f90a52085c01984d302b615c2019c3ed07f214a430d84e9017a031c1838041014205ba00cc0130ace15c40ad80188027004c013402b86520cac12c808e8027001c009802b000a015c2cf402b800e00ac00985710afa167c1e080c301b601a41fd402b802600ac002859f045209240f680ae805715c40b08019812e1622009c013031e001a009c007002600641c48025878207641b380bb0e46016a00cc0190026190415b82b9047200cc0bd81bd0355006600982e50afa0b9c2c583f90a5214bc29385330a2a0e4423780070ae20a5c2c6821703ea182c10b81610dd2130c269804303920734177842100e612741b681c7021e0d840624013800e011c01f8589000e011c0098217009a009401585810ade15ec0b083f90ce617dc294852f048a0c4423583c10d6a095c06183450776036c2ae826f01ea053400c402b800e004c10b858d0ae207d40b083f90ce61a7c2fb85290a4e14cc122823f09860e4423782230056010c2e881cf039a11d2026c007008e004c1ad821705ca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450056 : (runProg 5 (evenMask 217) (s2450056,get4 s2450056 0) p2450056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h29 h48 h52 h58 h64 h105 h107 h112 h113 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u42 := (R (R (R Z4115 u48 48) u106 106) u112 112)
  have u45 := (R (R (R Z4132 u48 48) u109 109) u112 112)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have good : Claims4 f s2450056 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1544,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R u1 Z16 1)⟩,⟨(R u6 Z651 6),(R u6 Z1923 6),Z3382,(R u6 Z651 6)⟩,⟨Z998,(R u107 Z2427 107),Z3780,Z998⟩,⟨(R Z1344 u28 28),Z2767,Z4098,(R Z1344 u28 28)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1609 u28 28) u64 64),(R (R Z3209 u122 122) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z732 71),(R u71 Z1993 71),Z3508,(R u71 Z732 71)⟩,⟨(R u70 Z1086 70),(R (R Z2592 u113 113) u122 122),Z3840,(R u70 Z1086 70)⟩,⟨Z1410,Z2802,Z4163,Z1410⟩⟩,⟨⟨(R u42 Z440 42),(R u42 Z1704 42),Z3294,(R u42 Z440 42)⟩,⟨Z856,(R u107 (R u105 Z2198 105) 107),Z3589,Z856⟩,⟨(R u71 Z1146 71),(R u115 Z2681 115),Z3877,(R u71 Z1146 71)⟩,⟨(R (R u29 Z1451 29) u61 61),(R u115 Z2843 115),(R (R u29 Z1451 29) u61 61),(R (R u29 Z1451 29) u61 61)⟩⟩,⟨⟨(R Z551 u28 28),(R Z1825 u52 52),Z3321,(R Z551 u28 28)⟩,⟨(R u81 Z926 81),(R (R u45 (R Z2301 u41 41) 45) u61 61),Z3658,(R u81 Z926 81)⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2713,Z4047,(R u57 (R u29 Z1229 29) 57)⟩,⟨Z1496,Z2898,Z1496,Z1496⟩⟩⟩,⟨⟨⟨Z187,Z1552,(R (R Z3101 u122 122) u123 123),Z187⟩,⟨(R u70 Z674 70),(R u70 Z1940 70),Z3388,(R u70 Z674 70)⟩,⟨Z1003,(R u57 Z2505 57),Z3817,Z1003⟩,⟨(R (R Z1370 u89 89) u123 123),Z2784,(R (R Z4140 u48 48) u112 112),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1624,(R (R Z3232 u61 61) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z751,(R u71 Z2002 71),Z3517,Z751⟩,⟨(R u70 Z1100 70),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3859,(R u70 Z1100 70)⟩,⟨Z1414,Z2814,Z1414,Z1414⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u106 106),Z1731,Z3301,(R (R (R Z472 u66 66) u73 73) u106 106)⟩,⟨(R (R Z866 u2 2) u17 17),(R (R u107 Z2221 107) u123 123),Z3613,(R (R Z866 u2 2) u17 17)⟩,⟨(R u71 Z1156 71),Z2685,Z3882,(R u71 Z1156 71)⟩,⟨Z1481,(R u115 Z2849 115),Z1481,Z1481⟩⟩,⟨⟨Z555,Z1849,Z3333,Z555⟩,⟨(R u81 Z935 81),(R u45 (R u42 Z2335 42) 45),Z3708,(R u81 Z935 81)⟩,⟨Z1275,(R (R Z2751 u113 113) u125 125),Z4056,Z1275⟩,⟨Z1522,Z2910,Z1522,Z1522⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1569,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z263 6)⟩,⟨(R u7 Z695 7),(R u70 Z1947 70),Z3425,(R u7 Z695 7)⟩,⟨(R (R Z1027 u5 5) u17 17),Z2551,Z3827,(R (R Z1027 u5 5) u17 17)⟩,⟨Z1402,Z2788,(R (R Z4145 u48 48) u112 112),Z1402⟩⟩,⟨⟨(R u1 Z379 1),Z1636,Z3246,(R u1 Z379 1)⟩,⟨Z777,(R (R Z2035 u8 8) u48 48),Z3564,Z777⟩,⟨(R u7 Z1120 7),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3863,(R u7 Z1120 7)⟩,⟨Z1418,(R Z2829 u51 51),Z1418,Z1418⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R (R (R Z1772 u3 3) u43 43) u51 51),(R Z3311 u112 112),(R (R Z496 u3 3) u43 43)⟩,⟨(R u81 Z875 81),(R u42 Z2239 42),Z3619,(R u81 Z875 81)⟩,⟨Z1181,Z2689,Z4015,Z1181⟩,⟨(R u29 Z1485 29),Z2862,(R u29 Z1485 29),(R u29 Z1485 29)⟩⟩,⟨⟨Z579,(R u45 Z1860 45),Z3341,Z579⟩,⟨Z951,(R u42 Z2346 42),Z3715,Z951⟩,⟨(R Z1294 u58 58),Z2755,(R (R Z4069 u48 48) u112 112),(R Z1294 u58 58)⟩,⟨(R Z1528 u93 93),(R u57 Z3000 57),(R Z1528 u93 93),(R Z1528 u93 93)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1581 u93 93),Z3198,(R u70 Z279 70)⟩,⟨Z709,(R u7 Z1965 7),Z3472,Z709⟩,⟨(R u6 Z1069 6),(R (R Z2567 u52 52) u58 58),Z3833,(R u6 Z1069 6)⟩,⟨Z1406,Z2793,Z4151,Z1406⟩⟩,⟨⟨(R u42 Z431 42),Z1693,(R (R Z3260 u123 123) u125 125),(R u42 Z431 42)⟩,⟨(R u81 (R u65 Z824 65) 81),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3570,(R u81 (R u65 Z824 65) 81)⟩,⟨(R u7 Z1130 7),(R u115 Z2677 115),Z3873,(R u7 Z1130 7)⟩,⟨Z1422,(R u115 Z2838 115),Z1422,Z1422⟩⟩,⟨⟨(R u107 Z519 107),(R u115 (R u107 Z1789 107) 115),Z3317,(R u107 Z519 107)⟩,⟨Z889,Z2269,Z3645,Z889⟩,⟨(R Z1213 u72 72),Z2699,Z4031,(R Z1213 u72 72)⟩,⟨(R u29 Z1490 29),Z2887,(R u29 Z1490 29),(R u29 Z1490 29)⟩⟩,⟨⟨(R (R (R (R Z631 u69 69) u73 73) u93 93) u109 109),Z1905,Z3375,(R (R (R (R Z631 u69 69) u73 73) u93 93) u109 109)⟩,⟨(R (R Z977 u28 28) u52 52),(R u45 Z2396 45),Z3763,(R (R Z977 u28 28) u52 52)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2760,Z4076,(R (R Z1319 u89 89) u122 122)⟩,⟨(R u29 Z1537 29),(R (R (R Z3073 u52 52) u58 58) u64 64),(R u29 Z1537 29),(R u29 Z1537 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R u29 Z1547 29),Z3095,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,⟨(R u70 Z667 70),(R u6 Z1924 6),Z3384,(R u70 Z667 70)⟩,⟨Z1000,(R (R Z2432 u109 109) u112 112),Z3783,Z1000⟩,⟨(R Z1345 u28 28),Z2768,Z4101,(R Z1345 u28 28)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1610 u28 28) u64 64),(R Z3210 u122 122),(R u71 Z311 71)⟩,⟨Z735,(R u71 Z1994 71),Z3509,Z735⟩,⟨(R u70 Z1095 70),(R Z2593 u122 122),Z3841,(R u70 Z1095 70)⟩,⟨Z1411,Z2806,Z4164,Z1411⟩⟩,⟨⟨(R Z442 u2 2),(R u42 Z1707 42),Z3295,(R Z442 u2 2)⟩,⟨Z858,(R u107 Z2201 107),Z3591,Z858⟩,⟨(R u71 Z1150 71),(R u115 Z2682 115),Z3879,(R u71 Z1150 71)⟩,⟨(R (R u29 Z1452 29) u61 61),(R u115 Z2844 115),(R (R u29 Z1452 29) u61 61),(R (R u29 Z1452 29) u61 61)⟩⟩,⟨⟨(R Z552 u28 28),Z1827,Z3325,(R Z552 u28 28)⟩,⟨(R u115 (R u81 Z928 81) 115),(R (R u45 (R Z2302 u41 41) 45) u61 61),Z3689,(R u115 (R u81 Z928 81) 115)⟩,⟨(R u57 Z1232 57),(R Z2722 u61 61),Z4048,(R u57 Z1232 57)⟩,⟨Z1518,Z2899,Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1553,(R (R Z3102 u122 122) u123 123),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z676 70),(R u70 Z1941 70),Z3390,(R u70 Z676 70)⟩,⟨Z1004,Z2541,Z3823,Z1004⟩,⟨(R (R Z1371 u89 89) u123 123),Z2785,(R (R Z4142 u48 48) u112 112),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z370 1),Z1629,(R (R Z3233 u61 61) u64 64),(R u1 Z370 1)⟩,⟨(R (R Z761 u8 8) u48 48),(R u71 Z2003 71),Z3519,(R (R Z761 u8 8) u48 48)⟩,⟨(R u70 Z1102 70),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3860,(R u70 Z1102 70)⟩,⟨Z1415,Z2815,Z1415,Z1415⟩⟩,⟨⟨Z474,(R (R (R Z1741 u66 66) u97 97) u106 106),Z3303,Z474⟩,⟨(R (R Z868 u2 2) u17 17),Z2223,Z3614,(R (R Z868 u2 2) u17 17)⟩,⟨Z1172,Z2686,Z3883,Z1172⟩,⟨(R u29 Z1482 29),(R u115 Z2850 115),(R u29 Z1482 29),(R u29 Z1482 29)⟩⟩,⟨⟨Z561,Z1850,Z3335,Z561⟩,⟨(R u115 (R u81 Z937 81) 115),(R u45 (R u42 Z2336 42) 45),Z3710,(R u115 (R u81 Z937 81) 115)⟩,⟨(R (R Z1291 u28 28) u58 58),(R (R Z2752 u113 113) u125 125),Z4058,(R (R Z1291 u28 28) u58 58)⟩,⟨Z1523,Z2911,Z1523,Z1523⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1570,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z697 7),(R u70 Z1949 70),Z3433,(R u7 Z697 7)⟩,⟨(R u81 Z1043 81),(R (R Z2562 u52 52) u58 58),Z3828,(R u81 Z1043 81)⟩,⟨Z1403,Z2790,(R (R Z4146 u48 48) u112 112),Z1403⟩⟩,⟨⟨Z421,Z1639,Z3247,Z421⟩,⟨(R (R Z787 u72 72) u112 112),(R (R Z2059 u72 72) u112 112),Z3566,(R (R Z787 u72 72) u112 112)⟩,⟨(R u7 Z1124 7),(R u115 Z2674 115),Z3864,(R u7 Z1124 7)⟩,⟨Z1419,(R u115 Z2833 115),Z1419,Z1419⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R u107 Z1777 107),(R Z3314 u112 112),(R (R Z500 u3 3) u43 43)⟩,⟨(R u81 Z876 81),(R u107 Z2257 107),Z3620,(R u81 Z876 81)⟩,⟨Z1207,Z2690,(R (R Z4024 u48 48) u112 112),Z1207⟩,⟨(R u29 Z1486 29),(R (R Z2880 u52 52) u64 64),(R u29 Z1486 29),(R u29 Z1486 29)⟩⟩,⟨⟨(R u45 (R u29 Z590 29) 45),(R u45 Z1866 45),Z3352,(R u45 (R u29 Z590 29) 45)⟩,⟨Z952,(R u42 Z2348 42),Z3735,Z952⟩,⟨(R (R Z1295 u28 28) u58 58),Z2756,Z4070,(R (R Z1295 u28 28) u58 58)⟩,⟨Z1534,(R u57 Z3003 57),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1582 u93 93),(R (R Z3205 u122 122) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z720 71),(R u7 Z1967 7),Z3491,(R u71 Z720 71)⟩,⟨(R u6 Z1073 6),(R (R Z2588 u113 113) u122 122),Z3835,(R u6 Z1073 6)⟩,⟨Z1407,Z2794,Z4152,Z1407⟩⟩,⟨⟨Z433,(R u42 Z1695 42),(R (R Z3263 u123 123) u125 125),Z433⟩,⟨(R u81 (R u65 Z830 65) 81),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3572,(R u81 (R u65 Z830 65) 81)⟩,⟨(R u71 Z1139 71),(R u115 Z2678 115),Z3874,(R u71 Z1139 71)⟩,⟨(R u29 Z1430 29),(R u115 Z2839 115),(R u29 Z1430 29),(R u29 Z1430 29)⟩⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z1799,Z3318,(R (R Z521 u67 67) u73 73)⟩,⟨Z898,(R u45 Z2280 45),Z3651,Z898⟩,⟨(R u57 Z1220 57),Z2700,Z4032,(R u57 Z1220 57)⟩,⟨(R u29 Z1491 29),Z2890,(R u29 Z1491 29),(R u29 Z1491 29)⟩⟩,⟨⟨(R u6 Z647 6),(R u6 Z1912 6),Z3376,(R u6 Z647 6)⟩,⟨Z979,(R u45 Z2398 45),Z3775,Z979⟩,⟨(R (R Z1320 u89 89) u122 122),Z2764,Z4090,(R (R Z1320 u89 89) u122 122)⟩,⟨(R u29 Z1538 29),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R u29 Z1538 29),(R u29 Z1538 29)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,(R u29 Z1549 29),(R (R Z3099 u122 122) u123 123),Z161⟩,⟨(R u70 Z670 70),(R u6 Z1925 6),Z3385,(R u70 Z670 70)⟩,⟨Z1001,(R u57 Z2493 57),Z3805,Z1001⟩,⟨(R Z1346 u28 28),Z2776,(R (R Z4105 u48 48) u112 112),(R Z1346 u28 28)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1612 u28 28) u64 64),Z3211,(R u71 Z312 71)⟩,⟨Z739,(R u71 Z1997 71),Z3510,Z739⟩,⟨(R u70 Z1097 70),(R u115 Z2626 115),Z3854,(R u70 Z1097 70)⟩,⟨Z1412,Z2808,Z4166,Z1412⟩⟩,⟨⟨Z459,(R u42 Z1710 42),Z3297,Z459⟩,⟨Z860,(R u107 (R u105 Z2207 105) 107),Z3593,Z860⟩,⟨(R u71 Z1153 71),(R u115 Z2683 115),Z3880,(R u71 Z1153 71)⟩,⟨(R (R u29 Z1453 29) u61 61),Z2846,(R (R u29 Z1453 29) u61 61),(R (R u29 Z1453 29) u61 61)⟩⟩,⟨⟨(R Z553 u28 28),Z1836,Z3328,(R Z553 u28 28)⟩,⟨(R u115 Z931 115),Z2329,Z3696,(R u115 Z931 115)⟩,⟨(R u57 (R u29 Z1235 29) 57),(R (R Z2747 u113 113) u125 125),Z4050,(R u57 (R u29 Z1235 29) 57)⟩,⟨Z1519,Z2906,Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1565,(R Z3103 u123 123),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z679 70),(R u70 Z1944 70),Z3412,(R u70 Z679 70)⟩,⟨(R u29 Z1013 29),Z2547,Z3824,(R u29 Z1013 29)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2786,(R (R Z4143 u48 48) u112 112),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z373 1),Z1634,(R (R Z3234 u61 61) u64 64),(R u1 Z373 1)⟩,⟨(R (R Z763 u8 8) u48 48),(R u71 Z2004 71),Z3524,(R (R Z763 u8 8) u48 48)⟩,⟨(R u70 Z1103 70),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3861,(R u70 Z1103 70)⟩,⟨Z1416,Z2820,Z1416,Z1416⟩⟩,⟨⟨Z480,Z1746,Z3305,Z480⟩,⟨(R u81 Z872 81),(R u42 Z2237 42),Z3615,(R u81 Z872 81)⟩,⟨Z1176,Z2687,Z3884,Z1176⟩,⟨(R u29 Z1483 29),Z2856,(R u29 Z1483 29),(R u29 Z1483 29)⟩⟩,⟨⟨Z577,Z1851,Z3337,Z577⟩,⟨(R u115 (R u81 Z939 81) 115),(R u45 Z2337 45),Z3712,(R u115 (R u81 Z939 81) 115)⟩,⟨(R (R Z1292 u28 28) u58 58),Z2753,Z4062,(R (R Z1292 u28 28) u58 58)⟩,⟨Z1525,(R u57 Z2927 57),Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1578,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z277 70)⟩,⟨(R u7 Z701 7),(R u70 Z1950 70),Z3437,(R u7 Z701 7)⟩,⟨(R u6 Z1060 6),(R (R Z2563 u52 52) u58 58),Z3829,(R u6 Z1060 6)⟩,⟨Z1404,Z2791,Z4148,Z1404⟩⟩,⟨⟨Z424,(R u1 Z1650 1),(R (R Z3258 u123 123) u125 125),Z424⟩,⟨(R (R Z789 u72 72) u112 112),(R (R Z2061 u72 72) u112 112),Z3568,(R (R Z789 u72 72) u112 112)⟩,⟨(R u7 Z1126 7),(R u115 Z2675 115),Z3866,(R u7 Z1126 7)⟩,⟨Z1420,Z2834,Z1420,Z1420⟩⟩,⟨⟨(R u107 Z507 107),(R u115 Z1778 115),(R Z3315 u112 112),(R u107 Z507 107)⟩,⟨(R u81 Z880 81),(R u107 Z2258 107),Z3629,(R u81 Z880 81)⟩,⟨(R Z1210 u72 72),Z2691,Z4025,(R Z1210 u72 72)⟩,⟨(R u29 Z1487 29),(R (R Z2881 u52 52) u64 64),(R u29 Z1487 29),(R u29 Z1487 29)⟩⟩,⟨⟨(R u45 (R u29 Z596 29) 45),(R u45 Z1869 45),Z3372,(R u45 (R u29 Z596 29) 45)⟩,⟨(R (R Z973 u28 28) u52 52),(R (R (R Z2377 u106 106) u109 109) u112 112),Z3754,(R (R Z973 u28 28) u52 52)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2757,Z4073,(R (R Z1317 u89 89) u122 122)⟩,⟨(R u29 Z1535 29),(R u57 Z3012 57),(R u29 Z1535 29),(R u29 Z1535 29)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z1583 u93 93),(R (R Z3206 u122 122) u125 125),(R u7 Z295 7)⟩,⟨(R u71 Z721 71),(R u7 Z1974 7),Z3500,(R u71 Z721 71)⟩,⟨(R u6 Z1074 6),(R (R Z2589 u113 113) u122 122),Z3837,(R u6 Z1074 6)⟩,⟨Z1408,Z2796,Z4158,Z1408⟩⟩,⟨⟨(R u42 Z434 42),Z1699,Z3291,(R u42 Z434 42)⟩,⟨(R (R (R u81 Z840 81) u89 89) u113 113),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3574,(R (R (R u81 Z840 81) u89 89) u113 113)⟩,⟨(R u71 Z1142 71),(R u115 Z2679 115),Z3875,(R u71 Z1142 71)⟩,⟨(R u29 Z1431 29),Z2840,(R u29 Z1431 29),(R u29 Z1431 29)⟩⟩,⟨⟨Z527,(R Z1820 u52 52),Z3319,Z527⟩,⟨Z903,(R (R u45 (R Z2297 u41 41) 45) u61 61),Z3653,Z903⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2706,Z4035,(R u57 (R u29 Z1223 29) 57)⟩,⟨Z1492,Z2894,Z1492,Z1492⟩⟩,⟨⟨(R u6 Z648 6),(R u6 Z1918 6),Z3378,(R u6 Z648 6)⟩,⟨Z982,(R (R Z2407 u43 43) u48 48),Z3776,Z982⟩,⟨(R Z1321 u122 122),Z2765,(R (R Z4094 u48 48) u112 112),(R Z1321 u122 122)⟩,⟨Z1540,(R (R (R Z3075 u28 28) u58 58) u64 64),Z1540,Z1540⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u29 Z1550 29),(R (R Z3100 u122 122) u123 123),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z673 70),(R u70 Z1938 70),Z3386,(R u70 Z673 70)⟩,⟨Z1002,(R u57 Z2496 57),Z3816,Z1002⟩,⟨Z1365,Z2781,Z4112,Z1365⟩⟩,⟨⟨(R u71 Z313 71),Z1623,Z3231,(R u71 Z313 71)⟩,⟨Z745,(R u71 Z2000 71),Z3512,Z745⟩,⟨(R u70 Z1099 70),(R u115 Z2627 115),Z3858,(R u70 Z1099 70)⟩,⟨Z1413,Z2809,Z1413,Z1413⟩⟩,⟨⟨(R (R (R Z469 u66 66) u73 73) u106 106),(R Z1716 u2 2),Z3299,(R (R (R Z469 u66 66) u73 73) u106 106)⟩,⟨Z863,(R u107 Z2214 107),Z3596,Z863⟩,⟨(R u71 Z1155 71),Z2684,Z3881,(R u71 Z1155 71)⟩,⟨(R (R u29 Z1454 29) u61 61),Z2847,(R (R u29 Z1454 29) u61 61),(R (R u29 Z1454 29) u61 61)⟩⟩,⟨⟨Z554,Z1847,Z3331,Z554⟩,⟨(R u115 Z933 115),(R u45 (R u42 Z2334 42) 45),Z3707,(R u115 Z933 115)⟩,⟨Z1269,(R (R Z2748 u113 113) u125 125),(R (R Z4055 u48 48) u112 112),Z1269⟩,⟨Z1520,Z2907,Z1520,Z1520⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1566,Z3158,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z694 7),(R u70 Z1946 70),Z3417,(R u7 Z694 7)⟩,⟨(R u29 Z1019 29),Z2548,Z3826,(R u29 Z1019 29)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2787,(R (R Z4144 u48 48) u112 112),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u1 Z376 1),Z1635,Z3245,(R u1 Z376 1)⟩,⟨Z771,Z2017,Z3563,Z771⟩,⟨Z1110,(R (R u115 Z2645 115) u123 123),Z3862,Z1110⟩,⟨Z1417,Z2821,Z1417,Z1417⟩⟩,⟨⟨Z486,(R (R (R Z1771 u3 3) u43 43) u51 51),Z3308,Z486⟩,⟨(R u81 Z873 81),(R u42 Z2238 42),Z3616,(R u81 Z873 81)⟩,⟨Z1178,Z2688,Z3886,Z1178⟩,⟨(R u29 Z1484 29),Z2859,(R u29 Z1484 29),(R u29 Z1484 29)⟩⟩,⟨⟨Z578,Z1852,Z3339,Z578⟩,⟨(R u115 Z942 115),(R u45 Z2339 45),Z3713,(R u115 Z942 115)⟩,⟨(R (R Z1293 u28 28) u58 58),Z2754,Z4064,(R (R Z1293 u28 28) u58 58)⟩,⟨Z1526,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61),Z1526,Z1526⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1579,(R (R Z3184 u58 58) u64 64),(R u70 Z278 70)⟩,⟨(R u7 Z704 7),(R u70 Z1951 70),Z3467,(R u7 Z704 7)⟩,⟨(R u6 Z1065 6),(R (R Z2565 u52 52) u58 58),Z3830,(R u6 Z1065 6)⟩,⟨Z1405,Z2792,Z4149,Z1405⟩⟩,⟨⟨(R u42 Z425 42),(R Z1661 u41 41),(R (R Z3259 u123 123) u125 125),(R u42 Z425 42)⟩,⟨(R u81 (R u65 Z821 65) 81),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3569,(R u81 (R u65 Z821 65) 81)⟩,⟨(R u7 Z1129 7),(R u115 Z2676 115),Z3868,(R u7 Z1129 7)⟩,⟨Z1421,(R u115 Z2837 115),Z1421,Z1421⟩⟩,⟨⟨(R u107 Z510 107),(R u115 (R u107 Z1780 107) 115),(R Z3316 u112 112),(R u107 Z510 107)⟩,⟨Z886,(R u107 Z2259 107),Z3641,Z886⟩,⟨(R Z1212 u72 72),Z2693,Z4027,(R Z1212 u72 72)⟩,⟨(R u29 Z1488 29),(R (R Z2885 u52 52) u64 64),(R u29 Z1488 29),(R u29 Z1488 29)⟩⟩,⟨⟨(R u45 (R u29 Z599 29) 45),(R (R (R Z1900 u69 69) u97 97) u109 109),Z3373,(R u45 (R u29 Z599 29) 45)⟩,⟨(R (R Z976 u28 28) u52 52),Z2382,Z3756,(R (R Z976 u28 28) u52 52)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2758,Z4074,(R (R Z1318 u89 89) u122 122)⟩,⟨(R u29 Z1536 29),Z3052,(R u29 Z1536 29),(R u29 Z1536 29)⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),Z1587,(R (R Z3207 u122 122) u125 125),(R u7 Z296 7)⟩,⟨(R u71 Z729 71),(R u7 Z1978 7),Z3505,(R u71 Z729 71)⟩,⟨(R u6 Z1077 6),(R (R Z2591 u113 113) u122 122),Z3839,(R u6 Z1077 6)⟩,⟨Z1409,Z2797,Z4160,Z1409⟩⟩,⟨⟨(R u42 Z437 42),(R u42 Z1701 42),Z3292,(R u42 Z437 42)⟩,⟨Z845,(R u107 (R u105 Z2197 105) 107),Z3575,Z845⟩,⟨(R u71 Z1144 71),(R u115 Z2680 115),Z3876,(R u71 Z1144 71)⟩,⟨(R (R u29 Z1450 29) u61 61),Z2841,(R (R u29 Z1450 29) u61 61),(R (R u29 Z1450 29) u61 61)⟩⟩,⟨⟨Z534,(R Z1823 u52 52),Z3320,Z534⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R (R u45 (R Z2299 u41 41) 45) u61 61),Z3656,(R (R (R Z921 u3 3) u17 17) u51 51)⟩,⟨(R u57 Z1226 57),Z2707,(R (R Z4040 u48 48) u112 112),(R u57 Z1226 57)⟩,⟨Z1494,Z2896,Z1494,Z1494⟩⟩,⟨⟨(R u6 Z650 6),(R u6 Z1920 6),Z3380,(R u6 Z650 6)⟩,⟨Z988,(R u107 Z2425 107),Z3778,Z988⟩,⟨Z1322,Z2766,Z4097,Z1322⟩,⟨Z1541,(R (R (R Z3076 u28 28) u52 52) u58 58),Z1541,Z1541⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2450056 ok2450056)
