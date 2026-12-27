import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 1613893) (lf 57731139051561)) (node (node (lf 819742003801809042) (lf 3441003) (lf 819742003801809042) (lf 819742003801809042)) (lf 3959873587) (lf 1679437) (lf 61030076833871)) (node (node (lf 4228112411) (lf 139649252048936) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 52233044189211) (lf 16712016057)) (node (node (lf 125905692598437) (lf 136354072559706) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956063) (lf 6510338129) (lf 17249018081))) (node (node (node (lf 630829) (lf 3277117) (lf 630829) (lf 630829)) (lf 11879686309) (lf 56630151028807) (lf 16712016041)) (node (node (lf 720660063086346376) (lf 3424633) (lf 720660063086346376) (lf 720660063086346376)) (lf 30239992635415) (lf 15906480325) (lf 17114718383)) (node (node (lf 1318945) (lf 1490998) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 1810525) (lf 14020102025499227422780)) (node (node (lf 10847144912193109418018) (lf 138553901154406) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 140200686117023) (lf 1153045214430625952) (lf 3178761))) (node (node (node (lf 5570207763) (lf 3195211) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 114912455614661) (lf 130307900137643)) (node (node (lf 120409073885339) (lf 3408255) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558569) (lf 13893198023) (lf 17248936113)) (node (node (lf 864779649745649816) (lf 128655343566906) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723839311925) (lf 1135030266232520908) (lf 141304358887615)) (node (lf 1384489) (lf 96718788228421268288241712) (lf 15638241477) (lf 3178773))) (node (node (node (lf 85772108734610) (lf 3514795) (lf 85772108734610) (lf 85772108734610)) (lf 1369121227842879528) (lf 58829979623499) (lf 13429720636300764741676)) (node (node (lf 10805813403) (lf 136349643374616) (lf 10805813403) (lf 10805813403)) (lf 106115288719541) (lf 6107586627) (lf 811091)) (node (node (lf 93469629776035) (lf 126457259802696) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138589) (lf 123710025195679) (lf 70926889590849)) (node (lf 8560118009301034107016) (lf 141300197728417) (lf 128108608413863) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 1459221259681833026) (lf 128108608659625)) (node (node (lf 2214797333) (lf 3342701) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782372) (lf 6241755205) (lf 69826438291535)) (node (node (lf 6375858207) (lf 109963242962996) (lf 6375858207) (lf 6375858207)) (lf 9150449853405299277976) (lf 104576584825608357357961242) (lf 8389615707)) (node (node (lf 1026919682362613922) (lf 126458870415456) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 69823216672815) (lf 123710025212113) (lf 9482770506747171569856))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 13490512067) (lf 1925227)) (node (node (lf 828750302635262088) (lf 3539321) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835849238) (lf 6376005711) (lf 140203773485263)) (node (node (lf 53330676293661) (lf 126456051843126) (lf 53330676293661) (lf 53330676293661)) (lf 103366643761306) (lf 68725718605901) (lf 17249050813)) (node (node (lf 100617059377319) (lf 139653681234026) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 6778806307) (lf 3178765))) (node (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 128106595147913) (lf 1071986469458493610)) (node (node (lf 120409073868947) (lf 3539327) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 16040714439) (lf 17248919761)) (node (node (lf 1335331) (lf 109964048269376) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 1826911) (lf 140754603065534)) (node (lf 89464347826477860678582308) (lf 106115691421873) (lf 130307497435301) (lf 3211543))) (node (node (node (lf 30238247673875) (lf 3375461) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783081) (lf 120410416455883) (lf 15906726093)) (node (node (lf 10805813397) (lf 100066832859176) (lf 10805813397) (lf 10805813397)) (lf 106115288719513) (lf 1818822) (lf 2072825)) (node (node (lf 29140078370853) (lf 139651399532616) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 140202833862863) (lf 141304359002337)) (node (lf 10994520702001000833058) (lf 9445602264933595545760) (lf 1071984270166769830) (lf 3326247)))) (node (node (node (node (lf 40134926082057) (lf 3424567) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 125907840344261) (lf 136904835915977)) (node (node (lf 84122774184073) (lf 3482023) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608667668) (lf 14027432139) (lf 16040943847)) (node (node (lf 14966595743) (lf 126455917625396) (lf 14966595743) (lf 14966595743)) (lf 34638576115755) (lf 122610379350171) (lf 8523833403)) (node (node (lf 30239321546787) (lf 139653010145376) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405495) (lf 123710025113761) (lf 3219847))) (node (node (node (lf 1433759) (lf 3522881) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 15503794375) (lf 59930565173291)) (node (node (lf 50031738707987) (lf 3391869) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168982) (lf 6375989319) (lf 9372022478413690945710)) (node (node (lf 123705863954589) (lf 139650191573046) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311931) (lf 12839366271999406604316) (lf 2089087)) (node (lf 127005338427555) (lf 7084410014100092207262) (lf 106993846205060452603936802) (lf 3293453))) (node (node (node (lf 1220629) (lf 3227993) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 128107132035209) (lf 1941613)) (node (node (lf 2214830107) (lf 102264782405656) (lf 2214830107) (lf 2214830107)) (lf 66524816023605) (lf 1513254010252525640) (lf 15638077617)) (node (node (lf 2886000675) (lf 126456722931776) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 69825498701903) (lf 2105473)) (node (lf 97318121824421) (lf 106115691389089) (lf 61029942616103) (lf 3195163))) (node (node (node (lf 100615582834835) (lf 3539301) (lf 100615582834835) (lf 100615582834835)) (lf 11879686313) (lf 129207314784459) (lf 16980484325)) (node (node (lf 14832345237) (lf 1376296) (lf 14832345237) (lf 14832345237)) (lf 136901614297241) (lf 14899789974) (lf 2072757)) (node (node (lf 10773132750418941878306) (lf 1884262) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1564735) (lf 14967070879) (lf 141304358969537)) (node (lf 102815948431523) (lf 4765294659) (lf 66527500755045) (lf 3522857)))) (node (node (node (node (lf 13423018121) (lf 3391803) (lf 13423018121) (lf 13423018121)) (lf 11879686315) (lf 125358017388738) (lf 15638241481)) (node (node (lf 88520954912905) (lf 3473779) (lf 88520954912905) (lf 88520954912905)) (lf 12148056213) (lf 14027432133) (lf 17114718439)) (node (node (lf 12819095703) (lf 139650057355316) (lf 12819095703) (lf 12819095703)) (lf 94905178124557991190806554) (lf 999920078253801626) (lf 2072701)) (node (node (lf 56628540137507) (lf 138553766936676) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372719) (lf 1013431976714698912) (lf 3449251))) (node (node (node (lf 1204243) (lf 3342661) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 1035941177416278210) (lf 109412288176133265261609002)) (node (node (lf 102815008792731) (lf 3506557) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558581) (lf 14027448523) (lf 17248936169)) (node (node (lf 106113677893785) (lf 119859250413626) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 139103053766861) (lf 14093889002893577404478)) (node (lf 1035923583082487970) (lf 9371810785588483047582) (lf 13134568226422340206660) (lf 3244303))) (node (node (node (lf 86321931657363) (lf 3277149) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 1044945627757707400) (lf 68726792478797)) (node (node (lf 6241394717) (lf 119856968712216) (lf 6241394717) (lf 6241394717)) (lf 35737953443865) (lf 14027432137) (lf 1153052362329948336)) (node (node (lf 87650737709102135901454371) (lf 139650862661696) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 12913153249393756454942) (lf 70927023808609)) (node (lf 6789194545579406164104) (lf 106115557171361) (lf 13208364209916567371814) (lf 3277089))) (node (node (node (lf 12282175639) (lf 3457383) (lf 12282175639) (lf 12282175639)) (lf 3691421747) (lf 129207314768067) (lf 16980484269)) (node (node (lf 2214846491) (lf 126455112319016) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 8120770585) (lf 8658034745)) (node (node (lf 99517413499043) (lf 2080894) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211759) (lf 17114587295) (lf 17249050873)) (node (lf 129204361715875) (lf 13356277955) (lf 66527500754985) (lf 3309867))))) (node (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (lf 1053944579064430763) (lf 55530236715075) (lf 66527500509225)) (node (node (lf 1253401) (lf 3457387) (lf 1253401) (lf 1253401)) (lf 3691405347) (lf 5167996997) (lf 61030076833839)) (node (node (lf 6375596059) (lf 100067638165556) (lf 6375596059) (lf 6375596059)) (lf 9150449853405433594024) (lf 51133398278171) (lf 140754200363192)) (node (node (lf 125906229502117) (lf 138553095848026) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705591) (lf 6510321745) (lf 17249018049))) (node (node (node (lf 147339658756124) (lf 3162431) (lf 147339658756124) (lf 147339658756124)) (lf 12685025453) (lf 1468216364308684866) (lf 15638012073)) (node (node (lf 828750302635278484) (lf 3449251) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437260579666835947558) (lf 15906611405) (lf 140203773485287)) (node (node (lf 35736342749209) (lf 119858981978166) (lf 35736342749209) (lf 35736342749209)) (lf 104466222637226) (lf 53332555817037) (lf 14020088513050138345532)) (node (node (lf 96218610196643) (lf 139653412798566) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 6913040483) (lf 3211529))) (node (node (node (lf 1812127763) (lf 3457357) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 128106595147973) (lf 131407411765419)) (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558553) (lf 14966972619) (lf 17248919785)) (node (node (lf 1008894837821505688) (lf 136351925076026) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311917) (lf 1135030266232520860) (lf 141304358756543)) (node (lf 26940786663461) (lf 96718788228421268288241696) (lf 15638241445) (lf 3195157))) (node (node (node (lf 98966516703378) (lf 3195235) (lf 98966516703378) (lf 98966516703378)) (lf 1369129474381430828) (lf 58829979639883) (lf 13429788191944845393964)) (node (node (lf 10537361557) (lf 138548666662936) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 6107586579) (lf 811059)) (node (node (lf 1351717) (lf 128656283091016) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 15101321423) (lf 70926889394241)) (node (lf 1400875) (lf 141300197630113) (lf 131407143297191) (lf 3162407)))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 112713432342723) (lf 16712016103)) (node (node (lf 1677893641) (lf 3285391) (lf 1677893641) (lf 1677893641)) (lf 11363464596172608782356) (lf 7315497029) (lf 69826438291503)) (node (node (lf 10805829787) (lf 1474612) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 104576584825608357357895706) (lf 8389615675)) (node (node (lf 1026919682631049378) (lf 128657893703776) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823216672799) (lf 141302345490653) (lf 3162371))) (node (node (node (lf 13691617436) (lf 3375425) (lf 13691617436) (lf 13691617436)) (lf 15906349229) (lf 127007083520195) (lf 61030211084363)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (lf 105015777091735) (lf 7449747535) (lf 140203773485231)) (node (node (lf 53330676293657) (lf 128655075131446) (lf 53330676293657) (lf 53330676293657)) (lf 104466155389082) (lf 68725718605853) (lf 16980484317)) (node (node (lf 127005338443943) (lf 138555109113976) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 7181492323) (lf 3195149))) (node (node (node (lf 10403094675) (lf 3227987) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 128107132035269) (lf 1071986469458493610)) (node (node (lf 837756402579759250) (lf 92369177608216) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136281) (lf 16040845519) (lf 17248919729)) (node (node (lf 2617548835) (lf 1572928) (lf 2617548835) (lf 2617548835)) (lf 95507501207548606221221916) (lf 53332690034767) (lf 140754602934462)) (node (lf 89464347826474012186542088) (lf 106115691421857) (lf 1062977070777794724) (lf 3227927))) (node (node (node (lf 30238650343447) (lf 3391845) (lf 30238650343447) (lf 30238650343447)) (lf 11879702697) (lf 129206509478091) (lf 15906726061)) (node (node (lf 12684894365) (lf 102265856147496) (lf 12684894365) (lf 12684894365)) (lf 136902151184567) (lf 1818774) (lf 2040037)) (node (node (lf 55528357437477) (lf 1785946) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 140202833862815) (lf 141304359002305)) (node (lf 10994736874783114616866) (lf 9445602264933595480224) (lf 127558852591782) (lf 3375401)))) (node (node (node (node (lf 145140366901257) (lf 3473719) (lf 145140366901257) (lf 145140366901257)) (lf 4094009381) (lf 112163609419970) (lf 136904835915945)) (node (node (lf 88520954929289) (lf 3359091) (lf 88520954929289) (lf 88520954929289)) (lf 103916265447589) (lf 13758980293) (lf 17114718443)) (node (node (lf 10671579287) (lf 128654940913716) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665770) (lf 121510733373595) (lf 8255266907)) (node (node (lf 56627600613411) (lf 126459138850916) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 141302345490593) (lf 3227907))) (node (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 13893165251) (lf 61030076801067)) (node (node (lf 10404224882845128286226) (lf 3416479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101167352037526) (lf 7449731143) (lf 17248936173)) (node (node (lf 106113677910169) (lf 105565599039546) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 123709890977997) (lf 70927023726655)) (node (lf 127005875298467) (lf 9371810785588751548590) (lf 1876069) (lf 3326221))) (node (node (node (lf 29138736029715) (lf 3359067) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 1044949476249747652) (lf 68726792478821)) (node (node (lf 1946378261) (lf 105563317338136) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 14027448521) (lf 1153052362330144976)) (node (node (lf 3422871587) (lf 128655746220096) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 69825498701855) (lf 70927023841401)) (node (lf 101716168335525) (lf 141300197744825) (lf 61029808365607) (lf 3244315))) (node (node (node (lf 10268893331) (lf 3359079) (lf 10268893331) (lf 10268893331)) (lf 12953460909) (lf 120410416439491) (lf 15906676941)) (node (node (lf 14832607389) (lf 119858042454056) (lf 14832607389) (lf 14832607389)) (lf 106115288703145) (lf 8120967241) (lf 1876149)) (node (node (lf 10773348923201055662114) (lf 1917034) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356244535) (lf 140202699612367) (lf 17249067233)) (node (lf 129204227498147) (lf 5033730115) (lf 57731273498697) (lf 3162411)))) (node (node (node (node (lf 13423149193) (lf 3440955) (lf 13423149193) (lf 13423149193)) (lf 11611234469) (lf 125358017413317) (lf 15638241449)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163456660) (lf 14832771277) (lf 16040911055)) (node (node (lf 14966579351) (lf 102266795671606) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 122060556427418) (lf 68726792364093)) (node (node (lf 56628540203047) (lf 139653278580836) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372703) (lf 1153045214564941984) (lf 3482023))) (node (node (node (lf 1543675923) (lf 3211591) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 1646665) (lf 109412288167125515646877738)) (node (node (lf 120407194837147) (lf 3539325) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 14027448519) (lf 16040927441)) (node (node (lf 123705863938201) (lf 123157785346106) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 139103053766813) (lf 14093889002893577273406)) (node (lf 1035927981128999074) (lf 9371806279240076607646) (lf 13134568226422340206628) (lf 3260687))) (node (node (node (lf 99516071190675) (lf 3318163) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 1044949476249747592) (lf 68726792478765)) (node (node (lf 4093878293) (lf 123155503644696) (lf 4093878293) (lf 4093878293)) (lf 66524816023593) (lf 15101206733) (lf 1153052362061512880)) (node (node (lf 11208532131) (lf 1638472) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 15101321435) (lf 70927023808577)) (node (lf 8560118009301034123428) (lf 141300197728441) (lf 13208337187768711561254) (lf 3359011))) (node (node (node (lf 10671546515) (lf 3539303) (lf 10671546515) (lf 10671546515)) (lf 3959857203) (lf 981897982156300482) (lf 9298226494919463764140)) (node (node (lf 4228128799) (lf 128654135607336) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 189122443018264) (lf 1693423836756508728)) (node (node (lf 125905692565667) (lf 123159932829786) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211743) (lf 9371954918371161129118) (lf 17249050849)) (node (lf 129205167055019) (lf 13624713411) (lf 57731273269289) (lf 3178801))))) (node (node (node (node (node (lf 548899) (lf 3391797) (lf 548899) (lf 548899)) (lf 1417261) (lf 55530505183301) (lf 15638257893)) (node (node (lf 18143619768341) (lf 3195245) (lf 18143619768341) (lf 18143619768341)) (lf 3691405331) (lf 6241755211) (lf 69826438324303)) (node (node (lf 4228112407) (lf 102266661453876) (lf 4228112407) (lf 4228112407)) (lf 9150418326558640242840) (lf 52232909905947) (lf 8523849851)) (node (node (lf 810742502202319010) (lf 139652607492186) (lf 810742502202319010) (lf 810742502202319010)) (lf 69823216705583) (lf 6510321697) (lf 141303956119745))) (node (node (node (lf 1417373) (lf 3277119) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 1468229558448218178) (lf 136904835670185)) (node (node (lf 828746454143238280) (lf 3473785) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437260579666835947542) (lf 8707854109071898132676) (lf 131407411994831)) (node (node (lf 53330676293663) (lf 123157516910646) (lf 53330676293663) (lf 53330676293663)) (lf 104466222637210) (lf 68725987057755) (lf 17249050861)) (node (node (lf 100616656707747) (lf 136355146301546) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 7181475939) (lf 3227913))) (node (node (node (lf 5570224147) (lf 3490127) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 128107132035271) (lf 130857723322570)) (node (node (lf 120407194820755) (lf 3473791) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023607) (lf 16040714443) (lf 15906709713)) (node (node (lf 1008911880453079196) (lf 138550948364346) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723839311901) (lf 1135028616763637916) (lf 140203773386943)) (node (lf 31338833174565) (lf 96718788228421268019740704) (lf 128108474179749) (lf 3227925))) (node (node (node (lf 98966516727957) (lf 3309923) (lf 98966516727957) (lf 98966516727957)) (lf 106114751783085) (lf 12175256455500821782594) (lf 15906726117)) (node (node (lf 12684861595) (lf 139648178307096) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 1522266157645053970) (lf 679987)) (node (node (lf 29139809902627) (lf 136352864600136) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472861) (lf 17114603743) (lf 70926620958785)) (node (lf 58827831894059) (lf 7121298999747529801888) (lf 130857454854342) (lf 3211559)))) (node (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 125907571876035) (lf 15638257865)) (node (node (lf 3825410069) (lf 3309935) (lf 3825410069) (lf 3825410069)) (lf 11363446580124630417428) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 10805829783) (lf 123157382692916) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 104576584825607806998102042) (lf 8523833451)) (node (node (lf 1026919682631073957) (lf 136354475212896) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 96111964126363120197550110) (lf 123710025212065) (lf 3187075))) (node (node (node (lf 385055) (lf 3408193) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 13893181639) (lf 61030211084331)) (node (node (lf 50031738724379) (lf 3219847) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 5302214727) (lf 140203773452495)) (node (node (lf 10625612834976808796184) (lf 136351656640566) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1548349) (lf 68725987057741) (lf 16980484285)) (node (node (lf 127005875314855) (lf 139654620758136) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 6913024067) (lf 3244301))) (node (node (node (lf 10403111059) (lf 3277139) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 114912455598217) (lf 129758144315562)) (node (node (lf 981871590655615122) (lf 98966247473176) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 8781650092566125297862) (lf 17248886993)) (node (node (lf 2885984291) (lf 123158187999296) (lf 2885984291) (lf 2885984291)) (lf 95509714830349899919622172) (lf 69825498701915) (lf 1153061708313116862)) (node (lf 89464347826477860678582280) (lf 141300197744829) (lf 1892455) (lf 3277079))) (node (node (node (lf 1252017190694215698) (lf 3424613) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12953460911) (lf 120410282221763) (lf 139104127639757)) (node (node (lf 14832378013) (lf 105564391079976) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 1622166) (lf 2039989)) (node (node (lf 55528894308389) (lf 1835104) (lf 55528894308389) (lf 55528894308389)) (lf 9298010295745849426076) (lf 14967070927) (lf 17249067257)) (node (lf 102816082665643) (lf 9445602264933327044768) (lf 130857387475110) (lf 3408169)))) (node (node (node (node (lf 110512261243017) (lf 3522871) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 1026932878649893058) (lf 128108608430249)) (node (node (lf 101715631349911) (lf 3391859) (lf 101715631349911) (lf 101715631349911)) (lf 12685090997) (lf 14832738507) (lf 16040943823)) (node (node (lf 12819095707) (lf 136351522422836) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665754) (lf 122610245001371) (lf 8255266875)) (node (node (lf 56628003282983) (lf 128658162139236) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405471) (lf 123709890896033) (lf 3260675))) (node (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 15503777987) (lf 58830516477995)) (node (node (lf 10404368998033204142098) (lf 3441021) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 7449862223) (lf 16040960209)) (node (node (lf 123705863954585) (lf 109963645616186) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 139103322218715) (lf 69826438225983)) (node (lf 127005875364007) (lf 9371810785588751548574) (lf 59930430972003) (lf 3162383))) (node (node (node (lf 29139004497941) (lf 3391835) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 936859236700815496) (lf 59930565189709)) (node (node (lf 6241361947) (lf 109961363914776) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 15101206735) (lf 1153052362330144944)) (node (node (lf 6644097059) (lf 136352327729216) (lf 6644097059) (lf 6644097059)) (lf 139101174472891) (lf 69825364451407) (lf 70927023841377)) (node (lf 97318121824393) (lf 141300197744801) (lf 61029808136231) (lf 3277083))) (node (node (node (lf 100615985504407) (lf 3408231) (lf 100615985504407) (lf 100615985504407)) (lf 12953460905) (lf 129206509461699) (lf 15906676909)) (node (node (lf 8117414157133615939732) (lf 123156577386536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 6510157849) (lf 138555109966004)) (node (node (lf 95119098552483) (lf 2031736) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 140202699612319) (lf 17249067201)) (node (lf 129205167038635) (lf 5033746499) (lf 57731273498665) (lf 3195179)))) (node (node (node (node (lf 368669) (lf 3522875) (lf 368669) (lf 368669)) (lf 12684992683) (lf 1630279) (lf 128108474212521)) (node (node (lf 101715631349897) (lf 3375481) (lf 101715631349897) (lf 101715631349897)) (lf 1499191) (lf 15906513101) (lf 16040911023)) (node (node (lf 14966841503) (lf 105565330604086) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 120960977551514) (lf 14020102025499227553884)) (node (node (lf 10846928735012546469922) (lf 128658296356966) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 140200686117047) (lf 9445746397716005126304) (lf 3547567))) (node (node (node (lf 1812111379) (lf 3227975) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 4899512329) (lf 109412288176132714901618730)) (node (node (lf 102814874558611) (lf 3359103) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 14966989007) (lf 16040927409)) (node (node (lf 123708011454621) (lf 125356808634426) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 139103322218701) (lf 14093889002892771967038)) (node (lf 1035927981531660455) (lf 1581121) (lf 13134550210374361710628) (lf 3293455))) (node (node (node (lf 99516339626131) (lf 3342687) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 1044949476249731208) (lf 68726792429645)) (node (node (lf 6241361941) (lf 125354526933016) (lf 6241361941) (lf 6241361941)) (lf 66524816023577) (lf 15101206729) (lf 1153051262549885104)) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 123710025195727) (lf 70927023611969)) (node (lf 8560118005452542083208) (lf 106115557105825) (lf 13208364209916567142438) (lf 3522851))) (node (node (node (lf 12282159251) (lf 3359083) (lf 12282159251) (lf 12282159251)) (lf 3557187619) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 6375612447) (lf 136350717116456) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 1794139) (lf 17249018089)) (node (node (lf 125906229436579) (lf 125358956118106) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956087) (lf 1843297) (lf 17249050817)) (node (lf 129205167022243) (lf 13624729795) (lf 66527500738633) (lf 3211569))))) (node (node (node (node (node (lf 141841429446674) (lf 3424565) (lf 141841429446674) (lf 141841429446674)) (lf 3020251173) (lf 1459208065542299714) (lf 128108608659657)) (node (node (lf 13745439023113) (lf 3309933) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 7315497035) (lf 69826438324271)) (node (node (lf 6375596055) (lf 105565196386356) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433495704) (lf 104576584825608357357961290) (lf 8389615723)) (node (node (lf 1026915284316102818) (lf 125359358771296) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823216705567) (lf 106390194929471084095471648) (lf 17248821441))) (node (node (node (lf 1679517) (lf 3309887) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 113812943986883) (lf 9150634525732254580904)) (node (node (lf 828750302635278472) (lf 3506553) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437233557518980268054) (lf 1695823) (lf 131407411994799)) (node (node (lf 35736342732825) (lf 125356540198966) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844155546) (lf 53332555816989) (lf 17249050845)) (node (node (lf 127004935774371) (lf 138554169589866) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866551) (lf 6778806339) (lf 3293449))) (node (node (node (lf 5570256915) (lf 3178833) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 114912455614601) (lf 130857723322538)) (node (node (lf 120409073901723) (lf 3506559) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 14966972615) (lf 15906709681)) (node (node (lf 1008911880453079192) (lf 139650460008506) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723570810925) (lf 1135030266232406172) (lf 140754603065566)) (node (lf 89462576903014139050622984) (lf 96718788228420168508112928) (lf 15906676933) (lf 3277077))) (node (node (node (lf 1237015) (lf 3342691) (lf 1237015) (lf 1237015)) (lf 11879702701) (lf 113813212455107) (lf 16980484331)) (node (node (lf 14832345243) (lf 98967321215016) (lf 14832345243) (lf 14832345243)) (lf 106115288719529) (lf 14966907031) (lf 1666398938913718322)) (node (node (lf 55528894275619) (lf 138551887888456) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 15101321375) (lf 17249067261)) (node (lf 58827831861283) (lf 9445602264933595545776) (lf 130857454854310) (lf 3227943)))) (node (node (node (node (lf 13020446866) (lf 3408183) (lf 13020446866) (lf 13020446866)) (lf 4094042157) (lf 125907840311491) (lf 15638257833)) (node (node (lf 88520954929301) (lf 3342703) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 100344827939109294114947140) (lf 13503584176538449985582)) (node (node (lf 12819112095) (lf 125356405981236) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 122610379350219) (lf 8523833435)) (node (node (lf 1368103) (lf 138553498501216) (lf 1368103) (lf 1368103)) (lf 96114251522628260181950494) (lf 141302345490641) (lf 3195139))) (node (node (node (lf 148439304618014) (lf 3440961) (lf 148439304618014) (lf 148439304618014)) (lf 1433647) (lf 127007486189767) (lf 59930565173323)) (node (node (lf 50031738740763) (lf 3375485) (lf 50031738740763) (lf 50031738740763)) (lf 104465954168998) (lf 7449731147) (lf 140203773452463)) (node (node (lf 10625756950164884652056) (lf 138550679928886) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35738222026805) (lf 68725987057693) (lf 1153060608667254972)) (node (node (lf 100617059360931) (lf 139654889193596) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833759) (lf 6913024035) (lf 3260685))) (node (node (node (lf 84672462880915) (lf 3178841) (lf 84672462880915) (lf 84672462880915)) (lf 12819226795) (lf 128106595131529) (lf 130857655943338)) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 53331750412365) (lf 17248886961)) (node (node (lf 6644080675) (lf 125357211287616) (lf 6644080675) (lf 6644080675)) (lf 106115557187765) (lf 53332690034719) (lf 140203706269886)) (node (lf 89464347826477860678565896) (lf 106115691389105) (lf 61029942616163) (lf 3162395))) (node (node (node (lf 87421443301523) (lf 3457381) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766697) (lf 129206375243971) (lf 139104127639725)) (node (node (lf 12684861589) (lf 109962437656616) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 14899789974) (lf 2072805)) (node (node (lf 55528894341157) (lf 1867876) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808193998979228) (lf 17114587355) (lf 141304358969569)) (node (lf 129204361732267) (lf 9445602263833815416992) (lf 1908841) (lf 3457321)))) (node (node (node (node (lf 11275534473) (lf 3359035) (lf 11275534473) (lf 11275534473)) (lf 7315365933) (lf 125357748953282) (lf 16712016101)) (node (node (lf 101715094462601) (lf 3424627) (lf 101715094462601) (lf 101715094462601)) (lf 12685058197) (lf 15906480331) (lf 16040943791)) (node (node (lf 14966579355) (lf 138550545711156) (lf 14966579355) (lf 14966579355)) (lf 94905178115550791936065562) (lf 122060556427466) (lf 8255135803)) (node (node (lf 56628540153895) (lf 136354743648356) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117051) (lf 1153045214564942032) (lf 3350935))) (node (node (node (lf 13825851550) (lf 3195205) (lf 13825851550) (lf 13825851550)) (lf 7449485359) (lf 15503843527) (lf 109412288176133265261609034)) (node (node (lf 87421711769747) (lf 3473789) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 100949364644900102929465414) (lf 16040960177)) (node (node (lf 123708011454623) (lf 1523770) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 123709890977949) (lf 14093889002893577404510)) (node (lf 819750800968704162) (lf 9371810785588751483038) (lf 59930162520101) (lf 3211535))) (node (node (node (lf 1243008891927830546) (lf 3440987) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 16040583343) (lf 8560226109437932765320) (lf 59930565189677)) (node (node (lf 2214830101) (lf 1245208) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 123709085556937) (lf 1071986469257216176)) (node (node (lf 6644129827) (lf 138551351017536) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 69825364451359) (lf 70927023841345)) (node (lf 101716705222821) (lf 106115557171377) (lf 13208364209916567371846) (lf 3211553))) (node (node (node (lf 10671562903) (lf 3424615) (lf 10671562903) (lf 10671562903)) (lf 864788446912544936) (lf 129207314800843) (lf 16980484301)) (node (node (lf 1302559) (lf 125355600674856) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 8120967193) (lf 2039929)) (node (node (lf 99517145063587) (lf 2064508) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 17114587343) (lf 141304358772929)) (node (lf 102816082649251) (lf 5570617411) (lf 66527500755017) (lf 3260715)))) (node (node (node (node (lf 630813) (lf 3178813) (lf 630813) (lf 630813)) (lf 15906218155) (lf 56629748359235) (lf 16712016073)) (node (node (lf 6789122479188201341064) (lf 3408249) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680295) (lf 14832738501) (lf 17114718415)) (node (node (lf 8191210140627843104918) (lf 109963377180726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 122060489179290) (lf 14020102025499227553852)) (node (node (lf 10847144907794660253730) (lf 136354877866086) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 140200686117039) (lf 1153045214564843680) (lf 3383707))) (node (node (node (lf 3422724115) (lf 3162443) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 7047028745) (lf 131407546245323)) (node (node (lf 120407060603027) (lf 3383707) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136309) (lf 16040730831) (lf 17248936145)) (node (node (lf 123708011454617) (lf 126456320278586) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977629) (lf 139103322218653) (lf 141304358887647)) (node (lf 1035927981531652258) (lf 35738356260913) (lf 15906709733) (lf 3326223))) (node (node (node (lf 99516339658901) (lf 3490145) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 1663051) (lf 68726792429613)) (node (node (lf 6241624093) (lf 126454038577176) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 1008921229322191048) (lf 1007667)) (node (node (lf 11476983971) (lf 125357748158536) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 140202833862875) (lf 70926889590881)) (node (lf 8560118009301034123400) (lf 141300197728433) (lf 13208364209366475784230) (lf 3178789))) (node (node (node (lf 12282224791) (lf 3391851) (lf 12282224791) (lf 12282224791)) (lf 3557187603) (lf 1053962173398221003) (lf 69826438324327)) (node (node (lf 2080595991) (lf 138549740404776) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 52233044189267) (lf 17249018041)) (node (node (lf 99517413531813) (lf 128657491050586) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956079) (lf 6510338141) (lf 141304224555201)) (node (lf 837765199746654370) (lf 111063963566275) (lf 66527500738601) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b40ef4a4b86ca292a56fc69d0362179a56ec2e7055d2b6e09e853f0b352b663a3874b074228a2555c43715552b5e251802b0a7e19ea56ac49f08252b4e24f841895a31a7436d4acf959e258430088f8959f17cc2fa88ee959b043408c83ea93e314ec4f84acb898a12e436d4ac9873a1d2a563c42f0bc92b1626e85a09587158c2cb4ac18d3a289255fc60d0bcd1efe40587bf0df52af613a83e69577137422d4ab984aa077a55bc4dd0b2d2ad63878a9c95671b7412586d29563068c0ee4aaf8ac62ab621684ee95571a6c2f24aa983660aca553c37d0e712a9638e8aa3948622ba550c69314312a7e1a08a3c953b0df439d4825945a21a2255c02f071a1eec4458824895312a42554a9b8862116a527c2f3149d1efe3ce88a88f2f00bc3cb87be95330cdc18a4a978d121cda54ac27905192a4e20e84f09523032419546738ce600aa3f8c79d0fe12a3e5218868951b2a243904a8b8ce61b724ebc67713ad2a264e18806950f0e441584a85835a179a541c3a706492a062bb86ad0e8d29fe21885e4903f094c01b44ab89561cda1a6c81f069929f6459880494f7156c275486b916621aa53cc9d90fd529de21884ee8bbf19fc2ef47998f3222823e7c8ab0f9d29d639d84b50e7129ce01780b50f6e1f4645687d094e315a450747ef86621c823cdc79b0fdd29be3738803117e224a536c56d14d711dc28f4a698d321d22533c43509e1299613a83ec94c71c84530c89f14bf22cc4584a5d8ace13aa52dc39713a129663ac854d0e75295e17082b094ab13742cf4a538aca13aa528c57109e1293e13a83ee949b1e744054a4b86c600aa524c89f116620141464a4790de2022522c89d148722fc45e4a41945a227251fc56f09e128f62928720884310842eb47e791361f9a51dc313102f1e7c40b4a39886213b251bc41d09d928d62b3859e946710c42f5483d913620f2502ca0510091fde3ea888b0fed28c613d8337051128be3a986fa945b22fc4394a2b8b4616ea415c279117a230c3cf8799100620ac408828b078602141524a298992286a513c1fd0c9d289634d803694471a443274a218ea61ce250fc5a50ca618da50ec8af10fb22fc43e4a1b84ae00da50cc76d0e8d285e1a087570e3d27262d2863c8e4b1c944c587070e1a263c4c889c9140e1c944c5871312f61c344c889fd075227243838a03131d2726392898b0e1a26444e4871312f61a844fe49c993921c944c5870d13221c4c4bd8a171426131428b4a178e4a262c38689910e0e28444c74a1583da0c9a509c3ab075200da508c7670e952726392898b0e0e263c389897b0a7214ec015835b14220c8c19281ed018e272401b4a118e4a262c389897b0e1a26441d583a9006e27f4383898f0e1a2644507c767141b1a7c3a34a0b90d62816459889e9027204c500c89110f127fe0cc819b138f271c00349eb81720c92392c725140a26424f1c3ab0af21d3a392c9ff131e1c944f181fb03fa07d438789eb12f611e423b8471001e00dc01580c90a762802504c051051928164ff898f13c61c9432181fb140a0eac01b84c3140f1d9c3a34a0593c61c944ff898f0c86280e3b3874893ff1c944f181fb03fa07d43828709132225ec23c847708e2003c01b802b13fe03241d580f306492806192811d0a3527fe39289e303f607f43828709132225ec23c89fd001e27ee064851a93e70e54192486f8f3621ba4f3c19705451c964f181fb03ea1c944f389910e0a1c3c4c7897b018e030401b866d0056191429c84cb0a2d279e39289e303f607d44f9898f0e1225ec06380c113fa279c015851713eb128c32249f38e4a278c19089f88e4b27d44f9851f12f61c3c3848991131e0c941d589e70e8e1c9432249f393ea278c0fd81f513e625ec38787091322263c4fd86670c8927ee3a2832493e714744fe89910e0a263c4f9853b005527d64f181fb063e27d44c889fb131e1c244bd851f13fb15d42b9803693f727d44c889e3063627e63b386930e9127d64f1831f03ea1c14387898f12f60d7401589f38a7214724f8c5390055278e4f1832913e226444fa89e70c9e191c4f189f3131e1c244bd8477006e27de1d4832a93eb27c44c889e307560caa4f9c35d0cd927c64f18705131e27c419489eb8e0a263c1ae89ea93e31934336835d0651278e4f880e513c6031c4f789e713221c144f5898f0cda19324f7c6470c9e08ac24b802a93c727c4072897b13de1c244f149f193ea031c060832313e2191c327866d08ee263c01b870513e527d64bd8709131e0c8c4f886670c8d27ce1d4899093e3045412b80370d5213144c8864d0e0a1c3c4c7897b018219b24f7c97b0e1e26444f6c6930c8d27ae382870f131e25ec1ad89e988e200aa4f3c6ab0d5200da4f2c7b70f23008c3c887aa93c719b44c7478b8f16001a4f0c4790c99277e00380230f1622ac3d449dd8546276e44e89d9917e20324eac9d50f69275e33c802a93ab22ac423466d8cde19b401549d38ae6145a4e8c34f0649273e1c18738939b0d0438f49cb886213a24e4c70d0e2626444bd85731392131428f851706421c9c3a549c98e8e1d3c39383210a35271e017878f115a1eda4e2c7b7005d270e3cc88b493830fec32249bf85da029a4dec41d0bb526ee03c84ec93730b4448e49b7923a26d616d88e8936726c448e82d1120526c615f82c5120d) (q (ReplayFast.packedGroup 6 0x275c09e83ea976f194437d889f114a22844598891114622c443c88c3176e0cb41aa897717771c1438f4bb787d62edc09e85d70ce62ee62d1896e976f10745db88730e6d2ede3878bb592d6156c2744bb3853e0bf44ba82fb11ae19f413a862317122d0a3c7c78f000d2e965d283ea93d719f433f89730cca191c0fa86d703f61364269802b13d600da5c3c29f05fa25d417d8b86976307ec1914a0987ce28240f04837915a20da5d7c04b01c6018a5d6c15d03152eae00a809e9753057c1914ba7802a029a5d0c7090a4a1c725c5c06709d92ae61f383ed06a618960888142853f0a7c4b8843109da0a7c4b88615086217ac2f284e903562e2a1f1c615086200540ef845b035613b42748077097a00da14fcb8f12420a7c312861d0de61bac485897504f20afc1f18ab912f22e1437d889f116622c44028ba115792e8e0cc85af0bb12e5630e801502722e5422e4ba1865a0d541a98351051225dc01581630e0a104438f86510b952ae63a4874b174615dc00a8b5d04d22ae21f1c61d0de6242c5c7892104f21bac4ba82bf0ea21bec44f88b3100a2e1c00a80a5014e01441f1828d02c60782312cb8f1242189446b8ba1172625d41658ba312f22e1437d889f04ea188c45983e711622b9e196835506a60d444bb802b0e0a1364573871e974b2e5c1924ba38e921d2c26585790aca2d7413483e707da0d4c0a14ba18c4a1e0c5c38974973f19fc39b49d589a227540174b3f83fa0c8a406c325172e0f92324c42909d9189614f8015174200540538b8f0b9a0f8c1f0862303be07840ad81bf049a0c8a14fcb8f1242019c14f861d0de6242c13c862512f21bac4ba8649057e2e1437d889f113a22cc45f8805101a0a9c0c7827507ce076c504c32d02c60a22324c6eb12ea2e3c4908067170e1d44379890b0c3a00543758975057e1bec13c889f113a22cc45f8805101a0a9c0c781df03ba0f8c0b18a090151189630e87750e921d2c2bc85650aee2d74134825507ce0fb40ef83530126050a14fc067171e24844b785a30c4a25d45cf8979170a19245d188d705961bec44f88b311622cfc4bb870504ea188c14f83e7021a0cb41a9871f0286194426e86dc967f0d541f48b3f021a02025d1c649002a2e8613a862307ce07840ef834f06a2056c0c546498c4a25d43248b8791ae1e1c5a1c4f712d90a7e3118275170a2e3c49086fb113a22fc40688a11146230c452889110f2227c459880511622e1c1f2867d065a0d3c2ec8b431216063c14f828902c6076a439c54909d119264b78b9f12f22e3c2d185cd002a01cc13a862303c2077c0b1818f02b6003c0df8429049a095422c845b08020dac36485bd0c9221a44b988bf0cfe21cc2ec4b9f8eea2e763a4874b0aee1a845ae4b9b8ade1d3a5ccc4dd027a2e0a5cbc10b01c2050a5cac41100552e3e1738b8f12ea1e0c5c8c6210e0518963128b90972718943814b918f061c0a5c7c2e7055e06940d48a8700f201fc03e88d7006e003c27b843312da158c2744b8d88ea0ffa5c5c4cb023600da5c4c78709ba1b6a5c3c3ed07ca1df4196835306a225dc38f802b0ca2136436b4b858ea21d4c4bb827506aa0f9a5c1c6730db919d6195832301ca27ba339c6750ce52e0616882bf12960e444904b7f835a0aba5bec28107060c525bdc9cf0e722de61bb891c876b06cc15a43b3876a00c41d94b7784a20802502ca0505112dd629e853f00550f361ed83cd055d0d9e013802906cd2dce08e83b696e317c437d8a410bb52dbe1cd807505612db624e84de96d71d8c5964b6985822d9e14083730545225644a86e696cb04642754b638d420ea43a44b618d421b6a5afc27b04f2246a5aec037142615e43a54b5982da2d645894b5b8b4616944ce47b591561ed25acca4705112d5e1fd847c96ab09ec1444b5390260a8a5a8c7070ca61c725a7c7050e392d3634885e490db228c4364b4986fa09e459682b916912d2e2d5867f161d2d2645a8811054920564198814968f107403384f095fb002c0268afc968b1c3439c4b2f91662cba5a1c2a516831b7c39c4b3f809a0c9259ec6990e8d2cee522873696732cac39d4b37883a13a258fcb1f09d52cd658687369667069c2f34b3194c21bea597c8b10e392cb61a087209657291437d4b298ef6167a593c3770e712c9630c86dc964716942dd47b98f7200ba564c67d0db11dae3b58ac890bf218442f4b218016032457e4a1d943a18e258fc06705492c7638583370e411fbe38587ee9637057c1004aef8b462bba58ccaa30e412c5e5518736946f019c51b4b1584f20a22582c41d16092c4e0b68a2a962305b42de4b0f832e1762408c8a310212c364618877914621da585c07905d2029a584c079014d2c1e0b68290960b19f42eb4b03941616ea580c1b30bd92bfe0d985ea95fb11f428f483191920f0c3cec79d10612bee33f85d695f30a041524af78e46270e4e1886c95eb19fc2ec4af385c20fba578c7070ca61c7a577c1970bb51e3e456878e93cb27940174aed84f20a92575c63d0c72121c2324aa78e1a19fc553437b824a0dec1e24ae9865e0f0a3d4c2d104f60cbc144478d8f52008a3c5c78d0f152b9e32886dc95cb0d043b0872095c700bc34687bd10b6223241fc8ab107d0dae1fd849308310da61b5802506d11e7e3828721115e1e7c45e89ce9517136c5454ae185ce) (ReplayFast.packedGroup 6 0x22c453b86fb1142228c46187390e0a1edc4bb4a778bde17c4441867312dd28960c0839112422e04165890b11ae0d3c09f8a4e916319f433f86d9141225ca406c353027a0fba1efc3df05fa0bec5ee897487bf0f7c4bb86e911610f7e0c08393072a00dc40683de93d704e41f743df92ea15f41ef48b192ea15f40c08393072a0f7c01b480d83020e5c4bc870504ea0f8c1c98395006e0dc4375862115961bb44068739118222cc45888830ca21c74290852512d6145c45ec4cb097a1b6a441c6d5097e1b72406c27503020e4c1ca8037159625c41cb8979072219f433f86d512e619ac513818b037e076a3dbc7390e7a2d14387854912e625ac23b85350a2d113623b86a50c890f8e0c0878312ea0e4c1ca80370f0e25b41efcbdb12da25d431184d309ee10b446b829f802a116a0c0c27507be06043a8829f12de1bac4ba8a6908990a7e1ef81810ea20a7c2f783e312ea17f44ad8a69144a25e21f1c1810ea22ecc14f43df92e206041ef86eb12ea0f8c226c9790ea61bbc4bb43e383021d4437589750e921a8434f874b006e15ac4b68abd0ebe0d544bb43df87be256c0c08751053e25bc2f88bcd12e9060613a818112b61edc4ba8be3089a06044ad83df12e22b041f183ed0222043427547b787c606044ad83df12e2113414f85ef05fa0f9c1f686eb0dda0d44560810b02662e1a1f1c18112b61e0c5ea897487bf0a7c2fb85f312ea0f6e375896e830309d40c043d99122220a0c0c3df06aa25dc1a8835300560f6c3db829f0bde2f344ba880d12f21c1457384d9115e1b7445f84a1094622f40c0873707b215242cd8be112d906061f183df06a20d4c0158181053e17bc26b89ea87c70f6c1f6818107be0d4c21883e302862ae408684f0901b060434c844c87bf09d40c083db089a0fac5608acd022229da1edc80d03020f6c1ef878312ea1e1c4b683e317b920363c189750f0e25b45f08181089a2b0413a83e502662032405c0150151060614f85ef12e20604405835306a200ac5e689750be209d426c8b8312dd202e0c08971053e17bc40589750be209d44b783e707d60bec46b8b9916852af61f382fb1749202e17e8abc83032e3c4908971089a1edc14f85ef0f0625d42f887750efa1e1c359896f12f225dc4b68b9d0e0a0604196834f06a60d44485802b04f210442e581630512202c41988bb11921c842bf873683030a7c3c189750f0e25c42f8896f089a1afc13a896d053e17bc5f083e5101a00545ca818103c1113614f85ef089a2f0c4ad8bd712e22ecc4ba85fd12de09d436a86db0ce60d4c1f5813d15562db25d9c5ef17652f5e14f85ef0bee17cc4ba896f04ea1b5417e867306a60f9a5e1c27517860d441a9802b089a0a7c2f7849c979b0bf45c94bc384ea113414f85ef1799113613a878312ea11345eb4b9d857e2e72226c78312ea0a7c2f7844d06a60d440158be517852f9e14488079146201a5f2c4d90dae12844f54bc38bde25c42f884d912de19cc36b444d8f0625d4226878712da0a7c2f78be106460c941f28be7178603840d581a70dae28245f2444d8f0625d43c3896d17c20a7c4b885f112de0f944b685ef17d21b5c26c844c97d319cc09c8bdc90ff22cc43f444d87ca1b5c226818117d200aa226c1e1089a172a3dbc2750f6d2fae07083e88f6f1edc33e829f0bde2fac1a98351093a00aa5f5c7b707ce0bf417d897511ae2fac5f6c4f912b52fae14f85ef0cfa1edc5e6c3e705f62e245d247b7853e17bc13a87750f061e1c4bc897512da1edc1a9835100562f6c33e84d90dae282425089730cfe25c44f5c43108a51ede3c189750f0e25b427989ea8f571c145e88685005e1edc45687ab179a196c32c802293d7256c3c3896d0f0625d43ba897904ea19f414f85ef13d625cc33f897117c22f0c36b8be7175206ac5f2832297cf077c00a880c978709d45e181ab0bd2111c0ef49eb8cfa0a7c2f789eb17ce25c25f4c13910192f9e19181fb178527ae3ba89790f0625d413a829f0bde17c44f5896e97c30bec5eec4f711ad2f6620683fe9787179c2f28ba9085e10ac5e14b858822172a402c11706490a7e14f895b177e25d45f0880517c62e12402cbbf12ea0a7c4ad8be310092826334866b005521e60fa8322900b2f845ec8b8f12422efc4ba829f17ba25b413a83e707da0cb41a7835506a60d4409f890b12ee00ac00c8279057e1c1451784db113e229445988911162201443c871f0512282432881630c36183c36c81d912de25c433e818f0b6e17623dac7b5005d2f9610f820097c32f844bc4be385f613e446b4be197b22f744b68bdf8aca1d2a5eecbbf12ea0a7c5edc4f312b52f665df8975053e2f5e4ad8bd58f0e2f4e279896c97a314bc5e7c3490e412f3638f871d06920d1c29680229797090c12082a29793154c39d4bc780aa0d241454bc581ba0a2a5e1c03701860c923d8c02310b61ec2061c0c3001d2f06292896a977f1e0c5dec62117670bf4381449d8daa127436d4b9d8de6242a5c3c01906562eb40f0429f853e0adc17e897505f62e1c5ce8979176625c430a8275177a28963a9875912ee25b41aa8a2507d52ef637d889f116622c457383eb176e289626e8b89026e2b445124bb79686235a5d9cbb3053e0adc17e897505f62e1c13a862311ae2e744bc84f712da137436e8bbd12ee1d4c5db4bbd86aa))) (q (q (ReplayFast.packedGroup 6 0x312651c8aab14fe01dc34e8036988f18cc0f54c458c3e1c0a0d8c1b11215310e3068a7e90bb16a42d3878e836306c44b645598f2e21742ac4c4182be07fa610c80f11820a94610873a987f0bfc573cae700f213ac158856d187b0e6401b4c3b92b20dcc4984c39908621a42dd4c37886e00da61ac237048207225f1c2a517962f8c0364c338156146a3fbc0b50fee07aa618c1f30c8d2f961978125078506c60d8871112f106c65f287b7036225da5fcc11107d52fde14580d306292b3627b88e28cdf18e4243863c8c831f443fa81eb062e00f405a40d1913e22a453e88190f3a03420d8c97904f623c44ba82d50dde25bc0b685ff0f7e1bec196832f066a0ccc44f88a5113a252c4358a7d10fe1e6c521828d00a22fdc2a485530aa206c439c89cf06e20e141868921138a1ed43c887fb0c8225cc333872f0a7627c4139826307d60f9c0e482e9031e050c56682b48c83169432a8638836323c4377896f02da19f45fc8973183625c4618872f0a36145c337866d017602fc23b864108f206340078161036200da60dc16d0b462b6c3458c1a97f316943438bf897ef0b54377896f02da09ec2ff86fb113e29f41468051113a290c3df832f12960cb45fb873712e619f461886670e5d30c639589f10c8a191c289847708f208640f781f3001e00dc566804e81a309ec1bb832f01a11efe0b685ff0f7e2d525ffc8c90f3a230440c88c3100e09ec1bb832f17fd29ce11e8a7281a30a2c18a83c114ee0f0c01e80d104ba015c3e287b8985f130c55c4be592162f944b64c2b886218345a64be592f22f944508c2b0a9a25aa616c2d5181709ec6054c2b91e20b544b589771852227c44e8a7d108a290c39d87370cfa1bbc4b7816d0bfe2d545fb832d061e25cc60ac6670c8a30543974c298df617fc613c6ef12dd309603c82e90561308e03c80a29843152460fc06709d53076271879296730ddc16d8b38982b117c60a4c1b8b7a271424587909833198c0118888982f01e451c4bf782da169416a86fb113e22744358a7d148616ec5fb8b54982b14842854c1380f213aa608c4e11095271e0ca8193138d2cee59d86fa981f13cc4844c0d80f20ac2605c333181305a41444c0789c6138405789c6980b20fc3c64c038f3a2322600c38313cd2ffe145831514ee0f0c068803d01f202d402b87c50fa52ff61c182a497f718142f24bf98b76271432a879097ef1cec39b86850caa195c19a8bf5870e0e144f24bf380ae001c3e34bf18f8a1eb25f7c81505452fa613d884a97cb1c4438b898497c71f2c3dc4be18fae04b25eecbdd05b60b444734bdd91da0b544834bdb97b60b2416a890297b7239c15f88e890c30cbc4304bd78e221c3c49c4bd585020a8a5e1c98d0a4a26025dec577176715e401b4bad897a131c22d4ba586e60cc41e04b9d83fa19d25cccb9911d20b7c4674b9985960b244654b9587f614725c7c92b0ca6249a5c3c8f509e623ba5c1c25104aa05825c0c1b10bd92de60fe8a090c8d2dc6504864496b300d4261864f10b607fa5abc70b0e0e250257ac12b0b0d2bbe384870712fd25962d58af4915b2594456497d86ee0e0c48e49658e76228c5bc48d591aa25764d486531335237608b80ca91ab26a4455899a917f2d6c459c6530b7122b64998a9d123522ae2d285b891470e0c39d489b933624044d18aef1261226635c86c30c89225e3858705128d225644a889709e613e446d489792ba13dc46a4895931a238427a89649127261c27b88dc9123261c292897c911701f415848858e121c2c49c48678432191a432c027019521560ae885490c705b4518486184f60b340b6828890b7191410f864e90ab086c0c2485382d628aa414c5f516b1008e41480228fd320a43f4402f90b600ba3d3c85b0f4d1ebe44587ae8f2b222c3ca40079116001a3ddc89b0f751e4e44d879290a3226c42847e191361f823e5c89b0f951f1644d87c48f4b226c3d245b1915a16c2426c8ad1109210645688408feb22b43fa47c3915a1f0a411c8ab10451fce45587f28fc722ac3f146e791461b9a425c8b3112921164598854903322cc40c4843917e210a3d9c8bf0f6520ce45f885282b320cc0ac481d9066207225bc861096d123e448848e8dcf225c373484391261b9a3eec8990dcd16c643185b08fb7219c2d847bd90ca16c2272c84d09c91eee42584e4896f211425b448f9086123a0acc7dd02b11ece3ed8158805f1ef401747af8f7600ba011c7b300451eb63d680228f2b1ebc01140078f2a001a3c9c793000d20ae15e882a9653168c5b84aa78eb62a9a2efc5ab0bbd2c4e1808ba695cf0ba45b74adb8bea2c4a565c77f15b5273e38889ce942f1c1450b4a218e0a288250fc707143d2af610d8bac9573124c5ab4a7782560b3c1e148b181e6151c1f1c02906dd0f4623b8516830306041c98395006e0f8c1e882751582183c36d84bb0bc9203621b85ec87bf04fc2d043d183020e5c4bc8393072a00dc1ef880d05fa0f444ba87530eb225dc4b684d50ac62ca2406c3df04ea0f8c0c0839712f20e4c1ca8037116225b426a8bbd101a25d43a9897706aa275c1f786dd027e188c512cbed11ad22c63ac8755114325d43dbc6e912ed0f7e4b883e303020e4c1ca803707be25b426a8bbd12ea1edc1e885630b3d1ede512818107260e5401b84d504ea0e5c4bc8371101a) (ReplayFast.packedGroup 6 0x81c0f5481b8ab6304a0a7c14f02e518b6388881b11860c4c316873897ef04fc5fb4bfd903a22ea5fbc2e918452f863cc8a2e978b110c1fc841494e7159c537c563006d29860b681ca9477235c4edc13f05d20fa24eac13f1615248e56585351246146c09b80cb009a29ea0e7c1cf039608cc13149238a6a156c2cd48f385aa0b344aa48c78b0a0f0a3bcc52f06761c82120c2370482073211ec23d121518ce1cd8c3c8b070fec2498414847b25e4001c00312d903fe403828a8007000c478401f94be203a001c779003e000c46387830b061c44319894b12d60b345ff823d0e7603fc0e3458385a61c44319894b0b062ffc39d45b195122c722c1c2d30e2209ec2d886330b05231e1bb878312951ff6544828a8ef3007c001877912ed12de1bb873a8813304c4714157898211f2068c7fd0a2d007e4ba896d003e0b5c16a88cb17b60adc0688711081223cc0ab863288130b5425b401f91e20344388801f0c661022272ca611639007e388801f09c90346068897512ee230c3cc88f105aa30a2429c377065e29da242c509090a14323fec1170a391fce0da85ec8fd306bc15747e58bf2065c37d89db17a91ef613d87bc81a303444b647db8c0e29fa3dec33517891eae246879081a323c4388800301a21cec1bb87ab12ed1eee0f1864681a31c4400185530aa225dc4ba82d5185203443d5c77d1295000e001890a8f4f0ce438f820b062519061c38385138918d632f88528c5f0a045fe41b18922137a0aac33102560f0a001c979000623c206bcc0d1195000e06b800303620aec169863512da0c2c44b8633124623640aa8bc10c5d18d606b82d305760adc1b88921181a235a06bc8f101ae25b2280c89f113a206452183150a021cea06bc003061606c444b80d68c6714942a6862f963a173e551873a81af13944b58525163a035c45a44e592d625d4292854d163a22d44578799148628bc39b84f30bde17e433e895b14fe25c2001c00312f1133e2d185f50b79000e001896c895314c43ca8858800706c400184a911e112de15b8bdd17b60b5c57388ca89530c2c44b84a8847b09ec19b823c895312dc26782bb059a0b4c25444cf84f60cdc267892101fe08f65e888b5115e201c40b8bf681ff13f413d8337047a1cec46188c1100e204452f8819054a2c7418a80ff0a5a139211ec4fd04f608f42daca5f1841133e27e827b0b6a1cec26785b10b0516d606b88c28b632f445448bc68b0715442a9827b066e08f445a88af100e205c521828b062a0c4c39c805314e508f62a8855304f60cdc58e871f0a5a160c3c887b1138a221c11e873911862304403881909ca0c5211ec27b066e1a1c11e83130cc2206c40388628b0709ec51d458197e2015a267c8d7053a13f40d08549187e1cec5ff894a896f13f4204c97505aa102451784f709e617bc2fc88d712b631244b8440984f60cdc44f889d14be29f440c8a43163a2f4418a873b0a5a154c272400391e20c2c0d888970812000c1698377070612a6490894b187e235a247c65f07b510260d8830b112e000c16982d5056e102221fc2730db910261c1892d11c2055e1b88c0c82ab15246094003803e000c06bc80710c60f6a001c4fd103622d446180d7163a2024401857f0f360e0c1bb873709fa000c490894b05d60552001c385070e1ebc4e287d50005055654b8971025b182c3814003963a14b419b871f17a20e141c3827b0f221eac0b4820b0cbe084418b80b5008e000400188430b62173c2e981c881af22d40ab401f866e09ec0aa88b5100e0a2c45c885f115e290c1c28383070e13f44ba812d003e14bc06b84f30812161c212c4a913a9102627b81c78a9206864908c1311ad04b619b88b5100e2d540b2886304f60a2c60588b910be22bc5218817116e0e141c3812d0a5a15fc27287910f1a1cdc18b89c50fe61a140f5412d89ee0ddc1c2838703421e443eb89c5025a15442548586834313dc1bb8385070e09ec19b81a10e6e071c26786850b0e19045f041c78f5e27143e3864100ae010401e86e70c660c5a0d0c4f309ee0e141c3827b066e15442c087af0f2e27143e388390c82015c32c8003008200f420486e7062e18d42474155870a0e1c13d8337163a2f4438f852d02aa201c3cc8b5518160a2c43181650f221ec43ca883b0f8e15fc2c1897509ee015c00180410dce271451784f30bf210943de87ab0c5e1cdc25b88c682ab055427b897482af230c40d8b1d0a5a2f441c2838704f60cdc5aa8c0b09ca05943c887b1062e27143fc855103d61eac39b41559186206c58e852d066e1c7c5e88385070e13f413d843f0afe1cdc3d58155062e082c3d887f9110e07ac330815714de218a0aac73706ee0e141c1838704f60cdc272880910061e6c42185b502d2197c1088155016a000400187bb152e1ef43ed87a70fd206840e347bb805e1ee43de87a50ba6071a0aac7d30faa1e943f387af152e071c0aa81a08b6b1e443d887950fca1ff44e288870faa2a5c05a82630cc200040b685b503420722272c27b18160a2c3ca803d0faa02d221fc8c310362c7429683370e3e2f441c2838704f615fc39b87ab087e0c5c10587b10f2a1fe40f58001000a139221fc38507060e1c02380b50fa61f543d287e70f761ebc3ca8005152e05a46058211034220243cd81c78392071c21f80129477302c1058a3b1005)) (q (ReplayFast.packedGroup 6 0x13ac3a384e91a2304645144d0f875e34361d6803698df15dc637874e9a1700540f04d09802a077a683c255006d2c8e03f84ea861b0a1c18648238682208a370c2870dc1000e1438002917f18a445f45438cae2c8a2a0c541004e150a186c7310619208e1a488228dc3070437045018e2214023d3c70b0f4d000e398800296070b5458141558ec605525bdc71116f512de38884b6867b0b3419e47798e161de2429c75d10a52d662658b5895f716ac57d4cf78e1633da31ac5f50c6932be34e8cae911f1c3c4474c4d8eae3132451c71111452df63888b7c9a0b1a8c2f64c41849a310266bc4c119ad2a6e0268a9a958f2b1c01b4bd587062f5258ac2b91629340e144829104fe015a680c3a7055d33fe03c82e5056533f600580ca99f720ac54e4cf98aa22a5a67bc3370e3d33d6109820f039133ce0ae818699e31e8400981cc99df07f43234ced834a0aba57cc37315f108d61e183c7046a0982675c6930eea33a61cb874899cf003420c4ce584f20a9a671c60b0bcd338630781de957f1a6455f4cdd86aa337266fc68b144208fc4624cdd8efa1cba53cc2a714f2072a66dcb190e7133661088217078d2d061078260918b168c2ec4873883a21ca40ac2db0f2d0b06160837d0b4617d40cb85d910f6280440a88c51682313a55ac75d0a9a2ad266bc3fd0871335606c83c299a70b141544c5b80a2316a668c6510c89333e3458a20999b230c39b4ccb8e160cc438f4cc988f2145a522ca451689331e10883c0998b03241944cc38ca616ea315c5070c561cda660c233078532fe064851c997b2c3439c4cbb8662246a65cc2750da932de48d894716962502604c2b318120ac265ac1fd0c990d661ab8359005532ce25180f3005530762708c1c996328e44e5811b0ac600dc34e8c42984721b44038c230b7932be3078cad8356179a411c337068e0e34411878c99570e843a54ca9873e1d22653c73914ea03ec11b89c4994b328c4ab875b135d328e3a9876112b1328630781b6993f13743c385a09113008c4448660993b16dc6114c9b84f20ae41514c998e2e212a64bc49308f5325607280ca992703a41f54a05857e09e450286fa986b065461a85d89923059c13e828c991f01fc1584b9185de2e422d8c5b1146131463538c50991b1a8c3a44c8b8d6a1672542c60f150932262b884ea990f137422a4c858aae1cea641c07f056931c60dc825518e132061f486cf07c9169e33f8b448807100c2d385bc81fb0e9c3a440fb81f603f439d4c7f855a13c263ec74f0d721d2a63dc2e918f301e45434c0984a606e2119ca5f1059054e11f82328297054c0a58288846708cc1e049df8076277a19ec33d181131de19e8289041b08341e04c29814230a42754c7583f60caa639c4b10bad2fbe0cb8bee98e309343234c6f899213a2636c257077127de0fd89f698d70d043ab83c098d308041944ae985720dcc5744c678e7629d42ac4c6585fe31163c18c4498c71a7412685e698c31a143da410787160a94083873a98bf0c8c126820098bb0e2c03582a498b7019c0504c598eea1d2262bc4af07e70fcc232482184da0faa1a5c79510420d2a62ac34f06452f961ba8be497931c441c38bc898a71da43a34bcb87122f2c39c4c5183f6191a627c37d05452c9e3888b26989b1c145964c4b8d36179a581c5ff02da2c0c37d45a98b4e16a43c54c3f815202940868144987b0e5c3b8874a985304440a24b2382de2c8a33dc027004a19ea613c61f08b908e6192821d065507a611c815103d1308e3718288982b04440a04c0b874e0c8a392c70b0e4a24ea5f6c51b0a3e03cc24a802a95970d1c32f871e95871e444ed4a9b822602024edc4b102122712491c2a5047e0a9a440c05304fe0a2a02ac341059e201c43682910512015402986e304fa16ec2de865d0cbe100c4ef461d8c3a005422c47978bfe1bea370c6e1066e1e5c3df89748f2f25bc440823d06161b8438c879706d21e1c1c183711246006c4ed4a3b827e02a24edc3691242235c174813f07da02a411180ef06d9248e11e830b0e320da43c384dd1242235c174813f07da168411180f306d922064408974911f155454b488186161b8438c879706d22fb40418017110208f23dfc2d50f7d217634885e68f2f0ddc4a586e10e3208f437a878707060dc4490885d13b6005c3cb88818f0e1c4426e861908ba171c20886d30dba19f4139802b027a16842cf85210a922c5c58e485d9476248242bc4d515851e5e5f689748dc31edc186468d8aaa1cda320c4db0b410c3e13983ea861b25d41bb823d05aa0c342a4897712962b2c4eb830f0f7e309a199c4db0b2d0c3e4bb877b05aa0ddc1c1837104f60cb419a8333061e1bbc4b7816d0bfe1bec44f886b14fa0a34029872f0a6a25ac2aa864117ea21742dd848b0b79180e44f86fa861b0b5411e830d0f7e302a242c2730db10c3616a837707060dc4196830d0f321bec2f786030bf20c3c4ad89710106137400b8a9a861f25dc46b892112961dec4ed430d85aa0c3437d85ff18150c3638888c30e6e220442b830d061e0ccc19a8385070e09ec44e8923182a19045fa8797111e121437084e309c21e3c0b287b3138e1a34230863b091a142a60ac71111861cdc33e8857061e0cb4342897712e61dec60a4c0b984e25da491c377061625dc4a5896b0ef6156c4914bff829a) (ReplayFast.packedGroup 6 0x6326fecdfd1359389636c8e238ab61e22710c86910de290c452873b0df626b270fc00d0826009c2498e1b9c36387608e81150a31386e00480cb0a3938662b684e89c2f038c0654e0b9bea26b470589ae9c2b08f44a14e139486169a703c8d51c0e1d544c34e11935e269c59a89a09c1f09ec54c4e0d92e616ac4b84c35986a23d2705c75f1321382630c84129c0f2d6c702c5bd117e244c0b688fa9aeb15b46ba4e0397b61bea700c9a5132e22cc4d543d38e0a1c344d343cf87a60f3c36c4df59c0237d44d54e018ea61d644c74d759aea145a6ffc9ad120226a44d7899b1232194c5814d7f994635fa6fec9a5132e267c4d585a7151e22fa6fdca0b11a937e64ca867f132537de2b685169beb1d544c64df384ee1e2436c4df19332268447f892f122e041613c810496b72d6c4ca85ab132537be3828707135137b613c89dc9bd727344a54de98b8210626f3c35d0055379606080ef0651378e24f83fe9bc300ac6efc47116e137761ac8d6c9bb70464089832a9bb3009c014836c9baf05b416681ca9ac31e1c6b04a418be2231452086fa8d07065434185d88c831e1c3204dd587320fb2670c27519c136be19683610e42328e65189550eae26b26d6c40b08ae36a624883fe9a9305dc6a44d778d461d3a304c5e50bda18240db4d0d82fe0a6a641c077006d0e3e413838e970310c46d74b3d84a606da3a0c07106111cfe08b832b041e087410046ad8aee1ab43a1873f176606d415a8c8309ce2e02356c6ad0aee15e434c8d0d0e911ab63a086ad16791d066de8741075a0ebc61b47419b7a1d3c2f18d768d5b1ab43a78dad076a372427846ad875a0ebc3a086ad186e003c6d48dd3855a17b26e8c33719ee2ff65fe83149b9f01e42778bdf0e8e0ebc5144a038d42280a6e6c1a90569314e2b48c529b9709a40ec4da9806e10cc6d44dc9886a003a6d6c07f1b59320e6418d771b5a370c0074c83875e320a6e3c341078537161cd8399186d370e21a85ec9b830e441924dbf84921b626b5c4cb1ad536f603e84f09b771a9c35280369b731b6c369822504ed36de3f087ac9b0b11e46c24db58eea0fa26d9c2e316fd1ab60d980370d5a20326d0c2e3105d119e23384cd09320ffa619c7ef062a14846194155866205546d0882c9b63297c5d04ac78bce06d45634daf8c2a17a26d6c6ad0d5e00da6d5c01b014d36a65de84f09b4f1f5c36b4da5874e1d3a6bdc5611af5329e34b826b0dad31863438c6098ef1d6400149e996c61d244efc69f006d20be0d682b28fbf2abc40f46cf8d9e1b0c116436186c20d7c01541c3831e065c67f8926833f146c28b80c113d1054e1a0815307820a2463b81c3033e1f7c0b947ab8eae1c141be85d30b5a277a108c3410eae1c1441788b5118631ac1e18a17165a084465380d90f5521e61ad88789b471da45ef4c158b4230542cb49398e2a1c4c49c49df86820ae413c87391186230446488071022297c3ce82a3054a2cb44e68c770516052c06e848d13bd291e5238862966b19fc59a89649b43297c51e43df89aa0f7a0fcc1f9006d1b362cc86cd0b35367e1a98351005536761ae835b0055118623089e4943b169457886531439366e1c882ae9b331ce453a8ae2998f085c663420d842608326cbc6951b2b1a5c01b4d938c8a19341288d918d2a00da51ec4fd110a28f26c7cd8f11ee17e44c94d8f8be217fc47c4d8d933217fc47f49dd8bf2065c4ee86fa9b170c8c1928d8983ea361e060802a945717c40b78a2b042e0a22688c5a30be216e2584c2ed1611330e2d28cc299170bb46064881859e220261ac925032e26223ebc22b04520a6a3e1c7c30fad201633686468d671acc64543bf856617ac68885e6869b039c697420f823a2012082c2bb032e17d42d1816d0b7a21a44388a2d13b21fc452688c50bb60a8c1538c3503920a2414684b3020a083c1df80db0f6a0d324c2cd87135e1c244c24d878e0a1c3c4c14d858c9a191412881fe9b071f0c3e44d81849e07fa6bfcca5135511ee26083fd08f535f60068475040135ee238802b0a6e02ec28d4d798c26179a519c615146535de03e82b49a5f044c69746c98b361b242cc4d75898213a26b9c43709d135c608e8d6f822a146a6b6c0c1065135ae12b811d006d35a6311845a9acf188c5d64d65827e158c27484bb0f0e167a6b1c5631a31342633f89128fc7188c68447df8fc61f7a6b0c13f0b3d357e21680369abb188c36e4d5b84ce1b626acc3a1073e00da6abc27307dd1cae395848516e9355603d800e9aa7046402741b1897206c26a8c8c1139d353e10c82768b23164409e8a090db135360d48adc9a972d9401b4d49834e07726a3c1b50bcd2c5e3838b1716a1351608e85e70bca131c40f4d43844e0c8a6a0c6ed121534fe55184b6858319fc16048b38b4a22ca622c61f09ba31142cb82ff05fa005c69ecc2708b60fe45694d3b8c3e114a69cc9050502240a69bc49508f934d649e816d11d534ce08c83b09a6300942a34d2f809a032a696c74b1a221d1a5e0cbc112d934ae03b84ea9a5306a415740e9828a051c0748015014919d60fd86749a4f03bc1b74c6f8e921a846374d2585de0cac0af81b89a471a7c2bb87469a43046c6834d1f8aee1aa43a34c6f8e9631bc5d94d1d8d561d2268dc5771a3310b42744d1788b2116c24c84189a2b1dbc689cbdf0aca)))) (q (q (ReplayFast.packedGroup 6 0x39de01b87e9001d39d6569841906d614740138d2f09d9386e21c84ec899b382c26689ad1c362642266c715099a39d45cc86fa936326c44dc89029ceb227c44e886b1486397c459873a9ce7322c44a4e6f9c1608f44a18e69926a13cc49d4b8f928a0e0c49748b3971e0e0c45948d5933626a44d788d513862d4272fc9451342269c497867f139d38264b48e09135922ce459893c971f2e3c49348b3916625025c7c92b171e22aa72cc93d128234d42d285bc9bfb24f41bb894e882b160c20a849f0a2d31a64a2837712ad2d666bf894312aa0ddc6fe46d192820ddc4a944cd928624b41c18dfc889f09b436c4413928a26ac47f892f12ae0b241b987e48557110c5e240cb8196185c06582ab093e0c7630f841a819739a40658e590826113c2e282ab099a27c41ad858b006e0fe41fd856d0639162e12782490459133622785c5019639a472c841307f20fec155849f16b214dc015858b063b147c190831d045a1b442664b598556127c0658e6907f60fe472c84131cbe00342a38025018203cc28f8c6916b20e4c7104c69874631a272fc3a91ce600dc25e84d50a3e039c2a34e5987f6193471889c10642147c08e8e589cbb249c15f890e9c1313cc4c84b598f12397c1dc444f9cd20fec06582ab089e27c45ac8d9183ea19325acc44f01960aac4f8835b093e106c311860d1c7639a41fc83fb001a10042098d9107262d6401b86f10996062428f8321099936461ad8e730bde39bc1b8824f04920e8c6df822d0ea2058c5ad89791bde16f443486bd94863972227ce6907f2113c27444cd8d9e08b46df86bd099a00da227c0cb1cd20fec1fc8e3b1ce60aac24f841b089e100408e8e091c6236444e04e09823a15b470480369ce70ea41d580370ae61a7c2664e718c36188c20a4413823a104a72fc0351cbd39be73783b9023204742774e6f874a38842744e6d8ade2f1451487469cd739ac4c789ab0eca255a735ce6b12aa1d8c4c64e6b8ebe1d844a64e6985562b5656a8ad29ccf046401b4e6592862c7448a4e63847a251a2c5c55d0b1616246df80369cc314dc0154e5f9c4a36fa72ec97312f2169c4b8472780661c9a065c5c101952b5630c8ad49cb7046408a8e57809e003a72ac3370662241a3f2c945125e26844d587e511fd2f162b784e88197032c1558bc5023a143c2b68e1d9caa00da6dfc2571b7d33f667e898f0eba255a67ec7570eaa25325e2c2ab093e1d165e284e88e4f00d41dd44138066045455c851e81970aac1b58e3b15a6002c06587450a3e104c08e89f10e4e00dc1db84cb16b309cc67e472784ae092439386d88e8b0aac24f841b089e2b4c71d8e3706d610043a28b59023a388430f8e098492094c12b854906e217bc2ad85ed0a8e382c07880ed1bfa0f3c15b86230db202a43c4839917312d661558ad306d6002c065851e8e8b002c065851f082704743a187450ae636fc01b40cb81ce045406542ab96b21864704811d055638c42098e5a9c132d6470485169aeb0b1437d4b5996b20aac6ba836b1c3a32fc28b8e571cb7191472cc4cb006d395e12b89c1001d2d662e08b5887a30f4401b4b59855635d41b58e1d1caa00dc5ac85169cab095c3224e53961a169a71fc9fb1c7e145a728c037098632fa0a9c14b02a50aae2e082aa9c9f26b471e86fa9c9b169c49f827b066e18b467b4e4b934e24bc4d08b4b11fd32de49f8cb711d5104e24983fb0825146669785189c9312140154e0989260fec7044e4797ba1bea722c943122a09ec18a4e4384f60cbc18a4e4192a6169c4a84e3f87f6003a69acd351209342668489109c7b24c415f89189c5b19fc4d04e258896126426f42ab86d6145c1558e1d1c4315b401b4e018a3a37de064800e85570aac1b5837104ae0e4c1d482490746147428b831d1bee1bc439786e9121626e45c5c7510a9238dc2f78b8b1c0126e64dc892d057225524dcc9b1137138064bc8e0111861cec38689729c0320443cc86fb15da24b26fbce3b0db21bf471143cf87a6388446a873b11861e6437d8e0085570aac1b58e1d1bee00da155ce3b04ae09241e782ab19fb1df436c42ab80620dac6ba851d079e145c67e83b310ca092412b8e3b1c6e100415547158e2a1c4438689408e2b251c38a89a88557385c1b885ef0db2183431187510ef62d6c27682ab1a5e009407281870536242c11e8947128224f469a870d1c5933f6018839f0e861cbc378836701ca33f420c43cf86d614741e785169c2f012c70b4b5796ae251438a89a6879f00c4432844f0492095c71d8e370db2187c7128399079e0f54276804d1c7a2a6a712c7431c4938f670b80a891ab23544d74865882e106c00588649c77112c24c841a9c73126436c4e3788860fe420b4e35929e0d044874e1f933624644988901134625644ae827905760d044144e1b89ee23926bacd75001a386c70f85c51c6a00dc063811d0a322ae42388e089c6b094c713c1f702c1387e70d8d75001a10641b584170052126428b861f023a00dc12483a9072607dc40f8e1f0de2389c0b04e1f9ad638926fdc9af133637ec70f4def91ee264c4ca89270b4e2c345a543d39bde0f4a70fc901102a256270dce1f0c32386a719c8970e222512718c257049e191a70dc00d08320dac0138e1a87a70f4c4d74e2f8f0e1b62716c5490b7a21a4715ca431c531cec4bc4e278c46) (q (ReplayFast.packedGroup 6 0x388434e85ed048e1ca436c4a8f9216274e0b688f093631cbc35c8c5f0bd924ae2e0841b0c1a160e15583fb081e17043788b11019617bc2c1840b0c4e24ac1aa855b12ea39cc2a489791362274c4b9492b8556160c20583fb1622103c2e086f101961cbc4ba877b0c4e39cc3be85490bde26c4495897913a71bec44e8a430e1a2cec39d867f1d8d24ae3be89131352254c495837d1715160e15583fb0a3a030420785c10de22c442a484010bde00ac1ad872f0efa106c3118979132a26944cf899711fa2454386867f02da1cdc54784ce881f0aac1fd80d1081e160c227c5730abe00dc7358e25089d103e2b7840e8b8b07b4752440f85560fec58880d10a3a274c20785c51b26181437a45c5881e1ae406083f9001a032c1918c230052080412685ec881f03042e2840f0dea364e1a78e22997f06a412c440f881e367c71145c581960c8c2e28c230816189c0c08e229847308c0154c2f9a1219fc4d0834112a1308e0f68e208b8b1714207856d005600dc0f686ce93a70aac1fd8b110a3a030406883f9019630bc30789d318460d641ab834f093232fc34e86d9048e17b24dbc9b7058a0b244764cbf806e09dc4124c238646308c321c2450c85308e0068201184600da617c2ab07f614740688b110b82030406589d3185e102c0158359064607b410c8c35904a00da617c0cb080217bc313856d006e09ac3218323065a25cc4b78ecf12ed308e41282190645274e2e086f4904b12f426586d88c9b254c54e892a8c8707b41288e390055145674c8036889737c422588251c0d112e3aa898b186a25944c444438eda2d8a20bc3d31c210aae15586171d810aae22182ab1846105c73884930c99105e61180cb08860aac20b85150b823b4c313844b0c85145665a85151d89190e32684931b3a190c4e9800e8c87193428a832b03ea07ec321802b06a603bc0078df31ca1308e155844301962c442498d8a962303446c9464d8a3a0c7c32649d38aea03244fb8e50882f0aac221819f03ea146c063851708ee032c19189fb044e003c5ce8b83006d1056349874e8557110c65f85c11c0210543a88de9185e0344155872f06b60d5420b8e3b0c4606347668035099609dc36c42ab9bd2105415585838ab6382a20ac5c11d16274c2218415185e034476982ab1c02170465f80cb0bde160c2a48401065a0d544bc8995122a269447e89971846267a4cacb5b1c8e227c4358df90e1a26544898b1111f537e6723889f10d62d6c76a8df91a1216f40b688f90cfe23ea55cc99b13523b3c4d749d38b8232fc37a458386462ea442a856d1c4d105676982ab088638042e08b5b061632fc06584010bde105428b851b1b0e112c3118e8d018e03040f88323065a0d6c11183511bfe1b643c485990282304c6f78df11d9e3b42155ce010b82110c0658ab9018e0aac311858313a600dc35081f7034609ac12c42ab8b823b4c1558626889f1a843ba844e9c03110c71f8c2f1c01361e28b851b0926361a76acbdd167537a628b84931bd13b4e302860d082d3b464d28995122623ec495816d14093b2e26384cb0bd933360f88160984705b4479867f0e1a308c6664ec98f0e165a763c95106fa24a2762c1fd065537be493894f06fa37ba6fdc67d167532fe56a85c1082e187c2e084170c1a170422186f1082e032c7628cbf080217bc7648623001e32d47658e0b07a6145c06885490ada00dc0fb8323065a0d3c6fd8df912e63b1c767c8bf13862bc2763c9ab11fe26844ab867f1d8d37e64cb88f7129e37e47634ecd806e389c5c182470db106be01b81af1c4d3b2e2e08e3717890b064b888f1129625cc16089209bf735fc6fd89ac9c4f389c01b4ec99d8a3ae2763c2db167537863498de09d8b17041b54ec3836a0aba28cc51909d53b0630f84169a7f34fc3f74ebf912e1c8275ec7ef15462c9a72ac8970e4239544a38905189a24ca5b4c19716d13aee3908e55127624145b589329d43395475089049d73156c28b4e5f9c962c3472f4e85928223ec742892a9d6f19fc57d89650e6e08fc25881090ab13ad649a837712913ace4b98eb18cfe25c2368c73b0da219fc7554eaf856e0a6a756c04d001d30ee61d89469d5724fc1bb89509d530df44994ea7866e273c4814ea584ca08b2742c28105923a120fcc1f902c13a8e23b855d0a2d2ae628d851d0ae62ae20f5c317062a08ec0f54e878e163a1a750c34112652fae0728bea888717042214e9f835e0ad2649c0ef19253a7605f800e82e336dc0b84e9b92420dcc4a54e998c8a09443264e97857e0b5c4674e95927a273c4934e93927e228c4944e9183de191a747c0c5001d0f3e1e78b589d1b131455c4e8b8c46105a744c93306fa246a505ca0b1a6b382c11e4a0b928624f44758d35128a241449f894705aa282a743c337062d0126024800e9d0b0e0c4ee4e7f83f2191a505ca0b145d37ce068847100623a0c28d811b0ac2013c73f8df29d0702ec0628e7f00551d0615a82af0e82003a740c1971481282e50584ce9c2f145c70b851c9cff30c40074d3996be34e273ec3831241385e08b8e169c5b04fc64f4dfd879e0adc14d8bdc879f1c541e786fb0da237f444f889d10d6290c45f8e2d0e6d39ee34e826d1c5d39e64a18997134a26ac496865311462a3c45548b3879e1bec5c7889f10d622ca73ac1b50569110e20b84431ce9) (ReplayFast.packedGroup 6 0x156c460851b103202ac722479f96ae13f4411879f120a244c48888e71a6a15f44398a2f05be206c4664873914a22745008a4314291e7e411879f145e0b5416b8b871036232a3cfcb5709fa227c452889d0f32297c53e8a01148621cc69a8b1d19ee15f4246879f148e285447d4a47985a0b543de84a890e72294500893f11d6250416a867f15f621cc59d48239c06227c452889d0f32297c5008a43196e208c489891112062d2c473482390461e7e47c879f1339208e742867f1c9a273c37088e889cb13944bc85bf92ee1d4c4ba44e58a4213944d68947135e240448c8b1d05aa2cc2272c4e5134226ac4a289a711fe245c18682d51656169a272c52109ca267c4d28e6511fa24544a188af0dc2384a272c4e5053a14845ab84fd1046227c2df8b2e904728bc48582d511e116fe44f88a5113a1e6452f8a0114863afc2df88f9133a244449f879f8dc239322dfcb570b7e24144898d350afa28522dfc33711d6250416a867f142a16ac32c86830b4e2cec2a9882289cb148427289791a7216fc5ed8a470ea621ec4d088ff125e2e3c5f745bf9a72267c4d288fd122a24b44a182bb1696065c1c18b5289cb16fc4a389af1232139472745bf9cbe16fc701899f134a245449689430cfe0cdc3cf45bf913e229444e8a5f1402290c75f8cb71d4e0cdc684436f8b7e0dba6fece5113f52836350826d04b115ce2b98a0c86df1bbc1b74df9874a0e8c01b4aa5954a1ce26f9c81b11a537c6290845f0a2d37b606489fb04720c9428f8cfd01e612542a34c95847232526f4ccfd0b3533361a88ba9199932565f6832486df32541b7857117a630bc01b4d9399fa22aa64acc9506dd356e67e819e992b186464a4d31887213a267ec5331cc132565e98c2f006e031c62fc97d0a3d30be7188c22830b350c0c24c238d2e19d25e9c4770d2a1912410c39310412e2e39b867f12e50dbe1b786190ab61eca5acc68b0f692c463da87fb04c51ece455897482cb059413e81930f650dbe4ba836f0c3222aa56ac0291a612ae61928329049e0802523c7531c95285675b85a6941704fc36649c18cb627921b7c36f0c32265675c897d99ae13a22e1c9a111fe26ac4ab892f122e0b6c6f6436f8b860dbc6bf45c392fa0dbe2998537005618642748cd71362170c1b7497d92ee1bcc2f7861b0c3214cc29b802b0a420f4c274841d19ae265445a88c30e4218944e0837112fa26b448c8ae512b127064d883d3083a265445a8721065a0c8a4d8c51f019207c40f6800f08661d124cac8770f32391c46e89ac92fb30bc5a248dd933e2bec4d24745806e031c28f42ab92aa0d0448a40cb8556127c2e080cb0e8922ce4be8c3a8dfb23c40cb89208c4b26a44898c4d12a5133634989c0879f16ac2ed436f84e6367c116431d9b3e0c9a065c0cb0556127c30b831c84cf263c49d8d3f1299032e15583cf0a6a14ec4f8836f07f2127c06584cd10ca099c37e862512551bf645984cd01960aac28883cf13e20dbc43288dd0e2a099c29a853b07f2152424f84010bde170420d860d0c4618944ca89ad0de21bf24cac549080225e437889948c4b1df452583eb07ce189404a84ec91bb0d6c50a44cd85560f3c29a89f10ae615d43b38e25006e1a846ad43cf8556127c2ad854701e603b4078802511660dbc00685110a92148406584010bde15bc2b88e0b0b82106c46a860d0c46061c19284cd14163abc1e748b38556143c74c886486df2b54155c2ab06de0fec28b48658ada17162b8803688970c8c12283e6881f367c2e2802a86df0aac1fd836f081e187c30b800b08951bf62c1823d118621b472c46d1847a2512225c41b004e237428e436f881e1ba4155840f07f60344368855b06de112c321ccfd135e26443b189588897103c15583fb01a21b444bc840f0c42185c15586ed06de1d4471d83fb01a21b44588830b0ab6182c06584010bde15b401b826d0e021b6468382af08950dbe20786170c3e106c01482ab07f6034428e80c1019621942b680370dfa1bb4321836f06452196207860b0c2e0aac1fd8b1101a21b444bc86211c760f4c5ad830b0a92032c20085ef0f061bb42b6803704da1c0436c867d1a0e0abc6f88737118621b4702896e8da315cc22180368c9b0aec13c8828889f1cdc33f864c881f0aac1fd851705560fec0058401081e113c28e80d11622325439785c10de221943a885490bde1d9c3be877b0c1a188c38a89791bf23852227c6d1081e0aac1fd800b0196147406888dd192a113c0708e0b136235fa455cbd312b51b462b780cb0556103c1fd8b110b82147400588dd01c200940688c951c2e152400684010bde1334455860d0c461b440c38dfd16b122ae155840f07f6147400588dd0b82009c20d46d1928e26bc55c833112b113362a485ef13623204368860d0c46282c17082f509991b4664082b70bde1b443078e091166250c4d589a5132e23f473c865305c222ac52389149167382415b88b305c239ba4d8c7870aba0fac394c26d006d1b462f7862704ea0fac1f28787056e0b9c70488b31cf1160e3688736881f0aac1fd80cb01a2103c2c187510e5e0d54394855b125724ac4d689550eba2632495c92b0eb61d644a6492b93221d944ac458385560fec20780d10196160c394c573140600da2c1c2ab125600a41fd840f0b8238ec58880d107f2003406585831362))) (q (q (ReplayFast.packedGroup 6 0x8f44f8893703ea364428983288c7b205459c889d126e290c39d83710c7920ee333847109b214e425247a1847a24ea331c47109b2129231ecd8b10f2379a211c6670a6a1dec26e8a470e5e098c2b0855d1496365436c8647048a088c13b438b861a25bc47884230c7a071c0e2897712960e2c15b82c905be248457388d687171c142f78b3b0cfa1e844b6870516761a2437d889f14be1f744358635113a290c39d8827126e0dc4331890b17a22d4c1c584f71242309446b48278ef22fd23d0c0271bbd108e31e81c7061a189c21d85ef102a227c452889d114e297c5008a4310be06544bb896d0e0a07343ee8a970e760e044e287b5108e108a31ec30d038a189c31e82db05920b7c2ad84dd04c620ec413463d8ab618f239aca091c91198e1b0866313a118f618685ef038a189c26e8263038e18f44bb894b0e0a37ec39a46639b120c8a31ec5ef0df6227452184b7114a28040ca889f10d613741318977126e1c143ee863516762a5c39d867d06e20e044e28791019e28240158c31047207d4064820593c2003a0e3c30d038a189c5f781c712e223c42f7863d040a1bea31ec2d50de2242a102c5ef114a28040ca85a3113e21ac2a48a470e3218a44b685510aa6271442686f1047a242c54789371606133c31e848b040a198a154c1f50c8d071e0e3897084c719a40658464838f071c47841cd8cbe0d0c5dd41c78bde07340e386fa839b0aa45f7830d0c4e07340e3c2c905be071a0e6c87d12ee227c43586350bde229450081950f36152421d896d0aa2154c3da87a10ff6098c27b801311ae073460986fc943f0b8421684290c66222c73b487d92ee227c43586350fba17bc4528a01032a297c4b6883d8e0a15442a989c50f2214bc1a2872085532fbc2a4830d038a189c2f784dd0552205437d82c905be209c3c3883b0a66165a41dc4dd0f0e1cd42cf86950d2e04dc01b42a9861a189c5f781c5055225da0cac1950d16231241bc3591b1516e624685b8855317bc15448279be6247239ac4dd0f0e1cd433584848e6b00ac09e8de888cb19a4238853309490aa644e8a43114a280466f84dd0afa168c2a484fd08ca0aa416d82df1296358446b44ad91521e7444f8a5f068a335439042a98e0a227452187390cfa29d4454879d0afa152427e84ad0ab20aa44a580f701f624841e184e9065a0cc453d842d085224dc03e800f006e0e8c59f44658b462294500873508c91f7652f886b0cba34442448b4e8cdf1bc411e463d93e2067a256c78709ba2e1c2cb866b19f9119608485d709621562211c79109a214bc0948586838b07144b942a9913a27644528a01032e176c5a382a8838b07144b844099826237a0e2c70d106e0c3431385ef09fa19fc5f781c508121cdc461887715f60fcc37888fe87e71c3439b88c110fe297c461886d162e330c45f8af1143e122410980df095a30141f944098de2152433f88ff142a21d41f8cb3715f50c4644f88a5113a21ac52f8a011486330c45f8b5115e22bec66f85a70426122406f8ac2838b2d6c21d83f10de20c4433f870d0e6e2cd446181c510da0fde661897686230b2416d867f0e1a2d6c21d84fd07ee21d44608afb0b4e306c434886f10fa0c421fbc2c90a920b7c27e886b14be0fdc204892e87ef22fc31a8b5115e212242bf838d81be12a2188c4b1062208ec4e4866f07ea108c232884110750c462588109005e1ee4413883d071a0fdc21187dd07ea0c4431e4c1b8a920b7c4b281c51986102472543f18de219fc520819507e10fde25883f708450fc637d889f14be21ac33f870d12ee22fc5a8848907e12fbe186896e906f25cc41b8970971f042c0708140948f14d43bd8ab6906f0c345ad85ef121625bc27e88f10cfe1c3416a86fb1676290444f88a5113a21ac43f8a0114862bec2d38543047e12c438686e1160605b452343f1945e227452188a514022cec2eb8a2113b60fc441b8406970f1e1c26e855b090a2d5e67e859696a71a2460d4b2f89ba3582549c16d1985291e4ed85bd0caa1fd442083f103d211944e44a1590fe297c5a88df1143d282e03e89ad8852003a489c7871b26166c2cb813d11f7136c015482385b60b7446547e5926e2c9c4a5430d8dde0c323cfc55b0da313a460984eb19ae225428b851f0a6e34ba272c909057e247a1b7c90b057e2482186c9790de60c3205fc0bf0a350c364ba836f09ca19945e986190c3617bc18685bf8ea625da27cc33704f60c4a186c4f9128a23fc4b389170da20c3416a88230fc913e62df8e330f3e34d42ad881b11e213e433e864508f2335c6de84f100fe39fc00744f990e628bc44e8a430e721b8427c890890e70b5416f88cc89f31b8427c88cc8f3f24d4734881b09f223422dfce331c062274521879f0b7e24fa3cfcd350ab61e7c33e897d0c891e7e39c89cf11d21b8448145bf9a722f6c701889d13b2229450088eb1236065c15380670b7e19f43228cd709d916fe0338b3b0bba15245494127824e2792272c6f30bde0dbc30d86190f3e16fc4b489ad0bde1e7c6bf8e0b09ca156c50584f911c9208e27c881b11c51e7e27e879f135a251c73189af120224642be82d50df6227c52f8a7d163a33dc61687bd091a12a23cfcb5709fa1e7c4d089ab134e23fc48b86d105aa15f443986fa8f3f13945ab879f133e269447e891512861b8469a83370b4e) (ReplayFast.packedGroup 6 0x189c33180bf0eea1a4c39a8445178901c60388025017e1a4c1028131004e0c1c41b86df0aea3a0c28d48379d3a20da038c84700e22eda41bc56f0a3501c6423885b040a0c1c06580bf0d2617bc3138663005630c44b78971129624dc47885a3102a229444e8a0113b22da449082e5181201c4424800e840b0c1c05f8693040a009c01280c1106e21344fb83ab0c8a07f46fe882788f2003a102c0bf1bc2107c18380cb017e1a4c313866300560d6461881f5104e0812183c847017e1bc4349830715aa1dd44b286470c8a143c3a689951b0127463ba8a4f05360fa40c3899587421b7a4b2c3970e9a14444e84307908e0c1c455491380e6003a183c84715aa02fc34986231226259407880f317a6191c3228cf30a1e0a6c1838d0f18f9259656a8de1017d244e311884715aa02fc34989130c8e19146f08cf30a1e03c4079829b18fa0b947188d3309d5258e4a687ef1275244e05f86930c8e19140fe84790ade2262423c0bf10771dcc349855f0e8d20c641885a6904f07d4662481b8e222fa2211c42313111b460d18dca8d8b010402b40bf817e25e235dc1f102f21b3a34bc18f148116fe0fa83288b23091436c43f3823a2fe20e2cd6d018205461278324821709b434b8590817f25d405f875912da156c05f875912da05440e280bf0ea216fc35d83f30e5e042c52546bb8cf20d8c39745bf817e13963ad894a87e71b145ab430d9b3e0e4c1f541c5817e1d640a8853512d905462df80bf817e25d2085c4db1d9102fe0e286bb061a25bc4b8810b07e61c542f7830d038a188c05f8b5b0382139436884fd02a21bec51286f118260dba0a8c67f113a290c0a887f48da3042c4b944e582160fcc2f781c50c4602fc4b186f110361bec36884e4903719fc49a88a5113a280452189650b4e273c0c783711d6a2b7448f43f3817e071431183f30c4622ac3bd883b13ae1cbc1998d9c8feb1c345cf410b92ea071408586bb8c46206a20dcd9d0e5d042e05f81c50c46042c45543f38a6a22aa1afc2e719da222c0074263865e0b441e04175927609ec486410b8cce14d43bd82630e5e2f4c28d80e5005608744f786bb0d2e16740858036817f0c342f784fd017e05d41af899707e626aa06cc0d904690d7e0ba80bf038a188c186896f07a625dc4b88b8b118222ac4b9855b0cfe28520bac975061a1bd4186896f12e2071431188ab0fea38cc05f830d038a188c2f78263083605d4489873b06e2211c4ca41758b4600943358271104e230c43b8799144a156c3688849124222646ba817506be252a413ce330e760dc44138995926e25f625b894a904f09c4413491391861e642ad8912908f09d4179878706c20f9a131c4db04c5209e179835f0f0e0f9a3fac1c50c461fd440dc55b11551fd60e2841f13291e7e296865d169d02fe05f8974847f231411f8738883f19ac42342078e0a15442a98779104e1e345ac873882a3227c452889d10d621fc5008a4312ca2bec2d3823f0962276c20f81090f721fd442087e715d605440ce838303d2195c10385ba862325f428b421f8cbe0ce45dd414b8296067205fc30d12de02fc1868549038a188c2f78b050d861b1c36289771156165c67e821f04562c342a48311115628942cb879f103614844908ae71aea0c8c46083711c812c1618680bf0a92071431185ef160a244c1888976922722ac5128913103624846ba894a932b188c4558d9313292c161388b0512ee2c3645586f504e200a42a48311126e289460989211aea0e0c58688c11c821e1c1b0879e961b25cc7588a14862325c41888972960b1bd42a4835702fe08b42748cd713612b9e52f8b5112e502fe05f866b0d8a1b0c0e286230a922d5c4554acd95961e3242dc62311551b7e5e98465959a00da05fc1c50c461b7c05f88aa826300346c240bf819615242328cfd005602fc2a48cfd1992032c232802b001e216c5e98e7f02621b32566c6971cfd2b0e3c38a4e909311e41ff8b0516e11b7e0e2862311561b7c424417582ea07cc11648498a923324424800f1862216e35c86bb0b2d212628d8ea3018a00dc6cb8e908dbf0c3429086df0de91e7e17d813f07dd1b7e4248549038a188c36f88af148624dc512879f1242273c33e8c31113211e442d4899801e01cc27546df838a188c4248e3312ee05fc1388025005215246d786df045a11e40f78bd31132147c5b880370d76042c2cf46df82fe09c40148e330a9236bc11681f303de003c36f851f08ee335c01b807b09dd291e49f87ef12a11b7e06286de909315240e28623109219ac6ad88aa93c303c40154849838a188c42488aa93bb37b46a98036938711e45e98c2f0e892376078829a90fb030428f484d9bba00aa424c549061a071437a88471ab5119626d8464908f0d5c13881f502fe08b241dc0c10a35134642484d08dbf2f4c01b43f3933e269433f870507e61cdc58688dc8c7b03246f68a6d065615c431ac1fb006d07160e289748b0f0e4c1ca803689a3271426881250b0d144e31a89c30399108e27b88de8717367c6c541c7959a263a0e2c971038e0c340e28627071625bc47884230cce032c41d87190c5217bc28986df0e2224dc378890b151e18f416a894b1496362c1b8839113ba248231ec5a316060b6c40a889f10d629f4144833d099e0cfc2458c188a2720ec333863d12961df452586f10e5e)) (q (ReplayFast.packedGroup 6 0xbbc5c34c3191ae25dc48583411055301627484eb17a610b46024c2192b613d446b4bd189d213ac66b8bd098370a943178ea88587252c46b82c312412bb64a58aed1215301654d8bfd8a3e34dc28d4b9d89d634640268b9c97270bbc5c94bf9874634a25f7ce5315f52bb615c8aec97d303245c5807d0746013c19280ef00c92f4e27484eb07fa2f4654d851e973f089c0c64b9d89d6346458a8080970f2e1c6094b8b98260bc45c3cc0d0ada37e25b6c81f05651ff63fe87208c2f1e0c30b4b59850a1e4a55cc3590056030455c4b53847208023d5c27905721eac0ba4b4787561d2a59fc8f1059a248437e8279189d2ce623c8744966b0ac469282b490fb1cec39b83710cfa2e720bac70504f20df415c81748b9f1c142e78dea906f11dc43e8836838b30bc3358a09033e22c40e24145828a03ac0e24b1792b224c415c82790682266c4d189011c3e20a43288c2e962b00c4063851b0a3e12544588ad50a8e0ca407889dd162a11f40068200962b11e40fe800e961b1c2c38889ae8c2f185c38147ab8f56313a40ec62110392ace3c0861f09ba2aca582c94115ce00da57ec6db16da1b52573c39f1a392b761d6876d15431a843a44a9985722c54145816717e52a063328e3094d7252c3b1896c853f137414f437586ea390a52cc5f516a5055618581548fbb1d4c3ee473f8afa31da2f6c11d0e7d07363ab81cc81971a8c0658c8d15021d1c2bc8037049e193c7188497103e11ec2f6483d8eba20f24eec0c913b905563b181548dc31cc437045138eae144a527c43509d1112e1c9844a943b1d5c69f473f80621cfa395c7870e55164e2f88cde8217164c08541958bea0652341c5ab0d051c1e3838a1c942b1c3c52c47778ad61dda0b2c5af02c9283613d8e8694171c2c7074a038aca373a4fec4dd1a7527d60da8c3691670c2c4594817877a205a37fc55b0dfd07be3ba81ee93730a1c4dc49e9806a35f24e8c7311c650fee1fd8c96932308ac659496385f6342a431c03d03d521262758a0b09d1018637486eb00c1211e4b6875512f10be617c8702903b0c04381481784620b0c466476f81da047a133c78109ba099c38147258f0a311237fc4eb09d21dbc69642bd8f0a08ce17f870280c301843c08233188a2122119c23300c21e0443184eb10921374133c2670b3e165c076810d0281099e3c084dd14aa165c04e8d3c846701843c089d084630ae415e88d280c30184103ca190d422a843b685730e9600dc08a81190a3e146c24a823107fa28fa0bac6e704210186030896c81ff03fc108406180c225c2071c2b9184101864bb89790dda01843218175112e24dc4b7894b121609ec1bb851b01562a646e88819103a197432f88c11176081c25b406182ea018417582ff09d62a6c28d40618f062742025c04b01c601820bac9e90f061d4429084fd12e208cc4c7893b13221c944a6826712c60cc41bb8ebd096a22bc34588170dfe1bb40ba46ff862a040c2ac423393d21e0c3a885210dda1bfc42384eb069a12542a380f101da24dc11e880b046527c62fa8cc293df240431788e893d327a437688630e0614844b68643126e243c180823293d31bb4431870305fa276e487896c846725dc4bc88d71296242c72a823310a52656251899493a3218c381499589361b72487c977126e243c4bc45fb8bf623da4b2ce951335243e3aa823c917f056c00748638cc6187c423c84709d5216e3ab894e909b39f449b484994f6211e2748cd706991fde4b9867f12f1198e03887510cc50d3628b834d0a3d0e861d080368b730a04385833119960dcc5fe4231898a11f207cc3c1078608c407c87f6891312242dc483f921e168c48847778eee32aa026c04d15fa147c24a851a888b11143a5410f821e0464053483b85e605dc14d474d88e227d239ac26f07c90aa639a899e80e301c44ba41ef8d420e7c3a640bf892a147a038c0bf055201c430c81ee89f31c2c27c45db90d6297c43f85da8d770d5c35d483794122f4a038c07112e91cd65b4892c8dbf0e7c5014071817e01c43ba82a88c770b544314071817e01c41544639874e27a2154c56f055101c605f856f00e1176e3838b51117e2bc43298cc309120cb406f821306461e340f1883f0c72315c31d4071817e1ae403881ef13c62e6c1d48d19006d0a862ed82a1108507be0f780be8d9f2184478407180e2198e28780be8aeb0eb43a4450f978a15bc69684ea888b1a841d7c3af006d0aa663e8e6d0ade2d92038c0bf0ade01c405f87670552227c52f83d186d225da154c7730bde1bec5db82a911550da649b896f12e6194c183cccb12950aa63118c13136d087609e859c840b0bec1f64071817e1a4c10280710c4602fc34980cb03df1dcc4554071817e01c43ba81898d26032a038c071017e1a4c0c481ef043a27c44fc86471ae21b7c6c0421d80e21bd20f7c071031202fc6f080c1017e15bc05f8c7d14d6284a0c4c0bf0d2600940c487670ae61d1c3a485751c3a143c397821d13dd062605f82a90d2630c40c4836903de15cc3a387490aea162c01b41ef817e20ec56a82a906d21a4c61881890d9e07bc4fe8c7d1ade0f42154c0bf0d260aa2038c0bf0d2601c4102c6c3019504c61cf8a0c819715bc3a34071908e216c05f884700e2032c18386270cc60d840988bb7004a0bd402f813913a104c603880cb060e) (ReplayFast.packedGroup 6 0xc9a040c08118a200da030c5eb1a0e1792027c04f0dfe013c133855b00c1099e375804f0ab613a413387850e4a156c275849d0622335c2998cfd1b3e26c4191839107262f4401b813f0976167a133c04f0ab613ac37584950c3e099a24ec0c70232325224ac04f0ab613a437586ed1a821ba41888cd70a4214dc67e851f1362031c2fd8bd10c42175c4bb83d3092a0d044a544959c3e125445a8811093917ee027855b09d2335c28f80c7062214dc2908d410dd2304c0a087810b3e13542fd8977129625e44ad8b87116a31322fdc5fb006d18863c0881c8bf70bbc5fc45db89aa167a2ebcd971412192a1c5cc6d07160ee2264cacf0992257a2e7c1e304b113262fd8992893b25c44a58b3f1215125631287230e42194c42d44698e0a336a21cc75716910e2e12486da86431c14552419f81f60f0a0a2c27905721ff2040c081018e37b4762800e810300c40198b38809f013c2b78061187a1ba437680810eda39b43a5408180662c52027c6ed0dd2013c0a28bbf13b5019612a864e809f05140cf8065064202042b685710dda1bac3c18c650c3e005c0278649006e07dc1c9826d0646367c1a884950939013e2b8856d0016032401b8d1702a2139c0274081864202040cf814518ca3012190c0810dd201940cf814500360c842a4856d0ae21e0c6a086ed0dd625dc4b684c9037610e40058865072609b41c5825915fa1c0422583ed1b3e0d4c18f814308da018c052851d09ce378a1c5c67d04a20c8c19685cf071510e621c8469001d13264b68977006e0e4c0fb8323065a13242e7c75513462404498899b12ba1932264c38b08e71fdc4b844698f06032401b8151072609b41a9832b04a22bf438084ed07da01cc0a1438b87a625e4551873686431ba4032819f028a0c4456a86ed0dd606341c58469072606f40b0832118bd11a61c5800d01021bac5ad86e912ee05143c1831109fa325406084e90a8e107421c84c90976128c36985ef12e20f6c4bc884712e6176c43a8afa87171ba41888ad5010205141c58395072600dc1008469001e10cc274446981922fb4662438b81021bac5ad86e912ee05143c1831115aa13f46f6831d192a003c06084e90a8e107421984a3093600dc13689950db217bc33e897107b6211c4b985d70bb621d2040c6e9033e05141c58c6508d213ac68c8bd3153611cc64a8009072a020224ac18d170511ce00780490c7a0e4c4ee438b8dd205141c584698ada15c401b83d18726308a1c5c3d10716003441b8d3087170e2c33489c3001d0e2e1c5831080cb2efc0a2404f809e0d4c032431d806600c406387450402125418e43d18c7a03241ca839314da00da1c5c547038b0304413851e833f05141c882eb150e01fc1578c0d033e15b41e88036833f05141c881c50dd21bac6a082eb055e063c543807f181a32545cb819f07a62d6c4bb84730ea20fb41f4826d065a367c01b84690a2e14841c589890eaa268a1c5c7510b9e21d41c545cf90d6297c391895d0eaa261a239c1c5028a0e4437486eb05d630344bb82af033e2d6c64a8b97031e25e43c183e9065a330c45a887712e20e2e38184e90bde26f20cfc38b005211c40cf84a3196a31c21e8c247049a0cac5cb878307d907160a282eb150e01fc1c8888b18ee2fe46768037001e11cc28f851701821ba42a3849b09461e0c13a86210db905160a280610a921ba40e286430dd635042b885cf07a21c5432188af148621222e7c9770c86225c2e788c1109322b44bc45cf912e190c52f88191bd6194449b88b309f2078c6cb8646838b1ba432186ed028a173c0e2444f80f20bc422745cf8dd2190c3758d41028a01842b8856d0a920bbc01b81a9055e173c4bc8977173a0da22e7c371006e190c4bc89770b9e38c23d0c26b0352077a227cb6d1819071648787a0828b05143748d410dda1bac3218b130dd2190c37586ed1a82262c30f81451716005c0e283d3089e152443283a317d2212421484590802254c4d18959120226bc4d4899b06822c5a4a9c977173a330c6f583410e36254c5a8894e973b22bc52189710fea25ca424cd17001e139c74f444f8dd61bb437488491a322c546fc81af157a350c0c641c5889e21940e24b178bea3b3a551caa3198505460a88328931705143748d410dda1bac321898b16272c4c4bc82c107b52c4e4bb864318ae15242b68571192e2c5c01b498b8dd2190c0a28b8b162625e44a586eb0dd225dc6a08341198622d443689711842261e47a898b130e194c56d4b878dda35041ed88d7159e2a3c02a4b138dda1ba462b8865089f0e8c61141a38dba1b4c1258276828b25e45c386ed188a1ba463e864307a6068c2a4856d0ae2113c3768301002a00dc13581450fc62c4c054824d00e6379403141a38dd21bb45ce8d1909d213ac1808b15085201cc01b800f04d6068c3f1444f92e2252c490844f06fa30c2622cb870dda1ba46a0864318fa32ac0e2c1c51a32311263ec2ef18ee31f45fc8d1900fe00da324c00f010219225c3c9790dda2e1a661cbbb196725cc329896e970f2e1c37586e90c8632cc1e98d41129625bc4b9892112ee0d04578837d04f20ae42da4cb38dd2350462b8cab8a9215b42b88c97929624844bb803706fa30bc2e7c6510b9d315e0e28c56970f2e1c646cc2112d931f62758c7785de2fe44324c57906e311658a8036970f))))) (q (q (q (ReplayFast.packedGroup 6 0x65c59449c385ca3032315c89d1486227c422862a91670054459481389e62522039c42900e517765a588130bb916060b3800119220a2406d8580937b20cc45740e9802a304c03c8b09022203a2121c73704861cea4dac2fb14c926ce143832f05122a3c4b749b18e92132c3a549ad806a0ee24d4c65b068e2eea2eec2c9032e2f52258ca970d1212c42ee49638dc609f413f8793138e1ee434585d892a70b4410848bf8cfa2d12459c4dd1ad1209e13a86231711202e39c8c0318d520162a488a28fc70df415c827901fd1cd630f8aba8da31374306845a84df00940fa880480e7005417b807700e609bc00746bf80ee01cc2e2800e8d5f139c08d80608d0310c4308860989d21274030811b09d9178e51c8c4300ee2b020a0c6e505ae0a2a076c5970b3e03b40a044ef88c61a0431b44d38f0a2f3225fca630df5115e2a68a1c885f247465d892e885730ec4598e88884f136c0d14327817e2b42134c2391a4e0c92113cb7b1d121ce2102c1ad1465021e13c886910e227643f88a4d19ca072c043828c83a72f044bb418b98260acc15885670ac6207a07fc34101fd049e30985e2821f0f041e1825d024d01966208064813f005417d82ad04ea33844b180370266027c114821b044e043c0e9409f802a012413a82fb19c2258c0d3826902662b84156802b03160c9c45f842b081a115c213820507de0464077809e884f1afc304432785f601644a94269804e00a426c818b082219cc1938456837f09d43f1406f85f61aba024c04905f60054052882700b604cc0df826900de26b427742698092005417d80a500b6188c17d801504ea134c0ef896308b6056c213800e837f00546b38049104e04cc00a82fb014a016c03789ad009213b2037c1770da200da024c62300ee01244d48d5f135209a44b1817700e626b2024c06f05f6005402f808f04de01240df842908b109be00681770de62ac401b842d1a2d06fe024840b06c200ac13781be80df0bec00a8615055a01bc01b842f08b612fc53f406f8c2a0bec00a8d4900de0464099800f101610ac02f845b08b212641b0873500550ab60d5826903bd06fe4d881df07ca0ab40df49b1806a00c413481df103e0f924d4c2fb002a202c22d8459027212641b08d0d0055254e03781331755219e25f84cb0b3d20de3788ca48ae7320c275455f9022084220ac37d148a35d2103c70d1675062610384150311143e33588670da9081e20a8573082a143c103855f17be20dc01b48ed874e1d2a2bac8ed05be234a287c2070abe1054287456f873e0f9a287cbdf04ae1d1a20ac773040d08160998204869b1a842ba4207840e1d4428742078ade081c1a6897487571a7c6d2434d8ade13a41a6842d11550db65768920869b15bc1b68037069a2d9420a434d8ade0eac1a648378232045441b8a3e87570db42b78037018e0eac0068bfc8e03057c0db46af8fc6258c0ad81be8d5701d438045fb834e312a1b6c56f06da013c3578a1886db25d42b789b10d5617ec0f78b9b0e8e254c540836d075325c44a5892112de17c46ba436d875224dc4d886ab06da15bc2fd81ef17360dc444f8a5f103226cc385894b12420a044d449b3913a27643558b9b06e207bc2fd892f12ae0a041628b1e92a7254c3618e3093630ea401a856f069926a61988c3286db15bc1b6498b927624941b9894c869b22ac5e284eb08520d324c3c2c513690db63508a068457184c2f540eb87ce0fb46cf8361045603ac1b6495f8dfe25842fe899292bb23c43dfc32f0f7d173e12d85ce8bd318542f4407b801e01ec2754953806200d40e28d768d971b2c1228646921f363c37d4837906e147a1d4c6a107522e6a038c60d00e10eb61d68e9e91630bb400a87a090c309ac65f485b937226cc48a4849875a373241bc4c107fa2ff2413c2fb174d1fde43088fc8e8b332428b851b08e202ec5048e828e030b9415841e184e205fc0f046a78d4e245a37fc5f10bee257a116c34d09d503160628bfc83a709bc1f281d304591a9e4a28e4312ad1a7626f86d68c9b26944cb8653135519262fe85ff11dd0d361a6847d17fa009c69745e9835617a231ec1290785189634c8a188bf70eb43a74145868205122f5c6a71959178e0d682ef077f0efc5bf45d78d4e193a1d5c0c7075600c411245c595be00da24ac70516321cda040c081009e182c24e849515be1712262c95706fa24ba24ac04f010215c4305849d038a1254007803718c62a4224ac60b093a002c24a449d898e132c2f244959b920182112cb53065502fe12582470bcd0206040804f017e182c3c0869b09aa1b6c369822516ad02fe040804f0c16125405f800d15be00dc0638bfc817f013c0408495017e032224ac6911ab60f8e0fa866b0c8d03266e484e8817f032405f89fa8103013c3058aab01010c9e2f186d684cf009c1f140818dd20204027860b038a0e54133431d898a1304580431183e20ca205fc0bf1641099e3768b14838b018440f8a290bcd0206027860b1556020456f8037018e3252040c2670f061ba46f6804f0c16020400781c515aa0c740308037085609b434e8afc84cf1ba46f6804f0c16020400781c504ce0ff43a2851f0d3a03042f38547048e128c24d86d6838b145c28d80c700c20ff400740819bda02040e28a0884cf1ba456a804f0c1617ac2f2869d1a0e080406386ed1162) (q (ReplayFast.packedGroup 6 0x1514012867b0345019630f878109ba1c0c50d8c27013a168456f86eb13fa167c263809701360bc417c86e91a2a013c23d8545004a039c0d1818d0cf610a42b38e57006e0e2c762806503f12b7e01484a30345286e26e87810c3e005c39a845d07f2286c56bc6eb08312b563a48d450e8d2b460428dc690c701e46068c0903fa37e45568d6b0986193a3a2c61304561a4455588650e8a00da405c6910c8d0976166825d06fe1a1c405468d8cf21ed4630868c8c0f015c00088628ad328e403b860709d109c62b482708da310c436845b584f21c141be85b513992ac629587ac952f0cb419b8323126d2a3612b8e6694ff21ac549425b84b61b6253dcbbd1a3215ca039c429085a005403980a5014e016c09a8177156200da538cd63006d29862b38b22833f0e040cf4a4599821c82221c76d0886348c5ae4a1b804e136c24f8c1493f300546098b0b11622eb40888036937f1e1c13a84dd1ab926d62958bce8e6717d413c816d051220244018a0113b22c3c39989e692a71dcc5b185690e8d233e6b98036912f159c69546b18daa220c358482f85da20ba24ec4ed09d201dc24e46bf886a10dc35f482f80f220ba445c63313851dde3c3836107d20f9c09e876b84e600aa3a5c8c3118221dc3cc8a5f1c961bec3268b4e8e2b1c5408980088e2b3ab408980cc8df32a5c3448c728dbb0afc13c810688431a2421046cb90ba143c62046c18c1e09d465c86d70f0e06c2354c37d12a519e62ab83810e75182609f878713691456174818a89df0bb40c543b18aca13a427587731a590ebe218860885b304fc17483ec81a30b64068836389de1be216cc945045a062444240d181a219e44a38769075d0346333877f05b2251c5eb85351d461cbc525836308e2034428a42d98efe18a43bb82d8875f0ebc349866713f238c43b583b08cf31c4449b4671896a08dc3da462b99fe304c0d48a728c2309d426e8623104e1b7433386710cf2275c56b83f3843a04f426583f314360faa2eec68b0bb917ee3ee859313c917761bf87388abf0bc40d58079181a013c2768c13098e04742bd44ef83121c52074c2ed01d113162b4874a85b32c143548c5280fb01f472b410f85b2043a0efc2b903bd0b1e386862a810f0b1c04344b18dee1b821c2c7110709113e2fc85dc849716ac27740bd84961b2a05bc6a30c89003e05e800e80fb02dc007406380fa003a02cc059001d016e02d800e807300e4007400b8016018a066c00b0199002600480cc876b04842cc43a1802a26fa1b4c4c5135d09c65a3803684d71dc4573826b1a3e2eca135c77115ce1d1c3a586a9074105564bb896b126e235c4a5815512d908c6183893681a333f4068422d961a225c4a2418b80f2062a0e4c5f5032e1fb4407887511820724083819509622c42101c197057617d453041df8abe326a0eec27902da30e20ebca8d05110746108834117cd06ae1788c131376074444581aa83a326ec21b8c13023a113a0d5cdc909ce0ed2064c231119e240c167891c801b013c064800d035635e2006c04f0c2627ec062800c819300340278ac1018b01dc644404d8c2229fa006cbbf009e077400689cb170215c4560400d809e184c006826b018a003400c81d103ae09ac0408271040607740b0400d80320774376804f024e184c0ef804d001a17ec2e28571010208b2026c04f06d2156c53d80c91ae601321b4c2b7031202042158d390dd20f4c321897912ee0da42da892083bb013c30981a7035603120e8c04f0c2609ac0e881dd034e031602780c51556372452241d1809e184c0e88d790d821c0a4e8c18912f103164fd8571001600cc0624983886a17921e9c98303121ba41e949838dd2118e5778463134d06f612981bc92ff1a4c40bc5650e8d1c4e4428eba88c71c4c4c14231902e08c4483446188c6118229ec53d149524e6519896a909b21344bc48e7806600c435843af94e2368c1a683ae8ed71d2408e87468df324e44a0871712fd1b7e12a82470da9184630884311396132c52243df8ee233a21cec13f0f0e0fba06bc26d073e0fb203acbdb17ba01d447a80d70ebe1d6447f89010ed61b7c5de40d780ea239c16b88cb17ba2f6c15b80d711d608f41ce8c0c81af239c16b88cb17ba2f6c15b8c7880eb239c16b8bdd17b60adc37c8787119604fc03a80d707932b445ba40d7919604fc55d83df006e135403a852111ce23fc06b83e906e20e741c8890111d6274458e88af14861cec2a48d6081af23fc465813f15760f7c01b84d500ea1484196899101ae0dc41ce83c9120238bc33e846887bf2dbc4654075827e2aec1ef803700ea04fc64f8daa95a30d8c6ab4abb84da3752552c77f0e5d15ae13b86d680bb017400745698ad215ac01b4aa3856a179c03f8ac0877f06b430783be81a335ec06849ad806626b2406c6a510192a6e1738a8695230e8c63a43b9806600d41db411586520c8c08a83b895030d541914269975e09a2536c1fd06510e1634583850e7108763c3821c94cb16b46084a63886a13a42b18a4589da1abc2744a3f976e25d2512ca250c7e13a4276811b0c1a1272303c607093b12740304a25886218fe5128974892f125c23d863e946715344b64a29872a0c8a50ec6331b6518fe31f85e494331a4433486d709221912503ca730b3127ee555803693bb19a426d86d293b706b4307885c938f) (ReplayFast.packedGroup 6 0x140c01681c10a61040610a85b70c62198205ac6cb12ea082c1de881914fa297c385833704f61d4c39080b50a5e03543de8315056e0dc460682be816b297c3a98cf70e160cdc390848d00a6085440c827b0f2a1f5414780030382053c023c84b071600b4000814d06260c5c1c380b4805b014c52f8cf7042a1c2c19b8721091a1ec43fc87ad0fc21e543ea881904f605cc57881eb008e02d4016810113610a3e3a9857d05b20bc2105c6cb0e32082c6fa85a900060704147838b11b213dc4bd428f89fa16a43658719041637d446b8a5f19ee1c2c19b8721091a014c10a8a7d04f60b5c5e384f70951082e2d4828f041615f453e8a5f0e160cdc38c830b0ea61c8416c844d094f1ef4178444d8f0e0a1c15b8e970b5a01d2178c70b00a6297c19b872119ee123410a857d071612a216cc05314be1d4c67b82150e160cdc390848d103229f431d84b105aa282c3de88890c0e0b62147c57d00a629f452f870b066e09ec2f785a90ea633dc390848d042a0a3c31d84b105aa1ef451788890f3218b2147c7530d960a3c465838b05e223621c5c05314be33dc10a870b066e1c84246880b15610a3e0298a5f0ea633dc10a870b066e1c842468a7d04f60b5c5e384a910161eb2105c20b0b5217bc25386cb14be1d4c67b828f00a6297c3a98cf7042a1c2c19b8721091a29f413d88d705ae2f1c517896b17ea1402147c6510716198c2268cb2841713543c38a5f0e160cdc2d4875319ee1c8432885210da6132c2cb408d827e02341ce4053898a1b2c13d833714fa2d54147805100a6082c4ba46078a0612a22d6c2750c660fb43dd8137137e00dc00c87a084171c647058ca3050e0b5c3a98e3d17ee2392046c4d511061b6c45e89910d65014e53e827b066e0a3c5aa881914be1c2c67b8721091a037402985b3011a082c3ca88890f8e16a416b884b0c620c5c01e805685b3297c67b86cb10321c2c13d884b0dc218c427c42bf850e0b5403a82bf0b59082e53e827b066e0a3c385881914be33dc1058317007a1e9c08083710e4203745aa8719050e0c2c2d482d50f520afc16b807500ae1f043e780b509fa28f416c85ad924a24743048e9685b3235c4a581d304ea1e1c16c45a98d9625d2046ca7d04f60cdc1478a5f0e161c8406e8cf716aa1b2c40c80410b52082c3d383170202140c05a87d30f8a02322d4c04101ba12343ca87c7011b015c16b897480a729f413d8337051e297c385872101ba2d5402980410b52023402b45a994be1c2c19b872119ee1234262881904f61f043e387cf0f2a2b2c10587a713360c5c1c385030169014e53e827b066e0a3c52f870b0e42037467b848d16aa1b2c42585ad05ae014c4cb85a9159916b6385827b1096297c67b8cb30c5229f419b828f0e4203742468b550d9620641438607132e222416a8e5d041601d44ed8317132600f42d785ad17e5181e52f870b066e1c8406e8cf7091a206413d8acb0f2a1ec43e387f90c0d202e52f870b066e1c842958cf7091a206413d880b130126c65ff84f89303053c42547bb87ce376407544c58f761a7c0f284c5151a294a262c7bb03ca1dcc35084c48f7707943b9881683cb25b452f83370e161b2c0c489d313021494391875f0e3239ac3a888190f76269432c89f3094e26c41b884f91416079405680af138127ce6ac8c6e8f771b2c4e987191cd61d443dd498193021d7c4bd49d38312297c38583370e32074c390480b8a0630740a68a0c8f771a4c3a48d231ab1053e10a8db7029d1b2e04e89790d961bac40c8a5f0e160cdc38c8d1503a61c8c58e865119661d44349874906e21eec27c46cb93a202764e9880b013a013c3988a5f066e0c2c4238cf70ca20f6c2d98cc30d221e0c30586cb0c8d274e1ed880b013a013c53e860b057a2efc498c8d712620b4c478480b9016252a04ec80b12961cc452f8719013a074c4238b1c813b29f404e82b705fa0f6c498c9d31461027604e8785025902761ed897110161cc4385827b0b46212c4a5896b14fa297c19b827b050e027458e8847177e2a3c4788b55051e0aec169805112422fdc46b409d8f06206453e870b066e1c6413d82870616074c2818315177e0dc454788f1013a2d5416988d69017206452f870b04f6285c1bb8c4d0ca213e450581e313e616cc659880b12e2013c2d1893112d527ce52f8c4d10320ddc50580d5142e123413d87570f4e1ec444386610c521bac659453194be313440c83771416035450b848d0eae1c2c13d8003109615f428185309263140c42549018ebe28f20a7c5b7029d05960f381648e6b14ac25f467b84da1e1c09f839d07da26446df44d7805200942a2445185361066379818688232cc438e43f9866212fa1f4c931059224021c5c6050cc50be606389f285e3183c33141f988aa1174218866283470654345837f1979063626b841108b901f66aa807c82771ba432140f3926e08b419b87fc813b0af417f813f07da0fa46ec8223005603cc07785a11476114400d409b9bf20c8a04bc45d08b60fe456b40658c3e1e0426e8065012e00a425081a2812f019450d861f0f021c0c26e8097158a165c04e813502762eb439a803707f22acc3398418812f019430f87810e06286c3758ad307f21cd404b84ec80cb286c30f87810e06137437489fd184e02742d0859f098e1bac56f8065064e36e401b86910ac2))) (q (q (ReplayFast.packedGroup 6 0xdc2bd80d78eea035a099c027027213ac05381330af600dc3ba826d0add04e620e80830dee01dc2738715006e07bc0a8804482630bd4047829b00be1bc403881d3086a012437b81ed09d213b42a48091026207e43798d170bde136422a84010942124c3068c8106e206f46b581610c8a093c2318bbd1c1623543a5873a8263102c6d48454811f017c0148049083205f40ae815b02720a6402f802700e21bc4490843500920bd40418179011e04c45de4179826601dc051413982ba05f402f802700e21bc449084350092020c37b84e91a56272c20e8009065204e4022ce0b008904e63ba8d23062d023e0a48009065215ec26184cb1d96193c17c405f80be13b4047805f00e2060c0dd804905ea01dc2bd8bad097a132c0488453053604e4379818682730bd414d82211b4d023e274805f80e206ec3788921086a012417a841d086210a4216805f041204e401584eb011e244c0bc829a84131bdc70582f501061bcc02284eb00ee113401b405f85ea15ec2738133023a028c1f2805f0ed506ee17a81bb177a0e7c1148139005609941044229977a0e7c17a8db4830f339c0c341bb89d234ac1164183830604e4099802b037608a4274822d885a0c5a114c13900560bd45de8265073e08263ba83e683771bc437b8e0b026601c4490843500920bd4041860d0c3209cc0dd83e7041215ec01b84e90726086e20e8044841310b427481ed045220920ddc2730c1a10d42f786f10dee382c37d889d1486229450080710266248402482f501061b0c1ea86b9037613a42a4857b098607b410d864b04120c8c65b4209914625e20f6c4a7053506ee35c86190c1a10742168045006e1aec0f681bb04b1060e17a8183085210b422481f9014e02a403b805f006e00ac132817907ca0fbc361858a83071bc417a86f703061d4470584e901ae2ef20c1c5ef00e21bc421a86fb113a290c27482f50a92060c5de839f1901060e4c28c8106e238a2038c2f5030601c41b086f10dee06247058209088e386401b844d086a012427485490bc609b41f28371031208b437b8e0b0de6363c37d8e2b1139111e03b8a5085f308b437b8e0b1b1e1bec44e89d914862294500889f196e010c4bc42098312248421a80490106107421886f3008a0be42514045845a0112038c1830de21bdc0c48e0b00e107e602d8913014501c601482f50dee01c426c81f9069e0be422684a310ca114c24f8d8683f3178c0c4822d09b21bdc0388189124210d402482f5010607e4051820908a6107437980448413009c6978493093e14720fcc4d90dee01c40c480830de6011420e845b012213b2022cd8f0df6227c452889d1402290c4ec889b008a0a044e788a30706010c08384b5000300045f14045927e24f44e388ea8087206414089cf11460e0c3178bcb020e12d45f1802f008a010c3fc884b16fa0c641048c4683071bc437b81891c16248421a804900e2114422c841d0862060c04786f31b1e1bec452889d1402290c44d84eb100a24da0c1c133085a00dc13684290862107437b807108a204e40c48921086a012417a81f906c200ac14d87d702f2060c49b89131b1e029437d8447114a227436b8a01148619f44e7889a83f310c420e86f700e2114409c8921086a012426c84b10a9213ac04981f90926127c28c44b183121bcc49b8d8f0df6229444e8a011486228c44d44598312382c038845108b2136422d809309d9116609c82f506c2151c01584a7053605e427680931a5e244c5ca8458894f023c27644518266128c228886509d111461a7804905ea0e4c0a8832303da07ec0fb8ab908a237dc04c8dac89470d3c214842d006e0e4c0a8832303ee37da246c8850e4111be46188c10f32297c37d8ebf1b1911361c98323048a0f9221ac435059224821d9c13f0766327a21ac04911e10ece26e8d610cf629ca1c5c5631ae50c5e0f78036860332cc5d042698ace2b02115cac1158d085660b88aa83fb185462441d58e921d1c7188bbc834f159c52a4115981a304c10a89ba82230a0c5ac40c383fa07d406180b908de00aa079c0310066026c08a40c98c4632e2062cbbf0c262d340628435086e08ac01b81270dd20c5c309869110ba069c6aa8a5d019202042b887451d1e0ecc3a6876f0a8d03263748d5514ba190c34886ed0192074c4bb84eb0dda35043748d45022e395c028826916be03ca062c22b0c260c0434885e7034e260c61b80c500ee13ac08b81111cae029c02c81d516e2286423d431784562ef431243158eda0402178c4310ad10b6656c84e884e31dcc4a98b630d3e09c215fc9bf0c2219dc52541bf85f606fa007c00f00550a3e0d68ce0842b131c319420b8e1a1cea0f5c52109462b2423441738c362a2a0a7c5f90df5040634c8ad481ab2fac38a40b5831e2172029c1370b2a365c7174047808e14ac29487b0808f1c8438e83450cba1ec2016c4c512f2011c0168a5f0e160cdc36584c5016a328c3908a7d050e1cfc5ee800305b2129a023c02d14be1c2c19b86cb098a02d46518721103229f413d81c1008e03543de8315056e0b5c4dc82d106e23034469404794be1b2c26280b5194633dc38583370e4212340298215103209ec3ca814f0faa011a016ca5f0d96131405a8ca319ee1c2c19b8721091a014c10a881904f625541bb84f91416053406a87b10f2a221c42c81011096) (ReplayFast.packedGroup 6 0x25ac384894b001a24844bc8939153a230452f8b2d1a8101360af83a1175100865d0871f121a0d044a6400d8102003437486ed0dd6350447883db151e0084026894b05d60e4420c8d9b150e3b0c0c781b312ee25ac38481ab0d0201fc03188d712b600dc16980110c020e2c0e581d312da211c3f68a5f01ae2e846dd847519a1013601086ed001a1ba44bb83db151e23c4040896b0e123504093860b12f21d5c0d588d7009a07e44ad807f0c02015452e88b503a62cb2010c6e912ee350406a8065004209942af40218dd225dc06a894b010225ac3848d4100ca25b40e98b6b115e20cc521800d11e20f6c53586ed151e235c169844312f224e401040d5801a02043c180d506a1049e1d3843504c9003637482ef077e25dc0c0804304ca25e4535894b1a82157c00640438dda242c093824e807f1d9439c842508d100ee01f803a800329d41408001008512f64e18d0f00f215dc55644b18ece1132257c27f0f250a3e173828e87130e2466742d98eea0b645de86a119510b663ba82d88957039400444a797963662251ccb3199503b626e80ec892b22a43ce889d13b2227c40c83730929128636a858f0dad1256140833116ce2e94189818f0b9d026e04d83a187420caa0a9c34103be09e40a943f38d6a1adc3c3867713ae292c29f83f28927190412c417384ea05ca034c62f18ba01a44ff421d89ba186436941098bf21a0c2d587530df22d2c2d387f5021212aa007c00f0c89030e3c3872b0e5e08744eb400f83f607d4061803708d627a4007448d84ea0bcc1f3446f8cba1e42231c5a30df217ea22cca7318250e7613a839c88ab0e8419144538ee6280a1a6c767069a2ef45088a0f1a1d11462d78792871f00bc1c740218e1e2cb4544834103ae16c414886e504fa1424283849501a612bc010444d9a462d8c5ae4379904615d20cdc19b06f20a8a142c7b9050a1f2c03644398862183457f8a6300c613b2213c2c506fa10942bf8a9c884b23243ce88c687c3262427b84f311be03a44b0424f80ca1eda0dec2fb13d505d617084db09aa18cc3bb403d89ba1cac64f4021989a22bc41987050e760e04121834107c21ee43e88c1d0a1200f43fe827f016500360e0870506821bac006896d12e2235c5e0893902560b3c6268495148a22bc45c88bb0d161a241c084f51486217c3ce802f15ea0f1c400842500420982091c123070220c20b0c3410eae1c1445a88c3189a1c7c08d852b030501963758064828b248437e80a986fa077a032c0a91a2a25e44b8804f12d6252c1a087570e0a25bc2d180650c42235c0a2892102ea0df427f8cfa828b1e045c840659a2a25bc027896b015214a4295897912e2252c1a087570e0a0a1c4788a8f00ca2b3c16681a30a26256c3ca878d0f8e046c461880700aa340a08dc679111e1ed2054cd1512f225c4027896b12960d043ab8705050e313445a88af14be21b443b8a430cf2223c1ed87810152256c2f9811b172223c454782cd03ae100c4b1411b9a2a25e462688bb0f3a22d440887570e0a248459f8439028a0df415c862115a2235a054c94b1a2a25e422680e31241002e027801b05fe28ec15e813f014e02a408d800b14dd00ee01d82a4827300a421340f18c8e353c36c40a981521b342cf84d701e223ea062cd65006d002e09f807904da0e741f68b9f01de06f412781610016244a006c04f018a003204bc61f09ba04e42698725002e158c2b38c27012e00dc2508ab2889b187c3c0870317260bac03240e384f20df407140d585d60e4406a82b1055e0d4c38a8ec5152206e21a8c2eb0722035415882af06a20d4c38a832b049a2c6a224c7630fdd111e3e4854b0a9e2714036892283ab1a4c0ea44358eda29a2132c76d04ca23b2156c2ad006d00f601e80d3016510661ef877105d623b46cd8a87099634821f2c33b17e90f8633c824313890f5626382b3023a207a1e5c24d0e010e860728714873f10cc5c642d585aa05b4524879681c302840708e5687271ec440043598ce20f1214fc0790c460a7c45883a1026a357a18bc5a302da09e415d828910521ccc53e865f039103561758a87072203546e042f98dd2261214cc7550f3d0a5e1ca8d96830b21540c24265874e2b7431c811b022e2cd20cec7b90fce067212cca4b154908b662189cb1472183434d86ae845319dc397422180c6302210dc3a30fd1083e01a869f0ad5082648980a083f32aac5608d47006d07be0b48347140907b61ac81508377363c20841838cb619643c6417d8a1a142c60e85270f5905e619f863c82bb2ee44b8415b8572084440887aa827318846328064826732cc20881318c9225ba06bca5f12ee0266659871c8127261c1fc40918db236fc13b408f91fa265c4d589a50c9a267c57b89f080e33a4c4d1405f8c46114a022c2f5076601141a78361065a1bc403881d3124210d402482f50dee1bcc14b893702f20a042f1805f1b1e02a4052808f07c20f2c033803701222a8470540918df6227c44e8a5f13b2123415388ff032e268202fc32d010613642f18d8f011e00dc02f826d01260f8427684eb08922d842bd408f926e1bdc68d8d191c1626142378549097e228c4d7405f8dee00dc09c80d709d2382c10d404580e21bc4490843500920bd404186f700be023c14d8131083a10c421686f30266026404884eb0272083c2bc80448273)) (q (ReplayFast.packedGroup 6 0x13c455404d93c633bc0fd8037177a013202ac003147d013e30c818905b2013c24884b908f60fec30e85cb0de62152027c6d7048a086413b801508b6117421683fa809b11d4260891309e1010e33289ec8067000c4ba402380461d444768b631779008e0018023009e0e9c0c482710066010c0e9804d006a026c1268d0100f202744ba404d874e062402a804d1a020a545418113177a0eac01b40438006013c37a40338d321ab46d24023874e0ad401181b50109008e00183a705620adc15a818f009e06244b5800d012e057c5d481a50656010c19682950066045c6d288ed04e219f4011875100d6265c5e188fd122a05b40474097816a0e9c15a8097037102d6001804f074e0ac415a824d06460a5437a409d856e0034171890f113e297c04c81c680ab089402a8454812f2ef40018a9b04e239ac1d382b105da0b8c15a81ad056e013c185829d031225ac0068da50cfa1a7c01b80f7004632cc01088b50f3202741558096813b1bec44985f107c1008e4cc80231341025e0018e6b031225ac398800d135626944cb864d133e25544c68bc311c21c7c383812b116e29141ec823b04960e3a042c699177a3692035cb5b121e363c44f88a514be28042ec89a106022622027c00300d6302c1d3804f056a09345d482b104e2025c1768a3e80d70e9c02782b500d6057c126831f044901ae1d3832b009e01ac027808501ca19cc13883a705620ad40c4803500620eb412a8247036a033404e80b50c32386a05ac6d70b96126426f844109d902761498184812f06e434c8bfb1b4a131c2f68036810b2124035cbbd09d5013e1d38189009e0e84191404f8006013c1d3818900aa00d4128824d048a369407e8d0100d60c941e6895300c61bcc273807904ce0c2423f861b07fe10342e3869c80d706241d3804f00aa09446d28245006a3ab438a802708fe09c427383ff081a171c2e0869c80ab089410080250e29013e1d3818900aa07dc02740559bb6010a027cbbd1b4a01fc4ef4043864612ac1954023800619f44d5844505620ad43a882b70d2d003e00786468023016472b400b80162ef2006c00d12d61c244bb400d831225dc3828978801707ec1d1886080071bb400580230f06182c00681010005003637586e912ee008c005860b057a235c02a804311e2004448582d3001a24dc01687ed12de2a3c4988601039620240c7886f10ba0fdc4b94043977e008a001c6e912ee002c0118783121625e44b6812d0046003449b82fd0005002e027800b00aa10ec0118c2105fe185c005857d00461ba40e98977121625c40068937008609ac4238bbf0479010e4b7800d126e0cdc011804319661c8c45a8bbf10da2b6c478400b92da25c43db871900461e1402a843b0dd62efc00584c911ae003449b87b7121600b43f6833704f6008c4b58055077a010c3758bbf02ba25bc4788931151e00441698803039620a44218193091e3074035405592b6015416c802280ab1bac011800d126e1ba45df86ed012e25dc423823c80071d540014043801a24dc38b871113a225aa011c0550c160c54011813b12f21ba44bb800d126e1c2c37680431216252c016882d1182214c25b854901c6068202ac6e912ee1bb40218023001a24dc485804f03a629ac4a587ef04f625ac45a880708ae25e43b6808500aa235c16786eb172226ca042c76d001a24dc375881d0d9e25ba040c18912d50156161805480cb05f4291850a80ab008c00689371d360552021c96d0047010c011894a808735043db800d126e34544bc809d105a203c02a894b0086188449082c311ae18bc3f1808515d1015600689371a2a25e43db894b06ee23c4376890b04f60b341ed8a8f03a1008e68a87b70eae25e2006c0550dd602044b888f112de17d43748977088625e402a808100460034490897312e223c45a586ed10ea29fc48540558102060402a80650f6d01560c08054810f1fe40f440818f6e02044a5802312e6003449086ed12160ae41ed8653088625e43ab85b481030034340895b030223c43c1860b0466235c00889210dda242c15d82790dd225dc1de802312e602044b583d30dd60f6c65985a50c022a3c0ee8a9310e2021c3f88a4d03220a2460e834700d71ffc0e740238dd6008c3db806b030201940068921004634544bc87b700d606044a5837d0c261bb448580b503bd01ae0118081001a01ac4b886910f02182c4ee85e5024e179a035c0230f6e1734035806580ca3502035c0230f6e1ba468a89790f0225bc47885f5001a1bf42e6892101020be41de86ed012e242c0058a8f12b609e415d831711ae0d241a38011010e080c53c87eb00d628b452c88c4804702044b5800d12421ba44bb870912da01541de818111e20354375896f0dda168c4858a8f04f20aec6758979108e0c5c1a48347039221ac52f8a7d14ca212c267829909c61e34011878b1072160427a840681ab1bac06a4127879611ec32740d581021ba44bb805512e2049c4bc8939108e25b44b587090d220354677887d0ca236c446040d5801a2484040896b0dd225dc4b88055024e25bc34881d30e121bb44858279030223c415d8a8f108e075c06a8a970796338a093c6a307bd035e0fd8c51092e175a06ac055030200342c38b3d1019015622180548077252c48582b906da05e401d8a7700ae360c03640558dd225dc535808103a6) (ReplayFast.packedGroup 6 0x1a6440b40a385f60fbc07780a28573020441b425399fe094c4e14003920e03a40018bdd05ae13bc46940938ec2024a155ca6b0461003e677800e855313f42a2400989fa0022150c4fd08fd0a6628e896a852b145c4b542938a3625aa141ce8f12d509ae6fb896a84cf3a744b542658a7625aa05dc0bb12d5093e288896a818303044b540c7818e25aa126c46d12d5092e29c896a848f15c44b5423b8ac225aa119c55d12d508962ad896a843314dc4b5420f8a6a25aa101c53312d5080623b896a83f715b44b541f788f225aa0f5c47112d507a63b1834103cb1c64006872083bf1c640068ae483bb126c0f5403f8e0a00fa0adc37d02b501ce17b807283ab28b415041d38eba109a049c70b0125072e386868c83930d8c2c141c786720f9208dc70f023502363c3808c83730ea401941b78eb610520d5c00d0d4d06865358dea80d71c2c03540f3945203ca0c4c70f0cf106163ad85dc82fb188c4fc41798efe0f2204fc615013d05c61cc8d4c82df1dfc15f414786de00ca03ac075013903a60a382d1129a204c0018bdd028e0b4416b80e911a5057e28f896a82ab241c16e88cd17ba000c2778147921a241c16e88cd17ba000c0748c0e82771c4439d401192260042001c00310b504b6001863e824f000c512411780060aa2089c0030b850446001892a81fb000c70540f580061d02071c0031cd5035e0018d7e819b000c47940b780061b8205ac0030611027600188fc8137000c4aa409780060c0a047c00306090216001892c80cb000c3c4404d80061bd2023c0031229010e00188e08043000c4cf401f80fe2aa2005c693016a03342268085011e013c00f800b099a0e7a00fc0030312074c1de8e6b001a284c3a78549016e25da005c693009e02141de80b5019a002c00f841f0312023c2a085770e9e278c67786470c8a003c18d846b009a00ac0a3805d01e9002e0018693016a0334005844d061600cc00f81c10136023c0278085077a39ac021800d031225ac314885b00ca008444f86fb012e17c437f80471125025e027809b0066033405a8989084613cc4b08047985e29ea010c003077a216c0c4896b14be011c0108989153e2442023c903153e2492010c3bd031225ac52f802114fa1cc431480970e42149429585291122243432f8c9d04f2011c3d6888d0139025e52f886b077a06244b587310c520cb41a08e35068a0d0c41f865d0be2011c3d6888d013a0a0c088809702e21d3c2018a131a36242204ec5f10df622744ec88a51402212c0cd8c1d03322e8c59484b30d1d019600183bd10b639ac006898f1332268449789170be2168c13c86fb113e2274454886b14fa21144258a6513b21e7451584e30336035c19f809d183213dc243848b0b7a059c60e878f0fa61ffc223826100ca0dec05940d789c609e45028167183a1ffc11a812902562a62066c0030086013c04780850136007c01980d703820ef4735800d031225ac07e80e3113e22744548a5f13b21e740898127019a045c32f893b13162494023833105020b1440083c103360982093c08f12ed045e001804f0086023c04283bd1cd6026c00f803301ae06244b580e3113e297c2928449126d044e0018e6b131226842928a4681fb000c1de8e6b133224f444887ef116a1e6407140d7877a032e0018a3f01d222aa005c01f0d26002c6d240b7831225ac5de809703f627dc196864b01561c8422f89bd0a15007e34980b7019619d4001869301961d3c2a480b701360214047800d009e010c0c4896b003e035c07e89c30226236c4c6898f12760b746c7806a8227032c0c4896b0d26010c027808f010a026c05b874f0a92007c06b80fd138600cc0068d8f09ee208c471806b11a103f600183bd001a03f448a8917120a363c5ee806a81fb000c1de8e6b01fa1c4c45a88070f3204044cb87f7128504066c78e4681fb000c4d5894513321efc47f40d7809e023c0c481d2803f000c11783bd1cd60034209801f178614944db890f12761254492401f81ae000c4c6894311fa0aa400f844881af0ef46c78093136e243c0dd8e69127624f449f88eb123612fc453865f0cba10ec0cb834510be1e445948a4109661342065c0b7016a38c205bc693177a1d3c05b8d4b0006026c05a8085077a010c349842d098212ec313864b0dae086410740b7977a13a204dc0b50d26062405b8cef18a2278c5de8c37013636946508d04816f02d405b86930c8e06240658c41049a057c014847b169a183c06b81b681cb297c0c4896b1d42240449d81e51219035e5de8c7f0e9d032e001804f157e1eca05ac1890cd602d406b80cb0d86125c42e8c411445035e00180b50cd619a4328808f009e0214021869301ae25d40c480e500f213b423d864f188222ac2168d0f0569039600183bd1cd6038c44f8a5f046225da071c3bd0751035e027805481ab000c02e86f4819b332c5d0893a816b013c349818913c61134361809b016a000c2bb8d1909d213ac44a8cd70866289c48940b58d26278c5098675006d027616285f10df6227c4358d110b4616ec454879d113a276442282791606059c0b7884b14ca066c2718c1d0f1e1f4c3ff87ad04c2148c27b848306f6111c059850a8137035c4fd4097977a1d0c5d8408f8cce1d9c0ea408585b2252a035c76107f1010e021804f8ee625fa021c0330d261994322804300aa)))) (q (q (ReplayFast.packedGroup 6 0x230c3cc84f7102a235c41788f0810f25cc3868029022212dc39d893706e21bc404380f481bb2a74461879909ee13cc40a88d712b607f44784087855e06d41234005805228cc0024035842a0152002c94b01e6034c2a985510a9200a437880e9022225cc4b7897108e600d44858a410be20c2c0db86fb1242227c45280dd10d621fc500837f0a8600bc043800481bb037427b840881f300bc0928801062103d660984eb036a01fc46740f381a613dc27988d70bc6256a06ec5f1166e2fba069c02912d90346137824904ca0d74060829302a2091a020c0cb11e100a601989790052010407940af8eb63aac49f89111b321ce411b826280831bbc37886291296242c3ad800312de02bc4b8815d0be21bec44f889d115229f440c8a430f3a034c068893706ee09ec19787a9103612dc721820d0081034e4a5875b0de2242c00186ef12de02bc4b885f10df6199c3bd8375185e1c3c0f1837110f22dd43978d9d09b60baa057c6ef12de1bc4485894b06e6276c4ae893680830c4c14581670082141406980f8805325e4377802881230b6c0a7403592de25c448584730be2000c59587e48053252c3ad86f1005225cc4b78971121611cc2f88003040e1bec2a488a514020fc2014c0f3005200d4378894b08720a743ad836312e625bc49b890b12b616941bb80030bfa1bec0f8889f0d0a1a1c53e881910361ea47218167180d00d6014877b0de2083c1148225029a304c1498157171e13c416b807f006900a601486f112e625bc4a5890b0b4a1d6c001809106e20e041bf84390666256c44f889d0bfa21ac53e8a430a86072c07a88f1151e2c0c20186550f1a0cfc1448b070dca02bc06e87b90aaa0b1a07ac60f035a2a8a048c75b08720ccc44e8a430416152418140298de21dec107823b15822a14081872f06b636740148b9f09b604e40d780350122178471b80f5049a1292081c23b041e275c39680c102a208cc14940f380661bbc4bc894b020609ac07986f1028e18a412d842b1a72089c0ea8920844f1d6c44e81b883ab1d6c3878a4313b20af41138a750312061460d82a30f7206642ea85d30ba230740ea425b92421d6c135870f0de2051c1be81b903c71d6c333877b113a22a4521879d0e7219f41f18b7504b5040e07986f10cce18a434883730c8e10ac0f186ef12f2252c06889371a7217340a3875b0666227c44e8819148627641898319044e22b453a832f02062b8c5e58902857b1d6c52189d90312129a079c9790dde0af4079894b0eb606e4215836c857b03cc21589790dde0af4378892109ca051c191894b0df609a64b788150bfa23c44ad89cb04d20b42191c94b058a1d6c2e68363113e227452189d9044e22b453a818906ce1b8c5e583231b310d9e40c836312e624dc34382810f72212c60e850506f50af63bd86f1041e08940a682bd04530d9c11440f392f21bbc07984e5129624841be81b906db1af444e426b8ef6083c112814d156e335c5da40f38de21bbc07984e5028e0ccc490894b06fa09aa199c6fb0bde0ebc555812d026232bc064426b8e1e2274521873b0a9222744ec8c1f06d903ce3bd820f044a0a4c52780c104d60ccc07943758cce1dec10781a508350dce34886670ef631441f18b750e5e367426d89dd0c1e03c21b2c973064716944b7423b841e031e063823b0525096e397832d1b3a0f0426d825a863708946094209802a0822167cc8b07461162066c09b059e033402184ef01390c461e28b41078508ce119803685a310c42f48a731395034638880d084fb23bc277891e849319b418d41f18fca248446187990df604b416d82d111e218ac485414d844a083c14a400786e6001a057c27d095d02b638b80af06e9001e197827b0e2e29f440c8a6510961ea41458e430626138c056814d09ee001c3e386c483b3020c05a41a583d60a640bbc365018e365a001c2d1000503ce0158d9d03e203cc1918225135a11f414a40f383e20c440798008823305dc0d28ced0566076408c8249076d0e66387854d16750e3e10082948717080c17e836104e619ac02983ee83b707640ed862300310dee0f3831886df1b1c36183e686cb03041a48b7904d50d463608644869307dc3224347805a35421a1cc5101910cae5398a6311310c56352831486370c6c322431f8c8a0f8c18dc1eb00550326539857280df01bc06441bd84ea275c3be81bc862f1afc24e41bd86ca06f218ac2010c890c2601580c105250c161008233052906fe0f58294813f29cc2cd406f837e188c13a825500de1a6c04f42f981820a62111cec305f100d601b8ac10fe500a601a84d50d361b6436982230c1e09da012c029004a0aa2181cc1302590c0630281f885ff176c31942fd8406086401542f9991e00da177c7870e5e2dd42c685890e5609cc265863307d50bb60bc849282e71e1c0b942eb94e6165a128c26d04a21b6216bc4d504661672166c4dd16490b0e695812c857f0d8426d8d60857b13a40abc3fd02ad093e11284ea833b117c14a41438efa1bc41aa8cdd15020c94132824b157a031c127802b081e3334139803704d60f9c1f58433028602542784005938a210438685a513922bac00283f515f6177c2fa819c855f304c03c8e75048d06d665783a3036a02d41574247848e07ec01b41299386094c1db8b731a550496094812513c90aee6e984f081df) (q (ReplayFast.packedGroup 6 0x2294500809f113e1f742d1886b14be054c454879d005e03ec1c084ad07260c42017c0070be2168c37c809f01de00bc1a2880101b212fa0a9c0070cbe1c7c10985ba829f001c2f88a2f113a290c4528a01113e1d4c0a7833b0e69053e0038a5f0ea6087c2f885a30df21f742fd8bf51909050e3c38d970da61b5426a87288273001c517889d14861d4c08d878d068a1cd2095c317049d042e1be815281e3194465986910c8e1914085860d03621644078410b8c8e143c36a824504ed015e3078a630d222d342f58b33186e29cc03d401d803a05a412f833d05220f1c13f812f0f86015a081c189039631841bf8a20801b04f400640f981be16ec2448213095103d6003819e81df001c23140d182fa0152061c787027e2aec22c40c184ea209c3c382e7024a076c0d48d0714e6346204fc0070d1608fa037c0c1141205da036c22509ba2adc2cc82930f0e2e3a029c4dd156e16840858a72809b0014026404f8d22183c2f58b33065500f62fe895a80731dcc0774035844a272a006c3530205001e00680058dde1bc401a800501a2001c333804f0efe01bc01c4007800a199c66e800716ea1a541374039807214f45ba827300a60fbc1f58e31007a1c9c064808e807b00143bf82ef05fd00e633380050efe1cbc12c84db0c82165c09b810b07ba30d201ac03301a200e401a812b12f100d603788f112de01b400280d10efe027c09f803506aa2084002813f0efe032453984d510ce030a01ac06d12e60a7469c80d1000a027c09f80830bfe051c387806f077a1694485816d126e113c4b8803d0036256c07a80f90fda203c5ea862f0322019c60e80a10ffe014454a880910de00d42de843d039d03e60b685a510d629f401a85bd16aa0a34202833517e21b1207ac84b1086203c401862f18b60a3201ec005027e1dfc71684dd0c1a00f45ba83f3087d027e14e8731000a03443bf806f011e25cc04f8355089604b426e8d6314e600dc06189cb11cd027e037801701a224dc227812d0da225c2036c06d01a2001409f877f12420ba455d8179013d022e17483b280db01bc478897311ae034407a896f00de01d400b80d1000a0ef42ff812d1962242c49b8a8f12e209ec03684e309c203e4434887102ca1fc45268c1d185a0a343ff808b039d03e613d843b0b4a16f42dd84010caa321c203841d106a2bec3c5887b03ce064c0ac406d926e09ec4b885a50e1e01b4421887510d22bec2de841d0802321a07ac92101f200141aa877f025a137407a882104a204f44eb40d18de2034206dc055008a22aa068c0330dde036c0408139028e01bc4bc8055115624842f1814301a224dc11e875912d9050e0378eb312da1d644b788f11d0225c2068c00501a20a5c002835502860c9406089d6829b1d642a886851675036e06d810580aa03762f188aa81b725b40958139028e01bc38c8d8f01ba18a44bc89210eb2242c4b788f102ba25c413c823d121e2c0c5478197020a0b544528a0509161e6c67a80db1831037603789790eb2037209cc0050223015460989bb00f20ba41ea8c2480df00143be8139037a01bc08888ab006501be0be806e82730154088c111000a04fc0de82fb05d904ae16c8004824b04dc1cd83ec822300140b7812c8207161c1f541018c66088a07cc00507222a0207ac12d01732984538407590e601d2003c0050efe161c43c8a8116ea001a01cc0050efe083c0a68225176a165c2488156800f18d40028355072a1cbc19280b90cd900163778033000a0d34002800b000d00a653284511095001e37880f501d20014485808100722d6c4a5892112da25c401484b1113e001c49b4029805206e201cc92101ea01544558005129600e4258893681eb00143b48d1280db057464c8936807307f4162896f005223c440a889d13b22be40338a38805325b43b2894a800b00cc378806d007200140148111115625e461586ef0e1e015403c88ab0876032c4a58b4301d2363c08088a5113a1e6c521818912da153450a839904860dc4485896f11e225c434487b9056a1e940c780131bad01b63778039000a00a403640f392420b144a5406d806604444bc870f146622ac490894b18562a744618799037101063cc83a880731bbc0198005007201040148111126e032c33740418cce05dc020824b034901065488d9d064a0ca41d281f5006e00ac100826505f100e60028029022222ac4bc8c2b12960104490897906fa00a400286f101d2199c0bb88ab185625e402a811112da25bc49089710372242c44f889d04f221ac53e8a4313b2066c15289e7145600e439e867d069233bc008831e807322a43ce85490aa2154c07987af090213dc3e68d9d00da057c53681f7007103ce2a8855301f101064b6894b124225c40dc837d058a227c44e88a9148627643ce89370fca1c444518b69070a2f2425a80010f6a010206ec96d11e211cc4b885f90731034e4b6894b156a2482002c6ef0009021e2fc88f0808304ac3fd8310800b00cc0028978806b169432b80d2800b252c4b7803500520014043870f022220544b6804111e203740658920806b252c043800512e62274521802902221c3c3fa8a9d12e200d449040879296021c0028029008304444b9896f12e211cc2f88207036e0b6c0208920810f021c4a540d382d616ea043c0d3000a00a4088897312de1c3406e8921010e) (ReplayFast.packedGroup 6 0x24dc0b7875302ae021609b8787034d00a6014803280cf027400d8c0113aa0212014c16f121625e43a980670052148401f80bd1d42079c0ab893f0bee24d205ec7530a4224dc13d833703b6079c028812d12e22fdc058c5f7047d019e4bc816f007e00a4290802512161d4c026843b0afa24dc01683370b6223040f3816300ce01ac0e48557015a15544b8802d11821d4c1c2808b81161ee2056c753010603ea045c85109f501ae30c84dd0cca365c10e86d71ac602f401b406792e21d4c2fc814d00ce248406088f080cf022c1d982fb11d100a60958025009a16cc0a180d7005224640bb8911120a242448385f706ee28bc035889f113a22a40e7852914be290c3ce8067199500a60a180d7025600a44d1816b128e25a401685f70c0500a60a180d7025600940b2816d02f204340de816904f617dc37d889f113a206452181ab015a223c1c284b70a0a02c401487b882cb050c06b812b007e24dc0abc12d12e200b444f8a2f0bee17e40a6827c8287242c4bc816f007e1e1c095804d0ea624dc016812d113e230409f8a2f0b3617bc2a4814308e60692095c90b009a00fc01a80d7025625e449b816f01f700b4416827b1296235c1bb80fa825725e40b7803f009a00d406b89371d4200b444f88c1145e04ac2a4897c825700d426e85990242304c016882d01ae10ac1e18951029a247201ac4dd0f0e327c2cb813d14e619cc13682cc804b00fc012804d0c0a04ac01a812c816f04ac0964025804a00ca038ca5f10fe059c0b28521033900964bc890b12e205bc01f815700e2009402680d70afa252c2398e0d12e60d0405b895b0bee28bc0e588a5113a22a45008a430f3a10840c280f50ab102de11284dd016e0df44908c1314c22ed4127806d1ac610a417e806302f606ba05bc0b708d1055e012803f009a199403782250526086417e831f03ea365c6ed84ea821305bc47889730bf2090c5174071804a00fc02681d3025a08943c3813f1ac2166c26d84d505fa367c2c3830e804b25e401980251215019e66385a71111009601f806702de009475080d700e224dc016889f0df6021c4b8407181ae15f449b802d113e230437d812d09de10ac100815700e10096012890a816f20c429083b4804b019c75080d7007e15f40128109016e1bec105802d010e20b4460899d11f22544755820703dd042601280671d4200fc06b857d016e1bec49b802d118207240848157805a2304407827b01ae10ac1008929036a089c10a85588213089414f806d176a13ac101821902ae34bc0af402580ce3a8406b8629016e1bec084820b005a20b4460808712a203d4012420b926624fc04888ea8213019c06b80b70df601343148ea1007e15f449b802d101e20b44608109085608044948951042a0092100c02d118220b40a68385123a07be07a82128213137430c8665194e02e205bc24b113d019e485816f009a00fc0e981ef0f0e0ef411287530402006c08486fb0bde04b449b8973182604fc13d802d066e166c40788c10a42086417e81db04e60144050806713de02dc33988bf0da9042644f88a5113a00b45008a43127e23ac0848940840300fc02682010ce6086409e86c8840309d4026861b007e1e1c65c86b104ae182409641d38f0e089455b81d3043219ca0f7c1ef121507de1128305052a335c0fb84f100fe119403141ef82de013401f866503a608940f785ef145e092444f41ef8586050a0e9c787044a2adc166827305f9050e3328142807f00fc01941a183061e342948166807f013401f88ab05e2015201fc03312f2074c07e803f009a16cc0d041138402044a0d0c90b02de25b44b8894b11e20d0404885f9113e227445481e714be290c3ce852f0a5a15fc2c281a10fea336444441d392f203f401f823d121625c449b88f10bf21bec452889d0f36290c4ec896d041623c42fc816f077a015427b84f318f6248437e8389042a07bc3da8b1119e100fe019897912da091407e894b0196242c0b78971068224841be80a903a600fc2e881e6849705bc124c02d126d09160c0890b01fa24dc0b7802d12e2227c37d814d115603444904243914a22745008a43021108fe0a6891e8277155c09d414d805a203c1a385d117a902be50486c0800f001c0a64029800e00a2012c007015d001600280248477001c4da4233800a0aa206ac00501a9008e00280228003001c00041d3800e074a084c007021106ee00381ba8133001c04c4229800e1042099c0070265089e0038bca842b001c36e4213800e319a107c0070df1082e0038cf88347001c0d14207800e09720c2c0070309075e00381d6840300141b441f1800e29920f3c007097d078e002842e81d7001407541db800e1ff20eac005082d06ae00281aa839f001c2564113800a044a07ec00501f9072e0038b3a81c7001407141bd800a31a20dcc0071b31068600381a081af001406b4107800e041a0dbc007139906d60038a748363001c37341a9800e2a720d2c0070e6d067e00387388337001c2864193800a269a0c8c0070e750196002806482fb00144974179800a255a0bbc005122d05be002897682db00144d0416b800a26ba0b4c00512cd059e003871c82cb001c31b415d800e1c7a0acc00511fd0436002894481ff197c23740fb81fe02246e340d9800e19742968410813f0434529402f800e17c437d889d1486))) (q (q (ReplayFast.packedGroup 6 0x13625e8002804305bc01a8020801b04b42b2877300190086010800b009a0ec4010808100a2014e4b785f112e101460718cb30df608a444f852514be2534251893a809b0b64010402d805a24f40a9834a808f000c09f82f5014d00063a98a2f113a290c0138083124222744ec8a43113e0e0c00089ce8043008401ac6f3000500c61b88633032215241c7402182de00fc4b7897912e200d40b789370be228bc44f88a5113a297c5008a4313b2087c2c98031004224844268281020e084a01dc003044a1e1c09f82f50716166a01ac16f12de25e44b8803b01ae00d449b814f0636168c2f886fb114a280444e8a43041e227c4358a5f02a622a43ce87dd1296235c1988377005e03d4087403b92de25c401d803f8ea625e201dc9790be21bec44f80350afa1f7449b814f007600fa021c00314c2287c5da403b800632cc170878700760e2c029403f8be21bec44f886b0b46297c0a98229071a057201dc0030f0e0b843288cb3071607da01ac16f12de25e401d8d8f01fa243c44f889d114a280449b897101fa297c10f8a43006900ee065803b01a2257a01dc97912de24dc4b880fd0df6227c52f821f113a290c4528a01006b00844b64031804e053c447892712ca0a041c18bd5000207c4034402d850e000a014c22505fa06fc1844027870e04ea012cba112d9007600481f505f900260638305006d000e0048147003a000c02380cd008e00240a382b70186010c16980250139000e00482b7003a000c0a380c300ea0096026812d09ba26fc01280c10b92017a001c00302a90076019801d00a90096214842d0c660d7a010ca5f0ef22f24077401d801203a40a382b7022900260048032801b1374076809f1469002600683b1020a002402a40118a4a25b2004c00d003a038c485800b00520024008817902fa064c0b6815904f217e40cb8091114a227450089d9004a0f3a008c009003a038c006890b0102252c1a0897112da23c429285f903cd00260b7897100520074006890b001625cc2d58921005a252c4558015001a242c13c804d0c360074071800b01020d044b6852503d2076c0eb88b500a2058c0d88d1b142600443398c29187e00c42e58077012a08e420680090411004627084e300a2020c01380cf05421b1401087c10f1605240708ead002100c63398b85005500b6490827901c6020475080e5126e203c4168e9b129625b45f285250076076a014c01d02de032c006800b0046038c485808101ca227c10586fb12e217e447a83370a4a1d7c04381e6804b28dc153402188522f6200ec2d9001b0134006803f003a00942b38021139604b2012c04d0c0a2aac5608037060201842e287db195e02fc00d8097025a18144c186bf014a13ac02c867309410076026800d007e0074042812d004300c43028aab019100763c3860515562b0401b830100c207142e287db1306179c193826d195e1b7c26d801b0ce603ac649808f0d7e0382006c03312f2242c4b88035005a003406b8021004a00fc0b7857d00d600a400e81d900cd00d64b8816f121600fc026802d001a035c0108025129600d444b80b50116019e03f83a5056100d630c84dd006a2984033834111ae2484054837d0ba220ac510406780ce28ba01ac567026a01dc00a8599000a06344f080a0805b25e44858971011200b40068025007e05bc01a812c811325c4016800d004200fc0b7806b825a0b3c014c95b005217dc5f0402d921600fc026861909ba003406b8021004a00b44b8806b016a005c22d842d085200dc0448113011705144a5408984360882035c16f00d6252c46b897306820224490837d10562a9a044c94b0682235c035897302460704185829d017208bc0b0880710ee220404588c11192297c422879d0476077c0db89a90a52060c23087b10f9e1ed440080b30aaa08d40cd80890281022e44787f50f7215243f384e9083a052c2ef4067913e22744548a5f14861e7411d81df036e061408d85210a5219440c1878d12e633646538121140d00b64b8803f004a003401680d70042019c0ac81130bf201e4557803707460ad4609818f04aa152433a81d480cf00fc012800d005a00d604180d70afa00764a588f1068217e404881e7113e2274454852914fa290c3ce81850312007409c402d810610ec2be829f12e205bc4a5892109f6056c054884f09c613840cc878a8053252c3548920801b25e40068021004a00fc0148395025a159c09b878700ee35842cd811f09b6039c119402982de0034010803f009a1d4c0968787027e03141368821061a0cb454586410bde14840f3400d807e01340108025010a18643c380350052003400b83b3005a367c1eb8994801b00d430c84dd0f0e116c0c6842d046600dc136800c805b1e1c597813f104229ca014c0350f0e05cc13a8827046604f4433800c8043009401f8029011622840238979004224dc13d802d066e203c41688c100ce035c04d8b2706ee074434583c1041a046c3fd826114c2045a033c08b126e011c0148025007e021409b8787114200b4407827b004225e42b3812d1ac201dc033859b09b609d40518232811725e40b7890b126e02f406b802901ee009401f804d0b66022c530802d105a035c21580ad12a224a41088807021502b6016889f016228ba045c57d087602b44b8802d11820e14447808a817b25e44858029007e) (ReplayFast.packedGroup 6 0x223c1be8c4f050a334a009c005136e079c10b8083129606241a280ff01de1e8c76388f90372004c120819e804f0064000800305ca33fc606807900ce1f7a00bcd8f129614a4478896f002e25c428981a30271002600480028037006400a800501ae006c4bc80050bc626dc0008d8f121e227c52f802703ca007604c832d00de054400e8328804f000c2908027001301bc0044027858237ba00dc31b003322ac4bc8005002a035c00c801b0bc600144db80d7121e227452180d2803f0d14077401b8006000400f860d0035007e008800305ca00140008c0d10c60dc46598973064206ec33f80388033001400a8019020a035c4db890f113a290c4a589210352363c487889f114a280452f88f112de25b44b8851301b2065441e401b84560e94355401980060b940008c0d00be37e200ac16f002a001406b8019003625e401384ef03820014079894b145e227c44e8a5f148625bc0e6801f009e02644b9852b0206068200fc96f005e25c200dc03b003100560b7800501ae006400d801512f2007c016895e804f00f44b7401f805a007a010c96f06ca03e200fc001003e32cc0028b5b044a03cc4b88973145e19fc038889e803f000c20f806f05fa002614c800903d607b200ac00300320bdc00a862309ba078422e82fd06d6089414a401b8636006645589790032001406b80050382252c4b78921058a00bc0fe89708033032c002c0050032006c0018001069e22ac09f8787008e208403b80c48033000c0008c7b00890016001800105ea0d3c024839d1155000600280190002003600680548003000400c801f136e001422988ab0002006400f8005009a26da00fc001003203cc001862b0196006616c8004802f00dc4a5400791e20b7c46b4005800e001401840078006001400082b700562e641f480450036001c00c87530f0e04fc00b40198006001406d400782b20b240be40058006001c0028001056e00641bc8c0d04a60ee45b9807914ce016a00cc003040a36cc6d0801907722a32003c00500020adc010800302021a6c21b85631602007c003806308ce1dda010c005045a0082002c005004e00c201dc0031166188c039403181e60002013c00500020adc013803103160de201cc8f905b6254201bc2db11e100c60018005004e18ac000894b05ba235a013c005004e000c000812906f1009e065800582de000c013878700020adc015800517320fa4022813f0ea6006c00bc0a700ee031413683ef07da0cb41b0837103ba1902002c02b004e000415b8515006200d409680030a2a005c0428a1f190e00dc002849f06c208cc0c388dc806f000c0428a1f0a2a005c6438787156e215c53986330fd21ddc205822080631454021812c8057009c00082b7005600c449082cb11ad00c6001813f0c120e74018811d07760d8426d867b0c8100c600182bf073900ae13a80270f0e000415b8515024a05c4538812c804f044406d80028043000c64680791116304c26384ec8033000c17181ad1b4220bc6e180190232018a000c16f00061bcc0008051004200e4455401f80060b841598a5709e20e6c4fa4001803e0144010800101ae00ac44f86fb004e09a4455402b9966297c1184027929217f44a74001807e007c1de8051005604c437d889f14be21ac01380210002049a003cdc50575000609981310036001c45589d5000225e2003ccb30df6227c52f815d06720cec435889d148625e44b789730b4a03e4244800717921e340e38c61033d00ae001805100420bcc3078275115600ac1478a1d011a0062015c0030f0e09d4010860f05e60144015800306c2036c0968787027e136c4ca85a0805b183c05b810480570e74561848d003204dc39382ac804f32cc04c815d01be250449e85a5091200b200fc00b12f200ac00f800b01ae014401881310df6227c52f8937060e22a43ce889d148618a401085cd004e1fbc4a54027804e252c38d87e506ee12dc1e084b5046e2b8a018c02100ae016200fc02105b218a4028801f006200dc098803f007500de0018a090d22183c6578aab1666260c01b805d00f900c6001801f0cd20d84504802105c201643c3813d0eee2bcc1cd86c703f1007e16c803f00420b6402880310262007c314803b8df6227452189d900d6008200fc00300421a4417080590f0e05d42428e7b0c8a191c0ff801f063a39fa018c69106a100ae0018021006200ec15c805102621bec44f8a5f00ca22744ec8a430d22020431485cd044a01a401586511412057410c81e3052602ac49b85b900c100ae00182b90df622744ec8a43113e297c04080210c52173418a86450c8e07ac49b802b0526148475f809303c60186030895880d3000c010803100760ae402881310df6227c52f80650636049a015c34900d200ac74881f3050600da034c349017639fc13340658102019407882aa80b7000c4e18cff0366207c02d8e5a8077008430786910bca260c6578b33186e091c03d40318102008401880fd0076049a018c051004201a409886fb113a290c4ec803100420204314806b8b9a24dc4bc892100c30a041c18227020e06e2018c0030df62274521808105c20184328866904520d84290897900620dbc555822280d31a443078caf16662d344c18247186e35541418e5702be0354057406180060b8418a810080bf07ec6094059820a0082028c22d0041)) (q (ReplayFast.packedGroup 4 0x34004c0d7000600141bc801303ce06ec10b890f113e227452188a51402252c1a2896f12e200244bc401381ae005c4bc400d800201bc0068029002a16fa007c001001a0f44007808514e1003e002812c801b001402a4009831203ba001c01f000600140064003800200140098009003a0e5c025800300360064007800b16ee316200fc0210382001446b80d7129625e44b7801f12e100860c08000803f0b74017400398aa000a00eca5b0005006e41d800280330a6c001401586ae000a009c34f0005003e0bf800280130bcc001400580061bcc000800904e205bc06e8009001600140008023010232cc0718025008222d2004c03502de25e400280d7002a004c098801b136e1bec454879d113a290c4528a01113e297c00c857d0002002400e81e7045202641968651042e007c348800f064a26b41a1401f92de00144a589710312007a00ec005010614ac4a5852912de24840e681890f2a1e341be81a90fb2067c0978358801304c400289b70df6227c52f8001001200740f34009826200144db86fb113e297c435857d000214840048cb30042057200dc01900060b940c54013802a001406b801b004e25e421d85e3000600144db80831b1e243c00b889f114a22740dd879b1402290c4ec8cb30c52004c4a788f71326249c0e181890712) (ReplayFast.packedGroup 2 0x198003006a014c01a816f0002000e00281268003001c0018751089a0002001c0070102000c0028001001632cc0118b99037609c40084007801e00340018009077a001a007c00d1966000c0074007800a0004185800712f204244b8400f800a0154096806d0a4225e43a981bb06f2010c5cc400d801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  intro h42 h44 h58 h59 h106 h107 h120 h122
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1053 u69 69),Z1693,Z2663⟩,⟨⟨(R Z521 u67 67),Z3805,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1229 57),Z1905,Z2818⟩,⟨⟨(R u7 Z700 7),Z4047,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2280,(R u122 Z3093 122)⟩,⟨⟨Z884,Z4137,Z884,Z884⟩,Z1544,(R u44 Z2440 44),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3602,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),Z1752,(R u120 Z2691 120)⟩,⟨⟨(R Z575 u108 108),Z3860,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1336,(R u70 Z1950 70),(R u120 Z2841 120)⟩,⟨⟨Z739,(R (R Z4066 u42 42) u106 106),Z739,Z739⟩,Z1468,Z2329,(R Z3181 u58 58)⟩,⟨⟨(R Z924 u3 3),Z4156,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1570,(R Z2487 u108 108),Z3351⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3663,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),Z1826,Z2736⟩,⟨⟨Z616,Z3882,Z616,Z616⟩,Z1380,(R u71 Z1997 71),(R u120 Z2894 120)⟩,⟨⟨(R Z786 u72 72),Z4085,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1494,(R Z2376 u106 106),Z3246⟩,⟨Z951,Z1609,(R u122 Z2581 122),Z3412⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3763,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R (R Z1186 u8 8) u56 56),Z1860,(R Z2776 u56 56)⟩,⟨⟨(R u70 Z661 70),Z4029,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1402,(R u57 Z2081 57),(R u57 Z2926 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4107,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1519,Z2412,Z3277⟩,⟨Z1003,Z1629,Z2630,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),(R (R Z1717 u2 2) u42 42),Z2677⟩,⟨⟨(R u44 Z540 44),Z3817,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1291 u58 58),(R u6 Z1923 6),Z2823⟩,⟨⟨(R u7 Z706 7),Z4051,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1427,Z2299,(R u57 Z3111 57)⟩,⟨⟨(R Z895 u66 66),Z4141,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1552,Z2463,Z3313⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3613,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R u107 Z1774 107),Z2700⟩,⟨⟨(R Z579 u108 108),Z3864,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1347 u59 59),(R u7 Z1967 7),Z2846⟩,⟨⟨Z755,Z4071,Z755,Z755⟩,(R (R Z1479 u89 89) u125 125),Z2337,(R u122 Z3197 122)⟩,⟨⟨Z929,Z4161,Z929,Z929⟩,Z1575,(R u57 Z2497 57),Z3372⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),Z1835,(R Z2749 u113 113)⟩,⟨⟨Z625,Z3886,Z625,Z625⟩,Z1384,(R u71 Z2003 71),(R u120 Z2899 120)⟩,⟨⟨Z792,Z4090,Z792,Z792⟩,Z1500,Z2382,(R (R Z3259 u123 123) u125 125)⟩,⟨Z973,Z1615,Z2586,Z3424⟩⟩,⟨⟨⟨Z477,Z3775,Z477,Z477⟩,Z1194,Z1880,(R u120 Z2782 120)⟩,⟨⟨(R u70 Z670 70),Z4033,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1407,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z856,Z4112,Z856,Z856⟩,Z1529,Z2416,Z3293⟩,⟨(R Z1025 u5 5),Z1636,(R Z2643 u113 113),Z3506⟩⟩⟩,⟨⟨⟨⟨Z161,Z3575,Z161,Z161⟩,(R u6 Z1073 6),Z1731,Z2681⟩,⟨⟨Z555,Z3830,Z555,Z555⟩,(R Z1295 u58 58),(R u70 Z1935 70),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z721 71),Z4057,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1439,Z2306,(R u57 Z3118 57)⟩,⟨⟨Z900,Z4146,Z900,Z900⟩,Z1561,Z2470,Z3320⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3619,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1113 7),(R u107 Z1780 107),Z2707⟩,⟨⟨Z599,Z3874,Z599,Z599⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1976 7),Z2858⟩,⟨⟨Z769,Z4076,Z769,Z769⟩,Z1485,(R Z2351 u42 42),Z3211⟩,⟨Z937,Z1581,Z2511,Z3378⟩⟩,⟨⟨⟨Z421,Z3727,Z421,Z421⟩,(R u71 Z1152 71),Z1844,Z2753⟩,⟨⟨(R u6 Z635 6),Z4018,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1388,(R (R Z2034 u8 8) u56 56),(R u120 Z2904 120)⟩,⟨⟨(R u1 Z804 1),Z4096,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,Z2390,Z3264⟩,⟨Z978,Z1619,Z2601,Z3443⟩⟩,⟨⟨⟨Z503,Z3783,Z503,Z503⟩,(R u120 Z1202 120),Z1886,(R u120 Z2790 120)⟩,⟨⟨(R u70 Z677 70),(R (R Z4037 u42 42) u106 106),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1411,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z866 u2 2),(R (R Z4117 u42 42) u106 106),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1534,(R u107 Z2421 107),Z3297⟩,⟨Z1035,(R u1 Z1644 1),Z2649,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3591,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),(R (R Z1744 u66 66) u106 106),(R u120 Z2685 120)⟩,⟨⟨Z564,Z3839,Z564,Z564⟩,(R u122 Z1315 122),(R u70 Z1944 70),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z729 71),Z4062,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1454,(R Z2324 u105 105),Z3158⟩,⟨⟨Z913,Z4151,Z913,Z913⟩,Z1565,(R Z2483 u108 108),Z3333⟩⟩,⟨⟨⟨Z368,Z3641,Z368,Z368⟩,(R u7 Z1122 7),(R Z1795 u67 67),Z2722⟩,⟨⟨Z609,Z3878,Z609,Z609⟩,Z1376,(R u71 Z1988 71),(R u120 Z2890 120)⟩,⟨⟨Z777,Z4081,Z777,Z777⟩,Z1490,Z2363,(R Z3233 u59 59)⟩,⟨(R Z947 u67 67),Z1585,(R Z2562 u58 58),Z3385⟩⟩,⟨⟨⟨Z448,Z3746,Z448,Z448⟩,Z1158,(R Z1849 u108 108),Z2761⟩,⟨⟨(R u6 Z648 6),Z4023,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1392,(R u120 Z2049 120),(R u120 Z2909 120)⟩,⟨⟨Z814,Z4101,Z814,Z814⟩,Z1513,(R Z2404 u43 43),Z3270⟩,⟨Z998,Z1625,(R Z2616 u59 59),Z3472⟩⟩,⟨⟨⟨(R u107 Z510 107),Z3789,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u57 Z1220 57),Z1895,(R u120 Z2794 120)⟩,⟨⟨(R u7 Z688 7),Z4042,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,(R u44 Z2243 44),(R u44 Z3071 44)⟩,⟨⟨Z876,(R (R Z4122 u42 42) u106 106),Z876,Z876⟩,Z1539,(R u107 Z2427 107),(R u120 Z3301 120)⟩,⟨Z1043,(R u65 Z1670 65),Z2656,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1054 u69 69),Z1696,Z2667⟩,⟨⟨Z527,Z3806,Z527,Z527⟩,(R u57 Z1231 57),(R u6 Z1912 6),Z2819⟩,⟨⟨(R u7 Z701 7),Z4048,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1423,Z2283,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z889,Z4138,Z889,Z889⟩,Z1547,(R u44 Z2446 44),(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3606,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1097 70),(R (R Z1768 u3 3) u43 43),(R u120 Z2692 120)⟩,⟨⟨(R Z576 u108 108),Z3861,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1344 u59 59),(R u70 Z1951 70),Z2843⟩,⟨⟨Z745,Z4068,Z745,Z745⟩,(R (R Z1476 u89 89) u125 125),Z2331,(R Z3183 u58 58)⟩,⟨⟨Z925,Z4157,Z925,Z925⟩,Z1571,(R u57 Z2490 57),Z3352⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3675,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),Z1828,Z2742⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,Z1381,(R u71 Z1999 71),(R u120 Z2896 120)⟩,⟨⟨(R Z787 u72 72),Z4087,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1496,(R Z2378 u106 106),Z3247⟩,⟨Z952,Z1610,(R u122 Z2582 122),Z3413⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3767,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R (R Z1187 u8 8) u56 56),Z1866,(R Z2777 u56 56)⟩,⟨⟨(R u70 Z664 70),Z4030,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨⟨Z845,Z4108,Z845,Z845⟩,Z1522,(R u107 Z2413 107),Z3280⟩,⟨Z1004,Z1633,Z2639,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),Z1720,(R u120 Z2678 120)⟩,⟨⟨(R u44 Z542 44),Z3823,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1292 u58 58),(R u6 Z1924 6),Z2824⟩,⟨⟨(R u71 Z714 71),(R (R Z4052 u42 42) u106 106),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2300,(R u57 Z3112 57)⟩,⟨⟨(R Z896 u66 66),Z4142,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1553,Z2464,Z3317⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3614,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1103 70),Z1775,Z2703⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,Z1354,(R u7 Z1968 7),Z2847⟩,⟨⟨Z758,Z4072,Z758,Z758⟩,(R (R Z1480 u89 89) u125 125),Z2339,(R u122 Z3201 122)⟩,⟨⟨Z931,Z4165,Z931,Z931⟩,Z1576,(R u57 Z2499 57),Z3373⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3701,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),Z1837,(R Z2750 u125 125)⟩,⟨⟨(R Z627 u69 69),Z4015,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1385,(R u71 Z2004 71),(R u120 Z2900 120)⟩,⟨⟨(R u1 Z795 1),(R (R Z4091 u42 42) u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1502,Z2384,(R (R Z3260 u123 123) u125 125)⟩,⟨Z975,Z1616,(R Z2590 u113 113),Z3425⟩⟩,⟨⟨⟨Z480,Z3776,Z480,Z480⟩,(R u120 Z1196 120),Z1881,(R u120 Z2783 120)⟩,⟨⟨(R u70 Z673 70),Z4034,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1408,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z858,(R (R Z4114 u42 42) u106 106),Z858,Z858⟩,Z1530,Z2418,Z3294⟩,⟨(R Z1027 u5 5),Z1637,(R (R Z2644 u113 113) u123 123),Z3508⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3577,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1074 6),(R (R Z1741 u66 66) u106 106),Z2682⟩,⟨⟨Z558,Z3833,Z558,Z558⟩,Z1306,(R u70 Z1938 70),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z723 71),Z4058,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1450,Z2311,(R u57 Z3122 57)⟩,⟨⟨Z902,Z4147,Z902,Z902⟩,Z1562,Z2471,Z3321⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3620,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),(R u107 Z1783 107),Z2713⟩,⟨⟨(R Z601 u5 5),Z3875,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1977 7),(R u120 Z2887 120)⟩,⟨⟨Z771,Z4077,Z771,Z771⟩,Z1486,Z2357,Z3220⟩,⟨Z939,Z1582,Z2541,Z3380⟩⟩,⟨⟨⟨Z424,Z3733,Z424,Z424⟩,(R u71 Z1153 71),(R Z1846 u108 108),Z2758⟩,⟨⟨(R u6 Z638 6),Z4019,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u120 Z2043 120),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z806 1),Z4097,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,Z2392,Z3265⟩,⟨Z979,Z1620,Z2607,Z3445⟩⟩,⟨⟨⟨(R u107 Z504 107),Z3784,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u120 Z1204 120),Z1889,(R u120 Z2791 120)⟩,⟨⟨(R u70 Z679 70),Z4039,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1412,(R u44 Z2240 44),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z868 u2 2),(R (R Z4118 u42 42) u106 106),(R Z868 u2 2),(R Z868 u2 2)⟩,Z1535,Z2422,(R u120 Z3298 120)⟩,⟨Z1037,(R u1 Z1647 1),Z2650,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3593,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),(R (R Z1745 u66 66) u106 106),(R u120 Z2686 120)⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,(R Z1316 u89 89),(R u70 Z1946 70),(R u120 Z2838 120)⟩,⟨⟨(R u71 Z730 71),Z4063,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,(R (R Z2325 u105 105) u125 125),Z3178⟩,⟨⟨Z916,Z4152,Z916,Z916⟩,Z1566,(R Z2484 u108 108),Z3335⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3644,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),Z1799,Z2725⟩,⟨⟨Z610,Z3879,Z610,Z610⟩,Z1377,(R u71 Z1991 71),(R u120 Z2891 120)⟩,⟨⟨Z778,Z4082,Z778,Z778⟩,Z1491,Z2365,(R Z3234 u59 59)⟩,⟨(R Z948 u67 67),Z1586,(R Z2563 u58 58),Z3386⟩⟩,⟨⟨⟨Z450,Z3756,Z450,Z450⟩,Z1163,(R Z1850 u108 108),Z2762⟩,⟨⟨(R u6 Z650 6),Z4024,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1393,(R u120 Z2051 120),(R u120 Z2910 120)⟩,⟨⟨(R u65 Z821 65),(R (R Z4102 u42 42) u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R u107 Z2409 107),Z3271⟩,⟨Z999,Z1626,(R Z2618 u59 59),Z3477⟩⟩,⟨⟨⟨(R u107 Z513 107),Z3792,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1223 57),(R Z1900 u69 69),Z2804⟩,⟨⟨(R u7 Z694 7),Z4043,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,(R u44 (R (R Z2245 u42 42) u43 43) 44),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z878,Z4132,Z878,Z878⟩,Z1540,Z2432,(R u120 Z3304 120)⟩,⟨Z1045,(R u65 Z1673 65),Z2657,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1057,Z1705,(R u120 Z2674 120)⟩,⟨⟨Z528,Z3811,Z528,Z528⟩,(R u57 Z1232 57),(R u6 Z1914 6),Z2820⟩,⟨⟨(R u7 Z703 7),Z4049,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1425,Z2289,(R u57 Z3106 57)⟩,⟨⟨(R Z892 u66 66),Z4139,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1549,(R u44 Z2448 44),Z3309⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3610,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),(R (R Z1770 u3 3) u43 43),Z2693⟩,⟨⟨(R Z577 u108 108),Z3862,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1345 u59 59),Z1952,Z2844⟩,⟨⟨Z749,Z4069,Z749,Z749⟩,(R (R Z1477 u89 89) u125 125),Z2332,(R u122 Z3195 122)⟩,⟨⟨Z926,Z4159,Z926,Z926⟩,Z1572,(R u57 Z2493 57),Z3353⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3686,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),Z1831,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z619,Z3884,Z619,Z619⟩,Z1382,(R u71 Z2000 71),(R u120 Z2897 120)⟩,⟨⟨(R Z789 u72 72),Z4088,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1497,(R Z2380 u106 106),Z3257⟩,⟨Z953,Z1612,Z2583,Z3415⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3773,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1191,(R Z1874 u5 5),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z667 70),Z4031,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R (R Z2086 u42 42) u43 43),(R u57 Z2928 57)⟩,⟨⟨Z847,Z4110,Z847,Z847⟩,Z1523,(R u107 Z2414 107),Z3283⟩,⟨Z1019,Z1634,(R (R Z2641 u113 113) u123 123),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),Z1722,(R u120 Z2679 120)⟩,⟨⟨(R u44 Z543 44),Z3824,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1293 u58 58),(R u6 Z1925 6),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z717 71),Z4055,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,Z2302,(R u57 Z3116 57)⟩,⟨⟨(R Z897 u66 66),Z4144,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1555,Z2465,Z3318⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3615,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,(R u107 Z1777 107),Z2704⟩,⟨⟨Z590,Z3868,Z590,Z590⟩,Z1365,(R u7 Z1971 7),Z2849⟩,⟨⟨(R Z760 u8 8),Z4074,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1481,Z2343,(R u122 Z3202 122)⟩,⟨⟨Z933,Z4166,Z933,Z933⟩,Z1578,(R u57 Z2502 57),Z3375⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3703,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),Z1838,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4016,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,Z2005,(R u120 Z2902 120)⟩,⟨⟨(R u1 Z798 1),Z4094,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1505,Z2385,(R Z3261 u125 125)⟩,⟨Z976,Z1617,Z2594,Z3427⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z3778,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u120 Z1198 120),Z1883,Z2787⟩,⟨⟨(R u70 Z674 70),Z4035,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z860,(R (R Z4115 u42 42) u106 106),Z860,Z860⟩,Z1532,(R u107 Z2419 107),(R u120 Z3295 120)⟩,⟨Z1032,Z1638,(R (R Z2646 u113 113) u123 123),Z3509⟩⟩⟩,⟨⟨⟨⟨Z187,Z3579,Z187,Z187⟩,(R u6 Z1076 6),(R Z1742 u66 66),Z2683⟩,⟨⟨Z559,Z3835,Z559,Z559⟩,(R u122 Z1308 122),(R u70 Z1940 70),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z726 71),Z4060,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1451,Z2317,(R u57 Z3123 57)⟩,⟨⟨Z905,Z4148,Z905,Z905⟩,Z1563,Z2476,Z3323⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),(R u107 Z1786 107),Z2719⟩,⟨⟨(R Z602 u5 5),Z3876,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1978 7),(R u120 Z2888 120)⟩,⟨⟨Z772,Z4078,Z772,Z772⟩,Z1487,Z2358,Z3231⟩,⟨Z942,Z1583,Z2542,Z3382⟩⟩,⟨⟨⟨Z433,Z3735,Z433,Z433⟩,(R u71 Z1155 71),(R Z1847 u108 108),Z2759⟩,⟨⟨(R u6 Z642 6),Z4020,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R u120 Z2045 120),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z808 1),Z4099,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1511,Z2396,Z3267⟩,⟨Z983,Z1623,Z2613,Z3446⟩⟩,⟨⟨⟨Z506,Z3786,Z506,Z506⟩,(R u120 Z1207 120),Z1890,(R u120 Z2792 120)⟩,⟨⟨Z682,Z4040,Z682,Z682⟩,Z1413,(R u44 Z2241 44),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z872,(R (R Z4120 u42 42) u106 106),Z872,Z872⟩,Z1537,Z2424,(R u120 Z3299 120)⟩,⟨Z1039,(R u1 Z1653 1),Z2651,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3596,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),Z1746,Z2689⟩,⟨⟨Z570,Z3858,Z570,Z570⟩,Z1322,(R u70 Z1947 70),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z732 71),Z4064,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R (R Z2327 u105 105) u125 125),(R Z3179 u58 58)⟩,⟨⟨(R Z919 u3 3),Z4153,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1567,Z2485,Z3339⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3645,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),(R u44 Z1814 44),Z2726⟩,⟨⟨Z612,Z3880,Z612,Z612⟩,Z1378,(R u71 Z1993 71),(R u120 Z2892 120)⟩,⟨⟨Z781,Z4083,Z781,Z781⟩,Z1492,Z2369,(R Z3236 u59 59)⟩,⟨(R Z949 u67 67),Z1587,(R Z2565 u58 58),Z3388⟩⟩,⟨⟨⟨Z453,Z3757,Z453,Z453⟩,Z1168,(R Z1851 u108 108),Z2770⟩,⟨⟨(R u6 Z651 6),Z4025,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1394,(R u120 Z2054 120),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z824 65),Z4105,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,Z2410,Z3274⟩,⟨Z1001,Z1627,(R Z2619 u59 59),Z3486⟩⟩,⟨⟨⟨(R u107 Z516 107),Z3801,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u57 Z1225 57),(R Z1901 u69 69),Z2806⟩,⟨⟨(R u7 Z695 7),Z4045,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1419,Z2276,(R u122 Z3089 122)⟩,⟨⟨Z880,Z4133,Z880,Z880⟩,Z1541,Z2435,(R u120 Z3305 120)⟩,⟨Z1048,(R u65 Z1679 65),Z2661,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3566,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1063 6),(R (R Z1715 u2 2) u42 42),Z2676⟩,⟨⟨Z529,Z3816,Z529,Z529⟩,Z1269,(R u6 Z1915 6),Z2821⟩,⟨⟨(R u7 Z704 7),Z4050,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1426,Z2297,(R u57 Z3110 57)⟩,⟨⟨(R Z894 u66 66),Z4140,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1550,Z2459,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3611,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),Z1773,Z2697⟩,⟨⟨(R Z578 u108 108),Z3863,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1346 u59 59),Z1958,Z2845⟩,⟨⟨Z751,Z4070,Z751,Z751⟩,(R Z1478 u125 125),Z2333,(R u122 Z3196 122)⟩,⟨⟨Z928,Z4160,Z928,Z928⟩,Z1573,(R u57 Z2496 57),Z3357⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3689,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),Z1832,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z622,Z3885,Z622,Z622⟩,Z1383,(R u71 Z2002 71),(R u120 Z2898 120)⟩,⟨⟨(R Z790 u72 72),Z4089,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1499,(R Z2381 u106 106),(R (R Z3258 u123 123) u125 125)⟩,⟨Z972,Z1613,(R u122 Z2584 122),Z3417⟩⟩,⟨⟨⟨Z474,Z3774,Z474,Z474⟩,(R u120 Z1193 120),Z1879,(R u120 Z2781 120)⟩,⟨⟨(R u70 Z668 70),Z4032,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1406,(R u107 Z2214 107),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z854,Z4111,Z854,Z854⟩,Z1528,(R u107 Z2415 107),(R u120 Z3292 120)⟩,⟨Z1022,Z1635,(R (R Z2642 u113 113) u123 123),Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3574,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1071 6),Z1725,(R u120 Z2680 120)⟩,⟨⟨Z554,Z3825,Z554,Z554⟩,(R Z1294 u58 58),Z1926,(R Z2830 u56 56)⟩,⟨⟨(R u71 Z720 71),Z4056,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,Z2304,(R u57 Z3117 57)⟩,⟨⟨Z898,Z4145,Z898,Z898⟩,Z1560,Z2469,Z3319⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3616,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1110,Z1778,Z2706⟩,⟨⟨Z596,Z3873,Z596,Z596⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1974 7),Z2850⟩,⟨⟨(R Z761 u8 8),Z4075,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1482,Z2345,(R Z3208 u125 125)⟩,⟨⟨Z935,Z4167,Z935,Z935⟩,Z1579,(R u57 Z2503 57),Z3376⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3725,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1150 71),Z1841,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z633,Z4017,Z633,Z633⟩,Z1387,Z2013,(R u120 Z2903 120)⟩,⟨⟨(R u1 Z802 1),Z4095,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1508,Z2386,(R (R Z3263 u123 123) u125 125)⟩,⟨Z977,Z1618,Z2595,Z3441⟩⟩,⟨⟨⟨Z501,Z3780,Z501,Z501⟩,Z1200,Z1884,Z2788⟩,⟨⟨(R u70 Z676 70),Z4036,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z863,(R (R Z4116 u42 42) u106 106),Z863,Z863⟩,Z1533,(R u107 Z2420 107),Z3296⟩,⟨Z1034,Z1639,Z2647,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3589,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),(R (R Z1743 u66 66) u106 106),(R u120 Z2684 120)⟩,⟨⟨Z561,Z3837,Z561,Z561⟩,(R u122 Z1314 122),(R u70 Z1941 70),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z727 71),Z4061,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1453,(R (R Z2323 u105 105) u125 125),(R u57 Z3124 57)⟩,⟨⟨Z907,Z4150,Z907,Z907⟩,Z1564,(R Z2482 u108 108),Z3328⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3633,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1120 7),(R u107 Z1789 107),Z2721⟩,⟨⟨Z607,Z3877,Z607,Z607⟩,Z1375,Z1979,(R u120 Z2889 120)⟩,⟨⟨Z775,(R (R Z4079 u42 42) u106 106),Z775,Z775⟩,Z1488,Z2359,(R Z3232 u59 59)⟩,⟨(R Z945 u67 67),Z1584,Z2548,Z3384⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3737,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u71 Z1156 71),Z1848,Z2760⟩,⟨⟨(R u6 Z644 6),(R (R Z4021 u42 42) u106 106),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,Z2048,(R u120 Z2908 120)⟩,⟨⟨(R u1 Z811 1),Z4100,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2398,Z3268⟩,⟨Z988,Z1624,(R Z2615 u59 59),Z3470⟩⟩,⟨⟨⟨(R u107 Z507 107),Z3787,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1210 u72 72),Z1892,(R u120 Z2793 120)⟩,⟨⟨Z686,Z4041,Z686,Z686⟩,Z1415,(R u44 Z2242 44),Z3052⟩,⟨⟨Z873,(R (R Z4121 u42 42) u106 106),Z873,Z873⟩,Z1538,(R u107 Z2425 107),Z3300⟩,⟨Z1041,(R u1 Z1655 1),Z2655,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3598,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),Z1749,(R u120 Z2690 120)⟩,⟨⟨Z574,Z3859,Z574,Z574⟩,Z1333,(R u70 Z1949 70),(R u120 Z2840 120)⟩,⟨⟨Z735,Z4065,Z735,Z735⟩,Z1462,(R (R Z2328 u105 105) u125 125),(R Z3180 u58 58)⟩,⟨⟨(R Z921 u3 3),Z4155,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1569,(R Z2486 u108 108),Z3341⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3661,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),(R u44 Z1819 44),Z2729⟩,⟨⟨Z613,Z3881,Z613,Z613⟩,Z1379,(R u71 Z1994 71),(R u120 Z2893 120)⟩,⟨⟨Z784,Z4084,Z784,Z784⟩,Z1493,Z2371,Z3245⟩,⟨(R Z950 u67 67),Z1589,(R u122 Z2578 122),Z3390⟩⟩,⟨⟨⟨Z459,Z3762,Z459,Z459⟩,Z1174,Z1852,Z2771⟩,⟨⟨(R u6 Z653 6),Z4026,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,(R Z2059 u72 72),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z830 65),Z4106,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,Z2411,Z3276⟩,⟨Z1002,Z1628,(R Z2620 u59 59),Z3488⟩⟩,⟨⟨⟨(R u107 Z519 107),Z3803,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u57 Z1226 57),(R Z1902 u69 69),Z2817⟩,⟨⟨(R u7 Z697 7),Z4046,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,Z2277,(R u122 Z3091 122)⟩,⟨⟨Z882,Z4135,Z882,Z882⟩,Z1543,(R u44 Z2436 44),Z3306⟩,⟨(R Z1051 u69 69),(R (R Z1687 u105 105) u113 113),Z2662,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
