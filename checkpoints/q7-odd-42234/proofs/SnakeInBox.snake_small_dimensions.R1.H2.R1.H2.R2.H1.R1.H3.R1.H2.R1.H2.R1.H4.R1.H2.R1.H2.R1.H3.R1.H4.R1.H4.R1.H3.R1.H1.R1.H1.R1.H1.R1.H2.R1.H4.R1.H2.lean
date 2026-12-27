import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1089543) (lf 286739) (lf 286739)) (lf 125905692598437) (lf 141300197728433) (lf 66527500755045)) (node (node (lf 1433745) (lf 15704342535) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 468418346611146760) (lf 139104127639757)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (lf 33538930286629) (lf 14966972615) (lf 2072701)) (node (node (lf 6375612447) (lf 131954818023496) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 15101239453) (lf 3244315))) (node (node (node (lf 172037) (lf 13422862408) (lf 172037) (lf 172037)) (lf 88858040197222780681601030) (lf 111063963566275) (lf 62129453998121)) (node (node (lf 1450129) (lf 12885426193) (lf 1450129) (lf 1450129)) (lf 12685025453) (lf 8560262142083443769480) (lf 62129856929895)) (node (node (lf 119309428072601) (lf 12080431156) (lf 119309428072601) (lf 119309428072601)) (lf 279253966913847318) (lf 123709085573321) (lf 140753462083774)) (node (node (lf 35736342749209) (lf 15704342614) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021037) (lf 52232909938719) (lf 3195179))) (node (node (node (lf 1122313) (lf 16107217008) (lf 1122313) (lf 1122313)) (lf 101716168335497) (lf 117111747289283) (lf 130307900137643)) (node (node (lf 46732801122323) (lf 15704342545) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 1053962173263995074) (lf 1080995317913600174)) (node (node (lf 120407194837147) (lf 983094) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 119311307415701) (lf 3227907)) (node (node (lf 123708011454617) (lf 138553498501216) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244511) (lf 15101321433) (lf 3293509))) (node (node (node (lf 1417361) (lf 12885426183) (lf 1417361) (lf 1417361)) (lf 1400875) (lf 47834057990211) (lf 62129722662989)) (node (node (lf 6641530511650192507012) (lf 119856968712216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91882494582086001678942224) (lf 1695823) (lf 141303419314385)) (node (node (lf 4093911069) (lf 12885606464) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 51683154018330) (lf 3211535)) (node (lf 29140078338083) (lf 35738356260897) (lf 130307766132901) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 1187973) (lf 1204357) (lf 1204357)) (lf 8412490009117514285188) (lf 9445602264933595545760) (lf 62129454243913)) (node (node (lf 1695879) (lf 983047) (lf 1695879) (lf 1695879)) (lf 3020251173) (lf 128107668906183) (lf 132507057823917)) (node (node (lf 252219172996694036) (lf 131952670539816) (lf 252219172996694036) (lf 252219172996694036)) (lf 30789882642452) (lf 1712209) (lf 17249050813)) (node (node (lf 6375858207) (lf 119860995244116) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 16980287645) (lf 3211553))) (node (node (node (lf 1220741) (lf 1089622) (lf 1220741) (lf 1220741)) (lf 95668787273862) (lf 46734412128323) (lf 132506789159081)) (node (node (lf 1812111379) (lf 14227767313) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 12175328513094859710530) (lf 62129856897071)) (node (node (lf 7969822190145161576596) (lf 138550545711156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 132505178579145) (lf 17248952545)) (node (node (lf 53328528777241) (lf 123159932829786) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472885) (lf 15101321423) (lf 3211569))) (node (node (node (lf 79791760605864921497911300) (lf 16912523388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104984289445) (lf 125907840344261) (lf 1071986469458493610)) (node (node (lf 46732801187861) (lf 983057) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 7315529805) (lf 62129856716849)) (node (node (lf 102815008776339) (lf 116560715481146) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 6308945990) (lf 3350935)) (node (node (lf 1335331) (lf 15301804132) (lf 1335331) (lf 1335331)) (lf 34638576148511) (lf 17248821465) (lf 3227975))) (node (node (node (lf 1679493) (lf 14227767303) (lf 1679493) (lf 1679493)) (lf 96218878664867) (lf 98530627489893313900199942) (lf 68726792429645)) (node (node (lf 30238650343447) (lf 128653061865496) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 5302214727) (lf 9445818464107210014896)) (node (node (lf 12684861595) (lf 12885737536) (lf 12684861595) (lf 12684861595)) (lf 104466222637210) (lf 122060489179290) (lf 3326223)) (node (lf 55528357437477) (lf 292768064666533920) (lf 1062977070777794724) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 12080021509) (lf 1335431) (lf 1335431)) (lf 56627600613411) (lf 1597507) (lf 57731273269289)) (node (node (lf 927837191354318982) (lf 10201735192) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094009381) (lf 128107668906181) (lf 139104127590573)) (node (node (lf 119307280507029) (lf 102266661453876) (lf 119307280507029) (lf 119307280507029)) (lf 103366442524820) (lf 53331750395977) (lf 2105567)) (node (node (lf 10671579287) (lf 128657088397396) (lf 10671579287) (lf 10671579287)) (lf 95509714816837451367415836) (lf 1135030265628426396) (lf 3227941))) (node (node (node (lf 73735) (lf 15033475168) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 55530505183301) (lf 131957033337000)) (node (node (lf 10403094675) (lf 14630469649) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 129206375243971) (lf 13503516619794991923246)) (node (node (lf 1269787) (lf 14227767350) (lf 1269787) (lf 1269787)) (lf 66524816023607) (lf 8855446076609772716176) (lf 141304224686273)) (node (node (lf 87046200935750735069642768) (lf 131956025983066) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971869) (lf 1008928926708908190) (lf 3277117))) (node (node (node (lf 7379454313395251101828) (lf 10201653272) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289417) (lf 8412634141899923931268) (lf 62129722712165)) (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 1679563) (lf 508967238012370992)) (node (node (lf 837756402579759250) (lf 125356808634426) (lf 837756402579759250) (lf 837756402579759250)) (lf 105565532881064) (lf 123709622493385) (lf 3260681)) (node (node (lf 23092294615075) (lf 983142) (lf 23092294615075) (lf 23092294615075)) (lf 12953575611) (lf 9445746397715736690848) (lf 3195211))) (node (node (node (lf 918828892453732484) (lf 14630469639) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204227498147) (lf 113263121064070) (lf 110016824868412175078228012)) (node (node (lf 47832446984211) (lf 98967321215016) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 7449862223) (lf 9445818463007429755056)) (node (node (lf 1319069) (lf 138551351017536) (lf 1319069) (lf 1319069)) (lf 1548349) (lf 15101288605) (lf 3277077)) (node (lf 88255274378863047984037892) (lf 106115691421881) (lf 61029808136231) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 12482723845) (lf 1597603) (lf 1597603)) (lf 30239724199971) (lf 40686628405315) (lf 66527500738633)) (node (node (lf 401425) (lf 442385) (lf 401425) (lf 401425)) (lf 11611234469) (lf 8560262142083443769540) (lf 9298240007368015970476)) (node (node (lf 119307817394325) (lf 12080300084) (lf 119307817394325) (lf 119307817394325)) (lf 34638307581975) (lf 101553310987325458780586000) (lf 1958111)) (node (node (lf 14966579351) (lf 14630469718) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 53332690034719) (lf 3211559))) (node (node (node (lf 1122439) (lf 1089638) (lf 1122439) (lf 1122439)) (lf 3837174991453258285064) (lf 97926681079912863791333380) (lf 7449960491)) (node (node (lf 29138736029715) (lf 15301640209) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 129207314800843) (lf 16175194319)) (node (node (lf 10404224882845128286226) (lf 15301640246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542169) (lf 5704810516) (lf 3162371)) (node (node (lf 123708011454623) (lf 15033221216) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808193998979228) (lf 6510329888) (lf 3350935))) (node (node (node (lf 368669) (lf 442375) (lf 368669) (lf 368669)) (lf 8560081976655523119240) (lf 47833655337027) (lf 68726792478821)) (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 15906513101) (lf 141303419363561)) (node (node (lf 1286173) (lf 12483231802) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 123159866671304) (lf 3260685)) (node (node (lf 93469629776035) (lf 138554169589866) (lf 93469629776035) (lf 93469629776035)) (lf 12819325087) (lf 59380608049188) (lf 3260753))) (node (node (node (lf 385055) (lf 15301640199) (lf 385055) (lf 385055)) (lf 129205167055019) (lf 44535120437257) (lf 132507057873069)) (node (node (lf 87421443301523) (lf 109962437656616) (lf 87421443301523) (lf 87421443301523)) (lf 8855234388183685070992) (lf 16040730831) (lf 876635)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 16980336845) (lf 3227927)) (node (lf 99517413499043) (lf 106115691323553) (lf 57181517430822) (lf 3219847))))) (node (node (node (node (node (lf 548883) (lf 1106053) (lf 548883) (lf 548883)) (lf 125906229469349) (lf 141300197630113) (lf 57731273498697)) (node (node (lf 1695889) (lf 15704580202) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 128106595147973) (lf 139104127639725)) (node (node (lf 18143619768341) (lf 125355600674856) (lf 18143619768341) (lf 18143619768341)) (lf 33538661720085) (lf 16040714439) (lf 8389500989)) (node (node (lf 2080595991) (lf 13422755912) (lf 2080595991) (lf 2080595991)) (lf 68723839311925) (lf 16980385997) (lf 3277083))) (node (node (node (lf 303109) (lf 14227767301) (lf 303109) (lf 303109)) (lf 88859811084653856798556166) (lf 1613893) (lf 132506789388489)) (node (node (lf 1712273) (lf 12886089792) (lf 1712273) (lf 1712273)) (lf 15906250925) (lf 8560262142083443753096) (lf 62129856929871)) (node (node (lf 119309428007049) (lf 128654940913716) (lf 119309428007049) (lf 119309428007049)) (lf 1515577) (lf 132505178595529) (lf 17249050865)) (node (node (lf 53328528793625) (lf 16107044950) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 12913153249393756454942) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 983045) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160359) (lf 125907840311491) (lf 131407411765419)) (node (node (lf 29139004497941) (lf 15704662122) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 1679437) (lf 1974385)) (node (node (lf 102814874558611) (lf 16912449590) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023593) (lf 14295802005) (lf 3252619)) (node (node (lf 8264866511433774596240) (lf 15301656676) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356211759) (lf 15101321377) (lf 3342661))) (node (node (node (lf 1679505) (lf 12886007872) (lf 1679505) (lf 1679505)) (lf 10994520702001000833058) (lf 56630151012419) (lf 62129722662957)) (node (node (lf 7822122132367603810436) (lf 123155503644696) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318524526761) (lf 5436465223) (lf 141303419314353)) (node (node (lf 4093878293) (lf 119859653066816) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 14967070923) (lf 3244303)) (node (lf 55528357404707) (lf 35738356162593) (lf 128108474179749) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 10200743941) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 9445602264933595480224) (lf 62129454243881)) (node (node (lf 1433759) (lf 1106040) (lf 1433759) (lf 1433759)) (lf 3288703013) (lf 119310502125705) (lf 139104396091597)) (node (node (lf 252215324504653832) (lf 11275272232) (lf 252215324504653832) (lf 252215324504653832)) (lf 103916265447589) (lf 53331750412361) (lf 16980484285)) (node (node (lf 10805829787) (lf 123159530176596) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 1008926177527169180) (lf 3277089))) (node (node (node (lf 1351813) (lf 14630469637) (lf 1351813) (lf 1351813)) (lf 95668720124038) (lf 55530505150531) (lf 131957033566408)) (node (node (lf 1812127763) (lf 14228267092) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486564) (lf 12175328519692063703115) (lf 61030076833871)) (node (node (lf 7969822186296669536392) (lf 12482723894) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 132506252353737) (lf 17248952513)) (node (node (lf 53330676293661) (lf 125358956118106) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 15101321375) (lf 3260721))) (node (node (node (lf 110512261243017) (lf 1187847) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160357) (lf 125908377215173) (lf 129758144315562)) (node (node (lf 83417800140907063963435012) (lf 1187960) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 7315497029) (lf 62129722499121)) (node (node (lf 120407194820755) (lf 12482953274) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 6308945942) (lf 3178761)) (node (node (lf 2617548835) (lf 138553766936676) (lf 2617548835) (lf 2617548835)) (lf 11732417495893935505438) (lf 15101272225) (lf 3293511))) (node (node (node (lf 1417373) (lf 14228185172) (lf 1417373) (lf 1417373)) (lf 102816082665643) (lf 98531217785703672605851654) (lf 68726792429613)) (node (node (lf 47830836387863) (lf 131951596797976) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 6375989323) (lf 8892402629997261095088)) (node (node (lf 1286299) (lf 128655746220096) (lf 1286299) (lf 1286299)) (lf 855787295844155546) (lf 15101288661) (lf 3178773)) (node (lf 55528894308389) (lf 292768064666468384) (lf 127558718357668) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 12080685108) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 4765294659) (lf 66528037642341)) (node (node (lf 1187857) (lf 11275477032) (lf 1187857) (lf 1187857)) (lf 7315234853) (lf 128106595131529) (lf 9298240007368016167116)) (node (node (lf 119307817394327) (lf 105565196386356) (lf 119307817394327) (lf 119307817394327)) (lf 101167217803412) (lf 62127843418185) (lf 2105535)) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 1826911) (lf 3309861))) (node (node (node (lf 188423) (lf 15301640197) (lf 188423) (lf 188423)) (lf 26940786663433) (lf 55531042054213) (lf 1925227)) (node (node (lf 10403111059) (lf 14630920282) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 129207314784459) (lf 16175194347)) (node (node (lf 32437673631771) (lf 704566) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136297) (lf 1744981) (lf 141304224555201)) (node (node (lf 106113677910173) (lf 14630715482) (lf 106113677910173) (lf 106113677910173)) (lf 7084401006900703232156) (lf 1843297) (lf 3211583))) (node (node (node (lf 237585) (lf 11275395112) (lf 237585) (lf 237585)) (lf 128105521160329) (lf 8412670172895966150788) (lf 68727060930667)) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 15906480331) (lf 508966138500743216)) (node (node (lf 981871590655615122) (lf 12483084346) (lf 981871590655615122) (lf 981871590655615122)) (lf 105565532881048) (lf 123709622493337) (lf 3178765)) (node (node (lf 11208532131) (lf 16912449638) (lf 11208532131) (lf 11208532131)) (lf 12953575599) (lf 1876069) (lf 3342667))) (node (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (lf 129205167038635) (lf 113263053914246) (lf 132507057873125)) (node (node (lf 47832447049751) (lf 11274731560) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 14027448523) (lf 1024107)) (node (node (lf 12684861589) (lf 116561655005256) (lf 12684861589) (lf 12684861589)) (lf 35738222026805) (lf 14698586317) (lf 3326229)) (node (lf 95119098552483) (lf 106115691421873) (lf 60480119693382) (lf 3162491)))) (node (node (node (node (lf 873787397950718084) (lf 12483338298) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628003266595) (lf 13356277955) (lf 66527500738601)) (node (node (lf 663569) (lf 1187894) (lf 663569) (lf 663569)) (lf 12684992683) (lf 7969930299079227113608) (lf 9298226494919463764140)) (node (node (lf 119307280490633) (lf 119858847760436) (lf 119307280490633) (lf 119307280490633)) (lf 34088619008038) (lf 101553901283135817486237712) (lf 1958079)) (node (node (lf 14966841503) (lf 15033172054) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 53332690001999) (lf 3227943))) (node (node (node (lf 1237127) (lf 15704342533) (lf 1237127) (lf 1237127)) (lf 3837174995301750325256) (lf 112713432342723) (lf 495455339819909162)) (node (node (lf 46730922074131) (lf 15302008932) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 129207314768067) (lf 16175194287)) (node (node (lf 10404368998033204142098) (lf 835638) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023605) (lf 5704810516) (lf 3187075)) (node (node (lf 106113677893785) (lf 128657893703776) (lf 106113677893785) (lf 106113677893785)) (lf 1564735) (lf 53332622835744) (lf 3178821))) (node (node (node (lf 630829) (lf 1105974) (lf 630829) (lf 630829)) (lf 8560118005452542083208) (lf 47834058006599) (lf 59930565189709)) (node (node (lf 117108525703317) (lf 109961363914776) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 1679557) (lf 132507192074417)) (node (node (lf 2214830107) (lf 138550948364346) (lf 2214830107) (lf 2214830107)) (lf 4228358203) (lf 123159866671256) (lf 3293453)) (node (node (lf 1351717) (lf 16107110512) (lf 1351717) (lf 1351717)) (lf 864796144299262110) (lf 57181383196708) (lf 3342673))) (node (node (node (lf 647215) (lf 15301927012) (lf 647215) (lf 647215)) (lf 129205167022243) (lf 468418346611163204) (lf 139104127639781)) (node (node (lf 83573018345606) (lf 116559507521576) (lf 83573018345606) (lf 83573018345606)) (lf 8855301943827497320592) (lf 13893198023) (lf 876603)) (node (node (lf 2214846491) (lf 125357748158536) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 16980336797) (lf 3277079)) (node (lf 125905692565667) (lf 141300197744817) (lf 495453140528185382) (lf 3277179))))) (node (node (node (node (node (lf 548899) (lf 1187845) (lf 548899) (lf 548899)) (lf 125906229502117) (lf 7121298999747529801888) (lf 57731273498665)) (node (node (lf 1302663) (lf 16107044871) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 110514274869385) (lf 139104396091621)) (node (node (lf 18143619768329) (lf 11275124776) (lf 18143619768329) (lf 18143619768329)) (lf 32989107363876) (lf 16040845519) (lf 8389492796)) (node (node (lf 4228112407) (lf 138551887888456) (lf 4228112407) (lf 4228112407)) (lf 68723839311917) (lf 16980385949) (lf 3326235))) (node (node (node (lf 565253) (lf 14228168788) (lf 565253) (lf 565253)) (lf 96218610196643) (lf 46734143692867) (lf 132506789388457)) (node (node (lf 1204243) (lf 13422362641) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 1663051) (lf 62129856929839)) (node (node (lf 6789122479188201341064) (lf 131953475846196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 132506252353743) (lf 17249050849)) (node (node (lf 53330676293663) (lf 983126) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 12913148743045081579550) (lf 3309867))) (node (node (node (lf 79790579942186610048679940) (lf 1089656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447402121) (lf 125908377182403) (lf 130857723322570)) (node (node (lf 46731190542357) (lf 16107044881) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 5167996997) (lf 62129856946257)) (node (node (lf 120407060603027) (lf 105565599039546) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 118761551593620) (lf 3260675)) (node (node (lf 8265006124671624773776) (lf 128658162139236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211743) (lf 123710025113761) (lf 3162439))) (node (node (node (lf 1286277) (lf 13422362631) (lf 1286277) (lf 1286277)) (lf 10994736874783114616866) (lf 56630687883331) (lf 68727060930637)) (node (node (lf 7822230220957683957892) (lf 125354526933016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783085) (lf 6376005711) (lf 132506789224625)) (node (node (lf 10805813403) (lf 123158187999296) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 14967070875) (lf 3260687)) (node (lf 55528894275619) (lf 35738221944865) (lf 129757943210180) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 10201636888) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 9445602264933327044768) (lf 66527500755017)) (node (node (lf 1695903) (lf 16912449543) (lf 1695903) (lf 1695903)) (lf 4094042157) (lf 128107132035269) (lf 139104396091565)) (node (node (lf 252219172996694024) (lf 138549740404776) (lf 252219172996694024) (lf 252219172996694024)) (lf 103915996881045) (lf 62127843434569) (lf 140754468831420)) (node (node (lf 10805829783) (lf 125358553464916) (lf 10805829783) (lf 10805829783)) (lf 95507501207548606221221916) (lf 1135030266031079580) (lf 3178789))) (node (node (node (lf 1613957) (lf 14630821978) (lf 1613957) (lf 1613957)) (lf 1384489) (lf 55531042021443) (lf 131957033566376)) (node (node (lf 14295127719955) (lf 704529) (lf 14295127719955) (lf 14295127719955)) (lf 1433647) (lf 129206509478091) (lf 61030076833839)) (node (node (lf 7969822190145161576584) (lf 12885426230) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 8265082710607389065360) (lf 17248821441)) (node (node (lf 53330676293657) (lf 14630568026) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472861) (lf 14967070927) (lf 3309873))) (node (node (node (lf 6198790635083801870468) (lf 1105937) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222793) (lf 125908377247941) (lf 130857655943338)) (node (node (lf 83418980732527781374738436) (lf 16912449553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 14027432139) (lf 508967238281003088)) (node (node (lf 120409073901723) (lf 119859250413626) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 5839044630) (lf 3211529)) (node (node (lf 2885984291) (lf 15704342630) (lf 2885984291) (lf 2885984291)) (lf 11732412989545260630046) (lf 15101206689) (lf 3342663))) (node (node (node (lf 1679517) (lf 704519) (lf 1679517) (lf 1679517)) (lf 129204361732267) (lf 113812943986883) (lf 110016382146554406048989228)) (node (node (lf 47832447000599) (lf 10201530392) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 6375989319) (lf 9445818464107209818288)) (node (node (lf 10805813397) (lf 131954281152576) (lf 10805813397) (lf 10805813397)) (lf 103366643761306) (lf 15101288653) (lf 3195157)) (node (lf 55528894341157) (lf 292768064398032928) (lf 129757741613220) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 442373) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 5033730115) (lf 62129454227529)) (node (node (lf 139273) (lf 12080021521) (lf 139273) (lf 139273)) (lf 7315365933) (lf 128107668971721) (lf 9298240007368016167084)) (node (node (lf 101715094462601) (lf 109963242962996) (lf 101715094462601) (lf 101715094462601)) (lf 103366241058964) (lf 62128917192781) (lf 17248936127)) (node (node (lf 14966579355) (lf 14228062292) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 53332690034775) (lf 3326245))) (node (node (node (lf 319495) (lf 15301910628) (lf 319495) (lf 319495)) (lf 57727649128487) (lf 55531042086981) (lf 7449976939)) (node (node (lf 84672462880915) (lf 15033171985) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 120410416439491) (lf 132507192090831)) (node (node (lf 32437539397651) (lf 14630469686) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136281) (lf 696388) (lf 141303419248833)) (node (node (lf 106113677910169) (lf 138553095848026) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401632412) (lf 53332689952801) (lf 3277119))) (node (node (node (lf 368657) (lf 12080021511) (lf 368657) (lf 368657)) (lf 6789194545579406164104) (lf 8412670172896167501956) (lf 62129722712141)) (node (node (lf 99516339626131) (lf 10200989720) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 14027432133) (lf 132507192107241)) (node (node (lf 981886983952629915) (lf 128655343566906) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716906541208) (lf 119311307448473) (lf 3195149)) (node (node (lf 11476967587) (lf 131957099724906) (lf 11476967587) (lf 11476967587)) (lf 12953575583) (lf 59930162274341) (lf 3178833))) (node (node (node (lf 385041) (lf 15033171975) (lf 385041) (lf 385041)) (lf 102816082649251) (lf 1646665) (lf 139104396091627)) (node (node (lf 84022336846697872777953286) (lf 102265856147496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607913) (lf 14027448519) (lf 1024091)) (node (node (lf 1286293) (lf 13422477384) (lf 1286293) (lf 1286293)) (lf 35738222026797) (lf 16980336853) (lf 3162391)) (node (lf 99517145063587) (lf 106115691389089) (lf 60480119693350) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 12885426181) (lf 1089541) (lf 1089541)) (lf 56628540137507) (lf 13624713411) (lf 66528037642313)) (node (node (lf 1187977) (lf 12482723857) (lf 1187977) (lf 1187977)) (lf 15906218155) (lf 8560226109437932765320) (lf 9298240007367613317292)) (node (node (lf 119309428007061) (lf 123157382692916) (lf 119309428007061) (lf 119309428007061)) (lf 34088619008022) (lf 114912858317001) (lf 1827007)) (node (node (lf 8191210140627843104918) (lf 15301640278) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 53332690001951) (lf 3309863))) (node (node (node (lf 1368199) (lf 15704563818) (lf 1368199) (lf 1368199)) (lf 3837174995301750308872) (lf 117111478853827) (lf 131407546245323)) (node (node (lf 29139004465171) (lf 835601) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 981897982156300482) (lf 16040943823)) (node (node (lf 10404369013426501156891) (lf 15704342582) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279119913) (lf 14564368581) (lf 3195139)) (node (node (lf 123705863938201) (lf 131956428636256) (lf 123705863938201) (lf 123705863938201)) (lf 35738356244535) (lf 53332622835744) (lf 3195205))) (node (node (node (lf 9887797121271134814212) (lf 12482723847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123400) (lf 56630151028807) (lf 59930565189677)) (node (node (lf 117110136316053) (lf 116558433779736) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 15906480325) (lf 141303419347177)) (node (node (lf 1946378261) (lf 109964048269376) (lf 1946378261) (lf 1946378261)) (lf 4228341803) (lf 123159866572952) (lf 3326221)) (node (node (lf 29139809902627) (lf 138554572243056) (lf 29139809902627) (lf 29139809902627)) (lf 1581121) (lf 486445941139210276) (lf 3277151))) (node (node (node (lf 9961593105864873607174) (lf 835591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 837765199746654370) (lf 468414498119122952) (lf 130307900350669)) (node (node (lf 86871620378758) (lf 11274993704) (lf 86871620378758) (lf 86871620378758)) (lf 8855301943827497287824) (lf 14966972619) (lf 745531)) (node (node (lf 2214846487) (lf 13422608456) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 15101239501) (lf 3162395)) (node (lf 125906229436579) (lf 141300197728441) (lf 1908841) (lf 3309947))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1089553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6641602578041397330052) (lf 9445602264933595545776) (lf 66528037642343)) (node (node (lf 1433735) (lf 16107233392) (lf 1433735) (lf 1433735)) (lf 3288703019) (lf 128107132035271) (lf 132507057823949)) (node (node (lf 18143619751945) (lf 128654135607336) (lf 18143619751945) (lf 18143619751945)) (lf 32989107363860) (lf 8781650092566125297862) (lf 17249050861)) (node (node (lf 6375596055) (lf 14227783764) (lf 6375596055) (lf 6375596055)) (lf 68723839311901) (lf 16980287693) (lf 3178785))) (node (node (node (lf 1122437) (lf 704517) (lf 1122437) (lf 1122437)) (lf 92370185240710) (lf 55530236715075) (lf 128108474212521)) (node (node (lf 1543675923) (lf 13422960712) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 12175256455500821782594) (lf 62129856897103)) (node (node (lf 7969714099905612644488) (lf 12080578612) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813353) (lf 123709085556937) (lf 17249050817)) (node (node (lf 35736342732825) (lf 16912449622) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 15101321435) (lf 3178801))) (node (node (node (lf 79791760533807327459983364) (lf 16912449541) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121808009) (lf 117111747322053) (lf 130857723322538)) (node (node (lf 46732801155093) (lf 16107315312) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 5436448837) (lf 62129856946225)) (node (node (lf 120409073885339) (lf 109963645616186) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 52232641372183) (lf 3326211)) (node (node (lf 8265006124671490523280) (lf 131956697071716) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 34638576148527) (lf 15101272273) (lf 3211591))) (node (node (node (lf 1417349) (lf 13422878792) (lf 1417349) (lf 1417349)) (lf 10994736881380318609451) (lf 56630687948871) (lf 68727060930605)) (node (node (lf 1237015) (lf 10201382936) (lf 1237015) (lf 1237015)) (lf 132503030849709) (lf 7449747535) (lf 9445818464107210014928)) (node (node (lf 10537361557) (lf 125357211287616) (lf 10537361557) (lf 10537361557)) (lf 104466222637226) (lf 14698504347) (lf 3293455)) (node (lf 29140078370853) (lf 292768064666533936) (lf 129757943210148) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 11275378728) (lf 1204359) (lf 1204359)) (lf 30239321546787) (lf 9445602263833815416992) (lf 66527500754985)) (node (node (lf 1695919) (lf 16912539772) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 114912455598217) (lf 139104127590605)) (node (node (lf 88520954929301) (lf 12080037940) (lf 88520954929301) (lf 88520954929301)) (lf 103366442524836) (lf 62128917192783) (lf 2105583)) (node (node (lf 12819112095) (lf 14227914836) (lf 12819112095) (lf 12819112095)) (lf 95509714830349899919622172) (lf 1135026967093543068) (lf 3195173))) (node (node (node (lf 1105927) (lf 15033171973) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 46734412161093) (lf 128108407095464)) (node (node (lf 10134659219) (lf 1187926) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 120410282221763) (lf 13503521126143666798638)) (node (node (lf 7969822190145161560200) (lf 13422362678) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 8855446076609906966672) (lf 141304224686305)) (node (node (lf 87045020344130017658339344) (lf 128657491050586) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100905971885) (lf 14967070879) (lf 3326257))) (node (node (node (lf 7379382255801213173892) (lf 1187975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521225897) (lf 7822338331541218279556) (lf 1941613)) (node (node (lf 86321931657363) (lf 16912621692) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 13758980293) (lf 508967238281003056)) (node (node (lf 120409073868947) (lf 123157785346106) (lf 120409073868947) (lf 120409073868947)) (lf 106115288604825) (lf 51682885550102) (lf 3227913)) (node (node (lf 2886000675) (lf 16107044966) (lf 2886000675) (lf 2886000675)) (lf 106115691405487) (lf 141302345441441) (lf 3162443))) (node (node (node (lf 1679533) (lf 1106006) (lf 1679533) (lf 1679533)) (lf 102815948431523) (lf 109964519030918) (lf 110016824881924623630434348)) (node (node (lf 47830836371475) (lf 138548666662936) (lf 47830836371475) (lf 47830836371475)) (lf 106114751766697) (lf 7449731143) (lf 9445818464106941382832)) (node (node (lf 12684894365) (lf 12885884992) (lf 12684894365) (lf 12684894365)) (lf 104466155389082) (lf 16980386011) (lf 3227925)) (node (lf 88253503491431971867082756) (lf 292766964886405152) (lf 57731273252903) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 1089590) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 5033746499) (lf 62129454227497)) (node (node (lf 270353) (lf 12080783412) (lf 270353) (lf 270353)) (lf 11879686315) (lf 119311039013001) (lf 8855504637150434525356)) (node (node (lf 101715631349909) (lf 116560312827956) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 62128917192777) (lf 17248805055)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 53332690034767) (lf 3162407))) (node (node (node (lf 581639) (lf 835589) (lf 581639) (lf 581639)) (lf 3837174995301750325284) (lf 97926090784102505085681668) (lf 7449960523)) (node (node (lf 1220629) (lf 15033573472) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 129206509461699) (lf 132507192090799)) (node (node (lf 50029725442067) (lf 15033172022) (lf 50029725442067) (lf 50029725442067)) (lf 35737953542185) (lf 696340) (lf 1157563658807279808)) (node (node (lf 123705863954585) (lf 125359358771296) (lf 123705863954585) (lf 123705863954585)) (lf 9298010295745849426076) (lf 6510329936) (lf 3309887))) (node (node (node (lf 630801) (lf 12080701492) (lf 630801) (lf 630801)) (lf 8560118009301034123428) (lf 1630279) (lf 62129722712109)) (node (node (lf 117110136283283) (lf 102264782405656) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 1712333) (lf 141303419363565)) (node (node (lf 981886983818403986) (lf 131953878499386) (lf 981886983818403986) (lf 981886983818403986)) (lf 105565532782744) (lf 123709622395033) (lf 3244301)) (node (node (lf 11476983971) (lf 15704457322) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 59380608049220) (lf 3211601))) (node (node (node (lf 647185) (lf 15033491552) (lf 647185) (lf 647185)) (lf 129204361715875) (lf 44535120453701) (lf 132507057873101)) (node (node (lf 84023517438318590189256710) (lf 105564391079976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7084346957107568115856) (lf 14966989007) (lf 1024059)) (node (node (lf 1548445) (lf 119860189937736) (lf 1548445) (lf 1548445)) (lf 68723839311931) (lf 14698586269) (lf 3211543)) (node (lf 125905424130211) (lf 141300197744825) (lf 495453140528185382) (lf 3195259)))) (node (node (node (node (lf 73733) (lf 12885991488) (lf 73733) (lf 73733)) (lf 56628540203047) (lf 13624729795) (lf 66528037642281)) (node (node (lf 1319057) (lf 12483436602) (lf 1319057) (lf 1319057)) (lf 11879686309) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 101715631349897) (lf 125356405981236) (lf 101715631349897) (lf 101715631349897)) (lf 30790016876566) (lf 132505178595533) (lf 16040845503)) (node (node (lf 1318945) (lf 835670) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 52232909938767) (lf 3162411))) (node (node (node (lf 1630343) (lf 16107044869) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 125907571876035) (lf 131407546245291)) (node (node (lf 46731190509587) (lf 1187942) (lf 46731190509587) (lf 46731190509587)) (lf 11879702699) (lf 1053955576194228418) (lf 16040943791)) (node (node (lf 102815008792731) (lf 16107044918) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 14564368533) (lf 3219847)) (node (node (lf 123708011454621) (lf 15033368672) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244527) (lf 6510215200) (lf 3227973))) (node (node (node (lf 1286289) (lf 12483354682) (lf 1286289) (lf 1286289)) (lf 8560118009301034107016) (lf 56630687899719) (lf 68727060930661)) (node (node (lf 117110136348821) (lf 10201251864) (lf 117110136348821) (lf 117110136348821)) (lf 91880723694654925561987088) (lf 1941709) (lf 132507057856689)) (node (node (lf 2214830101) (lf 116561118134336) (lf 2214830101) (lf 2214830101)) (lf 279256166205571098) (lf 1794139) (lf 3162383)) (node (node (lf 55528088969251) (lf 16912449656) (lf 55528088969251) (lf 55528088969251)) (lf 35738356260913) (lf 130307766132933) (lf 3318163))) (node (node (node (lf 1302673) (lf 1106022) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 468418346611163144) (lf 130307900350637)) (node (node (lf 86871553228934) (lf 119858042454056) (lf 86871553228934) (lf 86871553228934)) (lf 1482805) (lf 16040714443) (lf 1702428835981246522)) (node (node (lf 4228128799) (lf 128656283091016) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 16980386005) (lf 3195163)) (node (lf 99517413531813) (lf 106115557105825) (lf 62129454243941) (lf 1105925))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac44d8ae90be21aac34f884b100a024c3908593115e290c2a74ae987762ba2575c53f06292ba644d884b100a024c18e8a43115d2b9e2f98ae588be22ba2fbc0a30142027431486ef04b2127434f820d08ae17da571c33b06e60c12570c75300b92b7e1e8840a95bb031c29b4adb8c322b4a50ac73b14292b6622f854895af184c4634ad5818e0c1a569c4330bad1f3e3fa87ce95a310742678452959f1cc45368587075929b6386858915010eb61d68a6c959b136426a85e49597160c53b870d0b0a29b2564c4d109792b1e26f80710b0a1a6a562c4db089d2b0e26d84529583018403180a30d361bc255fcab7157b1a445154abb8bd620d255ccab70d1a28aa55bc70d075628aa55ac6b90a461bba559c34f038204b2558c3a906212abe0b88a80955b193c2f24aab8b2a16e2554c20d06352a9e1528070954b0b1c1154aa394d62042550c82701da205254fc7650fd61ed254ec68d075e1c32548c3b1075e2a4254dc6071533117c2f94a978406189454ac6730bcd2a4e2a1831494fb0d2453e4a71869229c2548c68b00e12a3e1c9830e8fc329a441947698fc21d2603e87490ed12a361f686c90b792a2e2c985bc95131a1c0384a8788961792540c68b15012a1622f85f8950729d441142cd859a0242540c68d00e129fe1b883688efb1fd43be477f8ff21dfa53ec2f5081929ee1cf836894f31ae429286ec94ef1a440384a75804a008429c4a7387a22802538c2f5081d29be1a4830e94db0eac0384a6b804600841844a69804a008c2ed4a67889617aa532c45d0be51e6e3f8879a94c719ec3864a6188ce152427885f294bf1d8c3e4c7f10f9129762cf84670a91296e1d4840e94b30ea43864a5786fa0c1252ac3270611294e26d807094a310cc2ed4a4f8bd6179c26e868900e129262818a48949b09ec3264a4b83b60c52524c2d10121291e25d827b0035291635089b89477085c2fa49ff84d60daa43ac87513761bcc4e086f9135215e445b88310af601c41d0857510ee28ec4ff836706d20a74137814f00361c3439189bd137e262c4dc86a10c0e17cc514c53508ae108c21049ff947621d44dd86f313821be44d48579116e20c42bd8071074221dc1ec83d7012228a438d871313721c3432786910d1a27844de86a113fd290e07980f1147f087410f89fb93f6001a51ec3650ad128ee43a89bb0de6270437c89a90af222dc418857b00e20e842b3836d053a28ea510c0b70a6d21d643a8a21131528660ed85ec90eb28f44e08875143209cc45b883109a216240384a21947a270450c887504f209ec13988b710ee20c451f837114420d8c1cc83a3073e006c4b28071123a12b404889bf06760c1c05b80c7016a03e44714a41878601f251fca3d1382286443a864104e622dc41884d100e205ac51d4a3d90ea286413c827b04e622dc43b88310dea26a425d84b90966006c0488071029e0f640bb836894771c343898368947303b418e4a37886614d2518c217063521d65188a1904e622dc43b883110ea270437a89a9029a051c51180711467137c3224875946221d445b883102d6280c5198a358e1e1c32519c8b7106205ac5018644946328cc43b88b7143228c42b489a90dea270413c827b106228d4501867b0e0e16240ba89b70e42262c1dd83d907a2024449b8965137e0cc418e853501ce108c21980b512f2006c2368420946b1914519c877116e21d451183d906d128c643a8a2f8e3a0da2515c5790af601c243aca1904f222dc43b836310ea270437a89a90ad228a62d785ad012121d650c8273116e20c41d18399073e28a40388965123a28ac4de8875137128ae359864490eb26fc19d83710c0e0c1418388750d3e191243ac8b710ee22d443a882f0bea17cc0e58645133624dc511846708ca087c0bc807d0b0e1d844c5873f01821cf40034a0f800e07b45074a1994320db443b88b71456288c3268647143220c451489c10dea26a425c8091145b0f5c1b74a2b94320f641b74a298746280a510c8b7106212ec25889a90dea27041d183a100e1286645b8877106228840b48a19029a288c513c6470c9a0aa42698070943328840b488b7106226a451386f51431288645b88311452053c0a189a906ce1bd451089c11406191a514c83110ee22dc1b381931442191c32684d31452006c5158147097201c404882a7059a0762515c16b02a528a645b8877096e0f5c0484a21832622dc43b82d11441289e4d486f51382192c45b887710620dc40b4839907420e7c4b28071123a12c42568a270292006c323869f0d6626f44dc89bf0676181c2fa8305041a076c0ec4a27916e21dc0488a258d7e191a511c6bf14431af40484a1f8ec2287602e8a1b8e7e1d5250cca031381285e35085f4942b1ce40034a138976192a508c007141f017439c8a0d8fea1d4a505c6130bb1281e503875e9413115c2104a078fea1f52502c29d06cd280e341868100e128061c9836893ff1b34284850708ae17cc4dc49fd88da12d421049fb80fa1cf43fc876093f31d8403e49f7883a19124fac0dd0a8927ce4908607124927a64f489e493e30cec49649e993ce27a410189ef925a27b61a188f293d7263c303899293d3279c1998331040623da4f3c323061e27964f1892d0676243a4f1c32b0662244a4f0c9e1139227442ff89da93c327844e18607138d27863008613139d) (ReplayFast.packedGroup 6 0x2c425a0c0a3014217f45a04b63912222dc4578b3d8b2a2cf25b0c5950a952d7e389858c96b7005c0a78b1a948f126c453458d948e028404e8081109e018c02f880911962d6c3918729119e163458e86b306ce0da444d88bf04f6159c0a7801b0456191432786dd0ce622ec30085d90bae076c21182590842224c22b8b0e96b7232c52380a3013a020c040884f00c2231c387836706d222bc45f860716b62d7c461827f0d4200640ea84730de6233c383857511562a6c29a88a7084617b424d88bb08ee2c925afc84f00fe291c1b4870f06ce22fc5ad814f01fe159c4578809149a191400d88cb0e0e0184031869d0822231c303889b10962014049805f16be1cb42c8844514c2108422b85f9148615325afc707119e193c382806100c61a7404f809d11461cdc1c185c90ad6225c4558537016e049c5aec311062a080c1ab4b5b8106020403f806300c2017c4598153002a005c13f84bd0c8a1c1c5a8c6f5119d2d0e073831c948f1c24031806100be2d0c44b83b90e561cb41fe88c7119616442c68709119e0dc404f809d00fe213c404870f11360cac18383050e0a02dc0ed86f30c9e197c46188bb0c8e19142f68363148e14f405a812f01f92d0e38488cf06e2028c04e8083109e2d442e48729118e1c3c38286f30dea193c32f88c3116622ec322856b097622ac2398535084617b42f2849b16852d6632f85d696a3226c02f80630e1216442c688b70726228c467837111961cdc1988b51016e037444881ad021203b44574b518662212c40280a30142024c427880916b622bc45f87050de6193c46186450dd6191c2b385fd148e298405280b501ce0c742a6854b063e06242328a3e945f193c2f345c1945e2d4446785c10ad61bd44594a2f945e231c2c988b70e7a229c44d88af0b82164c051809f013a152c2a48b2f01ce115c4488555169f2d3c0934b558ac61c643224a2f8e222d445ac88a3119e2d541b883770dea227c4598565145d2d6e3598b1c96b31c7446780a1013e102c1b88b5496af085c18f4b558146028438286f30c9e2d4e46186b30dd92d462e0808300fe15d42bf85b0969f150c24d4b4d8d4217ca5a5c64f0e192d2622b8b28966702dc5994b4781ae0c525a2c35706252d0e101863096770d4406e83569667108c2a24a5f83d6176252dc1eb0bb5290632785d69453297c03e4743818e0c2239ec5170b6d1cee0f583048e73028404f83230662296c45145c180c6017c2e085910b4e163a2e0c8ab115e164c041807f109e20242e088b70b622cec2af85630aca1c742ac855b117e1cf4514854b0a6e039c05b8739016a072400d473985fe040442588050a96152429a8537014e104c00387390e761dac065873f82be16e239ec1011196226c2c9884b100a027c04e8093109e202444b832b1452152c2a485350a6e039c05380f30826119c05b8125147e02d418d801b03921d0c003889f0e7a0da439f83990ec229044514a29945215223a1c89b112e212c40280a3013a024c2a585490a6a14dc05380f308ae104c21180c9000e127439c87410e761d0c3c387810f4604ec59983dd035e16e2599c8cb1136225c19588a306a20ef41b9862906360f9c1af88c7117e087c37d82db04c9170645588af0b26027c04e85c1166614dc05b8127167d2d063788685117e180445d4b3b915622bc599859316762cfe4488b3d965e226a59dc09f013a28840934b39835a16e259bc2dd04752cd622b849a9667164c073854b115d2cc61888896965f03b42a54b2d8146028435986750dd92cae16e86ce96531a7c2f94b2788ae1272592c6510bb12c8e30c8a509643108c29c4b1f953222fa58ec6f311852c6e25f856896231c8c3864b078a2e1b4a572c69f0be911de461847711262b9423b8893160e07ac44b81db1622224458ac0dd06292c4623b889303d6225c0ed8315115e11dc4498b11016e2c54076889a963310c42eb4b17884e116423e4b158646042c118831f11352c4623b889303d6225c0ed8b11061d2c4e1de831c960f11dc44981eb112e076c4558b07161328841894b07918611dc44981e903be07ac44b88cb0c3622ac0ed86f3119e2c1c448865b161214d2588c8c308ee224c572c1eb15ca225a583c11d160d2c3e10b85f8961b02dc29c465b8cb62c2e21a85d695cb1bec44f839f15c92c262168b090a6d2c1e58383149613212c4028093017603145084b07873e1bec44f447788ee22fa582c5f711212c0e32886130bad2c06003879915ff1fe439e4afd8356287e50f807c941b0174506879695f703b42a64af985220a2c1f745f781da0c7a23bc8c30bee231c32886a10bfe076c2eb85f50d9e072c145847695ef145c3664477845a212c40280a1013a024c2fa85f30d9a1b3c1068413098e11dc271825506462bdc39f873d0eaa1ef4003805d086e02fc29b4af78562212c04987610f321ea43e3807d04420b7c2348af5878a2bbe079831c8bef230c2fb872315cb1bcc46745f78146028457785f70c9e1bb4378869f0c522b92579c32b11352b965778ae50be52bc6061830695cb2b944534aef8c02232a574c89115cf031c29c45f783b6174c050809d0bae232c2fb832304aa08342fa83230146028404f806300c21a7c376869b11360cc419588a314b6225a2fbc8c303b6108c2fb88a7084e2b9c5748ae50bf12bb61b983e895d3)) (q (ReplayFast.packedGroup 6 0x2f3c46e80ed063a0c7c31382f513260b541ee88a910d21cb42ad898f17ea2fcc1238a2f0d9d2fae058816701c92ece552840105ea264c20182d51262261c4ca8baf06b226345d98311122e0cac5e788dd01da0c745f5831e97fb07541054beb87ba22a44348727132e263c32f8bf30d9d2f3e025812497672a94200836905ea264c41280b102ce039454781db0bb21c9c5f54aa59262261c4ca8baf11562094552898d0c4e2edc48b832b17662374076831f041a09745e78bc117f7067c2024bb38c4e012c12f825d03b607dc1008309060a02dc1b8812506ce06ec163827f00e219f45d94aa5954a22ac39587270e5a264c4cb8bd90cbe2fe61b88704954b012c5524bf7833e16e2552c86b1156209439587270e1e264c4cb898f0cbe17645e681db0d4209544c88bb104f62a925facbf30da217cc284845709412fce5f085f10312153a5f8c1d706cd2fbe5e9825e97a303b446e4bc18082012c46e80ed066a04325d7c86b175e2f44313886b115620945f7899716a20e5c1ca80710892179433e8bc0975f21ac5e88bae97df0e645a8c40516a2063407f4bed85320d9a5d7c98d175e039c498872b0e4e26544c989970cbe17640ed8257151e083448b832b063d2ebe4358baf17a310045a88bd101fd2fae32f8996975f26544c786291326039c49883dd06b208b443588a910d21c9c39689971316197c2ec81db151e245c195831f063a083410f8255009603f40bc8be1175d2fa6106831e97cf08742fa4be597c217d25f1c64f0bd12f8635386a917bf01f454f83ca97bb2f1c1b44a07940e01f25edc27b06cd2f661b48bc708092f5e17a899297ab0dc45e9c1db06092f460c88368979f0dc4200830503b6095a5e6c5d90d9e17d40ed82d51797083412a4bc98a5606fc5dd4bc7831605940e14bc593222f0e379899697831bcc4c84bbf8846142424d4bbd8e6a14ac3774bbb8d2a1bc25dcc917176f080c5474bb582860da25d9c4490bc92ec61b7836702d2289a544c39308091a563448a888d271a4c0378694975f197c36686cf0bb2143c1458bad85be2eae03e875f0f4d1f163fa87c49753185c5954ba780da01ac34b4ba588be153a5d1c0ed0a9d2e86165827e973f16242c38070973b160c2c280709737166c2de84e30a912e6628b86a10c12194c3664b978c0217e25cac313061e05cc0714b9389b214b25c7c3bd06352e360fb85e6859b00f41664b8b805200b42a24b4f911602423afc7f50ebd2cc620e84be952320d4548891e8fcf1fd43f343eb87d622fa596c1e708ef0dfc18243eb915e163c2ba88ab0ade22dc46588bb1096024c40286011716156c08083eb0a6a10b429b85f314c217e42a685490576290c053859d01eb01f407a87650fd61dea1f5c8af08ae163c2ba856f11962e2c2ac88bb0c0222ac05180a1013a14d4211849d07d61c8c596862908ee224c2ec864f0dda1a7c3b0c5f50ea7085c44d43eb915e163c2b788b70aea22ac4658b8b0ab6156422b8b8d114622ec3008535086a02740518423093a14dc05b846508ce212c0508093100a231c3168b4f0a9616743b085f5041a2e3c598825503b61764331805d0ea61fd43af807d05b21b442da83ea9663212c0498805069a226c44b80c1147d0fae10686011096028404e8093100a09540ed85d90cc61b2c02e87530fea1d7c03e82b907da0fac19d837116612e3e4258093100a02fc51f889a8ec302dc300884b01262014354807d0ec21fe43aa8b8f0b7e1b1436485d903b62e4c02e816301920fbc44b832306252e4e57c8b918662226a5c7c093100a16d40d5805d0cc60b6c3694b4f816e163c2b788b7115e119423385c11096027c04e8093100a039c2a380a7024a16e419181a5113628fc2fa831b0d3e0eec1de8b4f0e412e362c78575115e15bc4658b8b0ab2156c45588bb1196180405180a1013e027439387390a6e2e3429a80b708461274316834f081a04941dd80e7063a226a5c6c727165a11dc2ec864f16220dc41d48305112d1ce6393873911352e2e45d88ab0c02212c04988050a6a108c2168a4714c217e42a68a4311352e262ff8b87886611ea5c2c20d0bf12e0e16e86d2948f028c04e845708be291a5c0c5ff0bad296e3028a5a96ff0eec5a14b758cbe2b4a5b1c34f08092d460598368969f163444f4b3d8d42230a2e4c1ad0b7d163e2e080a3013e017c03185c9167a162c5ba858e967b172445980a3013e02745a8857f116e2d8c46388af0b2a1cf459e88a7112215242a5845701ce2d3a5b1cb5111662dfc5968b6296ff1c8c5a8cb5111652df6021823896f71bdc44f4b798b2a15225bbc45f0a2e11ea5bac7250ba12dce2ca873c96df188c5434b638df2230a2e4c5c9115d2cfe21185348b93232c5b185c90b82017c0318b3f16de22ac2c7889b116616842cf85370a6a22fc39c8b7316ea0eec390869f16ee151c18c85fa96ef212c04988050a9a117c23288a70aae224405d8a3f063d2dd618e884b012620142a380ed1122155c4538425148617e25b9cb410c0e231a5b8c31d14860c6a39ccaf30e72225a3b1c76300f92dbe5b185510aa62dbc4484b1f8d3e2c7a5b7c8a7113622fc5b6c0ed16d7117c2a64b698d3e22fc5b3c60d15312cfe5b1854916ce229c2ab8b3e96c722cc02f8063116e162c5b18555115e229c2ca854916cf117c45f4b658d0a) (q (ReplayFast.packedGroup 6 0xbe217bc0a105ed0bf605082fc809b00e402641c7813e071a027c039009d070e04f81c2949300fc52440fd807603f207dc03b01f508a601e822881ff00ec07f444f805a113a17dc0a105f5071604f81c4844f00f4113422b807a08aa229c02d08a51146016845088ab00b422a420b8056082a104c02b0411081e0158206978f027c5e34b31899e2cc2568c02d15a12f960fa81ff04fd2f7614b82fa979306b419c83e8977b05dc2c8806f0771091e1e882469777012c0964bb98972192a5dac1bb081d13e637484f90de1288e02584a08daf12e42834529865228e2123c24717791366025812e848f091c2fe88ab104a263c26c86d7072e0e54038899513d6180417a85291776263236bc4d9131e091c2fe88ab104a26544f5860105ea26342058bc914451366498898f09b2091c2fe88ab104a26544f586010dae26345dc8bb506e20e4c1cb8395122e01c42248bd8976b263c12389950c02263426c89eb0dae17f443588ab104a17942f38bb50892080403844d989b22ef64b9898f048e18344ca44d9980a2ef41ca88ab104a0e5c0388bf3048e17f426c8be4977b30145f982470bfa22ac412840708160d3c4ca8bdd177a06fc4c98613131a30046018070980b0bd45f24bb58bca179c21f81f7176a006a5dcc32306562ee2601c44909be1792600c367053a2ffe10085e697e71cac5f24bef82ca10225f5c26b05a52fa633e8645099e17925f2c24717af27ac4ca4bcb832a0da2557caaf0e192f0633b867900e12ebe145830496a3280c3864a8b84e60d9a3afc75f00f9288e203834f17b9091e5a88931048e25cc5118323069e23745e08baf130d288e5a88931132a091c5e5891706562a2c4c5898717d20b5417482ef17ae261c1ee88ab104a2f943678a23173a265a511c64f10d622ac412865f0ca626344c88beb0372024451185a90e412fae2048371072e0c1403881db09b617b25f2c35917c92fa643588ab104a101c206837103820c1446e804f03b603b45f4825495172d44123897317de0e644cb8a8b0c9e2fcc4c982f5081a067c4c38beb0e421bb42c985090b792fce1238973132a24c45a88bef0732265c545864f1796245c1958371060a076c1ca88ab104a0e5c038865f0ca6261c4c6899117d6191426785ec97df101c20482d505ea067c5f789929517091c4b98b5111562094545899305ea101c1cb839500e21bcc37a899113122f36359867709661912545c517160e1b3416a869f081a1c840cf8a8a97972d44123897310d622ac4128393176e101c204898d05aa0bd4174819f13262fbc4c581c1009e2f2c3158bcc97df145c36885bd0d3e164c3904b5196a21cac4c94bdf857a0aec18d40c381860e2c1834b51848e25cc5a8834f11ba24c419183dd06b222a4434872d1316145c4c380ed063a0c7c15c8bef0b3a166c5ef4bef8b7a153c0d1845b17bd2f665e985e896a32d44123897310d622ac41287270e5a265c4c58517130e2fac4c7845f173211fc23d89910082108c5d8827904f608ac12e82d5160e193c32f85e513191d6e02e87df0eb52d464ca86c31262091c4b9886b11562094393872d132e262c28b89870ab22fac4c7862b08be2e645db847b08fe264448b842300822ec4195827904f608ac5a882d504922c1c32785ec96a309540ed830506120dc405b8b5102562f625f5c69f175f2a644c744d98dd213643774247848e0d3c46e8349122e24c45d7822d07ba11d419183591152208c4348bc1130e03b418f831d0572263c5f385f308ce11945f5817f17bd2a7e54f807c97d70434084804901721d3457fcaff000d2f765ee840a8f831f7c3e04bc18d3e1c842c98987131e03b418f85f10a9d2ebe123832312620d2448b834f11ba261c076831d063e0ff41ac88a9104621a4396898b175e0da44c781310be6119423380ed0a96167451f80b901592ebe1ee88a910d21cac4c98bf3131d286e16f805d14361ea23dfc7f10f7d1d5602e87550ff21ea416f8aa585660ac418d4247926222ac4128aa50c4e2edc48b8baf11ba0ca45f582ef048e0dc41cb830500e2076c22485ea848f24c44c38baf11ba03b45528bb7122e0ca4123862717d60bbc4ca831f041a0ba4455882508120da41b3819f02ca2f04038825b089207dc2f2867d04fd2f8e0ed8be297d724c45528bb7122e2ebc46e8329130e189c1238407081a0dc40cf8bef178226525d7c931154a2edc48b8627048e22ac412804b132a0cac5d782e905de2fac03884490bca17ac33e81db03ee09fc1828bf586e20d9a5f5c397037610225d7c40717aa097a552c247131a261c4988aa511ba03b44ca8335175e0bd44c98bcb05aa0f741ac86cf17cb2f944c747bd8ff21ef25d7c931080e10341b88393033e245c5e08305175e0c7a552c98d048e012c55282f505d2264c5e58beb179b263c43588ab104a2f3434f86a113222ec42ec827b03b608ac12d4beb930e091c4c68aa505ea264c5e582d5132a24c41ee83590492263c547891706561b3c5f2c8a910d21a7c39085930a96152407985f117c20c6a5e5c64f0cbe265c5d9c3990e192a961238995009624c44c383dd06b222a4434840706e20e4c48b832b15492ebe0ed8bca954b0c140ed825f04aa18a4106898f13260c7c18d80f317c9091e498898706b220945d78995154a100c200836917662edc48b832b17d6) (ReplayFast.packedGroup 6 0x145461d4ccf8a2619543664043808611f2622c1af0eb21e2a432c16701620382018c037006231144324ccd925a1cc449f4af18cf617b21bdc37b15e1332e022847e9993026c04b85be998f142c22d847e998b19ac4314cc38992287a660c377197f06b41f44cbd885e120265dc897001e004c00887fc830705c409740ab830602ac09d4cb981ce2d5a65bc1890b3627e265ac6050bb532ce00887f497fb0044426481597fa2052658c0a70a9532be28585bc9543008400f8aa1021532b6259852c9957112c2f44ca983ba2842653c0ab0a9532960bf85b8994713bc2a44abd957a1c32650c75f13f214dc29a8435085a2b8405f8afe993f1f444fc4c9d830e0c7264dc75f0ec61d042148ae083af075c13e4c99808e08e264bc373179108c611885f8992b0ad415d823699271d7c57084350a7532463af876315c210a43a08c8f818214da214c4290a691de618e8bdf0ef203da646c535084617b2645c0c10a7132262f68834990f09c43234c8586e6320e0d283e899030dec63fc0c9060d00f6009800f007931f633f85ec98f7198463cc5150d9931de066876f0ec530fe2bc857b187d31d633d8a6317aa17b2639c66f00ba1f92638c8bd10fa287a637c1eb1667176c599830898db0dcc1834c6b8ebe1eea634c1db15c5319e28885b698cb1a143734acd959a14b2631c2dd07cd31861bc81e70609317e3e287ba98b7316c5cf4c5d93aa145c4bf4c5b8d221c34152829b0bda191c325844509fe2b2262cc5090b6d315e21c80cb0ee61f0a62ac50b143d314e16e833707cd31463b580cc989f19ec2f24c4d8c3e0b745834c4b888a1082624c6571439311e2fe85d8988b145c23f4c438136025c2de4c418b12161c61fca03075a1c32459c8b30026003c00887f0800f10e400387c282b705f4055815b02711de63bc8762987b06bc61dc7470f1530e621a8534986f246c61ac595123130ce6198343067623c2619c8f7067a244a618cc3106660cf44874c3191e20cac479487b86e621ea617c26d0c9130b613d8bb0985714542878a1e98531bcc41640df81be0e9c1884c27984e23cc1a388d4984f0cd419988d0984b24f432c8938832b06540a94c2385960b3c0ec4c219782191260fc08f09fa1934439827c983b1bdc37989548a0314042394c1b8dea1bcc4d74c198cb2175a60bc5d70fed302e60589d50cb2271a60ac02b00520c4a609c6d90dba1912608c19901fd291652289ba981f185c30f89c880a302740284c0d981a23cc19788d0981b0d0419688d49817194c32f89c4981324e4443890e980f2384076893497e705d42a248838b8215cc4414bdd8dea2b2e37b894c911f0a5c323488b8c8a21cc34e486f83aa21ba443c1eb14ad220e2b1857710e601c243fc31306220a94104487b866e1cea43bc4bb084121ce322829d0c9921be14c820690d70ef41968a3090c707a42ec485f8e662b2a00dc8410035216e414886290af209442f4853903e216a428c81710ad21264248852909f20c4428484d908a213a416c83d10991ffe41087fe8ffb204c3fe47fb901a1fea3fcc8390ff11fde41a87f68feb203c3fa47f390361fca3f8c82d0fe1024640480908fd720243f547df900e1f7a01cc027007100be400802e8f7300743dc486780562fca401c2bf17b901460138050809b009c026404f804e013a023c095008d011604a80448093025402440478062011a022c0310089012601880488123200c048401380260242008c0110121003e00780908037221c00d486390de006a42fc86b0035216e431801a90af216c00d4853911e006a428c8770035213e445801a909b220c00d47ff90ce006a3fec85700351fee428801a8ff321fc00d47f790f6006a3fac85300351fce42f801a8fe321cc00d47eb909e006a3efc84d0035021e043801a810b021400d403f807e006a01ec03d003500e601c801a805f00bc00d47b98ffe006a044c089003500ee01d801a80bb1ee402e40078f72001a3d7c7b90f5d1e563dc87948ee71ee43b947858f721e1203ec7df00f91f2e3ef87ca8eb31fac3ac47478fd61d1a3a2c7eb0e891f663f587d88f571fac3d547518fd61d423a0c7f10e811e463f887908ef31fc43bc476f8fe21dba3a7c7f10e9d1d9e3fc87668fa31fe43e847a18ff21e823c7c7f90f1d1db63fc876c8ecb1fd43b2479f8fea1e7a3cbc7f50f2d1dd63fa87748dff1fec37f47678fee1bfa3b2c7f30dfd1d763fe86fe80fb1d9c03e47598eca01f202ec75d00b91d5e3ab805c8e8f1d6402e40078e8e001a3a2c745000d1d063a08006980b137c0384c038c062b4a521c033148528fe01a8a3e955f027c5574b758c122dd255cc73115712a463428a90958302845604a9b8d422a6a600c60514bd2d063918b4097fb0cac53540f7806603da170c09905c106be04b81ae8363025c0d840cd8042033216fc09905bd07be01181ee83e3008c0f84223806a088a110c035044111a601b846888d700dc2354439804a10e221bc025086d146604d8518808f007c0234045803e011228dc09b0a35012600f8048819700840654bf385322ff25eec0a117b92ede1a48bb69727028c5c94ac5805a2b12561c02d158511ce01f847288df00fc2374471807e11c2028c03900a114c605185308a5b028c296452f814614ba070c02901c1038e01480e281cb00a407242f98142)))) (q (q (ReplayFast.packedGroup 6 0x189c2f54bb3805a00ac31285e8871f0e3c3d8c7470f612aee56e8824908b290c2a5481b95b21fe22aec415094d0fc6004800b001a206c40b83f1109a304442285af0b5a0244156800b0012003441487f91b02360c69c87fd0a02164c597880d15761572422c0090016003467b88489037205c40d8d83108920f63e4846a90370024006800b109a002c004800d07e220a42c9881710362cbc3fd481b801600240068d850ffa205c1f885930aba36043fc85011052304441e881b01220ab455dc3dd100e20040168027001a002c00e80690012152c2a48ad901e603c418c84670ffe35043ac807d1af62f9c3da87ed07961bec1ae86af03a21b0c0ee81e50a5e203c41a86270939206e0058009001a164c0328029004e01a40da85ab0b5e049c56c881b0ffd20f62c98065005a009c006800b00d2002427b85ad0b522b643ff849b103715542c5455d8b26201c400800d0016007400487f910520c6c18e821f043a03cc0788d410a910fc640d88170052009c006800b001200ac1f8872107760f4c1ea884d105203fc6c187f904560c6c18e821701da203c406834f04aa0fe409243f18016002400683f10ffa0f7440388010052009c39687270e5620c4424884d0036360c55d86f70ff220a441e8b8b1766039c07980ed101a155441085170b7e15740cf8be1024a0c6c1a78d569767201c400831d194a2ecc5f084670be532962ce8ca4907b0194034859087fb03cc2a543f1805200ac189831507fa0fc4390481b902e00a4006800b001200ac426881b102620f44144d39805200340058009005620f66c183130ff20d241a587f51a721fea1c6c7470f620e321fec02900560c4c1fe831490370034005800910b600340058009102e20f4426808b004e00ac6be881b0bfa2aec42087f90456183c40782f504b12aee2fe802d0056184c55d4d81801a002c0048d810ff1206e005800d0012213419583d502f21a7c403880100ca00740348d89104a162c56e8c8f0b5e20340da87f917ce206c6c3819c90372f9c0da8179100e20040148027001a002c00e800903220534092881b069e1fd410b85fb06360f1c6a04d8982f21a7c5c588390abb2f9c2ae880d0aaa2a64410455d80160034004884d10620cac4038801003a04040768b2f0aba346418f854d0b3611d410b8d410ebe02e43a58049021535f640b883d001a002c004884d07aa1a7c2d587f91b0235f442b8b8b0aa615443fd8b6d104135f640b832b17ce06e40bc880710020034005801d001236246be87fb01f603b4063819d1a32153409880ad1a8135f601480270aae208422f854d0bf6039c10b8d7d024936261958807100200a4013801d15ba323c40681271b0f039c68c8d410a993606016802b0bfa180455d4cf78dea1fc25d9c8071002346418e87590f6a1bdc1e5483d9b021aec16586bf19ee360435f883d0d762eca6c0c0670016024435c86bd04fe360467bc83d00ce01a467b86991b0e1bec40d4d8787a20e641b34d85805200ac1d483149b070c8c1958c151025360604886bd107a1ae45d9c06900ce1a5c6c0800d0016002437986fb10922ecc3f94d81801a002c00487270de621226bfc39306cd0b1616282f8990b0f046424d7d869e203a6bdc029004e07042ab812682c30fb40b083e69af3131c29a4d779aea0fa40af85369aeb058c29b4d738da20f8c2df4d7185b22f7c3674d6f8a2e16fa6b6c0c1060d3226016802b191111de0f684769ad709e43234d69838210326b3c61b14bd35962d580909ac7039c0cf81249ac319cc2f64d5f842e08da6aec45f1699356e097812b031a07126acc6750c89355e10b87f49aab197c00d4d53991e07b40f28d518192353e21a842d14213226327865f191135360c983da980b0c44187870d01b20a9c6024d4b8cd60e143824d4983da17626a3c67f0cfa01c26a2c0dd0621350e1b883149a83119423389fa9a7f0ebc1d8807094a71c341d783b114a52a9e38685e702ee2a9a69ec45f0c2318442fc4d3b87061c1269cc0ed16ad34de20d84729747166c5d14d3587060c12699c16b06d934c61b4836f05360ee215bc36905360dba0e7c2b7039e098a697c2030bcd34b616e861f0da134ae1c381a707dd34a618e8d19078a1d7a693c8750dfa253a692c2030cfe19f4187831302e601c2691c6f710ea253a427c8b70022003c4274a0f83ca283a690c037143a347268fc34b151d34762768d1b831227e268cc31d05720c7a68bc4590a99345605c83069a27189c025849e9a230044009803a8e770cf439d4d0f926a343637c893c9a1707ac1844d0985e61bb2144c1cd05120992683c6131205341632f86cc9a070ce456a4d018906106c22846178c2e07ac5924cf98b0a33e2586c423161933fe32886cc99fb07ac11c4a7781360264368468f8d1e29da67dc42f08f533de015802d0bd917062e08cf699f32d441d58b9c99ef027c05185d099eb00dc019854c99e701743ed4cf18372102a15dc42f0a690ad615a82bb04750d061a08cef835a0fb2676c41d099e1142675c45f08f533a63a7875699cf16dc0c085be991b076c6464ce58a2a132c3664ce388b21522670c1ab0b71337e50c830899bb28641824c2b813630aa66dc7070c89314e1b98c5299b319cc2f24cd78536191a66ac5ed10de192a669c0c90a6d334628a85b6987716e42db817d035e) (q (ReplayFast.packedGroup 6 0x1644128821045a0d4441c8ca907e2207c40b8325105206344188b2d18fe172c4038801003a27e46488a1d041e35e418f84590b6d20e601480270b362e6c6b1854a9043205c1f8881f064a2bd440783f1103e205c1928829031a20c402c882518fe172c410831d063603c46088caf043a20e2657c80710020074648859b0a923504580c4611602088a608c37f060a29fe14583e69043063402c855908ea0fc440f8817064a20a4006800b0012213441285cb1b12201c400802d003a00ac0ca80f1063211642a487f91a82119c4fc807d0f421fb46c085f51042006c3508a7f03ca304441a4a7f860a07441bf8266904300b401586c30c521abc2f58639106a07940e844598a8e20e46c085f8832b0fc440f8817064a20a40c6883118fe172c4038801003a0c7c2a5854d0b2a32dc2cd877f0ec604f43e480670a6a104c51f846a80cf03040564059902e0fc440f8829031a20c419285cb1576203440388010aaa208422c83c300ce016400080f1063e152c2a6859b08be06543b14059900e200402c8cb71b1a27e202cc533100e20043b68a7f195e2eac02c4a7f83560f84066830680b31db42998807001a002c00e800900b20334183838306fe212450e85750a221fc42ca85bc80b301641c083ef1ade0b82033c3f1103e205c22c83c31052063441885cb1576203417f8807100200a4013822d06a2019c65b89f908b632bc6b1854e80cf0bfc1f8822d06a20024006800b1b121fcc22c83bb0a6620a40c68831103e2aec406806700ca00a4013876d1b0a039c53f8125038a062c1b48ce1077216542ba87f09b0b205c1f8881f064a361418f4a7f902e20a40c683f1103e0c94004800d001636243f98abb101a0194014802701ce03c409280cd038a062c53f830688b3205c0c6883107e2207c1928abb101a0bfc0328029004e0c74073875108b208b41a881251b0f067c0e2818f0316361a3a8c38103560fa222cc829102e0fc440f8325031a20c418e80f1063614cc2e5880710020034005801d00121d441c1837f109215d43f8859518ce152450e875708b611644fc82190e811d46414881707e2207c192818d10620c74078831b0b962aec4038801060e1d441f34d89902e20a40c68831157620341f8881f064a201c400800d001600241de83731b2e215c6c4855510420fa40d581a5060a0c1c18d831d07ce029c1178751846a2a94066876b0ee21d7c3a88045198d36261f882ff00ce01941ac83b3103e0dcc40b83bd157620341928029004e0fa40cf8d89024d365e1f8881f102e0c941b9830510520ef418d81cb0b9631fc0c68831100e2004006800b003a00241f3828b154a32442cd854908ce1fe26c3c3f1103e205c192800d001600241f48aed06e2361a6cacce90089364e27685f29b1f2e2c42b418d801a002c004818d10b5345e0cf83e8832b1e6c111409180ca003400580090b5216ac2d3819501221fc437c86fd105a1fcc516c279145932f62d3819499530f0c109831a831b205c1f8881f064a172c0c68af587860c6c10f88388b970c9457a418d87e200340058009109a2aec406818d0aae364c41082ff100e20040148027197a1d344fc845b0a92153427280e708fe011411683510b9604920f3c1e7195132f61f8881f102e0c9468b8825001a002c004884d157620340c685571b2631fc41088071002007465e874b0e9e1d7c22d85490a9a1394078847b085e10943ab8aff06fe07841824c7f870231fa65ec807003a32f41bf8d8e9b2720843068838997b0c1c18280c1100e200400e8d9115fe07740f080451979364621285349987200400e83190396330a11ac2d5041a009c01585fd046a09644074d8f857628726c6c45b0a9132f650e8d791979362e0cf8126831b0bfc1f88abb101a06341a8800d00160024426822d1a2e209440b8abb101a0fc440f8325100e20040148027003a00246c58d8d024e039c07f8d891a320c7c2a5854d02f20dc42768307060a1d8c06081cb0f3635041114d8d87e2207c40b800d001600240cf8aed1b1a1fca576c325077a2bb26c6cabb101a06dc0cf881707e2207c192806700ca002c0048d8d06e20fa41dd87250ade054c1b78d8f0e420b2c04886bd04fd363e0168027001a002c00485930b8a152422b849b1042117c3fc4d8d957620340db819f1a2e209440b83f1103e0c946c683e9063a0c6c6bb83ed06fe03c40798aa5100e2004032800d00160074004856f02a60da41eb809109c2326c10e87f89b1b019400483bb06d215bc0a94d8b87e2207c40b83251a2e209455d880d05fe201c400806700ca00a4013800d00160074004884907720e0c183830501923624093819f07d20fbc57c83c3078a36043fc8a6113f21d7c50e87a705c219943824d89902e0fc440f8325001a002c00480e701fe064418e8197077a361e1b487f29a2f2aec4068553171506360148027001204ac097818d01fd330e68b8afe95772aec6618831001a002c0048d870ad61fc26c3c009001a002c66188310afe1bd44244d85842e20e2661c00900160034661884907e2207c59c8add10ae15d43f8859510b5330e40b83f1103e06b4192838301860c145e48af907860f140d688071002007459c87050b7e13946614d8387062b52657c59b195d35f62ca8b2e9af70dfc6904d578cbe1c12685c0c71a1534e6398870c9823) (ReplayFast.packedGroup 6 0x2ade0048ab6807b002401e4ac78012316a55fc0091859021e00480869577002461048838012220a042c009010900ee004803a81130024044403f801200fa55cc009173d1a560048694955f00245ce4a9f80122ec2548c00917812a060048b9494db00245364a4f80122b1a515c0091501289e0048ace9423002455f485f8012217a1d6c0090759283e0048ab8941b00245154a038012293a038c00900e121060048a26906b0024501483182ee05ac1b548299aa614da412cc7b15c120862aa8126903f133c25e481785420bea400c65f0bb11fc614c827c8fd714dc42b45c38e4e002440083a9010e170c3f5834905f20a8c38647eb8b860ea400487eb061e0c4414f8175173e301407145c380120ea43f587f116a220b42e183d10df61fca3f8c3a90af61fc438686810df220b22e1c3a9080e102c1a58171001220041d48085010e02243f58b510386170c360872090030ea439888010d1a1c32407c16d08152006004880f06921fac39883a90e1a2a043428800902705c40e1480f8e620ea440782f505e61c343428209061d203e004873107522abc207480d86560c12404c4e51a351a06004867b0fee1fac50183b10d021a0c33a803f007202242c48b9d02ea215c229852f06220c54104824b0a6a127421987fe900f05d41884801841205d418a43f183b617620f4c00903d108e621a842d141d08d6530846509561062119c54d09da152a107c215192a17d2075c0eb0a96060408441e98e6633e20d3c1e903be28420d0c0ed021104161c483048123117c5bc4069953e0f32032c1ad0211016616c8c2a805b165459c402b8a061c82014c5050c89009e3cc822080170ae4005401d83960c12006ca0d0441002e15883e680132024014800d00160024015805910260194420801d106a0c54013880f17662a443398b9b1091009e006800900161fe40168817104228c200ec00d001600240328841005a205c410805910260fc440f802700562aec1f382d5020a1ffc414801d0c52069c12f820d069a024200ec3f1103e2084016800d001600240348abb07d204143ff8829168a0f9c11a828f100e200400e87f504660b5c4128af5034220342ab8831034a083c3b187570b3613242db420f801a002c004884d102e20841f8881f005a2aec1f4823507ce0a3c08287ff168a20a43fa82d70466209457a81a10c360164400801d0e9e1dbc02380cb0a7217542168239041e1d020d0c02d102e20841f8881f100e200400e80ed03422cbc190854d09da083c64d4b45805a205c006800b0012208418e80f110b52bd6410802d07e235dc40f4235801a002400581050ffe20841f8881f005a2aec1f382d500ca210457a820d046a069c3fa822f0bb108ce034805910260fc4014802b0aaa2d120d3c027005618a412c4105801a002c004884d0c3204141198b19034d08ce006800b0012213455d81050c3220841f8881f005a0f9c14585d8820b20841f8881f005a205c006800b0012213455d83e7051e18641f48059102600a40158af5034e10c426484810466203c189834d0ff6041418e41a7801a002c004884d15762bd430c83f1103e208401683e907ce28dc0d3885695eb205c410802d0635069e403801d034e28743d4802900560164409831300ca01a41f8881f05620b8411683570aa62bd40d28830834f01a41f8881f0356069c418855310192bd6014802b00b2204c189806507e2201c400801d15c228743af87890f520b84116823306ae04040d88cc710512aee02c8813005200ac6a148398b7e139428d406590420034005800907e2207c40b8059102600b418e802900560c4c18a837107ce0b74407834d0ff603b442d402d80b2204c014802b1a860024005800d00b2204c40b83f1103e0ef43f98af510920eec0328abb10822e6c359802d0e5220e43908cbd145900b6006800900160fc440f88170ff22aec420805910260ef43f98af510922e6c01688350c6620a44268d81078a0f0c4038801003a20c43828d4b0cd229843af807d0faa2b843f681ab0d5e16fc2f9845f0a3520e639488390e4100b6016802b1ac12e6e006800b001230a255dc00d001600241f8881f102e016440983bd0fe62bd455d884897171b2c1f74af5805200ac22cc39f062902463fd80ed064101a602c881307e2207c40b8065005200340058069001200ac22c83bd0fe6024418a839f17161642048c009001a002c04887250e52212400d8059102600a4015831506e22aea048c00d0016002422c881707e2207c1de87f307760164409802900560c541b8839f1092024439086f3105a1acc00d8abb99121c1222cc82108b120e62d48d649043016440983231829116640b831d01ce016440983f1103e00a4013800d00160024015831506e20fa40cf81270ff6040c5c585371049065616e818d8a2e1b4202cc059001200340058d8f1b120fc440f818d1062205c414832500b220e441088071002007463f8459063e152c2a68195196e14dc0608535198610bc6bd830488b320a4004800d00160634418884d102e016441c8abb101a00a401380e70632049c22c8bf69073205c0c68abb101a0fc440f832500ca00a4013831d01ce361c0934821902e2aec40683f1103e0c94014802707862a9468c83ed01ce362a02cc81710520634418800d0016002442683f1103e0c9455d880d05fe))) (q (ReplayFast.packedGroup 6 0x14d42118533056622ec34285e50c4622fc2ac85fa964f14d42118083010201fc65d8add112214cc15988bb18ea19ec34288c3164e231a63ac2b3117617042f285ed0c4e092c2ac8b68964f31d445f85c10a6a108c29980a3013a181c2fd8b4d164e156263ac2b31176189c4538a9b117d2dee29a84230e4e2b7c44f82b311761bec63a88c295bf1c9c1cc8ade8f631ec42e0806300be2b5e38085908f63020c040807f0f622b5c65d47b18f620acc45d820316f6311e06e8b91869a0c4a5bdc2b311761ec410188bf11222e442f5862716f52e4615988bb117e22442258b7b914e226c5b688ae96bf1bd44594ad79a761bdc38288a3113e0dc4544cb5f15bd1ec644987b1117e183c46547b19126232c45f889b161e226c1998217115e115c15988bb0146027422f88a70896126c2aa8b0487d7075410442b387d60aca1c8c7b10721297e23185f2912f155424d466b87a22a22159c8cf05661bdc5af889e8b1b09ec32342b391960acc2fe861315ae225a159c8cb07d6233c52f866b11460acc44983431096024c402889b117e085c2fa8b9709de326445742b397220acc448834d0b1a028404f809d0bb2076c12a820d11360c7c0738125016e03746b24a5f919e1634040807f010632ec52f8d3b1145297e041808100fe32ec46782b311222dec1a78a5f11252dee050809f00c2017c6bd840e94bf163452f4b538eb61d72560c34d0aaa037426c48979582231a2c6c65f16a6231a159c5c1116e163446383eb119e0acc44b872b1196228c1a28b7b113e36d46604b7b87d60acc2c688c716be225e4678b53188e2b02159c3eb119e1634463884b0126020403f880501060acc451872b16a62b042fe85d7112e32ec0f581ed03ca224c31488cb114e0cfc62d842701861bdc570889f142a2b7c1b88d14912f0fac46782b311461634463872b0cd72dec1c98ade8567076c2c688bf0202170445b884b01260f740d688af11360cbc076810915f202dc335889706260c541ab8371045a0fa41f78db905660f143d38db78ebe119c5d1466b87d6233c69d858d07d6233c46585c1116e0d14334866b035a024c40281eb0706030c6db4db987d20fbc15982e09b6f0fa41f78a1d05661ea41704ac18ba6028c05086ef0d662b02062c0c50a6d16361f585c10d8636dc39b8db707d6233c37b889f07a216326dbc3eb119e36e4451865f0e0a1bdc6db4db9917e232c2e088b707d6233c2ff865f1002212c0498805035a0d1457c8b391aae16fc6ce8387113635c4615851515c2061c6944db7913e0dc456f4db5877a226a6d9c1cb0bb136c666186b09b5f19443674dad8c262c926d5c4cb071d36a630983f09b4f0d2c6a247c18f821eb26d2c4c90b7d360e19c8d829b47198c57043eb8ba60faa6d0c22b04a9365e3278a1898070e0c1834b9f8d4222fa2e0c5c1115615ac2c74b69813e027402f812f025a02bc0724b1d85b22e7a523c66705b61b3a2e0c5350b8222fa3b4c0cb0362060465845c18ed2108c2e088af0bf7027c04e8a470a6e153405b80e7024d17062e088cb0e52231c3038769012620142ab88af114e117c21285490a9a14dc0c380a714c217e451f889a8b831da4080884b013e027404988050b8222bc2ab88cb114e2c74463861d0a6a108c2198425117614dc05b88bf08be2b642a680e7030e029c092889b16d21a7c2fd8be7042e28fc50a850d0e96332a5b4c3231196231c2c9889b117e229c30e884b0126201439083bb1652193c6ce8b70965317942f6824b0c612c7645f87690b82155c4538d97119e2ca405080a30dda193c60188bb0ce62c72594c7690b82155c45388af08be2da42fe8b2896d322bc3b485c11196155c45380a301422da437747698b1e226c45788910abe16cc46583350ed1328e2788ca28ed3212c04980ed165e346451c82330312168e3b485a2955b108c5564d9f81c60c526cec4e509e21b326cdc2dd07dd366606388909b2f15bc2c74ad5867e2b526c7c28f07cd363629a88aa9b17053c1b64d8987160c126c3c26703a136160af8cf399e6146a6c0c7d70a352b4e30a8ad296a7028c050864f0cb22d4a56fc0a1013e2b7a6bdc40d07a20eda6b7c09f013a01fc6a94d658a6e22aa6b1c4230bc935862ba858e9aa704bc09680af01fd351e2508d370945107e239841f0c892a26050809f1511350e17a86e89a7f0e7c1b34c99863e03c4076831b030a17d422f8bdf1a821d7c0ef874b193119b63798535191e032433687049a4b09ec3254cc786260c3c0b98cc69a370c3c688c39b073a01c267cc313061e179c2f5817309ba331e154807099871d243f74a2584f2289265ec36906de05dc14d807095a719445694caf89be05dc0384ca98b0a2abc5158c8987421c3262dc6691631310644d8011001e004c4284c3f8e620bd43784c2d92e2256c5c789428bbb009401185dc98430cec1c18d3b191e1bcc182853518fe19b61498239099601743f2866c982b22440088013001e1fea602c32506352fde350892297832ec418d831d042e03b44734bb391e22484487891310d624425d8ca31133d2d062488ac495af2d0456b4b9f85b6287a082c1ed0209294e2098548801300245294b9d801234fa5cdc0091a211a3e004868e972b00246a34b5180122d425a2c00918812bd60048d24954f00245534abd80122af2567c009187d) (q (ReplayFast.packedGroup 6 0x2fc09a80ac984707dc61148bf832222fa6a0c65312452e1e30c8b869a3b051c1b64cc584e6191a404c6291011330619a890e98e3143c3664c6183de08843cb878c988b085c10e81ee98770e1416d83e6983f0e1c38245138a2610c423d4c0995c235c43af4bf7838217425cdc499093a2dfe025855a96f718a43784b6985ce1bb259ec3d507a632ea596c2f3081d2c160cb80b4849b017c126804c8b8b017c2e281bf15221bb2574c1a51855180e22f86030be52b7e26884be95af16542db4a89864a2c4a402c95712a223d44028952950325440f588f494af302447948cf832e0f6a465c56902d60542463c06b0b21230e4ab865f12a122fe05981509177244c48788d312220cbc1de8cc0916f017c0078b9a915f263c49089691b06239a455c92517ee2482453c8a30ad205ac26b8590914713cc266852e913f2b442b4816b09b6164219cc0c70672019244dc3251471224e02f80110026003c424489188e6127c25084d508a5218e161825c9097076c3f848378096097a404c04b04b900f602f803c8cdb0c0c33648058cbe30023f8c5ff10011d8632e8d488e87017c0b380708cdb00843364739988630ea335c61515ed069e01181a68473008c11c45fb8c1e28ea2c7c0371a81124604b8c44866f20dc63842cd866e2cb2159c60510c5075e2828c1e8147181466240a18136202204fc0371a39027616381d6812707543f84083893e13d4251408180be004400780130ff101fe02f8011001e004c429406381a602d2030c05f059900f6008803c80bf017c1ee80a30b1e229c15988bb00c617f431386231196224c61988c7117e0b7459e889b042e08dc0ed85ed0846112c248806080c7018c4558b3f0106020403f80a31976226c02f83251196018c45588af056622ec2f2864f0bf5018e6bd8db880c3017c041808100fe028c65d88ab07ba0d4429c8b691b31017e465858f114e0acc45d806100c6024c449862700be22ac3b08b7b14ae358434c405f9146017c46787391146024c449889b056622ec2c788a70c4e020c040807f014632ec050809d013e076c12f85eb069e108c574409f8106020403f80a31976163c45380a1013e1d0c1848305112202dc1b8834f179e2dfc20245c1884617a202fc5c100c6017c2998ad68127024c3358db48e87020c040807f01461d0c65d47618b1e229c1598a87117519ae049866b113e1d8452b86fb11851d8615988bb1b1a1792335cadf1145024e3b0858f114e020c040807f014632ec19e88bf0b8222dc11688a31096028404f809d0126201444d8355042e0c7c18d80e70776061433588cf0e4e2b7c205889f06e231841e3880d060e077405b80a7104222ac45780c9192235043d8c59b0a9119ae15988bb0b1e229c31188c70106020403f80a319760cf445f889b042e0c7c18d81850bfa212c04986f70cd51d8644d88a3056622ec2c788a70c46231c041808100fe028c65d833d117e17f442580a1013e024c030805f042e0c7c18d83bb030a10142068727076e0d64335cbe11475028e46580a30cd6224c199889a8cd7028c191858f114e0acc45d80a1013a080c313825e81471ec445180a3056622ec2c788a70c46231c45f808100c21d8434f86a11186295c323866b089617b40fe827d07262a22335c8af0ec21a7c3d888a301460acc45d858f114e188c46388bf0d42230c52b86470c4e224c44d82170cd60d2c582466b856622ec2c788a701020184335827d03fa2a042f684911add1d8605185fd056622ec2c788a7117e189c3b088929b73358446740a38f62228c15988bb0b1e229c2e080a30142027c04e806100c6363425185e516f6295c34c83a91ac21c9c2ad834b081d36d66bd88ce9b1b0acc45d858f1b1a229a3d8c89b056622ec2c788a71b72233c3d8864f117e35ec2fe86270c46224c46382dd042e36d411b4db9919636e46b088ab167e0acc45d85e50bd62dec10188c711260b7430f8b3d117d36ee0d681a09b73226c15988bb0b1e229c2fe86270c46224c46388bf05ba085c11b8b3d1b6b076c2f68d8d8846112c6c64d7b8f62193c2c788a7056622ec2f28d7b089622aa59ec64f14ae2cf43674d7b856622ec3d8864f1ac7358c29a4a81802a07f45404b1f87061d4e19283048b1f232c4578d7b117e117c2fc8d7b056622ec2c780a116f6028c58f86eb0c4a224c3a988be9af7183445f458f8b1e232a6b2c45d13f1163e45f88c70c3a170445b85170b1e108c67588ae95fb069457e4d3581720c2263ac33b1a69163e2c788ae973f1a84366458f8b1e22fa593c86f06cd163e2c782b3117617945bd8a57118e230c579c6091ab9163e46588af0bfa0acc45d88bf173e231c2c78d5d118617b452bc2b31176193c33d8b268b1f2e7c23a8631056622ec101858f0106020403f8af31975163e2e088b7115e17f445f845f173e231c28b82b3117611d4318820308fe092c2f081db1136020c040807f1976028404f880d06e20c242c788cf14ae0e0c44f88a307a210122c7c5c1116e163c2ba85bf18ea041c4484b9f915e22fc22f85fd056622ec3128893161e226a5bdc2b31176193c3428b278f62233a2fdc7b1119e020c040807f19762b7444885fb118e14d42118b7b11462c9c3d888cf056622ec449861f05ba1b3c6b2867b173e230a6b2c69f056622ec2f6886f117e191c59e45fb8b82) (ReplayFast.packedGroup 6 0x256c37d89d89cd338f44ef4e67891a135422a4e6592ce0e0c48f4e6393b627444c189d715e6269272fc98513b2274c4d38a9b13b9302e6058e5f139539861eb83d90021397e4ec865113b9031e063899515ce23b2063cc33060e325c46880c71cbb24c451888fa91a3234451888d49cb70b4416486469cb3059c0a84e578bae2542114c22903b1395616e86a10ca61b3a64bc9b912a625a464b89209ca7277c4ee89d9121a250c4e98e518d4217ea727c94712962b644a94e4d95b22682725c5db1832248c0f589069c93176c4e54cef92d626ec67788e89c8f176c4e44e41930a39044ee4e459396274c4868a5b1251390e22f89a09c83269c4ec8af313a538fe4e7845f130138f637989d69c7727646d689ca81c70c3c18a834d01c538e64c6899113262c0c4ca4e378c2e23ea71ac9a5133a268c58189a09c67248448c8927124a248c54d8914973324bc49f893d12762e6449b4e318de6248a717c6f30bae2712714c9dd13b22c0c4e547fb8ff6004c67bc00f0dee1fca3fdc013001e31040ba81771c5205ac0b8815900da00bc3ef87b9007222dc65e83bb07a2020442d807f19ee15dc2b88857109e0c7418d8a39146203c4079821d043e1fec659858f024a15241a6859b197638b66088c9a9c5728fc18d4e2986460cac18887fc946712cc5194e2789b61082712c07109662aea68ecd111a3906460cb819106dd388e0c880b301fd388630085f49c3f0f1c1e489f89c3b080c1a4831690bf161442f410d834616e40c3810c9933085435685f49453085c2fa84ef19320c7c18d8bdf08d206145144e1b8dda1b9c15f82970c4a0bda70cc43b093a13342104aad8d9a2ab423d4e1783fe0c5a6cac1ab035a365270ac7b70799384e0af849095d32ba41f64c638686318a708cad10939383e3918dea9c1b079450a40e18a8a2fcc0704c97992e239a705c4bb0c8938261c183e89c0f1f243ab4e058f221d5a701c4bb1b893806009800f0022216a17dc25d04b60a7c17d4b7d930a1bcc4bf4347868e2df26ffc29f05f1173e028812b024a173c2ac4dfd869e07040944cfb9af233ea385c70b062203645154dfb874e0e940384df9896601c26fbc345197d2a2e1d08a8a9beb37d446c833111a937d61a28335125937ce474834512d537c637d86f9129937ae5368deb1bdf1c346f6c58717390a0614d82808d2f0ea4187870d054e137c34b434185ba0d026f5c68b173937a635c80109bcf013424d427784ee00426f2c36d0326054a6f1c397072a01c21d1c3a3074201c2533c62714cd37863918ddf94da37761d08ab896770c3c59d831499531cbc6544d8f852a363a53fc29114fd376e0a9807103260e841378366995f180430d890480bf017c6574cbd80be32f2663c05f198d346e02f8d1a9953017c6544cf980be33e20f4c05f03d1002602f8008973b017c5ce468f80be1a3a5cac05f17292d4602f8b50968b017c5a24af580be2bd2553c05f154d2af602f8abc959f017c5674ab780be2ada563c05f158d2afe02f8abe9577017c55d401180be0042007c05f001d004e02f80129573017c55c469580be1a52557c05f155d2a7e02f8a9e9523017c5484a6d80be29b2527c05f149d28ae02f8a2a944f017c5134a1180be284242fc05f10bd0eb602f83ac941f017c5074a0380be280a026c05f0099013e02f804e9493017c524407180be01c2420c05f108120d602f88349bb318040f685d9052a0c126ebc6010bad375602f85770ae601c2099c75702661d8a105c2a50415374e02f8b9d0e1a3746153831497fb017c0098bfc969f017c2d685af169d34be02f82031a5e17ac26e8cc69a23017c6884dcf81b20d2c1884dcd8a6e16e4658815f020606bc065876d0f1133ce2db8ce119e5372e02f88350c8d283602f8a0c9b93017c1d08a0c9967017c0098cb29b8f05ac45f4bcb83362f2a6e1c45d0a1611fa438c05f0afa1604038480780be36346e1867b0e1620d4341816b02ea1614438880706da0c5413d81db04120d241a688750cea19ec32789e10bb2259c4d588e5005a2672340c05f001e004c340487180be370c41a81750e1619d433d864f10e2254418a89e107e1370e02f870d075e2e741cf84d11b8637163258645059609f26e1c05f1b8a21c4386839f1b1a2e7426883af155e05dc1d4801502ae192c32282cb0d7a36d46e181c70e3203ec0ce4dc380be21c4386839f075e2e7426886450d3e192c1658093157225244a98b09069a370c4954dc580be1c345ce84d11b31370e4ac85fb11e936d602f8011001e004c3f9487180be363437e8db507520ebc5ce870b12c62ae4268898910e226ca6ccc71b0c8921c632286fd135a21c441588b106b21a7c3598d990c0e14d42f98413133224d46e0ca611b7f0ef46dec33116e136e6164827c9b6b017c37e8d8d16a216144d4858913120d6438686751b3205d40ac8a631356193c49a89b30dfa21c441588b10c26176429a81db085a10d418b83230a6e36d447f8349069a258c47083bd1ae22ce40d680bb06360c746ce8af91b66061c64d4db586461bf443888b1034e029c05d831d063e23841de8217069625a26ccc9570dfa26c26c6c05f0af215ec5ce8b50900f017c1cf880716a1360e02f844b0bca17ac5f984df054e01c2308c2170c2135ee00c84b704fd35be02f84b30ae201c26b0ca1d15fe))))) (q (q (q (ReplayFast.packedGroup 6 0x17340938e410de6264456e88e89c8f16440a38b990ad11b9628284db018e063c20e841b0336075c22283d71206004c27b85250ad205ac2c84505818e063c0cd86e51c8e10f4315419b883a192c72d89f706ca15a40cd85049c8f1b942118e398a6a38e25ccc3d70b5a004a372c18f083a031c5cc8dd519de1b926fbc9390656247a372cb990aea108c063818f083a106c6ea843d03ae17f41eb83d11206004c37284f70ad218bc1b283610556076c0ff8e471c92176c4b38c75123d33be139864a9733031c0c7841d0836399c4814b438a0e004a481c3d707b2004c2d686b90a0d0ca6312862908a1075e0cd8eaa831f075c6ea85750a8615dc2b5818f018e136c1dd83d707a20f640e283290bc6112c74b89030c4a14c42378b4317721b5c007807f109e22dc65d8893109a00e46fb4b4399de013c1298e411c6604a45cc89f1168533be7208e33173227c418e831b01ce0834093835304aa0b543798cee9207075c194844b0c62075c0638dd51caa031c0c781d707b20ca422580510ad60f442bb81c50a86136c2f18e9706a204bc2ba83bb084617f402186f31cf10ca60eb856b018e0f442bb83d9038a0f5c6ea85750a86063c26d83bb084617f468084510926123474a82a50532240c761862d049638bc09786d7182a01fc4278cbb1126310419481ad1c113b0e14c82a503fe3b0a481c62912063b0e188836d06ae388c4104e959d2e3a5236bc5ad0d7a1b5a481c5fd0c5239141a8812f192e240c13986b30c9212e40078eb1810232cc5188c409d2b0f641e883d7077617f474a8e2f04e62ee432386bd001e01fc42788b71976224c4268df78706049c6fb4e2f9c5e39a2752c6f313bd38be6058e299c5e38a274ac5fd0c5239141a8812f120639561398dc98d66191a481cc971c9624e44e18a3112052cf629a88568ca71fec44945d19ce225021fac93d0ca624fa1a0ca0d07422af20ebcac3158a188c313848d0926178c0c780c709b6108c2fe81d7068215c474a807086830f5c1e882fd07ea3a941a8834087eb28346e4827305550d061ec83d107760d020ebc4db03ae169c2b783d107760fd438985d1033e394c59e8c311c6238245a0c6f312d52cf64eb890b13a2276c72a896e8e3f1a8459543f587a2344468d831506ae1c4c08b85d083af2b0c1e883d909b60eec21181d707ea28341d0871315790fd61a883418b220d040b88d5283af136c5d985910e2600220c7c53d1681031e063818f0ac61c7c322418f818e075c2f184db08463a74758856b0ade2b145a08493091a189c72d83bb07ea2cf40cb818f07aa0d440968c971d723aee37b8cec967b396c1dd83db17ee366425c8b3d188238042948c1487eb3aec1ed8dfb07ea0c3a75dc18f0e261742758c0c71d3a075c72d8eb10896150c29e85751baa3aec7648ec107aa3b0c6cc4ec187760f6c4678ec1031e049c12981289d93031c72d83bb0c62014435986450c8e12e414b8e750dda1cac7608351119e04aa6fbcdf718293aee0638e9d1d6237542a181d70896136c76486311cb23aea764c1d7018e178c35986471d8f0a6c18a4eb1818e075c2f184db158a189c3118ea51cb6136c75883d5142216440b585691d8712e47594eb18776108c29a894911f6264c4af8c53122d3aa61998a309d4b1c4c5d98d8d0b213a7600b84bb1d391c762b88070818f1c7475880c69d1f14d44cb4bb382ea2eca72ccdfb1c39031e75381d70bc62b145a084930c4e031a676c53512910fd61fa83f70ba12ece0bb8314818f136c7358a0d0ade15ec50880c71d560f6c72c808f1d5128463938a10818f3aac1dd8423038a0f6c04782c905862cc4155856906e22e7445f8bb3024e031a1a0c5351326262c47d88dd0682257a5fbc72d17ed1416282801283af3a9467685631d1e066c0eb871f1105075e561801903ae004a750c29b0c952ee61388bb9002133b67528ced1d4210f42ba8543091a136c6808ec307aa0f4c762cec50d7a3aca762c6d71d653b0e6ea8ebb8e363aea760cec112b627044b889df125223bc1b98df69d831bdc4a7894511ae256448883831bed3afe1be837712253aee6438d991cb6159c1ed88cf1d753af63958d089d7702d40424c97986630344b748d1992e3ad42ed88d11cf6295c51c8e829d73250c4e98a3112193ade37b89589d6b1bdc4a84eb39d22224a74fcdfb062133b626d8ced1d3e114260bc0130022003c60b4eb1802e107474e4eaf8e561ae46844ead9392275c60c89de9d5702340c98ea9966215a2752cea51d4f15d47354b599392277c5ac89da9d4b2b4456180171d361c742b44e6f85e639ba751c53513193a865688ac31d3f005c74ec5691d3705ac0c981509d330cc45184e979a220c5274ac2730e36191a749c6f710913a4637b8db49d1f0b443224e8d9852212240dc85b10361ffa745c9591d131bdc4ef4e879bf62d1a021c97f120e27344d0804311d13a16267841d089d3a0e4998bb1976223f2550cdfb0629010e22f804290172a844054e8192962cbc46b4e7f92c225744b48af312d939f604783da9a7b085c69e4e7b9502244273cc9431252269c29488ee9cef0d341884e75891a13542964e4d92fe39344e64e73801e006a60bc82d0fee196460b4e71842e285a4f8c9f112820c944b749f193c627c2737c7310dd939b60ed82549cb302c472c4e6b983a) (ReplayFast.packedGroup 6 0x26444b989871536263a4ffc3a113fd2da67a1856f141a3cec2d685af0e4639d400986bb16d13d0e79f802908463cae7958e8e9e83049c1ab4f3f805215d4735856509b6031c65e40299e76158c0148edf1e7b16bc0094f3b8aca136c0638cbd00453ce6137836e9cff39fc4b54d0b920e248c4c88d0b11d13c4e6f18f1300e10d1e4bf8907068e23a20cdc19b12a13cde174840504860b4a79ac91703d623ea794cf29133a24e42fb88e49e2709ac7894f33938625ec56c899c847f09ac11f82aa93df27bc198833311ed3cc6135836694b71ff43fb87f914b61fd2797c2f70dd93cb611282d291771aec39588ba9e571bcc1b04f298bb6175c32c8e949e4f275c4e28923120e24f40f5880c9e4b09bc0ec423f847e0b4a74ace9512193c8e77b89329b3727544b58d9b120d3c7e13d836e8e87008c063874309b6150c6ea8bed9a222fb474b4f0d8726369a3a1c023018e136c5618ac51a22188c1b4814f0e85047618a811d061d3bf64e58ee78de62712761c84d010e02240428ec49cb31bcc4e64d9f8726347c6cf4e258d663892728cefd12811d0e2f186270892344474b836706d21d0c139826f109a1fd441687f9003633b6728885099d724fc4798c5312592dde435890e900b25ac49e89cd10d6241a29dc805122108c64b483bd1275008e01182310aea2b1431385e3084628447738a11141a15d438c8ced0a7630cc29a898f11f624c47238a308a770ebc18a80b70a76263c47d886b12611c6629a895e88fb25e44cd8a99137108c674580c700463c7c78e844b1baa150c26d85e3084617f438c8625046213dc34f847d1e4a3b0a550c9a71532261223ec2f30e56102c20382ab154211f40da835489ef1cac684872109ee39d223ec6bb0d661ae400882828463141479283150dee251c47a8953122225144a5845f18ea08c423e4719818e008c78f8f1d0896150c26d84230bfa18c438c8e591e023b6c6758f031e1a0df45bb4ceb9e461c1436286f7128e254c675894a9e4b0a6c791869f0c8e307238cc7371cd63c04792871911053c96390869f1e471bdc4a389531e432a644a54f1f8ad63c762118ebb9d763a3a78dc6f71e3323d44a985fb12553c5e38786469037003c40d4f158dee254a537cdfb14dd02ce059803a9a8335044924e939d261fca789c2e5055500a625c80289e23255c787c6fb13a9390e4e6897f18ba390c23d4b77928e253c5bb89529e1b245448e8b7712413c2e027835304a93c264cf8b2f11cd3c1e4d08b2f11d13c164a786fb13750a3e368828f0d993c0e37b894a9e0327744e089d3134e2ddc4c24eff9db201c277ec92f127e24ec49e8a9b12653bee359872097df05a45f74ef9929624cc4b083bd1d053bde4978ad912753bd64c7898715b225ca779c54b134d203e0b9880e828b01ac0a2808704f93bc662188b49ddf1bdc4a74eed8dee2522775c40708160d3c5e34ee996623b342d687209dcf256448589d112de3b9643589409c0b38140f74ee392da0ef449f4e479dc624c2011ce4700453a06740892a815f02bc01d4ee3877a257a770c35710fd171e1a483128047171c0114edf8c8a0b2c3254ed786560cfc46a4b5584da3b5c04340239cd62d540114edd8d7e30ba76bc22503b13b5649c891f06560c1a762c00f1d893b4e73380869d8b224c04080110fee395e00d8cbf8cbe375a5acc1f303b11cee410812b069e0712011c73b1cd63b4c315889f088e12342418493084617f42a18dd516b23b64762817900461a7c65f8e571396211c46689a713a6250c49485db1c42076c0f2820d043e17cc2c780a5010a09c40ec4cbf83fe0c541898aa106e20c8c1a68ba312b625c44e0894311de0ef465f4ba39daa1c12011c17916b20a143238c8711a20a6c14c82970456021405a831504aa029407380f906463b5c0118e5712b6272c44688cd13ba269c4e989c1128624a44778dd71a3207941bd86610b1e2b845d1875e9db71bdc4ab4ed98d7e09b43234ed79c92176c75a4e579cae3b5637b88c29caf1bdc72b4ed38e7618b2768c1ff061d3b3e188824b06293b3627f8b308e77391c39d43b387663afe14d8dca9d7b0a643234e6784ee191a609c1f90451295e44786ec91a305040a58ecd00e11cee73386b309b62b0c6ea8451091a3af473384db0d662b0c19485051106399c26d8d0108a2123436b80c70d662b0c6ea8c870652171c2a184230bfa1c8460986470ace09b414c829b062a1cec04280b501ce03e452b8c9711a225644a083bd12dd1cee0078cb31b6a2ff465d87f71d7e1cea52bcc3114ae254447a8e7b196a254a52bca57063a0ef44b388f7110e244a766cc8701093b2e4d389d315b22612764c4650a913b0e4c289d31d572a644d34c25927230942eb4e9583d624a2733ce6b1c8f15d456148bb85da1bb2372c00f02a1171e2b58ac28a0b256c4ef890d128625c419983bd1d710d8629a899083af272c4c289d313be269c22f8b9683370ef44b3418f91762472063c0c709b6063c20e841b0336075c28285e3087e0d84506856f07422af42e380130dca14c45cc87150a0d1b960638361141a17361d08b1086c3063c2828445087e178c063819b03ae106c20e84db0dca391c2b8836100e1171e16482c305550d862b8801707ae0f445cc80130ad20d941b082ab05fa094438d80e30a0e03fc71980e50b8e)) (q (ReplayFast.packedGroup 6 0x3d4e25d88729ea31bdc4a34f4f9396274c4c289970866375a582c9fd160a003a7a6c4bb0bc61c740114d1d9a3a01c27a5c71d00213d264c28a37132d3d0e1cd82f104e607fc1554f3f8d1a283279dc5b7143a138c3eb8f349e731d0c0a684549c172afc705884c9e6b27e428d81a50b753cbe33c8dd49e5724446b388f49e53378c74c4f25812e02641f64f1d998a3752789c00f19653ac664782389d5f138c2f94ead941a14dc2dc85b7050a36122e2ca29161d0a0e5488282879f1adc17683cf0b8a102a751cd111d330da41b381471c5d36960d68da50b7e39d62638dd69c8b146c2df4e43932e10d47474e2f84e601c270dc037006a17e2033c13d00cd37e633c86b4948317f42118a4100110e4650e8391190627e26f4c29907d5340621a86690bad13ae0d585be894f13ac2ae4417882e129a665ca3b11e907de32786670cca17b450e81f7040205646fc8dc495eb0d2457a49f58aaa27d257ac20315ea17b25fec16b0ad12c9e3a78cca940b0b7c3684903922a0cac497489b922e0cac49845df91ea0ccc49545cf8bbe002227ac64106d9106e1ca8a04868f0f641eb800f05ed0c2e726889b12061bcc52442f787760f5c1ec8c4101022ff47548cb284a3188c31280090bfa17b40ed82f7083608140fe8dd509ea0c3418583470e260dbc71185cf04a227444c18941134a2db4476425184a21bcc48189d31493261422f89a684a309444e649038de6274c48689850a3f18444a1434786c61c441a344f58652053c2b3871306ce09fc047808708e2108220dc72b0e521894437841b1baa2ef43898366883718941528713164d0bde73480090bda18942fe84f5040a07f428f8d110726135c268841b1a020f5c1ec82f70dda1a7c52486b912063104040800f14761fd2680c6250bfa0dbc0a78565029a1c8434f86bb0d7231046598a3b0101147e19481470aca01c426b851f07ae0f4438d8f2e8a3f0d9c39086bb04fd13d6312886f1a0213d41038dd50a3e05dc5de807107a2135c1b788bb0aca05346f487208a3f0db41b3814707ae0f44730807105ee1ae428f86ec89eb1894437829f054a07ec2298d8b164e0eec1eb83d90086004c35c84b50dda13d46254d018c4a21bc35a829f054a362c618836707760f5c1ec8a791d61325e31286d910de191a5f8ca9913492fae1028a0c9743159c1b64b69840e0a945934b439a220da259ec9d9169a277252dc2010bd927f60a782b706d215a46ea86b502ee13442c849f793fa0222463c0090bd922be1ca8bf11e49226e45789d28e87003c5fe471d8d6e35aa35ac56d0e39178e25c86b50c8913de00a814f01ae0d1c2b982051d2d123610285ec88ab0adc6ea421183ba08440e8445380de231a20dcba11c350d1e2b484d11a220ca61b4836d059209fa141cd0900e10946483893d042e0d1a113c9d3121a277c4b88e991285031e15283b8808721443fc884d1d521fd2011c013029a15a2004c0430046136c2298227141a108c00480c71c71002622a84230bfa1c8c31480091d4614d479a85da844f010c21187431d7503960ff80e280531024150840c8047106c5068227004600a4063c9f714260a6c51a4029844e008c21f80c70052010c20d857b0ade10742b488bf002e05440c58a11065218c42ac808b011a283400c85e308460a0c36087210e12038c15580e504a2049c73a89a512b225bc4a088ed124e120e1de889a865310fc21185fd0c4a1c8c390869f0652113e47e899f147624ca20dc22700863c72113c0c70e86283454580c70e86283415b8567044e1d0c021848d090628341d0802909b6031c51a83670a0e09ac27b42278e8628342b78227008600a426d80c71d0a113c298841b0ad205341d08a3516860d9a3a1c04309b6031c2118f2b0e861b842c847438ae23cec03844f7887e108c5ad84f68dc3051c65e44f788a2053479c808488a3004459e4227808600a426d80c70c4a188c742844f0032106c65e8451044e05ac0a6801300e21aec1738bea892723ec10b8930865308fc54c853512e508fe29a898e83af0a8416940438aea136c06384230bfa010c0eb862b087a008c27b8e2e83af15d419481d71cd61acc4fb41d7818e00a426d80431a020ca420e84511baa10f431782f10a7a15a4711856b0aea150c21185fd19de05347a180130d7609ac11f82d30736083412182451d5a04ac4f281d7184a1bcc18f89a101da23a2228c6b90e421b842834329818e14f426d80430aea15ac6ea85430aee108c2fe80230e8611441948cbd09261234722814f0ace05347118cef16d207140938c9714b609bc1b38371054a3c9c0ec820d1e512da645d8eaf182d010e2b5857509b6031c21185fd08961114011804309ee3c043798e4310e913de6ea8f3f19dd010e2ba8445089615ac063853d0046178c6ea85430aee136c21185fd0c4a32f40288e23029e159c0a68cef09ee07140938b6904de076410680430de6269c4c28a8513a52da63fa885110b61ffc69e87f889ef17f427b8b691e261a7c35c826f01023d1e7008a990ffd3d161128b589e773cec6774f4385e2378c77583670dc21b645a1c26b16853cfe2b38cbc9e77159c15b4b6985e6378c15548f9928e23e44be892f10d62572014cf3f16d200a42118e3916d23d0c2b78f3f00523cec2c98423087e39d44df89db0e7a260a73ac5351326) (q (ReplayFast.packedGroup 6 0x20ec4b589bb12fe24f47048c5b180a087c57e44f58ff618a427a86df0bfa010c506868d153a2c441b88f270df6254c1ce88f5125618d451d4a579c9a1bec72748cf8d3e1aec04088bb8022003c0098f468ff71b7c2ba80430ff5214e372801316351fee3fd86fb0ffb3d844e247fb9eb6254236fc0431cd519de4b589bb167223a227ac0430e4639aa0b6c96b137623a46dd893c80871acc02186dd0dbe19d4548867702da13d4329c3d11e5113d67d584f50b5a194a35bc34f0819194e0b8817710a6102a27acfab0e420f4c0b585690972224c141c0110ff505b602186790d6a010c1418a91028e1acc33a816d0d86194c27a85af0b5a2ef42b18369149a0f5c5cc87fc89eb15a45de84f48ca73cbc02145c587ae2afc043439d9e5625421b2cecb0dee393a141c043152219d4327816d0aee17f414184750c521712141cf4f1f4a30cc75a870514f228dc181891680870e7452b839d06ca1cac5e686b31f561adc2b585770506233c314852311063eac39083bb07a63a74021439d873a194a371c6b31105194e3718bcd0d660d940b685750c8e15ac6ea82970dda233c31486528dc717f41ce88bb02da18bc39186e306ca002435985771baa15cc6438bc1196629c44e9897112b624a41b9833b15c62aec18381db1d2623446634a718bfa05b400483650e460e7445d862f0ae61acc6ea8c87178232cc2bb86e31e2a1bdc5388911128a2aec0ed838306763a4c4688307198f02dc05a822b01f23c2a659c5e3195929c637b8a70995b003c0098e9297830d946ea826d1b9129e675a85d90dee1c0c488880d125522ee0b68629073a1c8c329cbc10a090e761b28e551ba90d96359839d0c52194c1b2872b05ea1bb45e688cf0ade22ea467c8cf0b5a14b2467c6b30e4236642f18cac91771acc3958fab0b4e29e4390885387a63aca1b2c49510a6194c1ce862902da0d947d48fa5119e164c45d8b48919f1acc31485590e42396c7cc81751d810d961ce86290d66214c32985a70ada1c846cc86471cb612ec1b288cf1ade321c74980b5016e3d64619c5371dd9214e329839d0c521c8c3948fa50e261c444294b4995b2274a45dcad91e29214e35986451f5212ec25985670b2205d40b8885301ce02d40ce86b71d25214e4078b6b13a5203e5b58f148ca70e7431486b30ca61cac17a83d10dda1c842d685a7195a1912329c653092b1254506465382da1acc361880f0ca62afc39085ad0b5e1c74429465387ae0f6435b8e550bc6194c712480f8e521c4c3598abf0d862ef41b38279101e16b42d7885380261ff600787fc901f1acc55f86c31e9a27f43fec8490fbe1ff442b8853005e1ee4610439d8c5e0e7452b8a0f18661cac7128b490d663eac35b86471b7209f40a2872111760bb404385930b4e142440780b501ce3bcc2db8eee98671acc3958fab1a12148c76c8eb294af1acc1e88e550c8a389425983971d310e761ce8a0d14ad2f0637b8e7b14e3244463a894494af05b452b85fd0c5e11d42e2cc330a0a171475d8eb50baa1c0c37b83051221295e1ce8a0d02da0e7435a8bbd0d66178c322834709a23a621cec39d092b01ac3598dcb05362c421cec62f08a61acc394852b14ad010e007804282db05b4797816d073a12540358dd4892b12540378e24892b01c47a186b31f463d8c0ff8c870c8a0c5425d80d71d250e76004816d0d6618bc2b9856b13ea3754035839d0e563eac6fd82f31a12070c2918495081e102c2a2832307760f4c62080d7178232ca1cec16d0d66335c3238299167505b66fc86dd0dbe2a4433b839d074e331c1a48a7102da0c42663ccc71f460e9c0b8840f08160c8c1dd8eb90dee254c47a8d1d946224aa663c3d11d450e766fc839d1f422a421cec5fd1bf22a44327862f08ea0e747d1817502ee0c4419185c58a0a3c5475a8a691bae1bdc70d889d129223d449583eb885a17121cec6770cf22a441ce8d1d07d6331c18a80d906ad3eae1ea85af0e413ea678189a69bf33e8c6fc4fa787a21c842b28a009f471c8c6c64f9d87b23984009800f10ad37e66fc8f9d1f4618ba7d2cf5113093e8e7cc8fa182ee092a7cfc55b09353e763148df908a61acc7cc817502ee191c1f583149f33114c7124df99bf21acc2b786470d6a3e641398f9b9dda265a1b2c8d106ca0f6a7ccc6b505360a6451083149f2f1aa42fa82b10d9d3e561bd8ae09f2708d450a421b843617d239cc7390a95339e35486c519ce27e27c8c7970ebe172c1104f8f818208e27c3c17d03613e0e7c18f869f1b176411c85d69d63282c75885d69f17244419f88d69f1309cc6c54f878af20e8c3864f85829e02227c1c57b10693e061a483a91da228327bfc52f09353df62a68465147e0c7a7bdc8731ba93de632f88010a6e0c0c3824f7780920432502c07d18561eb45024f759da201c27b9c32b06393dc613d81d89edf3ad44e54f6d91ae1bdc4774f6b828e038a7b4ceeb06d12b9e2198ae69ecf2b8450e875f0fae06947224f6585920da27b1c29b1081213e009884e9ec325fc51b89909ebf10b429a4f5d86e60cec1f34f5b928e28dc4a4409581360254456845f08fd3d667a489ca9e8719e47a14e0387363b4235bc5e30d6e0042125c1751766092c1884b498032380a35bc6b71ccd2aee25d842116922aea7abc1f304e20aaa240c04509013d561a781c1081d) (ReplayFast.packedGroup 6 0x12421fdcdd510e612ec23983fb0dee29044a843fb8ae614bc6ea82ef17460dc41fd829d1d663cdc16982459026091444b43fb90e612ec7338ed919ed0fde39b83d307aa0fec1fb8013001e00f400887f70072006c73688008dab012c59a45e19cd6010c35e84b90616137c445430b89721af432242f7932e2b7449442519dca274206ac6bb07a61c82021c0d513a2010c31189830c4a242c4d2845f0c22250206ac0430c4a188c02880d50e3a0bdc2c985ad0b5e169c2f085590daa09443438695028e178c1eb83691a22378c0b7817306160d4409745e38022178a36ac6230ce61b7c7a585e38026206a2f0c71d0dc61a2412842f78086035431186250bc6178436e82510d0e1b545ad82f70e41178602186250c46035437685e30d861ae436e872107760f4412885e10d2a2ecc66386f3044d1b7636e82508bc71acc3398a251e9a191c2f1827b101e3804007808118821ffc69e87f4901f0f644fe80848ddb1bb438ec72306811bb634486ed04a11a263448dd48ddb1acc3398f1c81ab010c31185fd01aa16b42d785a70e3a1a143918b11141a15e4150852d119e1bb238ec0d50086188c2c9836481ab010c2e780d50d0a2c4450682a50bd9035638e80d50e421acc73546e5854a33c20b2c18b02ca1b9206ac0d51cd51b661028dd4828b2ddc47840d58086173c36e85ed0db21cac31186250c8e191464b80930532075425d8e25010e051406a80b50a0a039c7d2880f1f511c7602185cf0e3a39aa3fec1870b451fa626885688faf3a0c47e833312651c76359867302db396c32380930bd9010e0b685cd008504161eb8a0d0aca0ada021c04302da04145a78e690dbf1c74548814714591aae1eb8454820b010c0b689df13a21aac4d289fd020a1b7436c8e0b1c791aae021816d13be0f5c1ec87431c7a04ce25c8bfd026518be25c8f7a82db010c0b683eb09eb256424ac6fb13ad0fae33a849482db010c74541339522178a082c5fd0e421a7c54c85f51282260c10b86291215028e3c881328087010c08280a3138a283c53c40a382da041402180a30b4e283c36f83d107d630cc31486aa87d71cac390869f0bfa27344d083eb1532241c314897e81470414507810509ea0f440b685fd0086028c43f88a50c5e11d435585931de21bcc423888d13a624342a4846512860ccc51446ab8e5617f437989d30fd22432051c5fd0e561b0c4e688c1107626444d089d913760d843fe8d010a6e10cc3148a61120e028c1f585930b7236142db43eb8e421f5c49e416d820a0fac1e886ab02da1cac2ba85fd0de6274c48684550fd31c844a187d78d3e28ea355c16d020a1cac2ba85fd0c5202541f583d10de6211c4e98985134e2a6422f869f0d5617e4390859312862e946718a428db7261454289a687d7010c753416d8ad6010c082872b0aea27644d089c50a661b0c2fe816d0c5e11d475383d107d60e4c7868a01178e102c36d8fa687d7273448380a3107623044918e4b067a07ac6b38d89041e19a450e805d0fd21f0c21b841314c21abc2f9416d820a1cac2ba80430bfa26844e6862912fe2a6434f8e6b07a21c842c98e4c820b29c408286770fae29e43eb8a71020a19dc0b685fd184e18bc23a86f3108e223446689d312e2265c486894307d63a3a613c7d714e2041433b816d114b18a46194095917a02544524bbd81e6287a43fc6f3134d1f5e3eb862908ea05b42fe80431b711f5e0b68a71020a010c3fe87d70cee29e23ebc04314e205b43fe8105186619de54e8a0c82db15ac0b642d7948624e20b6c16d0aea13d408286770c5229e452089f506ae309c43f86f305ad19de3178dd50ae61bcc0ff8e031d2e0c8c1a682d7816e2ef20b6c575020a13d402186c3138a27344608881107625ac4dd89a113b229040b684750c5227d448386771be623a42ce859b035a028c6d285bf0a361f543eb875f143a0b5c695416d934218bc6ea857303fe380c74b8323069a02dc0b64b1b8022004c3fb4105820a13d402186c30bfa2c6c31485cd1ade331a58dc4f516361736506868d0b992c6e08280430d8632ca082c5fd020a18a42ba80431a1104162b58575008604143fdc5931c9a1bcc76541058bfa29c42ba8043163627144e689d9124625ac4dd897f13422a6419d869f020a1c841dd8e4d0b361fea5e6c65d056511562b2845494e31c8c02185fd14e211d43148d99179a36e453c862908ea1c8c2fe86f3108e223446689d312e2269c4a1890d0662085c2fc8465145136e64e289cd1182220441d896b1322241c49e836107d70cc41f54bcd8c521b7400487290e4627d41ab8c27179a21fe43f831303f237526ccca710c521c8c02185fd1a1334246b7ca790de6274c4948943121a28ec31a8d669a1327644918cd792d60e0c7934a718e46010c53887fd186629e2659ccb31866331e4ec89231182220441d896b18422642659c833117221e44e5898d12ce308448f4c338de63d22538c62f0e521c8c27a80431baa15cc1428a7103fe380c74b8323069a2f3605b8bc197321bcc5dec9711382250c4d38dbb11dd2e660b689a094e31ca439185fd13ca29c458dca790de6211c46689d3130a250c4d38abb88be17e454c86ab0c6a2dac2eb8427148529c64e689a112fe24f4538845f0bf20c645b54a798de6272a538c9cd134229843fdc9c5139a276449188c11102)))) (q (q (ReplayFast.packedGroup 6 0x281434f88a51e3528160fb81350b9e28142b8c571172928162f6864705321ad2467c6bd046a1ad2452c1f7026a173c1ae86b48dbf17ec4a141f783ee39aa168c55b1bcd07de09a81f70c4e0b4434f85fd0dbe274c4868a3b12851b7e09a82d103ee189c34f8f1a8c8323d46af892a83ef04d42e780430c621b5c2fe82d103ee19044a141f78b9e1af435f80430c6217f434f86f703ee05e46da46d79baa0d761008c7c83ef1bdc691881910ba254c4ab889d128e145c36886cd0be617d415881f71ac90b4609a804305a20d7436b86271ca51b5e02182d113ba26141ae89d913a62a6c4d3435d826a173c12182d112861b5c486833313a6256c4e088cd108e17f44cb85051462269c1ee821706660c7c07883c707922c3c1ae858f0a8e08446e646d785a2010c4a181350b9e17f431382430c8326144e989a708be27044668847132e153407980f11e022d24212859b147e17e2237cf1912a6255c350895485a304d402182d10c4e19041ee8f1b0dee348c237885d12a6255c44e894b194a2f82320c04305a204d431387370e420eec237c6f712a623d42ef8d1c85a339ac09a85cf008611bc23888770bfa0b4436b864107aa0f4c36f4641826a173c02185fd05a21b5c3208453146601c40b8816b033a039c37b8953128e2dac4a546418b9e010c237847110ee1b7c31882e90b9e28cc2c8817102d605dc79b84050ad2190459446df802233da36bc0950e6e3e947d48721077605b4327870506e227a47768eef150614d478a8ad919ea109437b859b16e224aa237c08f097208d4326864504fa19f400c837b8a6211bc36b42d1826a173c1218e6a848b22741c642438aee37545ca8ebd18f908d625c8872826b010c2fe855f048604d42d9856b05a2211c44688cd13a608d434f89a714c217d42f986df08ca250c10f8a431cd6152c35f889302f2168a11ac9cb132e256c466888d108e157c39089a70776250c5308e6b0df6390c12283fb12e20cc46df831b063a10b411a821f01e6327a168c0430c56090c09a862d06f61b7c2b584750bfa22941688e6b0d7e3a440dc86b505de102c1b88ba285a30b4453c48a58b66229478a437b808618ac12181350ad616cc23a85fd0e420dec78a88a51f560f4c748437b808604d473582458ada233a09ac0430c5a17f412289dd108e223446689d31396256c4e08135132e0dec34f8c7b0bea17cc4a18be7043e269c23384651486152c2ce8897912e27e236fc6bd1cd50dee4ad89430dbe39aa09ac24512b6010c4ee862d045a18ac1bd869f128614cc4e989cb13822334446884708ea17f45208c7b0bea17cc4d3846708ca36fc521821f026a0f245b88f73066a24a44fa88ee826b272c466888d026a1d7c33187bb086e375a1bdc2451396256c12180430c561c844d383bb128629042b9837b07f625c41988a3911de15544fa8545125202dc636437b919e39aa122c0430bfa2814122869f06f62cd2122c043140a39ac122862c940b39ac0218a0514e21afc74881790d3e18b45ac83dd045a17f45d18f150dee254442e8957113a253c4618f970fe21b3c366829105be143c5d54b598d3e010c2fe8b359d6a2e8c78a86f70e06386c5348dd70be6255c44e8945129624ac23384130d9e0f7c6de4a7180862814121862b0e4229c41e98a7987aa3a42538c3bb1d6a2e8c37b8703148225144a5892b1a760cc451c891113ea235a502c5731cd61af4467c4b911150fde2328a428487233c4e989cb07ee1cb44b88243132e256c466888d108e17f44d38a6112863d7c6df48cf9e2a0fdc39685b30486010c31584750bfa22921dac84105360ed2452c6f71c36254440c8957113a25244a288c3129624ac7cb8d011bae29842168dbd078a1d243ed85190da60f7c5d143f79cd61c3c1fb48979ac2198c2ec828b0d9d206e00780111aaa1fda3fac29107190fde02182430c5a0fdc4e989cb12b61b7c4a146ed86923a7a2f0c42d0bc11b7e2fe8997134e2984466888d108e114c5198e8f00e210b47d089290bc320a4195830506b62dc21fbc0430e6e090c2fe837b87ba1bdc4a8881912ae22744a488011ef2340429b8ba304970a440b1838c848b17f45d18371146616441258edb0dee25444a48f791221090e735856b0bc2010c315862d0e6e0fdc4e58a4113ba15cc297870f048504d64d389c1139617cc232846718f617d4466888d108e2f9c10f8a43147e28143af81350f1a1eec0568437017a07bc72442439baa0bbc142857307f6269c4e0895b13a6223442385fd10e6250c25d8473048a05e4376864f05520a741538f9714de24a41958243080a067c0da85bf11de0dec6154243919a211c1a7824311de2d6436f80a510911bb60bc808b1baa21cc2b384bb0ae623344238c870c8e212404980a51d0e24a419586df11de1b8e07c80628dbf03b418f8d19043a163c2a642459baa0bbc1fd88931db209b416982a9048a3cda1fdc3d307aa224a1fbc0430c5a18ac2f087370bfa0fdc1fd8f148dbb0bbc20243fb8e1e0fec2fe8dd50ae621cc25d828502f20f741168ba30dba193c1538a6f0dee348c76d881910ba22744a5891107163e5c6158a61175a1b4a36ecba306e20bbc142817901160f747ab8647010a024c0528e871dde3b6c37b89511032217444e894b1256230c488838b0bb207947cb858f185629842a685bf01da) (q (ReplayFast.packedGroup 6 0x357e10f85f48bc32a5468485e11a571bec4b545e18bc212541b9833b15c60c1c63f80c103b6028c6958d558df62682695ca6b0e021b0c67a86fb139a230463989c50d0a2cfc2f44d1d8e46325a684c6fb13212a563618d09152a39aa684c89d12b225244ad885d128a244429b8d038cda31d254aca95175533f669189c0952b33dc54a8cf98dee24a254ac6330d86028c1b98e8906761bdc4e98847111a2334571830718fe076c0608c73152a272a639c601187237646398f8c99ef1bdc4b84bf18cf617945f885e699e30dcc3a94cc78cf62fac2f34cb39e1224ea64fc2050bcd19ae328866a992f15e43428aa697a32f444c34c33984e080c12f825b05d208aa613c1fd19f12ff61b98d029723080c5c84bf19d0a2f1e76f80930c952ef622b850909312eb61de8bac9773257c46e8e471262261c5d6c32f14712eae37b89969713117c28b8b88974b259c49688f7042e33f225ac4b512ad2dde48f865112451c6600b87190ad112362468b71957a15e45ce4b599e2a274a443c00f0fed0c9e193888685ef0bdc4774b4b89be1a725a4c03f01123dfa59ac901126e21ac4b24b29802239ca58dc29f05420c52567c98508663c022e8c00f163509960fb8faa84a70c9c49340a38bfa010c051825304ca276c4eb85d10c4e13d44c14a719b8e15a22e8c0a31216010c13285fd13ae27442e889da89eb27443508bf084cb094c2e780a312b227445388a1112de0994772890a84a7028c27a8253047e29c2129c0a309ea29c412981cd014629c44d2895912de249c1b989c9119222242ba8995128227c41de884d159d094e051895904a61252467c0c91f1d1e563ca81ee84a729c411f8252909b03c418e425394e228343418c87014625bc2ba89951392256402188c91112233c66d84bb109a02944a08253124e0dcc567c537019214d411c875284a715d42b7862b04a618b2538c0a31d15123650687070919296e4918ae312d5290637d89068673253c4a48911128a0ce446b471989fe12fa25ac9cf12da24fc435890888df268451c88e8828b26ec0d688e8826b254c4ab894712aa35744a540a3826a15bc25a85cf141a1a442468043026a028c2b784b50b9e1c645068691142217f423785ed03b605144b6896911ee24b4738896a8e33283434885cf14b512d6021862d014604d42fe87190e4e15d45068e3907563e0425a8b4b0df6248c01289c5118222044c888290bb11c6602180a3026a17f42ba8a0d050a1c62509c9511b5a255a502c96b066224f2452c99f0d42268a43ec94f128a24ac4a58dbb11ad1c6638c8e3890b314dc4a447198e321bec01289c5139a2304440899112d6268449e842d1b811c66012895110ba254c4ab889d129e25244aa892b1296194421686a117ce3e5c50b8a611942290c2ce854a8dcb263c43488a9130e2dc44984641811a39f22f0c6fb124512d6012895110ba255c44e894912aa24444148dac82a3023400b84b502a215a2228c91f115636bc49240a3826a010c051862d0cf6173c2f68beb10de191c50682a514690516571814512410d764a9895711ea251416e8640814704d405185cf04cb0d7450640a3826a15bc09a823f04ca04d405181cd8e1e3632066c50f09da16da051c135141a1a0c2bd857504ca1afc35e869f008608b431987010bfa157c38c8b5106e20a6c50986e513ca2a8c14286330abe11440bc80a3123e248444a8855122e246448785f514c22f9c06640a395461784571887d0146391c77183bd0a6a29dc49c88591051028e18383e901460732228cbb908a1028e0af80a290fb00740f285f513851c6638782648bc31784489441f9262243c56e88d484cb04d4132823f8e4e2b3a066c21f1941028e55188a51e4a0f9c53f80cd123e24844928855122e24640f782d91872298405140cd94fe3c9418380a902761e043c1876f0f221d1c0f880cd10fa263c7c7823e855f01fc1de8c4084cb04d42ba80430c560994129cd8d141a15e42bd87070e1207fc0048c87055e0234297841f10ee021418a830f01a2094c7cf42af83fe3b6411a800f01c5099609a8575008618cc38085fd0abe1b944678cdb097212ec13241cd86e63d740e682af06bd09964f28aa30abe283438387091db2321c2288179010a029438c8913121e0ef41324719954617841328ae31c8e0ef463f85351272216444c82388bc3259c4b48861114224b438c895e88a3003c0408cbb1c0231043fb87df005e215c2f08450919f28342bd8ebf16a109961428aa31e4a22940ed8265123e24844928855122e24644878535187229846bb85d51811099679282851eba0dcc16a83e9060e0aac0af826106be04ec3c087830ede1d1c06689c31872263a066ce1b019a14d421484350e8a24e410e831a819b26344c58da5019907365518f25114a29fc0e6891f1242215448b8919121e30e45308d77177a0c720e6ca7f1e4a3d741b983e9060e0d7c0af81cd04ca1e943d1879f0eb61e443d381f105c219842eb84350856263c43489871b8224c238cc9610e32178653085e0914b3c94571891f1242215448b8919121e176c530842d1b791b964a8881912a622744a48911128a1bfc19d8c391bb231fc3a345038a0613fc210808883ef023404586c0826b39ac0fb81350086229446785cf140a1afc52088930ae217b46ff870f0e361ad437285049483) (ReplayFast.packedGroup 6 0x399476a436b9baa15cc2b2826b05ce14b47ce836a917f30a444944bf94e212fc56f806d117d3ede74b839b05320db2407c017029e203c07e8fb58a7e02d207dc3d9029a03ea7d7cfaf1aa511562ba80e108aa27f226acd3709a93cf62d68f3c9d1f3a3c2e28cbb1f671af43174fb1801e004c01c4faf82e20712747c08d1d1d316e62d8c089f5b003c009801a9f4f0abc6da48638c820f6c030886285c709b417182d29f47034c2a24a9380be0a9c5494fa18dee34ec4884f9f8976232a0a8c56902d60542762c14d07b23b127cec05f0dd53b160458ec49f3315244994f978a92268a762cec506dd342e48f88e5933a24e429488e496b709cc33c8646838f053c0e347e984de0db20e3c7e916b503ee07d81c7033930364b58c0d1a153e4e27d84989f230b243264f8f802600440078c289f03182c5954b8d971a27dc21f80889eff180c4e24d0b9a1627127bdc279153d3d660a68f589ecb0a74795836c9ec30e4c1884f5b8bd60a9c2f24023804605344fe8f1f0109008e045808d00453d6615b86b49eaf01b4035869c9e9f20ec44088c1143d21e641988791172287a34cc4df0d312cd659a894e9e9b3d941b64f4b8fb6146a7a4c20d03b6096226ac4a1093e13542974f47929e262c4b288e317fa24727a1c9b7137a25e456989ba95bf2b7c2b44f37864a0c72797c939127a194449f4bff8af628343478bfe9e570aa41dc4f1b97ca37a278cc9bb0de62702784c569028e1642779ce931d1e380238fc60b0e3d3b9606880f901693a4e2e280111cc23a4a76fca3300e100262f680090bcd0636304818c9887310c2db84e71987330c3574edd87061aa45e98d3b0d8e1b14333866507ce16dc50e8cf5196d2c9e59387629d8b0adc13f4ec187860b641f64ebf8a2e3afa09ec78302793afe58e86d09d7b11942f94ebb942a1eec6aa4c798cca31e275cc1a90b713a8e2ff8a2889d713ac50e4e9f85b21b3a516c3d91d25221e4438e930ba217162e2814f14593a4e0a68f1f1d1d221e1eb8e6107b2004c4434e8f811616bc011880e9d0f0f5c1ec807e804712ec01145c58d7e09e42e284bb0c9939f62ff85f30bea39c42338f910f7539ce1eb8f9c9ce317fc54c85f318f6119421b4c27919e0c12128cc2704a136ee3138d2e984f36ec4ac4495984e096a160c67b17d6231c663425b84be096c160822a84a3125449389591d6e277c4d286fb13ae201c4b789591ce209444854e7192de25644a08e71069a2eb44764e71941a1c247684e6f8ac628343838edc8cef1c8c33b4e6d91ee37cc4964d659486285a24ac4950b4e25646dd8959092a1bdc5a789df1aca1bec4eb8e558cf63b645064e4b8b9630142a4821d0b1d35964df895912de12542af86f713be392c2c98ce10df627c46b24e4b8df60fac4eb4e498cf61704049864697271bbc5c986e89c7b003c0098e3c8cd71a84335416d8cf605b2721c00f002600443ff4e3d8022215a715c6a1132138966478f8c9c1723440a08b94892b12542b78e8a9447155c2958a229c0719cc39486b30e421b9c322816d0a563a126c4ca150f0e1eec6c484c70a2e10e224ac959092a36ee37b8dbb13bd37e661c8a291a93334c50e4a298cc6352224ac95905fe1252302c605145133ce0108cf28e77012c39d4157802a055a6cac0971b29373e1d38dce9be7182c7384ac78aea2b1a54ec72f153a2aba6f3c5830759376e18e80f301e238aa604c5dd18110e46792839099e7310c6794829804a20a2372c8230dc9374e0098ec4960b053c582473b8aaa1cea5a4c0391691055e6ed81569b9b17fc7cb4245903209126cac01f1b29372630e8b069b8f01bc6e9481b8026206a099c5ad02652fb60378bec9003184c40045138c2a144a340c0110d01370619d87508b8b1afc2e244c58d1a39ba06ac72b01a9129e26284a693e30bfc4f84d7b811e35ea2aec4c50ab9207e20e881e80bf0aa402f4dbb8df608fc4eb4db9943a2b844fc8daf843628526ccc34f106d362656e85b70b7e16740d74d5599ca10e2650c663000232c42ce8ce719420efc16c86d10b6a0fb257cc28b05262be42da86d29907324c3b181e30e810f061e08c8297c72b8c0ed833b190a181c1b983070192030443688ad104e35bc52f899d0b82355252fc6071bb23e340f2866119222b843538a5f14292f4e04b809907dd170633d85e6892b17045f180a3132a26fc493896f092a36246698bd29b1327c44934d858b3a35b60d285b884371aa410d4bd38c660dcc2af8d650cf62f4c2f34d6593b60dcc4ca89a513a22324444884313c227246b68d649adf1aa400585f49acb0dcc183830503da07947c78d650cc23e326b2cae10f9e285423284aa99f31a9c4fc44ab883215242cd84aa98e7276c464888913c227243288f8c97c7028c63989591292256c4a28911070614d42118ba30e0a2f8c63a4c739d1233f467b8e6b1f3633e431980a30abe0dcc19d86f713a6211c44688cd134e27743038ae3060e320464281db14c22a544e585e70c9e250c61683bd1ae2087455ecc1119212a560608c391bb207947c7805d15c21f4c7c945c1952a0fac2e045e198e6376400080ef1921170654a80a30bc2206444e895312b2252442e894b128a2554488833b0e4624ac63f85cb1ac225443428abd141a14d415285c09ac3180461c8dd914c22b843af86ad8d5a))) (q (ReplayFast.packedGroup 6 0x1bdc17f894f10ba252c55d88c312a224ac22f859b160e37342ec85f90ec60a2c3c88c448a27178c78a81a980c60d942f180a30aea0dec17289d31126211c466888d138226144d389dd0ff205e428b845f0dae3c0423f869f0d4e1aa421187630ebe250c3a78dd5048616fc14289cb0a26184457081a90089178e29d82e500c63754037839b0aea3a647c483d107b21cdc42d8fb31d26004c00d80631baa0e6c0378e9907b23ecc6208e430aea224c7008b6d182a037418a81db0db21fc4443453b8c5e15d41b280a30a761a7c2f187f90dae3d443fc86f70d3e3c8236bc9c1130a269c4ee845f0c06145c55689ca8bc718bc2f1453b8c5e1b5c2ba806316b22a147a886f70ff202541ee894f1032252c4ab891108be145c23d84231baa090c1428ba30a76230c4a8838b045a2c1c6e6843114352a165ac87f9012a211c4e08985134e2774780894308be108c121873d1396166c21388bb8bf2290c5b5437b86ca018c25c81510ae60dea36bc62f0aea3e9431785750dae2d643fc869f11761bdc79048bb8c5e15d436b8b590ff21a7c75546d78c5e15d439b836500c61c844f283bb15463e945ac87f90dae3bbc76d86f7129624444a28a991b823b7236bc6d716b118be0318dd500de18bc1e883951d3118be031857505ca1cdc42d87f90c5e1a7c35e8a2d117518be03183651baa15d439b806b1e3a1c847958b9505460a9c1ec862f04ea18ac7d8803d04b20d1a42dc0630aea216c35e8a2d0101216e03183650e420f64317808085cb018c2e286bf0aea216c1e98dd505ca3b64136867f05a627841068fa50aea2d645a286f71509216e03186bf06ca17142ba82ad0e6e2d647d287210ff2396c32780951732216c76d8d9d0dee253c42e894b128a24ac28b845f0b3a31345b68b269733018c1b285c50aea1cdc5ac86bf0e420eec7d288470daf1b5c7ce4a85950a252a5c2ceef0a2e11ec22f8f02968b269c22f8dd505ca09b45c282d28daf1fe404a8971111a27044d38f010a0a250c2cd84230dae36f421389ca95f71c9c5a24abb929e1cf44ab45e38aea2d621b2c0630aea164c2f1836495031924537c2970dd528be4ac85751d11216e777873d1db5178e2d785ad0b2617142f140638ad6018a3fcc6070c1a26022e7c72b01aa0f4439086b91e71018e031836b8aea39a2031c5751cd615d42b98dd506d6018c1e883950ff2173c1b3829914de397c5408e508b9f0dac6ea857300c61fe42ba83d113fa173a3fcc3d100861cac17987210d7214b420d86f08b9f0e541ee83591ca2173c72f8e3310b63d6c22287f903f622ba42dc32b07ba17f431882ef10b61bcc4dd8c5d08de16fc1a78bfa90b7025437989cd110226844bf89bb13aa32945f08b668b9f27846058e411c6639643828e1b10ea1bcc1c589a112fe27544e28c5d16d6298422f8afb1b9a16fc079849080c715cc6ea857710b614f42a180631a222fb47db8e9706220f6471181ff038a01447a0406390b615d42b98dd506d6173c3618043145e0eec55d8689088a3f340318c290e33053c0e387190ad213cc37582970542362a031c9a712e2250c49488490a523cdc0a788ef01ce018a517c0430d860dac4fe8abb0d1211147e68e8c8b9f15d429985cf07760f5c1ec8c768b9f15d473f873710b637541b589fd0e421a7c62d85cf088a390471987f91a7607ec517485b8aea15cc6ea8b9900863dfc688885b0d121b642f4485b9f96396437989a112fe271449e845f10b63f245cb4fcb93a6269c4c289431396117c3088b97121a3f2610682f11da207fc12c834d009d3dfe02186c31eb62aee62d8abb1cb23f2c04a8b4113ca386c37989a1124624f42e58a6117be330a78cc7ef0d5d2aee4e98847119a269c4c289d91286272c7e58aba98b7316c72c86f313423dfc4bf4c5b93a6269c4c28fcb15312e666ea82850aea15cc29987371cfe3f3c1dd83d707b231dc6888c5b0db227a474b80b701ba39043798b9898b727846058e51066202547208c1f0de60c744e68881134225fc4ea89c501e6298462d4c779cfe27947e48e51006a3c647208e331e4a39641c18e091e6e3e3c10f83071792057c0d280a709c231da7e7c36b0e4227f47e78d1106ce09ac13785030d813f3e7208e331a7631d43278a1918153f360fd85e69f971804306897a9f9339446028e329f8f25f44dc85118e7a273a1cec1a516390dae2ba8e69073a010c2d385ad1baa16bc1b5872b05e63f1c5c980811c02390c34f8b6686d70e7402185a71baa0a142ba85931f920ab41b58510862f037418b4fc98b5e16b47e2436b8b4e16b435d83d706d53f1e35d872b05da2e4a7e2cf3d001e3f0e00888be9f831bcc49e4d3d85e2097c15386ea95031bcc42dc9cd134225fc69e890684eb004413a8e6106cd1ffe1a68d2e8ff320b400d885b0ffe2bcc3fc439d9d4e169c2c9857510ea39042db86f318b9063e1ce818f0dee1c0c54083049f7f272c4948d6712193ef60a58ade9f7718744bd46158c2a27227dcc9dd0c26272a71dc9a712e22eb44a14c559c762772288cfa5183a3bc4423888d1382269c4b885b90b6e36140d5851118a90e7637b839c864f27244ef890b12b2250419389269f3b27744e0873d13093b5606b8fb699af335c7184e659e4e1bcc4a189cb12523a544064cd78de6335a32cc9d7139219644ef4a719396) (q (ReplayFast.packedGroup 6 0x1bb45a3837117463db4244ce3b12b509b602f8dd0848717147d98b0483f7018c07e89f5010609342ba85731baa07ec051880b1eb614bc1218eb309121a7c13684990a7e1d52136c9e108ae09b23aacf5b10ee12742f1808503fe09c4189824103b11a4e2f989d2891337542bb8f53010a11cc0fc827109322104575424381163e7c23984890bc507ee2ba8573010617147d98e93145a090c0fd80130ba21d0c449853f003620040ed8e9681fb093407e80830aea37543aa888301463d6c0318083049a1d5400b88730aea03f444180a30d2622fc55646938a7e21942b484b911461a4a45fc083049a2784031875510e615d407e88831baa0a1434f86bd117e003c01b817913ed2ab6041824d00c61d54439857501fa220c6ea8285150a05e40a58e8b14df27842fb8a6f006a0eec412872116b21cdc05a83dd01ce2ab476d86f7113a2f82556c5f10a9a269a542c083046a003a537ca6f0dee24444a588d70a5224aa537c9a711de24a44a1833f1471220e7d98a2d001d21ce2aa8fa28eab09346ea875510e6028c7ad8083049a1d54439880b01fa15d46ea828513c23acc0bc88830d3e22fc01b89f79d1620965ac862f93ee3bbc76d8ba30dee29dc40c89111296235c49589510c5e0e2c41249f793ba211c46689c11396256c4d388ef1252250c3178c7b067e3e5245fc9e104d922be37b89ca910715d412680fd10e6020c4058eb30ae614bc6ea80631ea611cc04285e304e207cc0ec820d1d1617de44186f71296235c4958f8b0bed220e4d388ef1252250c19f85f690e7020c12680fd1baa0a142ba8fb31d2628b41398c151d1e1d0c449884f0102004c6208e01067e1ee4017801b0fbe03b430380c314720c7c68c83bb194a085c542862f18561a7c3d386d11ae60b7a3aac24d01fa020c2ba85731baa018c2aa82430146360c3aa880b811a12e4465475593c2028c297849908ae11cc25d88730d3e09b62f98b588487020c0318fb31d2628b43aa40fd810615cc6ea8063011e022c2e286bf0a5e028c121880b04da005c43980fd08e6159c7da849884db020c047808b0b8a202c051826d0d7e018c7cf80871cce11cc15382a30bc63cb411283d3101f0d4c12b480b8146018c2aa85450932034c7cf84728daf38845ac469388e61262126c575049a020c27b84fa8a7727c44f2892689f716bc2d68eb289ef1afc4414489810e09b47a2439b80da01ac445869d09763b4a17eced71982234a126c5750b5e16b42c9808300c617146208e931e7a003c70085731692155429d40838ad6020c75340eb869e2eea041c6ab01d6020c27b81fb80c6112c6ea8573040a0e6c36a834703f63a5c13a80130a7e2d22041c0eb00c6020c21e84470aea302c6ea85431f6e3a5c4f0814f03b607e42ec87f6810703ac03189f50aea1a4c6ea85730daa020c244814f1da9020e1cd834704de07e400883670556346c74b83d105fa093429f824f010512260758dd507360d1c36a857500c627dc1fac013117d0d1e1eb8f3081d715d473486ab01d6018c2258dd5091215141a381fb029e034c2b488a309f6126424d862700990d1e03180eb089612242a280b70dae0d1c32783f51a820cac66f43478d56071c24480eb00c6112c36b85731baa360c36a8627068e1c141b8836704ea09ac3aac0131691122635580eb00c6112c2ba8dd50dbe07ec244864f150e17b4313886f054a0d1c1b346df80c6155400a880e83f7023c031844b13ee3d6c0fd826f0c4e08a2244c0630d5603ac22586d70ae637540e38f5b0daa189c2448347197a159c3828c4b06e21bcc13a882c8daf15d46ea8063089627644ee89d30d420dac36f890c86d7189c7ad40eb81d60daa36ac3d9029a0ada075c575181603ac21189e11c5103ae36a89e10aea302c6ea828500c611d429980eb06b21d544558ed71cb234ec70d86f31182275449e846f1e0e06245f040eb981627644ee8847119a22344e089cb125223bc4e989430d423b5c71086cd1606087c2878515167a104c21b87bb0f8a1b5c3af8469017203aa3aac7051c6234ec1c58ed710ea1bcc40588c113aa271449e86cf18f6359c3aa46d594de018c2ba8555115e1b52542c72106ce0e5439b48af8aea302c6ea80631c6234ec37989d5138a25ac4008d6707a2076c48388af00960bbc1a78da08dab27844ee89d313b21a8460586d50a121b32537c0630ae615d42aa89e1011e14bc6ea826b07ae302c36a8a2f97ea1c1236acc0b1f7e274c36a8b3c91cb24a44068942918736f43508ebc834306b419781a090b7344413a44e989d21572355c5af0b5a15d47e285750d5639aa36cc4c70b6d066e49c819b11c91b5e62a888d1396383449445e38c5a013424e453b965e3052296c9dd13a6272c289c6a119fd0dee3508a170d9e0a2c622409587a61afc3904063812a28bc04a80630b8a3ecc2ba8365945a1d0a04ac56b01290546643808f09720544044864901ae024c763409580c60254359804306ca02342bb8dd50ae62a442968a6f0c8d0d960318095026602541b2806307d61acc2bb8dd51522321c6568ed900c50d9603182e58d662d6c6ea41a9840a31f204ac5e30aea02543fc8b58812b14ec1b285e301460b941bd81a91d2205e428980951ea118be07683351a3236da04ac0950c5e108c36c85ea8c5f2e1476d4611829615a204ac0951db6) (ReplayFast.packedGroup 6 0x31e2058117080d013601a857500c6010c35580c7009a0354395814f089610f422381d91bf607cc2b485771baa0bcc55a80e102ca3a6c205414f806a013439580c700c615d44fa8dd505e639ac1d283d10daa204c205404d818e15dc6ea857300c6013421e854301f615d40a886ab018e15dc6ea857300c6013421e854301f600d42ba814f1d9a1aec35c856902ca2b0460e8504829f031c6ea8063009a150c01a8043029e148c1368b1b0dd5053e35580c70aee37542b98063009a10f42a180fb006a010c56f814f0116052c0c58085158207e460982810629053e21e84bf0a8615cc6ea8577038a214c410826d05ce123c37540fb80c6344474b8fb70daa0c440ff81f9029e07141ab803900762082026c575009a018c06389f502a1013603180c713ea15cc6ea86ab006a010c2ba8d110daa0d1c11380fb0d7234441a380fb0a46013474b826d053e1baa026c0b70a7e013425140fb90b60fd2026c04d1da20c8c5e040c78d5615d406380fb03b239aa0f9c72b1d9a2cc42918ab50dce0bcc34d41d9806a1cac06a8063088e112c21185751bc6173c1e887211dd21ae42b48dd5029a0bcc2e88893182e3bac65741c38096208207dcea700c6031c21e86ab006a15d407d8ecd0d761ae42b481c7029a3f0a07dc063018e111c2258423006a15d435580430aee37542a1825f038607ec0ec83bb01f507661a98063088e097c6ea843d089600d4021857513fa0adc2b381d9049a148c044850704de121469e822483b30d4c04381f304d208920e1c0350aea388c07f8f650e3104864fe80fe81f703ec49389a511da25044f88a3881f727946858e791cb218046128c1908dd03867de8852818f15d473580c70d56018c01a804301f6038439583d1044e1c8435c85771baa0bcc1ca86d5081609d420380131f62070c01f8121093d03ee01a806300861a2454340e1818e1aac01a80430aea07642bb822701c21ae407d824c81c3018c01a80430d56089c0ec8573018e15d412f80e0844f00d42ba80630dbe090a070c3531baa15dc021824d0a46089c13b80e0844f013424e846d007e09bc112c2251cca0dc466b83670776089a13bc52305e234f4375848b1e560a745d0850683b31aac0318035008615542b9824304be0762121c1c7029e090c2b441d9806a018c02180c70aee15d40ec425f829a0f6465e41d98aaa071412685230946012c0ec8351016e03fc09441d983b229c466b89291d2a243452a8942849b004c7e142438a463e4a063c575018e39aa0fdc1c50aaa07ea0a8cf6d183a1222063c0351baa0b9c2bb86ab01aa1aec03180430aea0f5c13582d3041a3d6c1a3837100be031c375815106a6115424b825f1cca07620a8c5550a8a02dc0a881d9924e277c32c8d3b12dd05460a8804b093e29c422b81d8844b1964112424180960962114c1a111d9089649389c9121630044e841f385ce18a411281f304ad07ee39d8351025107665cb80fc82a33c9c53886f31d2a239207ec9cd01071bcc4e940358ad6020c03180fd0896111c01a81fb03b215d41cd80a3045209040a8808d02963754772853d09aa1d540264151801e1af40a88dd48483018c07e844b088e00d40ec80830aea120c114c24d0d39076603180fd089600d421e80831f6615d4114869f048228b40428dd504e207e40ec820d1d161b5c7b7424181fa00d412180630896020c2ba8fb3084609da114c0fd006a07ec121808300c610f42ba8fb30896108c13b8a2d010a3754051806b04e207e4420830f062a076411485410482135213bcdd30e85090e0418063087a111c2ba8fb30896022c35f80871cce2a4c34e41fb806a020c2d685af0486035c00786bf03f5093615482a7168d07ee6ea856304da30ba0cdc7111b1900d619380fd03f6108c031844b0aea020c0cd839b049a028c4f084f70d3e1af400781791baa0a1429e84d504ee012c2fb8035104913de193857501fa066c27b84fb150a375227dc0fd0846018c22581fb0106066c1cd824d02f2052c6ea82850a8629ba27bc063088e15dc0388063088e112c04182351116003c2b386e2864f03f42118063089615d4041819b073609345ac83270906193c6eb88ae89073b646ea439b8b8a220a1aac61b12110c9e4ab895b197e25420fdc0830b5a066c2d784f7001d066e0418fb300c603f4225843d0846020c2ba819b145a021412681fb0106018c07e819b0aea28b41218326849b276c4e489df0cbe09320fdcdd5050a05e422589e108462d640fd869f0bea00d431743278146112c4f084230aaa135402582779ede176c73d86f71d2907ee643864f0bc5066e193857500c603f42258447087a108c04181fb1d86004413b86bf0736191c42080710386193c15182a703b209340cd8b5500c20d54202432780c603f4223857700e215542258575048610f4211808303f6028c19341fb8b8a3a4c443808103f61d0a0cdc19b1bae267c4738921127625a424189528337066c48f4243810603f42118063089610f42ba82430b5e16b427d86bf010e399c327886504990c9e26a8039009600441938ed90c9e21965ac85e39bae3dba126c9db13922e044e842438b5e16b42e28e93110e2d3c04081fb9cae224a07ec08300c609346ea85730aea03f44fa81fb002e035c12180a31eb609b43aa85e30d7a05422f1c52f08e6178a3aac0d703fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bec606405180a200d42ac85af1f5d0d5e4ac8951128e39ec59141c592be25244c6891710f623ea099cc2b1705018e031803513ae09441eb86f301f6277a031c133038a018c4d0835710fd0896670851718ce063422e822480c7071409982ad0b26018c2fe839b139e1fe430789090406273c41f88c5127e152c2a48b2f01e603c4475858f069a012c0e4825a873717f4303861d0c3e25f4482820319660d34025849480c704cc0e285d305fe00d4156859300c6264444088c1137625ac4e6854b0a922b64670846708ca0b9449e4063838a174c09982ff006a0ab42c980631326231444289bd12da273c530854b0a922b646708465127e0b9659780f301e227e43b687bd019614e436c843880c70e6c2c98ef114ea071409982ad00c60b9437d892b0e220d041dac6f312850b962a4854b14ea0e7423a82ff137225a46598ce105ca143c3518d2d0da2241416a82030c4e0d3441b42e58a9603c40798b2f19ea15244fc87630eda1f24065846b14a614e2031ccf50a92152c73f80631ca203cc172839d94c20fdc50b42e599c225f4633845b05ca195c19b439b806a164c4c786a10be607ce233846503e50d5e3888b7083e722a441181f3142d071601a859313c23bc40e2899f104e261c4cd89a1134622944b0899d1c6a19ac6708b4d19fe31ec328842d0a1e1b3c23482db1c0d071601a859313c23bc409982ff055a013453a85490a9633d40e289d5137625ac4e689c519c2298461c893d06a7119407980f11b72163c33181e30bb107164f080350b2604cc17f804d14ea0ab400684751de207144de89cf138e1bcc530865b1d5a2772178c6fb12ad07164f080350b2604cc17f804d0a96152453a8ef105e207144e142f193c200d42c9813305fe01342a58a751de22c0c21682f1064f1bec173c95305ce24aa178c9e107ae1bcc07d89d312860b9e5308d64809b262c4c8895f1326263c4c686511b5a2c0c3508a171ce22cac3678db30f860b6c3ca400d9de2013473f8f331f8e393453480e10a92152c670865b14c238fc23286510d42285c59586cf1b66290c16d800c85cb145c22d8b07044b0e742de4133806a04cc4eb89bf124e25bc12882e50de6278401a822504a10b961ac8035132a164c4d28ce1055a157c2a4814f0de6089611289de83f7119423383251a5208742e587bb0b1e3554645414f93b6272432889d10d4223244218c730ec2196c000805d0eb61f4c3d28263029d04ce0998475006a164c2af816503f6275437d89570de608944ee42d788ce33842e580f10b1e27e40e881e1143a09366bc85b683f707ec12682d393420a7e37d894a849b07ec12686070503097c4e6424d83f600d41138f050b2629d42a4854b19ea3bc414088ab12423af42fa846704990a062c9854b055a0a044b589cd12aa0cec1b9846708ca2ff41e083071b7e030407a42818b2609de2a5826984be285c23384650df6290c495425f8df6254a113cd09129107ee2af80350b2604cc23a816503f6181c72c822683f7164c77881fb102222ac49089191d7a17cc2fa84670a960936521890e83f700d42c9855f026611d40b282ad03f626444d0896b139a334c19d82251376220441d89d90b6e361476e8a47185507ee01a85930abe04cc23a816503f61bcc11289a683f700d42af8593026611d40fd8164848725a450b846708ca290c49641fb83f6164c2a5854914ea3bc43798243142e119c2328a43044a250a121c6f3044f274c112c711068107ee01a85931de2208c4c3898f0d42285c5a684671d7a07ce2a58a431261059615689e103b23c440b289230df624420b2cef102ca264441d8881134225ac4e289cd12aa296c669833b06e62a5418341659de205940f986fb12a107ce6d68b0303e621b44a58961119e0cec63641f399ea20a20eccef1055a063c4c98885107e26f44ea896d124a271c7cb8cd318721d8479d418f9de2063c4918855102224744558b771226248448f891908a217d463d8ebd0be63384233854b05b62c746d98ae101de28520c7c3591de2063c4c8883b138a3de46698a2918722d4a0c7cef102ca063c419899d138615242a581c5942e119c23282d6831f194458187610cb61774216818b133e266c4528961169a33fc670850f15c21f14234418b9b5a079432885dd0cb61d84581835919ea15242a588cf19a608e457080ef0f3e1f3c64982630d46053a0b2c8691316261c4af898d131e19446008dad16061a840f28e7c8267164c0998a56829f18ec27485d682670f5c2c980fb1cc6397c3798e4c822f25f430e89ce81f728342b289fe81c3261c4c989731aba263a031c9b912f22b644cd404d9e86262a01ac56b006a013435980430aee375454880630e56045a031cdd5006a013435985771522321c7a980e10aea04cc07d8063010a0ed43238093168d018e07d8063006a013435980431baa15dc548816501c215d475940fb8266018c01a804d0d66010c6ea8577152205946438f5301c215cc2ba8a2d110603ec7d8803f0a8614fc24f41339baa00d402686b30aee2a446438f5301c2018c02185730aea053c099808511a23a2c54386470456279404982970dc60d4c12b818f0a0904ce02680e1029e04ca0b2c52309722a02099c0350aea04cc759415187a23a420a7c2e50069038601a804d0ae615dc070411785e61ba2070ca911dfd) (ReplayFast.packedGroup 6 0x1a84498856b9d7a36fa2b2c035132a27ac29e894900a2028c1ee898b020a166c45482ad10d216743b1874f131e208c047898d03e61afc4988bb91c8e0cc44358bad1b7e39740228411162e11cc4b9804b0ab23e442b1ccdb0e4115664518e108a7b0ab401a898f132a01442e283d709ee27ac29e81f28a830e7c29fc347141914f601a85c513220f5c27b89930d422a6c4b985f5006a124c29cc62717fd07ce4c7899113261a844ca89eb07ba262c43488a9131a01346d686510c2e079473e8dd6820b00d44ca82ad03e6257c11f8a0f020907ce0f98035131e265415683dd01f507ce01a898f132a01441eb84f713d6264c2e289910d4217cc1eb84f703e6264a291c46508ce211227bc6bb0e461c8226acc3906eb35dc26a43538b3616741988a7519ea35dc792875913f21d7c3c1813b06a60c6c1438bad09d22b82143c37507ce0a1c1af44e98eb21dc402d85371936032c0e58ae289ab3c9458e8a1d06ea0f9a1a9c95712a2184c61c8a1d15f2198c2ec40518b5e16b40288f3d109e38042c98b4f188209a604080351c7a0044007803f0fbe1ee4017803904d20bb400d804315b214d4721842318b21272176c6070e7a14d452986d90a6e152c2a48b2f196216e4079846702be12440cd821b000d09a60408011001e00fc3ef87b9005e00e429b85350a962b642a48cb119c216dc6c2842314a61b6472184670a1212742fe80430036066c0038439043631aa0cdc0f108ce11940798a3f0c0e30e41a986a90be903d601980f480a301442e2819b047e3ea426a80510b8a00d4128819b047e1afc2c984e904d21cac176804318b21bba134c3dd055a089c37b885d12a624ac29b85490a962cbc2dc846701e6384a113c9dd119a274c423888d12b6250c3038f9d08ea15242a58a6108ca290c07880f3044e163c3af851509ee0bfc13484fb8a9211943038a610a960d4c17244f79286211c46689290656334c18d8ae106b6078447244e980a2066c11f8cfc89ab00d402885c51292066c11f8baa833700d40cd859300a2171412883f5006a164c02885c504a212567cd8fa9097e1b0c15684d516b2071401b846708ca29d4778849489ab253c42e889d12a60714233845f0a6a36142db87490db23d2a1fac2ad16b203ec0e280371f52119c23283f5097f33dc4a243f594ea3bc41fa84959b7e123e37b894287eb29d44a7895712b6338429a8d850b6e1b6461583f50cce1c1207dc0fb130d066e02883eb0335122e23384651b7e13520cdc0510d7e066c2fe89e117d219ec3888aa688df19ec46385c0833711bc2c98051055a125401b819b12ca258449689690a962cbc07984670916244c66984910b71066e24a855f006a164c15680510c66171412887011de212140cd883f1346273c49f8ee308ce11941988dda833700dc2af80350b260ab402886330b8a09443808ef1090a066c4cf8827133624cc6708331077a0c6c18e8ef90be2089424789750662209c1b98753060e32145f180a714be189c4ce419b806e157c01a8593055a014431985c504a21c04778848514ea125c25f846708ca36fc0cd84d58a962794487837315aa0c1c6428cb101e912fe2c98ce10a9629d4156893b06620ef418d80f101e6127c2458920894713bc366449f806e0dcc6088c53003a2c046484497806e26e449b846708ca36fa24ac55f006a164c15680510c66171412887011de212147cb85491f32267c413886d1336258419883bd0636338410e8489091f2464245ce6f1b1912261de8331190a304464886a70be5121642e8953129624ac2a4854b08ce03cc241c76713f111be02885c5006a09441568593130e263c07dc9490107257c45488231262391c198831b063a087407880f30b1e1522028c051006a020c12880fb1cd1020e04189a100a221fc07d829e810701442c98083141e1aec39582ed00861bbc284846f0b6e26ea237c6f3044f16dc4e0408380a20ab42c98105044e020c22ac9d507ef1bcc4ee408387ba020c44089bb139a14dc2a585490b72040c233817d1c25020e1fb860701050fde2a585491de20e7653a86f305d7274c1ce8942844f014407d8f1100a2164c1568105142227842a58ef10a9233d453a8227137627344e2893d14c230e41a982698e7e14da113c05101f628444f0826881f70f4c07d410587ba00d44c589911326263c4f5806314222f0a031c6a1131a19446d68b030d9e285c738828b045e1f0416f405180c600d40218051020a09441138fa9006a261c4a58961133e19dc48c893306e60ef456a8ea911be29040258ae3180a0bac7a44227820a089c73543f599c236143af838515c1089e0828063055a164c33b8227107623044b589cd12aa248c49e854b077a03c47254227806a164c03186bb0086041412887230cee089c02884750d863bc412f843d08a20fdc1fa44518df625121fac54908ca119c67a8a75055a0fd44888dbf121d0fd667086fb07ea254221ec6fb129d0fde62c8c64820b04141a880350b26018c3618105178a014423a82ad0a92152c67a8ef110ea14d42db85b90db2138c28d817d140d0fd6300865b0ec2017450e87db1e690e6e4dc860d12f10d4643f89a080a3014403186770ff501461a88e6b06a2018c02186bb0b5a1c8c5c982eb192e01421abc6fb12910d4608287fa838b15247d44051806a07141ab835100a2)) (q (ReplayFast.packedGroup 6 0x3f467a8a7500a20f5c1da85d3055a0f7439b87210d3e3af443a848b1182275449e8a61153217d424fc5f3092f15dc291448b81fa3af454c8a610be60fdc1ceccf514ee15dc1ce854a876b0d641568c0b13c229d407e8875076a0f7424588c106c227644ea89c5086a1c142ec8f791aea1fd2245c3f714ea1a8450b86f303b2272a1dac3d70e6e1c8434f82cb06ce0dc41da8485968225c21dac2ad07920ed42f985f514c233d453a833102462f9c51d8bd300fa27e429187930de627742d689ca879327644ea8d57138909de00685c5048700d45e241238b3a0ff2082c33113d900360288135001a090c0828a111caa34ac4a241058486014409a800d020a25b44ab823f1e1d041601a810504860944028813513c233d453a80a3001a0ab4045808f0abe09dc31986bf047e25a44a289651142259c4968b89187229844ae83c902360eec75488f7090a16743a487d308b60c7419181231be9116e2ce854701e217e422d8a3e890b33d453a82ec879324b44508a75122627946fc89f91c3e2bba13bc03504a201441e4827712d627341e987270e4224f434b869f0bf60d244834277806a094467a8a75055a10f412f8a610d422a6c5a68a1714ee3af40ec857704ed0f2601a825119ea29d41568051090a23044aa89c5139a248c6fc8a6113f224f407983c91ee5121667a845107a61c9c390869f156e29dc37d864f12a624444a88a131052375a121c051026a003408282ad0abe17142a082b312d225944508861103a25bc4b6896b090a181c3508a9b0ba629845a68ebd048615dc2a5448593c2066a159c3990a7d066e53a8cf5029e298443a82b31182271449185cf19a6152c2a4819b12790ace67a8a750d422a6c50b8ebd14ee07642bb854b1bee24e418c8dda83b329dc6d686510cb6072c367822f05160b7c50d87a919a61e3c0f7414f99ea29d445e89cd138624840ec818a826b1aec02184f6801b00340a78e551e2200d40068251029e0acc02880a307ba0a0409a86fb090a076c52d82031009121608282e7967e17aa09ac035020a094467a8a750c0e174c156889d026a255423a86a114c23af42bb82e70a950ace01a825100a2028c4a782b3198e1704634891c856726e401a8251137a181c4a788b5105e26ec24b8b4c829f041401a800d04a20ab42af89e114ea33d4193814f118a273c4ab893f06622e3c1a985230a91053e2af82ad006a0414006825113c20c9c664855f055a00d4082800d00a2028c12889e1029e1afc19387010c66025c1ba8cf514ea0f74045808f056616742cd807d0eba0d4c49c8c39171224bc08d83bb06820c8c1a18df511e6048e0258862823700d42b188a315a212ec2598473173a156424c855b0236048c18843538b360ef46df800306a5116e21684aa8567157c1568035020a094402883270c6633d453a80a30e021524670848508ae11942338dbf12723bdc61c8d8513f22c7450e86630bae0acc369842311e614245cd437599ea22f44a989c3127630e419883bd175a2e3c18e88e7041a03cc07883530a920d04287845b09de34b4368897d120a0b54025834d04b90d0653a837513f10c9e67a8a75137222d44a784970a92153453087fc812f29d40b2832709160d0404b889511322bb444e43418b3616741ee89e519ea29d403e89f90eba127c48f8341121d127e4fc8c8115c637e457c8939192208745c7448b99ea0f74778854909161212193c3dd13ca33d453a88b5129e26dc48e8937092e32041de85f31d621b1c7ae416587ba279445e89b912a624ec49083bd171e172c640884d06a6127c2a4414f801a3c4401a8105001a09444f08cf507ba0ab42af828114c2053c46089bb12aa271461c8b8902ca0c9c2ce89f914ea0f74502893d06830ef426a432785fe230467a8a75055a338427d893c82cb27845308cf514ea0ab42e78164829f041401a800d04a227842af83dd0502298467a8a75055a2d343508a1714ee053c1a082ff064e167403e87930f3a1bec4a88a130ca236cc5d4837b04410c9e3508a77169a119453a83270a950d064f086a114ee2bcc5308cf514ea0ab40b2859d13f21bec4a88df91221053e01a8251092e253a006c105055a157c2e2800d137e275c2a089270682276c4648889108627844e4814f0b3a166c2d7414f86b215244f08cd3029d17de2fb87f90c0e183c29c89088bef273c2f1c61d0c3e25f429c8904801b0d0400645778b3a1d243e18d550a6915ce6678ebe868315cc1a0400d820a0f5c2e283dd006a0ab42af89e114ea33d42bb869f059634fc00681d914c215942e7c8c1137627544e289230b3a16be6fc89f88acb0f744f28a7519ea07642fa8a990be6298443a859d0b5e23142b245af8b3a0f744f28cf514ea29dc03e89f90f2616bc49c8df9121d16be53b854719ea29d46f98be70b5a07ec48f45ad9b5a37e457c81ee83b322f44e689c30cb607622bbc3d700a21c842b9c7090a7d159649f89c7124a14f66698d6083b327344dc89c3124216742cd876119a6287a006c2ad001a11d40ec4105806a0ab44ca898b131e04144af823f141e28444c889eb00c6264a082c0510a7a028c08286bb09ef1c8c27b82c31e7e1ba2082c0350a7a0144051898b020a166c4ca85650ae600d44a48cc70b82245c0ed893106e620322b9c035132626544f58949131e21a445488231322) (q (ReplayFast.packedGroup 6 0x16b2018c0370ba6038453a803310ea00c44b488a1125a181c54d86a11d7a285c530821f093d00c601b80310c0e178a034c3f5010100c64f2803701c221d40198a750ba60d64006814f09c200c453b8069031624844878a9b169a3af450b821f092d062e6bb8a7709c229d40c5893b1d7a361409986550cae323c6dc418b9aee29dc53a81230ae604cc6088655163a017436883ed0f8616d429a8a531aa901a653b8a7500d2048c0c58cd30a6e248405f8ebd147e285a034ca7712762a6c75e8a17057215dc2a5818500d1062e53b8a7502460f0c4fc81330caa3122099ca7714ea1b3c3668d79163900c600680370ba603840198875029e138453a86c30d421a9445588bd1276172c669863502662414018853912f900c666985cb14ea37240188b1d1ee6319c2a38cfa82670b34099403188ea372416d83e30061053e53a83f5188200440078013010232ec3ef8a9b0d422d3475e8a1714c2087c0fd40e18d8600d44c7893113d637cc070853911f500de01a86c30abe27840f9803712d2066c1aa892c806f00d44f280330abe21d45418701001a00dc270818b029e29dc0c789c31272247c54d8b4d1d7a285c1e181fb948607ea0c7c6c30ca22b4c36782d90aca063a0a7c2bd0d42053a0c5cf2500b2270c461893880b33c946bb83591b5a196c02c8a7f00f216740c58390806f00dc1fac14d07b215e465e4037988217440408cbb02461d843508cd3006d07ce36189e1131e257c49881f306ab1a846af42e783b608da171c75f142a03c411942c9877a2f7c651834080b336b453f86130ca2177432d8f251aee00dc50e86a5194627e201bc65119fe01643674033806e00cc2a6886c84ef06b446d427587b239847d641c588b20c3c05b834d0342237209ac13513b60d544e34135981e341c48540d581aa276c4e38619130103560e28615130500c64f180310b7e3b0428b8c2b19a62452006c00d134a04d406a800d1f5104d606a8135001a252c11f89611266267c19883bd0636083475488fd04ee09d2159cad1114615645bf849884ef0b2435f857b1b9509d635f82e3141908964a78937077a25920e2c6131f7504d606a800d05a5035606a85c5001a0d4206ac0510a820acc4f280d5001a04d40e2899b0b8a0ab441388ad10da268448c8961134624cc45286070be6113c63f8275133a14e44ba8517044a333c22e828f1a4232742b942758c0e194471241c5801a267a06ac035130e003601a800d01aa09442e28e6881ab00d400680510abe09d405182771f360b9c06a8b59038a1bdc29a84230de633644aa41c5855a2334423888d1382256c4a1897106620ef45d68b8f063a048c6bb821d01e2163c0e2859b0ebe1d64274878315c202ae055828685cf00d4028800d04ea3e6c13b80a316b2125435f8be905ce3b6c156860719ea348c29a85370dee108c05b8a61113a24ac2f58f5b0bca048c038864f00fa1c143db837107ea0c8c195831112210fd6382837112560ab41ad894507960f4c51c8ea911ae23d40dd82e916c50d6e0ed83dd1f42080c1ae42e78d7e174c15689dd119a22344e0895b1286181c09183f512e2089c1e9859b05ce13ec1ad8ebd153215da27dc33306560cd448689290ffe23ba1adc59b1286223442388cd055a12242a380ed0bf22c3c477820d121a0b8c3ff8071125223940ac835a891315342f8831e85cf076c173435b86b60de418d821d19210fd64ee895b1286181c4e0888d108e233415683dd175a0cc41de83f50a0a30b4477831d1aee08743ff8547091224a224ac00d04ea39aa13bc05104ea00d400682ad0abe09dc27d86c301aa39ac319849516b214fc2b3c5670c023ad22b3cd231d6a159c2d7c6f71289159e29a8435086614dc67a859d0b3629d437b8d4b113a24ac7b38749066202fc3e9845b88b63df229fc8cd108e22344e0895b1396250c4b8859b0b3a1804661856a89f709dc0288275014600d400682ad0abe278453a8b591cd618cc453889f0956348c5d18d751d6a33d46808a6109f63b6c122cd010fe23de414886f7048913ee1bb8d4b1b0a227450f44ab93c233d45ac8a7513ba23344e089cb159e250c5c48c39024629843a487d3044e116c2a6845708ca127424c855b00962434199860484ef09d401a800d1f3509d601a800d011e01442e283d704ee09d402184ab0966179427bcb3109b63c22259c6950d0e1b82255c5c5095603f43008efc8957171402880d50d860ab401a80fd1c36298425588c113760d844ec89c512d610cc21a8d851a961d247a787db03563912255c05101aa12ac37989708957171407e86f314c2386c53a83d700a2022c09086c30b8a0ab446689c11286272c091874913f21d7c3ed84711252122e4e5865b119a29d429a8537086602dc5be851b0b7e067c0d581ad15c223bc5e6890d069a2f3a238c65b0ec235221fbca751aea2b8414a82910bb10ed637989d484eb00342e2827501fa181c22a439d9372181c4de4275806a014400685c504ee0ed42e982ad01fa122c43a839d13aa25ac2e289d9006a0d8402883d713fa29842e288c119ea0ab449e81230e921f0c13a83711bc60e4c38284c31246199c6698f4e84eb108c2e983d70116023c13a8369068e021c0b5856700e2104421084c308e211d421c439d81fa0fdc53086a115362d3475e839c8917003401a85c504ee) (ReplayFast.packedGroup 6 0x334c6478d890a69018e031813d806239a2031c03100c639aa090c6f71255018e01883510062062c018806308aa010c121848502421154019813d10ea14d40918537084602dc66486f3139a053c0c7860f120e340c49182030bd21a1c74b418f866214dc05b8a751842248c04183310ba627e43b187490f7a1fbc3578ebd17ce1d040788b67063e10e410b84c3120e080c74b413d8066014446689c113b2274c0e2818f0c1e18344868985027a0eec198853703b207ce10f831a83b30cc46bb8123029e29d44fc876d1b7a28e400180051c5a032a0c7c9c1119a00cc0ec83bb0a6e0cc46bb814f02461ab44fc876d14ea36f451c80031d7a063c06541d98966358a0e2c00d11263b140a683d906de0da40ea817714050486242812103173f044a1412181fa157c019812103161804773418b866229d453088750a6a14dc37988c1138a308461c8d4b086633cc0c5819b9aee03820c5c3311a9630e4460853702460f0c65b8f4f0fa202fc22d4121866200cc53a80fd06b2014446689c113b2272c0a781230c02196c35689f90ebe11c41fb8929031604841dd8d7707ce0e44145865d0bb1048604687d5139618044ec81210915062e006805111263b140a6801915bd04f64fe84b31719038661c8d4b0e8e1dc418e8a3901e2032a031c03101c2018c73540e18c0e03f2031c03106a200d401886c30e6e018c5e280fd006629d407088c1137627644b5893d140a0d840a78d85084604f41dd8d77187605843548f4f085236f20b0cebd1b7904f64ec8035001a01444fe87210d82140c22986990bda076c0fe8c7512450386034887480c71b0c605887500c603f40198a6100d227644b583c9138a36141c383851a0237347a740698de601a44a1406383e62642018c031027a018c5078f1080c700c409e82d3006a0034028803114221c9c361826513c204f412880e109c20f741408e1b00c6264441d88c1137624f44e2812302c20eec7548907156e193c5068dcd05da14dc15385cf016e171a0b0c4e10e421a7c27f88cb1d7a17d40528a3e80c7386c36186a1142e10f40318a7500d23cbc49c8dcd03b1018e49886ad00c504f639383d107321c3420d8a0c81c3380462080811c7a213c008800f0026386c034882c80f70584574405980960bea026c29904fd00c601a803104a201342e689da809b00c44a089d7006a09444d2804d124e0e7c36189d112de26fc02c860b13c2242c1018459061e02dc1a6822880cf080c1a6830e80b3249c01a899500ce272401a80591329019e32880e10bb1013636189d1009a182c30489e100ce242a026c9a5006a26544df8cd313a209441ac855f024601346f9890b09ea019e29c8982809b1b0c4648843139231cc514865b01e203043a3813d015900c63808035006201344c8883b110223044dd89a112d624f44ea8a05139a19dc021892319a6053c2e689551a3a2e3c54489c5043e1782026c031009a268c2e6829e809b00c4033807b00a2028c026843d04be062c53a803302460bc433b86fb113a244468e845118fe35844a840678062019c2e6893e80cf00c4033818b93ca0cc433b896c80cf0034018818b009a21d401980670b9a17dc4f04067829e048c53a86ad00ce25b445086770e3a27e4489847112cd019e0a7812314ea00d40cd85f51d7a28ec2e683590abe231448489f9148628fc3bf831d014a0eec0338925073e34fc53d8be51ed5019e669806683371734462818f124a0e7c462818f124a053c0918a75091218e431b80ed11d6066c10b85f11486242420c834d085a0c3c10189c6833703c4076875f0ed629d42fc846508be151c2c78ce103a2032c64182e4831f053c0918a7519a6122431c818f043a0c6455e418f94ea17e42a382d6831717344e7404d806a264c2e68356806300d401889911076220446089bb134225ac49e8a05139a181c091814f009a25541de856b175a0c6c6df8bdf1aee0b2400184e8829f119c3d8404d86b227344b589bb0e02157c0268083843e0f0c18d404d824623044408482806300d4018829f009a020c303825e810700cc21e825f00d201ee37d892a80d31a8453b8a611d7a285c54d8a750246087c52189f90a961e3c2bb86511b5a37e41bd404d8d86208c45488691316263c4a4895f126227ac350856b00f6166c04140318d8600d40068031130e24cc452899f0c0e17ec47e8a17043e053c270804d1232062c10180688317181c5a686c3133a38d43288dad15a610b41bd84690f961e4a026c9610d8622944cf8607133600d44c3803717ce0cc443688ad104e31fc0268c90829f0fd4700404d834a0f147b981870b7100de16d86570d9d00c63618031073e00dc4f086070c3e0e744b4893b120a080c22c830f016e0d340d088e6806f00c401b8035009a016659f848c809b0e7c4c5898f12be24c450b84930406071201bc03105fe1b0c01a804d006629d401b8969125a259c3508a17043e076201bc03505fe1b0c026839f00b2138401b833113ce3cbc1f88938806f29d4361887505fe053c54d86a1142e00dc7978939141637347c086cf1b660b6c63040378d4229dc50b8ebd169a048c6f98be7043e148c4fc80370aed053e4e18dad01c3076c034ca2108b1016653a855f10ea1c04006806907ea1a845a68a1714c231042e88a770a460cc451d8be7043e016465b80378f1e)))) (q (q (ReplayFast.packedGroup 6 0xfac4d18613133e028c4a58987047e258419883bd1d06025c2398a3712ea2f8c1598919039a158a04bc4bb0ac61a7c2f98457023d0166018805107d6008c01a800d012e1a7c0518059142219ec2e08bf10bca024c2118d37087e192c07081790a6a24c44c789eb17ce04f202cc031047e00c402883eb012e2784006802301f600cc051869f0c66157c07e892d126e226449d893f1256310449c814f0c0617d40bc892f041a17cc22b814b077e373410a88f3029a0c8c02c8df4829b198c61c8ebd029e29d426a8d771b72328429b414b80a200c408f8937127230e40bc893f113229d401989f90ec61d7c3cd83f7029a0d0c0a5414d806a23cc11082b303921844042414b85ba2ea41f786630356287208fcb3f10ed03f653a87010236048c07e811f114225b44b48967029e2f9c75e85f5043e290c61c8896823f1c0453a811b01fa048c19883bd171e3c940ec811f0432052a08fc9cf06ea059207ec123113a254c4a2814f1d7a05846de40fb806a1a7c41188a910d22524498898f0be6119c2b5823f12bd025e0118031001a014404b8e9d01f6028c2398e49004601440518031047e00341ed8d4d0ad205e41dd83eb006a278401980fd125a24dc44c893b127e24ac49c814f171230e449782b30ab20414479804106820b7410a823a81fb00d4018805107d6278401180a3047e00346a685690776157c08d80fd12da25a44b38b8912ba3aa415988f681fb157c01a80230062014411f83eb13c2046c00683db1a9a29d401980a30ad205e41dd87010c660cc46bb8f2501fa0c6c0ec83eb139e29d400683db02f2157c389814b1b1a08640b2411b829a26e207ec9e1129e254c4ab8951029e2e2461c8b1d128e0acc2ac88f50082085c11d40fb80a200c404b823f001a008c1ed8d4d0ad212940bc8e9d07760fac01a88231152262c4af894912620cc40518473131e2e3c18e8e5d043e087407880fb0b1e166c5218419084605b408f40978062014411f83eb0e02008c3198035001a157c3908563014612ec23980e102f203f40e4813d1c922784019814b03a624b449b893f125624e45c4892f02360acc04b890f077e33aa0e9c55f006a008c018805107d608fc2b1800d097603840bc872101fa07240518473027a39244f0803302962b44451814d03a625b44b38b8912ba127408d82b3008227945d2891283a7157c01a80230062014411f83eb0ac6028c25d8473001a03840bc872101fa072409e8e4913c200cc0a5814d0e0218cc19881d303b20ef479241d98662053c53a8161063615ac10f85f106a615220e9c3eb13c2158c25d8473014608fc01a895712a22e244a3811b056639ec1ae4161877a0f0c241414d92ca0894193833103e5052e53a88bd12d2254c49d823113860cc46bb8c391ebe051e18e80f10e8a063c3c1813b050d04f625288231152262c4af898f129224c419883bd0636397418e821f01e203ec2c7859b0dca10642118c4f023f2634159842712e503f60bc80a304560214052814b0af61c246e580931006279c54180fd0a6e14d405b80b5062a039c07c854d04660ce420f8f47063a104c18f8cc9147e08c207ec95f131e252449883bd1772397407c825704b2047c0ce40e19f4e31046da8e3d001e0044427808100fe006c3dc802f0fbe0cc43038d77175a2e3c18e814f0246087c078856b09d20b22011c031001a014401a802301fa03841b24023806200340288035027a008c77980e18d7a12e42b48453028e3b7a011c03100a2008c38d80e1097228f432640e180460f641e883bb006a04f400680311ce6310400780130022213c0408e8704d21ee401787df01c2166c13a85370c0e058435481d881c30f6444980351ce60f44743853508460cc41dd8d770a6e003c00880130fbe00bc3dc86c30086340c0708cd9110d008e01880230d7a0c2c02f8a331d31008e09e805113fa00c40118035001a38f462080130022213c04084730f7200bc3ef82690b3a166c0e9869f0d66229c00d86070a6a108c29b8ebd17ce02dc0a685d303f601fc0c58f29197619f457a839306221794318834b05a107ee3038be71d7a14dc29a81fb017e2d9c75d41fb8c0e3af4672859b0b3a3afc0b083c30aed053601a8e3d0c0e14d467285371126221c40d814d1aae0e1c09941d38046224c1418a330b21053601a8e3d0c0e224c1ac8887103620047bc824b0e0904f601880fd9f062834031c713151500c609e8063006239aa034cd9903a608aa031c03106a200d4028803100c62f141e889fd001a01a407e814d076a010c39587210d72090c0fd84b30bc907ee1e8872b0e421a7c01a81fb072628041b381471e36367a121c03509ed07ee53a85351cb2053c66486f3127a271449181230c0217d42168c8f147d05361e8800d00a226f439587210d72053442740fd806a00c40318051178a01a41e889fd07ba003443a81fb01fa0e4c5008367028e367c0fe820504fd03f63798a750a6e03f47188033029e332449e80c90182181c176832b02463df42a385f30bf21aa410e8c9b0453199c1c4870483f71b0c6058e390a6e1bcc72c8705029e24f44e28163024637343f8843505223d3a034c3d1001a014444689c113b2274c03489dd0e561c8435c8893029b053465e8adf095e15a2034c60700d10716499832b1231063e3ab8ae10e820b8c0788d188317) (q (ReplayFast.packedGroup 6 0x342d38a4d0d6a15a47a98f848283004c59440ab9af202ac366413d801a1c9439687290012010c09e89570dee277209ec035001a1ca43968725008604862af811f8b66047c09085af0dee0cc42d9881910ba22744a589530c0e298409e831b063a376c10f80f308ca168c2a4413d92a63bb419886071296227442e8a610b660f141e1875f0b461d2c2a58ad90a92393c7408b2f008e0c6422b8557027a3ad459b88f5167e344a09ec6071a020fdc6ab411f9286274c4d38971132e2334423888d12b6181c1de83311aee30b418e821f043a03cc078858f0a92168c6518d9d1d7a051c055c4cb0a69010e01a85c51d2628b44498e3d0026003c040807f18821f7c3dc802f0036181c1988e0114c202ac32f86650a6a1c0c6b780e107760f1402189f90d3e1ef454c816c81c3376c1f386c71d7902ae3038a61066200342d98d7101560eec1e280430ebe1a7c3ea86cd153235e428c40ab983e0c6c61d831d043a03cc0788c9a8087003435a8273153d002600489d701f63a92004c0ab0e0239ac070813d01561c04004800d0b4e00d408f818b008625ac1e8872113fa05041ca836706c209bc21185028087047c0708009027a062c4e689a1127a02ac198804313aa052c333814c829727344ea8607006a26444d0833107ba13840cd81610cca1c0c0a585371ade0f140b28f4e829735dc18d821f0295066e4e689d506621c04605814c82831ad40064043801a010c0a0418b8026003c008882c81c302ac60e800d0e5a02ac070811f139a281401a89911342003439489d50c0e1cb44b584e10e02058460586670cca1c0c29b8d6f02ca052c49e416d9d7a10e20b2c0b712d6031463f815f11d2248c5c88d9a82c3268449e814d806a264430384e11ae2230441d8705070e0e140a58d7908521b4c1ef8dda82972304440883b15c23d3c0798d28823f1bcc05540e1801a02ac004811f1f1d02ae07d8e6b0012038407d800d0156010c09e88930283149435c86ef0dce0a8c35a413d801a047e1ec8f58815700d44cb800d0b4e02ac1e882650e4227f4449856d0d6a14d46f1842306ce09bc28140e1801a1ca43968725015727744ec89d30d42181c4b889a70be6223442388cd001a16cc2af89430bea119423386ad0a4636f41e285a2801302ac60e80e1015600342d383d70e420b2c1b383710d761c04382864f1816047c00440ab815603ec73540ab81c200342d383d70e421aec07d8e5313be08b44ec800d13a6250c4d386bb13ba223401a89970d3e0ab42d98e5f0c0e2a6c2f98467027a302c05589cb18aa14b436783dd0cb60a2c28c82df0f5e1f6a09ec00d0b4e023c0e38c23010e1ad421f836a81f715bc00640e181c2275c00687251d49038600687251cd61c3c07040ab94ea23344ec89d312e227744e5852d0d262b4c53083310cb60bac05540e1801a1c941a880e107ae03ec1638367027a017c004413d801a047e35a82a5068d0386070800d0e521c9460583d701f60b1c51740fb87ae003435a834704d6075a070c035001a16cc394872d0e4a2f14466884713b2250c4e9897113ba394c72f860715361a842f9846705d6038435a853508460daa070c9d313b227741988607111a23344e5852d0cb602ae28c8d290fa901661958dd919a630e40a78123143d01460da86b680472cd44dc400d806a008c00682508063309c29a400d804600c4006805100b21af404bc4b9046a1934405801504f9016602c80231f520034018802300b202ac04b80e114f200d4018802300b2025c05580e100a200347cd8b591a461bdc07e80a307ba00d442e889d125636d44ab81790a6a108c42c80b701f61a7c5f085e517d22e547548141036623d40ce86ed01ce3dcc48840fb8c0e14d4211885d1032174c5f38ebd031624442f5820319950386028800d014600d47cd8b590ba6250c44983fb01fa13ec070869f17d203ea070c9c113ba053c3038943108e233475e80e11bb503ee5ac89c113ba053c3038943108e23343548489044e039c076854711de17e40da8a43033a104470540e193ba181c75e89c1029e250c4ad888d119a0f1c5b38577044d02ae018809700b2008c7d4803516b20144051855f1f3602ac37b8b59128a24ac19885350846179466c85eb0c9e255c303835a815727044b8895b128613ec0554097806a016401180310c6600342af809701c20f5474883fa81c3008c02c8fa9006a016402880310abe00343198023012e03f45ac80e107ba03ec37b8035004601644f08b5900a2028c01886330abe27744a1811b113e229c255411b8d52357a07dc95b01f614da07ec72b1df503ee4a886011746255c0b1824481c300d47cd40979f522d647cd80e1097e3e6c04b80ab0662123a055ca75091e00cc0a78123077a2e3c7928d77063a087c10e89f901e21dfc0558c9a81c324dc4db86010235025e4a7881910ba22744ad892b1b6a25440bc86010a6e14d421a8d4b029e038404b83c313f21d7c50e83f719c2355c2b340e19ef2340a04bc819113a256c49589510662066c29b405980a200c401180590d7a08fc25c86410ac5016602c8023129600c40288933012e28444b080a30582170448c81db19e1025e0118059001a380401a8987006201441f5899d0146025c1dd83d51a9a3a743eb8473146e25d41598568812f01644ce80510062008c4cd8933006a) (ReplayFast.packedGroup 6 0x1ee442780c716f21654390852315c903e607c806083a71c8c35987211952031a0e4c069055d06ce0048b5e82db00d42dc406982da213c0088013001e00e401e80091166310403485fd0332050417a825d069e0722034c08100d206cc7218c41001222cc0b6884f039222dc0098011001e00e4075834f024a15540e6c0b70fd501a60d98e43007a310400488b302da213c3a180130022003c3ef80390f72074c60a802b069e32ec1958069016e0c240ed8e01018e09545bc8b6114ba0fe4201846514862b9439040698026004400781b31c8600ac65d81bb116e31040b6884f0e861f7c3dc802f039a1fdc39d806910ae18a470080590236006a0e9cc41001222cc0e3884e839b310400488b302da213c3138069039330540e3cd7d1c0101a645b8c41001222cc0b6884f07ba1d0c0098011001e1f7c3dc802f00d206ec39d82f510ae380400d859505d906ce00488b302da068e427819b812238020ccc7430c0e02020b6c0091166004c008800f0dea1be442481e90315059652e860708be22ea08fc57f01ca022404280870896380400d884f0fbe1ee401785751572161c45982851eb61a445a485950bfa17b404085550e86076c1028c15197616e475c85b70346145408f8b7918562b842328dae82c31bd4449415b8b6e16e462189f90a2a1dfc3e8815b02ab12a42b0415180d609cc6e5414d8cfe33120a5ca430bf1051e1d486851a71051626d83151766150c2c5412b80be05dc2f684db083a3a840384121801222c208ec5950233002449a4113828a25aa088c965126e238c5d6894e821f301c4cc40ff8cc2368a07cc683155d03963428b6e8147104c234409d8bb21b3c6d9828b045e3812046cd271351018638683a1155d00ee02f8dee80570184015803b069e2ac408c83a9023a0ea41a782490e4e103a01dc02b0752028c0308555069e012c01d82ef05d201c404e80d1023202342e180f90e4e0f54204403b80560d3c5588d9903ea0d3c025825d00560ea40308119007608aa015c0610146155c015834f01ca02dc5e7819f036a002467e810f01fe3d840aa410f934e2aac4da40ff8dea29cc56540f98876004c23680f881cb01842aa80e50a6e265a072c537048e3bb2051c02b069e03640dd8bce80d30d3c025806904b901860048061005603ac0cf804b069e04ac06e80b71566028c67e85b90a6e261c4c4854716f1031e00485b080c30394015804b069e04ac06880dd00c202342e180eb036a11b400983d3005603ac025834f0256034406e8061011a170c0da846d00260ba41d48727018d0396025834f005604ac06880dd00c202342e183a90242039403840e389be162a030c34f01b206ec26c402b80c200ac06e854509b61bb2015c00900c2039c1a7804b0056354c0cf81c1021e2ac4051ccfd022633f405189a7015f1bd44cc40a38a9a115c29a8bbf0b7d00ae015806101ce0d3c02581b50332136405b80d9015e121c5fb8537130e091c4c580a301fd02be0cb811101c602bc090c43b0241038e0cb81110c4e038c090c4d70935044e4c380ff96c22622071c019158502360fa83a901c500ae030834f009600ac04681b518662b0407f8019112103fe030834f005606d426c80d9009602346a3825b03fe135c038402b8056034407f41119bf61b7403840f98a3a1272030c111069e0c44004804b069e03e4089855701ce0dc41d48393028e048417a872b156a202453e83d500c1051e004862902432e8c4d389c116c226d207cc627186502761a78ab08077023c04582e904ba0184202402b80960d3c188809d04ba0ffc09282e91a5e2ac43768393062607d417a83f3080200ec45b80ff002e0484280802a8077278407c8199007600243908e190d3e115c5ee8692813b0d3c18981f5013904f600485b10e4102761a78311074a0e4c04e83a7156208ac16788411cd504861a7812106220e941c98ab11a5e012c17a82e907fe003c56084d90a3a155c24e82b309ba3714735412181f206d45e7411f867e34d207dc44b17e502ae38680978b062e7204ac2230f321e7457f807d0b3611842a4403582fe05f418e402983da282a006c34d1b75002600685a70012025c01480fb13be00d475b4043865e23b201ac029001217141b24029801200342d38097001204f4014800d0b4e03ec01a8095008602ac35980fd1f560542055c00d0b4e03ec0218095028228b476d404393ba0fec07e4035801204f40148035001a169c02180a31db61acc35a8679111e1ba201ac00d0b4e002409e803501f6010c05180290b66157c4ee88cd111a274c4ad89a712e2250c28286b306621c8474e8e0308e6272c5d68b13185a180447780f3043e298451185a31d95010e07d800d00861acc5ad86b48053002409e80290dee00342d3855f006a1b0c0a380a301f6047c04a80291292206442e889d1296254c49586071b6a05e41ea81b91f561ad434f82851d7a2f9c09080ab0646177c177840c815702ac0c741219aea14d45d184230ae21792014c00d0b4e04840a380fb006a265c4e9895b134e25c44a183fb0e421a7c35f856d112605e40dc86b502960c8c014414b850a181c5f38ebd111a211c46680ab031e32044948dfb08160bbc51d890c824303ec0a383dd001a00d409041478d8603ec00680430ada194a09ec009001a169c09e8097811e1af404b84b90d7a))) (q (ReplayFast.packedGroup 6 0x223414681c9121a05d40948323128603cc10b85fb06361bf45f0428d851a05d46fe428d930a117c28f890c801f19ec4d3800f0aae0a32007cb95037a19ec4d382c10586152c2c9872d17ee148402f800f08110b0e191834f12862d5c48642c1934e0a365b58984824f06f40ac864f10e225c44ee8943134e274c3038a5d132e16cc08088cd111a211c19882b702661aa43b1875f0e9e1e1c0d88127091229740788547029600142fc831907d20fb41468c9a824f0cc44e98607132e04044d388cd108e152c56c8ecb0a92039c023855708ae148c59b890d0096344c5868126856f16841fe42b3936a27042ca89a6855f267c30588fc8543182c5c14299881e0a84204403982ea2ae42ba80d7053200e214ac59505290ab63e2846a85430b0c6ff429f93ba1bd414ac00913610a2e6ee82878b122d42141c3d108110a0606e8d5a823b24dc08e893284fb306c13e89d884ff2ae43488c8884fb1be44da42778d7a1afc00d4275936e26ec32889bc816b02d4042426f87aa102a135cdf112aa1bf44d74167873e11641b680b102ce00e2134c1c10e6a103a0fdc4df00be07ea132caaf07562cb20a2caf108de0512071c0e30e19089e1d882268307002461b40d981b2060a12fc27712b9047e04b8725023d097600487250b15047e08f870c84b71a4464f424b8b52092a0cac62103290946204840f05860be2125c5ab0035091640f84ff0c8d090e2ff86a71d5e1b3211fcaff0856287211ac629033508ce32384ff0c9502762ff8a290cc60272118c73d138d089e5d3870c844b0f641eb801a840f145c2e441fb86d2106c0b5807083e709ec1b641d99b4e03746fd84470a89003e1ea83d3001d037e06f89aa83af262437a899683a71bf44a441cd80e2162c1778f5481bf184c4d84087935626bc6d689b0810b021404340898692037c6fd8f74810f0224043801a839307042ab80ea838f1ccc1d6840883671bf40048998834726343098992833709044074199852e0be20c5c6fd02c700244b141618c4e2a1a0a0c061023f161434740ab8cf6179426d8aa6810316145a8407f9c56264a035c39f065201ac037858a807b137c3864039873e379469f402f873e1c34531868f0d2205ac5d981fd0651006e007808080270c241828163052a0e3a008c3050bb2176c1848163052a36aa007c009116605840098011001e00f43fb8743005e3c4c307801b19760cf40f58c01060a193c1b8870d0e4e310403f8217180a0f7c11b401b8e86004c008800f007a1fdc0178f130c1e170c03f801b0c9e1a042ec818b03b61c7c0a08bb31455006e00d8038807f1c940554039805e3c4c00780130022170c03f8c4110d61fcc1cf84591676073200dc0130022003c01e87f7005e3c4c3a185c300fe0024307803f0072076c6f48209196a176403783af084612f4588870d003618b43928651109e14bc0c5849d0c92390c34f8194807b00bc78987430c1e004c008800f007a215c0d98849023e310419982170a6e02dc0cc85c3073e116403f81db046e0b745b2814083330044009800f007a215c00488b3005e14d421181b310921be40c5867b02b617b425e806f040d056e33d8cd4823f00244598013001e00440e440698d52056a01ec19b005e3c4c0098011001e00f403f8c4110d61fcc0348ac7031637cc6ef814080d3004c0078011023e390c00488b30e4a068a01ec013001e00440178f130e86289c57d801b19da062a017c0811c0231040e38743033201a403f8c05043a087c7b980130022003c01e85d1005e215c00488b30fbe1ee42e580f10b1e2de437a86f9109e21240c58725158d071e0088013001e00bc42b803d0ba232ec1018c41188e02047008c1501da2dac5338e42807b00f40cdc1b3112500f6008800f002600bc42b800911662ae42bf884f007a32ec0ff8c47182a071c620403d8022004c00780091166072401e80130022003c004802f10ae16240a98ab90e260ada01ec03d00260044007802f10ae162400488b316a2074a01ec0130022003c034807f0e860cec17f802f10ae15fc2c4884f0336174c0cc8039116e00f41b8820b102e0c1c5e48259016e305439d862a83370044009800f005e215c2e98009116600e401e87231bd629b41058ab90afe0a8442782590c5202040cd8e4283a71be40c5402f8026004400788510026003c008802f0fe6002437e88b2805f004c0e98cbb005e00244598011001e14dc05b86f510920e7c73b8c15165e38020e9c06900fe00bc0cc80110026003c3ef87b90102323c602821f1c963802017c0130022003c017885083931bf43f9402f83921d0c034807f066206641f382d507d2060429b815f033e02dc0088013001e1f7c01c87b9005e22dc01e831b063a2a940538103182a0204092821d069a32ec60883051936076c27684f104b217f42f941c98e8601a403f8331001222cc29b80b70022004c00781b3109206643ef87b9005e058c0e4831b063a061c0538081043e087464d859f1c0107261b8819900d201fc142837f051a32ec1f68e77182a06b4557884e833338040088013001e06cc424800911660eec034807f0fbe1ee401781c90fe631041e183c50df2062c0408a5d03a6006c0cc81d70e4a213c5bc8b610b2a148c232815b0be9075e008800f0026074c00d81990102310407c80091166004c008800f0fbe) (q (ReplayFast.packedGroup 6 0x14c0198db08297014c0a543ff8066014c6a740958066014c04a401380a6004a1fec0531c090fee0298522831f00cc029818e87f300cc02985a28063014c019803080f700cc03d40598066014c02c43f78066014c2b943f580a6376a07ac05301e9049e02981268253014c09440078066001a1f9c05314350fc601980530a790fae019805316390f6e0298033119d0f26019805319cd0efe02980331f190e36029838c876b014c0198dbe876300cc0298dbc874f00cc0298604874b014c0198c08873b00cc029866c834f00cc02981a6847300cc0298238814300cc050439580a600cc694409f80a6027a1c8c0530b1d0e3e019805319210dee019849086eb00cc0298c9a86df00cc615436b8066014c3bc436580662bfa1b0c0330e810d760198a1486b700cc02989f886af00cc029876286ab014c019875e86a700cc029874886a300cc029875880fb00cc029807c8693014c3a3433f80a61d6a02ec05300b90b5e0298756857f014c50e428380a62b82132c03300a62f82128c0531485084e0298a3e82c725940b1896083b3349426882e283770e7c69980e2836b00241d4872705ad06661d4834b03310236015834b0012076404683a904ca0666393834901c61c340dd8250811b0764004802b06960d4404680af065d02c6109821f120902be395800906960e4c53983d105062fbc0da8017002a02c4188408d80120d4c057833f07260f441b38165080a067c2dc808c82cb0afc0cc40af80120acc057800906aa14dc05b8f6102c90d564c4859513150d4e1ac832f865e0cfa1a8c00906960704396833905070e4c14143498e62373c071434191fa187c4d142a38dea0462128c40f05460942132c1c100560d2c3998265053107662aa81d8840332ac1008ab8867f256c37a894c8673054c197cbdd0dfa26d2194c6f50be626b2193c3d906ce0da409f81fb106a28d4322418383062472192c5fd0bca27820fdc27b04e6034c09f84b100e104862688644813318a46a1401f80a6007c674804880a7014c4644077801216140e640758c0e2e7a039c2f500e5014e02981210dfa2272039c34f101101861cc81fb0e19015e3138d8280ab036c038405380ee01d4039805700a601540908009115a0cdc04c832500c21bd446640618e4a0182192c8b50b2a3bc204dc4d107450266327809901360c9445c8327118a181c36943278d0a19cc13e43258c9e026404d86010da61be446286f5118219d446643138e6607ec030425b988e07fc43840938b822fac12d867b0bca2f1c0498ab91d090a6e322864709a20a6c038430b907216e217dc349151d0be61778070858b222442189fa827b102c17c82c5011e022c09e424584c2091217bc43918be11aa178c50f0b2e16da176ca4b0bb50bae1c5870485cb16646b640fb8a1e1a8c07d412b94c602ac578812b0c4e2b12171c019059d0b5e11380e285a723ac4b6893f175a268a168cb950bcd0916122864a8127170433d8bc70bca207c224843f011e024c167419383260052167c6470c9613fc25e42af855e113a14cc3a905320c3a0b1c59502c5081655c83af1572081418a8ab9040a162434785430bd90b2e3318a0a85931aa467c4281869a0a02163c73505ea14ac5bd426f84961c820dcc1b904dd0b0e2db85b909922bf2160c6a70d8a13ac67342a582f604e2146c5370a6a323c6a8403b80760a1a135c9470122252a0a9c16502a606f6004826a82cb256c0048bdc82a72564392800902a62abc2c1816512a2298c0de829b054a1af4325812b097905962bf89490e4a07a40e48957128a201c488892b064a206444e885d02ca31fc04081bd06e21a7c35f86bd101a0c1c4a98db503ca03042f98f8d1ade05e407f875f08c628520a9c1e90e4a193c33d895112b2059449581530cea255c4a285d7141620d40ac889d10ba201c48881ed12a6252c12185cb1812131c366869f037b00245ee81bd12b5072635981bd8b0a2abc7b1808082cb18044a94153866207a44a241498cea1a143468a4e8053198c01441438bb2175c0f2823e8267294c21c40e197a60382094ce1b1b71027602d809c824f17fc6fc411b8c263de207dc61319fd035e2ff811a810b035c04240db82860212069c1490109033e067808481a3034c04240b181a20212052c0b1010901a60528084802f005c0a94015802a054a02fc6f913a9003e034867b134e277c00788ef001226d433989dd13a6181c5ca864f14ba250c19a8b2f01da164c2d0854d01b625c439680fb0b02017a07dc69f0e420eec51c405f8bf6243402f81751c3a0bda06dc8ef01da22340ac8581063e265c2f8813280d319ec00482b3134e003c4778b2f1285003e33d89a70ce627744ef89d3001226d45ca800f13820acc093806907ba06ec07d89a713a623344238b7914ba2d84765846501ce290c06d40fb93822334446884705da265a06dc60701b615540e188210252243402083230bf608ec36485b680d3049c33d89df001e002415989c10ce626d44d389dd13a6181c466888d108e2e540ac864f0c6625c45bc8a5d16c23b2c09184651b7e01a42aa80fa80d327044da8b7908ca2974466888d132e01a409941278cf6250a007c67b134e00244da89d313be19cc33f8b95024e003c0de85530aae250c4cb89dd134e274c4c288cd108e36440b241bd81ce0f740de89dd119a) (ReplayFast.packedGroup 6 0x1b4a047c8e1188e23fa046c9b30c26197c4d685d90486375c6e68331011e2e0c36982db1aae34ec00f83df123607bc046831d0f1a23840748354811f26cc309865f135a17641218dd71b9a0cc441584c71aae352c69d838707fa0afc51883c506b502360ed83dd06e202344c4825b1675007e4d986070bb2076c00f838312360e141c389a913660dc44158dcd0486023c4c48b75086a02342168537057e238405d874d06b60d140d38f76811f20ac1878315064602dc06e88e1035a042404780e91269023e1b785be803f26cc4b1801f123620040ed808f159602e647089b312c624d419a82fb11fe02ce0878b56811f076c1b8808d05c6262200fc9b30c0e17644b1837d129a0f444d989a9023626246b388ff07120e2c1b8860710560c040f283031b9a090c05c86a1135e2f6c08186d3160e131c1b78977003e0a0c16b81790f2e1efc04784370822104c05980db014a17e439d822111c203a408541039ace0b7c36487a70f520d540a1808f026202b40be81870b7502e63678ce507e502560e486d10be6138c1ad402785ba0b644d9860703b620ac01380a7017a02e45b588e1012a25da054c0571355025616e88ff05aa26cc303882b0bea17cc10684670482189c4d58935006a0e541f580ff1cea1b32013cebd0bea17cc0e5839106ca172c013400b80160ef449a400b93662b8c0ed86f7136a0cec1b9830700160d6460883e907ce314c47f82d90df606f404a89ab0b8219ec57885fd0c4e26b44bb80a9048a0d7a054c15f02f602a409d87830efe0d441648a64812b057c1b989b310560794309809505120d7c0bd80a902761e043c1877d06c20d2407f842b0bad02564d98613067620ac3d287a30f3e0cfc07f85d708560d840538b131269002e4d8837306b226cc19d82e1126a0ef404a803515c60c1c5c78b1318220f9c005822f014e040c11a42e195da24d20e4c6d10d9e0a4c26482be8003000405e81f106de184c07f86cc812b25341b989b306761b0c04a81c9126a26b44d483bd006a020c754859b1822118c1f341c9929a1bdc4da872f03921bec4d74095929a1bdc4da809513521cbc0e481bc812b02544a6423581ee0b843d5877a812b26cc1b982ff126a0ef419883dd105626641e08ae3060e2e3c1f381db196208340e5822f00160b5447f8095046a106a15ac4ab17b90a4629a84cb1a75023608082ff052226cc415865f0c2613544bb8c39126a02342628963070e0a0c15f87e70e9a011c26b8ba917062cdc37984e7056a085c35844d798720a441a4877107fa00040658536871b0e3448d83030a6d0e364b1829109aa25dc41582ff011a23840628c390dee0e3226ac65f15b626ca262c9b306560cd4198891b11c2258c0468adb12ed06e61018b0882cb0f443968bb7072635fc13c816504de06e435e801a897f06242a5415582aa1bfa25ec3cb06a21ed2151c0091a1d038e03e8e14805b002449a8d0d005a154c2aa80e2805b0a8c0048933126e235449a81bb15f600b449642a3801224d415189430e4a03e425dc6fd125506ee37a894281c70474791409b9622026c6ac406b873e038c0dd8bb302d60754035402f801200bc1cf8b1101c61c2c0dd8bb3069a37a225cc2bf0dea20aa259c2c906b61b342718328806b0f1401a83e8895f1b1c164817f87ce05fc1f744ab8e02306c39486b3091d12a656e8988893f01f43d6434f869e2ed224bc4c5155d12563008d8f14fe1762249c0a706390576054815d027112460698368840f081c4ba4295852a26f2206c0c101921032028c3d500a10c5e5c386c515b503be6eb8dcd0db210dc07787ba85c70d2c18b4281857e0f220abc587157215d41d181570fd109c62c38ab90aea09c417140d980960d3406c8280891f09f4236848d9ef609ba245c2c91a59122658f891a88db1c0413e8bdd07b20f5c00d86bd09c21bd449a83d112c60eec41586f30e2626cc4d6899906623aa447f84891356122c14f846d03ae0c7418d8c3b1aee03c4079821d043e0dd2245c6730c4a191427986e688db1bd4379882b07762f741e88963126a0f641eb801b09c226cc4d68999091226ac75488ff06620c7418d8c3b021e03cc10e821f08da0d6c48d878f070607c418244898662180418e831b076203c4079821f1d7a0d6c1a9878f0fde1abc32f8a0b1876307c0a18c44811f2fe41b48bdc8117023c04580c6890b1214243c00913661be44eb44858e4e2d440b5848307a20da2241c95900121bf44d9444d8e4e201a04bc09716a1022657a844d011101ee6c7807a88e70cfc3f1867087ef06ac0d283f68403189c2c4868f040111c61a68e1685570aac55c4295852a268a237c0dd1ced11b606e8b9088c701f43d682e088c32f1c2f6445b8c4632aa22ac1a507d503be1aa80ef06b9114e48d8d3f129911464eb8923065624f2109c20d04263dc40344447937e26942ca80091365094e618890b04a62502030c72707a2018221ecbe7072217ca20fc9ad08372b644bb41118222266a103c20711bd103e2c38ab9075a1a44386440d86ba0a0a205c35505050b162f78c450bb5014e02982c48583014c61e403380a600cc16042c38066014c161428d80a600cc14642c98066014c164414380a600cc0a1409d80a6027207fc05301fd101601980531c4908fe0298033047d079e029803303cd004602980108807))))) (q (q (q (ReplayFast.packedGroup 6 0x26ac4d6899901522bec4b189b30c02298439189b1004e26a4415870f0c8e372c49a864f02b20ef409183b51bae125421583a481d309ec69f40b981522bec4b1800b129a1c3c55f40a9851600ec4a680a912350206040832f0cf609c2054c00b12c62bec121408184f62f6c78f8169172a076203bc9b306620cd4199832b12c6238447f891b075207d4171402781d2246c05489b5004e047c4d5402780ee26cc01380b90c2619845854077835226cc013899900ee258c05c86c30216037c4d580e9015226d404085b3105635dc55785350a6e0a1421682bf05ae1e243b7814d11fe0b741f687690176041c0d3823c829b009c4cc8537016e02a44da80e912362abc2c1807712c605340ff8e97126a301c589894c835326cc013807712c602a44da80e912360d0c1a288ff11c205365578537075e02dc238410b81d2246c054811f136903a649a8027136601dc4b180b913320cec07480811e6e03c46bb80a9136a1b0c392810b1356037c33083be81d3009c4d9807712c602e44cc833b0102304479b80f10a52172c6bb80a9136a1b0c2d9882b057e1e240d883ed1d820fac65187250216037c21e89ac81530204013807712c602e429985b3105603646bb8c3b126a02a448d8f37052212a470482351f0d02a605489b3004e02e406c807712c624d404080e911fe0b74631853706e202dc18a814b83b608dc10b89ac81d3009c05c80d900ee258c4cc893503d626ac04081b9069a030e51c88e0815326cc06180b8810302e403b8963015226d404081eb1355020605c89b30102030e30389ac8103266403b8963014202041e189348143061425f4081817201dc05489b5004e258c4158535135a0204327870509660e140744081815226d405c808100ee26cc4b18027014214d421180c3123626b42f681db040623fc16e8237042e24d2061cd3b1b2e31d2054c7250101028606c8725136902064d9807712c602041988934810301dc4b180a1136a020455783a1075e030a018c0310a6d020605089b507762abc3868081053a26bc1b38df0814301dc4b1899901520dc41c3838506ee0e0c1ef894d12361c0401380b907761b0c29a86f30a6e108c4d780b717b60da41b380550142123c34f863f064a1b3a050c423017220ac327865f0cca26ac15f82d70f7e17942f686450bfa3b3c0ed869f11fe08dc368823d0572028423c813281531c04013807712c602e44cc86c30b6620ac37989af0a6a2f743828423091e193c34f8277064a24d44d685f302f20f0c2fa8a6107f20fea013c221136a07dc4cc89ad136602a44bb807712c606a448d8221136a0e0c4c4814d0c3a24d401a8c03101a16cc415814b01060fe428686a7004e1b42110c57f131106a64c481a9135615fc4da81f700ee258c4da81eb811a24d20d4c989023e0ce413e81a90b022e520d4c9890afa21c42c081a9088a07320a6c07712c626cc19d81ea817301dc4b189b103ee02e44da40a9931226b4054822f136102a603b8963126a02a44cc814d129a002c5d6886b0442246a0a6c69f0d4226bc03b89630afe21c44da814d011a26aa120ca9f04e621c2054c9b30c0e28ec47f807712c615442bf89b5011a02a2117c57f048107de15a89b08297338c22f85f30a9e1a9c0a541eb845e246a0a4c8ff1d5226b2085c07712c6047c0a080c39236002c4a640b9995225340058a9d123501de05c891b1366042c03b81eb135626cc05c891b029226c44d6872d0d3e24d406b85fb018626d40fb8277048b01840de41f783d207da061c8ff13663a8c303869f07ba20ac32f8d0518361b3c5c084c70d7a1afc16a83f30036014406188e083d726cc0a489b1135a181c03b869f07ba20ac42f89b50dee266449a8ebd03d61af435f801b02f20ca42fa8467043e12f41fa41eb90be09f20e6ce2f059d05260e681490481073612081cd12ee0b1c47f852b0e6a2abc17986f10bfa26b403b869f147624d20e6c0b9123626cc12289ab0c320ad44da81cd11fe07ac2bf8a511311073612282b5136a26ac05c891b0afe07344c48ae711c1091615a824483f7015432241c78e6a1c841e7826e80ef01dc0e389b5062606f40e381e91369071e60d80770e5a09bc7bd8aca80ab09e413981fb003612b46bd8054837f1ccc1d681c7080e06fc17c41cd8e6615fc2c28aaf0b060eac0e6407787a20f541e98935129a006c12181e9135e26b414489b11be623fc3968999126a0eec05c891b0afe2abc2c18529075601dc47042898a4a125a122c85f1369090e37b89b484830ad44da40b9817226c415a824082cb26cc30789ac81731b0c12080b913562f740b28c1a817309041ee89ad0fe2076c5ee8d1f017109064da81e90e66090452c8aaf02cf0a740b381bc848326d442f873303d229641538a4e846b0d243c5422f93660d0c1a2822191c2096c47f41c9964217b206cc9b301b223fc199893482f702dc09dc5371311036609d89b301b226ac49a833112c62edc5ee40d993660364198811881b303644c4896302f6131408c417b82760c8c32f89b105ea2f741c983d10e56101a06cc13b13661c0449a8331066a258c4708f0d065d00ae015855501b104ee48d89b302170cac49a41098d0a2c4426d83a2820703c41c8408d93660cc441586130cbe26b4046821d1bae17645f381e306360f141648d5701d30e1c1ef82bf098e) (ReplayFast.packedGroup 6 0x306c4d980470112183c30080af11fd022602386c3126a266401389a9136603640028963024626b4041801d12361bcc60d8a6106aa01f43c687bb0fda1abc2fd8be70be617d475e8a9911fe2a5c4d58d4b013607bc16285d9011210da023c0b30e0224d44cc8027135226cc06c800512c6048c4d6808308da007448d882b13621cdc303808d0e4229844d5859306aa2ce439e841f0a920fec3a588e1008e003459b88fe816724d44cc8027135226cc06c800512c6048c4d6801d1236306c415869f0d6617ec4d888ff0c0e02345238c7917ce3af454c89ab031e25dc101862702b20b42058c2bf1b0102be54b89aa81370d543ea835b000a258c01389a9146e352c61c830b035612e204ac6070d4e31c200ec9b301b2009c4d4800512c60e0c18286f3105634ec149801d012a25dc04d80af126a00d44d6860d01060d4403e87dd0fda169454c86af0cca00ca057c01d000a258c01389a901b234ec04a897701360e0c182829310560b0c4d680831269026e01389a90a1616dc2cd8998803b00144b1838301b226cc01389a9060a34ec1498c1b0dee20ac34f86b304ee26b44d881790cbe181c3328d6f065217d400e80cd06aa0d443c682830f6a07c43a882170799025600289630706036401389a9060a34ec149864f060e2f74415809501360eec1ec8e090ea20f9c5e48935116606945528c050926138400e837501530d54628409b9332306c5ee800512c6009c4d480d91a76193c2c682ff0c8e191402a8383060a0a4c0ed87011056361469889ad126a056404180990b26166c39083550e6e0a0c14886691312116c4d540998b6e152427182c2812b306c6b58bdc811f21ac4d6408b8c3e08f2017c723005d022632784c30cd219844da89b1173a2c42040c1a501420fa2032c00512c6009c4d480b701ba019447040738db210da02bc36704e62ae2022c6b30cea026a002c005135900ee1f98094800b00144da8061000a26d401389a9136600ec4d58601008a015c4c48afb135e289c4d885170a25015e01d89ab146e011601d89ab1366020448d8027135220ac02289891332015c49a80d700b1015e00289b51366020448d894d007626ac01389a9008a262439389991be226bc4bb882b1362046433a86b30656016404c83c701620c6a022cdf1135e001457d89b4807700144da87271be226bc33d8a63075a134426d8460803f1c9c20740059596009c06c8005136226641e8801f13121c04040891b135220ac13e803b01fa1acc08c859301162cbc091841f0b6e15242a58a9f0456238403984e308ca03c413088ff07ea05941088a3b057a0e4200fc0051362009c06c87010102246c1ee89a91056334c00f827d15ba14dc08c83d101fa0e744cc8593060a048c2dc83890581007e01389a9000a26c4380827d0a6a0f4407e85930db1001601389b30102246c1ee89a90c0e007c4c48cd3000a145463c85b70b7e1a9c354818115ba0dea002c9b30102246c303801f131208a406c86f319a60d644158005067e23fc3d280450a6e14d4181820f04ce08442068413161e24d2022c82b1366009c4d486070452036466982bf191e14d438283050092079c2098328800b26cc040891b01b2009c4d4801f13121bcc4d7811b13560f4429a853715ba08b4669860707ba20ac16b874f0f220114002840d03e21044209830506520dc41b483670d3e2f6c02a80db172a1912002c2d70f7e0afc002821b08720fcc6e1818d07922c1a024c6a70791007e040891b1366181c0138089045a023c05486a90d4e0f744d480af07121c0c00f89ab0092145436985bf0b6e0b7c0c0849e809308b44d98607004e03644d4882b05ae0afc1f9874f09662c1c0248977021a015c2aa88e0803f009c00f40af8102246c04780a90e0a1a9c01389a91056199433382808153009c06c89a905d60e2c36280b2811f022411689b30102246c06c80270c0e0f744d4808f18f202bc05482eb07161b2c059c30702be16fa057c389175d02a64d9860710560fcc15885f4811f26cc303802713521b3c0c6864f0cbe25dc0b089aa81130d6447f8935136603641ee821706360c7c0c282650bf5020605489b501b226b4074808f1e1a020447f80b31269020604780af136203a44d680a9136a02044d7808901720bea047c0af136203a41ac89ad015226d44d980d9126a0f7401389a91312030c4d58bb711fe085c4cc808f0bf6301c0918265064102be0748935010226bc1e8899901fa02bc2c98b2f11c103a6054832e803f007c5c040c38cbe1fc41c687048173076c3f889aa8153020422689ae810318cc13e83a9136602a401386330102021c0ed8727036a1c340b38ab88103009c3198081037902a649a80a9136a0ea401389990e4e00f40a3870d040a162c348817502e2387414c813d03320c8c1dd80c2815318cc60d408f87260d2c786817b062102063988a2700d501de2c481568077020457d896300ee023c4a6800b12361c4c01d408f8e260a2a040c077135a26d406c89b307760cbc1e8893512c63aa418d88ff041a3dc40ed81f5091101de4d98081135626b43008077136a00644158999126a023c55f869f04ee1acc2fa85f31d7a05e44d884671096084a047c32f00ef26b457d89630172246c4cc80e9129a01dc05481d5126a21ac5d6808e80ef01dc49a40a98172246c074894d0102)) (q (ReplayFast.packedGroup 6 0x2402386450136133c197841d039a207c2708423000a1bd44d3807d12e2277c4a18647010201542528847077602bc4e985e71d52243431383b11492106204dc009008e1914197864704f2026c1ec801b095a12dc0e6807d010201542f680af8776001437a897113be250c19889d31d522434101831d1cf2039c04fc0cf0169026e00480050dea01f44b889df065e250c19880470c8e0204322805513a617b41b481db06e220344948d1104060c34258890d197202d203ec009000a1bd419780470c8a191c0408055128629cc49483d113be0da41b88de3101a133c50c40478012001437a800f0012001437a864f008e250c03e832f153e09cc5a5408f83b6269c4e589df108e03cc07688ef06322e5c36d846508be040c1d381e5121a24a4025834d04a901f600480050dea277c7dc829f13960204197863307760f5c1ec83d1003625c427083311416021c0e58d71063a269c079808d00fa100c3ce8ba9044502364ef8ea9121a0cc418e80e7141629fc6b885d7010e211c51c83b101e602344778411085a10ac1aa8985132e0e943c680d1188a070c1c08d16811b375c21383f4808f002400286f512861b0c4e589df0c66274c023808d0666085c5cb8e2109de0af435787ed063e061403e408d8012001437a89df15221b0c1978633121a02344b883c3078a023c5cb8e2109de025635783530fdd023e004832f0776025443a80050dea0c645b089a6808f002400286f513be274c3008943152205643278847065e3aa4486808d12e20cc4043821f043a17642eb831d14fe023c1eb83d9003613844d380f301e2011a047c009065e025400286f5134e0acc529808e812b1ca4246408f908e269c5308250811b1cac1e8839705ea071c7b4408786620c6a040c009000a1bd44ef832f149a163455f894309a60eec1e88971066202040f983711a2224a440681db15523dc2040c009065e2afc004816b032501d6004800480d706ac22a404d83aa0132032c9611afa2362024c5b70b72145c12f4047847e0d6a01bc99d16e625ea013c177077100760ed8af080170cec23b4005800a258c4d980471236002c4a68027136200744da89991bc2262402289af006e26ac19d882b126a172c1f889ac804f00dc4d58047123626cc0028963004e26a4005882b0052184c0328b030ca2282c0f2806b0092021c046828301f601d4040408d9366009c4d486d91605021e0028963004e33844d440818f3e1f3c131855d0c7501260248037135626cc309800512c6011c48d80650ca236740358a0b03ca2c0c014800b06b61e843e88263094e18ec03ac6a1135901ae3528e9e80cb00dc4d589b30c260074023891b000a258c19d80271352002c41587650ece26b403280ff07021d440d58d6f07de12bc36585f3013e16ea032c9ad1366009c4d4800512c6011c48d801d006e26ac00587671b9a02541ad81a50b720126023891b000a258c0c381891e6e24d201bc00512c6011c48d800b129a00744da80370c6601143b28767136226b400e89b50cf6009c4d4806511fe012428b897702c2189c6b18988809326cc3038027135200144b180490b6e16fc16c81a506b60b246c940499366181c01389a90da601243684065808e246c00289631366009c4d4833b10560b3403283810506145415080491a59019616e86071ade0fbc0bf81ab06de122a01bc01d136a011c48d800512c626cc01389a90016253419d882b135e26b401b88ff059a183c64c8065136237845b2898906e2334c4cc8305191e053c04081dd06e901966f98934806f26bc4d68065003a26d4023891b000a258c4d9800b129a0cec03589b10c0e00da035cb65021218941b88bd8806f26bc4d68047123626cc0028963004e26a44158b4d0d42285c01b806b1312021c04686550a2a01d2046ccd3191e0a0c1ae84130a69021e10e893480d71a8400e89b5169a009c4d4800512c620ac10089770a2e11741fb85be80cb00744da8047123626cc0028963004e26a4005882b0c9e1a3c34281591362181c5a686a1012a01d450b80370a2a0a0c3cf87cf039e105c31d4047803a26d400289631366019404388ff0686011c4d882dd0c3e24d4035814b08b101ae04388ff126a00144b1808f1299011e023801d136a009c391880700d606f2043c047131224d4043808d0a69021e03289b3004e011c00e89b505fe00144b183bb077a0f0c1e28453129a0e7c22c81db0406026c043872300d5026e4a6801d136a18cc19382790ece22cc270835a811b26cc0238989000a258c01389a9126a0cc4032801d136a20ac18e80e7011a0dc41cf8b9d006a0fa41f381bd1be2130c0cf81ad0356201c4708723069a2f3c09289b112ee010416d83eb0866145c30e847f08e6128a046c935136600144b18331063a019473b810e80cb02dc03240898a2e01d2032c13b008f26cc0028963008e03744708345021e0192023c01d136a08144d589b31c1e26c402389af037a19446d48458808f00744da8ab91366011c4a6845917da07fc1dd81491269011e319800512c6266402388e1175a24d2023c9b3004e26a40028963003a26d47078d85040a037c4d88ab9050a161c5ce89ab105611c447f8343008e108c2a2855512ee10c439e8195189a166c01985d5192a100a023c01d136a383c2c38b9d1366081406f82ed135500764d6801d1236) (q (ReplayFast.packedGroup 6 0x4845ce40099bea2504021896e8007260c4d2844715b22742000c001001209f2000c0030012001437a8047065e09dc1ec80011396003c4e9869f13be250c01d801906d20d9c09f827300e2110c2f682030bf6243200cc009000a1bd400180011396006421184450165006600480050dea250c00089cb001e17b400480050dea24a40018019008e0cbc13b83d916d2076c00480050dea269c4ef832b008e09dc00089cb001e274c359829f0c0e05e434f8847061217cc0138a49018205844cb403b80120cbc00286f5128602ec01d83710006002400286f5008e00044e589d313be1acc14f86070d3e015421f8aa080ab002400286f5125200044e5800f19b900ee0018009000a1bd419780470002272c4e989df0d660a7c303869f1a22110c2588a090be5009e2fa85f317ce087c1c8400380120cbc023827707b2000c78f806906d2001437a89d313be1acc14f860702f21a7c42389a7128602ec01380e70be62f9c68c8390804f002419780050dea011c13b83d900060da44a180bb06e23c7c00089cb001e02d405b83071252021418681c903ad000e004832f000a1bd4023827707b200044e5800f0d7a034c5ed8d2506e2207c2f6894303b607f405d83051251000600480050dea011c4e989df0d660a7c303832f04ee05e434f88470002193c4a18027134e02bc03e800308ce17642fa81db0425009e004832f008e09dc1ec80010c7e0d9c35985d31eae0aa4038863d0186023a000c009065e011c13b83d900022f6c24880010012011c061832f04ee0f641b382730c860272000c009008e1acc2e980c300aa18b411680050dea274c4ef829f065e09dc0bc869f108e1bf41b880c7013e000407380b90822388410e821f063a009c1ee8de307260f2c26189290f6600ec1b240278012011c359832f04ee064432182730ba618ac0408d11004d020605c80c3010100060618055013e002402386b30ba618ac23a80050dea274c4ef829f0c0e09dc0bc869f108e0cbc4d380bd12e238842f9821d043e040c233843d06aa00044948d1109862d8405640018f1a031c00480470d660a7c00286f513be027c4e9869f1c42087c1b885d30c5a08b4315827702f2211c197875300160c1c066800110e902f600480050dea011c063809f06e21acc2e9862d045a0a7c4e9827702f21a7c4ef8847065e0f746f18393098624a4057803b8c0e3884183880d043e02f40f6803a815b087c10e809b0206119c232835306aa1f0c3ed878d0a321b3414780ff058a04dc21b80bf0159033605b8d15018223bc4cb81b70385031e004832f000a1bd44a180bb8176277a061c009008e001437a89d313be1acc14f86070d3e115c34940bb86620cac4b883931251015602a8009065e001437a804713a61af413b869f13be027c061813101a604fc69281cd103e13344d380af00fa03c45248499093a17ec486804b015a23bc65880bb056615444cb40c380120cbc023827707b23c7c03480af8012001437a804713a6277c359829f0c0e09dc0bc869f108e02ba05cc009065e001437a804713a6277c359829f0c0e09dc0bc869f108e064413d8069013e02be4d3809b81ae10f202ac009065e01543258cef013a0d8c04f809b0012001437a89df008e274c34f86b3065e01542fd890d0d7e006411585d3015e205c05c8d1110ce066c12b8259022a3c2a05cc4210012108c22080b38a6a075a057ce271bc5026e2088009065e011c13b83d9015e06740b7809a815f002400286f5134e011c4e989df0d3e211c2c985491c42119c128854a813f00240dd8004813b0024023832f04ee0f641b4813f013701c4047c009000a1bd44e9807d1492020621d842080fb002400286f5008e274c4ef86b3053e181c34f869280ab0024023832f04ee0f6432183670962011c00c85d30012001437a89d313be1acc14f86070d7e1a7c19783711bc634444b888171252082c19d8e21041a0c143498e9503362922023c009065e0154023808f0c8e09e4125864509fa031c1ec8179000a1bd44d389df10ea09cc25880710102164c03e89cb108e2de42a58b431796250c4e9892906e20e5c4f1830512e207940418102811f011c322800900aa13f456440818012011c040832f011b07ec32340558012001437a832f1286011c04089df0c8e191402a808d06620cac4b88a7312510236004832f008e191c040864500aa026c1b48371000a1bd44ef807d1396274c30089a704f208ac3908943011a02744b88a7301fa1cb42008929053e0acc40680d7011e152a04ec009000a1bd403e89cb01361c8419780470c8e0204322805506d20dc44ef89d30c02269c4a188470c660f7401a8083013a21d4159873716f2298436183fb06a63c64710409d8012001437a809b13a601f44e58721065e250c04180470c8e0204322805506d20dc401a83dd134e023413c822b04c2211c394829f1006027c18f821d0482075c61c854d072211942f88537017e02740c7409f93be272c30089a7108e03c40478319172e07441c8408d800a1bd44ef8601108e0c6c18e821d043e03cc0788103087a2de469387290e5a0a7c4b886a701c2023204dc0470c8e002419780810c8a015413c80050dea250c4ef83bb07b20f4400d8971096e12b419881cd134e0c7451c80e7013e23ba03ec009065e011c32380810c8a015404d84cf197a) (ReplayFast.packedGroup 6 0x1c1c6378b3315721c2448480cf83b62aac2db82730096067c28482ab025a093c25040c78afe001429d80ad1bc200ec03a8163052a02ec2ca85990b2e267437c89a1133e031c06b8932818f184c014882708ea0d541ab87c90186375c05185f30d3e054455c40c381fe1984019875103560e045c58d728177349c03a40ad80ea15fc0568983137e030c4d240ad8afe378403a8d27015a02ec4ae873d12d902ee056857f1bc201d469380bb046225ea05dc0ad000a15fc29d8de101aa2a8c03a8d27007602ec4ba873d134502ee6f080750a662de45b08e3f0e7a25f4232892f0163172c0788073013502b6002857f0a76378406a8aa300ea349c01d8163052a16542cc803712ea002c28b85bf0356267c03582c9057e02163308b1880ef06ac5554065835a369475c80b10b79013e37e8152809332a40de40398dfa251200bc0750b2a255c39e8946801324b40328964800b37b40048017000a03742aa8205062a11bc0ed8e0f15721514211813500ea011c37e85db12a100ae29788a30d7a1922002c205157203ac00b857f1572001405b80470dfa031a00bc00900ea383c102857f002e03742aa802b162a076c2a28423026a176c011c6f91389005e024857f054602dc03a8d2700ca1be447481a1134100260048e0f0afe2ae401c80dd019e001400b88f9096a3be45b98022802f2ae400b8047864e09dc0a84017840a383c01c80dd1572033c2c3857f0a6203542c480050012013c00b84b51df22dcc47c40179d2e02b45f68dc703b608941ec87150e2e005c023850708ae2de44d0899d164a268a027c9b704ea02ec2ec40398072012610280eb157100e6707857f009e001401c80d9022201242ca820702c500e670782050b122ae40028077068e00e40428b3b0c5608ac12c829706da34fc1ec801681d70c540fc831503fe3b8206cc2d312ad030e04889d08177076c58a40098186002419180bb0905033e1d784708187002419180bb018603360c589448187002405c857f019a030c1988f22819b111c0b18331023902ee1cf8d44817303344f7896e816b1a9c532407d8b320d6a036c59507f5011e26880ba80870004036853b0086011a036c53b0e4e02e4036804300fa011429d839916a101f606780b88087010c195803a80a703cc0788052808f0eb424240458dfa2562021c00104a60114023893f0c4a14ec17a804312820bf41ee8323199a1a1407e84f900fa24dc6f3826880fb16cc5664047808a14ec000885f0086011c49b811d0e79011603e8043008e011429d8075016a250c3938a3712620a1c067c6f908a101f6000853b073224ac37e81188087250417e8043033e033c49b8075155601f2021c07501b202dc0758537008503ae06782530a76155407580e701f601f206cc0cf126e094c1918bcf01ce2d8403e40cf84a6012c4a0853b064607042ab80d9025e040c29381bf0e5a033c20482ef02e6378c1db40d985fa155c17e853b01b2092c5fb41038aae0c8c129804b0a76070455981971aa503f639882f5187e1a2c51583ad069d03ee08e854a81c3182c303890a80330bfc19e801881b7080400040a5802e0292069cdf313a103460b5801503f202e4038404d86da3d34026409983560694205404188d6032c3b987cc8077036c48e892100ea0104070809900ea036c48e803b123e249c4908601102238842f989190b2a0fec487409980ea036c48e8c3500ea036c48e80d1001e249401d891f124e034c48980991242204448c8b7908ca03a4039817d030a2a32039c2c90f7a01cc6eb86c50b6d03a65bc84650d5214dc56b82e519c232c4362836f05920d940f18a0a81c301d406d891d16c2246205fc6010a6e14d421682e508d2037c3e687c5017e0d4c07f8dcc81bf11a43e387cd06ca086c1a940db80ea037c000872501f203460688074807701d406d80010076247403a87250282037a04cc0d30a75022e2f285ed0c4e21ba035c5171a5a1b4416c809908ba022c2cc83570e9e16fc03581ad19ca120204cc517051e34b423f847b19ca36542df408b8a2e16f4633806a807701d401d89151242010604889188077034c49385b30a76244c492803b1242204403a80e9008203ec07088f105ba24640c1823b01162de410a85f116560a4c04c40e180ea038406989130096189c46981ad0b6624640c18b79177a16f2074c0e901f7034c48985b308ea174c49080751232060c5bc846501f6155459c88d281f724642d98183122e156c29b8ad70a6a33846bc810101db32c462b40e980ea03842d9891903062de422b8c5909350386211844b0a6a245a06fc6fd1221034e069800081b7003c06840d984a61cb41e982e9019d034e06980611221034e37e807481a31be449140cf864635a417e40cd820a2504196890a818f002443e408d8b1a0232061c25b005500f6393803c817b157c2c540158abe005200bc55f002d02ee2af84c0800b15d400240b98af2001205ac70100010206040847c816717740a140af81e6040a010c0210819009601283fe815b01bc7db4007804a001a01ec3a90079027e40a8842813b0d044d2408f83462652040c39b137d01f60e289a480ab28144eb40479206260a022cdf71391010e44d8994807727cc49340199862242a007c0010d6619d4588800f02420eb2007c00f008a1acc0bb83b2801f19d439186b30e1a)))) (q (q (ReplayFast.packedGroup 6 0xb74020814503b6274410b80e1046d01060048941134a111c59788ed073e019c485800d13b6034c4eb403f801200dc4df8075128225bc22389c9007e242c020800f13b604d44e8884301ae011c3318064808f274406b89a51d922ea4353854b00a6077c2ec40418012121a01fc009134a00dc03a8941088e2cbc47680450012000c4ca839f144239da01bc009090e1c9404a402f931e23ec03f85fa801b000c017400980ea003400480370cf6047c00785d3007e024c69385370a6a108c2308af1094a080c05c86311df211d45bc8b6115ae1654555841302fa029c6bc856102be10e437e81390f0a1f0a01fc075001a002401b867b023e0bfc1ac839f144a011c19389e9028a09dc00d81fd040614dc322808d096e12b403480b7094a29ec0388b5d0776056408080cb0ed61df4693803f0b720a942b0403f8b2a2ec408e400d8006002401b898f023e003c4af89310662264c5eb898b104601d44c38b7916c2165452e846500da2f4477a83b5001a252447d839f05ba0b9c0a24037837a00b40048075073e2d944f48537016e11640ed820300d61be44ea893d120e181c10b823705ba25aa019c8a5055d00b603a800300471be44c8400980ea00240158009007e008c17f8075000600b401c8075097601d40078d2705ca29d4019860100e61bf44a5859516c203c4074809a806714d42168537146e01cc17880330366252a019cd7d16f22d8403b80f1008100b60e98074801300fc011800f05fe01d40018009136e271c4c689390a6a259c29b8037133a11d42ca8d7d00ee294c12680ec801300b401f803312ca008c007807512da14dc178892d0012058c4b081010b72048c4b4815f01ae0dea019c02d007e008c007807505fe013461c8a750a6a14dc172842d016e11640ed89e1006624fc08e893312760bc46708cb1059604a2019c9e10a6a10b429b8a75187228dc02a806300de268c1788663017e00cc2f9406f8b2a35f45bc8ad700ee2984658806d019638843b886c50111018e51b89cf133e0bc4331859516f20ab403d405593c21762026c03f017500b6011803f0006257c007808f12620cc44c9898b104601d44c3859502461cf45b080f1131e00b404d402380461c8c0de839f00c628ac5d9816b0099008e03a8023007e01d4001805f1a4e06f437c839f12d6264449e805505ca30e429b80b705e211640ed804d14160b2c327806302d6097403780971cee23a408980c51d823d3a04bc2091bd203441ec8d3e807f1c9401f80958b0a025a01fca9d0e4a089c0de8015807e01d41cf8aaf053a09b469f836d07b20054052409189e20252044c7d90a35021633d8a6302ee0a6a040c09f102101ee6708cd10505018e1cf870c80b71be44b5404b89c613942a4400586aa012c02d800480970d6c1aa82bf01fe10d45c040058faa001200bc60308be0c5a008cbdf0805001607f851907d61b4a001c0050022005c001844b00c6121a001c0170afe000a00bc011000a012c225801700c719ec563808b1e2d005e00b8011009603944b6896912d6036c736404b8afe005c4b2807512ba25a40488960802f001401d857f0a76004400b806308960394025867b15e20584045832503b6191c34f827702f229ac5718953129e255c47a82dd1f0234b411b850f042a085c071807a80c7005c03180750dfa09ac4a940638afe02ea025c1bd002f004413f804b00c600446f0801701b601d42e9870115720a14035808113420274452844e8103165403b8d8514ba16dc02f85150df220ec4838f4f08e61aa47c0406b8df22732031c0111bc2005c06d857f137a26e452289010bf624da00bc01100c601d40448de1002e183408b4017802e2ae41428de1010201d40428827133e268c4d08655006601aa044c6f912fd02164cf89a301122682040c0750b2a024428840178022005c031c27f0097018c55c40178afe37844de8a450101004600b80110905005e0088075002e00ae37e8950805301ac3548028802f004400b80cc8053145c04280b50051005e00880050afe00ec03a809f0096003c4f08d2700e61bf403a8533129624ac00b89530b2a2de45b08475005501ce37e8956809700440de402b88ca02c2014c0990b7d004600280430afe37840568011134a121c4e489e1088e25042bf89bf00ea2de4002803b1bc20a2c22b8b2f11da15543838c6f1666242c55c85890b0e1c240ed804b04e600ac15584a10936093c2a18d5a80233784002803b00ea15fc29d80c7017600444b0899d134600a44cf8933104e020c032c5b90b6e0bc428a809880af1be44d04011800a14ec06380750df22a8c00889c3138a24e4145854908ca29741fa83bb0e12015a016c54908ca01cc05081a51519004606a8de113c200142bf853b1546019403a80c70a9200ec05680bb16c20d6438080cf005a004449681e501ae02ba016c0050a7601d42a4846514ba2a8c37c8b6108ea0d6401d85330e0201dc01480b1005a2ccc0f280ef0cc203fc1a487cf06ba329c0aa40cf8516152422b8b6101ce32cc2aa870718de2ccc55c8709019e241206acde113c200142bf853b154601d437c8065007602b406380bb16c2152423a853312d6273423280b11a1901962bf80050a7601d4063854908ae00ec05680bb16c2039c23a8de1107e271c4b686f90016275414589e1139e297403288eb0aaa) (q (ReplayFast.packedGroup 5 0x1a14004803b191a1d4a008c007001e00b2003c007125a000c004803b0a76009403a800712be25b41788c8f12d2005c01c807506b220744b0860716f211941fa8265004d001e004803b0a76009403a80290a6a108c29b80c105ca2b746698aa3000a174c00986330cf62bc419281db060a0dfc00d80110046001c499402385e20dfc29b80c105ca020c1b7838f15ae16fc5f383e106d5004617885350a6e030456e893b004600440058ce5057d006e004803b0a7600940028075005214d42118aa300262bc40ed830506fe0dc4571867b064a18cc29b80c105ca334c49f89cf12ae020c512803517ce0dd42708327003500d6048824d0b7216dc2738098802714d429b80c105ca2b74669805f05e201ac30386f9127a020c37e835b06aa1dfc0ae801300f60dbc7a785950b7e3394265836b07c61b4a014c003131e002401d853b004a01d4498808300520c1c01a898700ee165452e8d7d196202a2014c00300ea002401d80250a762a8c4c7808313260dfc0328595130d009603a8d27000a1c9403a8141009d005e2cc816c80171ddc1ad80f71a310016002800b001b003c243400b800601d4004803b000a25bc4e489db13c227444a08043132a31fc06b88430df200c42028ea3191e14d41b980ff004a08e43cf821d1b0d001e17885350b2a2d8456c8a53049a03d410d8006800b002400280030e02005c00786330a7600ec03a808113c20034669800b12ce26dc49c89c7138614dc17282f10106323c29a835106b61e0c37e815d002621e41c7806508520aec10e859501be17e2009c37f060a078457c8365082a1582005c00d19a6278461c800b0a6e14d420283db0316004a005cc3919a62784693800b0a6e0b9402e8c8f0a6a0a341ed87e5085a176433782f102520cdc49d83c30432021a006c9e11316257c498898d131e264c01f8029001a020c0d580770ea20e042df83ef05e20f1436486cb06ae17cc6eb87c901450036041803f05e201942cc800d06aa0dbc06185bf0da602cc1f183e509260c1a011c2f10a6a16545bc8b7314a6093417b401780ea000c004803b000a14ec0118a751a4e1be400b896b127a27144d0808300b1005e69386f9107625ac4e289a1146e14dc29a8c8f0b2a032421a842d04721524182837f15ae0b5c025883c800b01d400b8005090d00fe0f6837f0ea5001603a8005002f013c39280f8800b002401d85b300ea000c02489e10fc2008c66986f913aa24f44e289a1139a005c15b80d714ba00144b540158e4a2a741138014806f108c00e400d8b2e01f2004c075001200dc01f8045001225044d2896f088e2cbc476839f001a019c4ed80b91216) (ReplayFast.packedGroup 4 0x9dc095824900a1001e002800310be007c02185d3007601d469380070016165402b400b8b6e145439e82f107ba002c56e8cd30a6a323c68680118b72005c1bd81af1a321e1c3c487750f7a04cc07b400b848e06f2003c0430006007c01d872714c62f540954005800a000c03a806100e50016009800b000a000c01d8075000e334c37c89c5127a26844e68c3914ba0adc75180d71e9d001e00381d2801702ec4f087e10086000c01d807507ba01840e9802b15ba30e4018800b1266004449d400b85e2323c56e8cd3002e006c555899f024e002a00dc37b0582035c1bc89528027000c57d82448023184c0a78ea31872334c64785350e7210b42ce8128801b000c1b883ad060a112400e4009805e24c2003c98d1322245c1238e36800b07a4001c007001a001c4b7800900762504008800512b20dcc00140058022001c4a080130007000c003899512de0014004803b0a6a00dc3a94013800a002401d800712de004433d837f06b218cc00189951282010c0128c7f13b616cc42185d30e0214d429b842306060c944e88013130610bc21282bf067e11cc01087a5043a0744133807905922bda009c0050cf6179400480750006189c045815b04661344112883101790046243800780ea001c007805b000e003c03a8d0d000e00440028b6506e2))) (q (ReplayFast.packedGroup 2 0x24244e7893f0df217ec4ea869f0109002601d8003000a217c0038019003e174c03a83dd1a4e00340048cd3191e2b74686800b0b2a00cc4d0400d8076001c00c800500061c9c53180ab001a18c2005c2f10a6a1cf41268010800f000c002885f00ea001c49f89a3052a2cbc475805f0006007c39380ab010a) (q (ReplayFast.packedGroup 1 0x1840224005800601d43938005000e217c04a8015009d001e0018005007a01d400980bd02d629cc0de8005089a000a002c0030e4e01d400280070012) (ReplayFast.packedGroup 0 0x20014007824500050016002800300ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h61 h64 h110 h123 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3897,(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,Z1628,Z2649⟩,⟨⟨(R u71 Z302 71),Z3969,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1054 u69 69),(R (R Z1825 u44 44) u164 164),Z2787⟩,⟨⟨Z527,Z4040,Z527,Z527⟩,Z1280,(R u71 Z2002 71),Z3158⟩,⟨⟨(R u7 Z695 7),Z4109,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,(R u110 Z2368 110),Z3445⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3916,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z919,(R (R Z1687 u105 105) u113 113),Z2666⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3989,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1097 70),Z1850,Z2807⟩,⟨⟨Z572,(R Z4057 u115 115),Z572,Z572⟩,(R (R Z1347 u59 59) u155 155),Z2042,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z745,(R Z4127 u107 107),Z745,Z745⟩,Z1516,Z2395,Z3519⟩⟩,⟨⟨⟨Z141,Z3932,Z141,Z141⟩,Z985,Z1724,Z2736⟩,⟨⟨Z431,Z4005,Z431,Z431⟩,(R u71 Z1142 71),(R Z1903 u69 69),(R Z2855 u115 115)⟩,⟨⟨Z610,(R (R Z4074 u91 91) u124 124),Z610,Z610⟩,Z1392,Z2158,Z3321⟩,⟨⟨Z784,Z4145,Z784,Z784⟩,Z1537,(R u110 Z2462 110),Z3639⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3953,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1004,Z1757,Z2765⟩,⟨⟨Z468,Z4023,Z468,Z468⟩,Z1186,Z1958,Z2902⟩,⟨⟨(R u6 Z647 6),(R Z4092 u107 107),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,(R (R (R Z2298 u41 41) u46 46) u173 173),Z3384⟩,⟨Z850,Z1590,Z2580,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3902,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,Z1636,Z2653⟩,⟨⟨(R u71 Z310 71),(R Z3973 u124 124),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1063 6),Z1833,Z2792⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4044,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2011,(R u110 Z3200 110)⟩,⟨⟨(R u7 Z706 7),Z4114,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,(R u110 Z2374 110),Z3470⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3920 u107 107),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z949 u91 91) u115 115),Z1698,Z2692⟩,⟨⟨(R u1 Z373 1),Z3993,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1103 70),(R Z1875 u5 5),Z2813⟩,⟨⟨Z576,Z4061,Z576,Z576⟩,Z1378,Z2049,(R u127 Z3298 127)⟩,⟨⟨Z752,Z4132,Z752,Z752⟩,Z1520,(R u127 Z2416 127),Z3546⟩⟩,⟨⟨⟨Z164,Z3936,Z164,Z164⟩,Z990,Z1731,(R Z2750 u125 125)⟩,⟨⟨Z440,(R Z4009 u124 124),Z440,Z440⟩,(R u71 Z1150 71),(R u6 Z1921 6),Z2869⟩,⟨⟨Z618,Z4079,Z618,Z618⟩,Z1412,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3328⟩,⟨⟨Z792,(R Z4150 u124 124),Z792,Z792⟩,Z1546,(R u110 Z2473 110),Z3645⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3957,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1031,Z1768,Z2770⟩,⟨⟨Z480,Z4027,Z480,Z480⟩,Z1194,(R u7 Z1971 7),Z2907⟩,⟨⟨(R u70 Z667 70),(R Z4096 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3390⟩,⟨Z858,(R (R Z1610 u64 64) u160 160),(R Z2590 u113 113),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,Z902,Z1640,Z2657⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3980,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1074 6),Z1839,Z2797⟩,⟨⟨Z557,Z4049,Z557,Z557⟩,(R (R Z1318 u89 89) u122 122),Z2022,(R u127 (R u123 Z3243 123) 127)⟩,⟨⟨(R u71 Z723 71),Z4118,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1506,(R u110 Z2381 110),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3924,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z954,Z1705,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u65 Z399 65),Z3997,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),Z1884,(R Z2832 u63 63)⟩,⟨⟨Z580,(R Z4066 u91 91),Z580,Z580⟩,Z1382,Z2063,Z3305⟩,⟨⟨Z761,Z4136,Z761,Z761⟩,Z1526,(R Z2430 u107 107),Z3602⟩⟩,⟨⟨⟨Z190,Z3944,Z190,Z190⟩,Z996,Z1742,Z2754⟩,⟨⟨Z450,Z4015,Z450,Z450⟩,(R u71 Z1156 71),(R u110 (R u70 Z1940 70) 110),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z627 u69 69),Z4083,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1423 u91 91) u124 124),Z2260,Z3355⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R (R Z4155 u115 115) u124 124),(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R u127 Z1564 127),Z2486,Z3663⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3961,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1037,(R (R Z1797 u107 107) u115 115),Z2778⟩,⟨⟨Z490,Z4032,Z490,Z490⟩,Z1202,(R u7 Z1978 7),Z2911⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4100,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1481,(R u110 Z2359 110),Z3417⟩,⟨Z868,Z1614,Z2613,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3911,(R u65 Z33 65),(R u65 Z33 65)⟩,Z909,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2661⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3985 u91 91),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1089 70),Z1846,Z2803⟩,⟨⟨Z566,(R Z4053 u107 107),Z566,Z566⟩,Z1339,Z2033,(R u127 (R u123 Z3254 123) 127)⟩,⟨⟨(R u71 Z730 71),(R Z4123 u107 107),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1511,Z2386,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3928 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z975 u148 148),Z1716,(R u61 Z2715 61)⟩,⟨⟨Z424,Z4001,Z424,Z424⟩,(R u7 Z1127 7),Z1892,(R u127 Z2840 127)⟩,⟨⟨(R Z601 u5 5),(R Z4070 u91 91),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1387,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3317⟩,⟨⟨Z775,(R Z4141 u115 115),Z775,Z775⟩,Z1533,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3949 u91 91),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1000,Z1748,Z2758⟩,⟨⟨Z459,Z4019,Z459,Z459⟩,Z1172,(R u70 Z1947 70),Z2890⟩,⟨⟨Z633,(R Z4087 u124 124),Z633,Z633⟩,Z1428,(R (R Z2270 u107 107) u124 124),Z3376⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4160,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u127 Z1576 127),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3692⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3965,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1045,Z1812,Z2783⟩,⟨⟨Z501,Z4036,Z501,Z501⟩,Z1212,(R u71 Z1994 71),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z686,Z4105,Z686,Z686⟩,Z1486,(R u110 Z2363 110),Z3425⟩,⟨Z876,Z1621,(R (R (R Z2618 u49 49) u59 59) u179 179),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3898,(R u1 Z16 1),(R u1 Z16 1)⟩,Z886,Z1633,Z2650⟩,⟨⟨(R u71 Z303 71),Z3970,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1056 u69 69),Z1828,Z2788⟩,⟨⟨Z528,Z4041,Z528,Z528⟩,Z1286,(R u71 Z2003 71),(R u61 Z3167 61)⟩,⟨⟨(R u7 Z697 7),(R Z4110 u124 124),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1494,(R u110 Z2369 110),Z3446⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3917,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z921,Z1693,Z2685⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3990,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1099 70),Z1851,Z2809⟩,⟨⟨Z573,Z4058,Z573,Z573⟩,Z1375,Z2043,(R u127 Z3292 127)⟩,⟨⟨Z746,(R Z4128 u107 107),Z746,Z746⟩,Z1517,(R Z2406 u63 63),Z3521⟩⟩,⟨⟨⟨Z161,(R Z3933 u124 124),Z161,Z161⟩,Z986,Z1725,Z2742⟩,⟨⟨Z433,Z4006,Z433,Z433⟩,(R u71 Z1144 71),Z1905,Z2859⟩,⟨⟨Z612,(R Z4075 u91 91),Z612,Z612⟩,Z1393,(R u110 Z2161 110),Z3322⟩,⟨⟨Z787,(R Z4147 u115 115),Z787,Z787⟩,Z1539,(R u110 Z2465 110),Z3641⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3954,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1025 u5 5),Z1758,Z2766⟩,⟨⟨Z469,Z4024,Z469,Z469⟩,Z1190,(R u7 Z1965 7),Z2903⟩,⟨⟨(R u6 Z650 6),Z4093,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R u110 Z2304 110),Z3385⟩,⟨Z852,Z1595,Z2583,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3903,(R u65 Z22 65),(R u65 Z22 65)⟩,Z896,Z1637,Z2654⟩,⟨⟨(R u71 Z311 71),(R Z3974 u124 124),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1069 6),Z1834,Z2793⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4045 u124 124),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1306,Z2016,(R u110 Z3204 110)⟩,⟨⟨(R u71 Z714 71),Z4115,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,(R u110 Z2377 110),Z3472⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3921,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z950 u91 91) u115 115),Z1699,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u1 Z379 1),Z3994,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1105,(R Z1876 u5 5),Z2818⟩,⟨⟨Z577,(R Z4063 u91 91),Z577,Z577⟩,Z1379,Z2054,(R u127 Z3299 127)⟩,⟨⟨Z755,Z4133,Z755,Z755⟩,Z1522,(R u127 Z2418 127),Z3548⟩⟩,⟨⟨⟨Z187,Z3940,Z187,Z187⟩,Z992,Z1733,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z442,(R Z4010 u124 124),Z442,Z442⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2875⟩,⟨⟨Z619,(R Z4080 u107 107),Z619,Z619⟩,Z1413,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3351⟩,⟨⟨(R u1 Z795 1),Z4151,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1558 u63 63),(R u110 Z2474 110),Z3649⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3958,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1032,Z1769,Z2771⟩,⟨⟨Z481,Z4028,Z481,Z481⟩,Z1196,(R u7 Z1973 7),Z2908⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4097,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1478 u125 125),(R u110 Z2356 110),Z3412⟩,⟨Z860,(R (R Z1611 u64 64) u160 160),(R (R Z2591 u113 113) u122 122),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,(R u1 Z1644 1),Z2658⟩,⟨⟨Z315,Z3982,Z315,Z315⟩,(R u6 Z1076 6),Z1841,Z2800⟩,⟨⟨Z560,Z4050,Z560,Z560⟩,(R (R Z1319 u89 89) u122 122),Z2023,(R u127 (R u123 Z3244 123) 127)⟩,⟨⟨(R u71 Z726 71),Z4119,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,Z2382,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3925,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z957,Z1707,Z2700⟩,⟨⟨(R u65 Z405 65),Z3998,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),Z1886,(R u127 Z2834 127)⟩,⟨⟨Z583,(R (R Z4067 u91 91) u107 107),Z583,Z583⟩,Z1384,Z2117,Z3306⟩,⟨⟨Z768,(R Z4137 u124 124),Z768,Z768⟩,Z1528,Z2435,Z3608⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3946,(R u6 Z255 6),(R u6 Z255 6)⟩,Z997,Z1744,Z2755⟩,⟨⟨Z451,Z4016,Z451,Z451⟩,Z1158,(R u70 Z1941 70),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z628 u69 69),(R Z4084 u115 115),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1424 u91 91) u124 124),Z2262,Z3372⟩,⟨⟨(R u65 Z821 65),(R Z4156 u115 115),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u127 Z1569 127),Z2541,Z3670⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3962,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1039,(R (R Z1798 u107 107) u115 115),Z2780⟩,⟨⟨Z493,(R Z4033 u91 91),Z493,Z493⟩,Z1204,(R u71 Z1988 71),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u70 Z676 70),Z4102,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1482,(R u110 Z2360 110),Z3420⟩,⟨Z872,Z1615,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3865⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3912,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z911,(R u65 Z1670 65),Z2662⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3986 u91 91),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1091 70),Z1847,Z2804⟩,⟨⟨Z568,Z4054,Z568,Z568⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2034,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨(R u71 Z732 71),(R Z4124 u107 107),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,Z2387,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3929,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z976 u148 148),Z1720,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z425,Z4002,Z425,Z425⟩,(R u7 Z1129 7),Z1895,(R u127 Z2841 127)⟩,⟨⟨(R Z602 u5 5),(R (R Z4071 u91 91) u115 115),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1388,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3318⟩,⟨⟨Z777,Z4142,Z777,Z777⟩,Z1534,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3950 u91 91),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1001,Z1751,Z2759⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,Z1178,(R u110 (R u70 Z1949 70) 110),Z2892⟩,⟨⟨(R u6 Z635 6),Z4088,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u61 Z1432 61),(R (R Z2272 u107 107) u124 124),Z3378⟩,⟨⟨Z845,(R Z4162 u124 124),Z845,Z845⟩,(R Z1581 u91 91),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3966,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1048,(R (R Z1820 u44 44) u164 164),Z2784⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z4037,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1213,(R u71 Z1997 71),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u7 Z688 7),Z4106,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,(R u110 Z2365 110),Z3427⟩,⟨Z878,Z1622,(R (R Z2619 u59 59) u179 179),Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3900,(R u1 Z17 1),(R u1 Z17 1)⟩,Z889,Z1634,Z2651⟩,⟨⟨(R u71 Z308 71),Z3971,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1057,Z1829,Z2790⟩,⟨⟨Z532,(R Z4042 u115 115),Z532,Z532⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u71 Z2004 71),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z703 7),Z4111,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1496,(R u110 Z2371 110),Z3449⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3918,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z925,Z1695,Z2686⟩,⟨⟨Z368,Z3991,Z368,Z368⟩,(R u70 Z1100 70),Z1852,Z2810⟩,⟨⟨Z574,Z4059,Z574,Z574⟩,Z1376,Z2045,(R u127 Z3293 127)⟩,⟨⟨Z749,(R (R Z4129 u107 107) u124 124),Z749,Z749⟩,Z1518,(R Z2408 u63 63),Z3524⟩⟩,⟨⟨⟨Z162,(R Z3934 u124 124),Z162,Z162⟩,Z987,Z1727,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z434,Z4007,Z434,Z434⟩,(R u71 Z1146 71),(R u6 Z1912 6),Z2862⟩,⟨⟨Z613,Z4077,Z613,Z613⟩,Z1394,(R (R Z2167 u105 105) u122 122),Z3323⟩,⟨⟨Z789,Z4148,Z789,Z789⟩,Z1540,Z2470,Z3642⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3955,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1027 u5 5),Z1760,Z2767⟩,⟨⟨Z472,Z4025,Z472,Z472⟩,Z1191,(R u7 Z1967 7),Z2904⟩,⟨⟨(R u70 Z661 70),Z4094,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,(R u110 Z2306 110),Z3386⟩,⟨Z854,Z1601,(R (R Z2588 u113 113) u122 122),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3904,(R u65 Z23 65),(R u65 Z23 65)⟩,Z898,Z1638,Z2655⟩,⟨⟨(R u71 Z312 71),Z3975,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1071 6),Z1837,Z2794⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4046,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1312,Z2017,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4116,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1502,(R u110 Z2379 110),Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3922,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z951,Z1701,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R Z3995 u107 107),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1110,Z1881,Z2819⟩,⟨⟨Z578,(R Z4064 u91 91),Z578,Z578⟩,Z1380,Z2059,(R u127 Z3300 127)⟩,⟨⟨Z758,(R Z4134 u115 115),Z758,Z758⟩,Z1523,(R u127 Z2422 127),Z3550⟩⟩,⟨⟨⟨Z188,Z3941,Z188,Z188⟩,Z994,Z1736,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z443,Z4011,Z443,Z443⟩,(R u71 Z1153 71),(R u70 Z1935 70),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z622,Z4081,Z622,Z622⟩,Z1415,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3352⟩,⟨⟨(R u1 Z798 1),(R Z4153 u115 115),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1560 u63 63),(R u110 Z2476 110),Z3651⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3959 u107 107),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1034,Z1773,Z2776⟩,⟨⟨Z484,(R Z4029 u124 124),Z484,Z484⟩,Z1198,(R u7 Z1976 7),Z2909⟩,⟨⟨(R u70 Z670 70),Z4098,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2357 110),Z3413⟩,⟨Z863,(R (R Z1612 u64 64) u160 160),(R (R Z2592 u113 113) u122 122),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3909 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,Z905,(R u1 Z1647 1),Z2659⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3983,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1077 6),Z1842,Z2801⟩,⟨⟨Z561,Z4051,Z561,Z561⟩,(R (R Z1320 u89 89) u122 122),Z2025,(R u127 Z3246 127)⟩,⟨⟨(R u71 Z727 71),(R Z4120 u124 124),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,Z2383,Z3496⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3926,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z958,Z1710,(R u61 Z2702 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3999,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1120 7),Z1889,Z2835⟩,⟨⟨Z586,(R Z4068 u91 91),Z586,Z586⟩,Z1385,(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),Z3310⟩,⟨⟨Z771,Z4138,Z771,Z771⟩,Z1531,Z2444,Z3610⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3947,(R u6 Z256 6),(R u6 Z256 6)⟩,Z998,Z1745,Z2756⟩,⟨⟨Z453,(R Z4017 u91 91),Z453,Z453⟩,Z1163,(R u70 Z1944 70),Z2886⟩,⟨⟨(R Z630 u69 69),Z4085,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1425 u91 91) u124 124),Z2264,Z3373⟩,⟨⟨(R u65 Z824 65),Z4158,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u127 Z1570 127),Z2560,Z3689⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3963,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1041,Z1799,Z2781⟩,⟨⟨Z495,Z4034,Z495,Z495⟩,Z1207,(R u71 Z1991 71),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z4103 u107 107),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1483,(R u110 Z2361 110),Z3422⟩,⟨Z873,Z1619,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3913,Z35,Z35⟩,Z913,(R u65 Z1673 65),Z2664⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3987,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1093 70),Z1848,Z2805⟩,⟨⟨Z569,Z4055,Z569,Z569⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2038,(R u127 (R u123 Z3256 123) 127)⟩,⟨⟨Z735,(R Z4125 u107 107),Z735,Z735⟩,Z1513,Z2389,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3930,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z977 u148 148),Z1721,Z2729⟩,⟨⟨Z427,(R Z4003 u115 115),Z427,Z427⟩,(R u7 Z1130 7),(R Z1900 u69 69),(R u127 Z2846 127)⟩,⟨⟨(R Z604 u5 5),(R Z4072 u91 91),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1390,(R u110 Z2154 110),Z3319⟩,⟨⟨Z778,Z4143,Z778,Z778⟩,Z1535,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3633⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3951,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1002,Z1752,Z2760⟩,⟨⟨Z463,Z4021,Z463,Z463⟩,Z1181,(R u70 Z1950 70),Z2896⟩,⟨⟨(R u6 Z638 6),Z4090,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u61 Z1443 61),(R (R Z2274 u107 107) u124 124),Z3380⟩,⟨⟨Z847,Z4163,Z847,Z847⟩,Z1587,(R (R Z2567 u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3967 u115 115),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1051 u69 69),(R (R Z1823 u44 44) u164 164),Z2785⟩,⟨⟨(R (R Z525 u91 91) u107 107),(R Z4038 u107 107),(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1214,(R u71 Z1999 71),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u7 Z691 7),(R Z4107 u115 115),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,(R u110 Z2366 110),Z3441⟩,⟨Z880,Z1626,Z2647,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z892,Z1635,Z2652⟩,⟨⟨(R u71 Z309 71),Z3972,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1060 6),Z1831,Z2791⟩,⟨⟨Z538,Z4043,Z538,Z538⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2005,(R u110 Z3198 110)⟩,⟨⟨(R u7 Z704 7),(R Z4113 u107 107),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1497,(R u110 Z2372 110),Z3469⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3919 u107 107),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z948 u91 91) u115 115),Z1696,Z2689⟩,⟨⟨(R u1 Z370 1),Z3992,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1102 70),(R Z1874 u5 5),Z2812⟩,⟨⟨Z575,(R Z4060 u124 124),Z575,Z575⟩,Z1377,Z2048,(R u127 Z3294 127)⟩,⟨⟨Z751,(R Z4130 u107 107),Z751,Z751⟩,Z1519,(R u127 Z2411 127),Z3545⟩⟩,⟨⟨⟨Z163,Z3935,Z163,Z163⟩,Z989,Z1730,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z437,Z4008,Z437,Z437⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2863⟩,⟨⟨Z616,Z4078,Z616,Z616⟩,Z1395,Z2188,Z3327⟩,⟨⟨Z791,Z4149,Z791,Z791⟩,Z1545,(R u110 Z2472 110),Z3644⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3956,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1028 u5 5),Z1763,Z2768⟩,⟨⟨Z474,(R Z4026 u115 115),Z474,Z474⟩,Z1193,(R u7 Z1968 7),Z2906⟩,⟨⟨(R u70 Z664 70),Z4095,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1476 u89 89) u125 125),(R u110 Z2311 110),Z3388⟩,⟨Z856,(R (R Z1609 u64 64) u160 160),(R (R Z2589 u113 113) u122 122),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z900,Z1639,Z2656⟩,⟨⟨(R u71 Z313 71),Z3976,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1073 6),Z1838,Z2796⟩,⟨⟨Z554,(R Z4048 u91 91),Z554,Z554⟩,(R (R Z1317 u89 89) u122 122),Z2019,(R u127 (R u123 Z3242 123) 127)⟩,⟨⟨(R u71 Z720 71),(R Z4117 u115 115),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1505,(R u110 Z2380 110),Z3489⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,Z952,Z1704,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u65 Z396 65),(R Z3996 u107 107),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),Z1883,(R Z2830 u63 63)⟩,⟨⟨Z579,(R Z4065 u91 91),Z579,Z579⟩,Z1381,Z2061,Z3304⟩,⟨⟨Z760,Z4135,Z760,Z760⟩,Z1525,(R u127 Z2424 127),Z3551⟩⟩,⟨⟨⟨Z189,Z3942,Z189,Z189⟩,Z995,Z1741,Z2753⟩,⟨⟨Z448,Z4012,Z448,Z448⟩,(R u71 Z1155 71),(R u70 Z1938 70),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z625,Z4082,Z625,Z625⟩,Z1418,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3353⟩,⟨⟨(R u1 Z804 1),(R Z4154 u115 115),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1562,Z2480,Z3661⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3960 u107 107),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1035,(R (R Z1796 u107 107) u115 115),Z2777⟩,⟨⟨Z487,Z4030,Z487,Z487⟩,Z1200,(R u7 Z1977 7),Z2910⟩,⟨⟨(R u70 Z673 70),(R Z4099 u124 124),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2358 110),Z3415⟩,⟨Z866,(R (R Z1613 u64 64) u160 160),Z2604,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3910 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,Z907,(R u1 Z1653 1),Z2660⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3984,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1086 70),Z1843,Z2802⟩,⟨⟨Z565,Z4052,Z565,Z565⟩,(R Z1321 u122 122),Z2028,(R u127 Z3247 127)⟩,⟨⟨(R u71 Z729 71),Z4121,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,Z2384,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3927 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z973 u148 148),Z1715,(R u61 Z2714 61)⟩,⟨⟨Z421,Z4000,Z421,Z421⟩,(R u7 Z1122 7),Z1890,Z2836⟩,⟨⟨Z587,(R Z4069 u91 91),Z587,Z587⟩,Z1386,(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),(R Z3316 u124 124)⟩,⟨⟨Z772,Z4140,Z772,Z772⟩,Z1532,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3611⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3948,(R u6 Z257 6),(R u6 Z257 6)⟩,Z999,Z1746,Z2757⟩,⟨⟨Z457,Z4018,Z457,Z457⟩,Z1168,(R u110 (R u70 Z1946 70) 110),Z2887⟩,⟨⟨(R Z631 u69 69),Z4086,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1426 u91 91) u124 124),Z2267,Z3375⟩,⟨⟨(R u65 Z830 65),(R Z4159 u124 124),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u127 Z1575 127),(R (R (R Z2562 u49 49) u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3964,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1043,Z1800,Z2782⟩,⟨⟨Z496,Z4035,Z496,Z496⟩,Z1210,(R u71 Z1993 71),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4104,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1485,(R u110 Z2362 110),Z3424⟩,⟨Z875,Z1620,(R (R Z2617 u49 49) u179 179),Z3867⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3914,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z916,(R u65 Z1679 65),Z2665⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3988,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1095 70),Z1849,Z2806⟩,⟨⟨Z570,Z4056,Z570,Z570⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2040,(R u127 Z3257 127)⟩,⟨⟨Z739,(R (R Z4126 u107 107) u115 115),Z739,Z739⟩,Z1514,Z2393,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z981,Z1722,Z2730⟩,⟨⟨Z428,(R Z4004 u115 115),Z428,Z428⟩,(R u71 Z1139 71),(R Z1901 u69 69),(R u127 Z2847 127)⟩,⟨⟨Z609,(R Z4073 u91 91),Z609,Z609⟩,Z1391,(R u110 Z2156 110),Z3320⟩,⟨⟨Z781,(R Z4144 u124 124),Z781,Z781⟩,Z1536,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3952,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1003,Z1754,Z2764⟩,⟨⟨Z466,(R Z4022 u107 107),Z466,Z466⟩,Z1184,(R u110 (R u70 Z1951 70) 110),Z2898⟩,⟨⟨(R u6 Z644 6),Z4091,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1449 u25 25) u157 157),Z2276,Z3382⟩,⟨⟨Z849,(R Z4165 u124 124),Z849,Z849⟩,Z1589,Z2579,Z3756⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3968 u115 115),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1053 u69 69),(R (R Z1824 u44 44) u164 164),Z2786⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4039,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1269,(R u71 Z2000 71),(R (R u61 Z3129 61) u63 63)⟩,⟨⟨(R u7 Z694 7),Z4108,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,(R u110 Z2367 110),Z3443⟩,⟨Z882,Z1627,Z2648,Z3896⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
