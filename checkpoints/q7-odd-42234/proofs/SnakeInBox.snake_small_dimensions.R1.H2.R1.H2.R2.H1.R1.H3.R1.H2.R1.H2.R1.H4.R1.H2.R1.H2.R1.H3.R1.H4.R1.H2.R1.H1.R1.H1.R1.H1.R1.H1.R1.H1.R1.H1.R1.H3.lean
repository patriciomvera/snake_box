import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419347153) (lf 286739) (lf 286739)) (node (lf 92919941079177) (lf 3506545) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595480224) (lf 68725718556701)) (node (node (lf 47830433718291) (lf 17114718399) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 117659824472116) (lf 7449600047) (lf 7449600047)) (lf 972891882010476680) (lf 53332690018337)) (node (node (lf 6241394717) (lf 3490073) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542169) (lf 138553095848026) (lf 35737953542169) (lf 35737953542169)) (lf 62128917192783) (lf 131407143297191)) (node (node (lf 2886000675) (lf 3342663) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 1777753) (lf 62129722662957))) (node (node (node (lf 1417373) (lf 66527500640313) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 3219847) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 139103053717661)) (node (node (lf 18143619751945) (lf 141303956250849) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416605737) (lf 1884262) (lf 35737416605737) (lf 35737416605737)) (lf 119860459299010) (lf 123709890896033)) (node (node (lf 2214846491) (lf 3424553) (lf 2214846491) (lf 2214846491)) (node (lf 106115288604825) (lf 139653412798566) (lf 106115288604825) (lf 106115288604825)) (lf 5704933443) (lf 66528037642281)) (node (node (lf 10773132750418941878306) (lf 3473749) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823350956063) (lf 136903762043093) (lf 1135037413527748780))) (node (node (node (lf 3422740499) (lf 2072763) (lf 3422740499) (lf 3422740499)) (node (lf 3288703019) (lf 98966247473176) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 52232909938767)) (node (node (lf 101715094446217) (lf 3350935) (lf 101715094446217) (lf 101715094446217)) (node (lf 1080961229026328744) (lf 116561118134336) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14832738507) (lf 811043)) (node (node (lf 12819095703) (lf 3375413) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 51133264076821) (lf 16712016101)) (node (node (lf 1368103) (lf 3342685) (lf 1368103) (lf 1368103)) (lf 35738356260921) (lf 136904298930329) (lf 69826438291535))) (node (node (node (lf 10182981046451145187346) (lf 16980484285) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 1035945575865442498) (lf 140202833862815)) (node (node (lf 102815008792731) (lf 3211535) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 136353669906516) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731147) (lf 128108474179749)) (node (node (lf 106113677910169) (lf 3309887) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977629) (lf 52232775721043) (lf 1630363545496207434)) (node (node (lf 31338833174565) (lf 3359079) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744825) (lf 1810525) (lf 62129856913489)))) (node (node (node (node (lf 1335443) (lf 141303419314353) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 3473779) (lf 101716705222821) (lf 101716705222821)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 10256777031044749778962) (lf 141304358969585) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16040468655) (lf 126455917625396) (lf 16040468655) (lf 16040468655)) (lf 1044953874766004360) (lf 12986944728738600517712)) (node (node (lf 10805813403) (lf 3277083) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119897) (lf 131956428636256) (lf 66524279119897) (lf 66524279119897)) (lf 14027448525) (lf 127558852591782)) (node (node (lf 11208532131) (lf 3342667) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 66526963769431) (lf 68726792429613))) (node (node (node (lf 647199) (lf 1693419987324829752) (lf 647199) (lf 647199)) (node (lf 3959791659) (lf 3441021) (lf 3959791659) (lf 3959791659)) (lf 55531042086981) (lf 9298167940976811278492)) (node (node (lf 84628054252196339615170568) (lf 9482770506747171700960) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11215908654132681343016) (lf 2080894) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 5167996997) (lf 9445746397716005191840)) (node (node (lf 2080595991) (lf 3195179) (lf 2080595991) (lf 2080595991)) (node (lf 864792845361676440) (lf 138555109113976) (lf 864792845361676440) (lf 864792845361676440)) (lf 5839151123) (lf 136904835916005)) (node (node (lf 125905424130211) (lf 3408215) (lf 125905424130211) (lf 125905424130211)) (lf 11732696719070832476190) (lf 123709622509721) (lf 7584211023))) (node (node (node (lf 10403094675) (lf 139654889947322) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 116558433779736) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 7969714099905612644488) (lf 3514795) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 125357211287616) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 59930162520101)) (node (node (lf 1318945) (lf 3506485) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 12544200349672429731860) (lf 136905372803241)) (node (node (lf 1324083581899038754) (lf 3375457) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 35738222010401) (lf 51133398278219) (lf 132507192058031))) (node (node (node (lf 99516339626131) (lf 1153060608667254972) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 119858042454056) (lf 15906349229) (lf 15906349229)) (lf 13356277897) (lf 140202699579551)) (node (node (lf 102815008776339) (lf 3326223) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608667668) (lf 123159664394326) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100949364644900102929465414) (lf 127558718357668)) (node (node (lf 123705863938201) (lf 3440961) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810925) (lf 52232641372183) (lf 1630363544824922154)) (node (node (lf 31339370061861) (lf 3178857) (lf 31339370061861) (lf 31339370061861)) (lf 106115557171377) (lf 53332555816989) (lf 13577312605488510992432)))) (node (node (node (node (lf 17716936713) (lf 9445818464107209818288) (lf 17716936713) (lf 17716936713)) (node (lf 128105521160357) (lf 3375481) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 118208171548823) (lf 141304358904001) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 139650057355316) (lf 12819226791) (lf 12819226791)) (lf 6107553867) (lf 12986944727638820388896)) (node (node (lf 10805813397) (lf 3457315) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 126459138850916) (lf 66524279021593) (lf 66524279021593)) (lf 132506252353743) (lf 66527500755045)) (node (node (lf 1351717) (lf 3211601) (lf 1351717) (lf 1351717)) (lf 9298023808194401697948) (lf 53332287332377) (lf 139104396091597))) (node (node (node (lf 1695903) (lf 140754200363224) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 3359103) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13758931139) (lf 53332690034775)) (node (node (lf 84122774184073) (lf 9482770504547611443392) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783081) (lf 119859250413626) (lf 106114751783081) (lf 106114751783081)) (lf 6241787981) (lf 6913040483)) (node (node (lf 6375858207) (lf 3522861) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 1744981) (lf 16175145191)) (node (node (lf 99517413531813) (lf 3178841) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 15101272277) (lf 62129856897071))) (node (node (node (lf 29138736029715) (lf 208915598770236) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 125354526933016) (lf 7315234853) (lf 7315234853)) (lf 13893165251) (lf 123710025195735)) (node (node (lf 7969822190145161560200) (lf 3227913) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11289668610479358230546) (lf 138551351017536) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 8707854109071898132676) (lf 59930162274341)) (node (node (lf 35736342732825) (lf 3391803) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 121510599237829) (lf 7449976931)) (node (node (lf 127005338443943) (lf 3514795) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238511067168) (lf 12765570287955625001034) (lf 140203773452463))) (node (node (node (lf 117108525703317) (lf 210015244632126) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 131952670539816) (lf 3288719399) (lf 3288719399)) (lf 14564335813) (lf 9371954918371161129118)) (node (node (lf 981886983818403986) (lf 3227925) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 136353804124246) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 61029942616163)) (node (node (lf 1008894837821505688) (lf 3178821) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187765) (lf 12617996333166656798742) (lf 7584194605)) (node (node (lf 57727112224777) (lf 3441003) (lf 57727112224777) (lf 57727112224777)) (lf 141300197728433) (lf 68725718605901) (lf 141303419363565)))) (node (node (node (node (lf 368669) (lf 811059) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 3473785) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 123709890928797)) (node (node (lf 117658348617879) (lf 141304224751809) (lf 117658348617879) (lf 117658348617879)) (node (lf 1450033) (lf 1753174) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 141302345490641)) (node (node (lf 14832345237) (lf 3326245) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184565) (lf 139653278580836) (lf 136902151184565) (lf 136902151184565)) (lf 16175079633) (lf 66527500754985)) (node (node (lf 29140078370853) (lf 3277139) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 12691792317210438565912) (lf 1135039063399366860))) (node (node (node (lf 1812111379) (lf 1153058409375531192) (lf 1812111379) (lf 1812111379)) (node (lf 95669055742114) (lf 3473791) (lf 95669055742114) (lf 95669055742114)) (lf 125908377182403) (lf 53332690001999)) (node (node (lf 101715094462601) (lf 3219847) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (lf 7315628109) (lf 843875)) (node (node (lf 14966595743) (lf 3309873) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 51132995625029) (lf 15638257833)) (node (node (lf 810742502202319010) (lf 3391835) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019871287689374) (lf 14564368537) (lf 7449927759))) (node (node (node (lf 46731190542357) (lf 1711436585126035516) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 15503843527) (lf 123710025162959)) (node (node (lf 50031738707987) (lf 3260685) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 123159530176596) (lf 33538661834773) (lf 33538661834773)) (lf 6376005711) (lf 13134568224772871192612)) (node (node (lf 10625612834976808796184) (lf 3244349) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570860085) (lf 118761551593620) (lf 7315677227)) (node (node (lf 126455515512999) (lf 3424613) (lf 126455515512999) (lf 126455515512999)) (lf 106115691421857) (lf 12765570287405265141786) (lf 1144045712428351662))) (node (node (node (lf 954848893111279762) (lf 1720444884026638398) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243499) (lf 1474612) (lf 4228243499) (lf 4228243499)) (lf 14564237449) (lf 53332690051161)) (node (node (lf 4093878299) (lf 3227927) (lf 4093878299) (lf 4093878299)) (node (lf 103366241058964) (lf 125358956118106) (lf 103366241058964) (lf 103366241058964)) (lf 16040714439) (lf 13208337187768711561254)) (node (node (lf 2617548835) (lf 3342661) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 122060287959190) (lf 8389501005)) (node (node (lf 89464347790445215167578120) (lf 3408241) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197630113) (lf 53332555767837) (lf 141303419363537))))) (node (node (node (node (node (lf 548883) (lf 141303419347121) (lf 548883) (lf 548883)) (node (lf 128104447402149) (lf 3359091) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933327044768) (lf 105180088500219139439820828)) (node (node (lf 47830836387863) (lf 1153061708313116862) (lf 47830836387863) (lf 47830836387863)) (node (lf 91277957943850287122169894) (lf 119858847760436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1044949476048404616) (lf 53332689952801)) (node (node (lf 4093878293) (lf 3162395) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023605) (lf 139652607492186) (lf 66524816023605) (lf 66524816023605)) (lf 62128917192781) (lf 130857454854342)) (node (node (lf 3422871587) (lf 3162443) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 53332287348821) (lf 68727060930637))) (node (node (node (lf 1679517) (lf 206716307046488) (lf 1679517) (lf 1679517)) (node (lf 3154485291) (lf 3375485) (lf 3154485291) (lf 3154485291)) (lf 46734412128323) (lf 9298167940976811344076)) (node (node (lf 31338296188949) (lf 141303956250817) (lf 31338296188949) (lf 31338296188949)) (node (lf 62125695672361) (lf 1966192) (lf 62125695672361) (lf 62125695672361)) (lf 119860593516738) (lf 141302345474209)) (node (node (lf 2214846487) (lf 3457321) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184553) (lf 136355548954736) (lf 136902151184553) (lf 136902151184553)) (lf 5704933395) (lf 13282196226605860044900)) (node (node (lf 10773348923201055662114) (lf 3490133) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705583) (lf 119311441764505) (lf 1957999))) (node (node (node (lf 3422773267) (lf 2089179) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 1245208) (lf 3020251173) (lf 3020251173)) (lf 1026937276964839618) (lf 69825364451415)) (node (node (lf 119309428007061) (lf 3416479) (lf 119309428007061) (lf 119309428007061)) (node (lf 1080969475564880044) (lf 117660629778496) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15906480331) (lf 1876069)) (node (node (lf 14966579351) (lf 3391797) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 48933972254741) (lf 136904835899561)) (node (node (lf 56627600613411) (lf 3277151) (lf 56627600613411) (lf 56627600613411)) (lf 35738356260897) (lf 16711884953) (lf 69826438291503))) (node (node (node (lf 86321931657363) (lf 16980353213) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 14027382981) (lf 122610245099727)) (node (node (lf 120407194837147) (lf 3244303) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782356) (lf 138552693194836) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 130307497435301)) (node (node (lf 123705863954585) (lf 3350935) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311925) (lf 48934106587207) (lf 1630363545496207402)) (node (node (lf 57727112241189) (lf 3408231) (lf 57727112241189) (lf 57727112241189)) (lf 106115691323553) (lf 53332555817045) (lf 62129856716849)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014928) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 3506547) (lf 97318121808009) (lf 97318121808009)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 1252047977422446610) (lf 141304358969569) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11745452199) (lf 131953475846196) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 12986944728738600517664)) (node (node (lf 10537361557) (lf 3178785) (lf 10537361557) (lf 10537361557)) (node (lf 35737953443865) (lf 136354475212896) (lf 35737953443865) (lf 35737953443865)) (lf 132505178595533) (lf 130857387475110)) (node (node (lf 11476967587) (lf 3457357) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 53332287348761) (lf 139104396091621))) (node (node (node (lf 647215) (lf 1693419987324829752) (lf 647215) (lf 647215)) (node (lf 32438747488291) (lf 3473789) (lf 32438747488291) (lf 32438747488291)) (lf 1459212463857246274) (lf 9298154428528259072156)) (node (node (lf 84628054252200188107210760) (lf 9482770506747171700928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11216124826914795126824) (lf 105565599039546) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 6241755211) (lf 9445746397716005126304)) (node (node (lf 4228112411) (lf 3244331) (lf 4228112411) (lf 4228112411)) (node (lf 1116998273120764072) (lf 139654620758136) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 6107586627) (lf 15638257893)) (node (node (lf 99517413499043) (lf 3424599) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405487) (lf 16711885015) (lf 7584210991))) (node (node (node (lf 10403111059) (lf 2072701) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 117657945423896) (lf 4094042157) (lf 4094042157)) (lf 1468220762757849154) (lf 69825364418639)) (node (node (lf 7969822190145161576596) (lf 3547567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187603) (lf 126456722931776) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 55531981545509)) (node (node (lf 35736342749209) (lf 3522869) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 12544182333624451366932) (lf 16175145129)) (node (node (lf 1324114368627269666) (lf 3408225) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 35738221944865) (lf 51133398278171) (lf 140203907735759))) (node (node (node (lf 117108525670547) (lf 2089087) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564335815) (lf 9371954918371161194702)) (node (node (lf 120407194820755) (lf 3490067) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447589) (lf 125358687682646) (lf 103916265447589) (lf 103916265447589)) (lf 14027448523) (lf 129757741613220)) (node (node (lf 123708011454621) (lf 3473729) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 12617996333166656897094) (lf 1941613)) (node (node (lf 26940786647049) (lf 3309929) (lf 26940786647049) (lf 26940786647049)) (lf 106115557171361) (lf 51133398294605) (lf 13577312605488510795824)))) (node (node (node (node (lf 17717067785) (lf 9445818464106941382832) (lf 17717067785) (lf 17717067785)) (node (lf 101716705222793) (lf 3408249) (lf 101716705222793) (lf 101716705222793)) (lf 5570617411) (lf 121510733455517)) (node (node (lf 118208171532435) (lf 141304358772929) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 1523770) (lf 16040452263) (lf 16040452263)) (lf 6107521091) (lf 123710025212113)) (node (node (lf 12684894365) (lf 3178789) (lf 12684894365) (lf 12684894365)) (node (lf 11511308769138242289688) (lf 131956697071716) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 15101206733) (lf 57731273498665)) (node (node (lf 29139809902627) (lf 3244369) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 66526426865689) (lf 139104396091565))) (node (node (node (lf 1695919) (lf 140754200363192) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 3383707) (lf 96218878664867) (lf 96218878664867)) (lf 14295802051) (lf 53332690034767)) (node (node (lf 101715094462613) (lf 3162371) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849705) (lf 123157785346106) (lf 132503030849705) (lf 132503030849705)) (lf 7315529805) (lf 827491)) (node (node (lf 10805829787) (lf 3457327) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 51133264076883) (lf 132506789404841)) (node (node (lf 125905692598437) (lf 3227993) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 136904298930389) (lf 69826572574799))) (node (node (node (lf 46730922074131) (lf 208915598639164) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 126454038577176) (lf 7315365933) (lf 7315365933)) (lf 14430036163) (lf 123710025195727)) (node (node (lf 1269787) (lf 3178765) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 13134568226422340206660)) (node (node (lf 53328528777241) (lf 3440955) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311931) (lf 121510330671253) (lf 7449976907)) (node (node (lf 127005338427555) (lf 3539297) (lf 127005338427555) (lf 127005338427555)) (lf 11806208974138999439392) (lf 12765570287955625000986) (lf 1144046262788341966))) (node (node (node (lf 117110136316053) (lf 210015244501054) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 136350717116456) (lf 4228259887) (lf 4228259887)) (lf 15638077637) (lf 9371954918370892693662)) (node (node (lf 1286173) (lf 3277077) (lf 1286173) (lf 1286173)) (node (lf 103366442524836) (lf 138552827412566) (lf 103366442524836) (lf 103366442524836)) (lf 13893198023) (lf 61029808365639)) (node (node (lf 1008911880453079196) (lf 3195205) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187757) (lf 12617996332616565440534) (lf 8389501029)) (node (node (lf 57728186064937) (lf 3457387) (lf 57728186064937) (lf 57728186064937)) (lf 141300197728417) (lf 68725718605853) (lf 132507192107217)))) (node (node (node (node (lf 630813) (lf 679987) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 3506553) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 139103322218701)) (node (node (lf 117658348609682) (lf 141304224686305) (lf 117658348609682) (lf 117658348609682)) (node (lf 26941189365801) (lf 1785946) (lf 26941189365801) (lf 26941189365801)) (lf 120410282221763) (lf 123710025113761)) (node (node (lf 14832607389) (lf 3211559) (lf 14832607389) (lf 14832607389)) (node (lf 101716973658265) (lf 131956831289446) (lf 101716973658265) (lf 101716973658265)) (lf 1080987069898670284) (lf 66528037642341)) (node (node (lf 55528357437477) (lf 3375445) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 12691900407449987498008) (lf 1135039063399366828))) (node (node (node (lf 3422724115) (lf 1153058409375531192) (lf 3422724115) (lf 3422724115)) (node (lf 102266125508770) (lf 3506559) (lf 102266125508770) (lf 102266125508770)) (lf 14295867589) (lf 69825498701911)) (node (node (lf 88520954912905) (lf 3227907) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607917) (lf 136351925076026) (lf 132504104607917) (lf 132504104607917)) (lf 100344827939109294114947140) (lf 6913024067)) (node (node (lf 10671579287) (lf 3326257) (lf 10671579287) (lf 10671579287)) (lf 34638576115755) (lf 51132995624981) (lf 136905372803301)) (node (node (lf 1026915284316102818) (lf 3440987) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9371810785588751483038) (lf 136903762026649) (lf 7449927727))) (node (node (node (lf 46732801155093) (lf 17249050861) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 15503909063) (lf 140202833862871)) (node (node (lf 10404224882845128286226) (lf 3293453) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 125358553464916) (lf 29140480991253) (lf 29140480991253)) (lf 7449747535) (lf 13134568226422339960868)) (node (node (lf 10625756950164884652056) (lf 3277117) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570860077) (lf 120960574849172) (lf 7449894987)) (node (node (lf 126455515504802) (lf 3457381) (lf 126455515504802) (lf 126455515504802)) (lf 141300197744829) (lf 14967087323) (lf 1974385))) (node (node (node (lf 954862087519248530) (lf 17249067247) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468971) (lf 102266661453876) (lf 7449468971) (lf 7449468971)) (lf 15637979273) (lf 53332690051153)) (node (node (lf 6241361947) (lf 3277079) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 126458467762266) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040845519) (lf 13208364209916567142438)) (node (node (lf 2885984291) (lf 3162439) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 118761685827734) (lf 8389500973)) (node (node (lf 89464347826477860678582280) (lf 3441009) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 7121298999747529801888) (lf 68725987057741) (lf 141303419363505))))) (node (node (node (node (node (lf 548899) (lf 132507057660081) (lf 548899) (lf 548899)) (node (lf 101716705222823) (lf 3391859) (lf 101716705222823) (lf 101716705222823)) (lf 9445602263833815416992) (lf 105181121531399715726917660)) (node (node (lf 47830836371475) (lf 141304359002361) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702695) (lf 123157382692916) (lf 11879702695) (lf 11879702695)) (lf 1044953874094915720) (lf 53332555800657)) (node (node (lf 6241361941) (lf 3195163) (lf 6241361941) (lf 6241361941)) (node (lf 31339638497305) (lf 125359358771296) (lf 31339638497305) (lf 31339638497305)) (lf 1513262256791076940) (lf 130857454854310)) (node (node (lf 6644129827) (lf 3195211) (lf 6644129827) (lf 6644129827)) (lf 139101174472877) (lf 66526426882133) (lf 68727060930605))) (node (node (node (lf 1679533) (lf 206716307046456) (lf 1679533) (lf 1679533)) (node (lf 32438613270563) (lf 3391869) (lf 32438613270563) (lf 32438613270563)) (lf 55530505150531) (lf 8265136760400524181660)) (node (node (lf 48930482233365) (lf 141303956119745) (lf 48930482233365) (lf 48930482233365)) (node (lf 62126769446957) (lf 2031736) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 9445746397716005191888)) (node (node (lf 4228128799) (lf 3522857) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184537) (lf 138554572243056) (lf 136902151184537) (lf 136902151184537)) (lf 6107619411) (lf 13282196226605860044840)) (node (node (lf 95119098552483) (lf 3539285) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 15101272279) (lf 7584211047))) (node (node (node (lf 82814444134824463330082835) (lf 2089147) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009387) (lf 102264782405656) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 52232909938719)) (node (node (lf 101715631349897) (lf 3449251) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564863656) (lf 119859653066816) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 14027432133) (lf 57731139264549)) (node (node (lf 14966841503) (lf 3424565) (lf 14966841503) (lf 14966841503)) (lf 11584834534455803985946) (lf 51132995510293) (lf 15638241449)) (node (node (lf 56628003282983) (lf 3318163) (lf 56628003282983) (lf 56628003282983)) (lf 35738356228129) (lf 1794139) (lf 140203907735783))) (node (node (node (lf 99516071190675) (lf 141304224653533) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 14564253893) (lf 122610245099679)) (node (node (lf 102814874558611) (lf 3260687) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363446580124630417428) (lf 139652204838996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 129757943210180)) (node (node (lf 123708011454623) (lf 3375425) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 52232775721031) (lf 1630363545496010794)) (node (node (lf 31339370061863) (lf 3424615) (lf 31339370061863) (lf 31339370061863)) (lf 141300197744817) (lf 53332555817037) (lf 62129454063665)))) (node (node (node (node (lf 1597603) (lf 9445818464107210014896) (lf 1597603) (lf 1597603)) (node (lf 128104984289445) (lf 3539315) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 123709890977949)) (node (node (lf 87421443301523) (lf 141304358969537) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 136351522422836) (lf 12819226795) (lf 12819226795)) (lf 5167996995) (lf 12986944728738600452128)) (node (node (lf 12684861595) (lf 3211553) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023593) (lf 138553498501216) (lf 66524816023593) (lf 66524816023593)) (lf 15101206735) (lf 1908841)) (node (node (lf 11476983971) (lf 3490127) (lf 11476983971) (lf 11476983971)) (lf 7084401006900703232156) (lf 66526426882073) (lf 132507057823949))) (node (node (node (lf 148439304618014) (lf 141303956185305) (lf 148439304618014) (lf 148439304618014)) (node (lf 3959808043) (lf 3506557) (lf 3959808043) (lf 3959808043)) (lf 1459221259950268482) (lf 9298167940976408625308)) (node (node (lf 84628054252200188107194376) (lf 9482770506747171569856) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11216124835161333678124) (lf 116560715481146) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 7315497035) (lf 9445746397715736690848)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (node (lf 1116994424494424216) (lf 139654889193596) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6107586579) (lf 128108608659625)) (node (node (lf 125905692565667) (lf 3473751) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 14564384921) (lf 69826572574823))) (node (node (node (lf 84672462880915) (lf 68726792364093) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315267629) (lf 119856968712216) (lf 7315267629) (lf 7315267629)) (lf 1468229558850871362) (lf 69825364418591)) (node (node (lf 7969822186296669536392) (lf 3383707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 131954281152576) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 59930430971941)) (node (node (lf 53328528793625) (lf 3277113) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 12544200348022960848916) (lf 16712016041)) (node (node (lf 96218610196643) (lf 3440993) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568176) (lf 52232909905995) (lf 140203907735727))) (node (node (node (lf 117110136283283) (lf 69826438225983) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (lf 15638077639) (lf 8265145767599913156766)) (node (node (lf 837756402579759250) (lf 3178773) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 126458199326806) (lf 103916265447573) (lf 103916265447573)) (lf 14027448519) (lf 1062977070777794724)) (node (node (lf 123708011454617) (lf 3522881) (lf 123708011454617) (lf 123708011454617)) (lf 95507501207548606221221916) (lf 12617996333166656897046) (lf 7584194661)) (node (node (lf 57727649128485) (lf 3359083) (lf 57727649128485) (lf 57727649128485)) (lf 141300197728441) (lf 68725718605909) (lf 13577312605488242360368)))) (node (node (node (node (lf 11342651529) (lf 9445818463007429755056) (lf 11342651529) (lf 11342651529)) (node (lf 6789194545579406164104) (lf 3424633) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 123709890928845)) (node (node (lf 86871620378770) (lf 141304224751857) (lf 86871620378770) (lf 86871620378770)) (node (lf 16040583343) (lf 1572928) (lf 16040583343) (lf 16040583343)) (lf 12175256455500821782594) (lf 141302345490653)) (node (node (lf 14832378013) (lf 3227941) (lf 14832378013) (lf 14832378013)) (node (lf 106115288703145) (lf 136354743648356) (lf 106115288703145) (lf 106115288703145)) (lf 16174948557) (lf 66528037642343)) (node (node (lf 55528088969251) (lf 3342673) (lf 55528088969251) (lf 55528088969251)) (lf 9298010295745849426076) (lf 66526963769369) (lf 139104127590605))) (node (node (node (lf 13825851550) (lf 140754200232120) (lf 13825851550) (lf 13825851550)) (node (lf 102815948431523) (lf 3408255) (lf 102815948431523) (lf 102815948431523)) (lf 15369543875) (lf 69825498701915)) (node (node (lf 119307280507029) (lf 3187075) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607919) (lf 125356808634426) (lf 132504104607919) (lf 132504104607919)) (lf 6241755205) (lf 6778806339)) (node (node (lf 10805829783) (lf 3178801) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 48933972369477) (lf 16712016103)) (node (node (lf 125906229469349) (lf 3277145) (lf 125906229469349) (lf 125906229469349)) (lf 864796144299262110) (lf 123709622493337) (lf 69826572574767))) (node (node (node (lf 46732801122323) (lf 1711436585126035516) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651620) (lf 131951596797976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15503777987) (lf 140202833862875)) (node (node (lf 50031738724379) (lf 3195149) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 117661971955796) (lf 31339638579237) (lf 31339638579237)) (lf 5436465227) (lf 13134568226422340206628)) (node (node (lf 53330676293661) (lf 3506491) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 120960776315076) (lf 7449976875)) (node (node (lf 95668787273890) (lf 3375461) (lf 95668787273890) (lf 95668787273890)) (lf 106115691421881) (lf 12765570287955624935450) (lf 1144046262788341934))) (node (node (node (lf 117110136348821) (lf 1720444884026638398) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 138549740404776) (lf 7449485359) (lf 7449485359)) (lf 14027366537) (lf 9371950412022486253726)) (node (node (lf 2214830107) (lf 3326229) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524820) (lf 139652339056726) (lf 103366442524820) (lf 103366442524820)) (lf 16040714443) (lf 13208364209916567371846)) (node (node (lf 1008911880453062808) (lf 3227973) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115557187741) (lf 122609976533143) (lf 7315693645)) (node (node (lf 89462576903014139050622984) (lf 3285391) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115288670369) (lf 53332555767885) (lf 132507192107185)))) (node (node (node (node (lf 630829) (lf 203416228479026) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 3539321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 139103322218653)) (node (node (lf 1253401) (lf 141304224686273) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 1835104) (lf 62125695688745) (lf 62125695688745)) (lf 113263389532354) (lf 123709890961569)) (node (node (lf 8117414157133615939732) (lf 3227943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614280873) (lf 136354877866086) (lf 136901614280873) (lf 136901614280873)) (lf 5839167571) (lf 62129454227497)) (node (node (lf 55528894308389) (lf 3391829) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 123709622509781) (lf 1080994217999302828))) (node (node (node (lf 5570207763) (lf 2089213) (lf 5570207763) (lf 5570207763)) (node (lf 102266259726498) (lf 3539327) (lf 102266259726498) (lf 102266259726498)) (lf 15369609413) (lf 69825498701903)) (node (node (lf 101715631349909) (lf 3260675) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607913) (lf 138550948364346) (lf 132504104607913) (lf 132504104607913)) (lf 14027432139) (lf 6913024035)) (node (node (lf 12819095707) (lf 3162419) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 46734814781461) (lf 16175145189)) (node (node (lf 1026919682631049378) (lf 3490139) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019321196232862) (lf 16711950553) (lf 8523735119))) (node (node (node (lf 46732801187861) (lf 17249050845) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 98967321215016) (lf 15906218155) (lf 15906218155)) (lf 127008023044291) (lf 123710025162911)) (node (node (lf 10404368998033204142098) (lf 3326221) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286629) (lf 126458065109076) (lf 33538930286629) (lf 33538930286629)) (lf 5302214727) (lf 130307766132933)) (node (node (lf 10625756967207516225564) (lf 3162431) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723570860061) (lf 990910679573102740) (lf 7449894955)) (node (node (lf 1384489) (lf 3506533) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 14967070923) (lf 62129856946281))) (node (node (node (lf 954862087519273109) (lf 17249067199) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228243495) (lf 105565196386356) (lf 4228243495) (lf 4228243495)) (lf 15638143185) (lf 53332690051105)) (node (node (lf 2214830101) (lf 3326231) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 131956025983066) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 13208364209366475784230)) (node (node (lf 3422855203) (lf 3211591) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 999917878962077846) (lf 68727060930661)) (node (node (lf 97318121824421) (lf 3457393) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 68725987057693) (lf 141303419347177))))) (node (node (node (node (node (lf 141841429446674) (lf 141303419314385) (lf 141841429446674) (lf 141841429446674)) (node (lf 101716168335497) (lf 3424627) (lf 101716168335497) (lf 101716168335497)) (lf 1597507) (lf 123709890978005)) (node (node (lf 1252017190694215698) (lf 141304359002305) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819243183) (lf 125356405981236) (lf 12819243183) (lf 12819243183)) (lf 1044953874766020744) (lf 53332555800609)) (node (node (lf 6241624093) (lf 3244315) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119913) (lf 126458870415456) (lf 66524279119913) (lf 66524279119913)) (lf 1513271052884099148) (lf 1071984270166769830)) (node (node (lf 87650737709102135901454371) (lf 3293515) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472861) (lf 48934106603545) (lf 68726792429645))) (node (node (node (lf 13691617436) (lf 206716306915384) (lf 13691617436) (lf 13691617436)) (node (lf 3020251171) (lf 3416479) (lf 3020251171) (lf 3020251171)) (lf 55531042021443) (lf 9298167940976811344028)) (node (node (lf 84628054252200188107210772) (lf 141303419248833) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446953) (lf 2064508) (lf 62126769446953) (lf 62126769446953)) (lf 5436448843) (lf 8302034753247350751392)) (node (node (lf 6375612447) (lf 3162411) (lf 6375612447) (lf 6375612447)) (node (lf 136901614182553) (lf 139654083887216) (lf 136901614182553) (lf 136901614182553)) (lf 5839151171) (lf 132506789404901)) (node (node (lf 99517145063587) (lf 3359063) (lf 99517145063587) (lf 99517145063587)) (lf 11732417495893935505438) (lf 136904298930391) (lf 8523751535))) (node (node (node (lf 10134659219) (lf 1794235) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 105563317338136) (lf 7315234859) (lf 7315234859)) (lf 56630687883331) (lf 69825364451407)) (node (node (lf 6789122479188201341064) (lf 3482023) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 123158187999296) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 59930162520133)) (node (node (lf 8191210140627843104918) (lf 3473717) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584825526706189451290) (lf 12544200349672429731908) (lf 16712081641)) (node (node (lf 56628003266595) (lf 3342687) (lf 56628003266595) (lf 56628003266595)) (lf 35738222010417) (lf 52233044189259) (lf 132507192058063))) (node (node (node (lf 117108257235091) (lf 141304224522429) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 117659019165736) (lf 15906218149) (lf 15906218149)) (lf 15637995717) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 3293455) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 119861129461846) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 129757943210148)) (node (node (lf 106113677893785) (lf 3408193) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 52232641470535) (lf 1630362445313294378)) (node (node (lf 26940786663433) (lf 3457383) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744801) (lf 68725987057755) (lf 13577312605488510992464)))) (node (node (node (node (lf 13020446866) (lf 8892402629997261095088) (lf 13020446866) (lf 13020446866)) (node (lf 101716168319113) (lf 3252619) (lf 101716168319113) (lf 101716168319113)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 118207768879251) (lf 141304358904033) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 138550545711156) (lf 16040452267) (lf 16040452267)) (lf 6107537483) (lf 12986944728738332016672)) (node (node (lf 14832345243) (lf 3277089) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023577) (lf 139653010145376) (lf 66524816023577) (lf 66524816023577)) (lf 16174948559) (lf 62129454243941)) (node (node (lf 93469629776035) (lf 3178833) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697964) (lf 66526963769429) (lf 132507057823917))) (node (node (node (lf 1433759) (lf 141303956185273) (lf 1433759) (lf 1433759)) (node (lf 3959775267) (lf 3539325) (lf 3959775267) (lf 3959775267)) (lf 1459221260487139394) (lf 1826911)) (node (node (lf 88520954929301) (lf 9482770506746634698944) (lf 88520954929301) (lf 88520954929301)) (node (lf 11216124835161333661736) (lf 117660227125306) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 5436448837) (lf 9445746396616225063072)) (node (node (lf 4228112407) (lf 3326251) (lf 4228112407) (lf 4228112407)) (lf 1116998273120665752) (lf 102157552558725185994768402) (lf 136905372803303)) (node (node (lf 125906229436579) (lf 3490135) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117039) (lf 136903762043033) (lf 62129856897103))) (node (node (node (lf 1220629) (lf 208915598770268) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 123155503644696) (lf 4094009381) (lf 4094009381)) (lf 1468229559387742274) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161576584) (lf 3211529) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 136352327729216) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 57731139018789)) (node (node (lf 53330676293663) (lf 3359035) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026797) (lf 12544200349672429617172) (lf 9150666052579048063144)) (node (node (lf 127004935774371) (lf 3490145) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779568160) (lf 52232909905947) (lf 140203773452495))) (node (node (node (lf 99516339658901) (lf 210015244632158) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 126455112319016) (lf 3288719403) (lf 3288719403)) (lf 15638143175) (lf 9371954918371161194654)) (node (node (lf 981886983952629915) (lf 3195157) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (lf 14966989007) (lf 1892455)) (node (node (lf 864779649745649816) (lf 3547567) (lf 864779649745649816) (lf 864779649745649816)) (lf 95509714830349899919622172) (lf 12617969311018801217558) (lf 8389533805)) (node (node (lf 57728185999397) (lf 3391851) (lf 57728185999397) (lf 57728185999397)) (lf 106115557105825) (lf 51133398294557) (lf 13577312604388730732592)))) (node (node (node (node (lf 11275534473) (lf 811091) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034123428) (lf 3449251) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 139103322218709)) (node (node (lf 117657945956498) (lf 141304224751841) (lf 117657945956498) (lf 117657945956498)) (node (lf 8781505959783715651750) (lf 1736788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 123710025179345)) (node (node (lf 12684861589) (lf 3309861) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703129) (lf 138553766936676) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353741) (lf 62129454243881)) (node (node (lf 55528894275619) (lf 3162451) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 12691900407449987498068) (lf 139104127590573))) (node (node (node (lf 1543675923) (lf 136904768684216) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 3441023) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 53332690034719)) (node (node (lf 119307817394327) (lf 3195139) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751766697) (lf 126456320278586) (lf 106114751766697) (lf 106114751766697)) (lf 7315497029) (lf 6778806307)) (node (node (lf 12819112095) (lf 3211569) (lf 12819112095) (lf 12819112095)) (lf 33539064487979) (lf 48933972369429) (lf 136904835915945)) (node (node (lf 125906229502117) (lf 3359067) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287689390) (lf 16711885013) (lf 8523735143))) (node (node (node (lf 29139004497941) (lf 1711436585126035516) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 14430101703) (lf 123710025195679)) (node (node (lf 50031738740763) (lf 3244301) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 119860995244116) (lf 33538661834789) (lf 33538661834789)) (lf 5436465223) (lf 13134550210374361710628)) (node (node (lf 53330676293657) (lf 3522875) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 120960776315028) (lf 7315677259)) (node (node (lf 126455112851618) (lf 3391845) (lf 126455112851618) (lf 126455112851618)) (lf 106115691421873) (lf 12765561280206010400794) (lf 1144046262788145326))) (node (node (node (lf 810733705035423890) (lf 1720444884026638398) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3154468903) (lf 139649252048936) (lf 3154468903) (lf 3154468903)) (lf 15638143173) (lf 1843297)) (node (node (lf 1946378261) (lf 3162391) (lf 1946378261) (lf 1946378261)) (node (lf 101167217803412) (lf 123159932829786) (lf 101167217803412) (lf 101167217803412)) (lf 14966972615) (lf 13208364209916567371814)) (node (node (lf 1335331) (lf 3260741) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 122060287959238) (lf 7315693613)) (node (node (lf 89464347826477860678582308) (lf 3375473) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197695649) (lf 68725987057749) (lf 141303419363561)))) (node (node (node (node (lf 147339658756124) (lf 2039929) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034107016) (lf 3187075) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 111063963566275) (lf 139103053717709)) (node (node (lf 18143619768341) (lf 141304224555201) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 1867876) (lf 62126769446959) (lf 62126769446959)) (lf 119860593524939) (lf 141302345474257)) (node (node (lf 1302559) (lf 3309863) (lf 1302559) (lf 1302559)) (node (lf 136901614280857) (lf 138553901154406) (lf 136901614280857) (lf 136901614280857)) (lf 6107603027) (lf 66527500738601)) (node (node (lf 55528894341157) (lf 3424597) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956079) (lf 14564384981) (lf 1135039063399170220))) (node (node (node (lf 1812127763) (lf 2072795) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (lf 15369674949) (lf 69825498701855)) (node (node (lf 119307817394325) (lf 3326211) (lf 119307817394325) (lf 119307817394325)) (node (lf 864788446912544936) (lf 139650460008506) (lf 864788446912544936) (lf 864788446912544936)) (lf 13758980293) (lf 811075)) (node (node (lf 14966579355) (lf 3195187) (lf 14966579355) (lf 14966579355)) (lf 34638576050203) (lf 51133264076869) (lf 132506789388457)) (node (node (lf 1026919682631073957) (lf 3277149) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1581121) (lf 15101272217) (lf 8523735087))) (node (node (node (lf 10182836931263069331474) (lf 16980484317) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686309) (lf 1376296) (lf 11879686309) (lf 11879686309)) (lf 127008023109831) (lf 140202833862863)) (node (node (lf 87421711769747) (lf 3162383) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286613) (lf 131955623329876) (lf 33538930286613) (lf 33538930286613)) (lf 6375989323) (lf 130307766132901)) (node (node (lf 123705863954589) (lf 3277119) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977645) (lf 1761367) (lf 6644391979)) (node (node (lf 26940786663461) (lf 3539301) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 999920078253801626) (lf 62129856946257))) (node (node (node (lf 1237015) (lf 141304358887647) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 116560312827956) (lf 7449468967) (lf 7449468967)) (lf 1044953874766020804) (lf 53332690018385)) (node (node (lf 4093911069) (lf 3424537) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542185) (lf 136354072559706) (lf 35737953542185) (lf 35737953542185)) (lf 1712209) (lf 131407277777063)) (node (node (lf 6644080675) (lf 3227975) (lf 6644080675) (lf 6644080675)) (lf 106115557138605) (lf 122060220711062) (lf 62129722662989)) (node (node (lf 101716168335525) (lf 3482023) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 68725718556749) (lf 132507057856721))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34ee18182c7069a0b8269cc8d3003d34de1b183031a6b214c699cc21104d34c63b78d2f96ae2852696c51d1a57016c2a44b718612209a45ac8b516e134a65128d278ee6213a692ca1b11921522691c36310a5348602d82e29a3f08a411785d30ba2035406c8d1d8926123c5b64983943e260a1c8c41b097e110a1c7c39100420e3a68dc62118ad346617282e705fa0d2c2024c798a2e31e25fcc38717f1345e26484c50dc934563e481d30e09344e0b5861d0d51336638b845b1639117e22f8cd89a23133c013861d0f41038e07185de9a1f1c0c686c7090f920752685c5ab0b7a2ba2684c4cb0885341e3e488129a0b0b1c681ca93108a2aa2680c135028210024f6c8cd13da280c3b085cd103933fe3e5850f102533f6190816d019d33ee2df86ac99f30e0c17a4cf788b21c0a67ac7c50e0533ce32c86a497371f245cd4cf18e621c12653ca191049252e4a58ca7104933be15e83fc99db0c0c4134ceb9716208a674c21d05121c12673c8150512202a672c267004d338e46189cb0d1533860d38cdf839a086a66eca3719b731444114cd98f8e1c0a66bc76b0dc9335600a80ce99a718c43454cd197de284a667c31f1069333618f8832999727543d688cd146221e2664c8cd134e15aa663c84f198b2f7451148658dca21942aa4cc38e8220da660c36317a92f0e5e1856a9357285c4d54cbf8b8620ea5c1cb830ad532f651989a69977170c41a4cb98b8620da65bcbad13a932d601683a7196723944fa895e996306d439f86e6995f0d4c656c76f10a123de47b8a1f1215316e26c8c5a99570c5461c4ca988b6121a603c315180d329e4658a1c994b116c2bf4ca386e20bca5f3cbe7104d328618a82bd07f5327e4e388e9805a23044744c9d86b20d0a64dcc8710dd326629286310ba5325e4668a31192b1e9c4374c93933a289c4e54c919036152a647c62f0d1d32363c68026924b232c4924c8b97ce2092644c7c110dd248650b8920990f2f744ea4c858e9a20da641cc7710a532063c58c7f887e1b9263ec7910f2604440134c7b8f22205263cc78d1029315e3c88c5698ef2d544a24c7596aa267a639c7ad18e31ac437a4c6f8d621be2636c6b90ded31ae35887ad0e1e1bda634c63b10e5319e22d870298cb2f744e44c63852200d2462c8c513992df65be8a3098c31cbc4184c5f9286259a62ec68f18b7136c4374c59863220d24a1ca271285275e51389d698af1e4c013490193a224025f0cb510f5a2f8262ac74710611bf63db86fc98a710ec2aa4c51918a2852627c9351207287c4814c4d942a285c4b44c4b88b615ea624c7bd10e1311e01680dd11c224165108904988b1df43878baa988718ec620c7b710dd30fe2b584e510dd30f63d9886e9877284432188cd146221ca61cc2bd080530de17886ea986b11040134c338a3a152a491c35310a5231e4638922986320744a08a33140530be3a08830985b10dc2aa4c2b8f2e009a614c737184f0c8c4194c259056308e4298c219426307e5138a24983b179c60dc8c3144a214a60cc5a7182f22944184c15863220ca609c5ab106130463a68bec981f1d345f54c0d8e9a20c2605c63510e530262ce865b0af1301e15e8404980b0d341a04c038e9a20ca600c8cb12952ff65fe899c97ff250c5fec8c317f7284c4134bf9870a009a464c8c913452fde44c883493b7276c4ff89a097eb0b945f9c9a317e327444a44bef944e26725f6c5ab106d2fae18e883697d32e144a34be794222f964668a31176d2f8e3d6882b17c321c45efca1117bb28cc5184bdb8dea2f665d68a1097af285450b89fa97ab179c4294bd38d621b5a5e8ca31119a2844413491d941e24725e7c341129f23344a74bcd88b62ed25e5c73d087e12225e4c72910612f1e2db8830978b11242b584e70de92f0e4d58bc1942e28da5dfc319177b228c4194bbb88b61c225dcc8e312ff283c4bf4bb78f6e21c2320c5250c8211242b54bb58b3e15ea5d9c8930b4a196c3564b899712250a5d8c8a110612ebe163835905c12eb651989e097571ac436a4ba980da155a5d3c37f004d2e9613782309747102c2548495085a260c50f897097431ba437384cd0f1e009a5cfc4f917212e76359876d0ec52e6e3e3803497331acc3b98760972f1acc3b98b5f0ec22e565118b93946627b25c8c29500692e3e3598768971b1e945834b8b93ae2e265138a1293cf27fc4f34b5b96b6001a5c3c04f0a912e1646389da97072df44d34b818b0215dc5974b7f916e001a5bec8cd13352dae003819f16d52dee4708b79803e2dde45c88d496eb1e9437b4b73916a01545b8c8b3000d2dbe02e8b6d800e2dae00f88b3143e234a5b4c71b0da92d9e016850516c72d8c46f4b65934e2334508882296c7287c4c74b618efa2d7e1b1885096bb116c2bb4b5b805a22dc51088e096b323840164b57909e2d564628a2896a7280c5198a1096a31c544124b4f8e3620925a6c43f0dd12d2e039855896932a845a3c71510452d160da86e8966f2a2438a8a8a966b2cdc59a4b4386062a5259bcb37036a2d0654a8b3f861a297a59ecadd0e2a2b7a59dc581165e2ce621f8554966f0bf41798b35952a0c0c53c4b3396662c5458e870f16452cce5998b110e2a2c4a599c7110e362c6a598caeb0b122c12597cb2f16622b542c48ad89663163c2c28ae8965f2b8457885831615) (q (ReplayFast.packedGroup 6 0x32da692c3091a492cee40f8b3a8df31ac437c46fd8d721bf265fc327197d3b4e39583b8984f1d0c6134e81864e3a026d0c7131b4133663908cd89a27227c6894ced8b1233b2768c74117d939be18a8e6e974b09045d24e33897e38ca767c743106d22ce35886bb0d7a001c0d188b3143e244a766c15706020f3a765ca371be53b266e188709d8f059c2024ec589f613bc4094ec3901a13c440a49f393fe27ca760c20109053afe2d285769d7b31444134ebb802a034275ccbd11abd3ade6cb88269d530b844a2ca17128927be2928bc291c3289c4f748d59d5a1ef401688e114422354754877b0ef2007a75ac43d0dd93ace4138a25944a284a758c52515a93abe082885291bf237c0164ead8bfa3aae1b588529d532144427836b06d217ec00f4ea78c7e21ca02bc05706d60b8a752c10505c5236e00f89c511b53a8e3218ea18a4a15aa074c0e9001d3a7e2f38ad69d3b203426488129d3704e42014e99983e26a274bc6350bce36da74ac16b080132ce659802c916f22dc0034e938bce36ca748cadd1d1f1edc5724e8d85522dde00f8b77126d3a2e209844a92eb283c4ba4e89932225ce5108972997f1d3465f4e878092042c03d4e85802a031a741c7a3088a1c0a740c0150b86033a73fc5e7109d39f63b78c951cf733144284e798012012c11c8348944b289c51288509cef325456f4e758a261a9a739c63518812d8e2838b630059382e31a8e0a9ce313242404e6f836a328a736c62f0aed39ae14c81c1042939a6099810902e1399e21084ff090137063be8e6093c337044f04e658a4a2b5a731c8a70a32204a730c7e910a2397e60f89f8991b10f4372479b8f1e32323ccc799004a1e6a72ec02d11be24d24bdca1f12f5396e36a86db0d6a10aa72cc71d1af1395e4388e55873a2a52729c02300421e721dcc4590e110ede1dc802f076d394651489cd0bfa214c07f868a9c9f19344394e4d86920a3c11c4e4b8c42187c01342118c361874013420f8422083c24446398c721a3c724c4d70ad5391e44488309c8b160c6ba46f98e2220945ec86f89c870bdc179811700f139064218847157d38fe4448d98940b281440e4e3d83521b9a71dc2b30f9a204a71cc261071938de1638a929c6b16842ab4be9833a2fa46d048df943e237a5f4cbe905c138ce20d849c996f1bd465b86d29c63045c62b4ce3903a338c2b54e2f805a021c47289f511f538b615287ee9c570b1c1704e29813e35c2713c2a70fdd2d5e36989d996ae2762712c70f0da5388e4278c750a8d267e50b899e9c43285c4ec4e1f935e274451d886e91ff285c47f4e1d911a20d270dc8a318b1386641a88370e8e22ba6cfc6b10e26367a6e3c77d18e6371c4274e178b3e2d7270ac5a50d59384e1cb84009c2306d410a4e0f9a622d42706cd31104926b62b586f513ce26b2705c8231c132f7c4374df19be221ca50ac825142a285c51b8c4092d727f44b54bc1903a21bc5e08a069c0f1c3c6398d8f10e5381631a8c949c07363c4374e018e6a20da6ffc1cf0e0934a65138d289bfb248c6fdcc21104937e63d188709bef1ca43824df5944628c65198a311be71e9c4384df197be20926f7ca390fda27f64ff89fc9bdb208c6f5ccd10a8d37a639586e49bcf226c3564de5836a1cb43744bf1942620aa4d1c9a317e20b8a6f1c39d10e137863b68ddc9bbf1cf440a4ddd8d661b52471c8e30059376e69788229bb31c9c3724dd78f462042632cc650d15273e4e889ce9187230c5128db2972b2e543b14dd5984221626e9c455083d37463b787e89b9f0d644294dcd997a27226e5cb4f1b931df46974dc7975a288a6e2ca2f18020b826e1ca311b8328cc4fb4c97909e325c5114dbf998a214a6dec84f1b7733144374db98e42365c4124db7992a233651888cd1b6b288c6d9c76f109d36c63b78c95198a21526d7c68b1b5b214c6d5cc1f139536a63d28da78d721bd2069c0d30ba5368e0278da287870f0c34548c58b2a23126d2c32b00e60cba6d1c4210ab136860ce8baa9b3f067436b4d9d8b1e208a6cdc8951b331d1c6094bb9977200b26cbcc971421365622d87350b56121a6c9c58f168d36462c88d7e9b1f28dc4f2ca1713c9363639a88309b1728ec46485468a870b942a186d69b13164c02d8bfd97fa1522692c59300b634944144d878b260c3c4134d85869a0d0a501c8cd14062072671c9a9144e28124cecce31339360e2108480918b0c3c0ab88270d16231450a4d818696214a5c1cb831ae12f4e0ce8bd2934f269c46689c90d1535fe0ab868a9afb32f45084d7b888a12026bcc2a70fd135de3d1880e9aeb14742a34c9b8d661db43d38c9b0da935ce18e88329ae314742a44d6f829a1a3a469c01f092a260c4694d6d99d61b526b5cb8b0da92d4e40e8b53105135a61ce8c0a9acf2ffc174496d947a0f3c465c8cb12d935963ec88129ac71edc37a4d618f4e357e31d886e9abb2d546a14d5b83be1fa25aacb5513b1356638888229aaf1c344114d558f6e1bda6a9c7a30ded354638f88229a9f149c45a4d4d8bee213a6a5c383065d3526290852316d9351e359877508521b4a6a2c72f112a20ca6a1c77310a12dfe359876d0e361b4a45bca21116d22e645c842716fd2dee0aa892f96f600b2460c92f092a23044c44d418ed21d8c25684949a7f1d2c40a4d3d80ae0b8a619c05b1865) (ReplayFast.packedGroup 6 0x22ec3ad8f50867b0cc447b8ab11dfa0cf45788af514ce2a04183871f1dea06741638a131422275c4a18bdd05c221cc437835706aa0e941d186b30f7a3d5e36a8b590eea2de219ecefd1eae2a4452e8a85151a2a0c503871f0a4a1acc4118e0b142628444ab896f197a2f7416682cf0ad615b443984e5025e0e8c19e88e30bb2104445d4f579dfa0b1c3598f57160629a457f819d060e1c7c77a8a131422275c4a18bdd0daa0b84439886f0f7a1dd43bb83571ebb0e947adc3a3125d3d5e52f82c70a4a280c5088aa51deb0c1c77a4ab19dfa2a645588a9a917b018445e88f29ea71cbc4194ab19ea629e42c085251eae162c55482c715620cc47708f599e7e290a7abc2c7161e1acc4b78a3510de32543db8b0918c22c1a7a9ca9d1ea629e27aac0d916d93d4e52f8f53058e1494359896f146a21cc5544f3f8b763cfa7a9c19d058e149429886b3140624444b78ce3139225044988933146a26dc2b68aa90bcb04bc1d1886f09ca236446f88f3121e17942e9868b01aa3d4a2f2c2c70bd2179469c835505ce38ac01b830500c13d4e19a8159060a38aa7a8c03f0bb13d3e575863115f13d3618382c70a3a178c4138a131422286c5f7896f197a3d2e4e7856b1e933cec3444f2594d22bfc0ce8307104e3c945094f2d904e3cb45094f478d722c42003c42d000e25e279dc41509ae15242a38055095e3cea7a2c2c712dd3cfe1928834956328dc35988ea91ef2ac441e8ae3157a2c045868a8f15e629d458b86310b0623da78ac93f1726347c3b14ab19dfa3c545598aad157e2ad453d8ab1155e178c28f85831e7e2fbc4ab85471ae2174c2e8842700ba01547a28931197a28ec4e4887310de1a2c09284e105023c2e78580da9e8b15ac2b68f3d025225bc06d8f43859222ec4834f3f955a2acc2c18ab10a3e178c4d489cb146a15ac2b686890d1621cc43784d702460a0447488d9130226544848f410ba626ec4cf85471e7e10a43d685069e83048c01f80f501b53cfe5568ab10a3e2acc2f18547084e113278acf1514f13cf635886b71e553c5654b8f15153d3cee216897112f622d479cc6bd08993cde1d1839d1e213cd61d18e2e9e2b2a6c52f8f151532160c54e4f2f92de28d278acefd15322a7447bc51f058e178c79789a9139615ac2b686890d16135c0918f1505fe0c1447b85d31376267c79488ea91ef048c06a80d902b223dc0434f1589ae067428f8f350d6a1adc794899b134a24fc60085d30ba238ac06a80d9094e3c52794c6b70d6a1ac46b880551e513cd60ce851f058e23ac488881d1376232460085d30ba235c44db8e2b01aa129c02d83551e670564798c8bf121d3cbe28f82c71e5b1acc4b74f2b89ba3ca62268f27800e2602792c2c717de250c4b782e51c561ad435b805d00aa0d5445a8d391e4717d4790c4290a8d3c7e35c896e9e3b2a0c3188a809e372b5c3188ad49e33178c6b84f17949e3c445264f1586aa2db2789c90b02b13c4628f85e30d121a2c62d88d9121e056407a80fd0ba615244cf89ba9e1f38ac4a08f0d8d66280a785c90516b13c262f1896f1e0f1d6c2e84f058a4a15b2781cf03061a0c0c52e4f0394c60c1c53e4f0194be0c1c53c49b7869a26da77ecefd1dfe2bdc3218ae89dff18d431d8ae69dfb2c3c57a863116053bee58585e715fd3be6333866900693bde27784f7090d3bd6413882516621c7c535858914cd3bce2818501125d3bc62388477101d3bbe03a838105e93bb652f831114853bae3b98a9e9dd32c3c2f38b029dcf04e40b84ee5851e0a4c0c741d383a61c2a771c7310e05355635c8d549dc32a4c76fce5510e531ce6398edd8ee62c6276dcc9515453b663d2876098e72f8c58c4be98d661dcc3694be38d661b4a506c76f0ee62c4a337c02f0ce519ae33780310cd528265068a0894671c743908b14944f297c1858a429443162c3454a1f960a16545284a17953e27d453c4a0d941a2ba42c68a4e941f156408c8554941b16242ca8a4a941701cc06549c580122712504cb0b15e2162c52b4a07950a2a042c48a8c940b31dc42849ff8e4220924fac19d175d27463878a6e938b01b44dec2f705ea09940dd49b98b6e38024dbc2c705fe067417049b38b6e330a4d7c15706160f4a4ccc19b1755265e3898be8931b1c545f149638e1e31ca00fc963003d001e4b180069277258c49d491992c6246247ec96311f923d64b188f4805b27140164987938a261a46cc9f511b122fe4fa88be917b27d445e497793ea25da45dca0f1175262e50789b2922b283c48a48f9941e23e2478ca0f11e1234650788d085a32884168498594422612494ca21125123be51088ee91cb287c47248dd943e23724aeca1f12b9249e50f892691d7285c475496f944e28124abca27137125465138950927f28cc4db425592de095249ec96f12ad13a64e884e8808b2744022493393a226f2498c9d1135d12ee4ff84ba850727fc141418793fe061a40eca0d10392446505881c91d7281c40e48e794122072297c9990a5d23964cb852e89d3263427444bb931612ea168c93f05a1237649e82d0850724cc1414255926209520c3c911030d01164758044805b239c01648d991ca00b200fc8dd003d235e46b801e917f236400f4007917e001a45ec8bd000d22ee45d80069daf1c54386871914e23b560da8b4c9b8f1c3c6e34cb78d62))) (q (q (ReplayFast.packedGroup 6 0x3e3e5918f8f163923962068a9f11ca0bf455285a1106923960ce86b3058e3c442d08aa4881b0b1c298855f060e3e4c31a8af90d66067438f88251426275c4a1896f0daa1b5c17082e5007a1dd43bb840d06ae239469c4f939f261c3438f87191efe2c427c9c59f060e0b1c4128a1314222f744378c950f6e3e4c359819d1e213e4e5898b111f1f1cc47bf4f8d8b3e3c464eb89430dae368c1724a15867a3c4450a862f1f1e2c3c5358af716162a1418386470c92385c7c68b069ef71b9c7bd8ac69f1f28547c78f918c6a2a6a7c7ca150c5e3c4419e8b2b14ee2c0c54883070c6618dc70b8b211f1b1c644128f8b9426061c50c4f898d7e3e06295896e9efb0564348418793ce0b1c35c896f0a5a14ac64986f70f76238c45d822f0326061a649c1c503862d6a50acf11067a28545968a911efa3e045958a77060e2c8438c88251426250c163843f0b3e1564649804f1c960b943cb81910dd53e1e46f89709efb1cac7bf4f7b832234ea5a6ce0910492856788833d169a2a3c53a8b29060e3dec58f871914293dee3958f7b146e31444128721164a385c5e6845f1ef92d365a68a789f0b28dc6288f4a9f0710fc5e6845b0ab202c42424b4d969a3e0621f859f0aaa392c3cb86e4969b2d346208a3718a22a947a6c70d1e973c044124b4d9e9a3d2c1ce8873146e28f44a288cb1f0234ec0c88b4c9f030d345398f7105fe1e2c7158f7783221b9a7a5cf4d1eee3dfc7a54f7b90de1e8c6334f4b8b020b1c58e8a6f1e960c1c51b8945087e15542ac8e4b009e1e5c17281910dd93dde7a68f77146e31447bd8f7f9c2e2f3463384fb1efb050c3384f7b963a29bc7bcc307104d3dde7a6886f0f46319c7a54f758dd21b9413381b89ee71e2c4054f4b90de1e8c56585e50f16202c40682bb1c96345c7a54f7194e63db45914f51854e0f327a6c70d1e9a28dc628872b163a29bc18388249e9b1cac39e85e49e972fe44344c939926155a7a4c3551e6f06641704f119e220cf24d7c2a7135d3c462d08c2e9927155402786dd05c60d2c43445e590de3254269c7b716350cf619e85e509a62a9a499c5830a3a28dc51d899f13563d2c47544d38d863bf42698b2f12662cac5878a7715ea2b945818f4d152124ce2698b2f1dfa24cc56a8af114ce2b9c5408ae90a3e178c18388271426284450d8bef12ae2f744e785490ba621cc02d80d71e6d24ce53c8efd09a62cbc4998a9b153a0b1c3618c930a4a28dc51d899f1356314447589cf0ad63d2441383071e222992649c52510de1e8c54b85e31db61e2c40586e509fe10843448c930a8d33266648a10926724cc5428a8d1ea22a0a499c70d058e3dc429289331616208c5098a1112de32f45ee856b10de1bcc5838727192a2c227b8c70d15ae2bfc28e8823142628444b78cbd17ba15ac43786f315f61c9c64a8afc92670b1c38686c30a4a3dc45e089329ee3149451b8a3b133e26ac62888eb139e15ac4118f4995c23c462f18f4892670b1c3868873074a0e8c1ce872b0a4a2c7449988230bc6286c69289cf1e21134e2698aa89edf347c1a044d395321d0453c8efd058e134c2c08d8d126614742c18bc1160d24ce56b8add0a4a2f02269ca9b153a0b1c77e85251782149477e8aa11b1a170c26989a917de290c7b78a9689a72a8429282c70ad615b42228ef50e121e8c149886f146e23ac20a81d5052605dc0c489330dce22dc3c5897d0fae134c2264f6f80b623de2f185488bcb0cf447b85e5154d3d864658a3c8bcb2aa453c8efd058e179457b8ae90a4a2f047b08b068bcb17942c08c2e9edb0a9c17f83cc9ed70c9441d45e59dfa2a642f28a9a9ecf0b8c1a18ecd079e03d401c81211ecb037403088f1120d17962f28a5e97831ae43db8bc0917b28d443745e58a4a0b1c29885e5073a0bfc1a68c69146e28d451e8945135623ac4a888cb1c560b8c2b5856d06863b340c98037082a035445e45e58bca3d863948bc69267020452145e58bca1ae4565893316361e2c39d86e5088220c45fc855110d124ce2928c95146e26ac2b584450e8216dc21f893299031e8c40549339076121419280168bcb1494163853119c625bc5018911088a26a44e58a35128224cc2b6887310de17943d181911dea32543db8c8116353bd6394870299031e2c39d86e691ef14c419e8efd19022c045868a8f16522bcc53a8b2d0a4a0b1c1838589104e284c508894312ae25bc5ee88f699033bd45488a5d150a2a345418a0719022a2c39087a71c1532066408f518e1a382c3d387b715161c9c5444ef595523bf47a88af114ce0c1c77a8a3718a220943868721087e3d7c5774ef590de32543db8aef1dea2bb27a8cefd1eca3d445358a730b123d8451b8c511ecd3d8635c8c9514de3bd45384f519dfa3d947a88a3718a23dac5858307104a27fc7b04f6b946e314455283070b12209a7b4c439083d3d467a88957153621cc1d183a510de205c35f86c10eb61ef42ec88e301b222ea47bc30710e60e741d183a510de205c2c488271422286c65e89cf0ad615b420a84e511ed3d961638f6514d629cc53485890a4a25bc5098f679e02209a7b2c2c71ea225bc7b1c52515353d465098a351ea20c1c413882513fe16247b0c70d19022c227afc78b0dc93d464378c950f6e2c8c58e8ef58f161c9c63f433d867a2a7a558c29d0fd923de47185e50326) (ReplayFast.packedGroup 6 0x253c3ae8340979f3d241238bcf12811d561a0875510e13fc6625845f18ce02443e480349073171416383590bee373c5148a23128a253c5ee8343068221c44398c6904f618bc31f863d1fe240a42c085912056299c46c89090aee409422d82fd14de20e43d6874714e140ae514835920560bfc521833d152940ae4a282c705c614dc3ae88eaa05317dc6e78a2317ba21cc31e863f10e20d64163894f068209ec1a18a29128a267c2e2901b11b22d6448480dd00ba0b9c2a4817b2005409e02e82e69fe318f431f85f71b9e28a46288ff114e6408e7808fe69fe317147f89022a04b0b1c7e382e300aa0372811c5f71b9e28a44a2899f058e0d645ac89052036037402e82e70a92064c801501b8a4601542a4501583be406c80a8a9c987f192c61f502189ca15aa5e1c64b1786322280aca5f1caa405418290210b060cf45215021a02a0c142fb8dcf06b2290c5118bdd145a273c7f48a29135625144cf82c7204206741738055067a18ec28e8f350ad9408619e863b0a3a1a242b58f3b140540562fb8dcf145a273c5118bdd145225144cf83a3074a0b1c1ac8e2b1f8e3d24171819300aa016c80a8583203f290c72a833d867a2a6280dca5f20362a7280ec307058e0d645098a11183e250c6e788511ee638ac7e382e30972064c02a853b11ae22ec35f8a02a0373fe480b50198d1621bc344814909b60ffc20188df04c2242c1ca80f302b1405e2fb8dcf145231447f38aa4a02b108c7f4c63d1fd1108e46f842316b1404e54587ad151140463988c66a01f1ef443744239a72108c45b500d930a2d6245cd00b14061b5c16688b8a0171adc35a88b6a01318ec7e550078f4e2c22802cf8f1a56400e2908523116d3cd61d28f3498bf0d3462f50018b8630ba7ffc51d15e93ff64d18d709ff7280c4ea86d49ff30c1c5524c4b8b5a312a7fbc7b716393fd63d38b2284ff09d413f81f69fe7148c02a8bfc8847148421185469fe3163c5524fef904e2a927f6c5ad0af13fae21086ea9fd3316c3444fe78b1e209a7f2c01f12f210b27f1c5ab1b193f865ee8ee09fbf1eb45654fdd992a2b327edc7a716253f663d38acc867b0c9419e4fd78fce07b43f54fd58b8636327e9c7e90fce0a747794fd1920e3f3445d4fcf8e7620ca7e6c5210d7e23aa62fc05b1d9a317c1714fcb8a3a15b27e4c34d029e0f3a7e3c2c706ae3f1602e82e29f8704e42004fc185c603dc1a14fbf8ec612b43b44fbd887e156a7ddc7270dcd3e0e41288270e1a1c7c38c85810b12165458b8b1f15e63e0c52c4fb98efe140c3f34fb78d661dd43b14f578d661efc7ab4fb582b21a327d9c19d0e3e37724a5c19d0e3e252c7154fb1833a1b6a7d7c94518a20b8c413804f0b02155a0efc1df1f5b20fc5534f67947a232c51a8951146e2514163839d069a3d9a7d5c27b188d3ea647888e29ecb00e47b24fa18e3a326a0efc1df14f13d6e4b78f098c92191c7c486c1116e3c22792c51f104e284c5088bef12ae2f742a385d30ba221cc43780d7095213847ad4f099f422d62206c7bd16b1077e0ef8a9c867b16bc41a41df83be2aa20fac2990fd9077e163840d067a297c0ef83071e1218d431f863d15ae2c04792858f15f2209c5098a191422286c5f7894311c2231c5ee89cf1f422d6447188df121624d40fa896f1ee63e3c69585470a92103c02e805516f222ec257817f0d2234ec0ac4f8f8bf217d45bc4f73860e3d261638f4883eb234456b858f060e0b1c40b85210a4622ec0c98d3b05ca38ac02e805b0a760d540ac8b790d2213fc253850300222bf4156873d03ea3dcc0c087a30ed13c2652f8307152e163c4138a1314222f744378f091e4a2be43d18c950f6e2bf47c78afa9e4b0c1c2c788271426250c4eb881f058e067438f8f251f4f0b9429ec8170a7a1b5a784c86f12ae0b1c28f8f089f4b2094386871f0e321c8456d8add15be116c633878b0f921c243738f07831207520efc1df1f223c1a7d1c40f08593e861d18f978f7e21c278bc19303323522783ca9b154a21bc439839d07460e941638a970a3e178c7cb8f9b0b0216bc78b89cd139623ac4ab8f069f2f178c28f82c7060a016c695899b134a24fc60085d3066a0b8a5fac05b17ea34aa0efca3512ae28dc16381df15c22bfc28f85e30c6a23ac2e985d101aa0a6e06c80d7082e28d44ab8a3d1a3e1b0424784910eae22dc45a8d3916b20d540cc829b04a9077e0ef86351f2d077e0ef8f9795ae3e5c57c8f9f8b5630ba7cec5210a4622d27cbc2c70d66067451b8a3512de16ac4a28e21106220d438682fd0dae14f417241df9f2e077a7cdc835152a3e661928a4283bf28dc4cf81df0b560b1c4188835152e147c2f18bc11a563e641928a510e52294a7cccac90e522b2a0efca3d119628d44ab8951146e27944a282c7073a0d3417f8ecd06820f3471581ed054e077c6aa8f990b5e292428f85e31a3d3e664188a9f0e521cec58d4f97946a0b1c359896f1f2b147c54b4f8f8e4e319a695c5911a55103654e840d14f137c629688ba942b0e741868df0881b103452f48e5874a21ca206caa9142a0cf4163840d11ca18bc31a8af915fe1acc0ce85a11f2615dc41a870d088a0bf478889e31ac6385c57d48e5881a23943868f93162a28cc3898f8e9f27168441848e5881a2a7c0ce8c9b11ca28d443787b70b3e3e3c6c68d991635)) (q (ReplayFast.packedGroup 6 0x2ffa7becef31ef9091e1ad8851048e0d02558c7b51561413e1d283a316b126663c48998a0970e7480a50458b2a209a050c0a114f140ae39e86e6a03321cc1d183a510a6213c3448fe906b612cc497434586820d1416780dca02b0d4c7cdc157079d02860508aa883f7027c34541df8b122bd2050ca5f0142077c0fd8f9b15393fe660f8dce83f72a740fd830505fe0c1c17e80a103be41148158ff91536179c80a8dcf145a273c5118bdd07460e941cb884b0662406472a4ff99ff207ea3adc51f0eb53a7e2fb8e9e83f707ec52f50438a3e015447585d102fe410a0fdca9d0142077c0fd8f9ba0922a6a789c827104a1624386871915ce3dfc57d41fb83f630045178dcf094f179c54d41fba0960e741d183a5058e0d647158f4905c6064c54d85e70c6a373c5118a2d127e2f744e78f13206601442538581014a1a3462d8ef316b207ec45b852b17813c4e6e78a2d139e288c5ee8f130b023e6a789cfe90d16237c07e8f12a097411416383591536179c6e78a29128a314417189f5009e412c55244a78c6a3fa43448b5916f222dc253852b0ba1413608a80d0a097209c2c0842f153d41262f386351b9e411e6628872a08b2a5c16385f71b9e28a4511893f17ba2a6c31a851f10de1d6e2e8875b11d5410e270841716b502860508aa8a08304bc09280aaa07f1ac438986d6a07b1d644b740a181422a7281ac94512a520e630188bf137d104e25c860313821dec00f40a19072077c050841314bd241e46b89151a86068a209c2c706b22a5c48382fd060e0c148158873146e28d44a289ab12a20d0c1a08c1f0b8a0b1c1ac8dcf1d5a21442fd8247154a20d42c08c5d11ae22fc4788909082540ae31d8aa518ba20d2483ca970b8a0b1c1ac8fc1120e2f3e7e082c706b2373c42885e10bf62f3c80f8873146e28d451d894512a2273c1718343009e155c2c08b792056264401481210ede40d280fd01f1f830b1c1ac8fc0a073171416383592072241e5148a23128a253c5ee82e3068621cc01c863f01ba241c478903100c140ee2ca8b70a073171416383591b9e21442fd8bcf203e21cc51b8a35147625144a889cf05c60d0c5bc88d7007240ac4c888f100520484030876f154a165481ac5070d1d104e817806101ba0b9c09481930ae215b420988ba9f833ab45148a23128a253c7e050339d5a31dc02b50318c7a18fc1638359203e28a45118945129e2f741718343068221c40288faaa03f18f431f82c706b2373c42885fb179e2de45ac87bf10e228dc51a894512a240ac1a14bcf858e2f3a7f8c5c51eb32b841838f59104e20942ca8b2f0e1a1c643908a4915ba3fc456f4f59858e0d645098a11183e250c4a88bdd1b9e3ab41a188730bf618fc81540a18142297a391ca2d139e1a2a050c83903be02843918f59152d40562c088349eb30c147ac8e549fdf2d5442849eb96f225545ac472383be20e47fc80a089770aec40a444f83320b9a050c40d0142113c1ac82c7128a0b8c0278581152e156421f8a16889f28a451b8dcf0cf2113a0fdcaa318c22a82050c5c5097607ec1ac82c7128a0b8c02880571c56064c4fa8f491242207c1d183a50e4628ac5118a2d13e62f744e7848d10de028469c84e98f7a237a050c86f073a0e8c1d285fb1fd21a2c344802d01423bcc48f893913d613a2246c3a3074a18f443688e316b222ec5bc848d0ef21afc3b0472386b20b1c4a282e300a2015c0278f4907460e946e788510bf640ac69c903111be18f43918347127a28f480a47238bc21d644758527152e38d454c41fb928a0d6416382e3103e17143918a2d139e07ec2fe80fd0d1618ec80f4c5d8b4216ec52541fb8e4628b44e78a2317ba25147a4839d07460e940fd89558c7a3fa462d85fb1e661a3a0fdc359128a38ac0c989f5058e0b8c7a4892111b200b44718b5911e6243c48f893913d623445bc806102b217ec01e869111d63bcc35c82ad002207ea391c359128a0b1c1718f49073a0e8c1d28dcf1d5a21442fd902b1a722de445f890d11e60564030803d11be23ac31e8759068e255449e89cf147a317225dca292069113e819886e881b0d64163844f14522514171804f1c5606444fa8c511fde12ec412840d0e4203cc62888250e1a1c8a81bc43f0dd91c8e54f8ba1154512ee2c08ae1162a10be21f8558881b0d64514894513ea0b1c1718f49145a273c5118bdd129e28ac1d183a5085e17ec33c8b79081a21ba217c595073a0e8c1d2842f16f224345ac81590c7a316c346442f8b2a0e8c1d282c706b210bc43787bd11b223cc030803d007223ac3ae8346885f16541d183a5058e0d6431e867f11b223a4479897900c21de4001803d007210bc47583470ebe12ea274c7b7055a07ee39181cb03f5113e1d183a5058e0d646e78ead10a217842fd9035128a31447a482e316f222fc027897d11e640dc2c086790d0a13a42ca8061000600f4475844f16b113a62ab8ae0889f20942c48719089e23543ab886f09d228ea81bc2c706b20b8c02789f5104e2b847de8b14a06b28dc1ac88511b9e17ec75683a3074a40541d183a50c7a2d643bd8b78a0670e8c1d288d4a06338ac7a4819316d940be294803f0ad940b621c8554a0570b1c7a482e3117e00e448480dca02b2354437452f800200142974bff97fe3dca41ccaa903be405441c8a9ca0530b1c5148a2311d6) (ReplayFast.packedGroup 6 0xb1c514893f0eb639da227cfc1145a273c5118bdd10de253c514894512420e741d183a506b20b1c4aa8019003a06642278f65152e01547da904f11d2238c8398905132a234448e868d01ba004428383470f5a0a8c3f08225039607e27dac7b3154525567e08a2d139e288c5ee886f058e0d6451489451f9239dc4aa801b00ba0b9c0c9819d1f46413c7f485811fa13e8e4cf8973200623ac7d1854c92ab21bc1638359128a0e741d183a512aa16047da819d05ce015429b88eb20162434827815909b61a324aac955206341cc3454fb59fa23ed45514fc98bfa3f2280fd04f1f9a22da7e8c7b319862c4a7e4c5fb0bee3d743d98ade9f83373c7b2c5f7152d31761ac82c7060a31745148a23128a2f74171805b1ced31761ac8dcf179f21442fb876f15bd219614d8359058e14c462e88650c6a18fc72a8fc91fa23f045e78a29144625144a782e31eca0d0a7e8c2ff15293f261638305206618d481848658a623954824886510e537d6293856a98bb103414d80a11f92228c80f8fd115460efc7cc8c5d1bea373a62ec63b18ba41ac31e863f06b20b1c2f085fb0bfa19e433d8557009e42044388a37147225144fe82e305ce07a43f6508186b21ed45ac908110a228a45118a2d128a2f744e7844f13d542063c28b789fa318ec62e8f9915463f446e78a291c421dbc31d8a9913723b445508da1153d41fe15187850fd141ae38688369fa319ec2fe85fb10da18f48278f5d20d63f4280fc63511460c14551907f1bea407a83fc305058e40cc1ac907f20b7373c5148a2b128a27cc1718baf1e92416a83fc86d058e0c14819863d0bf619ec83ed04f1eba3dec835c2a30f0a251c4fe87eaa0b701440c9848ca0ab373c6d586889f93103405088a305363f2451a9025983e2a8c811c35919593f462f085fb0aae013c2278b789f93228c76d4c9b8602415214dca5f081a028464d829b154d3e860ce8fa09edf14742b54f598e6a319a14dc899112a3f247ac829b14630e741a682ff054e0f34518896485370b1c5608ac50c6a147c2f18e05146e28d4475895705353d661638adf15fa2b347ac86350a3e178c1ce834d146a25444ab8f6e9f9317148118a37146a28f44a888cb1f923db454a4e018b86380220ac41508993ed65ac88d91f1e243c7da4fc9928a0b1c56f8acd073a0d3417f8fc905c638ac1a1803903263f44812502395463254317863b204640e61ce8df2a047395c3d68ac315963fc62d58b5c9f4b035406c8fa499373eb464d8aa69ef70c1469e8f4916f1326e298840d0142226444a8c9b1ef628dc51a8a3d128a232c7f890231edb0e741a68f6ca047226454a4ff192a20b1c57e8acd073a0d3417f83cf05c638ac1a181550072064c7d2c06111da3e2445a4f7b9ef60e747c888729ef702842068899112a3d647028ac49eb32bf46b48acc9e270e744394c9b8142103444a8899013a3d6451e88cb1f062b3400b87a7147a232c7c18a35060a0b1c2db8c9b0e1a1cd43a08fa51595326e51e88cb1f062b3451c89fd146e38847bd8f130ed6326a7d2cac9033a1ac47884f138fce13fc2448421087e3c4a64dca3d11963e0c562863518fe326c5644f7b959a1c74564843f09121b9424284c91ecf13b428d4f59860a225444c8f59058e21cc4388c490c6a18fc5628afd069a3e0c83587b512d223644a289091a7a0b8c02880dc9eb3225444c839d158a38145664f139f622b22432cf671529113e1638355089d1b362db8b38881b2a9454e8f0110ca0d6480b8f59146e28d44a28c51183e2ebc412885103221b34386876b081a299481b8a6c881b21947ac8a35183e373c80b8f13081a3fc474f4f1390ca3d6451a8c1f1b9e179c51b8c511f4a3c4a7acca5f10ca405c7bd840d20923d6280bc5f71fce30846e7440da02e10327bdc8651ef618d454d8fa58a6210347e08531081a40e27bdc531081a21ca432c0a120b628dc4a28c5110ca2c345358b0b060e2094386871f0e422c14584878b113a3dea14dd0790ba20a6c2e94865a0b621945528a3718a23e9453a8ae30b1e3de27d2ca3718a23e948118a649f4b0c1c7bc858f1f4a2cba432c865154941e62f490789937067464d4f318d161a2409181590a063cc27c1c39d069a3b32432cf8320b628dc628886514ea0c1c7bc88250b121c3438c8af31efe2c7a432ca5f20b628dc62880a1060e3de441285810e3e1c3454f843f10c93e0e82d8a3718a220fc53a8b29060e3e0a5e9c555167210845e98b149ecf0bfc7b3505ba0b62a7283dc6bf12dd41e606a85d2a0ef174c25585d8a0b7416c55350758f6e2c7a7abc7bd1ead3ed67798fb4a0e70564838c8d9121d41be34784b10d15417e04088b70a4e25bc20a856aa0b7416c0508c9520be21ca836c10b009201da835c2c7069a3b341a1895112cd41a641f8afea0c72a5444e8aa2897f106c25f9062a0cf18d4832c83f1535418e018849ca0c31e9c551505f9546227472a4ea5858e3a9282dc6351f5a2a6a7abc19d0e3e3d5a7d5c72b18cd3ce616382e306860d0402a812d1f553cd6827905b09622de24e1c3a3074a2fbc79a842311c62364002897f1386193c28e856f1e7225ba82ecef30d213a961ab8ea4a0b721b482787e720b312e45bc50578f4e2b7a69ec2c706ae34f282ac2c718bd414e0e08a1913ce1bea828c307104e2e247e34bff860e)))) (q (q (ReplayFast.packedGroup 6 0x2dce32e865900692d765bf8c871929270e5c288e692ef27f43f3477f87461d7e3da8870830f1e54615408582221aba008cf7121560b1c73e80110c5e02140c38b290ebe2bc43bf8b151466067441f8aff12ee2b8428f86b30eda3fea4bbc5a50c2e431435287a70eda275c27f89f90fcd1dfe57885a503c620fc5708aff0aee147c2228cd908b62c7435c88e713ce358a3afc64320d1061e5538e7d0ebe39f431782c70e420c1c4ff8a13143227f45088bdd12863dcc0c38fc713ce1dfc28f8976808b147c163805501b201124bbc96f0c8e255c3d38f0910e2036479a89219eba123c2eb477f8efe169441f87a70aee111422d8da715f51dfe41f8ae6830f0c1c4ff8a191426275c390818704ab06746f041f98c2e155a0c3c1f9058e250c3178adb15d6385c12a8b110c8e19240c341f98c5e07e4323864903c62b542d2857708b6061c56e475f860e0b1c4ff8a131286275c39086770c861d7c28e896f124206743bf86b50d6e2dca490c30713fe284c163851d12de250c7e385850c862fbc490830713fe284c4a18f7314222f7465e8a1913fa1c844e18df29243147402d8d2d0a96103c25a842d0c0a25dc4df475f860e27fc5098943058e07e40f782558b62185c41f8af9033a42e417241f983c607be41f8ad683c716c485640858c5e2c8c5928307010a2bbc2d281e31426209438c8b5d1635078e16389d703c62b7c2d2883f0aee2bf422d851f1e3e2c6a0f1c617215e022470b8b130842367c58d40858c8642da008d0ab154600446cb90a080230b1c73e90bb1b72295c0b685bf192a28dc51a8a391c4224844a2808513fa2bc48628ae103c62bfc28f88eb00222f0458e8fab08b61cac38482930fae196428686ac83c7182c32886a8810b39f46dc82c7217a2b8428e8a570b7e19dc4eb894312ae25bc64a8a37147228f449089ab13fa0044361883f15fe1e9c7e68bc10d8207e412a8757091e12443af81e30fd21f9c14e8505010a264402e85ef1f45078e4fe81e303e607bc3f590270ee31414141c01f1329078e28e8fc716e63d7404281ed03c60a0a12ac5d90ba2036406a85eb16d907e61aa8199054608a43b882548023295c0b682c70cee2c54519819d0d6a1ac435b877f16e60bf481390bf16f234e4467891b132222d400880551a320b9c14c834b03f20ffc0e58397005614146f750bf847e0a8c3c082110fde13fc3575027858e0d5c813408596f234e44be8b59116a1134042857296e70b1c7a48fc705ca2dcc69c477f88521dfc7d850bda17a28d464a4db9860e36e285dc2c71cfa027418290bb002e431c4398a37146a38844cf894513563d2469e90bf15e216948628ae100b60b940ce8b15107e2bfc28f8bc1163a3eac22d872b0e12121c149850d0fad431e85d8305058e1e9c4378a37146a38844cf89451356255c7a48d3d217e2bc48628ae1044a0cd4199883f15fe147c73b85d3095612447ae50c58c2e42bc0448b1514661084861c6b321831db436950bf860a42f4570805b0b0e34b428e8fcb05ca152c4b780810326103c25a8b6ca17b16c430b883f15fe14944b786b316722c5285dc3051b7142e60278556a16f20fc57e50b58bd6151a859c39d1ea23d8443950ab9cfa42ac7b8cf71060e0bfc5674f71954639543d38871146e28f462888cb13fe3dc27a8c34d1ea142c65658e17158542be2d290ad8c2e2ce2855c89f154d42a602d854a9387190c325894317de0b1c7e385851e6a406c4e150a78b6242963038b38a14716945ae4f71959e0d347b850a196522c9418389fea13f1cbc41b4def8f6a0a746f7509da126426469c909b8bf61e0c42750998bfa425e1ae8852a12b25d446b509386b642463c288509c5326ac4cf8e291f95356e635877d1ab62eaa0fdc99f1356273c6b881fb1f95423e3448dab109d42361288850a1170d6c4284def9bde21c2844c30b02ae0f42843c6bd03861bda842c2a321071dc43f44e7d9cfa29e2840c97316f2066c72d507d8f6e2a22838c39d1f35416e3958c7e91a3234446b50338d12049c3484feb85ca153c0c88feaa05310847e8c51f0a8d3f2635f88ba9f83013c2ad40898b3e155201bc03701113ed62d185569efb18442ab4e7d81422aa273bc8e112ae176440b876898bb41c40ad4955928a0b8a050c0a11539243e1d283a311be263c2ff86011eba1e1415185050fd521962e18cc28eb71e0c3f3448d86b239f2206cdf305370d6414d40a18142297a14dca35030b307c65640a185360d6420682c7014221940c29049152e17dc6e78a23129e2f741a18873189221c409682c71446253c1a0827b068628a44a288d916b224248148523200603740c99026889f31dc6e74185830a3952112c3051a410616451844f0eb63d9454b863515460b1c1ac8dcf14522514511894f145627cc4fe899f10da18f41d183a5209e238c482895518ba015402e80dd068e06143c282a3044a1fac80188bb0cfe23ac2078546830b0b1c6e78a23129e0d641d2805d0c7a413c482863500aa03741a383a311b2243c5148a2d139e28ac4f9839d091a3df40c2853711d5317617381ef03d2064c80185490cfe1fb45514955858e0d645d782e31e923f1c0c9805509191f8663b82e28eb70b1c182903306b2416c1638305206621b431e85fb0bee19ec83e8ade889f31747cc8fc1089e179c5118bdd10de) (q (ReplayFast.packedGroup 6 0xe742ea8ac10b6a185c41f8a4710d21dac3c588608bab226c1cb85d50d3a2f2e2008921857608422eac5d50b023de450989d7113621a43b58fb3153d218618382c70b023de4509894314222f7465e886112960b8456d8af91172064c2ce886f11f62baa430c3070b023de450989431a7a23844eb8bff058e0cd419988611172067438f86db18fa0b942108fc091732b6c57c859d0c862baa430c3070b023de450989431a7a28445ee8cbd12ae275c5ff83a510de3d5c56d8af90b3a378457545d5860e226c1cb878b10d2185c5e5886083df193c73e81ef154a175455382c7060e0d2c2cb894b073a22e444d8ac914a20e145fc816d0422246e28b86ae91730b1c183834b073a0cc43c5891b0c36182c08d8bf9158a0e3428f82651f762b2c38c88251172284a48dc3071caa226c48d88250e1a2fe428b8c7907de1aba48dc89b0f1628445ee8bf90a2e1a94357862f07de375c43745d5860e17544a58aa7153e0e5c7d18e549173250c4b782e10d7206447dd8aca8bab1754553453d914e14f43cd45d58fb60e8c1ce83550396248229ec16b0ba9072e18382c7033a1c7c4128a13143228444eb8943118e0b9402a853d117225bc48d89370d6e1ac40e549219ee62a7c18383971242284c412870d1f423952490c89b0f1621a42f0833506aa0d5c1ce8397058e255c7bd8f8b0a3e191c4904fa38e7a3e8644d878b10d2084415d84010d4220527c5c60b11362b14526821102da0aec2004f7b92862fbc2c9805b1fd53dce1838a9f072e1e2c4308e549cef147c2e941ef83de2a92156c04700ed07be3278e7d03de0ab454b4c7d90da20fc56b86471f6e3d725e5c89b073a2b0418383a5072e20fc56b88690c8e084415d84010d4220543868727104a3e2c56e42ad8c5e0c1c5e5894b18fa2c5c73b88250e320ab458f86431e13385c5794e77860e0b1c509894305c6013c2174c7d9136185c28c86a497970d2c3178aa71136185c0fc86a918fa21a2402ca13104907be3278e7d03de201454b49c789f61f62430c89b10d2084415d84010d42204440a87a30e1a2d32402c3070c9e0b1c73e8805154e226c30b88611f5e155c51b804f022e21bc17187a318022874412870d101a202c1308517004d2016183894b100a2a9c30b89c6900b0c1c4a582c7013a39dc7bc88250b1a1c3438c88050f4621bc51b8945179539de04e830712960b1c509894317970b8c02781f9162e005c487495385762042487c519179523ee2c685250ada15ac82f84e5209d07be183834b06ae0d5419a833303de31447bc88250e1a1c6438f8a9711f6243c402858d12a6185c30c8b1f162e1e6c82d495392a6271e44d88690f16315c2ab807114a1243e3d1886f146a39dc487848f1eb9243e2488e76900b201458f8b171f562bca402c89b0c2e21a43c58b1118ce2baa2eac401100a1aba0f7ca3710de27c44dd8333066a0d541ab834b060e243c412871f03de1ef42ea41ef83de23ee47d89c6921f27c44dd8333066a0d541ab890f1e1217567ae9077102e123c3b384b90ba93c2651b900e9bc31634292856b0bb2174c27284ab1eb9243e0f78de1009e243a6f0c1ef11f6284c4a1834b060e0b1c172819d138f0ab444d8869107e1e2c57c42ad9602429458b41cb839607de15681f692a72ce458b41ef83de2b8a487c55711f7185c3038b008c9f004452f459b85c6150441345978b26016c5b8848d97120b8a206c5851f9507ce38d8a6c811705fc0d14011802239f46f08aa3011610320f8c0fb1071022e2de848d1546022c8118a2914462f7451589fd03e2207c33b876f133e0c1443683a3074a07cc62d890f11be263c4d885970c86147c28284af0b36151a2cbc3a5074623a44e388e3058e21b4487899f0c9e14744758f09095e15347e686c100aa22ea0f8c86d06b20b1c8118a291456288c4a289fd17ba2ebc171819300aa07c43b78fd683e3316c80f408b95461234045830505fa21b41ac82c7152e41ac8118a29144625145ee81f10c862a6c68c804f05ce07a419ec76f1cc107ae45286a481171234436839d07460e94551881f06b20b1c33b8a97204628a4511894517ba2ebc171804f1a322a6c3238643209e237c46c890b136223ec0f88f7b00ae1e0c0ae81eb011507c672b8a43114a0cf2045c8ff00a2022c2cb80aa83d707c40f58e608eab254c51b87549ee31aec4754de19bc200427a8c5a515e13cd62d88ae09bc32a8c6f08aa49e130e8c1d28b6683e71f9c0f987ea9bdf1df43f34de186b20c1c4ff81851425104e5098c1f1b9e0d6442884b912860c1c7528f5d0c8e40742094db98b7e295a6d3d01d1ef112362468aa29b2f17c42f98f5c99b3288c49f85d0927b24f451740118022297a617c8c9122128c60b686a893db0c046904011802239f466c89ed185e2c945188ad0985f16f455188971b3e365c4a38943170a259c6d38c2f04aa2b226d3c39d1ea1367e17e88349b2f30bc54a89b7153d30be44b8c2e93db27b45534d198c0e155a4f6c9ed154530ae4ea833317262e724f6c2c7185627b212ac71d04a9327e64f864e93db2a7c832871d0f4e1acc3b6825513da275266cc0111cfa336468c8b251b2e2b4268cc5bd1546365c68c8fa11591365e17f90b29a33225c3a0883b05fa42cc54a4cd9802239f45518c2b1f422a7a615c8a50b7a30ba008c01114bd) (ReplayFast.packedGroup 6 0x3d9e2428f6709113fee2c18157133a34b27f9c05d1fd710a42138b6c9faf280c5114f2989ae3ca24d6c6b913593f3609c81729f8318ec7704fb38622209a7d7c78906ca21627d1c59d0aad37760cf8ddc9f430c7c7c5c07305e93dee01180210f413de63a384889ee7111c2248b5a9eb70e241c580269eaf147c2f18d2a9ea314742c390a89e9328a44284f358a32121a792c41908c13c3e2c38d2c9e1b1f9c5eb882484ef09dc0c082309bc306d43734dc786c60bfc0ce8d5a80531c743be82a7146a28e460f89fd00521fba6dcc71d0d661e9c3698da79cb215ce4eb89f8807f1414840899080531df4428836506ce0d4c4278d9f096200a426a84d709b6136441c8d391cb2149448189fb13f226ac4ab85d901b600fc2b94d9f90a2213c1b3836509621dc26adce21128a1b54679c81905c132a609c816e990312a421549c393861b4a63ec6b7059223aa5b5c19716d52f4e1b4878910a12dd635b82c912dd27863be86b10e1e1eb45ba886f13c21bd465b8dc713c6279425a89d7183e27ec5d588510fce041c127801f18b619ec4ca850493c31eb45ba887113c221bc38786b10efa2f4c4fd89f91c42307c5d586d3109e214425a810717ff093c50b4bd38f5a2dd443784e310e22784098870f0d621df43f388df11d2263c4c08bd30da62e14515884f096219ec2824bd389c61024257844b0c7614125bac7ad0e1e1ac43be8a37146a28e471089e5183e27f45d586d318d6356c42788510fd2093c0bc84b504e2041c5bc88db126e245c1548b5f0341285e5bc890e93c31eb4387877d04fa09cc63589e10fd127d61ac85ed05c62fcc2a4494782760252487c4e302622d6236fc05105960b8a34ec5570ab2046c61a459b8e8a14f600a848488271ae45ba440f8dbe1b84268438f8e3e209219fc43b0111072e0e583590c9e39f419f853d071e103c2df8a16881f103c58a8359058e37844fa440f8b02369c4fa859a871f0cc4425838f114e104c6dc8359058e103c79a459b8b7e16c4524441386b216047bc8a13183e21443b58a1117ba2ffc33b85190e7a202c3d1841310dd14f60e583590b362a7c552853d03960cfc48783070c9e39f4198884b071e229c28c873d0d3a28a45118c5117ba209441387190b0a251c0b686af0d5a046c317839510de1e3c6404947802e294c6548a4a921f0c1c0e5833f0c9e39f4198884b071e0d64163869d145225145d782e30322013c54b873d087e157437686190f3514f619881cb10960cfc1c78359058e027400b890f044a3004517853c921f193c73e809d002e251c4878ae09297191c64449478662072c425833f071e193c73e809d002e0c1428c873d121e121c29e8a2918a2209441387190b1a2b7422d8ad48a7b0d6432789471cf90cfe0e5833f0a7a2a942c08da6881f016c1128941129230044648a2f1b9e21442ff876b17ba0e7456788a70d86160428c85a50e7a2bc4405851d0f46152c501886f081e10b43258973209d14f60e583590a7a2a7c2cdc94b154914f619f8aa51caa0c1c0e5835907460e941cb864f058e39f434e8a2914462514628893f17ba2ebc171859b0322229c39e85190dce14f43cd81150c1a1ab4317886f20862a6a34ece7d0c9e229c28c83591b9e21442f0876b0d5e05b400b869c928f373c42885e10ed61a7219fce7d128e0cfa50bca5714a2252e183894a93eb0d6418285b1142d251e2d88a96867f39543278e7d114e072c1ac8397067e251c54f8c7d12962a924a3ce7d0c9e072c1ac809d060a005c50b8519128e27d42f08a291b9d285e570894b15b527d6182894518a227d458a8825104e1c3438c858d090e2c4422d8aea928f146418288a706b21a943178a17128e25046008b8517ba28bc50e886f10a21e8c3b5880b0e1a1cc44128bd31639285e1828a16867f193c73e8397067e2a5a63ec2fd060e0ffc0b68a56867f1cf428c88a7121e005c19f816d102a1abc15d88fb8c32185401347ff8a2233ca34ec8a70a321cf424386af102a202c27c81650bab0ad401a433f8f36186429e41ef856a13e43ec41cb8c9e39f40e58aa7067e07bc2ea839d0d3a39544508bf90a2e1abc1f5883483df07bc19fc5bd114231841638aa1107e2a6c28f86b90f6e2f0450188eb0c8e25044dd89f1209e367c7a48fc716f217ac2478fbf067e175a0f7c1ef0bab16cc54b41ef91422a5c0fc861710d2315c41881110ffe1aba0e5c64f058e39f40f781cb0696175459483070b622b8c2cb85bf14b117561a5839d058e17545678bf90f2223ec5708c7d162a36e46f0c22512823c3428e8f509baf1cc44054c7d95c2160441f8aff0a3e36e4112805b1282252450188c90d72152c58e8bcb8842376247dc791058e16742da883f15e2295c57f8525060a190c5e08b1d11722c540ce8f0e917311046ec45d58696160416383071ef2252c509894305c622e402d85d50b7e294245cc34b060e0b1c2c08f791426250c170819314222f7465e894b0baa2b6c2ce85b5107e2bac5288af9117223ec43745d586960c1c16385811ef2284c4a182e103221752430c64710dd1a7630b861b17f22b022eac78b2055072e5538aa50baa0e742c08bff20a20c1c1638f79142628445ee83970396178434e860b1fe62184562851f1eb63c92430c89b1795072e3ed83a3073a2ffc0e5889b10d21e2c54f45d59136))) (q (q (ReplayFast.packedGroup 6 0x1f1467852218f8621c413e920ca43f275c369521d801601da90dc735221148662dd909e9d3318ec28e85f70ad63a644274f259ef23c942435217849a094c1e95215897212cc34852138c5e385a908c24b0555483e3598d6ca41b1ac437b51178602445a905c63510dd40262c19008a4131dcc3598d430daa481e1a5819105e548162f38d26a40706240dd5201861a0e3a8ffca3713563f2a764c7a71d9239628fec21f043a06240de51fb8f6a1fb28fcc101079d47de2f985f116f147d6439812f825e15b23eec99b17de267c5ee8a13145221bc41187dd109d47ce28e8deca3e30d9c8f7c60110a547b62df86a6a2c70a7c8b151eb8e5220ca8f4c6c7085937e61cb8df8a3cf0d943c28eb2a3cb016c17451e3810619342b651e18f0a214412587e8a043139c8104c3f997a2f7461f51df835e0be28eec39f0f8621c28edc7ad119a21ba8ecca37146a267c60f854719af213c2108cd6a3af17b47e851bfa37e284a8eac35310a1474e26c84e70fcd47460c88baaa39f0a9c1e951cd8e4235e2648c76d1ad9165e184859700b6324247bc51f11ed472e12683cca393208c5c586d6a38f052c1e751c58ee61b52757c943183e0dac75782e8a38717443a9886e85070a0c28351c18bda36ca5abc77d16ad388e2fb876f1c4546fe60f91bd8bda213a8ddd101079d230e46189f8a373275c4d451b78a4a3cbc88851b58ed6203a8d9c0cf01a2011c04d51b180e6155a8d7c6d710320b928d6c4871e4a12228d5c02d123e07228d4c3531525469e15e880ca34b1db43b0519d85ee0bcc08b919ca3470bcc8d0c37906f6009a8cfc2f705e61b9c3748117099a4676134802689cb18ec437856b09ca11328cdc71b10451d7e139875ea3331cdc5f55197909e214c3c1835d1a71465618e831f002d464e14a83bd00621f5a8c8c5a10aa9463e267811b004d37c62958df0a31b177c4238133021203b28c5c0470aad4626398845b0b4a1c0c2bb87c916e5461e4ab85d11cee21cc270812b007203dc14088d911c62d6448488bb2016036c166896ea30b18d46ce858f1e17284c5088a1b1c1637b44ab8bdd139e10a473b88731fd21a24095828116c517662ec85d1025603ec785518390d2156c37182f8a30338844a28cf30dad45fe28c85b10d4945f639981d10e0945ee1ac8369074e257469c517988aa1c228bbc88d185145d670b8bcd028602528b9c7150e422a846f28a5ea2e3227415e88148d031a04429916f8cfa19e46264681945228bc62888cb104e1a041e7516d90e23124092827516b145ae28c88a70d5d45a622a800ea2cf2d3c5c58b7e8beb140c2fa914aa2cb05542fc868aa2c70a944974df5881237d2802c05b02ae44fc1af80ad200a233c009497792ee28628b0c64310dd457e85b8822a2bb0c3c0ab8c4ca2b704340765159898e120a8a8c83d22a1455e1c183df02220bd28aac6431c11454e0888400a2a321041de514f822a05c2708c3151c21453617a82f9063a06ea8a5c63b0d1145261b1885896d710a42138b6aa28f227c19751458a321cc4241427f838a09fc37b5143833606545b651418a3a152c0ce913f084e0b9417488190596428436a88bb04a6235a89fc19705920b9289ec5bd1b1944ee668854aa2731d2441d51378cb6385a227c44f175d28563218a14a26b1e24899c36510a144c638f882aa25f190c64a512d8b6e43d2659c897201d0d7e1af819f05d10ea665983a8a25728445ee91298f6e378a893c64910e544960b28402a2470ffc1fd88091151447e292911ea243111427f8482a23f190c2b6511d8a22202a88dc157014d44660a48e84a22f17dc86e881b1a5544562d9888b1069444e1d0892ea223190c439510f983e350a886c5250c6215b2885c5f71ae9442644c8832a20f11142de8484824f17dc4294125824a049c439510589ea1272881c2a706c63982880cc1f12cd43fe0988cb4a1fb059435350fb84fa09c41e650f98d22136428350f78bda214a87ac89518c143ce28f85ed0a9143c64508c609e6f0d7c79b50ef86be0b84876c249079943ae2fb8dcea1d317dc69150e789c61bd27e2c36307990d861b08fc4989b209c62683cea1cb18bc27f86a4a1c71cdc41b50e190e6312464f50df86c6165a86ec36300b617dc86e4d2d8e920ca24d1c05b0b0e268c69650dd85c625145148d22a1b7228c3a3883aa1b3229486bc5bd107543563d38b9ca1a7075438550d18f0e3ec4867c4b5109d424601c80da9afb0da4848456f9afa15ba367c911103a25bc4648c011426152c17286cf1051256e1b788bf12b5433622c848299df227467750cb8b0a209a864c5ff109d0f5617b83d505f1431e2058494a18b30847f350bb8a3e42ea85fc5f71b931c6c6e4882286db22fc4ad836ca17b17dc6d950bb80b627d285cc825216f280c50850b386963aca857c3a51d4d42b61848596a15716146b850a9895e12c46ba50a5a1420f3c08080fd1ae1428608381031ae142063d9863d10dd41de66d8a28a0d70d647594d2f9a5e209a834c7c520211b1e60f86c7109d417e2a282e48d8f2fbc4b786c70a8d1b4617286d10a9d416e0b68402a0a31c7c0ce8d6b9ad62092821c8a518b140ae35a86b711690b0e10d821f050a0b0a813c3271069407e3a3900e905b1aac41686a6940b2814171501d914a403e2de883082e70344066813502e5) (ReplayFast.packedGroup 6 0x2042962c4fb25894d7e9748b0ea6bb204c4058263057d4d6e48a88d6a6b31e6c40753578f8a22444415355854e39829a9c72114dd40561a99015183a259a9a8c02708821552721ce4300f200840dd534f983e39fa9a6c25f05814d2e39c8706a69316d447d8556a68f308449153458a9231d46d9528f8f9e4a3a207c2f705ea26f42078ba6a687115c2be53418566203a4d6c51d19c515be5898af915b62c445758b190a3e1eb44d644e98f7e13a21e4c5850a3a15bc98243c380de0bd21e0c5890c7617dc9a088530782432c5088a1b17ba273c1e18c68878318ec1e083c918ca31a29a0c5f70c7628a45118a2d18a22f744e790cb18d20f14345533f8b262dc23fec8090ffa09aa5d3c381174d41661b18969145228dc7e283cf16be348c126916d0202416299ec8a31b314cee2d08576a673290c1878a9499531abc65486a4a44b16dc91253378632445299ac1a90dd1380e3db8e031aa94cce1539088a663069c179532f8efa213a8fbca37146a238447583370ec5365e5098a11183e2f743bf91f71b2e1ecc4304d97874a424c6cb88df232d47de5088bdd0efe284c60f909310e6312432488df16b247dc8cb47578eae1742981c6b92605201e40386a886e70dd41b98026a65b1cac67b4da585e6369417c532b8d66350c3b98b94a653299c38f8aeaa64f299c1868ac2a397094c8e550ed849e43b2992c2fd05ee3c02991c067245d4c869908a6d0e322c42990c7110e3e29ba98fcb170e3e29d298ecb0b0bc62bfa98dc25306d942de28e90b721954c66388819f1756094c17053178e621f1c98ac4590e0d4c4e580911116594c463e28cf10e061164631530f8d621c44369530d8c26183c013530b8b461562984c2f7034e003a983c30316a14c162c28822a60742dc5a851c58d664712980c26503794bfe18086dea5fb099c17c52fb9c961e7a97cc1b51bc21ba4266919ca5ef22846cc52f584ca4bce08d8392a5e309a413382faa5df412c88091d4a5db01bc18b82f491df23bc48652eb9b3a284465e90091436273c5ee8a13183e2fbc628863b0a3a16242fb8d5f109e37b42a4868b1ca221cc42984b7013e0a0412989eaa5d317dc69352e78e6a120c23f85c3002d4b962bb857f0b5a0252971c1b505ed4b8672f87e6a5bf2a8454e8aa51b262a8a96ec04701294b6e14981d4a5b3002c0048443004a06f296bc8771b1e48326b5c71b1ad5339621f8b390dca1ba450784cf19c944e619188a322714b5639b8704a5a71ce45dd51858e22163c70585e30a3e1eb48c2527b827649ea968c6a910021a9a967c0af259b04440b752cb8ede2a2a964c7270e094b1e3888a88a58b0a540a28034a587115c2bb52c18e9645f295fc35321ed4af628087e6a57736cc54552b982da1ab295bc277124e34e2657ca13183e32ba95ac0912123115c01a45d78bae1744096909096a71acc5a95269876249a2959c58122d54ac615d8404a55f024c007508f8bee18ec2c1851d146e28d451d899f1356307c4e78d751ae215ac4278853229610a408184490f120a0a792c813101a13fc3b5908e84273c941098016a55b0c9c75d52ab811a003a954c9e115154a9e714868aa54b1c8c69352a39bc633148ea52a1839e086a94fc96f146a21e294ecdbb1a4d4a6e2c18e98a53313dc631529795161e9c54852958ca600d2949d1d525233314789528f8fa200d2946c7cd00694a2e3a385190b7a436c35283250646005c7bc848708323422944c5830c621a22943c51d250b3f5c4275283956a0674530528185fe297a93fcab90efa2ad293ec05b249d49ee02580ec9c4b1ac471252799d3e2b642f68af6a4ef131c316527589d612f428d5273812215e2938c59102ae2674695511b80b60c0488d526f87620ecc568834d157949b6230926b890a121c2628442a4d30ebc01a5267832231128d2c015043d45f600a821ca2f70a4c01a4fc19d3e213a79dc8171e7537761b1917a83970b4c0e5401183ba00426dcc76d1b7127d628f89f48fab0efc7e0464f90d6193a050c2d301411f4e3bb8ddc8c4f1f4c01987d48c47188c0118626a2f70dac8bd41cb83ba072a2cbc5930b2d0046435801093eb0b1c4fa4e298b0e38a2327c2d30c9d028643580a0a1770b1c85d50df861e437a828c30720a1437635991a49f670c0486e4f3785fe3cda45cc78d11713cf62c68fb29e5710447954417882e3cf26b1c6b91ac5266638989988f931f248be52658b3a07e2640c40b1901251e0258946a4c7108423f5261890a13b42444cf799ee00d2612c58f0bee309292fcae3165a4024579525d94222f746b0525b8bee391292cca131fcd2dee027854e829f053c5bd52578c6a179c34451fb8ebe47ea92ac00900ed494e2d684889d7b163c75e41fb945207ec51652518e762efa697c58f0bee34ba927c3591409493631e8c88a49701cc18d82f6a49328a4628903aa48f1784427524586b22142921c1b5062a0bca920ca1117ba310a512ca25104948fe3958704a47b1ca441b523b91463daa91cc88d1e7d48de1938c84a46b2e145158d26a467170c66752318b124432917c5b90aad41de83b8850a45b01cc17c4f49800610aa6e3c3631b8e3d22653cb85194d48ae004807aa4530c6c2dc80731d75489e1e783d304e60aaa912c7471c8d300e18e8c02a4471adc0bc86d499231c6c3598c9099e3)) (q (ReplayFast.packedGroup 6 0x51f41db94771086119c14882950e1620fc1cb84210e1a50347a3839708421c3423983dd05e60644a24547d90860edc2338291052a1c2c41f947b8e1a10841cb940d28ee3d1c143829508ce11dc2398577289a0f7459782f3153e51e60c891c8a8ef0a1c14a8ba707b613144085475a31a1a9a1c9c023004a0e4aa0bc847282d51a65648363150d321e6438a9ea87706ac1355417a82e50eca388035087e51a219eca951526297c1a9833ca8e72aa44398bdf28a951c60a2813d28c951ae1538ac8a8d350ec0178291051a11dc0c78009282e38cca35946910861084a385403a81a3d1ca0188731fee28dc50f8e210dad500e58794030b2a296aa38c70d072e06443178f47155221cca37ca3728db3884a04546b8bbe50cc2ab5469852a119c0e9545f941a517c58b5467941a1b6c4288ab506b22a1aa01cb190d66500aa32ce330bbd08de11b818ea877211ca1d54638c5e51867a38aa9153e21cc51b8e210da62834a2fc76d1649517699c8824a8b72c6459586b3288d510658d8db9159550f6a068f4728861b5c8e489d5170a2f745d68a19287a21cca2c94410aca358c56e545994ce4804561543d94ee4804569543ba82e50f43708e332875515e780882aa8ab39f47a58abaa8a721cc43893f90f5a4feaa28cabb155a42b4522544b80222a32a1ed41708ce11dc006842108860e44a1e80232876009400480ed0bbe210ca254dc194ee2cb458c8b21157e2b4c59382a70f4a0d4c6e0544b8c5e00d414a8191072e1c3441f81d31e8e0edca25874d0e8e06fc62c88a515462a7c36b89d5170a2f745158c95165a4d7e9af8ae4a89700d40e9944aa89f3d1ca069447288551364538810a8973d1c0c8870d281a512654f94478c5e1b5c8e489d517ba21cca22d3b115c95036a068b2aa8872b6c5758b1928833fdc2c2940ca87f27545c28bdd143221cc4128b2aa87750eca1ec145027a177aa1dc03518c60a340c75439806200cc1de541181422af45309411156950dea188e7d157e2ad455b89e1157150d641f81df2832503473e8aaf0b122acaa19c10b01d950c673e8abca833506473e8abaa833208ca0c8e7d14222f9455b542f88ee155aa16cb1716fe2c9264ec2c7193950ae35283e70d4d31366269429227616145338af315da0cf45615429963a29cc5678b29067b0a9c3d2833ca27744ec4114c4d964629c45668aef0b0a0c346265427952e509628e8a98a8472b7c28e8aeea8431ae456e541f9c062b725c6cb8d1cfa5076557851d1559506e23b84670aed506673e8e40a82f211c019803110860ef2a0ac6d3109e4f669ec8adaa8272c545f48b2887bb0f841ee88109f170c5c7c554118ee64142a07c87117d2502aa06cb15163a2ca45db8c87990e2fa20efcb2b165a077c4118b8b18e55016a0588709fef3d1ca02940b23923fdaa05c7b716214f260c88a092792275ca04c6d7153d501e4118b1ca80b21c451b8e2118a21b5c4118b14a803500459654039656472458c5401965629dc58c8edd20a22a429ffc31d26614ff65968af30c762c329edd3db15d54fee583863b15d94fe65938aef0c762c229fbcf6126654fd65928b2d15e62c5c586876d0da64fce6438d609e8f1acc7a353f1946e388436d8a9ea7df28dc71086d3153d4f2e9f88af49c47388c5914b8d965e2e345928b2d16522bcc586925d10452e3659793cb27de388c4118a1314222fbc5ee93f110e231a45c653f1961e496c5724e2395c2388c58553ef95be2c8c58485f71bd94fb6578863b16154fae5388b1316462a2c359905083bf2c3c0ef8b2aa7d3337443953e7947227f43d387e8a7cb2c9c58986b310e64f8e64386d2a7c3278458353df964a2ca49eecc91162d4f6e31d8b04a7b317dc58253d785e60be418d8078a7ab1acc8e453d3964a2cb45948b5d162d4f4656d8ae515be2d7457053cf95e22bac5bf8aeea79b4f349e78a490b162b629e7c5830b0e293a9e6cae915aa164452553cb95d22b547118aeea793284c9e3c82315494f165af884f15824f0e2fb8ac6a783213c3f393bf896220e29dec60722fe16c428c88a71a324b3696686a6a77704ec025809aa7732c7c2f68afa99eb1cbc67a53b7914e4ae29dac711241a2f6441253b38e7a31fa9d8c58f0b0a2c3c3288af4a75f06d418a82faa75b07149d5c7bb0ded07de0e181f6a753229c0b683172752101415a8b7319f54ea618b85a902da229c5d3837f0a2e246c356918f0cba196401a82b508064b14408491b914e246a9d3c4c509961aba9d2c2bd0e6608729d1cd750a8e147c57353a18862120c9cfc4bd083d0f0e0138ba707854e760d392a0a7371c6c1818dfb16c14e662658ba699f7146467d53979486163454c53958a321aaa9c9c2cf11754e4629286310b1215aa9c7c5b126ed4e361678a02a2e745cc53c538b8b4646c29c4c5a3270601cc2ab84cb1c963d6c9c3c1b105f54e160488034a70701cc9855381953e1db45514f558e5a1c1206ac0d51ea94d2e22d934aa6ff0a440ea537d8722120a9bdcef91c2d4de63b78af2a6ef1cac6724da784aa1db46d3537594d61c84584537386b2491449e8342a6e3240c06d536f88661552961c59f25854db62ac8a0f00ed4dae39c8216a6d330848ea53678562085298ac7cf262927d602d8aab13ea2b429b2c363079d4d8e0ab8b0e9e233c445095361850e) (ReplayFast.packedGroup 6 0x281c73e8ab5157a2aeca4f8773241d0f6e506843303d62834303847308ce15444218577261a18442f0842108f61ff43a3874d0e6a0edc1ed8c59286d0f6e1db8287051a0f6c1f0826b286e06ac4e2800e8ffb0a341488295005e0edca07870d072e4fd4398895307ba503454f83db07ce46cc3fe8a0928f1503e3858f46a7eb517c86991f31426208c59886d3170a28ac4278b0d0b122bca8f9d45f28e5434e58a8b2916ae2c8a506c83f1419332e56d91f3162927764ee8b85119228644118ae11aea2bc2506c1eb099611ec23b847308ce17841cb84210e1a210c8698145141a00d4a3186530cc61d1c39a948128be5012506c62f0bc20e5c3868a0d0e8e1cd45548f4728f62c948608ccb163d411e53794411621283631783970e1a283458b8b2d16524f4c35987310e962c7c53a8e0328260784a234a0d850e0a5401981450c5e17841cb870d141a19cc34a881128be4f44427904728c1283614882950c5e17841cb870d0ca21c2c3168119022a5014a069413141a0bf43a580d11dd9434e21081eb0722119c2398d0908ee210c2f0870d0aee503c86987470e9a1cd47a3862728f613f458b8b2d27ea2c9453a80351b7204dc56888a50d59434e2bb88430bc21c34a1e800d072e1c34a3f945f109e50145148a230e7238845ee947710e21e8c869547f8e1a1cc41cb8eeb2809503e0f584670842210c2f0870d052a0a44385940f0e8e2a9ca3dd45f072e50167a39404a81f07ac23b84670aee10842f0870d281e50f65718af3165250d628e85851bd9503e0f5829508ce0a443858f470842210c2f083970e1a503ca2f9405909e28a45118e2117ba51dc3699404a81f07ac265829508ce0a443858287051a11dc2bb842108e6210c1cb870d0e962044a0788a728f650d2a07c5e11c8250f445681910c1a009c1358d811452288c7108bdd281d51ce4eb8c1f109e4302a38d1a105f1512e4aa8a36a8872c545958b2928862c72a19c43d004d50666c78bb683d7211c0f5541797be4c122bfd3cb165907ae41f81eb087e15fa9b9ce350b42011c2bd4755976e2adc16383590eaa49122bfc1eb0e8215fa8c5c76f28452f3e5e788529f0b29e43278a92971b0b1c9b94947957e525c596457f908651fc0f583970e1a15fc31789470e563e14328874517193e16386874528e52e36554918b1f0a21ca4a3d41703d651fc421857f28e20ef401986e108ee11cc21e8947174e19cca1982f2928f1b8423b8467086a003c2bd804707a915fea3883bd006638cc37083970bbe3fdc1ea872b0e7a2e343a2870d08ce15fc2bb89470b0216a4a0c542b95762caca258a72971b1d141cb84210e1a2e3423b84732855528655e8b2d14ea00445475497964e408c5485495974e0be2a33cf03104950be557864f1501500e034804ca7cb1dbc55c53238ede2c9a6c2c2c71b09462e5708abb15e22c7454682c70a3a3cbe35c8f2f176d437e5db8aca97532b9455f8ad31522296c59582c721bd0b7601983b483d7211c41f81eb28e2505c1cb884328fe525c1de942f23160b742d988a5106a11cca1942dd8c5e517c210870d27ca11dc219800f17522aa49e98873146a307c51b8e212826519ca2782dd151a2d74543518ba8e20ef401986732316525471a518ba8e20ef401986730c5e11dca3883bd050e0a441cb84210e1a11ec219800f23161d3ca50821503224c8ca01518ba3162f32a50c2fd2825527e9418a7aa93b3d1ca0681df28a628dc7108c512182208c50686d31661526e55a8aaf15762acc55c863b16b95266a4c85dea92f51fc4219471292e229c1de8295050e11cc40854999fee155aa4bc84303d651c4a0b83bd285e11dca3883bd006619cc2ab949588ce10cc5da9493808e003aa38c03128e150be0f58033005e38cca1785dea923459c543548f943228ac41191d5159d50be7fb942ea91b2ad455d91671571522e18d82f4a9131cdc86941eb908e07aa5a1cb43154950fe51b8872a82750fca3b8873146e3144412941283d707aca448843027a0ef2a44c84303d60e442ef81450779520658b86b327e950d6421870d0e621d2ca1a54638c5e198c32981df165e21cc51b8a3518a2307c4118ae1162a2ca49748b0aa8c32bd4595944917164c12a24cb19164e2dfc595543387c251827fbc0492865388e5978ae116522bc428e8e2283d70a4414a8467072e210c41f870b1fee51240f5947ea8c30f7c35741eb88421c34a31847308ce108438684770aee51845548a9f03d6516e7a393f527f227849fd50c1962e4304592544f941a2142720c83f108639045968ad31dba51dc5aa91d4a8931d1c7fbc83f08ce0a4414a870b10860a1c239839708421c34a24874f08ee11eca3f940d1fee064410a82fd07c20f7c41286af1422520c5ee94531cda21caa21c9e116453fde7a38397281a510c317945b289e511c9e88ff70ca2163c5825443872e50347a3857728864724a158b2ea8ff210c1db5449907e119c14882950e16210c1438473072e1084386940d289251fca2694810c5e520c4398a371c423144a42948795c63674586548597d22a7aa41c84315515206421846708421c3423b874b0aee50d2a3fc70d0842210c41f874b136d51f6571930515e551de6398b2c936f50347a38f03280220945098a1113ae250c5ee887128162fa455e8a8f15a226dc53a54499086))))) (q (q (q (ReplayFast.packedGroup 6 0x530a207c3930f460e44684945f08421c349f8840f0c5e19449e993d128c221bc51b8a351c42314460f93cf289e14749828abb162a1acc8fb440f88e611dca0885df0d4e51d445583f70012012420753f18e9e0e4c37f87a30886119c23b94e509f61f5c017828f0ce615ec9f88009008e53a29f8c4210c5e517c386800f031e064467593f110dd33ae595944519d55396210870d252b506ca73439388421c341c9942b1e0248d2404c47308ee108438694110d4e506c455816d28562024a39527b83be39f4a4d4393888600943a784670e16480c1c88d0908e611dc210870d24f60e4c1f5800900920194a6e85df0c5e4f445528809a8c620221f5c00f03a651d432b929487270bdc17c839307da0fac357527b88ce11dc3a784210e1a539493d800929ba539a93dc4670886008c1c88d0908f611dc210870d001e01e40e994ed24f6050c09c866529e149ee1c8847b08ee108438685df231a506c93d94f1819e388ca77c2fd246953b67fb80350bbe198c31781df165e388c66e8edaa9cb1d3c233844300460e4468484210e1a53a400494e529ce53ae332941aa9d30094a2f84210e1a06ec17c834b29ce506c31793d310a2533ea678a28a9cf2cbc4048e22a9cb1c2ca2f800f01da074c01a81890bbe198c17b82f9165e388ca4082fd2165538e32b9410a9c305948b5543b80ea01b45d380272876003a81fce7d15762ad4530949f14f62adc183903ea9bf0d641a354dda92615ea81fd03f1049536e73e8abb157e3c0c5a654d995a6535e5618d5f158d40fe5c5903ea9ab38dc53c4d5d862e033a25fc83f1086108438684bf0c5e357432b865108ee11ec3a58aa529a72aa491a94c305fa46cc0b68ee128ab321c553541382da45aaa04d413104a4ef45098a1113ae2f745f4907510dd50065529235280216d47765401a46a3bb48d88f009abb210c25f862f03d6108438685db08ee11ec23384730e621d2c7a394c328022a943fb9455104620948d88b2f05fa110ca43857b00463f34057940922460d2c54f8d5d17d150267708393146e0bcc710819128113f3641282fd0c5e034417a8fcd07e60fbc40887a329a3321c43754cf9c425212a00cb2b280233ac8d89444a9872a943fb8eed104951de5858a570b222b825a1cb4314f14f26a678aa4a46b1fdc41247fd96322cb491a9476897f12fc42184210e1a1ff426584771a12154ca6284670e9615dc39881df1e8e53345d394951f164f223fec4bf10861ff4453941188ee11cc35247fd88421c34a6184770e621d2ca0d8f4703be2a94a0887fd2362533e504880899d72cac6759476a99b1ff473e94111575530e210870d1663506c4dbcb2f154a202641187f79426275ca428aa6897f210c0f58b31298a10843868e4108ee119c23987310e961a9c3528aa7281a1fdc40494b7097e26dc7818e55277a530c53d54b788860e4401285df231a13f40998009006a075c11d8296a9332ad4a4f86b30dad523e2ef86a7026652629decab5073a2b2225fc55700da46c48c684bf27792cc642184210e1a3904a0d84770e621d2c7a38aa5154e50443fe94b7166246c4a4754b7a8ba28445ee8a931dc23954a5b54cb957a0e74568540d95762b3c1ce940ca993067454754c7856a2042a62c6071a11523e210948e96631784a5f8a291c4231445f48b151662208aa61cbe90ee62e1450c8a2b104a491455d548f965e523c58a8adb15d64f64a1a548f8ee62fa45c28a19291e208c55d54c19dd64912a5fcd271419134e3d384d2a97b0c6417a428d851a0a1c13554bb965e430e4ee90c315b62b845bf8adea18727749e78ccb286a430c59150d3962a1acc86954b98d662baaa5bcbb727f552d64118a1313ae5212a59c593148552c60a08034a95f1edc55054ad983e52ae42794a98ede2a8a0f5c84703d5529ea1a942f15e952966af8aaea94729dc548822514b54f9673e8abea577183401343bba5764f9442741eb8776176c0f5549795c61474579547f8ca20f5431652bb9b9e4aeaa3dc7a30e154ebe18b82f287ab046408d82f887770eec21f83d487bf2e9c9d743d587761b840f5847708e61d1439e8843107e132c1db83d5023218b41ef947907c32e9c17943df87be0f8435643d5876e0f54a3ccf85155151ce5568ae50c9e29faa31c5930b0a292aa23c353159d4ae644992b8a8832a642c685851491503e53c8359155950161a98ac0a6c30d641a98a7c98b31ac45ab4a0d956a248c56443dd88ee15da1ddc3bb03d6210c50686110aa6181c26585e1072e108438683b70e9a1cd41ee831907b72e9c17a43bb87b618bc42181eb141a18442f0839708421c341dd945f27a6213c5148a231c422f74439947687770f6c0a281eb141a181c2398611108618bc9868553099617841cb84210e1a0eec398941305fa10cc3a58c5907b90eee1dd88ad241f0a549b043db908607ac506930d0c22154c30384cb0bc20e5c210870d07b610cc3a6873507ba0edc18c8c59974e2714503ca0705f50f7673e8ab5157a1dcca0243db87b607ac2338a0d0aa2210c2bb8611261a154c303839708421c340ef843307ba5274a4d87391cfa0edc1de8141027a0f540268a078356003a1eeca0d08e6210c0f584cb08ce15442bb870d0842184430381df07b6154c1cb87310e963d1ca069411076e1ff45d383bd00621f641ee82f48ffb) (q (ReplayFast.packedGroup 6 0x11dc8214c878842110c5548025058a189c55392cd0c5e321c76d52cd9a1252dc35345dd9c66177401884eb259951ce3a08076a8db39b456e5441a7a62bcaa0fcb250bee2c22736ce6d163d01de41f8076814f2fbc6ba407780ee1cf40535291a522248a9d7c4451ac5029e0538aa48dc3248c6628de2814f210c05380770996178437084210e1a10fc3a293af283e52847a58a13183e2a4c6e794511521507ea3f941aa75f4ec4a0f9463225250a45d39495009e51b49d79440a8db208c5098bef0a9e2a5a894d3472251518e5569435155d44a6412830d225150a656094351585507ea539472a823214c9b08a7b1a462aaa9e8d36127ea29ea9d8cae3286a2bca8c5c84f0ede2ae44918acca253299c9828a64814f20fc0534d5d9cae2a4a612cf131fbe21ba59dcde314f9029e03b873d014d2cd65838ab322522b1a455c5b52361076643987b728e9029e0ec884300ee1b84386872b0e8a2aa42698aa5014e22ac59a8c25283618bc5a682fd05e63c0259ac651283522ae053874511562cd4a2280a711562cd43958745087e2aa4370870d283618bca148ee105fa28d41798c1f27a12cd63289410814f1d145548aa5087a1b8459a8f85174e029c9d78098814f10f421f872b0e8a2aa47c28ba709a61b8438680a7167631364118a1117ba0fde54e946d10dd029e5548f8508f611dc053816d1ab9029e5548f8509a611cc23b870d28023bb44118b4d1432286c31789e712025044353814907ee2a8c5508a9914860bec6d48569009e029a59ac72b087e1d1421e847308ee1b84210870d1156518c55294110d5e4ec4a1481491f0a0bf47768169004e0bdc9d8862f1dc22a4c72a8a35183e2a9c55294291dda3e14a318653009e019401a800f04662cd40c7834b03822144a0f918b189950a631793b109a62d34a148b22a937314498254479572193c5455429a8522aeca238b28a7632afc5958b2d15ca2b4c53b93b126460d4c1868eb283b301dc39e81d8a9032af455985f7155951d655b839d15950766421807703d610fc0ec4fff82863ffaa36c63b15314fb69f68b2aa1fb2afc5968ad3264647520ecc74503b13ffe09d85de8aff3ffc57241d9806238cc01786e108421c3423b84730e5610f40ec8aa70afe43f44548c2528da18bc3328b2f1c46208c5098a1117de2f742f293caa8db177c07180eb0266009c007840104ae063aa35cd5f153915fe210870d11562a94a7194eb0afd518e2bf8e22a8c31a6c2005453a9b2378ca528ab2a8a3193c53c54459cfa2a4aa17c071269115fe597857ea82f2acc31d8aae9fbf3f7c566510b84c20e52612c34b0e1a10fc3a2843d174e51cc73e942b294229845598a7b060e309287ec65721f915fe4118a1317de15fc4118a1317de442c5088bdd282e514c186839d14c1505e4158a1314222fbc5ee945322160e7455e8ab3155a0f04557510b95822b44563910b158550268568a42849b1fb412687e6a80351045788ae10b0e295a8e7cacb239e29ba9fac36315554fc623b84730d4d32be5568adf195e2b029f0c5851531454e08b9152a7a72ba42fb8ad4a7a30d2c5538bcf15394f26a288a7aa7834d6c0d04077907e01da992d46b14d912362468824a5d70cbc4de527b953e2a945ae8aa29cdb17dc5834c338612290a25fcaf315c62a3c6198a5883bf2a742c48a98837f06940c740b389a6534203bc4bf08421c34059884300ee178423b94c50ffa119c39c8f4709a64fd48f98a351cda21ba03bc1bf0a62210ca2f84210e1a17140ef867708ee1ce42ab8f4700ee18bc9e98aa909a621bc51b8a351472388460f91f313fa1b4c4288ab51626041c1ad93c080ef1ce47a3843b08e611ec23b945f08421c34a4794110d4e122c71988ab02d60fdc1f983f902da00cc0138bb5155201dc269800903b608540c8946d13e21d825dac1b105e5077e0df8843084211dc23387390876155c0ef8577176a199433194dd006a073496e8071004e0694119818ea46b5024a0641df8e1a077c4e1caa10e9f2a9c207ca9f07d72784551439393c22b320e9d245150906fe42187391e8e11dc233945f08421c340df81d30c5e19449e8946109a621bc51b8e2118a24f3c36993051629074e39c8f4708ee119c1c8847328be108438694110d4e15dc2ef947511560fdc1f9804902da0bd4a6a8aa503a62c5c5798ae30a3a270a0e9caa9296a518c56d8adf13c22b720dfc70d037e18bc9e893d319d61fdc5528d9d160a4f8458441bf8e1a15dca4e948103be388ca4d83a5073a2a6454b92eb153902ce25f81eb10860e4c210870d01665314a0040b387d60e4c23384770e9e1084386927b283615ec33286630c5e176c01a8557008e53740e98ee50f4606fc010826500ee02cc057912329b50fae1c9843b08e611dc3a7840f298a346403a806d004e0fac37f8809291e194c3eb828f001e06ac0c7480989ea38ca1f5c47308ce11dc00783eb03561774a0886a711560fdc1f982f2881f0e4c23b874f08421c3420785db0aae46c403691752791103e1c9847708421c34a0d88090bc2154c98690d3081e53bc4e2440fa1a6003c0d5840e9013108438691b12791103e99292348727110c0128d0908421c341c987a3081e06fc9f8927b285651cc40494610c5e50bca0b886ea7e3119c23b84210e1a506c2bd86650cc600d4772800f011e) (ReplayFast.packedGroup 6 0x2edc09884e311c2070c0e287b7121e238c649892912fe378c745827712dd324e09884e311c2071401688e312c225fc1d38e8b192625ba13bc277003a08c47db4e8b89c6159c7454c93859e0cec6498411171d09de4c2892904ed47ce23d8a9ea2b7229c460c16d19f51d5644d8868821304cc084816e85a314642d286a4816720fc059427785a2000c24a87610ed21ddc13b40b388f61c3405983bf0eaa2c7c58b8a7520ea2a3c1838825169a4ed450c8a11038a279c5ee88c11ac51d5638687549f9b181c8bf48c1976e138c09881cb19691d5642387548ffb06748e240b388f61c342e2946714222f7450c89e71426238460f89d701663d1c54f87fd1caa2a845538be92442471443687731aaa358c6938d43081212d4127817917321d8c27188c1046111ee554847b1549061651a91f7030914ce229800e88f73f3439e874508f61c34423883f0a654536186830f147d44a63db8ab69f9b1d1441f88470e7a3f32891caad1bc62b0259dcb3b14f5434e4f98a38a08f18042ff8d38a07f01bc17d46dd8d761bd2299c5c509a62a9c54986dd104620942c08eed169640fc51a8c1f295221444278aa1152e1ae429991f6a07f179466583a3074a2a8c55094a9152e3fdc6ce8585193d3fde8e984e313f627946b146dd89a6284c50c8a11183e23844fe8bdd0bca332c5518aa129521ae465691d30db93f363868755294101460288c929c830d6416383409b830c1c1888a408dbb0d6c1ae83331f7e3d7223dc6dd08f51d567a58a131422314460f8bdd152629e43aa81cb14bd33ae9fe85e49997134c4384cc791c21d82643c84f154d2cc63e682b5052d27763e58810900f1f2c44143ab875a0eac01a47fd9e0651e23fbc10709564ada316ccc710e10f0e18b83c288ef182495d43dd87561772076c1b728e102ce7819467142231445ee90df10e241f45db9059163d01de23d8735016601dc308860b08f603b42f084210e1a2cc423384770e6215dca5d407788f603b405985e1108e01dc20c872b07ba10cc210870d0e6250f4869945f109e28a47108c51279e2f8c9828ada88f720fc42180ed01662cc423d941b0e9a1d1c23b84210e1a211c2f0862d1e8e1ff48f98a350bca1fdc8218f848c5b2a9ca6794be88f711ec59880b301da1784210870d1086506c316944328be4ec4a67884e8c5b11ec05984cb16621d2c7a3884301da506c42385e108421c343fe88070c5a5334643819107a9201e3868421166211ec05985e101da506c3a5880708ee11cc4ee48079086211c7208807281927769db9401287a27745f48ccb15d52d5e6918a869663211c21a9472905b39545544807a87a518c89494288d431a84200447b88664b3220dc353157d07ae5098a1113ae2f7476d944881db176c059c4210e1a4b34005800d083607ac41f80b30bbe211c4218747086611ec21a874d0e6a506c3138b57286e1fdc076802f100d1fdea2d93da88f74634239882c81db03b47fb915b00424532059c843108e11ec31792cd03d6108438684330fee10d439a8b5701662a9a3fbc421086a11dc3a687350c5e1c343fb904328be37045544a0789f61f5a4dbcf651539201e20c800d29122aa4210870d0bca28dc51a8e21183e2a9c21a945f1e8e50523fbcaa90e9e411a2eec2b5080111ee3a381eba59a108438681eb107e11ec2ee843508664a522eec00b083646349f8447ba59a07ac41f84210e1a11ec39e8433166111ee966800b083607ac8c68477100e1a9a0f5c83f259a1084386884303d610d42198a0683d7210c423862f259a10843868435293a10cc398874b207e07ac720940d246a07642ee82fd146e28d47108c51183e4824a4341eb8e1a108442184350e621d2c81f8433086211cc23d8477083207ac5d389b70cca15ec8918ceb207e530c5528aa70fee02bc0b38fcca93b4b344238843086a18bc210870d0ca2195c23b847b0e621d2ca4e8e4129a65032a4ed16b02da530a891c70d293a448c398874b207e0c5ca61549d914e194c2ea840083b3076443754998862009aa47c19d14e551fe27784fb102151e6a578b4ca8ab1f3444894c6a7cf4f9c64a4235846a063a6ddc4d31b752e563b78b95195950eea648a74a83f507c56f53ef91c21d8a9aac36319594b36423807681870be406182f2a17f163c85f45dd962a29b4564940b0bb9321e6438b2f0dae47244ee8ae1165217dc5854c87965e2c5c57593d91995281e675862f24f527163d29354846f08dc01a45dd861a2d3203bc83f00ee1cd403b87470bb919be019866e8bbb1774a39884300ee1d34a1b92cd190e10ec03b874d28e60c645d389c527de154c503930ca7df4b34643843b174e01dc18c84770aae01d401382f304b2097ca1d52cd90861774554947308421c34269945528a63b84317941a8bbb01dc39a85dc9b833b6c51b8e2129322f8c3278a868bbb01dc3a3807710861d34a3c8c8700ee16cc8218077190e16cc68c9473298a46c43a68473108610843868dc128be3d1c26985dd291e18bc9f7886e990f321c03b874d0e8e210ca3c4c8780ee51cc39a87470886210c3868c8708422d5c252945f1e8e2a9c26994cf289e213ca4093d9020e0d6c36989d517ba3b6c4388a9d0c7a3d725abcb19165a2c845938ae5161e1ac42fb8b56990f01dca3987350e9a1d1c23b846708e6210c0f5870d190e))) (q (q (ReplayFast.packedGroup 6 0x54844184213888a13fc23f40c582162284945955502162284a9082130b4e15e428c80c50d5a1a9408a813502dd084e08595552ab6548410980c59142146467d86a5018a3de424384192989084ea9088431142146435686a5022a05bc018802f04263592aadc5bd0215555608588a12a42435aaa5c39d2a9507c612381f10685554e55b8add160e2b2c5448fb314a5042e421810aaaa30bf418f9551152d4e665868b05160e4e64587410b95422a9c554810b081d54564f08a9ea94b0b1c9435283a94a2b6a085caa1153a042c5534bbd99360c9c52c410b977a042caa995150bee4a0c53c555385fa0c7c54b8a932aa32aa42fb8a95124628bc465904b14852ef65de8a9caa970c0402d895592aa4162aa4c51d1e2654767a28a34977b042c5de8b1f164251b4a3a91f714462f74634951d15d92ef6a908bed17795476a908bec977b2a9c0858bbd0bee54525dec10b0fb65544554951d1525042ea9088a302162ef417e8323064a2a746099549154e17dcaa54bbdaa422ef2085d521177d0126024810b00f12e1e40d8b8705e93ece1638fb2a5070bf4aa99555157a2aaca0883631452267c4a29117148a0c9ca6a928305c15556aa98e7d064e55545545553955a55241939552aaa35544556555998ea445aaabc3232889555672a955514b22b4464d8a8eaaab3954a088be51445554e5718ae514922b0453f941122023e0aa8ed51d15322a5484787d4aaa32b8c5728ad51582553e31d9290aa9b133c2638814aa975354aa48e7d283a29eca4f8bf51489552673e8aacaa8f3a1c0635521907e5482aa2c76d150d550e5648ab5150e2c6456d8b0514a20e7464d55419cfa2adaa9fc64f163154f66178546aa77099c1795521aa422a82a9cc305148554de73e8a7aaa6b368452f55339446215aa98c29103b554be59287ad165954b658987ad163154ae55e8ae3165a2c3452c8ad1151e532c64d54eda9da296270ec3191c3954a630385b30aa954860598741154e210ca908a9eaa4f524c4de5521aa420faaa92c25f04c20be2a91c5bd20854b86970884e87d70fac55448cd96262c149ec8aeb119a3582a90c7470165547e0c4800eaa3b2b249ed9290aa37055c05655198f6e514aa8bc191238954565718ac1155a2b6c5728e8f0ee64a8aa89c7b715e9544683e8a90aa1f502c58c550d8b0a2b7a4fbcb9313ed4a1e2fb9286aa1706dc375550980ca003a16ec03105b9541e54e8a9714f234ac5214fb7896a3edaa82ca870d622a22a81cacd069a2a2aa80d1d5152953fe22992e4a9fb1af445a4ed98d723b62a7dca9729f34c1454c54f7826e05040674a0d941a213c429927f0efa0d4c56654f5862a069c17d43db862a0f6a997cb1b162251b499754f3856e0feaa78cab923aa2b32a77caa7136e213a9eed3dd164953b65718af31e1e2a3aa75c7cd075e220a059c843016553a6571858515e52d5e5ab8ac8a9cb00c401987cb076a220aa71d4bf29024f643b991d515824ba456354c7a98e2a5aa6dc16b0d5553661908402a9a74d844284c4f81ba313c1554b31875e2cc2a68c68b2991533e57994411586248c55754cd811e003aa64cac712462acaa63cd9d153948364f389fd0f62483413887e89e633cc47e550338f621f7c8198b589e4f3c9c225496d92da2eda5b5c6b117562dac36954c38b2a164c56c54bb84fa3dcaa5bca850b2a29028e8c76d0bca380c9f38a3703820a6471091d1042922f67a288bc9b1f363c4b140b3907e02caa5ac5bf063601bc0b48ebaa5e34bc498640b381662aa29ccc9e116114d9e9c1947927323e2a4e1cadb0b262942302c1cd26cd11ee00f89c10c0902ce059847b138552be088811305e9529e5228a4712462962a52cadf13c22b8aa4ecaef13c22bcaa44c03d00c1521e44e8869080a059c62b54798b7246c29c6cf9d271a22d2a39c60106d9519e16588ba816702cc5544fc3828a3f0aa31c2c71405516e2c0940102da246aa1ec793070a21a27d3c9d712863e9c4b75437801201e2a14c31503620852059c74b0165506e1a683030799505655782c71501503655982c7150904060809226a7e329ec7898a7ca7630b6c2a552cd857a0c544538ba707f94aee3e98b5517a54ade2fd8787109d4a561bc8bb4a1171e248455235914e301a904cab31b9e2a128fcc32102da10128fbcab712462b2a838c119004d0c2e1859070816702cc55251f3945241642b2c39f0ac935be00f8b79132a2d642838d6ea3df26643c48b551a99444e4cc8b552269433e26b86f49f7f32247ae88729f6f12e43694e8b8ed61b52649ca1d1196284c60f836723f2214a5f4cc1f13ae1e1c867930e971f12dc427490f86d647ba2b2d1f12225078630090a110a5071621487870da502ce0598aa08387137c86340b3816611ec38691f314be3d1c0e2883f03861edc4378e03146e0784710890e83870c343db8f470b8a070c4f18a13146a358c4118bb7192627545c28b930ac9070e1698f470b8a275c60f81c310462a9c5f489991a4e350c25a86790a7e258608388388acb138c2b2896104f22e3c7df8411089612544c2897c92c3138c098802d11c625844bf83a71d16112c473841106761da2649cd5503c2243e8e28aa68387286450889e717ba070c6aa427793ae307c90441c58f6e0b4c2e28825276a2d345098a191422279c5ee81c39ac6) (ReplayFast.packedGroup 6 0x2b74576851d1d8a2adc1ac8b21058e280c5118f45146a2c6c92288bd10a6243c6be887309721ecc7ae41f19e262b2a085d1011d02195432986570c5e042c55f803503e250747628ab90f5a21bc51b8e3711d507c655f883f03e130c67d98a3683e32aac55e81f115721eb44378a35103b307c9aa41f195562af4673876b16be288c5ee81d8821720fc8808e81154e195c32986550c5e07c454b88a51e52042c40e8c31197e1d04a9f4c318e9a30c240ec8a507d62074618c359058e0b4c327857f1862528a085c2c70216280c4b78a23146a373c487924517a617fc3be8fbf164d3ca60f88ec5aada1d1c2de85192272005c8d641f1858e19dc2e281f11d8a2bd45618af325220e741a685ff0c023c4c51b8a35128a23ac60f89510a46148429d824706820b9c46b817b11753b1628e82c705a655245018a2329a600d43b58ce72a3a4c8a673c8a10e8e146467341f1858e2b045728ae3069a4a441ce92931e2612e451a8c1f12a207c2740d1012ad220fc35c8aed15ba2adc31782d3163e3b1479495411d02435a794cb1f15ba2bb44468f4721ae1d0419288329d8b2c7c7368b070b062adc40b8acb1a4628a482a9571133e26ac794856a9d37228c19182bd1d8a19cc0a28e9aaae3205c16985830bee504482a8a29133e26ac79d856aaadf36845385569aad22a4aab6c3250b86436aab4c83f2ad22a5aab5cf0f14b555a654c8a9d154e14749564e818b8600543a68ef70ce6050c09c8e80aa3b547461255658602290aaa4cad115e6552459655638e8e170c7234b6ba0362daaaafc4c90a35557615b81b3234931ee28a8c7aaaa701742fc8548aa9701742a447818f02067c5d551878a3e461a46ac7bf11a9465e84991969d931db476454eb8cee0282976c38125d94e2618d9388a00b0c048024f3989ce3ce2798c5831e6113962c484e4a8a721aca2954df8e3e371a0e5c86b03952f0e2248bc2a8b7516c597520d8e1e48328aec58922b951ae38892208beb160c2fa401185a600420e3c6bd038d4eb635c93aca237164488d52898bc64a22988c7312621493e163924e8fab0cc43ea5429856e50a2a1ec2c729bd50c63888828a5f7133c97d5421913a50f29b0c89129d5070e25481c2a18f12a4863518f84d2463a956c2c70bee3f5c6e751a58642469293ec05d0bf242aa0e3c7b1038e1bda880c0c515493ecea6a88ea98bf16bc41b4c19944e2a525dec4711029031641f80c496770b8ca318940844b2a5c53c8a9d18be290a062d521044a03142d38c19106220dc4508b3b063a297c5538aa315421c5c19e4b3b844a03142d395211062228441b8c1910860bf459d832715522ef4a504b3b954e535459d8bbd9526134caae8a9496772b945488abf14b64c8c93e40c5844a031459d831906465114a90888d18252cee9568bbd154e0314956888916760c7c17e8aa1152e2a4c5548a95153a17dc7d9904b9246440482552ad844a54846094b3b844a54842d5883116762ef642188ae967708942d59521106203144448b3b157a2b8c5868ad1151e2cb4a1894cb17792cee0628aa10b8a2cec19394449677535431c8a9716764ab45599361149d4ab62fb85911f66291231cc63915c903161128ed101894366ab381b5043e086c15881da9f67291c3db86e09677554c59d8ab32a96293a59dc6390bee50445148a2b144628b44cf89f317ba273c7f481d90c7e1ae43db8b3b1f662aac88b8a449f672f744389463074614845ac8985200608bc6a0463995a62a445968abf161e3ecc52d4225aa4218e4112831921b22a9c54c95632a42031431c82252abe0614a1092ad1565508655095210c720894aaf81852ac62a8c953809d077e1eb4a358a37146a28ec4d58c1f139e559454e41858632553c5728add15be1eb456a8ad90c7621bc51a88e1183e2ab484e94210ede1d8c11781851a9f14a46a75567835e467aab2d0930bee160c31d90991e614a9e55093cd15461eb4a358a371476273c5218a9d136e18ec9535563aa4218e411283192a9e2aa2ab0c44524c5557ea908639177e0892aaac4cb0dc9553e4468832a1af51b4529829b9b9e31d478742258c72031414d8225154d207619190d6844b2a645498aa1152e535453c851d2a420fac452835914861ae440e8c01044a309c52f429b954e5554421829aa55b160c28e85f723b2134c6af4e8f8b864ab214dd4d50536557c55b429b95322a84aa78ad915ca29fc56f8e8f0536357aaa7c51d2ac2134caa7946aaac32c3c99186b9250d555655094d510865554aafcab3155e507455f863b1781555606286391086546673e88a3184d18e631c8aa69ffb17047fe463995262a5431c95552a322aa4269955da9524a8aaadcb211636134c3b792a2aaab5484445900eaa3354847c74ffd864e20ea7c7c8a1201d252612f88148c7354645534399869a0b1c28e858302ae016c1808c9b13da3ff41cd8399128225244a18cbd139e259c31c83d316b20a947c75519aa322a82aa7cf1f146954665498843152e2a742fb951912462a52a8cca2317ba54645544fe19fc2288aaa5d40d26c34d845638a852a962c3aa62c5f72a9d4a2e56c8ad515822b9453f8a49073a3e0c7b08c689ed70c7c4324d65864e2192062c0c5154d0fae45285c11ed5031654f80c51541042ea1189e10afd031608585bd018a359444583ea9acb)) (q (ReplayFast.packedGroup 6 0x225c4184e439c8626f2ad9c76b0dca517aad8c31f1c014c9699283cc9f1f1cbc7c755af9a2a00d26dfcdbf10dd56b654c94270ad556ae27b84fb0e05508e57794230ad556a614482850e091a5e34b869910610a3e145828f0e09569e1b18a94925308c44948b58aad72b94ab58af4ab4b229489e4fdb9fb62c62ad1c701101d56861928e00973f13d46318b9f0e09434e3b090d310e1567e3e38cf6ab3b11547fe517d913230a2803d44f154d3ff6384870305261f5a72fd007161d30c635989ac984b2b6c5758b1927b63dba27ac70922f61c0a279c4f509e61c0a32ac74d064e45f2085c8a10e923ff2062ce5f0216194442380c48217397c40f88470216309453c88a5063230c432a5515aa2a2962acdc6b90ec5566638b8d78ab2f1e94881c7172205564e1b28838ab1f2d7c53c4e7b9cf621caaacc2670379555e55a8ab7157e2ae44f08abcaaa33b1437284c3004d476e8ed8aecaa2b294c52a89e114a10e4e1c98acaa9a304941e74ec58dd2099c3724e5f9086061242ccaa7152a2a8c52f89b71cbe21624e2d45f138a2c4a112cec5154106160c28847018a18bc112933d2a2a20fca685515844a06144238ed10632555a954ca8915222a3c9548a86a9a3339c9cc945f2b1e2a9a6ddcdbb109d485e6228b189ecb0c8c45187491065366e0ed821c844b211c062862f044a06146cd883f0e8e23fc2d5883715522a5c90b8f65153a55442c88a44a42f2cb45868a590b223d967708a3b139e28d460f8a95154e2a742fb94a702ae53426cdc185108e031431782251b363d94a2287492b293d9631c952b153a3b8451a8c1f1eca50424b1c5f712c5446e40a880b05120afa3f2c5f70fc939562fb8a790fca290a62fcbdd2b212d5e42988510ee64f624b1d2e916ad1f96aac8d22815b016c05645af8f361b92112caa9044a1f942d78847018a18bc7708a3d11962a8c4b18a9f13c23eb23f2caa9044a16bc00b8185108e031433286630c5e3b8451c8a3b147a27f44e788cb1546258c2d58ed10e820bf462f8e55152e2a5464d844528321c5c51f8a9d0b22055c34787e507a1326e2438485098a146a62fc7ad155a00d45598aab04da485a4b1cb07159651d4537933314a516be55481850b5e089442380c50c5e258ca22831f106e2a8c3868a9f0eda54524b1c847044a3daca2248ff863e317a112c847018a18bc0c285ab181e5354ac98aa315523b8451b88ff128a2794acb822512c6550a112c847030a16ac607959315523b4417e822492c72a5c64d8963088a15ec03f911aab2f2acc56c8ac7149e2a141a689ec844b2a54a6a8a931caa0892acac32718bd4cbe9978b1e9937326c565521794c2291438b82a71af24ccc0ab8591293a1fb490b83a11de5326ea3a8a531512326c55b407d823201f2ac7d58f155140162c89004a83350646b15593864e1d3462f5545aa8a2a2a88dca79152a2a7488d8a42ab2331045505515952a2a8ca8a8a5eab1f36ec6a647e18fc2214a617cc2f1a55563667393990b062c4458d8b1f28da1df46b88c751a9954b658c952d1abd562e2fb863b10e62df46b851ffa3fe3102ac4c32510c927165888ac914da2c5c38b89c49cbf397c72c55878bee2a9aac2cec914d52e0e28e8b82ab070194046804c99cf339c56e55818a2a2052abfc04d1ed60262abec02300421e7aabdc021036e2e82abcc78d191955dea548d4caaeb1d0c18e92f8aac71bac03b86e69267406c4998df52ac5061640f8847030955ce3d284d3164d55c668b851aaad318ec55446dd888e1b72ab1c2c9000d55264cf9506aa83558c551553f8bee541aa8ac2a727cd452660f914892d71fa44b583d299870c9c661549d8bf2054e0a9868aa00b267c47f894520090a7e14f87e8a54f170c91b4cb98e8e32e2941ceeb278930c62de874110751956062865518622a8441f8ec4a3b752745754ce7a5062b92612cc25152530c606286530e8e4a9a612cc3119ce20fca8a80c50c5e476c612951d946a307c54a8aa729524752a8ac0c50ca61cec953c8a10b7a146441d91952359476e06286551551339e550883f018a19546738ec487270e4c5644ec595462aa4a8a8aa699cf031432a86530cae18bc5548a95006a2a9c949876b19cd30c654486b9150229f4062865515220e7453f851d0c5e5444618887899af17dc5f78c1f19ae496a74dc1b52ace22f610f821b050a076a0c2caa515423b1445e86b9030936d617981b70785103e35c8a88830b2a846da883f154e210c0628e9b107e18bc0c28af515de51048ed418590863a6c207818515523dac95341858e820612207c40f1551528e23886e49d371d1c5df4db5818a29ec5408e9b151629fc542851d29aa20fc53f8a8f140617dc6da4e9b908639f43a48e9a9d8b3b1454953c3983e462a880ca37135640226c0cbef183e25bc6c08b86a1af160c2fb851d124628a4516899f135623ac4e7925b1ae237d416782cd22ca1a2c45a815711da017a7dfc1570e453b160628843107e18bc5538a95155226dc9484e81a3aa4f0c42748bd954a042e8808e81021622f435c8ab6917b195432988bd0d722c8445285bd1d8a193c794c3230e9a20ea45ec83f0caa18bc35c8b2115962c7ca3a929310e628d44a881f18eb23902085d1011d021954329862f02162b745768ab7164214747a28a3503e222f441f8b1e917b) (ReplayFast.packedGroup 6 0x497c05b85ad0b7216fc2e1858100fe0d2c1c18e8f03224f1c5aa82bd112233fc9608cab0762318a5aacb332d02208ca038b2315c22bfc5948b15188a2d5487b53c790861c349e396819426284460f8cbd2cfe2bcc586910d160159fe93c88529d1f02d419082f6824f005419080b524be16b42dc85bf0b8601fc747967f05f60d2c1c18126a4bf1d1486c41279666476c673939928864c145098a11183e32f4093925eacff0c8403f85810b8616fc05a85b90b5a3a3c0c881b519f2485a747c0b70642005415e874b258246940c4967b1d1e2e9a917c32119f13a3e0da81910b5a16e405a85bf0b86160403f8321002a33e490b874b0a2a3a3c91752179666476c6739399288614749828a131422275c65e856d24be40249fc9217164148be0d381b5090610842668cf9245e0af4407821d0526076ab3ed2790bc62c02b3dcd9b29cf00cc01782b1043a318c1fd545b8642005475d8487090a059c2629387974e4e1c0134e8f86420054747808f08ae114c048800f19c3338401a4e8f86420054747821d234a06247f7c1db006600bc7f74e8f888a01fca7383f91d1e516a8ffcefd0ade567c5958ae1163a47fc578559f99222a8aa73c07f1ae6516e15e832119f2572c599944323b60f246738f8b07de48a28edd1db15e948be59994e69fdf1184005809a9b0349e45534ce98642005417b83db19f24a9c0da81a716562c64acf8d810e7259dc00796791fde07446744fef806a1424b3d4d81a54e2cac19082f7036a2c64acf8cf9165a069c0c882f506960f6c00a8b210d623fbc15e874b0a2a08740e0945b001e10c49d08489088a114c2c085bf0b7231bc2bf8b0f15ca278c9178d80a8b70c843a58015057a087428a81db0526204c40783f30ed6463c91480c71ada023ca2d4fef965a2c9c3be8fef188959ee22c8cf7090e120c3e385bf0b7216b421094e6ab3f1c34388871b16422c9c00a87c9273a57441e19677001e0194b3c959f006959e604681611d0959de22a93a0a45f17842fb922f15c959d64eb91c5032e1f4c60f86b31a4e350c7db82d706d625bc46b8df1107144862c28a131422286c5f78cbd139e39149c8868908424482b39c4f109f61ab2b38c5b72cdf10fc507566dab52203ab35cbbd0dca0a24238880a977b2ef4372566988b613d2b33c0c50ca2428ab32cee1198a5042b31ca93248a29e2b30c89b22fd53ee62894faacbf2b0c2c28ac0acbb3b6c554565b952e59668658a98923305ec26a8505034224644ca53e38d661db49f18c94acaf06dc37356559426432ab29c72d1bc1317609080f518b959463bc877b11ad593e5318311148d593614e88deac97474c72487e6a1931e0c86456499b3e389ab23c1af0dcd59162829643855224ec4ca5641858e42b275fc4451d7d58fe9f08a96a937526c51454d982c25362b1ec5811b1958ee39b8d72ac732a74b1bd587152d58d63c7880eac672b8cb18cadf1b922b6ab17c7270e05530ea618a490b1e293a7f6c0911fd92f6e5ed8822ac5b2ae455a8abd290237228cbc0dd02f60d1a823d093208e465ab10c18d03a958368d2818903b54ba69748a9ca5bf2cbcb068aa3154e4b7c54e4ddba8be2ccc6ed52df8fb6588496f562b960e35645825629836a1bb2974d2e9153d583656c960d15c5588eb118822a10706d418d82f2854b0a9484149f78eda1eac1168d7913ee2e72b13c71b0d66457ab12c7ab20422d62b11c71b153d57a611887669467389c52f41f383e62c8caf48b1283e728cc0f98a72a9ff002ca7f5617983e2a4c55396171529588661090bc9d37005474d561f954258766ac8a9eac3757b45505611960e584458d5619974206cc013560d95ba2b7c59e8b470ede1e945098a19183e23844fe89e71b662f3c76c87e90fce1b742fd85fd04961354469537da4ea4df2671c6b319c510362fb8a131422286c6288bef197a273c7288d711ede1034344868b09ae5832b0bc9b7124558568ea8aacac270ff42018373174e09a40898394ac2342f458f560f884e1c748a191c4ac1b048c04f9072ac1717dca0856099556518c53e560786ca24bab02ca5f0e3a2a7ab01caa32c031c5455052f18e724bc205ec401017a0ff2affd14f080157f699088248a7b16e429e55fb88c6203aafcc1d12bef005410c55f58e6202caaf9cf03104d57c63888aa0abdf572455255ed8e222a7aaf5c015235957a638f8a70a5fb463c97e55e7962e31c458f53358e8a4cd2af2cc3314f1578e54f9167154557863958ec499ab0c8466a55df835e1baaaeec7a5154150b6a2f89d7183e213ca1655db896a12bc34455d98d662c5aaebca8b0e362a1a803cc1f200d57561f683f32365546e54e8a432a362a526a7cd4f12dd574e46f909c946316d451855d1857206c410f4d7789fe35daae7cd5917164c3aae6c2b9043e099c40755cb86364be2885c3ff2216100a828cb17151e414453a55c9a672209aae3cb250e362c5aae2c2b707f607fc13541d383a62aca4bbc76d12ee208aae1cb150ee62ca2ae0c1d11ea956fe0ab8a42ab7b115423f52f183a21c1a8d8c8891ea5330e2dd8cc2938b51a44e24b4b9c42311203bc5bb236201cc18f92f10b760c7c5a58077106d56ee3be8a9eab7316dc60755b7a9aa28a44a295b714f1409e2dd9026ab6f0d8c1704c0d8b6e30325e3c741178d15ce2b987e6ab6b)))) (q (q (q (ReplayFast.packedGroup 6 0x2cbcacf8b2b1646381c58e41278096335400a8321019a01940398cdb19be003c0b08451006a0ac42298455088a0e0c67e80bd110e226477e8b2f024e06440da8b330ade567c5524127802a0c8402580cd00ca01cc66d83e2816f0054190804b019a01940398cdb19be003c1c18cfd0afa023401381b128520adc8d2873903b60a2ca90874b04d600540ed80332abe360c02791a50e1a1d143a68b2f152e430c90b913b26390236218848509021d2c93a841e8097012c0469367011e024466d839119be003c22992e5009602dc093874d016602349b38cdb0722023c66f800f08a620f41c18091002a0f8401a86710562227c8fc43e1806613bc0ed8481285252621c8c9a70096049c3a680b7011a1d149b38091011e02cc3a5870d064200543cc84bd001e0f840d3842108e6119c1c88605006a399c7a38ce72886189c27e86592732367450989d7285a49e48604e678cce15da25ec04b19b6023405b81270e9a02cc00a800d08a612f42408431174e009c0d89429051a076a66dc32100de2d960b38eba897b11cc20f84bd09d6127a4d3c08d0122023c0258321002a269c1f0845309024e7c025832116ca3aec0b3938696cb0c8403780af01690f8600781a70c0a00d422b84810a120f824d3c08d0122023c05b8321002a269c057816716ca00d49c38431001e069c3024b6580664c24006843103b650a401349a7811a4d9c093874508ce10843a680b70122023c059874b0e1a012c19080151d76013c03780b50862524c0bb81a70c0a00d44d38ce728862d94454939907fe163c6ce8371227658b466d8a11102e147c2908a2916022bf49c6909c96cb19647f749a78cce4b921edc9a715c62cbc56d8ae123722b7a046c04b011a01cc2ac947909960f6a046c0b7024e1d34059874b0e8a1c34025807f0642005404691b3029205b40578b2f19f247fc4d38ad515c22b5c5b2910c934f2cbc8ff8e6715fe2bc498e8631134e4432733c8231426284460f8cbd278e58cc7338af30efa3f02733c8231436273c5088cbd14262fbc1e4910d088a2c0493c925b1cce1a42046c1270e9a1d143a5870d016e012c03f8321002a00c4046814102c2050c75d804f00de02d40128fff088a119c2368461083a45e491482112572339ca2183c923b548a654b8b2f0bc21c34a908623242e0e0c2a483ff13362fbc4438bdd14263bf476d8823165545e60a080b509a21e641c183fb041a4f5a7ffc141016a013c7ff949308624e7c2404fff828202d40a1874d0e8a1d2c386807f001a337c7f78b2f22f2120427f9275098e3ffc8ff92291046284c5088bef197a49b456a910d15ad49b690b967d0a9148a65708aff15e244346e69288a2f3337c597800d00fe0e446848fff24520d2c8bc5229834e4f5a90bc51f0a3a2b9a8ffcb0b16122c3458291b9a4f237227f7c513090234243534cdf834e0f8e1c193d6824f02dc0258321002a0f8c018809102c243649148127001a49b227cd54f0449049e1f1804b0642058475d9493002a02dc0378127090a10740188091235a22f40d88027098e3ffc0a082f10a26328422281912452436403f8c0f165e13e441e91b889f32ccc59791fe87c702dc025807f0642005466f8ebb28b6497c0b68167181e3fbc01a84571dee13e4276809b0912002467c88bd03b606440d8821d004e0af41fc83e30876220c59792169fdf012ca2d80b70642005415891a5043a069c7f7808f0a65337e05b804b06420054039806500de02bc5aa9493024e1214229809a96ab00340d3956719be00d404d845724d5049ea498431174e009c15b967a816f012c19080150e725a0405b803508b2516c243806509e2319c04d40b78e720c8400a939d009602340a08161001e3aec22a806f090e121426280b5974e53cc013404b864200540938739273a012c018967f2cee2e9a025c0150642049c39c968116aa02d405b85ad0b7216fc2e1803508b2012c5d3968327be0beab41cba70e725a0401a845907be026c0058cf908861014241850f1151012e0938739002a012c98a568183a20ac410e5677811a59dc007567f816a049c39c8321002a4e7405b82fb29ce00d40468141001e0fec22a93df83fa1c2298ac4591de31424241404b816a049c1ef8b550e720c8400a939d016e16b42dc85bf0b8610c426684cb001e59e40258cf905ea0e4439c858106960dc498a821d03a20ef420188a917363bc298ac07f057a0ac48bc80352b56177a1efd31507bd2d5609387390b5a16e405a85bf0b86160403f832110862d5417d91a506960e0c5d382bd22f24c5621e8de4a2f35a04b3f8b17164a466c5944b558b8616b40938739064200549ce85b90b7e16040c881b522f20d2c1c18ba7262a0ac40fe8b54a62b210c39c807f043a074498a83b102864d5c9ef967fa4f259fc51489ab278e58cc6e48aff15e24434585563395fa2c248868aeea78f2be4582910d15d54c564218035251e11642848483084213344078e2327ba49e4b3f96331452267c9d15179816a0c8417a4b55a62a00d40469179001d049e09383210b8616fc05a85b9016e00545aa93c6a373448493c8ddb16462bfc58e8b1515e22c2c62291b92219448658f8b1716522b8c5798b0d160235642f1863122414f1e2c0925f1d1e0bec0c8884319f24f7c93c8ddb15493a3e4488c0696ab049c42180150642) (ReplayFast.packedGroup 6 0x51f43588843143647249fe89cf0a8a1a2a228c01506420f6c027925f011a170c59985bf00963a140a485b90b5a1604228884319ce510c8ed93991b3a17dc5098a111436307c5ee89cf109e4cbca96868b0efa4fe2228c01506420f6c027925f011a170c59985bf009616042dc85ad1d0a05248ff84511046284c50d8c1f139e119a237c70d0e9602cc8ff84511046284c50d8c1f139e119c5718af31602178c6694467a4f21a2c6938f4e88a347fc5918ae115fe2ca458a8af10efa4c7431887231cfd0fe63588d6c87e710c401a84511de10f6617a83db009e0f8c0fe804b06423a140b084f9270e005492f808d0b5a16fc1ec83f307c200cc14981271d3a220c11243e380960c8474282fb07de46921edc321002a497c025801506420f6c0a480c700ca02342dc85c30b5a16fc2c083e3088a0fe42338b3319ce510c8ed93990a3a208c5098bef2b0e1522233c4f906420af43a592c1030a4694006951e87f30f6c0a4808d0b5a16e42df85c30b02210c23382bd0e960fe2233cb3323fe119c5948ae328fa33449364467a3fe2ccc74f84671046284c5f7926d2c61119e8ff8b2315c22bfc58a877d24da31d473f43e387b6052404685b90b8616b42df8581002a0f8c421849907f20af459991ff2242119c74f8ae115fe11bc57844998e1a1d2c8ff846715c22bfc578931d08df18c45c144679046284c5088bef197a49b456a939115ad0fe61fc83e087c716b42dc85bf0b861604190846703820f8c15e92c087c72ccc673944323b64e6428e8823142628445f78cbd0a9219f47b743db811a16b42dc85bf0b861604190801507b61114237846b24be0f8c15e92c10382119c4488e3b07c1119e2338af115da1264575446788ce2b84594850996164fb42fb8b8288cf119c56d8add09331c446ac8bd918dd119e28e8467093258ac28e84990a1226a45f7854928da17dc3888b168a1330947b78d590c762c8224cca1314222fbc65e8549184a1c44a3644679046284c50c8a1117de279c65e8549184a31bca3643e387c62ccc4218ce72886476c9cc8d9d0a3a284c5088bef197a15247b785f727f90f6e27c849907b600cc04685ad0b7216fc2e185810642005492f846689f3012c190806f02ce3a1224cc321002a497c00a802f011a16b42dc85bf0b861604233c46707c2119c14c82bd07c62ccc4218ce72886476c9cc8d9d0a3a56345098a1922762fbc4fe84210a92120ca0f85f709fe54bc3f643e186420054b06821c87b702342d685b90b7e170c2c08321002a0f6c032803524be4e1c15883e108cf1d2c05983e287c308748bd83e10a2a203c266848287c30f8c2e2884328864b7c8ed43db811a170c1ed83e1016600d41fcc04b002a0c8406382b129ce0bc48d243e1811a16b42dc85bf0b8616041f087450e960f8a1f0c01506420f8404685ad0b7216fc2e18581030a43641f1418586420054ae88185004d0f6e00a832107c202342d685b90b7e170c2c080bf24be4e1c1ed83e30e9606121f1d1ff16660f8c4118a1308ce2fbc9368f1a87b716fc2d681270b72170c00a80b3030a4df4007843122b246320c2c0150a2a120c05bc431001d02360258321002a033467e8cdb19aa013c03980650292058404680b707f20f8424c84f90a660f6c421818501661422299c3f9009633540b0801506421ce4b40803487b70f6c284d1ad090a326c26295d1004d0f6e3a2874b0e9a0f6a27cc04b002a0c840668065016e33540b083f907c21264046814900e6013c66d8cfd001e115420e850909f21d342b444f98096335400a8321019a019467e8cdb00e6023405b83f902c20f8424c800f08aa10742848149009e46b445e90d90362009c28a84f907b5142642181850166463493b91ac893314cc2be43f9816e012c9a18655016e0054190804b019a01940398cd519b633f41fc8843030a02cc33682b7004e142424c848909964632336c6550096005467e8321019a01cc42181850166019466d821d234a062400781b108a24e84013465599b6005439c8459090e142401384bd83620adc8d243f98066012c66a81610642005425e874d197e57541fc93ff1b3512f6046804b19aa052400a8321019a0194039804f19fa15a425e90d907b512f61908015057a143c10e91a5090e0624228800e87b72cbc8ff8b3307c612f41ed4569965e1c343a2874b07b647fc1f184bd9046284c508846717de32f49368ad515ae15a49c843e3965e2b8457f8af1263a49b4318899c816f02340258cd50292005419080cd00e6013c67e862f016e3bdc27b84ef0e1a1d143a587390e9a02cc240842107c6199c59791ff08ce208ca038b2315c22ca458a931d18b1119e5098a1b17de273c936868b24f22b8a1f1d44319ce4e642c7913b0a3e2c0c5808afb15f2278457e40b7809633540b08015064203340328cfd024e0f842998015009633540b08cfd016d0f860d38605006902de2bd8126811b012c66a8161002a0c84066806500e6336c67e838319be003c05b83e1011a009c0d893d687c3114c22881278cda210c33940b7802a0c8402580cd00ca01cc66d8cdf001e0e0c66a8161016e114401a82b1107e049c960829119dd049e025801506420334032807319b6337c0078cd502c2114401a82b108a611542228cfd024e0e5c1d78c631dfa384432a821516662cbc0c8856f0723)) (q (ReplayFast.packedGroup 6 0x2aa41858049154e19f431785df1dfd19f64378a35183e353454b430b85f251c41a58a971aba28d451e8c1f119635341854655888a19f445086548cfb1cbc08681af0dd211944184655821a06bc7dd878b0ed61cbcab3831f05fa2e8468a8bbf11121fc4964818d1f5659c49968aa9153a4f3432a884701c23bf433e839710e628dc4d595ac8cab4f3432a8a95154e4bbc521410d821a1cbc3e74877a42e39923e7c43508aa37943e7466d94962ba46bf8ac28adf2b442f68ac0821b1cbcaba810d10621f3c2de84651ebe1cbc0079575021a1f3c41982fd10623334abd8bbf2af2009c034846508b211ac37482eb10ce00d40ea80df19e215bc0a081351cf219b408e4867ab52341a3e7cd0d2c5d0c2e52c8a7515a20c2c55e4655955e2ab474c8abc821b228444488950e5e003caba957b177e043401786550046037c2b795830282050c0ea87050e121fc488282390dca19f42328849213e038c17e866d8bc21c8a32ac72f2af61952086c72f2af6043432ac79b191a009a086c00f00d2222444a8655021a0c7c04c804d01ca039c424410d80d20bd4086957e8cab1cbc22f86550cda59a2391ca9d152a2aa45538a4320962a4a33ec37b069119ce45085a7106119b6aba802f03a919563978bba8adf037ca0145699062228454e45458cb61a92299cb2d2a5e21ba284d24f27ea281225ecf91153911be25e8a2e812716846068885112e1d3441b959501261d34aca85a117d6303444b8899110a11bc4208aa909f3134c6ae8a3d097b232c24eca9d14f2290c54a8f83152512665da802688df1d2444a8f92812745d45e68e17008e024c7be86711dee13ec103934a88cf1e2c9d94451833a1c743be8d5a883b228c62a41538bd2054a1f9c975000a10aa1f3ce2118a24c3c41184210b0215521f2c65926850f8e16486c112dd0f7e1b1895487b73e8403988671eb610ec2ae43d79af2370c72b43bd883a0966279849c818723a44c0851d1f9615ac7178003089902deaae9432811b00541909681016e16042dc85ad0b7e023205bd4f700690236061801506425a0401a8161011a0adc8d28265080902360258259037a46941eb801506425a041de8035075a05040b080c70762030c65f8065016e567404640b7809e535409e8145072e009c03d800b016e1c0c22283df07c60f6c41f8efc87b70f6c58c8af50afe338a1f1cae1162a2bc49f68c3087bf0f7c5708b290a122bc21efcaa907b64ff49fc93db153a372431d944087b750fc4d58c512846466c61240b78f461c049be8483099a342443485df23fe3bf41ec8bef016e49b4b168a7f15ae2b8c8248ae4877b087410d82b70379096612c83b1173d0966aae801506425a0401a83ad04b1023601a808d001d09660618cbf002a061403283212d02012c1de81610282051409e80c7009e003c031802701e210f4241844504b10f6651a839190ee2aa212cc43d1bd2554426785df1dfa096451a965c84b33bf45f78c1f016e251c54e8edb24da28dc56a8ad713564e42061c065002a0c84b40804b07ca0f9c10e91a5006a53dc0a083ad076216042e185bf0b7216b406388a9018606f4078808d2a3e061622a8435090503c601381871919030e02794d5004206cc03d92d90906111441f8efd018626a45098a352846309476d919b1655030e5f780b7152e2a7c90b9627154502de570931d242e1522032c01506425a0402582bd274a469401a816100ca0084133825904ca06ccae2840529ee05042dc80c700f64b6405b870108d6573205bc4830ff23b8a032c01500960af419093a5234a073c0328161004e06f4046951f08aa10d424180b729b210140a08117018d02de4008de8811b0c84031967880cb008c0128515037a10f43cd95a30905012e1908015009613e406187392d024e740788027011a0af49d291a5016e00d40b080c700ca061422a951e816f145498a87c7099a203a046c0c3002a0c8439c9681016e0194b3c8cf7002a030c27c80f1004e1ce41909681016e0194b3c8035262a10841f1819107be02342df85c3072216e42d685810f9e33a471193dd2b3e233205bc4f901e2009c0618321002a1ce49ce80b722d2030c19080150e724e74007808d002a030c39c85b90b7e37949be8dd2872313e4078802701860c8400a8739273a02341ed8451245e019400784550862120a078c0c30e7212f2061c08d0b5a16fc2e1801507b20f6c0788745064233e4059870d0706160419080bf01860ac41fd8291075e085477e8390818702fc1c185810642030c17980b308de3bf4386839183220e44acf8a9e87232c8c58e8b1523a22caa061c0bf07060c84061820d22a20fea078c3d907b60e0c27c808d0b5a16e42df85c30b02012c190801508ce0adc1588027245e019405f8cdf001e114421883f3090611145a280c3032211bc599883f108219ac77e856f01e2051c1cb839088df221c1d883fe88cf0f641908cf9234a069c1908015043a0f641c1808d017e539c0ed4451870616fc238846b24ea0bd420f950887b70e0c27c808d0b7216fc19082bd0e9620fc62b948722e2131c31243d9811a170c2d685b90b7e16040258321002a0f6c027925f1d0a05242378451057a0f64960445187b6013c190804b011a16042e185bf0b7216b400a925f1d0a052423783e303222ccc2288b1f162e2ca45718b0d2242) (ReplayFast.packedGroup 6 0x12628baca131422307c5ee884f26262bca1d6c373075a10028b4c16d0b7e33528acc5c121e1454657085ed15fd44b644f8bf907fd3b8e22c8ee2a24312c47134ae790862b9a88fcb050e3a29aa334c6670cd2116c882d2f1006943d656d871b15bd43662aa8557087601d401350c38b622ce2858cacb0e32298a84fca1117ba284c4ab91c2a13b223c32d88829b8716fc00a8dc299a7146432d909d0a8a1ab40178cd2a13b146442285a50cb653942bc86ad026a00d283dc78b1961412603981f98b6a07e2818c51f25093ffe98694789fdf196c851408f88a6023a7d7cad310862b127d0c7452b9527be32189ee9f2307fc3744f8390de0a044394c39864230e27bec5890d153d7e3a1954e9e9f1d1463f4f359552458454c4f1b8632229441d469f8e8226cc21f8bc7232a122434f86cc9dff16344134ef195462a7c3878aa09dd3169cada49ed93da2a5276ec31917ed3a7e26685549d33168422d87351c2e39e677b8c9a9ceb1df473f4e678e3e1ff2732c77b06d22142721c5ff1c6b1de4427495b85ca0b84081825312b538be3d295989c3f102c2164e118e5a1c22703c30320b1095e12b82189bab3fa48184dc38a321d2c2434dad857a1d2c7314d9ba23e190c70f4d838b6e10726bfc5bd0e8e3cd26a2c07102d20322293c52720f5043618e810c9a53169422d857c9a2b185473a4d0f88b61c0c38490a305262dca5aacc5700ea4992047c5ad002a0c6c048808f16aa003a686c8af1fc5342e57285f71659341e2ba814309e9340ead584f5028615ea67bd18710dd33d622d8d951eb213c47fe4ce99dea338e96d870899bf312c80880911735336e3d68e09168d334e08a816e999b37546ce47b989221ee43b04cbf914a16f47944c8d9846209262cc71f10522e2c8e24c55862a4a525eccc1f17de147c87b884f0a8e094c08184b71a7222fc00f88f312f2315402f82d920f62f6262ac003007647a25eccbef20360f8c45a4bbb8c7618c455489a790862a6a43ac15501f20f4a397caa115521eb490545698b66346216ecf8f153a21d42b4862f1552043418e872f177e222472387c5110633d442282dd173e00bc235935c8ad321d408691950ad201243978bbf1776315462c8ad316322bd40ab89a717b21a3262cc72f177e01247c78569021a0c7c5dd8c59108a52fa62cce470b02222451689cf1b3219b262ac875021a0c7c52d8e3f14952eee43a810d063e0c742b4872f177e2eec52d88431112391c3e28a4d0b02149462a8a29145a26ac4e7856b0d12111427f870726ba0a144094c55821a0c7c0248c5514a12eee3978bbf152a162c43a856902ae1a2c4e58c1f1246340a45ec845152521d6425810d063a15a4024872f177e21ac5dd88bd18b221d454f4c59863e0bf4377862f0c6a18ec70b90b115ce292c8258847155d21d645e810d063e15a43978bbf10ea2a545218a9902ae162c95249a79a52272a4cec0210c5121d6086831d109621ac5dd9195063e3e3c6ca8e1708b62f348ba850f02864dcc2ed8670821b427c2d58a991f1e46c4086956915391d4e5968635160104360248d4513721cbc84f85810ad23e3c5df899d021a2b645608ae315aa23fc52481570d16272c60f89a6821b267484f8d0b213e46c44ce810d0b562bd2086c72f177e01242b4909f1a8a267462c8581191a2fbc4cf89cb14521a2442784b3297e1cbc5df80490ad2427c6a2899d18b2267c514885304a6266c49f8bdd108e043428f85d10922349c3a98ac90aca21d2646c72f177e3e3c2b4909f1a8a26e44ce8c590b02323465f884724da013c17a95b1069636b43364cbfa99e28b44e795b10cd932362d5909e98b316ac579499dab623e3c4ce8a9c98ab15a4693499d8e5e2efc54a80491f1e15a48d88d451372157ca13899d148530967748b2c937b26f40238e428ad315a418e8d451f1e2a9cadc89b68ad330949128c25225a2a9c62c85690bce2a6c6128c590ad232343978bbf225a01244238a9f0caa2aa454c863b105a3152646c5e1184a316484f831f191915a63978568991b38d4036917498b316dc612441b88362b4a62ac7731cf530c620c8d0e984b3e3c4438843107a3602443c887177616ac87a4bbb8e5e221c47f80171f1e01245df88bd177636045538c2515a62b9452d859102ae30c4185884e986328b44e78bd90d2130963978bbf152a1cbc47f8a431f1e36040248157152e12f42c8868b1396307c1ea884e97b313fc6ca4bbb8e5e2efc7c7888711fe211c5dd8a95144e1c8a5ddd6371179221e44395b11485269e6938ada910f221c423804910823e3c6c0872f177e19f477e88bd152a267654c8157013a4f3434589c917ba272c60f89cd133e2a7c54b8aa9154e30fc7918faf0aca31a2443cf8f0e5e2efcad88887107e2a745218a93279a2a5477e8a99152e25560ab8aa915361f542f18c64910f1cbc5df8f8f2b622a5c45e888714b629145238a4b298a296245ecf8f1539221e32a8887155231a4b0b8a34910f2bcc9e98af515862abc513904a90ef190c7b7457f8afe210c33e482d952a46a4553467d90ee485c56a4655905a2a4a1eaceeb154d0c2e76e8b2c821b2be43b98b0080931cbc08681af1f761954b1787f1106216f432a962f0f8a1cbc0869567001a06bc7dd87f11b321e2c3d1878d04b22e843b5831f07aa55d45df8a9d2ce2))) (q (q (ReplayFast.packedGroup 6 0x210c423883f18222aa4a2f869b154e3db4a6a8c29229e016c7ec83010a111a6e52a869b14b13db65608ae5155a415c1ce91e48d37296c34d8a452546291a614ca7d252e2a449518a7a98230c8c61488a5200e210c423883f18222aa47b68aa6985330a4062514f8caa47945494dc596be0d8cab28dc49edb53547b6945f119a1acca07914f06b22a149438a80a29f29145598a7b290250746175007818a46642de88431552031418e810d107e2a9cb1c8aa3153a2a7c3d38c1115322eec94e4f6d95523db476d900714693db654c863b15393d8e20283fd026e453a77ac89722793ba622e870288a30bfc5b0836308a228a2718d27924ee348a696c39315a134ae4b38f6c984f545452d49f5906234b441a495595822b1c6958a468e872b045238a7d13ea2b1227cc84112aa4b7c61387432b2a3ba40dc84f91827304c4428aa897eb073c969495588b63fc477a491195a22b04b058ac683731d1c0dc461b8c362fe2464ce31080922567b18a988373225441885b7112a20c42e18895106216044198841107e20f42d5901f1dfa06e418c8a97152a2a745218a9312aa2a620dcc895203e20c42d58841107e06e433e917929aa24444648a9b148629e454e8f57152d2ef6018802f0fb10136026800e8f2f127455445518bc62a6a238c6b3150d103e1d88400860b2afc1638a908413535448888c92a0d06e639d8895106211c42c08bbd0e761e2c37381910dca108444a883f10820c1441982fd04121e5c19283e929aa21a42f085510b5606e433e928f152e54f42078bf515394a3e5248a530d7254f2238cbbd0e761e2c373825f0dca22541088869106608241f4847122352ef63c5873b112a2ef4418428585260a144064797977a1e5c3734ff18b561cd422d8ff109f646e24c3c5ab1fc61cd422d88af10fe20dc2be928f01220ca2496c4211b7108c626f8231125a261c016864903854e7e0b688a708094df639e9578a6e70ad41d78402a6a3203c1f8880a870b0e1410852b18b7e504a1c2c38525614bb60b6889d062e0e0c20292ed0576315c1089312a69705b42df86aea687190c78947558c2e1d52671cce30e0542261ce8d691ec33d84844503f863640fa989c38324a3227c4344f1d95023c7431d8843152144068808d6085870c740da9653043e098c161504d80de4132161c1b5058539e673c8576a43716ac3a08d9508b63eac2788c9a83731cec7dd8de918c211c42328bbd10161c24106825f0dfe06e23cbd66b04be0afa182d07b0f16494444a873b106255ec5de966b057d01a6034800e829b1e5cb2b40ab8cbe4c4a054c3192435014618280ab015205340284c279132309a99ac88b10614cbe0c284550a3613c477a42c187fe101414382c0a63b1d0407853138cc200d2984d4650aa913de27b814300694bbe2d98bb08dff0034004951f0dfe1b9a66cccd9109d433e38787af219e1f9a212c8b7084a2de2972c359132d47964388cc529a50e465118bdd072131ae1b191e492570c945fb41838d62109c4f2851f18d61eb4475886f030628d44ab88e11cee010c45d892b0eda4f9c5ce8d1f17494b7e18e8c10a5b71eb48b04b6b93ae2fbc5b54c138e9a304a96cc6351b7901ae035800ea54b18fcae945338a662c7a94ad1bd24ef31d4879526da95e05c23e1c7c3074621c292fc5e719b239fa917c8a729b53e0635d8f8084af10fc99a41bf834a095c0df522988aa485e219847ea41729542c68aeea3ff11748e8c5770cb246e62bd8d070aed451e47d93509a9719742bc8c97826a1a9a61ac0470b024dda4dec6e70dca06dc61a470b80ea18642ab469b8f4e296a148ca550b262b7a023c1bb280246e42c0857b0aee050c328865b008e02520ddd4c328ed011e8ff8739002e16048dc94010aee15ec0a1800b23a226f40048e710c5e011c58a8a5715c22bfc2c88b0b03761a6c1488d4b2a4d1a6e5958b2316521a4e3be85ed192d0a4643491472a4d06ee68486930901011e8ff8739280216048dc857b1dda1c342bb81430016474400488251426284460f8bdd241615ec00b85770286002c02391d1001239c4a9382f9065e06ec012825f08861204277851b0d321a6c01a840105220a54385520b8aee15ec0a18e710c5e0d2ca93832f07063b6ca278b2ca3ff16048dc94011a07340c2bb51d18e6247a24ded4010b0246e42bd8577028626f4738c72b23d126f673894010b0246e42bd8577028626f439c91e8937b002419789bc9ce30024a008581237215ec2bb814323a2005c8f4872b23fe482c2668e70a417011ca4a51ff84ce06ea8f4d5ab09e9474618a80790f32470e39692f8a373116ca0051b196322c1431a8af8a35b050c8d951a9839e063a106c20d27bd080e38182030e1501e60258078a3270834202407987060c5442d807919f20bcc0348c57107a210439c919323520ff415881fd07731c141dc87d6a35304dca1c8b9ea32710141ff81fd23261c1203cc383062a0bd442d8383098601e408891a9180e1cb472951a987060c5417a92f900f2394ca578c06a31b2a6c2f18a9ca30f2a7c8cd8aa2a2f31acc54f44c3862a126426684c3099e46348bc8383230e0bca60ac899182945e624c84cd099e46346f2831522f2073c0d38799232b1ccc15e8216a31b01b42ad5179893213342619178a30f069c8bccdd3001d126618a8eef174e) (ReplayFast.packedGroup 6 0x3ae62c48eb8a2ab455477f55159a121a924eec89113b91f664068ec30fb144764538b9b223a54529abc3b126ad54565cd8035056a20328cac1a7232915ee2bd8577012247a2a71cb9b101d536e2f092b0a3eb19348fa54d38156220a142c7c50e4e3eec44892c9050a3c1a873ca97237a2a6a207c165081d32269db94550155053e344868b0966053a3e0cc890f82439a0aec12502b9533e4118c21121d531632483a110e5530e3248c40877717b41dd54af8d62275c60f896f188a0b5c42854a582da229c61c549d86c643da82fc6cb20bd5266a6a9626a90f2094a3ed675142538c602d8e30a1c716ac7f1845b114a39e400b832321c543c62d990f0a8ef1ca42db8ce4a8db1ca42db843f090a122422c945a982f16cc60b5465911644f26c6c5b71b19142639a8508987b192c61e542d88b619442bb4c658c6a3194a164b7d9e1e2df496d4bb18e762ec2a2dd55f18fd510e4528bc68e1f18d42f1851f0e1e4b6c51b899f0306151a0fdc6310bda07ec73a492b8b8624aaa1fc5bb106d50b631a8ee09f4f065c7d38b74a8531d2c71d54238b0a2aba273c4e704ea237aa09c5ab181e005c39a845b1a1e39e2744c5d10d12576c20584d5085a3a242834b91857a14643a58dad102a1e2c3c98c571a2248bc0b584fb1f862e44200540f98f21e2c5fc8fbb10d206cc10854078c0201645fe4b8fa196284c60f85ff171e37aaa01d1f11c8634e42b293ff89d221c29fccbe928d624ba727c3a11c9d4fd63da93df873e21c29eece7515714f5e31f8c40a7a718fc092868a97b32fbc5ec90f29a4f349c55a500b859601541724fa7902e206c7d34425a0161b54369819708494f1e54f93b98e362a8a49ec93d1c814e962cf8ce4a74310d46e9536d8d821d8a986c89326954c262618de0a5bf01ec026502d8b6a155c81680669e733f1c79c4e8190963a0296cc84b29c5423e4f0908ea19f1ac486747cf801a1f3a4e2c84b13894b5640f81ca999b17dc6664c31801a30c24fbc71d13ed25de38d897698d70c0463547b98d721ee2443d63d165d1e062c8949c81cb1c3c3c040df8c2e5982036c10d110d003e036800e812b0394007407b81be003a031c063001d019e033800e8017002c03d40098012025204bc009012d026e004809aa5a717b453252a58ade2b12947c4570b5a15f2945c1490d4d49de5a888250e3229c21c0c315070147b60388619087e15728f2c04f2275440e3218dbc8a671d4c2994c75a206297a4aacc7512a911860068460a02b2b8c56b8aad14922b0480a8ad8a29f190c54c4a6994ea29948de8a68a1132c6c55b8afb14de294c5658b07054e422288bd3b915b90a1e202828707fd3a06a4091d51d022b025e4cd0b161d0e468718391179120ee421911710763f5288bc8432855401e5a38cdb1426284431e8c1f17ba1dfc9524ff3960e40ec5294ff180fe33523f5c7e70fd61c5c15440e781ce003a7c9d56700d20bd2664c51d0b0a33248654f8f8a3a161461f4deb8b0a14746f590ca9edb10d4ade4ea982da47b26e2c81b0b1e152229cc817109e14e43694c838042061c0d987450dcd30a626783ff07fa04541318026974b157c33b8631174a4fe25a9c71f16a50a1e143934c881b1624508840d17ba3e0a07fc0ff020e3df2608cba5164d2eee03886130aad2e964218afc940f179c96c41d78312075a4c3cff305d1251e1a98bd4907756844574809864a170c39a883a85c3320c17047f9a0b20d8c75447078e6a3f8c6339335110a261a1c0c38107f51c060a28b9e8ad3024c2b4469b92e225e449388df116a007c5d286370a5a41e20b9c07302e518e631c8b068ce71d245d846398f6e2c3a2edc5b722710c2e620830b1ac515a62d08f93106e0e4619188ae861718bc222933a837f11bc2db80e282eb290c53c8301152903ae54e8bbb1531038e0758737106220fc42190e306460e4445787f901c6081c380848681c71cdc23780eb106220fc42190e306460e4445787f924523fc43fd8b9b0c722a9c3d182fd23321c242b4884701c605d4234830b043217840c89411145e56dc465849d15a5038e004936d101210ec23481bf261a038c01345698e6e11bc0758831107e210c8718323115e1fec31c8aa70f460bf48cc85db0617210c2aa855708d2013c423821929aa06442b4945315a62a441858dc48ad3535451b894505ca29e21c8c0eb0f4611bc39b883121c60c8c17e883f233218e442185692a52181c450804f20da20242ef945f108e18bc503865723d21954a6a81d1051211a41c88219128e064476d8a37128a0b946148aa681d711bc8718323107e466439b88310c72210c339869b006a1c1438181cf040a115400780eb0e0e181c32b93088e0f210c418883f154e22bc0ba8463101e1dac4239663145e232c3cb4175801e03ac42185550ab2283ca498175108e176c1db81468d3711643838207090e143428788ae8ce7074496a46398b760c9c871446f818a11bc1938e008a133fc4633446f8a123d944218847018a401c34d85090e6e20fc33986392a5611bca7147e593e62e6234dc83f200e520c28480c51086211c7c7869a8ee71c1410288128d37550ca9594e31452288c35987730d361f949458aac8fcb30445748ac30fca2a02608cbdd133e14744759609281a445c31d93f08d3729245228a4f148252945254509a00e)) (q (ReplayFast.packedGroup 6 0x6b4013469d80e61a7280fc5170c2a32a27dfc8a51cf93e6687b8a96978f2a4c3278aa8972f0094267911a9077228480f43eb806600bc33a4391872214c441d83eb072220ec554829b2b1252a454d8a95108e4a8c5494887818a27a21f5c5c31602031442395b1246e52821c8caa707222f1c54b89b3064e429c2e1869f15461d041f5829b14be2a6c54a8a79172e4d545508a23110e2f7479a4bc788e22b621c8caa915460a6c33b847107222b8c56b876f140d2d6e553897395461dbc6dd483b95462a9c2f68db314462f7441d8aa30b8648dcac488c290770a6c2e18741247a221c79a43918b86207c06288472b620e4441d488788b633d47fe80b92b564a3a238cbc708e2562445748758d363202419c31d1d9d11c65e389b3115e0c8c00b84ec8107020c0408b5a82e3226418c838307fa101409b915702e10a6e14d833d28c90a6e14d8f5915310a6e8308aa9153a0a6ca938f5925ca2a8c421917708e20c9c54a8a9b1486179c7df4471a5ca0a6c54e95271eb22a8c23892e5053645dc54a4471908626e493c92a72a550a6ea938f5925ca4874238829b1cbe2b1c5358843108a22347148af7152636344438fd5150a127456c90bb149d129e4b9842c85374184a41952708e24b94830921d094e179c5548a95108a22347148a931b1a20cc53c8a9705363e62253cb03158a21144468e29152636347ea8a8324f22b5c14d8a4c88e3297c54e952715461dbca328843094e11c497295b12a4e2a8c43a952728ca210c7e08a29133e49e4972921d0f462a7c91f94b10842391454b48758e3a53447004471aa4e2a8c4258f5925ca26e4a3b95b105fa517c54f845115063c7423885250bce497c249871d054e213c5148a2b144628bc71089fd127e232c71385d3238a140c475804310ea450a253d4651086549c54e84a71546549c7ac8a9d14863efe2c58fbeaa574f347dfc0eb14863efc6d95527954e4184a6ec83d1551029e7b780a7135152c637481891ee951968308aa89eb34b943d18f58a8b7221441853378cd2385a977c51f1e3d38a618c954e82970e840a593648fbf18ec8a5868b0fbe38a45148d4ca5cb2a843d28aa2a5771e94590521d95461cd4aee5219aa5e2c7a88acaa31b522a8211bc033039a08da889c7a721b942361b4908d19e52fc638c8f1f17e1436e1c19043850e0bca505c31714152186a6288df09d2218234ec2f7036e1a7417a4faf8c6218ec7d744ed887e1d042db8489090a13b4a2d4fcd8c863b6a7bcc7b30c8e2d32794cfd91ab9308e61188228dd7392c1c48e4b036e0be472581b70c42061c2a986ea813f1654318910d013e3df2738c8471525312e62585ad012239c42bb4ecd946e3144a2e4da3972e297a6bfc9e108a229ba6add21d24aa537269ed0d5164927a64f488c3952a297c55094a9118638ba19ec5bd067a1d0499a4c618be6235a5cbc76f2b2d131601388fb0d4a13142aa49e99536222e2f68a96884b0a54a58433d911621142de842520864cd43868835063a407c39a833d127b20f4553433d95420cf455147258efa47522edceeb10ad109641e84250b7a4cd43a3888b106a0bf43869465108a2a4c54f8f4728be297c53c819d0daa277c6008baf154d1276a9c8a78884b16f43a69334861724f46e740e399723bac54f80e3061643c42d98aa12272005c52f8713084a2aa43db85191afe3de42228421196d10962d9913914be43c45509337108a109488a430b914636344518aa106161c4c52f85b71e510c2e18585db14bd0c2e550830b1539109654994d514f20bf4972430ba44a16dc86d8aa9063229e4185827393ae1ff2071ca9f0d6632e477580e3093a09cc1948425153a0b7455092250b6e2aa418589d7183e1b4c42784210bc21552185ca3513c60c2c6218a98884b297c00b8a950e8e43c455085b30d66391c55487b722264a8c21289e313ce275c4708a39238a1b4c3b0959b18822edc0ca8279046110966b184451afd09ce24e82fd01c62a5465c8a43153e1f6c77581dd0e920c7453c827325de2a72139c3630d66055c95d8b5f145228ac5178e21128a356c4f988cb0da64bfc0cb8ecd244e0f4c49a893704e6249c45a8425081634f4af4449d8e8e1272071c0e30e1a12762db883681c732e454f8da3063a29e454a8eeb244a16dc5548b5f14462f740718d9918c22a64ac8862f0c8603ac7e68a9a81c73bac18e8a79152a2d7c51788cb14462f741b18a430fb6228454e849d1d9a038c62088470979038e1cf83a103ba2a7c40f8aa10e4a038c4f48a9b09d2237c2488b969b470ca452f871305ba2a8265cceeb0b762a7c359956d152a32e490c82fd064e0c7c52f8a7906c62d7c0ce8a291c42251436c8da305d1486690c8aa1254e1c4c52f4cb9aada2a5465c94d1864e0c7c52f8dc714f1317e62f89c88c8b149432280830ad92f662f68bd8a6e33be49618fed00693a9e22b848682e70c6c0b94ce187423a9a047c45308ae00542c0808f019a033ca84816319c1485e2299216a3770e84a68453da376214a19cc453086614f207fc6310bce284c5088a1b183e32f44e7885304a6255c2c485250ada03fc7be896f0ba6048c0208d3906724dc269fc8a7057a34fa50bc77b18822edc50b8d62aa4323ec8bf4d3f8a3234fa755c5f31d554d5e47d8a3093bb14444ee46618cc24d5aa8fc50f0069) (ReplayFast.packedGroup 6 0x169c488408b84a24d6c04542478e02091c60f835906022c0c87b8ae486031c0460f884b067a0c022d3c5a70e03210c1238aa88b8356ac38045a786b2091c39d85a7067a212c7fc85b71b01169e60f8bef10962c0c49585b30b4e170457285ed2ad51cee4a18c1f0e7620dc17e9245175e1dac7bb473b983e0d6439d88f1995a2a8a17fc3231d9d091e478824705fe270460f83592886513a123c9c1048e307c1ac891693b316cc5d8449d85a6127452f48f191e2270660f92450ed6244439d8f7712220d6417f89431c560bf44d94911983e5302478cc1f06b2513c425886b08e20bfe60f891105fe43ac54e42ff922223c417f8c1f06b22b644e086c316ad270660f8359248a1dac062894315b61ca437381911c560bf48f588a3179d244647882ff2b4a0312478c2ff048e307c42582d30662244456080c51286307c1ac82c711e2245e6568acc91e322847a9915905fa348452342ff85fe2a6a180cd811b9d0bfe54b8c1f06b243da123cc1f16be091c3618eea848f0bfc60f8d23073a2d7c3b582c712860d644258301175e0b8c0c88eeb1f76091c298853b018a3cbc88b4247983e2d7c1638951073a091c69184b9193a03ec4a1830111b62ebc7208759122e05ec0d181dd003e2704301cc1f1a4625441ce8c9d01f62d7c25c82c7014225bc33b85cb0c050c069408c1f1a460bfc478830105fa1d24521943f152d23c6180884b0a624a04521810b2c710bfe60f8d2312a20e7464e80fb16be12e472082c7048e250c1ac82ff0072236c46b891711e22a8c5b089d91c560c04768806093b305ec0d182d3066207749aa944685ff0b8c17382ff02f62a8c46d8b6113b13efe60f90229e371ccc8d346c9809e0b9c0c8956281171b240454ed18a7640f272bc5f31919391615a88a702da4e7c201918f241d38be01280210c55175e2eb854c9b7b17846ddcdfb109d34c60d9903699eb164c52d4cb38e3229da61bc45b19c5309669889fe81671c9c05942d985b2371260ac7330165140628086330d11282e2dc8a0a8013385c5e6814300112f5e2cf9383011215645078017001e009c22990a696fb307c4874b5b90462f5c3f74b0190d2460c03a818694d310fc375855b00ea061c61b8868942f112c26e84e30ba127a635b8977859a280a3d4c5010f5225da4ecc917034524ce45f88d7121222ec20585d6925730944298b2c919b1de450b48c384ca045c01348878b86084a3c0d061253a23323a9cfe1141914ce5518aa920c2189c25f95b1282614cc5548aa70ea61e1c3c08a948f0f38bc4374781946a28e460f89fd153e1df472c8a688ea72aa45538c19108e2a4c32a8d5d146a28f460f88cb152a1c941a993248e1f1e1c4ec81c48c4f12fc1124533aa462aa425f86270e6a03140b8870f1b024e64673870d28be36ec58b8b2516022c7c29993e3030628da387d399236227a431a875313c22bea0b8c319113224ac0b8838321b60bcc936802f2699189e18c8bed155212fc60a86272b421c3c4238a9301d64f34554945f20c2221c51b8a35147228ec4d589fd139e230c53a8b17164a2b8c5799497161a296438e91e30f0242147e948c391c2307ca2f9061063223345ab884f06965104a0f94bd173a09dc0278333223e1c74ac58a64910f21bc554470f955212fca2f90611dfa36046de8aa68c4f031477e945f19ce4e648ed8d810b0636ec58b8b2516021c3c58f44bf95521d0414b8551097e0c647688627110e230c77e8d8116b5230e2de8f1a910f154425f83191da2189c33e87412ace0a5c1c88aa920c2569491e8d81279a3bf4674886f088a119451b8a352b6626ac60f856b109e2bca313c741097e154418c95671da20a5c55480c52b4a48f4674844508ca56cc5538a99153a4a6c54b44bf8aa212fc0628847110e2a4a25fc2970722005c2a887411552189c67a84bf2b4a36044994627852e2a9c14b8551118622946c08aa920c2189c25e886e93d32bf431a8b0891870a5c1c88017155241843a08f9f097e230c53f8a8325962a042f6910291872a8c54b8a4315362a6455085ed16f9221e73e8fbf2279161e66291bc897f2c045928ae315e629648978587146e267c4d594ed097e3a8c6c08421220d154614b8aa920c215444238a932a3a395a2a8c2970aa2005c6598cf513d2230c553888715f927a655389e915bd230e55385ed11862a8a67ac74119e932ce14b8aa715462aa46598e2fa29e2a6a659caa91db628d460f876f21cd24ce77e8edb0c4f52b451a45f58a2610f42444551852e0e42109ce450b06108434482131edd0f5e51d89cf146e26ac4cf8e450b0617d4499429790820a5c5498e7d0e8232ca14bc83f052d0e2e38b8a5e852f1d044208aa9029a4c741c582970dd21b9c21082f905e6013c18c865510b620c42c085ab0cfa2a8c6f98a37133e152c54b42c59c5e297a14bc741029a4c740118297086a1b943b58aa90e8221048308a931ed6005c42d8c15201e4cbc8448aa3152a297c38b83d6852f21043a0814d035e08ec98e838b1ed601a4a5e82c519660edc32a8aa9052e2a8c9e68df3153a28ec4e78a97152a154488d4297802e1d042d58e792436115c0eb8627052e00d48a1d2af25bd446e77e95bf0d152d2e5a58e74930f067417f83631a46371c1708a290f120b2c1648945130e4602853c4c709012d2e5a58a28835b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40dc0d98e4a85bf0b7c429447f8e56116c633847f09e246e264ec73110cd31862b58b83135217ac4eb8bef12864502629c7b7283210448694c4b9e3a2a1261cc70d0dca2cca619c74b234d30560b092ab19a92ebe6c0867d2a0d2e4673a8a9e87e30fc457bc21d043e073c9804ac581d656b2526c787108e35724dfc77d160925362ff8f2091a32344009492b88b6312a48dc7150f4a3c3248bc16b002124562cf966e9223144401a49078c2a246a3e6c1630d5d103e3a585191c7602ac6d68d3f057a1f2c01a8165081e463c35546c9857a1b223acc1b505e51cee00a832102da45a48d9814302824d5c15b94d88e0334fc5c8879117f11b2619092c08d831e2c69f46038f2a4c4a2e5c73f18f1165e22283c88a7701cc92581b126910f8e1c2916a868f1c6441243138c6a1792180cb9b1f55094632e92dc83e30c1c1c741a38ebe0aa20bfc3091dfd04163f4964b2c9903ee87c868a81bb2c3c2c78ae481670c5465140a1856e009a045c02711f6314a02bc79b0f1e50ba01ec4210ab900462d8916a800305fc5548c1f0022077401e890f000100460458c1f06b20044429894305a653ac78180a1020a1c0201ec08b183e0d640088853248a1dac4a88943058e0cc40ee80010bfa03ec75285f306860c241818ac5148e2b0456385b5221e015c9de4001983e49141ac8853097200f41288951058e22fc48480008117307c1808011248a0d6442984b9007a09444a882c7159e0e747208c9d02f603ec45f8d39137e1d644b78f9d0346077430140118166004401e8951183e0d64922885301ba022c720817b034607743ac803d183e49141ac88530972094469c817f058e0b4c1f1896f1cfa3e7439d408b807a307c922835910a612e412880110166037445f894d11e60c0404e83bf12860b1c0e5808b06260b8c4b7853b291103761808fbf164625444a1835910960b1c169833101e617f407d8ea516160d0c17e88a702da0e5c88540b3877e25444a18c1f06b20b1c4299025016617f407d8ea506860e5c48b40b3983e49141ac8853097200f41288951058e22fc48480b301420774000c6c1034600040bd8341068e0e9406e41a3807a307c922825106b2214c25c8906816700f460f924506b2214c25c82511a7240940088951058e0b4c33b88a702da041404581f112de3c0461c83971c8232740bd85cb1f3a20e202bc6c91a31004601e8fbf060225444a18c1f06b20b1c0598b2314aa004492288530d820c2485680570dbe094425c88bf11ae20e448489152076350c0d18a1102f62f741a390af01b902ce3e680b3014207742cb86c1183e0d6442980a103ba491425c803d04a225444a182c7149a2bdc18480570dbe40ec45f88d71422242448a8d43175d165e3e683010166028460f835910a649143b5803d03222fbc2e28c1512221b0c37684210b2e24ac05081dd183e49141ac8853097200f4128895112860b1c56c8a491d5a0c2436f903b2ca222fc508891512122ebe5ee81a3215e465a2cbc5f70b2e293a059cc1f0602212c3e6924506b2214c01e876b03223bec58580b321d62b8481b95c28f9b0c043e68aa495af1dac69f47cd8cee250c60f835910a6041461987019d4a07c6163803d183e0d6442992450972022c4b782510cee250c171853b0d8220e2082c03d183e4914128835910a612e44a88943058e4b541838c9d05c63a940f8853b02091b0601e8c1f248a09441ac885309721b0463040b381663054a478b1485cf50cc37641058b9620e201ec943058e0d641738e2b12a2307c92288530972041401e8ad7117e24244798701061225bc3ac8341068e04ac01c87cd01b907c660f924506022544163896f039607c248bc2d3122e3c0256bcc1f0ef6491248bca9d152a5294619403d9222250c163835905ce307c42992451c560c043bd803d0a7604142f084b9009e22fc479806106123ef457047cda1ee018239dc67710711b0660f835910a617cc92284b912a20b1c39d808b12dd05fe0bf902487c7307c1ac924510a617cc767417f922e210c4a18c1f06b20b1c92288530ed605fc77587010f9a2ebc1718ea52ca23b441f182c70d822b5c29d80551f9225ba1f1c3e30d8214ec56b4ed1922e307c922876b02fe3bac3808ed10f9b223c16982fd1e020af439f89dd101a1f3401a83b122493b4660f92450a621dec1ac8853097219dc4a18baf1d4a20e4767d6510d8312e44a88359058e1b0439d896e98134dcc055417f82fe1c061808aa482ff1c046048c1f06b2214c92284b912a2250c16383031a7625bc1718ea5211a05fc46b86bf0eb20d1c01c88ba8e03302460f835910a6491425c8843058e2b144b786c18d821dec3804c09983e0d6442985e1122e223c421895110960b1c76792a5158a14942e58ac30686196c2ce8c09072e1514354909d0a2204d49464ecf983e0d6442992450972245c33b8843060225444a182c71d9e45441818d3b05c63a94128853b1da13b3e60f835910a6178448b888f0a623b3c32d859d18121aa409a92cf1f453b3e48b867710860c047678c1f06b2214c92284b912a2250c1818d3b1d4a0944768c8390e76235a767caff0a4a2bc2690c5a924e52f3e330911c960717b456d49c18e7e469a495c73f206d245e4d38c1f06b22f5454e470192a23e243ac87008e77172c6f8817b28791c0606a83468603) (q (ReplayFast.packedGroup 6 0x12ac5bc46858e2a28dc51a8a3918a2307c47089fd1046213c76c87e709561a14282493b9c5e1c5413887ad131e265462988df127621bc5a68e0327ce0e8451a81e5183e23841548851048a566a717c71504e21ae43d688710c5a50645f090d3146e28d451c84ab09ba27946288c1f11c227f46aa882310a2566c3f487e70d0a09141e381e52c89314e35c897b11be04c4326941918a6112a138c6b90f5a09c451c8df30ebe09e47178dd084e31eb44fe89e70fd209c46aa4f5385363fd2797c78d0dd93c860d282b7042d3c0e0d380b29da3294c2c68aec9d4b29442c68aea9d034c846dd432b9dd6213a103c0cb0192081c1954b2b96562c649da8b208f6316e42ae429f8f620a7a722c77b0ef234e257fcb0b15e24fb4318884315fd38be9f789f885830444038832d058137565948efb0fc22a326dacf01154936c61d893d124dd084e4e7821287c727341f14dab983e36046d9447188e212fa6abc14907a13546317917e9a9b2b1c7d78ac29a532a8c54f8ef10d621eb496d8a37147238844f288eb18fa27f407286dd05963ee45b64cd18876134260ed08f0c863102604ce81109d282e47d85b121b1257e47d8fa291ef332454c48c182da16b4722916a8fd71c6458d464b91224dca23fd50d15dd11de258850487c73e0c7288dd487870f0c53389ff15dd0f0e865882514ca1c8456f437fa3ea32d2146c51f0bc6163c5fe40c38b1e2a5a058c3bf01622a7406185b90b5a2a5c1e18a9901d60f8c54d884315520a342068fac818702c4025831701863e2c1bf83e315360a345098477107e207c54e95f5183e2fbc54b858f154e58e46a6876b05ea013c2a784210dca3baa23bc843062e207c41f88a920850f8e7c58a970a3e02c454e85e30b1e0c5c04e828d14262fbc5ec8549154e013c67c437f81622a740618f8b152e163c18b83bf02ce0dfc5538cf9009e0f8c551906318ae20fc4348a9b0bc2147c2a48cd105190f8e18b8f2f06fe2a9c67c804f01622a740618f8b152e163c390882314262fbc1f188f715350f8e7d6837f82c205240588a9d01863e2c54b858f013a26dc1468a131436273c34580eb06fe2a8c7c580b1153a0a345098c1f217a2a5a1bfc58f0d161a4426c84ff183e2fbc40f87db17b22a6c42195f5155218fc6a68853242a094c283898f1322237c5bc826d020600d42a7845724c50a3679780b1153a2a5c2c7828c818702c454e834b174e0e0c1bf8aa707864d9c039843b1ffe030c54c80eb0aba2a6c0a485e117aa36ac7be43c39e5e0e0c55380b106962a7454b96390b1e214c5148c51051b36746a8870d0e422a7c7528aa281870e0c553837f069602c454e936714163ffc54c807f1536162460e910c816305b42df8d5701623e2c68a8ba68163355c797828d114e2a8c39085bf07c62a9c6048aa9062e05b41df8a97018602c454d847f174e0f0c54c963f260a192c3268a131432284460f89fd17ba11dc75484ff1562236446f895f208e0e9c6f944778bc211dc6e48ed1153d0f0e0b685bf08fe2e9c1f1942d0786089223fc5130c121a9a058c0c31e5e2a5c14688a715461c842df83e3154e302455483170bda191c3218649153211fc54f877d109e28a45158a231c4227f45ee80b12a2e0bca058cd57051a229c60485bf07c63cbc1128d2908b62a8c5538a9f0efa1c84554831702da19dc0258ba706e20dfc252851315261a9c3bf84cb11d212044ca80b10a0a0bdc3f3920328f511fe6ab8f2f051a229c55187210b7e0f8c5538c09155219dc1df83c306962e9c1b88853094a10f45498a2b144611fc4fe8bdd15421f0c3d688e9005a41fc4ca89390a0a1dbc3f543c38b7e05b418b82f305ea06dc0d79509078610c42298513083e130435340c39e5e2a5c14688a715461c842df83e3154e3024554809d018636c454d851f118136c66ab828d114e2a8c2df83e3154e30245548317285a2a8411287ad10de28d460f94ab0bc23aa42898ba71b6923064608aa29aaf3cbc14688a715461c842df83e3154e3024554809d0c5e36c454b80c30ca22a6c28f88c18bda1a4c54f88c106962e9c6df843d0f5a11fc55048c1862e0bcc17a81b7035e0f0ca84843d08a6107c24594a919b1030e54b8a99284e58fc9828cdb14222f7465e8f8f1f0647d4061428d8b7e0f8c5538c0915520c5c0b6809d118218bc6d88a97051a2a8c28c916b1c8a58fc6ab840507fe0aec1cb847710e62a6c5ec8a349aaf17841a5918f1b7e214c3d18a2926a231446ab4db180e63e2c1bf9348851b1f6c460862f18122aa418b85bf07c62a9c0b6804b051a0d2c5d385130d5e17846d8428d9e420a1c16083ff051a051401a84ef0ca638bc35748c18b7e05b402583170d5a23042898ba72085302679785bf07c62a9c0b6804b062e210c4498c0915461c847a992b90d52144c5d38f8b1e053d4e449831702da02ac32d83af15320ffc1a58ba70a264c342f0861510a6526c54b4c09912605b460488c09e5f012c52f4f21880a098c1604f1d828a19d2781ce2f05813b460db82f29c8b14649db8e4516e50f8e0b6804b062e227c1f190da983b30744d44ecf9f861ab275ac2bd0e66503a752d37d2af60f0a720ccdd181515ee39c845b0b5a15ea403c7352b42438a333c667100d38ee18a87590e7e06d45d3878d1d6934665098c1f1d25328e1a5875889e3) (ReplayFast.packedGroup 6 0x11bc18e8a9d0a6217dc036956d1cfa2a4c423867d06561f7eaa48a288ea711bc39a831d153a2aa442585310bee12fcac4841d00da4cf49e680eb2a322a4c423867d23b221bc3d18df70e0511be39a831d153a2aa429885f708de12fc036875301d62a64b3285830a3a335c42391d913522a6c4378e8310ed1d4e39a8f9f08b63eac67487090fe21bfa237c5090dde0c7454e8aa9109614c42fb80eb0fbe1d4c299884715322a7c5518a9b0cfa160c73a877d1452497c53c929b08de4a523efc6ef155214c42fb806d15322a7cb3285830a3a211c54d8cf710ee3bac195925f14f24a54514846f80aa31f4795431d8fbe0c749538924863b221c54e8aa908de211c54d8635063a258c3c0ca9d0bee14c43c04963910e2a74554853108de211c54d86350fbe0b4c3a6884b0bee44e415e88a32ada160479287a310de28dc4cf8bae910f2a7418e85f7110e28d44aacc1f0655221e4438a9d155211bc4238a9b0c6a5642443c53108de211c54d851f0fbe0b4c18e8a9d0bee212c2bd880712e63d944aa896288df1f7c18e8a9d1552212c2988a93048e28d444389df0c6a11bc54d49df8b562aa44ef91391dc1277e55488070bc9221e54e87df21d628a44cf8531048e272c4d482d30e9a17dc07594272a0e221c54c47df863a14c4237831d153a2aa454d86350fbe3d9476d8a35183e2e4455147df8e9a212c53c8d73115e2a745548a9b063a1d34298806d17d616ac5508a9f183a2a6218eca9d155214c42fb8d650fbe3d9449289df142e2a6c31a8a4314f216440ab831d194636ba50bc0c5009229e24efcf6515291d463a8886e92e70b4c72a492585a6249454e47df9aca212c54e87df115e300c492ce5515291f7e6b2874d153a2aa4425841d064616042d580eb0fbe2aa42fb89728fbf1d6455187df14f11d663ac8de5087a2e9a3efc6c30bee290c54c83d719ae1f7c6af489791463f3a43cc35d1eb920d65c98a030ec21d8c1668493091e08a45b6427f954e225c2de883505fa56d43a687411dea06e46868edd05362a8413f884115265354551938114f22a7c52f8da11856265a13fc1b9154616f4ada874d1a1a297c2de95b50e822a7c0dc8ef50b7a20fc19e95b50e82225c41a82fd1dba2a8414d8f470e1a2a6c554876d14f209540ce89d513be2f745d68b93127e249443c8c7104fe444c3dc86430c9223a42e685c70926260450b4d0d867a16f4ada874d0e822aa40dc8841152a2a8c32a8a9f1d92297a403c8071a1933de4d489ab17de28dc6ba8549084e33da109ca37042628ea884ca3512ae28dc4cf85ef0a9203dc2e95107a98a3e0c5ac4e9989d234e25b1cc5b16c5365681586d68d2f3a6470b8d950e6a1a5a80ec323190b16dc6424d8f9b1e21ba5ddcbbb08e31e6c9d9441d8e82407420e82ff08e10a2e1459620a093116c444833d26764dec74c887f25e2005a78ecb4107853bde3c69554974b009c5d3811905e91e7e5d28b0888f310fc2db879e858706d439b8beb058611e43744b6f80aa2dba599c76f16112bf61d894d888e757946b343eb80ce5334066413980e22d9205ece1708b619948f44085a206013c04281df107a185c2c0881f0eaa20fc4348841113e15542108a31291a412405d80bd15de2b345458afd16260e7435982c7236d02f68b38a8715d62be456482c7225e0d34a2540bb9632459c593408590b61dac88181df107a185c2c0881f107e21042aa8421099a02143ce8263146202ec05e84730a1a118c7fe8b331e8e20945098a1113ae2f74a2486d3277a332a05dca3103be160440f86af0d4a04e431783eb006a02ec77b870d03d62092518cea522ce482a042c519010a315a05ed34b146202f42778f1ca207078c0ef50f9a2ce2c22826c74b0a2a12225b2c32116c905ce00a831b209a05ca573caf315d62bbc8ed8e7515cd3c467888824827711642878486826704cc09d80ce84e70e3c1398a1290eb1e9476c959b1f7221d43f450e78436097c10e50d38e222baa85ece4f2805367e39887c5193a4d7226dc4db1b3d429e4578d8c8ffb4fcc3fe508d8f662d62109c99f1356084a844c3230e9a4422821c327287d3b162d09191141e18a23efc9cb0fbd1e7e76286e50912345c3cf4df79bee1194a58503d82c64aac0645025a4aa156a811c4e71a71403e5fc92509a0f404470b8bcd0e621f1c6834b5596aa1d527ffca0b0f271e4c3aa4ff98e7a4e927fbc5b70e8233927afc3231ebd3fd631785df1df905160a292989fc316ec18f869c8c431db456443db8b6e0f6c91944f18e8a18842784fd38e8a247448a84f1830e13c24cec02513393f260078556974b2e945774fbf8e1a31fa7d7cc5710d2392c15d8f629f130e0c03c88690c3e12624e8cf890e3a27427c4ca710e262c6a7bbc07306364b8a797c5e11f4538be2208f2e841f10fc26784c7041e40da701d2fb18fd314ea6680c893f3463c2ad49f180ea542c013493b836a1d1481b491d887e0222342c61f067d137639e903688ef4fc4548427180e204720f2c59f0aad060638a81810d721eb47fb886f146e28d44f288e10dea137476c41818e2a1eb449d8685192a06044f889f311c2314451589f91046213c3f3867f08ed060638a82711c5e04c4471891d16b21eb476c959b18a628a451589e518a227f46aa88250fd206040f281c898a721444278107048a))) (q (q (ReplayFast.packedGroup 6 0x88a16eca9d0086210c54d851f0a062a4c2fb85311f82288c49f85d301ae036483c82dd1a723bcc81587ab1e290b760218843153a14c47e08a291c4204ac109804906b60b74205cbab15410b761248f591cc1088e4328a9e83f704ac091804303f616ac70e41fb95262a7409582130086210c54d851f0bee07ec34485010a060b745148a2b1446267c4f9893f0a8e17442e9907901b2035c111877d1eb2147c2fb8a23127e174c06c8a29133e151c83c840b1fd61adc78a440b8a3e17dc511893f06b6347c9954223881610b4003897112f2237c00f87ab04461e149b642dd9526010c4218a9b257e2a520fdd3c3139504ae0fd8a9d0092048c07582c315260b4c09541fb8086048c70e85c30246010c70e85811c522a744218a9b04262a8c3a08a99153e07ec52142c3908a010a109c043108a048c02188891b3203ac3a38e2905a6012454e8a9302572a8454c8a950d72435a091ca790256048c02182c30246010c71f82130256010c4218a9b0a3e2a742fb853105ba1f7c38742dd9546359414d8a95295231d2161c88d1f3d089e6d18aa284270124550412b94f201240218f47025605664228e368257010c4218a9b0a3e2a742fb88eb1452211454983590bb5048e024804310862a6c54e80eb0256027411382c3153229e42c1851f0bee05645148a23145a267c4d5893f139e152492d901b221a17442e9868b1bea084c09188eb255a3d0c03642138b063dbc80d8417042505662fb8d231cea056458842c3858604aa115cfd71a45089e54c86c302560124075804310862a6c54e8a7904560b0c113958915950b0eaa08042845729e409580eb00865504361809d0086210c54d8a9d044e05662c1851f0bee05645f78c1f12ae2df42a38d7d219217442058fe482b3160c28f85f71352272c0ac8549133e28a47288d7d1e6105662c185f713961a2c4d4910d02463dbc223805d00aa3cc40ac8369121653f411542278b0617dc298884b1a460d8c6d58a29045626a44e5899f042504ae53c8a430a624f340218843153604ac24e90bb117904ae02188431536290c54e8f570bee267c5148d23152a3d7c54f804310862a6c5218a9d0bee147c0248aa110d61ac46828c2e809301240218eeb0e0e010c09587351c5104ae16e80490256188c2988627279a03ac02188431536147c54e85f7065628a45118a2d1c42267c49f89cf0a92151c54a85d31b22459455180392bb62a7cb078a3e8093010c39482271c52012409586230a62189c9e680eb10862a6c28f8a9d0bee0b0c2108547133e28a4abb42c3909614c49e685f70dd256cc0d7884f19c628b422289cf08de19b2113c0430c46210c54d8a9d0bee29e4113899f1452373c45e42278a62147ca9f412b8c4614c431393cd0086210c54d812b1ebe089c54a8a791c62290a113c049058504ae02187370c4614c431393cd01d6210c54d851f153a17dc775871305a60434714829b0656497c5148a2b144628b44cf89f3127e273c2a48547152a174c8b28aa32bb6102c0958039153e23b44798b9d116a089c45f471380863bac383c62310862a6c28f8a9d0bee14c43ef8fc08c4f010c313867d9fc616ac22d857710fe19a2313c0430c46005c39a8fe30b56116c4448e788c47010cad887350b86391c31386230af61c1a311c0430c46189e44688088c473f540758a9d00861cd4ad885f7108a21ec3819411088a2a64514858313563dba237ccd713523dba18ec44525cd08ae28f85f721ee36bc5148a23145a267c49f89cf0a92151c2e885d30a02576c01c840b024210b400389711206237c03687ab04562e52109c5831ede3cec944412b8a3e28a45118a2d133e24fc4e785490ba636448b2803900bd034e2108b7a80db00e407b80da80872a7455485f70a6201b40628a9b0c6a189c069821300863b7c9488ac31596423c564404381a62a7418e806d08de1f6c5548531018a2a6c31a851f0bee188c5148a23145a2f7449f89cf10de21cc7c18a9f0ba2174c55084e102561ac45ac88eb120a010c06d801b01ea2d8c346462381a64ba2109c0d30a6201b40628a9d063a11bc3a38a9b0bee2efcab6832b0a62147c3ef40d38c4e2a7418e806d08de1d1c5548531018a2a6c31a851f1096188c2fb8213077e10745df88a32a32225c2c080d3146e28d4884899f183e4e8c2a4884f21ee12dc98d83f580b62f62069c5810c6a147c2fb886f0f463c9415d83f507d24df4013867d0ed639fc94a8a23009e24fc069811c8cfb528c40542138c4e2a7418e806d155214c40628a9b0c6a084c9e695910bee28d451d89cf152a1a2c0ab8bd8842711bc3a38aa90a62031454d86350bee170c54c82132b21189e54e831d00da11bc3a38aa90a62031454d8635109616ac313841d0cfa23fcac885f7146a307c387ca791a462a5233ec627109616ac20e8a9d155214c403680c5153618d42fb8a43152a317c6c84627953e01b45508a9d063a01b4313867d153a0c74036862708de16ac70d8aa90a62031454d86350bee290c54a8d9112aa272a33ec6b1153a0c74036846f0fb62aa429880c5153618d428f85f714be541c521871323de266c5f7899f0b221c3c5ee89cb1ca23fa47c18d6e8c4f11bc3a3956d11fe2a8454f85f714f2297c54a8713130d11be298884b0c4d01b6425846f00da4cf4403406d8ea62aa407587810ea6) (ReplayFast.packedGroup 6 0x2a5c0218aa703722a8c13f8a9d1132221454a8aa9064a2a840628ef11536463425e872f254e28dc52f81831b710c961098e00863f2194109ca9700862a9c41e831f064e0c9454a8a7914be2a5c0218aa703720a5c54f881f0d1a2aa20a5c32714be0c9454a831f14f216ec41884e1154e052c4218213115e189c2dd8bba8427210c55488a11546114454f82131ce1052e2708aa70b760c9c52f8325152a0c7c53c814b1546114454f8693266a0e42349c32714be0c7c53c8325152a1384553814b1546114454f86cd133a380a270c83f09c2207c18f8a79064a2a541938a5f0b7606e4a2d8aa9153e1a365518f531b4d13862dd84e1087e1072270c5bb28b6052c1938c7f097d113e6918c77089d052e0dc8aa700862a5c3468a5f0b762a6c91d943f1062391c54a82fd063e22845548a79153a12f42f3870f1452288c4a28bdd127e113c0a5819d153d052e0c9819103722a9c54a95911f762e843b580f306c64a4c6df87bd0295113e1b182e1089e0ba440d82c90ba617446df80f709c2052a346c74920850a7e54a8a43067a2a740ab88431536179c0218a97153e48945518e75145a273c14f8d8d209203ac5108a98853f210c54d833d153a2a7c0218a97244a2a8c73a8a23127e28ac4f989fd145238843be8a9515423bc414f8b4b1c4a19b452f95b914f2067c343c1970d073b643dc849310e919b64218a9b067a2a740218a97244a2a8c73a8a2b13fa1df454a829b1cb1189e0218a970b6e2a7c54e884b246e297c3138a950cda210c9128a9b1546114473a8a79145256c418f80731c422a8493382f68cdb212c0218a970c4e2a542db923714be2a7c70c831f14f2114465c8aa28c4f360cad092390449188e5508b472c3a38ec55145db939a28a451b8e510d12213c429901909664c6a2e6cc51104e572424c8eec8b8706d40c38f5b207d16f68a6964e8b4f000c7f245838f0644822a6ca37147a314446588270d0e0f3a299ceeb16bd14063188f7c8953223c15a87f529a5127628c85b128aa02aca9086ad057605944ee803488df309453741b38e7a10fc2d88519082e12240d98016883b061c0388558882f16c447d8b3888172c7c58392491cfd0f9681d83091426286c7598eb9183e3abc4e783690f7e1ef43d380b91add0b760378ba0858b123c2f585d085870c8476342479436273c5088bdd27a5089e1fd880307fd088e38891cb21da0fe20fdcc4114dd052e6918a23127e21cc1d08f8306c6441c47189051be2174c03687e10596036a091ccc11539042e0218a97109601243a68831115e3fdc07140b98bf638d2024ca950296048c2d9884b009219cc19e82248093012419e8aa902963bac5af8a291c420b4c41d89c513c255ba024c33d1552052c58880491afe20ec58d40498296048c2d982d30172042c024414b9542048c4ec8aa3067a2aa41b1812313b207ec66186b920c20b4c0ba876f26aa4a8c5148a2b144628bc5218a93128a27cc5ee88cb25fe052c4238ed92b224fd454d8493092217342e38b59250a0b2445b42138b4e34aa0fdcaa102462764113412ba98a252c46f412380862a5a06cc00b2999012645089f48087212c2988043067a2aa42de80491762107406c81231536211cb338a9320c2293451a824714f1048e02185bd00922ec455185ed1b66010c19e85bd00922ec429884bf254e212c20e80d90e8217b453c8a29128a267c28f8a951486016c635854d032210843744049808620ec0248a93008616f44258531067a2aa406c8123114a32fc32781fa8247010c19e804915262aa4095864f009204ac02185310246599c54d884b067a16f406c93d121ee28a44a2822515260b1c2bd89ed148504ae021853110960cf42de80d914f1048e425853100860cf42de80d900922a4c554812b02462a1c5458a7d0efa418495141238a62010c19e804902562a4c1238a35024504ae425853100860cf42de80d90092229465f8bc703f501260218847009220ec09541fb867a44f4954412b80860cf454d8aa915462a7c8a7869282472aa414d8a4c81b3303c299404980864bdc4258043067a0124112874d1a1d02e619e884b0449012642585310086012419e82250b7a0cf439a845b2b4a2fb48ff8ffd065249ac05c83e4809316f419e8c0f25ee14ca021c213154604ac09180430b56387454a8123008604ac2d58e1d181e2a7402485f703f6214c5158a2f13fa232c06c8f6b1832088c5298157239d088e3b782c481b32a742fb804310862a6c28f81fb10a628a44cf8123025616ac70e80d9181e084c02482c30a92013c54f85f710a628a451589fd1c421df44e882230d060b7417e82f70322102a16ec5f710a628ac4fe82230efa28bc465853110960f4c3f18858858717dc4298a2b13fa19fc54f82238efa274451941fb80860d4c45e40d985862a74109812305a6010c4218a9b0bee2a4c0fd85810b223874111877d0f0a1e0c52180d91ed6283206cc51f1452288c4cf893f0ba2174c83c80d9117e235c479897500be387c2a6422383f62a742c88a430086210c54d8a930a3e2a742fb85311f82288c49f85d301ae036483c8a2d139e28ac4fe8a29133e497c0fd85910256048c16988ff0e1a105c237822305ba37bc34687ef22c609d4839446f8bee105c25485030a9a4b843f7805f04ea3ea220bc4d509c24b82111c123063e)) (q (ReplayFast.packedGroup 6 0x325a0b8c5550aae10ec03580268297005410c95f9039e00d4033903c821b286c4e782471fd232d2085cc51048e0f8a071d3091eee4ce2062c2bd07fa301c8d38137173502a62c08029154a210c54d85b90b62167c5218a9d1532024c5118a1116e229e441e8aa70bce39fc79e832b0ed624ec52f4093953a024c551884314862a6c0148aa5107a2a9c2f38e931b9228a454f8c51087e208c5b89172812724f454e8a9900522a944218a9b127e03ac44a8a430bce23142e88a95091e224402488231e7a2dc43868a5f14f20af431184990f8a3a72040c0292bdd01de4b782cf106901265098957183e179c73f875701fd00a603b85b701522a9c049808115520cf454e8843153600a45508a9f00ee012452f80c51c3a29e40ce8b4b244a2a8a062c081155202a455380930092297c3368a9e81535374040c0770b6e02a413f8aa710d601240408edd10825112040c0a9154e06e4551827f153a21ac06284bd010103167d680a9812601dc0148aa11096038c3a740939fee01de0248a9700862a9c0dc8077097e2a5c021893c80ef2a5c021827f154e06e45518029018a2a6c28f80a901d601dc0498a9480ef00a45508a9f152e010c55381b904fe01dc0628a9b0d62463428f804902e2210410440a9953e2a5c0218aa703722a8c01480c504fe463454d851f0092297c03b85ab05364e040548a951dba29e4a8389db04a902a60248a5f00522a8454b8043154e06e4551871700ee290c13f8a9d0b2203148c68a9b0a3e289c0ab82a71cb225ac0498841140218dc54989cf13ee0d441a7905c81272a6c54e804914be01dc521918d1b22272c4e9884112ae232c54985d326660cd44d7408190822a54554804914be01dc521865527ee3b82014c02901262a5c0218aa711323f8c0498a9700862a9c0148081015229e2040ca9901262a5c021827f01d601dc5218a9d0b222a9c41f918d15360204551804914be54e478789a1134a2fbc5c28c0113964a2427f810b153e20f414b410b80b6147c38e819d235e3184210831c812700a40408aa300ee012400b8a5f2b4a1cd487189b91b1a2a7454c83191132223453c84ed154e2aa454f871d0ff900a6040809304fe010c54b85b3067a2aa433b8a95154601dc024801714be1a5c4dc8a9906521a7c54f8029225e2a6c496952881270204551804914be2a541538077002e290c54e8093154e042c54b87350d2e16dca2d8a991552210454986551ec21f52085c10b0102024c5538a9501022a8c0248a5f153e1c7454e8077148620fc14d8213270246346bc8a791402504c4e780eb1b21042e0408093154e0124085883d0aa1042e0248077002e51b2049c04900ee005c4258043152e024c39484788127010c54b884b00ee0a7c853408183722a9c0218a9701c606e4553804328ee2a5a024c077148601240498a9d021603ac54c858b01022a8c0dc810d1eca2a9c53c8a9500860d8c0ab8a971b5e179c54d9477037d02060a58aa7030630344428aa9009201dc5218093153a042c54c95b914f220fc54d88950b6e4ddc54f87db0b1603ac377829b1db6366c51b8a35010226ac63e88e11d463cac86e418381262a7403b8a430092052c553917d152a042c54c80eb152e060c53c963b108222145498aa90faa28ec4e78d91107e46320c1ca970092052c553917d152a042c54c809301d62a7403b8a431ff6463442383991525052e3ed814b00862a5c425809300ee32146068323053e22ba0a5c043152e51dc024410b8092042c33e8aa8821701240858aa303722a9c0218a970b424ddc0dc8aa70086038c54b410b90d6024c02487370fb615a454b8043154e042c8be8a94821721ac02487db00ee042ca098a788217024c02487370fb615a416983bf152e010c55384f9153e024c54e804903ba01dc52185ab08b640142bb8969139a18bc3cb8d91108e4632049c0490a1209fc0248043152e43c455185b3233229e439b8c17152a024c54f8b6114462f7419e8aa9053606fc3c34093809209fc0218a970b664dda024c14b01262a7413f833d0b6619cc425822505fe20cc0248a788127052c80e81830bc2052c03b8093181a56e42db86cd14f2083c553829f0215083e53c85e10d9a2a6455081b9110a2aa441f8a9b112a17a469440938cee052c049820e830719dc0c182f7063e083e0a585a1154e01dc642874d2b7229e40858843053e2ce421f820f1d890c7e03b8a4305ee2a540ab8183154e19dc0a580eb1532162c34589cb183e56e4387418383060bde80e814a830701dc521814b01262a642c5867701d62a540ab868b13922f7460688852b222aa20a5c07714862a5c062804315362a9c13f851f153a46340a58a95030629e49388635182603aa0c1ca97018a2a6c021827f231a052c54a874d153a01dc52181570b222a9c6b98841110a3194554414b952e010c8448aa680ef01dc53c831f152a56840c1807714f20c7c54a8325114648e40a5882f0b762fdc4d9822480ef0c940a5882f030601cc03b8fe115362a7cad88aa10e8e0f6c55182f7154e08940c8833d16962a7218fc325029620bc0c18c85064a052c41781831366297c0a5870d153e0c7c55383d51b8d052e0c185bb029620da18fca5f03720c7a192c1830b763cfc8138ccf10622a5452f8a790e8e400418fca9f04272a8c14d8da68307084c65d831f153e) (ReplayFast.packedGroup 6 0x1bac58045a19ec621a22c8c5251531162e31a9290850f464c14340bf817e49b22a6cac10bc62b1a1a4c4450a990a2e145937f069115a62678e9e8aa339fc4288a8506c62b1a0c9c193116d15364f791108a53488c341426b857209aa284c7150f5e4af20a7c6890ad6135c0a744bd86c60c0c69b88271d6617f42fd8a1118a21dec5ee905916f233841cf84bc86473dcc165832287973124a014345873a45b41e5890516f209041a24503873a15348b78f1289f30d4c34088730a9a4a42276c59f085d129e2538b5889d7205c365913a89c301cca45442babb610aa25fc4211bd112f6258863d16b112c65098a11183e2f7446a886e88f31bdc37d86bb089511ce13e8cb488cb53fca66446386d21e1466644518f5e40ca1f2c5030eb50f8e2fd87791b750f6e3bd835b1d650f6611682c087ab422c9fc43bd903a284a1d9c12507a10ec6210913a873344d41c8cf8f21790d4677591d482e34dbc0b8434f8e8a34c219ec519111e367a19aceeb1cf50ca69b78fc8864f203434c880e864b146439e8812864714a44b7431f8fe61fd4453879118ae2fe430e816b08024b14355431d857a172a18cc13104fa327a17fc5190e7a202a17bc719275a1ae43e08bb721fe3102178d1f509d22d64437887104f20b063b187650d7e12ac26f88d28143227c5fc912d07fa05ac050429f8a262fe214dc8a70a22145c01a8ba726c20ebc15a9460852f4ebc241428f857a0c541fe427b862a1d6212ac0270422180a128ce17179a09447d14239985a3f22109c2f10aad083e3bf88df208d082602581738b7205cca3c42078b6a05b400a8739027234548738026840b0c6c3a28e9a825b12c44b0412182060db201cc34d058e25a44b3894512a20b8c1a08d8504f604b401c80f7188d03f61a682c7060628dc51a8a3d128a31444a888cb1a760b8c41283411b0a0f3c87783cd03da03f413781210072313a100c6bd117507fe2c285ff060637ac41384b72292284a0baca11197a28644fe902123a63924786413d9642210c57d411b95f2210c58c4113904e284461f8b8f125d03861908063018d010e44095c1265a04dc0a0813d0e561c0c22a8f55039e21ac0408c670afe17044218043168a06d47d0842108c611948cf804d2aea30d441e887d05fa013c54b87730d5a388c6c08bfc8087570499683b3076204dc0a0872b0e0611547aa81cf10d60204633857f0b82210c0218d65002a2d0c41e80e1084210f42318465040e53dc0278063040a18ac01386a72c6a36045978e23104e2ff46578ae281c33d5439587032b824cb40a081370762020463383b3008620f46b28b43002a535422280e1009e044c0c881ff019e16042df811b151a2a0453f8c4b1991046e1d988431b62359c6ea4113876653543768a790ed636c45028aa681c33e440634043907a0ec41d98843072e010c19e9401152e2a9c0ba94d527a22a949e488271426307c00090f71505010e0ba901501c2010c55340e182ea4f343a18d81154e2a9404bcd3714f102060408257087e37943958ce50b7216dc2c0938f274a1ba40c895e118fe1dac04b92fb1f7a013c83680e1023601ac422955101e23fd4554811303160d2c1008b2908e62a3a100c85114462f744378f532bca3aca0c5c20f0691044e3958ce50b6e10fc0408de52bc231fc04b92fb1f7a095c08d806b01e20384aa88847271e211455493a50b7241b47fa85810ed60e5c4398a37146a314460f8aa7109e044c77d411b8e5610fc04080970dd2115412a82011c210386040872b18fe10fcaf0809725f63ef412b80e102361cac2e08ce50b7210fc0408de518fe578404b92fb1f7a41b4aa880f10bbe084a08dc0810e5631fc21f95e1012e4bec7de825702360386011957d00d620fc0708dd282371cac67285b9087e02046f28c7f2bc2025c97d8fbd20da16dc2c0938f274a1ba43b5955101e20e54054819110923fd44548aa90bbe08247d6866f1dce4a4c1dc8a9503fe0ffa089d5e5104d025e3958c7f01021e6c04b8ce5087e1e2c45c82572bc2083c3e481130236062c22a806b1f7a184c109c0a91091062e040872b087e1ba463f962f1c221fcc760411b908e03846e9806b012a01340a0834882272e6c99640e189e6127a04bc117231e3ef2040c72b19ca16e42db8581271e4e9421f86e9032231fc3b5811b0f161e6c10981af0316062404b832d19e24c5c11c8847010256bc33580e10692044c0a3427f908e3bf211cce7d27ca505c10442138e5631fc08d879b11721e2c67285b90b6e16043b5843f1eea01d42ad85e1154a17345148c86841f0a3c11c411b841e20f439593a519ca16dc63f820f030e10fcaf08e4b0ab601d46da87950dd206441098a791082535408d421380ea230c42d82c0841f084c1074255a71e10fc3958c7f030a374c275955e84271cac21f86e9035e578463f92fb2afa156caa88dd3001d083e3958ce50b7210fcaf08c7f1eea4becabe902484132aec55f8a7b157a2abc52283e51565046e027942b05ca440c5c495f281033b4c3958b9f026e04f491f8295072e1e8c384845508b610fc3748c7f0ed64e3c67288810b0216e43eb878b11721e6c3f887f5077a0824040855b1fea230c1ec8405183e2a54ac78aa681031784309811b1ec645d40404209aace003c4fc82f4837f0c5497c41b983521cb495041838286)))) (q (q (q (ReplayFast.packedGroup 6 0x6443b58b45009e02044a4896b03c61c3c42583bf107a25c46b38827142628444a188e117ba0b9440c82c705920b2c45d895906de091413f893d0ec509fe2f2827f282d25ce040894912d6221c3a2843f168a078c387861d107a25cc5448a911516312c66d49738e1e25cc1848a5b14a6295452789778c76336a4b8c7d515122a445408a85248220aa443c081129225ac4bb8963110e430c43d89710c3a2aa44138a1117ba17949fe93fb130f06043cf4971abca1872443c74519ca17844bb8963010225244b585810b622aa44c98971110e209a4b8caa9142628444c38c1f17ba135c2f293fd0c7609fc904488790461f544b8888693271b3434f87571b6d261e5548a131422307c5ee884f19d525de3a28ed492e71a641848a4a92e30c245a38a5492d71d142d949638e8a02a467249498e8a4e9249ed2bb164d24b645d899287130e2450549298e4e25247dd492592ee4e32010c025004218aa441c88f11051826304860d004d24860b28b9a9207229c28c873d26fa2054490900e8a23144427d880a91ff2ef417f431d914e0c7247ec8a70cae05949ca46ab8a22194c35548f38a32377a1d6c73f114e0af40b28c79075923b63d182fe91d31c9c5e748d58a3e174473b8493085a03dc84a483b85ea0be40da832e83ab594c3938fbb10761f1437281af03aa58bcad495fa8ea32f743a88a0281c3059c07048d384f224a221cc4390dc922f62cf843f0112577c50786eb17ae009431444658af23fb423248b58052081415748b18a0e1a22457c6350bb522b6a1b91de90f7160459c81ba8f1f37c446b462192ae188424985d08c43255c4b78e77059a035226ec6211599135e9bc8aee889b223ca69444b95e61a7c6648ae2810f135c292844d130223f4043902f0ba5071e225897d130222dc0e388e888e337ec6a144178d7243ec9d541b3836621ec23841b38366105c3c784dc80ef284c03b8a108f7316148df8822848336a465b89e313ca275c4ab88e113f61b543b08b9d0f723ee43f48493190205ec12048a9a62a00d2451c57b15112216af294a50eb521269558034907f1d6c44983af056212ca082d625020912ce17e905b2bc901262928a1300921de49a742b38a3e3f5c87b42af967e18720dec2c7167506963f484b30fd9026e56186fb0b0220240ef858d010214645238dc3002a19d4244843b029623ec0138169107e1a9c0a184f701360acc0de88848297370c22c80150a3248a415c814b04ce06944078067207a2e6a137c1690c1a1a9a120c26f0481068e0d182ae8e8716943a147238c4e1c8a062c7330189103631d840c900f206482f472d900e228a071c72d01c506063b781808ceb14ec10445c58b8a19d2314c5c50c51211e2e288488ce31714338462b8b8a18aa312c5c50c4912862e284a0893f171424f44a38b8a128a077c5c501dd039e0738a9a8c1f183c54d46138c262a6a308c6111535126e24d8a9a8ccb199454d46578cae2a6a329c653153519463288a9a8c1b183454d460b8c162a6a304c6091535181e3038a9a8cc7198c54d469b908e2a6a120c2410d35023e18d808e8e87223c66943e78e220f9a391d6390e451cee4258742818b0c5406243f18b721cea1f6c3ed07e11dce3998772811b1ce404648a58c4e546a451d5d92181162e2f3858a9143147c884487986b621e205ec0bd1efd008e011901e9133164ca03489784d254ea3e7c7310f9d2256828869e811716c4045488d8e7e5862162c51f05890fe638883f89113131c5cb48879fe61a021c2c89f070902de3a280b680cb1ce403240b5862a02d2442c7392bf12206a2c8698827316e409c413b8e6204ea207c891081d08de017823690ff167c90b487da31e30a243dc5b923d921de3958f6c8e03227c38048758f8e3b8a432c5b11a2921663a2955c90870c549c341858e56061241fc5b51a8920ee3e292c88cfb3a9433e48379da21a0241ad63f0c3920ce32e8d2090634f1c30e429185221b32417d0f50d25207eaeb868c9013597c37d4807ab8e1a7a401d4e90d3d1ff6a5b868c8e074dd438147f3a63e1a7a3f1ca1f0cf91f7e59e86928fab2cdc34647079e021c1a3d7c4350b351eae5ee84490d7231045db864d0ace518c65a45df8bbe2a6a3cbcd110d491e1e9d9843f0b72283c3cd478189a63bc45a646f78e2a1bda311c6232b911d9641288270e223fcca5b402980522d0a3adc0291b6907ce01481f28eb300a4595475780522bfa3a9c02925d51d360148c3883d700a40f5474980522e02023c029008d1d1e0148c34837700a40dd47438052376a3a0c02927d51cde014927a8e6b00a4a4647298052500238ec02917511c5e0148da48e2700a49e741cb8052072a387c02914110cbe014832e8e0f00a4539470380522c2a37dc029159d1bb601488b0865b00a419646cd80522c8a365c02911511aee01488ac8d3f00a4594469980522bc234bc029165d1a4e0148ae08d1b00a454646838052295a340c029163919f60148b148ce71554210930e8247048c53c466f960e2c7c2f391f68cdb0c3c822466ba3aa39fc55945b78b6e4e2a333c74b2bd5189e0149339154918760148aa48c07013c06445e98e3234922a8ceeb0aa11736210921e8b970c3c52d45c1a13a199c94645bb8b26151c2a480591fd516de9c184cb09c2492c9c491a125e916ce2dc8ce48b57) (ReplayFast.packedGroup 6 0x33f40b682fd10d6060c0e8857b01222a8401a82b1050d074643581830c3a03343ad802905fa049c0318513014216fc00a816d01a233f40e881db044a1d143d7821b0352524a0edc7390e1107463ad80150b7e0bf4014816d23662a6430e80cd1546018c2898cfd00fe0344222846d21ce086c0138071152e0f24418871503522a8422a8c1483071d6c01482fd0c3a033409380630a26028428680150b7e33f40b681d1006a0244103818308c2076a103c75b002a00a42df8cfd0c3a018c28682fd02da033409385130142074401a809101a2013c1038739039e121460a8421086610d454b8835284e20c489d42078eb6005401485bf19fa1874031850d05fa05b406681270a2602840e8803501222a8c068804f1542076c112871504ae166c54b8835284e0ec20e8c015005e07440e691b3044a09fca664063abca0334093875b002a00a42df8cfd02da0bf41b78aa900c6081c01782b103a207348d984031542533444f874f04ff114c3d74207802a16fc67e816d040e050c5b991b2840f16fc00a816d01a209fc75486ad0232227c0c181db044a095c91541838b7e05b400a857b039e115460a91b280c716fc00a816d01a233f40318aa10e7215ecb4090e7090e12248d9829d09ee060c1038119099618ac304436fabca00a441f80ab2571018e2df801502da034414382b7053a1d3c3a285f5090e086c244802703521064031429d913e08443574287843a100c3a2889f0e9d049e2df82fd0eb60054014816d01a233f40a091b30af62a84093829d1766121c240827f15521d1432c8b730e9e318c158889f274e0a1a14ec75b00520bf4289850d006a49a41588aa918c60a1e10e82150e8a230c3a7889f050d09fe2df80151d52121c24081190aa61d140058d08824f1d6c00a85bf05fa00a40b68cfd028246cc2bd8aa108a6115c2ba94cd006a318c93482b10c0a2aa410e81a908da1d3c44f86ac819b57943ad8029110a456c6e181450d91029e30e95e5152e1d6c17e851d014e1c344118a131422286c5f78cbd139e15247e58f7d009e01fc88c40a78c3a57943ad802905fa029c06382bd0d92143c28a91a500ca2fe40c4953119dd029e05384210c3a579454b875b00520bf40668aa3002a120c2228f6f170626ac498804f139a286c7be88231b2605244188aa11d0a1164b4081b9030a2122066c89d057a45c43c88c5717f20b0a053c61d2bca2a5c3ad802905fa50d46ba80a70e1a266c5f78445197a272c7e58f7d0d1201fc0a484ff002a3a1424180cd113a0af44649170819b1874af2875b002a00a417e8aa310621c541b781b91541031e54b875b2bca19dc01484ff24ea033401881610a36131c00a80c70c5e050c66a846b08fa049c4e68a372512269c5548ffd0bc9049eaf28677005203340b0875b0062005427f92750a36131c063814319aa11f4551858918a2208c38d827f153d031e54b95e50b12157c063807f2776177c9448dcd2461031e54b82fd018e049c0278e87139a177c4cf8f18819b03342778a9709fe19dc93a8aa3080e1d6caf28589002a049c4e68c511b26208c38d8a9f053a2a82093ca9705fa4a244d38aa90c76452c34785e10292551c2ef40cd952e13fc33b92751546101c3ad95e500520bf42c4855f0a3600d40938025098e00541588509153e47f438d847d1046033450d8e87139e4a242ef45098cee1d6c28d87451a2d0a7627f875b2bca005401482fd0372101c1b7829c880f16242af867700fe03ac7e589ab139a4a2434490652c710dbe00a843501c202da14ec01503721d1433b927510b2374c0708d17004d09fe33b957083cf14942c491611f0647d42729021177104b62cf80892706116c70b80170902131c277851a810728445ee8a1913fa284c47089d70a621e9c4388c950c5e04c470b93db0d661db43699113173a474c64082791f0d0146169808100261874035805101061c3c73e882714222f740f38aa90bca04b44c393fc83cf079c42093e483cf1794420941681070144009861d077e020421f85b103c6339426b870d0105061e30390c2810701ac4128a1117ba28644f38017025a1ae4ab986f5088a120427f808300d6209450c89e70d721bd44fe8a110ede1fb453a8b2d053a1eaa096cb1b0ede2c7a028c0130c3a01ac00b83bf010210fc29880510cee16c40f18ce50e1a209450c8a1113fa2f740c38b21106e2c6c5768a6f163e134c75990851e1a45840968dba830f01ac4128a1117ba28644f389fd0d7255cc37a8445090213fc3f38083964e29c432782f680a31c3c035882714222f740288b2116364fec64a405180d655cc028406b85a60c1c38340518e1e49dc50d89011432279c4fe86b905a639f40358b0f14ee2c9c57a8a5b0a121c6484386f70dba1fa49d6808303ce0142035ca1117ba284c47086b91882332cacd8761026209e426f8cb48027020421f82570e8a25244b5888703c613c43878fbd009e3d3c5a286e90ed6061c0c8806b12e6004c34086cd0d1a1a643ab86b90f4a20f455485e5146e28d44a289ab11c21d842458f6905ca111440d856a802725cc12b888709e23ef47a7818700d6101c21f87450dd206445a2804f129225ac0f181dd04fe29e438788271426286c4a1890105ca0b2416588b7119e004c452427f92e6095c44384f11f7a3d3c0c3806b080e03cc21f87450dd2)) (q (ReplayFast.packedGroup 6 0xbf42d680af016e045c5b240af81220584a7b81330cca051a046c6ef153a187436186b1044a2fe41bb94d5011a2a5c34280c6811b1eb438a858f1b262f6c8af8cdb1432148428e852309c618fc4f381c6801718740538aa32bca018c54e80a115521d6c00a8029001605240b08167011a15ec2d68aa10e2a1eb405b8a9f044a1ac405780cd0842060c54b858f17b6111407084808307033421080af0c3a57943ad808d0af62a840318a9d014e2a8c014800b02c2059c0508aa90f5a02dc54f86b1044a1c542d680150a62022434293810c22146c6bd8240819b029c050861d2bca1d6c046857b00c62a745518029001605840b38aa115521eb405b8a9f0e2a0332070d5e50b5a2a8c27f851b0d0a2a5c2c78d931436273c6478576815f029c050861d2bca1d6c046857b00c62a745518029001605840b38aa115521eb405b8225153e16b400a845701c21204277857d015e4c2c54b918520c9038605380a10c3a57943ad808d0af6018c54e8aa30052002c0b0816715422aa43d680b7153e1c5421080cda7021cdc5bf95cf0cfe15ca05bc7152bca16b43ad801500520bf442c8745016e166c013848924c211142638035123a0ac454b821d20a6364a046c0290c3a5794005816702c21d6c00a82fd011a21643a280b7004e03340c1408d8c3a57940318a9903be029c5518a9d01422aa454f925d2335002e30e80a71546579403180a11552023455087150f5a002c0ef8c4c8017029c050808d0312089455080e10c3a57943ad801500520bf42d68cd501a2002c06c80891c9608fca7983970381036691580d883832a7c30e80a71546028455487ad0e2a57940318a9d0a6202249c086111be618d496b8a37146a28e45ae8e2112ae23844fe920d0a51002e17e861d2bca1d6c00a85ad01a200a466a80a7014202340c48a9f154203845518aa90382009ca7983970016154c9c083e71d95002e0058442838310ec218922b2999062604680e10c3a57943ad801500520bf43a280b729ce060c2d68cd524c24e120c1c61d014e2a8c0508aa91542579403180c783be03ac66d408d81c2029c050861d2bca018c54e875b002a00a417e87390af62a6403f8859016e06e40408027262a03c406386cb011a0ffa03fc61d2bca018c3ad857b01d62a640ef80a7154600a454f919b142232f403f8445158a15c42dc8ff080ff1874af2875b0af61ce40538063002a0bf403f85b9236600c464d407f81421874af280630eb615ec0ef80a715462a745548a9f2336284465e883115321ce400a82fd152e509c063807f2011038630e80a7154657940318a9d01422aa43ad801500520bf409c8a970b1e038454f88312336284465e81830e7215ec54c9427158a031c804844500ff120c03f842123ca3a120c1c0a10c3a57940318a9d00521d6c09c8a970b1e029c5518a9f233628445ee82250e5e4192070c61d2bca018c54e80290eb604e454b858f014e2a8c0508aa9002a0bf43a294e701c22a841f087150f5a2d1c14c8a1913fa1fb427f8183153216b466a92b5090d060e30e95e500c62a74014875b02722a5c2c780a7154602844bb8aa881c31874af280290eb604e454b80a71546018c54e80a11552005417e857b03722a640639101030a01fc07040a78c3a5794031875b002a29e401482fd057a1d2c364821f0312029c0e0879b0dc6059c0c18227058654c440090cd00c9060e30e95e500c61d6c053878714f20bf401481c10f161daca778a2913561e6c0b38a970e961b2400a82bd043e06240c181171d763a142d6807f284a2a64075856c83831e1c42c81270e961b2400a82bd043e06240c18a9d1382203c44e84ff0a1e1454553963900ca009ca98816707f6045c1ba8ebb152616b40759054814f00a43ad861d2bca049c17e80630e961b2400a82bd043e06240c18a9f23fa4c04aac80a6824f1b243a582bd05260f843e38064814f029c00a82bd0e96087c0c895cd0a1e01940938aa083072a7400a861d0b02077c2c78a9706720faa093c61d154e3bac1fc40e58e960af4019850f29c60f82053c6c9002a0af43a5821f03121f6c1df906319de1014619953102c22e6a050c61d2bca1d6c00a802905fa028415e874b0d92224457e8cff043e45ec74e8c630312469cb09878b2ab102864d3861d2bca018c54e875b002a29e401482fd154620f455385e70142077c2c788210b1215ec54b8aa112c64dc454f82b10efa39d45a586b1145228ac0c8819705aa27944fe8215250a433c0e0852b0a5a3c9c63740a18c3a57940318a9d134e20f455385e7005202840b3816115461d6c00a8a7905fa372454f88590e8a258c05b8027152e1294053871515420336b4088a8814f147c2f38dc908c6533c4118ded003e284c2d3897917de255c000842d0a92001449940a1907a269c30e8063153a0284551875b14f22a9c2f380a70a62258c54f88310efa372473a81df145228ac511857b26e238844fe89f3127e2a841368c4501ca1a1c98740a7953a269c55385e7009e18745518a970a3e163c9a240a180c62a7430e8a790eb60bf475d8e850b0216e42d6807f152e2a6407585e32462029c4d48aa717de307c16f8d7080c71d6c00a861d00520bf40b685bf019a018c06881270a2602840c18aa9112612cc1ff82b7022e0dcc1ca41838c3a018c28680cd024e1d6c00a80290b7e) (ReplayFast.packedGroup 6 0x3d9a001caa90c3a210404280670052000c832826505aa0a4c5648aab158e39f47708a3718a2209481d871103b50a4e04280671082000c832826505aa00a4298829306fa28dc51a894518a22544412866d07120b1c1ce834d1a763614171834102f63e921c4cab5148a0e3c3888a610af62ada1bec08500ce2104001906504ca3b8216ac029150e29ec23b8e7d146e314441388250ffa1c444514293805250345828ab3150a055c1a68f13146e28f44a28c5111960b8c4138825169e0f3c3888b09014a2c1c66f8a4e84cb00a431786351c2e50345638b0515662a140ab8b070e221ac44128a1312a225bc2e78d8483b7291c2bd8aca8007021403380291082077c4138a1314222f7465e906503b60b0c11993bd02ae0a040018aab15860b1c1d293910a4a40844b788e30d6225fc20a4003850221b44ab8f13298a2abc9c8852520422dd4001826503cd000e00184110bb1096e29281e70006096a132c6b10645096e24985d8844f09f43ac415782ae2b1a0fcc64315862abca5c834d073a518c2e7822683b72a043218476817702ec5a7867d104d037e5439545103e2f8a05dca8b14aa482c5b84067907a185c04282930b6a02ec44d884101be1464357816902c6315c3aa81db071a38e412d8265086607e4a3f881100ce45ec0c740bb8c3a0a4c30b82d501763ed216ac61d1552078c042800b1082419416a8a3718a20dde41888248527185c2d882931136146465486af0222155a149c61d0c2e0a4c93280bb809e021448e80890842002c05d8a791082535432a873506ee28dc4a28c5105c60d34a818b4f15910dde76d921319950a4e2d8808520ca0ddc0098ce50e1a440c149945686ef09ac149ca1117ba0f9a135d5c928ba19f438d920a83cb234c5ce4085810a3d6c30f829f03c9055e587839d1565021e6fa808682ab284c5088a1d12a22f7446583cd079e05549b18a5a82ab21cc4388c49024a09d464f815702aa0d14522421f964e0e7455c41e5907a02141be86551eb60d2c30e829303ca1a143878827142228745ee88cb153a087c5698a5b22ba2bd210fcee118d235347cd8a4a83cb0e24042418d994e1b6a042c83d010904b62c8896e810b1874149808500e616e409684e1245a087c0c8818d0c22392c0d58559084210cc0f2826b299a2f3454e8aa926423d1ca378c0a84d7077c554825797a20b0a0f2c8410ca90636a3c8085810a04b410f818d0792392a0c6c08503ca0214096861d05264194420818c847b2f44119d16110de18d4574418d8e1e209c5088bdd072904b630b85b10aad02160c685530c220fb410f8075010a1a14013861d052604b468d8d071082217411995fd14222f7415b8aa88467341c0d8874b057209ac3ec880d1dca167c007823d08a600cc01792dd0ce215f2096c21f0c3a0a4c554812d1de2134c13f8a9c825b167c22d812d0e72340a10cc3771669063603a83ed010a022434280270b3e0ca40d5842120ca087c30e829300121c5c12b8c570e960ae4135818d0466086423a8469101e271c2bb42579552095c31a878087db02144208b55052618740f186170112108405d82510caa3bc47668cca843f16ac23386ec810b0214387861d2b92021410f43e795523f3454c421f94222f744208a9d0caa087c554408583c6185c2d890d90f26185c2d882930c3a021442090650aaa108405d82d507af28dc628918687930be40d582f903621d4a1d8c6310c6a2bd21cac65505862aa21bbc63503b10dbe5598e5f1bc50d0e7898fdc85ab0b54561912f15990b5616a8aef05bf40e455742d58c863c4c8978ab88587302c8888ae8856f195460586391ab90abe11c802685530e247ff429f80e610ec3d8429d8936003a077c0ef00990a4e3138675050f0abc5a086fa825f04c4097427f8c6a2d32133c63716b1095e87c8b04849b20945098a1913ae279c36986f51621090670b937b0fa219a2113d41506862aba10fcc0b20c9087639f962884371cac61b42178ece1d8c3de8494842b1d2c10b4207a662003a0b0c5ed2061050e3a588590f0e009c0b380d08267058409941398b7204e42bd8739002a05b40a1916883b716e42aa41d1913e06e430d829f2695071e6f88f71117507063da908c81b305b42df80d881cb019401880e48373227c8fc8869056e08420a1d1b302860504432802707e20fb4a794127824e30ca0d1c86f1aee1a220c4c6d30db61adc12793c0830717b435540c7857a315c44e80c6822f00543a591fd04ce087a085c7b5055103360b68799113e03343ce84c90539036600a8ebb19aa06e4a4984550f5d03462d68015021604cc068803501b2045ca7341338122042e2d68cd481c300543a29252819b0adc13491f8818f0e1c16140b791220af48d38ec32519029e8a3807112bd028631f863d10da1fb4126875f1cba068a046ca1117ba18d42f3810a80ff18bc76d4063819e46b4354400b8c3a57943ad802905fa0054005808d15421ce4031807f07de2bda031c61d2bca018c3ad808d154215ec0758a9903be1ce4005834b014e2a8c54e80a1155229e41848029077e1b0c42c8081152e02bc55396390fba36fc6d783d724fa1ed43d9812520e502be1c380f0811b002c30e80a7154657940318a9d01422aa43ad80290e2a1eb40468a9f0e8a16cc54b858f1b26382c5088bdd07ee57943ad80150052))) (q (q (ReplayFast.packedGroup 6 0xdba230c63515390a266a382888687000c54b422f8c3a0304001822f08c22a741a18ac1159a364c5654343845e11841a1846b2c02000c0608461298d11ae00180c1153a19b456f8a55116a3f9a230ca1117ba2aa411784d3108235721b7c0c115390d0e11780c100060dbc1a143d79582163c56343439de2531a16fc8e113ae0d0c5bf422f8182000c420822f05be2b045638acd0b1e0f5c51b8c511b3a209c390802926723e8453143d79e522aa216fc22f0182000c16f836f07ae2a747f3892b26710f5e56c866d125629221e4c72104fd0dbe5518841155228445ee83c88647415c89142df954608bc42080c10006077c16f8a3718a2208c413870d0e4200a499c83231bc23c72191c7950b86297a117c84101822aa40018323152e0dbc5638fd9159a2b24555858f0f521c6c4118a13142223845ee8b9d215e1dfc438833b045e2d64801962686df2a8c1b7858f0376055c582857b2b090dbe00180c110822a8c54b832306de28dc62888231b0e07cc38d83a98af629421b7c84115460f245544343a18e444a191c1df06862b34564832307510d0e0ef83d705bf2aa41b783431ac20b7a1a1c79f06862ae2221c58f153910ce5518e0515390ea65548fd929ad089e09783a90502089a214cd470fa63f1c6a4434785963fac9d886d6861b067428f86b310522d4c50982c90596275c5f787d30dae0a1c7f542a5861a0d1a0fec58503f90a263e98d38850f147c2f7954a84bf2ab453f8e91073a03f489140cf95b62ab456a8a650e3e2852060c61d15520a9406080cf0512210432a8003050e097c54b8aa10a3e1ae45db8a3718a223ac41294d50e3241ec52f4287819e210432a82a5153e2a843889419176e111451b8c51104a51746e1828686934b1c54342899136182c32882d0819f0a948c480c1854a030412f80cf1551097e005907b050d033e06782a50182210432a878b1136000c28c873d05fe20543d18bbd05320a246ae8035146e28f427d8c511196209c2c088091aae379a067c2a501822104001872720ca07e412f8655019e2aa212fc78b11361604394851905fe24a45cd82110f9907e617e800b25f20a1a067c349104d030655480030182002c06781f904be419220ec62f2b21097e5088bdd229e56420fcc25f152d033e00180c10016210432a94d5019e41940fc8395219646dc20ac6b315b50e564408aea819f210415280c10016000c067882703f24192067c7310a32226c2c08729019e00546e18b9b091211544058791088507e65098a1112a22f740fc8ee0819f1cc428c85810e5200546e181630912115468486ae81830a9483288410caa03040679321050e20941a4cc3b1531033e15288410caa03048328003019e21c451b8c51152e097c3138a991b8620d41a4425f904a432c0fed0d31541033e3a590650a32226c3d1950f1016315ca5a872915421c441ca95128183146444d873110ea219c01a80c105fa189c14385bf002a058c6e180cf09ee379a060c8750a32226c3988867006a000c0fe935d0f4621c451b8c51104e160439481630d5e0844431885f102a097ca9282f3018212246188d0883fb21d428c889b0e62219c01a81fd0f4621c451b8c51104e160439480150636058cae880638422018a0fec7730e0a202c409879103fa46720fcc1f914f10a96152861c880f2c9c5668ab914e22c6c2698de3061a2f7c93b43e7802a314a152c8410caa0f9c1528003080610542038aa90016134c4388a3718a220943ef87d5083a2f84550441d89a621c451a8acd15722c6c35c80fd0a3e3d1220ac65515520a1c2698871146e314493b8aa0880f0a941f38403108219540018fa10c4e2aa4202c4d310e228dc6288825104e1f7c2c9829117c2294a201c5a50e56116c8e843ffa1521dc21f7c0fd142621cc6f1894312a23ce21f3c2a507ce002c3138fa1050d0f9e30e88411552000c54b83e707db41846ae43e7946e3144b2c43d1826211ca1b0c3d124220f3a16ac36117e642920d2c1a505a90e5632193e8871b30ec86542a5800621041ca861d03d307a4554422d88b608b20f4c1e9054a2b245898adb277a2ad454382c7069a00a432790ad17c229442bd8b10854b0a94417881f1de207cc38d857b15722954a819640854b19dc1528ac11fb22b3426e802914fa2aac3598d6b1e1a20945a69167032e136450884af084e14149c6898e854b2a5c55187a70cee0a9451b8c5100522d3a152c76d071908b69788b73214507a654f93b90cee0a945608fd9159a13745558d5d146e28d451c8e2118a223844fe8d4706fa2d3c8898b9d0fce1fa426a822d045214140f49642854b19dc54b8aa305a61e9c3b683c9146e28d451c8e2118a223844fe8d4706fa48048898b9d0fce0a9448c43c98f4e35721cacaa90c3a21040018aa310621e9c54b8d5d146e3144a7c438d90e24fd41d0802907133c348b38c5b08522d9a1bec6b316d107965098a191422275c4708b7513fa2f743e981e486831c6c648962702fa0792191c71b19b90b8e32b803485ab1dc43f642938a3e10a485a41e5992a37cc3d391d302620792132d0870645000e30e883d0005019e21f85b90839000e001846700cd08f60ef823c810b0b24a33406784ca0214033802900062aa4420801309a629e43279447156e2acc38a827f20c909960408003907a000a0edc5550c3e) (ReplayFast.packedGroup 6 0x28dc6288fbf105501461218eed015e018c00181db03be0204028897083b702bc0ed86111239076e12a8243002e02bc031812d146e314421f859f1e9a076a12ac081015d090e05780030676018c12181df01d6002c75b42438492002c03182430376209c5088bdd1c0a4192126c82714222f74702424980c62a72121cfd3015d078e524830914fd03461998df2815f2a8c54f80af000602c4031800b01a22d3a057ca9f154621040578eed00c62d3c5098a1117ba3b6c54e90810c6a2a4c0f18df283eb262416f40af80c602bc0dd80d1230d078e827898505bd074641380d194222f7476d9067153902be03180af03be1f8c068800b03722d3c5088bdd20ca018c21941b994aa1654584412d86262a72057c0af20c903c60758eda815f02bc17280d180061a1424c40af80c6002c4138a1100f32f7421940639552000c44f884100c601e40b68f850486000a03cc12d00f2078c0f24063825a160403c81e30006227c1a080af02da0c8403180f10d5e1aa4277874501a103c6001861b10be06e2031c003064205b42c0889f1906005403140af80f2000c1a0800b025a16040f1889f0e52100c6418745080a03c4057839702d6344c20082b116e503366e0870680f301e4778812d0b02000c44f84d3019a07440058aa3104a286450889fd17ba07940b68b4d03ea18bc30d86a883a30744066812d0006227c15b81e484870c5c86d41d1825a160400181d1025a03340f2d4b3152d033603c84d303ca3bc40968581108203345498aa30c9e29e430b8003113e4c4c9c5876b1dda3c348728b4c819b04b42c081e50c2e1554210926500f2134c7a38ef10006090c005868517f2403c066876b1ca6356c222824c8487185c001931303d715a424c41e5825a000c44f81eb049241940f2824307e2482a0f2c6170b02000c1c18315176a436203cc079025a095416d800b15462104a2881e483eb1e9c64a8df30c5e0e5c356840109fe07d21c4ca0313aa25042a142db8006227c02382b7862e05b486d425580f207ac09685810c2e21042aa842104aa002c55187350c9e524212ac61727160b6a0f5c12d106a07cc001906515460adc51b8c511e9620941c18f8b1dd901e60968079001607ac124884120ca110ca6a8a97104a147c509917912dd079655a8a7b0e6a2ab438d8b4f0a6a0792066c003019a06e2124c5810006074439441eb825a2a8c03c800b0b02000c44f861720ca090c2aa84210886209490981ea8487002c15b8a3718a20fc405d414d8af60a4203cc003113e0e0c7c48079008d04b6554824904864194420812d152e147c0a682550682002ca6a8aa326062a821a0c00306770e0c921425595462d245518a191422279c5ee8c9514be18bc3908ebf2229090e1218aa881b30c8406c4243829a100c124414d9546000c1249065056e28dc6288823104e1c3417e800b029a4be467c825500de3bb2118c7a719222dfc8898df3192a2e74b13817b04f2090c19d823084932aa454f812d04922a5c28f906484932a8c1c4949907122a8c00588270e3628445ee8a1913fa284c470833103ca1c6c94b954519221fa4124834087132a7c096884120ca2a8c8cd8a1314222f7454b851f20ca3b6c324871b07120bf4359846a80f301e40dc446b97de275c001838312de2e1c17985e103223a2c98943898cee2a4c3bf871b27021e9c1c444438e1a343a0e8c0cd03a10f1653f851d150107963b681e486df147c75842e59546588c5088bdd056f1e9c79a412d83c6185c096859d0aaa108415b800b2bc50ade30b812d0b3a1554210800327164c4c3b5856909323bb4149c293056d0b6e30b8250856f07cc5898a710d661b4c5c59130825b078c15b906510823bc47a382db00165354414812d14250b6e001861707063e2c16d82fd1dda2ed450542b783c6185c1728aa300160ada172c003113e185c1c18f891f163bb416dcaa3056f16c42aa84210527459c54f42678a4a2d4a117c84129a9080616d913a81ef3e04100896e81af2dbc17286c509d5027e3198266810f178c2a385490c624e449189289013e021a060c6b3142628445f7895712de32f44f482930a92174c2e882cf1d42188407b80d71e561ddc03b87bb1ee5000e41e800280771ac4388882714222f74509924d1f4e457c8018b5880071874060800306864194117803b0f16030400188411552195436187db152e0f1415b8a351476255c4e7851f153a18d42f18e8906dd0f166ec8421153a0dbe28f8c0b0bc6362a1a1c443152d0c0e38c8a6485132b1c5618c43159500ee01d861c80db275c14487d317de1acc7d38f9d12de0b2c7f5854b05b64f5202fc6b30eee11b201dcaa9152a0d0c832846b045e1f6c060800300762c1456d85e30b1e3f9c28f806d146e28d451d899f12ae273c744854680770d0c001822f08d6419454b8d870a3e1f6c359836f0bc6163c7f3830300da28dc51a8a3b1142267c4758957139e152414985d10d1200ec248850700be23d44ca406d8bc6147c4378873298a3c4c3de83c5220e1a2c48289cd1396267c4ab854900da39da1a1d06508d608bc3ed80c10006284c5088a1b12ae2f744e78f8306862b04563854d058a163c344824716c50d0e832846b14222f747c1886f1426255c11787db10c21ef44c78343058a0dbc50d89cf0bc6163c458446d83361b52235d0650c6a)) (q (ReplayFast.packedGroup 6 0x2bc03281e5911e1f1439885bf0a323274409880b0156098c3cb406580ca2a5a0a9c71f033a07c450989d7183e250c7d38bd3121e43448058d391fd63652093c827142232f45ee91f50225043e54c8b8f1f1e47cc54a4065815e019466f883480cb043c00580af013a01940a98eeb024e209c8358a13156a2f6434d4127815e043c005806502a615ec09341db904e07465ec8a1282a715ec0018b170fe629d40a9830d0d362af2032c0931dd6043c057809d00ca2c64575851d171e209c7598a1314220da41b58c1f11c22f645ee8cbd1f1e2de469c82f106550196049810f1dd602bc0938dc308b20194ad38eb2824f3bac4138eb314260d8c4eb8c1f065617849588e6714c5043e0578a91021e161466f8a80821f02bc0e88a13183e043c54083c5024d07460058826824f000c5478a871426284460f8bdd197a3e3c19591f50bc24ac453e9135280502be8c480ae821f000c5478eeb237a031e32890a280a3014469c40af815e1872060c37503a102be53c8a970e52024c775800b1d66209c1b4836b1426307c19585ff1a722a7c5218051904e284c4a18bef00b644fc7ce854b100e0142049c003154d01f60018ac90a662c5a028c12711320b241658fea800702bc063800300a21e2c48140518c3a031c087805105522a7c00180c7021e0144976807d1dda297c4208a93018e043c028800325da419406085e1042208fc0f28f95226228444f4913114262fbc5a982cf01250306063810f00a2000c832931318ae05ac9598f95018e01440608c5701e61dac03e81db2262284c50889d70491030608780c700a2000c976807d04aa3bb4060425580fa297a060c0c7021e000c02892ed107a210483282550bc22a4c394913106de2a6454b8aa90c86030212ac84115260144063810f00064bb49898c5701e61dac39491311426275c508871f20ca0dbc124c9e916a6206416786d50da6066c7f58a96821f043c30e41db8e1a343c990410f821e014400180c70c2e076c00186172842227c43483870115076e48b8c56821f02bc30e810f20c9054e35988291426275c4a18fa708523d12093c59300b61b3a087c07d14be2a7c42080c70006043c0b6815305fa049a0a9ca79152e53540ed4127870a4ac2087c07d14be290c03e80cd14f22a7c54b871f0b260c32063c0c7021e000c0938a69113a02ba093d0650c3a043c00180c7070601f4028883d1082049c7c582fd15522a7431a8a5f153e2a4c521838f0d661c7c2ca8a131436092472089d7139e017c0a98f5d0eea576c369410f8c3a20f403e8a5f1552043c00180c7045e000c028889d07061e2c43485e120ca01f454e8a970c6a095438687192af61b9c77b8aa1035e2e94671821b05fa111447b42558a3e382c6f687b708423764550410f80a241943ed807d14be043c554422f816206ea087ca9d06862a7c54b86350e3e178c28f8f0b1b39031e063861c821b406c7f540c780a2031c233810c818f01f4086883d1082031c2c08a9d2a6e043c58c94eb1569043e42094d5107a002c03e8aa929d62984a4f86b30e3e3c42063c84129aa419441e800b00fa2a7c08780c72a6e08bc57a826714ed043e086883d10822a7c03e953700162104a6a810f20ca20f4554822fa9aa002c03e8003077e212c31a94eb104e2984a4f86b31426286c38f93d51ada250c4e7822e821f01f45828a6b150a44c438f810e849b1c7c52f410d821a4192124c63d0f7a2d32036d55300d904361a1883d15522a7441e807d1cfa002c00183bf152e18d44138a1117ba3e0c60585e3021908beaed895a83b7147c0ce871f0d660e24186412780060e0c44e8f8b1dde3eba087c6b3033a3e3450940c783be2c145358ae9150a5034183826680fb000c05781db0d82000c05781db0f161cfc71e889d057a3b0c4e09065024e31ec0638bf9093e20f4434825509e2189403e8b9b2742043c680804c83b702bc00187011082076c54c80af024e002c30e81db03be419454f94d50a4a3cb2093c003113a0e0c18a8c07051e455c62b8003057a22743a58c7b024e2fe42d041db800602bc44e883d045e076c3c5824d024e092412a424d8006227439f878b13823ad4126422f800622741c18315051e301c8ab813718ae21a417981b10422012c93641db815e20f406381db1551031e001889d018d076e30e8003015e08bc832889d03b6092441e82bd0016167c12a8d1b18ae155c8a98397153a302c51b8c510eca2a7a117c0af0006227411780c7818e049a117c83d155208bc832425580060af43a5889d18f62fe461987d910d22ef414a95fe845f076c0dd8249107a18741178ad915b62b7474887111c1508be124961b0016147c7a38829142608bc4b7424d80060af444e831f0fb245c414a851717f21a848074249815e1ccc00182bd113a116c63d8bf904862e6c40992f12a3d090e6808fc31949076e0578701000507461d58400815f014430e4093952e16ec5214051907a0142033c5b10911018e0ef882701262842028caa900a2018c058800280c74194551806700c6002c124824d0b1e1e9c1e48a6480c7019c02880630016092405784d3062609fc51b8ebd0fbd02be31a857b03be3ada033c00b04920144057808100ce10fc269874d04fd0146551806304863bb402881bb03a101461218eed015e018c0288a690dd621ec832885b0866) (ReplayFast.packedGroup 6 0x3d6001882515922c5c292864304fe17cc22785d303da03d41e9419f80062c4c58b819f0e1a08fc1518b04847f000c58b88a701ae08942f088fb231e213c15d8a231cc62f743d18b9b22c234045e68aea833f000c5898b171b7617842f380d7160905fe0018eeb162d05865548a79007614c4115816105061c340f9871f055219dc2d8828714c60d8c5af8eb31452288c5178e21128a31445ee893f11965314158890b126a00f491381510036056c0bf9189072900f611f819f06be23ec679804f007a1b62158c23114c5054649a89b11a72489c2f9815101ea166429286430ba508c6a628230855329ac151ce7f140e28a43d1829598a2209c80881de850f229c06b82250bc223ec8c7884f0576288c7318bdd0f462e6c8b08d01179a299a141c531104a36ec50985e72ce90586001822b02c109fea628d39046313a49ef886084573bac0494225914e1cc406b8519097623ea033c7310a32019a0a5c5b10a321ccc00a814b091210eca17802683c70e5c74a41a5979a4abc5cd4011802224846d640c182d6030201fcdcb0efa2d3c5098c1f10a2041c5088bdd0e363de46cb8e750be200fc1b68d3927ea531446f403f969e28644fe8a1313ae1c6c151803f0fdd04362e4876681ef041c36a8fb7049e20e206bc7310b624ac4a708017173604ec2ea8e6280a314646eb403b8c3a000c01d80d7021a014456c8adb15c62b7c67389a70bce002c6e54051800600ec0868ef101ae014458b93d9160a2a1c5898b110b1e367423194cf14262fbc60f901b10a6432416c88d701ee269c00581a481ef147c07b41a580062c4c50d89cf162e284c60f884f16f211444be8a1117ba28644f38b192a5a091c4c69081125e037e13e847880a300ec08680d701be002c00181a51de2089402889a70b1e4e62086ca9701ae078c00580030219078e00581e2844b17b46e58b090b1e3f9c146820187ea284a0f1c00301be00ec06b81a503c60144413871b1426507c4aa41e383761a5c2c7857b04fd037e00580030076035c586858f01be06960018a8f150a42fc54540d781ae2b6c01d8adf105e002c0018ae314fe19dc0a9d47d169d01f603e8a1281af2a7c005803b01ae024c4d385ed1b962a8a06bc03b01ae045a0a6c3a700561d7c0d241178006089206bc00b01ae2a7a072c827143227f45098bef142214747c783ff1562049a06bc0d70076039408b80c7012617b46e5814d02a629c20b0d5d91129045e00180e50b0a00ec401847f169e372c509853f13ae1c4a072c0d701bf00ec049883100a1035e548800b00062a3c543803b15161df440f88251426307c4eb853911c228446e580d70a7e037a06bcbdd046100ee01d861c80db045c0724051904e284c5f78943183e2f4c036881901ad00ee0058a970006014401d810d962e4f645828fe700cb2554509403b80a20d0c028803b104e284c60f81e32506024a01dc05103c608ac1a187db0076269c7a3810d1dd605844d38065021b000c28f8b1f161a1c44a1885e31426275c5f78b750fa60a1c08685468077000c1df88271426284450d8bef183e250c5ee89cf00762f4c487806501ae01b43888b071cda2c8469792b7048e3fa4368828300b63ccc348406d8402209a032c003104e284c60f890f17a62fbc40c881b05920b2c0328feb0e2239b42a3403b8006209c50d89cf14222f7450c89e71426250c4eb8b2d163e2c3438886b11f4e4884036803b12de4c6431f8125048e3e7483785f91a7101b6388806c8457000c02881e3045606ec34b858f0af62c3413fc15314d508ae02888271426307c0498211936e0caa06bc8170d6e1ad44a680d680db000c40d8819104e284c5f7806500da2c320f1c003151e2a147758d2e8393150429b822a822f0af41908116815f229c69f876b02c24a1432885e105a10146028861c80d7358c6aa94bb176d01964eb8bef183e3e9c4b78bd3121e0d1a028c05114fe01940358adb15ba000c3888ae30cee521a035ca7f00d6078a028ca9f00ca57c4001805101263bac4d385ed0a3201947a3851f111e29e469281c90b02084432d884505a21ab40108d11015e456c0b194e504cf17049078034815f02bc52242119dd629e4394806b1b75072653c89a70a3e17b46928d3703920844035882914262fbc1438b6a842329e44d38a47081e03341868a3e839329e44d38a53159601ac207830d14dd01460288a9e80fb307c03e41458bc20caa028c0652be208440288093155201ac0328825142628645088c1f1f4e279c5ee8bd3121e054c5508be928d6236c48f81c90df211146e18a5e80d700a4035915b1b861b240a294a48403284c7d3820080a30844032800b2be2024c0288aa884ab1ac43e093f880a320945098a191422314460f8fa713ce2f745e9890f02a601442c98a53147e1ac43e08be928d6236c8f9891f148e07246a98dac80a3208c5098c1f17a62fbca678fa70402205c40c86b1129a1b1c0288a528403208c5098c1f17a6275ca6781c51a723e748af82cb1fd608048e44211952201941a4800b104a284c0018c1f13ae2a3c1a49505150e3bac19582110a7e1b4a124c1d1104508460018a8715122a3c1a4882314222f7450c89e728d6284c5f48c1f2a0a3bac83e832b07f22144438886f17b618045ff41838bc2060a0f8c51d135a5584a9e40af86b2518ca9940658c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x4be0498eeb00223d1c33b803b0a6204c43888dbb104a284c50c8a1113ae307c4f38bdd17563edc428824f12c2041c097871129860952098c011154104beb3a8a90825720945088bdd025634e4085c3671cad042669c8d1d124e57a206bc7330f8a198415e88130f922442041c5b10e62146406b822511f609a41318813173605947674011800600444d38083162e042458285e714f23bac1958dbb14523144413903b03be1f8c1d48cdf2c0a1d02084c00301062c5c0088a7900763bac084810b14260dda085c003162e00044228ab48213000c58b8845156a41ac0f291370cf9020e0088a79134e00ec29880830e362d3c5098c1f012639d4b3a40f5858e3012041c011134e024c041810901ea2c247758e7f1452314441381b90af6077a07ac01100761f1407a8a2918a2209c99b81de82132a8c001803b0022024c084870d01061f14422888f1dd6042c5148c51104e1604207851903ca0144011881305721e82085c851081e4f42084c677007a29e2041c0930022020c08481f30f8a03d414a8a288213020c0498011104a284c60f80f5934e3bac73f884503a5020e008808303e61f144478519067a02ee64e866126221132041c677012629e401d803d8a62521a00dc7c511223c6a008caa9002229e401d801b007a020c07a87db0a6202ec5828fdb1d722bac05ec739017902ee6e58b4f017617ec5098a110bfa307c5ee8d7d2102007c0fa40f5807614c453c8011007a19dc54f80bb8e36054a041c0bb002258144128083007502ee01e801b002229e433b80032c0a20945098c1f1afa275c3ed803b0a62517ca27832b06d625849df84b51e1a2f8c7ed403d8006006c0088b17169e284c50889d711c22f740018b170fb61cb469e9113192a37cc13c84df038604c4806401b8022006c01e80bb1d2e2c1205dcdcb0bce2a7203ecc0b0c6a096a036c7830be236ea00dc01114f200ec01e85310cee2a7c38d801a807b000c01d8011162e2d3c5088bdd00063254897862f1e11006e4128a13183e35f47558a1913fa275c7bc939b0efa372c2f888db16f2235c49c899112ea141472d8def0fde067408540119552006c53c803b002200f405d8b1300da341c5828ac915d601f4676406d80062c5ca34803b0d3601b205dcaa3007a004400d8a790076024c05d85311a0e077c4138a13183e2f4c50d89cf142232f44eb8eeb06563acc5af836b15862b1c07a92b70d662f8c36c81511a7102ee34d803b27a201b6399814b0b62146432a801d0c5e0cd200ec6070d4e04242ef84f31c66155200cc00315a22af4a6582c7069a03f46f18f13189200e4a0d91bb079e09d427389350556006400e90ef206a0d1201eca9f0006004453c803d164a29c45668eeb29bd00f6008803b003629e43778531007a024c7758d07025d00f633b8a79007614c40498eeb049a20946dd8a1313ae307c5af8bd310a2298c868896080232a7c01e801b14f2024c551803b1a0e00440ef88271426307c5e980bb256e077c4138a13183e3bac428836b143624045088bdd03ba01b446880eb148621cc7c190411bb902ee54e8011954600ec3038010807b2a7c0018a79007a07cc592827314e100f601e8d07007500f601e801b14f21bbc01d853101763bac097c1df104e284c60f8851109e041c5e98a1b139e284465e8bdd13ae04bc38f8a6714d603d495b8d3912f6054436c88170d6a13920a8c1970d8a0b5c6a7412f83be209c5098c1f10a2213c0838bd313ae04bc533819d21a2425472d412f904e284c60f8851109e2f4c50d89cf142232f45ee89d701ea3ec43698a6b102e4adc6348eb923ea0a046ee40f5820e12d44b088d70c7625d46fa842a8177000c01e81df104e284465e8bdd1426250c73e8a7928762bcc9fe886f1f0621cc05d86b3112902ee1df87750f7a256c40d837e807b00ec00d860701ae000c01d867714f214c40f994871649006e54f8aa9007604bc41288270e1a04e455180f5007605fc33b80bb025e209c2c088250e1a024c07a81dd14f200ec298809b06c608ac5af8a291c42251401e8b5f14462f74a6283631452251451788cb127e28ac4f986b30462242c49a8151244e006c247815b17321d9c05287bf0f7a493c89f82ab11a63f1205dc12f104a1c34413809301ea00ec05d8139817a077a05dc8270b022094386803b033204e405d822d23fe2fd470b8bcd0f46524c3178f2f253904e601d83210271066601d8eeb033e288c5ee88a7057a36b469f80110f462e6c8c7887102ca384a097c09301ea29e45098a11183e06640d2812f0aa107b60ef9257153906965668363289d04be01d817f183e1ccc5e98eab197a2f747758b5f109e2b0c04d85f10a4a4584888812f1d3106660498a791426307c07a8199034a481458441a5833200ec68382bd0e6628445ee823303be0b0c4368a9d0347286c4e78a1117ba284c60f8e7f0bce1dac0d141999426307c0cc883100763bac0cfc84f0bc200420ccc677142600ec298967482ff1ccc2d8851924522fd40d2822c82c31494321909e81eb000c53c803b02c22c5c5898b1914da05fc0cf94691d6603d40ef8cdf0fc503d60018b1715922d7c5148c5114462f74a628a2f119624fc4a28b130a6219dc0f685250c863cf403080f50be2123c66c4061803206641508f3705d20f4c165815b11de01820f6d18915d5) (q (ReplayFast.packedGroup 6 0x284c50c8dbb191a2fbc46389e704a60b641f18f1f275a39145bc8f9d1e2e24dc0fb425f877e030c73e825f160e29ac38c8825143228444f38bdd07d5097e10580c31cfa097c1df858f104e286450889e717ba0a240f2819d249a1c641c142898416030c73e825f0b1e209c5088bdd1432279c1df828915120bdc52e42899542284c5f78c1f0bee214c16c83bf25de0a22132c2f7147d097e1df823d95ba086611e8a648187030c30e41579eae2f62061caa9153a1f6c105826502ae030c0e480930173209c50d89cf14222f745098c1f0bee34bc12388531fd2094c05c940314f902e65098c1f0bee214c5088bdd1436273c7f4824717de238419890e905b22b2c86f86b90f6e39cc05c41c994fe089425e8ac082af077410c8b07150a2b640e981571566503456383df00021fe402a8967142643b445981c9104d08660ee825f104e284c5088c1f17ba0d3c10c83d3074d097e2c783d7152608942c5825e87a7582c00c43a7844a000455642ad97de17b47878bd884cb09941058a97153a008439f858f104e024c2c78331057a0efc0808a790513284c60f85f710a6163c5088bdd1436273c7f4824717de238416c8aa10d721edc5db80b99e3e02e465a8521130609e46a04265953a0efc105826514fe08b45448a7b1fce17dc2c78d2f1426284462885db07b61de460f8bdd0c7a42647ae8bb684cb2a4c0499017152d082e105861c81733ab405c83a68417008410583d304ca2c840e18a9115a629dc1b182a50e32323450985e1183e2d7c3b5828903be10fc39e90370ab606440278d668513070c5698b2114ee1c641b18c8d0bc22472132c3d304160ab40ef88271426286450889e717ba0a245838a8515d22b1c53591dd1c9e1c6435c87b704ca358a144cbdd03be0a2412d840b097a2a22205cc43097a2a02156ca9d04160f4c01082ad104a209c3868595087e0e1c51f8a47054a294a156ca1117ba10fc39e859f09da0e1c50782ad083a15e21fcd1dd11990f4e10583d103be209c1e98b2103862c3c57a8a7727ca1c6435c83e30d36284c60f83f181fe39fa1f5cb0705ee29aa1e9c20b1cfa0efc1e881df104e28445ee8a1913ce0f2455043d19ff200821e4c2f714bd08f638c8825143228444f38bdd05ed082e105823d15220f24542423d8416077c4138a13183e08f41e881c3161e2b4c0008d23157e179c34d43d18416077c41382a394222f74075959084b707941518c40841708f412d820b00410d3e53e8a85045a29ec9e885032821082e39f843f0b3e247448a879b069e40dc013904d041655321e4ca8120fa3ae211ec23d14f10ea61ed83e316f108f611e8092870f168c50785ae847b2aa4010838707521cfc15e869b03be209c080863904790ea639f93a4870f0af41c343a79cca34e21c3ce37070e077c413838f94260e260008a92870f1e1c39f859f123a24541c2879b06b20d3c5598abf148a009c2ca903b0202183a1c2c42f1672013c2f087e087072edc62083d11aa901fe03f8e16804300ec30e4003800600821bfc003108d0dde001862886eb000c315436b8006112a1b0c00309ad0d7e00195568693000c33743478006102a1a2c00315cd0d0600192188677000c5e443398006309a19ac0031a590c7e001856e8627000ca4b430d800620b2184c0031a150c1e00191da85e7000cb1c42f180061c8a174c0032c210b9600195e685bf000cabe42db800653b216bc00325e50ade0018ce68563000c9cc42ab8006529a154c00310050a8e00193fc8543000ca0f4295800641d2143c00329010a0e00190fc84eb000c73642738006532a134c0031ef5096e00186ba849b000c34f423f80062b42116c003151d08ae0018a58844b000c57141f580062c920f2c003163d074e0018b0c8387000c59641b980062bca0d2c0030f41068e0018b16833f000c3cc419d800629d20ccc0031579065e0c08b188263000c58b8e7f160902961ef80a526c904be4128b4d1b76284c2e38cc6824b35445a6403b80762a7a080c635034500f62cf82bd024900ee0088aa1007614c401e89a714f21c444128a130126307c7758e7f2ce900f6049813102022aa4388882514261ac44eb8c1f02a628445ee8a1913ce00ec01e8ead27ae095201ec711007904060808a8502621c4400888251426307c049812f0bfa0caa097ca8515221c4435888251426275c60f815314222f7450c89e704aa18fca888b4c824b0c843648339002a0f840e683ea8203049401d8011025e29e455087110cee14c40498845100a000455c871102010496008812f15421c4409280931dd621149e88a24824b04bc01d801114f204942078eeb15421c440cb89e3142650c42c081990cb615dc2228c710f46220c961926883332a644228197142650c42c689a70a4a2a4c35882c706b223ac4cb8a29147e536c42b419793ae54d2092c12f081e04bc01d801114f2049450995fc824b000c53a888f1542275c6d0876b0939040635888251426307c5e989d70efa372ca578c4510a23edc0cb81070f1e2582016c711104a28445ee8a1913ce48845098be90d62275c60f8153143a232c01681250742324c5bb8360805b1c4435887c12442095401683671272040464641538f12214412786d482a31c444128a1117ba28644f38a1302960d7472b414b983e422c38886b10f822fa49fc8f5d224d) (ReplayFast.packedGroup 6 0x284c412933f0e3200e411540a580ba00840d9802b0bc200640528a8914f629fc28f80af27a229f4a088c8d0dc228a43788fb2815f00840d98a7f0a3e29ec2f086b901ea1c6452e94d5015d03d64128dbb191a2864508835d13ce2f743e188cc814b157c01081b30cee2a4c163815700020d646e787e1146a32345148a23145a253c0ad81d90c920114323803715ba2b2ca3a82b30dc21d7407a4037800228d43e1803711c5011604e8593014900de4c588f906b20b1c01b8599008a0acc35e81c682b700840d98aa106b20b1c38c803928122a5a01cc8c10642297a015c05d004206cc01c815b152200ac53d415b837a00e402e802103660064105815b0e5208a40dc8273071a0892105c1c3157e2b9457a80012ca9056e2df809d004206cc39e85190cee07240ad819883934f4416d41bd8072017401081b300324ac40c98a91150254448aa8a4083271ca40c981c3035b2afc52d90bb15c9064e394836f00e20b1c0ab81e5037208ac11282950c86016c35c89ad037a23ac94f844906ae0d544dd82c51eb901c65228aaf2252455201cc05d004206cc28c80190b4a015c0388a91045a29ec53f8a7d27a217b41ce9291007214f2052c00112ce0b1c5608a49073a0292038caa90042017402b85a500322a4c038815b858e06cc28c81e5047e09cc112834d0a3e03f41e781490d4e18bc5e040fd92d2259462888eb17ba20943788de280e3017400c802100ae2a4c16381b327a200045098a35104a01c43178f1310de2b2c56086f1056501c602b85a50a321a9c0a4800112ce19541e78a9480af169428c88a722d61a940b58b730f360ad447940198032187201cc62f2515006634d81c900ba008400c81c315222afc0008a1304162bd477f90cb14b6015c572401983920174010801914f6031c040802b950229fc2c290cb142628445f78c1f197a2f7411683db150229fc1e28b8f1f1e07848fa81131eba3e5a00cc1c900ba00843ed802b041601c411f81b9033209cc00c834d01fa3c4c6f18e4f058e312401c941b079e139c8b6890b02b608ac2c688271426250c2938e2b0dbe064a0adc1b90cee027402b815b044a0aa416a4071841601740e4802b00424f441c493d10042020439488271426000413c40579172181c2da80570aae3eec816807103590e2604e87270cee146404082db84f200044b38a13146a209c404839d28360f3c6f187bf18920a6462e87a3236a2e3213ccaad155e0e24555420b80ba031c0e4402b8126031c01083d304160f4c06380210d862fbc60f88e100020e9c487941d155e390c73285852196007c0938a1112f200ac3df8bdd10e221bc13c862f22b60b6c5224389971e161486583839d66284c5088c510ef6307c7c785651c0d0d3e41290cb0e32299a16dcf51174610b435f876883931a6c55481c90c3908a64138a1d119628445ee8a13183e2fbc9e88eb3071229fc5448a7d14f62a041e281e123ba0e741a741c98392040402e80210fb6146439e822905b608b411f82250372066413990cb069a0fba16dd3d105b629fc5448a7d14f62a041e2839d0b0a432c6498eb3142228745ee88cb0f860d3e8e5812685b74f440108a930002259c5098a35104e16043948809073a3c4c6f183cd0c5e1e8c14c826f26b108a633b8021069e08b40f282250626066415482c7052a1ae4a3188e71336250450889f31f8e20a438c819d1a7e1dac3cd87630ec2183411492b105b612ac23d434f8042082c5f78c1f071229fc5448a7b15020f14865858503c228445ee8cbd23ea1f0c1ed81128417229c28c8a13146a209c394915b256218bc306860910de1e6c3d189528393024c02e85a50a32072432893d104162a2453e8a7b073a41f4370896d06131784945420b83924f4402e855f0cee2a4c32a820b15410a3638c8a5e84bf2aac55b82a514c1082e0008a3512ce1f0c54a91bb21c1072602e81110041058655b82f714c10446453865105a20444306879a82af00045fd4111914e194416888f305761822080c05d01b706cc01040c39aaa2bb205cc79b02224b4202ec61d153a040405c80210186082c02e81c90385017631a8157045a08fc1128fe70b1e0a342f18a131422286c123805d00aa255c5ee89cf1cee35a47f480db120a441a0abc6350bce058412f882702ae34dc50988c517b229fa0b0c5e703be209c50982d9183e4d3c69181611501030e08080b904160e0c1a781c30612030c548434f8172040410580930706209c509869b183e50441a785f7074d0ab61568a1287d7391469c85f1109d0f7e2f6851f0403209c1008bfc82032a74080809287a702040104101877e02e4010820b02020a240abc82714260b645f78ae502ae2a42080c69b02010e0e34b8cdf03750406080944485b3179c6288635048e12c42ed41018172082c55480210512209c15e872702021a6c0fb42898d2e097e49581ba8417008404080b883ef209c1c78a788173187410581f70172070c58781c986122a4406e80c39a6e2b4a05cc1f70186082c0e480b9160e2a140e98ac714d60d8c1528719191a284c50c8a110c02307c4f38bdd07f24f1205cc20b018607dc0e48e7d0126163c05c8a92839329fc1128ad915ba2b040e48a6506c60a9438c8a11191a2f7433c8c4083ef030c10587db077e097c5908ae503862c3c1848a9114ee03747f38719299e))) (q (q (ReplayFast.packedGroup 6 0x269c0108097152602dc0578a9c816f2b7480b8b06815f0d642f390170606323204bc8910e7e0af41908afd016e1e6c0b3864b07c1016e2f685e88093055c1438aad148a147c6c440198c620122000caa90c3a016c1988101000200640498a9700c217b439480970c3a1ca41b780af104e190c5088bdd197a30fc8fa91111f0632d2030c09d106a01760ed8a9680b70404000801900b61ca402e80c900c1017602e824c81931ca4a6a836f104e02bc5098a110c86307c0428751237a024a02dc0190002040404e861d012620d40ed805b14fd02be1b7869903722a045258ad5012317b46c44085874e29fa030c1c3035a2a4202eca930d1a1a0c85d86928003000402e80610cba428a030c3010041016e0ab882700b62ab2000c0010c3901562c3886e806f1ae45098a11183e23845ee884f0ec2171c6204001800200dc00c805d00421b0c0d9836f00aa2a441168a8914fa29fc54085ed0c862e3c1c685851bd633241cf83a1015d01560d9805503862b4c57a809115c901560d9836f00c2079411f81b905520894321838d17860dac02a839f0742111c37988e3010a42da048c585008901860d9809100c217b49f08d36812320241ef8ac080b7030450940458bda34da000c001006e006402e802103660114544883300b501160498a7900ba00840d9873d0a32000401b801901920d8c0228833152e17b428f8c8d1b1203f2022c1b30e7a146402280f5152d01162d2865d02c6024400a86a700060112064c5a50cba0c7c560851f1b12291c0b180910d4e15f40018045002a11a453186e50e3202963b58dba808b17d483880c880030004554400782562d6425b84ad120a175a000ca7900ba00840d9803700020064022805b000e024c02e802103662a5c2f6851f014a362441280fd8e3228fa02dc1e515ba2b2c52985ed0b2634da003c1dd03661b0c07e823f044a08ac6c3851f0b26016c35c8a13143228446c48a0317de279c5ee85eb05920b2c2a591dd1296531400391ab08121bf207ec06101eb17b428f8d89148501860d98a96808b2a84049802100ba006401b8045013a06cc000867700c202941468824814b17b41988a131432284460f89e717ba348c17b8a6280c32b0453283630e320a946468a13142228742f8894317ba232c8ee94c500c204aa022c1b303ba370c2228457006a09b45508093152e147c54a949d1452288c35c89e511d62f7437e82c9129653148d540379552000400c805d004201141168a89014a00da060cbef07ea43ca022c0450125015670490ca805700e4015404580ba00840d980010032015401c8045014b017401c8021075a229c19880a5069e284c60f91bd0ed623fa052c1b3077e086202ac1b3005600dc022cadd014a2bb201bc02b0366229c1df8331152e17b401b834f142628645088c1f13ce2f748de876b11da458417b8a66806f229c18e8d3f057a36b41b9876b0f361e8c0f1862c80571cf445380570056011400b88c1006e0dcc1f4954c808b015c2d281b30e7a146445384870bea115c1ba8035056a030201bc8a722b605b41ee8b728057015c2d281b3114e0c7415e8dad06ea05acb3980c080031874015801900ba008407a80371642070c5488abf060a2b4c9e880011426209c152858114ee06cc572871d041617b40b18091002a180c3f04037806e08b454980f5047e0d34163827303ca00ac018801900ba00840d982250a3e42b40d480fd045619742d283cd079e058c04880550e32067400a83b701923a1c0a34037952603d400c805d006e29f401081b314fe17b483e86e0806f2a4c07a802b023e006402e8001146a055c9e88677004206cc0228149006e157c3218f13101105260008a35058e4f4456e8acb28ea17b41598de30eba0c2a01bc001146a055c16387c3129623644da85990bda43dc3f08a29006e28b207ac02b0032017401080f503862a4455f830500020d6450981c3164200c428c81b300722b9457a85ed0b0a268c4148a5b0e3216fc3338a7681eb00ac00c805d01ea08b45448a7b01b629fc0a48a810073059445385190071052628f85ed0b0a2e3c865838d1786284c43c8c1a81eb00ac02e8019004205240d9815b114e059428c80390e7a064c2f080f48327229c0b2851900724ac40c941a98372146416390ad071a08ac0e585bf0cce06720adc15702ca229c28c8039106905260b288a70332036c556851900722abc052c585055a432a01cc65d1c2900ae30e802b0bc2006402e80210a321cf40d98039014a08b407ac199058e070c0dc8643055208940f281930b7e1ae40f840a58032017401081b300720dbc01585e10d8602945488a8914f62a0453f8643171e0e342c28deb19920e8c1d280af9786111c25340a58072017401081b3041600e402e802103661cf428c802b0bc2006433b80a504522a4c02281c8814b06cc39e88a70326456c31785c50a2213ec3b58dad109e288c5ee8c4110e607ec0e58ab68073017401081b3003200e459081c315222afc1828ae506b21ae4159403980ba169401081b30e7a00ac00c80a5045a07940cc8225058e147c01c823f04e60d3407e83cf079a42b40a482990456015438c819d1b86005422b84530bea00d41ba811907ce07340d495f680ab147c1638825091a284c50880551e8a3e045ee86bd116e45b201cc1b3044a147c16381e51e3e) (ReplayFast.packedGroup 6 0xf454f80010e222c845838a53010a165431140d9953e20945098c1f01b2481458740d982a22a8206bc00109320336307833e815f007c58c8b050fc602462f388ae810b05445838a530b2a0b6202dc277000101164128c8d1426286450885e70be6279c5ee8b07161e052c582403b9426307c1a8402986be2adc55f8ab50fb600b200fc2d30003000430e400ba7ea049a000ca790126002c014800100b6021401d8045003e2074048401f803e3042022c03b010a002c01480450123284cb2d40458076021441a803b010a02440058c1f005235f44138a1118a2043c54b403b808a021400580290076100c05740ada7ea0332048c05b06c6002c014800115be2bbc23f90cb03fe0e0a042c00b005200ec04080458c3a024c5508a7900b6011406b405b80162a52022c3bd260d007e56f847f008900469fa8a94801718740058093003e004405680e1108a29e44d380010266050c02d8085142603641e140858002307c1dd808480b71ca4413805b14260d640428091148902b6049800b14f22aa406b80e1015a007c0088143000219dc04083c31426307c6be8a9914be20d454b8721299e0392056ca79155205340a1801f01c2004406b81dd0cee0efc0408729104e284c5088a1b183e2f744808d7d152e036c864890f121a23440ae80ad1485053600f801101b203820a1c00b003e004420180e08267007c040801081c3038404941039cfe46f456c40e18016007c00880e1104e020414440e1803e038400840f5a1022d6484d8b7881c300045098c1f003e2a740409577152d03367bc806d125d007e00f8092816f068c0f28715016e35642b185611b1d02de50c8a1113ce2f74172856710dd007e0058a791542007c05b884501c20cc406b8677077e2aa45a88a13183e3aac6be871500da2d445088bdd143227f406640e18d3602da048c51f0121033669c895d0199036e6be90c9121e2de205bc0b714f1033638a87ad17c22d34324814c818327fc5a88a6e816f035c550838f16a1028632688e480c3004c148401f81262a7453c8061003e0efc06b80a1134e03341df801f00c202844d385e701ae579405b40a181ae2aa473e80a11541018654e80d700c2269c53c801f019a035c03089a70bce007caf28e0e80c329e454e8aa9003e57941df8061066203044138a13183e3ab406b8d7d1542036c5f040df993244347a08500819b294c3b78346814303343d68eb9019a00041c592770f5a2f845098a19169a307c4fe89e70c7e18f46be8ead07ca028206dc82714222f748408a1913ce27f438a87ad19b60f9475c863f01432de465a897d01bd007e0498a9d077e0274050801f134e1d6c2f380d708de02843ad83bf013a007c4d385e701ae02de1c58e0c803f39f45548a9d14f21d6c06b8aa10f5a3ae43ad8001071649dc3d68be1142628645088a1b169a307c4fe89e717ba273c31f863d1d5a35f41f280db13d6007c13e80b681b718f431f867f23f632d205bc98108f102860498a9d0142269c00580b701b6346441340db8016030205bc0a1134e002c01d809d0002036c0ed80b681b7077c2c7894915bd028604983bf00c20cc40008aa9001600ec0ee80db20261f545428a8915163ae45a6882501822f845408a13143228445f78c1f13fa2f741f280a109fe19ec070884f1a6a004c210931b0206153c53f40db953a0efc554800b0182209c06d80f502472a5c2068a9881eb002c4b5803a81b7002c06088271426307c7568a1b139e28445ee803b013a0efc0008745002a16b40098133152e17dc69a824706d2035c86489eb1e6609b4348803509fe3a9a06bc0011545030601d80010b1e02de0098a9680c3024c00581f70002002c01d80130685012655a93dd1565000600580008087307c84c90af04a90006000861c80431f14447833d0a32010c64e94d28003024c010800114f2269c024836f00c21ca405b40618002269c010804900c1016e5fd8c1f21ee0212010c0210125012606d805a8043000402d80490e86000402d888f108a01249e8865b14f2269c01094d501b61cf41688cfb0bc2000c0b482e10322032202dc0490002016c04981df104e284c60f8123134d016e049805b0092000453c89a7028606ec4138a1301ae030407a41598bce2b620abc01702931cf42cf84ed087e247408c84890a2a0dda0a1c0490042000453c859f152a0d8c0ac838480b7024c0248a79015e016c010412382462a5202dc73d00b503d656c85e71a6d035e56083d707bd03263cd82e6815f2a544db83431a6d016e21f83868093187404980af0002224401080490f8a035c47486610f3605ac02d832d0c964cb202dc6612622050a024c0af0092000453c89a7019203d40808aa106de2a5c521805b14bd050e0b688910a3216fc9588c89231e12a4200410182da224428c85bf2562456c644918f0cbe02ac93485dc81eb02bc20780008193036c057c093009202bc00089a714f20dbc0ef80b7952e17b410040af815e00040248062815f1e1c01040498c3a0f4400080210092025e4d3851900ae4df45d9816b06e900e632d93610b0215dc01c909080930f44000886b14f2341444889a7004241a4024822503a6079428f85e30b1e1ae45f8953d185e0674210822b0e7e0af419086e519fe1e340a14049800229e442283d1134e025c0dd8048812f000453c884507a2)) (q (ReplayFast.packedGroup 6 0x486022802902422f842038c8b1dae3e8420241218302087c56640db81b62aa2072c39b238d036e5508001008a195406d802901ca2f9450888270e523e841a78a9681cb011432a81210cee036c2af8651024a1c645f28a2312ca284402288270caa00a42d28519026605441a980e5124505460008ac114c6164c1028a46826700045558aad14c2361c1028a44824b01144128a191422279c5ee81d90d7235545db87c10631048606d804502422afc5698b0f06762b949a38fe68243011406d8121024a1c640998a6514c6298453583530b1e17dc69a41338002011432a8121005208140dd8be6824b0114092812081b700a40c38aa9008a036c09041258caa322a090cab7159651d427c8b0681b7011406d81df104e28445ee87b728a5036e01480db0e1a4e92022c045012502de5908b2716a2284c4708c1f0e2a4c8c49e884f10a2566c76c86b9066e172485c4045955205340008029008a02dc0908125114e02c439488271426284460f8bdd1e6a2a5c3d191bd0ed60bfa092c1b3005104861df81328233209c6288124816f02dc00080291c76043e1468aa0816f00040228a93104a284405b8a99114e2f745098c1f005206cc0588519152e1ca40878b8f1f1e04643d188ed064a1dac3cd82b51b7605ac306922f03060b8a08cc87107b63d7205bc0450546209202bc4d1053a156a022c001152600a4022870d016e015c9d280b102aa048202bc001016e011438680291c764e94058801702a2169402b85190bea12240ab83750dc60464a4a4151800205441178826816f011405b96028243209c0908715052104463f58a70816f0004022870d152600a408893a5045e209c5098a111436307c5ee89cf152e043c54e90af0bee214c7f48e4306b634e443c93fe808b2a4c41280b7008a05566cb8aa2808b000405b8045104a284c60f80291c7605440aa8017152e46f43b58157914e1cf42d2851911e60bfc0f7848682ab4ea40004151800231441df822f024902de05b814d9542060455140b7816e044401440b7800201144128a93016e08bc54b8a13183e2a741749007154504b60588000816f2a84000804500522a4c1178825016238ec00b873d14222f7450c89e70f8604b405b80f3153a42bc92683a916b104b639e843d0a2a0a5a05bc0012af6009a022c001104a00a406d80b70b3a1c2c8a38025000210fc48e804509d902de5088bdd025a000401480b71c76055a092ca9d0123007c04840db814a00a205bc001062e168c34e40a5800210fc48e84ed019a01164f885e1014900a601480db03ca06640e181a3047e1c444128a1117ba0112014c0db0346079438886b1005206e40e18199016e0c4c154882914262864508806b92de2f7465e89e90e22279c16791f500d502de06d81a303ca1c4401481b9038620945088bdd016e0a548b040b7800200a406d81a303ca1c444128a1103862f743588a1913ce1f040a681990f8606e405088e30c0e22ac115858d024a0d040fa86dd016e457c4f49392824b181c0f28711114e0a54092414d83862f7412d414b86b6215206dca9f15522a8406d8151152504ce00f81df104e28446288bdd04660b0c4368a9d0bce176a06dcaa1026619dc388882514262fa406d8a92828700042d8832882672a8401481df104e28445ee87b707ed043e3009096807b000418a865105a234fc44b860880532a7c049803d00522c8455f8ad30e220d4c238402980522a82072c309079d00a6049803d152619540148711152e04cc54a403d953e00f433b802901ca043c550412180022b742c980b114a5043e01e8711104a284c5f481210cee1c444128a1317d2043a090c01f13ae1ac43888c1f02a60efc0148aad1dd636eca398850810b007c87b812121e500f60008029045e2a7c4138a13183e00a49af8aa1104e28445ee8a1913ce284c60f89d700521ac43888153007a0212072cb2101ca2b92099c353104a37f45098a11143a324c2ff8c1f17ba232c8458f131bc646ec81183cc821f054406dceeb01b5014e2c9851f0bda43cc4f480530b75039655f8eeb0d621c444128a1313ae07146dd85ed01b71c444128a1313ae1ac460f8153142236ec428930f06ba25842138d390a722492042c8251426307c1438d26805300a40494045852a378a014caa9010a4c844128a1313ae00a4072804501b6043a072c08526422094014813301b60392099ca1313ae01169908044821f4c8450989d714222f7450c89e7156e298455a8aab17d251ac4cc812a81cb0efc5088bdd1432279c0b04085810a024a070c0010362069c47d82ae81af000415e83150b3a4b341478cab0a2e18542b4821302ca1ffca26917b04290216b0d80290b3a021459080d7163103666e5877d0bc219ca042c0290b3a036404280db9542054454f40d9956e2ad438880d7904a284c60f80d7028a155206bc711104a284c4eb84211dd64c3a042c0010052167438586070ca222ac0428ef10a32033435384991a9605ba042c8251426275c022c59d0c0e010e2aa8421290900a6049802915262aa499095fd142628445ee8a1913ce2a7c5508c1f211600f60218a9c8053077401e802906a6035c022808481af00041048a9f0e222c841a98b0714a6140c825408580020d4c1df86550abe20946fe8a130bc2307c9c591d50972055201eca93152a035c06c870d1de2) (ReplayFast.packedGroup 6 0x29bc2c9876f2166490a024c8251426307c8e08a96808b01dc0018029134e3bc402288251426307c50685ed063e2ab456d872515bd01161df80031de201dc0248029134e04b404f806d008a20945098a1914222fbc60f8cbd2126036407f8b1114a6014c56e40ff983e424c07f85ed1b962a7a07fc72915b603fc52440d99de220945098c1f1126269c2d29381065617842f6854515ba13fc48d4077809203642d880770e1a339203bc0290006269c4128aa315262a8450988e1183e52a43d28cad1b661ae476c835d0b9201da07fc9e713fa1df46e590cf241a17cc69c88df0c8a2a6206ccaa1000601247788825013e16c450989d701b22a7a022c0031de200a44d3806d104a284c4eb8c1f156e2ad493f86b11b9621442f98044813f000c5514097904a3084a274049812601240018029134e025c0dd88271426307c0818b33183e269c7498aa2812f2a7404b80d5013e284a06ac825104e1c349d281de813f000401489a70bce000c60f89571cfe2f543b58253127622f40ef8827142232f45498aa30f062a6429286312722326407f85d11542104435e80d4812f00a40018ef1104a284c54e8c1f134e179c19540498126000c0968049013e00a44d38125012e49dc5098c1f153a179c8c54125800201cc2dc842e822b092456f4049813e000c01489a72bfa284c60f812d141a01242f38b09158e1c9458240e5937e2c2204fc001000600a44d3804b04123e847788a93104a284c60f8a0d0bda045201cc0010636223c28c874b0b7e370c00a942909121064ae880ab2a425452001c003012500662f693471b0d000e0148019013e00e43a180030366269c3948125104d00e60148019013e052c01c870d00064e94072828d012d052e01489a703be2a544138a13183e2a742f38923152503969d281bb104e284c5f78c1f18121dac0a5409f8002000c01c8fa1021d025e01489a7160e2b748628348807300a400c80970072027c00189a703662a4c54b85ed1bfa2a5204fc029134e077c4128a131432284450e8c1f13ce32f44658349013e05540ab866b1bfa0d4c2f385f301ca2ba472284170c82237a0abc8251426307c5638ac307c61ae41f84155904a284c60f8aab15662abc33583e30d7203fa01cc097003200a43a180970032000c01489a7104a284c60f80390691027e52785e7055500e64128a1913ce284c4ab8c1f17de1b0c4d3873d274a06ec604876b0072052c0aa81150bda147c2a4889921ee53246fe854704a6298c25b83a9275a027c46a4155904a284c60f8c091432279c5558ab314c20a1c55691f1118a0f8c3bd93ad16f2027a0a5c001134e087421091d7152d0456560894715b1025e0008019000600a439e8fa1012e06cc08a8029134e20d441481259426307c1868f98822b16fc28c888f134e196c2a28cfb111204541ba4097803200a44d388251426307c54e830d17a9006600080031c76043c55080010052006409680031c76269c0d9809706de1ca44148a13143228445f78c1f13ce32f45498a430d723c7c54c82cd059e2f143228a9714be17b485593ad00b2237c2118e45029500e61248a48803304b401c81df153a20a401489a700322a62080c019149500e600080031c76005c01489a7029206ec4148a13183e00e43b581028073000439e957b26fa009c71d89a70dca1b9c21a81af03ae1284034823b22862cc401a8ef90f96115c28784fc8007586c01c8eeb00062adc56593691049000e014803902023bac09280030e8600a44d387291052284c60f81548007201409280290072040477589a7183e000c0aaca9902aa1ee45564003911e196ca72865b111e269c28c82d119f6000c688816304cd05566dd812ba3aa0c7a092c1252bfa284c60f8039024a3baca808001183e275c7758ab51756350c0c8834b0e2d04960148eeb007204044478519285202ac6de917e824314ec000410180023bac01489a700e24c840808711156e2b2c58383531d66163c2ca8add02e6294a080c001156a2c1456483531d66163c3f1817315b501c677588251b76284c2f38c1f158e0d445594039954200e49908029081e01c43888121160a496456d4039954201c40148125025620a401c81010e5104ae0148071024a04ac4d38a131422275c5f78a9f02aa2a4c5218a9714be26640294155820200a2095c40f00510496000807100523bac4d380db045e20a206dc0db1425048677589a701b7307c081407180e22a8205bca450b1a2aba054c0010b020af444884990ad21d2cac040438152010a038c0291dd601c4afe8e81142617844eb8a9f261e1084054855480e357b400082bd062a00a44488eeb134e20946dd8a130bc2179c60f885106963a3c1fe8137075e2a7414d80ab01521a92022c01f156a054c1b640298126036c0228029016e2afa014c001008a036c0148071156e2c6c6cb882701823e84009815080e30004090804595522a84022865501b601c454a8a9306a62f945118f9880e300040228655005204ac038912b104a209c3868be50b02288c8ea89230ed6178421c96471f9101c6000812b01b600a4092873f1eee4e94038412b808a2a52092c0db008a44a412f8a61143200dc38c89e70ef61de49d6812a81b7011406d812516422c9c5a88a13183e0a0a0a8cadd0267164c529412581b601140928ab72ab62b2a092c00101b6)))) (q (q (q (ReplayFast.packedGroup 6 0x209c5098c1f142200640198a92803b000400c8003025a0024023882714262fbc60f8045003a147c2f6832b097e151a00ecae5003a2ab2022c001001204b400c8003008a1cac13d8de90dce10f421a81b7035e009c03480e7009a086c04c802f1e0e0ee2022c0010006011c00c88271422284c60f8045152600cc55440458002000c02380c7008901461ad8107104e28445ee8a1311c21e9c64a8df306660b02010c32b289e2a4c9ec82a101a24352004c37f0002000c0408eeb025a006400480210b62181c38581430aaa022c028842114620a4a028c001062a1ce40e78f2080434f1c0104009800202042cf8009019a0ca424c85e1006b07cc6dd403397ba2a640508aa3187a083c54b4021904a284c60f8aa9154656ec6dd8851020e2a4c4128a1117ba284c60f8a9921261dfc05080f5153900766cb8ade8033000c39880190a3202ec00e87c5111e008464e8051102602ac2268263076a04dc6889394803b000405d80190a32000c00e815500661dac0658047002e0cbc4138eb314260d2c60f884f019e00d409d40cf80021cc43cd81851f25032e019876b0006007405d8cdf019620d44138a131422307c5ee8133109d032e00080190a3202ec00e80030066337c2df876b02be1e6c43b816900de09bc306862f01963acc1a5811d23be039a065c80902b64a4c554403386fe00ca01acc1f1dd62a4c09594be8067000405d8003003a00cc023882714222f740aa832f002e006428c8731018e00d4554937d00f60614ab38ee1004e1824073862f04b2177a019c0030176055400e86550e62337c01980cf00f755ec00040359dd60572019c001003216fc0018cdf0176055400e85190e6205849be8dd91f7621dc0138421035e00d41b780330bc220d44138a1317de307c2a38853280a2ab2019c00102d254243538033057e203c5cd92ab00f6032c175811c806700cc01785c4806b09bc32b8653173659b401a41618caa033e0af80cf297e28a45118aa918a22f74888839482bf3bac41a815d904e3acc5098c1f109e048c20d415ba8462ab20aac001003a02ec00c80030e6205543b58157008e0c347594157800214642df8fa106360054ae88489099a06920aac001003a02ec00c80032ca63bac04d8047104e284c60f94bf027604fe18f85ed2c2904ee00080bb000600740238019018e048c554409b8002146439885bf063600546e1939d027611540aa95092079007600180190176026c1bf801c823f1464398814b101e1e8c5cd8163027e055c2f0811e82af00042d881430d4e06ac3178157245904fe00081630b6223ec14f86a7004e18bc09f827102af0d2c73d8aa88297000403995252691007600085190e6216c4303870b028622ac2aa808b03560cbc00e843b0e2e467432b826129c5026e00080030032146439885b12452020405d853b02fe3bac0a5809b1e6a1e8c05b88fb03620ae4407825d25fa46a400740b78e6237fc0a1409b8176000c3988a37146a314460f8827016e475404d415597364d0401a414b8002146439885b10a76181c00e870b0286195c070808b039e2e6c0c782b904ba0c9a099c31f0bda2b94556934315a9048e7598107104e284c5088bdd11c2307c09191d506b62b0c56080a10a3a044c7c187bf07b1048e5ee8aab155a2abc1cc8ab4819f0c7c2f680cf15c9047e3168aa8820716c428c917f19521abc0af85c48177006428c8003114e040c3e280ba820700040018019016246244538077008e14644138a131422307c5ee810304f6005c0c2811f0ed6213c2f0888b00021cc4abd937d004e05ac45388fd0d562e6c01a82b50649047e00087312af64df40138ba71f2605ac45382ff223a3eec3d181af05de01ec08e8f350c11040e0008003003202c44538077008e209c5098c1f14222f748c483bf1dd60cac75985e1020e0d2c041801702060d6c091811f11fa17b42f88d3915ca13a479a41238e622e6c88e8e6304d20ad415d8027006a133498a4103803e2ab45578a61156a2e3c62c819b06d9020e0008dad124248d203bc0010106130c69f40198002000c00c89a700ee040c0ef80ff0ed60754775410380021f144d38cdf1f56011c06cceeb01fd01de03b8019134e000c0408eeb009228a4628882720d2077a03bc019134e000c83481df00ee036407fc0db104d03663b58eeb00360a1203bc0010032000c0588d0700c501263358e7f158d00660018019009201dc0ef8827142628445f78c1f17ba30243b580d91bb210849e580eb1dc103660ef88271426030660f92d880ef012400c800319be0bc2024c0190caa000c040804903be209c5098a11183e2f7403b8eeb23aa2b4c6a6887280ef2afca0b8ee08093341c001401980020efc00c822f0092209c5548123153901260008019000608bc398845b008a3eac13d845f26fa1c2427a8ce3174e1bfc3f887f50485011641380299426307c10840198002000c0408d070162077c4138a1b14222f745498a43139e284c60f87db15522a7454f80eb21160fdc95b90991f061ef46b74003812600a44d3800300ee01240228019152e17b48c58a2918a2209c5a8813280332ae45668adf0032295204fcadf08fe2f62022c001008a3e84001804900ee00a44d38aa30182014e5098c1f152e17b48c540498002027c014800300ee011409689a700921c543ef872114a6) (ReplayFast.packedGroup 6 0x1ecc282400d8002000c010812101260024551803b01c62a7c3be82fd00aa00345148c51272e466a006c001109e21442f0834b028653d4006820680ab000409082510c2a1262010c001007609ec01081df00122aa48c38a1117ba03c2010c001007600245548093017a08bc8c38a131422307c4708bdd004100ee0048117006300043a281be8013000c018800900762d0431380518e66055c04d403b80622aa4004800100062d0404986270af608247d080eb1dc2030451a40318002000c0508031001200ec049800100a23bac0418d3f1b5a0d2c5d384cf0f462e6c42888fd198a3cd201dc00100120144018800305fa02c45548093153a00ec0018a9d01262a5c2fb8a9f03be1f6c775832b145228b44cf89cf1526290c35980a3250e2a6201dc00100760af4028873309863bac24c80010a2a10ec40787a3140e183c02b40318002000c0508009231200c201ec7c70a16203a018c00100122aa4683822f0002000c54b845b0126014454f82fd00760af4399803110ea00f40a092af026a3ba41c08ca10f4602d41a5843116ae374c515848b0fc900c6652862f08b61ccc7758031007a199402a87a3202100f65cd910480633bac01887c70a1e198c774880f252a09a402780ee807700040e7919480130004001803d1682189c32a8aa9001200ec10288352c3e2a4c5508a99153e509c5098a1914221ac4035403b8002189c33a8b408013000400180930c4e2d0417e80d10b5200ec39f81b51bc255ec16e82fb17421dac1a582d702d2002473d403b800603445a086270126048406b80e72c3e00ec54940e7800603445a086270242035c5658ac91ab228445ee90de81af189c5a0808f8002370c3a5808e81a3024c06880d70002000c31382051681035e1a1830d15422a7c17987111845034600080030c4e05cc5a040cf9582164c52340cd94a20c3c56440ab8b962b4a044c5b7000100f60498001000602840008e3b057a00f404488a700060bf40968aa915ae14643a580ab019a1ca4b0f40cd800216c40f58d3e8157284c5088c1f17ba21441a580aa807b0004001803d0141032e53b831114b502ae4098df907f900f6000808900060bf471d803d155202ac54b80bb8bda229c6d68d3f1dd61e8c02a862d0c5e0e5c43e82d08157000415e88a70b3a1c2c07080d7042a50e46318165120e126201ec089114e00f2044c00100060284000808903be02aa025c04b0001022600080030142000404480ab952638ec05880010c462aa45098a191422279c5ee8a9d183e42648578aa1153e49341ea40a390360b3c1668dc51e46151c0518427125a03ea044c00100060224050c0b11dd90226000822f0b02000c00082bd05fa1d2c5548499019a145421d856910fe203c04485590f461784103834b08c236fa04cc27b000101e628f858f0c6a178c84f882680ef229c03b40038006024a031c063000101c609f884e80c701cc8ef902c80a71474093405180021c9c0df40438002130c00d401d83be095a00ccae505b22b62005c5ed02b1002631792d08007000c00c8009003a020400589a70086014402983c280a30004001801d0016269c04080092ca63e843b587471d66209c1a58a13152a20ec5f78c1f23aa013c8798aac80870004001801d0016269c0408019001224ac3a38053104d002e001801d01020064004806300e20f0c5098a11183e2f748c581330006007404080190012018c03883c31426307c8c5800b109a23c2005c063000600740408019001201c41e18a1117ba284c60f918b05060c8c300800b10a253c4021805080e3000400e80190012000cb298fa10caa1dac3a388271426284460f8bdd050637cca78406386fe000c00e800900321cac22d8ffd1f5613ec3d18081018e2aa43a48bd11ab9002e001801d0102006455f8ab902b6002a00ec0190012000c03c89a7003a01c40f9882f00c617b404c8c21141901c600c8009061a025a031c0010af6011c031401d80020064004801d03e62a7c412809714260d2c4eb91c503221c5a00ec00100e23bac00180790032002439c8675003a09ac2d88a13183e238450694f10bc20ca40e781a71bfe063c3d18221173a2a7a038c079134e002400c8003226e09040f9807080f300640048eeb00f2028404c8a131422307c5ee8a0d0506010c09981228143000400c800900f2028433a81f3153e209404b8a130696275ca8b922c814309ac5098a11183e2f741f6828280f3002400c80ab014207a496c8aa900f2288a050c0a1155102ae7758003018e2aa40508a971a5e2a72050ceeb001219540018e170c5e0c3473d4099904e209423f882f169e1614575400b80122aac5568aaf283a479c0054043901247540ad40098002010c00180190012020413d80b10e8e269c4138a131432284460f89fd197a02641b794a91d66213c2f985ed0be22ab456f8a4915aa29941ad864507d61c845bc810481330004058874704f61cac04089a708b63eac10d87090dfe1dac68780fe8087000400180090162010c02389a7104e284c60f888b0655018e4d38eeb1fde03fa021c0190012018c0f988251426275c60f832b0bc2010a031c001001202c400e8045941600ce0128498803b000c12080628013000400e876b0032000c004819f05be09ec05880471d660d2c022821b00662aa2022c8ad000100ce0008003008e)) (q (ReplayFast.packedGroup 6 0x12b445f400d825a0274026800d021e2d0454b803f00361c0c5998032821f0034026812d134e2aa45a0810f104a0d0c07a410f801a043a07aca1117ba284c60f812d00362a5454e8aa3152e0bcc12391e727ea47c407a400d82560032026c125001b0134006804d0036269c15b82b10bee163c39d404d80364e04026403f9fce163c0e8401f803e00fa09dc01f031100066588000826f48b400040bf817e000209ad083000104ce11c800082573e84000412986520002062c0c50001049e8e1800082473c0c000411f9f260002059c0b3000101a60348000801f003c000411d8e160002082c9bd0001011e023800081f7130c00040f1aca60002077c747000103b624c800081d7315400040e98f9e0002073c01f2781038eae5800081bb007c1b640dba8e2000206cc01f2635035e8d0800081a3468c00040c1803e237205eceef000102d673780008163379400040ab9942000203ac075000101ce039800081530bb400040a785f20002051c2f5000102861bc800081370dec000409986e2000204ac1b70001023e0d58000811b06d40004089834e0002043c3150001020e18d800080f3222c740401b8006211400d406f800204b40b9404d800201cc09680891f6a2d042f08e80801b3bac54b800d0065006e00d8092809700042d480732706029c22080ec80372aa400080030036012c2df8519009a3e840878078809b000439e8fa100f621dc9be91a1004e01bc8ef809505164c5c041923f084a0132041c0012342393491f407d94ca1c6456e4079800200e400d8fa1025a2d04092809d104a284c03c8a97106a2f6203cc001025a006c7d08b410072049466f8a97000f20945088bdd1426307c09691bd21ee094c54a94c5079620945098c1f23e228445ee94c5237a43dc129851f0bda2fbc4ab800306620e7c550894b000d01760968a948097000400d8fa1025a000c5a08125013a1a6c0258b0f15ca03740e88fe680970004001812d00361a6c7d08b41024a027402581df00b9012e00d8125152e00040258003025a006c34d8fa11682049403c834301fd01e60008fa100f224ac032ca6b0e322c1a025c00100360494001812d0d36002c7d08b411b762a5c03c8a9c8037006c049401d8002181c455401b803600e400e812d1682019466f888b1dd636ec427804b1a6501960968b4111163bac740401d8002006c096801d0b7e01cc032800100e6007428c85bf00061cc40a5922900e223ec30a92fd28e2203c40a81ab1dd62e6c3518695023e03a49558397028d01c6455800080cb2d04afe8a13183e05142ab405197ba0e4454c404b808a1614994404594ca1c7c56d401d955204b400d8039168200741a180d8803b04b45a08003066201143778cdf03be00744138a131422286c4ab8bdd197a273c11981ed0502316c54e807d153101160968b41013a57f45098a111436307c5ee8cbd139e010c0ef801d04660a044368a9d153239fc54f85e7011a149489a814e8087000403981451f69006e00d8092806308c41f5401b806200e402180010e9614642df801509121084028853b003601142f68fd117de284cb0f4043800214ec04e80431046284c5ec8a96806300e45548001025a05cc02580310a3e2a7c388800d0af62a7431a8eeb269e497c4d48a350926079c54c400d86860032025c001025a05cc04e803106860922024cadb082a03da022c00100a214ec00d808f03f9010e000853b011e20d201dc065104d00e634d8002801b00341958a2918a2587a014c029104500c6000812d02e62a5a006d3d90e2209d2004cbef183e0212001c003001a189c0068003168200047d0800d00062d04006809303ba00244d3803110622a8c54f877d007219dc2df812100e228a45158a231c42279462889fd104620d42bd865b152e119428f817715262a8400f877d188a1ac471290cf038a109c4928a951226263c0d085051c5900e600080930012269c1048033868600ca018c001001a024c00489a700723bac10480491452288c516899f135624fc4e780310dde15ec00489a706de024c00580eb0ba60d0c54c8f0502522a740438a968063003400489a701263bac0248a2918a20d0cb0f401b95ba1c4456d400d800600ec0188009134e012c049800d152e17b454f801b154652cc6e4401b8012103c000804b153e00244d38093001a2a5c2f681bb1b922a8c44882bd1dd60cac0198a290e1a1c444cf8aa121e6006c3e2804f04d23a74421403381b6208a006c001001a38ec009400d80020024006804315462a7c0198045013100ce0048241001b020c778804b1542024c5518a9f0d621df4019800301260bf49cb800c8133024c00489a7153a077c2f38dc88067000400480991126167432d870b0066131204cc0930012269c54e85e71b92165452140838012000c17e80a91e8e2a840498a9f0e223bac006c00120ee481c6b64009800600345a08003001a0024313406b81560cd41878338801300047d08083001201ac418800d106a024c0048aa3153e1df41869076810719d4000406b8af600040048fa1022d015e38a935280ab29941888a48801b0034001803b825a3bb2010c59d228d003600083bf001207740108677007600340258aa901262a5c5498aa3008e026454f91870efa372438d8a19142241dc30085ff13fa2f741ad877f1d1a2de43f48b5b1322) (ReplayFast.packedGroup 6 0x2b9456d801115b9018e00a8007077e2a5c03187291e8e3bac0018331104641dc50989d7183e238419586010bfe006a004c8231426307c2f68009109d018e7758015152e021c00380390bda213c5148c51104606ec2c98a5b01760ce200dc0dd02a609145888b192816566a004c51f0bda000c1988823184637b45098253096e002200ac01b134e005477581dd000e3d1c313945d1b76284c50889d7183e238454f805d8be617c436a815301ce05f40bd810d1405006e00a801b1dd607747a38531000e189ca2e8dbb1426286450889d7183e279c4288107153e3edc0a986d501ce05e40be8a0300ba19dc07b852501862bd202ec00728ba284c4eb8c1f0c4e36ec7a38a9d0bf62a7c02bcdbb10a2041c298815302761b5446b83f301cd006e00188450035014e58981971621006e7758007002a3d1c00d804b0c4e36ec01a85e70b3a2a72025cf47000e2c64a0580cd025d00d66dd88250bc2284c2e6855480373d1c00a855f1dd614c40ee800728ba189c5098dbb153e307c428810713ae1b540a98fb701ce22fc297817d12dd00567758003024603b405981911e8e2a7c6b686d50b022e140998a2b248d0046187802c801b39a40554007812604b400d809d000e004401a870d001a005402580e31e3a284c60f809f109e1c84969404b806a006c418400d806a003400d8121024a07ca01ac011002a00d402587b9152d00d600a800d025a04845a08dbb0bc201c2019c01f14c900563b78056802300540088057003b1c8452f4011934e2aa4001800d025a006c00a8b41002236ec00e80071e3a284c60f885100ae19dc50c89fd006a43240838a1d119628445ee805306ca2de452f91cd054e1ecc01981c080a70cc453180dd1fb241fa01ac107158229942c195928023006c4d39323025a006c003800d003a00545a08f1d00ae2a5c3c28a1317de28445ee8c1f006a16140f0801100a500d600d800706c100ce2b283b2802b006c00a8083024e20c44d3803300ae00d4554804b0b0a4c1428e9077142628445f78c1f17ba32f47c790a1219247d406f805c8097001c54c4035801a007454b40338036005404181272701005601a8a9700c6012c0198015000e04b42f687b9264e36ea031c9a71552006c0038035025a012c78e805714be2a5c5a08a990b0a28644fe803300de479c7ef907e809b2b740c08ae4806b012c0198015001a04b400180730b6a00d45a08dbb0bc2018c2ae844101ad00d600685b500e6012c0198015025a00d45a085e12bfa15745098421183e21441a581370322063454f404b80660054003800d0242012c445884f29f628a2025c12b134e012c006812103ba00cc00a80070cee04b400d8307056e16149829077142628645f789fd13ce428402680e502362b4c09e90cf06ca0f1c1ff87ee81cb04b400d8033260a284c60f90c9002a161483b8bef2142284465e8bdd0a3a0e4c7c791f501bf4fd4b03404d825a006c01989a7000e0c1c9828a13183e432400a858520ee2fbc8508a1d1196284465e89d70a3a000c1988175009a046c569813d044e1ac46228223216e02b60be80e6809b00cc00a812d0036161483b930514262fbc8508a11197a2f7428e839323ea4fd41b28112809700340908033002a001c096801b164e2b3456f8b1b15de11fc982907714262864508834b06ca0d9c4f38bdd026a393c12a8b128067006c0198ef0802b012c02680070096006c09680151e3a2d044d380570f0a2aa4037c00714262fbc5088bdd183e04b400d85e5152e2a642c281e10c9a1474008811280af006c551404d8ede001c00d809d08fe0452025c12500990056095804c800f005449580150036001c019c12b0085001e001800d002a001c025812d00662d046dd888b0d35001e00a892b003600cc003804380ae0442003c003108a000c096800d002a1a6c02580331682222c6468a9704a6001c096882514222f7454a8aa906ce531405640078036001c5934033825600560068677025a006c0198043009a00540f98b41006a20942f6831f1426286456f8adb14ca307c4fe8e2709b6396200ac57b008600cc0268015111600d200ac04300660134445800d00de196c2d4801508ca022400d8ef1109e28a451589fd13ca2a8c0418aa10f4a31b47358dd080df006c08b4043801a1944851801b134e045a019c00d003601cc0908fb50bc24e0401a400d825a010c01c806f01be077c006803301fe1c340fc400d808600e406f806f001a04b400d809d0ed603c40728f1c81bf0034495806f801a006c026806f109e28a462880350af6077c8c34035825a006c5a0803480df26dc021c125007204b40378b41003607cc4128a1313ae307c02181df009a04c473f907716120d2c09b819106f9013600d9380807f183c30980db012a009a006c12d0036027400681df009a037c01f8b411e3a03fc072ca130ede027a01fc12b009a037c00681df00363bc441180331426284450d80e5183e255c65e89cf007d037e026800d03be04b400d89a71552037c5a080f51e39037e4d3812b003604b4554804d001a0adc158830707820e4a026c125000604b400d800d00de077c5a0882714221a6c50d89cf197a28644f389fd1426255c60f8ef1007e2c145358ac71612039458390cf2c9100fe00d80030662179c1a28e7f1932037c42986310a4a03e448482530ba2))) (q (q (ReplayFast.packedGroup 6 0x20945098c1f007200bc008802115ca47045934021807a0082008c02f005a00e40038825000a00440778a1117ba284c60f8bef004a042c01b8ae50bda36ec7e8876b179500960128ac0807b042c4128a1117ba284c60f803784620fac7229132804300840368825143227f45098c1f00060cc46568db30f4e041c01b402180422b7a016c02f002200141df8039000e03bc0168a96806f478406e402f8022020400240118022053400888251432279c4fe8a1311c2307c001833116424c8c593893d1b762144209959b1db247843fb4021800e0a440164011802200bc554800300421a6a019c007148500864128a1117ba284c60f8bef0bda43dc8de8253004a47c401085931fa212dc13f4021800e008452940258a62001c067802c8023004454c8aa9104a28445ee80032b22190c34d40218f6e00ca008c02f000a001c0018a970002004400b832f004a05242ce811d00410096012809501a10006046873f000238bc3cd803580ea036a019ca1117ba28644f391dd119a00da017c82515522a845088bdd000a000c05a83bf1432279c19883c8805b20945098c1f17de000c19885ed0a3e43dc1248dbb1fa22264014c4b701b1007e62880911551006e01f855a80230294002400994222f7450c89e7000e000c1988a5b04ca294a002c0930006211400880070012006c02388231426307c002832b007217b402a8ae515b600cc56f4005800e004400d80471046284c4708c1f13ae28440ee832b000a01342f68414800b001c008801b008e208c5098c1f0012513c1958029003e3bac0ee88e113ae001433b80491552014454a40298012001c008801b008e208c50989d7143227f460f800306620efc54b944f0656041c2ff80dd0496093c8e28fdb1ba22c4a00fc1dd000e004400d80471046284c60f832b1116001c008801b008e208c5098c1f06560024a2789d711c2031c002401b8012001c00183310a623bac01c802d00360efc7768029104a36ec04b8b19142617cc2f886b301ba275c60f81528037007c01680391dd600240038003066216f44128dbb012e284c50c8a110be617c44eb89fd197a006c1b28b791a7200bc53b8a5b15ea2c9c6bc85250b1a1914b12402f97ba08c200fc02d00723bac29880090022001c7768dbb0bc2179c1288aa914d62c1400f8b08805b00e47758009000e0774016802f0c4e09ac6dd8a131422275c60f88e1153e1acc02e402f8006021c07580bd011600b401c8eeb03be208c5098c1f00b604c2016c1dd00723bac0048011000e000c016862728ba36ec04b8a130bc217cc2f385f113ae2a7c09d84210aaa00bc2ce8b0e805f0024003945d14222f7403f8010805b0264043812301da02cc051800f086e117420f820d0406125c26083ab0fae04cc1fd802f0b3a02fa014c00915462a7c0038eed003e297a004c011000e0024775803d008e208c83b8a131422307c5ee832b020e00a42f8831f0bda0d9413f8ae4805300d47758007002200f402388231426275c60f832b20ee00a433b80490bfe041c0018331001200b400d83651a7216f400b805114ee2c6457a8c730afe2d4c8e2842102fa03048a280410b2d00d600880c70053001c008803d005100b60038011007a011c4118a13183e0cac775907713ae23840ee80050cee01242ff8107018e00d41b2805116321acc01640519dd641dc4118a13183e0d940288a10800b041c775833b27b24714359824f1f6e34e40738983000a05ec10b401b94c6006c564403d8012001c01e85bd104a284c197805b153d012e053823500ea022a01ec1dd00123bac003945d1426275c60f8627153e36ec5f186b3096a015a01aca95001300d40044029808e00a2004c0070022011c00183bf152e002434d4035802201dc008800d1dd60efc0038003066200f40ef882320ee284c62889d7183e0cac0838035007100f66838010806b17c402980af0037017c06e400d800602640038733024603b407582bd01f600f406283ab114e00340c540159a0e077a008c0151dd600440038039006a006c8a680788037012c00d8038809700d401c8eeb0022018c1df8073237e01aa01ac0391e8e3bac008800700060cc42988035010616f4025806f10523a047598d6d1426286450885f10be60d944eb88e113ce2f7469c88d70da625d41188a77164206549d68f490211020e01a8039077e006e7a38eeb00060cc441190771426275c60f88e1065617c42f9801a806b16047a38eeb0022001c0418b19019600d2041c58100723d1c7758011000e3bb401a940b025d01ce00380030662015411e8ae480df004400385bd159220a450989d7183e3d1c775801100060cc4740907702a63edc08380dc80c7004400385bd1116323474082532bfa284c5088bdd1432279c067836700de01c40318cf515c901c6003815080df001c4e1406b800e3bb4afe4063a98a0952029ca77012229aa008c01500210136775832b00ba2c0a00ac8450005004600a81dd000e018c7758f4700221f6c026806b00a601bc41280971b7635ac1b38365142628442ff80e713ae307c0be8539140500b600387290afe01c458c40119e8e3bac031801503ba001c313945d1b76284c4eb8bef183e214454f802d0022041c29c894d02a601c66b680ad22bd01be19a8ad2805b004400380cf0b26296c528802d14a500460038a491582) (ReplayFast.packedGroup 5 0x37645f79028801b0034007c003108a0004002800f008a001c004804700063bb401d85ed0d35003e000800503e6001c00b80090e1a000c008832f1a0e004c2d8851900ce48a421d80d701a2028c03a800f011e022a009c0390002001c00885bd000a077c01d85e7160a1c7c53540118002001455481f3000e002400183bf00ee3bb400a81190d350006000800d0006023400480f10162133406d804f000e03bc05a95c914262fbc008869a801b0204004400180024f1c00240018006003400480f10ed6001c077808d0f1a036c0278001152e4a5401c400d80062114006801300723bac0038009008e189cae4803b1d66284c50885ed063e17cc1b28c1f17ba00c4572401380060024043800d152e0264003804700723bac94a804f01450036009800d0012001438680070006189c01d85810036146491480210046186447d80e1014e003c0e78234804700840048003025202240e7804a8043003400480070006035c050809b0876008c30a80e10aba05c405b80a9039e1fec9b5401b801200143868138802700e42f385e1001a0024002870d000e000c6838a9d0b6214640a180b7245202240e787c7094608d408187f119a200d4013400d801a0026001884501260014009800900361f7c01080390bda0094514884f029a4c8a012c00718a25722010c0050086009400380710e2a018200dc0090026001400380210b7a01f485880390bda006c01488271a6a284c5088367183e2f7401b4029800a01f400380710b2603f200dc01b0009008601c8025011a002400380290c4e029c02780210056147c5fe8593006500ae0098a9680430094001808d0052029c0108009000e189c01c8013000a1c342f085ed14922b94748915515aa16940158e3d046e2dcc05c402b804a0234002870d00521ba421a843d014e01a44464029800a1c3400180a101360322010c007002606ec012808d0012001438695c914262fbc60f8a970042214c1a580a701a61ba2010c013136d006e6598b208013001c0098005004a000c05a8043003600e4015872900fa17b428f8021077e0cc44138bfd1426002402c8bef183e3f44429801f8052213a00dc0250026001400180b500fa00841df8007066201940dd88270bee284c5f78c1f10a6213c12980391fa212dc0424013804a001400d80130085006e00f8025000a1c340038003000216f485893a5087e06cc03280d5005a006c2f383b1118a0402016c0750f36041200fc025000a1c340038003077e02d402181b3274a01940ef869b1dda007c06a4025ac3600160018845000900468798a96800b024c00880050042001c31340218006001c05a8eec8023)) (q (ReplayFast.packedGroup 2 0x1c422800a800f0014386800f001201ec9be80270006035c0008007065e03a408f400b800a1c34007800900f64df401380f3077e00e40059189001a0dbc00380011dda002400780ef00060cc44138a1317de307c54b85ed0a8e007c87b400b800e0004776800d0012003c07780ff0016209c3b58a130032) (ReplayFast.packedGroup 0 0x30e80930002001400e8aa30006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h53 h58 h59 h61 h64 h91 h100 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2899,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z3831,Z980,Z980⟩,Z1637,Z2348⟩,⟨⟨Z478,(R u125 Z3252 125),Z478,Z478⟩,⟨(R u7 Z1130 7),Z4053,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1847 100),Z2442⟩,⟨⟨(R u6 Z648 6),Z3437,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1387,Z4138,Z1387,Z1387⟩,Z2019,Z2639⟩,⟨⟨(R u1 Z804 1),Z3651,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,Z2223,Z2766⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3072,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3868,Z1004,Z1004⟩,Z1693,Z2374⟩,⟨⟨Z538,Z3307,Z538,Z538⟩,⟨Z1174,(R (R Z4071 u27 27) u91 91),Z1174,Z1174⟩,(R (R Z1903 u69 69) u117 117),Z2476⟩,⟨⟨(R u7 Z688 7),Z3510,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1418,Z4157,Z1418,Z1418⟩,(R u57 Z2072 57),Z2665⟩,⟨⟨(R Z866 u2 2),Z3712,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1544,Z2252,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1060 6),Z4016,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,Z2393⟩,⟨⟨Z567,Z3328,Z567,Z567⟩,⟨(R Z1212 u72 72),Z4091,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u70 Z1940 70),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u71 Z729 71),Z3563,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),Z2130,(R u100 Z2687 100)⟩,⟨⟨Z898,Z3749,Z898,Z898⟩,Z1588,Z2268,Z2823⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u125 Z3193 125),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1798 u67 67),Z2418⟩,⟨⟨Z609,Z3384,Z609,Z609⟩,⟨(R Z1291 u58 58),Z4120,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1974 7),Z2583⟩,⟨⟨Z771,Z3611,Z771,Z771⟩,Z1493,Z2171,(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z953,Z3784,Z953,Z953⟩,Z1620,Z2329,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2903,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z3839,Z988,Z988⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨(R Z496 u3 3),Z3295,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1146 71),Z4057,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1851 100),(R Z2456 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3446,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1391,Z4143,Z1391,Z1391⟩,(R u100 Z2038 100),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3670,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,Z2229,Z2771⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3076 u58 58) u59 59),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u53 Z1013 53),Z3876,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1710,Z2379⟩,⟨⟨Z551,Z3311,Z551,Z551⟩,⟨(R Z1184 u8 8),(R (R Z4076 u27 27) u91 91),(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u6 Z1912 6),Z2484⟩,⟨⟨(R u7 Z697 7),Z3519,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1422 u91 91),Z4165,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u57 Z2080 57),Z2675⟩,⟨⟨Z875,Z3718,Z875,Z875⟩,(R Z1560 u27 27),Z2256,(R u53 Z2809 53)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u125 (R Z3155 u117 117) 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4021,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,Z2398⟩,⟨⟨Z575,Z3337,Z575,Z575⟩,⟨(R u57 Z1225 57),Z4095,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),Z2548⟩,⟨⟨Z739,Z3569,Z739,Z739⟩,(R Z1475 u89 89),(R Z2140 u58 58),Z2691⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3758,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1599,Z2281,Z2839⟩⟩,⟨⟨⟨Z453,(R Z3210 u122 122),Z453,Z453⟩,⟨(R u70 Z1103 70),Z4039,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1829 100),Z2427⟩,⟨⟨Z618,Z3390,Z618,Z618⟩,⟨(R Z1295 u58 58),Z4124,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1979,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z778,Z3616,Z778,Z778⟩,Z1499,Z2188,(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z962,Z3793,Z962,Z962⟩,Z1624,Z2333,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2909,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z992,Z3858,Z992,Z992⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨Z507,Z3299,Z507,Z507⟩,⟨(R u71 Z1153 71),Z4062,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u53 Z1866 53),(R Z2461 u64 64)⟩,⟨⟨(R u70 Z670 70),Z3483,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4147,Z1395,Z1395⟩,Z2045,Z2649⟩,⟨⟨Z845,Z3690,Z845,Z845⟩,Z1530,Z2236,Z2793⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3099 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3880,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1720 100),Z2383⟩,⟨⟨Z555,Z3315,Z555,Z555⟩,⟨Z1194,Z4081,Z1194,Z1194⟩,(R u6 Z1920 6),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z706 7),Z3534,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2117,(R u100 Z2679 100)⟩,⟨⟨Z882,Z3725,Z882,Z882⟩,Z1570,(R u100 Z2260 100),Z2813⟩⟩,⟨⟨⟨Z424,(R (R (R Z3180 u58 58) u61 61) u64 64),Z424,Z424⟩,⟨(R u6 Z1076 6),Z4025,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1773 100),Z2409⟩,⟨⟨Z579,Z3353,Z579,Z579⟩,⟨(R Z1237 u27 27),Z4100,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1952,Z2560⟩,⟨⟨Z751,Z3591,Z751,Z751⟩,Z1484,Z2154,(R u53 Z2701 53)⟩,⟨⟨Z931,Z3763,Z931,Z931⟩,(R Z1612 u64 64),(R Z2297 u61 61),Z2850⟩⟩,⟨⟨⟨Z460,(R (R (R Z3233 u59 59) u61 61) u64 64),Z460,Z460⟩,⟨(R u7 Z1116 7),Z4044,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1836 100),Z2432⟩,⟨⟨(R Z631 u69 69),Z3415,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,Z4129,Z1312,Z1312⟩,(R u71 Z1994 71),Z2595⟩,⟨⟨(R Z787 u72 72),Z3632,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1508,(R Z2195 u59 59),(R u53 Z2757 53)⟩,⟨⟨Z967,Z3805,Z967,Z967⟩,Z1628,Z2337,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u57 Z2927 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z3862,Z1000,Z1000⟩,(R u65 Z1670 65),Z2368⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3303,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1163,(R (R Z4067 u27 27) u91 91),Z1163,Z1163⟩,Z1880,Z2469⟩,⟨⟨(R u70 Z677 70),Z3496,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1414,Z4152,Z1414,Z1414⟩,(R u100 Z2054 100),Z2656⟩,⟨⟨Z856,Z3703,Z856,Z856⟩,Z1536,(R Z2245 u36 36),(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3103 u123 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3884,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1727,Z2387⟩,⟨⟨Z561,Z3320,Z561,Z561⟩,⟨Z1202,Z4086,Z1202,Z1202⟩,(R u6 Z1925 6),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u71 Z721 71),Z3550,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,Z2122,(R u100 Z2683 100)⟩,⟨⟨(R Z892 u66 66),Z3735,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1583 u91 91),(R u100 Z2264 100),(R u53 Z2818 53)⟩⟩,⟨⟨⟨Z434,(R (R Z3184 u58 58) u64 64),Z434,Z434⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1778 100),Z2413⟩,⟨⟨Z599,Z3376,Z599,Z599⟩,⟨Z1275,Z4115,Z1275,Z1275⟩,(R u7 Z1967 7),(R Z2566 u58 58)⟩,⟨⟨(R Z760 u8 8),Z3601,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1488,(R (R Z2167 u105 105) u122 122),(R u53 Z2707 53)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3778,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1616,(R Z2302 u61 61),(R Z2858 u117 117)⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z3237 u59 59) u61 61),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1124 7),(R (R Z4048 u27 27) u91 91),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1840 100),Z2436⟩,⟨⟨(R u6 Z641 6),Z3425,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4133,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2003 71),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3641,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,(R (R Z2219 u105 105) u123 123),(R u53 Z2761 53)⟩,⟨⟨Z974,Z3827,Z974,Z974⟩,Z1633,Z2342,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2900,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z981,Z3833,Z981,Z981⟩,Z1638,Z2351⟩,⟨⟨Z481,(R Z3262 u123 123),Z481,Z481⟩,⟨Z1132,Z4054,Z1132,Z1132⟩,(R u100 Z1848 100),Z2444⟩,⟨⟨(R u6 Z650 6),Z3441,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1388,Z4139,Z1388,Z1388⟩,Z2025,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z806 1),Z3661,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,Z2224,Z2767⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u53 Z1008 53),Z3873,(R u53 Z1008 53),(R u53 Z1008 53)⟩,Z1698,Z2376⟩,⟨⟨Z539,Z3308,Z539,Z539⟩,⟨Z1176,(R (R Z4073 u27 27) u91 91),Z1176,Z1176⟩,(R (R Z1904 u69 69) u117 117),Z2477⟩,⟨⟨(R u7 Z691 7),Z3512,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1419,Z4162,Z1419,Z1419⟩,(R u57 Z2074 57),(R Z2668 u36 36)⟩,⟨⟨(R Z868 u2 2),Z3713,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1549,Z2253,Z2806⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u125 (R u121 Z3143 121) 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),(R (R Z4017 u27 27) u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1744 u66 66),Z2394⟩,⟨⟨Z569,Z3331,Z569,Z569⟩,⟨(R Z1213 u72 72),Z4092,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u70 Z1941 70),Z2541⟩,⟨⟨(R u71 Z730 71),Z3564,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),Z2132,Z2688⟩,⟨⟨Z902,Z3754,Z902,Z902⟩,Z1590,(R u100 Z2269 100),Z2824⟩⟩,⟨⟨⟨Z448,(R u125 Z3194 125),Z448,Z448⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1826 100),Z2419⟩,⟨⟨Z610,Z3385,Z610,Z610⟩,⟨(R Z1292 u58 58),Z4121,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),Z2586⟩,⟨⟨Z772,Z3613,Z772,Z772⟩,Z1494,Z2172,(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z955,Z3786,Z955,Z955⟩,Z1621,Z2330,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2906,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z3840,Z989,Z989⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3296,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1148 71),Z4059,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,(R Z2458 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3469,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1392,Z4144,Z1392,Z1392⟩,Z2040,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3675,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2230,Z2790⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3078 u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1015,Z3877,Z1015,Z1015⟩,(R (R Z1715 u2 2) u36 36),Z2380⟩,⟨⟨Z552,Z3312,Z552,Z552⟩,⟨(R Z1186 u8 8),Z4077,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u6 Z1914 6),Z2485⟩,⟨⟨(R u7 Z700 7),Z3521,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1423 u91 91),Z4166,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u57 Z2081 57),(R u100 Z2676 100)⟩,⟨⟨Z876,Z3719,Z876,Z876⟩,Z1562,(R u100 Z2257 100),(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3158,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4022,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1768 u3 3) u36 36),Z2399⟩,⟨⟨Z576,Z3339,Z576,Z576⟩,⟨(R u57 Z1226 57),Z4096,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),Z2551⟩,⟨⟨Z745,Z3570,Z745,Z745⟩,Z1481,(R Z2141 u58 58),(R u100 Z2692 100)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3759,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1601,Z2283,Z2840⟩⟩,⟨⟨⟨Z454,Z3211,Z454,Z454⟩,⟨Z1105,Z4040,Z1105,Z1105⟩,(R u100 Z1830 100),Z2429⟩,⟨⟨Z619,Z3408,Z619,Z619⟩,⟨Z1306,Z4125,Z1306,Z1306⟩,(R u71 Z1988 71),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z781,Z3617,Z781,Z781⟩,Z1500,(R Z2191 u59 59),Z2753⟩,⟨⟨Z963,Z3799,Z963,Z963⟩,Z1625,Z2334,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z2910,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z994,Z3859,Z994,Z994⟩,(R u1 Z1655 1),Z2362⟩,⟨⟨Z513,Z3300,Z513,Z513⟩,⟨(R u71 Z1155 71),(R (R Z4063 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u53 Z1869 53),Z2463⟩,⟨⟨(R u70 Z673 70),Z3488,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1400 u27 27),Z4149,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u100 Z2048 100),Z2651⟩,⟨⟨Z847,Z3691,Z847,Z847⟩,Z1531,Z2239,Z2794⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3100 u122 122) u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z3881,Z1031,Z1031⟩,(R u100 Z1721 100),Z2384⟩,⟨⟨Z556,Z3317,Z556,Z556⟩,⟨Z1196,Z4082,Z1196,Z1196⟩,(R u6 Z1921 6),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u71 Z714 71),Z3540,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,Z2118,Z2680⟩,⟨⟨Z884,Z3727,Z884,Z884⟩,Z1576,Z2261,Z2814⟩⟩,⟨⟨⟨Z425,(R (R (R Z3181 u58 58) u61 61) u64 64),Z425,Z425⟩,⟨(R u6 Z1077 6),Z4026,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1774 100),Z2410⟩,⟨⟨Z580,Z3372,Z580,Z580⟩,⟨Z1269,Z4101,Z1269,Z1269⟩,Z1958,(R Z2562 u58 58)⟩,⟨⟨Z752,Z3593,Z752,Z752⟩,Z1485,Z2161,(R u53 Z2703 53)⟩,⟨⟨Z937,Z3764,Z937,Z937⟩,(R Z1613 u64 64),(R Z2299 u61 61),(R Z2853 u117 117)⟩⟩,⟨⟨⟨Z463,(R (R (R Z3234 u59 59) u61 61) u64 64),Z463,Z463⟩,⟨(R u7 Z1118 7),Z4045,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1837 100),Z2433⟩,⟨⟨Z633,Z3417,Z633,Z633⟩,⟨(R (R Z1317 u89 89) u122 122),Z4130,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2606⟩,⟨⟨(R Z789 u72 72),Z3633,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1509,(R Z2196 u59 59),(R u53 Z2758 53)⟩,⟨⟨Z969,Z3806,Z969,Z969⟩,Z1629,Z2339,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u57 Z2928 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z3863,Z1001,Z1001⟩,(R u65 Z1673 65),Z2369⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3304,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1164,(R (R Z4068 u27 27) u91 91),Z1164,Z1164⟩,Z1883,Z2470⟩,⟨⟨(R u70 Z679 70),Z3500,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1415,Z4154,Z1415,Z1415⟩,(R Z2061 u72 72),Z2658⟩,⟨⟨Z858,Z3707,Z858,Z858⟩,Z1537,(R Z2248 u36 36),(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z3104 u122 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1055 u69 69) u117 117),Z3885,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u100 Z1730 100),Z2388⟩,⟨⟨Z564,Z3321,Z564,Z564⟩,⟨Z1204,Z4087,Z1204,Z1204⟩,Z1926,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z723 71),Z3551,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1439,Z2124,Z2684⟩,⟨⟨(R Z894 u66 66),Z3737,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1584,Z2265,(R u53 Z2819 53)⟩⟩,⟨⟨⟨Z437,(R u125 Z3186 125),Z437,Z437⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1780 100),Z2414⟩,⟨⟨(R Z601 u5 5),Z3378,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,Z4116,Z1277,Z1277⟩,(R u7 Z1968 7),(R Z2567 u58 58)⟩,⟨⟨(R Z761 u8 8),Z3602,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1490,(R (R Z2168 u105 105) u122 122),(R u53 Z2712 53)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3780,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1617,(R u125 Z2305 125),Z2859⟩⟩,⟨⟨⟨(R Z472 u66 66),(R u125 Z3239 125),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1126 7),Z4049,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1841 100),Z2437⟩,⟨⟨(R u6 Z642 6),Z3427,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4134,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2004 71),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3642,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,(R (R Z2220 u105 105) u123 123),(R u53 Z2762 53)⟩,⟨⟨Z976,Z3828,Z976,Z976⟩,Z1634,Z2343,Z2894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2901,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,Z3835,Z982,Z982⟩,Z1639,Z2353⟩,⟨⟨Z487,Z3291,Z487,Z487⟩,⟨(R u71 Z1142 71),Z4055,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1849 100),Z2446⟩,⟨⟨(R u6 Z651 6),Z3443,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1389,Z4140,Z1389,Z1389⟩,(R (R Z2033 u8 8) u36 36),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3663,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1522,Z2226,Z2768⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1009,Z3874,Z1009,Z1009⟩,Z1699,Z2377⟩,⟨⟨Z540,Z3309,Z540,Z540⟩,⟨Z1178,(R (R Z4074 u27 27) u91 91),Z1178,Z1178⟩,Z1905,Z2482⟩,⟨⟨(R u7 Z694 7),Z3515,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1420,Z4163,Z1420,Z1420⟩,(R u57 Z2076 57),(R Z2672 u36 36)⟩,⟨⟨Z872,Z3715,Z872,Z872⟩,Z1550,(R u100 Z2254 100),(R u53 Z2807 53)⟩⟩,⟨⟨⟨Z391,(R u125 (R u121 Z3144 121) 125),Z391,Z391⟩,⟨(R u6 Z1065 6),Z4018,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,Z2395⟩,⟨⟨Z570,Z3333,Z570,Z570⟩,⟨(R Z1215 u72 72),Z4093,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u70 Z1944 70),Z2545⟩,⟨⟨(R u71 Z732 71),Z3566,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1452 u61 61),Z2135,(R u100 Z2689 100)⟩,⟨⟨Z905,Z3756,Z905,Z905⟩,Z1593,Z2276,Z2837⟩⟩,⟨⟨⟨Z450,Z3198,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1827 100),Z2421⟩,⟨⟨Z612,Z3386,Z612,Z612⟩,⟨(R Z1293 u58 58),Z4122,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z775,Z3614,Z775,Z775⟩,Z1496,Z2175,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z956,Z3787,Z956,Z956⟩,Z1622,Z2331,Z2878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2907,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z3841,Z990,Z990⟩,(R u1 Z1649 1),Z2359⟩,⟨⟨Z501,Z3297,Z501,Z501⟩,⟨(R u71 Z1150 71),Z4060,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u53 Z1858 53),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3470,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1393,Z4145,Z1393,Z1393⟩,(R u100 Z2042 100),Z2647⟩,⟨⟨(R u65 Z830 65),Z3686,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1528,Z2233,Z2791⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3095,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u53 Z1019 53),Z3878,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R (R Z1716 u2 2) u36 36),Z2381⟩,⟨⟨Z553,Z3313,Z553,Z553⟩,⟨(R Z1187 u8 8),Z4079,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u6 Z1915 6),Z2486⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1425 u91 91),Z4167,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u57 Z2083 57),Z2677⟩,⟨⟨Z878,Z3721,Z878,Z878⟩,Z1563,(R u100 Z2258 100),Z2811⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3178,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1073 6),Z4023,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1769 u3 3) u36 36),Z2401⟩,⟨⟨Z577,Z3341,Z577,Z577⟩,⟨(R u57 Z1234 57),Z4098,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),Z2554⟩,⟨⟨Z746,Z3585,Z746,Z746⟩,Z1482,(R Z2142 u58 58),(R u100 Z2693 100)⟩,⟨⟨Z925,Z3760,Z925,Z925⟩,(R Z1609 u64 64),Z2287,Z2841⟩⟩,⟨⟨⟨Z457,Z3231,Z457,Z457⟩,⟨Z1110,Z4041,Z1110,Z1110⟩,(R u100 Z1831 100),Z2430⟩,⟨⟨(R Z627 u69 69),Z3412,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z4126,Z1307,Z1307⟩,(R u71 Z1991 71),(R Z2593 u122 122)⟩,⟨⟨Z784,Z3619,Z784,Z784⟩,Z1502,(R Z2193 u59 59),(R u53 Z2754 53)⟩,⟨⟨Z964,Z3801,Z964,Z964⟩,Z1626,Z2335,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2911,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z998,Z3860,Z998,Z998⟩,(R u1 Z1656 1),Z2366⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3301,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R u71 Z1156 71),(R (R Z4064 u27 27) u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1874 u5 5),Z2464⟩,⟨⟨(R u70 Z674 70),Z3491,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1412,Z4150,Z1412,Z1412⟩,(R u100 Z2049 100),Z2652⟩,⟨⟨Z849,Z3696,Z849,Z849⟩,Z1532,Z2242,Z2796⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3101 u122 122) u123 123),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1035,Z3882,Z1035,Z1035⟩,(R u100 Z1722 100),Z2385⟩,⟨⟨Z557,Z3318,Z557,Z557⟩,⟨Z1198,Z4083,Z1198,Z1198⟩,(R u6 Z1923 6),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z717 71),Z3545,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1431,Z2119,(R u100 Z2681 100)⟩,⟨⟨Z886,Z3729,Z886,Z886⟩,(R Z1581 u91 91),Z2262,Z2815⟩⟩,⟨⟨⟨Z431,(R (R Z3182 u61 61) u64 64),Z431,Z431⟩,⟨Z1079,Z4028,Z1079,Z1079⟩,(R u100 Z1775 100),Z2411⟩,⟨⟨Z590,Z3373,Z590,Z590⟩,⟨Z1271,Z4113,Z1271,Z1271⟩,(R u7 Z1962 7),(R Z2563 u58 58)⟩,⟨⟨Z755,Z3595,Z755,Z755⟩,Z1486,(R (R Z2164 u105 105) u122 122),(R u53 Z2704 53)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3775,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1614,(R Z2300 u61 61),(R Z2854 u117 117)⟩⟩,⟨⟨⟨Z466,(R (R Z3235 u61 61) u64 64),Z466,Z466⟩,⟨(R u7 Z1120 7),Z4046,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1838 100),Z2434⟩,⟨⟨(R u6 Z635 6),Z3420,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4131,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z2000 71),(R Z2615 u59 59)⟩,⟨⟨(R Z791 u72 72),Z3635,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1510,Z2214,(R u53 Z2759 53)⟩,⟨⟨Z972,Z3823,Z972,Z972⟩,Z1630,Z2340,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z3864,Z1002,Z1002⟩,(R u65 Z1679 65),Z2371⟩,⟨⟨Z527,Z3305,Z527,Z527⟩,⟨Z1170,(R (R Z4069 u27 27) u91 91),Z1170,Z1170⟩,(R (R Z1901 u69 69) u117 117),Z2474⟩,⟨⟨Z682,Z3501,Z682,Z682⟩,⟨Z1416,Z4155,Z1416,Z1416⟩,(R u57 Z2067 57),Z2660⟩,⟨⟨Z860,Z3708,Z860,Z860⟩,Z1538,Z2250,(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u125 (R u121 Z3132 121) 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3886,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1731 100),Z2390⟩,⟨⟨Z565,Z3323,Z565,Z565⟩,⟨Z1207,Z4088,Z1207,Z1207⟩,(R u70 Z1935 70),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z726 71),Z3553,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,Z2126,(R u100 Z2685 100)⟩,⟨⟨(R Z896 u66 66),Z3739,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1586 u91 91),(R u100 Z2266 100),(R u53 Z2820 53)⟩⟩,⟨⟨⟨Z440,(R u125 Z3187 125),Z440,Z440⟩,⟨(R u70 Z1093 70),Z4032,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1786,Z2415⟩,⟨⟨(R Z602 u5 5),Z3380,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1280,Z4117,Z1280,Z1280⟩,(R u7 Z1971 7),Z2579⟩,⟨⟨(R Z763 u8 8),Z3606,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1491,(R Z2169 u122 122),(R u53 Z2713 53)⟩,⟨⟨Z951,Z3782,Z951,Z951⟩,Z1618,(R u125 Z2316 125),Z2860⟩⟩,⟨⟨⟨(R Z473 u66 66),(R u125 Z3241 125),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1127 7),Z4050,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1842 100),Z2439⟩,⟨⟨(R u6 Z644 6),Z3430,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4136,Z1375,Z1375⟩,Z2005,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z800 1),Z3644,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,(R Z2221 u123 123),Z2764⟩,⟨⟨Z978,Z3829,Z978,Z978⟩,Z1635,Z2345,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2902,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z985,Z3837,Z985,Z985⟩,Z1640,Z2356⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3294,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1144 71),Z4056,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1850 100),Z2448⟩,⟨⟨(R u6 Z653 6),Z3445,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1390,Z4141,Z1390,Z1390⟩,(R (R Z2034 u8 8) u36 36),(R Z2643 u113 113)⟩,⟨⟨Z814,Z3668,Z814,Z814⟩,Z1523,Z2227,Z2770⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3075 u58 58) u59 59) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u53 Z1011 53),Z3875,(R u53 Z1011 53),(R u53 Z1011 53)⟩,Z1701,Z2378⟩,⟨⟨Z550,Z3310,Z550,Z550⟩,⟨Z1181,(R (R Z4075 u27 27) u91 91),Z1181,Z1181⟩,(R u6 Z1909 6),Z2483⟩,⟨⟨(R u7 Z695 7),Z3517,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1421,Z4164,Z1421,Z1421⟩,(R u57 Z2078 57),Z2674⟩,⟨⟨Z873,Z3716,Z873,Z873⟩,(R Z1555 u27 27),Z2255,(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z4019,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1760,Z2396⟩,⟨⟨Z574,Z3335,Z574,Z574⟩,⟨(R u57 Z1223 57),Z4094,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),Z2547⟩,⟨⟨Z735,Z3568,Z735,Z735⟩,(R Z1453 u61 61),(R Z2138 u58 58),(R u100 Z2690 100)⟩,⟨⟨Z911,Z3757,Z911,Z911⟩,Z1598,Z2278,Z2838⟩⟩,⟨⟨⟨Z451,Z3200,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4038,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1828 100),Z2425⟩,⟨⟨Z613,Z3388,Z613,Z613⟩,⟨(R Z1294 u58 58),Z4123,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z777,Z3615,Z777,Z777⟩,Z1497,Z2181,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z957,Z3789,Z957,Z957⟩,Z1623,Z2332,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2908,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z991,Z3854,Z991,Z991⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨Z504,Z3298,Z504,Z504⟩,⟨(R u71 Z1152 71),Z4061,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u53 Z1860 53),(R Z2460 u64 64)⟩,⟨⟨(R u70 Z668 70),Z3472,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1394,Z4146,Z1394,Z1394⟩,(R u100 Z2043 100),Z2648⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3689,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1529,Z2235,Z2792⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3096,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u53 Z1022 53),Z3879,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R (R Z1717 u2 2) u36 36),Z2382⟩,⟨⟨Z554,Z3314,Z554,Z554⟩,⟨(R Z1189 u8 8),Z4080,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u6 Z1918 6),Z2487⟩,⟨⟨(R u7 Z703 7),Z3525,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1426 u91 91),Z2086,Z2678⟩,⟨⟨Z880,Z3722,Z880,Z880⟩,Z1569,Z2259,Z2812⟩⟩,⟨⟨⟨Z421,(R (R (R Z3179 u58 58) u61 61) u64 64),Z421,Z421⟩,⟨(R u6 Z1074 6),Z4024,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1770 u3 3) u36 36),Z2404⟩,⟨⟨Z578,Z3352,Z578,Z578⟩,⟨(R u57 Z1235 57),Z4099,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),Z2557⟩,⟨⟨Z749,Z3589,Z749,Z749⟩,Z1483,(R Z2143 u58 58),Z2695⟩,⟨⟨Z928,Z3762,Z928,Z928⟩,(R Z1610 u64 64),Z2289,Z2849⟩⟩,⟨⟨⟨Z459,(R (R (R Z3232 u59 59) u61 61) u64 64),Z459,Z459⟩,⟨(R u7 Z1113 7),Z4042,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1833 100),Z2431⟩,⟨⟨(R Z630 u69 69),Z3413,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1309,Z4128,Z1309,Z1309⟩,(R u71 Z1993 71),Z2594⟩,⟨⟨(R Z786 u72 72),Z3620,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1505,(R Z2194 u59 59),(R u53 Z2755 53)⟩,⟨⟨Z966,Z3803,Z966,Z966⟩,Z1627,Z2336,(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z2926 57),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z999,Z3861,Z999,Z999⟩,(R u1 Z1659 1),Z2367⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3302,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1158,(R (R Z4066 u27 27) u91 91),Z1158,Z1158⟩,Z1879,Z2466⟩,⟨⟨(R u70 Z676 70),Z3495,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1413,Z4151,Z1413,Z1413⟩,Z2051,Z2654⟩,⟨⟨Z854,Z3697,Z854,Z854⟩,Z1534,(R Z2244 u36 36),Z2797⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3102 u122 122) u123 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z3883,Z1041,Z1041⟩,Z1724,Z2386⟩,⟨⟨Z560,Z3319,Z560,Z560⟩,⟨Z1200,Z4084,Z1200,Z1200⟩,(R u6 Z1924 6),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z720 71),Z3546,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1433,Z2121,Z2682⟩,⟨⟨Z889,Z3733,Z889,Z889⟩,(R Z1582 u91 91),(R u100 Z2263 100),(R u53 Z2817 53)⟩⟩,⟨⟨⟨Z433,(R (R Z3183 u58 58) u61 61),Z433,Z433⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1777 100),Z2412⟩,⟨⟨Z596,Z3375,Z596,Z596⟩,⟨Z1274,Z4114,Z1274,Z1274⟩,(R u7 Z1965 7),(R Z2565 u58 58)⟩,⟨⟨Z758,Z3596,Z758,Z758⟩,Z1487,(R (R Z2166 u105 105) u122 122),(R u53 Z2706 53)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3776,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1615,(R Z2301 u61 61),(R Z2856 u117 117)⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z3236 u59 59) u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1122 7),Z4047,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1839 100),Z2435⟩,⟨⟨(R u6 Z638 6),Z3422,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4132,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2002 71),(R Z2616 u59 59)⟩,⟨⟨Z792,Z3637,Z792,Z792⟩,Z1511,(R (R Z2217 u105 105) u123 123),(R u53 Z2760 53)⟩,⟨⟨Z973,Z3826,Z973,Z973⟩,Z1632,Z2341,Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3052,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1003,Z3866,Z1003,Z1003⟩,(R (R Z1687 u105 105) u113 113),Z2372⟩,⟨⟨Z528,Z3306,Z528,Z528⟩,⟨Z1172,(R (R Z4070 u27 27) u91 91),Z1172,Z1172⟩,(R (R Z1902 u69 69) u117 117),Z2475⟩,⟨⟨Z686,Z3505,Z686,Z686⟩,⟨Z1417,Z4156,Z1417,Z1417⟩,(R u57 Z2070 57),Z2662⟩,⟨⟨Z863,Z3710,Z863,Z863⟩,Z1543,(R u100 Z2251 100),(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4015,Z1057,Z1057⟩,(R u100 Z1733 100),Z2392⟩,⟨⟨Z566,Z3327,Z566,Z566⟩,⟨(R Z1210 u72 72),Z4089,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u70 Z1938 70),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u71 Z727 71),Z3555,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1442,Z2128,Z2686⟩,⟨⟨(R Z897 u66 66),Z3746,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1587,(R u100 Z2267 100),(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u125 Z3192 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1095 70),(R (R Z4033 u27 27) u91 91),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1789,Z2416⟩,⟨⟨Z607,Z3382,Z607,Z607⟩,⟨Z1281,Z4119,Z1281,Z1281⟩,(R u7 Z1973 7),Z2580⟩,⟨⟨Z769,Z3610,Z769,Z769⟩,Z1492,Z2170,(R u53 Z2719 53)⟩,⟨⟨Z952,Z3783,Z952,Z952⟩,Z1619,(R Z2324 u105 105),Z2862⟩⟩,⟨⟨⟨Z474,Z3245,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4052,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1846 100),Z2440⟩,⟨⟨(R u6 Z647 6),Z3434,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1386,Z4137,Z1386,Z1386⟩,Z2011,Z2627⟩,⟨⟨(R u1 Z802 1),Z3645,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1518,(R (R Z2222 u105 105) u123 123),Z2765⟩,⟨⟨Z979,Z3830,Z979,Z979⟩,Z1636,Z2346,Z2897⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
