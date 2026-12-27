import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (lf 15906250925) (lf 15638077637) (lf 130857387475110)) (node (node (lf 88520954929301) (lf 3441003) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 16040714443) (lf 1080994217999302828)) (node (node (lf 10671579287) (lf 105565196386356) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 12765561280206010400794) (lf 2039929)) (node (node (lf 11342766243) (lf 139653278580836) (lf 11342766243) (lf 11342766243)) (lf 35738356228129) (lf 53332690051161) (lf 3162371))) (node (node (node (lf 1679533) (lf 3195205) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 113813212455107) (lf 136905372803303)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 35737953542185) (lf 132506252353741) (lf 8523735087)) (node (node (lf 123708011454623) (lf 126456320278586) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187765) (lf 12839366271999406604316) (lf 208915598770236)) (node (lf 57728186064937) (lf 9445602264933595480224) (lf 123709890961569) (lf 3260685))) (node (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 7315497029) (lf 7315677259)) (node (node (lf 2214830107) (lf 3441023) (lf 2214830107) (lf 2214830107)) (lf 16711688377) (lf 122609976533143) (lf 13577312605488510992464)) (node (node (lf 11208532131) (lf 1785946) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 53332690001999) (lf 141304358887615)) (node (lf 8560081976655523119240) (lf 178127595151426) (lf 811043) (lf 3490073))) (node (node (node (lf 47830433718291) (lf 3408225) (lf 47830433718291) (lf 47830433718291)) (lf 1080961229026328744) (lf 5436465223) (lf 7315693613)) (node (node (lf 12684861589) (lf 138548666662936) (lf 12684861589) (lf 12684861589)) (lf 33539064487979) (lf 14564384921) (lf 9445818464107210014896)) (node (node (lf 99517145063587) (lf 123159932829786) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117051) (lf 140202833862871) (lf 141304358904033)) (node (lf 3288703019) (lf 15503843527) (lf 1892455) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 1044953874766020804) (lf 57731273498665)) (node (node (lf 119307817394327) (lf 3408241) (lf 119307817394327) (lf 119307817394327)) (lf 103915996881045) (lf 8781650092566125297862) (lf 7584211047)) (node (node (lf 14966579351) (lf 123157382692916) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 122060556427466) (lf 1693419987324829752)) (node (node (lf 15503532199) (lf 139653412798566) (lf 15503532199) (lf 15503532199)) (lf 11806208975238511067168) (lf 53332690018337) (lf 3227907))) (node (node (node (lf 148439304618014) (lf 3162439) (lf 148439304618014) (lf 148439304618014)) (lf 12819226795) (lf 113263389532354) (lf 136904835915945)) (node (node (lf 50031738707987) (lf 3187075) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119913) (lf 5839151171) (lf 132507192058063)) (node (node (lf 123708011454617) (lf 139650460008506) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 139103322218715) (lf 17249050813)) (node (lf 97318121824421) (lf 4765294659) (lf 9445746397716005191840) (lf 3211535))) (node (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (lf 11216124835161333678124) (lf 13758980293) (lf 1630363545496207434)) (node (node (lf 4093911069) (lf 92369177608216) (lf 4093911069) (lf 4093911069)) (lf 106115288703145) (lf 999917878962077846) (lf 13577312604388730732592)) (node (node (lf 1351717) (lf 1966192) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 69825364451415) (lf 140754603065534)) (node (lf 1400875) (lf 15369609413) (lf 13134568226422340206660) (lf 3277083))) (node (node (node (lf 10268893331) (lf 3375461) (lf 10268893331) (lf 10268893331)) (lf 3557187619) (lf 6375989323) (lf 62129722662989)) (node (node (lf 2214846491) (lf 105564391079976) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 136904298930329) (lf 9445818463007429755056)) (node (node (lf 125905692598437) (lf 138553095848026) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 122610245099727) (lf 141304224686305)) (node (lf 3288703013) (lf 127008023044291) (lf 108202919607636519910162470) (lf 3195179)))) (node (node (node (node (lf 11342651529) (lf 3277119) (lf 11342651529) (lf 11342651529)) (lf 4228259887) (lf 1044953874766020744) (lf 66528037642341)) (node (node (lf 119309428007061) (lf 3359091) (lf 119309428007061) (lf 119309428007061)) (lf 12416508055) (lf 1513262256791076940) (lf 69826572574823)) (node (node (lf 35736342749209) (lf 136351522422836) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977629) (lf 122060489179290) (lf 17249018041)) (node (node (lf 15503581351) (lf 138555109113976) (lf 15503581351) (lf 15503581351)) (lf 141300197744801) (lf 12986944728738600452128) (lf 3416479))) (node (node (node (lf 13825851550) (lf 3162443) (lf 13825851550) (lf 13825851550)) (lf 16040583343) (lf 5436448843) (lf 16712016101)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 1761367) (lf 140203773452495)) (node (node (lf 1008911880453079192) (lf 123158187999296) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115557138605) (lf 139103322218701) (lf 2089087)) (node (lf 128104984289447) (lf 5570617411) (lf 6913040483) (lf 3326223))) (node (node (node (lf 1243008891927830546) (lf 3391835) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 106114751783081) (lf 14832771277) (lf 1630363544824922154)) (node (node (lf 6241624093) (lf 1245208) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 53332287348761) (lf 132507192074417)) (node (node (lf 55528894275619) (lf 119861129461846) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956063) (lf 69825364418639) (lf 140203706269886)) (node (lf 102816082665643) (lf 56630687948871) (lf 15906709733) (lf 3359011))) (node (node (node (lf 10671546515) (lf 3539301) (lf 10671546515) (lf 10671546515)) (lf 11289668610479358230546) (lf 7449862223) (lf 68726792429613)) (node (node (lf 2080595991) (lf 123156577386536) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 52233044189259) (lf 203416228479026)) (node (node (lf 1026919682362613922) (lf 131956428636256) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 17114325179) (lf 140202699612319) (lf 141303956250817)) (node (lf 7315234853) (lf 14564253893) (lf 131407277777095) (lf 3244337)))) (node (node (node (node (lf 630829) (lf 3440961) (lf 630829) (lf 630829)) (lf 7449468971) (lf 6107537483) (lf 132506789404901)) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12349390998) (lf 16174948559) (lf 8523735143)) (node (node (lf 10625612834976808796184) (lf 1523770) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570810925) (lf 68725718605901) (lf 1153058409375531192)) (node (lf 31338833174565) (lf 106115557105825) (lf 123710025212065) (lf 3383707))) (node (node (node (lf 1812127763) (lf 3457357) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 5436448837) (lf 16175145129)) (node (node (lf 120409073868947) (lf 3539325) (lf 120409073868947) (lf 120409073868947)) (lf 12416622745) (lf 12617996333166656897094) (lf 1080995317645164718)) (node (node (lf 6644080675) (lf 136352327729216) (lf 6644080675) (lf 6644080675)) (lf 139101174472861) (lf 1826911) (lf 210015244501054)) (node (lf 128105521160357) (lf 13624729795) (lf 843875) (lf 3277077))) (node (node (node (lf 85772108734610) (lf 3277149) (lf 85772108734610) (lf 85772108734610)) (lf 132503030833321) (lf 15906611405) (lf 7584194637)) (node (node (lf 14832345243) (lf 125354526933016) (lf 14832345243) (lf 14832345243)) (lf 9150449853405299277976) (lf 15101272279) (lf 141303419314385)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (lf 11732696719070832476190) (lf 123710025195727) (lf 141304359002305)) (node (lf 102266259734699) (lf 13893165251) (lf 15906676933) (lf 3326245))) (node (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (lf 33538930286629) (lf 14966989007) (lf 139104396091597)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 52232909905995) (lf 2072805)) (node (node (lf 56627600613411) (lf 126459138850916) (lf 56627600613411) (lf 56627600613411)) (lf 17114325151) (lf 9371954918371161129118) (lf 9482770506747171700928)) (node (lf 12684992683) (lf 14027382921) (lf 130857454854342) (lf 3375413))))) (node (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (lf 12684992677) (lf 15638143173) (lf 1908841)) (node (node (lf 119307280507029) (lf 3457387) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608667668) (lf 14966972615) (lf 1135039063399170220)) (node (node (lf 12819095707) (lf 1474612) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 12765570287405265141786) (lf 206716307046488)) (node (node (lf 127004935774371) (lf 131956831289446) (lf 127004935774371) (lf 127004935774371)) (lf 35738222010417) (lf 53332690051153) (lf 3187075))) (node (node (node (lf 13691617436) (lf 3227973) (lf 13691617436) (lf 13691617436)) (lf 12819243183) (lf 120410416455883) (lf 16175145191)) (node (node (lf 50029725442067) (lf 3473785) (lf 50029725442067) (lf 50029725442067)) (lf 35737953542169) (lf 16175079633) (lf 69826438291535)) (node (node (lf 106113677893785) (lf 131953878499386) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 105181121531399715726917660) (lf 208915598639164)) (node (lf 89464347826477860678582308) (lf 9445602264933327044768) (lf 123709890896033) (lf 3293453))) (node (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 7315628109) (lf 7315677227)) (node (node (lf 1946378261) (lf 3473791) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 122060287959238) (lf 13577312605488510992432)) (node (node (lf 11476967587) (lf 1835104) (lf 11476967587) (lf 11476967587)) (lf 9298010295745849426076) (lf 69825498701911) (lf 141304358756543)) (node (lf 8560118005452542083208) (lf 13758931139) (lf 1876069) (lf 3162395))) (node (node (node (lf 1252017190694215698) (lf 3440993) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1080969475564880044) (lf 6376005711) (lf 8389501005)) (node (node (lf 14832345237) (lf 139648178307096) (lf 14832345237) (lf 14832345237)) (lf 33539064487963) (lf 136903762043033) (lf 8892402629997261095088)) (node (node (lf 125905424130211) (lf 125358956118106) (lf 125905424130211) (lf 125905424130211)) (lf 12953575599) (lf 123710025162911) (lf 141304358904001)) (node (lf 3020251173) (lf 15503909063) (lf 61029808365639) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 972891882010476680) (lf 66528037642343)) (node (node (lf 101715094462601) (lf 3441009) (lf 101715094462601) (lf 101715094462601)) (lf 12685058213) (lf 1712209) (lf 8523751535)) (node (node (lf 14966841503) (lf 125356405981236) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 999920078253801626) (lf 1693419987324829752)) (node (node (lf 11745419427) (lf 136355548954736) (lf 11745419427) (lf 11745419427)) (lf 11806208974138999439392) (lf 53332555800657) (lf 3293443))) (node (node (node (lf 1433759) (lf 3211591) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 119860593524939) (lf 15638257833)) (node (node (lf 10404224882845128286226) (lf 3219847) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119897) (lf 5839151123) (lf 132507192058031)) (node (node (lf 864779649745649816) (lf 1572928) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399665309) (lf 123709890977949) (lf 16980484285)) (node (lf 101716168335525) (lf 5033730115) (lf 9445746397716005126304) (lf 3244303))) (node (node (node (lf 29138736029715) (lf 3490135) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 14832738507) (lf 1630363545496207402)) (node (node (lf 6241394717) (lf 98966247473176) (lf 6241394717) (lf 6241394717)) (lf 106115288703129) (lf 122060220711062) (lf 141303419363565)) (node (node (lf 29139809902627) (lf 2031736) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 52232909938719) (lf 140754602934462)) (node (lf 3959808043) (lf 125358017388738) (lf 13134568226422340206628) (lf 3178785))) (node (node (node (lf 10671562903) (lf 3391845) (lf 10671562903) (lf 10671562903)) (lf 3557187603) (lf 7449731147) (lf 68727060930637)) (node (node (lf 2214846487) (lf 1376296) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 16711884953) (lf 811091)) (node (node (lf 125906229469349) (lf 139652607492186) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117023) (lf 140202699612375) (lf 141304224686273)) (node (lf 4094042157) (lf 127008023109831) (lf 13208337187768711561254) (lf 3309867)))) (node (node (node (node (lf 11275534473) (lf 3309887) (lf 11275534473) (lf 11275534473)) (lf 7449485359) (lf 1044953874766004360) (lf 62129454227497)) (node (node (lf 101715631349897) (lf 3391859) (lf 101715631349897) (lf 101715631349897)) (lf 12819161239) (lf 1513271052884099148) (lf 62129856897071)) (node (node (lf 53330676293663) (lf 138550545711156) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 1810525) (lf 16712016089)) (node (node (lf 1035923583082487970) (lf 139654620758136) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115557171377) (lf 12986944728738332016672) (lf 3449251))) (node (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 5167996997) (lf 15638241449)) (node (node (lf 102815008776339) (lf 3441021) (lf 102815008776339) (lf 102815008776339)) (lf 11511308769138242289688) (lf 48934106587207) (lf 140203773452463)) (node (node (lf 1335331) (lf 125357211287616) (lf 1335331) (lf 1335331)) (lf 106115557138589) (lf 139103322218653) (lf 69826438225983)) (node (lf 101716168335497) (lf 6644359235) (lf 827491) (lf 3178773))) (node (node (node (lf 86321931657363) (lf 3440987) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 15906513101) (lf 1941613)) (node (node (lf 10805813403) (lf 117657945423896) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 66526426882073) (lf 141303419347177)) (node (node (lf 29140078370853) (lf 123159664394326) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 69825364418591) (lf 141304359002361)) (node (lf 102815948431523) (lf 1468220762757849154) (lf 15638241477) (lf 3522851))) (node (node (node (lf 14429642899) (lf 3359079) (lf 14429642899) (lf 14429642899)) (lf 1482805) (lf 100949364644900102929465414) (lf 139104396091621)) (node (node (lf 4228112411) (lf 125355600674856) (lf 4228112411) (lf 4228112411)) (lf 105015911211163) (lf 52233044189211) (lf 2072825)) (node (node (lf 1026919682631049378) (lf 136354475212896) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200551866543) (lf 140202699579599) (lf 141303956119745)) (node (lf 7315365933) (lf 15637995717) (lf 131407277777063) (lf 3309873)))) (node (node (node (node (lf 147339658756124) (lf 3522881) (lf 147339658756124) (lf 147339658756124)) (lf 4228243495) (lf 6107553867) (lf 136904835916005)) (node (node (lf 7969822186296669536392) (lf 3375481) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954029718) (lf 132506252353743) (lf 7449927759)) (node (node (lf 10625756950164884652056) (lf 117660227125306) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570810909) (lf 68725718605853) (lf 2072701)) (node (lf 31339370061863) (lf 7121298999747529801888) (lf 123710025113761) (lf 3178765))) (node (node (node (lf 3422740499) (lf 3490127) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 6241787981) (lf 16712016041)) (node (node (lf 837756402579759250) (lf 3359103) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622837) (lf 12617996333166656897046) (lf 1144046262788145326)) (node (node (lf 2886000675) (lf 138551351017536) (lf 2886000675) (lf 2886000675)) (lf 7084401006900703232156) (lf 53332690034775) (lf 1720444884026638398)) (node (lf 101716705222793) (lf 111063963566275) (lf 6913024067) (lf 3162391))) (node (node (node (lf 98966516703378) (lf 3342685) (lf 98966516703378) (lf 98966516703378)) (lf 132504104607917) (lf 8707854109071898132676) (lf 7584194605)) (node (node (lf 10805813397) (lf 126454038577176) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 136904298930391) (lf 141303419314353)) (node (node (lf 10773132750418941878306) (lf 136353804124246) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12953575611) (lf 140202833862875) (lf 141304358969585)) (node (lf 102266125508770) (lf 14430036163) (lf 130307497435301) (lf 3162407))) (node (node (node (lf 48930482233365) (lf 3539303) (lf 48930482233365) (lf 48930482233365)) (lf 11363464596172608782372) (lf 16040730831) (lf 139104396091565)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 12765570287955625001034) (lf 2072757)) (node (node (lf 56628003282983) (lf 131956697071716) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751483038) (lf 9371954918370892693662) (lf 9482770506747171569856)) (node (lf 15906218155) (lf 15638143175) (lf 130857454854310) (lf 3391797))))) (node (node (node (node (node (lf 548899) (lf 3277113) (lf 548899) (lf 548899)) (lf 15906218149) (lf 15637979273) (lf 62129454243941)) (node (node (lf 88520954929289) (lf 3285391) (lf 88520954929289) (lf 88520954929289)) (lf 103916265447589) (lf 16040714439) (lf 1135037413527748780)) (node (node (lf 14966579355) (lf 117659824472116) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 122610379350171) (lf 206716307046456)) (node (node (lf 11745435815) (lf 136354877866086) (lf 11745435815) (lf 11745435815)) (lf 11806208975238779568176) (lf 53332690051105) (lf 3195139))) (node (node (node (lf 647199) (lf 3293509) (lf 647199) (lf 647199)) (lf 16040468655) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 50031738724379) (lf 3506553) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023605) (lf 1080987069898670284) (lf 69826438291503)) (node (node (lf 123705863938201) (lf 136351925076026) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 12839492372788972978204) (lf 1711436585126035516)) (node (lf 89464347826474012186542088) (lf 9445602263833815416992) (lf 9445746397716005191888) (lf 3326221))) (node (node (node (lf 10403111059) (lf 3408215) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681343016) (lf 100344827939109294114947140) (lf 7449894955)) (node (node (lf 6241361947) (lf 3506559) (lf 6241361947) (lf 6241361947)) (lf 16711622825) (lf 122060287959190) (lf 13577312605488510795824)) (node (node (lf 11476983971) (lf 1867876) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 69825498701903) (lf 140203773386943)) (node (lf 8560118009301034123400) (lf 15369543875) (lf 59930162520101) (lf 3195163))) (node (node (node (lf 1252047977422446610) (lf 3490145) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1080969475564880040) (lf 7449747535) (lf 8389500973)) (node (node (lf 14832607389) (lf 98967321215016) (lf 14832607389) (lf 14832607389)) (lf 34638576115755) (lf 16711950553) (lf 9445818464107209818288)) (node (node (lf 125905692565667) (lf 131956025983066) (lf 125905692565667) (lf 125905692565667)) (lf 12953575583) (lf 140202833862863) (lf 141304358772929)) (node (lf 4094009387) (lf 118211393151171) (lf 13208364209916567371846) (lf 3522857)))) (node (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 1044949476048404616) (lf 62129454243881)) (node (node (lf 119309428007063) (lf 3457393) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163456660) (lf 62128917192783) (lf 7584211023)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 122060556427418) (lf 17249018089)) (node (node (lf 127005338427555) (lf 138554572243056) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421873) (lf 12986944728738600517712) (lf 3326211))) (node (node (node (lf 1695903) (lf 3227975) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 119860593516738) (lf 16175145189)) (node (node (lf 10404368998033204142098) (lf 3375485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023593) (lf 6107586627) (lf 140203907735759)) (node (node (lf 1008894837821505688) (lf 117660629778496) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 139100906021037) (lf 139103053766861) (lf 16980353213)) (node (lf 128104447402149) (lf 5570601027) (lf 9445746397715736690848) (lf 3260687))) (node (node (node (lf 29139004465171) (lf 3227993) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 15906480331) (lf 1630363545496010794)) (node (node (lf 4093878293) (lf 102264782405656) (lf 4093878293) (lf 4093878293)) (lf 136902151184565) (lf 1777753) (lf 132507192107217)) (node (node (lf 55528088969251) (lf 2064508) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956091) (lf 69825364451407) (lf 1153061708313116862)) (node (lf 3959775267) (lf 1630279) (lf 13134550210374361710628) (lf 3211553))) (node (node (node (lf 118208171548823) (lf 3424613) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 6375989319) (lf 68727060930605)) (node (node (lf 4228128799) (lf 117659019165736) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 1117015867454570648) (lf 811059)) (node (node (lf 810742502202319010) (lf 125359358771296) (lf 810742502202319010) (lf 810742502202319010)) (lf 12819325103) (lf 122610245099679) (lf 141304224555201)) (node (lf 7315267629) (lf 1035945575865442498) (lf 13208364209916567142438) (lf 3178801)))) (node (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (lf 3154468903) (lf 1663051) (lf 66527500738601)) (node (node (lf 6789122479188201341064) (lf 3424627) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12752191654) (lf 14027448525) (lf 69826572574799)) (node (node (lf 53330676293661) (lf 139650057355316) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 68725987057755) (lf 16712016057)) (node (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (lf 106115557171361) (lf 123710025212113) (lf 3482023))) (node (node (node (lf 1812111379) (lf 3293515) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 6241755211) (lf 16712081641)) (node (node (lf 120407194820755) (lf 3473789) (lf 120407194820755) (lf 120407194820755)) (lf 12953526453) (lf 52232775721031) (lf 1144046262788341966)) (node (node (lf 2617548835) (lf 126456722931776) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 1135028616763637916) (lf 210015244632158)) (node (lf 128105521160359) (lf 13356277955) (lf 6778806339) (lf 3195157))) (node (node (node (lf 99516071190675) (lf 3490139) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607919) (lf 14832738501) (lf 7584194661)) (node (node (lf 10537361557) (lf 119856968712216) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 66526963769369) (lf 132507057856689)) (node (node (lf 55528357437477) (lf 125358687682646) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 105784551419033653416149022) (lf 141304359002353)) (node (lf 102816082649251) (lf 1468229558850871362) (lf 15638241445) (lf 3227941))) (node (node (node (lf 14429708439) (lf 3408231) (lf 14429708439) (lf 14429708439)) (lf 33538930286643) (lf 14027448523) (lf 132507057823949)) (node (node (lf 4228112407) (lf 126455112319016) (lf 4228112407) (lf 4228112407)) (lf 104466222637226) (lf 51133398278171) (lf 2040037)) (node (node (lf 1026919682631073957) (lf 138553498501216) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 140200551866527) (lf 140202699579551) (lf 141303419248833)) (node (lf 11879686315) (lf 13356277897) (lf 128108608413863) (lf 3326257)))) (node (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 6107521091) (lf 15638257893)) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12752044182) (lf 15101206733) (lf 7449927727)) (node (node (lf 106113677910169) (lf 123157785346106) (lf 106113677910169) (lf 106113677910169)) (lf 95507501207548606221221916) (lf 68725987057741) (lf 68726792364093)) (node (lf 31339370061861) (lf 9445602264933595545776) (lf 141302345490593) (lf 3195149))) (node (node (node (lf 5570224147) (lf 3178833) (lf 5570224147) (lf 5570224147)) (lf 35737416605737) (lf 7315529805) (lf 9150666052579048063144)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526441) (lf 12617996333166656798742) (lf 1144045712428351662)) (node (node (lf 3422871587) (lf 139650862661696) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697964) (lf 69825498701915) (lf 1720444884026638398)) (node (lf 6789194545579406164104) (lf 1613893) (lf 6913024035) (lf 3211543))) (node (node (node (lf 98966516727957) (lf 3318163) (lf 98966516727957) (lf 98966516727957)) (lf 132504104607913) (lf 1695823) (lf 8389501029)) (node (node (lf 12684894365) (lf 131951596797976) (lf 12684894365) (lf 12684894365)) (lf 34638710399019) (lf 123709622509721) (lf 132506789224625)) (node (node (lf 10773348923201055662114) (lf 138552827412566) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115691405487) (lf 123710025195679) (lf 141304358969569)) (node (lf 102266259726498) (lf 15503777987) (lf 15369543845) (lf 3211559))) (node (node (node (lf 48929945329673) (lf 3359083) (lf 48929945329673) (lf 48929945329673)) (lf 11363464596172608782356) (lf 13893198023) (lf 1135039063399366860)) (node (node (lf 12819112095) (lf 139649252048936) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 12765570287955625000986) (lf 1876149)) (node (node (lf 1324083581899038754) (lf 136354743648356) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1581121) (lf 9371950412022486253726) (lf 9482770504547611443392)) (node (lf 11879686309) (lf 14564253833) (lf 1071984270166769830) (lf 3424565))))) (node (node (node (node (node (lf 141841429446674) (lf 3359035) (lf 141841429446674) (lf 141841429446674)) (lf 15906349229) (lf 15638143185) (lf 66527500755045)) (node (node (lf 101715631349911) (lf 3375473) (lf 101715631349911) (lf 101715631349911)) (lf 12685090997) (lf 16040845519) (lf 1957999)) (node (node (lf 12819095703) (lf 119858847760436) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 122610245001371) (lf 206716306915384)) (node (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 53332690018385) (lf 3219847))) (node (node (node (lf 647215) (lf 3342661) (lf 647215) (lf 647215)) (lf 11745452199) (lf 120410416439491) (lf 16712016103)) (node (node (lf 50031738740763) (lf 3539321) (lf 50031738740763) (lf 50031738740763)) (lf 31339638497305) (lf 6107619411) (lf 140203907735783)) (node (node (lf 123708011454621) (lf 138550948364346) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472891) (lf 123709890977997) (lf 17249050845)) (node (lf 89464347826477860678565896) (lf 1597507) (lf 8302034753247350751392) (lf 3162383))) (node (node (node (lf 84672462880915) (lf 3424599) (lf 84672462880915) (lf 84672462880915)) (lf 11216124826914795126824) (lf 14027432139) (lf 6644391979)) (node (node (lf 2214830101) (lf 3539327) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 118761685827734) (lf 13577312605488242360368)) (node (node (lf 93469629776035) (lf 1884262) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 69825498701855) (lf 140754603065566)) (node (lf 8560118009301034107016) (lf 125907840311491) (lf 59930162274341) (lf 3244315))) (node (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 5302214727) (lf 68727060930661)) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (lf 34638576115739) (lf 15101272217) (lf 9445818464106941382832)) (node (node (lf 99517413531813) (lf 136354072559706) (lf 99517413531813) (lf 99517413531813)) (lf 17114341567) (lf 140202833862815) (lf 141304224751809)) (node (lf 7315234859) (lf 127007486173379) (lf 13208364209916567371814) (lf 3162411)))) (node (node (node (node (lf 13020446866) (lf 3277117) (lf 13020446866) (lf 13020446866)) (lf 3288719399) (lf 1044953874094915720) (lf 66527500754985)) (node (node (lf 119307817394325) (lf 3482023) (lf 119307817394325) (lf 119307817394325)) (lf 12819308695) (lf 62128917192781) (lf 7584210991)) (node (node (lf 1318945) (lf 131953475846196) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 120960977551514) (lf 17249018073)) (node (node (lf 15503515811) (lf 139654083887216) (lf 15503515811) (lf 15503515811)) (lf 141300197744829) (lf 12986944728738600517664) (lf 3350935))) (node (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 1679437) (lf 132506789388457)) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023577) (lf 6107586579) (lf 140203907735727)) (node (node (lf 1008911880453079196) (lf 119859653066816) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100906021021) (lf 139103053766813) (lf 1153060608667254972)) (node (lf 101716705222823) (lf 5033746499) (lf 9445746396616225063072) (lf 3293455))) (node (node (node (lf 29139004497941) (lf 3359067) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 14027432133) (lf 1630362445313294378)) (node (node (lf 6241361941) (lf 105563317338136) (lf 6241361941) (lf 6241361941)) (lf 101716973658265) (lf 66526963769431) (lf 141303419363561)) (node (node (lf 29140078338083) (lf 2080894) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956079) (lf 69825364451359) (lf 1153061708313116862)) (node (lf 10994520702001000833058) (lf 56630687883331) (lf 13134568226422339960868) (lf 3277089))) (node (node (node (lf 14429659287) (lf 3457381) (lf 14429659287) (lf 14429659287)) (lf 3959840787) (lf 7449731143) (lf 68726792429645)) (node (node (lf 6375612447) (lf 119858042454056) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 1794139) (lf 679987)) (node (node (lf 1026915284316102818) (lf 126458870415456) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 12819325087) (lf 140202699612367) (lf 141303956250849)) (node (lf 4094009381) (lf 14027382981) (lf 13208364209366475784230) (lf 3211569)))) (node (node (node (node (lf 630813) (lf 3408193) (lf 630813) (lf 630813)) (lf 4228243499) (lf 5167996995) (lf 66528037642281)) (node (node (lf 7969714099905612644488) (lf 3473779) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12752191638) (lf 15101206735) (lf 69826572574767)) (node (node (lf 53330676293657) (lf 105565599039546) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 53332555816989) (lf 141303956185273)) (node (lf 26940786663461) (lf 141300197728441) (lf 141302345490653) (lf 3547567))) (node (node (node (lf 5570207763) (lf 3342667) (lf 5570207763) (lf 5570207763)) (lf 35737416622121) (lf 7315497035) (lf 136905372803241)) (node (node (lf 120409073901723) (lf 3506557) (lf 120409073901723) (lf 120409073901723)) (lf 12416622761) (lf 52232641470535) (lf 1144046262788341934)) (node (node (lf 2885984291) (lf 131954281152576) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 1135030266232406172) (lf 210015244632126)) (node (lf 97318121808009) (lf 13624713411) (lf 6778806307) (lf 3227925))) (node (node (node (lf 99516339658901) (lf 3178845) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 15906480325) (lf 8389533805)) (node (node (lf 12684861595) (lf 123155503644696) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 1549291054346977304) (lf 132507057660081)) (node (node (lf 55528894308389) (lf 126458199326806) (lf 55528894308389) (lf 55528894308389)) (lf 11732417495893935505438) (lf 123710025195735) (lf 141304359002337)) (node (lf 95669055742114) (lf 1468229559387742274) (lf 128108474179749) (lf 3309861))) (node (node (node (lf 963857191877664914) (lf 3424615) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339638579237) (lf 14027448519) (lf 132507057823917)) (node (node (lf 6375858207) (lf 131952670539816) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 51133398212635) (lf 2039989)) (node (node (lf 1368103) (lf 139653010145376) (lf 1368103) (lf 1368103)) (lf 17114325167) (lf 8265145767599913156766) (lf 9482770506747171700960)) (node (lf 11611234469) (lf 15638077639) (lf 131407143297191) (lf 3195187)))) (node (node (node (node (lf 1679517) (lf 3178821) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 12175256455500821782594) (lf 128108608659625)) (node (node (lf 7969822190145161560200) (lf 3424633) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 16174948557) (lf 8523735119)) (node (node (lf 123705863954585) (lf 125356808634426) (lf 123705863954585) (lf 123705863954585)) (lf 95509714830349899919622172) (lf 68725987057693) (lf 208915598770268)) (node (lf 57727649128485) (lf 9445602264933595545760) (lf 141302345474265) (lf 3244301))) (node (node (node (lf 3422773267) (lf 3211601) (lf 3422773267) (lf 3422773267)) (lf 62125695672361) (lf 6241755205) (lf 7449976907)) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (lf 12953526425) (lf 12617996332616565440534) (lf 1974385)) (node (node (lf 87650737709102135901454371) (lf 1753174) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401697948) (lf 53332690034719) (lf 141304358887647)) (node (lf 8560118009301034123428) (lf 178125984538690) (lf 811075) (lf 3277079))) (node (node (node (lf 1237015) (lf 3342687) (lf 1237015) (lf 1237015)) (lf 864788446912544936) (lf 5436465227) (lf 7315693645)) (node (node (lf 14832378013) (lf 136349643374616) (lf 14832378013) (lf 14832378013)) (lf 34638710399003) (lf 16711885015) (lf 9445818464107210014928)) (node (node (lf 95119098552483) (lf 139652339056726) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 123710025162959) (lf 141304358969537)) (node (lf 1417261) (lf 14430101703) (lf 1062977070777794724) (lf 3227943))) (node (node (node (lf 84628054252200188107210772) (lf 3391851) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11363446580124630417428) (lf 14966972619) (lf 1135039063399366828)) (node (node (lf 14966595743) (lf 102266661453876) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 12765570287955624935450) (lf 138555109966004)) (node (node (lf 96218610196643) (lf 138553766936676) (lf 96218610196643) (lf 96218610196643)) (lf 35738356228145) (lf 1843297) (lf 9482761497348356702400)) (node (lf 12685025453) (lf 14564335813) (lf 127558852591782) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16b257ccaf90e052e2657c89a8970f2be43824b8585a20e6a594c00b008a2ca25c1c7550d4e1d1a424c4b90bca275c4244b818d322dfe3818b7d94321cd25bdcb3d0e692bbe3158aee96f328dc3824b778d0e1cda5bac34705292dce345873696e32864382488d911e22325b7c89d0e152db61a6873696d719545b34b698c5a1ba25b3c5b30b951eae3d5802895ef2bdc3814793822e163c3c9870a96cb1d64568486590ce21925b1c9e90c952d8600580b916512d7e32b86c296bb0c243914b5b86e21d225acc8af0e3d2d5e0a281d696ab26945a9c66715ed2d464fd88ac917722ec443c8bd110d2d3e5548722969b1c7c5a5caa90e691e6654788bb0f3222b45a4c6570e3d21862c78723146a21825a3c6890b7217925a2c3cd13552d0e0ab89f89683055c2e64a9195221c0a59fc6530b912a46548889a967b230459dc8a110ed2ce603782bf01392cde037809c913f0c0417548918f32224437847938f26227a59ac15705052cce1e6840a812f025c147809e9663090c361479b8036107c418879a95872b0c2e54b2f93b6172a4d6c6f1135a1c22596c18f0c012cae0c785fe965310a4288481b918e0e1c3cbc79710352c9e35e86e6964b1a642f24b238d162c862a18734963f26bc5854b1d832e1b0a58dc725135f26bc4364b198c0e1c0a58bc6990bcd2c5615a83a4962718543814b11831e051a587c4a90f012c3629c8508961719743904b098b66195430885c88f0b22ac3c249cd939a00a24e3c01b138e1f6a583c6510c9610dc20f4b058c721ba2581c04f04f92c061528267060209ea57fc79b00352bf61b3874895f70c4c1528723146e1c1a57cc65715ef26c444f478385561c1a3c0c7830f012bd632e871e95e70c4c3914af1883a10644e44831915220c219fc3b708920f2a19ec33f003a0cf2541c4a115052bbe15e8aed83120712511c33914452bae355818d0bf52ba615e829495cf049c29985a895cb1d1c3a5836b13e92ace1f58ab295c7116401185330d092b861f48adf8bf2132c35586a915bb01d40184adb88aa0f2a56cc6ab0dcd273e29789ce95af120423a86e695ab0da43a7c6af0e9d2b4e35684990dcd2b461b3874a959f0b44094809c959b139c2d64acb87c217e2564c55f0b492a6e31185fa9007200c54d8704958f09741ce4ac5854a1c1a561c9db0e052b0637482250dbd2afe1ef84c6957b230455dca5b0e052ae62af8ab787be132255ac3e115671aa42fc4ab180220272557c01101352ab643486910f3222ec39e4aab8e3e2aa650b88ac954f22844234aa5917a210a551c9fb10d1204601483570f5a22144084aa18cae1c82532c46314c92a7e1648a40953b0f8c2084a2b859228aa54dc797114d2a661f184ca90bf09441cd47b190be1e3e014878f0f612a5e1a38a6e952b0c241754a9395121cd2548c79911762a3e3458734951b02e417e46758cea008a3f2c7970fc92a2e35187349513285c4344a8794fe1c8a542c6790dd12a0e33a86e894c319e45304a8186ce28b253fc9af0ff929f634885b10bc929ee2d885ea94f316e42f34a778b621a4430285e694eb0d6c14b4a73831217ea538c37105ed29be2a1873894db15cc535c6b10e8d29a61f185f8944306245104a67845a00c23c9c79310c5299623287348ff722c43fd4a638aae1312435c8b110d5298633d80228f83219c3e04a1b93521a4450d4a05940a1cda52fc6910e6d297634c85ee94b71e4c44f4a598fda1f0e45487c294af227c450881894ab0f8c2634a538d3e1cda528c029015a1ea43e2c8ab0f89293e333860513f129361cb82f69497150c524c6990e69291e19382f6948b12e4237873494871a5439a4a4184ba0e8a51fc5b91146275c2f347e386061c8a3cac7950fc528f631d8a2694771a9c3a44a398e4628de44e8a35916222ba519c189053128c61b089c0945f14f439c4a2d856a0a5a515c25d074928a63cb8802944f137c38c47918ff61e44512c89d0e0d288e19b802294430adc14c4a1f90de1ffa50ec6910e16286e39b8a199136285e45e88ba942b1794509c9fb1135284644f88a11115283e2b584ca941b14543914a0b91761e6444d87068fbf22643ef4a0985d2201e3cc8806940f0f4425c84710bc9281645088c094070f8c2ff482d913220b2500c6990e6d27fe1e685e493b327643fd49fd84ce0c2413d49fb917a21ca4fcc5b10b9527de10681ce93eb12144f349f38d66121401849f18b66195432549ef830618a42ff49ed8b66197432449eb8b6619744de864913d322b443ec8bd10f9279e118803093cb1d6c3a349e38b6619424f0c68912dd277e35689dd8eaa1d1a4edc86b13b322c444e49d7911e21e24dac9b5000d27561ba85750ea1274e05c850c90df1e5443749d1899a130c4cc49cf8a5a008a4e6c7a90f0f006c3c3879c93971a242f347818f02001a4e4c00700361e044e3c8a90f35271630885ca93871e9c454883c93830c8417b49bf8cce26f6189872093770f8c26149b987b226de21383ba936b00a43c288ab0f5126ce3d4802893631c7c4d7c793116526b644888bd113526ae03784c69353182c38249a7831217fa4d2c6110e09268e305870293432434305890e933f251c3058948933b26744be89850c0a262a4cec99d12f2182c4bd499d8c0e18444c1499b92aa133c4b649999296265e49f84cf1285) (ReplayFast.packedGroup 6 0x1a3c4c789000d2d463028b50972f16c45cb4a5d8b7229725eec2d717b92e8615f8ba0968718245a14ad58ec62b52573c76d15cd2b162678ac497b307dc5ec49f783c227da5ccc449173130b60fa82629857045c15183869853039429b8c2780420d12612c3eb0c0122ee45d87369847048c1d24c21890e11e43734c1f8dc211ec37441b186b606c260ec0110821220e44788829837195c4574c1989b2130a60bca5b0e0d3056008809e9827250c4a5893f133230465058b208ffb22843fe4c0f8a922502606c64b17ef227443fc8b110fd1ea6069839e8f3b2fec34f80290f5222ac3ce8bf70cca198c00d4c0b83a208ca604c3c5077522be38388af1139301e08282f6980b129c49f407f809601fa601c0cf0e451e9e3d38028980307ec0eb4bff8aca1d325fec5610e952fee28f8bf986361c8a5fbc7210e3e0c6c18c851d00352fd62a38738809f013c18d827c97e7033c13e47a3803621743d14bf18a92129c25c4bef81c6169a5f6c51512812fae37084530dcd2fa607f83a297cf049c1d047858f0a001a412c85d10492f9628a8b4897c7251c5f0c699129d2f7e00d83bf0f3e208e44c8822978705245e14821915620825eec63b09d61c625edc3cd09792f660a1817297af004404a4bd583ee075a5e9c14505e92f4628a871e979f05dc0df4bcd8cae2a3c5548720915f22c4457872097972a3c4a44bc38ca6177a4e1c493138600a25bfc53d16fd2eee25186e896b30bfc1ce4a3f8ad61d42421c3cd1085221e07c80d30259211e06982f69087122c20547678d86052411a81bc83630af414a8189128e210c4a58bc30362180c3b386f50e322514302894909ca13ac12e8bb48ecf06c415e82950312251c4218bcb129506c65e18767127e0af453a884312960a540c28a3f129e2d640c4894702ee017c42388870dea06c44a4863704ba1c641ce808901ba139409641b1910e0af453a805f052a05dc0c489471086252c0c28a3f129e2d643b3893f108e2f0c4a28bbb10ea22c445781b10e3202243798077129a011433382f705fe1c820d8c945057a0a540d8839d05fe0c9c4a686670e412f0e15e8a751086252c14a8189128e03ec4438bcb074609745e14bcb8ee22f0e4a4860517731bd44a248878ece24fc15e8a751086252c14a8185147e253c5ac8189128e05dc02f884707460e7c11a825d05fe25241938691129a1bd44a288778cce2f02423c2bd0ee21dcc5dc89491286230434885431142211c43b84bb0dd6179a3b3c2bd14ea0a540c28843129628fc4a78189128e06040bb807500e600c43b3800e90e7221c4394bb587460e74551c0dd02591d9e1f2863b09be16e438c84c30ee21d9c37a847f129225341dd89450d22181433383bd15452d6615e82950312251c0c0818502ee0af45ac893f17962344266863b17861c644a287710b622ee44a488c10d2218145da4bcb899a13444a18773178f18ec38c4a3f8ebe28fa5acc4cd057a01d403988790062003c4a783e5098611e431d85b90e3210243b887670dea0ef44a4894d128a1a4433386051545210e15e82950302061453a8701108613345ac893f1332134c468806900222e84094800f013e00c41ec8497082206c41cd8321064a016a5acc4cd00de01d403988d10062003c26a83e51286157c261487980ea01cc018800f0ae60f942614843908624fc15e8295030a29d403a8031030201cc00783e500de23440c4894710f2180c4cf860704ba12644a286fd078a240c1dd84090f06120456b842709b22274371876b1282250c4588653129a14545ac4879857a0a540c48947108624fc0c28a7500ea00c42dc81770e06228c4478879178e253c2f382bd052a06245e4c699128d2f1e2b98bc8947f1d243a58487021200c2421ca3f129e0af414a8189030a29d44218603133e1d8c12e83a315a603ec0184843947e253c15e82950312251c0c0818502ee29d402f87031146226c44788bd10f2210c5e3810114e20bf419181d6978f00c45e38bc98ea21a1c53c4bc78a7215bc25d8bc5894e250251fc2bd052a06244a38699147d2efe3ba84a30dcd28fe15e82950312251c0c0818514ea28fc301899f0c0e09744a286fd12062efc5be878311a201a40088ba1001e00c41ec83c5093210325dfc543177e250c0938775094619d43744bc3857a01a40088ba1001e00c41ec83c5081d28fe14a8177147e1c0a5e0c6c30e4228d44444bbf8a72150c2a4894312821dd41cf83250646008c25085270b5519fe46087348ceb19dc33a467d8cfa008433f4829915220a25dec5cb0b9e16d41df4bbb8b621a442f34bb98ee21dcc3af89491286253c5908a6f0d220d1c4a38bb783120a525dac8a110ee179a5d9c61316612ec60c7829c975f0f842ff4bad9166218c28f87230192163a5d5c5530e712816502887697530dbc4fa45338a6214cc0114ba78a82164c5d2c46109710e3e1cb838f05290cee00f802106752e8e085837a97430d9403582969127224c3784b9f8d5e0dcc3a44b9d84a61abc3734b9b86f21d2a551caa30bcd287e0ab8a1f16851e9e45487a6943f287c13d4b99876e10a25cbc5e515472a8c2e44b9584ce09ea5c9c37105392e463a987469363090c364486d8b9226c44364b8f8c0a17225c6c8a110d9212e4258867118a1cd25a0c5b10c122d025a8c66714fa2d4438f4b8b89b2)) (q (ReplayFast.packedGroup 6 0x198c2df86488c8f1ff44338bb88c8b15146558a650a3a315c2c943d7901622cc46083d710021f043228b5d0a3a0c243908bfb09de019403fc7f90e6901961a9835504ce15142a185850f4226cc3e487bf0f0e079c17680ad00ca01fa322c8b316ba1474184872117f60d34277892b11a21f2c65d893e888b234465e893e87af22cc66b43c18612099c1eb88b30ffa09f445b8865115a285c52d835306aa336c4a587050782185c00b851f018e11142c8847394ca270a222c4d5099a14e43998c13191623421e0c30911661ff4433826704fa31e445b8865115a285c40388b506a60d541e0851d0b021e1c64b8734878313541a6835306aa0f043c387cd136604642a28a650b210f0626a835306aa099c18483c10e6a1a7c3d087b900a200dc01a86f10c8a0bb21e0c4d506a60d5413383090a8a161c3d0878f0f72209c0288663000600dc01a83c10de20bb4323844487af0d4c1aa826706122d745fd87210a3a334c3fe8a5b18f209f43c3878d10561ee466d85810b16252c26a8051000600dc37889b30e0a133c30783d70f3a190439a84731189336e383894a99af23045ae851d17f60d4c1aa8c790f0e26cc2a28cd48ff30d4c1aa879c8f97150c405834d06a60d5413387cb19a21e1c63c81e70ff20bb455280ad007312ac01c84ba99a723045ae835306aa335c6694cd984ce31e413e878d006a1f240564cd386aa0d4c5fd88c116ba14746698cd499af160466ac79d0e69334646088630f9a33444d94cd386a60d542a289b312961e1c3c8c79119251f2e46088630f921f0c3d087cb0a8a334653281190b25282663c81e714121fe2667c6350e3129162a88a44999b11bc25c4ccb8b1e1cd42c6810f08ca0e7c1d187a703fe1f2c1a180bf023132ae2a28caa98c7318c4814cc998761632663c90f0d222432662c539195916d62db85b50f09330e3298b6698c7318c4a14cc18d1625c265fc4df0989019601c8064997b138c6454cbb85aa138c5d0806f098a0a5c2b48cb986c600c265bc89110d2172a65ac06f14ab138452a4cb38d322612658c3eb006132be29c8c8a843308644e64cad80de13842624cab94ca1632654c68b12f508e636186c1047230ea653c47d077210a2652c30102260e1a631cc5918c62532651c0ff0741328613e80c305d5327632584370ca11ede44e88a70ff61fdc3cb87b698c7253c475894b05521be44a2861510061c141838305113a226c435887f142e318c2a38545193a1cdc1a982dd1366327c3c346698cd2123c3604c9f8b66197c3254c9d91d61be44a2815718cb16cc3508c648f6f099c1a683010f6d200e0ab861510062e5264dc1570b9d1f1e4638797117e1fdc46087fd04ce0d3418087c694a3086452847b784fa0bac1c28c2b070e00d4060823700a21edc3d54c9988fe2e6264aca6f192a0baa64bc69f136532563e888c699270aa463cc26718f1318e37c89450c2a318a648c7050c2a323e37c8944991b12bc3c44c6382ae16cc1548705113a226c43587fb142e172c6318b94991701bc2624c898b7e12b44064c8782f605e44da4c858f4e207a641cb7d0e093206154870698ff090c1c24c7d857e31ee037829698f30c1463bc15304f531d6414881e98e712bc25680a7136931c64188afe98df1cd45478699130531b637c894c98d71e5c4634c6984860a841c247c784fa0bac6158387018200d407480ad00a21edc3e34c67917e1cd2632c5cb1366197c3c34c638e721cd434f865f0cc20c1c630c35506a6273262fc2ff04f502a605489c892c725b44aa853b12c531762dc897898b7099c4064c4d989a02aa62cc6f31299315e08c8c558f1a1f3a629c5b91019241e483853b120931464a18c4f928214ec49f4c4d8f8a26ca625c4a70975312662482ad054a2392624c8e905522402623c739069a24aa42ec30110b925ae4b58c4712c215244a94c478a7a150c4a8496b92ee257c29d896a988b25cc28a8966988715cc620c575006130fe23c8483082130f64748613126d30ee247848d13990ffe1ff84030dc530e651b8b0a986f08ac1178146986b06343004c338c4617e2618c6150f2530be241847f077530b608b8590962f16e458b48bd917a29f632e8980948f263c4c48a1f8d12192250ec105017522f64558980916316cc32e85c8915716cc2e448a98cae19744bd48a1805615ea44cc6130c2e25f244bc96d09aa236244ac073052d224e4848905099e2442447c3090cce219c53f872090ab050c42a48858c2e1c12433c15713f9217613382a102ae09ea42ac1f702d921460aa89f8909f182450f484d8c16287241dc60514f920e61ad8a46902b087c616401b902a006a003c815000d1fd640a87f48fb320543ec402990ba00a23c5c85d0f1520d642e88348f4322143d0478d910a1e323c4c8990f1120ce44c884c8fab22643ea47b791321eda138c8ab04e1207645588328fd322ac3f447b591561ed23f3c8a90fcd1f6e45487da8f7722a43dd46f191421bc2406c8b11125202645888508fef22c440447a5917a1e923e9c8bd109d04fe40e813e8fa32074406447390ce11ca3d7c86710a9111644784448de3225437847ad912e1bc2239c83b08e5111641c844484e31fdc138413f8fa604fa3d2c7d1027d00a63d780288f431eb4014401b8f4a006a3cfc79f00351e363d0801a800f1e34003478b8f16) (ReplayFast.packedGroup 6 0x2ef2671c699121933861a4834b13693326019894e98f3123c22086c0979b0ef458447cf8f9e046a5d3c7fd04f900ce01989428ff319ac36047c786122f32019c03311d5105e5b98309117e019651a8aa0806733240328033082e31e43b887f9174e24ac15087c70e72111653784448ff30a9c5d3892b0ff21f1c39c4c7999c231e42a184458a72111263cc30918f21ce2670cce10ff21ce2405ca7f16b91fe6153826710162e9c3fc4ce1861231e645f8bcb946a337220bc34d12561dc45e585390a86105c22247ff94fe09f220bc267054e202c18487ff16ba22cc45a87fd110627f413e8c79082d1ffe13382a710161ccc2a2851d0b061ffc4a44bcb97960c2439089490cce2ee25e5c8ad142e2f2a66fc30919bb1c8466dc6571291336625484b8900308fc33686c28fff28246308801047e19b43ff888d0d89105e025814b082d334e1848aa0999331640324c9182ee29da634c071052d31561a68b7291df137c4dd4801854e2c0c63c87868f7b0d341808c688f770d3439c465988ee12921e0ccc90a1101964a5894300ca086615488ea80ff1a6447a406591d6196403288bf146a2d741e087bd17d9019601986590e361dec1be87bb00ca23bc28a8ba716ba0d1c1aa83531166296c03f406589de0194537873914a623b429c854704321c1c3e084cd1916232210cc8010612227451a8b5d0e42147410c47bb8cb20f045d387ba8cb319644a5894d1182296c47582a91921145e28b8cd28233163c2c680eb0232123c62a4cd7869a33561808c2a99a7029427e4cd189fa10d42814ccb8d32261a62bc69f18ad3326082850e8f9f1e843e74cbb9732143a632c5930876163a1d9c1910c0101860308785095220341d984b898c7062c14a4bf384ce2fca62bc1570c2a319232cc65912851ede30e8a688cb300cc32c87b718c52fce1838bf28f6f23ac2c085830a8a151c62b82a7129a252c3c88c81113a228c3db87fb111a24ac581876b1292185c5b9873314121b04650c4430f0d325e34589488cb300cc64b865911d61ce41a6835306aa0a9c4a6894b125613543c187910ed6227445289490ff621945818cc88cb323ac2a28547054e25344a584d50f061e4444e88a30f6e1fec446892b0ed625245818b730a8a151c1a987330f4e1962581c267060e2c0a32cc94b0c2e2bfc32c8238992f00cc62b8c638e720d344a6892b0ed62f2a62bc5391827150c4688cad127d1e461548790806700cc48141e786161c840f382e894130d541a989b290a319c4428464789aa1c1a2f1c73906a60d54391871f0b1a32ac185843d139900ce019894e897f133c4af403391d6191c0198c6305520a9c25f8943174e259c46a8c1317da282225fc9430c8e0a9c15082a9053e00cc631835306aa0d1c13382db0e36252c5f68b5d116622b445b8aa7142e21944a0853d0e6a24ac4688ccb099a1c6414b805f00de24fc25384bf0de2189c2f18946982714e465e896a8c8f191c475407f91e21c1c26a807e8c8f191c4a144f3913a226c3fb8a1705d613cc39c46478066191c6314ba78a2a14f4504cb5d15521ce2323ca09128214545ae8647116529464a38691129128264a0894b0a2a14f45ae88b3115a296c50b87070e0a1cd44cc86030c1e1a1c5348946806700cc4a7454181ee15044d949c38b6218242e640338066250a462c5210f1a216201cc4430a42216c332801a8067318c019803911d5219e3cf87d51616057210cc267113a226c3fd87f7142e2e54174873703e20862403c03500a120061338309100d1f0626a878281e3124c2c9403989de099c18487bd0f820a7c15082a71256234465d893f0a8629bc46088bf0ffa2a9c51a87f716ba2fec39082eb0a3a200457f878d0f3e1f0c3dc8039099a2ee438c86670c6a252201cc03900a202b414080f1029612f425d83b10f11201e5fd88b3115a1ff44038ca08f8313bc133886714de1ce43e0880b0ff1219e32388c090172fec53f804e8ff315142a3826706121fe445988ad0ffa201c50b827d05d60ba439b804b14a11fe62a2854704ce0c245ae87210a3a1fe43c389b30d421cdc46088bf0ffa1fdc66c82ea8ff3099c50447c191a213bc222893f0a7232ec39c87c712551ef627787bb92960aa43dd87070e0a13544cc860f11a232d44a347bb84ce0c2444e889b146a1fec3fb8a1716ba2fec17587390a3a151c66c4033806623aa01ec4bd097200f40314065869a0d4c1aa8347061201fc26a8707113a226c4528a350fee285c3e08b5d17f61c8428e806519a901fe47488c9057e01fc2678c7b11d901fe1848707113a226c4528a350ff6285c4328b5d17f61c845ca851d03e21912019cc630ff201fc153829f069a0c2449588d1197624fc01984cd0e322ee430186350c4e055c4a489470cce27e44d787208067150c1a6892b06a60d541a3826706121c6c16d87bd116622b445b87fd154e285c43287351996147428f864502a60a0401980510f661eec3d3806308de12f2019c033095612ea322c7870c8a26ca3dec543069a0d4c1aa830916ba2fec390851d10021e1c3de87cd19a226cc08c8aa719aa23144328593174e11842558063097920063388bb88ff3318c03f82a912950f5e12d86e880ff0f041eb8647116623045ae858100fd0f5e32383d68f971a7c3d3441786a60d542a287330f5626cc3c48787082e))) (q (q (ReplayFast.packedGroup 6 0x358e11681929ac3090c1898bc09abf28d440b4d5d84d620326adc19305392bf63b18afc9aaf086c6ab4d59827a04d413d49c7938e05f26abc20f070931de1878c769aab0dcc17a4d53861e09ec0f483849aa3133c188811514ad353e23685e49a9b0c4c1c24d4b83ae0bea52bc70714ae0e1a6a4c73914a61552667c771199d351e27287189a8b1a2c4f84ced887e1c7a407c31919d90c7e18f878d101d2b1e3b58ac69a8719744574d4188d634fe1d5841e9a7b129c6294b538c222d4c381431d8f1a203c18e4d1d8056347269dc9d7114626a269cc891113534de19382f49a6b0c8417a4d33844a0982652c34b194934c61aa8bf49a5f0e2406483849a5b1d5c3a34d2b8d2a151439a4d298ab61d2a55dcabb1165349e18488ae9a4b06141b1829a9a470d9c51d4d218c2a055c597cb2f0e09347e2b289de8cb3103c32c84129a3b00b435c4d1b86c21d7c3a54d19912222b223fc47f0a1d2d9e0ac8b669a2f007c00e86849a2b18d42094d13879e0f444da4d0f8de23406459872099ff128c20843ed876a0fb2672c2f703f20bf2668c6c114221c1210ac2150276073a661c2430c2e1b1a647c3130542055c5734c6d8c2616cc34585c9172f2ecc435888896a31244672883e963b1c8438f8317062a10ec67e4ae7971a1ff42e58ac98dda09ea54ec0ff0255298e1b882f490e710cc1df47ef8a1a1444072844b00451f5e2db82691019160e33385b10c0a1a443eb87350fde17945cb8b5110ea2cec21f886b146a222c4fc87210d8203440f7801b14ca160c42084908fdf1a443eb873710e61cd430285b10cce1fbc4458889171a28d44fc85c90e3e1c844e5c43f01a207bc4e5482190420efa4ecc2bb05291fbe34887d70e6a11b439b887301ee18142d886670d821e9c3c7883d105e1fbc2e4886f116a1c7c21d858309211fbe23683a908720f4c2a184908faf1a4430285b10cce230445f88c3171a2cec51a888d13f2172453b8b1d0e3e1c8436181ef026a10fc10780d10f0e1e8c3f787d7048a26f40ad49cb8f0e16d2439c6910c0a199c10d821114ee21cc36148038ae61ac43a847918eca2ff22dac46d067b03dc4d9404b809609ac13e42df8b72272a030c6150e0900e616f83090e66332401c85b5067a01842738802867b0b6c38d833d0eea252c18484cd1902227451a87210ca6226c50b87910afe128c31686df0d0e343c39a45b585be0c242da85a1129516d64a285b505be00e41a3873319920b6c38d833d0eea128c46882bf02520e8c2d781ff01ca0d0a2ecc54d151516d616d82df0e3600e419e807900261ccc2da8cc880730b7c3998cc900721762401c8df11b21686154880280c30c2415385a080730d3449583470eea3404266830904ce15fc153894b19021e44687889d113628d43fd8aa5142e13645ae8721160627f439a893f0072052c03046eb89521e122ecc34d12560b7c38d873319921bfc3ba834719fe004c2dac775094618b420985d907921b7c374868704b6008c09385af0b5a144c29c8b4b16b916864a5880312890e4e24d8ac885bf1ccc664839305bd0c1e272876f060d0e4e379876f069a24ec27283078582333a182c39315050b7e3998cc905be0c144a6894b05fe0aa418344418a9a1cd2182c94d12961334640889d10d61da41a683470df224ac4a281570c2a330c39785a10742096c29942df92960d343998cc905520b7c29c894d12562b9c5308305060f200c6474305929a1da4154834d068e099c17f8307060a1bac37c894502ae1854382889d10d61fec13f804b0e5e14a44a0854d141231842da85cb088217323e3c89d0e090b7e154873319920b7c40187c688df096c372406189a6129c25d84b900c211bc50442df85520d341a382ff05be296c64087050c06183c375894700f2134c2518013153a24fa16fc2ff069a0d1c16f86eb929a2344495876919fd0b7e46087351102214c16e82df060a0c1c1a689d91902134c531869f0dd5298e16d8a6293b323044ec46eb98c2334437584190c9e110c27f4a63929a24ac4a0893f0ed2155c53149d9913a21ac39a8305060e0d5462b87c798da2512399c04d11d5105e4ec827c84931844479406582720572026c24900ca2524026841683430314462404d92921f1c68987330612099c5dc81570c26199c3908bc1116622d4456823f171a1ff44468a170b96326c14081a114ca10e45048787009a16d2689c949111e2ee2688c39f04421b160ff826080cb019412441a18d82068436240659292252c18482a9110a019444e4d0f913a28d45ae83090e42110c3fd82a917e631842a680388f8f1f1c4a44d0d8a32146c63047d18fa222e23d8ca5b0e09069e30981a68aab1ec42aa424998b209244754d0b8ac6157c0184d0996122a245474d07911a1b02682c3531a071a5c39b4d0191a233fe09482bf073d2dae09484dd167109264a4894b04922532531cae70a5233fc28681210176011453142498552221444e886b0c2e323c0d3c15716d506960d381a5041e092267fc5290aae16a267ec4910036210267dc6550b9133e615482a1127133de26c89ba99eb179437584b899e71474335871e99e3147c186872299df0c2c676c66d0e412c7653b8667163a27e2664ccc9120533ae0f8872099d30c2c3904adf8c460f8c56f4ce780e6003a65cc36519713396410878702aa) (ReplayFast.packedGroup 6 0x172259bc2c3166d3ade15289a89d6b099c1528d399a7226a26eac5b31ba93ace151804a9d6315bc757c57100613ab63a48e2905393aae07283408f9b1ed43e64ea98c4e103420484eb00251b3636586cc9c670a642ff8e330bf53a9e26689a30d7e1c0449a8707054a1c0c4d086fd13393a962408ea38a22283c2848ea181b2394a603c10b180d1cee39d8b3d1bed2cbe3088b2e9b230b4c3b88d909d3f00340eb4a038c56280a74ec07305393a6e0b18c369d331acc3a84e538202394a74bc2930c013a5632b890e9d2718642fd4abf80de2afa748c55f1c6d38ae31c8e2a9d1f042c081850c9d1b2d244874e8b862a09041c24e89825216b2743c6ad0e8d3a16008840a9d07093c37249ad8b6626b2740c25b07490fb637086df04b612842998a230e5d06ee1f681bb002539fe05a8bb1001d39f61608e7b8212042c14b4e79830a2ba273bc1c90c9539d65b68aa91bc139ce0c181c296972d2c57a49bb89be26ea738c10b0bf617e42418a669cdf243c34589149cdb080c17a4e6b832217ea734cde11ccf2aa43dd4e65831a051a731c6f71205398616287189cbf18d425184e5199e169416a82d30026345668a8411076a2b6a72ec63509ca102272dc379006126ee4dd842c9cb3346438f4e55923e055c4734e498a22142406c80ba885b130c2628e51085a392423e8e551c621d4272bc01d0a6d395637984c3098a39442168e49077211f43af86f70e82395401586b89cab00c41158429003e008422583450a1a0bd4729c045017539463a58e330e8d10b662c84c30dea10b44548e50885b130c23e83b9085939465dc8c591c92393438f88b316760f344a389490c0a2d1a727c5b1171d223e447892a9c9b2fb44a143f587ea0fe422d4e49898a1d7c37986f70a221424080804501b230a405d83df07b639240184e4b889610a2724c00f06e6391e0ea82f49c8b390c288850901b2114429b4e4388ea111c2524aaf867e144428480d908aa14da098c1850529036e097813101b62aba720c2c505fa05140c94e3f821238a271ec2310d7138ee2b98e369c73103c208844f079538d63ae8e3517f938de1ef84c29c6b136c2b084c50e8e130c719c10713e938c61bc8e2f86ee00c2716c011038d38ae00881c49c5308bc0184c6d80ea131201cc273007101360ca804c98631954636403384e600ca5b3c2ad18611e4e26a87928d6f19845b346b58d6a00bc35b4039832a00e2019c731006530c626a8c309a430aa46904793855e1e4a6dfc5b31b7d213e150884e98ef0a8463b4b258b722c92428c60910a136d63558db49a4b0af46924873875621ca23bc40f08ee104a713c4831c4d223e5dc88eb12322524150888e9c4f189c2fc4acb959600c26c4c0451b11389615a83670529388e35387b69c430dc414a4e1f80de0ae414c4e1d801602ea70dc545151538664598a5b0f81385e18487209c2b18742fd4e1390de22d457a4e11899e35aa707c14302dd27fe4ff840a95772aec3904d018626323c6804e0d83020a52705c4d5163108461c3838b0422091a704c3610e91381e00683ca826b16dc09a85ca9c0b0d9c5744e03901a21126edc6110b66376a54dc6a7153538063528737043637da6ffc48d0d2a3342412c8250fe537f603b8d6287db34541f684109bf707ac1234df98b662b0a6fbc5b10bcd37d6156806091771a2c45d8bb29be7032c1c34df189e219226f7c51b1bdb14643c34deb8e7237a607a84ba9bcf139c2d34b77868e2dda6f2c14505f9333615e8bb688e311c46664a45954a285c5224de3869e1a9439b4de186061c826efc46308e21b026eec14913f1269e30f89a69bb7195456141b5853a06d414b4dd98e06276c2e64dd781720bea6eac65d0b95300e3fd8a350636300c1414dd389f618fc39a486d8cce21b26e8cd5f070d373e05c850e9b9b21ac4224dcb86b60bd26e4c6530dc5371e20883ed0825371601487e102f9370e1ad8dc301aa27026e1c6fd003a0d6c15a828d052a0bd417b814501a605bc0d4839a9b8309743704dbf8caa19226b1c2991ac60a5a194c3290656008a681c2111a0536f638f87230cd60c3457f4cf593f62a9467a4dbb80261032508c243110a28443614db988b203940114c8d895a3232626c50309f603cc0628c4c9b6f2e343fe8ac90b9936d63128db3830e17ea6d8c36b0e9536be3ac8a578d6616261b487488b0b162439185850b02295a2c4c8b31172296c3cb87070b120e1a109c73714a603bc10989b29b5b128c3ba85ae9b5317ec6d485f89b570f740074da987ba063c0074da7934a276c584447f88fe143266cc3a919b1369607280d905f1341e68388a29b47152439a4da19a721c0a6cfc0d7017536762a48b7c9b37037c096433d88c60cf26ccc4a30c4610326cbc2bd06b62eda6cac075052d364e1628d918c6e1c626c7c3670f21202e40589fc88cb11942484d8d8eaa1d226c5c671062a1c82385c6150e15362608080769b0f152454746cd8d9a16aa6c2c62514e5213e1808267109d360e28d87229b03153c39c4d7f80ea0a726bec551151535ee41383be9af304841d14d77873e0e6c36d87769aeb129c2a484ba9ae7126c36f4d7186a227326b7c5490e7135b63aa874a9ad7129c29d84ba81df03b4077873884c7088c1314d698ea21b3c3a54d67857e01bc53a4d238ec6348a6b2c02b00ed)) (q (ReplayFast.packedGroup 6 0x24d26eccc5d0c063e2c4a28fa91bb218e44cc87790b493ea67c58c5d128a17346ec886910de285c4fd88a31f221ce47d484b5164a251a7d4c8ed1bea24b27c8c8fd1bea24f2057cb111f52175c5cc8f91015e042c7d540af8a1602bc7d5c03114ce08a40a34fa9801a0f2c19f801f1f213e9e47e899513022624494893d131e090c344830310ed3e9662e89451f4714e42e68869142e1ce44a74f8b9f16264a7d0c86910de285c45187390e0a264a7c8cf911f3f042c081850a9f2300247c84f8d8066249c4738f8d123d3e667cc8f9d999224a448f89210b06248a7cdc0d501753e6666489269f2f33244924a9584ce2a5264dc8a91c2e239c64d891e9623174c5884f958b72251a774c3671dd13e4e20183f309852c46588802d067e002400683cb003e3e4605d850e9f1f25f445889909f1b19746904f8b92fa26144c88a01151222c225fc993132a12fc3818f8993b622f27c2cf870e6d32ce62e8f851f0e37646594f878d3225e27bec7610b492c465888635162218b4588800d077a180c1e5833f0042113c31186391ef93e067c089149f0b1cdc4608b8d14b61734381897c9ef33de44ca4f838ade14227becc5d005e0d1c287850905e614e42b485590ade121c4cc8f83028e05240ba86fb1f0a3df44c88dd912fd3e164c98dd913013e0e62e817706b63dec37d89031f022dec7bfc98511ea3dfc4bc4f81932623f44c08f7f82ae37627bec73911822e3452d8703116225f27bdc25f0ef61b927bcc99311fa260453e8d2112293dde4ca895d0a8625d27aecf5d12a93dd64b7854312ad3db64c789590a8625c2588cb110c623db27b9c98f16f6260a7b6cb1106e2003430183cb067e008422783f30c4e18ec7b68f689ee326344ca895d12fe25d432a85c915122c8a62ec5b318b93db628782f31eda1bdc0ba4f6d8a72051c0bb835b0de6398c7b68f6f932a2dec4c34f6d9eaa252445f8f6b951e253a588c5d316213da635a84889ecf256c2a189729ecb23dc4bd898b121e3d8e2d98d20897f25dc25f89929ec32af439c4f5f9186223434586c296230dc419f83f316213d762a1896c962314242878559090e0bcc1778b111eba1cbc1ad877c9ebb18f47ae81610dfd3d760c0814696232c440a086009eb716cc6ec4d09931a26544c88d0912fd3d664a2894f129234244a54f57834e23aa268c93f11a213444a14f55915228d47a9c9bd12553d462e983ca9e9f041c08082fc9e9b007c01083429e971dd47444f498c0e37dc50987048d3b05ec34e85e69e8f09447a2c363074532ee4e783370a5e14a441c835b016e0e741d082bf025911fe23f8cba9e870f0c2068447077539ce0b08e72959b128c5664f41894616aa791c4a70a76133c25c4ef182ce0a321acc81306b131fe30f85fa815302940544c41855a31fa61ac3e31de12e5e03482d8847322744518a35111a2fec407823894db069c32a8b9683f3041417e8c0703f2075a1f2c3e50aeb15cc2ba87430e7e31040c8829d1e26130461a457587ca15cc2ba8a6d184b38bc3a44a6d87ca15cc3598c4087cb30941f28a6c984b3c2c612837706f232c2612cf0b0ea217dc74e43e587ca1d447918bb11e4a132a1f2c37706f21d046128cb1001e3a5c1f24a6d94da3cfe718874a8fa30c2470b87d105d53cf665688da9e7701bc26e84c917fa1d1c1bc89f49e731f0c0554f3780de0afc14d4d8d8d5e363279ac18505393cce0c2829a9e530b0c7944f318c563aea797c5651a593cb631581be9e433c2c2ba8f209dcf06046bf43e580620f947734ebb8d623aea795c18914053ca61bc8f2780d60a6a792c3e9001d3c8e03a8eea9e433c2c2b980309e2735fc74e8eeb1e26003a6bfc3791afd3c7e18983869e3b0fac78dc36d06de00c278cc61f0bfd3c5e03a836505393c561b2836319613c4e1f486009e230d6c17b4f0f83120af43128e3319993c3611186e49e1701cc2654f098dce1b7c100825e9e0f1f543cf4f058aea01d42fb84ca9e0719d43714f018d4e1d8c3a64eff9cee0bd277ec2b7176d3bee1218bc0984b063c01886b118492ffe0c880310d622ffa77cc1f503ad10862108489089e0eea199c33302593bde15b81309deb28d45e84ef38bf606445654ef18c5617f2777ca370fc53bb60c8837705293bae35886b300613ba63bf87469d9b3b3424b8489067e102a773cc4309953b961b887509dc724ac48c89471b2e23aa770c22104c11f2e35087ca9dbf0afc53a4ca1973e1d24356803096d7139c70f806f18f62e8455c8a66903300445b546d38db61b4c104421386660cc401141ed8626206445988c11a9a0e1c4de8af303da084c0658ca09dbb0b1c16280129db71d5c5fe4a9d8b5e2a742d24def831238126dec3771d31043608f837900d604325bdc69916f62c5a686c89d113628d450b8d051bde343434a84409a1b0d546778d0d0f4e36f26f7c89b142e341444e8a3519de1ce4529854f0f4e26cc6f78dbc9db3190427d4ed78212042c5d84ed58c5638ca69cc5b91a713b4e35987489da30db40184ecf864a0c8c0114ecd8c3a2b2a765c32f065a008a20cc41913993b262d98b0b0cba2d8a763c35b05293b160e982f49d871d243a5822b090e00c2760cec111e6183c4bc4ec18c0e185447a4ebf83e60c7275ec6230d523aee1f085fc95371a9c54d85f907c2299a75cc5b10c0e) (ReplayFast.packedGroup 6 0x3f947cd83b5076e003402d809f08aa100431a863b0c4e04bc35a8265003a1bcc29b836d00620bbe2ac848884cb008c05880e50b9d04be006837306c204bc132851101b20bcc177802304121bdc0b8405b9fca0f1402d45cf86da352a02dc09f0806100402d8fe5076a0edc55683bd0c063e6c2e789cf0a521b447cf86b506da00c47d184889f3f3f9c766c99914bf3b444a2894b16122522368c62b0da23e8c006851105e60cb41b6835b04ca1bec7cf46d186e600c42b786b10911173e5568fe51f36027c22a84050806100402d83b5076e144c1a383bd0c062c443688aaf0a56008c7d485cf18ba3e147e68987131a265445f8a5e8b9f180c7d4851105de0bcc3158b11068e0db41ad803104ca3b3410486870292173c4be899311f2262c45d89388b9f3e2439b88c1171a173c4a24fa98a220bbc179860306e600c424486870d6218f462e86ff02ce082411a8e1d962225146fec5c910de21ac45a88890d862bd44c648a996221b4e76885c912891b46454812f86e6025e2b7803080b71b4c556809f139e0cb429785290c72188c202840308023f941da83b7001a3e6c02d835d0b3a00c437d848702e2144417986d080b70db47f5800d00160dbc09786fb00b6025c16c8dfc8da7027c22a8623155a3f941db83b508023fb431c8403068e0ef43018e1d155e144429580b705e60bbc01184c30da205241ad8fa88da31b4c1048df90da23fbe24480309c3b2ab47f283b7076a10047f6809f077a22a608583470c06387445480309fdb0dcc1ba80310ade1ab42444f9b82163e6a7f5c36f1f1e130a7f4c56b1fce27d43a34fe78ad6130a7f2c09f1fc7174c56d4fe19fba26427efc10700613f7647c8985131624e44888fdb8cae1a246b04fc19f82257a7eccb2112353efe295802296bb2d747df871e96bb2d747464fd784621d1a556c5d315593f5666489189fa724644a7873312053a263b28e889fa3011c0074fcf86120c0c480486d8b6221b2786c91f0fc624ca6fcc2311e19224e4498cc9123e249c4928fa10cba37e27e6cb111f9d3e6e016810317321442556c09f077a0cfc2008adb00163f3455685110de63f440858539139e3e6c018837b090e3d642cec25b0b393e6e11882231f363e8e29c8f589f371c9c3724ed190de228c6ec4aad813e2b6c20083f3067e144c1a383bd0c063f4c7eb810b155a00c470e85590ad218d43138f9b16223e12556c5390a260d1c30188a90c6a18ec3138ed118ba3f544c68cfb155a261a618c8f5186225e2454c539068e180c454897f132a34242d986230c72261c47d8b7b071a06647d148a9844608c4017810b0a7222a42bd85970dca3d62454c223045a08c428983470c06155c3008f8511521b941b1877a9faf027c19f8adb00163f342884fd596220d1c7c2cc5d0e3e22cc4568b8d142e3ecc2e48f849fa7002c7e685111fa315bc7184fcf90d628d438f8cfa9f9b036408180ba9f4b25f44c989911f4a261204fc5d3013d3f2e1e480229f932cf45004fa793a63e9c28447d184ce1f427e3c9990ab200c27e2c927132a23ec02689129f8731243824fc192361ccc4824fbf8cae248a7dec657131d227e133889e9f6f280449a4fa7876e003a7d0ce5511fd3e3e2b480309eab011403b40af914622d43818de11271027e19f809f1eaa3e3c386809f067e3d542848f8f0e8614e41de8f59013e0cfc7aa8f8f0df602bc36d8fbd0a1e0bcc17780b1078618e40118f9f82e208227c8c9810b663e027c7cf910e5d3d567c7809f1f6e0dc47d08f9d0a720cfc7cf8347077a180c1ad80310ad2156437b8e631f363d547d388bf0e713ef619f8fbb8a1e3ee605c800e9f6f027c7c786351f430dc419f8f9f068e0ef430185091c3a00c27cec33f0a113e3e1b6809e871b3e847d987391182296c3828f8e813f0cfc7cf8401077a027c7ce8fb706f600c42848539090e0e343798f58871b1dac2ce838d0e5d3ede19f8f9f1f6d3e7619f8f9f068e0ef43018fb9006214242b485591c3a18d4313863b1f361bdc7ce4fb9867e3ede7c180309f3725fc2d98f709c3b14e42b48559097e266439c88c114b63766381894a8b3b1dac372409f813e1bcc015833f015e143c04f85090b3a100c29c8223046200bc20083f3077a3d6464d83470c061b9431186390ed231742bd84c7051e394c00e80d702de0a344818cc9123e39547d1459d80560da43a1833b8e5e1bec19d80d71c3a0f2a04fc33f0a1e142404f83630b39326e0218f9a8b3b0cfc28483770a72088c1168231068e0ef4301859d0c4e18ec62e8ed10e72230445f8b8d146a33ec64d8e628b3b1014201840107e60d1c1de86010c7a376437f409f805610142018223045a08c420083bd0dca188c31c863506c6180c1a387431f1614e47c4877b0e72155c2ce88c114b61c1414f8299008a01dc7cd809e99f725fc67d898c9f6b22a43904a7d932a24f453e8fb3135e37827d2c5831315376630182b7037a05247d284c31bb13ece45e89948683007c01083409f5b24cc189890a9f4f260448a898f127a22f44d789be9da30d8c7d34b1191523eb44bf40af962202bc76885d71f6600c405b810b1732142a7d9c22d1f6307540a34faf86e63eae1ba80309da302bc588833f1f56042c7684fad8caa26327c8c2ef0a1d3e264ca89811f123e427d5c50b016e3b42618c9831862)))) (q (q (q (ReplayFast.packedGroup 6 0x18ac6e783c10a1205d40079019090e2cb280ccfb1031a00c27fdc1d3028d2d8e32b8b6315413f763a587490ade30dc35c4f8198ba26647c088f912fa24444c28f670cff055c67c86991b6e19fa7c6c1ad0465352e6a588fa9ec725fc47d8f6312253e2643f864a9efb24d44c185f186262a82285c1d3004512fe7ee8c490e0a22744518a3513ae2a8453c898282ff3f8c201817e88ff228c4eb8b2482ff1bdc0bf428b98ba2c444a285c910de21ac45a8889161623ec4c3898d206224ea0c5c18b046505fe2e983f3025e016c7bd8dcf0df60ef40bf8623097e142c00785f10c06251423f84c30ad20a2a23fc5b308fd17c6016802b016e1aec17e81450c01142e2e9817f0c46016c30185f11fd912fe2e9817f0c4604bc37d805b1ef6373c301850b097e3df4007832105ea142c5e981431f6215642844f7d8c461de47c68559001e0a2e018818d03aa3ec414582f4897f40647f6417f8ba604bc37d805b1ef6373c1de86031efa05fc31c800f1ff612fc28483c10a7215a401881d505ea0bfc1908f89207e2c7c4c888fb130e24ec34c9034a07f25f447989331f0e40d225fc6fb077a12fc4cc85090a7240546ec4ffb8ba604bc7bd8603077a373c7be817f001e31741f98f831ff63f9c81d8149207940ee4a289991da217320bfcf7d0ba604bc37d8f7b1b9e0ef4301863d001e058462e847f0a120f042b4817e9efb174c1e58021025e1bec200805b1ef60ef4301903b0c723df481f8c5d029205bc0a182f505fe0c844a28f890b9a21a44378a17116a142429c87350d322c2c4c3503f825e3dec2858dcf0a121564007903d8062062c7d84f899f12264a81dc12f1ef6142c2e983f30802373c31e9039001e058435a82ef02fd142e05b855d0a1505fe7d8817f006140e62ad8508a06f22cc59d82de9f633ec40185035855a320a7bec55b1ef93dee2e9833e825f04bc3798f7a9fb33f6403b48a1805e2282817c583123d40ae0c882949ef740ac817812f0c6a18ec31390371f3204bc81583cb003e0cfc56d805b206a0b047bd5035825e40ac20183cb003e0cfc2008adb00b640d47bdcf7b052d40de37b812ea06b1c5c1638a9ca05f04bc81a8627205d40d6379812ea06725e447a893510ba2432818c689176540be02d812f1a5240ac1e5801f004218d431d902f0ebe1bdc3a587491e9a15c4699839d07420b54096486d928a25344a3886d129140be48c86f7128a25344a38949205b23ac49589030cce213a815c631025d34a63ae8d28825f174c09745f19fce17c451f4e679cce1f8a814c7e315522db2813c69116d93bbe7778705204b0ab447550238e463f3c47f8af3122d40867e78ff99ff223fa80fc06b0061407638f865712461f8c49b501b853e027280cc5570a11405e065838aa02b226c5e4ca1717921cd2809c7390d32401a808c29f0519403e641900d854a24aa805c9230e66243a804c045001d401e490834d12693f660848fd89ecf3d9c4c94fd98202142a549ca9316da3f6448e424d849a0822802c91d0a86246a801c1ff06854006286850f0ade2e627ffc94b1ffb24fc26988d09ff715c402d8d689ff30c4c48b47a981ae1ea27fbc18b05393fce783815a882f105c38240418082003a7d4cfa90c793e7e4a28f9f1299057e0af81468da725f44c8898510da262a23fcb110da504be097805b15b611fc7f94fa99eaa00c223fc47f1f5214e41de8f5888ff2b6c7ce847f0ae215ac7faceb11eab061414a829d05863d527f9c12f07e618f402d8ff3077a0cfc7d185089fe73e747588ff18d660eca7cec7511f3a14227f6c3bd067e14242ad8ecc9fd722ac4a2438d871a3c327d9c583126d3e7e4a48583128d1b4e4cc86d29f3b12045cc4925824236b21caccc9124a247c4738fa111fe248415483949ab70c241764395872a1c125cbc29d052a2e5c0074b599892320a549c93d125a2c84498439593b6270a1a0c5091126143a19dc295001e062c018412f80b60d0456d8f9d080610041e5833f003e143c7298105025e1da42d7872f06760e5414b412f95b63e742018623025e18e41f9805b15b60cfc28783cb003e287400481051ca6131c2bd802f1ab5224e0828c9a868304bc02d86031f52224c20086230c720ef42ae855916b214e41a0897d13222614458869915250d061de8adb0aba15645ac8b9907960d0428747b1825236b21a0c021003e14e450e8e53193600c4004816f06821dd412a86e50d0e38a439a87b105350d061a08ccb871a0a7c1468c488f63230414f87b0871b0e343828f9f113a226c4358a171162332c39a4b5998ba00c47d9886f116a26544c989811ef23e2458582b50eea09545ac4fe583220a72449cfa9025e016c301840307e61004311863911253dee729850e912731741de8adb07960cfc287801f0042287472981050012131c2bd802f090e064c7bd829b056a224c25f4b1f963e22c2709c981132a384c7d94f8d880610042d24893912633247c689249f532b6c7ce4f9f923e0d344994f9b9ca606d27c5c927069a24ea786c92512720d347c54d4b82ae244a556c2550dc904be02d8d690ae215bc09786d195fa0bce3578030825f016c6b485710ade04bc132cd8d006104be301840307e63f9c1de8adb067e14242ad80af929a26644a2865d116221bc45180af0e06249204fcaf51e19016e7f283c5155a) (ReplayFast.packedGroup 6 0x16c2cb473f815e0e344e7856f0ae21d5420080310d5e3a0a2cbc63919ca0ede37d8fd4871b04bc05785390a260ef430183b7071a165c2b583c51eb1165e4cc894b129a0e5657c8948871b02bc22a83b70a6e039406f80e3003a04bc00685050a72144c02d83bd0c06165c2b5856d02be384c311863902de0bdc45e839520220e322cbc3b7025e0ef43018999078a16564a689451da222c21dbc539077a156c1db815f1eb10ede05784550a56008c2cc85950b2e19fc289805b077a180c12786e50d0e057c1db855b0aba14e44a68e130e6a22fc51a809f0e460bfc3be43b7815e115429580230a0a016c672415f878a04be7f180af825e0edc05786f302be1422145c2c71fb1057e0af812f015e002c02d83bd0c060a2c39f90010ae228746cf801d01a60f1431d862713861bdc62e8b11128a17244388a29123240cc4758903109e24aa4e1c75f074234cc3a4473f8516057c09780af0e7e0f1431d86270dee3e6239fc3b700161004201850f143a034c38685ae8e2b121c35d467f8ab20f062ae8030851719fc09783b70a1e02c40af80af00b60f041e2863b077a180c1e1862700460a2c0e882ff05e90f0631d800d0e2a1cfa0b8c3c1001a05c44f5467f825e02bc02d89c30e1a1c5433f83c693d70f0c0dc49c38c760034160873f852a189c0c945d786420b341e3c2f5043e0e721e0c5d7078e06e676781b900450d0612a83a082bf18d4057c12f076e142409783b5076e002c02d83bd02be02bc28783c11b3e1cbc2e986fb0682270c2b7856b0e7e00c41d98fa893870ef47d183418a72180c3aa876b0ed2188c31c894f00fe3e5a057c12f0c060d042b580af078a3fb2057c3410ab615bc200812f076e0f04018856b02be0ef43018aad078a02ba1a0c12f0a720ef41e28f5900b604bc0af83b7078a143c0058a1d01a600741e08d9f068214e400683bd0c0622f43118639138605bc6658f0c938729f449448bd8c061df46bb86230c720ad41ca477d8eea15641d0825500611b6e809873482bf04bc1db850f0162057c2e983c1076a016c36d856f00623fc46c6863d0786008c196824b0e5e1cfc0bf477b9206055c47546db8ba614e41de8f590c4604bc1e1812f076e143c058815f0ba61bec29c83bd0c06008c196872f0ed618e44a7807f130a25f447c89110d32055c39a8a891385057e097860302be15ac1e28fed025e0edc28780b102be15ac2ad83c10ade00c431183c5077a180c62e903b02920f0c01181d1049e082419486fe88930884104415f825e0edc28780b10782057c1e18603077a0f1445e803100b6008c0e886ff06520bd2126c32303730744126415f825e0edc1e0850f02be188c05881b905e20f1422483c30651112630183bd05fe1b6c367805b089219fe1e18ece8893342482285390ef61df42ac803104cb061411941b980b6253c17a81c9078a31741de8603037226444c2897d1162197434c886910fa192a0dcc2f5078614e4301802303a200c42b48fc7202a1c0a0bfc1d11f1a08220afc623025e0edc28783c10162016c0af83c300460ca417a81d103ea05fc018415f825e0edc28783c1078a02c429c805b077a180c1e186390046253c0af800d02e206e401881d1049e08220dcc17f031707d417a417f88f2121c372415f85fe3b3c132412f825e3dec284412f82be1bcc097818b19320f040af817f00b63eec0dc856f00620c442e986270e1a3f74101863b02e90c463ad8b9e8373057c0c582ff0c4e14e41de8603037218c462e8d0914a21cd446088bf171a28d47da8cfa861f24545bd890c837318d40af418b82be04bc02d86f303163e9c7628448831732646e783c1031615bc0078e470061062e64c83c10a720ef430186351f762f4c17a81d50062120c24385690ab218043188c5d1ee225144a488b110d2285c7b5415f82be18e44f5812f037232641e0853902be40c40c590430ba605fc02d83bd0c0619fc7a8872f05ea2f4c217894f0ed61da442a8fb100fe11742b4891111f224e44be89851a9626645bd815702f60c441878d71196519fe29c83bd05fe0c9c4a7807f122223e44be867f130901fe7e1889d10d631745ac903f19c617340ab807e9a9726647c08c5d16b2338c34c8f7e9a13260458f899493d7174c0bf86fe84cb40fc3be8b1f132106e60af9031031604bc82185d318ba05fc02d83bd0c0614242248639082a074c17a832d04060c8c7bc82651f8606e40bb8ffa8efb3f0c44e886b18ba40fc4588d4b0b9909964888991127225f44c2869913d506e662e8f79113a228c43589d7162e261c458897882bf40c42e9863d031604bc821817f00b6180c0af8c99078209940dc872f05ea2f4c5ec8fb10ab22ba43be41b9825e016c81885d32086057c64c850f05e218f40c082950372051a132c539077a34241328fb505fe0bd40ea8031117b15a42ac8ecc84cb22cc4568b8d142e31bc45e415f8892074c31e818102bd062e7fa812f200202dc821817f00b610047ce856f04ca40040588eb10d5e075417a8aad068a093c0c54aad8d5e1d8c5564f9d80b63e727fac12f200202dc2e9903100b618f420183f31fce3fd47ce504593222c7c4be5043825e3e9c7ddcc991f751126284850d089202c40115041816e0bf2375c9b309561baa7afcf5f151d40d624184870c0140c630e812f02fe0f2c19f83f30042)) (q (ReplayFast.packedGroup 6 0x11b443f817b00521eac409882d06ae0ec465d880c8007000c00c81cf193d0ec623684b707620f4a665c2b5052932ee13782e5190e0ebc4f14003903a1fa40014c0b8e0a227451a886b0d3225344588af5087e302a659c15f128932663ba8129159930c6193872e84e309c44a340f989ce034e07c80d302552d0625184d90b4909c60af8c5d0c06240c4a284ef11d61a64154870519063d2444e88a3113621ac43f89d7142e2c945a08a00800709c4001841f0c921944330821496831adc10d846d007234840ab8b4098171c1444d8a171146275c64185e50e6e16d41d4882096eb21d444e88bf162e1c145008177053e2dd25acc1571ba92d062da85cd0cbe1fa440e83a9042a107c4f14af990fe28d457a859513d92ab603983db001d2aae65c829694fb0ab415788c8948f1a644904a1d923227ae5b6892a937321fc28484150c91264e44188c2917b0c0c77d48a980d2003a0afc6fd02bd222e2dd85e490db377c236888b16762c92427c4cb07f613120afc15f0c5a18cc7e948498612099c17447ef85520ac446547a59d9e3c420afc5d102bd1df652887368ef30c8c0fd82f48e9f10a46e7424b84963e0a36cc56f1d0d1b4e35686e482bf1be431682db02be264c4ca86d30dfa2452369c989131e1a242dc8fbd0c061b4c51a887f16922a842f8880f148e192c06884350f461fac3f9821505be275c59d88a311161c1436182a9041a0912369c603113a1c14154863311f9175e555873682bf1bf4319815e8ba7143428480b1084a008a2cac513061f105428441b98172274c67282f70a220edc072844b0a6d057e301862d037214e463788bf10fe28d40af8a51061e26144c589910b722a8432b82ff1dfd0c3e63788c116762944641829f052a05dc7b9830f05520b7c47a41b98c0618b40af81b9097f02dc23fcce5097d057e0af835b1fc106e62ea862d0372252a202c32317a63fea0dcc07f0c06057c0dc84bf0162008c23f903d092a108c22d8f69076e0f341ef840488ff057c23f84bf8fde0bda23fc0b90162003c01184250a120eec1db83cd07b610164cc894708fe1c0a0dcc60314a2057c35a807f0042007420281d103720bd47e182ff03fe228c11989d702ee165430184be880f16ac20385a8880b29440af8ce5017210140e9814705ea05dc17f83231f86228c4eb84bf0b2b2c5c4c34405806210064dc800e82bf0d1c1ad815e876f149c7df416d9cda05b21a0c35d06810dfe34c8848867f052c13481790f49092e213800e82ff109c01841718042395a0afcc491f86226c52d8a171f6e1cdc6718a0103da261a097c203068901fe02d862700fd02be01880b70a2101fe057807f0a52016c09783bd0c06057c1f984030c46130c766407f82be02bc02d8513077a180c311894d16221c7c4598b8d1fd5016e02d86f302e1016e2e980af025e05c4294840307e6016c1de860300fe3f9c4cc8d6914bd01fe2e980af025e05c4294840307e60ef430184c31332297c057817100fe14a431c83b680ff174c19f80af025e05c428889cf08020fcc02d832d016e01fc31e86b5091200c4125817e80ff174c19f80af025e05c428880b7139e0cb4294840308020fcc02d83bd0c0618e41bf86fb09860bd40fa8cbb13323e44768807f130a23e44be8b41122101fe4cc8ed118ba01fc7ae877b0b990dfe367877d05e905c62e9812f00b60dfc0b88d29155d05c60b880af08aa174c1bf863b07960034005840308020cfc097805b155e14442958e53017600ac07c81930b5a1c5c14d4171815e11542e9837f0c7618d41e58401067e0fcc097851300b60ef43018aaf0a2214ac05b80230d6a122401881d1080a1dcc2eb8170880b1ad45888c5d1c263f345288c3110ea22242f38177046608d46fe86c312f50dfe2e980af08aa0f2c00584050806100419f83f3025e144c02d83bd0c062abc288852b06fe22f42ca8e53017603e42d687610eca2534369891912561f8c4598a5b0e061c1480d8ffe8b2b016c05785d3025e2abc1f9837f067e144428983bd0c0602dc43686d90ec21d3c018437f815e11542e983cb025e2abc295833f0a22002c202840308020fcc28983bd06fe394c05d84c301f216b43018c5d0b2a18f44548779159e3ffa2cac6031c2618e43ba89eb1e190dfe05784550ba604bc557852b00460cfc288840107e6144c02d83bd0c0602dc62e85951f4a18f458886b51f9a2534709871f1f0a122444e8a51116600c43828e1d171a092c0bf837f0b923b3c4994595943a174c0978aaf080610041de8603109e3d2c7ff8594909f02bc22a85d30c720cfc1e5812f155e14ac0118511016e0034201840107e6144c02d83bd0c0629f419482f503ee112442786cf0b5a04ac15c829494fb253453e9045151324e4189891094fb24ac7e1889d10d628d44588af3121528760978f92889311240c949eb929a2464777892a93871d9456848bd97fa167c7f345a38b460e82427c511016e213c45e8c0b006122f624d82ee909f1b741278fee8db31ab43a686d909111df60e88fee871b3b3c17c412f825e1bcc1c6459791d625144958a6d12050e36097838d015e144c1de860302be189c436438d8c6a04be1c6856b025e165c1de83c51f451cfe11582270c010e36057838d0a5226642cb83bd0c06057c52f4449844e11222cbc73f015e0e3429489cf0a0a) (ReplayFast.packedGroup 6 0x3bbc25b8554867b34fc41a87f28333206c500405b9296016c7a8800302be180c27781990ca60eb44c1890d11b60aac382889d1146226c435887f111a285c62e8a510b9233443618dbf151e1cdc21c8a651a0634fc40e833c875b180c0af80030c7a3d4402d81990ca6240c1d8894913d616c40ca8821002a0eb21d8c6030006057c7418f5100b618f40cc83b114a2240c32981950afe25243b38b190e0a3adc26682ab119e1db47ff855707ed1d9e44e88a30ece21ac44689d7002e27e436186c1107629dc0a8820f08c2124441e87db8fb605f2410c691113a228c3b3886b111a275c4fc8eb90d8631e453b815102b2083c4e347678d222274451886b111a275c4fc8eb90d8220ec0ac843908c233f21d8c653139e14a40ef8c5d128e0eb65288195120625241d8894311a206c43e084d50556246444e88a31b4e37fc4268a090ff6223463c8b030f0d066602d8f511d06057c001863d032a180c03f8c5d14a20eb40cc8983121a236c15587670e0906660cc8949104227ae58c89b9937223420ccca51120625245868199093a116c20a8dbf10fe2dd20ccc94914463b2c59e8a511136285c76286db055627ac0cc8916961b2524397876d161a2cf63828eb70556233a586c949104329443b343ad8006057c62e805b1ea23a0c31e86030a52251c5288b0d1292240c4a188d112320aac4dc865504ce369c69c884d19a237fc1d68a0908722082586c195120606c41d8cf6b07622c6475b89b9119d0ec644d8a1707620aac77f892a937313544a143b1919e0a9477f41bd87623bba02dce8302be000c31e8603002226e4168840700b626144c581bd0a7232b47b341bd8caa31bc5bd8f5f118205dc11a8b8d1bba06f24ffcc5b18cd210e59e883a80b7016c4a34767913a226c43f8a171b7e2a3c20a8b0c80b7057c001863d13720b4400886031e1a210c329805b099a100c38188a3111a275c648876690873c340af80030c7a26e416880110c0601fc02d84cd0e06228c44689d714ee05dc32a876680b7000c0af863d1d0626e4786805b080e0044301899913fe1c0a02dc407002201e427086910caa016c59f8a488ecf1a443b388429e1b000c4a4440785a214a43b68129080e15642ae8f47006126e64dc894a80b7180c02d49b9800629447a8860313723de400189b90c06057c31e81951ea231747b58a5112063dcc49886551e1a13844968543201d3dce0ca86031ed63dcc4814f79926a24341528c830a7232b47ba4f739d6e0a9444d8a171dfd27fe32a89fe9ee321fc4f849b99d0614a40018a5102be31747a8863d032a180c7b58f71126a243415286550e0a320c44e853913713dc6301800302be18f40ca8f5118ba3dac32a8f709ed729444c18937121e0a940cc900e80b723044618b8d1676223402d4f0d82be000c7b548438b623c344214f7182be000c2738f6b8c7a00447a889ff1ed3240c75b892a93ff1a44301889d114621ac44689d700b71b0424586030b621a4402d89fe908716c434889f910d221ac4fd88890bca210c3604f59926a0a944864f518df63a0a786c4cd15850c3e1878dbe9dff06645244e839d06253a77dc96f099e255a42dcd250061148e00d885b0a453bbe39b880d043604f46e24ed19c8e2512741ce83128d0fde2d283f709853b1646688cf204e2372758c8cd119e1f8c4704e8382be25140018e469caf149c24e85a49c8f25242c1894c9c3b25642c1895c990b32141df4e13806e0142001c003129d383e17482ed069602b2651c10b194508a611482f69bfb099c4484df383a20bd26bbcecf06ba0e826b8c00900b1000e31c80029a970af4699ce0d112a003a684c301054a0e1267dc91b04ce2412676c91d04ce24221d8c78f105e0ec2674c0cb042132ee47f87bb120132ce12e82c90eea084c1ce4c9f8ce233a264ecd5902f931c63ba8a2a98270b4409483a49817038c1464113907e044a001c0031295164666c83be822726cc24981130b21214642889af1b152d2e6b388fe967f14e4609894293970ad41ef83db1972225419d48138a8a151c4d987870a3e0c5c39145b582f61a946fb44b5888617221abc8a70f2e227451a83171be61c8a138ca3510d619bc6768eb880b7180c1de8b3f00b507de0fb8e0e8007000c4a3401988d234fa001c27102be180c27786991966000c00c873511822cec59283570df623ea1abc735117e21fc51a88c1171a2d2c6ea88b1161627b421f81ef01a2119c6388d3e80331bec00c41998d321c147a4889d1146226c4eb8a17164a2804236834f01ee00a43d587e1105a05f41d8813d1019006629c869911f6006438184cd15f221d459283cd096a130c4764019913a228c44d886b146a275c50b8dd511622bd45858b251c02272c500400398ba006437d80030d321cd45bd88c103322e342da4003855a1a6462e84ef000621d444e88bf164a1c0c5008c0b10d221bc43e8356800709cc62e84ef10d628d40018703129a22c44288af5161610fc2c087ad81a223121abc46d096a0d5c10b89e3193a0ebc1e9841f103a20aa1abc46d01ee00a43d58813105a0d5c1d883d30f5a0ebc172865098172c5c0cc85b59baa2532001c8a31136275c50b8b1700062c9200cc6fb1815000e50080f708da21fc0bc817b0d3216d43d580190fd220b45b683b100062032605c6991e9205ec605401981ee))) (q (q (ReplayFast.packedGroup 6 0x328622886e896eb19544854631999224820dec1bd0de6251c0de863116e9324666488fe96eb32840de8c9116ea31e44a689450c76330e4a4902d123132860de863b129a06f47318b751942252466188f3009a2602661c583129d32be4c6869113293286633892899231bdc0de4c798ebe2b42633d02f12452dd631a81bc96bb05040074a5f8d322a4a43bc94d125624644a2894f17c2197473a484f8d32257a3eccce312291a4e7c3898088c31d1c230874a875b34741d64461983238f219ec5091d4214420dec1bd1295056e3ec815a861f0da4104c36b0061077611d869310ed06f62038003037a077c37c81dc83bf34b4294875703bd0776203863d037a000c3018461109e1d64187899903ba077e28484811c7a1d2a0eec75906fa06544e78a5f066e095c0ef8d1d0d0e13bc48c833d0ca61d2c71e82310902392400481dd041205244a48ddb12890cf638188a3111a227443f8c5d1292192432586c30d8210cc22f81cb067a0912427c40708c2347431e800316ea143428484811c7a1ae47aa8509082a1434301884f1ca6007c21483db1fce13345ae4b7588c21a1c20381bd0006180c5ba89990df624644a489030e06228c453879713ae227443f8c5d12560a941808945128e250c49f84b51bee2d1c23386eb9aae1baa5bac727061d118600181bd0e8e1c9c28484150a1a1d4474786fb0eb2101c301865b02fe11844cc8b5d8e06227443f84b5129111864818603109e118403982931ca6003c71d801d099a07643818147113a05243fd8b5d160224dc6ed893296bb247c6ed8922967f255c3448958896b251425a89468cb70ddc3a845d586f21d4225ac6891b7d11865ba8030869710fc25a41bd880e000c30185d50afe2cfc0de898d130e249c47d86890b72270c49d82ad04861c1445188a7111a275c3cb8cc30d862d1c34e843d0cb61184248883d107e1e9c3c3834b1a5d06f60de85d5080e2cfc00186030dfa2d744e18fc3113a28d466d83b0986f0ae403b4b5d9242248c47388ff13861a2432b8d61122d2d1624284810776003a586c657103529663b28db08bab06f420380030c062c342ea86fd16ba1ae461b8b450c06213c594800f07b63f9c2668703113a29644a64b5d98322d165a2894c94b321fc51a8a5916b930662428ea4968b2664381889d10fe28d452c86fd16b929662898949128e142432b8a589653011459485110896143259fc63303792c362038a650005296620a881a943f0f7c7f3481b8b72287a0dec94d0006101c0de863d10360c3c52c874b0462396a52cc60308f61214240867d162201fc5a28703113a28d460c871e9037000c0de8746861f1d2c118881b13ea3a9401841bd929a000c0de8765161a101c3018b11167e1c0c00184070c7a1d9459f8947061e1d4435c89491dee3da2187c6030e0a0a7c266800314b23ffc008830e94b3000c1bb8a58967f31744a3889d146a2cfc2ca901c9833144c2844b81806201ac0da4a5995ba1312187ce2f01fa041c04e41bd929a101c33e807f18ba18f43018a59128e1a1c5888e45037a2204459871f0a2625241878944837b2cec52d85e50e0606f41e684cd1d092dd62868101109d2cf60f7831c94b3000c52c87509667095c1cd4b0d8006101c5868b3d092e1d9433e807f1622317431e8603129a2ccc284841508fa2d14381889d146a2cfc3908935060624825a2c4cd1d0a3ffa59fca3510fe192434489231bc224da599c5130b3e027c4598b3b14b61c0c4a489471ffe2d1c0088b32967b0f7c60c4b0d880e18f40018a590ea212042888f8301b23e6a532cee90ea129663a08ee8880f18b420349f9889614424f5c3731b191f6e4358a3510fe1f6a203c407129522c635787488da30de41bb86d90061101e2038003116215bc2b886d091631d8c56846cf8ec616263578588880f000c3678407116215c44e3c371194122c6001840706e235a2367c40718ba000c30184ef0eaa1d84367856b0e862664381889d10d628d443f894d128a1f6e57a88b1161619746ea843f05fe03440f782f515fe0724418864b1a82193a367c0030d9e3b94203c0030fb6101c2b78571006220ee1bb8d8c906b217447544078006101c41a47db880e000c3ed855b106b1b6441a47db880e000c301883b0fb5266e357884d86ee1d2241dc4cd13323f9c2b58e51098920d63a38d690d5e396a375c7fb04ce0a941808ca5101a356437548219266378448f481b8ad6041c42744078006180c3aa8761080e15ac4cc87db8fb61c0a203c0030eaa101c3edc89d146a25343b3c919128a197425bcde11255101e3b086030e0606f42668c8b13310fde09385aa87633f3c3904247815a296412343ad86d615c43a641bd93721c0a0afc9d7111a1a4c6fb820f0d85016e3ed881e8007253c741815f000618f40ca860300b625ec4bc897d0d220eb44b68c5d0762225c381889d1146226c4eb8a17164a0b7c5248a011a56151c10d81bc8763180c0af805b12f225f4001863d1d060eb41d884e107ee230459d8b4516490fde6578a4887633d744cd8b80875b25e44bd8691032a180c277857f18ba0ec446c86fb12160aac3828c83113a228c44d89d7142e2c9416f8a0108da03dc10d83ac876315fc34881950c0613bc20389330df6242c75b82a5113a228c44d8c8313ae285c59282df140211b407b834f075b) (ReplayFast.packedGroup 6 0x3fda58fc6f50dee1bcc26f8a5f1c6e351c78d903d17b239b40ba42fb8c122c7a114c22905f5391e37486df044a097a717c2d5197f137c1628e2f197e2dd471b8adc9c831c8471dc65d128932fe65f8e2f858a2dd470e44a58822103c22784a49c5b1444725850c947b0b1451e45978b2e252270ec56d1f1d2dd61b6813080e73f24592405d96ea243a023c0b90ffe01cc1b6804705ee038402e4cbd840605d2458c20706891ffe65e82c718f615a478d43ad94ce0a62188c7ff0e450b5618883ad0ee21c045e388b106220eb43808bc706b60b0414b829505aa362423f82fd19ca22845ab473b868e1cea1d6c3110e022f1c1d68dff8dea37763798d589b87150c63748b19162370a1d6c75f06c20eb43a587490ade38a41608e2086231bdc1884dc38db2357c0184683803e00743414db999ca075a445c3cf1115364605882fc9abf15c41ba874a9ab71be42f8894c86231bd43798310847708ec36143118622240a02dc6050b62179c02d8c8f8c0a16c42f28669079e0efa188c94d0622323c6accf9f129d355e62e86f0991f0c443808bc7128e25144a486050cce24ac4df88b31676323c47582c51c422f860bb82de95530a5c720829c862324fc3798e630622253c4a68947128a250c4958be106262c845548b0a9a8f00ac05b850d0a22112c614817105f63a7c21443118e022f1c188875b0db23abc3ad831119bf3eac3a54c679c3a2552615cfb312652f765a4898a978f252c7318b8f8342252a560c2c31e650c1e1698bc685e7190c42441a18342251a16bc63705ad06866a382f30ab615642ae8539034224a401883070de6249c5c786f518cd0c1e49486f3122e249c18389230d221cd445f8a350be10c1e48b89271582194c4de88ad142e1b6a0d0c6f31a8e0bcc2ad8539060e06825c7c2d50c6a13942518d910026371a183c94f060e1bd476841a18afe13bc0d04ac18ede18d42518ac08343099c495894f129a0c04733834d1cd21eec22188bf146a1fdc0d042f385e61bd462e42f385e6251a368c37710b90bce6a382f30da22e3c29c89191292253c3488735117e28d43798cdf12991b462b8856f171e1d7c48c803106d21d2434386f304ce24fc4a4894d06122d8c32b8cdd039a22cc45a8b8d0de2220c43b86d110352e3e5c7891885ab0b542758cce971f09cc5c787711992097431b8c211cfa15ea5c7c56f0ae200c4458c36910bb1d6c458448b9b120a5a179cd4718b22464179893f129209cc7e7848b19ba22cc45a86570d122e34441881b16c6073443b86d1903e21cc5c78bb885e7246417986d10dea1d9a179c56f0ae21bd43b388b311721ff43cb875b04e63f3c4958943128a21744758bdd12561d6c4688c2b068e0bcc3a44d5184ae05a45934c1d89ce128c60e4d4781aa252a542c49f15091e76350879c9177195445d4b819dee2e02508c2ad142135062bf803283f3042c0fc432b8656370a549c731152534fe37d89029423184c50840398e6200e20eec60503b9057e302815e878f0d741e34d3980563d520fcc02b03f134be3b88e5e885b38d4216488f911e398a68ac6071c0116d630485b48d3b16e434e4b6b85722daa4ddce351375336e2b58ea287db1dd41f64a9b8c462a6a52cc2a51aa116f62b38a58867f16f419f459d8cf61672661c2671ab504362b3810c99630af47a34ca58c0e1c22650c5611e752afe2708abe992b128c72e4433832232c200cc433003131e62198d3e974f081c6dc4b2785a238b2375cac5114e1e5c45189d7113a0a9418089471f2a2d1c16f83d10dd52c3e68c9022955b11343404a5f89be131455684c281ab1bcc37a80d490ef12ac58742d785ae1c62368c8ad142e13a652f894e8917240c49583031f2a33746fe88ac83771dcc24540d581aa2532049c76f09ca1c6404981ba83cf1dcc27482d50e31035606a81e70ee606f4245c2c11a8d079e0f380d5037a24644a389451292391c49586050b62199c4a783030eba1d1c3908687116622d45c68b3b111a13942e485e50d820ef41e6848b0811079e06a876f1cbe1b4406a876f037a079c26d84c50946024c2d685a501be03ec09541e78da20b1c06a81bd10ee079c0dd40938ede128c56685a5012634520ddc76f094616b42d280df025600b401581bb164d21de27280d48da303543b781bd1a8d079e3b786d11a5106860f381a105d5035606a8c7918b21bdc5d380d51376250c4a38ba7037a24644a2893f1256240c4a48cc31f9e16c430289bf04ce077445988b7117221dc5c687fd0de221943cb84d111a2293c25484ab054630ac581811702b205443c28ca5187615042c94ba781aa2794357875b0db2289e72d874a859b0b341698f9881ab251c06a8ed1129d21de2758011155e3914209470f974e07b206ac94710ee0b044a180d5037a1dc451340d5837a1dc438c870f0dee398c28680a1127e13ac443894d1232099c184894f1faa09741d18347192901661a382ea8087010c06a80588e1f250c6508cdb0e1e130c2628e3707b6392c19e4d2d8c12375266dcca10ee2144c66d4ca199421bdc69781bd0e32144c4a189191faa0b5c6964d2f89be144c4a18cdb99b62462650c1bd0582328412e89190dee3322696c94d129e234449589032046357c66b4cdb929a253c49f892b0a86399a650cca119b614da650c4591941336e07280df0749)) (q (ReplayFast.packedGroup 6 0x189c26d40af815e01fc04986f7044a189c101802b02161aec26d4203897e00c480c81d51b22080a112c0930c4e0892245c57b1e4a0932112c225015e01fc04986b5091600ac450812f097e2a34792448b815e01fc01880b702160be66dc82fc844b024c057807f0aba079e25f824d006204bc5468daa82eb089411085fa825f089c11585fa815f024c03f84871c4d01fe0978093015e01fc310876f0d52126c06a86e70dbe08041db850880ff024c313807f012602bc0c78bae80ff024c09780af0de605d40f3861b0cfa01fc245800f06b606e20f3c09301aa144405c800f07ce17e423d81e70ee613942088307002505d60ba81d18c4e024a0bac093015e1bdc5d780d50a2202e400783e70bf21a1c37a81890b2d02be04981750c4202bc0068aeb006202dc71640af825e024c0ba8713001e2f2417c81d1015e2e641dc8c9483a3188401581d1097e0bd217cc09302ea1884097871305f2003c5e4876f03fe2e9c5dd42038282050c2fd838d05e905d64fc812f0126189c0068e2d016e00c40c681d520321bd437b86f30d6a12fc26d822505ea27bc101877302ea0b4c0e283fd0e3127be006873f08521424288852b016e27ba4fcc0930c4e024c35a87131b5526de65489808e2702e438989d2932730a4286473f803e309a2e7c1710a6e075c0728dd6859b069c476412f825e024c166818f14bd04be097835b025e0b3437986f70dea1cfc05c89d302e230a42e7471393f22d82166c12f059a0d761af835d00610b3604986270de604bc04984bf0dee0b3225fc24d14ce27d42fd438d84621aea145c64913261cda097c12f0126188455a80930c420a2c1c68aeb080312fc018438d8de606e40498621001e0be40b8838d07ba0932145c6f3012618841458aeb006202dc67282f705fa051420080e50a1910064ec834485171bcc0dc80930c42003c17c828b077202bc28886ab016217ec29b822108b2114437142f98a12143405b824d0772003a145c6f302e2024c31085ff0bf21aac71481d7016e1bdc61482f8825f024c09786f303720a2c20083eb09860b0414a86f50e26063c5578b450bf11006049812f05161bdc37a840108fe02dc018901903aa063417a8323140605d2200c0930de60a2c0dc8cbe8517024c09786f303720a2c20086f50e7e26dc52fc627175d26de0068adb17a6060c767845107c23aa239fc093001e2abc245c3e7136d100637981b90802122c049440181261bcc0dc800f0c4e0f7435a428b8126274c2008b75001e0f8414545d3890211f45964401825e274c04985090a1a02dc0188401001e10a437b9019031a008437a8ae902e910065da85d306460bd2097c0930dea100409786f303722abc52f83eb09861cfc3898b2a8e7f05c40078f250776112c29b8da50e7e075a097c9d30a1204bc1f58b7509022cb4007412f93a6143437b86f3016202dc0188bb505ea04bc80c8cbf9e4a130c38986b493df04bc80c440194be00bc01686f50126189c1f08acb08f632fc37981b9080200344f78adb1d5110065578400997f297c04983e113a62dd4145800e96eb00bc016817f0a110a2e0c78b2d17620a54240828a94bf024c37986f70372351c3138a5f18520bd401886b503aa36aa52fc0930c4e11fc05886f30dee351c0dc80310d6a2ed41ee800f05ea04bc73246b58bfe17e411786ba8cff33044bb44db8bf606340a290410061122e3138da9031e2ec414a86bb058e3592202c2c5176d09362ff8e290bf10356240847d0bf1024e04982d50ab603540d0c3711a51024e16a87011cc6024c0d0855701a9024e37a86f70de60b54049855709b6131424584050ee638dc6978e5700620d74126440581260b5426d85571c6e1014262448b816e041c23f44058dee1bcc52f8cbf00ea3c6c81e88551c3a0bd2049c40501250936767847f03720bd405b80b10d6a19f4126440585aa1dcc1ad82c114ea0a54245867f05820d6c16a8773080a04a42738e571d9e0e7a245c22704420bf41d181291b11024e16a80930ab237fc3b784e50c6a128c38c8edd1b8d024e6ff86f505aa18d40494405891611fa177c2c516e909365ec8023080a093400782ef0061394657a88e0916322c417a4e4b8b72192a71cc60d166135863068d6085df125c1ec817f05dd38be7be890c8d071a0c4584e1d90aa36466c8812e98cf362417e4c2b84be07d40ff82f497930edc2e94bb593a607540e885d3001d2c7e633895695eb236c46e858311b112966158934867703bc1c342d585aa011c2b580d51a361bcc37b833b059a1d6c26f8fe90e9510b61b0874a867715ac26f842c859b00b46a3404785aa011c19d80d50ad215b457a86f50de60b3401884df075a0d8c14b8295098206141108013094a1c345da4af58ee20b041d6803104aa0d8c5da438d805a00ac05b80af03ae112c1c6433b808e0d6c16a82c114ea01d444a829515ea15a426080310676089c17a82fd1d9e141c1e183ba95eb011c1ad82c105aa29d403a84df14be38dc6318030875b01bc16383ad18f5011e37986f5008e035429c894f129a2f243b347ff84a60bee0c281c4808f1bcc37a86f71cc637fc31a82d509be38bc3ff8013163e14e470e836d008e38e41ed840f077a2bd44c4893d11fa26544c0831305f52bd64a68bc91c823d4c189871d15ea24ca5e4cbc9115938e671c800f0982) (ReplayFast.packedGroup 6 0x91205cc56b127e02bc6d780b90d6622842b589991296250c4a48919129a081438186111a5e2512102c6570a72227444d8a5b10d628d45528bad19de2d2470b851d12061e7c37e8823128a164458440b985b602bc6d788a10ad626641b4837d0ae215bc29c894b128625240d8894d11d6185c381889d14b621ac51a8bad16922a8428e82ff14be02e44a2861d0b2d02e66ed81a7167902be12086af015e024c42e86211ce102be2b5893f015e15ac05c8bc70482101c4cc853909de08144a18f951256251c48c894d02e61c1c15682af11d630a446841738606227444d8a5b146a1fdc5528bad1bc219943318aff0466203425c826f04da05ca119c7c30dde12ac43b81cd1c1d081641d82408173252c2b5893f048227ac1b9856b015e266427780b90dfa3e544a3894d128a2c6444e86070fb502e612089eb0ad602bc4cc86bf0a72250c7ca892b128e240c4a68313054a2b14457889d1136229c52d86650cc61fec5528797175a1e343d18aff0f721fcc05c8891097209ac1348173879e1e0205cc6ef095621dc13d827d0296014408b8210815f090435780af0c3239aa057c56b048202bc37d8c9515d60fd405c8999125624644a6830302e60a7c77640b98d5e0dcc05c8a8d05ee087c194849f0dc62e9c2268dce83b7252c4958919128a23ac4a682ad0606350a0b9c94b128a350c4a640af848215bc64a8aeb07ea002c057817303220ddc5cb417395d61abc12981870b3605cc0e083f906ee09940ed86e282e71abc5ec8173046608143a186e0815f002c1b980b91b1a02bc1144b75987a24ca120c24101261acc3138e6a8483252c5ba86fd048112f667a889b134509062b5893f097a26742b5899916ea09cc0adc7031146275c446889d10d6250c4958949128e251432a8ddb16121a2416f8c8f16621b0c09a88270482056a25ec94b16ea12f46aa8cd90dfa25ea66cc61519b223da6aac6170c221bf44798cd986ee3bf225ec94916ea355429c856b1332250c49f8919097a141637e8944897b1c0c452886511362a9444e886b0bc21954584843f19b20efc40f85051052226c552889d10fe12ec25e887707aa073434684670c99355635983730e921bec3bf4b7592962dd44a446eb928624fc4958903133e1bac48c4b758ad62dd46aa8d5b1342182c4ab896f126a2b1444e8a351c5e357a6adc9030ad62dd46aa856b1332356a6afc6f9130d356e381889d146a356c4954d559332082c4ce894912061c0c45189d7111a22744358d47928624fc4958945128e0a9432a8b431bb6369c344815100b52dd64a586b30ad62dd4697c1911c292dd63598b751292180c30886171b6623ca5bacb75129134a64918d1b8b6637f2282c05f0a092dd64cc8b748b3718ac2cd4b758e06227443586b3120625140d38b7511d5165e2cb83f483f725b448481a711e1076e0fd81da8a831e1c1a485409a0f366c1d04cbf9d821c124f7c7071eb232fc58c890a813f22744538a350f2e3ac404f89ee9983062475d4bc99792144265fcb190f062362654c6af0cb53256311840698d30ddc7fb4c29858600443ff426584a60992613c61511ed276e4ed87029327264c3a84beb86ee3cd25e4c47d077238b25ddcd1d02061d42558c2d115612ed61b98df297232ed46aa4b858c9227a47da43c18b660f046fe443f887e10e42c64b758c5636ca5b0c2b9052d244e3bf8460838f09640b381c68e2f1c5c4894b4f871e298a57ccb1913b7276c75c4ab584b2071c10286e294bf00c40ea8faf05e927e61cf9003074527be4ba892712763354489417f8ad600bc1f58f0b02fd27964bf89131a4223ea4ecc98d11f62cc449d49d38d663a644c9c74706d21dfa410cb11146a21fc4c989ed1041264e4c68dbf12fd22863b18a568e9f195468387028e2f249c44f893a8e2704745c246b595f2227232ec97d0cba264230dc18718fd174e3588ee48b9f0f74204433d867a10a4716801f1ca5166e0c385fc8a0f1a9c4f2450586ee3f920bfce4902fe174c00744bf9b120a72245cc69001d0f060a88876857715bc53541d183120b140d0ce33176d025e06a83b9049901fe03f80970ae20dd405b8d5f1a3634a43a981a105ee0bf44c9814513b1068605b818d86ea089204bc07f0126025c0c6837103a2068400580b907822a3417b856f1d8600c43a98eed057602ba0e8c371031e3bac71085fb0e2e1d220d0c1d100fe024c0d0856f07ea00c204bc07f01261d7c1b08d1b1da6025a1fac6b3001e0f742fc43c1812601fc16980090172274c01885110d62108c5c885ce85a70dcc74c41a180fe024c00781a1097e3a6401841a18d620f9c2fc418d834201fa057c73f18521d3a03fc0af031a39f403f422580560be2101caeb006106360578093031a18843b8807f09b6093410183e30af5080e26d83c10d56095456c8beb0b3635da0f3cb4f0e69063603f818d0216024c112802b005a1aec101418d8de6024c313809300fe136c25f8031025e05d412680af0dee079c80c818d05fa0bd437a85050a0e3b3c33e8cbd05a60fd40e241e7812601fc26d81e6815f01fc04980af0c42136c2458aeb1dae00c2245c09300fe02bc0fc86210dee136c37984bf0916003c0188597825e2a32245c62109b612fc005803109161aac09781750ede1bd43708d171161136e24184870bf102be37980ae8407))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c03f8093015e2abc722802d02e20cf473f8e2c82e3189c1ee81d11d51056e02d80af0ba9016e0ad809f0126016c0578a6b0061056e0ad809f0126016c3a086271595056e04f809300b602bc0ad8750828f02bc04f87530e960de404f8093015e1d4c535805b0061027e04f894a81773c146bf409f82e6016c057824903b60e5460c8a3f14ca05fc0de809f07be283c66d8f2100de0a4c23a8427001e02ec0a381d903ea058e33b86e2817717740b18dba813f0e5405781730492306451f836703b629940bf81bd068e00b402d8aaf07be283c2618cdb1e4201bc14784cd084611d420680130176143428981711d5614dc34280e30dc606dc146809f13dd02ee00980a11936367c05d8d170dc606dc14689ef113a28d43fb87670e2d05fe016817e872b076c1248173015e0dc477288030d5a120424285090986144c266894d133e0e521fac6190bf1076e37c824902e602bc4ef83f5133a2d9425e8c1908c228fc1a3847f08fa283c261806f099a1c0c37d88a70f2e076c48c44bd815e09241b88ee50e96120423fc7270a110fd6124817310060fac3588e97141d0926057805b02e600c423f8103147e1d2c12481bd0d721b2c03a8a0f098a0fd41ed83f11c5a177c05a8b5d05390fd60b980af00b600c403a8a0f079a040c51f82490d0e11fc1fa8c5d07b638b405a800f1dce3b044a38a150e0509261f281728207041c0818bc9141d07ae056813705d9076e4a1892b120633544684173929605cc1248999015e13bc0ed8ad10ec607ac49f43b9931a182c53c42399622267457b41db815e05cc11c82491332016c4a1894d06ce2994358803103b6240c15a8efd09720a5400985f30bee1bf45578e450819076e11c89490cae076c48c8d2707720aac154894511a20f0447541db8bc20df416d81db19023b8a1dcc6870c220ee211cc6a70ec61d1a0edc36103623c043a888eb12921a1c35886570c2e00c4073823882e70924057817303b62f1c77283710e961dfc356847f80b602bc0188375816e0dd423f41db815e016c12484bd06f200c435881db14c912f63a8874b0d4e1dfa200c3790971076e1bc8a9a82e70924200899909de250c49f894d125624640ed89471f2a141428e851f097a05cc15286fd120505ce1818707115e05cc33285410b0912f64a68767097a2512282cafb0fc6240c4598a5b163214120edc94d1256246402d80af0ad61dfc353875106f200c40ed856f0a2603547c1456f8fc622cc52d8707055a29cc47541db8c3218940ed456b94d6289a200c24900b602bc77283710e961dfc3568400897b28dc58c44b5963a1b020f5c94303d62532124c0af16ca252c12480af00b625246b689df1cb50b86448826f04da3384137826d0f0a001c3ee8837160e072c1708c4102f909264cc82490df6251c4d188a3113a21ac48186f913ae22346a389450caa057a124c0af16ca02bc5c189491296092449543c1934e06241a48f2913e5092637c82488693062463f424980b602bc12482af054a0ab41a483790df63124203803086930a7c3a886b100620d2477e829700d623221a4cc490782232a124c249015e266402d84b50062039c1bc87510d0e0d2448c44b980d62d821e0c1891e510d2638388a3111a227443f8943128a0f043088da7069236fc3a786690756123464244b59332092405786b10ea20d1c1e08918880f062479843c18e0e229c3cb889d0fee226c4a1893f128a18446ed8d3f04ce29641808cd50782227c20b87b3100d099630885b31b410926057805b1dca0dc43588400846708144c58c2712f5081644c824911f1056e358803080b7016c119809280b7252c0578ca9015e00bc0ad805b040a24fc01589d3132606f44898e3d1c523cdc74e8e4917320994194c02f067a31a400742659c8a02e42068e05002508160578265129200bc057815b06520fd410284610eb2101c38189a30e0e267437e8f58880f00bc01580af02b60ca41bb865b1c523a747248415040a227443f86f909690fd62668fe7098a0f6c19e42058652056c015802f015e3a64359822d040a0cf41f18a0e8653016c49f415b815e32a40ad837300b600ac01780af127e28fc194874a87731ad438143299c5208ac5a7877e82b70dcc057874b0e52056a02dc94b00b602bc2588233133213bc4a1894d195207ae4a38949133e268c32b8689113a228c51a887f111a275c5a48cdd10361b0c360888b0a3a147c0f5845f0f35065e14a8c370539016e25882331332082c4a58943128e016c49583691b1a1be44cf81971291016e057805b04cb1abc4ee405b80b608cc1bb8949129602bc1be84b1005600bc375865b1c52090614e829505722ca403b405b841608cc057837304821be402d415b97222ed44e7405b928e2524344894b133e0df44a184b113322514381815b1bb619544518a6d02a2276c44689d700b5090635787550e9908ce0578dbc840b002c30080b987723922057c56f0ae200c405780b901261d7c52b40b9929615ac49f80af0d9e02e206ec39d07463b3c109820701ba0d0a05cc56b01722664057820b0a720df427789431f2a25244a3899f0d1212f41e883cf032e1be44a689a30cae22744518a5b146a21fc4468bad16922a843248b5f0a3a07ac3cd41978d12251438186551bb62274451886b111a275c58486c305be323c0f48197104a) (ReplayFast.packedGroup 6 0x2c9c208814107b2003a147c6330c7205fa0dec6fb00ce2ac40878011159e14e40de8c3f0c0618cc31c862b0c76000c6ac85731332061c6ec824b914a21942c782419c9a25320dec067156206b608e885a8353015400741618aee016c2bd406780de019a041c57309850206168805702463052034c98b05be2612033c2d100d606b402b80810df606a40338497093a00c41b1816080cf020c03486fb035218e431980671ab23a241b38565170106a603380690c76000c31c86330c06017c0d441ad80ce01a431d80030c7218cc04182d1182a1bec094817f929a26644a2894b02fe2522001c05b000506a64cc818712961c0c44d8aa5127e35ac4a0418792e625c44ba896d02ff39345a9406980d6020c1688011030e06f40d4803107b201a40bf41a985a200440d6418781060b44008805500ae02040d48041030e103c1ec8031035b094417d41a9801a05fa0c3c0410786084c01182570481019e04182d1002218ac0c3806700620f84208847b14e5019e31582d1002239cc0418067020e04740078c1507ba015c208840f089e05861098b330045020e168801102c218ac7398083005a092c14782128107004416881610c56061c041803107c206b41098aef03520a320d6c1610c5600440d681b6830f061c12881c4851f019c00783dd1e85092e04181610c560b440088e7301120a340ef803100ce041c007839b07ba06a60d485fe836f0f8424a840c835b058431582d1002239cc1e188a882d725944b88d6b12b105860b082d1099a13ac273808309c2022437e816b036e1d640d6828d0292016c02f894d1c9a08e44c58967130a25f44ad8973149e37346b541b786ce0e7a0d6c763145505ae0b0805b05a21bf404484e109ce13ac266805f05fe0cd40b581ad036e09743b18ad31c562a7c1b58a66836f26741258dd8835b06b4702416b842605840b5840307f606da125c89d113628d4552824912ba25d46b589688493393439141b785a20d9c0348e0d1702003c6178b45084105ae168821300222c9c0e1825100d601a40c08031001e0f647a1416185a2020c37e816102d60a3419a8d5882d705840b586fb1ab1058604482d10022097431c8b270482084c0b0816b00d2003c37d83c31ab2004431c849f036e1032120c1c505260e6a0efc02f005609440e28a67073506f61688011182a10442078123089e06e61098ef1004506de1688011036e07145d08069030a00c41ec817e836f097437d86fd1ab1065e58f895e82ff003c0b9c1610302070a0adc3bd08ae1ba44ce8ecc815f2edc0c48e32813f11ec24385ac80b702bc02d855b0eba024c15d815b013d03064f48e4a816b03a406087ce815f252c02d855b016a05fc057817318321d1a0b9c05b0ab6270c05a80af057606e44ab817f1236016c2ad81bd08ba05cc2bf892d06061b643a38959167e06dc32b81970c162a841db88bd178222cc12088ed046a2cec14f8167179e0b7a0dcc05b0ab6270c0bf805b0ab602d405782bb08ba05cc2bf84ef0e8e1b643438947036e144c80e88b3116a22b445c8b3b11061e5c2dc8919125625244cf824903bd06de240903900b502be05780b5013f027c018417f816a016c2ad80b88207198c332879e81730dc43a540b5837202bc0db80b900b61d842ad80b5177600c426c8a1e816b02e402d855b02fe00c40818101016a283c5d88f24837324fc02d8765037224aa0edc8e90562233a0dcc05b0ec225240db8173015e06e40ed82ad08ba195c02d87650ec215fc277891911d6378445988b5115a22e459d88830f2e101c0ef8f95128e267c344824985be2d1c44584b305c1076e0578173036e06e432b89191bc222cc52d89a9110a251c20388ea837306e415282af0062240c20088d08373195c0dc8ffd123237844598a5b135222144d2894711d60f044a241b98cae22bc1818918836f076c0db817308ba016c3b287610afe251c4a4892b133e1a2432b837104820a7c7108177206e06e2120ccd1135228dc58e41b98e36016c2ad81b916922a8428982ff17a6092a0efc947129224ac4cf86570d12268c44e88a3146a223425a41db836e016c2ad85d283b32c744d841b7815e00c402d855b06e905ce0b9894d036e02bc02d855b03b2077c68f803083b306dc05782bb006106de02d855b0e9614a4747417380b61d5c4a640af80b6156c05783770e9505c67eb8bfc82b71acc3a34147892209143fa8840815f02bc4a540b980b6156c2868bc90b3e130a057c0af00b61d5c3b287610056156c1bb865b1d321a1c1178e9d028e0ca472480b9082a25244a6805b0ab6130c753889d146a21fc41086fd161a38ba0a3c05b0ec2252402d87610eae02bc2ad83771d32196c1178e21053e253474e865702b6051c45984cd14b63f9c1ed89a90e0a2214007899d1d3623d2057c05b0eae1d943b080af02e205cc0db8b8f122106de4a68949032f195c4a38f69113a28d41d88ff9154105ce02d855b0cb608bc1bb802b005e09020b8c05b0ab6196c117822b0d0e0ddc05787570eca1d8401581b905fa065c69c8171130a26444c58939122223e432b8d6082e325344a3892b133e25244818fdb11d5051e383889d146a016c2ad88af028e1c7a0adc05b0ab62d2455081478a260bfc5c840af80b6156c6de409f8ae22e6a02dc09f0dea016c0578b9b02b61d040a3809f0eb6)) (q (ReplayFast.packedGroup 6 0x61468540fb84ba1d8c1b38a8113ce2a7c07d833293cf0d9c15e839c8ce70974251863907821ba4339867b14c22b8c1fb8127090e328c4f383a093bb09c468a89cc93b70d445d545798d2e138e1a78736875b0b1c1d684e300de31ec04984c71916120c085857893a7151c077858e812b187c04a8ccc81b70b0c27080da939f1ad43a544dd89ba322a022c05b00890dfe2dc837e8e9f1c0401c42e1820a2eea112c6110e9d02f62dc82e081670894007c0b3001d014e029800e8017002c05e4009801202f203bc00900ed0dde259806f1c3e0de41bb8a67188613261ef84e10991043e08785a6939326a4382860f11ed26e62b0877e935b310c26144b7896e24622e7c3c50b9d264e0948de692d3136455c41f586b634dc19383c7073a12d40fa89519c1a075a22cc29504421b3a100c459073e0e7406f82010045241e258857f0a76241c7b649138c2a26b2078cc6501e1032606480d108d9241e02d89648bff14542ff40a7814e2732477ce2106e21d743a587490ace1594714489589fa13ec06183ab1391209e543827a875b0b1c2718c8b13560eb444a8826875b138c4d583eb1916042c1d648279e4a13045d84517903e209c3f387a70f02006c4fb853f095e145a464c1150b250dd61ba8a688bfb059c049432f831217f2022c37101721d242438d1d0d723ab41158a6305fa0cbc02280bc835b0a844df8313035a22ca252c4a5127522f672888e28ae715cc74348b992da19544b848a19c96251a44cc18314051c5662187148833106c20c485d8a62288a42dc5911281212e016802b0d79209668f88251336396a41dc8e704ce2392412cd8d0d6a35b2410c74902161d1a3eec36b0741036606c82f68fb724a4133891480e301c4007437589be189c1f188ef090e0dd23e7c75f1c110826104874a8f6704a43ba83a48f63266c36747538d761d220c5c39b03161d0677082948e531ccc47347278d5a3b9219bc3370a651c5e27387b0866f0cdc740471384aa3d12367cad10b7a1b3a387c1290dd7139c2d746d98eda1cba367c56500611b2e48289070a86016c48a46b58aca1ad235dc48702c11ad62b380308343062431281a08d37062431282b71c663bf2342c2c31e4d19de26684088c270af453a41a38486184c0d1465b805a00bc1bd45ff8a7a2d322eec6a506a61cda1fbc77507ed13de32b881b09ee1c922eac3e90b37130c2af8375898e0dd4261459781f6169a1c6c5d31ffe165c26684c7098614e4084855f0ac200c42cd83b30c06188c343838d20560a7c4a587051136285c39a894e8ba726e44a5459f8c3a166e26d824c8b2f0f8c7ff45918a7a250a2c2c257182515ee2fd8baf0d7515de09484e7156115c635586a9006115be0c48efd056e3b522b5c76d14460e7a2adc3e11865150621d89b08a0b0e7c1d187a9200512f64a28611129112d60fa826089670ae463d449f9136285c44e88091ba50f66273801107b1125649e805b125d03fe1bb8379198200c206dc011191601bc59b80ff01b511fe1a483290312269c4fa8107053111f639a821d0e7111d61688a4088db133c2c7437f8a920dfa230c4d30e0d113e139830104f61dec4a244378d122522207c14317a910363338bd082e315840b844078caa251218fc66506321c82066c27f04f603340f9831e88072a2c351846d0bd910063448e3887f7140421b871e87b3128c31c84108783097431c8bbe876f1cdc6358d4c876335d42a4884a85370d9c14d439589ca18d467f43918946102a1bac4c10212093219ec4df07c6189c26184db049a042426343358dde0aac13e4329934e0fa40c4861f175e0d2474e800f17623a6c56e42fb8d222df44d1412b8b4a16b406f812a85c3106c34d864885771dcc2728306852728e4382428f9d7a00c2144c95312ba14544a8424b929e016c0e8cbc5127d071e2508e4682eb05d456c41bd830a38120d6c1570c26199c573418787520f4a0bfc3130e1d059e31481d081ab0354214415b8212058204aca73134e0d944fa406787ba0f14206404780ce288437d8046811f2514040c607128d01562d88ac2808f1bf4033801105a2023c087809500aa011c1e6815b1ab2071c168825d0c7238ac0408b27001a2d720adc0671501011e0238067150213ac26682d102b605dc6ac825d1c55023e02384e109ce13ac26682d1011e0f3437e816704ba38ac0bb815b929625144a386071632284c53d408f8dfa011c0ad808f00aa071c27084e709d6133403382d1002205fc0d681c5164e0504540828901021ddc58a415b838e06f40c3804709c2139c27584cd00ce0b4400886fd03722f5c0bf81ad092a1034516839102b5071e03382d100ae048c5eb41bd8dfa019c00882d1023a025402384e109ce13ac266817f035a2c9c14483650e2506b612e816782ce016c6ac418780ce216a0bfc6390006059a040c2d10022071c040802282cf061c4ce894b0e06313c12540818022127c20683c3001d011e0338ab1035a06f40338ab7051e06f4008806701022b3c0bf805b008e000c0b3825700461254211841308aa14220b3c28f00ce004456782d10136016c023800300aa02040e28b270282003c0b383d91e86008a147c081002218ac1f08411092a008c0b38257164d05fe1398e630df6019c00882d101360154567828f05261bf40bf429385a2004412e8499038a) (ReplayFast.packedGroup 6 0x2312086c037146a385c0f883090e46110c3fb87fb0e9e0aa454a8bf306d20bca052c037146a385c0f883090e46110c086830680070edc2bf84f31516117401b8a350612385c391844303e2000c4b3851b18c20292279c45d006e2a2c51a8e17000613cc05488d489e700dc51a8e1703e20c2439184430c061fec13382ab009e1c144628c6109e5000e0018e3a876f126c3ba8037029228d41848e170e46194c2898c1f0dbe096c2438e3b07ee3f2c2ef436b89ce02621b4c4f511890d0e12e8cb906d229a2140c49b183e1b9c6108ba70d9900de3fd826706120a045ca87f7146a385c3918443019e00dc1a1878d0f721704155880d0c86201c17642f3946a385c54587f704ce203401c82f2868728d43328e16861f1dd44f440378ff6099c1848281146a1c8c70b8b951516199401b80cf08861e343dc80510556252a0e5c5c5129104e62bf88c4821b28d418487230a36385c22187f704ce2a6c08640598ff628d4124813900b217040e583090e462fcc70b844313fa07c42bf80a91189072e18482a514ad0436032880c80b304e4124805b151621fc3fb8a350612099c08689671316029c4c281cb09ee01643c840a78eca0edc05386b1061d04361248765027228d4184871b04e60b6c550836b053e0aa415588f711ba0d9c09489e90a0a0e7c6588257021a0d0c35a80310e9a039423d85aa86d7016c09c8309146a2a844b287fb13fa02a651a83091c2e1c8c28d80a9020504e6124805b0ff628d41848e170e46194c09c8e3b0b820dac4fe8bf3020602a44a0436b8ec20a7c15488eb04ba18bc36986e10d5e00c41b58d788153110c3fb830904ce02a454d880c8b832a2c4a541399516252c2e08a9d146a0c243918e1708861fdc3fd8267054a2c04406827d17e61c9409c879f0b7e190c17680350f11170654e8a3506121c8c70b844300b6099c497880d0153170433280a8953b24ac51a83090e46385c22182490afe2a2c3fb87fb12960a945808bf303e2231454d879e86d30e747a680dc8397259c54e895a814f1d243a383690d6902963fb8849152a072c05280a6953b34f44c2424980b628d4184824881531fdc644864301512a6e27a8c8d026e330a054c0a905d901960f88f0700c92a3651a8e3b1c2d2a2e51a830916162ee252bcaa1126d148651a8af30fee0d3454a80c5137a110c1338033101a15fc27a85208b8b28d466940658b8a019219fc1cd067d295628d8292940b09543ba81290f660e8c5d38df88e332de438f471185863622001c61900051c36312800287ab0f5463a83be8b6f16dc13688908d4b123434682248b6b40ac80f829689cb16d4352834f14090ed624e83c908250e56607893e85c73c6c17a42c789ca18d43b78719058e128c3b7863509ca004c1ca8413076a0b8c37a83ca81ff03fc20244378e1a325c21b86870e22253a169c02f005605841694711904239ac565871106f239ec3a849cf81fe3bf2410c7491ce21d1a21bc437128d1c36379862714a21c323aec9870d122632386c75d013e016c34386f70dea398c3868241109a1d243a3836706e2310c48c824b04ce189c62e8b0f18b11d764c786890c4e26223a2ccaf130d1d063458dbe8e4b0c646758ac88d2b18ac57646018c1e314c5b745bd86ce0afc09489e9073e07fc3a043b78eca295c4e74237854208dc1a786a1076d11064fa87a70f96110224ac53b0a8612522d4c6950a9a320a2cfc6010b520a722b2ca5509c201b42cf84c288171ad466f409f8dea027a183c51b0f3d03f672c826706e2246204fc821013e1ad43598c5d04561abc3a28e350e621bcc7318c5904962c4407e872111661bc41338565123103f617f830905ea246204fc82101fa1d74272830700b61bcc3a585bd15ca08c40188497013e16947448127002614d422a840a81fb2a2c1b88821151608c407e85a98d62396a07ece631232099c3988e3504961bdc4108a8b046213943ae8c5918ba38ec8108891115a1c9428985a90b4a03f424b803095171d743a54a8784623f7a477c6671bc120863ae882086e71d243a383730d6920863a3884d0d69159e7978821184915963ae837111de02e43a48bfd058e159c35a856504560cc66338eac84c304841cf83a30662098253dced3139d05ce1a88bf4813700440b984a309ce307420983b5035222a404d44cf8ac631b219dc351067511b66e8872285c7007c2508455153903ae0828aa8819313840088c29167204746458c3f006100ee29d8515113a226c4528a35154a219439181f31012133c25384bb019211b440684fd01d600ec57f82e31e7129b63ba87b094d31dd412e8a6589462c1252fc51b17f11b4e24d86d294b31d845cf86b50e8d0cbe312832e8ab71aa42ad4a43899e3042230cd9d08c11b4e3b186d28d7b1b8460f86bc9483016c37b807f0bfa3f5251fc7750ae235cc2b8803104aa1b82519c2c300de28ca51cc55b006128ae55f8a14944f38ec4a64a1f8aa637aa50accb90965284e3ba8213073e0e7409389c184b6008a3a6c6b50e990cae19582b506b629d44e08a0f941e04040044a0fa012040400547dd82421f72501ca8b0d46353a4fbce33052927d62a783510e711b3e3b281bd0d9d11d6094877508e927ce0c48ccd057a38ca4f7c10700ed15462a88a4293d7139473049e982520afc1d148258eae2092199ce1f09ba))) (q (q (ReplayFast.packedGroup 6 0x1b644a08495086e195c37a8963176616cc4448a3510fe37c438f4245848a25c207fc2d501fe1bd44b1418781ae283a07fc0ff0b86065416a894101fa25ac3ad84950b621bdc4a482b30cce18144df8313116622d40ee8b8d167622347278a4f1bbe054423389530a7e1eac41681870b86371421b85e888cf2cec253854b0de237141358d130bd503fe16a80ff12d50b5616a805b129e01fc48c86f700660aca16ac16705a903f637b846701fa14e42f2896b0a0f02e448c8e6304ce141a2f2c05b00fe3f52233c5fd0a7203f4233896a8a0f1bd428381d11c9a38ec62e8e5888cf3a1c79f40fd892a14e42f2863712320c0c21b86d100b6119c4a085c30b721bd45c28e630e9613c427c80fc8b8725bc2e189568db323c42e188ec8da3253c21b86371232179473a849488cf14e4233463780fe14e405c896a8bcb179432b89708bcb195c12245c38a8614ec4a7858b80b625022c3c5491905001e376826904d617340038d7a87c31e8c3f941fd87c2126420841c58d12206c72586690d86145c43941c3838607f40e2409b8c72026a176c6230d4e0bb4784404f858229d41ad804f1e2112fe3b7863713d505b642a816c88cf1d2c5358e3081d70dc436889c7021203aa22fcc3b136110ee017802b02c110c651186d88707339c6b142eb86da318a148c65512650a2e1b884bf14e109164838958822730b4218845f0f0e044a107c2911fa1079655985711cd600c20cdccbb1229051e30581470b721a444368735118222fc59d887f0bca119c40d41478c161a44122828b151e051c440888310fe296c45a88890e061c7c36085870875051e305820f028e03dc3d587df13661a4440d8e4b03ca22cc45a8b3b14b6223458b87050d8604ec0cd817c83cb1c8438f80d103ca10d43c3428b8c16230445f88c314b628d443f888d0e061c7c40d86c1086a162c2484245828e182c1078691107a210417587a70fea1cd46418b7b1ebe0d4445f819b146a21fc122872103ca392a0a3c60b041e16e434887370bae01cc50d828b118222fc461843508ce2cec52d8a3510fe223458b87030e42392c36186c10b1607941c1819b028d0bae2dc88290f4e03dc2a9807305d60f4a107c5b90d22083c4618b731a06085c2e18b5e841f1a4444689d70d86083c58b470d805e0af465c885e8e03236426989548da73b0438146cd80560dbc17c46cb9d821c62339ce3b0e3d190e14c829702ee1cea314c6650cc62bfa2e2c97312b63d9c29d805b12cd170e7c488888b833b3c1ce458391ea23cc2c188f6892b24c424a892c8acb1b946fc825e8a4323e44be89910cba261458d8d2c8a0b0a644f78294881318e420444f3825213842798dac896b185c307898288ff1d8c2b9847e82df381c0b7421f843e12d2102c7010e12081447b870b12f510ee21d849089ef23b430b895889eb1c144758617129102a63b280a889e7128c7a58a051a1511fe56a8030881738ec5e843f1857a11fa1dbcba106d315c47794343957a28ba187c7650f6216f2183c2bf06ce31ea179c4cf00610bb6311817485d71a6403983af05150ace365890883e318e46e041eb8d4e208207fc62901fd077e1f18564839718e42518b9d0d6a0f04534825d0d5a00c409087dd174e16aa0aec76114b22e7c356840a827329a433986791445043614a87110539038e1f884ca81c304a415e84e70c6615dc0088c151aa201ac1da802301c2038c0ef8031092e30fc4c940c58c5e2a0a056c60f0e0902a656886b502521c4a052c53d18dd01962b887b680b330e4381404f8f52283a026c00305521f1a025c2cb0f6500de12b8022800701644a78037009628d418480030e461fec1398d41189200cc0868342806f012c51a830900061c8c3fd8195006e40345f94037946a385c1848723088600dc0f887f704ce1e343e4804e809728d454580031c2e0c243918443006e07c43fb8939069a212454a8137018a1e3442c8643009a065429040038096000c01b87f7146a0c2439180a500ca212409b804d032a00dc51a8e1706121c8c22181f100b209cc05481391991019601b8a351c2e0c24391844303e2000c02580a50f1a20143dc8a8b00f20df43fd826700720194159827d1c262032052ca8b0b8a262c3fb87fb06121c6c133827305b602fc28f80c517e625cc175829f0eea04a41a389f88097000c01b814915161fdc51a830904ce1c8c0e5804b0a3e146c062810d05d623ac1a3825d061e25843868b26809728d470b83090e46110c01b81f10fee099c3c687c9009600cc0ca804f814a0134000813705d20bb41aa80ac809b00dc51a8e1703e20c24391844310cd012e2bf810d05e5000e01b85c515161fdc3fd8a350612099c001898b11ba013470b8723014a0aac027804b03e2110c3c6879f118a1f243ea87c11616057444d8137142e0bb469880ac8007000c2e08033032a0c1c0528a3506121c8c01981951c2e110c01b81f10fee1fec13388d512c20aac027804b0f821e343cf889b0f921f5458581ea860f000c2e084ef151a170c0198195146a385c1848723088600dc0f887f70ff6099c4a188d117f60aac02587c102061e3444d87d50f9207ae50b815d1a6207aa001c5c1000615fc3fd8a3506121c6c16d8723021a0c1c1a1cbf305e50c1e3ba8273053e0d0c47542f3806e28d418487231c2e110c0f8857f014a) (ReplayFast.packedGroup 6 0x2f4a027cbd10e4224241898930800301fc000892b0c6e01fc379894d000224ac283894f1772030c19e839503a2250416d8241128603cc456840d0e46252417f8771009d000606182ef0de625345dc88eb1cc606b44a481e70c420dd44a6894f00fe23ac0d6894906fa0b6c0e88395058e250412080011285030e37b82ef0de625345dc877b11d601fc4a08e63128e1824191892b097e0c4c0d6824112922bcc68088b3115a19bc33887fd0fa6030c150882701d636dc59a83ad0dde09ac134896b1129030e379894d064624ac03f89411cc612fc1208af3115a1f4c50b82ef11d62ee40d689490dee1dec46882a7092617f44a7885b01850c8e37986f500fe141c6ac87710645124e379894d17720bbc475807f1cc60b6c0d68949092603ac4a74493929a251c1be8395128212fc120894309a214920f3c3710bd203aa0a5c33d128d00063cc8af306260a8445681e7142e1f4c34f800109fa13ec0618437014610740a5878485df1bcc16282ef0342124a292c31315e6079c43088ad0d46045450b800107021ce2249c07f129a06c4177840501d6253c42d82411256398c1898be303cd10160b3872485df1bd4177809f08090bbe4a686f5128a2524333807f04821c7c4598b8d154e2cec177840582ce3562177c94d0dea25143338371080a251c2d886051c9e0ef41628371052e017c20289471c4205dc4a182ef00fe25042f385eb0d0e0f347728c4302b624fc23c863b0cee35aa1f4c7e71062073c63c864c84771a3c11d41ed86260a9457d8707115e147c28e889b14b6199450b81ed0f0e05cc1a786d6827705f409d8005160d083e249858d11921492048c06f1916132c1f48f1d18f60a745d88091041e003c219479b87be00c221fc43f077d1b7603a8a988daf1a742a289b28d3b227444d8a35142e1e7439a45ed9b5e310a2ddc347199908263ac8daf14d608222c4c5e70bda16ec1e9454b88fa152a247c48f0ff111fe3b1847f0b12310a23fc7631b6211fa2dfc0d700110636082818c85370d9c3ac829b021211922b5c1771e9111a671d8de08257128c26c812a88630b0c0d042ed89461d8417642e385c6061e0c382fc87ef0afc2da43ed8a72320a062c25d01890e66307869d0b72280c5008a4901ee204213dc77504f6288c29884a10cf216ac1cc86e484f71dd413d83ed14c21b5c5f343ed89421dd41f684310dba168a13dc77504f61cbc1fb8a60886b192c32685bf086a11a43cd40378eda288c2b5839d024e00da3c6c49d14451e2612e82c907391dce33787868edf07bc1a588c48d67127438743739a161372174c25d0f65091e35a877e833f061c17a40e98eae0dcc022874b0d661ad2063c78d10b2149201ac30104ce0a9446088bf118e1ff452d87f70f2e2c0413e870505d2227c1c38d53070a067c063820d01d200d412347538ec2328238ecd6d13be38c21fdc3710d5a1aec0ad810507f511c644d8aa5114622342388ddf174a3342346c5711d25025e30e83e300ea339c1e280970775178e54481a68b2f04242cb454b914a21942ce8cab10210d66014835888d722744048a350a2a2f4476c803a81872bcc53f8313104e202c14186ef04d213f427d81e7018611ac2a541c5903602f420e81c48b37218c45988c1175a163438f87230bc610f475f44658ea62b421fdc1f91bca0a720edca7d03b5087642988b307f5076626c859a804b0ab45f68617110a090c45188a7111a1e5c2a080ed004a0e14745871d0f0e2cc44d8883f08c900961568243110a229c3cb88a3111a185c076802516bd03b618b9016804b185c1568885114622342a08243114e1e5c44e8a3517da087401280ed07161c740ec45418cd6150210ec21d055a221444e8a350d1a1e9c57f831515411d3e09482b906420d6c1cf87750315166e1f186230b351d3667384c68e7725bc26a8efb01b6236a392c4bf18b11c464c3896f1c322f42168c2d11845167645288651136285c4e944ff856a128424d8cb9142509ee2ce8532829f09746094113949223d2000c4370f6a1f1457988b710ca22b43e988b30ffa1ce41a8847d0626152c0008269015609f413d84ff00a2053c089454b95e622b43e9873906a211f418984370f561f1464684fd0a960c4413580aa822304441a881988db30c4c45988c115e61c84362851b0c5112fe37a84be8da30b1c4a444bf813e1c6c6ac84bf0e36027c1638d588d8b27d42ec87a6838f00840e346898062157c095409d823e01ac04e46378ee60c8e160835b009e0a5c14a8323064a283c17e822716ad17f63ad8573973e15cc6218cde8bd31d6c51d45e59d2e132a2e1c74b1cf61d4a075c75b01d602e2079ca170fa61ce439a847d09f613f4079846b1021165673182670dea1bdc664889102ce31722a5c035018602aa0f5c75b03d5141e3e7875f058202e47638a75090e38fa24ac78514121cf2233c00f05ed10de4fa847d136510b664589ab0a720f3442187348217120c14c810b14cd0b56362839e834f26444c589850b721a245b140fd8dea1bdc07e853905aa069c4a7875f085a2464122805b12c616cc7268b49115a092c6fe82b285ab0b543988a4112d50b564a7805b01fa14e43b88506834f3d7412286670e6225ac29c85fd0db21bdc15981a710d221bc43e88b50e82165438f40ff8fd226ca07ec0fd05aa25ac3ad824501fe)) (q (ReplayFast.packedGroup 6 0xa7c4a680bb05c2112401881b50c2606cc0e785e30d0e121423d8411099a022a05dc001004a29c40508371007e0a745318227052e0a7c4a6805b12821cc405d803110061ac41258ee50a721ad4726899909fa214c3d78a5b116e1c1c5ee40bb86e200fc14e802514c62f4c11381d70042016c0168467031a10ac77285f7181100961b8803f053a00940a2822705e20be2012c371007e0a5c14e80bf004a02ec5d88189032203cc06b80310dfa06343418397017102ee01280bf06e20bf401f8297053a0b842e886fd0d06184c1cb8edf0176035c1984025817e00fc060802501e70dc414b829d0be606445ad8397039d009601f80bf06e203040da82fd05fe0a5c14f829d129a016c1708215032600bc75683970049030605f837105fa0bfc01f8297053e0a744a680c117d60624161861305c2073c0188487090a132c0008fff011a1c1c5e5889c818302fc1b882fd05fe00fc14b829d01ae03cc1708ead072e0dc401f8297053e03044a640f386e200fc14e80d705fa2ec40c881eb00620f1400740d786e2016c016802f042a064c35884db1dc902ee1b882fd053a016c05d821501ae00bc401819281770b8405d89d481af00041b88297053a38a47568ee5072e26e205fc37105fa035c17f803f053a253433a80f30266050c0818c43028235a405f85de8287253401f80f301ae19d41b88297053a31a41178221028618b437185df07fe0fbc2634143850a05b2099c15d06e20bf405080e28207064c35383f51dca120c0fc803081e7035c33a815d01420bfc1b88297053a2fac0da81ab0bbe030c071c05b12821cc4726824b0e4622b43e98c5109f9030e62180bf81c6131201fc37100b600fc0c382f4807f00fc1b8805b00ee00bc11582271dca2d6c05f82f7071e030c52c843b19ce1bf4260873f08563022061c00100b60dc401f807704562d6c11380bf05ee0e3c17f8e21053e3b9429c81c900be2534398877f0ac2030c30d82c3034e092c7ff870711362a9425d893e81870a7c060c05b004b023427a889d146a009439140bf80b60dc401f807704563b940179009141e007c21580bf0876130460440bf807e016c050837100ee089c710829f04562d6c7728539129a2504398815d0ac21d9469c824b011a13d444e880909fa00964a488eb004a24aa046c001129501de17c81d7003a283a01fc37100b601dc0ea803e80ef3d3c10a403f8dfa072401f86b513863b940e9805b06e201fc710807700d6021c04680f3006101de0e4803f02ba1ad44e188151dca050c0e9805b06e201fc710829f129a01dc000805b06e201fc71082d91dd602ec78c861f0516070406183f907fa165a03bc0010d0e347435c85e300ee121404584cd0985022e383889d10fe252432b88a0807f000402d837100fe388414f8133129a022c77280b90d0e05ac01f807500de00c4356877f1c0a0cac1cb8a710142283c05f80c10002174c02d8e4d12821c1c44e8a351d1a1c1c44e8a350e460c6438f88091692040c4c188f7191a1804104850081830004622898513162d2432b80c0807f25340458ee5054200fa0b5c0010d4e3bac3bf8101149900fe02d837100fe388414f813300be00fc383889d113628d443f8aa502d60a2415d416b8d0e017c02d8941189635ac15d84f10ca219342dc865712de1a9c0b542bb80be016c3918b4905fe05ac53886ad020200c201fc00100b625044ad8c450b8a25cc2538c4b108a2a9c4048ef509fa13ec3328641101a2eb401f8af0854300044cc408b80b60dc403f8e210212310c01886bb00ee0afc045808d039e18b461f424780021a1c4c88371053a0a5c0bb8e29053e1ab4358898d130e34ec1dc421585ea16fc17e40f381e6030c06c800914e108261358af083d7177c37e816c83a300043438991052e0a7414f856a839f00043a482470ea106ee15788e281bf004431c805b0946139c35a85ad0b4a104c06f84550a69059e3538d8482970b344aa40fd85aa0e8a04fc5ed0411000607e8001013e1d7c160809386ce170c3a58131052a08bc62140018dea03f40008919029606ec04981d102ce0aec37982411cc6253418487230b2a22b20b3c6f7000224640e781671991073e0dd86351bb906ee37b80fd0de6253431381671286052c49f894f000224644818cc90006062445f8a9715d1059e0dd80fc8297137c07e82c10de60cf46678d5882631d1c4268c4281fb059c0a585e102ce03f400086f30dea25346ac888f13760b1451e87430262310a0b3c0fd00022464731826702ce024c0e8894912561bd462e89450de222cc37989bf1299059e07e800102ce1bcc447894c81fb03f431081eb129e1bcc4a6800112321bdc10a89031256000c1a68817117e335c22287ba81fb1bcc4a686f7042a073c00089191206024c120892b0fc6099c4a088b30ffa0a844a7875b058e234415180fd0dea364c22740fd8de625344958215039e1bdc48180930482000448c87e311661ff44a082a1129e0b1c26f80fc858f13ac3ad800112321bd416b883512890a8629e8e6681fb073c000891912561f8c45b8865042a234408b84d101fa163a10ac943039f101462c8001123224ac47586f71206027c4a78a8b102e1ef436840ff81fe073a0f3c7eb042906b6474893716ea200418e40f3890e11ec2d340eb894e380c25d40c381ca0d1203fc145030e) (ReplayFast.packedGroup 6 0x20742d989e3160e00141d78b2514ba18246e24091812201bc7f283d4832336d41b6819102060a521fec7cb0e6d0fe63b58c3087ef0f543558e6a87df32d40b543d5859a0a3c01841e58c46079416686dc87730a9c05d43b785e2224c18c43ad966a08421d4ce3b0df62532148c291126d0e5e3ab8a7a871b240c37d838c872b101c4a4438f91ae3844469438d9206253437e8e3a82cf059c176437f8eaa1c744cd8c42804b1be4012403b996200ea057c0af11c90dd6253889d08d6198c77a43738556246400188e086c7299c3464359831e27da1a2c6c3087a1b1a19ec1f9006108b670f822d096508261048372866f049416085a683c308340f04331856a116203bc51f00ed062e1ad818a828f195c0a340e986e203a2195c4ef0af90c8e2778534801313bc004400b89de002a18cc50f12810bc6284894085df14344a042e39f722502170c42712810b662978940816302c44a040b7816e250216bc42512810b562968940859b15b44a042c98aba2502163c55912810b162ab8940858314ac4a042bb8a52250215bc52712810a3e2b489408517108c4a042899072003a0f0c1e10a2d050e38d814284c300ac130418b857e062a143c36708c9039631183b681b3039406c4285894e0dfa061c3b9018501a603482a080ab181c02a426387520f52124c7650b79026e15c809a819318e406440fb94da03ea123c76d066d09061b18e7882bb32e41fb40e982ba03a20fec62303f908e631589ce846718ac4f941cb8ec6072a113c2b5155508065d38200843b18742e74215845e1c5209cc76d027106e616481b880cf187403342098c7230a20fcc4d91d21022e380808a83d713dc05f41d58eae159a0e9c4bd0119074644b808a839f267c04641af934202f204ec01109ce02740d741c18ae236120d7c189002206ba0d3c0110c56069a0dad00d120506ce17d890e835f18ac0d387ff051d06b61528902835714444a041a783121a540e18263176d037e31c8c290ec2037a0cfc90f1d2a051a0c9c60b0bcd06360378ac0830f263406182fb130d00060008232830300044e8416d80020e320b5c0010ba5050e0008238828300047ff413380022e5a08ac00119f100e600080388207000416c4101800224e2079c00109d9038e000877681af000437f40c380022642060c0010efd02fe000895a817b000448840bb8002237a045c00112f9020e000863c80ff00044ce4077862e045443040698002036c2e9405b946a016c4a09021141a24741248908809f0abc323403f8c7200442738dc6801f0004012800f0dfd00ee35a89c2801f000402d8371001e00fc027807f1c4200ec19582b9050e073c538828b0202310c01880b9090a020c26c877e807f003c1b8805b005e0b8c1138e21007e01a415c8287051500fe000805b001e0dc401782e3044e388414f822b1dca07540e480bb004a00ec58889411e26158462e877f1c0a0cac01f89e51eca01dc365851513c100ee000800f004a0dc402d815d007601a4120808b005e1abc1718ee5044e14e421d8e2100de02fc4a5408b86e2016c027807f1c420ae41438a71051604046218727006101a600080250dfd00ee0ae837100b61a9c77281090aea10ec0b0804f00fe40d2007c371053a00ec5d88191001e1a9c77281f91471003e000803b06e20a740c8808d17620be40c48297053e009416d805b12822c441198705113a228c4358a35111a022c77280b90d0e17dc3588031001e01a43b289d90e323ed428d851905fe298c0eb802108560eec1de80bd04e606b44a48945142223aa05ec8ab1f5901a6000808b0172009401d8371053a023414b829f031208cc382889d146a21ac588805b128201a43bf408b8002009401d8371053a06440468297053e06241198705113a28d44358b111762016c4a081f90d6a310c35d81cf00d30cac7b281fb17a23d8a01fc00113160094119805b1282022c195877e807700041b88297053e0a740bb802500b6250401d814517a6060417e821505fe0a1c08282e11dca057434380bd007e25f462288f91222055c290403b800203040128c5d06e20a5c14f829d02ee0be40c9861300762c4417081cf133a1a1c1238069110222cc7da82ff1cee298a034c0011676296c3828068818300040128371052e0a7411382f5050e1bfa05fc29f06560adc65f889d146a19cc4bf88fb127623845b38974817700ac017837100b62d6c756822b05c501de62e8c0d197d013e17c8077033d00ee1b88025052e0adc309829d030202ec0d781b502ba013c0fc8c4307f600ec0b040bb9a2e3004458404f8002184c0ae8371052e0b0c15b829d03120a7c01282db00b6250477286870d5a00c407380bd1c76013c4598a5b017e2a2405d40bf8e0e1c1444b86070e7502f64bf81d1130d02ee000805b12821cc44c8897d0cba261449c8973188a237c3908ec9022e22d42368883042e02f41ac408b800226444be88f912e624445f289af16b100fe62e8cbf1d8222744518a3513ae179c4c3840b12dd00ee23c86e2804b00040128a6306e200fc14e8227081e2f4c6008a7101420a5c14f894d00b6250439886fd011605740818e4d031206d416186130bbe174c06180e304962a24383889d14b628d410e89471286013c2dc803b127d022e00086fd004a298c1b8803f053a2f4c11381d7081e30040e48a71052e)))) (q (q (q (ReplayFast.packedGroup 6 0x74e0d0853915be02b20d0c1c70a8624fa0c0c29f034101ce3038a0100e623041e68a5b03022c620e3c021128502b6056808c835b01a4475415990fe21ac0ac8b08826732d446840ad8df202b40108133129d056663c87408267252464b892b128a074c48c8a1d069a230445d8a5b11d601a438140f9929e265c4a1892b127e074c48c8543099102b637c80ac81d7234451988ea815b0b6c4a786fb02b10086046894f0df20082043c2ad015900d630386990a920a141e883cf006a329414f864300be35d40758aa704da09bc4608494806b227444d887f101a285c2db873d06a60d5420d4021806a008437d8061928a251c5f18607036a2dc450e4035835a00d426c84cf0ed2128c0fc803106da01842d7808714c21cac42340618a661cb46f940358df600d40108945128e2f8c49f8607036a161a01ac92b00c206b437d80210d7e24644818be3069a00d450e4061835a0aec3b482290e5e3b2c25084f701f20b1c0438030804306b40ec81ad0df624ac030802112320d340da81328147107425d40619256008437d86bf128a2464481834d060200d42d08a1d11d61a1c6c2402180421bec16d857f0e3625144958903036a071c0ec834f068e16cc49f84a70a9207fc475861500c23484641889d1136198432f849f0c7e1a7c4048a1708923134051850283ff36140c486870ae20a74342805f02820ec20e3c1d90267251449f8d6f1182296c6fa8707079623aa010c6fb0ed20aec27b85711b0a08a4397832d1d96008465e84a1038e40f40ff85650bea0fcc09982d708b508a627b82bb14c21cac0588229054a0bba07cc5a50b5603e417744fb8b6625121e5c62309461da4266814109f600441ec857108260f7436f8679079513ee31184a3099a050400883d9023e104c1ee8adb0b5d13de15d84f1816e0b2417744eb94a21cdc4608a5b0873073c3824407834e13d20d6c6f903590e2616284c2868b0e246fd838682fb0d14203413d827a05f2152c2c7006106b627581ad011a253c4a284d9054a180c03f80010baa0f8c44c874c854b24ac4a48c97143a230452d89a5054a0a4615788d0835b13ac2bf86fb129e02340e98945129206b414881b5087106b64a48655035a10e2248c2671b4112367b8889c88731a2c3828c831b4e334444e889b08c610e4248887f142e20f43a0848d10620062277c937053e0abc04e88dc89db16cc4e244eb8df613aa224caff0a46152422444eb85b613ac04644c1913a228c44d886b10fe1f5c4468a170d6e1302275c94f02b325244a2861102b1137e1648030880f33f436342f58c3e0d24194823105e90a963828945125637d415288eb0666240a14ac2c5052905662038945120616cc0da8705165e2274451889b02b2054443f888d142e130226dc0f70aa913065478b730d16377c07b84c0897b25246c3893e887f265c25e423b8c2212b42578ddb0d4a369c32a8151047632343c087ab103e14fc21f42978b163c8c6b583cd00be31a40c7859e80c72fc46ba83cd00be018c197829700f2040a063c58f18ca031a264c34d1ec1066e48285490335069e16181a6898f241448a8d87121d130607f89f0897f000411c807e883709bc17289e3083a106c4da44bd9416368c39a853d12a512ee3778500892714ec29e895e891b12344968d87126d1236246895918aa246a246c5490f76361c491446b85c211aa241c93d055a23f223dc78b0fc109de5c68a5b0de2172c13b870488f303dc6f44467831e1412229c53d19050b9e37782e709f90bde08682f6848f1c5c09482bf048d107e1ad8d3687d32dcc12243b78c9e192c34f841e837f18e40df43ab876e0a32036c11d00d9095e3b6825710ba1e3438742d18a720bc212bc76d18261cbc12b8532841b1db415d872e840f0974530876b05a107a6094867d0eda081c340845308cd078646088bf11862e34404887f111a2c244e2874113e21b0c3608669075607a4439820d026e123440f81e107d101b603684e11561081e12b820718250ce60088633092e139c60a8c3f17dd0b4619c82d088db19ac3c3446b858e0bc20e2c7031bb62be444e88a302a20564404887f111a057c0e244678eda14cc2d744658c1a23aa22cc9831eea2a3a227c2b305f506be38181af0f0610ec46d40bf817e0aac469443b8556268c46e43b3801e249a14ac2bb05e1094e815843a845f38c476d422185c60bba043c769094637e41108a650dca08bc04342218ed2128c6fc82530442021e25187690df60a7414a8103010e1baa12fc61906d107fe018857107650086017849b0d521b9436f81ff0c4a097a00ec021003a0c8a224c47d0881111626c84ce887b0adc160802288773654018442b8936121c36f428b85160bc2062c775018908ae12a822b0dc9109e15b82c113821dd460f86e906ba168a212c775059204847a0442389360b1c2d542fd868200c210ac4a316d104c63ac8b6506ce04c410a8f36849b093403a8226840705ac0ef82a081ab06ac177844b01a904be0188203025e0bf21fbc3f715c10bd60c4857a85b318bc35e86e1046208ac17a421784b2058a07fc21701fd0b5616c82d485fb0b8c17e43fb8eaa1c741fd8b5a882b08b40378a1507aa1322207c53d0b35102e20a82f0878f0d6c17a8ec7078e0e745e98ef885ab0b540114405801600240d443ff899a322c15043af9366) (ReplayFast.packedGroup 6 0x5445288c5d034619540f087350a7232b480241a394a21844052805d002e0d6c6b38d37132e05660e4848d0e0505466cb8a33132e40145484135814a01744b6867f1172242430885b31a4223c409a891d19da0544519896f09c210b20a8c611132e254c6ed870304ca054444d84a90956285c3c2855114121cda09ac01706b6359c6cb8d37132e25bc0e4870317ee392a036c06f026a01b4692879a826b13844d540a5928a01740b580170c221c0c44e886b014a04d47e940a580ba250c0b586110e06226c50b889d002e056405281c51a561df40d18918838b005c15e832706b620e44438d370e1a2ccc4a84159832a05ac1be85e11dc6070c30887031136285c6988d2b1a0a26cc40e889d0c22325c2298158838723441558902835b0b745b941a3941220740ac418191ba13544b8405d929e1be402e410d899a06840a0405d802e1db4086818100ba04a415f806f12d232e44f48d111e6d0686267833c80bb01744a484cd021a06040af8001002e0df40d08a510df606447e984eb0b52320c16d80f7102207e410582f2834305b402e418180ba005c3b68141057e1bec0fa8fd2821b0174266810d006f068400b82bd0eda06042d28531006e38dc65c41a1802e09046854181802e0af424b849d030106463f788ea830332e401b4135826a25120afc0170eda0aec14a82c5071216942238ca6821b133400b810d0281017637c805c82ab0384471405d929e251402e84b1002e15fc4a486fb0c221c0c44d8a17113a21fc4358c9702aa04d4112874116e62a3c48c846309f203dc1a98554826b240c0d88f5681ff0b1467b405d929e017403f86fb12921c0c4818c5d00fe251444d8a17113a21fc07f8c05030103fe44e8c5b01fd04360f4825680bb01744a740e9826a172a02ec0170eda017414f81f501d21bec0c8810d02be255448589b705560ec446c805f0aed057e37d805d032203a4602815f1205064600b876d121e064410c82ab10ba14cc2c288dc82670df42a48a1f1ade11f41a38811199a1cca02ec0e900ba25544db8a0b1b4501760748c0500ba2522074c6fb057603a414f81a1121608641558189026623620d0c0e905761bec0c886110e06227444d887f142e05c20afc61102be1c0a0c8c29f121e0864155818911ba04ce00b876d0c561acc008825703861a02074c6fb03221c1c44d8a1712f6242c15d80170eda26dc39b8347026633340744133802e0c9c099419192921c1c44d8a17113a21fc0c0c2bb02e32a3c3a085390815017637d870700ba057e132861104ce03fe32a84c080bb1c1c44d8aa5142e227443f86111cde01744828ddb04ca2dcc4f88471143e04dc17281e301fd055644d8395120616cc6fe84c0826b194c2e38c5f0e5d04ce3978a8f16e614e41a382f10ef22ab2086c00101d21c0c50c84c681d31ccc48f8e551bb502b62538912802f1be404680ad002e1bec48181b501d205ac150892b00d20dfc03783e51d821c1444e88a30ff61e544a2877b11d6252458081a3123205dc5c940e9815a1bec0da8707114a2194451888d002e240c2c58731128624ac4a2810d04960dfc074410d821a317405686fb036a1c1c44d8017120604cc1bf83fb1bfa2462099c0170df6240c056810d1286162c08bc9471292251430383950389043600b8117015a04344a241178e620f94125410d8df606d4383889b002e240c08689490eaa1a9c5ad8d1b12310436383889b01d72a944a189030b6637f46ed89190ef60f941b88189127e0b4c086829705f103a611d8948815b023400b86fb12061cc40da80e9104a02b403f81330e1203ac08b4133802e1bec48180e91232099c0568c5d03aa1a1c412807f0b161cc444e88a310d61fdc40689d704963b6c117892b128a251c1ca8949068e11740af8a79026a31cc44f41179256092c62e894712923ad448c40f198ba2032075c4cd002e1d5c76d8ca1045e05c41bc84970d1102b60ea83970d6238c2048c4bf0e0501ce58c894680c7250c4758be3128e183c22940618c1e23aa00bc6f9002d013e1ea8cac802f023400b894e804316cc3308072802f24ac4a28017004202b40308df512860244475804f0862234200bc92b128a005c030889b142e00844fa847d0e6a1a7c3d087bf149216cc39c83470d0e2a9444e80ad0d7e250c4a386fb00c60fbc0758117026503ae44d8a1708fa110441e87350d3e229443280f080c7240c4cb893f094e357403140179256005c03080210121031e524896e812325144a38be31492181c4608c8314b60ab40d68b18802f005c495407382aa172a01ec4730b25005e0e38061128a005c01e88c114b6013c6fa80ea807b02b43dd873912320d1c0394017804225140568997002e37d4383818111d5005e49f8021132e251405686bf0e36227444d88a5114e21ac3fd8a17154a21943cb87bb0e6a11f44ed8a6f12321a7c3e587a1068e20f442b87bf0df600f40da8016807b1c6c30a820f11d610bc0c48ecb05ed005e48187cb0fda1a7c34385e10d7e1adc048803d079a0cbc475877b18ae3d6c00b82628123045c3c980c701a2033c1d640738df62b7c048819107a9018601085911256074c0d081c70a8e151429c80210df606d44a2894717c601844818f490c0e0b6c382889d114601cc435887f13ae0d3c35b802903ce0eba039c73700e6230452d804f1e79)) (q (ReplayFast.packedGroup 6 0x228c4eb8e01113a09c42d8886b146a052c453879702a203bc1a8835707c20d120a8c6070b62280c700807d00520c5c3f98ce90525052e338872103de172a0a2c6070e0a226c50b88a313ae227409f830d14a904fe51a8c9f0c0e16c4501827113ba31846c0413b8e0a226c50b86c515fe0c5c52a4139800e226c6fe83b2826b365c48d411b8cd6146438c40518a92227444d8a35142e297c40787210aa211b421b4015802a054c11e8c7705060e2c135811b0f9a0142096caff024727d43e584e30881045e5aa8667134a227451a872101a2226c50b86110b5234342068519022e0c7457f857913ea1e9a08bc9a51146223444e886b0c2208fc5a886c8821b03443b785ca801f001c00740f184361622013c0271a0605f2074c2330431035e0b580c90541034e1f782a0819b09741e08775057a03ac0df81851c52342c71b40ad964a2c5c500821b1a25028e18d8293019e105a050c5130ce5027e16284d909462d042d382ef0eea034a03ec5b114062772031c00701ad00d616284c4802f0c9404f400b8eea097415e80eb0381002605b842519ca10f2003c6f90df6002c046803511d6001c00b80091289005e01a82191a7d0026004807d0e16227430a812312320aec00b876d006a16cc481877b04ce018a03ec2bb002e13340af87170281018e43587fb01d21732027c68707d9001e0038009002e29b44a7403782420e7a003c0070012091c00b4007806a23ac4688009000e251401a819100261afc004801706fa185401b84cd0282076448189190ef6251c133804f095e12b4031886910e20cfc3f28a29191a324c13f87f100fa0692031c2670b6617342e583bd0cbe0e441df83cd103e2c943c0887b039a05e409f404f9232099c4a385b301e2224443a8869164a17341e683bd072100de48186150e16227443580210ff616cc0ab85cd0b96246432f8267160632245ef4007928a013c00b8327006a06443b684a3000e04341a0822b024e2982003c4a30b66013c0e48017107202841ad87310eda1c2c44e889b10fe285c00380370c96368c32989050456011201bc017064e1a1c3ec827b03b2156c603832a800f1c2c44e88090ff621ac2d98615002e0c9c16d837d0e36055c2e586530cbe1cbc06685130146001a004c6fb0df2005c005876b006a0234056837f022e0c9c1ad8839009e359c01b888717b205ac0c883410742096c0eb8bd31e2e3ec400480d907f2194c36a8ab31d821c2444e886b025a018c48a412d80c6260447e8b431311045e00580ad06fe00d47ea410b899a05ac1ff89ab00de0afc0858c7c815b005c005876b015a0c9c1ad8839009e045c15f8d89110e0a741a083a1028a096c0eb40ad825a02344cb801700161dac01a80ad06ce2bf4481828714763014343821901ce31747608709128a251c44e88a3113620344eb8aa519f620ec135888b1bee281c64340ad806a02b409a894e815b265c4b688f112a6242467682a9015904d64cb8035002e0df42498cc9123e23fc473891b04321c2c30a84a7087e226c7b086a10d3e2a9423c8810825b002c01a858b1faa00de00b876b064e0d6c41c8117016202dc15f8a61025a0fe41d0825b05a900d637c800b002e04e401a80370016005c12e82bd129e005c3b5871d06ce2fa41434123802e0c9c114820c806b005c00581390016048c01a894682473c3c00b4035801604d40058123011a00dc37d85e1006904d62f08731002e090415e825d0ed618e454286bd1446081c56383a51972221c610813195ae06aa091c017057a0c9c1ad8ac6806b265c398803512a625544278122806b317439884a7006a1a4c52387d90c0e124201ac549094e00d448589ff123d00d6253860716fe00d448e40378df2005c036800b06fe253c005837f1e5600dc09a867b002e097431c876b150a288c09882d5057a09041d283d5110e0bba09ac01704ba18e43b58a85144607c435e872f109608c46834131801600dc0b58f2b06fe02344a18945128e2f8c091c60716fd045e00b8327078d03ae09083650745027e1ae83a0808b13640d0403789b200da005c08d0df61be4005801712061d6439881230432027c62e804501d6363c124891904ce092c0a0880d113a0812075c01700161d6404f83670e9234745b281231206162c35d8131129208640b58205113a21ac08b81fa813f005c0058b650eb20d9c3a484871206048c10c858b014e36bc04f8031132e04141028289113603ac4bd8959094e34a2075c00b1206048c10c8017014e027c4cb820511362274435858b0296129c07589448247005c00586cf002e2d943ac83670e92121c0918d1d0d721aec0c6825119622a8c4f34123802e0af45b2809f03120a6a005c94f0df2002a052ccb904a5002e4a486fb0015017665c85b4809f107c00b400b928a04d4052805d002e18440058cc9032a048c5288c5d009e265c3818b7f113a228c44d887f13ae285c6828d311a5631bc3d5878f1eea1f7c41b813b14ed013e0378d25009e13342168946809f18445bf804e824728cc4cb87031136285c2dd83e90e71002e30880a500ba005c0a8812306b6359c0058d37132e29440ac412391fe3e842d9865504322cba005c611002e0afc02e83271072359c0c5815d1dbe3b1c5d089970246063c38188a9113a002c1f382e110d62f341dd41518c2204d400b80a500ba) (ReplayFast.packedGroup 6 0x18a420c87a30f861e9c3f980ab0a9a0844281807b066902de2ec8a490f5614e43ef84c3079a327452e40b5913a226c51a8a1714be26f46f186c50c5102b64a380d30412136400b80ad11d6183c037896900620db414e8c8b02ee14e40e440ad81a6002401c820900f215fc00ac92b11d60c4c30780870526227444d88a70a321fec50b87971bc627d400a813a8073253c01c801680931a1c6414039928e0df416d81b103e9005e046894f031a240c48c8039002e039c00480d3000622fc06c857f015a251c0248549188d012600188bf01b217742ec80d6807300e4481403582421dd425180348073005c0698919031a0364266830904ce04843ba84a3124a00d42d68513028204241888049057e026201ac5631715005e046818d1206253c05a80d300c618b425180170a2600242bf803501ea246405680b6806b18b43ba8035193214e4195842b090e194c1e0871f115a285c5248739022600e449040b5929e063406980170a26002448184b10afe246406c80030612202c45f8293029202d436d854f015a15344a38003117e177406bc0d70f5502b603c80ac81af20cc26b40b5928e136430780cd11d5005e48180b5002e034c4a780d701ff050407a818c81af01e4031862d094615fc0c680b7a04202c205ac01701a6002438b8035122a24143ec8461119500d64a78141006a03640c64035919a246c5238460802f240c03180d3002e00d44a78919031a000c44e8707015b000c40b8267125623441a68156806b253c0c680d300c6005c48c8003117e137429c8c46802f136425187751b5a16940938d0b0cea095410a4009811a018c00b80d3006a02d400480b7059200b403184a309e20adc160843d0cea06ac056801300ce10a2056c61902d22e642ef4009816a15c40048619094602b421e8163049e0964615855b06c502b625180d70026019c05640d781ae36d401840d79d7a0b1c2358183044102d605a811f016e0b2401684a309ce08742d382b7085206aa05ac4a309ce0874056c55b0159002605a835f001102d63ba86190ae202d409380d6816b1dd430c8571016a035e33a86df0dc212844e040b58eea0b04192842305f902b630c8363025d00d64a78903031a02b40698017006a018c81080b50282033e38380cb840a227205ac0790c3215fc25180b19232000c40b88bf12560d34684838716da1a845298235016a1a1c6e487d0815b034c07f8016806b018c3ba86190946156c0ba803102420b242d582c1087a19d41eb4017802e0232014c3c9078a3b3c3d28dcb0162142c1714017929e240c0698063002e00d44a3818d0afe1afc495893f00521c1c04384cd028223ac251862d007e0f6400882c7090a0ed419b8217004500a6189889d1146226c4538a350ff6275c50b8797137a2bcc18f8d7d1bc6276c2218029118a1fcc06780cb04fa0844134826b0c1e02b201ac0d300c6035c16284d9195a133c1c48035013e07e41ed843d19ce059481e403f894600fa00bc94700c6034c06b801705b60df40fa4017818a18bc00b8ecf058219d421340d7929e035c04640f58e0e043c44e40d781ae034c03184a30c5a03d40c689032042018c48c8003102e227445f8707099a0504495834d0f762db41c285390d0e08d419b8f0281eb063403180f5021f081448140f58eea128c44e88bf0e0e050464c87170a720b0421e87350cea1a1c23740d7831a034c26c84a301ae0b1481080f5121a240447f834d19c640a40cc8513021d03d606b902101a612c42bf81ed04061c140be800300c2205c45f88f5126a401c11b80f48407081c44e41ed81a613641628209013e0e2426282b70582329c72981aa82fb245c490808711cd03d619d8d4881af034c0318775058a2d0406b82c10ce903660018a2481af1dd41628b41042a096c21e401784ba03143ba8ecf05b219d40938423002d03563ba842319720e8a069c08d1286253c0c680d701a603540f6890281ab03644a1400d816e1b3400680d481b306341be80d700c603641018707041e253a06cc06301ae05f430c80d9129e240c03180d30e0e226c5528a17113a28d449f8a430a8629bc343879d07ea03d45ed40d995660fdc1ae812f00560b3406c417d82fa3f52107c51514b614f42ce869d0b3505f606b8095812a018a06ccab306ba00c405b81ab05de0364225817c81af02344a7822501ae240c0c68943128e24ac10788eb0626021c307889b0526285c2c08a48844b253c06b8cc906fa086e4a381f583ea23aa06bc08d129e250c06b8069041f240c0c681ed83da24aa106c903040f0634102c0031231035e0d8890312320634001889d01ae1c1a0fdc89b142e14f428a854b145d07d6307870503e3228c44d89d7142e0e6200ec61304822b72003c0070039037e00380de83d3001c19141e7800e0dca0c3c007030d078e003871083c3001c51341d7800e1d120eac0070eb9074e00388bc839b001c2524197800e065a061c0070185037600380dc8393001c7b741c7800e35620e2c0071eed07060038f8a837f001c7e241a5800e345a071c00701c5068e003893a8183001c06041a1800e23820c6c00712990616003899482ff001c4ae417d800e14da0bcc00712fd057e338877282b3051c4c0415782fe01ec78f41539ace238a0a8c66f0a3a1c6201dc129007502a615f80a881df181c382889b142e))) (q (q (ReplayFast.packedGroup 6 0x1e4200dc947003a006c03180250073051c4a7401b928e007403089a8802f0384031400b8016063200ac04d1435002e0058015120600e44a1858b0036016c00d81910b16145400b401b8012003c00d4039802a240c2c5800b00120df401c82ab11ba236c46b851500f2134405f843b0a76227444d88a514b62eb477a8aa510ca19b408c838e80f3240c0058009001e079c44e81af099a00fc0de89ac80730054481801d007225bc4d4889d0006003c48e4039803a0054481858b001600e402dc8db0cae078a01cc015003a162c28a8b88803b00244a440158012253c00a819f121900564a780151992016c00e89430016064400484d10e0e226c50b837d08b206443488a430071007600a805b129e0074258801500b6002c664894f06fa251c01cc191001211944e48691143622744518c83146a22344eb85470a8a203c5fd848f0071016e0058191199200244a7837d130623dc0f889c8802b00244a7800b002a0aac46e814711b50136383889b142e34ac45189d7111a182c34882fb091e290c2a380398f0e204441580f0802b00544a7401d828e25ba00ac015028e251a00ac063001600241be897111ba06043e080d903f6226c4918a1701260d6c00e805b1a95002e004800b002a240c10c89471392228c4eb894900720d9c055894708ca2f8479b40398016002400a8949128e11944818219129e075c0df8c831ace071200bc465170d005600a800f0016005448182190b160c1c00b401b9306248c47b860f0099005600580091992253c00a8219121a243c47f8d67007100564a18009129e00546b3899700360acc0d9890c803700246b389970e0e227451a8bfb1136285c03c837d001602a440784590e0e226c50b8d2b114a219445189d7111a119434882fb1486123c2a388ed0c8a006c0bd882f0b1102a600489970e0e226c50b8093848a31ba00ac009129e002c80586310d22286c521834718fa3f02005c01500da003c4cb800900160186106889c802b00244a78015121a243c0368039932e113a00ac0390362005201cc009129e01b44cb8033838a061a00ac00900da265c065800b839e1c0a004c08d001206d401980150012002c47580390fde0ee405e4039802a00cc01c80628067002404980151a4601840048015046623ac05e82a701760a7c0318619006624640ae8edf06b21aa445483e707e900ce0308015046602f4019894e80c3002400a823301ca064200ac009002a240c03080a9036a045408088eb0546037c05d40a980c200544818009039602a44758219077101860048061012706d40464061801200543b1829f012500560468903002a00241558219036a018446d88e3001208640da80610eea097414f8063018a02b40f388bf14020d1c06e8a68815b0d6c2e040618eea097423a814f025232e4140862f00c500560468903129e002410c81b5036200544a3820d117e250c525893e802b023400a8009053e06d4279819100c2018a043c13f00cb0c346c1406189461364534803f019a176c2044015802a023202dc2e100c900560048015038500fe1ed83df1972352a00ac009036a359c00a80c91921005600481b501920862008ca3519e234c403e4009811a00fc004801502ce063402d80091206018c0088141004a033a008c05b002a00fc0048063001e0044495820d113a251c04388ea80b7063400a803f00b600243b085730ac2240c06784cd099e04aa02dc0090ea6005601f80090b16018c00a86a707ea0f3403089970e0e226c552805b02fe3c8c4a1405b932e016a030c0630012388c00ac0091206018c03089970e0e0054055c58b02fe251c25385b9027100564cb87070b16009400a406180c2063202dc707113a009402d407b8a2a250a030c061007e0024007805b113a019e0b5870680c300fc0c680db0012003c481858b00b622740be8705128e183c47883090a2a0184149403f811a0024691800900ce240c0c6858b180a003c01f81cb0152050448c8267128e1804475406788fe0022032c3db181101161848d0e807f003c2c58017932e1c1c00ac89d0006247448d853b06e9002600b80150012034c031803f008a019449f807b0206004c30c835909460da4033836f091501ee30c8a73134e2ea40ff894e80cb011400a806301a6186425184e7043a0da4035836f176202ca029ca73134e0b0c5d48bb6808b00fc00b800900a601140a0894f03360194067808c80cb07046b7817e80a701e401f894f01a6128c022801700c6005430c800901a615fc0cd818d204202c40464045841a22fa01fc06301a6005400b87750072097c1b2800b002618642518067007e02cc5d883591b123c4418287a4807f034c03180150072005c07f808c80731dd409482bf0e2600e4016815c807318642b880310bf60fd424d818f07ce1b7c454867500a60daa00bc01501a6005c2b18cf6802f01940314015811a005c01c800901a6018c481894f031a251c2bf8045127e00fc00a4045927e0044468803f8d321182008c62d0946139c01f83d900220b0c24283b5156a008c0928338802f034c222894f1206034c26c80630c5a128c01c8017001202b44a380450206004c20883df07b600c41758382808b063426c892b016a1c1c18988d10222065416d86bf008a082c36c87fd16763acc05b88bf118e28d4404879714be2bcc4de831f0a32) (ReplayFast.packedGroup 6 0x188c3398e3b0a2601344f9801303fa089c6c4815b05dd021631183e300062acc126401180220632028c6fd02f1004600e805100fe0044382889d146a24ac48c894511de2522040c0810005018e0018047061d0046028801100c6000c03f80818eca0ad41b38331073a0bfc03cc705146e3ed2031c0630319019e45189d70006251c712817703aa030a031c01d00a200442c5807f0e0a227402dca3500b5018644e8a350b16016e71d804c80a301440c6405386ee000a028c01d00220144029876100b6180c76084a3173a1ad404080030ec238ec48f8933060622bc04d808b088a04aa02dc7c700a228d43b340538022162c0478e3b0e0a1c6444e8515146a24c4234891c80a3000c00880511d82011c07d4051802229b40088e3b0b16013c384847f132d013e44e8a35009901260a5831c80771a64549401f80061dd415a801f024e0b045098423197100ce5b58002802f002400b40118022007637e8002802306344a28947129e24643038705113a28d443585b10296228c4eb889b142e004413881451c760072013c00309b2133c4e58388803b181c382889d10d616c451a814b0e321eb4390401b801226044b681d1002f1454207400b926a24cc48b893d1262233c3038e0b113a228c44d8a3513ae285c64f8010801309cc001c08d1206063400b8003001e253a001c01d001606d40018009041a03fc44e8406802f002400d8027003a2524189800b036a005c3018033007613d402881ea8077018c001834900a61a1c49f846111a100ce004801b003a252400b8617001606d400180ff034e00ea00ec01d00060f944a7401d803a006c03180030e62005c30b804911d60d244d38ba90651005e0138313001606d43828293113a226c453851b146a285c3cb880f067615e400b401b8066006c00e8617009e180c0138313001606d4031800311d6014c0a08c1a809f00cc2c580630006253c00e861700760d24343800b041a22fc50e4033801606d4382889d146a009c2f8801c8037018c00d801d0c2e00cc4754049809200ec47e40499e56000a01dc0090e51006e013800b036a1c1444e8a350be2002c0da80090b16006c4c740338b16000c00482f48037012400140158b6234644774003811a251c00e80151206000c75b889d001e0832001c0150012002c48181a3036a24dc49a89a9113a000c0078916802b0234004800b002a061448a8989131e24f475b889d146a3ef44de4015831a002c0da80090872240c00e8015128e227451a880f114e1e5c44d8a171146275c2bf802715e626f4221801a804f002c495401b86260cec2bc86910c1604ec00d88c5048603b200dc13b118a028c37682690326280c6e24015811a006c4a7818d001606d40b58707113a083416d8947120605ac00581b5003a250c50d82fb01ee1c1c44e8a35101e226c50b8bfb002a15e401d401b929e009c4cb801b001200cc4a74027804e253c00488eb096a002c0da804f198a320a027c00914a1009e004894f004e265c019801b801606d400489970e0e226c50b804f001606d400489970e0e226c50b801b1b86250a00dc00900362562027c909198e2c84482401b801606d44cb8707113a28d4407889b142e254c4968bfb0af205cc00d402781b6002e005808c804b0d1c2eb400b8016009c0538024804f009c0c64049809e018a013c0271205011616384971325009e042802680530d546c04027929e240c02d8061008a00240138141127e301427a889b148a01e2013c04500c2019c00484f5113a007444d8a1711462234399800b00c600942bf893f146a203c30e80290112009c30b88ea804f01240134089946a0c6c6018bc30e41009e2a880890d2e009a044c37d10222dca024c0e70aa60124779405b929e0024030805b008a13d444d8a170979016e00480610016009402d806780123f4a02dc2bf025229d40ae818b1d8e3b3c0c782b708d622a2022c00b00b6011465a819080b7002c031801d07e2253c4758617009f1edc027805a804b00940c6404d97a2250a012c04d1206162c004800b1bde086403184f5113a28d4001894917ca009448e404d801202244878067053e01344cb800b01261c0c3018617015d024e0268089120a2424004894f1136285c7378b208113019c042c0e90015019e033890280f32a9450b800b0012129c0994067928601e40058009129e013403189970e0e2274001806700260df40fd861d019603cc0148659082611dc721845105e20c64082816080f3002400580e3009a018c4cb870700c20afc30e80cb06b629d40ae902b06b222a407e83c5011202140db865880cf365c1a48135123a1a1c5214061812a002a026c0451992013410c8b4b0321013602680671136285c0058063129e1edc34387350a72016e1f1861d1656025c265404d8016077c03140459e56002a01dc80f17f6006e69589b319e61e1a00bc5a902362732005c18d0076002c00d890d04320aac00b88da8077240c00e801b0016086415580610076016c022800f12be129c02681551301013630585b10cce09dc459872104ea09e465b4045809a054a01dc01b05560864005805b00761b3c0aa403b8016007400d805b00f2018410c80090076129c36789290fb626042d88667008900ee10c8197017e1d9401d4079843220641558d8f11c501862c5894f00b7051c00e404d86c2)) (q (ReplayFast.packedGroup 6 0x230c5c6888d11d62514333871f0a321e7c5a888230d9206745de402980ca341401489b3128a057c0234025804a02842d3402d800e010c0008011129e0144005816b005a1c0a028c18d0146001c0218001132e1c0c44d8a17113a21fc51a8095129d012e0058af50562160a023cc9f0e3e01946f640438466010600186fd0077001c0e3402d913a226c51a887f142e0252003c011005a001c0498032805b00740038011053e00ec0208f0f0086119c0098003004600b41b28227142601c41e183dd1b31010600180a50d520fac2af8b2d010201ac6738421142500ee00e80071e1e0044020800700763c3c0088043006a3c3c4cb804d1166296c58988ea80870394003404181ca002a01dc085000d002e47582b10341001e003800b007500fe47a82ad126900ee0088033a04a24aa005c0070066000c04d800a80670044018c2911255007e46c82af1265005e0dd893c80170044003800b0906005c00f88eb055a183c49a401f932e1c0c44d8a170076251a00bc0030022076c11684b3174632b2005c003000e002c4a38185038201a400b81c51ec2181c02840178016004400381a3055e036c0d0400b800e01a40058017003a023a00bc0070e06226c50b84e9128d002e0038011002e0074148800a802f036c003c18d0022007c00b80a70062001c00e81410da62274451889b146a275c50b88d1056223d4479808711cd005e0188007002e253c38b8513003a04a43ba8acd0a7230140f0871f123222cc4568a170fa61ce41738d568063004400f829f002e00c4003801d028200cc01ac8f305622362019cec10e0622744358a350afe38ec38f80750e4100c600184ff0eea04a438980250b560adc21e821304b6012a012c2c709bd007e0038017003e006c4a780030dfa097471d84ff0eea004414f81410062180c020803e803f000c008829f002e00cc12e801f0eea18e45348025056e2e9c10081b918e232e40218599026100960018017000e0094008829f14d21bf471d895f0066238c2698035089a000c4c489810c0e004414f805500b2052417f83aa804b000c008829f0dfa38ec3ba83c114d21a1c0238513004a0802023c00307821a1c53480330eea00d422680730f1232e4163804680e70bfc39088ad142e0b4439a4041913a226c51a8a170e420bfc04c40358006007c6598041058e32e2019c00304ba04a417480d5056e084a003c073002e004414f8027003a000c019801309b200d44e583910152001c22a821303d205bc60540a98006136401a89cb0066004c1c8877516820e4c6858cb918c6284c1e18382814f23f415888e281331b9c5bb839c80eb3174086407384ba005c3ba8011053e03ac120833c808f007c1458041800606e402182ee80631c0c44e88a3113628d44eb8a170e3e146c48c8945027e251a00bc943129e000c00b86fd132e00c401fc073128900c600186fd1232226c50b889d146a026470d89468037011c00140178006042c48c837d002200c401f86fd00063b0400b84b3068e253c1a18942802f3b043818a5b003601b40538017056223f201fc03102162464008803f00da007476086d3113a228c44d8a3513ae285c020406d91e20ac446b40418006010465c8ccb02ee02644a78403128d010622e8098807f105400140319232004400186fd00da00c403d88d1128638ec33988b314b602ac5f185fe8063000c036803f0c721bf4120829f07aa132c03a803108ba126446880410d0e120405488ad0ce6144c17840a98962285c4fd80a912de25b44bb80c71a2a136c39b40a9942e317404c88b314b602a4055c9891c162602054c00313f6285c2588d310e6e0d1c1a98d3319961eac1d38177105a0f4c2f789468083000c12e86e30912069422682e1037235c402040999c7633c43398721129e14741858d310131029e44e88a31136275c50b8a3511b6238c46b8cf1027d028e5158002811737bc04540118022063204ccaff18c20ff204bc0d1012d022e0018765056a0d9c712826117fd020600182b5053228b42658365086501ae78a85e4808b23bc4a2401180061bf4008402b8ade000a008c02b008a0044040806b1256050448c8303034e000403c4081808a00443b38cb5116605b460b4045803a004401580450012000c2c5838d097e0264040816d011502662c5806300a6265c045404580560044022816d0e0e022400186fd002200ac022816d0e0e227451a8e3b0ce63ed448c8949129e0c2c0688707012f226c50b889d10fe1a2c5478b7305ba10d204acfb5123225144a481ad1a890116001802b008e007400080450e0a022648c894f1a1a2522022c00300220b2c02e80370056011c0008e3b0e0a1c6444d8513142e01144a78949127e2c8c4a14037851e32b2015c0030022022401b802b04720bb2015c0030dfa00dc008802b02da01ae71d8707113a28d425b402b8006004401b80890946188c27382b906d20d64015811f097201ac1a38ba30132169c0d4851307ba08742fc8e3b0d0e175c4a740938d36000a011c6230ae228fc5df81a504aa096c011803108ae06da01bc08900220074001877501ca07640a082b50c4638ec45782ff06d20d9401b408b809e1c1a044c0030112024c4cb808a8127000c0448011196a05b4045c707113a28d437e876681130044072816d0e0e227451a801d009b000c072808501e6) (q (ReplayFast.packedGroup 6 0xc000800902da1c0c44e8a350ce6001444d8a1710fe144c4a7894902e22512001c029129e25140018948800f00ac0044005801200040058e3b02da1c0c55d889d113628d450b867301a2001428c892b062a04b44a74005800238ec004816d15761c0c44e8a350ce60344435889b142e21fc00382db129e25140028dd50b6622ac010814d0696006c57f883103ca24fc4ed88770f96291463c8648800b034471d894f128a37542d981ef06962bfc0168831000a04dc1db400b8012000400382db06fa05b4381889d10d628d471d867315760344008800f0a32251400588ea801f00040088013001205b4381889d146a19cc289800f084a008a007c001001205b4381889d146a0132005c021003500260068009000e0b6c71d8c5d001e002c00a80790d9632fc068889d1146226c4358a3510fe223450b814b0b920d2c00d8aff1062005c5288c6f024600644f6401791fa2624200898e802b000402580a6801f00540048027001d00564a7802f001238ec012801700120052017c009004f0df4000800705b600a410d894e804b00040b58141013e144c365802703b5003e004800103b6009414986cb03e632fc44e889b142e228c4eb892b062e25144a3800f129d0096012894e801f27d403e4009800e003c01a8011032a0004468892b129e25140048946802306c4003400d801e001a005c97b02b225e2004c2af01dd00060c68007001e253c00e80010062002c4a280110066000e00488ea800300340088003003a0002001c01d001a0e540188011000615fc005800d125600cc475894509ea1c6444e88a3146a22343908d8b0a821eb2008c02f0022000c005809c806b00e44a34031801a2522001c01d000e00bc0058031196a00340608003129e23ac4cb80010e062274451889b146a223450b839515761c7c4a4893f01a2250c005854314de24ac23e8351062a117a018c02f001600340d3400386e202e45ad80030d7500be00e8007001e00340e340098012045a016c0091fe5000e25c80028037002418e4011859e000a006c007001e00740c6800d0022001c00d894f0016009476080331256251c65f871905260c5c44e88a3113607cc4eb8a1713ea01f44a240259d8224ac28c88eb128a00cc4a3885109ca04ea00bcec10e06227451a86731d821c0c44e886b0afe38ec00b8aba803f23ac30a8944801b001c0068011001600cc00f801b8036000a00fcec1197e22744358a350ce615fc71d80170e4100364a78011001a000c003801f0037188c00d401f80f6002c760801500060ae4005899718f60d1c71d85d70d961a6401f400d8022000c003800d0c063b0400dc36906de12e2006c01b000e1c0c44e8a351c820bfc00f862306d2301c006401f80160056381889d1136285c45189d7146a24ac47589450066250c4a3817309ca21440a8801500f9006e00182b9000e265c63d80371e350046008818c802f251427d810c8023000c04d8010802b204c03b40118016065435f80db00d2024c495894f128a250c047893f128e1c0c2a180ef113a226c4528f6104e2285c432838106a20d3c01e400b80061bf400180070016006c008800305960c842c58a3106c234d40fb821f051a0e6c02b811d080900463a7800b0036001c071800305960c841ad839d043e372a005c18d00060024003801b06fa0b6c6b380e50e9e3b044cb8703113a21ac51a81e10ce6317455d89450696034402440078022002c01880030dfa00440058033031a000c003801701be08e403f800b1256252448c8045116622d44568b3b1106251400183331232002c4958303000e08e44a380df1292162c60281950b6e005433381dd04de0b7c40d813d083a11ea00bc18d0006001c02982390752265c2c5808f003d002e00186fd0006001c00b8011004a0d9c0058013053e00b43b28a6d0116098419881e10002020c1ce82ff04262aec24e84cd0282272c208402d8022005c0128035000e002c2c5806d0a2a00bc016816b16a500be001858b0a2a2a0402f847f0ce6265c4598aa714b6384458988ec804b00740c6800700c6000c0038a8100de265c0128061012100960018007150201bc0f08d23132e001c2c580171d82007e0278702802f000c37e8003000e006c07d8def002e050400f80670121007e001801b002e05040038def01f601fc1b3858b0e06227451a805b0eca0cc47da82ff13cd005e00180071bde006c07d807f1c4a05dc008829f06ce38340de8a8110f2133400b8179128e07546fb89d71146024200bc003000e06f45408011053e0d9c7068879099a37bc00d80fb0b16136403d8142800f0044012803300061bf40018011004a00bc00380171dfa2884083837b0446196c543818902da007c14f8c351e5a03e40a48ddb09dd005e00b81cd055e074a017c025000e069c020402991d60ac4468402580061bf402180070022000401280a7001600d4025816d0e06227451a80291232327c016866716a6025c55d402d91ba0ac447b4029800e02243814025929e06340038043000200a43818089005a001c021800100521c0c44e8a350076004414f805d005e04a42738497004900a60088043000e00a445988b5171a22344a4800111d625143338c9716be067427640298076004414f805d005a125c48c80071292133422e802f025215fc021800119de009403280291182) (ReplayFast.packedGroup 0 0x23400e8003003e0002001c02b003a023c000c01d031a00340008005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  intro h42 h53 h58 h59 h61 h64 h91 h100 h106 h122
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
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
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1099 70),(R u100 Z1837 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z554,Z3805,Z554,Z554⟩,(R Z1294 u58 58),(R u71 Z2000 71),(R Z2802 u117 117)⟩,⟨⟨(R u71 Z723 71),Z4050,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,(R Z2301 u61 61),Z3052⟩,⟨⟨(R u91 Z926 91),Z4152,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1593,Z2436,Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3633,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),Z1879,Z2678⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,Z1386,Z2051,(R u53 Z2821 53)⟩,⟨⟨Z775,Z4084,Z775,Z775⟩,Z1508,(R Z2351 u42 42),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z969,Z1637,Z2474,Z3376⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3696,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1178,(R u6 Z1924 6),(R u53 Z2706 53)⟩,⟨⟨(R u6 Z635 6),Z3883,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1408 91),Z2214,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z821 65),(R (R Z4114 u42 42) u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,Z2387,Z3246⟩,⟨Z1000,(R (R (R Z1717 u2 2) u36 36) u42 42),(R u57 (R u53 Z2506 53) 57),Z3437⟩⟩,⟨⟨⟨Z478,Z3759,Z478,Z478⟩,(R Z1212 u72 72),(R u7 Z1965 7),(R u53 Z2760 53)⟩,⟨⟨(R u70 Z676 70),Z4030,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1433,(R u100 Z2258 100),Z2907⟩,⟨⟨Z873,Z4132,Z873,Z873⟩,Z1564,Z2414,Z3298⟩,⟨(R u6 Z1060 6),(R u100 Z1778 100),Z2594,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,(R u100 Z1846 100),Z2651⟩,⟨⟨Z560,Z3827,Z560,Z560⟩,Z1312,Z2005,(R u53 Z2807 53)⟩,⟨⟨(R u71 Z730 71),Z4055,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R (R Z2323 u105 105) u125 125),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u91 Z933 91),Z4157,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1612 u64 64),Z2442,Z3321⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3642,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1150 71),(R (R Z1901 u69 69) u117 117),Z2682⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,Z1390,(R u57 Z2078 57),Z2838⟩,⟨⟨Z784,Z4089,Z784,Z784⟩,Z1512,Z2358,(R u122 Z3197 122)⟩,⟨Z978,(R u1 Z1644 1),Z2484,Z3384⟩⟩,⟨⟨⟨Z421,Z3721,Z421,Z421⟩,(R Z1187 u8 8),(R u70 Z1938 70),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u6 Z647 6),Z4015,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1412,(R Z2221 u123 123),(R Z2885 u64 64)⟩,⟨⟨Z845,(R (R Z4119 u42 42) u106 106),Z845,Z845⟩,Z1536,Z2394,(R (R Z3259 u123 123) u125 125)⟩,⟨Z1004,(R u100 Z1731 100),(R Z2562 u58 58),Z3446⟩⟩,⟨⟨⟨(R u91 Z503 91),Z3775,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 Z1225 57),(R u7 Z1973 7),Z2765⟩,⟨⟨(R u7 Z688 7),Z4035,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),Z2268,Z2911⟩,⟨⟨Z884,Z4138,Z884,Z884⟩,Z1569,Z2419,Z3304⟩,⟨(R u6 Z1069 6),Z1786,Z2617,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3610,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1118 7),(R u100 Z1850 100),Z2658⟩,⟨⟨Z569,Z3833,Z569,Z569⟩,(R u91 Z1356 91),(R (R Z2033 u8 8) u36 36),Z2811⟩,⟨⟨Z745,Z4060,Z745,Z745⟩,Z1493,(R (R Z2328 u105 105) u125 125),(R u122 Z3091 122)⟩,⟨⟨(R u91 Z942 91),Z4165,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1623,(R Z2459 u64 64),Z3331⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3661,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1156 71),(R u6 Z1909 6),(R u100 Z2687 100)⟩,⟨⟨Z616,Z3875,Z616,Z616⟩,Z1395,Z2170,Z2849⟩,⟨⟨(R Z790 u72 72),Z4094,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1518,Z2369,Z3211⟩,⟨Z984,(R u1 Z1655 1),(R u57 Z2490 57),Z3390⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3735,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,Z1194,(R u70 Z1946 70),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u6 Z653 6),(R (R Z4021 u42 42) u106 106),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,Z2230,Z2892⟩,⟨⟨Z854,Z4123,Z854,Z854⟩,Z1544,Z2399,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1032,Z1763,(R u122 Z2578 122),Z3477⟩⟩,⟨⟨⟨(R u91 Z512 91),Z3783,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1237 u27 27),(R u7 Z1978 7),Z2771⟩,⟨⟨(R u7 Z697 7),Z4040,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,Z2278,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z895 u66 66),Z4143,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u91 Z1573 91),Z2424,Z3308⟩,⟨(R u6 Z1076 6),(R u100 Z1827 100),Z2626,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3616,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1126 7),(R u53 Z1860 53),Z2674⟩,⟨⟨Z576,Z3854,Z576,Z576⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u100 Z2043 100),(R u53 Z2817 53)⟩,⟨⟨(R Z760 u8 8),(R (R Z4079 u42 42) u106 106),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1499,Z2337,(R Z3103 u123 123)⟩,⟨Z953,Z1627,Z2465,Z3341⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3675,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1170,(R u6 Z1918 6),(R u100 Z2692 100)⟩,⟨⟨Z625,Z3879,Z625,Z625⟩,(R u91 Z1404 91),(R Z2191 u59 59),(R Z2855 u117 117)⟩,⟨⟨(R u1 Z802 1),Z4099,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1523,Z2382,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z992,(R u65 Z1679 65),(R u57 (R u53 Z2499 53) 57),Z3417⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3746,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1202,(R u70 Z1951 70),(R u53 Z2756 53)⟩,⟨⟨(R u70 Z668 70),Z4025,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1427,(R u100 Z2254 100),Z2902⟩,⟨⟨Z863,Z4128,Z863,Z863⟩,(R Z1560 u27 27),Z2410,Z3294⟩,⟨(R (R Z1054 u69 69) u117 117),(R u100 Z1773 100),(R u122 Z2584 122),Z3496⟩⟩,⟨⟨⟨Z527,Z3789,Z527,Z527⟩,Z1280,(R u71 Z1993 71),Z2793⟩,⟨⟨(R u71 Z714 71),Z4045,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2287,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z902,Z4147,Z902,Z902⟩,(R u91 Z1579 91),Z2432,Z3312⟩,⟨(R u70 Z1091 70),(R u100 Z1832 100),(R (R Z2641 u113 113) u123 123),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1100 70),(R u100 Z1839 100),Z2647⟩,⟨⟨Z557,Z3806,Z557,Z557⟩,(R Z1295 u58 58),(R u71 Z2002 71),(R Z2803 u117 117)⟩,⟨⟨(R u71 Z726 71),(R (R Z4052 u42 42) u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,(R Z2302 u61 61),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z928,Z4154,Z928,Z928⟩,Z1598,Z2437,Z3318⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3635,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1144 71),Z1880,(R u100 Z2679 100)⟩,⟨⟨Z587,Z3862,Z587,Z587⟩,Z1387,(R u100 Z2054 100),Z2823⟩,⟨⟨Z777,Z4086,Z777,Z777⟩,Z1509,Z2353,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z973,Z1638,Z2476,Z3378⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3716,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1181,(R u6 Z1925 6),(R u53 Z2707 53)⟩,⟨⟨(R u6 Z638 6),Z3884,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1409 91),(R (R Z2217 u105 105) u123 123),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z824 65),(R (R Z4115 u42 42) u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1532,Z2388,Z3247⟩,⟨Z1001,(R u100 Z1720 100),Z2541,Z3441⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z3760,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R Z1213 u72 72),(R u7 Z1967 7),(R u53 Z2761 53)⟩,⟨⟨(R u70 Z677 70),Z4031,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1434,Z2259,Z2908⟩,⟨⟨Z875,Z4133,Z875,Z875⟩,(R u91 Z1565 91),Z2415,Z3299⟩,⟨(R u6 Z1063 6),(R u100 Z1780 100),Z2606,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,(R u100 Z1847 100),Z2652⟩,⟨⟨Z561,Z3828,Z561,Z561⟩,(R u122 Z1313 122),Z2011,(R u53 Z2808 53)⟩,⟨⟨(R u71 Z732 71),Z4056,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R Z2324 u105 105),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u91 Z935 91),Z4162,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1613 u64 64),Z2446,Z3325⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3644,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R (R Z1902 u69 69) u117 117),(R u100 Z2683 100)⟩,⟨⟨(R Z601 u5 5),Z3868,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1391,(R u57 Z2080 57),Z2839⟩,⟨⟨(R Z786 u72 72),(R (R Z4091 u42 42) u106 106),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1513,Z2359,(R u122 Z3202 122)⟩,⟨Z979,(R u1 Z1647 1),Z2485,Z3385⟩⟩,⟨⟨⟨Z424,Z3722,Z424,Z424⟩,Z1190,(R u70 Z1940 70),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u6 Z648 6),Z4016,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1413,(R (R Z2222 u105 105) u123 123),Z2887⟩,⟨⟨Z847,(R (R Z4120 u42 42) u106 106),Z847,Z847⟩,Z1537,Z2395,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u53 Z1019 53),(R (R Z1744 u66 66) u106 106),(R Z2563 u58 58),Z3469⟩⟩,⟨⟨⟨(R u91 Z506 91),Z3776,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1226 57),(R u7 Z1974 7),Z2767⟩,⟨⟨(R u7 Z691 7),(R (R Z4037 u42 42) u106 106),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R u100 Z2269 100),(R u57 Z2926 57)⟩,⟨⟨Z886,Z4139,Z886,Z886⟩,Z1570,Z2420,Z3305⟩,⟨(R u6 Z1071 6),Z1789,(R Z2618 u59 59),Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3611,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),(R u100 Z1851 100),Z2660⟩,⟨⟨Z570,Z3835,Z570,Z570⟩,(R u91 Z1365 91),(R (R Z2034 u8 8) u36 36),Z2813⟩,⟨⟨Z749,Z4061,Z749,Z749⟩,Z1494,Z2329,(R u122 Z3092 122)⟩,⟨⟨(R Z947 u67 67),Z4166,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1624,(R Z2460 u64 64),Z3333⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,(R u6 Z1912 6),(R u100 Z2689 100)⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,(R Z1400 u27 27),Z2172,Z2850⟩,⟨⟨Z792,Z4095,Z792,Z792⟩,Z1519,Z2371,Z3231⟩,⟨Z985,(R u1 Z1656 1),(R u57 (R u53 Z2493 53) 57),Z3412⟩⟩,⟨⟨⟨Z448,Z3737,Z448,Z448⟩,Z1196,(R u70 Z1947 70),Z2753⟩,⟨⟨(R u70 Z661 70),Z4022,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,Z2233,Z2896⟩,⟨⟨Z856,Z4124,Z856,Z856⟩,Z1549,Z2401,Z3291⟩,⟨Z1035,(R (R Z1768 u3 3) u36 36),(R u122 Z2581 122),Z3486⟩⟩,⟨⟨⟨(R u91 Z516 91),Z3784,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1269,Z1979,Z2790⟩,⟨⟨(R u7 Z700 7),Z4041,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1468,Z2280,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z896 u66 66),Z4144,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1575,Z2425,Z3309⟩,⟨(R u6 Z1077 6),(R u100 Z1828 100),Z2627,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3619,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1127 7),(R u53 Z1866 53),Z2675⟩,⟨⟨Z577,Z3858,Z577,Z577⟩,(R (R u91 Z1373 91) u123 123),Z2045,(R u53 Z2818 53)⟩,⟨⟨(R Z761 u8 8),Z4080,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1500,Z2339,Z3158⟩,⟨Z956,Z1634,Z2470,Z3372⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3686,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1172,(R u6 Z1920 6),(R u100 Z2693 100)⟩,⟨⟨(R Z627 u69 69),Z3880,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1405 91),(R Z2193 u59 59),(R Z2856 u117 117)⟩,⟨⟨(R u1 Z804 1),Z4100,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1528,Z2383,(R (R Z3236 u59 59) u64 64)⟩,⟨Z994,(R (R Z1687 u105 105) u113 113),(R u57 Z2502 57),Z3422⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3749,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1204,Z1952,(R u53 Z2757 53)⟩,⟨⟨(R u70 Z670 70),Z4026,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2255,Z2903⟩,⟨⟨(R Z866 u2 2),Z4129,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u91 Z1561 91),Z2411,Z3295⟩,⟨(R (R Z1055 u69 69) u117 117),(R u100 Z1774 100),Z2586,Z3498⟩⟩,⟨⟨⟨Z540,Z3792,Z540,Z540⟩,(R Z1291 u58 58),(R u71 Z1994 71),Z2794⟩,⟨⟨(R u71 Z717 71),Z4046,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),(R Z2297 u61 61),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z905,Z4149,Z905,Z905⟩,Z1584,Z2433,Z3313⟩,⟨(R u70 Z1093 70),(R u100 Z1833 100),(R (R Z2642 u113 113) u123 123),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1102 70),(R u100 Z1841 100),Z2648⟩,⟨⟨Z558,Z3823,Z558,Z558⟩,Z1306,(R u71 Z2003 71),(R Z2804 u117 117)⟩,⟨⟨(R u71 Z727 71),Z4053,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2306,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z929 91),Z4155,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1609 u64 64),Z2439,Z3319⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3639,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1146 71),Z1883,Z2680⟩,⟨⟨Z590,Z3863,Z590,Z590⟩,Z1388,(R Z2061 u72 72),Z2824⟩,⟨⟨Z778,Z4087,Z778,Z778⟩,Z1510,(R Z2354 u42 42),(R (R Z3183 u58 58) u61 61)⟩,⟨Z975,Z1639,Z2482,Z3380⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3718,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1184 u8 8),Z1926,(R u53 Z2713 53)⟩,⟨⟨(R u6 Z642 6),Z3885,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1410 91),(R (R Z2219 u105 105) u123 123),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z830 65),(R (R Z4116 u42 42) u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1533,Z2390,Z3257⟩,⟨Z1002,(R u100 Z1722 100),Z2548,Z3443⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z3762,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,(R Z1214 u72 72),(R u7 Z1968 7),(R u53 Z2762 53)⟩,⟨⟨(R u70 Z679 70),Z4032,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1439,(R u100 Z2266 100),Z2909⟩,⟨⟨Z878,Z4136,Z878,Z878⟩,(R u91 Z1566 91),Z2416,Z3300⟩,⟨(R u6 Z1065 6),Z1783,(R Z2615 u59 59),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1113 7),(R u100 Z1848 100),Z2654⟩,⟨⟨Z563,Z3829,Z563,Z563⟩,(R Z1316 u89 89),Z2019,(R u53 Z2809 53)⟩,⟨⟨Z735,Z4057,Z735,Z735⟩,Z1491,(R (R Z2325 u105 105) u125 125),(R u122 Z3089 122)⟩,⟨⟨Z937,Z4163,Z937,Z937⟩,Z1615,(R Z2456 u64 64),Z3327⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3645,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R (R Z1904 u69 69) u117 117),(R u100 Z2685 100)⟩,⟨⟨(R Z602 u5 5),Z3873,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1393,(R u57 Z2081 57),Z2840⟩,⟨⟨(R Z787 u72 72),Z4092,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1516,Z2363,(R u122 Z3203 122)⟩,⟨Z981,(R u1 Z1649 1),Z2486,Z3386⟩⟩,⟨⟨⟨Z427,Z3727,Z427,Z427⟩,Z1191,(R u70 Z1941 70),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u6 Z650 6),Z4018,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1414,Z2223,Z2888⟩,⟨⟨Z849,(R (R Z4121 u42 42) u106 106),Z849,Z849⟩,Z1538,Z2396,(R Z3261 u125 125)⟩,⟨(R u53 Z1022 53),Z1746,(R Z2565 u58 58),Z3470⟩⟩,⟨⟨⟨Z507,Z3778,Z507,Z507⟩,(R u57 Z1234 57),(R u7 Z1976 7),Z2768⟩,⟨⟨(R u7 Z694 7),Z4038,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),(R Z2272 u106 106),(R u57 Z2927 57)⟩,⟨⟨(R Z892 u66 66),Z4140,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u91 Z1571 91),Z2421,Z3306⟩,⟨(R u6 Z1073 6),(R Z1798 u67 67),(R Z2619 u59 59),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1122 7),Z1852,Z2662⟩,⟨⟨Z574,Z3837,Z574,Z574⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u100 Z2038 100),Z2814⟩,⟨⟨Z755,Z4062,Z755,Z755⟩,Z1496,Z2332,(R u122 Z3093 122)⟩,⟨⟨Z951,Z4167,Z951,Z951⟩,Z1625,Z2463,Z3335⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3668,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R u6 Z1914 6),(R u100 Z2690 100)⟩,⟨⟨Z619,Z3877,Z619,Z619⟩,(R u91 Z1402 91),Z2175,(R Z2853 u117 117)⟩,⟨⟨(R u1 Z795 1),Z4096,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,(R Z2380 u106 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z986,(R u65 Z1670 65),(R u57 Z2496 57),Z3413⟩⟩,⟨⟨⟨Z450,Z3739,Z450,Z450⟩,Z1198,(R u70 Z1949 70),(R u53 Z2754 53)⟩,⟨⟨(R u70 Z664 70),Z4023,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,Z2242,Z2898⟩,⟨⟨Z858,Z4125,Z858,Z858⟩,Z1550,Z2404,Z3292⟩,⟨Z1041,(R (R Z1769 u3 3) u36 36),(R u122 Z2582 122),Z3491⟩⟩,⟨⟨⟨(R u91 Z519 91),Z3786,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1270,(R u71 Z1988 71),Z2791⟩,⟨⟨(R u7 Z703 7),Z4042,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1476 u89 89) u125 125),Z2283,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z897 u66 66),Z4145,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1576,Z2427,Z3310⟩,⟨(R u70 Z1086 70),(R u100 Z1829 100),Z2630,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),(R u53 Z1869 53),(R u100 Z2676 100)⟩,⟨⟨Z578,Z3859,Z578,Z578⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u100 Z2048 100),(R u53 Z2819 53)⟩,⟨⟨Z771,Z4082,Z771,Z771⟩,Z1502,Z2343,Z3178⟩,⟨Z962,Z1635,Z2471,Z3373⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3689,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1174,(R u6 Z1921 6),Z2695⟩,⟨⟨(R Z628 u69 69),Z3881,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1406 91),(R Z2195 u59 59),(R Z2858 u117 117)⟩,⟨⟨(R u1 Z806 1),Z4101,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1529,Z2385,(R (R Z3237 u59 59) u61 61)⟩,⟨Z998,Z1693,(R u57 Z2503 57),Z3424⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3756,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1207,Z1958,(R u53 Z2758 53)⟩,⟨⟨(R u70 Z673 70),Z4028,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1430,Z2256,Z2904⟩,⟨⟨(R Z868 u2 2),Z4130,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1562,Z2412,Z3296⟩,⟨(R (R Z1056 u69 69) u117 117),(R u100 Z1775 100),(R u122 Z2587 122),Z3500⟩⟩,⟨⟨⟨Z542,Z3801,Z542,Z542⟩,(R Z1292 u58 58),(R u71 Z1997 71),(R Z2800 u117 117)⟩,⟨⟨(R u71 Z720 71),Z4047,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),(R Z2299 u61 61),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4150,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1587,Z2434,Z3315⟩,⟨(R u70 Z1095 70),(R u100 Z1834 100),(R Z2643 u113 113),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3589,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1103 70),(R u100 Z1842 100),Z2649⟩,⟨⟨Z559,Z3826,Z559,Z559⟩,(R u122 Z1308 122),(R u71 Z2004 71),Z2806⟩,⟨⟨(R u71 Z729 71),Z4054,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2317,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z931,Z4156,Z931,Z931⟩,(R Z1610 u64 64),Z2440,Z3320⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3641,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1148 71),Z1889,(R u100 Z2681 100)⟩,⟨⟨Z596,Z3864,Z596,Z596⟩,Z1389,(R u57 Z2076 57),Z2837⟩,⟨⟨Z781,Z4088,Z781,Z781⟩,Z1511,Z2357,(R u122 Z3196 122)⟩,⟨Z977,Z1640,Z2483,Z3382⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3719,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1186 u8 8),(R u70 Z1935 70),(R u53 Z2719 53)⟩,⟨⟨(R u6 Z644 6),Z3886,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1411 91),(R (R Z2220 u105 105) u123 123),(R Z2884 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4117 u42 42) u106 106),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1534,Z2392,(R (R Z3258 u123 123) u125 125)⟩,⟨Z1003,Z1725,Z2560,Z3445⟩⟩,⟨⟨⟨Z501,Z3763,Z501,Z501⟩,(R u57 Z1223 57),(R u7 Z1971 7),Z2764⟩,⟨⟨Z686,Z4034,Z686,Z686⟩,Z1440,(R u100 Z2267 100),Z2910⟩,⟨⟨Z882,Z4137,Z882,Z882⟩,(R u91 Z1567 91),Z2418,Z3303⟩,⟨(R u6 Z1067 6),Z1784,(R Z2616 u59 59),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3602,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1116 7),(R u100 Z1849 100),Z2656⟩,⟨⟨Z566,Z3830,Z566,Z566⟩,(R u91 Z1354 91),Z2025,(R u53 Z2810 53)⟩,⟨⟨Z739,Z4059,Z739,Z739⟩,Z1492,(R (R Z2327 u105 105) u125 125),(R u122 Z3090 122)⟩,⟨⟨(R u91 Z939 91),Z4164,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1617,(R Z2458 u64 64),Z3328⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3651,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),Z1905,Z2686⟩,⟨⟨Z610,Z3874,Z610,Z610⟩,Z1394,(R u57 Z2083 57),Z2841⟩,⟨⟨(R Z789 u72 72),Z4093,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1517,Z2365,(R Z3208 u125 125)⟩,⟨Z982,(R u1 Z1653 1),Z2487,Z3388⟩⟩,⟨⟨⟨Z433,Z3733,Z433,Z433⟩,Z1193,(R u70 Z1944 70),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u6 Z651 6),Z4019,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1415,Z2229,Z2890⟩,⟨⟨Z850,(R (R Z4122 u42 42) u106 106),Z850,Z850⟩,Z1543,Z2398,(R Z3262 u123 123)⟩,⟨(R Z1025 u5 5),Z1760,(R Z2567 u58 58),Z3472⟩⟩,⟨⟨⟨(R u91 Z510 91),Z3780,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u57 Z1235 57),(R u7 Z1977 7),Z2770⟩,⟨⟨(R u7 Z695 7),Z4039,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,Z2276,(R u57 Z2928 57)⟩,⟨⟨(R Z894 u66 66),Z4141,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u91 Z1572 91),Z2422,Z3307⟩,⟨(R u6 Z1074 6),(R u100 Z1826 100),(R Z2620 u59 59),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3615,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1124 7),(R u53 Z1858 53),Z2665⟩,⟨⟨Z575,Z3839,Z575,Z575⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u100 Z2042 100),Z2815⟩,⟨⟨Z758,Z4077,Z758,Z758⟩,Z1497,Z2333,Z3096⟩,⟨Z952,Z1626,Z2464,Z3339⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3670,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1168,(R u6 Z1915 6),Z2691⟩,⟨⟨Z622,Z3878,Z622,Z622⟩,(R u91 Z1403 91),Z2181,(R Z2854 u117 117)⟩,⟨⟨(R u1 Z798 1),Z4098,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,(R Z2381 u106 106),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z989,(R u65 Z1673 65),(R u57 Z2497 57),Z3415⟩⟩,⟨⟨⟨Z459,Z3742,Z459,Z459⟩,Z1200,(R u70 Z1950 70),(R u53 Z2755 53)⟩,⟨⟨(R u70 Z667 70),Z4024,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R (R Z2245 u36 36) u42 42),Z2901⟩,⟨⟨Z860,Z4126,Z860,Z860⟩,(R Z1555 u27 27),Z2409,Z3293⟩,⟨(R (R Z1053 u69 69) u117 117),(R (R Z1770 u3 3) u36 36),Z2583,Z3495⟩⟩,⟨⟨⟨(R Z522 u67 67),Z3787,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1271,(R u71 Z1991 71),Z2792⟩,⟨⟨(R u7 Z706 7),Z4044,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),Z2285,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z898,Z4146,Z898,Z898⟩,(R u91 Z1578 91),Z2430,Z3311⟩,⟨(R u70 Z1089 70),(R u100 Z1831 100),Z2639,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3632,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),(R Z1874 u5 5),Z2677⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,Z1375,(R u100 Z2049 100),(R u53 Z2820 53)⟩,⟨⟨Z772,Z4083,Z772,Z772⟩,Z1505,Z2345,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z964,Z1636,Z2473,Z3375⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3690,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1176,(R u6 Z1923 6),(R u53 Z2703 53)⟩,⟨⟨Z633,Z3882,Z633,Z633⟩,(R u91 Z1407 91),(R Z2196 u59 59),Z2859⟩,⟨⟨Z814,(R (R Z4113 u42 42) u106 106),Z814,Z814⟩,Z1530,Z2386,Z3245⟩,⟨Z999,(R (R (R Z1715 u2 2) u36 36) u42 42),(R u57 (R u53 Z2505 53) 57),Z3427⟩⟩,⟨⟨⟨Z474,Z3757,Z474,Z474⟩,(R Z1210 u72 72),(R u7 Z1962 7),(R u53 Z2759 53)⟩,⟨⟨(R u70 Z674 70),Z4029,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1431,(R u100 Z2257 100),Z2906⟩,⟨⟨Z872,Z4131,Z872,Z872⟩,Z1563,Z2413,Z3297⟩,⟨Z1057,(R u100 Z1777 100),(R Z2590 u113 113),Z3501⟩⟩,⟨⟨⟨Z550,Z3803,Z550,Z550⟩,(R Z1293 u58 58),(R u71 Z1999 71),(R Z2801 u117 117)⟩,⟨⟨(R u71 Z721 71),Z4049,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R Z2300 u61 61),(R u122 (R Z2998 u106 106) 122)⟩,⟨⟨Z925,Z4151,Z925,Z925⟩,Z1592,Z2435,Z3316⟩,⟨(R u70 Z1097 70),(R u100 Z1836 100),(R (R Z2644 u113 113) u123 123),Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
