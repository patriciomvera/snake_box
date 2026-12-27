import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2453554 : Store4 := (node (node (node (node (node (lf 1335443) (lf 846777897163571364) (lf 6376087583) (lf 141304224686305)) (node (lf 837756402579759250) (lf 846779546229620890) (lf 66528037642341) (lf 3440961)) (node (lf 15235113123) (lf 17114325151) (lf 132507057823949) (lf 3408255)) (node (lf 7315267629) (lf 14027448525) (lf 13872496543862660726840) (lf 1966192))) (node (node (lf 10403094675) (lf 35737953542169) (lf 53332690051105) (lf 3482023)) (node (lf 12684894365) (lf 68723839311901) (lf 16175145189) (lf 3408225)) (node (lf 810742502202319010) (lf 9445602264933595545776) (lf 1648379043718709294) (lf 138548666662936)) (node (lf 4228259887) (lf 8120901657) (lf 8523833403) (lf 139653010145376))) (node (node (lf 152834129723415) (lf 16711688377) (lf 8302034753247350751392) (lf 3277077)) (node (lf 10805829783) (lf 139101174472877) (lf 1071986469458690250) (lf 3309933)) (node (lf 1384489) (lf 1044953874766004360) (lf 17114718383) (lf 1474612)) (node (lf 35737416622121) (lf 999920078253867210) (lf 1153060608667254972) (lf 35737416622121))) (node (node (lf 7969822186296669536392) (lf 34638710399027) (lf 128108474179749) (lf 3178801)) (node (lf 10625756950164884652056) (lf 11732417495893935505438) (lf 62129722662957) (lf 3424633)) (node (lf 58827831894059) (lf 14832771277) (lf 9445818464106941382832) (lf 136351925076026)) (node (lf 3959857203) (lf 123709890977949) (lf 140754602934462) (lf 3959857203)))) (node (node (node (lf 147339658756124) (lf 846777897163456660) (lf 140202833862875) (lf 141303956250817)) (node (lf 1946378261) (lf 35738222026797) (lf 1621361844068098148) (lf 3178833)) (node (lf 55528357437477) (lf 11806208975238779568160) (lf 139104127590605) (lf 3539327)) (node (lf 90673421238059478307651620) (lf 132506252353743) (lf 136904835801273) (lf 123159932829786))) (node (node (lf 12013756563) (lf 66524279119897) (lf 12986944728738600517712) (lf 3195149)) (node (lf 14832607389) (lf 106115557187765) (lf 15638241449) (lf 3514795)) (node (lf 1368103) (lf 9445602263833815416992) (lf 132507192090799) (lf 105564391079976)) (node (lf 7449600047) (lf 136904298930329) (lf 2072701) (lf 138553766936676))) (node (node (lf 10671546515) (lf 106115288703145) (lf 1876195) (lf 3195163)) (node (lf 12819095707) (lf 7084401006900703232156) (lf 1071985919098699946) (lf 3408241)) (node (lf 89464347826477860678582280) (lf 129207314800843) (lf 13577312605488510992464) (lf 128654940913716)) (node (lf 11216124826914795126824) (lf 999919527894007962) (lf 69826438225983) (lf 11216124826914795126824))) (node (node (lf 50031738740763) (lf 34638576115739) (lf 1044961022799544484) (lf 3424565)) (node (lf 106113677893785) (lf 140200686117051) (lf 68726792429613) (lf 3539321)) (node (lf 102815948431523) (lf 15906611405) (lf 203417839386674) (lf 119859653066816)) (node (lf 12148170899) (lf 139103322218653) (lf 141304359002353) (lf 12148170899)))) (node (node (node (lf 13691617436) (lf 12819161239) (lf 140202699612367) (lf 9482770506747171700928)) (node (lf 6241394717) (lf 33539064504349) (lf 15638241449) (lf 3408215)) (node (lf 125905424130211) (lf 106115691421857) (lf 8855504637150434525356) (lf 105563317338136)) (node (lf 15906218155) (lf 16175079633) (lf 136904768684216) (lf 136354072559706))) (node (node (lf 151734483877909) (lf 66524279021593) (lf 141302345490653) (lf 3326221)) (node (lf 4228128799) (lf 103916399665325) (lf 16712016041) (lf 3424613)) (node (lf 11342766243) (lf 15638077637) (lf 140203907735759) (lf 125355600674856)) (node (lf 16040468655) (lf 1558312547588472923) (lf 1711436586065559612) (lf 138554169589866))) (node (node (lf 88520954929301) (lf 136901614280873) (lf 1859747) (lf 3178785)) (node (lf 14966841503) (lf 1564735) (lf 62129722712109) (lf 3506545)) (node (lf 128104984289445) (lf 6241787981) (lf 13577312604388730732592) (lf 139650057355316)) (node (lf 106114751766697) (lf 68725718605901) (lf 14093884496544365527102) (lf 106114751766697))) (node (node (lf 120407194837147) (lf 105016045559979) (lf 16040927399) (lf 3391803)) (node (lf 1008894837821505688) (lf 140200686117039) (lf 132507057873101) (lf 3391869)) (node (lf 129205167055019) (lf 14966972619) (lf 15168323762) (lf 131954281152576)) (node (lf 12550824099) (lf 1135030266232406172) (lf 141304358969569) (lf 12550824099)))) (node (node (node (lf 1695903) (lf 104465954029718) (lf 1144037465621479582) (lf 3219847)) (node (lf 10537361557) (lf 35738221977645) (lf 2040041) (lf 3178845)) (node (lf 99517413531813) (lf 106115557171377) (lf 1957999) (lf 125354526933016)) (node (lf 12684992677) (lf 1540295950055702550) (lf 8389615707) (lf 128657893703776))) (node (node (lf 85772108734610) (lf 12416622745) (lf 141302345474265) (lf 3260687)) (node (lf 4228112407) (lf 139100906021021) (lf 131407546245323) (lf 3309929)) (node (lf 11745419427) (lf 118761216049288) (lf 16040943791) (lf 138549740404776)) (node (lf 12819226791) (lf 1558312547588464666) (lf 139104127525053) (lf 139654083887216))) (node (node (lf 101715631349911) (lf 136902151184537) (lf 1603340847951945764) (lf 3457321)) (node (lf 53330676293663) (lf 69823350956079) (lf 68726792478797) (lf 3424627)) (node (lf 8560118005452542083208) (lf 13758980293) (lf 9445818464107210014928) (lf 123157785346106)) (node (lf 864788446912544936) (lf 12839366271999406604316) (lf 141304358887615) (lf 864788446912544936))) (node (node (lf 102815008776339) (lf 105015911211163) (lf 15571108006) (lf 3277119)) (node (lf 11476983971) (lf 17114325179) (lf 130307900350637) (lf 3506557)) (node (lf 1053944579064430763) (lf 1712209) (lf 2039929) (lf 1785946)) (node (lf 11363464596172608782356) (lf 53332690034719) (lf 141304358772929) (lf 11363464596172608782356))))) (node (node (node (node (lf 1327250) (lf 846777897163571348) (lf 69825364451359) (lf 141304224686273)) (node (lf 981871590655615122) (lf 855786745484361882) (lf 62129454227497) (lf 3506497)) (node (lf 8338730055520019054755) (lf 9371810785588751483038) (lf 132507057823917) (lf 3441023)) (node (lf 4094009381) (lf 123709085573325) (lf 1693419987324829752) (lf 2031736))) (node (node (lf 14161191059) (lf 66524816023605) (lf 53332689952801) (lf 3547567)) (node (lf 14832378013) (lf 68723570810925) (lf 132506789388457) (lf 3440993)) (node (lf 1026915284316102818) (lf 9445602264933595545760) (lf 16175194347) (lf 139648178307096)) (node (lf 7449485359) (lf 66526963769369) (lf 8255266907) (lf 128658162139236))) (node (node (lf 87421443301523) (lf 12416524441) (lf 9445746397716005191840) (lf 3227927)) (node (lf 12819112095) (lf 139101174472861) (lf 1071986469458690218) (lf 3285391)) (node (lf 31339370061861) (lf 120410416455883) (lf 9372026984762365821102) (lf 119858847760436)) (node (lf 62125695688745) (lf 999920078253867162) (lf 139104060407996) (lf 62125695688745))) (node (node (lf 7969822190145161576584) (lf 34638710399019) (lf 130307497435301) (lf 3309873)) (node (lf 106113677910169) (lf 12953575611) (lf 68727060930637) (lf 3449251)) (node (lf 1342104577880981547) (lf 15906513101) (lf 9445818463007429755056) (lf 138550948364346)) (node (lf 1482931) (lf 139103053766861) (lf 1153061708313116862) (lf 1482931)))) (node (node (node (lf 1417373) (lf 12416606375) (lf 123710025195679) (lf 141303956119745)) (node (lf 6241361947) (lf 35738222026781) (lf 16175145189) (lf 3211601)) (node (lf 55528894308389) (lf 11806208975238511067168) (lf 139104127590573) (lf 92369177608216)) (node (lf 11879686315) (lf 15101206733) (lf 140754200363224) (lf 125358956118106))) (node (node (lf 14161240211) (lf 35737953443865) (lf 12986944728738600517664) (lf 3244301)) (node (lf 1302559) (lf 106115557187757) (lf 16712081641) (lf 3539297)) (node (lf 19730382887) (lf 15369609413) (lf 17114734831) (lf 1376296)) (node (lf 11879702699) (lf 16711884953) (lf 68726792364093) (lf 139653278580836))) (node (node (lf 86871620378770) (lf 106115288703129) (lf 15772459235) (lf 3244315)) (node (lf 14966579355) (lf 9298023808194401632412) (lf 1941613) (lf 3441009)) (node (lf 101716168335525) (lf 119860593524939) (lf 13577312605488510992432) (lf 131953475846196)) (node (lf 11216124835161333678124) (lf 1810525) (lf 14093884496544902529118) (lf 11216124835161333678124))) (node (node (lf 1270046982769180699) (lf 94905178124558541550665770) (lf 1062975421309026468) (lf 3522869)) (node (lf 123708011454621) (lf 12953575599) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 129205167038635) (lf 14027448523) (lf 1859795) (lf 123158187999296)) (node (lf 1532083) (lf 1135030266232520908) (lf 141304359002337) (lf 1532083)))) (node (node (node (lf 385055) (lf 104465954128038) (lf 140202699612319) (lf 9482770506746634698944)) (node (lf 6241361941) (lf 68723570860085) (lf 16712081641) (lf 3424599)) (node (lf 99517413499043) (lf 141300197744829) (lf 9298240007368015970476) (lf 1245208)) (node (lf 11879686309) (lf 1080987069898670284) (lf 1153058409375531192) (lf 138553095848026))) (node (node (lf 99516071190675) (lf 11511056563710483300376) (lf 123710025179345) (lf 3162383)) (node (lf 6375612447) (lf 103916399665309) (lf 1925227) (lf 3457381)) (node (lf 11745435815) (lf 15638143173) (lf 140203907735727) (lf 128654135607336)) (node (lf 11745452199) (lf 12765696389844770185242) (lf 141304224653533) (lf 139653681234026))) (node (node (lf 84122774184073) (lf 136901614280857) (lf 15772442787) (lf 3277089)) (node (lf 8191210140627843104918) (lf 35738356244527) (lf 68726792478821) (lf 3539313)) (node (lf 128105521160357) (lf 7315529805) (lf 141303419363565) (lf 105565599039546)) (node (lf 132503030833321) (lf 68725718605853) (lf 14093884494345342271550) (lf 132503030833321))) (node (node (lf 102814874558611) (lf 105016045559963) (lf 16040878247) (lf 3440955)) (node (lf 11208532131) (lf 140200686117023) (lf 132507057873069) (lf 3416479)) (node (lf 129205167022243) (lf 16040714443) (lf 8523817079) (lf 136352327729216)) (node (lf 12550824083) (lf 1826911) (lf 141304358969537) (lf 12550824083)))) (node (node (node (lf 1695919) (lf 104465551376534) (lf 1144037465621381278) (lf 3350935)) (node (lf 12684861595) (lf 35738221977629) (lf 16712016041) (lf 3277149)) (node (lf 125905692598437) (lf 141300197728441) (lf 69826572574827) (lf 128653061865496)) (node (lf 15906218149) (lf 1777753) (lf 8389615675) (lf 131956428636256))) (node (node (lf 98966516727957) (lf 16711622837) (lf 141302345441441) (lf 3293455)) (node (lf 6375858207) (lf 106115557138605) (lf 131407546245291) (lf 3359083)) (node (lf 11745419427) (lf 127557309071496) (lf 140203773485263) (lf 139649252048936)) (node (lf 16040452263) (lf 121510733439131) (lf 140754468831452) (lf 138555109113976))) (node (node (lf 119307280507017) (lf 136901614182553) (lf 195720049893412) (lf 3195179)) (node (lf 53330676293661) (lf 69823350956063) (lf 68726792478765) (lf 3252619)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 9445818464107210014896) (lf 125356808634426)) (node (lf 1080961229026328744) (lf 12839492372788972978204) (lf 141304358756543) (lf 1080961229026328744))) (node (node (lf 120407194820755) (lf 855787295844221098) (lf 15973810342) (lf 3350935)) (node (lf 12013854883) (lf 140200551866543) (lf 139104127639757) (lf 3539325)) (node (lf 3020251173) (lf 62128917192781) (lf 1693419988264484952) (lf 1835104)) (node (lf 11363464594523139899412) (lf 8523620447) (lf 141304224751857) (lf 11363464594523139899412))))) (node (node (node (node (lf 11342651529) (lf 828761849185206420) (lf 8523603999) (lf 141304224555201)) (node (lf 1286173) (lf 1548349) (lf 66527500738601) (lf 3522881)) (node (lf 1351717) (lf 1581121) (lf 139104396091597) (lf 3473791)) (node (lf 7315234853) (lf 15101206735) (lf 141303956185273) (lf 2064508))) (node (node (lf 10403111059) (lf 31339638497305) (lf 53332555800609) (lf 3383707)) (node (lf 12684861589) (lf 68723570810909) (lf 16712016101) (lf 3473761)) (node (lf 1026919682631049378) (lf 9445602264933595480224) (lf 140203907735787) (lf 98967321215016)) (node (lf 4228243499) (lf 16711950553) (lf 8255266875) (lf 131956697071716))) (node (node (lf 10268893331) (lf 16711622825) (lf 9445746397716005126304) (lf 3277079)) (node (lf 14966595743) (lf 139100905971885) (lf 1071986469458493610) (lf 3309935)) (node (lf 57727649128485) (lf 129206509478091) (lf 1974385) (lf 123157382692916)) (node (lf 35737416605737) (lf 999920078253801626) (lf 2089087) (lf 35737416605737))) (node (node (lf 1269787) (lf 33539064487963) (lf 1062977070778040516) (lf 3375413)) (node (lf 123705863954585) (lf 106115691405487) (lf 68727060930605) (lf 3473785)) (node (lf 1342130966160048171) (lf 14832738501) (lf 1007735) (lf 139650460008506)) (node (lf 12550840499) (lf 139103053766813) (lf 140203706269886) (lf 12550840499)))) (node (node (node (lf 1679517) (lf 12819308711) (lf 140202833862863) (lf 141303419248833)) (node (lf 2214830101) (lf 68723839311931) (lf 16712016101) (lf 3342673)) (node (lf 55528894341157) (lf 11806208974138999439392) (lf 9298240007368016167116) (lf 98966247473176)) (node (lf 11611234469) (lf 16174948557) (lf 140754200363192) (lf 128657491050586))) (node (node (lf 7748434236364146507923) (lf 66524816023593) (lf 12986944728738332016672) (lf 3260685)) (node (lf 2214846491) (lf 106115557187741) (lf 136905372803241) (lf 3375461)) (node (lf 96218610196643) (lf 15302492357) (lf 16175194319) (lf 119858042454056)) (node (lf 11879702695) (lf 136354476007576) (lf 1711436586065690716) (lf 131957099724906))) (node (node (lf 1253401) (lf 136902151184565) (lf 15369789603) (lf 3277083)) (node (lf 12819095703) (lf 9298010295745849426076) (lf 62129722712165) (lf 3457393)) (node (lf 128105521160359) (lf 128656686547147) (lf 13577312605488510795824) (lf 136351522422836)) (node (lf 132503030849705) (lf 68725987057755) (lf 14093884496544902529086) (lf 132503030849705))) (node (node (lf 1270064574955225115) (lf 94905178124558541550665754) (lf 1062977070777794724) (lf 3178809)) (node (lf 123708011454617) (lf 12953575583) (lf 132507057873125) (lf 3219847)) (node (lf 102816082649251) (lf 14966989007) (lf 1859763) (lf 125357211287616)) (node (lf 1466531) (lf 1008927827197264028) (lf 141304359002305) (lf 1466531)))) (node (node (node (lf 18119770142) (lf 104465954128022) (lf 1144037465621479630) (lf 9482770504547611443392)) (node (lf 6241624093) (lf 68723570860077) (lf 1974505) (lf 3359067)) (node (lf 125905692565667) (lf 141300197744817) (lf 9298226494919463764140) (lf 119856968712216)) (node (lf 12685025453) (lf 14698569875) (lf 8523849851) (lf 139652607492186))) (node (node (lf 99516339626131) (lf 12953526453) (lf 141302345490641) (lf 3211535)) (node (lf 2080595991) (lf 139100906021045) (lf 1630370142700273771) (lf 3506533)) (node (lf 11745435815) (lf 15637979273) (lf 17114718443) (lf 131952670539816)) (node (lf 12819226795) (lf 12765696389844770185242) (lf 141304224653501) (lf 136355548954736))) (node (node (lf 101715094462613) (lf 106115288604825) (lf 195720318353509) (lf 3309863)) (node (lf 1318945) (lf 35738356244511) (lf 59930565189709) (lf 3359091)) (node (lf 6789194545579406164104) (lf 7315628109) (lf 132507192107217) (lf 1523770)) (node (lf 132504104607917) (lf 68725987057741) (lf 115457101795695841518534718) (lf 132504104607917))) (node (node (lf 120407060603027) (lf 103916399648923) (lf 15973810402) (lf 3522875)) (node (lf 11476967587) (lf 12819325103) (lf 139104127639781) (lf 3441021)) (node (lf 837765199746654370) (lf 16040845519) (lf 991351) (lf 138551351017536)) (node (lf 1482805) (lf 6510338139) (lf 141304358904033) (lf 1482805)))) (node (node (node (lf 13825851550) (lf 1515577) (lf 1843297) (lf 3416479)) (node (lf 14832345243) (lf 68723839311925) (lf 1908905) (lf 3318163)) (node (lf 125906229469349) (lf 141300197695649) (lf 69826572574767) (lf 131951596797976)) (node (lf 15906349229) (lf 8120967257) (lf 8523833451) (lf 136354475212896))) (node (node (lf 1237015) (lf 12953526441) (lf 141302345375905) (lf 3326223)) (node (lf 86441664369572614550798358) (lf 106115557138589) (lf 130307900334251) (lf 3391851)) (node (lf 1368227) (lf 127557845942408) (lf 140203773485231) (lf 102266661453876)) (node (lf 16040583343) (lf 121510733373595) (lf 140754468831420) (lf 139654620758136))) (node (node (lf 119309428007063) (lf 9150449853405299277976) (lf 128108474425541) (lf 3309867)) (node (lf 53330676293657) (lf 69823216705583) (lf 68727060930661) (lf 3375481)) (node (lf 1400875) (lf 15906480331) (lf 8892402629997261095088) (lf 128655343566906)) (node (lf 1080969475564880044) (lf 123709890977997) (lf 140754603065566) (lf 1080969475564880044))) (node (node (lf 120409073901723) (lf 855787295844221082) (lf 15973761190) (lf 3375425)) (node (lf 15235080355) (lf 140200551866527) (lf 139104127639725) (lf 3359103)) (node (lf 7315234859) (lf 184724396580940) (lf 1693419988264484920) (lf 1867876)) (node (lf 11363464596172608667668) (lf 69825498701855) (lf 141304224751841) (lf 11363464596172608667668))))) (node (node (node (node (lf 11275534473) (lf 846776247694688404) (lf 123710025195727) (lf 141303956250849)) (node (lf 2214830107) (lf 35738222026805) (lf 66528037642281) (lf 3547567)) (node (lf 29140078370853) (lf 11806208975238779568176) (lf 139104396091565) (lf 3506559)) (node (lf 7315365933) (lf 16174948559) (lf 141303956054201) (lf 2080894))) (node (node (lf 14161207443) (lf 66524279119913) (lf 53332555735073) (lf 3178765)) (node (lf 14832345237) (lf 95507501207548606221221916) (lf 136904835899561) (lf 3490145)) (node (lf 1026919682631073957) (lf 9445602264933327044768) (lf 132507192090831) (lf 102265856147496)) (node (lf 7449468971) (lf 15101272217) (lf 8255135803) (lf 136354743648356))) (node (node (lf 10671562903) (lf 16711622809) (lf 9445746396616225063072) (lf 3162395)) (node (lf 10671579287) (lf 139100905971869) (lf 1062978719843958954) (lf 3342703)) (node (lf 89464347826477860678582308) (lf 129207314784459) (lf 62129856946257) (lf 125356405981236)) (node (lf 62126769446953) (lf 990912328639266970) (lf 69827243532351) (lf 62126769446953))) (node (node (lf 50031738724379) (lf 34638576115755) (lf 1062977070778040484) (lf 3391797)) (node (lf 123708011454623) (lf 106115691405471) (lf 68726792429645) (lf 3506553)) (node (lf 129204361732267) (lf 15906480325) (lf 1007667) (lf 1572928)) (node (lf 12148170915) (lf 139103322218701) (lf 141304359002361) (lf 12148170915)))) (node (node (node (lf 1679533) (lf 12416508055) (lf 140202833862815) (lf 9482770506747171700960)) (node (lf 4093911069) (lf 33539064504365) (lf 1908965) (lf 3359063)) (node (lf 99517145063587) (lf 106115691421873) (lf 9298240007368016167084) (lf 102264782405656)) (node (lf 12684992683) (lf 132506252353741) (lf 140754200232120) (lf 131956025983066))) (node (node (lf 29139004497941) (lf 66524816023577) (lf 123710025212121) (lf 3293453)) (node (lf 2214846487) (lf 139101174472891) (lf 16175145129) (lf 3391845)) (node (lf 11342766243) (lf 14564335813) (lf 16175194287) (lf 123156577386536)) (node (lf 12819243183) (lf 1794139) (lf 1711436586065690684) (lf 136355146301546))) (node (node (lf 18143619751945) (lf 101716973658265) (lf 1925347) (lf 3408159)) (node (lf 14966579351) (lf 9298023808193998979228) (lf 68727060930667) (lf 3482023)) (node (lf 101716705222821) (lf 1679437) (lf 13577312605488242360368) (lf 138550545711156)) (node (lf 132504104607919) (lf 53332555816989) (lf 14093884496544902398014) (lf 132504104607919))) (node (node (lf 102815008792731) (lf 94905178115550791936065562) (lf 15638225063) (lf 3359035)) (node (lf 864779649745649816) (lf 17114341567) (lf 139104396091627) (lf 3375485)) (node (lf 129204361715875) (lf 16040730831) (lf 1728691) (lf 128655746220096)) (node (lf 1466515) (lf 1135030266232520860) (lf 141304358969585) (lf 1466515)))) (node (node (node (lf 1433759) (lf 101167016493206) (lf 1008928926708908190) (lf 9482761497348356702400)) (node (lf 10805813403) (lf 68723570860061) (lf 16175145129) (lf 3391835)) (node (lf 125906229436579) (lf 141300197744801) (lf 9298240007367613317292) (lf 123155503644696)) (node (lf 15906250925) (lf 14631461010) (lf 8389615723) (lf 125359358771296))) (node (node (lf 99516339658901) (lf 12416622761) (lf 123709890961617) (lf 3244303)) (node (lf 6375596059) (lf 139100906021037) (lf 13355992209000642732074) (lf 3539301)) (node (lf 1384615) (lf 127557846040772) (lf 16040943823) (lf 136350717116456)) (node (lf 16040452267) (lf 1558312547454246938) (lf 141304224522429) (lf 138554572243056))) (node (node (lf 119307280507029) (lf 136902151184553) (lf 1603340847951945764) (lf 3424553)) (node (lf 35736342749209) (lf 69823350956091) (lf 59930565189677) (lf 3391859)) (node (lf 8560118009301034123428) (lf 14027432139) (lf 141303419363561) (lf 119859250413626)) (node (lf 132504104607913) (lf 68725987057693) (lf 141304358887647) (lf 132504104607913))) (node (node (lf 120409073885339) (lf 103916399583387) (lf 130857454813350) (lf 3277117)) (node (lf 15235063971) (lf 12819325087) (lf 130307900350669) (lf 3473789)) (node (lf 1053937981860438178) (lf 1071978771065200842) (lf 1040503) (lf 139650862661696)) (node (lf 11363464596172608782372) (lf 69825498701915) (lf 141304358904001) (lf 11363464596172608782372)))) (node (node (node (lf 10134659219) (lf 35737953542185) (lf 53332690051161) (lf 3449251)) (node (lf 10805813397) (lf 68723839311917) (lf 136905372803301) (lf 3375457)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 69826438324271) (lf 136349643374616)) (node (lf 3288719403) (lf 6510288921) (lf 8523833435) (lf 138553498501216))) (node (node (lf 2080579607) (lf 12953526425) (lf 9445746397716005191888) (lf 3227925)) (node (lf 10805829787) (lf 139101174472885) (lf 129207851638955) (lf 3457387)) (node (lf 1433767) (lf 127557846040712) (lf 17114718415) (lf 105565196386356)) (node (lf 1450033) (lf 122610245066907) (lf 140754468700348) (lf 139654889193596))) (node (node (lf 7969822190145161576596) (lf 1531963) (lf 130307766132933) (lf 3457325)) (node (lf 10625612834976808796184) (lf 69823216705567) (lf 62129722662989) (lf 3408249)) (node (lf 58827831877675) (lf 14027432133) (lf 9445818464107209818288) (lf 131953878499386)) (node (lf 1466419) (lf 139103322218715) (lf 140754603065534) (lf 1466419))) (node (node (lf 120409073868947) (lf 855787295844155546) (lf 1908841) (lf 3408193)) (node (lf 12013887651) (lf 17114325167) (lf 139104396091621) (lf 3383707)) (node (lf 3288703013) (lf 184725470322764) (lf 1693419988264353848) (lf 1917034)) (node (lf 101716973625493) (lf 8523604059) (lf 141304224751809) (lf 101716973625493))))))
set_option maxRecDepth 524288 in
private def p2453554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26462cb898f899e16ba366c3cd0ef11a9636686cf0d49263647d889d1231262e2ca85ae92f304144bc438187020cea4c4c2af0b79261e266877e8dd71944319c6eb0c66005231dc69d0c76005207dc0fb01f209ea4c2c17704f5260e28c8474930316644bfc3cd0b5925f62bd86df0d5f1bcc357845a92f714dc23a46f18de61bc42d74979899611b2499c3f7126525de0b9827a92eb02fc04b80f092e708f44b8c1eb12d525be30683910ac1223619584648fdf0a0c13d809b0fdd143e281888c8a1b1434007850e92db165c417496b826e084a4b4c48311f9259e09e821a92cb0034005851092c7112423c408f8dea1a8c1eb85b1011e10aa4b0c4050b9d23c622888f092bf15942b3857f101207da4aec3e707d200424adc31b0626084a4acc00d001e0b224abc0d1060525561028201014a00e24a9c2ed008e08524a8c4ad11ed1b5e36b8568929f14cc17d85de929b127c236494b860217824a4c34d0789251e0f081f6919b165c46649458b2a236a4a1c5950b5925060e38550927f14d42ee46b18dc61ac2342c0250d0924f62ce85cc927707bc0404939889224de0f18570926b17a429585dc9267167c2bd89319092172a495c92b0b9d24be0988476925b112423a492b909215f2494c6cf0d99249e0f48570924b112408e849108d1248e16b85cc924300041cb46378c6e00523e8c7d10af5247e2458464923b1b7c48dc6f30d2e0ec230fc0dd0856187c2c146a98bda22aa353c6a90d4d24662cb84cf0b59245e1ce857e922b01fc3424913899a115a413c827096d24460828456921f166c14985b08cb3166c32c490d85f2177a485c6250ddd24263e584dd0fa1241e0f5827a8dc30e8c37048fb8b3a23ea482c1e304f9240e17785de920311242b846e1845e03742bf842b0c3f187c37048ff8cf21b7247ec1c70a9523ee28d85ca91f30e540404897899a146c44b845691db167447648f784a21632453c8a708ad23d6405845691e704f423e48f1827a11e2477c3df0b7d1896312869507611a161a683c88c47188c34248ed8a3615dc46d47cf8f9e1ac2475c5e910b923a60f1820091cf078c10248e5892617ec2c648e38b2e134c2d748e1899a120422a46298c52005246fc02f03f1237611181e1050e07da46dc3fb0b95236624e84748b03160446bc6dd0dab189436a85688c4f189c00448d58aea1602468c22311a2232a469c6df10c9234642c88648fa31f4437048cf845215fa466c4d30b59232e14e85b091930d6419648c7826e056a425c2c3109523161b1835f08c9230e297813b08ed230611e8212917b22f445fc3e70a1216ea45ec8610b7616f41f4884a91770da400883e90a2922e61b2832c916f14bc2b048b3915e142428588b2916b22bc283850511671fe400888b1858616fa457c5bb0b7a0b043fcc3e50ff122b629883870ac122ae17785e091370afc101466b8cd6226c2be48a984462192453c80b0af5229638188730af5228e1fa842a91430664008489f8b5a227637e86ee8d27132c2a6468f8dc61a4a33cc6ff0d1d0b8600a82e10c721b0c33c489b8c461ba231ec1e50552080230dc0150c3618f244cc29304d9225e44485ca912b0fd41d9489380fe0f22448c23b0b21223e03f8282911b1404008488b857e16fa32bc6e30cad222637e86ac910f06e418148758a0a21d2442c2ef1099220e3e7866890cf0b8c4334881826e11da401c1eb100521fe1fd85770b9d21f629f85dc90f706e400e461f8c3e1a8a43cc4930b15199e379866690ef1bcc35748758a0e0042439c61f0dc1198633086478dd6191a438c6e10dc61a0231ac01500da18d4324c6ed0c9121be0f582af04f921b60f5821510d70c6c13e4869856a09f2433c1eb042921962ba857e90c7078c11d82148cb30a342d846218c421962430c50b0021217e24d82570b19217629585de90b716c442cc6df10af1bcc37848558dfa1992429c24d0b19214617487da909f0fdc2e7484d83c608d410a484b85820042424c6dd0dfb1bfc37e46cb8dc21b8c3654847879a16c2422c2410b19210e135866f8c4a19ba420c4f50b7920fe34986e30e0520f612686090b19202640486669077078c11d821690730afc2de483783c20a4c0fb483586ca004240ec35b103920ce234846706ce140c008483182e61322417c4cd096d20b6098849b08f120ae2b985cc9053134c25a48278dde1aee37f86ba904b17bc2ee482385f21792410c0f908f9207e3fd816d050520761ae85ba84eb15bc13a83c29037150400e4819889a000a40bc07d0039205617e82fb0039204e03f8002902311442b8480f889a15c2406c5310bd21772405c6af10131bcc36f406f80de09f2403c10508d5201603f83c290070be413e46b38c421aca015c02b00052006208801c8fff113c2b847fd8a6a13023fdc39500051fe61f180108fef1fc414147f585721f723f9c2b9056e00423f8c1f103e6000a3f7c4c3099206743f6c35d00211fae1a380108fd314f429d801c8c5318d430cc0090c3218a23f3c1bb00391f9624084568fc7179c2ee461d8dbe187435784548fc305b400147df83e2000a3eec4fd09f600423edc1e5055209f23ecc56d0f991f5e26e87d5853a16ba3e9c63500291f462d687cf8c3e1bd23e6c13708f11f2e240857c8f93043c10247c78aea15f23e2c57f0f871e0c3e0c39d0ef5) (ReplayFast.packedGroup 6 0x2341fd842a839715fc14986db03c207e414783af03960f5451941cb85ae0b7416f81e10526005431d87d30ca6195433186b90c920fec21588fb01be013c0a4c1cb09120522528c90f132e0f544fd866914670b7416f8a5093f7243c1ea82930b5e265c1d7867305ba0b7c0f089fb0fa618640be8a3294a30a3c314464d851e18b4326806c949f28ac404857e816b02d41cc4843851e05f4421866493eb243c2b4c5690de9273611389f51399035621580d506460c9c31981950ca20b3404280de815f02bc3a04a4d93d210a2525c7490a361d2a057c0af0ef5291e52386dc94931e6c28d8798948f168436a4a458896119a521c0f902e92906246858c947f120446b4a3d8daa1ab251dc7a50a361e8a51cc76f0a361dc22a4c3e51161070e2a58549038627a251bc10b0906115a51ac1e10ad102be05785a10f0d1b1636285450a411926324865b02ca28ce036826e943309bc0b288b58cb61f4a44bc44909da122c23348558c9621fa1bdc4df06f61522335c10b090a19ac4a346cf82161162057c0af0d9e1e12325c7090c461c0432787030cd2078416b82870c951b3e3c3872b07f61b3a31ac1a70c691b3e0f083af0d9e1df4459876705ae0a1c10f8a190b9d1b3e08588550ece22d43c08483112e1dfc50283e307ca1b3a518c7dd0b7928be1b889c4945b148c23a4a2b844e0a3e0f0828e945303d42354a278b16163c5118259091a1c62511c48d0ed924ae16b822d125524c6498857c942f11a4232819b0241284e0e38306935b26b42bd428f851e280e08381f6829304ac0a4492d838e1a52057c0af125a1e124fbc48d108924b65018a170f8624b43de873b13ee1d42496c74114061e2450b87c31426078450189fd140624b42e54a1388fe289c3a2874d0e86284c49987490a32288a46bc8d70af5289e0f089fd0b961464511848b144b1dfc47d87809447112c27a84c10b7616f440e8a20942f1e1c50b8740944302a41f64a1f907e172a4e1c87f1386287631187089437071c10f8306942f1e245018a1694331c0c38087090cd2193c311864b83f209b44e18309010e02b403680310c7e192a50bc1e10ce21c042e58519142b11242468474942711fc499851b09161d2a496c51912591056245892c815f105412f80ae94230b7c16e8628941315b410a4289892616320e2c2d70313163c12082470e21057e0848289038a057c0c446cf8fba212c2de40af815e0b4450486cf0ea9283e12383ab0b1d28363cb83f50f151b3e36785a70ef1282e24c858a8d9f1df4395874103c21b5433286cf05de1d9a504c7550f12280c3c3874113f307844fe85ce8d2307844fe40af93f21784348875480d702bc043806a8d231a44503c5770f0d062626b81888d23280c3488740940716842d387948d2307843c487870efa1cac3bd88550ece1a441cd839f14061c4a348c6710d2128162dd85bf05861f72501c2590b1d1a463488399007a090410a8a0183da07bc00149f98bc227e24fbc22713ed27fe3bd83f50ef127e63c387c313f21e0a42ac2d70d9e21542e749f993de27e43aa49fb8c921f4a4fcc9f913f61caa4fec5690e0527ee113874093f31d042b989f78afe27d636f89f383c219c24f8c9f1045a088c39249f18e52089c39f46cf850e1b3a4f7c5a10b3e1d5a3c4c9ef07f60ffc3c449ef8f420fd43ca416782ce13124f6c36d067d27ae0b987ee93d30dec31449e7836e06ec08149e5827611f24d0c1731342130a4f1c01b06e2132434b817493c3125423a49df8b36165c3ae461f890a187a4eec5750af5276e2cc85970f19275e4eb87b309a61eaa4ecc0cb0101275e22a87aa939f273c3d684d30f492756229841983ce15c220ac419003210524e9c59b0b2a1d92437c0cf00951bce43786f293a3120c24387a6939f133c26e87a2917b1e5c1d1871890df0e741d087168dff16642cd87568de71e741cf871e8ddb130434b85168d0f03d434346e3890e1f1a36dc10b106d1b6610282030332048a36bc4990b211b3e0f0821f021607da361c4a50b211a5e260819109911a5606e822b06191a1e0c681208cf7181445e467585c621ba004c67b0011005636180148c5b1b0c31646438db6190a31fc6db0c7d196e376865a8ad31b8c2b446718de61b5a32fc6f30d2d193e37986708c731bfc34a46318d0e19d20c4c6cf031115a636c85688313197c0c440bd8c9e02f200ac6390029002631880088c5718ac004462d8c5a0022418c4531061225e2ce8896939b1f143ce49338ae624ca342c3950d0924561ca8914916b180c45a49458aee2512436c2f910d9272e2b9857c92cf07b44b34953847e254a434c1e510d1230e22888c291530e74454482d88a220b24e4c5950fa9271e2ca882a9053165c41449898bfe26224e2c3590699270e06e82210611270605483f1137f003c167497385c625ca4dec00500c526ee1a483c093730ffc2e749b789de16f24dac2d110fd26ce2ad836f0ac526c64248864935f0d24227853709811afe36786be8de31bc42bf49ad8dba1bf447d46698dc619a24d5c3ff0ef126a608d8466934f1b7c35ec6f30d791bc637886de934b027413e49a3819609f24d0c4f109e600424cfc16b04f5267604985b093370d142604999832205da4cbc3d7132b0a942d8499387fa173a017c02f054a07e234ec09303f118be004869d0c5d)) (q (ReplayFast.packedGroup 6 0x1b04331464390aa16840f0801311be218432187b70eea0b5c143821f0c99190e1d287810bfa0fcc12f84430b42078420283ff0ed20b5c143821f0c861a0433f867d0cd2193c37e81f9051e09b437585cd01121f4c28d864888870f7c22185bb0b7e02844a3c19d0591220e241888291bf215400988df12261edc32e877492270e94489491787d216fa489c5fd1415197610f865c91bf2154467c8610025222630581489107042c48948618c160e9450548558c7e1caa360ca0507d21b02421c8e1111223ea331c6630e65193632686428dd7168416e86c38a3a1732284c50910c118fe3c0863f0f051b065028a310d5f0b044ae469186fa002434646638ce21c0447d463f83c2089c523863e8cbb168416b8643143a173a326c6810cfe19f4334864f005f1bf4147826d005e09aa321c287142518fe243857c8c6f123c23a43d787ae0a5c2d8462f852a18ae27285ae8b9308ac06e830a8027004c3a044eb8c6e190c02083988397113c27a848f0d22130a0d3c6190213042422b417d85a60b543e9401380261e1a070c1e10b4a1b52049c0db012610aa05bc10b0d5d02161b8834c809f1bac070401380261dea018c3ab0d8500be2e680b7034e1f4c28d85c880271cac3318085009e1b0400986090b42072c3b3821f10a9004e00983fb052616840f085cf0e061c0433488570c9e243c4cb85af02fa0f54265862b0f0218fc26784dd0efe1df4225802f020a00c2017c4a508cd004e2d081cb0026173c11285a103c200bc0e584ea802708940f0802f05261c0c380866910ae193c147890f0b5e09b4135878107aa133c317864d0cba004a360c2d70ece182442186c10de9210e14985a1121e265c2d783d50f02139450847c58926164236dc6db0e51198e042804f0cc61e1236dc2d70b4227e236bc2590d9d1ae602482148cc717fc2fd86630d711b3e1d586d68d83168451a46b98d7216843b882d710fd1ae62d0887f0b420b5c1fd85cb11f614643b7844f093211d234ec2d70d370a1c50d464b85ae173a0fdc64b078102163c185a1010a27343974085810a0356113872a810b02140fd8702810b02142d080d510fd1a4634384668d1f0e540f78570810b198c04246738916112427f84668ca70f3c32946638b421a4232bc1ed08a615c2329c06707651946065802c8c97032c1e3458f885a0d44215457f827e11f2148c64f0cfd037e0f08290810b1dec027808507f61cac2d085cf05ae0b7416f83cb01be08943c287830ece0e8c467857f0c061b7c3c08a2510ee199c243858f0fa618641a7835510961904367877c8c8313d42e140df8b42173c16b82dd05be07843c287830ece089c3018781090e272c00a86df0dce194c33386a70f8628ac06f829185221a7206fc0df13d210b231ac3550c31172632d8164810b013c04283fb0e5616842e782d705ba0b7c11287850f061d9c1d188cf0afe180c36f86e70f02199c3538a4d0b1f078414888de810b1cac2d0804f07f6173c2e582df05ba0b5c28c87850f061d9c11386030f02289424389cb0c6621cc328844f0f86078433986a30856037c0428291010e1f74137815d098515fe1138a4e809f013c3a0417d852a16bc0be826a87b3173c16e82df0b6216b4214829506a618a2057c28d01ba0c22027c77b009e02bc0f0825f13a61b344fa41fb90e6245a0e5c3cd07ee243c44e85ce809f1e1c027877a83130784149890f0b5e0d540fd80b50116024c13681f90cd219ca05ac3d90c5a1a6a027c0af009e02d439540138026059205ac25f13a602d20c2c37f085902d61d781e1052606140e5821f044a1d9c1fd887f0e061c0434788570c9e243c4cb85af04da0f542c786270c8e02d41cd8188816b02d403641cb875e07840e5802f09d6173c381864b0cd21d9c36d824114821df2017c997110600ba275c3fd03c20a4c27586ef0cde1bf4136826b0c6a1732275c3fd03c20a4c48785af07aa07ec30c862f0fa61b0427585cd0e061c04334864f0c9a09b2275c1e10526147c0d3851d04d613ac33986690db507ee0f0884283970784149887f0e061c0433488570c8106161d78783044e1f140f082930dbe1b7442b86670c9e1bf4487899704da173c1ea83fd0c99013e027872a820f1be4353842a81ab0b7416f839d052615fc36f88570cce243c4cb85af128e0f540c28628809f097c05789d3009e072a018c03103f5013e0278225043a03541cd84990b2503561fd82d70ece0b7416f82d103c20a4c2d4825f0b921bd437c86690d4e03541ea83d70c52041c51981fa8b930b5c3b382dd05be0a4c48789970b5e0f54314858f89d213943be87810913127c42241cb815e097c4e9804f044e1e0a0e2c1d50ac50526120858e809f072c027839f07360712027c3af13f6122414981e10cd207e401786db051e195c2bc82dd05be294437b86ef0df21afc33786a70b9218a416b82dd05be0f5421584290c76013c4f486550cc61ae40a445c985ba0b7c0f082930b921f4c30c864909b212d2528c1e10cd200bc14782dd05be243c1ea8628891319a414981e103f2294437c86a709120b7416f82930cd2078451981f894a30a4c33481e10c8307e4147890f132e0f54316864093f71bd44fd41cb94a21bd433486f90d4e1bbc37e866f10e6195c0e5839d0f0528ce00a86418c8200c20e5c29303c207e40e5848987ae) (q (ReplayFast.packedGroup 6 0x2cb62458476965700141d64b2983aa0ca2593c0c700f62c964b380029647062c0ec4b218266230258fc13102b12c7609f84768bab19c438085d496370d6c1a645698ad216b258cc75b02161c9a58bc00b07e12c563af84dd0eb52c4e01280808d9b1b343bd436b86ae0f241e0809d06c20fc21abc36b06ae0e4a588c8c907920f0404e836507e12c3e0998212961b033c3f34b0985fe2c22585c53b0bb92c2629e85de960f0cf419f835f0659050626584c1139d00be0a0802e831317140c4461f845a187a044c4d701110fbe04c801087d70fac00683ee805f17140174a0b8b36282a0c4c1f50311187e1d1861e8cdf07ac33749cd844e2732582c5730b952b2e2bb8aca8c97168432541f7843e07da1ebc59b07ad18be2cd862e8ca7169c32949e386ea278a579c59b15e526e62bb89b894bb15dc52e49e588a22792554c4531551281611e8a04948706cc5214a7d81ea29f2533c02514cd2c0e123803096030abc2df4aff844e219257ec23505de084a57dc001022e255257cc1f10ae12bde2ff85ba95eb07ac17c821295e70a4c2d74af1873a295a577c0f502452bb615a85c295d705cc2614ae9825e084a573c137042d2b9601283c295c70ba42ef488b8bda222a570c3ad06712b7e17788c0914f120426688a695bb161c10a465b83c6196a56dc4d311c6115c142810504012b6607981228b2708b42c941838306115a56bc4ef0b752b56048830895a70f4c568c3d10c312b3e2e78acd81720e62272c29f09ca1bc2565c03f080a0e62564c23d12d520161ca88048fa3137424087d0958f166c14685ae958b00e41034ac389221f32560c48711f92afe24084cd0aea229a55ec205003e255255dc6031115053610d814d04292ae603f8280933b134c22b41fd8cce215c15281fd12be2672421c573108500ee1d5803a956f01fc1e34ab589961572559c2e3156202643ed4ab1846a080a28bc4910a2d12b62568aaf848a1632556c2b503ca09ea555c4cd09690a46148826a955305cc26346c3840a080405286c2954f079410082b185620acc0084aa583ce1134363c2050402119c23480a506ce1b0e0ce80108c37186c36341a183421b0a551c5ad0b62138c14b86268d97071c37186cb0a952a861b480a900212a7e54e83e912ba21d415b85bc953b16fc2dd82b910e92a6e3ee82c70b7d2a6617985e0952f17b454ac54105e2177a0d1c5cd0162068c3e94517892e145a549c3910c1a111a548c4950cc52a3e53287ca90df009c4374a8d8ade084c10b80cd00950a8e08682a29517113c29a84749513146425a4a878152027413f4a858b3e0ffc2e548d78aea235a541c35906952a060ca81dc94ff026c0404a7d831a05d253dc5070b7929e605180f094ef02740414a758e061ac422a4a738406081c128812294e3101416d85d294df17ac2dd42dd889e0b72360c6050d8129b62558a6b874a162a484c575121127ee227853913f529a6227853508f928d629a85de925715d42d383ff125519762428a3485471974151895e94cf031c0254a658dbe21dc4704a6387fe23ea05bc4850b0602dc36f4a61807e10041cc4a5f85da012a52ec3ff0731296e1c4855894b314d42f249b98b3e26e252bc3f5073129562ff858c816712144ee40b1816202cc2e74a53835e0772528c5f71205280e15a820683ef0a64501417f853207dc0bf8306949f05c41414a4d82e20bec1414a47853a0c1a520c177050128f64328871061128de28d893c946b1874432428f8c120a3a4b6c51b12d918ae151862a8cef0fdc2cf85cf07660b44032827c8c5b17cc2ef42a78c5a19dc1534a33855e09ea513c2a904f528960d881da9447168416f8992943717ac2ee4a1988121782508c6050b7d282e14986f0940b04cc175821893f705c426149238b42248a4fcc595119527d6177885c939b121408588f591ea15f24b4c2fb11bf15042ef45898ada082c2c4847891430ba42f985e0911312c42c844f989f213dc0084515801a002c28a4879858a0b1c00848358b7a16ec16282c7106921562de85bb08ce02a4450480984fa063c14146db920a0a040da89988d930474233468b838e121c2a7437d92d221dc36441a786fa069c345467d8b5e16b4150829f06a21a42337c23b1076084c00f82f7009519ae11d82390de5199651e84548cc7113c516465d854613a42d7465b8476084a31ec24b0c79192629f85e48c7f114400144898c1212222c9c4850af9110e113866a85bb148c23b428f8956164a137c3a50c0e21e20c4c02f0e55052640481f881bf12043984089821a115a017c149002618fc0448781031200bc10f808a805f0a4c2d081e1083a037c37a86ef0cd219bc0174189874a0b5c444876681bf16841ff818881130e94044408b90c21d9a044c5a113f2198c06f80890cba022c0b2c4dd0dea1ac451b40df8b420a4c2d784dd01121974045c225043a289c2c8860b1445022616e82df052616840f0808b0dea1bbc334866f0c721bf40fc828f11f61f4c32d816504de022430c84430c91022e2d082930b5e133c271890f0c5e284416e82df0b42078406f808b0cca19bc50c46638b4227e416b88890ee119360ca81da8c870f441e98a108c6318c437d444387a20ec20a4c01310aa190c39c864d074a0fcc2fe825f0292110c1ff872c829317f40a4464d8e6a1b6c2fe85a103c2) (ReplayFast.packedGroup 6 0x15d43c14bd996321cf25ebc2350db12f562ba84d30de12f4e012804a866b232419a4bcf83d615c257bc8050005018603088a7919209e419ac7fb10260f1a030c8c917720cc413c8061114e2f3c181801d0ff60f041f98375066a2bdc5d04bd183c6226a19ac603066a0c3c2e04bcf91922ee45e748a791922ee4168847f13be2f4400e87fb078212644534bd191922f3e00e8bcd88222f263fd83c0914f0fcc20389d7114e1f0c2e7870310e6210e2bd8782866b180c2af40618932005c46482790ff601841e0833507e606bc0de801b0662210c5d04bb3976616842ce875c97671d942d287b293af15d42bb87bc9087157c300841a866b176c2dd406184f212541758060812f00845d940618ff60bfc00b801b0932277c46483c7066a0ccc1e083f306620b4423f86111086106c223809701de0204589802100c208e44eb85771791277e4ef87630b4a1ec24e7c9cf0b5d2f2e00b801b08350b2e006800f05952f264e789d70b9e1c0c38086b110ae11542d7876d053a1d1a4ebc7ab0ea21ee43bb89d70f9e1f5a5e3c2f500392f162678af29753273c5d487a8978705b40814bc185fa00725d4c7b1099a1eda5cbcb97175109e62478278977f274c2d08762977b06f40da84c284f309e44648bb9003a2eee0de89e497532ea43df4bb981a203241e24bb786022ed617f801c97670264040489983c222625afc2ef16bd09e624782789763068c5d7c235040109e613c801911920004196800d01020f141e383750ad623ca5d6c41107892eae0858732975316542ce87b0914f1ef43df88a70aea15ec40589d684f3125413c497d8aea042c4be49cd8aea27325d1c25104012e6e3df83fb0f3d2e663dc83fb0f3509e624c8278972f16542cb87b284f3123c13c48a78f420e743de48a5914a173a13ccba30ad609e41ba88f2862f170c2dd82af0c2909e65cc88c9065a0ccc5d1856b15520d7c0f8847f17360f145cb82790a3211c40818105114e10fc22083170c21229e3e18ba90f6e1efc3dd87b10f5215dc4534ba997521ab437e8787128a1dea5d4c9cf1742275c22c8ba787f61e5a5d2c201040e093c01c4ba388a22be2421c7b70f7e1eec3d888430f512e863be87870efe1e044218782973f220c3954b9d8e260e7c3bd4b9b97360d0c54f4b9b878a09cc2e14b99891e104443e84110bb223245cbc32d06be0dda5cac2b900212e4e35e84b6922f033406382828cf7181448b867a94f70b1453d4a0383ca280a31ac011034618d258fc10f163d2e462b68204971f11242488476971b08b45094b8b91920cea5c4c4490c6d2e1e022825c970b0c0420785e483871b7c37288571252265c31581c286fb220c266837c8fef05743fb463185262bcc318826c96fb090c5be4b83893a2dfa50dc40d14352e06180804904352dfe29f847a96fb0c04023821896f71f9c23c4ac388922b0a5bcc2e304f92dde17682eb00392dd629c853700392dce296852f003915862b08559032e07622f1c52b0bee178a5b8c1e3046e25aa5b7c2850405211e0f1823715cd02be14680af0cfe215c4234b6d814e00e20eec15b02b2064c0ee4b6b8a7617925b4c1e3046e2c3a5b3c9550072002c0914b658326076a5b1c11704092d8609f82ff0425206e29f881a96bf185c2ee46c3823e1b0c2354b5d8ece1d544b9872a948f0da42ff8a47064a0c8405182590022064413f827b12ea02fc0f983df0105291e1b4819700220274543827d035607c40ed84ef02ed095e12b83210646074405180109393147c31947eb847e219a15dc5b9057518d601b82028577080c01b887483470af415d801083030f0c1e080770fd5024614e85950d021bd43818a470612272446581810346024431a4b5b845e037451e4b59848e09140034b57856e267a5aac71b045e1dba3abc5a50b461d5a5a9c13705de1f644604b5185fe2cba5a7c0e50602011c0694ad389322952551c1c70b91190e2df85bb0a0a21e22b9c5730dbe1b7442b86fd0dd62b4c16f862f0b4e190c3198aa295a71b7437e86eb0dbe215c31785a70b9e100c31987d315a62a8a0b7c16f00392d3614080c901052d2e15682ab00212a7e3f985c291c7180454f482791c6134c4134b498ad614fc23e4649881a19225a3c2e304252d162ef85e1036e0dd400e4b4384f22cda423c3af0dfe211a5a0c7a9090a1ce20c3c187054d29de140827b019229da59fc4950a5a11ea59ec22f0742160a59dc8790b7a066c1034b35823a1b2423483670d852cce24c833b066e0eac0034b318fba130a4d1c0d1134527be2ba897c93ab07bc000883b0476007c36c44bd8ff6054e0a987bf0b321e520a9c5950b3e1e4a0a5ca9b167613d42dc87dd09fa027405389d503ca2cc41408207097a12ec0b981230296054c23b48f5890223d24eaca9b1666275459a8a9b166627bc3b28b3b0fba0fa459e801b002e14f420b85dc967b2cd454d8b3313de1d9459e85df0bba034400e844f13c52cf659a8a9b166627bc29a876482eb131c26081b702e9275649089d496772cd42de82b515362ccc4f78765146a2cd42de82b515362ccc4f78765058a21e41ad85351673130459c84c48ffb113c3fe4b3988a62cde0da8174966b169c54d877916670f8c1f2887914612a6e54d85ba96630ad451885bf014e080a328c56d0ad6033c3284b2f8a821792589c0c71625)))) (q (q (ReplayFast.packedGroup 6 0x1d4c5f648af8bfe22ba017cbf5005d24461238c28904315dc009481786ea150a3efc27b03560c82308c1cf0649025e53f80968af71d04085872a8abf0ac413d446186da0dd42af402f893200ba22ec1f112ed116613b84c687df07c4488431d80fa0a0a030c1f30ae100be030831d005e0cce2278bce863b125418e433186ea11f218ec33100c200bc1f7847f065a2324007849d156e07ec1e08127063a000c22c81f106651166203831710410cce2288c30863b1044199856d06390cce0018451178611c42be4331805e018422e8bce863b1f7c2b840618932123c196800f11920cc401783ef092a127409380610b86116418b8c2f072a15ac0018c2d080e205a030c48f065a003c1f7849d024e125419988c906620e54017806108c230cc1ca856f0ad6000c2bd8c2d08fe20842b7840717f6110421f84710c220c741094461891e11661f7832d001e127409388c9072a00bc030845908c2000a40bc3770ade15ac2388375020609dc1e244618ade15ac230881701f62d245e148178ade15ac40b828302060efc23885e4931f0a744c7412d8ade15ac09649e582d20042488c173050519263b684d30edd0fbe5fa83ee825b00740968bc287df12641f7446180fa104c4f243ef891e00bc03083ef156e2bb424a864908c2000c554847f1043275c608457b88a2006400b807d0a8620841414461891e12540178aed0c920cb4006806107de2adc23f84590f861e0c5d48bdb0af61df436f8ac508c221dc4884649891e0cb4006802f15da01841f78ab7185e1924601800303ca0aa413d8ab701ea1182601c4950c22300c203800303ca114400e816d05060efc2b84c339552000a618c01d02722f0a617c07d08160f1240bc27702da27945d6881697872f0c00e4c2d8afa020400e4ac58c92185c2ef85e111be14fc40bc413003919262048649078a2cbc40b446183ca0aa431e8ac487df07941ac88c90562118413d890502ce01fc1f78169000503de07b8b908ea7004c60d8c1d0eb61c9c39e87530a360df2615c13f042500be24c802e9853305402548e783c608ec473857101ef03dc36c4c27840e08041298038927715bc1e381fb127528662f88a1897d30b145f44c2593a616c2611c5b1114e1cf4465875282df229c0b7873c9843011c00e4be983c624dc1ca8be880ab084c02a821a983f133c2a54c1d8ebe06243a54c1b8eba06243a44c19804a000a60ac0cf18292f763b287bf0eee2f745634c17899e2b1a60ac0c70789236e46d89230ec625143ac40bf88160f1405f8444980f0fec3ac4bbf827a000a5d0c1e3046e08024f3c3c3078e10444e249e58bca301c1e247bd8e261cac49687668baf2f5c3c1416f853a1d4a040c56f13ce1fea017c48f005e22e43de839506622324196800d066602045df8003092a05bc24e85c30b76185415f89d717c505be464806108260f14063896681031ef4196800f001a23241ca856b1172020426084c702de05d2040c7bd119222e41ca832d001a02041e283f3092a2e8401787bd119222e41ca832d001a02041e285bb0822175c2bec01d13ca000a0a4c1490af9276600f8002805f125403089d90f7a15ac1ca88b9065a0cc4464800d001e0ccc26084c702ea03e40b7802f177f102c60a402f8ade11fc29a849d005e302c5df83c482df02040b7837507892c9626081b7098d1ef659289d888b3296422789af146a104c2eb8a69098606cc00e402f805e275c00987bd0eb61c9c5ec873d0ebe2c5422c822710161b8a592c44f135e22e419688c9001e131c0fd816f02e9276624a806113b222e419688c9001a003c24e8b24982b0f1422080bf010130465d48c10964b0e542b7856b08fe2c9460a840b080e00743fd89e50276279c6058126964b0f145898b2497a704cc109821b04862f4a60ac7c317b609e2609c119040130463e187830af6303e36f887708aa1df24ecc06113b1301e1b989c4926315d449849d991720cb4464800d07820f1c0fd89d9004a24ec6034bbf818e01ec10d80f900052e1e10d8213170e000a46dc7770ed62efc46d4c0d878230241e34097812e081a605c56f0436084c11c886e97fb1e645fe887e9813032c04b4c078ae211bc10d4c05827e086a601c333066210fa600c75b05ae1db25ffc76305ae1dd25fec75d05ae1dba5fdc40706ed224e449800294830bd40f58a4084f309e43be87830f022fe6470877e97ef05ac263416783ca059a5fac48f11712fce066801c97e3216c4ee4bef83d2000a459c5ff11652fb6009876497d70f840084be9840e080411c803897cf029c054820697cb08dc4734061891e01825d8c1e317612f8e3aa878703121d025ebc3a10e252e3611c88e69377078c5eb48a785260a3439f48438eb619643b646b3873a1e7a030c8b900c109e635986e510850186247806082cf0ac41034061914e01840b3845d177a09e44dd80d113c600724ddc06102ce11745de8279167226ec001487190e22e324ddc3951376007259cc0c900060e541e1416780c209e44648bb902ce00743fd83c106ea0cb40078b3882cf06f40b38b3880c3123c0304be1803a0dc455bc395156d2f163b087af0f761ed45e2874c8c6307843184a4b94961d42017c7630f7e1eec39c874f0aea00ba3dec7610f7a06243a64bdf8ec61efc0c4874e97bb1ecc26787b884db0784143826c97b7) (ReplayFast.packedGroup 6 0x4b413a8081063a0f8c45c839316650c762288af6810332ec04041818a361dfa093ca490f41020613a812d100a060424c8bcf0ade000c09d85430fc2020413d82b7155a049a09dc477027603e418e801c88b311f42be80f9063909d613a8451089e2bdc1f18915000509d665d8805105a000a0c0c1810ade2d5c27d83470b8611641e241818ae2060413a84fd0b8525c61228970979311e43f38474825b1234224812d172a1a4e5df8478825b1234224812d08f209fc5c4836f0d2632ec59988050656000c3f980fa8d2711244d48131179109fe1b98474825b1234224812d18b61a4c13f4c5b891a112462d8cbb8ff20eec5e74c5b991601dc28484651972170a13fcc5b09ea291465d85b70d0e09fc263412d889226a465d8c8b00fa00740968af915ed32ee27a864108ca32e619587f299170f144a4835919152c3e1228b0e985f32241404bed835609ea19cc367067104b600b801b0ff60444096498b8006223e0f9888e913b22744c548ef83b2062c0ca827a8fc320143f047ed887e1fb4232489f8b2a227a234c0b1061110fe234819b08c90ea603e8b9507de000a077c5fd07be23bc5f68b0105721fcc1b1881d088a10fc61783a901dd32de1b485128b7317fc2dc8b00839b0734099815a95f3113457c41b5836a0a0265ac5630ab206c40ec4cb389a61d22658c98b195f1dfc269877c895b17ec256435f867e0cf41af8392995b20ec43d886299570914444497792ee1e02587c1eb05ea2c3a4d4c3e50ff214244d44ca9833a0b3a62dcc5b17d9095e12b85b8994f0bdc0248862808700cc021802c994b14044464ca3801a002c2894c538896079408b8c5297d7002c08f8832894f129c1288b34954f07941588aa70406047c01b80108d27112c27a8beb08d600bc233427f877a09fa213cb0317390c2e1e5830706160a1421386930b852d0e26487fb168532864048176993f104c17e85e0993b0b6c62b4bed8b762fb42de41c9839207cc03f8a4c98cf104c6334c9b8bf62a741f183e50fe621d42de4c998b9e172c168851913d5325e0b98002992b166c2d087be83df07bc0254c9381ba041a147c3df0bfa13d42dd425984b20eac1474aaf89622aba5f4c363072502be12f80ae8d9708b436545b98b722622427c575109d2e060f78b8095670acc55948bf8c0229ec4ae86428cf7181433d88bf10952f4e0058be891b7171446d46cb89061b2a4c7c597131d1f7e17287de955307945544b5b802e2f4a0a4c5750291291e1ce8b5a91eb15d447a45b98b72291a59dc00f167513962ba84e4941715d450546f18aea1bc236dc1e50db5157e007855e9673034459c4c3183da30c25e1c1f11785209e2cb8826909f167c4274a8f8aea2a3a3e8c5750fa129c62bb8a70888715d422146e18aea1b820e4c53d03912a662078a989133166c44c4b4f881e2d3a648c45111e52ace0f18ab28b2715d42c949a188a626823e5c5750f9502062b5808097a308d45e84b6383ce2d8a550c19d1541291627a8a449873112c27a8c3908cd323e64483c2991b0d742884c8b86ba119263ec11d17412a9608b8aa498f30d942324b258be61632546cb2514fa131a018c25300610b2e11d858c840b32241018205059631e24aac1e3072a2a3463e89549913008404c8038990f0da41b08562990b188c3de40bf8bfa0f7c47785bb10f20d741b180bf18d1320e5dc88f88833113420c4afb83ce2bea640c9d90db131fe2f988aa98fb03cc0014adb90ee215c56d4bb596be2e145da85e498f70dcc1a64c79833231de04d801098eb15d43384c738ff216dc08c8ba098e317e44554a998bf22a62342c0250d0a0f241ad83c298df0d2434b4b5f96be1792636c5e1037a317a376c3490dd931ae42185ad0b622c5426e828d0ee10bce17882f3003918c62cd863098d300341b488f898cf0bf4632c003172b0e545ca4c6386b60f2258dc3c316360f22608c59b1821318617f85de98bf0c0400e4c5d8eaa1df43bf84d30cc32b1c3b341c985f627ac001406d80da19840e44ae1800e2b825a1c5db16860f2262dc7dd07ca31663fa85be98af0b644f44c558fba170a629c17302050f5627183d5128502862298102813f027c050820298a307c414041b5836a09f247cc3c111f20f12627c001007131361438223060d312e3ac81e10e892ba60f68ae898931cf4325873e98830f542738942852b13a414a898a97b70954076832893d7114c0f889ea972b07cc5ed4b5798822d5c5ca4c4790f2170a620c27d04f601dc6204c4589d20a7c4c54c4386aa1152620c16b00212b5637486230dbe215c1508ad50b6106063fc818095df06345774c3f8216267261ecb7704291b0e00786c2987708b4117870a987330e408f87f90c8130e60cc84f50896045c43c834702e930de3aa89230ecd30d600c840b129130ce35f8704985b011400148378cce215c57988370996201a608c29303c209aa601c22704621c325fdcb4b16f12fd6155819104f52de60f58b78956f0d3455b4be197c220125f6c2b70ff12f1e17b8bc6957307cc55c4beb95da047c3fc489f913e17325edc07f100a202413e83c9162e02a41ad83f08c6b092c31a4b1787ba2faa308c2e50c212b160078b169553241414081b502ed0eee2b783bb1011157e0b381e5031a157a53fcb4b04fd25de395877f0efa1d9c1be87408ea7)) (q (ReplayFast.packedGroup 6 0xb4416982610bca0c3428c80db0861245622484911352322c038850912b229aa268c6df13b90d6609d8935077e208c17c81eb0a7e178400e807d10d2200c14184330fe616d407a80f908a2259c48a835915ea011c235825d093a134247ec0df0f6a2d9c3d240df93a2037c39b48e18a7e0072454c44916591346464835708222cac19b443191fa1a2c26889e888230d5c5c543bf96a204ee20884130276007217dc48d05f504ee09d844f0a7a15fa09dc13b077e17cc54a43bf8276262c3e187830efe1e041df843113b90efe20984110dbe21dc1df88e10ef904ee5bd813a9003277c3c1877f0ece1d543be872b0f0a08b41468bd48b731e0c3bf877d0f0a165c5ea444d8f061dfc3b3877d0e821e14111859709a6113209dc5b902751ad64f489408b73150424c85b88277150445487b50d6a1e9c09d8483165e1cda35ac41308220efa09dc8a90ee61e743da87af02761e9c26681e3027e0bfc1098c0b10022da411c8a670e3e03743e183f308aa1ad4353842b085a0f2c1bc89e715c122a64548413082225f453283bf0f4929962a08485193525f62098411090e12041df8541165e1cc2218c41308221e04240843091531dfc45487809003078c40048a98f86104c20881f308630efc3be41f394ca277209dc7830276104c20881f3077f123c17dc449179107ce2ba81f315ee0efc3cd87ad0ee20bec3af43bf8aea12043d187970eb61db417dc8a901c21b720f9c5750f86277436e8c650f5a1d2c070875e827704ec218878282770bec1df84130822123c09d81f3000510c617d8541082610444be847f086125f62a087c318ca1d2c3d2897d19372cbc39a4431827610c2632c77f0ece1d043be8223151d318e3cc87970e8a220c3974947889211f240fc5bf128e16ea1dfc56f077e207a62dc387067d2f861c3855c80f701ec00e4bbb826e2dfa5bdc13f0a56125423d413985fe04e40f6821a96cf121439a4b4583ca1ffa4dec255137907ce0f98900887f1124247843e965f127409a4af78e9612043a3495992b2170a55cc00706752ade24e8156954308e410a444d853a1bc208ac44d022a119a535c5090022170c0cc84669483093c59a494792ca251a51dc7a90e9e273439c407b80f62c6a50cc44904fe27142328ca30fd9270609b847a88bf1edc24087a8829327c40a4402f88be00ba4d3c7b70f622afc3d4498b8bee2a52461c541026920a641489a713b922e63d787a709a61eea450c7b50f4a1d2c4e68734911f21ec23d485f8a7e208a412c0db061120562f78288826b04d423d48058a562092400c2ff18091f8e17f88de8f4307b440846ed88de085a35cca670435161635c800288ef087c3854435882221f20e4c5370dd902065b386d880ff018403f801908260bf403e8c9f1142296450c85e718ce07c413e8283186603e432d407f80c21f8c04081eb05f211dc001807f0f42223c13e8411168a00742f38b61039208ec21a447785f2114409e881b15ea11dc2c285de8fc701842f982e91142237c40047e184a61b3a09dc45103e2007440a854102751e86030833500020e5403f8805003a0f2429f834906861f8c55c433585f62cba18ec77b0f7a1e02040c061143210242f8887d10290186040806108a2113c18e807d01a213ea18ec33509260c743048844863b0c7419a8c9b0926018422784510ada020420d8bcb00060db41ba807f17c211ec2198ac5026e07645208aa10ab90c7619a8493063916e609f847a886b26fc4e08ab6866b12640308449089e1144040833500360db41ba800317c222e457b4335866a21ec416847a866b0cd400e843188f6000c0d9888e866b205c0db898a863b02040308431063a112422883a5066a0cda030c08100c2124c21a807d01a22f3c2b787a10ff513ee00b800303e610ca22cc8c3003910e60c5817687270b8c1c94435893202045e480ef86ea11d2030c08101de01842dc81f110220efc21a801701a20fbc22c4435803a05b45dd82828867328414141ad836206b423b4431886610d42c5442f836606dc23b431d885e10c42c540ef81020cc45e7813d0ff5020627d844f0ad60c7404080ef09f611442b5800300fe2e5440283c906e6126423d820d0b1a10e42c843bb87762c5a2a1c60b14d506060c0878088b3150c22c43f194761eaa040cb7b193602042b58451089e18fc03f88050fc20f24562801b06860fc23f0c07f10be2012040cb7b09261f840404c33938225244dfc00d137d2ae656283f187e205dc0548ab896f7020427d856b08a2000c03f83c906e60d5c224880511722d5e24c8af788f604dc5994a49869214dc41844fb8b7204f427d4915878a07c41f187f90fe624460b4828091271fec449431d8c7e0c7403f885f98c62452172c2e705ca0072040cbc7010120b60de8542896b146c2ce84cd096a30cc49e45b9800601861ca80608103020464d8b95092618fc2dc87e18a5a11d22dcc4930b7207c4461801d00fa1e8614180f908f116e664d8c6489f7126423c43a98a6e28521c9c5b904eb17fc42f412d86e63242040c0810ada1144001807f172a201440487f881030204096849908ea0dbc13a8393172a000c41688b916650e4e65d8275810220143f88003027a32444b3821306e62442040c081172a18fc040849903762e541d48274837711e423a81bb0a8509d65bd857c8103) (q (ReplayFast.packedGroup 6 0x1c4a057c7bf0eee1e5439d87230eca08ac05742fb882a14b417d413382662b7a366c3cd07611b262ce859f0f191b0e0f889108d7f304c008469b8b7e13f44ae467d823e00422f1c6cd0f090ade2de85bb056e25720eec49b0f99016e444813715ce126c02d81dc8b2f09fc1a64533819e105a092c15b02b20744092450380221424446425584aa211a1dfc033077d106e0198002877f0efc0014417882e00bc20d443586d20fb2204c8ff13b90efe08781e7057e2e9212ac49d04aa001458f8c2c85a712745a941c183820b4c2e443798892123c232436b87ce21e2130c0ef037506362ce893080a7133453a88fa805f00bc02984090be2140a017c02f031a014c204893e8393047c233418d805e063402985f50bd6006c1308053081214ec5c481c884c30d2429d8053081220c4449418d80a600bc20480ab94b20bfc130409789221b22017c18d086a02ac3d780530bd61eec2fa87b5099e17e43b9818d081214fc2f282d105f21d841468ac70df6188c01781550e6e071c34d83070e9a087404b87a7089224dc55287fa812f133c56386f50d62021e241836a805f02ac02985eb0f761ebc2fa87b5099e17e43b98409031a14fc2f282f90ec22b1c37d86230dea1ac414682d108fe055439b81c70d360c1c3a6821d03c60dac3d38449005e025c3618b16809f02b4043804e86d7133c22a429192520de44a0418d877e00741b580ab00a617e43b985eb0f761ebc2fa87b5099e06343b08ac70dee1afc2cb840915122ed20c6c0ab0f5e014c2f587bb0b2e17d43da84cf077e0074204807d05fa063437b86bf0bca14643fb84b681570efc055805308120a42186c2f90bc102ae3bf80ab0619104e39482310e210c3602985f90ecd02ae05580530bea1e02055c0ab08260efc18685e3045a14ca2f1c3bf082602ac2f1830c812f0064224893703c61a3c3fd8117025a025a2f1c4cf0eaa2b1c37a88730dc614ce0aa872a861b14cc111822f003a1d0418687128a67133c3aa8ac70dea21cc37187cb0bc502ae05580530812217a1ddc67d128102ae02983bf003a01f40558b4f17ad02ae1df8413003a16a4029840905fa2e5431f85e50a3201f42fc85f503d6200c5e7828308660a141dd80f9186a02ac57a89bf175208745b886f10b2e1eb43b787a30d961cca0c6c07d00a610244c88919050a0f2c0c6856f0785104e20980530812140e21a8c6d0bb9104e02985eb0f090efe029840916a10dae209894a827714cc630405380a60dac29a8a1500a601fc1df813b06d6140c40281c9889e29641308301069226bc63481c886d7014c281836b091a04ec4028a19089201fc4ef8c7f160611d429f82fb0e160c043fd87cd12ce04f460a865b07961e043b3878518461bec311877b0e820a743de470b80a6140c1b5848d1432112409d83c107922b1465b807118f200421b5c36b02761c2c4a54829893623da385c05309321c2c40cc8f10ff51c2e385836b02760c042f2480197ce309a385c5d902760dac00c8b2716350dae1b583bf02761a2e43e801c86d71a2c2818053077e04ec2f785d9093211d400e856b17762c441b58b328d170efc09d88e10bc9140e09d80530bce178418080530276179c43e83bf00391136327826c8677140c2ae41c38f0a1e043e8877c80a7014c0e1833b069214ec2278c6f0992290c23e433b80a60efc09d8260812f025c5d6426198be29620e1c13b00a60efc52c8535089e0bf42ee801d069229246378b4280a7014c3c140ab8786322c1e289490ade00bc1ae843314520a0a029c13b04c2070c02987c3077e1dec3c2877f05de2d7c29f801d01561d0411a81e316e205241098955000e11c449c8b1106d60cea055c1c30f02133c05587551416113411385e38efa1696561872a81570c1412f80ab15fe2d722abc575147d113628c84811051070e29585f70bb902ae2cb82e912e6178c2f2872b0f02146429f84cf090e007405581c284c309843c1430d86020522130c05304c21f0c18644238e56078c08e8a41171a0d660198818861b1e143b38755051a1dec4ef83bf02760a4430b852b0bca0b441808a47003a1c4c186842307960d6422488a904fe04f45e64359889a0d64400442391a219643a086f510e62194116872b06b3211c44080450c7d0c36245849710010a4643e8c5f0bc1098602983bf0276208c17c81eb0bc2185c2ab8531003a319c03e818d050630cc15980f501f204040a4883315ea0eb411b8007160d063603e82fd04f905e60c6817680a704ec354813b126a1e04029878282c30a1c0f085a505a60584148869a8293078c4c540538ece014c0bc8149158627c20bcc4490d1e0d641df800303c6112409e811702062f4c0bc41498efe1f0c029835902760efc4d4801901560c0448a85e50a32219437486230dce1a9c37289290dbe199c3bd87550e821cac3858261050e121c0e38a2b0d160b4c0a4830d13d2108c04949a9803a25f629f8b888e171d543a0869b0e5510c609b8b8e80a70efc09d8431045e088c116870b060225f43958053003925f64f8815500391c2e10e85e50a7e00744be81e316e20854023870a92fb27c44be870c9317011c550497d826e2df2218c77f151e1df2029c435126a211c6398053021e000c3fd8ae482ab04dc5c1405383c6211c09b8be5174208dc55e805315020552130c1c7090e) (ReplayFast.packedGroup 6 0x27440c5827a93a307ac5f681da85830b044ae49af874e03b454942c185822ca2206c8ab153226ba0d8c2ef0d522a642ef840d036200724dec52b14a126de07683a7088d172616b87f5143a1722039c073000510d62df84350b7926be206801c8833248420c49a993520fd43c749a9805e2e624cec5bb144216f248fc449123d21c64388582930f261c16282c70a1226724c3c5eb130d264601b8990933b257453749918472080a4c5c02f0bd60fb24c3c5bd0b7e142c4ae4035806a000a0e4c50b0391103e206840e930b248457c48a3807a2012341c375082d184e38987670ef6037418e86130d0600bc35387790bc6228a4b1c67d0401252e305885292930c8c19481af03b525062528502881f103c00e4927891a1fb248cc1e118e9081609b8497108e08145b8491588a211e2294ca8306e6130a293c5270a520072488c5ff13ed23fe2c6859111ef0e94309428183ca0a023ecc6f510e61f1a34fc4c306e6131a2dbc23d10cd0bd617a8a4e828f071c2418146896308ec4aa89390322239c2538c8e87d7006400d830284eb12c44238b71026e033418181bd08f5096e3ec8ae680b701fc1f58aaf0b6e179c13a83cb0f12016c5ce87870ece1dec3bc8a070e26037421581eb0d421a7c32f86fd0ced016e03f83eb155e17ec13a81eb161e096c02d481183e22484408427580fe09d41f54257969617fc12b46c788921b1a078c09f01e123960b98c5091c30f34485898091371c8c28d871a8d4b066c091454d892223821dfc6a50a990546173827a803f092415f801f03ce080a00fc01f006e0efa028c249003e226c15f8137108e2f445d0805108f20544194410f83a22f6a019c033021d226e2b684510836226a00fc84716e22f4400f8a5e91c3112459a41e783ce2fba466c5ff10a5224e28d87b491132ddc5b8410f821e000a440c0ed074e26f205ec13701790e7e1c8844486a31814425832282ab0d444a0404388fe010c23a41078f1e1d2c38e879b0f6e0e7c1fa80dd079a166408388ca8087224c0aa87811126220423f863f08922224228844f0ada00bc5bf88cd05de0be410686cf0b2216341cd83a50bce178c02188d189061caa021c7970f52283402148cd805e11fc2f285df07e610342f385f311860e6c1d58587042a178c01284330e56120c3cb80430f51230e2c88b5913d9224e440847f0c7e1124444856d003a2e1418080490bbe08542c38b5906bd222644480df026e05545c0801c91131ed43d2848511121cd400e81371701222624281550e69220623f801b002e2d4417f8b1d082e11242ef85f110fa1034207801d111222043da48898bea04ea440c40d081e007423f88c301bd21f63be84810f01217e0c581da81af0e9c00280d690b726e441f8a5c90ab0394220484385fe0c045dd801c901f093c2548a41154a2fba0d4c5cb0352173a337c39d08550fa600e840d16150ade15b850907d20ae42df455f889613d42dd8465072f0d9442a42538b7e0fa45184191856a07940c882530892249c01185d284a7094c15a8397032200040f282b510d200842af8a72872f079411d8203072e19ba2e9c23b04050e5e0f2823b0422211c100820315de30ba0c8c1910bf6094c0f282b50ba62bb41cb823b040600e46448965192e0a021cbc8430ba62bb428584f5056a079403f825319122aa41cb880e9087280c08b80028ba706442f381e5056a018453b8843100106462e9807f0321174e15a85bd0b7e0da441e81e50002174c51880110db6008459d45d38016029c5394191856a16f42df8369107a079453b81910022200405380f514e5094e0f282b504a6080c019820100fe00dc2e9884381ea000a2e9c1e5056a210a2e8c5d30aca1742421cb4d155921064f6835e907b079415a85bd0b7e2104284850b013a2f9c08b8aa88feb0fdc325469b858a16f2257c9870ef90dae2f58a6f06d616f2226c49112c510062d1855685bb142428584f505722612034c069056d0b562ba82230121035e1c884af067d02f624b82dc80d31fd434d403f8b4e01a406b82d5080200fc22680bc900b15dc52e83ff143d086617782188fef002c0b58b308f8b180c4db476185a22a8a32dc1e3049a196c426813d09791b8e42d87c68c0f121446a880b133906b611d8031835a2054018877b07f61e1a021c76d0e32324c42140318fc206b43bd8493107a1d9c02188e50f8a0e6c3c280310dc610aa079cb3f003900c6018881500861a8442b80f30f56233454887b281e71a7c37e86a110ae078c2ca85b110fe0a14168820112d6196c43180f309790816066805796e611ea021c23b11ca20540f18493079606b4018883d0bc6081440c80430f9a2b9c21380250c7d010e2f1807f03c608ec44888e700ae085c4318043027e032418140438bc601fc0f1823b042e218c09f813d0606010c0014205835a08ec47285e300fe20540f18493079600c441e820512aa109c2538493035a0f2c11d81e311ca178c03f883d040a25541e144bd8db2007c04044a783c608ec5e589570cb6218c09e8c80884f2b9c1e183c705f70dc429941ad8926181c1654031892600c411d8aa48063124c01882ca815f06b445b40318c0e17ec2498449000607a42b883950bc617bc3c484bd004e129c41e84150ef60bec28c8ca710c6109c1688031015e1744385c7070d4e10ac3b386e381ba))))) (q (q (q (ReplayFast.packedGroup 6 0x16041158649044a16044f68231117208745d48609051112ae6598746844b1ce43908231117208943a78ba904561dd430484ab0595160638d84d30e3115f630681a306460c84075856f83aa00421c3c495070e15622b1c5f70a562b8a2aacab3046a0b8c43387db0a93306406380008a17100c16d85ce8a0b2dcc23a44fb8476078c09e82131076012e066804a89c328042b844b1838e037436886d30d4e188c216869515460a6464e41e99032113c0f4445b81da08fc193405b88b6016a0dcc763037200bc37f44ad82362572253c4e1021a1f9224fc2db12c111de28e82d90b990ff611187cb10b21f5a058c3fd016210aa22dc02f17650b16242845a84c317ac1628260886f103c2f0442788a22762206c3f511c10fa608f832b0c690f9e2f385de87b316541ec439794022e1a1cac1e719010df62bb8a6286af000c27d428f83c62642041c577150901e61478024800701e400140238046000a010c02100050006000808280970004025432d8bf22c2420642f580ea1c7216ec79f0eea037439042c596120c041f442618bc2177c29e840e804f009c0014251838e17220fdc6610ea907a63478657000507763df857717bd06ee5528035040506e664a89d30ec506163f882f4823303b41d38440822b25ec00e40a385c60abc58085bd06d20c8c19080a3032e0042083c41d135103462ba84850b0102fe44583690b7902162c7818480c3018460e408181a22f22030c5770f71011608387708073036c21640298e0221fa012c0250ff201d40148039058a011408c8251174608240f48b6c808b00943fc802900720b14022807500c208ec0f187a1010215c423789d480c301d400380250ff200a401c82c5008a02141ef802d005e018447384a7191210441e44029804a0f8c3fc802d005e1234224850b022a1fec2b882610ff6165c0018029079100e6042802507be00bc03080bf093606e401c81df0f9a09140ee863f12d62b9c1f585330d0906e60178786807302fc042802507be00bc01680610f02095c0dc8577007106e616880c3848a28044b540bf810a00941ef802f005a01845038752810b01d401283e307be1fe445785ff1096065c12083290642030c53c40458ade0e544008113000500960228025048e00b401780610ad615bc1ca8003027a085c1098047010a04b41f583310bfe15246414085905a15f2022c025005e01843d08085048e00bc2b6863f008a085410b8b3908de06e452a8302810b1e84347800280eb091c367403993fa07ea012c039017e06ec2fe808500ea079c01241fb946e2ff2012c395000200bc030823b03f612f4012842683f700bc431883b1672221a03ac1bb0bfa02fc01c8395005e018416e83c703f60f04014802500ea00bc24c837d082e255c56e88c285bb02fc0dd85fd005e0184042802d11920d5c16e8c7b16ad0b761ae8958810b00e41ca84490ae200a41e383c3010a28bc0068926837700e40dd84490d1d06ee016802f007202fc030881f10520e542dd85bf033a323460688e6817f00e41ca802d005e018445988af0bfe25942df884b103a0f1c49d8b130ae20904376884480731264016863f05ba00bc0308039115e17fc2df884b037600640778c68807300e4246863f0d2500e601682dd005e018401c881f0bfa02fc4b285c301360f141e3886f1796000c4ab8966817f00bc030802d0072207c2fe82dd18520df4001896717720c0a01cc2dd005a00bc0308397007224ec05f832d00050e5e0068965188d02fe16e802f00c230a41cb80bf080e102c6564397805e12c21bec02f002e2f2c47c432d84a21f2216ec02d005e126416e8343000611440dd42dd8c7e165a164c7490b3a1d4212bc257005e01fc5d9425780b60cb4107802d0bce0b2418682dd11be103c3bd837d0f1a25c412b437d8b461dfa16ec05b05f20cb212bc72d03221d0c16e878b11061adc31182570ed2179c507871506fa14643b085de85bb179c0c8848d0892261450b81eb0fc60be416e832e841f276c10787b084af179c580898905d20da412b432d8d921ecc2d1879482cb05943eb41dd8ad6077218cc3190e2211dc386431986320894110872886331cfc115872485931e3c2d187ac841f168c3c9420b8aee1dda01dc44f146a14d449f80d1082e32444f1402d892617ec0168a9d0c8612b4536803b0aee171403dc0130ea900ee25685fb005a00ec43a85bf0586141c3c3813b03b201ea042c3c7010a0f0a016c5fb0b1a091401641998bbe03442ee40ff813a2a1c13e80ff02ed053e3b281e10ea100b601d8875013a17ec2c6858b014e053c282802c80f704ec2958935115a007406885de80930124001402d8b1201ec4f0847b0ad618fc107802c80f715541968b3280b71d5c3ae85a70f1900ee01d85fb0b7616f4054858d0b16016c00881950ac610dc4ce8479041620642b8403b8bf616ec2de80a90ad6162c02d801110f206542b1855b136610dc01d899d0cc62dcc297863f0ca201ea02dc5fb0b1a02a40078c8707ce0d8418c8cb500b62544164414f8bf6127c27f81990b1a16ec2de80a9032a0c64008836506c225340a78cb4865f0e5c2dd419989fe127c2fd85630b1616ec2de8c87015200441978199129928662f98ae2941b128465249f7827610324f6c73309a61cc24f3c6830bbd277e10989d1808a2efa0c5c1eb063e) (ReplayFast.packedGroup 6 0x184e14d882482a30aa40a8456b874e2ae2025c2170096084a0dcc56b0371182e0f38590832f0afc4a481970d3506ae0d5885e8bfb15e446a80df0e6a10343d245fb995e16b22eec7c70bb71cac194c4870f01065e19481971291164620d82028377079c0dd458f8892079c5068beb0c6906562fc89f70329163624a88b7035e21722c5c1e3026e08dc4238479084e080a2b5c6ff0b4e1e4a29ec173000514ee0078a428a6313743cb449b89360112294c2af0f89144e2fa858f129e14c42fd44fb823a23a2258c07300210c661098319043512960f58b46886f078c15f8bae8823078c57e440d890a23521d5c4ed07550f9e0c7895c874b113c5ba847c86ab078c55842f383a200420abc23d02ad0a4e1d3805e8443012400e417d87ce05f44eb83a482fb166c48c88570b360a4c20883e705e616c45798355005e1e441e987b50c5618643b9817d10ae10442d483e705e600bc57987b509ba1e9c0fa825f178a112c3b984cb081a193c608889902ba019426184c70a7614f4541801d106e08845a7871e85e71034178c5f9086e0bc429f82f289071e0426e877c8823103429585f50bb90bc621b82f10b150ec61fa83b0881b00bc206408181de0202206c5a90bc6215c48743e790ae166c14983a90f0e16c42f885a9005e178a1d5c44f0d090ea60f0859b0aee19c21d2c59b13e50dde3ec85ac8633090c5334313851a1b8a185c9fb00390a664b9873a84af078c5d74157826e055a126cc590b7507a66158c210429014e02981dd89320c2a029c8610932014c0ee824d0b220eac1d2405383ba233412686d703ce214c003805303d20fcc27d865b137612f41898c891076080456c8411158a0f120f4c787030207a43808785049a1df43bf878111a22b6a0f4c7870ba20b4432d40538f0e07743c485e304161ce43d487b70f62120c2bb805283bb095c030807903ba12940f3824d0d8e047c0f4837916660d8c289425780c21e1c12b807903ba01843c3878510c21e242f1820b8f021dfc503898c83bb0184105878703ba095e03f87550aee233a0eec06103ba082e25281e7049a1b1c08f894b03d20de459983a917d107a6252824d154a0cac0d183e70021077603084a50f0e1b5c42282410c1615ac433829914ce13dc5fd40619606103418c80790f0e07a412b806100fe1e143a087810ece0a743bf8779099e12c41be40618f0e06043aa81dd00c2082c453857706ed07a625281e9081a1e1c294857717c514a6225840d094a2f3c0f58921053213e40398185022a0bdc14184bb142912c638088570b5e1e1214cc44b0531103603c84a5061507fe22581ff006a13e4233434186560d02185c2cb11ee224214cc52908cd01e63c384a5081a01e42ed818104ae244c488878916062e742c6877b06321e043b3877f0e561d043898779140e23ec0e380dd0d1e0f3c383870909621a9c311842d125a0c2c14c8c568bb7112c52284f50a531a1c2328529098d16363c4877b0aee2e7438585ca80f310343c3807900fe15ae4108754881b12940c8840d18720092206c449094a07244a082c7081a079c10384190069103625281c9022e250416383e7806a174a1d2c44f0476078c27d85fc86ef0b5c49181890e121c943118a12866b2f1c13d4301874a32aa061c043030217c43c34043893214644e08042808b210c06140438302010c28c87870c5a1d9a021c3e7008a060412b80430e661cec397802f081a1cb2148c01b002e105c19a404383021e1c1f38045060a16a424c851900ea001c2b582f905fe0c0400e8b8916fe010c5d4820d0b1a317420885db0dee0a441bb456b8a32126403a80070bbe17944c1856b0ada11242288693084e14cc47388c30736006c1f38a67060a16a4219816f0c251a4e504858710810f9e24c85190d260f9c3c2469590862dc2349c1810f0d1036267840c85eb133c4bf4045830212643dc82f50a320f9c01785f100ea18b402242f583021ee4017878f0be21e6c12b851909320f9c3db83cd05ea1a4c3b880dd11220e6c1fa842b12361a82349c24d16490f9e2f383e70b1a083423d468f8aee127c41f8aca8d17219c5338b788c5b0bbc31646858a46130a330c371003919462ce851b1555076e24e88c6832b0bbc11f80ed08b60c8c0ca81db144a318221bc5f9152a10da324c50b0c6518fe2178b230ab918263f889008ba7078c2e945ff88fa086c29f8c5e8bf7103c2fd4099813215220dec1bd17e517762ee8c61081d066650d819918c200722fec57100461b622f8c5fd0be20bfc180840f0d1517f62f885c591be10da030c5c500c1082e2e2873f041606222fdcbc10bc1173616d899288d30b6c23445c987a626522c7c5f5129e162e20785dc8b13125c4e0439d873a26c44a2458196e6223a18ac137167e28044b58ae7019a00745b98b2e84b318345b98a5b16e600740e7855a843f0874112821f04b2078c18a89df10990c565d48225043e09640f1895316e6132c5bb8387043e09645bb8ba9044a078c4a98b7309960c5424a8be089a7101456744ab92a6141212cc785044a087c5d489ed0956089c12c88b88513078c61e422b975208ac00c8b7284572ea42658386843f08745d4822b0e721dd4116821f117200c43a7422b843a2ea44f6828904561db2144c9ed043a2ea4269876f045708b410f88b9006212aa112c22513da)) (q (ReplayFast.packedGroup 6 0xa400b87550e82004c0be813714021c044da88c0805b150c0124029802e1d542d385a10b1900960128163002e1d5403a80290ef200bc3c387670e260a1c0164029875e126400b8755004a07840148163022a01d45ce81650796178c3b383cf0f0227fc389828701ba00fc01687870bce011454585bb0e561ef4061877f0996071c34083bf02c219a40fb89e882cb045403a8b9d075e1264012802902c6005c3aa87810ece27fc389828701ba00b421587870d5601146424025804a1d02016c5a105ae270a014c029102a00b43c28163005e1de41e6824702c900a63c3802d0f0a005c3aa859b004a058c3a0876702fa0b5c0144165822a005c3aa87670cb21be435381630e2603745ce8728804b045400b8755004a05e43c285e3035a1d9c14686590df6188c3f0816509360c720bcc02d0f021f84012877902c6005c3aa84990e261d9c16585e70f0e281c13a82510e5503de2b680f6804b1f84017823b02ca25540124165835a0772012c7610049058e3bd811586021bfc00b87550ece1cac08a87410be21e1c1d4867f0d3a09bc3c041158dfe17c42d481ad00a502a607a8178813322d40b1408b86ea0dbc220407f81520b3a03cc0f9071603ea030c65f0d99010e2cf8804802f01e400b808b00fe010c0e08779089e124c18287850e5616643c0809904761d040b280610ef9026624c830511fd022e3b3824110ce01fc021824503d6009c3ff407980fe005c3c285f10bc617cc3b380790ef2166446585b101321d0203cc0170f0a17c435d807f00f217cc2f187790b32070437786fb0c72188c1d98065100601d4142831c80f30be42f74043802e1e1403f81eb008617c417c85e300f217bc3c040798be21aec03f877b0efe1de42cc82f50dde18e41d9806505220934219404380fe070400b804300f21d04137805280f301fc3bc80170f0a1e1c021877f0b3209bc3c084cf06fa1c0442b87d50115010e3c2878713561de42f1820b00f2010c0d6874080f3166431287670dde12242fd40438b321c2a00bc115005a16a437f8043072606440e0807f03d625dc4c280790bce0be42ef8265002e1a0a132c5e70619093603f8810848b248432b4115893201fc2d486ff0ef2113c54587870b3e01d45ce84750a32228c2d486ff093207ac227807f022a01d423a85370382001c016821506be161c12682450fe60d841b28b32822b113c24c82f7022909164d284348383091403f877903d632ac09b897115ce0e6c57a82d1007a216c3c34079805a112424687cd00f1057e372815f0dd2188c36f865f10ee1b742ba80dd03820c2414586d504ca0ee41db83f9188618a20fcc4c709860dcc19a40938ace0a6c30981f90b8e024a1edc2d90fa50dfe2298aea80730dfc214803907b51afe0f18879051e1afa384c23903c621e41478962884b21cc3e08864883f0b5c2ba8425083e192a349c1e504720be414788030a920852040c935010223aa124c87f05a2280456441238552079410382030492048a327c23503c6084a04dc09b0001005e065801686630cc4299421985de17b410c80cf0ead174e0b5895c882b148c20a457d856a162a2b0c3910bea158229ec17108961fba27dc23910d2322450144b183d60cd41c5c5d305050d6611f81eb03d10d460b8816b0a7a00741a284b085e718144258351064203ac17943078716212a136c449141a1a8c176857c84d7139c30c419f849213ea0cdc6050d8220e4349819b117503c609e804a818308d40f18b77063e03c4060828882ff0e2c4db4145823a0d6440740ad881e185a046c5d304f501b614381e104461c0c38087090cd221cc327862311ba07e43e3826b04da0c240bf8307028a02340cf80ad00d91da629a8b888d472dcc5c443d996e622a2108c21108f1061e291855c816302c41704115822a006c5e4408f8b2a1a8c37a8703011e10a42d685b107b20d4c0c3476183c61ffa3abc9e711551d4e08b860a8103122c040446188c220323a1c52b0b11104e61d84128e5b11241d585230c7d05562718154884303b411c82a905c60c8c306818a86b30d645c8441f8842107c51e44258e061c24439862310ca109418447298d7610aa337c3f50cdd12b63f98641095a2912058c6e70d4e1b7437e80b081ef114420d80f680c7039402380628927124c516471f85ae26e22f7c5ef10b91c5624c8b248e17242c4fc47078dfa18e433b44fb89f6249419581a28be728642f98241061a12944338375161917561ff85d48dff244c3c246ed800609f236cc50b03521f4a050c12f01411b5e17c89ea8c9b19341914017802e0bf421945018a0231e2369c13d0729041e083879a8ba7026c2a44099850a0a342e9875505f2200c04c88628d771aec3bd46d18a32105235dc3fb07ea16363c38193805e1de20adc243185a085a0acc1590326056a2b0c4950a5616342b046ad91061ab435d86508d9f11243e646c983ca289a35cc01b002e105a2a0c8ab0d06240a163c0a7058e080a0f6c541128d012e0f6804a8d6f1a9410346a185f21ae440144c9889e14dc2644693857e28421dfc3bf08590cee005833b032620ca33ec67d17611a3e29584148af331243a840df8af21cc406f88708d0b114c263467186ce118c5d844db8186136a32dc3a10e3118f604a80b489b7224c3d740a182e6028226cc4db09b2189a316c1170c79) (q (ReplayFast.packedGroup 6 0x70c03f40ad934e02b2128c59b062500be017869282b728040ad424d8ad60cda123c59f0a1509162bb849e84831814160423b85d62c820f8c2390d7d02860f880a084472ddc1ac420f892a316a105c49d0d2907de24e87cc82a307940a841ed846a0a220eec52d070d02fe15f80be836317ac0d841db8a5a27820a2c24f028906662f58198839b21f403f40978892025a0e3c6b3015907065aa80ce83732d0405641b3917a01e20a5c14b0059018e00283a700c603ce09b80f282f327c410e81b3044608a4388817902e3001424e817082f327c40d9858902f22dca0dbc3c50ef106ce4f8821d0e7e08bc38681b3035a03ce002849d02e2073407941b3826e27c20d6c223045e1c3402389f1043a2804573419187921de20bcc9f1043a088c1148711008e125c12d4171826e28040ed815914a625aa0b6c5a10b9d05961098235047a004a00bc01711f9058e00b85b882c3005c45c415d802e2d7a0a9c01704f1053600b85d6822b005c18b4101802e097207fc0170e6d03f600b879c81eb005c3b940ef802e185206ec0170759033e00b87ae818f005c3da40c3802e183a056c0170f75026e00b8616811b005c3e1408b802e1d3203cc0170f4d01ce292844f13c1018611783a310c9017656389810eb101662078c70808b005c3dd857507e61f041cc402185f207ac0108c05002e000c010802f00360be425881b315ea08740f58045047201643504045802e0084001802f00360be425881b315ea08740f5804516b6090c13e8059850a175c2dc4045802e0084017801b05f212c40db88230d7225a42fc81b302da0e5a010c021008a243418680cf081e1a0a022c1eb05f2026c13e8285004200bc02280590202057403c800300ba01cc28c8823081e0cc202ec1eb005e0be4010804500f22bd404d827d06360a1410e8059020215c402e815d007a000c3bc802d0aea023411c886f1046146404587a90e721dd43908b410b260e8436e80610cf22ea452b85130f3d023600b81eb005e0be4010804500f22bd404d827d06360164080857100ba03d412e80470119026e0f5802f05f20084022807900b204042b880f5018e02365a48bc280bb023402e8802811b0be4574824310de208c28c821d03d600bc02c815d000600b4142807301161d0c3908ba908be0e84030408b995e1bc432d83a1104e1c6a039c0170f761ebc41387a680c300b43e386f10dbe2e4c3d8405d85f207ac017807906310116219805d0119008617c81eb043604dc0f582f90436000c01780210a1a011407c80730506032c41185530619011600b800300421434289851503d60be410a821d1332158c13d8ca9050a19ac2dc4021802e07ac17c8215043a086c001802f0ef200b4022857101fa10cc237847306ae0084411801d07e6103c1b6808b175223f403a89bb0fd62284379809b0bfa28ec36f887700c2318a04dc017005a1eec3d787a70e6e1e743a682f50f9e30fa045c56311de1572022c1eb05f2259c015843280070be40f580450436000c07d8803089200ac2b8400383d60be4022821b000603e40d982770865000e3478045000607ac17c8215043611c409f890d063601d203fc0170f05000e0f582f9008a086c03f828312ce04fc001801c80ff14fc22480ef1045011617c81eb005e01141c5827a808b07ac01782f9008a01740d981ec80bb10cc0bb800b0a91011617c81eb005e01640b6804480b3245c0394045805e106403f840f18e2208c0b481eb005e0be403c8af50116011c02c805d008a0072045c07f081e31c400b81eb005e0be403c8af5089a097203fc1eb05f200bc03c8af500fe208c18680170a56206c30b80c710d501fe0678683192101ce13d809b05050116045807f01fe0004401403192ce0d5a016c02d041e00bc5cb402d805a054c29a8030807f1fc43764031805a00fc0a987fd005a054c0dc803f00e600c43f880ad0ef21664526840f0ef60fcc02287a9097e0dc41a584170a660bf44d180c3002e1eec3f8847510da08540a68775137e08e439c87210bc6187a061c5df02a502b65268283098a0bf43304031805a00fc01881b9089e02162618351098101ce01681b91046054a022c02d0372054c4118045005a06e401f844b098605c42608153081e0dc420b8a8305fa01cc0f2846b08ca01d4251868680e700b40a981b9007e112c2618171081e13041b8841705fa2a0c3bc8599008a00c41a8827d050a01cc3a782b30fda128403a4073802e1de42cc87bb0f821dd41118072808b00b40dc8153007e112c261803109820d440224073900e257a022c823121a0cb417d886c807f00c401681b9007e13e427b804500e62fea022c02d02a606e401f84ed03d60be429e8074807f005c265802d0ef216643dd81b902a6011422f81eb05f200fc03a8171089e1fba01fc017005a054c0dc87790b321eec2b2832d0aaa1dec51d85b7007a1f04204803e80eb005c2ef80ad0bc9014e00b8a35015a2962022c4f309e200b43bc8599008a1ce428b8662808b005c01687790b3206e40a985630eea1ea426587bb090a18742c9403f802e1eec3e08a56806300b40dc86d702a500b601787850b2a1e1a014c79f05ba0212012c64d064d005e00b802504821c5200bc0250482126456980170062014c0f188530b1604dc4ad4017804a09045698785093200b43bd8a070f0e) (ReplayFast.packedGroup 6 0x4343bf404587c22bb410f83cb078e033c3c380c706fa0ffc02243c78f0e1d9c1e38781095e0f7a1f0c2b503ca281c1f08787018e01e41f282d107c72ab45b883e287cb12d406743e18f0e0f843b343e395de13ec10043e189961e041e383df83021df4365872a878f12742be43a183ca0ad457685d303f10b2e22782f5078e0b2c18983010fee0dc400e82b900ee0e821eec07700210f660f582b502c20a3c62a42cb8a7214dc16583cf862600721e4c6910a9d0f1e17a844f05961fdc1e042cb8a7214dc00e807d036e0b2c25c8a9e878b16843aa43c38c961d521b8c7dd06e10f0617a83c105961fcc008828300ee239201fc173007d0f0641881ba873f186c29042b785ea170a13ec2c1126d04362ce8575095e1df43a081790f8e23d436f86dd021a1af437e80ba825b182416081eb05ea0adc28485b500ee09f45e38301025a06da05dc8fb146e146c05d839e877f313c64486da85070b0414143b98f820e2a09cca0108a215d40c98a57007a04e41dc43bd8ebe03843d643b9827a17fa020ca5d007a01042c48215009a04021dbc07704f90ece31d86c4866f0b2c19b82e585ca01f429343af85ae0d621d6ca0707fe15e20b8c24302e10ea63a8874906fa1d2a1d0c7f103690e7e04c882e8733082c00b4397827a11fc48a43938f720b5c3af438d825a13221c5c9b1010501960328894824f1d640938922825f192c51c85ca809704bc025433581762b32134c26907650c6e18c827c833b16ec2df819d066a0cc440e8c76860f0b2c2634085810a1f6a172c07713420cb20e8c451125d05ae30281d10d5e0c1c4db411182d62fdc172831b14fd028608880a086ff27ec227837f09820b7416582e5003a2d2c01f433f889e14dc19f437186e213020e8c60517b617040e8895c86e30b2c008431d81da143430283710a220d8c18e438985820cc21b8c1d1033a2f6a1afc13500390d16271861886830b74180833485870b0c281433f85ba130218ec60512ba111a17fc077066d0bee2ba84ea83770bd40dd4283865a0cc213dc44909c1099611c8aa684c30bac17e80108457183418980e7073d08961c483010889087e17a8aec840f184400e407180e206da090c2f10f0d003e561844908ce11240c988f10242003c005834914d502760f282b515da02a4280809d069107663f8801d08b210bc0ec41bb85820cd209ac4910a5e04d20d2c32b0347068c0dd867c8133069404c4203858224e20c7c31d031d07661968282838f08fc15f8753086d023e1fb808e83730e341a0416982d20cb207dc2e304f612943ef832101f610e20c7c31700210006000841a81530a040da80a882c30ad455688691912080c103823715dd057e2de85bb062e212a022c0450e01036e301883881b30cd4604833680a7036c06c8628808b168c48d40098e82014c004804505de2edc26582ff02ba02ac022897d176d05763a185e904ca1a6c0ec413f8bd61712022c0450012014c47580ab895e1e02022c74103c6064c49c8347008a08e46168214808b00243a084cb008a17b44c3819306f20cac62383cb00fe1d9c3bd871307ea1b82022c449127220d42f085df08ca11c4605400980a61d04004804510ba17142f085df16e22ea429f868312720524605800708e203741af4045976e14fc5c4822a8013014c3a08009176e011405581db175102ae2ec8b88808b0bbc1688449175232bc2fa879f005232bc390877500421d8c3d88ba902c21ea401681930e8608940dc873902be2cf2014c45103c608e46168ae701ed002602980210e82078c0c98b71015611240b08ba9195e06e410f87a90f8e15142fb852b0bea1ec43b181c70f3e135c26a86df0dba1b9c2f283f50cbe19e43538653008a002401e868d042a08e401440ab8e82014c055852b13c102ae055813d027e2ea449c815d081e026c013888482bb02ac09e8ba912722dc42f2853f08e21f9c0a48007009200ac44280d3013610ec21e833e8157064c0558347126d02ae3c281e3043632bc013893880a71d0422785350afe132c3fe8535089e01cc029803b121a0be4042886902b900ee227853509861ff403981e3032600ec0ae8571031e2edc05583430a76302a0c7c44f0a6a130c3fe837116d60d140968b37188e002c4c5415d8136057417d888480a7132c227853509861ff403981e305e209845c2840f00a60074411812d166e29f423e818f041a080206fc4dd0eda01e461d80de870f0a342d580f50ee21f443b6436f8aea2bc21b6c2290eaa05f4390436590f60f6207bc44901ed0d8624a81e311e2085c109821108920c541ca43538a960d4c2a743598aea229213cc48b04f1062e171818a86a3016c5fe434b891e163a0e1c02d038502161bf8084817f17b405f4349875e0fb2000c3af00010d1e1d7892086870ebc1a54337878e1de219ac3c10ef10cc61e18778865b204c3bc431d87ca1de218dc3bd0ef101c6038877880ef01dc3bc407d80fa1de218bc3e30ef10c4e20587788603101c3bc42fd87c21de217ac3df0ef10bae1ee877885bb0d243bc42cf86861de2165c3470ef10b063fd8778856716a40168996853716a401685b0851716a401689088513219c5bc831b05d219d451a802084f313b439642778b3e1b6213ac59d0c9109be2bb84d2831708fc0c542658bd2118212ec1eb0d41096e24a84aa8387)))) (q (q (ReplayFast.packedGroup 6 0x1e042478ac30e56003c265803480cb01fc022808d008a1df4017817910ca1b743b38575002a1d0403287810bd201cc295890d0efe03843aa406590ca1b74372862100c229a4094813701e9018633c877b0aea1d040c9877f0802038455f81df0eaa15ec17c813705220c6409c843280830054020808c805f01fc017839b03ea00540468767029a22fc4c3819900121464030877d0e561b2c3c0406186d600140f88363067100ee0f182370a9900be00a81e303ea002401787670076219410e822d0a9a1caa01dc0150dca24a4561872b006a1a3c3c040358ece112456085190c6d00be01a802f008a0054030807303261dec0e6875513ba1b7c32f85a7076100d6022806107962a6c00a802f03c6064c3b0803b068e16d43ee8027006a211c35b4061808a00540f18061126a17a41f98643079601943b687970dc21c6411c82bb002a17a409d88eb02ba2eda032c02f002a01842f486430796005449a83f300b6064c3b3891d0b261d0c395406180721df2017c1e3002a0ad417c802f02c1014e43b8bf8808b0054020c199027e14fc5db40398efe1e040e681f2802b01fc022808d0f0e00540228053007201040bc80650ece15d443286dd0dfa091c2cf83f700c101960bc88650aea1b7437e876b048e167c1ff85750dba1bf4030c5cb035212cc1d9404180fe1e1c3b38041045a005402980bd0e550106022808d0072014c00a84ef008a219436e86fd0dbe197c2cf85750ef6213c3fa82d10eaa2bb443483cb00c900e602980150a4628040a3401580fe011404687870082016c01c8015008a15d43bd87670eaa0fdc16b87f506b21c0c23f887310ca01840bc822d08461c4a020c787008a1dec01c83f70b3e15d4029801509fe0114339848b089202740bc88650dba1bf40204039808a023401c40418da2172a01cc0150ece014c339848b0892041401c81790e82219436f866711ba1d540c68bce8073045c13e401580fe1e1c3b3877d002a011402985930ef61cac03087130486023409b80f310ca0d840d640158ece00e409786dd0dfa01142ba82470b3e06a42e580150c8a192c2e782d10a3219e40298755029607ac3e0804080731d9c096812f0efe01143be80530f8200e42c988650e5608740778178807301143e0877d0b3a15d402985450dba1b9c37e86a70c96172c122887f0eaa272416886890d32052c0e881eb0b52121401c872b069e04dc3f9831a83a314642c4857b13dd052e0f582b507c504be1fd812c81df04dc1b040938c8629ec0c7405380a601fa036c7f706e20ae41db405380da01140778053091e157a029c76700da014c38188730efa164c034872a80a71e04096806d008a03bc3c3877d039a014c3e089dd07f629c436f86e50dce1ba458285d110ee199c49486a70c46052c16c837b02f21d043e984a701261862029c1cd0efa1e04096806d008a03bc3c3851d0a32113c2ba87c113ba0fec36f86e70c9621dc32f86a70eaa07ac46c812f0e8215ec253845709be151c029842c825f2a6c0a58b45056a0f2c64c8677058104b6022877a80db01fc0368766820f060461b406d825e01b42ba80450f82041c3818873025a2192097c06d008a02ea093c82f127a099c2ab40bb8f0e016c05d41078f0e049c1a888ed00b6041c097875e81771f043bd8767039a1d541fd83ae80db01143e080ef0f0e1dfc3bd878111da1c0c43989dd10ca073441e8178808b01fc02282530f0e011413f804501761d9c03688e30eaa0b5c0bc81d0833b1df43aa872b090a24aa036c76711c6016c45f85750c0215143be87550e820b5c143806d0c96110c61b83f30e56146424b819c83a31df44dc870310e6164c43281d10e55094e2778523089e130c3008ad707ce094a13fc4ff0c0207e62458449065e247a0e8c0d70299072603e83130661067617a819d03a20b0205dc8bf008b011405d812d80fe123c22486cf13e2104c0e48709001a140a05dc07f0f0e011405d812d03f2112c27a848f06f229141958a8d04fe0d0a10fc1710bb907e602280bb036b123c50087ff031b23c4160412d83f202ee503812d030230dc381887310ca02ec2ee412d808a1dfc3c08181025a0ffc1be818d0e06121c439872b01762192096c12d036907e6022844b09ea0e842478379148a0cac3f984ad0fe21a1c0fc41b5856e32e41bc4045808a1e1a034c44f03ed011603f8069140e01143b3877d036a30da022c77d0ece01a45038045036b1c0c4398593039a2cf41e34045808a0ffc1e14045808a113c28c81b503ea23645f141b5808a1d0422785190ec223cc16041478ffe3244160412b86a60f22034c07f0ece04ac3c080450efa01a40bc87cb0dba1bf40da412b8f02281c02285190a3a01a43be8179089e0b2c3e586e50dba188437e82470c76195409588d901eb1cac2bd814680d3011403480f50f0207343be844f074216cc10f870310e61f2c59e8593043a1c4c031872a843f26e416883d8836b020c16540f5856a0bd410f80f518aa12ec03b828081eb0ad40f282f5043e315427e8077078206d44d18301003901163c38a07008a0f7c07a80cf018e01e43aa82d709690f7e3c0877f0efa2a3c3b3822d045e0f1e39581710e2504363b8821d045e018c38e4045808a097c086807e817705c40a640898b3a1b7c36e88770d7a1bf404480ba821b1e1c3c0877d0902) (q (ReplayFast.packedGroup 6 0x3c18283f500261d6c39e87270eba0354206848507721b741ac851f0cf20cd41704045801e007c0398529002a01ea012c025003f001403f4015801e005400f8a06804b003c3018024802b00540078041847a0c5200acac3000a01e4063804101fa00543c38069019e23b438086bd0ca10106002800f0c0a0104178808b0f0e08f405181370eaa0f140f0849d03ee01a4500845109b623041688b7708f60dcc1ba85d5037500d600782af01f500ce07382ed064d00960af850710ea063c4584005801e0094002867b00890016012800f000a222c05f81930692029c5e84025800a003c019867b0bda2a5c35482ef002a15040628025047e0374003848f108100ce00780050d5217b417785df06ea1d0401980d50aea0bc454b8a35003a1f0429980cb0bfa0a2436e83bd000a1d0401980d5001e0bc43e085fd0dba17b41778a3500c21df2019c00f000a007e2f682ef002a01640d88a990266281422d81ee802b003c11e86a9026e0862002c787001e001400f81c70066001400a857500da014403d4033803e001400a857500a2004c3aa800f08920abc0f5818b007203a43438509022a11ac1958348803f1e04002800f006610dc08b8203001e00cc5e88c890cea001421b811f022e08d400f81e3002a2e7401a877b0302014c4994035801e0afc27a844b0c8205d4163835b069100ce00a8b9d000a15d401980510086004c43286dd0dfa00d40368c1b180e23ea036c00f0cea07ac01c80770a1204540b4818e806b014401a8053890e1caa01ac015173a00cc0368181126500ce0028575006a014c5f1844b001e12a4522811b031e00ca01ac005002a2e742ba859f00a2010c432806d0dba0fdc37e80350b9501465618004806b14640e5403385861902002c7810efa003c0028035009a00cc21b810503c600542ba848104aa2bbc01c805b0f822afc4ee87990eba1b741fd86fd0cf206a451184ea806b00cc00a857500a2005c05c81b30e321e8c3988231006902e600a800f000a10dc082803303c6014457780390172016c00b82350aea1f0455f879907f60d6416881650da6085205cc75d0e1e1d641d18abe8067003c0028437057e005405c800f086e2f440f182bf051e1f7462a803315de106c089868506b618d2044c089017b2ddc0f44033801e10dc0198bd08173014411a81e301122ddc0608c2b16c902262278aef0d3e0e343524051801e007c0024039801e0b8c5194005802a15d40078051007201b404487a3017a1d6c009823f026e02e423f8005072e049205ec5750f822e9c47d870310e625cc00b89dc811301b400a8575001e12040448013017316843e089dd0dba1bf412440898072014404480b90aea306c39e8bd9099a035447a40b9801e027611f87eb13a21292044c4810072003c00a857512e61d743e08c07135901b600a877a807300542ba806d007202243ad4039802a01b43cb800f007225cc00b406d80a20054036809d011a1204026857513ba1b7437e86790dd6288c1fd82fa813b0054240806d0eaa00e6007830504be014c3e0859f12660fdc4ee851d06b21b741708679007101b624080150aea1d140368759011301a4009406d802a15d400781eb00a61f044ee86dd0dfa19e404c405180a21df2029c00f055e0b8c33a845d0659014600a8051173a12044ee80530dbd014600a8b9d090227742ba806900261dec040800f0cea0054036859f00a102062ba8be280db00545ce800f0cea01441fb806d0e25014603b805080db003c17181eb0dba1bf422786790aea0c1458285cf035214641708a6100d901961318a3680a31f74007844f022a0cfc18b8111002100e605c836e806b160c36e86fd174e23ea00ac015010200e401a800f0c0a15d40a680ed047e065c0518be2807300e401a404398061caa01ec03d0ef900e61cd800f00720532020c00f0c0a014201ac00f0cf600d201ec77f0e8225cc5cf4039863a05aa01ac00f00ca00d436087b90f5612043a8800f0c0a15d43d984cd0072235410e80a3029e016c33240398dbe1b7443b80e111060a643b24035801e1b04007860500720874051803500ca027402080890e8e0fc411480430e3200f4440408980ca00e404e85750111027600786050e96027406a82290d5e2574087871c8073020401c40998b3e0c141ff826f137206a416882e11592062201cc03500720fc41c540898902054a01ac06505ea00d410e808101121d1c06a8229026e026438c4089801e181401a821d01460f1417a8065013a02f424089dd0112235a05ec48113ba1b7437e86df0d7a15d43a48a4b024e1cf204ec21d0e96035411481370e3a02660078605093a05fc002816b02b2144201ac065001e026443286dd0dfa1b043d2874705ea003c302857507e21e8c49e88fb05a20fcc04e8035047a0bcc57485bb06ba06ea04ecb01001d026600786c10f020bd4240806510ca003c30280990112155c007859d078a27bc4b98baa811312042ba800f03c202243ae82af12e6170439984cb1399026643286dd0cf21bf436f86bd0aea1d2452582c9157e155c51b882f04de099c0bd809881031b040074065801e01160cd84368083005c01a89dd10920ea201ac5750312306c3ad8b19157d00be00b87a50e6a1154405840c802b19ec007c04100fe019400a8449010200bc00a8179008a2194372892900ca) (ReplayFast.packedGroup 6 0x39c06e8163067900ce00987c110ca08fc24780e70066219a057c97308621d6428c839c814b03cc15980798fa60f5430c407780f218a2035c0f31302138c31386470aea051c52b806b0cdd00961ee8bfa803f01fc012801e806723c46164031852e0f4c612401f803e1a3c009402b809e234a011c3cd0ef5007e50380130066007c0118ac3020207ac24588f10892141417b85848047007c019801302ba122c5618449072209e4282804705ee00c200fc033003e008c03b814d0f0e0eb4015813500fd00ae07e89b88047007c0ae807700260e9c500848b089215c41a38023004e00ac35180e500be11e423a820d0a32034c1f980d10f0d01de380804f82b21d02019c01302ba1a8c1768015091600cc0ad88f106ad00ce0ae801300660534065807f026a1d02019c60d01da08fc351801905da011c0198323052607540528223017d010e28c8110803f01fc009815d009e02bc03b807d06260064009801f0722053443286df10ae03ac1e582eb05fa0984065829b0a1e0a1436182c10322046c021834c8237122c0e9811b030e271423640eb80fa0c4c2458449039206dc1608a0d0b2e13b4050804280ef2dcc2458449072203ac0a9807681d7076c0b2407787222dcc2458449026228340ad833b002201dc17f80eb066104c61af8b3f060204c414140af815e039403e831307220e9c22087f104c20bdc404416588b20b020a9c33b04c103ae180834c815f11240ed80ae803f03ac17387f1003d03ae306848b16e6054c075816482a718342458b7302a6059628785590ab60e3c2b741538c1a0bf41568225040d02be245844906ca0762027c7870e82032c0ae80af002605bc027814d026b2194073c1530dbd013e026848b083a0e441d3804f09da0cfc0218187026a074c00e826106262152027c75502fa19fc38087670efe0b5c62683091246147c0df804f0a322ad431840af8026183424584490722076c057801d01ce0c4c22282fd04c2143c0e2416386562d2c5fd814f00ee2794196416187de0b020aec15d00fd057e561801282bb05743bd40b789b2189c1e880b682bb032c3c380130da20e720adc3ab0d0e225a0acc0cb02a705f43aa40b18dba1bf41fb83cd109e049c058414f85c6241a0a5c40302d9003e0078268828f003c44a413f801e172209dc00f070d00860078358800b00140104003800a000a03ac00500e902c600780b08273003c2fd4133801e0dda097c00f077504b60078bf08257003c23b4129801e1b8a093c00f0351049600281c2815b00140564121800a328a08fc00f18d504560078ad4822700145cd4111801e24c2087c00517b9042e00789ce81ff001446d40fd800a2ffa07dc00f0ad103e600784e481eb003c3e840f3801e18aa077c00f0de103a600787d481c3001428a40db801e20aa06bc00f10fd034600785ca81870014061409b800a026a067c0050e41032e0028784818f00143db40c5800a1e7a060c00f076902fe00282cc8173001428640b7801e16b2053c00f096d028e00785ae8127001439c408d89d209aa045c2dd032101ee09b8af50486097203cc00f09c60f441bb406d801e0ffc36f86dd10ae1bf42e4862b0b5e0d1413b40618392016e19f830a808b003c33c86fd07fe020c137804480b315d4123827513920b644e34057884a1bd2028c00f051613743e586df10ae16bc04a86dd0dfa15d42b983d100a20a9c3138477048e18ca028c7cb0dbe21dc2408182808b06a41cf40438a46113c1c884950c7e130a009c01300fd00f600784688027003c002801300861d043be87850f0207341fe803d044e2d74046817d09a100f6002800f0f0a1df43a080130f020ff43b384dd00861dec14587cb079a1b7c43b885702fa16bc3aa8285007200f2021c00f000a1e143be874100261e041fe876700860bc40164043800a003c3c2874107fa1d9c26e87cb0dbe05f43aa8973139a1caa01cc333058211740b9838d178d00d600781a1025500b600280d5045225cc0fb8a01026e01a42288ac902b60b44390872306da1c7444d8701138d004e03f8013004b08743a0831501a9004e009808d000a003c3c280130ef61df43a0857510ca009436f86dd10e601cc42b86fd0f0e0a8c62082b30c3200b43b385cd07b60b52016c0050f0a1d0443286df02fa1d5443b89730e5615ec162401380fe1d040098a91000a1e143be8caf139a035c3954025800a1e14657877d139a1cac0b18a0b053a1d544b987668027004c03f8a91000a05e40a687410ece1e1414e81628027004c03f401f80fa08ac404826080272a44002814d002a010c009877d0e561dfc3c2810b0c0d004e002814d0e9e1d1c6578012802b125430681d7026e08f401980568027010c32e8724801f00b4002c0050aea01fa002c013001e19ec03f8015002622fc0024015801e004c360801f000a01e4045800f0026048400280c7002a03fc35680ce803f01fc00f8013001e03b411f8241135d007e00a872b0efa0054021814d016e1d02009c00f003e004c0f18235001e180c0498abb01b60b1c1b483488027007c009800f0c0613fc0fc4013801e007c301804500260abc171867503d600e401a823f14ce25d410d8611064a03e40ea817680270094022807f001e007c30189f5002a0144009878680a3016c3e087970e5e1d14625822701a1004e02d87c1002a))) (q (ReplayFast.packedGroup 6 0x9c0408015043a009c020806d01e2001c0018a91011e006402440278006005410e807d1272009c17686a2804f000c2458aa5004e213203ec041002a027c020801500da01dc02087c100fa1bd443980b30e55027e0368093812608c4067409d8ece08b439540998e3208bc3b640778e6208c438c406186020f3a023c73b04621c8a017c72f04621c5a00ac015019500b6123807680571f0400f4015802a00b4015802f0ed2011c2ee86df10ae1d9c3bf8755182e1e02017c015005a011c2ee86dd0dfa00bc36f8857021e15d40834047800600ec015402f802a011c01780430bb900be0018047005600b40a2814d005e2192023c1b50057004c0018015005a00ac0048399013a1f1a015c015005a00ac0238caf0132017600181e3046e12740b8896b108e0534108842716de03ba023c02b002a00b403480170f8e00be36e86fd015d00ae00a802d0056027c3b3814d0eaa0a340b8801700c100ae034802b002a00b404e85dc805700540348017005a132c58a802f029a04ec01584dd01be30043d5402b802a00b43dc87a50ee20e4c015402f80060cfc22781e3002a00b411c817103d217745de89570dbe0c0c42b80470192047c10b83cb027a0e22016c00300ba0054017848f033e079c0098003001208d41778b610d8e2d940c985dd0dbe215c051802d050a17e4190405d805e000c1058411027a08d41ca8884805f000c053805d005e132c00a86710162053405240b1800610fc0cf848f03ce112431a85dd118a1b7c12688570059029e00a802f0172113c02e81f7002e010c3e3405d805e005402e80030172067c2478121099608d433888f10cfa177436f885701460a141aa860b13b2001c1c081ec80bb0174044c48f010f000c0c6893880bb000c00a802f089e132c11a81f7002e1f1c09986df0796215c0518285006a03c435282c1041203644ec82dd03d900d6001823503c60224100402f800608d405a8003002a02c401a814d10ca1b7c42b823503c621dc657810b050a01d402e802f014e1eac39d80870f65029e43286dd0dfa1b7c35e85750efe146c51b8263014d01d624e807480cb042c3aa877d0f021dfc032896c803f21cc2ba8787003e1d642b9879a816300d40a680b100bd02d624781a506f102c600a80a58086219202fc003046a078c19f8b7703da193c615813d044100d60018015049609540f18029017a017c0528017006a1f1c36f805d0f0e15cc3c040a58006123c1bc83e908cd00d6001824b03c602f400a8255002e32bc3e381330dba0f2c37e80350f0e1e043bf88ed0ef5017e00a85dd067e010e3c087870ae61d5200ac0030086005402f820b0ac101c6001844917d5017e001801500860e4424a809100be053443286dd0dfa0294224827917d6283428281db00220d3403880af8ece1e1c38f875480e309841898070814b005402f814d1522027e6578865013b1b7c42b81fa81331d9c0ce878680bf000c021849500520e9c11c850511e20394023841b00bd02461028002811f12545b9825912de03840e781d5002200741b38380802b010c00a8081800608d413640158c1a0054036814d152232bc0778285000612540f1823511e201b425e820103da1a940ee405d80061d74393875b090a2b6a02bc8590059010e0098043032600244de805700ba26043b54043808615d43e088650dbe1b7442b86fd152231743c386d101fd010e036814d10ca1b7c42b807d1586010a03ec003152201b406e849511e204e465783cb005a028c160828500ea001c10781ed14ce14cc19840758b16000a024c04903d901b600181e30052096a025c003046e012a030c7c710b2042a027c5310f35010e250804301ba001c0dc8003094208d40d140438696000a01ec003046a078c00582bd013e31f44a4401f8026007a015c28d1396094436f86dd0056107c42b86fd052a2b1c4dc84e7016900ae16b8114803f0f34047401383ea000e03f87410196004c01e800303d61e1c17c80050a6a01d2001c00302f2007c027802b0dbe087a01ec01f007a02643c0829d000605e42ba815f00da177201ec03d0102121c2d28012807b064c3c38043000605e43e386df10ae0264040898f053a04a407484cb0dd2188c36e86fd079621cc2ba8091007a04ac16880a50efe1dec02d806100fa0582021c00302f2010c3e3409980061d9a03ac003003e01ae29e807480cf0bbc56440258556267a001c07f004a0bc4001402b829a00aa021c04f0dbd009606580250e81003e00783d300ce0302007c61907a2003c07d403586020e1408c4025804a057c06a403385be052a012c7870e8201ac0af801f006600940a685dd0dba07ac04c402582be01ac019801f0bba1b7c04086dd0dfa1b9449485750312004c001841d10ae03cc0a68449091e058c01a80530086009201ac857054a07f44bc80a2804b15d4012851d0069009617181eb0aea0c1417087d3146e036c30c877f0a320d3c1bf8bf50049010e202804308e9020600f878080d7057c04e8033803e0202001c003019500b64c0877a800700b43a08193003e0b4c06a8013091e17743e086df0dba1b9c42b865f02fa19e4353878100661d645458002806704fc1e6806a805b1d04019801f005900ce0198740813319e437e8575003e0262019c77b00661e1c00987c110ca1b7c0be80af000e15d418280b1091e) (q (ReplayFast.packedGroup 6 0x14c0258a6713b2007c0858285012e00ea00fc137000e013417b83a4802f15d4095802c8017000400f8545000215d4259814d13ba1b7400b800a80470f4c1508128801700040a6800b0f0d007e0a68caf181e277200bc0450f0d005600380010fe200dc03682e91912009422e808c801b00dc03b82e7007d0006065800d08fe008c00a8001000e1fc40158017003e023c03e8ac306c6118c126401f801a11fc01180150002001c0148017111a024a00bc02b00c6005a00ec12f0e55003600380510f0e001c0528029003e000400a80271586024c00683ff013a04440c084f90039009e00f804f00021df4013809d002500764fd8b751336007200fc015004e007c23f8087002d007e00380230fe200ac01480a500b609ec04982c10066015c09e8c31007a0154139801e80b7001c052801500b6013c01380230326107400080150ece0274395877d0f0e177409986df0dca215c49480a3188a055431e4027804e008c000806280a31fc4015800505f2085403287e90dae30b2027c0150f0100b63e386dd0dfa15d40164023802a027c39583290046025400380150002026c02887870f82277436e86fd010614645c44023813e025401180150002001c04d80510f0e1f043f88575002e2774007812d0dba013c1428706812b00a401580070fe2025413d82c1006604f401e810304e2084a04ac007014a000404f8015013601443c3872b0f82005c4ee86df0dca1b7442b89290dfa016c02489430f0202543bd80010aea0fec06b8767024e0b6c14f86b480b7132c02d80aa814b0bdc032409f800200540b8405185f20c3448680650d05004e009805080070efc00140978152000a042c0850005024e1328002805300a4001408f8d8e000a046c1230005022e2a6800281030d54001407d954e000a03cc257000501de0a8800280eb07fc001406d90a2000a033c097000501960a4800280c3314c001405f82ce000a02bcb630005014e4238002809b2dc400140478562000a021c9250005010611a8002807b0804001403b8412000a01bc2a9000500ce08b800280630474001402f846e000a015c2390005009e1278002804301cc002401b853e028a00cc72b090a1df200ac003000e1254014850505ee0522005c00700160b0400182e50031002e00382e5030a002c00a401982e6239422982b109e20c1a00ac003000e0b9448282d105ee008400e83f30115002e00189dd0dbe215c0038285056204b465883cb066d0006001800703ca0aa412580010c5a1642000c003000e0024210800700da0024005800304960aa40c9885105d21b2457781ab04120c7c01b80e30001002e061800304960aa417183210356053a004c973000f0054004809d0006082c0034009802a002c01a80030012112400381e312a6206c31b40098196002c00381950026001c0c9800b0f82006400b8009001f015c4ee400b8006078c0338007802a001c04e80030076000c00a80070016009c5b88847019a0c0c0d78137029a026410e8069156e070405d8105157e0432005c003000e00a409b8b71108e0fac0de847c800f000c00a821d0082003c0058afb000e000c0f1848f003600ac5bb81ed1856088200dc1a30005001e0018015004e010400580330126001c023800f018600bc5ce803d0cfa037400d89dd08fe0cac19e401b8aea1b7c36e875510ae1bf41eb862f14461bac03c400b8196000c007800b03c6010400a821d017a006c015c383091e0cac126401f85d60c0416781b68037003c0058041004e1e0402987c1004e1e1c007830513ba1b7401586fd00361dec0c08944803713dc02f400b8006078c33e800b0c69003e0018041004e005410e8017003e003c023809300ee078c0a6801b01e20b0401980f5079600c45bb81ed1856299c030833080671c7411887348037009c02189dc801f1e1c06580270082005c00789dd0086000c00f80270082005c00789dd0dbe215c00a821d03c6006c05e4031802e277437289290dbe21dc3c0812500fa0f2c1a0401b803603b41d3838500c9003e0018013002a08740f180bd003e010407b80ed009a009c00b83050aea1e043aa80310dea1bdc37786b112521bf431c86eb00ea00cc31987d30cda08cc3be84dd02120ffc00789b880eb0e143c0839b00360184220826100ea01f600b872b0efa13743bf8181183e050c3f240758a6e0b7434b40318006005410e81e3017a007c1c28755004e1e041cd801b01da107402080170aea019401880750e061c1435889290e561df426e894307a2069c2a8814308ad01d601886eb00661f4c3be808d00e901960308441079604e44a184cb00bd007e0208015003e00d638982310e55007e01387550f0e010400b8575009a1f044ee86dd0dfa19e400f80c5018e044c51186eb09d5007e0018015060a009c02080170f8227740f1821d017a03dc36e86fd0dbe1af442b87870aea007c03282dd0a6e05040248285006901d614a894300622b42020c041004e01f40a6800316e20b4401d81e30476222409b857500d201d424e83850156256c187831108f6055c28c8817020a111405683cb113e1eac07a87b880fb0954001404993ba21640514041804e1e1c0018b7105a200ec09b806900ea12743e080ab050a0c3c23d81570a32041406d889d0159009e00a8019013a000c24b8b71108e0fac06685808033) (ReplayFast.packedGroup 4 0x7f0196000c00085db0009000e0018007000a11fc03884490fe22834282804700220bdc03740038002006400240018012001c018806700860d9c02f80010122011c00581210005002e003803100ce010c1b3805f0fe2022c002847f014201d2004c09100d232bc004805d000a000404c8481002a1dc2002c0cb0026001c00280130016001c00682f90a6a01cc3f8806a801b004c17880130326002c225800705d200045ce800f0996021400687e88027004c0654015845e1c72009c013043a002c00080070fe2022c00b84128027009400a80130f8e1b7437e86df10ae1d9c01187870efe016405b84d90035005e01b8041010201e4433803313b10056044800a80271e1c0058001029a00940098015082a1e0200ac7670f8e1b7437e802301f2005a009c00704f60b0409e80608017032c003800b000a004c000814d0016064c00a89dd09061d9c3c081250dbe1b941e6885712520074000814d00920a1403d80068027002c0108006801700040a689dd0dbe004c00586bd0f0e1dfc3c086510ef9004e00f800b0002009c01a87870efa004c3c040278016001c000814d090601241428038804b001c01b800100821a2a00fc001001605344ee86df10ae000400387f1005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453554 : (runProg 6 (evenMask 217) (s2453554,get4 s2453554 0) p2453554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h33 h35 h42 h43 h58 h64 h91 h106 h115 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u100 := (R (R (R Z4102 u36 36) u42 42) u106 106)
  have good : Claims4 f s2453554 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z1317 u122 122),(R u43 Z2395 43),Z3304⟩,⟨(R Z627 u69 69),(R Z1479 u125 125),Z2658,Z3616⟩,⟨(R u65 Z837 65),(R u91 Z1579 91),Z2791,Z3882⟩,⟨(R u6 Z1073 6),(R u100 Z2038 100),(R Z3076 u58 58),(R (R Z4119 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z399 65),Z1387,Z2439,Z3335⟩,⟨(R u70 Z673 70),Z1497,(R u100 Z2685 100),Z3759⟩,⟨(R Z892 u66 66),Z1635,(R (R Z2829 u39 39) u51 51),Z4030⟩,⟨(R u7 Z1118 7),(R u43 Z2233 43),(R u57 Z3118 57),Z4146⟩⟩,⟨⟨(R (R (R Z495 u3 3) u9 9) u27 27),(R u91 Z1408 91),Z2483,Z3417⟩,⟨(R u71 Z717 71),Z1522,(R Z2747 u125 125),Z3816⟩,⟨Z951,(R u100 Z1851 100),(R u115 Z2850 115),(R (R Z4052 u42 42) u106 106)⟩,⟨Z1168,(R Z2323 u125 125),(R Z3208 u125 125),Z1168⟩⟩,⟨⟨Z577,Z1429,Z2583,Z3545⟩,⟨(R Z761 u8 8),(R Z1555 u27 27),Z2766,Z3860⟩,⟨Z1019,(R u70 Z1946 70),Z2910,Z4087⟩,⟨(R u57 Z1223 57),Z2359,(R (R Z3260 u123 123) u125 125),(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1321 u122 122),Z2411,Z3308⟩,⟨(R u6 Z638 6),Z1483,(R (R Z2668 u36 36) u51 51),Z3689⟩,⟨Z858,(R Z1610 u64 64),Z2796,Z3886⟩,⟨Z1079,Z2045,Z3098,Z4132⟩⟩,⟨⟨(R u65 Z411 65),Z1391,(R Z2456 u64 64),Z3373⟩,⟨(R u70 Z679 70),Z1508,(R u100 Z2689 100),Z3763⟩,⟨Z898,Z1639,Z2836,Z4035⟩,⟨(R u7 Z1130 7),Z2268,Z3158,Z4151⟩⟩,⟨⟨(R u91 Z512 91),Z1412,(R u121 (R u115 Z2516 115) 121),Z3443⟩,⟨(R u71 Z726 71),Z1528,(R Z2752 u125 125),Z3827⟩,⟨Z976,Z1892,(R Z2880 u64 64),Z4058⟩,⟨(R Z1186 u8 8),(R Z2328 u125 125),Z3231,(R Z1186 u8 8)⟩⟩,⟨⟨Z596,Z1440,(R Z2591 u122 122),Z3566⟩,⟨Z777,Z1564,Z2771,Z3864⟩,⟨Z1035,(R u70 Z1951 70),(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58),Z4093⟩,⟨(R u121 Z1252 121),Z2371,Z3292,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u91 Z1365 91),Z2422,Z3312⟩,⟨(R u6 Z648 6),Z1487,(R u115 Z2677 115),Z3718⟩,⟨Z875,Z1616,Z2802,Z4019⟩,⟨(R u70 Z1093 70),(R u100 Z2054 100),(R (R Z3102 u122 122) u123 123),Z4137⟩⟩,⟨⟨(R (R (R Z443 u2 2) u9 9) u42 42),Z1395,Z2464,Z3380⟩,⟨(R u7 Z694 7),Z1512,(R u100 Z2693 100),Z3778⟩,⟨(R u115 Z928 115),(R u100 Z1837 100),Z2840,Z4041⟩,⟨(R u71 Z1146 71),(R (R Z2297 u37 37) u41 41),(R (R Z3181 u58 58) u64 64),Z4160⟩⟩,⟨⟨Z554,Z1416,(R u121 (R u115 Z2529 115) 121),Z3469⟩,⟨(R u71 Z732 71),Z1534,Z2757,Z3831⟩,⟨Z990,(R u6 Z1920 6),(R Z2885 u64 64),Z4062⟩,⟨Z1200,Z2337,(R Z3235 u64 64),Z1200⟩⟩,⟨⟨Z610,Z1456,(R u115 Z2627 115),Z3591⟩,⟨(R Z787 u72 72),Z1569,Z2782,Z3874⟩,⟨Z1045,(R u71 Z1999 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4098⟩,⟨(R u121 Z1260 121),(R Z2381 u106 106),Z3296,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R u91 Z1373 91) u123 123),(R Z2431 u107 107),Z3320⟩,⟨(R u70 Z664 70),Z1492,(R u115 (R u100 Z2681 100) 115),Z3742⟩,⟨Z882,Z1624,Z2806,Z4025⟩,⟨(R u70 Z1100 70),(R u43 (R Z2193 u41 41) 43),(R u57 Z3111 57),Z4142⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R u91 Z1404 91),Z2473,Z3386⟩,⟨(R u7 Z703 7),Z1517,Z2729,Z3799⟩,⟨(R u91 Z935 91),(R u100 (R Z1847 u99 99) 100),(R u115 Z2845 115),Z4046⟩,⟨(R u71 Z1153 71),(R (R Z2302 u37 37) u41 41),Z3204,Z4164⟩⟩,⟨⟨Z559,Z1420,(R (R Z2564 u34 34) u49 49),Z3512⟩,⟨Z749,Z1543,Z2761,Z3837⟩,⟨Z1001,(R u70 Z1938 70),Z2906,Z4082⟩,⟨(R Z1210 u72 72),(R Z2351 u42 42),Z3246,(R Z1210 u72 72)⟩⟩,⟨⟨Z618,Z1468,(R (R u115 (R Z2644 u99 99) 115) u123 123),Z3610⟩,⟨(R u65 Z830 65),(R u91 Z1573 91),Z2786,Z3878⟩,⟨(R Z1054 u69 69),Z2011,Z3052,(R (R Z4114 u42 42) u106 106)⟩,⟨(R Z1292 u58 58),Z2386,Z3300,(R Z1292 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z1318 u122 122),Z2398,Z3305⟩,⟨(R Z628 u69 69),(R Z1480 u125 125),Z2660,Z3618⟩,⟨Z840,Z1584,Z2792,Z3883⟩,⟨(R u6 Z1074 6),Z2039,(R (R Z3078 u58 58) u64 64),(R (R Z4120 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z403 65),Z1388,Z2444,Z3339⟩,⟨(R u70 Z674 70),Z1499,Z2686,Z3760⟩,⟨(R Z894 u66 66),Z1636,(R u115 Z2833 115),Z4031⟩,⟨(R u7 Z1120 7),Z2242,(R u57 Z3122 57),Z4148⟩⟩,⟨⟨Z501,(R u91 Z1409 91),Z2484,Z3425⟩,⟨(R u71 Z720 71),Z1523,(R Z2748 u125 125),Z3823⟩,⟨Z962,Z1880,Z2856,Z4054⟩,⟨Z1170,(R Z2325 u125 125),(R (R Z3209 u122 122) u125 125),Z1170⟩⟩,⟨⟨Z578,Z1430,Z2586,Z3550⟩,⟨Z771,(R u91 Z1561 91),Z2767,Z3861⟩,⟨(R (R Z1025 u5 5) u17 17),(R u70 Z1947 70),Z2911,Z4088⟩,⟨(R u121 (R u91 Z1246 91) 121),Z2363,(R Z3261 u125 125),(R u121 (R u91 Z1246 91) 121)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u91 Z1350 91),Z2412,Z3309⟩,⟨(R u6 Z642 6),Z1484,(R u115 Z2674 115),Z3690⟩,⟨Z860,(R Z1612 u64 64),Z2797,Z4015⟩,⟨(R u70 Z1086 70),(R u100 Z2048 100),(R (R Z3099 u122 122) u123 123),Z4133⟩⟩,⟨⟨(R u65 Z412 65),Z1392,(R Z2458 u64 64),Z3375⟩,⟨Z686,Z1509,(R u100 Z2690 100),Z3764⟩,⟨(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51),(R u100 Z1731 100),(R u115 Z2837 115),(R (R Z4037 u42 42) u106 106)⟩,⟨(R u71 Z1139 71),(R u100 Z2269 100),Z3178,Z4152⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1413,(R u121 Z2519 121),Z3445⟩,⟨(R u71 Z727 71),Z1531,Z2753,Z3828⟩,⟨Z979,(R (R Z1900 u69 69) u97 97),(R Z2881 u64 64),Z4059⟩,⟨(R Z1187 u8 8),Z2329,(R Z3232 u64 64),(R Z1187 u8 8)⟩⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z1450,(R Z2592 u122 122),Z3570⟩,⟨Z781,(R u91 Z1565 91),Z2776,Z3866⟩,⟨Z1039,(R u71 Z1988 71),(R u121 Z2942 121),Z4094⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z2376 u106 106),Z3293,(R u121 (R u91 Z1255 91) 121)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R u91 Z1370 91) u123 123),Z2424,Z3314⟩,⟨(R u6 Z651 6),Z1488,(R u115 Z2678 115),Z3719⟩,⟨Z876,Z1617,Z2803,(R (R Z4021 u42 42) u106 106)⟩,⟨(R u70 Z1095 70),(R Z2061 u72 72),(R Z3103 u123 123),Z4138⟩⟩,⟨⟨Z450,(R Z1396 u27 27),Z2466,Z3382⟩,⟨(R u7 Z695 7),Z1513,Z2700,Z3780⟩,⟨(R u91 Z929 91),(R u100 Z1839 100),Z2841,Z4043⟩,⟨(R u71 Z1148 71),(R Z2299 u41 41),Z3198,Z4161⟩⟩,⟨⟨Z555,Z1417,(R u121 Z2532 121),Z3472⟩,⟨Z735,Z1536,Z2758,Z3832⟩,⟨Z992,(R u6 Z1921 6),Z2887,Z4077⟩,⟨Z1202,Z2339,(R Z3236 u64 64),Z1202⟩⟩,⟨⟨Z612,Z1457,(R u115 Z2633 115),Z3593⟩,⟨(R u65 Z821 65),Z1570,Z2783,Z3875⟩,⟨Z1048,(R u71 Z2000 71),(R u57 Z3000 57),Z4099⟩,⟨(R u121 Z1261 121),Z2382,Z3297,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R u91 Z1374 91) u123 123),(R Z2433 u107 107),Z3328⟩,⟨(R u70 Z667 70),Z1493,(R u115 Z2682 115),Z3746⟩,⟨Z884,Z1626,Z2808,Z4027⟩,⟨(R u70 Z1102 70),Z2223,(R u57 Z3112 57),Z4143⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),(R u91 Z1405 91),Z2480,Z3388⟩,⟨(R u7 Z706 7),Z1518,Z2730,Z3801⟩,⟨(R u115 Z937 115),(R u100 (R Z1848 u99 99) 100),Z2846,Z4047⟩,⟨(R u71 Z1155 71),Z2309,(R (R Z3205 u122 122) u125 125),Z4165⟩⟩,⟨⟨Z562,Z1421,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3519⟩,⟨Z755,Z1544,Z2762,Z3854⟩,⟨Z1002,(R u70 Z1940 70),Z2907,Z4083⟩,⟨(R Z1212 u72 72),(R Z2354 u42 42),Z3247,(R Z1212 u72 72)⟩⟩,⟨⟨Z619,(R Z1476 u125 125),(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3613⟩,⟨(R u65 Z832 65),Z1575,Z2787,Z3879⟩,⟨(R u6 Z1063 6),Z2025,(R (R Z3073 u58 58) u64 64),(R (R Z4115 u42 42) u106 106)⟩,⟨(R Z1294 u58 58),(R u43 Z2388 43),Z3301,(R Z1294 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R Z1319 u122 122),(R u43 Z2401 43),Z3306⟩,⟨Z633,Z1481,Z2662,Z3619⟩,⟨Z845,Z1587,Z2793,Z3884⟩,⟨(R u6 Z1076 6),(R u100 Z2042 100),Z3096,(R (R Z4121 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z405 65),Z1389,Z2448,Z3341⟩,⟨(R u70 Z676 70),Z1500,(R u100 Z2687 100),Z3761⟩,⟨(R Z896 u66 66),Z1637,Z2834,Z4032⟩,⟨(R u7 Z1124 7),(R u100 Z2266 100),(R u57 Z3123 57),Z4149⟩⟩,⟨⟨(R u91 Z503 91),(R u91 Z1410 91),Z2485,Z3427⟩,⟨(R u71 Z721 71),Z1525,(R Z2750 u125 125),Z3824⟩,⟨Z964,Z1881,Z2859,Z4055⟩,⟨Z1174,(R Z2326 u125 125),Z3211,Z1174⟩⟩,⟨⟨Z580,Z1434,(R Z2588 u122 122),Z3563⟩,⟨Z772,Z1562,Z2768,Z3862⟩,⟨(R (R Z1027 u5 5) u17 17),(R u70 Z1949 70),(R u57 Z2919 57),Z4089⟩,⟨(R u121 Z1249 121),Z2365,(R (R Z3263 u123 123) u125 125),(R u121 Z1249 121)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u91 Z1353 91),Z2416,Z3310⟩,⟨(R u6 Z644 6),Z1485,(R u115 Z2675 115),Z3696⟩,⟨Z863,(R Z1613 u64 64),Z2800,Z4016⟩,⟨(R u70 Z1089 70),(R u100 Z2049 100),(R (R Z3100 u122 122) u123 123),Z4135⟩⟩,⟨⟨Z417,Z1393,(R Z2460 u64 64),Z3376⟩,⟨(R u7 Z688 7),Z1510,Z2691,Z3775⟩,⟨Z925,(R (R (R Z1744 u66 66) u97 97) u106 106),(R u115 Z2838 115),Z4039⟩,⟨(R u71 Z1142 71),(R (R Z2272 u106 106) u107 107),(R (R Z3179 u58 58) u64 64),Z4158⟩⟩,⟨⟨Z527,Z1414,(R u121 Z2523 121),Z3446⟩,⟨(R u71 Z729 71),Z1532,Z2754,Z3829⟩,⟨Z986,(R (R Z1901 u69 69) u97 97),(R Z2883 u64 64),Z4060⟩,⟨Z1196,Z2332,(R Z3233 u64 64),Z1196⟩⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z1451,(R Z2593 u122 122),Z3581⟩,⟨Z784,(R u91 Z1566 91),Z2780,Z3868⟩,⟨Z1041,(R u71 Z1993 71),(R u121 Z2943 121),Z4095⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z2377 u106 106),Z3294,(R u121 (R u91 Z1257 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),(R (R u91 Z1371 91) u123 123),(R Z2429 u107 107),Z3315⟩,⟨(R u6 Z653 6),Z1490,(R u115 (R u100 Z2679 100) 115),Z3733⟩,⟨Z878,Z1622,Z2804,Z4023⟩,⟨(R u70 Z1097 70),(R u121 Z2109 121),(R u57 Z3106 57),Z4139⟩⟩,⟨⟨Z453,(R u91 Z1402 91),Z2469,Z3384⟩,⟨(R u7 Z697 7),Z1514,(R (R Z2721 u37 37) u49 49),Z3782⟩,⟨(R u115 Z931 115),(R u100 Z1841 100),(R u115 Z2843 115),Z4044⟩,⟨(R u71 Z1150 71),(R Z2300 u37 37),Z3199,Z4162⟩⟩,⟨⟨Z556,Z1418,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3505⟩,⟨Z739,Z1537,Z2759,Z3833⟩,⟨Z998,(R u6 Z1925 6),Z2888,(R (R Z4079 u42 42) u106 106)⟩,⟨Z1204,Z2343,Z3237,Z1204⟩⟩,⟨⟨Z613,Z1460,(R (R u115 (R Z2641 u99 99) 115) u123 123),Z3596⟩,⟨(R u65 Z824 65),(R u91 Z1571 91),Z2784,Z3876⟩,⟨(R Z1051 u69 69),(R u71 Z2004 71),(R u57 (R u43 Z3002 43) 57),Z4100⟩,⟨Z1269,(R u43 Z2383 43),Z3298,Z1269⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1375,Z2435,Z3331⟩,⟨(R u70 Z668 70),Z1494,(R u115 (R u100 Z2683 100) 115),Z3756⟩,⟨Z886,Z1632,Z2815,Z4028⟩,⟨(R u70 Z1103 70),(R u43 Z2229 43),(R u57 Z3116 57),Z4144⟩⟩,⟨⟨Z474,(R u91 Z1406 91),Z2481,Z3390⟩,⟨Z709,Z1519,Z2733,Z3803⟩,⟨(R u115 (R u91 Z939 91) 115),(R u100 (R Z1849 u99 99) 100),Z2847,Z4049⟩,⟨(R u71 Z1156 71),Z2311,(R (R Z3206 u122 122) u125 125),Z4166⟩⟩,⟨⟨Z563,Z1427,Z2570,Z3524⟩,⟨Z758,Z1549,Z2764,Z3858⟩,⟨Z1004,(R u70 Z1941 70),Z2908,Z4085⟩,⟨(R Z1213 u72 72),Z2357,(R (R Z3258 u123 123) u125 125),(R Z1213 u72 72)⟩⟩,⟨⟨Z622,(R Z1477 u125 125),(R (R u115 (R Z2646 u99 99) 115) u123 123),Z3614⟩,⟨(R u65 Z834 65),Z1576,Z2788,Z3880⟩,⟨(R u6 Z1067 6),(R (R (R Z2033 u8 8) u36 36) u39 39),(R (R Z3074 u58 58) u64 64),(R (R Z4116 u42 42) u106 106)⟩,⟨(R Z1295 u58 58),Z2392,Z3302,(R Z1295 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1320 u122 122),Z2410,Z3307⟩,⟨(R u6 Z635 6),Z1482,Z2665,Z3620⟩,⟨Z856,(R Z1609 u64 64),Z2794,Z3885⟩,⟨(R u6 Z1077 6),(R u100 Z2043 100),Z3097,(R (R Z4122 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z409 65),Z1390,Z2450,Z3372⟩,⟨(R u70 Z677 70),Z1502,Z2688,Z3762⟩,⟨(R Z897 u66 66),Z1638,Z2835,Z4034⟩,⟨(R u7 Z1126 7),(R u100 Z2267 100),(R u57 Z3124 57),Z4150⟩⟩,⟨⟨(R u91 Z506 91),(R u91 Z1411 91),Z2487,Z3441⟩,⟨(R u71 Z723 71),Z1526,(R Z2751 u125 125),Z3825⟩,⟨Z973,Z1886,Z2862,Z4056⟩,⟨Z1181,(R Z2327 u125 125),Z3227,Z1181⟩⟩,⟨⟨Z590,Z1439,(R Z2589 u122 122),Z3564⟩,⟨Z775,Z1563,Z2770,Z3863⟩,⟨Z1034,(R u70 Z1950 70),(R u57 Z2925 57),(R (R Z4091 u42 42) u106 106)⟩,⟨(R u121 Z1251 121),Z2369,Z3291,(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u91 Z1356 91),Z2418,Z3311⟩,⟨(R u6 Z647 6),Z1486,(R u115 (R u100 Z2676 100) 115),Z3716⟩,⟨Z873,Z1615,Z2801,Z4018⟩,⟨(R u70 Z1091 70),Z2051,(R (R Z3101 u122 122) u123 123),Z4136⟩⟩,⟨⟨Z433,Z1394,Z2462,Z3378⟩,⟨(R u7 Z691 7),Z1511,(R u100 Z2692 100),Z3776⟩,⟨(R u91 Z926 91),(R u100 Z1836 100),(R u115 Z2839 115),Z4040⟩,⟨(R u71 Z1144 71),Z2276,(R (R Z3180 u58 58) u64 64),Z4159⟩⟩,⟨⟨Z538,Z1415,(R u121 (R u115 Z2525 115) 121),Z3462⟩,⟨(R u71 Z730 71),Z1533,Z2755,Z3830⟩,⟨Z988,Z1905,(R Z2884 u64 64),Z4061⟩,⟨Z1198,Z2333,(R Z3234 u64 64),Z1198⟩⟩,⟨⟨Z609,Z1453,(R u115 Z2624 115),Z3589⟩,⟨(R Z786 u72 72),(R u91 Z1567 91),Z2781,Z3873⟩,⟨Z1043,(R u71 Z1994 71),(R u121 Z2944 121),Z4097⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z2378 u106 106),Z3295,(R u121 (R u91 Z1258 91) 121)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R u91 Z1372 91) u123 123),(R Z2430 u107 107),Z3316⟩,⟨(R u70 Z661 70),Z1491,(R u115 Z2680 115),Z3735⟩,⟨Z880,Z1623,Z2805,Z4024⟩,⟨(R u70 Z1099 70),(R (R (R Z2112 u97 97) u106 106) u107 107),(R u57 Z3110 57),Z4140⟩⟩,⟨⟨Z459,(R u91 Z1403 91),Z2472,Z3385⟩,⟨(R u7 Z701 7),Z1516,(R Z2722 u49 49),Z3783⟩,⟨(R u115 (R u91 Z933 91) 115),(R u100 (R Z1846 u99 99) 100),(R u115 Z2844 115),Z4045⟩,⟨(R u71 Z1152 71),(R (R Z2301 u37 37) u41 41),Z3200,Z4163⟩⟩,⟨⟨Z557,Z1419,(R (R Z2563 u49 49) u58 58),Z3510⟩,⟨Z745,Z1538,Z2760,Z3835⟩,⟨Z999,(R u70 Z1935 70),Z2890,Z4081⟩,⟨Z1207,Z2345,Z3245,Z1207⟩⟩,⟨⟨Z616,Z1462,(R (R u115 Z2642 115) u123 123),Z3602⟩,⟨(R u65 Z828 65),(R u91 Z1572 91),Z2785,Z3877⟩,⟨(R Z1053 u69 69),(R Z2005 u99 99),(R u57 (R u43 Z3011 43) 57),Z4101⟩,⟨(R Z1291 u58 58),Z2385,Z3299,(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z396 65),Z1386,Z2436,Z3333⟩,⟨(R u70 Z670 70),Z1496,Z2684,Z3758⟩,⟨Z889,Z1634,Z2821,Z4029⟩,⟨(R u7 Z1113 7),(R u43 Z2230 43),(R u57 Z3117 57),Z4145⟩⟩,⟨⟨(R u43 Z481 43),(R u91 Z1407 91),Z2482,Z3415⟩,⟨(R u71 Z714 71),Z1520,Z2745,Z3806⟩,⟨(R u115 (R u91 Z942 91) 115),(R u100 (R Z1850 u99 99) 100),(R u115 Z2849 115),Z4050⟩,⟨Z1163,Z2315,(R (R Z3207 u122 122) u125 125),Z4167⟩⟩,⟨⟨Z576,Z1428,Z2579,Z3531⟩,⟨(R Z760 u8 8),Z1550,Z2765,Z3859⟩,⟨Z1013,(R u70 Z1944 70),Z2909,Z4086⟩,⟨Z1216,Z2358,(R (R Z3259 u123 123) u125 125),Z1216⟩⟩,⟨⟨Z625,(R Z1478 u125 125),Z2647,Z3615⟩,⟨(R u65 Z835 65),(R u91 Z1578 91),Z2790,Z3881⟩,⟨(R u6 Z1069 6),(R (R (R Z2034 u8 8) u36 36) u39 39),(R (R Z3075 u58 58) u64 64),(R (R Z4118 u42 42) u106 106)⟩,⟨Z1309,(R u43 Z2394 43),Z3303,Z1309⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453554 ok2453554)
