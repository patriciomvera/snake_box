import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141303419347177) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 10201735192) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 5839151171)) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 3837174995301750308872) (lf 12214255668) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4722659250934311747616) (lf 122060489179290)) (node (node (lf 84023517546408279781031942) (lf 3309885) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719399) (lf 128657222615126) (lf 3288719399) (lf 3288719399)) (lf 118210990497987) (lf 53332555735073)) (node (node (lf 4093878299) (lf 12483338298) (lf 4093878299) (lf 4093878299)) (lf 279253966913847318) (lf 129207314800843) (lf 66527500755045))) (node (node (node (lf 873787397950718084) (lf 679987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 14630920282) (lf 29140078370853) (lf 29140078370853)) (lf 105565801365660) (lf 52232641470535)) (node (node (lf 1695919) (lf 3260685) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 109963377180726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197695665) (lf 14832853149)) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 16107962464) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 123709622460577)) (node (node (lf 14832607389) (lf 15704563818) (lf 14832607389) (lf 14832607389)) (lf 35737953558569) (lf 13758980293) (lf 128108541313192))) (node (node (node (lf 1237127) (lf 70377267904606) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 17046839422) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 999917878962077846)) (node (node (lf 1812127763) (lf 3277079) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 12483067962) (lf 129204361715875) (lf 129204361715875)) (lf 6644359235) (lf 52232909938719)) (node (node (lf 119307817394327) (lf 3342685) (lf 119307817394327) (lf 119307817394327)) (node (lf 7084346957107568115856) (lf 15704457322) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455614601) (lf 7181459491)) (node (node (lf 14966595743) (lf 11275395112) (lf 14966595743) (lf 14966595743)) (lf 106115288719529) (lf 6375989323) (lf 15839617226))) (node (node (node (lf 368669) (lf 70927023808609) (lf 368669) (lf 368669)) (node (lf 127005875298467) (lf 139648178307096) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 52233044189211)) (node (node (lf 86321931657363) (lf 3227943) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009381) (lf 12885917760) (lf 4094009381) (lf 4094009381)) (lf 13758931139) (lf 122610245099727)) (node (node (lf 10404369013426501156891) (lf 3219847) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33538661720085) (lf 50032947060803) (lf 61029808365639)) (node (node (lf 87045020344130017658339344) (lf 15033491552) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 270248416591036442) (lf 53331750395977) (lf 132507057873069)))) (node (node (node (node (lf 548883) (lf 132507057660081) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 1187892) (lf 6644080675) (lf 6644080675)) (lf 35738221977629) (lf 12470404365078690807826)) (node (node (lf 385055) (lf 3260675) (lf 385055) (lf 385055)) (node (lf 97318121824393) (lf 14362001460) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744829) (lf 53332555816989)) (node (node (lf 100615985504407) (lf 3277119) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243499) (lf 139652339056726) (lf 4228243499) (lf 4228243499)) (lf 127008023060679) (lf 576514084926259232)) (node (node (lf 6241394717) (lf 13422862408) (lf 6241394717) (lf 6241394717)) (lf 101717107859607) (lf 1053962173263995074) (lf 66527500754985))) (node (node (node (lf 303109) (lf 68726792364093) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 1187940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244535) (lf 51682885648454)) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 12214632502) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545776) (lf 1826911)) (node (node (lf 31337759301641) (lf 3342667) (lf 31337759301641) (lf 31337759301641)) (node (lf 11215841098488869093392) (lf 15435874404) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 44535120437257) (lf 9445746397716005191840)) (node (node (lf 2214846487) (lf 1089656) (lf 2214846487) (lf 2214846487)) (lf 66524279136281) (lf 14832771277) (lf 61030211084331))) (node (node (node (lf 40134926082057) (lf 69826371108926) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 102264782405656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96114251527134608856825886) (lf 14564384921)) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (node (lf 1053937981860438178) (lf 12483231802) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 6789122479188201341064) (lf 3228003) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 1966204) (lf 3959857203) (lf 3959857203)) (lf 114912455598217) (lf 59930162520133)) (node (node (lf 12819095703) (lf 12214919222) (lf 12819095703) (lf 12819095703)) (lf 105565532897448) (lf 7449862223) (lf 15772237994))) (node (node (node (lf 1286289) (lf 70926889590849) (lf 1286289) (lf 1286289)) (node (lf 8486322021408760414342) (lf 105564391079976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551833775) (lf 423388948615282762)) (node (node (lf 702645114753925252) (lf 3244331) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11611234469) (lf 123158724870216) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 1187845) (lf 102814874558611) (lf 102814874558611)) (lf 270245118056103956) (lf 58829979639883) (lf 495453140528414758)) (node (node (lf 123705863954589) (lf 15436144742) (lf 123705863954589) (lf 123705863954589)) (lf 103916399583387) (lf 123709085573321) (lf 131957301805228)))) (node (node (node (node (lf 1335429) (lf 1153054011597586640) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 12483436602) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 1777861)) (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 15435874356) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744817) (lf 68725987057693)) (node (node (lf 118208171532435) (lf 3195205) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449600047) (lf 128657491050586) (lf 7449600047) (lf 7449600047)) (lf 127008023109831) (lf 141302345490649)) (node (node (lf 10805813403) (lf 14630821978) (lf 10805813403) (lf 10805813403)) (lf 101167352037526) (lf 7315497035) (lf 57731139051561))) (node (node (node (lf 1351813) (lf 576529479028670524) (lf 1351813) (lf 1351813)) (node (lf 92370051022980) (lf 15704662122) (lf 92370051022980) (lf 92370051022980)) (lf 35738356211743) (lf 423386199232135190)) (node (node (lf 1319057) (lf 3326223) (lf 1319057) (lf 1319057)) (node (lf 10994736881380318609451) (lf 12214796342) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602263833815416992) (lf 53332690034719)) (node (node (lf 252215324504653832) (lf 3162451) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 132503030849709) (lf 1015908) (lf 132503030849709) (lf 132503030849709)) (lf 468414498119122952) (lf 6913040483)) (node (node (lf 4228112411) (lf 17046741118) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 15906611405) (lf 61030076801099))) (node (node (node (lf 110512261243017) (lf 140754602934462) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 119856968712216) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 15101272265)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 117660629778496) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 123710025195727)) (node (node (lf 7969822190145161576584) (lf 3162479) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405347) (lf 17046683772) (lf 3691405347) (lf 3691405347)) (lf 119311039013001) (lf 59930162274341)) (node (node (lf 1318945) (lf 12886007872) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 14966989007) (lf 59930565189677))) (node (node (node (lf 1417349) (lf 141304358904001) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 123156577386536) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588483047582) (lf 423388398255423514)) (node (node (lf 30238650343447) (lf 3244337) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685025453) (lf 16107765832) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 8265145767599913156766)) (node (node (lf 120407194820755) (lf 10201636888) (lf 120407194820755) (lf 120407194820755)) (lf 34638441930775) (lf 12175328519692063703115) (lf 128108608413863)) (node (node (lf 106113677893785) (lf 1966215) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 132505178579145) (lf 69826438324303)))) (node (node (node (node (lf 1597575) (lf 1153054011328954544) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 13422960712) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 1810581)) (node (node (lf 1433735) (lf 3326217) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 1015860) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 15101305051)) (node (node (lf 7895918115861830975622) (lf 3162439) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11745452199) (lf 139652607492186) (lf 11745452199) (lf 11745452199)) (lf 8486466157489772093574) (lf 141302345490593)) (node (node (lf 10805813397) (lf 1089636) (lf 10805813397) (lf 10805813397)) (lf 35737953558581) (lf 6241755205) (lf 128108608430249))) (node (node (node (lf 188423) (lf 70927023726687) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 1187960) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148527) (lf 122609976533143)) (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (lf 5570601027) (lf 69825498701903)) (node (node (lf 84122774184073) (lf 3178845) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 15436021862) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 7181492323)) (node (node (lf 6375858207) (lf 1187975) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 5436465223) (lf 495455339819909162))) (node (node (node (lf 237585) (lf 2105473) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 128653061865496) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117047) (lf 1008925627905540248)) (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 126456722931776) (lf 7315234859) (lf 7315234859)) (lf 11953832472922519257092) (lf 140202833862871)) (node (node (lf 50031738740763) (lf 3309935) (lf 50031738740763) (lf 50031738740763)) (lf 92484965266054652776169490) (lf 8560262138234951729288) (lf 486444291670442020)) (node (node (lf 35736342732825) (lf 14362402902) (lf 35736342732825) (lf 35736342732825)) (lf 2287666513556575436826) (lf 999913480378728646) (lf 68726792429613))) (node (node (node (lf 1679533) (lf 141304291786944) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 16107503656) (lf 26940786647049) (lf 26940786647049)) (lf 35738356260897) (lf 122610245001371)) (node (node (lf 47832446984211) (lf 3211577) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906349229) (lf 119861129461846) (lf 15906349229) (lf 15906349229)) (lf 98530627489893313900199942) (lf 9371950412022486253726)) (node (node (lf 981871590655615122) (lf 1089588) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307581975) (lf 129206375243971) (lf 127558852591782)) (node (node (lf 7084274890716363292816) (lf 1106044) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026805) (lf 8855446076609906966672) (lf 13503584176538450182190))))) (node (node (node (node (node (lf 155655) (lf 132507057856721) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 11274616849) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 5839151123)) (node (node (lf 253959) (lf 3195139) (lf 253959) (lf 253959)) (node (lf 101716168335525) (lf 12482723892) (lf 101716168335525) (lf 101716168335525)) (lf 4722659250934043246624) (lf 1810525)) (node (node (lf 87421443301523) (lf 3162431) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 16107880534) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 576514084926357584)) (node (node (lf 6241361947) (lf 12885426181) (lf 6241361947) (lf 6241361947)) (lf 279253416822489110) (lf 129207314768067) (lf 57731273498697))) (node (node (node (lf 1089541) (lf 6577340466) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 15033171985) (lf 55528357437477) (lf 55528357437477)) (lf 103916332482716) (lf 52232641470487)) (node (node (lf 927837191354318982) (lf 3293453) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 117659958689846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197695649) (lf 15101305037)) (node (node (lf 18143619768341) (lf 3195211) (lf 18143619768341) (lf 18143619768341)) (node (lf 26941189365801) (lf 15033368672) (lf 26941189365801) (lf 26941189365801)) (lf 57729796874311) (lf 141302345441441)) (node (node (lf 8117414157133615939732) (lf 1966085) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558553) (lf 14832738507) (lf 131957033337000))) (node (node (node (lf 1368199) (lf 70377267904574) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 92369177608216) (lf 56628003266595) (lf 56628003266595)) (lf 69823216672815) (lf 122060220711062)) (node (node (lf 3422740499) (lf 3162395) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 126456320278586) (lf 129205167055019) (lf 129205167055019)) (lf 5570650179) (lf 69825364451407)) (node (node (lf 88520954912905) (lf 3162463) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 15704490090) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906183) (lf 106993846205060452603936802)) (node (node (lf 10671579287) (lf 425991) (lf 10671579287) (lf 10671579287)) (lf 106115288719513) (lf 7449731147) (lf 15839617194))) (node (node (node (lf 630813) (lf 70927023808577) (lf 630813) (lf 630813)) (node (lf 127005875364007) (lf 11274715176) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866551) (lf 51133398278219)) (node (node (lf 10268876947) (lf 3309863) (lf 10268876947) (lf 10268876947)) (node (lf 7315234853) (lf 139650862661696) (lf 7315234853) (lf 7315234853)) (lf 13758963909) (lf 140202699612375)) (node (node (lf 87421711769747) (lf 1105925) (lf 87421711769747) (lf 87421711769747)) (lf 270246767524986916) (lf 58829040083011) (lf 56631493189671)) (node (node (lf 87046200935750735069642768) (lf 819207) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279255615845777434) (lf 12396576851988690042896) (lf 131957302051020)))) (node (node (node (node (lf 548899) (lf 141303419314385) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 12214255633) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 14832836805)) (node (node (lf 647199) (lf 3293443) (lf 647199) (lf 647199)) (node (lf 128104984289447) (lf 14630469684) (lf 128104984289447) (lf 128104984289447)) (lf 106115691389089) (lf 68725718605901)) (node (node (lf 118208171548823) (lf 3309887) (lf 118208171548823) (lf 118208171548823)) (node (lf 7449468971) (lf 123159932829786) (lf 7449468971) (lf 7449468971)) (lf 118211393151171) (lf 576514084792041504)) (node (node (lf 4093878293) (lf 14362001413) (lf 4093878293) (lf 4093878293)) (lf 105015642742935) (lf 1679437) (lf 57731273269289))) (node (node (node (lf 565253) (lf 70377133670492) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 15435874321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 51682885648406)) (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 126456051843126) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545760) (lf 53332690034775)) (node (node (lf 18143619751945) (lf 3178833) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681342992) (lf 15704342628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 468418346611163204) (lf 9445746397716005126304)) (node (node (lf 4228128799) (lf 1015813) (lf 4228128799) (lf 4228128799)) (lf 35737953542185) (lf 15906513101) (lf 59930565173323))) (node (node (node (lf 79790579942186610048679940) (lf 141304358756543) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 105563317338136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96114251522628260181950494) (lf 123709622509769)) (node (node (lf 3025491222364862709779) (lf 3178785) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053944579064430763) (lf 12483264570) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 105784551419033653416149022)) (node (node (lf 7969714099905612644488) (lf 3195245) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 17047617662) (lf 3557187619) (lf 3557187619)) (lf 128107668906181) (lf 59930162520101)) (node (node (lf 14966579351) (lf 12482723847) (lf 14966579351) (lf 14966579351)) (lf 105565532897432) (lf 4058707078566841499718) (lf 1941613))) (node (node (node (lf 1417361) (lf 70926889394241) (lf 1417361) (lf 1417361)) (node (lf 8486322024707362447494) (lf 109962437656616) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551833759) (lf 423388948615282714)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 12684992683) (lf 13422592072) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 1089553) (lf 120407060603027) (lf 120407060603027)) (lf 270246767524872212) (lf 58829979607107) (lf 468430992672604198)) (node (node (lf 106113677910169) (lf 15704342535) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 132505178595529) (lf 69826438324327)))) (node (node (node (node (lf 1597573) (lf 1153054011597586608) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 12885426193) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 1777813)) (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (node (lf 128104447385737) (lf 15704342580) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744801) (lf 12839366271999406604316)) (node (node (lf 118209782145171) (lf 3227973) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 16107913306) (lf 11879702699) (lf 11879702699)) (lf 7896134315035445444742) (lf 123710025179297)) (node (node (lf 10537361557) (lf 15033171973) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 5436448837) (lf 66527500509225))) (node (node (node (lf 1613957) (lf 68726725247036) (lf 1613957) (lf 1613957)) (node (lf 94569074278532) (lf 1966097) (lf 94569074278532) (lf 94569074278532)) (lf 69823350956087) (lf 122610110881991)) (node (node (lf 1450129) (lf 3178773) (lf 1450129) (lf 1450129)) (node (lf 96218878664867) (lf 12214829110) (lf 96218878664867) (lf 96218878664867)) (lf 1597507) (lf 53332690001999)) (node (node (lf 252219172996694024) (lf 3227987) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 106114751783081) (lf 17046683748) (lf 106114751783081) (lf 106114751783081)) (lf 468418346611163144) (lf 7181475939)) (node (node (lf 6375596059) (lf 139271) (lf 6375596059) (lf 6375596059)) (lf 66524279119913) (lf 8707854109071898132676) (lf 61030076801067))) (node (node (node (lf 6198790635083801870468) (lf 140754602934462) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 123155503644696) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117051) (lf 15101272217)) (node (node (lf 84672462880915) (lf 3293473) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703019) (lf 119859653066816) (lf 3288703019) (lf 3288703019)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 7969822190145161560200) (lf 3211631) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405331) (lf 8560262142083443769540) (lf 486445941139456068)) (node (node (lf 35736342749209) (lf 13422362631) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399019) (lf 13893198023) (lf 68726792478797))) (node (node (node (lf 1679493) (lf 141304358772929) (lf 1679493) (lf 1679493)) (node (lf 22542605918217) (lf 11275108392) (lf 22542605918217) (lf 22542605918217)) (lf 9371806279240076607646) (lf 122610379350219)) (node (node (lf 47830836387863) (lf 3260721) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906250925) (lf 13422755912) (lf 15906250925) (lf 15906250925)) (lf 56630151012419) (lf 9371954918371161194654)) (node (node (lf 120409073901723) (lf 11274616837) (lf 120409073901723) (lf 120409073901723)) (lf 34638307680295) (lf 120410416455883) (lf 15571148998)) (node (node (lf 123705863938201) (lf 983047) (lf 123705863938201) (lf 123705863938201)) (lf 103366643761306) (lf 132506252353741) (lf 69826438324271)))) (node (node (node (node (lf 1335443) (lf 9445818463007429755056) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 14362001425) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 1613973)) (node (node (lf 1695879) (lf 3178765) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 17046683700) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 123709890977997)) (node (node (lf 7896026202252887867526) (lf 3211591) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819226795) (lf 15033204832) (lf 12819226795) (lf 12819226795)) (lf 8486466157489704943750) (lf 123709890961617)) (node (node (lf 12684894365) (lf 15435874309) (lf 12684894365) (lf 12684894365)) (lf 31339772813353) (lf 7315497029) (lf 132506789159081))) (node (node (node (lf 319495) (lf 70927023726655) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 1015825) (lf 56627600613411) (lf 56627600613411)) (lf 34638576148511) (lf 122060287959238)) (node (node (lf 1812111379) (lf 3162391) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 117660227125306) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 69825498701855)) (node (node (lf 101715094462613) (lf 3195229) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 15436054630) (lf 132503030833321) (lf 132503030833321)) (lf 110514274869385) (lf 6913024067)) (node (node (lf 10805829787) (lf 10200743943) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 6376005711) (lf 486447590205374506))) (node (node (node (lf 368657) (lf 70927023841401) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 16107372568) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117039) (lf 1794139)) (node (node (lf 10182728842672787832836) (lf 3309861) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3288703013) (lf 128655746220096) (lf 3288703013) (lf 3288703013)) (lf 11953940561512599404548) (lf 123710025162911)) (node (node (lf 50031738707987) (lf 3342703) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834789) (lf 8560262142083443769480) (lf 486445941139210276)) (node (node (lf 53328528777241) (lf 14630469639) (lf 53328528777241) (lf 53328528777241)) (lf 279256166205636650) (lf 1712209) (lf 13429720636300764741676))) (node (node (node (lf 918828892453732484) (lf 141304291655872) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750325284) (lf 11275272232) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356228129) (lf 122060556427466)) (node (node (lf 47832447049751) (lf 3277113) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707709976289488486564) (lf 123159664394326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217785703672605851654) (lf 1843297)) (node (node (lf 1286173) (lf 12214255621) (lf 1286173) (lf 1286173)) (lf 279253966913945638) (lf 129207314784459) (lf 127558852591782)) (node (node (lf 8264866511433774596240) (lf 17046683655) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311931) (lf 8855446076609906933904) (lf 13503516619794991923246))))) (node (node (node (node (node (lf 286727) (lf 141303419347153) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 11275477032) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 6107586627)) (node (node (lf 385031) (lf 3219847) (lf 385031) (lf 385031)) (node (lf 128104447402149) (lf 12885426228) (lf 128104447402149) (lf 128104447402149)) (lf 4722659249834531618848) (lf 53332555817037)) (node (node (lf 100615582834835) (lf 3211583) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449485359) (lf 14362280022) (lf 7449485359) (lf 7449485359)) (lf 118211393167559) (lf 576514084926357536)) (node (node (lf 2214830101) (lf 12885991488) (lf 2214830101) (lf 2214830101)) (lf 105015777091751) (lf 981897982156300482) (lf 57731273498665))) (node (node (node (lf 73733) (lf 70926889492573) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 15033573472) (lf 55528894308389) (lf 55528894308389)) (lf 105565801250972) (lf 47834326425623)) (node (node (lf 1187857) (lf 3326221) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 15101304989)) (node (node (lf 13745439023113) (lf 3260747) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416622121) (lf 15033401440) (lf 35737416622121) (lf 35737416622121)) (lf 44535120453641) (lf 9445746397716005191888)) (node (node (lf 1302559) (lf 1966213) (lf 1302559) (lf 1302559)) (lf 66524816023607) (lf 15906480331) (lf 1925227))) (node (node (node (lf 1630343) (lf 70377267773502) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 10200973336) (lf 56628540137507) (lf 56628540137507)) (lf 69823216672799) (lf 15101272279)) (node (node (lf 5570224147) (lf 3195163) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 128655343566906) (lf 129205167022243) (lf 129205167022243)) (lf 6644392003) (lf 69825364451359)) (node (node (lf 119309428007061) (lf 3318163) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497320592) (lf 139653681234026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502125705) (lf 59930430972003)) (node (node (lf 12819095707) (lf 1105972) (lf 12819095707) (lf 12819095707)) (lf 101717107875993) (lf 6375989319) (lf 129758144315562))) (node (node (node (lf 630829) (lf 70927023611969) (lf 630829) (lf 630829)) (node (lf 6715398561535624495238) (lf 100066832859176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866543) (lf 51133398278171)) (node (node (lf 10537312403) (lf 3162411) (lf 10537312403) (lf 10537312403)) (node (lf 7315365933) (lf 117661166649416) (lf 7315365933) (lf 7315365933)) (lf 918844288368394372) (lf 122610245099679)) (node (node (lf 102815008792731) (lf 1089543) (lf 102815008792731) (lf 102815008792731)) (lf 270246767524986900) (lf 58829979623499) (lf 61029808136231)) (node (node (lf 87046201075363972919820304) (lf 1106020) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105016045559979) (lf 12396644407632502292496) (lf 131957302050988)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419314353) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3422871587) (lf 12215001142) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 1810649)) (node (node (lf 647215) (lf 3326211) (lf 647215) (lf 647215)) (node (lf 128105521160359) (lf 15033172020) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 68725718605853)) (node (node (lf 118209782161559) (lf 3350935) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243495) (lf 14630551642) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 6241361941) (lf 14362386518) (lf 6241361941) (lf 6241361941)) (lf 104465954168998) (lf 5167996997) (lf 66527500738633))) (node (node (node (lf 1122437) (lf 70377133670460) (lf 1122437) (lf 1122437)) (node (lf 88255274414894044026257412) (lf 15436226662) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823350956091) (lf 47834259308566)) (node (node (lf 663569) (lf 3260687) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 128655075131446) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595480224) (lf 53332690034767)) (node (node (lf 31338296188937) (lf 3211601) (lf 31338296188937) (lf 31338296188937)) (node (lf 97318524526761) (lf 1966180) (lf 97318524526761) (lf 97318524526761)) (lf 360328107062231048) (lf 9445746397715736690848)) (node (node (lf 6375612447) (lf 1089660) (lf 6375612447) (lf 6375612447)) (lf 35737953542169) (lf 14832738501) (lf 59930565173291))) (node (node (node (lf 79791760533807327459983364) (lf 17181958366) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952419553286) (lf 109961363914776) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 106115691405495) (lf 123709622509721)) (node (node (lf 10134659219) (lf 3211553) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 139650460008506) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624729795) (lf 105785658228184424664121374)) (node (node (lf 7969822190145161576596) (lf 3309933) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187603) (lf 1015928) (lf 3557187603) (lf 3557187603)) (lf 128106595131529) (lf 55531981545509)) (node (node (lf 14966841503) (lf 12483354682) (lf 14966841503) (lf 14966841503)) (lf 101717040758936) (lf 14027448523) (lf 68726792478821))) (node (node (node (lf 1679505) (lf 70926620958785) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 117659019165736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7084410014100092207262) (lf 423388948615217178)) (node (node (lf 30238247673875) (lf 3178801) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218155) (lf 126457259802696) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 140202699579551)) (node (node (lf 120409073885339) (lf 1187973) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 12175256455500821782594) (lf 495453140528185382)) (node (node (lf 123705863954585) (lf 15704580202) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637226) (lf 132506252353743) (lf 61030076833871)))) (node (node (node (node (lf 1204359) (lf 1085497268139327664) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 12886089792) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 1810629)) (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 1966132) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171377) (lf 12839492372788972978204)) (node (node (lf 118209782210711) (lf 3260741) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702695) (lf 14630715482) (lf 11879702695) (lf 11879702695)) (lf 8486430125394151096454) (lf 141302345490641)) (node (node (lf 12684861595) (lf 15033475168) (lf 12684861595) (lf 12684861595)) (lf 104465886920854) (lf 6241787981) (lf 132506789404873))) (node (node (node (lf 1105927) (lf 576529479028670524) (lf 1105927) (lf 1105927)) (node (lf 94569275629700) (lf 1966225) (lf 94569275629700) (lf 94569275629700)) (lf 69823350956079) (lf 122610110881943)) (node (node (lf 1712273) (lf 3195157) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 139650191573046) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 69825498701911)) (node (node (lf 252219172996677640) (lf 3277139) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 132503030849705) (lf 128658296356966) (lf 132503030849705) (lf 132503030849705)) (lf 468418346611146760) (lf 6778806339)) (node (node (lf 4228112407) (lf 1187847) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 1695823) (lf 495455339820105802))) (node (node (node (lf 7379382255801213173892) (lf 140754602934462) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 10201366552) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372719) (lf 14564270233)) (node (node (lf 1220629) (lf 3178789) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 123158187999296) (lf 3020251173) (lf 3020251173)) (lf 55530505150531) (lf 123710025195679)) (node (node (lf 1269787) (lf 3244399) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 7969930299079227113608) (lf 486445941139456036)) (node (node (lf 53328528793625) (lf 13422878792) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399003) (lf 14966972619) (lf 68726792478765))) (node (node (node (lf 1417373) (lf 141303419248833) (lf 1417373) (lf 1417373)) (node (lf 26940786663433) (lf 126455112319016) (lf 26940786663433) (lf 26940786663433)) (lf 1581121) (lf 122610379350171)) (node (node (lf 47832447000599) (lf 3309873) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992677) (lf 13422788680) (lf 12684992677) (lf 12684992677)) (lf 56630687883331) (lf 9371954918371161129118)) (node (node (lf 120409073868947) (lf 11275378728) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680279) (lf 129206509478091) (lf 15571148966)) (node (node (lf 123708011454621) (lf 1106040) (lf 123708011454621) (lf 123708011454621)) (lf 104466155389082) (lf 132506252353737) (lf 69826438291535)))) (node (node (node (node (lf 1597587) (lf 811091) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 14362484822) (lf 55528088969251) (lf 55528088969251)) (lf 864795044787617948) (lf 120960776175764)) (node (node (lf 1433759) (lf 3195149) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 102266795671606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728433) (lf 123709890977949)) (node (node (lf 7896026205551489900678) (lf 3227975) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 141302345474257)) (node (node (lf 14832378013) (lf 15436128358) (lf 14832378013) (lf 14832378013)) (lf 31339772813337) (lf 7315628109) (lf 131957033582792))) (node (node (node (lf 581639) (lf 70927023595583) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 1187964) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705591) (lf 122060287959190)) (node (node (lf 3422724115) (lf 3211543) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 119859250413626) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 52232909938767)) (node (node (lf 88520954929289) (lf 3244381) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607917) (lf 139653412798566) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013063) (lf 6913024035)) (node (node (lf 10805829783) (lf 10201653272) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 7449747535) (lf 495454789460115498))) (node (node (node (lf 630801) (lf 70927023841377) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 10201530392) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117023) (lf 52233044189267)) (node (node (lf 10182836931262867980292) (lf 3162407) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094042157) (lf 16107700288) (lf 4094042157) (lf 4094042157)) (lf 11953940561512800755716) (lf 140202833862863)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 29140480991253) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 53330676293661) (lf 14630838362) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636634) (lf 53331750412365) (lf 13429788191944845393964))) (node (node (node (lf 253969) (lf 141303352131776) (lf 253969) (lf 253969)) (node (lf 3837174991453258285064) (lf 11275305000) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 2398355985748246003744) (lf 122060556427418)) (node (node (lf 84022336846697872777953286) (lf 3178813) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1433647) (lf 14362116182) (lf 1433647) (lf 1433647)) (lf 98531217821735768159698950) (lf 53332690051153)) (node (node (lf 2214830107) (lf 12214902838) (lf 2214830107) (lf 2214830107)) (lf 279253966913945622) (lf 120410416439491) (lf 15503769766)) (node (node (lf 8265006124671624773776) (lf 17046757502) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504365) (lf 8855446076609772716176) (lf 13503584176538449985582))))) (node (node (node (node (node (lf 286739) (lf 141303419347121) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 426001) (lf 3422855203) (lf 3422855203)) (lf 35738221977645) (lf 6107586579)) (node (node (lf 647175) (lf 3227907) (lf 647175) (lf 647175)) (node (lf 101716705222823) (lf 13422362676) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421873) (lf 68725987057755)) (node (node (lf 118207768879251) (lf 3244351) (lf 118207768879251) (lf 118207768879251)) (node (lf 3154468903) (lf 14362312790) (lf 3154468903) (lf 3154468903)) (lf 127007486189767) (lf 4722803383716721328160)) (node (node (lf 4093911069) (lf 13422362629) (lf 4093911069) (lf 4093911069)) (lf 105015777091735) (lf 1053955576194228418) (lf 66527500755017))) (node (node (node (lf 172037) (lf 70926889492541) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 819217) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 52232641372183)) (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (node (lf 25841543503907) (lf 123157516910646) (lf 25841543503907) (lf 25841543503907)) (lf 7121298999747529801888) (lf 1008927827197264028)) (node (node (lf 18143619768329) (lf 3293515) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 139653010145376) (lf 35737416605737) (lf 35737416605737)) (lf 57729796874309) (lf 8302034753247350751392)) (node (node (lf 2214846491) (lf 983045) (lf 2214846491) (lf 2214846491)) (lf 66524279136297) (lf 14027432133) (lf 61030211084363))) (node (node (node (lf 1122313) (lf 576530578674532414) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (lf 96111964126363120197550110) (lf 14564384969)) (node (node (lf 3422773267) (lf 3244315) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 16107651130) (lf 837765199746654370) (lf 837765199746654370)) (lf 3615931174303144902723) (lf 69825364418639)) (node (node (lf 119307817394313) (lf 3342687) (lf 119307817394313) (lf 119307817394313)) (node (lf 3691421747) (lf 1966200) (lf 3691421747) (lf 3691421747)) (lf 128107132035269) (lf 57731139264549)) (node (node (lf 14966579355) (lf 12214255623) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 7449731143) (lf 129758144315562))) (node (node (node (lf 9887797121271134814212) (lf 70926889590881) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 102265856147496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866527) (lf 52232909905947)) (node (node (lf 10537345173) (lf 3195179) (lf 10537345173) (lf 10537345173)) (node (lf 11879686315) (lf 119860189937736) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 1106053) (lf 120407194837147) (lf 120407194837147)) (lf 252230719546621972) (lf 50033081278531) (lf 495453140528414790)) (node (node (lf 106113677910173) (lf 15435874311) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559963) (lf 114912858317001) (lf 130307833036972)))) (node (node (node (node (lf 1204357) (lf 141303419117745) (lf 1204357) (lf 1204357)) (node (lf 3615787041520735256611) (lf 12482723857) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311901) (lf 14832836757)) (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 819252) (lf 128104447402121) (lf 128104447402121)) (lf 106115691323553) (lf 68725987057741)) (node (node (lf 100615985488019) (lf 3178821) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (lf 127008023044291) (lf 123710025179345)) (node (node (lf 6241624093) (lf 14630469637) (lf 6241624093) (lf 6241624093)) (lf 104465954168982) (lf 6241755211) (lf 66527500738601))) (node (node (node (lf 1220741) (lf 70377133539388) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 15704342545) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 51682885550102)) (node (node (lf 1187977) (lf 3293455) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 16107618358) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933327044768) (lf 69825498701915)) (node (node (lf 252219172996694036) (lf 3342673) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 106114751783085) (lf 983140) (lf 106114751783085) (lf 106114751783085)) (lf 3837283095438648967176) (lf 9445746396616225063072)) (node (node (lf 2080595991) (lf 17046683653) (lf 2080595991) (lf 2080595991)) (lf 66524816023605) (lf 15906480325) (lf 59930564976683))) (node (node (node (lf 79791760605864921497911300) (lf 17181958334) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 117657945423896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405487) (lf 119311441666201)) (node (node (lf 10403094675) (lf 3244321) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 109964048269376) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 111063963566275) (lf 123710025195735)) (node (node (lf 7969822186296669536392) (lf 3342701) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959873587) (lf 17046683768) (lf 3959873587) (lf 3959873587)) (lf 128107668971721) (lf 59930430971941)) (node (node (lf 8191210140627843104918) (lf 12885426183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565532782744) (lf 14027448519) (lf 59930565189709))) (node (node (node (lf 1286277) (lf 141304358904033) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 414381199000682522)) (node (node (lf 47830433718291) (lf 3211569) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686309) (lf 128656283091016) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 9371954918371161194702)) (node (node (lf 102815008776339) (lf 10200743941) (lf 102815008776339) (lf 102815008776339)) (lf 34638441930791) (lf 12175328513094859710530) (lf 495452590436827174)) (node (node (lf 123708011454623) (lf 1966087) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637210) (lf 123709085556937) (lf 61030076833839)))) (node (node (node (node (lf 1335431) (lf 1153054011597390000) (lf 1335431) (lf 1335431)) (node (lf 93469629776035) (lf 13422362641) (lf 93469629776035) (lf 93469629776035)) (lf 95509714830349899919622172) (lf 14832672917)) (node (node (lf 1302663) (lf 3260681) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 983092) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171361) (lf 12839492374438441746460)) (node (node (lf 6715326495144419672198) (lf 3342661) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819243183) (lf 14630748250) (lf 12819243183) (lf 12819243183)) (lf 8486466154191170060422) (lf 123710025113761)) (node (node (lf 14832345243) (lf 819205) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 7315529805) (lf 132506789404841))) (node (node (node (lf 73735) (lf 2089087) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 983057) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 119311441649815)) (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 105565599039546) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 53332690001951)) (node (node (lf 88520954929301) (lf 3342675) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 16108011622) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614661) (lf 6778806307)) (node (node (lf 6375596055) (lf 1105937) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 5436465227) (lf 495455339820105770))) (node (node (node (lf 7379454313395251101828) (lf 17114579134) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 126454038577176) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 123709622395033)) (node (node (lf 29138736029715) (lf 3195173) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009387) (lf 12885721152) (lf 4094009387) (lf 4094009387)) (lf 55530505183301) (lf 123710025162959)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 3959840787) (lf 8560226109437932765320) (lf 468429893160960036)) (node (node (lf 53330676293663) (lf 14362001415) (lf 53330676293663) (lf 53330676293663)) (lf 33539064487963) (lf 14966972615) (lf 68726792429645))) (node (node (node (lf 1679517) (lf 141304291786976) (lf 1679517) (lf 1679517)) (node (lf 57727649128487) (lf 128654135607336) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260913) (lf 121510733373595)) (node (node (lf 30238650327059) (lf 3309875) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906218149) (lf 139651399532616) (lf 15906218149) (lf 15906218149)) (lf 56630687948871) (lf 9371954918370892693662)) (node (node (lf 837756402579759250) (lf 425989) (lf 837756402579759250) (lf 837756402579759250)) (lf 30239992635415) (lf 120410282221763) (lf 127558852591782)) (node (node (lf 123708011454617) (lf 1015815) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 8265082710607389065360) (lf 69826438291503)))) (node (node (node (node (lf 1597603) (lf 811059) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 14630469649) (lf 55528894275619) (lf 55528894275619)) (lf 105565801365676) (lf 1761367)) (node (node (lf 1695903) (lf 3244301) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 105565330604086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 14832853197)) (node (node (lf 7896026205551422750854) (lf 3342663) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855780697969082534) (lf 128657893703776) (lf 855780697969082534) (lf 855780697969082534)) (lf 44535120453701) (lf 123709890896033)) (node (node (lf 12684861589) (lf 15704342533) (lf 12684861589) (lf 12684861589)) (lf 66524279136309) (lf 14027432139) (lf 131957033582760))) (node (node (node (lf 1122439) (lf 69826438225983) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 17046683665) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 118761685827734)) (node (node (lf 5570207763) (lf 3227927) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 123157785346106) (lf 102816082649251) (lf 102816082649251)) (lf 5570617411) (lf 69825364451415)) (node (node (lf 101715631349911) (lf 3277149) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607913) (lf 16108044394) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 7181459523)) (node (node (lf 12819112095) (lf 11274616839) (lf 12819112095) (lf 12819112095)) (lf 94300641436780481776779288) (lf 5302214727) (lf 130307900137643))) (node (node (node (lf 237573) (lf 70927023841345) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 10201563160) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 52233044189259)) (node (node (lf 10182836931263069331460) (lf 3211559) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7315267629) (lf 12885884992) (lf 7315267629) (lf 7315267629)) (lf 13490495683) (lf 140202833862815)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538930286629) (lf 1663051) (lf 57731273482279)) (node (node (lf 53330676293657) (lf 15033171975) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205571098) (lf 53331750412361) (lf 132507057873101))) (node (node (node (lf 385041) (lf 3162371) (lf 385041) (lf 385041)) (node (lf 3837174995301750325256) (lf 139649252048936) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4722659250934311747632) (lf 120960977551514)) (node (node (lf 84023517438318590189256710) (lf 3277117) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719403) (lf 126458199326806) (lf 3288719403) (lf 3288719403)) (lf 113812943986883) (lf 53332690051105)) (node (node (lf 1946378261) (lf 12482723845) (lf 1946378261) (lf 1946378261)) (lf 252231819058266134) (lf 129206509461699) (lf 1908841)) (node (node (lf 8265006124671624741008) (lf 10200743953) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 33539064504349) (lf 6107619411) (lf 13503584176538181550126))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29043698a210bfe31fc315889b01de2de64408b78992b02cc058885b173e21144168a15084e324e1fb84ac992313c43144c8f99162832637c77f016631ba646cc891411322e22c84ae991302cc0588c87142a20ac419885b07ee100452084ad08a62842643c40b190b21a44174c6f98de28d2641c843108a172435d8c81811e1fec457894512b131fe345868d00cd10864af8920883f108403a841e98fb0f0463dc25b054131e612f877498ef0f041c64c758a221dca639c50f0ee531be035806d016a1f9c40d4c6b8762319e024813498cb3194576879114e931963c1878514d5318e31e853d0c8531860de81c90959317e2e6881898bb116c42a4c5b8bd6206262cc45910a12f7e1e381f702a12f264d38bc912e631645ef4c578cae1cb2620c5070ee530f6324863e97e31b5c3924bed8f2a1dd25ebc23704f92f264d380eb1792261c5eb898b17da0e5c6304bed92ee2fb44bd8bc112de0f144d38bc9130e2f5c4c580eb18b92f5e5e0896f0c92269c4bb8bc9130e03ac01580250c7e139c5eb839f12f6318c2984bd798ce139c4d38bc9130e03ac5f68c5f17e12f265e0896f0caa2f044b7805101d625dc61e81510052009c5e48c5b03ee31025e4cbd701d625dc61e8bc112de01440a780e3134e05440cc8bc9130631ac1cf897b18ca137c62b855898cb258c0118c6498af25dc61e8c57178225bc02880eb02a2053c0cc8bc9130607ac6378be298d703ac6394c57978225bc075805112ee30f40a780e3134e258c011877f18ea0e7c4bd8c570ab2137c632cc650041315e4bb89a7178225bc02880eb187a05440a7819918d62f244c181eb0efe31bc62b899a98eb2f044b7805101d625dc61e8151029e06646358bc9130631ce5f6897b184e31c65e2897e98d71dfc5e0896f01d601444bb8c3d02a2269c0f68c57133631ac637c96912c6141c0518c6d84b21dd25e4c9a7075e11d44b481fd17da027c5e4897a987b2f0461e896e98d7156c2fa89a298d30e7c5f64c67978225bc4bb8c3d8052009c1cb83c518793196129839098c7269c3bf8787184a266a62fc78718bd31864bb839f176a2fc65f8897a98bf00ac012853098bb2ed45f84c5b872e269c5e0896f01d605440fb8983075e25da62cc3b312ed2f7e62c897717da25ec0758029004e0dac5e2897f184e2f7c4c14bc981d62f2262cc97717da25ec5e0896f0052009c1e18c419882260a62bc781132d31563cb881498a7139c3be4c51846e0dea627c43d184131364cf87cd132d2ed601580250f0e2ed2625c4331085312611b8390988f1ad46184bc9978a25fc5e4838e9887102c5e84c31886621125f1cc3113352f064d38bc1076a25da484c08f088e22b44ab890897832f0407a897b134e03ac621898312ee2f144bf8c27089a0f041ca8973046e2f8c3c78996988b13c43b34c438052009c4bb8c4186d62f7e20589aa978303ac4d3898b12ee31044bd8bdf13060ed45e2897f184e11341e0839512e608dc5e08be297bf0ed40148027004a0dac09a847917bd31064d383b517d92f063c487931781303e2dd8c0e9287257c4a14bc19782266a458c947111f023c44788b0987f10041ee4c3d97d625ea61dc4c90a2930e63fa8840986f139c3214c3582ea0fd2619c6a9108930c65ea8996985f1cc44114c2d8e621d9a615c4f118531cc43b54c27889a0e3a612c25b0ee9308e23183ee98431ad44224c1f8dd6213260ec5090ee5306e3fb884298330e5c1c74c17846e0e5260ac28b0951304e18e80a29823218435c8709181f16f44204c0d8d9e18f2605c5090c8130261fb83ee8edf1fac3b748c392be230a603c027004a04d2602c8450b92210a601c6d910a123164b088c498032104188844697ff216c4224bfd8c52171c4204bfb8d7e21125fcc33f095d2fde1fd882e97eb1b845f9c5810d012fc64cd8bef84b60e425f6c029004e2fae1a3836697d321845f3c6af10892f9632286d90c792f8e014802504f92f86372864297bf077c4c986450c7a1aa436c89af10c621125eec6450c792f6e34c867c97b32f0c4bb4bd58e622f525ebc79b13452f5601580290ead2f4e371864297a31a1c4174bcf89de1d9a5e6c42707292f2e431884291c325744704bc992d2258c230845f01452f1e3ca877a978b0d245e1c029004e0d9a5e0c987177f14245d84bbd89ee18a42e48766977714243bc4bb9915624764ae891c976f1ce44114bb589e214c25d9c5ff0d7a13dc3144bb18c8e18fa5d7c02b004a14c42dc8534975b0d24200836297570d1c1cd836697531cc43aa4ba7858a1f225d2c85b10852e8e39987cd0f692e863e68b9f8816217c4164b9d8e661ef25cdc5a505da01ea5ccc5a50cfd2e5e26884ce972b03ec07c8b93848a091c5b3cb6700192e460b283ee971f119c3768856971b05d433e4b8b89ce17625c4c0f506f92e1e120837a970b11941fa4b838f861f2417c85a500f52e0618e821696ff086410b4b7d91522dee0338885910a22725bcc87f00192dde006806710fe257c44d4b758b022dce373867a96e310f44214b6f881620b25b6c5d70c721bda5b5c5090c752da62be84ce96cf023c441896111512d96454808e96c703540694b6189961f025afc3c502a12d7612d877896b70ebc54f4b5996ae2a7c1d78a8096af0e7c1d28a8496ab2d1c5968781166d2d4e0bb800f00f5) (ReplayFast.packedGroup 6 0x21326b0cd611469364e42b884d08a621f26b0cd59148228f451c8c8d016202bc3418857109a109c4388a1517ee28442318a0d0c3218341d28a0908160d1c1b2848106fa048c6b04d599ab2364c34c8a249b2b1e546af4d93947a28e442d8a29190602944b486830d6a20bc41587030e0a33ac610818705ca1f343eb8c0f0622226e03387fb113625464af89509b231e5451a4d8f811e03f44568957118136361a483629b17118c1ca4d898f9a20aa6bcc2370ed5350e05a80af09ce13c46a14c83990628e2664c7310f0a3462641cc83143932f63238b6a990728f43418cbd1482216c41783f710561f2c6648c831ab235ec43d8a091946284422683ef145219dc685c7cd1a15332665e8a41147a216c51a80b501661a0c6644c83997a290451e8a350d06320c42d80b501663326664882a9a5702d40598cc98f96205a641ca0d147a34ac6648cbd1482216c6ac8699144a1a0c415882f07ee320c6bc8a1099071d744da80a5087a0d3c5b8837b061e320c3e68a289af31f2c6ac8c8d14521f3451887c10c1a19dc50483ef0c7a0d1c6b8c4271a8133265068cbd148228f442d8a35191a1a0c5168cc90866285443a8a251af220ac4178a2905ca0fdc506843d142210cc50a8443088a109c42d89b5014a25a439887d71ae21fd441f808f1152258444e80671b0f061c3824d71816602c42538a0d0ed21d9c12084e7140a190c1e38d709b0b1ce43f58d12999333240758c8d1b07183431e4cc9941a34ac664837c9b030d1c1cf837c9aff109c4214d7d81d6190a65eca3d1af628944338cbc9af71a646ac4d21803a03446784cbd991a28d451e868310ae21342138871142a2fdc6908a1108c61834506863d141203ac65e4d798f0228a26bbc01d0a1e045c3214d75846e31da6b9c3c7094d35c604889b9022e03441f74d6f83be1c2a69fcd3f06cd35b611283669ad721844204d69816a02bc4dc80950ab6157426f851a9acf350431e4d6590ea285451c8d63875e28226b0c0eb029628026afc0b5016635763e588149ab3323405a860d016201a403686a70e5a28f43418a0910b235626adc2550ee934266958d09141935666538c989a0b109c2168d049aaf17fc6484d55885a210a6a9c7330ea935461bc876c9a9f0df45ca837a915722ac0474d4d8efe20626a5c4f10c5935263a088229a8f077c4368704993f0ef464f8a049a8b00740ba8cf09a87155450c4d4181d60df2646cc8d146934fe1128a049a7b03ac3174d1f8bfe33f2646cd1f0d0632344388a39147a28546438a089a73118c4274c8d8d06347c6468d39142a28f44178d3b88162822418c7cb106134e651e80b50166282469c8453102e28443e58401106534e651e80b3016232942564c8d947a1a0c42c8a39191a28d269bca0d1a6b11644274c8d816a02cc40b87cb191934ce3ca8a2d0e6228a268fcd1f012a024437b86990df134c63988cce9a5f109c696c3f7094d34ae1cf8a089a53109c4224d278f9620aa68fca351a3e28f451c8a4110b61aa434180b5016602540488a09108a20bc4158c87084e0fdc20087cb142a284440b887507de19d437a4d258e721d9a691c34706c5348605880af072e0e941dd8a0d1402043432481509a3f01a403686d90dc61a9a68ec10d1879346e1128ba89a3308943ab4d17902e34563e5875297732ee40474d1384821da2688c3471045343e11283629a1b04341e181509a1302c40578397076a3422685c7c1146134265008d07821a0542682c3ef1421340e0ef87049a03102c67fc22506d533f607a862a99f70544075862a99f31b4c3954c4790ca311a67bc1d50e11327e05980af072e0ea464f4cf584c21df2679c2610ef133c62c3868097cf10b45f34cef816602bc3bf878f05462812676c7eb0ecd33ae35a884099d30d3c1be4ce789e21daa672c0b3015e096c14c4ce38fd61da2670c3c10531337e26b875299bb134c274853099b718045bc4cd98f9a20ca66bc0f519ab10a41be4cd390d233463e6882c999f09043b54ccd869e208a665c39706fe33261a38a08998f076406c812e910725844414cc583ba2df65be808e998703d43164cc185c20b6c2424cbf81ea0dfa65ec34706f932ee3de87b70b2215b2625c7eb189532e60eb84310905323e05980b1075e0e7c6478a14996f03641b24cb583be1c22659c3f9090132c61d78caf86920fe41b14cad943232ae3cd8a3499531e5c51a4c6f9136019a490c3c7140922065188969016602bc052809300d628f46378a25147228a450488670e661f34415882d0d0e1a3c34883f70822102c2008067142a284444d8881114e248465483ed054a0b243dd87b7042a084c2e1856d096e1d4c3bf878f053a2812654c867136a0294213845314822e9442287f30fe21aec0474ca7881620ba652c3f7105d328e200882e9943114c2564c9f8542096c5064c6f98de191450e4c9d9482326e4378a3498df31bc3bf80b5016601b403587e71913205451a4c6f98de194450c4c6f98de21645188a3d191228a264cca15192f21d451a4c95884e0fb2644c9b512d2029439987cd0ea61d54415882d09ae134c170818f00ce226c5048c7f9102087c1ad887f1046180c0064c6f947231bc30680b501621cac3548a31147a26d44b480a50c8a194c3288a29143a28245008a190e661f343a987551912134c10f8227192a)) (q (ReplayFast.packedGroup 6 0xbb43e449d183be0edc24249cd84462ea24e4c3471cb9271642e8cea8043269401049c1931a27224dec985138926e64be89c0936f26b44de4991932a26e24b3c9a9136d258e4d8896292c326844b0495f9312257a4aec97912b9255e4b88956929726744a54949933225224a2c975128924ee4c0893a926f264449b40a392da028a49ac96d126924ce4b58932807f00b401f403592ca00d2486c0231219084e018821280af00b402b4053805a014a02ac02d00a90136053804c8097029c025404f814e013a026c0370099012e01b804a809f00dc02740a392ce028a00cc0190145005e00b80a2802b0054051402193e200824e4c9d9004127164e880209383272401049bd93f200824dcc9e1004126de4fa802092c727f4010496193da00824afc9d5004125764e2802092af26f4010494b93d200824a4c9e5004125164e0802092772734010493793ba008249ac9b9004124ce4db8020813302640104097812e0082022c0450041010e0218020807f00fc0104035806a0082486c9630041026e04d8020808301040104067921a019a006c90d001922664868898811f2514047488b928a222a493c945124d234e4a288d29143255c450488d92ae2232444c957111124964ab8924922b255c48a48f392ae23ca44bc957112d1d0e4ae8742914b2574452488792ba221a46cc95d11b122fe4ae88be916f257445b489592ba2252498c9611295248e4b0893a9207258449148e792c2239a46bc96111ad22d64b088b4915f257c45748f792be240a472c95f11c923764af88dc9177257c45d474392921d0a304c9350c1122be4988608915b24dc30448a5926618221acc8f706b1023e457808e914322b40474067914a019a44fc89f00cd22364508066801b2234006488b91160032444c8890019221e443800c972b00e45ca4b9380762e4a6ddc0451b7535de00c8d7690ff00a443f4db58e6236d2663c3ad198d312e4318c4a8edf1ce43b74db3878636ca68dc7851a3531764388c5c991f0e5c64740ff807203fa195c0ab06550ca6055832883c302a40f041e5815207920f1c0a903c5036e01380da81bb009c06e422d805208b2114c029045108ae014822a820300e408040fd807203f2125c03b0495092601d8248849b00ec126424f8076093a27cc03d09f113f601e84fc89f700f427d44d98056136226dc02b09b50136012804c8097009402540df804e037a2f2c0ad0bc9178e05685e2809f009402744dd80561372109c2e9042536be05a8dae9877011461d45fb816a17ea28dc0450a35144e02285128a2f011428b4519808a146228ac0450a29015e01f80568bfb02d42fe45f7816a17da2fcc0b50bf103a601780e8868702cc1a1434181660d020fcc0b103f107fe05881fe80a700fc0294055807e01520fdc0b103f52db60e58b6c822f010408b41198082046208ec0410239046e020811a84d7010c13542658086099208fc041023d0d160598344846b00c411a41fd816207f2134c04304d109b6021826c84cf010c13344e580661392119c031046508c601882309ac302c46ef48d58b42358243fc7310e761cf4006822b10fe257c46a4e5d903e0d4411487549cb7077c1d684809cb301e42124e5780a2054272ac5810cf5394e288877c9ca313c470d4e4f83e212c2726c5810f8138362c08e0c9c9701442ad4e498b021762723c39d1711391602881529c5305cc1f748a98b9e1dca44ece2d0fe2023c4548961113a38a43ea87d300cd390e15a831e9c83071c1f74e3f8be61caa71ec0d7025d38ee3ef87e100f538e60c6882e914f229c0474e378aea1f0271ac2ed059138ce2788dd29a4b13c46924e3185c60d8a717c5330a6a12d426d4e2d8d2238ae209882e9c5320b4415841308221a3c0334e2786220c3c1bd4e25888a388e35d88449c43036420983649c3f06341b24e1d90420dfa451c067128a228a70dc6bf1c3317fc3144e17902616ac40c4e15868e03d41ce837e9c2712fc3b34e1183ea12b2707c6cf0c75220e441800c9c1b1a0c33d4e0b89ce21043548642910b019c44288ee9c131cc43b38823097e13e2703c06709b2227c489c95d12253816181830106f5380e16183ec9c030fdc1f64dff87ee03541b2491192c224426fdc83f1bf537f6273862e9bf718bc27387768427084c1194df980a205226fbc21507d937d638c84a69be7091439e87689be317bc3934def8fd621026f6c6af1ad537ae16283ec9bd31aa44204de784320d8a6f2c6a90c75378e26887569bc31b8c42b4ddf837606440fd4ddd83de05cc0e74dd39ba61d9a6edc5db0aa937661fb882c9baf1a1c4154dd58afe133a6e9c81d0c592e0e43a85f510311f961fa83ed032a2e0a3f1c7e300f21f926e8c08f114e23b248cc95f1231373e3aa875b0e6a13626e6c25b0719372e12d8c769b930d3c21e83dc9b8f10b454f4dc584c20e526e1c4f10c5d370607a862e9b0f1a446c3882e9b7f11146dec6c9108936ee28985cf102936e635987090b7218a26dbc49909120e326dac7810ed536ce22b8109071d36c656283fb15b536be2d585f69b5b21ac6534dab869e36a6214837a9827010c6094da788ca213a6d2c3351031368e1a48347153936862358d9f8dda21426cec9f50145366e0e486429b331cc43998b34914f257c4534d618996161a6accc8d1ab229046b08d9790b2) (ReplayFast.packedGroup 6 0x2d927b7c5090ef93db639b8735110526b64d68b249ed703040804f698e0214d27b3c215058d3d961fc8e5a9ec72b8c2148ab49ec33d7c13086430dc23d527afc2610a223d527aec0a701560a027adc1550cf93d66182830f04f53d5e1858b7c897712ec4114ee386fa389c77180fe9e9f303c381451f8a3e1c22781c2bb0f853bb61fc8e8183ae1202479c15f119223cc19449ad86923bb432d89f7147626ac53e8b51169a0ecc0be8b31044a1e3c7a483ff07fa26b435486bb0d721ad45838f4f107e3cec59d8cbd15ea14bc52f8f270c92359c559452f8f1e3acc024830504fa2d9411b8b7b0efa135c2f084e70a5d26b65a683b3166208941a4878f06ce3d241fe83ff07ee2d440be8ae1147a26ac4d68a3b13ee3c0c42288411d06109c220843f15663cf459d8c810b6a303c2e38f571d022c1c34a862f03a2048c25583c314bd3a0665e8f2715ea3a0452f4f5796da08dc130826304f60c847aa81c109593d5600c801500852db61ca8b6d0ef93d4e024827e9ea31edc2c887bc9e9f1e3c5838a3b13ee210c5b8843f1566229c44788ed123e3c9c1958a5f1d662bd47048cbd16753d3611b827a9e97012429a417d876628ec4fb842d108621142e486bb02f93cee11287311a361fdc79d4f058e661fcc782417d869210b41fc817c9e9308946c64f47844a1d6a34ac9ab14761c14384859500ce250434a417d86ca0f7423f8e5b090202ec0be832501b622dc4554f458baa23527a1c73b0e7a2d9a7a0c5091d493cfe1d98f1186923c4279bc68516f53cce086814c9ddb2c947768a989e5b181c4434ef1885a2112776cb511dda3ccc53e8b4d16623cdc11283b306921e3c1b183fd07fe0d9c06a8bc513ba21144208427088210fc1ea8b1713ee28ec5a18ae11de23cb440e866b0ce21a142e18b7c9e5b1d543ab87cb09a21f0430e855f1e593cf611287311a3630e479dc75716ca166c5bd4ef1947627dc1d9834906c60fdc5e286490c8e297c57a80491d660c8425681d118221c243828b65114e17847784f398fba019c4a74f378d5e2c5a27ec4b509f93cce7998a7c9e6b0aac1074f3396a22c5c59886af1e661e3c5a64f33935628ec4fb8b4d1e07089439983b30eaa3c0c6c64f319456279c5be4f2f8f262baa796c6830cd93cae0248f2983be04ca793c6491e4b043431e4f238e7e3c8630288229e3f07843854f1d847e08ec5b34f1b8bb6205a78cc6851e2f17843814f1587863c4e086838e9e230ff4787c22106c53bc645a86890e022dec09982211de13c36140827f0406093a785c6070c0a05645b34f098ade10846374f078bb61c0a777c4f115e11ec62ef8b7c8e8710f41be44c187662f14422842d087e1104420881d0c5218ac774803d09821d842e38eef1156086c3d887429dff173c2fb4eed9dfe2cc23d8c8870f623bb277fcecf162e2c9454c89ab160e29f45a885ff044a277477f4f058eaa2d943e78b7a9e07211442087f10f9e1f441ff8f01888210fc5be4eff8c5218ac77788449113036c44488b89dfb22141954efb8f96346a77cc77f0ea93bde075838e9deb056c5bb4ef3916e227a777c1b51dd200f421f88410b8e228445388b911a23bc4335870502ae3bba778c3490d121a1463783fd06d2363405c83b101b53bbe1ea81e107623632776c0c10ce13bae4ac87fa977300f421f88410b8e2ee427d4ee9815a02a43844a219442006400a8017126d3b9e1a488229db33b640ae4ee5835203040be815c8b7f1cc439b85be9dc722fc4554ee183c2223446845bf807a16fc76fc4fb001a247a76eca8b0d562a2276dc8cb03c13b664628b649daf17fc3154ed59daa0ee41d78a629dab29a41d98a849da73b4c1d383b315013b4e531839f14c927761fc89dc9d9f3b3c7688b0b0d7e2bea768c6af0d6a2be2767cb2716121aac58c4ecd869e0dea765c2b70f893b26591868716293b1e37586ed00313b162e885d70ab53b0e21483fb08fd3b0616287e49d7f2b1456d8ebd88520f7275dc967137a252466989609d733ae453283bd148d3ae61d483a714853ade55687cd15513ad60e381789d670ef402482809d632ccc3c78a7e9d5f07040fd4ead84be1df2755c2c51c761f0a754ce3b0f813a9e05085d50f9227541634ea58f2a1dca751c5d70baa133a750c045008218fa74fc1cb023917ee2e885fa9d3b077c3834e9b8bae146a671c73919c53a2e58f86871621371e6e38e8a9d3310b421e8a9e9b8f21147418dc69d273a4c74bcb450f9a2cca74ac1c702ed3a4e5a28e8716653a4604a80910ded3a3e6cc8e8d8f9a1d4a745cab718622a72744c96112923a1e39987529d0b2cfc3e68b2c9d0710f44224e81809214ca698cb3314fe2cf46988ab48de7027437b46ef8de6027c3774e7f8136025c37b4e7d90021f0273dc1cb023139e627185549cef137c2aa4e758396047a739c0af00ad39c67388a650746290a738c3b70742291a737cb1b0d0e2c32736c01b06320b1c03580149cd72aa44f28a809cd3294407a8aa493c3323434f89e09ccf044c1c74e6585ce1f0a731c9370d0e2642730c4cb09c227b272fc7750efa150c3d14e5d805e00cc30e4ddf808a010c3be49fd8e6227e612089f590461dac4f8c62506fd27b63e089d50fd127a610a838c93cb08945d649e18ce61a844ea807a93bb0d241d58d0e93b3160c26749d58f82))) (q (q (ReplayFast.packedGroup 6 0x5f635a86b90d761aa46b383b5178a32dc4fb8a3b14fa2c1c79f817d1086382459d8cbd15ea2cc4112852e9c1329f451d89f70d721aec3c48f3b166105f653e8f3f02fa28ec4fb86b90d7610fc04788f5065638243c98eb3200708945984e0994761aec35c89f7087e22ac48e883f0d6a2c1c53e86a906922bd465e8b3b0f12382459844fd809214cc27e8534a00309047664fff81b60d9a7fdc3491ff5359e35a86a9069229f452f8b0707663c9c3248d6715653ff6112878f1e093fee1ff8e1e9ff316745bd4ff787f20f727fac21b06cd32de1a483ff196d3fce02585329f3f0a943e14f7d815a02a438549ad935a3e7c54d8f7d151a2a2c3578687140e270c4bb882f080a3f9a7f8c403105a0b641ed4fef888210fc5b24fed8bbe13b42994fe9981e171c2994fdf8fb227323a1c34f0e853f6622a8fcc9efb3e7c54b89ad07a22a6c50389c312ee2a347be8fd91d0621146c38a81088210fc2168a851fce1a0c3478fdf153621044228427151a16d46088c390b8e1fc40e88a9115262a547f483f7105a1f2c3e182eb0846065433e8fed0dee02740e58dc5058d3fb63728fcd04c62db27f4ca0912f212b419b833d1f9a3fa4544862f01d6371416387c30f9238ec2c18167012e3fae07281a29fd31b9408a867b0cfa37142c18171012d3f9e422843f088220bc41587031e9e100c7f2c59716f93f66531865b140e270c4bb86a90d761ae435a8a891fb21a3c3488fe310863f945b288c516f6100c41682d907b60f7c1ab815e9fcb0ef43fb8fe515221e4c65e8a869fc7281c4e18977087e3f7e7f18b649fb31ad454486b90d761aa453183bd140e270c4bb882f1056100c2028fdb1fbe210c7ec8fe5860a1fdc1878a9104fe32f40248a869fbf1ae435d8a07138625dc21f8fd996ca2dec3eb8a8e9efb291454b8a07138625dc5468fd90d1e1a447ef8845088210fc2168f7d1fc72dec7f0c403105a1f645474fdf8d521ad454486491e4e2a04769834f1acf10f46b34fdd81d618f27ecca97140e270c4bb8a8d105e20ac5fb8403080a3f644228441087e3c7a7edc78f151d3f665228a07138625dc35486bb0d6a2a247938a811da60d3c5b88e271e3d3f5e2cf85f69fa70fec0ef84809f9b282400a8019002e257278fcf4f114e3e5c46585971e3d3e7e7cf89ad1fa63f341d989ad1f3e3f567648ca29f9b3e7c4d68fcd1fa729c47e8cfc514dd3f364d68fcd1f693f3e1ee866110893f367cf8fcb13593b6e7748f4f0e0a229c0c28eda9f973f147e4c4011e922c324d9c56f1252019c4d9800c9f8b1a1c6514f9f9f3e29fc7e283b3169d3f1e0d780c102bd3f167cf89ad1f7a29fa7e1c1b5035604ca296c5df09da14b27e0c1b90d662d927dfc7310f0a1d5a7dec4011e922cca7cfc9ad1f3e29c47da83b316453eee1a48401194620b42ce8f111c423ede349888d127d3ed62008f4916353ece2ce869312823c440334f9f935a3e7c7d98fb51f6e21127dcc01712893ede53d8fa79da60ed47d38a429f6b211435c86bb1c5a26fc4b98a031eaf1004651882d0d1e0d246c683db10860b8c7ab4fb3980e0e6c1d983b11f0a21127ccc0bb01b53e1e00b89669f0b2ac47cc8a5c980f301c32d8f851f0e3ec64d38faf98d225ea603c65b1f0a211465186a90d6a1bfc7c38c0713163c9c4b74ef39de6036a7c3c3490802328c71683dd108a1a3c35d8f869f3f26b47cf8faf14f53c5e3478f169f5f196c71e83b5087a10b47d6c43f08821004651882d0d1e38b45328a431f4e26fc4b98a031efa2dec3ec8a729f57171c7d4c62f0c52031407e4fa78d521ad47938a6c9c7b26fc4b98a03085a10fc220834908023e9c6518e2d105a36341b2868f05c6035c71e888d18de228c42088c911ca253444e815f0fb60f8410f82ae9f4f26fc4b98a030802328c716882d1b1a1a3c1718f969f4b02e4301862a9f2f2dec7cb8b649f47001c06d4fa18fd62ce27cfc9ad1f063e461d983b11f213e764668b6503c23e6e2ef87089f2310f45588a5d1f3228dc4f989a7085a10fc22084011b0e3df4651882d0d1e3e445bd4f998d521ad47938b049f2f1ae47a78c0f0d1e3b843844f6b804e00945e081309c7b10fc21e844106921ae435a86ff11422d9460388c911822dec16c83e102be3dac71e4f95821a053a7c9cc0f0e0d3e0e7c18f8588023d245134f8386922f0c7c18ca30d1e10044168e2d087e110432d83491f0a00e400280371e223e1c09988a307c21bfc47588410f520aba7c2c65b1f093e463ec8b2e9f0b328c3478e2d087e11041a484011b1a3c447c3821b16f6228c1f08b6511d61ae4157889d10813e0e2008f851f063d2452a4f89885a10fc2208f889f0b0d2435a8f9117863e127c8c03d007218ba7c2cca30d1e38b47c24f8f9b1a3c447c6c21b16ed3e1635a842d087e11047c24f8b8c0603043154f8388023e0c7a48afc9f133c445bd8b650d723df27c1c42d087a109c7c48f83139e3c544e34f8993063c544bd4f8786923c441b2888d017623240af4f83887a10047c18441087e10b47168ca30d1e3dfc7c2cf7d1e222dea7c1cf4915513e06003800b0c113df64668f7d16c93dfe3548f269efb303c0f087089ef706ac38247b38f660aba5fec6c717f93de62e386289eef1b1c61c4f758fae2dda7a7c6b91e9d26b64d68a989ee71ccc5494f719206) (ReplayFast.packedGroup 6 0xd9a829cffd1661414630e84d116621e3c3ab504f8d322c5a826d04314f1412e1ed9049840a0b541575047841208aa822c3db0f52210a7d9cca3080220b42ce83b31ff63c043618fb2a087410c5a44f3383ee3cca821c401168e0ecc7a48b2ca0831a2c3468f00a07f056c0ab80da9e670f0c799501f8bfe328c3148841031a1a2c27884ed203d40f60fb8728a07714e426484e4916322c436550399eda208a81bc4cd0ba6144a81ac6db0dae3d52819c0370076278c112827ca0633d741128a26a05b07dc1e184aa991b40b405880b5191a1cba817c1f70c9a3432816c0b1016a1cb2815c03d007218b2814c8910099409e2c98f00a04b0a04810c27d06020caa80dc067125d40661d983ab15bd404e56c8cbd15a12dae3258b6a9fc33bc45424fdb89e23f663b3881d0c513bf63488405105d2f5e489889e935b361c78b8c6e845b40647e58a9b140e270c4bb8a8d14c626b454b887b10ee11d45eb8fdb0d521aec35c86b515123bf454388431fb22a04769834f06fa3b347138ff101d608e45b288a711da406c31e864309ce08b43248a44845b235c3c980491d6603b4298822d09a6220a7ecc6b515121ae435d86a908ea281c4e18fd90fd61fdc5b288a7126223b480d8fe11e4e29127f0c793077a0124759827f0eca14c429985930dfa20bc41584030ea21f6a7ecc36d08ea281c4e18a911fc23f645224fe18f260ef40248fe1060a0c3c13f4fe1914e22ac47688e120363c3277eca9714c6210c77e8a811da63b341208cbd15213bf677e8a910fd62a4c323863b0c7a14042828113022a25747e6825d066e1154160831e9fb721145ebc475152e281c4e18977151a298c220843d087e2a045eb86a90d721ad441f8fef114e22ac54488d711da23847ed9013148a0ef47f08a870092406c7598f0d04fe40448108731045a100c811c2e310594086024876709ce13ac3218f1d01d60d5c09880bf1045406e19582df1fc7100c4164fe19fb63bf454886470c76139c3b38731151d3bf63ca8efc9fb7298c3bf87930f122a1c5488efd8a1231cc6798643022625725ebc43f088211d454b8a07138625dc5468a6317ae361c78b8efd1b0e3c5c4208441200a3f8a5ebca631fb6210421f844108ea2a5c50389c312ee2a345eb83bd1b0e3f9c3478efd9fc23e5a5ebca87087a2a0421f8441084e11d454b8a0713862a3477e8a4507862f5c3fa88a71156224447688bf009a406c13f827d05b60caa80dca45150208dc3b28393021a3ea45444bd7948a2a1c21e8a81087e110423a8a07138625dc5488bd7114e22ac44888ed11c20134786832b00c2019480f4bd78f2a28244bc85b50eea09845eb4efd940e270c4bb8d871fce1a3c77e87f51fc23c0277ec977140e270c6c38fe70d1e10fc5488795203e30442e3901b183a1dd454482370c5e049c13e82db1df9407e21f8441111e3c044ad84030ff640763ea882ca03730442e38c1d0eea2a2411b862f024e09fa7edca631fb62a5a80ccfcb1531405e1db81df09053f660868fd9202b14443214fd987863c4c22b8fd8a027109c21e8f151501404639e823b0ed1403e265900d8b4213927e5c17d14fe3f2c5a78fbd87663ef2805c4f10a553f5644a889e9fa3077c06d4fcb82fa2d427e4c4e91f4d3ed60ee818d0e093eb67d288889f570c0c13f4fa78c0218a27c8c02700520da27c4cf2714353e0e40e87569eaf10046518e2d105a1a3c3ec8c6e9e7b053c0a8819903f93cde2e985869c7b402c33d4d67916e036a603c225165d2f5e1318db31ea905f65eb817d14f6301c1cd83b116463e147c88844980f2c8c53d8c071fa92f5e0be8bd714e20ecc7da4bd797ae26b40be887b08ea0ecc7d383b5073e3eb44224bd782fa2f5c7e889bf12e6280c32d8e3d108a301435d8e2d1ead2f5e0be8bd70d5e3f24603cf83180d2f5e4228f831f952db62738d1c8d2b2d04297c733165d05f60be8b24898319ac2c7867082fb2d340be8e83135a27dc51d89ab14fa21ec55984c114be0f0c34a8f27160e3e24297469594be3a0c5598a7d108a109c8068a5f1d062acc42284270cb614bc7898b068a5f0ecc51d89f7108a10b421f844110823a0c79f8d670d2a078446588bb1f56229a260ca7d076626ac51d89f702fa211421f84411e7e32dc5b6852f162e2f5c57a84c1160e32f459d8e099662314e3c48f3c97af2104422879300923c64704452f94fa0ecc65b8f3f135628ec4fb8845087e110442083490cb61a545eb8b07166208943c78f3d06ce2cec0958cbd0a5e2bd25ebca7d076632dc79f865b0d2a26ac51d89f7108a10fc2208349166208943c78f3d06ce2cec095812304fa18bc11b8c5296db29f41d98cb71e7e05f47418ab3135628ec4fb8845087e1104213834917ae2c5c5b68c110e0a3cdc7f7452f9fd214ba5ebca7d076632dc79f817d1d062acc422843f0882109c1a4865b0d2a2db61d989ab147627dc59882250f1e3cf41b38b3b02562f5c5b64ffd8fe23ff2806cf130ddd402e0e3867e9f130ecc422842d087e11046b38f890d0a1c147a7900983c2228446850078e12165438250058f2601247f44bb984c61df23b0c55f0f8113067748845088221041a485ff104618a426087350ec22ee276dc193019e03a2704cfe91e01359e422842d087e11041a483ff1ff63b6c1b2417d82fa2d325e2c6470c79)) (q (ReplayFast.packedGroup 6 0xcc01685f50c961572861d0f721da0f4487589b112fa004c008800f21520cfc861899510ea433c4af90f98f362e0a861c85b073e0d1c4b58965004620bc4158e2d1c4a3d3c20889990fae430a867c99910b60e7c1a3896b00260044011800f0f1a20bc415906908261f2c3eb87cd18de2dec40b88130bb61e5c4a58731104643e41b3821f0ea214ac4b58965004613bc2758b79018a0df481390cea1f31cc4472834712ca008c05f83610eae134c5bc8245041e0dec18482b0a1ef004c008800f136d43d635788450cd6109c879c15507dd43be20b888d11fd43b60098011001e26dc4c090eb12fa43b44bc86fb1362004c008800f21de259c42d8401087a0d3c4b58023105a328c7f88fcf1ff643c62ce8fb6a08300bc0169040a1df0e7c4d450eda1d626c44c0897d00260044007895d001e004c008843d132a2174200834f12d6008c4b38999073e33447ab88e506c60f6c4218e27209143ae86e90d708a6116c22e80a30dba004475389a9134226540078011002626dc4c0886700260044007895d133243a62008cd0a1af003c008801321ae213a873c5c321cb12dc2b650e3994a0fba870c2c30145122e24587289ef71adc7bd50df81f618aa86ec011001e004c86b884ca1b7223447f8414a1b31ba433d50d790e2008286ac0130022003c341867b1cc5434e32481169ddb10ac7764e238882388a868c64f0c79433e2228b64a19b0964865c333063d4326200882ca18f095c22a8392a18b089c2038362a1872dec5b290c18886389c42150b79e9e2104422896b12ca008c41f83111b0e42dc38250bf8b02028a85ec2c30f8542ee219837a9aa71e3c6a950b98bc6076c38550b783562df26a9c2251aa542d60fb84aea15700b401890aaa1671e3c1128754a1631b7c05150af81d607440a450ad83a21202855c33f054542a60098011001e0082853c7350e6e2de2852c94b199225127cac02f005a3e52851c33f004142860a9814f037a07f284fc76b01e63c7284ec5d50cfd426e017802d03d604240a45099838a11b284bc1c103f942563ec840d1069424e1138d529dbf208c316862b069a0d2c25a85c51dbd4246120873b06fe03e4443508f80ee01d43f3508d8f161daa845c4f509ee2d9a844c42707dd421e0b6867ea10b17d42ad50838992146a840c6b31b8141fe07a8a60a0fb0fd41758424a0f70fbc17583f4a0f306ec3934307860e082c1565077881e076424250758eaa41ce40f8362a0e3118c1f6506f8b1a1362836ca25002e00544c84f09904619ac33784c50f561b0c2c88f08a0d719f434081a10b4601ea834c4110fb220b2833c7370696208a832c03d16f64162831c82306fa0dec39d80ed20c303c45c9505f88020d9282ec8731805416e0e18116a0b317140dc8b64a04f0df4186837e9f771804274862c9f23035c1a6836487ab01442ac405787aa10041168f9100ad3ece00b80190081015e826822d07a20f547dd841f10ea100421e8427191a3ecc7a4805715613ece826822d07a20f547dd841f10ea3234200843d084e2aa402bd02700ae3eca813c3d107aa3eec20f904d204e08b2820c1f702a5407e3618c389f770f54200822d20823e467c886531f67297452a8f4987663d227c8c40106921bec1d886510c8a27947c88f1106ca2cbc4f18a2715d62bf47d9901f1f75415e2ff8822a0a71804441504187aa1004216904120323d2456b504187aa1004216843d084e413411688752082409e43a8c8d08020d2437d81210762014c82989e51f223c4459789e3144e409c5755053824221d464684010bea328c41686830f961c943978e5d03ea07bc40b8337067a01ec2718e790c3a175c00a80e8a083378c7a48397076612ac0fb8a5c97e317b45f850279f6621046518fbb200a41021eac22d07aa2d3479f83b30ca6409c52f5051815a029c29a8a16a09f1b0c4205027996e26ac51d89f7085a10fc21e84410ca2191457a8b070f26012481384f109da22ac04788e111ea40b61958f0ca04f14cc2988c0f204d015e0fb83c3095e0bc421181a1033e1cbc0a985f500ad3d762f9872e9c1307dc1e181529bc72b5c554902d14a90f561ea8b4c98a7033407443d5a09a08b41ea83b31bc61aa41d9842d087a109c1a483f707fe0ff44fb89ab166208943c783671eba03545708c5310ea035c704904f0d863fbc7808f6d0eaa166c3ab4e098e4a18742ed85f509a23d2c57a43d5947608b41ea83b31bc73d245984c5395662b8452f88752059130619e881687ab27dc4d58c5310820f541fe83ff07660d246f18e091fde3c0445a84c10c0e181406d8ff5110538261d985c30ce219b440e8683166208941b380d520a1378e6298de307fa10fc22083ff1082414c447895b108238243fd4de390820ecc216843f087a0d243fa85c71bc62cc4112836701aa2acc5708b071e66297a801cb07205e297a6f1c3fd06920ecc8278b31044a1e3c1b380d520ae378c05c863098a721041e983d507fa0ffc21f84410692314c8018fef1e02223c4ad84c1103a181c30288830436083c78e87fb0aca1eec2ce866ca00721041ea85c30ce219b440e8683200603541b0905098a70ff41ff83b3085a10fc21e84410692400c06a80d706c22cc46299057a09e2cc43c78de310463db439b88df11de4156127832b04f5378e40e8de30c39400e1d983492006) (q (ReplayFast.packedGroup 6 0x5844c28d41131a44644ca80130022003c4b38399225a16ec4b8834712d6259432a898904ee10bc85784db000e180c07c837f0c5618b435984f1226a22aa26dc86d12d625946e888931f822d9402585df09da43b47f6852d0e0618a4890878d0b32180445c891509b537464b58965116a44848768dd1221944860ee847901b60d92886c8b500260044007912101b644341b2512180c210241948484a15f05844c2897d001e004c0088277085e35044c69119132a259c436912d0b7625c44b58965005e00b413783c922423f045b284ed21da42bc317512182c209bc1e4800f00260044138893b04ee109c88c85bb12e201c4037802f005a44840758149229f07f40dd914d884a0fba890c277084e25f46a0898d02c226141cc834712ca008c1bf8fbb0472220c301862b0d52215a13bc97d223226540098011001e259c0b0898510da0e642dd8971068e01bc017802d06fa03ac44b827704de0f240a490ad83a207f40df81bb2241225e436841d88120774240427782c226140098011001e44346a0898d12fa0d1c0b08985073244644ca886d06fa03e41bd912d0b7625ac4b2836504ee11fa138c97d1a82263488c89950b7625c41a38161130a0e644b5896500260044007842907f2107432a8967131221b424081dd03ae36341b28ecd06fa11fc05c827104ef09dc70280db116622e4453889700963fb220ec00f002600444b3816100e201bc1e8841d130a0fe44be84291a82263488c89950b7625c41cc802f005a21b48564d418b7625c40b091191a82042c8a6512182c226144be839900260044007848119660fdc890514d80de00bc01686492297052c84b863c9a8344644ca85bb12e205844c28033005e004c008800f1a8226c443286490c3a45264db91478d06329a8a2c7970ee9450e6028ee29a8316ec4b891191a821b8c0378033005e01cc32486a70c39450616183f4a27f3f54025513d8b8a1d9a6a0c161223201bc0fe85bb12e244ec3248161130a16ec4b8897d068e0e64017802d1a82052a89dc42710ad44e60098011001e21bc010513786321f0a89ac8e1049544ce16187c8970b0b0c5c251318d061ca2856d123215a052a897c40b10be11fa896c347073210c407d837c9f1b08847c6512b8dba44a6437884c84ef0c8411b802d00621dfc13b829d12e9449e36384ed0c5132ce1cc8429196544964768328a24725f430f834702c226141cc80130022003c075811f03860df40e4842922430fbc49d511f8e6a221a88cc5bb12e205844c280130022003c32989b71cba1a0c64389668b7725f42dd899522321a0c0078013002205844c28399068e259c4db911d131a03d42058f9106c638841be902706fe10c41018683223a26344b58965006600bc011861d0ca226644c482270f1a3eec441888716ca227c2769100a23b00cc01786450c39446e4228c05116144660b08985001e004c0088967222f321c4db510d881626da2ddc0130022003c2dd89b69fcb1aac67e45bb80260044007896712fa05844c2886d03be1bec1a3839912d62594038806f0046102c710842506c6396c6608427085210bc218893b07da0fbc2dd868f1cc62dec0b98b65221a3aea2ddc1df10da25ac4b280231a8e20d438585bb1fc943b63598f9a82c305844d450aba15600820b0c16112f13c26132877c9d131f347444161a1da25f487589b1002600440078161128a3c244cc511587ee444e341882ea2231fc44534f09802600440078f09136d443e2e9877ca20f170c3384f09844a1e3c1cf834707a211d44b5802310b641a41b38363082644145bd8c6f113e23bc461891322123c2406b815d220e20743ab84b909b23acc702832aa21311141be81b7108944163eb8f47218716644154f09873e08941a3836308260d9c1e888c321863c2487ec0bb02b93c2642d839f20d2008c1a38363082625ac41587d7113e22dc1b3847512ca3c244ca80db0172409c78f4f0992e225ac019802f00260044011800f01b6194c05f8f09126e1a6430e50c392e20e7c11283470f1e0d8c20983f706ce216c834847512d62594017802d00260044011800f105242cc7a387330e6e1cd42cc896116f22dec05c837d204e109c7cb8b6507da0fbc4ca85b5058607dc32980a30386052a0b0c97d073e43b41e890eb136211d44b58965006600bc011826f21ee216c861868321fa262488289950d1e1a44343861d13321e348348e2518de230c0b0910912e23e5c324844318422632884c96b132a1a44011868f133241a4033889f18de2dec3418033005e187434389890242196430f91072212001c00588aca2130d1c4b589650046443c05f8887097212fc29585310bbe0494884510f903a237c343834712d625941b288290ea6134c45780ed06fe409c0978b6504961bfc61c5107868e2594011882320ce1cd45bc80ed01ae032a882d0c321d626c44be9105220e2662886c5b521c1442e0b9867ca213409c5b25107a1fa26243c6839f068e00b40098011001e00c43228653131a255c07a837f06fa269411b833f053a1e5c4a5873109e2370c41f8766a20b1a0c72e5103888a03c41be510189ae165429550fd8026004400790fd004143fe1e390409bf70dfc11b8dfaa1fb1a0c1cf8347006600bc01680130022003c018833f0f3642ac14e83c7046e255c1bf80f5138243ee323861ca19f) (ReplayFast.packedGroup 6 0x43740b086a90dce370c051826313392d4e7dd8121094a26644b5896500260044011800f22ce24dc4db906916a6397432989950d6a38b431589ad1e2e2234410860316f222e410f8ffe96a7003c0088013136e26643418699105626543eb86b5216d25b64b6806f00e201cc5a9800f0022004c4db899907ee0fa4668882d12c21f2c3e14981889a438a4bac0130022003c4c68dbb005e05844ab90a9227203ac08c8e7b0716070c0de8975136e215c4d89167126e19f434190e292eb0044007801312ba00bc252899900e201bc4c089b708462794253828b12e9459e2ff9166a273004c008800f12ba12944cc802f02c225ac0118c27071e26042138459196e26c45fd8c21136e41a4200882f22724322854c161001e0e341c88457023136ee4d4802f002600440078dbb215625d26ddc979131242a425289990f1a00bc0098011001e08948b7917509ae36ec3aa917722fb41a44db4dbb933208943e58dbaa2f71f344db51798fd6210a6ddc00f002600444cc898904de1e340b08dbb129645e41c682371b6a148413e517982c2113422a845708b22604051822d10ea458a6ddc98902c2004c3b98775046e09ec13e8321009236ec7ca8970a2ef26640b0896b12ca004c0088023001e207440f87370e620d8c1b3899d03161dcc63784e716f2035c05c89710c5a27047cac6491f2945d64cc82251e8e3efc3e5899d0ee61dd427382370a5609ec8b9c5db22e30c8440a516f89a61cd43ab516d92ca008c1a6916b86962de28b4c16108c2117c0514c4981d631228b3c6bf0c55458e2f68810a29320b43e689a0a1ff303c2f242719122012a017c011001e004c4ae898521fe00bc8a4911c805f43fc37d8013001e00444b3802f12ae26644ae8985094a25ac011898d136e102c8b184270902076413889b1194e2e7c5fd906922731f5c7db427182c211a413891391099458e0098011001e26344ab816122c626c41c78e7b10ad458e37d8011001e004c4ae899902c225ac0118ca7173e41a434187d71cba19444c491631f6e3bdc663516392d6259401185ff17f61a34893843522b710dc5be50ff8026003c0088967005e255c4ae8985132a077c87f89b7094a05842058481084e0e3a87fc9950026003c008802f12ae25744c290ff084e26dc2058e5aa1ff05840078013002200bc4ca8031138204544ab89b71af30044007801312ba2614038806f084a35e47318c869af3102c4ca8999002600440078cd11cb625846bc893b07da0b0c05185810dc243546534d7980de003c1e8842d17ee05dc4d886830dc619f2018c0eb0022003c009895d00e201bc30f81191cf607240e19165126e26dc212867d07de1a0c6518980805f2664008800f002625744c28161005e00b46bc899d21fe194c3248995131a458c0a480eb0212459449b89b7081633444b08031071a098c8ad80a2806326642528161005a004c008800f0062109c1c5847f06420a644a289dd1276308423189b0a2cb17fc355862aa2c70584037814103fa06fc1c750ff8022003c009895d21fe26126bcc011001e004c4ae89851af243fe72e8ddb8d06445a6bcc9990e621e04008800f002625744c284a512d62594017802d0046194c32a8649132a26244c684f11b6a1d9c11b830f1af205240758fbb1b8618b435b86b30c0622ac44389b708163c3a6bcc16100de05040fe81bf072512960098011001e259c4ae84a5075e2612252c0130022003c4b3839712ba0ed44b883b312ea2664016803122ca252c3c087311af2129414c82370ed6376c32a8649131213c44c64ddb9332004c008800f12ce45944a58781072e25741d989750e6200b401883b512e235e42528299046e1dac27390ff132a0584019802f02a63e5472e81d1131a1a0c278870b1bb6257a252c02f005a0cfc252916302a545961cb80130022003c4b3895d076625d41da897121fe05848ab8dcc9af3004c008800f12ce0e5c4ae83b512e20ecc4ba8999005a00c43c0873122ca195432491631312263419f84f11af20a628b2c00f002600444b3839712ba0ecc4ba83b512e243fc4ca8161005e00b40a98f951cba07444c686830e0a1aa435a8c591361458e0098011001e259c4cc87310f021d7401680310caa19244c4879d131a13c46bc829ea1ff194c87f515788b205842268981132a0044007801312ba458c7e550e1a2ae43828b1c161213601bc0098011001e109c22c844d08aa26c40bb80a3108a308442186af138224dc0868bf50722268412d87eb1295458622c8dcca2bf0434326863ea2bb195c820515b8b0220b48acc7cb0f81455e3738856a2ab06ac0d68844a2a70e2c3214345862e0d128a8c3c3229f04346135123821a1934606512188c6215a88cc7cb16dd44360758c26a1db099c1ca50b190e234d2857c683105542b60f787269ba30c346e84f0f841a080c1b14dd1860211fa0b0c16112f135062ce870292fb1f2c41645bb8cf21f0213bc6790f8909c636e90b082c335044c69119132a09c44d88161130a311c4be4271801e004c0088271127644644ca85bb12e205844c2807100de00bc016896710da09dc6e884271e1e453c0a54f0f82c235044c6807100de10948914dd192fa44642dd8971068e05844c2839900de00bc016837d01d642b40a54915880e3c3a296c40706c60b6e16d847e89b709643bd427792fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1094205907118463ad40e3914902c2118c8704023804625e24c4c7d912cb10344164023a08204844b2802292d7070c08c496588ea00b44ce802f02c226941e784a58f2e3092011c00f002600444cc8161005a267401784a512d6259401189bd0782259c4a2878f044a26241b5836301b2207c41087550eae166c637916d22de257c4d287951e821dd44c682371dbe049413e4989894a004c008800f005e05844de896713320f044a2878f044a25ac011898906ce036406b8995103a1d543ab859b097235e65bd889f11de244c26c804920423aca4cac0130022003c4de89b7094a004c008800f005e05844b38999078225143c7822512d6259401189e5127611344ca87550e6e1cd48828b76932b003c00980111332279449d83f70f9620a43e6896107de0fb40aa82c30f82157c337893702e642fa4c4c3f700260044007802f02c226f44b38999078225143c78225005a26744b58023103e20841a487550eae24ec2cd844d21ee20a43e68413134a25841f783ed18de0554161916d22de12dc4af866f1d4a24dc2838173014507ee203822706d500ce27880318bfe1aac314402d801e004c008802d126e07ec4c28ddb132a259c4ae9117002600440078687136d00b66ed8995002600440078161005e42ac4b3895d078a255c0fd8985136e102c72d8427131235e44c680310026003c008802f02c242ac1e2895703f626140ef899912ce00cc0168395046e0a346da84e70aae176c38486a90d6a215c4d84d79930a0044007801312ba26544db840b1cb6109c0b08d790c8e0454372863c931307ec4c28011001e004c0b0802f215625746ed8995078a255c4b389b70816396c213875d131235e404f81150dca397628a8642931326240fd89850022003c0098161005e42ac4ae8ddb132a0f144ab899912ce26dc2058e5b084e263401884f1182e36d26edc999002600440078161005e42ac4b3878112ba0f144ab826f03f6261439884a506da25ac4b280231bb6447472e898d0ca226242788db50ece0c3c4db840b1f223c3c12488df11c6220c3008fbb177a32440db808e9bb7004c008800f1bb542ae0078013002242ac4ca894503f62614252899912d6008c4db90b7024225741128d1b08161f5c3ec836b06c638b4867c34d1de542de1e7802ea15707ec4c2802f00260044007895d079e194c4db91471cb93e56193822304f52f5e20782778d1a20ba0fdc75d005e12940b0806f0026004400783c30782255c5eb89c121d609dc49b81fb127611347ca817907de26dc1fb882f0d0644747314f9582c2004404e811521d907ee4d8901f00260044007894512ba015c0fd8c638d8a211213bd0f7001e004c0088bd713821294017816112ba0f044a2899912ce1cc485987cb0eba27943e689a5127625842268f9521560b0c631827707e942ae0b0800f00260044017895d078225144cc84a513ca24ec2268bd713821d7413390ab022a0e52631c161089a0f041618337063e204c40b838918c61e82855c161001e004c008802f12ba0f044a2899912ce1cc485987cd12c21f2c72680a29f2b05840078013002200bc4ae83c1128a26644b384a513ca24ec226873121661f344b08bd7138243ac4d889a50786255c112847520823efc2cd8875093226541f683ef058605cc05185b50dc216047ca90d50d7642da854c871109d2f5e5eb90eb13612f5e4cc80130022003c017816112ce11d44ae83c312ae0f044a282250e6212948598f7721523efc2cd896b00463e5482080f322aa370c317812f09ea136406c8bd6a153004c008800f005e058425283c10786255c23a86c70d923e564cc80130022003c4b3873112ba2514859878102c20db44b5896503f641047ca8769108608fc48450419332004c008800f22f93e564b589650fee2d9449887eb133208947df859b00463cec3ee8dbb882603641b541fb906e004c008800f12ce26643c0894512ba25ac4b2802300ae32dc79f8f3b108500be017816103f626c422c90d683f707ec01780130022003c7ca8b531b753e560098011001e00840098011001e251487b81fb005e11d4252899902c23e543ca896712961cc44ae89e5216624ec3e5844d071a08dc1339041062a265443a85f5102d426e89b82669f2b43dc0fd802f08ea12940b080130022003c84d89671f2a24ec226838d12ba08dc820915d1329426e87b81fb005e11d4252899902c2004c008800f1f2a24ec2268c27071a08dc4b3878f12ba0894820827b132a0c848678875023207bc257504193321e3c4b58023044a44148348e2d04f6228c47a832b060a0c0c5d24f95a1ee266425289e512f136ee0098011001e42aa5a9c79b004125d616387c283f736ec0098011001e00bc0b0806f12ea3e54322899503f6109c226845708b205dc4d888450d521abc49b896d8c1a19f20fdcf950c8a004c007801116a60584037838f022a18d40fd8857136e004c008800f1ffe0fdc41786831cc625b433e4fff8956129c40688769f2b0044007801312ba058472e8683136e328c49d844d184e04540078011002626dc72e8683133201bc417882b07ee1f2c3e683ef12c205e433b87c096a73e540b04975805e05844ba904116a603ac8ab838e96a700bc4ba9041132a058484d80130022003c4c6895d13122d4c4d88459071a45947ff8936a083194c8204fff9312) (ReplayFast.packedGroup 6 0x24c0488069012a28a46ac8d690ee6139c28984cd0c52007426488210bfe187451080d501d219ec7e68a3d02a23a441b385bb044a2482806c16104f932ae05880af195536460a98151019a047a6aecd91231e02d4059900d0d0628f451a8d5d105540366c88c97145a35a431784e70ee536463bf8c97145a35646b4862b103a20846c88ca91409364664b8a291ab2024c04880951b22187406a8fcd1adb0ecc6b64d91945213443ab8d43844a2822644cc97145a364464b8d591ad228a4516918f0c3e02d405980af0ab6157427384c909a2350c314862f103a20840758845084e40345008dc1141a0e5412d8a050f1e1d4c3e58c88a01b02c40578093012202540a5815101aa038c7e690e106ce28341128433140a0f1c50a4d69816a02c435486b50e4e28926a1c0b3016202bc0498091012a0e5c64f8a0102a2054c066811f126a09847e682a107662812655c39702a2327c5004c97a31e28a46558c970d0628948cb8a3c9a2f1a643934cab9452325c51286b5231e28a464b8a250c3e025404887810e621d7405880af014a024c4b4900d140232ac8cd80d51f9a345c0758151072e01bc8cf84f509e213dc6a18a1909a235a43ab8225140a0f146568b951419345e3c08731016a02cc3178d4309a2345c51a519b936a02c405780a5012602444b480950296187407584d10c563f3451e87530eae180c3008d870fb21f5c10f8b7699571cc48cd875714122894398875d0c3e087c1128a05233e13c450c8cab1ad1467e4da80a512d218a4317876b1fb2180c300830f0fea3084443919d836a22aa8cdc837016202bc052896909a23e9c6a1862f0ed63f6407587f510f605445ca83c31419325e64b8c8ca01b04848c78a29106e187c0498091012a289437b900d233613446a186290bfe3b6c33e8a20a3371e0439889b5014a25a43a9875705c628f44e28d870fae3ddc61087f700ce2dec4978b65036a45546e191998bc61c22806ca290f021cc405a80b30126024404a861d09a23f3451e87530eae1f2c3e68225146a205c40a8a31140a39f43cd900ca32f1ad44da80a512d2361c41589c51eee30843ec87d70fee3dec5be51958eae207c1b34c97a31e325c50451938ab6420c2ae51918a36341626687c0992f325c30f8a3d0b77285441b80b5016202440358069012a102c5cf8ca719a210943e5868314621c9c35486f9108a16ec682518f90b221848c6cc8d144932b66da84f11959462e1fd8a9ca3130cfc40949f1904227c2806cb612019461e16287c6a30b1ad443088410c52171c27d4b8185ee2e043f2518388ca215a84fcfd90c5218bc3fa881d0c02180c84f51818dca05c433e46338cfe19ec06786330c3945fe2d881a100f53cb63028f2ca2fb1b5c2ec517b86aa208a76cc6710cd206c40c18ed8a2ef23240ae51758bea1944392516d8f2e31b266fc7d719bd45a62008411088e23dc637515d9e2e1c0c38285df030e2df28abc45d10a1453622d884ea293283400b8015003226e28a3c82f22731bfc2405137908630148aa830516c9069e42f882f1fe220b41ed83dd180a120423f859d16f60bfc0d38b64a23b445c570886316a1445e42d886915c536a65708acb1b522aca87bc7970fd143ae2fa88750e5d438e01580290eb543863ba87730a06098402250dd80ce253c3ed50d78e9641ca84ed09d0cf924962b789251191255e5008017003200544ab50d5868e30ba85fc34707320dea85bc19f01d141ae57f900115753e9e25a8fa6801f003c8355035801e40d27d9c00f1f653d7e0078f5e9eab003c7aa4f61801e3d82755c00f1d553b060078ec08133003c04c4e7f801e39fa754c00f1d51278600789e0812f003c04b4041801e010204dc00f0135010e00780429d43003c7504045801e01126efc00f1bbd1f9600787e49c77003c71d4b9b801e2e6a03dc00f00f533e605a80b119f142ae411882b1c5a12e43478e06a08316bc27250218d7e210276fc5a50b0d3ad632a814a9bb716842c249b1832a05da4d4c39f1a4526961f1820b049526863648437108d267620588349333003c02180450efe1e043bb894a932b2ef427a898d8ae2131a4bcc73102c2028c4b88978930b18b42e2862a81472ea44e680a292f33c745b2827b05be2dea4b8c23f1eb21da20b0c223014708745bb4073878211346e64071801e010c0208347069226e46c5893a80df087c1a5836680471164009c3c10725004607a812e801f008c0098011001e26dc037898510d226a2037c00f0022004c4db802321d626c442d89a8805f2164427402d822a0e3a011c99902c2004c008800f005e008c4b883c512ce25744a2802d13421ccc8bd90b2805b25e44d8800f002600444cc8161005e008c4b8895d078a251411283c3130a259c658893b005a2674037838522d21df42e9899480df003c009801113320584017802312e225741e28945044a0f0c4c28967196224ec4bc89b100e201bc039898d0f96393485e80a302e645324c6c0130022003c4c64073801e004c008899902c200bc011897112ba0f144a28225078626144b38cb1127625e44d8806f00e626941f78179013e16144ca49a582c200bc0118971078601c40378424932b1f043e5898d973e26da4bcc00f002600444cc8161005e008c4b8895d078a251411283c3130a259c658893b00e201bc2318857136e)) (q (ReplayFast.packedGroup 6 0x8641128a05053208dc1bd837f084e03ac253814907ee226a684c347016602c405789a906ce0fdc06a84a71ae20522641c06d144a0dc43248a1d0d6a28e432a8a191f92048404a809301223f344308d63142a26d40528969078e0f0c5028a0d044a0d1c4d4836703163e9406d88b3116a2de411c837b088611147ce43718242025404980911f9a28e40368a2510c2358c50a89b5016202bc052896906e228746418d0d1a1228341a38d2f078e281411289a906ce03540c5861d029613440758a3d0eb6409c1be90691052111478f4d2f816602c4057815102a603ac44d8d2f06f9326651c8d63142a01ac3bf878f140a0f1c64c8cee9c8f0d1c72351a3803a03a28d0c2df05ca121287bc59d0b2e1c2a83bc2dd06513e6e35c8f9a9bd321946bdc6bb1acb10dc4224d63946a01b4512886508ea20dc0498091012a28f443d8fcd1a562dba69bc77f0f1e4692699c77f14721e3c3c08a05184a28b264ccc990465342e398876899f3098411a8216993b1a1c6c44c9b90f6205a64cc0b3015e0a8c10882a0991b0a8c150821104652e8643286af186122062668514834f192431e406d9472069c50c86511af602c405a8727174202540488a4123461be451486a9191a33e451a8875142a01b427386390a1228b46da8237186221145e68a0c80db323451a81a7143219446bd80b51742025452091a3145228f4057806d0aaa39dc2ad84d10b0a1dfc69988011a161d4a0d3c8811422069c1a48a08834f28f451c8c991ac6220450883fb19f22fdc5d08a41085a069c64bc18909012e8664d8c8c913703541b28a08910b22141944881991a327451c888119f235ec05a80b1113628743228de90e4d2686205834706c9226e6468c99147a220467c8d7b0df626d40528093012202541b886530e2228041dd8841174a268436386bf084e10d48dc88a71442248c476867b171a226c5d0882f0b3a1a4c0309077031a06246338328974302944b483f7081e10341f68b7b0fa64684518489b9af632343888b8d0cf628f45d2842719f220b41fb91a923420fb2440ca39113628c464c8881192e46fc5208a3d0126024404a8fcd174228a2440c8811137323451a8d65146a323451e886f1482326469b8a3d191a28d451c91b510de290451487a5193211d467c80b501660294049809112d2025440a87c1238e194c3228a01143a43dc51687971f9a28148349005044a44147ac8e391135471e67c8d7b016a02c4048806b00d20254036872723461aa42c28845003a1094213817907dd46d63c68a28a1ef323451c886f14820dc43888d7b0126024404a8e51144219ec5c68583126a13c46468a390f0e28f467c8c990df602944b4809500da0b145d387c30b0a1f2c8da865b1056103c2068a2922023eda6a6c18d1f6d326664c8c8d99f235ec51e80b5016602c439586a9191a1b4c5208a351a9a28544228427102e12b4806c7cb1bb1353651a8a3d016a02c46bd872b191a1b4c52080b3102e34de3e58b9f1411323651a8c8d0c8a28740488093012a28842ff8a3d016a02c46bd872b0df228e43288a190ca628043548cf9136a02cc052806b12d201b46a68d370c5632443148fc9142a03bc51684e7077634ac40b88190efa20ac41690f7046e063c3458a05145201248064cf99af628f405a80b10126024404a8859191a194c3228a391402287442d88691482285467c872b14421aa42ff8d3799fa34da6a6c0b5016635328e2c845238706d431551c1874a0e028dfc0b50162287464186d90e4d46f64488ff2a2b319a4415855f22b1251e2218ba48d9b223c4a386cca37703cc364862a9ef317247bc51b9936a029421a843716c9069e4da80a512d20fec21681a6a36f1fdc5d251a18b0646828dac8590f9620b451e51b387f620b28d8c40d08fd46be2198b88a35b160c33d51ab8efa1dcc14687a2a35328c44218d55084e28441f682a50f72469e2af867aa34702d405891a30e4d46966128a04a3471b3c1b88a1ca3430b1449a519f844a3f328cdc1d50e09465e16f847ea31f0e54146838ea31b05d41f950398f9a1d5280dc969014a227c4da901b0476221a71cc4131c720daa80dc9b5014a25a444f8c6f110e23941a58ff58562083a748c6690f4e21026b4d01b0bc5357649685e29a7f05d433f4cab816602c46504c89895e114c21146258c3e0db4644862508ea0f2264bc371192e2902312c61f06da32241e38a150c4a2164436918c8c4b187c1b686251911325e64d8c8c991302c405780911b2118960498091012a0f1c7e68a15146a02d40598815223228f22ddc0b3015e096c1e282a089d30d2c7fa43719aba03ac64b918f016202bc0498091012a28a46ac8d69108a13a441085bb06e203d46188a01142a05440a583c701aa34fc7e645bb9aba13a431286010c06208440e918f192e28b42dd877f145235646b48c89143221144208311036a024c04880951f9a32ac2de852b146a13443cb861d140a03546b64cab936a02944b48b651156220c45f821f1f521d5c1da84d100de248606a861c89d3463c64b8a2d145235646b48c89143235744228841062206d44da80a5012602444b48095224e18a45b288ab09ce13a44908a0d0efa3f3412d9067140a221c1d9822501720d341b34921936a25a407c8375207116ee644918f192e28b46ae80eb195620dc30f80b1015e) (ReplayFast.packedGroup 6 0x286412680930122025451e8fcd076a259405784d1126a226c5064935876a01b4512886705a628644da80a512d2251c1308d3704b624d450280b7044a38e43ab875b20d21cdc39a8f74815f28e404a809301223f341da806d147a032c52082d31432093405a80af134a139c2848a1d113628344a3877104b61574502861313ca327c50886f12241226e44d8ccb868e0dfa64fc7750eba356412d90e1140a27945088b8d02ea1aa469e80d2934b3a9451a4965947a01b451280b5015e024c048809509be140c73b84cf0b06191c2af8a21143a1aac2ff86870cd10b4e51a82d3049a032c5208121016602bc51c8c9f10b221c450a8a3d077626945028797184a357c5068965199608641e582a2999726d405289690eb61d548b7882d09ae207c39b840f06fe31bc0768b78934b0b4c64f80cb148228e44388a15077609344d24ca99172037264fca3905a6093405a80b310321e5c50283bd134b01246a1827c85a71e3451c424d846e09343bf8774849b0934506837100da28944d28a19046e1df43ba84e7146a1e5c5028a39047208f402485330a62177c2f084d3193e0b4c0994c9f936a02944b480f101da2d9a169c06d144a012406589b5014a25a40ef81d503b62d940478b7b1106242c11180ed06a63acc098837d05ba0b4c05d83e1089131f639b82030ea9093651c824d012a024c0488c9f142a08dc0658a4108b20e347e6826f18fa26946548a11199612644274ccb8196290465588710f461dd2654c9e51479327e4d28a19049a012413780cb148231f40368a25046e048423a81df026603ac1e78390849b281411b80cb1482093450a844b88b231da126c095012602447e680cb148231f44d28a1906da01b451282370eba26d44b481df10da32641ca80eb025e04cc66380d7193e0c3412688df11ba23847b688ed120e32a40dc844b07f232c42428cc1065132a63c6806d144a02944b48709200e14a444f82270ead327e0368a2503be12042058a3c993301b4512842708c63d945084c7d872e0ef41dd8a0522c228524d2c237128f2fb451a4371873a2822065c0b3015e024c048809514723f34065877f0f1e1e043c68d33193228145168a19141a280464f834706e20d8c1fb889b06fa0dfc213843d046e284414e821307d9226e07580f5177e28721b8c0cb193228046998a0d14721e3450c8781145a1e3c502877f016602bc10c8cef053a08dc66580f5183a2872065c095012602447e68a391ac602944b480cb14020ed41b88a05044a226c40e882121661d5c1b1836705ca166c25c80d91af1226e44d8a2d012a024c0488fcd06e228141128a3900da289443089b5014a25a451e8e2d20d24414833889f128e207c1a690b3110e45bc51a8d951431251e4b480a51472025404980911f9a01b451280cb14020ed44308a3d20d238b41b88a05220a227c8338225136a0d9c41180d7223d226e51e889b012a024c0488fcd06e2281468d822514723efc2cd8731019628040368a2510c226d405289691c5a41a4833882318de019c1a68b79125e12d48b787670fea3cec2f181d50d761c2244dc095012602447e68371140a346c1128a391f7e166c0658a01076a1cc44b8806d144a218441b8fcb104212e41b1836705ca036406b901b0f9a28f21b8c095012602447e68a3900da28944308d63142a26d4052896906e2388c4a3889b147a3d5c64188a69137358c50a806d144a28e44308371128e032c5008095012602447e683b5196e388c1a4826f136a0294516889b141a10f47418b7106fa3b343578e2716ca22ac46288e11f8e269244dcd63142a02cc057889a928f01b451280b3015e1ae461c8e83145a283444dcca918f90dc604a809301223f3451c80cb140201b451288611ac6285405980b1014a25a45088a3d1c5a41a41b8808b011a1ae46028c111e9e30e442084270d1e28b42e388a3146a242c3cb84471abe37044168a1d07ee30742538775143208dc7f4812719950dc651c8095012602447e6806d144a032c50083b510c228f48348e2d04de358c50a89b5014a25a44a387d700ce228c5bd892f11c6226c50683c1089a0dc46e683f7145a435c6418b6503aa1aec38488450bc633967e185290a4a1d5c3b5821f0491320e3fb8ba5061a342a44dc3b5136a029444d494780da28944308e2d076a26d40528969105a20ac1fb868f06e22dec506889b868e440c5b28e27128d0dc605980b10782113425340cb812a024c0488fcd147201b45128861016602bc03583710c92195450e8a190d6a3f24684889b072e0e7c1d98a0d140a032c64182010e6e08cc6728299145a08dc67340cb8c063e947c58c91019628b4656c0eb17dd320e0368a2506e2192450e86b50caa28647e489b512d22de451e8095012602447e6806d144a28e443080a512d241a44d6489b80da289451c8861012a024c0488fcd06e2192450e86b50caa28647e48d090242320c44d8cad141934260368a250d6a26d4052896910420d341a58c2110822ff4315888706224672656c06d144a1ad404a809301223f3451c88611ac6285441b80b3016234246568a051f9608945088363089a34b2684c095012602447e689b500d625a410c823306c60d9c100818b1f5932b651c80b3015e33941518299145a08dc656489b9906025404980911f9a28e46b18a15016602c405783471a12))) (q (q (ReplayFast.packedGroup 6 0x119454191dd150a476c1fd8cd1151d45de3e591b291b72a5454c8427109a21bc4388a8d150a236c233846b22ed236e54c884d10de21c48e788db1f99473e5428a8d084e11a4232917795022a0c1a783fb23b62fdc1ee86830d0e05548e748db952e236c8bb91df150e1e3454751df952e141c87e5177952e1dfc3b990fd95221e0454748db91b62a3a667c66f0cd206cc87e48db909a21c4542886f151a2a648ed8a9711b62a042318a8307f62fdc6698a930d061a1c5ba8a8a91b716d4050884d10e22a144378a8d106e109c54b836d16ae11b446d875d22ee2a4c667837b046e1df43ba85d31cf9333e4108ccea2ef476c50389770e661f346c48cd11bae1a0c3478691081a2a2c33d8b7b0abe254c5d187bb06161ffa46dca9723b621344388b57150a21bc5468427140e25dc4e18a9111b620841bd837d048a03ac0629177152634b46c48cd10b3212e4348840d16ed45de03489c90f961f0c3e083eb057a0b142ba857f00f62574706c0e501a5236e548873123b621344388a8510de2a3450389771386236c5498823199f01a41e88a0712ee0d4c4e487cb0fae1f643e187c1057a157c2c0857500f62a2c0bd86870cde223433481b322ed27268ed8dd71056383454548db8e621f346968bb71b1233442cc835106a61a4420688a318de236c5bc89c9096a333a8edca9710b2476c54d8a9910d2219c5428a8d23be117422d8fcd23c71b7442651e18f36206a8efd1db005e2a6a8eec45d08b63f328edca9723b3216c54c51d79d0e2a4a8eac111012d474e5418e8315010a56034829500a5474621f8c1aa39f19f454551cd8b9a3f5a8e5c103012d47260f78728a38f072c0e6838ea37f0b9c1a051b998622a028dac0690e2e07d471d8816a35f095c63b40c7818e05728d4c6831b1146961318774a33b07343ba87730bae2852865c211219608d28b4c17502e616042c18fcd12ba0b045c087c2a2c331bc47282aca23f1b2442281b50c61438627887eb18592e0603485830af605b40ba807b17020262867cd891525431e42288410cd20c442e18c80a127097c10b508b98622a6a837c7331d19416e2788c2ca0b313c43c18c2ca0372a0c1a78a80a013168c2c34fdf958208945334e6b9cd629927e9c1c908d93f2e340867b032e05da7d9ca9519462b1a7d6c0d102ed3e765428a81148a2a0c7cbc3a3085233a27bac069002a3eca7b4c53b0a8216ca7b3c2bf07d93d5e2e6859f0bf13d5612b838c9e6307f40ff819900a2053a78fc06905861f9278ec2bd1df3067c2124eb388d2213a747c6eb1b2b141431d4d79868e2e226b8c069002e006400a89b69ac70c5c1504d5f80a20a8a6acc0510541350e08a863c942301a45084d3b80d21bb47638017002a45240218041072934de42e8f9693fb1e144fe4d0988163422699c85d1f8934be1d191ae9a5b1e947474d2b8fa2424a691c069032601ea684c41322d1015e137805682c300a40b04cef807a422a0bec83702f933b601d8f1c99d321ac7e94cc5815240224e6c99b1e6124561d589148b7f1e144e644c5898a16fa655c7931d65327e39c8cec99331e147ef4c8f807a4162644c85f194d304e1e090c6948312dc8374a3d86323d9a440c5d3110128e6068905a946b15642e7855c946301a400b80150032252a516c069002e005400c89bc94533104512496b81a225aa512c069002a006400b8dde943b29ec12d8b389433038c0694a1580d2304a508c0171ea901a60348a28941b10f47664a09881628161cc8d229403075c6624969a2aa4572312c6af01971a1c38140b3869a036a058c8d50cf502be231838c814b2174415409590d62672049c6b91871024621990be80db0b8416e827a80d70e7c1bf83650172036a034ca3d0126024404a8fcd146a02cc05880cb148201a44388a1514720ebc2058625044a28143cd8a190ea201ac42c87d70fb202bc0368a25014a25a44178e2d11462dec47a8893128e012c7b4462580d221643eb87d9015e02944b48e3906c6433c1b545bb9172036a126cb6f1f9902d616287c28167357c058c06910b220b40658a4100d221c469d8a1480d701a451c80af1402032c520877f0f021e343c78a2d143228d450285bb0ee621c45068509142a287432a862480d328e40368a25147a219c05a8093012202547e6806916de2852034c0cb1482025404980911f9a323c0368a25147a219c0578a0100d20f1c1268a0480d302cc058806b00d23224258424d816a032c52089e5049a20b24dac25307190b4e2148ce8816b34ac51a40af815e28b439880cb148228d451e82d3016a21644388a390f021d543e587cd14621f045048a15077601b45128a3d012602440358069012a109420589a9141a321c5d68c990d0e284442b8a210cf20fba05acd2b1df202d24d2c4f721010b4e51e8a35019629040368a25014a024c0488969012a28e47e68867076a08941138e2d05a61f5c6958b7b10e223bc50a896583be102c4a3c481090a0c0c19442d385a628d249ac481090a2dec18188ef0651226e438837188a6213a169c06d144a219c864882d16de28441fb8a1510e232aa05ac0b501662062126ca1107ee32aa057c2d31432024c0488095147202bc518824d128e096c502878f1f9a089439980b501661d5451a87cb0f2a2052126c2d314320934506837111362822057ca3905a6) (ReplayFast.packedGroup 6 0x9847298016a4e3066c0fc526f8032005400b89c0a4db0054935c017004149a64348b3a820302e40804f5b97ee0f743418f5aa4cf2bac57a8aef19a62b3a932c3bd009204c2931c3bd009209f2930c77504c628a292fc87d1099497673981509d8f3b1c3214723829e05240c881fd0e4621328fac6d523e9496e19a8814a4b30f1c0fb814c86870c541a151118fe6444292bc3c3184d495622e884ea4a721840be5137901a200417d512f8cfa19ec0b6857b00f53fe6205885f225e12045cf8ca705be44dc0c48ff8a4a3102c2408ca703a244c2927c9d5147949369268a4b074a291a926c3bb07522a7a925c6a51c7549261fd842d17ee46cc240847f0d161a348cb8b7b226d491e20083491f9e328a922c68d16f9490e029855485830b0400b524190161ca291fc41b083201ea91ec463015e215c1ca83c51cf548ee226838ca473210c6028c80a32f0b948cb42db85c20b6a91bc3a106a208e485d523585720fb2919d23314e61e2459452338f021e3c53a517f96621e3c53e406980d245fa007c069001d40d603490349ebf01a47af4f6180d23d82755c0691d553b060348ec09d5301a4754401780d2005a00ac0690029006603480189d8f01a476347e580d21f9271dc0691c752e6e0348b9a80a701a4029405580d2015203dc06900f548c617290daa45f01a41f683ef057a05b403d522d86c60d9c3ab818b0b36227a915c781044e2ea41728362a4531e542838776a44f01a450880150032005c0228776a44b2fb43b985071429488e39887810ea5341e1e28d06a44301a4350869f00f5487e1c6813f072940e63999038a43b0bd4119521b8db2215a90cc3c51e25300e4378c029f0f01a400c8f869b3b01a437386e91b39485e4418b7b0696245290acb4b08662b72909d08d103e0dfa908caa704822c72907c8b511993ee603480191f7148363408bd30cf6482e0cb8faca4132d1c4338b20a40f21a456e4e41839a3902902c4ef0bbe14ca901c0690d461a9403d52018d3e19fa8ffc069002e005400c893aa3fb10a41d28d4ea23b44745a651fb956e218c564508d848242328fcc5d3099a16128fbc01f0afe0b228fac0690af601ec34e81670cf92eee3cc8bbaa3e3044c1ca51db803a04627d6c1c31f5945f639488050e4d2e0628885ed22f9272603291cf1536109c8ed8a99108a1aa45c087cb10561a0c4e48a9322f22a448f885110ba62a2433d8bfb151547c654b91cf1536109c54c8ba513922a4c54a91db22f22a4442280650b6a281c4bb89c31d4a1dcc543877f1ede2a3a4e4d1db1532473c54d8b810f9620ac3418427108a1aa403289c9151a47c472a8a8aa3e3476c54c91cf15362e043e5882b0d06109c42286a900ca027c5fd8a890c8a18f431d8d950a16173c82087250e4e18742498137033207e25c0d1cf1536109c8ed88450d5201945c08a930f8216042e98a8b17f61abc54491f515192e068e78a9b084e476c42286a900ca45e45488b8115162fec3578a89151a45a628891f497032a5c8e78a9b084e2a645d28a9523b645e454888450d5201942da8a0712ee270c5478d890d0619ec2e98ea50ee62a1c3bf8f6e80cb01945438a97239e2a6c21391db140e25dc4e18a8f15321e345d28c05108a1aa47b78a9322d23f3418d87c30f921f2c2d2882d105647c45468b810cb62fec2c28a89099a47d6322863a9703473c54d8a97084e476c6028845138625dc503878d174a3dbc549831b0f861f243e5882d105647c4341818f05fa1aa4545867d0b062e040aa8a8308063edc66f84d7103e1cd439887370eb60f8c5488219055e424c475895d016e222a8f8c683031e0bf43548a0712ee270c35786bb0d1e2a2c5b2867d17022dec2018a82a2d3473c54d842723b6211435481c9038a45a454686b50d5e2a24545896d0c7945a60e281c9239e2a6c21391db108a1aa45ed8a8b17f62f745444f6f8e6633443e68d890fe61d5466f818f05c222345bd893f16ca1aec362869280cb473c54d842723b63dbc5448bfb151647c4546869923ee07147e68a15063601943e18a9322f22a445f68a9480cb473c54d842723b63dbc5448bfb151647c4546869923ee07147e682fd153230144e18a07108a1b245b2892311ce1aa433d8155151e47d43e5882d1056063c34980650b3247e43d2916915060fec542845515020d3c1f182af20921cdc3ac51f98b4a1f8c46a85870bea45d426688010aa547de33e91cf1536109c8ed8c32a3eb3dbc54491f10ca22a328f9c16d07e547c68e78a9b084e476c61051ed857a1f0a7b7c6471ede3f340e691ec9edf2a5c8e78a9b084e476c503897713860bf418e831b1ede2a448bc91f115262a343e187cb151e1e045d48a99105a20ac6028845031e0b8434786bb16f947c618d91cf1536109c8ed8a9722f22a4c3e18a8f0f0201a43e591db239e2a6c213917915262a3c54c87310ea620ac2688845152a1a0c30e86a90bea38ec0cc8726a3df0c5c40a51ed839218f28f5c7eb152547a6820861c9ab31e6c6ac51e781c6041c0a651e587522a028efc1cd038a19f28eec8752311473e54788db239e1b9c54586dd151a477c54991dd0f9a2a628efc8db239e17543e086e715161b7454687cb23bb476c6eb8a98a39f236c0e691db23ba3f34542831b08ca2a0c8e78a930f861f2c8d98a98a39f2a6446d81cd1f9a)) (q (ReplayFast.packedGroup 6 0x152c2a680d102d601ec426885926ba0e14236849109120bec10c933e870b071499b8459264e1c9c0fc8723070a4d3a9aec80d0f3621c4118841f05f54d5e3689356a6b708c417d530596662d143999304a6b3216c4b3535780324aa29aac019002a4d4e6b88e8992c23a244a44b5b96b62ac41cc8ade96b72d5c5ad5351a62a4c0c4225337819e4cda9a7c3c50efa1e7a9a6ce8510594bb69768b46a6972b2c54c8ae113ba29f2165c5a7102d09ae13591df002e34641655349905a4d1656b840b151d0b2e165826b11aa19ec8ef801708ca113c213911d0d524d1488e86a9108a2a6c5718e9716dd4d1e88e9343a6864d164228b50a687211474942cb84d6477c1658016a6832d1c5a492ed90b62d2a165cd19013a0c7418d9341042e006c13588d51f960b2c18b8427257a05dc0ca819100ea08d43cd829125da2164258911ca683027400f801b09ca01dc0bb92bca67f2d24742875b187f20b45608401151d0b2e68c826b05960c5c18d831d013a007c00d842709a21dfc46a92bd0cf605540bb884b00ee139429c85471d5a205c0328d99042e368c10c8757187e2cc299ec2bf042d4cee2328467002d4c667428b48a5d34ba45a44d1986361f0a67cc875102d236e98c8b4e859711ac234801684d7134413588db1a32152c29c85471c9a027c050847308de006c213877f213a05dc99b807503220b2c4e48cf91b324cf437086d126754cf66cc801b0c761c9c99dd31526064c6499c82530782391408c8390a67305f45658a6715824c4c5624cf98f3233e299bc19302ed4cc61168ac6a65b08b45655323a6062d3c9918b509a33027c135801f0036139403b81772139339e5848b3d19ce2bda46dc26b013e006c21384d10efe1b9c5ba867b213a15cc2e6815502ee0644996854b0e4e236c9988d991a324c9c6d18b49187f3a1461f8753158134666cc84270efe1e6c99a8b311a3229f299ad31f15824cce1a48c3ea6631dfc3ca8799167e2cb45a48a79265f1f347a3532d803e1392995c72509261c9a994c7390ed148469088a70a64f116492f53258a9614e431d532390ce2c9a990cb4516a234b4599531f9b324b6298ecb2b15fa2ca4575931189e2327a96cc7571a5a2a4c1128a7684d74c442ea91870efe134496c826b0da24c54981931b8d5234a2981d31b26062d3298dc85b10c22c92988d2d9213a0f9c135816d07d6007c3bf867b0ae616042e684e50f2a1e6c98853138f9a42ca988c07b084e134498a9311067a4bf440b82fb10b208649899318a6234c54213930ba616447695d911ca6174c6476a930b168645e459d530ba6164c4498680291a5a28bc4f58adb1ff22a4a98ccb41262f45e459c53159d262d42989cd990eae4c345d253119b32210c3ab930c9f433e845a0530d96561fac594426ba13a028400f877f08c61b9c5b98b750ae613943ca879b1b3209ac986530f90de1c92986c46307d6109c26888db042e08649838757165e29cc5548ed325bd4c169828a9aa6174aec42152ffa5fe2d42984c75716614c1e53a8d1916514c1653f8d1916654c0e42e8b22a6032d046968b2e99370d0464d52ff969e29fc5998e9721662a6a97ecb311676332653e8cc915314bee5a88b070d6a2c92975d2eb15f94be658e86b515fd4bde5a58b030d6a2c8297acaef09e22c02777ceef166d36666cc8b2b0e722ca2974cb4b10ba2c8296cd2d9003e427497485730cf21734272854b25ea1c94393849310f14bd696c909d25d2174c33c801f0ae613942a5863b084e4b6c5a592f396062c8435a92e6a5e32d247428d52a5df2c1435a8b229aa72cfc53c8b2d168e354c54a52e9a5b219ec36892e8a5db1aa497352eb8d6a2c6a974d2db0d52109c973c84516954b963998756a5c70d1c1bd52e1875e4b7e1a38b86a5b34b641f3909ca5b34b6496ec6e710994b6e9048b48a5b31b9c2298463013e007c00d887d0cf615cc2e985cd09ca4274328863b0c3615341f5816d0e4e047c03d81f9029e0f2414b829105f5418e2ca8fb69e87418c41184431e854b5e5c9837aa5ab01ec969c57b1d514b460e180d1023d4b3e03b8079084509f611283ab04f94b363c08d0aa59710e421d8b64a593075438281b702654b1e11f92c58fde1da2942c01725093d7643a8f5ca5870ccc960c455095d4afe19f879705414af684e88d50cfd4aee88b8adf10be2d3a62bc5f518ad4ae631d863d0a22042c7ba513f83ba077c89f4ef582ae3bd295bc31d04c94ad63e587c31d6d4ace37686eb14214ac608283cea55f071c1fa8e4105d60b22956c04909b149ce93986eb255a212c69d929784c60e5494b86391d5947c600a826323e14ab693986eb0dda213c2348a24a4e749cc00d928110ae11a42359274a4e7215c234846b24e649d4512809b1d8e4aae1c5877ca553005401052a791860572952c6471b294a8e47a8946a543095c1ca529f8f2e0082763c0190a163b1a94ec46b021e0e5294dc46b02120e4a94cc50f00894a5e1ca91f1251a010294ac40b09014a4e1e28e7302954a46288845f08c22892947c11508ae0e5293fc51108ae115493f528d8a1e1df2945c3c117dd4a2622683eea50f0c5c40b5285802a00644b1528385b60c9c14052818226190a93fc01724e949f640c881105e60d0293dc8d9113d49e64388852a4ef160c3e052758a1e144400a8044a4e7) (q (ReplayFast.packedGroup 6 0x1e6c74693db8efe4e5a2d6d00f09ca16b433d53d9959610b4570535d958a10b456d50d9844a2a62746d0d90a96151c9b5935d0a724ebc3cd854d016213443bf8e8d10e2215c9c993d7866e205a9c9c6e70dd24e4a9b6c01502ed4dae369886f0d321c92746d36d0efe215c37490011b3218549d984d1257a055499b92d10792053c9b58e8ca0032b2c5a68a7d15662b841d3842920014d76858935ca7ab28449e9cf7507294d76058936d21b21e6c6cc84d10efe4d7459893d194fa2a641129308a6bb02c442b86e70dd213443bf8e8901624db43bf90d90f36134430a92bd02aa138c427880d27a20264068816b072a01ec18c935ca7a3097418f82a5263e2b045478349273a0f8286cc0b126da3664268877f201e13943d0807700f2169c2d6920116e6436433d8155266e05dc7d686d30dc6006c00a82cd066a0c7c40b8237051a0a3c12b885910e2425c9e3c149279e3a347ce8da327a24e749e38ebf15594f465648ac115722aec9e68ac2a79f2cc457a8b3b169a2c1c9e6c4f11b693a367ce933315823a34562536d89a21dfc3ca8797201e1394739884f1bc2215c03b807924022164406886f10e21ba484b86e702aa05dc00d8015059a0c7c13183c90c2236449b6936b16622d0c9e5ca7d15324f2611292e4a6d73e746d1936b155a36c475f536ba6d64f1e9ce90c919a23adc9e2c42915ad4e6e9cd882f1b1236c29b6d36d26c72b2c5928ae126c62a629b6cf9d26664db27cecf9d15194f0e59b87eb167d02c630a80b08bb31b442ec53c186360c5c17d53bf88ca1b9c00c53bd95520e7c54753bb943200fa9dcc79b09c94e360e6938ca76f2cd453b92df15594dbe00b936ea7674ecc5928b4d10da2b829dac6e71c914ece9d88adf10d62c8a9d8c86710d22b529d7c6e30c754eb61f58680a757271455d53a99592328c54b53a7874e2e1a135c01d0b0609aa9d2c69d00f54e5604f9394a7472aec07a8a48a0172ba48058b1ca7433ecc5a45207a40e2d1a9cfcb47240e2d229cec40107f62a12738ced51ce22b7a800cacb15662cec8008a7ca7372b045fb8ad6a73334642395397a64608b45628ac115964cac81c5395814211ca9c9cd711d13006400b80151d114e463be8d98a71b027c0e288d50d014e2e4168b48a70b2d2498c882aa33f4c643a98b2c84d709ac3404e55a6324b6c237c82b169109ae0cb81c502ed02c68cf91df08de4e349c5937b016209ac2138e5509be4e1272ad00f1ca9467e8ef846f271a4e2c9bd80b104d6134437186e716c21f049b38a15201e1df451889490e62467c4a4538d816211bc9bfd1ed225d39563e383eb0cfd122e72a801488df4e2c13580b123be4e3430889c908de4dfc753801488df11cc237867b0b0228548ff80151eea35c49428f870722216c1e0848b02f94dfe354938b04d602c48ef938d084e4e3c26f937f12c54e3e80787c0a71b4e2c13580b123be109c5ba91ff003200546b889c900e210043e182a507b5467e00c80150efe1d5c010879b233e25129c5cd1901614e261a48364a70b258c354937fa6b221121c2cb8d070a19ea9bdc0150baa34fa9bcd34126614d6699186d1250a006400a93591ae1122e246848aa0d72a8c8358a6ca6ef2b2454b834907b94d8e7b28a5e9ed73dac4b74ff786923fda1c3c14b070e054a9abca95209a2b1a9a9c22d15994bb656d917915b14b9e050846c816309ac213877f23be02c495e8175070a19ec973844f08a61aa446d86d126ee4a1246dc6a911b54b9e058826b257a05d41c2867b23be109c26892e70d521dfc9a352e990f6205c3ce52e78efe11945b9801926a5236e2689350870b2354265809a8163477c1358427070a4d8c46d92e908e602c43548b4925da4b9a974d1df08aa4ba49ab92e90d52109c2689370a6e708b4995cfdf15054ba6974932b0a964dca995c67b11aa173499553758c8a4da2974c45523be109c268877f26ea4de497492f326294de69b4854b0f394dd6563867b25d2403c3cc822ca3d747ac54848dba3be0e149ba847301420c7405888db062e4d84367936310ea205c2a385a726f2139400e8e750e2e1aa421384d10efe1e849bd80d526fe4e1425883f7262a4e24870cb2f16822bcc58290e116714e2642d8acb15662a641a79387873e0d929c2c3c7262a4c049c1cab315324e065838e4714bd4dfe21384d126854df655a839f15354dee8ef8473062e109c268925913924af46d18177032a12c41cb9343262a4c045598a5f17122c1a9bcd3670ef94dd646d9363070a477c213845526ea1aa43689285002a4dde6b88bff1f0d4dd69b188db10ea45d49b9d00f0cf5236e1c2842709a2236c35493718efe4d429b7c6e10032005475048db884e13443bf9323262a4dbc6cc88db139219ec99c879b201d4dbe99184d10efe1e5c9b7536b95824dac541536f939208b49b6cac515824dae7ef92e4a6d318f431d8f750226142c02253678a724d7a9b2d0c915294d8e8ef838508de02c435484d126c54d863879360a6c71dfc2139346a6c31c4440b40b1814202c29afc4c90a254d560688118a603216c980534f96864cfe3f58b3a870b09ac268877f257a07141c286e710961b4c2449355062e205c96d8723952a2b1c5a48e85219112262a385a70bed0e1695e81c504d613443bf867b11aa168426585cd0142174c272809b059e) (ReplayFast.packedGroup 6 0x288aa1ac4a9095a0f1c6b05331a4f608a283cc34f156141365128cb39d5a377a4bac0cd0081128e4ba869909461b542d6867d0a96151c83c44a39966128c4ba943d016250d435486d1209a1e7c93693410f860c64a1d8c77286d41362518975286a1b3c368936719664cc4a228015002e47fc826895ca88b1f0ca21c3190ef950d625189750d3216b433d867d0a96151c2c0857b286a1c9aa20c39f076a291aa1fcac116e22aa2a1ec6990da62dd42d6867b0cfa152c2a3857b0e4e06eca1ac19126e34db460ad42100f525d62518cb301624dc4a1a8c1503960704a1e897525b621dc35487c305d60b9c256943692eb02744ba543d8d524b6c78187c3147a0e54a1d543796962b747788ac6982b128c9b89435182a393437b4c159966128c60a93310f3a14e42a592db26e250d431f86a9286e044ca1dcb4b155e3a0c563543995863a0c55554379966128c9b886e1285249b2a19c2b728660262a1ad3711966128c60a93310f3a151c29c854d0a9602c49da93af0dd2186c93694210dd250443e087c3109e02641198679147a0c4c43e80d3053231dc1e38e9ea867094410b543195524e1c547542b955e4e1c54a53719966128c60a93310f3a138c30a867b0cfa1604a06942b26e201eaa17c22f042d50b675a814f078e07f29b8ccb3094650849b8542b82ce05ac9b89429a8220262a13c2bb042d508615b87c2a7ab05c404b53798162215a9b8c48b24d54cc63cc938e982b128c65987a30f3e14e460a93791c9a1ba43be87c30632289260accb325b602c442b9330894732cc05884d10efe18542519429268250ac3548c150daa1b4436788d50cfe50649aad35527a947c65a591aba786210260ac4d1285250ac9a086150efe4af460a8799284d30560e3887709a21aa45a4934126321dfc272879d262a01dc9678e9523e24dc437b8ac70bae10b421e877d2356508460a8a9ea3e31aa49a0877f0dc247c49f5542ba85213443bf85ad0f324d04a13542989a21dfc42b86d30dce1b8c96d939326ce506ca13cd9928474c645a48753187d4d5612b838d072a0f149aa541b84b21df2251ccb30f4614e43cf80b109a21dfca1192bd09461aa40e393790da2506ca12cbb91449128e3d185470a72152c3cf867b26f223549f78727013e02843be887903ea128c7d68177071e006c132542389a2138c95e88570da64b6c9c9877d1d5a0c6418a8099046205ac03d82fb07ee4e2e98c938aa843372ca0fd39d105950768648a8ca8374d04a0cd3eb16954ffe55b8433153932ce30a8cb2a43f07bc8754e8da82e502a659d21f19663a3426887c10af6403c9dc86110a8e1e54a0593ff282f4c8c116541588020f82a09c43d170d504616087c2a43f185490f540f85761f1a90fce8d243e4ee42d087c0a43f32cc74680b1271e151c3ca921f0c36501e71e857b013a503433e81cb0daa034ca038c9aa81b059c0b8940700f5487e3e087c30b0215ec160861b2136107c9589001243e026418982b7102e01ec43d816b0cfa1c640d152b1872a0e349588040a8130cc418f540595c62b446758ad4a807487c6b853db80f60b1c0728098a60319ec980867e99671854659521f802a3ee48ff8f871f9a25249ce8f48996702c4854921f01623a349ed94030a9614e49d7854726d61e6c2a684d1276640043e088570dd219e430d841f079232cc6c881a31d3e4b540698f0312ba50144de4cb3879207440ff814f01d650245648ab115be32cc54b54099b463b4ca04940b9582299c9958fbf15855026735837d08522b5c53489e51509501e7818096a43f02c474693db2806152c2a3936b0f362dd48588857109e1ba473e87c30cf2186c20f921f25aa3c0c15b909b27a5487e03a81a3147a487c0ff5405928a252449d83fb1e92259aa01d38f1d194fce5838b3b19222bd29eec24520372de44d64da39b46406a9edc795109e403c73e5301838e4cda746ce8d0efe4f749ed93f30a96151c3ca879b26014fde4f8876aa6031b3c34c86a909a24c549fb8859223a1cbc0e881f728064c045a654039b32216c5658b31135627dc51d8b3b168629f45838a5f0fd60ef484f87571a16212427a84f704e611046768fa5026950065978b411a5a2d329fbc4d10d324c5435484e327ee4ffe43a90eb03ea4ff6260807aa7ef13449a1935d27c234b499fd33f10814fce74693dd27b61a6405884d109ca01dc2d393f327ed4fee19f8816a7f32bd459d8c45160d4fde36886d50d521dfc98a93eb223a4fd400b9358a7eb0cdc67c53eba6864fac9f853f38da2235436a93f30f4219fc7d692a126d94fce33f8fad26da4fb61318394a7b74f7474680b10efe4f6c3cd9396a7b74c8c35484d10efe403c272931500ee162c9008fad038e4f6c3cb93f30dc24db495093ed27d621129f9cd9920a22114420930d0eae1d4c01482e3269e34b44f58ac516022cd458f8f771b0e3c029f8cacb087a2aca9f5d3e9087a4faa9eece8d27ba16b43cd93db10ea1a649f746238c46208a9f7c54b0a8e1c929f6cacb16762d0c55987eb16e14fae9f58ac0a7d34fa455453eba0de2b129f4caad1d6e3a1a9eed3dd0d3219ec33e85ad11aa16842e6854b0f36027c05091750e4e064420f807b02ee006c11882cf226d4f9e5648b2f14f62b7c9f2c9dd152d4f8e3228c0ca7c32b042168ad6a7bf05c400a53dd8b5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f0435484d10efe1b4400c94ab260b1e6c9b59304a9570e1426587c10cfe05b405884d10efe1e8419a82cb07da52749dc8cf90b4e48faa4ec335290b095c18f53b9a6424d0c42094a10fd64c1e56d8c3115590b2e15a82caa14b0ccc9e14cb3a3564c822a5c76b103a3242251d3410da64b6a1c2c385094602c4852854b260e52122a5c4a3070a52142a593b90b424f422a5d4850162128c1c290a5280e32cc3d085470a95501e8c38679293d152e26893d10b42501c8f8854aa80f4f4433c83f5057a0b0c03d841b033e152ca03937aa90b0e1425180b10f8216849175307a7a216849e88679293e0fd415e82c300f6067c010930726f54f4633f87c787d21f1a983c1cb01a547c63748175170a4dea852c38526fe128a2a5c95d214a25221c2c4a327a23d1433f816d1c7a4c1c42c91f10a960e140589323223a1b4400b82bf066e0fb420c82cb859601ea9e8d30710b2152c2d693ef26454e2e4f38b1d15b20ebc21b88a7139a23b49bcc1dd128d4d465a08def16714c1e25193071e8a38f435491f11966152c1c28201016213443bf93790f364f441f682bf002e1b84368931526a2525c9c594599b32414498e88410ea61d5c69683110fb220a401489eb16022bbca428b1ea7a347c49bc93b90b4e01e43cd854b09464c1c7a2867f02da38f43548cb3070a080405884d10efe0fdc1f48425067e4ebc37080172787094418f53afa64233e4a4b938b905a414498e87cd0fb227ac59a899f16022bbc58f8dc31f9232444d680c516f14de62a5930719661dfc6cc92ff0d5213449b55307a3e232cc2a584a3070a366405884d10efe16b4a59879b05720fb417a841925fe4dac983823729554dae6cc949525b24f42985cb3b263e2ca2983cd9925fe4c2c41f8769260e2a428f8c54b268232cc2a584a3070a02c49b586a923e14daea5982b907da10645a3879f09a21dfc98a93c3285e08dc129949d1081152e1c284a3016251640b9938b0a961e6c8078b73002e0afc1288335063d152e9c584a3070a32cc058877f0f42152c2a685390a8e4ebc9bc936b28b205b40b984d127260afc1f683f7296a07f42128331063e08dc12e92d125fa41bc30d814b1a5a39c4a5cca8f15522bf452a94b781ea332aa5ac87127ad4e2e2518385016251640b988570dce005c15f83ed07ee1b4c96d938a870b32cc25183850d523d1469f8e3d0132252c4b094b512c61fac9ac8840a96b128c1c28f451a7e0264268877f272552ce33d867d0b4252c60b6807aa93b4d045ac949d2786210ca50932929472ab42198adaa93b28fc4d789fb167a2a6c5a28b5129464ca265fc04100860e5c1cf8393137132ce25180b11966393485e949d197e0b1400b94ad82e60fd2a4ec795271d32fe65984a3217a32fc010817526f6072c30d80d2997f2e340104cb3894652b43ca85ad201e38f43bf87971a7e02c465994b109ca01e411a933d0da2028435485a709a24c54991949d197e4d429e5cb6520a7180c82952e5a5ca3a1c3e690d8a7931fcc4cb89e3151e2c6c44e8b30997f1b4437085d70b6a1aa48078e3d1a7e39cc26894af19ea08dc6fb86110c36047c1fb906f197e053c24b814aa0df2d045958a9314ee2ab411289a8997f32fc5548a812792299265fc445088632fc83793cb166132fe5828a9714f629741a3839b197d41be837882d004e1f343ea905113c62bac58d88a7135952c626894a899671e548078d3f09a21dfc5b986e326ce32cc9c954ad894602c495e817302ea52b401092f10f3216b412a9341169252bc00b82bf07da0fdc9a654af8bae1df2a56c8570dc61b9c9b3904ca67b4cf412f8016a9570ae410b54a992ba25244a293c912c1529e142831ea94b1d5c4d48aa8a1b3436453e54a3969620fc7fc8adca9432b642198aaaa88f511c551523580f6106491a549f858a0fd2a4ecc9b0f454d1e88e934729362cc49728b42a9374fa4416843329332b5c3e68adaa0df41bc53e8b0715ea2acca4c8a5ea0df4fa4a4d906f14aa2bac539949915f9526e5778b0114b229dca4cc0f524c9525e5a88b3b160e2d0c9888af4a92b4c344205493802e097499e549199062df290ad215155d4cf699e8016a91f258c99e9284a61f1b4c98746f381421bcaa46c2630719522e5318d131501522698092bd11aa027c99b5487965229d456c89dd152152167bd915ca90720bc9ce8acd1506322455b5481905e4e7455f8a831b5a2adaa26d39d289a2a0aa3ed47d169151fe0848f74a8fb2b1c5fb8adca8f71b3c33d547999da1daaa3bcd55150904ee1c6813b072951d60c48484a6bb21149ae87eb28d551ce56190c9152151c61cf8a94a8df0ed452d545d9ed65172a36c0d100813d8e7b18acca8d72b0c2168ad8a80b10cc55b52efa5de2d3a9d5d4051aaa2b2c9d58abe9fff1b54a06867c852f3ffc14b84aca8d30cbc17d5413869e0e9ca0954678582085aa32c0410086004aa31cabf0d6a2aeaa30ca9b075e2b8aa2fc2f1084551767fd8fb6a8b71604368867aa15b1b5485654598cfa19fc37388d4a8af06c40af545580aa0f2c14c545387c20f7418482aea8a3059c03d544f802a05ac60a544d88162ada145c28b094d512e1e48148a89313c4846506b95762a8c568842920d5511e5508c911555511612e8394a87b219c6b853718f864dc4a1dc07502d6026416354379dd2) (ReplayFast.packedGroup 6 0x118c23280151f0d54060b68424a9ff19e4a7ec4cf0131535e9bd8b8ca5bf0cdc18f4f87884e11942338f8696e7535c5b94f87a29228c47c38fb925be3f32a7dcaf509e22c1aa7cc3f5063e05cc00b54f7a76e2a4aa7acd19039a53a2a79c501099d53c633e867b02da15dc03d51a78d06469a9e3c175278e2e32a77c173001f41ec00783eea9db1cac2a78728a9d7329c56f54e9802a3e1aa73d1ad136d53969d2912ea9c70e544dc53a58d364e92a70c8810c85397600c8f751cb94fae3419221105e1c1416893eaa60b113c982501d88224072a6fc411105d25a6422884106221a0c910882f0e0a0b444b454dd8fee229aa6dc8a711da0caaa6cc21b069608ec10754d78afa026aa6ac57d00314bb676a92eca9a707dc16554d1a32e20b2a67cbfd139953363ea8b7ca5db4bb442191eb299645e451589e713363fe459d54cb945e27ac4cf8ff9168553266fb88daa5c32cec53e8b4d15c22acc9708a98a98f0bd421254c59a4a2c1aa61c95d1372252c4b3894525bf0e9c96f54bf803205cc34054bd8fae20aa6bbc63b0c9a35daa5ccadf08162a5a46dc8db04cd3a6674c8f62a89739cca2554ab831631baa52cb451526322456d549b85e20c7a983c7cd15ad4ba69749306a90b01140208640a8d30cf491f82faa8b348fc1f848db8632236aa0cc4a327094fae0d5915c80d7185403553cf8cea4f1e83d9220a78b0ae41fa53978dc21b9400c53478da21b5400c51d7a3ae3a1c7a38a76a6430fb418984a8a60b0cdc256524180ee3a5433f4385945e3eda035c385099601ac33d4cb395922d345a08b2f15be1f348d94489867e0f0425342cba4821c9a058c3cf071d01ae24484a300d60e14265801d016219fc71e8e9513620b2c0c8932328b2447243bc59d105912260358385099602c43e088770da612246598e8d90fa213a659c4cb1c7a1b9c00c801f003a19fc74a8075059a06444d893c909be1e8a244c8770da61b9c2448385099638f400c86e3003e1f04035801d0cfe3a5403a82cd03224c0426480b1296a137c0aa84d10efe32cc3cb83351b320c7c11b828d051e095c96893c699671e843be823704c64b447398611196536c69e28ac099671dfc268814b1ce232cc6d18da91b6241ba43bc385099619fc03587c11c7a02c4746887709a21aa45a493190efe2d2c41688451b623a1c9f04877803a3a540c889b109a24d5c3bf930510ee0a5a982c6a90da2006419984a707825062746c4d101620e1403584cb1c7a1f0433f801d13623a540c88e8d00ea13243bf93210f2e4c549cb887b260a02842449346a72f1aa4368801917724faa990c6a909a21dfc9ac93209d1b1aa4a2c93970f2a1e6c74653978efe4f3c3cb9396a8b321d436884ad066e00629e7c77f0f420cfc25383c127d64c529e4c333094e4d76146831ea6b34d7442052e9908221143f594a080d70e142658e3d003e02c4035885909460b2c991911d26b20cdc9fa85a70e2e48fc2565051a47e0fb2165c4a30dce1b4c00c93b3091252d2035c385099638f426482cb0dce006403584df0f3a37d6a0d87a280d70e14265867f02da1f0416586e30da638f4373801909121324058865b296a425c035877d046e0c6413187950f2e39cc268877f07da0fdc83783c90c3618440a98e7119674b94a5c406b9b3252d425984d10efe137c27087a100f60cb416882b5275e0c7c1fb823704ae5004a2c94a516b200a49e793e920a20d1c1b28ccb01720d1c416882f104616740c6889f116e229407a806a91b70c5417d42cb870a132c3e0867f1c7a0b2c46d8b49263237640b684e100f6137c3d180b119662d2ca5e86a925d2096ca574cb386724f24368801919660a446fa84a8a79321dca1a5343883232ca974d215108932ce15a946891b70b2c1c284cb0f821aa4268877f19650b2e1c284cb0f8238f433f80b105964ba446d880d09c2132c33f83e907ee38f435484d10efe48fc43d86d100320c7c131934291b74ba43cb8795101a05b43bf88daa6d72ac42198adea65f2b5c6188aa891b71d74270801f04621aa4268807b05a20bec15a80190b6a1b8436888db262a21ec23a936b152e2d345a08b2f265e29ea9b5d05110820c449b592e5133e2d0c5778b1f27731fec4a889aca6d72104188899714e62cac5988aeb15fa2c6c54793c907663c5c6c389ad035606d46df8b7b11ba1c2431788ef0a4a40b2974c16d25d20fa43bf84d1101a02c49b584e1247d4dae99086a910f64dac9dc86d1290a0062974c80d101602c4a4d879b25d200649d794bea8b32a3c54c8d2d15254ebe15a94a705f54ba66cc86a909a21dfc37086d1262a236c974949728b24ebc98e88410eae087c8f5549b89be1e829a3c817062a1df29a1d3152686526c5708c3115654c1600c834129650b2e9828797070a132c33f8e3d02da02c416594ab00324d1c03c85a727ae10929a3d305070a132c71e877f0cfe05b43e0879701620b2ca55801907d20fdc35484d100f648fc178831f04c64d0c98a949b268e436459854aba9660bc4a5f42cb803e08c4a5f94ab06620b2c17d54aba9860062982c38509961f0435484d10efe4c14a5554c3a966530617383eca95752ac1c284cb0cfe38f40b687a1298200642448335102d5306a5984e1067601eaa5fc4e100f552f600c94bb856a0fb2a59c5d1102d52ae1c284cb1c7a)) (q (ReplayFast.packedGroup 6 0x2afcaa3d23f245d54fe64c90c31872361caa553aba75625cc4df8a0314fa29c45348ed51082298c3fa87f71ff2430c21b8989277738b45be53ab8e6214741168ed510821fd43fb8bd52a9e55449d58ad5150a2b84716910520d2552a9d5c845084e1cc43d2843716ca229c45a893112564eac5928acb153243648598fbf2aee166c1a6922f0fba0fdc030832703f6274406d53aba18632645bd9547081e2a344179325844a46460c6836a9c031a0c910882f057a380209cc06b0f4217d432886992a62516c30e86cf0daa4644a0887c10aaa160c33c805302724eea488c7a1173a4dcc354953112224be432393ab0fc24884a818d23264a18729d5c7a1173a4dcc48886a92a624eaca9f9417158554fe9b99312a7571e845ce937312222cec3549531163a29d456c83b927562b0ca3583fb228d4eae3d08b9d26e6244459d877f14ea2b644c483b90d5254c458e899b13ce28acabf84352aba441454853738fbe15ec2f884e30d3e16ca488c7a1173a1aa4a9889110f961f84910912f0efe4dcc5d449118f422e7435495310efe244453e8a7127564c4ca0b8a6686e754fc1b98822a757280c4df897314d23cee861898919065572488c7310f422e7435495310a3a1dfc32d8bd52aa25564488847526263cec41f90110ece344c27395811932430c9d58a230d6a54cc50d53ab8b8a06e404788ab12162474223953f2ade208c458835719dd3cee398955117aa210c116932d2a9e2a0c55f8c991c5a1aec79d5313a47e1aa4989912f067a0af4781935aa62748fcab949118efe5564398955117aa1e845ce86a92a6224445708ad51426326486186b90d762d945bd8e2d1509244639887a1173a1aa4a98877f1222561c41f93132755561e1dc87312aa22f54ac2822d265a3fe45415585815202ac24149118efe553c4885583884e48ba488c3b90efe5564398955117aa1e845ce86a92a621474abf883f0ece139cac08c9921862444aae8fbf044a2a32ac0c6a92a664beaabfcb9d0d5255ec8d68b8d225e3c0c4ae957d9ff226daabdd1ed244155ce91082bd2ae61f12a98c6510d322f6c8ba82cb28b646b44008875032206ec035953103f2504430e80e3008955e600a8fb8aaef1cc485983b906c624547df84090b363ce2abac5b90ecd55ce33b83f2aae3205c3e1831305e20d02ab7cefd1e0155b691f8e02aad738ec9fe5569866e113c8da84acaacf077c87b870b0b26488aab2cf59174a0c0c186827aa22b445439555558fbe01acaaa50b9925642e2ab1c5e30e15558641781870e15557e31d863d0a0a140408994112909557635c86bb16ca2decaadc691081e20baaacc23f0fee342aaabc59d0ea555563ef857b0d3616caaa9c40f192e20ba861c7d72186488aaa8c03d00761daaaa7ca07076640c2aa6c57b0b6546c619391b0aa97019c5bd892f16ca178c8aa8708aa931dfc2688d1500d5551e5bd85e30d2207743834415911a23fc6378841108a1fc48888f01086e1052aa2c5c121c9550e81c8d2d1b12334464f8c8322f20b842cc818f20c93d467a884bd09f215b4481891aaa7f171431084bf09f154f643a8c5783ee315aa9bc1bb032207e2a9ac5f50c961c926bfcd7f07194bb618387bc973b1dfc5ce847525da27dc51d8b3b16622d0c53e934f15322104966823f048254dc64f52ed973a11d46cc87a10a3a1dfc9768a2f133e2cac59a8a9314ee42cc1d987cb0fb21f5c03592d913ca2b14a9a8b012a7a54fc58f8e2d00ce3e9caa0c91709b154fe43a85f50ca21a6490f90eb19f245d430e81f503ee0cdc9bd80e8aa7b1aa435a8b1f10ea54e634c9174922321043b38ba5191e12d448884d8aa6b42cc3eb87d90f96267c4f58a2f0a3a4c4c3fa9535163e38b479d806722aa1aec8ccc92f23314c4e420953d0ecd4bb66cc931325da0db46cc851d0cb61faca9c92d920722f546c48cd117461664170818f1482243c48b842100ce0204872553d89ce1aa4a99553b8f9a34ac96c90391b1233442cc818f06b642ac7db55398fd6289c4f18a73151e210464f92c72a6f45e42e281b900ae2422a9ac8750bea192c36784c1274a1c9279dc7f51e754c4e53a8a9126262ca2976d2ed14ea2a44594933f844a40e2976cd990fd6210435491a714e6344c5544b9d9b321dfc32d92ed2a6a28ec59d8b3116864f645708a7d267e4d3c54c8ce3193e43641e884351a5642cc2e28c8f0eae1f3c4738903096a0c1c2b68b9caa6b1dfc9768ed51b321e84a9a8a2f13d6267c5958b3515b62a4c53b94a525b2320c21b9069220a102c112868309a20dac06a818d0c3a2dec3238b651eee2c02a9ac77f0f4254bc3f58c9f1082139c35495330d5254c48d392eaaa67191c31d51a79b12469c5d1553197b617d4328869922ea0b2c40081bb032201ac0fc855502861872a97ca9115b22ca4a96c40b19a554ae0758132aa532b0c3f58ac4a8ef51dc541552790fe208aa92c1050081548e39d8766aa43190c2a1863c9c67065c3404d5189e23544719551fa6ca2d22a8eca87073e2a82a8dc04914c15446447892f2a21544e0db9512aa3310041a483daaa2f22ac848c73d212154561d983bd14893eae11f8faaaa2706b409955118a6214cc2c985e4aa1f05549bb550da47e4a22a85d23f0cfe54263df83f2aa0f1064a82c2ed07d94dae9b58b4eaa07488433e4f8788ce) (ReplayFast.packedGroup 6 0xb5c4164911852e3664059879b04de1dfc32d891113ee28ec59d8b4315ea4d3c6718c9f22f20c342e28c8f09d606e445588e71206238465d820b049210f418387d105aa1d52488c29701663664354879b0efe552448887cb10561a0c9dd87e70b4a19ea9ddc7cb105a3dbc9dd94f3952610045624911aa921e6c3bf865b2b1624443e694730f9a438c66887eb2a8645e43db83d3141d24463cd877f145e27ac4cf8b3515de2b145498fe312220cfc56d8f3b29e53f8e3ec8fe292231dfc51789eb133e2cd45778ac51526430c641891119460d2420090c3133e27ac517877f0df65634a798fb710162b6c7fd8183072e0ed41ee8a59084e42d2ac5c6a90cb63dbc51789eb133e2cd457790c31906562c9109503171a19eca78816d02e6258403d859f0ae6005c19a8a9320d22444ac6c99f13d628bc37d94f319f22b6aac5d3bb1edf1aa43e691a721c61fac3f88a2b13ce3dbc57653bb85a228bc4f5899f166a2bbc54990c31906562c488c9110d721aec9dd558b9526267c4f58a2f067601d416886a904de196c37d869929e62e3456d841910ea55c40748a590c3a0ed43228b010d8e1b2482d84f11156229c41f8c2911c231bc72384131e1e0922a3dd47b187f220431d4911963a2c7c4c98a232a8518ce04d8586852f244431987cb052e2dfe61f8b30852f18cc71d87e1100620043e589110d5202cc3bf92212a0619ec8d6819502ce05ac0c885810f7e1cac14b8b3b136e35c45d4825116fd0a5e3bf882d1056562c864939d00ca0a5aac5cabf15061ae435d868f20d255da319c63312221aa4a1dd2772442540c33d857b00f6059cac3943b0f8556268348c6eab0f3934a085491a82226f2319c9110f4a1aa41688633132e289c5988ac11ffe2c6c77e8a8f1946432434790dc8c6701d4168806b12221aa4059879b0efe3ffca488b3b15ea2c9497d86b50d721aecabf8a991e0626dc05b9589022618f432188810c66183cac380d2ab132b2c1a48a3b13ee26ac55993f116e20e7c1bd8ee30fee32dc3b28b9316ca134c5bd85e10a55561e33b8ea8aaff160c75454918d522444a48867d2afe560e33e91ad00ea01e4a068176a9231aa44888fff05a21dfc341882f10561f5cac086b90d7655dc65184051522281c4bb89c3292155de4bf9576ab032afc6518a8caaef2a0c4e58a0f2a7e2b0a7ffc07500f21a645ed91ad1ffe55dc0bb557f82e255dea10848aaae708bc15d82faaae30f1c0fb84b0a8d3160c4ea537f95722fdc56749118d5224443f093aa92231aa4059940726fe2cc49d58a8f28d21a0c5c6867d0cf624444a4555f8af6461aa34c079057a329c4178ad707ee51a48c6822f12914dfe354940701661e6c3bf937f27560af4aaf8b3b152255c43418b8d0cfa19ec4a5891182e61604488557180f2329c4178ad907ee51a48c6822f1295557e35493ab1e061aa49d5833b057a01e416894072abe05d48c686810832160443d85f7102d557e4c8895d006a243449989b70d721aec861953f9c5a52429bfc6a90d324dfaa79c731173e0ebc65387d71f6e554c41f81b9086a1d9c62285c51161502e21383f4a80f160c72690bd297d4c4e0b68680922342f400b40b3816624443e590ed94f62cbc64d8b38973b06ac3834911816624445ce93509937346c54b4b9d96722cbc5a087eb169a1aa48d34911816629ec59787a1152e08944888b9d19362b24a05941699372e743d080b314f62cbc54b8225122255ca5cec7a1016629ec5978a97044a2d3456f94b913ba4c4c56494f3173a4eb43798c9b0dee07340e5940721d9326e43d85810bd652cc3e282e719354eb69d693c72a633b0493b8966a75b118422f94e90b024eb43e24b9d8c8e54fc37286e1173953ce34c953128b61b545ced0bd29d124469b98b4d00d61aa4a98822d25de2b2432389112a7e557c91f8b9d1bd653caaafca9729724c4aa9fd521022a557aa79c54f12ce2fd60ba93c717ea0fd437282c30029502e422940b00ae2b22a05c5f52aaa48fcac18844a6272b7c5028ab099ef019c5bd892f19ed13de3fa84f70ecd33de5b285e319ed39267d384d8973b113c22894e8922317ac2828e488333118422f94e88273461c0ba896681671e845ce9373033202cc3e587e11c762cc49108a8f16de432456b940b158102ce0cc8a731652278c5138b9d0f4a1e84598813916362a3c11683b3158238b448888412ae630e442287f715ae10dc5b28b6f0816322445a89310d1e1f6c1108327122a0dac4e880b2922306645ce8139045a2b043d09373262624429d5d221225d24460cc8a73151e0ecc5ce8139045a2b0458d8b3113c6289c4cb8ad72afe2dbc64484350dfe1a3c8d0955c8a9f160ca7941998f422e749b989110a9e1f2c3f08801100638ec9108199045a4eac59d8a9115862dbca058ad8a7571e8411692210f961dfc398950b28164eaaa85ca832166299aa05c16d2a1506663e586510e5e07d40c88199033619fc30e87bf09a247cca059223290d153e48887a1173a4dcc03581392a7e29d459d822d15222b0c11283b3108a55cc2138ad910f63804205836b245e035430e854f2ae154fe3bf87a1173a4dcc4888139275654fc1168a672ae721142139576aa7f1dfc3d08b9d122204e4116937327561474aa78845084e55ccabb932d2ab21cc4aa88bd52a7d55de9b99546aae7))) (q (q (ReplayFast.packedGroup 6 0x54c44b387e11c76160c910908686f302cc096829706f22b244228ef11d06109c56f958d15610de6059879b025a2bcc59c86991ede1dfc14b8b2f2b2a2a5c34c8731187228dc4f98841108a1fdc2138f1d0e422b7c9b58437114224fc37d8b4d0cb6337c6538b9f0d261f2c0bd93ad1c1a01ea096c29701661e6c3bf865b025a265c51389e316522bac59883791636361c4228c391e2e109c4608ac127c23a0c7f78f0115522314201882d05c60b644b48afd1922370c54788211f8e50524b4c3c115823c4c52a8a8f076a2eb2460c12d16620a5c3bf80b30f362bac1bc8b1b108a109c59488410fee278c513899712d23c5c61c826f0cb6565454788c115fa48046488ad72b3a208420583af1c622e7a460cec117ea44cc4a4437995d62ca44f18a27132e1beca3d8afd09e2370c7ec8845187232447e487f7036a544440e88210c062284455876b110e23045ca82031f5204940948367151d04b670095910f4a0a5c059877f108221141888379025a50dc67289e713362cec5618aff163a3bc47118efd1fc63c5c4e68d370b8e3fb460881270c5d3396a1b8845084e1dfc6a08ce527b1350661c87312aa22f5442290c327d64eec5418abb20d2370c0da957699cb4fc458384f11b8630a40758237002504b61bc8e01052e21044228311084e5644059877f286e474c23a833f19ca279c4cd8b3b158650e458e8e231dfa3f8c1e08f17139a34dc6088fe903a204b409584a707ee4e245484ce5a3a650dc42284270f4a1dfc3988bd52aa230e46728a9915962c949f8834907823c4c52f83b5196e48ac78084d70bc235043a94ce598721cc4aa88bd5286e21044228311084e09bc86193eb27762a0c83489ad2aee23742229155153a1c241e08f1314920ed467253eb957e55bc54651d3a86e21143d2826f0efe196ca3593d90e622f54aa88c3921864fac7f0956f20d22adc21b957686f3380414b8845084e5644059879b28f6474c1bc93d92b1a4fc28e9c42728725634a3543798df6211421387a504de1dfc32d873117aa5544acd8c3927d656348e9956f15762a742788dc306f230a29f5d0c31872210442283111fc255bc8349599156d3f867f08a829c1b0cec9b04e01ab2e0a5c0598e0116761cc4aa4938b108a109c76089b702ea4f1c5fa907b07de1bcc91094d72402072c7068424a717160cabf816d0d4219fa700d5972b220a5c059879b04de1dfc4208845084e0c44a1b8e012b2a50d490093eb13362a4457f8b1d29422b648348f171b0e26b41b6840b075e10dc5bd88bb271623bc2e389651f514fae4208845084e3804a1b8ec10622196c3988bd52aa230e486193eb20d25676ace89ad114e10dc0da8dc315a1567656a9599875e55529f5c42727d62a240ba8d3f1b8641ec2bd80eb1c1a01eaa1ac845084e38047608bf5286a252c899c583235a44cc9cb5435908a109c5fa88411c0250dc76083110efe1cc45ea95511872430c9f590692b3a5664900c33f2a8e1f7c2bd92010b661f141f4880b286956765fa8ec11e3a01dcabf8ea0ab33109c137865b0c9256644d688a7088a10dc54f89bd231e18d48d6559994a62b541da9554a7d75544a1b8a8d12ba4fac2c190872afd565eac8829701661e6c34c95951ede1dfcacb9599167551ee34c86cf0c8a51eaaccca99147627dc4d586990df621044228c390fee109c78e86450ca61c845838a5f15c213c46e183b5086e18a4a8880c511563f24092806f110d565e3cd86992b2a3dbc37d826f0cb62104422842706223c7432286530e42565c51589e713362a4457f8a5715b241a41da8c87173e16747db95551c4220845fe5597908221141888f6f0df61dfc61c90c317aa566cacb90692b31566e05680a7143613c42995599884e3dbc37d865b245e0fdc416882f0f963edc0bd91ed00f5565e3989551084e09bc5038a89148a13c46e18c291b8203ac0da82371502023ca88801311ea04a40938a85245e26241fb8946ab2b01ac80790871c75564614b80b30f362bd4ac88a8715722bb450b89d3130e1e9461c956eab2302cc3cd8af515da0a5c543959115d2430c8348e2d130e285c57489d3187221043fb954aab231e6c5438af515da1cc47b790c32a9241a4ac85593889a551aac8c6990df62a1c57a8a1713a6261c137865b1872210442287f7084e3c743298a4d076a55545678721867e21d491f84ad0e4207d4ab555558816555278ec61d245e1f9491f8f1cab1b0f0419f879b1ede21d425784a903ea07bc0fb807b2ad6015417a85ed0532095c508556f869210048618ca31fc621147f78f0111ce06340c18369043e514aaaacc87086e3edc951c08f03124a8a9ddcfe32add3dbe2f99554852f02cc3cd877f052e2cbc5a693bb1ede2d029ddc297169a1aa40598a972b1a2b249dd92212a0646b433d857b00f6059c0b589672b0e563e3e590c8a7772ce435482d10fc23ffc5918ac9146e27cc4d393a90d1e4eeaac6ca97169a28dc4f989a70d524eac3f0833b275a501c488841915be4dac5ad8ff8834f069ca2a54bd8d1e52f2ac5cd0b29bb0c3442153bb8d721aec77e956f18de53744214911857a4634ab98966827304e4340429781661e6c137877f0cb60a5c6cc8911144e278c594930d15d62cac5988ce3193e45e418685c5191e13ac0dc88ab11ce240c4708cbb0416092421e83070faa) (ReplayFast.packedGroup 6 0x29fc57183b916a23e8c328861d01aa340454d4fa38da21b5494286830ce61a749d28c7f21c119de0598b510cee2b347d193231536432465187cb1d2e1a0ca1d95830cf619f42c0817128424a127ffd41715993e8e0598677159a2d447d18b33169e21d434c953915ee2a6c6a0913314c135061a484010d322cf439889fb135e28fc3bf83b51046552466f922b1f2232dc5d6836518de087c06a8b790c3a18043228b088cef02cc5a88fa316661dfc33b885926463ffc5c68d411d2e2d1433e95390cf61e84a3d833f221648fc2f985a519f1442e2af8173167a1cc43aa87bb19ce0864152823707da085c22794d512c53ffe33b8699264519de0598b511f462ccc59e87310efe2a6c33b8d411d2e2d1497f879b0cf6157c7ff8af716662d445a28d2b1d2e0f4439889af147e2c9c98a84d70eaa087c8d38e2d0f76421e3f791609fff2bdc5998d2b167a1cc44d78a3f0cb61bec416841319be3edc6c44d41971a474c8d6923f12c61f7caaf467781662d447d186832442350420c87e1057a501c33b83f29f4702cc5998fa3083e2d4488e83f719a22d149d587e1280e3ffc88e911316a119de33b8175281e258a7ffcb8d12c6442cac34fa381662d4488e8ae316662d3c4d78a3f210e4d4456683fb236633443e58e970fae1f6433e81551ffe2c9c77e8c6f113e2dec47288b711de2a6ca308f4906920d944b28fa328a53ffe7ff943aa6bb001c1aa820507b60f84215815ea6a302cc84391d301662d4474b911d26232b8c921cb6f153548061029160a3e70ab43db87bb0fda15b28e9cb8d235a258c1628deb07e607140b68e3b2b0d421e88e908715c543865a8911d1a81421e3418b51194e2a6a706d587250a258c161918c9a833a5c4154c9b8626205a401d1f302da0bae18d83ee8167350459780b310b21dfc991911d1006326c3678e0d0f42438434c86d50da253a419b86cf160a3dbc54b908714ba0bac71d81950cfe1efc8e9935d095d474e213845524010bae34c806b26c218740cf87c305d64b52843cf6f0d320cdc8e94e0d96721e6c53d85f50daa1b44a74833719f23bec54b4c9b9a822d340599323165e2ce464d8e0c9c7f106491f93a51c7d326e0599323223a421c401c0b3223a4c8c6a08b2f167221643bf88030d9e2c1464d87a115e6490c9888b40a4871b5436894e9066e55c452e86cf160a3dbc54b84b1095a0f0421392019c8e2ac264dc6d50da253a434c8b4d16721e6c2fa865114f61cbc7b78b410f9a326a7b7c3372369200e05993231a822d3488e8b2f16722164a9c87a1100638365a087cd0fd61a645978b390e6219ec488c55f0f69200e19f86991ede244433e880303ea38ec7ff807a90070cfc25884ad0e560f040e288032731244670691ad225e1f844884e0d8d3a4e9471d9407122138065648ccd15613506059885b10b21dfc991911d16762cc470087a115ea35043678b071c1a2d0c9a78d249c1b1b543688d710d9e2c1c3548af5067e1a648da8a991c1a297c8e9c653078e1cbc25788031a3138362788e0d095e4b0c2138e47156535066a080b3223a216c99188591662380457a8b3b0efe421c5a1934f28f65312899c65329a5421e7b78bdb247e06542118e3b1ffd3506059911d10b64c8c42c8b311c022bd43d0833f16761cc43bf957114be350435486cf160e13c470684b127f246d49a74e0d878237045594d418166216c88e885926462cc470087a115ea2cec398877f1a824d3c622947b160d350642d8859067e55c452f8b311c022bd459d87310d3228ec4fb89ab0efe51ec58384f11a822b2c54c83b50692208c300876709ee30a441d8839046e353c3178ab301d60f041c84d41867e2e346a0912e9c032cec3988699147627dc4d5877f0f3654e42fa865114fa1aa4367872f160e07dc52f909f2a92139c38981f72485350603a8e3b2ae6539a672c01920d931fe71d8eca92cf48fc22784ac91832394183441591ce240c1838cba86f30f044da8e6728c90a5e1fc83af08fd04b63ab859b0fb902ce14b812d26a204b414b9495052e04b41bc877f01661e6c14b812d12ce23046cc8c7f1456279c4cd8aed166a2b0c3e68cdf0de633448648405082931fe3bf80b30f360a5c09689671182366461c8bd52aa221043f59529145e55bc5494967a92e4c746cc89671456279c4cd8aed166a2bfc3e6875519be1bcc6c48cd11f92063c20a8c7f18dd25a6301882292cf36641378967187225a42788dc301d600e48618fd917aa1bccacd8c83193e30a44228fc9172a08dc21381b5155a0e4c009808f16ca0e5c56d88f516f647aca52840b171706244a349699bde2c024b3cdef15dd2306096829701661e6ca4a877f28f60de41e88d990cb6230451589e713362bb459a8b1d0f9a1d546c38cdf1a5a1bcc6688841082a134c4d687f30fe2087c4728421055a15b43dd48c18efe51ec1bc8d991082211461c87eb0fee109c51789eb133e2bbc58f86f3135a229c0d2844522aa10dc556870915b60f0473385db18ee26d411b8257008630a450894d5272e2e2a379c7d90eaa0b844164379a69e2102096c12d0de62b241bc80b3052e2d345978b230efe1e6c5798b390e6230e451b89f3134e211466f93ba8de70de4096829701661e6c42284270e4205d49e38bf520f61bcc91094d72b2a34fc0e5857b1432196478e47219d82)) (q (ReplayFast.packedGroup 6 0x23ce37486e70d0648843398ecb27dd0f664c8880b00d602cc1ec91ad16ea19f4aa6912e87b326444e080b310de1e84137841f0cb61a0c350922105a23c0c9f593f9281e2b845658a99164a0fe41d78349196255fc10c89bd226e02dc1528857034a109c235847f09020f645598e0503ba23caa07c0b310de26443419480a7f339349f7c015003226f29f5d2210d062644059886f083e47b410c885708d22d64a408ae1159632bc54c49c18166264420f886f00d61e6c4e086e70dd2561c11889e124ee500c9b9809923da01ec9b8c16b01ca18740d1865503fd47b615b913693834dcc4c880b3138246b45ba867d225f5034ac39370938302cc42b92210166264420f879b1e0608c489b82b70d0621bc13589bd1c9a0054235948120012646059886f0efe343c3cd912f0d521b9c37486e32b0e50dcabd91f124ee257ca48894b92ba26444a58035129224344e089b709e232441d7840b00e241a43988fc90ed6180c1b18203203544be8f693aa9a1f02cc76a91ed244244bc8f8927716ea1ba4a48958712ba25244a289b70816343a9d6c84d0dce17da969c07725a54e6644d80b29a1f01c46875397802a530a4dec9bd136d4b7e22d92dea7171b8c426537f88ba1ba442949bd92762fdc4de5347a6fe2bd298ac107008149460d481e2a2b72a0c1da8a48a15b0c6410a826c9e770bd417882989e3b2e546c04e0d95b20ebc5484d018ae615dc28d40cf8bf21552059c0b3019e2d2a5fac9d52755064e416835b2155033e0598b2d019e02cc9a08b470f3a14743bf81931466268c4f78b49166e2c8497b8b030e62430c6c386f309ee320caa541938166033c9a08b470f3a2c8454a8b3716921dfc0c98b370e622d244f789a31466430caa490691c5a46ac4228c391e02153c2138bf5158d064e4f789a314661ae435d90c320d254fa067c0b3165a02cc59b80b3169234040599341168e1e743cf80cf032519de10982988327194434c89ef134628cc39895491bde46ac4228c3928b6109c54a956f158e3c7478f85ef032642b49a3926c8327194434c84e30bde18743938bdb03ee3b6a067c6a90ca21a644d18a330e621dfcaa18b3f2a92516c8d6861d17b619ec0c980cf1db615ec01083c703ee014403d8151045e070c33b4bf59d822fd40104d41858a085a680c0b326822d1c6808b2d166e2d243bf8a33134627bc56e8b21152a0ebc79d90c31ff230e44c48e2d1906456a680c0b310f24d045a3879d0f3e34043548b37165a1bec137865b169228cc4d189ef15ba2a541d788410fea1fdc8618ff913125552680c6510d324fbca7687250c3a14fc2f48bdb01aa18ec0dd8b4915ba2a541d7840b06ca0d1c9288aaf084e4d52673c3af1489258e5248a4b17ee297a33bd1ad286649b2059c6770d5202cc5998b3d0e622d3c4fd89af147e1dfc32d8b511a021e6c57b8d4126462c9c7068963159a361c54d8401069241a46688823135a230c47293151612339c6e18fc90c063f1c5bc820b28294c5654d865b0dc21b9494282fd23e60e5c9be83b508aa3c4c53051f3869210045d68365043e412405f945328ae54624b1cb33167a1cc45a88af726462c9c35489fb135e28fc54d89631612339c6488dc31f92180c11b80eb20d226b45bc8245156a0f04226839292c70f4457b8b3316a21cc49918b2719be1aa44d78a3f0cb61b84372928505fa113c4b18e97168a4c54834875509a626b410f88e5084247ca4b1d38b17ea3b044b14e0d816634043cd8af716661dfc5a88b3d0e622d3c6a09323164e337c13786770d5226bc51f8ae31c1a2b346c383fb23661f6444f8b7b116e23bc54d9461069225949c4c82306ca4bfe05f80da9c1b1dfc0598b330cee1aa4680879b15ee35045a79323164e2d4459e873115c621ec4fd89af147e2a6ca30840b20d2334c5a2938b1c1a2c246738c911f923c3c301901a9c1b102c6698b4515ee41a43988cdf13f626bc51f86e10dca4a1419a82c31c1a1f2c71d8755244605ec10c821f09a631bc5bc8f1f016e0c74a474e0d902e3f5c3e24d41816634045a8867716662d3c7068acd25fe1b4436a92850f362bdc59e86cf161213c43548c910c5e20840758c1315364df42008d4106ca298406a93518ca6496297fc0b31c1a2b345a88b3d169e2ccc33b86a91a021e6c57b86cf16121bec4d78a3f0cb62b8c88e83fb105e20b43eb87d91f6e32440c68821153651841b24e0d9a0202cc33b86d10daa4a1419a879b0d9e1aa45998b3d0e621dfc706844f15ee2cf458484f1135e28fc7ec8ce71f9218bc11b80eb063e004c1618ab5168a474e3f68b949c1b02cc33b86d10daa4a145a88ae3223a2a6c5b787cb217a3a5a680c0b30cee1e8453f8e0d159a3404a0b8b33167a1b4436a85f5250a474c9a84e0d8f4214740598a7f16a219dc3548b33167a1cc45a789af147e1dfc680938926462a6c97f8225076642cc9b987cb0fae1f6491f8757271638345848fa71c0f38e47034e0d8dc21b9470653899a0202cc3d086770da21b542fa928523a629fc5998b3d26a3346c54d51d3866e44ce3e58cf89a031e8428e80b314fe2d4433b86a916662cf43988b4f135e28fc3bf8ae3223a0ee4aa48c991a022c9c8708a610caa2a6c205822506d60354885cc870d061872870cd4703be1a3c348870916f624b42f18fa38b7a55d2680cb4f1666) (q (ReplayFast.packedGroup 6 0x44fc8b0923d2a5e23044cb8aeb15fa2aa462284f11f92370c3f68b950ed523063bf9437247a2d6403583d127962304341855f0b6619fc8d394b0a47b26ac59d8ae115ea2a645838ab327e63f6c278912d1f92180c3f6920197261daa8d3c7a119a21f341fb93af04994586a1b8d9916562cd45a18a9313d6267c58f8aef155a2c0427890691f9232443b5860327b944fe9aa918f20f60fbc1fa8f752442109418c867f00ee48f400e8586a0a7561450945638ac61e6c05988f307b21dfc89091611daa0f446cc9053227e27e65948a7315fa2a3c554834713f144fe9028ed513fa1a0c33d855f1b324b64a978cd10f9a40e48d3913f005616640c787bb05c21fbc5039200a40b3b549d68d8913fb2cec54c8b07156629f41a389fca2c32d0c54990d395b6102c83750539bc24a947c34cf18ed60ddc411456381661dfc479912116b233c45c6886f07a20f646cc867d0cf605cc2af888121a6158c4608997144e278c5948aeb16622b5c58d8afd151e2aa4622912d1b5a2dbc71687ef0fda229c34787d518dd23069e5905315222a1c54c8a0712ee2a145468a8919be33443e6869109e210343dd8c6f11821daa829d3cb227e26ac4fb8a3b16762b8457a8b071566416c2788347225a389c3f6876b10462d941229052a27f34aca978d2d19a21f345d1903917aa1664209840b0f761fbc10f8a1322c1158e3d0826f10de366441b877f16562cd45a18a93145e267c56d8b1f15de102c1d78cdf20d2158c580869120b613c46378b7b0ed62544477830f128e1ff489f9204a1a74dc431d912121a533c6341880d016621bc47983d924420b446788562a7f72b845928ab3160e4fac52f53f9a7f22c029e5cd89135628ec59d8ae115ea2acc54c8b0720b613c41a3912d0fda1dac763c8230c02180c5c9456390de3664890885716b2109c23284671d8e158c9d6cb3115ae4e666538a8e8ac736244d589f714762cec5708b2515ea35c45598a99160e13c444b85b5068e44b485f82471a9e229c2698601098e158c6374ec796862a4c6538ada99e3488434180b3171e3784890842708ca39742da82d10f421dfc5ac8cf11d8e362456b8b1b1b5a2a3a763c0b315c22acc54c834706fa42fc075823726e218f43218ec70d0219240ba9455045e0112678cd9916562cd45a18a93145e27ac4cf8adb163e2bbc556929519be42fc1238a00937b4db400c8cf091e702cc47986d307b21a649d648f3937a2cc45708acb11e61e6c933ca7d13ba2a62479c3d91b3226f43bf8b25016623cc9c58b0716862b2c5708b3b147627dc4d58af509e231143b587ed0fde2a64836c349075e0fe477688231e1e4f2a4ded06d0d5202cc479938b07b226f2836c0b307b24e6c341939891e702cc47986e30d520f644378d9924ce2d0c5928b0715962b845988a3b13ee26ac3bf8a9906920ebc1fc89dd196234ac411836514fa087c30086031f6a1e6c443906d0f9e227a933c0b311e61b8c35483d910de26f632d939b1b321dfc4de851d0f363b549338997144e278c5398ad715822c6c57e8a8f1e7e0fe46588e2d0d1e0d249cec365043631bc4118fa519b5499e96c9267283e4e743e687511b1a2a4a933d2d900562a0c507953b158926f69cd8ecb10521674a1b9267137a265c4f18b2915ae2b0458d8afd151e2cac1d78eed1c5a3f6c3ea8b7b0fda1fbc5b249bd8f9a1f6459a8a9313d6267c56d8ac5163e2c046488cb1135a3f244de53f995b62c7c52c8aad27d7077c00853c1aa26012419448f38166200440683d911e64eb633e815527322b845658a9922763fda9ccc67d02aa215c21391cf26662b04562952d156d4dc6a9094e091e7107c341939b15c22b2c54c83f919620d2410c922105f60a9489d83da87b302cc1ec880111e6226c9b8539783ea1caa9b8c0b326fe1f2c42686e7229a44be8978d70a5a7213c05951ed878e12ba897d1ff21923f32479c3d91c7623cc0b680b30fc21f2c35093ab16ea19fc37491f10b06252c126c24d1ae1252e2328ec1013109361268a2c91e7252c1ec8e3b02f602cc400938b0f961dfc5ba884d0d521ba4369906d0f3644bca0f88f3200144be5608ac30e62542a836d4371d9626ac4fb8b3b16622b845658af515324fcc58387310eaa488c1d7834924561804301821f09ae2dda765d41f15062dbc55b494b87b21a8471d48f39d6635c21ecc3d9273202cc1ec887126fe561c96988f324ee2dd442686d312961e6c68789c1938235c2687c8712299270600a91ff1f9a3ee44a4899188023d224a5c0b310e21e849d693fa91e702cc43892d326fe561c34c86a12ad64eb43cd85eb13c24dfc62c8853084e116c135939687b302cc3bf83d9271623cc687879b132249dc5ba884d0d521ba436991f12b0e257ca4889331295264634c92210d3e4eb419d881691e702cc1ec88f313c249dc37495870da61b9c35492d3271601ac4c8879b2806561c118841f24ee02644e0937125a9270620f93c1109d26463d085f7102e0cd46b894371d9523ce059884d07b301ac059886f1016264420f89c10f420f6435486e70dd21b8c4259587286e23cc93b954d02823b2c6b84141813241b403d816b01ca18740d186590282034a836c80d23da0adca534ecba0da00548ff8a2d1f9a28c4937895f006a252448683af175a3f246489069135a26f610f860316f1) (ReplayFast.packedGroup 6 0x4e43ce80b30a8e1f8c035912f17b647cc8b0520588ba215a6a7c45b10ad151e6a781390f3a1e7c059912f10e61a6433d857b16922f6c2a391f3838a215a2a3c6510d32458403585470a9a215c4e487cb0fd21c9c2138a1505e60bdc0e88299072e432494a8ab6a39f116c22e8d70a25f02cc09c8d4f225e215a8d4c339094d469e3418fb2a25f21f422d845d215700649364e55958e46cc56e4d4f827244bc3f1806b0f3a1e7c059877f1a9e215a6fcc6831ca9353e04f916110fa36642da9327091a124c9528b3722c2109c98c851d2aa211bc33e91cf266e4b446d194231bf2208c0159441097242ac51d8b071a9e2aca855c02b105a43242088a0f21562afa237d3190d0611ba8b0c69917b6194489fd3370c3944be09c85811c9a27b42d8867aa1cf11a442b505b88ce4f1c04b41bb837606449b6424d8b461a020a0cfcd080247fa09cc24d0166050409c8d9d20b62d042328b4d16722cbc3988a370efe196c46050e195be2d345978b410f9a2dbc54b505ba17a38ec0b68b848e4336742328721279e47c209cc0b310ae0934059814108ca119ca74813925b938ce2c08f5b1c662dd25fac58117e904e6059824d02822d345978b3908ca119ca74880102722d043e691a9171a19f433d8b7302da0f9c1f5857300f644dc1178a9711e7346c53d41398b02501c09c414181660504438884f01660504438824d08ba116c479501b8c061adc5c94f5b9c7639320a0c24d169a2b240598adf02821b4c437885707f6109c7038ab1069e3d6a724c6a90e0505061268ac9169a2b7c1fd8b2f19a20502703c46b08d223ce96e94e886e31a0c33f4141849a2b240598b41028221341b8884e87b30fec8d983db0f963e7a1b8c24d15be093405986e7169a46cc3e594f4828302cc1268b41165e20045648b4d15be0fec5fb868324ee0dc41ec86e910963674ac3814127ca29ea0a0c80b100201acaa6879b083e05021ecc67d02aa44ec9bb43718dc6378433e84272a1d0936059824d10e24e2c1ec8d991c0e0dc45948b3120362bf4513899710e21dfc58d8e491582114c82d8aeb0f3629cc42986a911e634e455448f3a58e0e9c12088f2a0b7289c4cb88711a4a13c43f6876b10a642c435490e1155139263bf89e3144e265c4388efd1c922bac3cd8a7320b61aa48738a8e93eb0e9c120834f13e9439e1d990c908020d2479f8bad0fa64e7282dca7318b22aa41d382411d9a3ee621388529c93289c4cb8d2509e21fb43b584dd21622aa226ec34f104618043018b9517261adc6e14371849a02cc724845306e2381c4388fb910a61b9c37484dc9f7302cc22983d110e211d43bf87cd207234b46c48cd121c61a0c2cc818f05c2214c37386e920b64dec00c80171f7224cc11290da9c930f64059824d10e20dc43d0851d1c0e4e2c6cc877f1c922cec5658b0714fa27e453e8a3b13564b9454c90d9076642cc1a4922d0f9e208c489860109b1416e68780b286e302cc126887106e2416a870cdc31f922e5282dc3d901660934438877f27161e6c4fe8e071b3239244d58b3b15962bd454c8b071a4a13c41a487ed0ed6208c9bf86011e3a1aa43738dc31ae203ac5ca8c1315653c764d58c5910a62acc2138f1c9c9302cc12688711c0e1f3442686e70dd244bc22d92d29c0f02cc126887120360f64059824d10e22d0c9c58b011656366441b877f1c0e1e8428e8b3514ee32644cf8a2f15264b641d98225216638e44b887d716f6019c4a9891709b212e425a8bbd0ffa1d9a703c0b3049a21c41ec8d9916561dfc9c58b01163e2d0c59a879b15de13c482d8cdf0ed62a4c1b88b43133e27ac5178ac51c5a0c3c27888370cb60d24834882316f622344518c6f0c02180c42688bd12a623244758b790d521ff48f9824501160ed47d449fd9456566c50b48f38ed627c45db862b06a20d4c07d8cee8ac7005c00c8948849b02cc4fe86d3016627f437486e70ac623cc12684dd9b4e35c2126c77f07b202cc2b1824d0f364e2c28e89fd0d52381c479865b1c92265c5138ad716362a3c653868f0d222dbc3ea889f122613746d393929c9339246c4424d8166158c126901b8da62132126c7a10166158c9c588f307b236643bf89fd0d521b9c374943721c2093491e8463227d093635494372a5e5544126899715d62b5c58d8afd151e3f242788c9108160ebc5b7876b0c061f54787901a849b1ba437387cd1b4e0932870cd3922c127f60598563109927e63e885be918336246968cd10f9a40e4015859907ee063c17083ed18de0a9421087b721ce1eea2b1c0b30ac6212c37186e90dce1aa4400806b101a202c43788f307b236643bf865b118214743cd8ed51c0e43844fc8e07240a3b544fe8e499b3254bc96c8cd117aa16640c78cd120720b8496c94372a76227c54489131c91438676a851d0dc61aa48d38997144e278c5948a7316622b5c58d8afd151e102c5b78dad1b0e1f543e98683113e438452a86550c3a035409d84e906ca08dc1a6876b09ea221a8d3ced50dc61aa48d389ab14762b845928a99160e29f486c8d2b21664c243e78fa709b2245c03384091f6a0daa8d3c6e90dce334481c8d8907ee086434183ef20e219e40b685b300f6532415a93d29c0f3b546cc8b2b166a2d0c5498a2f133e2b6c53b8b0125b232645b782251f4e1f5c70348c19b3202cc3bf87a1286e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c2698491feac27368c55d8a9d171229226b1d2e708da28546b1432d856e0cb418f560f8dce583aab9c6e72ae5584680787c8ac1f1ba4855560d94aa2aa456094a715f9582e52b8aff1586529c55556098f964a1a5f9c6e717e5581e2898772ac0b13343b953938d0219ec0cb93929d5b007c00b85131d5952b699d94acac0702642818772ac0314343b955ff80d22052afec09d2b1957ee63c8016abf31c5c4b355f78cf215dca2c55f595c210cc55955f38bae1dcaac6d58d07e957c618a8774abdf0c643ba55ed951e57ae57e8aa91c8e2952af4c22514d5579e0b99008abcb0af43f087c2abc7377c2c189ec849b05d41268b8c9cb301dc72c55e195aa2a9c85f8a8cabbf089453c4d458ba633d2126c24d1a89577650a8774abb74bec3148b0696d314345b455d98032005cad955d7aba219eaaeac0a1013e535433d55d3951e0d1c55454ad8eea097c10a94ad244d57462e98772ab9f48fc25555018ba6154aa7cd4f907da0fd41789500ab9b0bb48c655cb8e721edaae4cb09156a2a6c7238a60a92b17b43688819067a123c9d2872a98cb3194a4a8aeaab8f0a9418f54a395fa2bac5948aa9289229caa4ad49516514c1e75b94a308664c1aae2c34105ce0bc41f655c385ee08caa5dd4bb00f553c69d294f0ab830bb4acb83f2865f0cbc4b355bf83ea068aaded155090156ee2298850ab7301dc03a87e8ab6f267c4f58a2f16f956d64cb89e3144e2df2ad9c0450082190aad8c44f1e3d56be19a825705410bae17583f2ab5b117c78f55ab95aa30c455355a995ae362456d55a78f9a2a4aad2c1151ee9568e1199554ab3f18ec31e959f0a0a568a2d3c55b0ab2169c2fc540586fa1d0ca0255a39472402634090090cf95686a958642a6df1b84372936e9eab117c7aa43a187320e84531559f8c7618f42668a390d01567631d88810cf556661f6959785f21092abac353110d51ee4a58017267655d25ccc7e928f62e62acac6e920b5362e5088f751b164522ac8d121155d563683d82c8aa4713d4a91558381f2332aabfc42f19dd55ee0ed8704a91f119caba4b85a91e55d42b1894b929605d45c2557582e6527caba548f88ca4cec2338019291d55d604e86e92aea416aabbc46508ce28b2abac583297d55ce23284672155252e161894b0b061f22ab7cb35146255ae2328f1ea62721142138ec09eb716049898f5aaacf37bc595555f83fa066c401555d8b060b1404b555990e24b74aabd3cb109d5556151829f062a09b2aa5ca5519fa2aa2aa2c7cb173d550e0299192aa7f45348ff553b903236be6d78812aa63005400c801712bd54a61cc8a0506ca087c44445ab8b5617e277dcefb14cd543e46388e91f8e514a725c6570bea392a703ce0710a13f9e42e8fe6832700a40c9496590d62592051c785014522763f9889c9aa31e1c6a8550b90da559aa16c05128594bce41b92f2a89f05c4a2750cba19608ca861c85b21854a5e2349296a4c71e4c93152538df6494a8dac1cd2369262642f8988a9eb4e2c4278c1f109a1bb450a877d144a0c6c3e48d190b4a47e296bc37d01f603e496b49798f0a25e2836c03b20d93f9e7748fe699ef3ba467b524990be49228aecee922b93c163f88f04a77721749dd54ed90ca55724b2c3ad12c9028e87180a2913b217444e54a588665292740c86d1d0127d63c489f4a85b1954a16514790ce451a6e7d0e31b9d033e01f80cea89f3934a2750cb8426432a02bc83700ad38fe43a8e3ea9b702aca6d4d778a1e35da990c44f26414abe34c867aa36b027495747198e3246d269dc6eb1a75484e120921299071e046414f6f8e323dba719c6e71c65539e3c29558a913185ca4452c78e724b1a949d2930299189642e8624a41b1b8c906521b88c6486a912c7952449225e1d788969ec3098c7b04c7f80ea31fa8abc6df22ad47c68f88b8ca9b31cf4a6c541586925052707c6451c1d09ae13591aca77f07349df52c387824b0a799c64d1e65479e32491e689d30ecc2744f5f84c63d7a74cc3d11d3147de2c69544a1cb02848fb4ddb8b1a4392265c4cb1bb501a617c80689abf0f1c6af4e8188563a02a70c0a9015612120ebc6b703ae1c12359c4c70c521acc2b84847886a1fdc42354d78fde091c99454d38d6a37ba9bcc60319620fe41a4886d075e3d24915821f19b622cc476937901b5532605d945299b7180c66d54c58ab6157484194b1a5ce215a5d5cab314fa43645d554a788520d3c1d18b88a94b0e647fc54a193ca29c2a4bc42718413d965708f65153152563c58a72a923109c723548f802a2522a43c31d04d951ee2d887e8819f011404d80cea87f50fc5994563802a158aa35d487158551561088042a87718f431d8881241550e68f58a9aa86b4c34599542390da2b62a07cb0710ce2beaa03cab310ce2a9aa01cacb10ce2afa9f5cb1d10ce2cea9f2c39b152d151e0598d970a8d482e33d920b0d014f7639d88868a8f151c09c8b46a797116c22e94e8a75b2c045c48a58a73b2afc55b8a9d15764fac52452e7813e4b9a9c9c09f003a15f40bb8680a6ff3f345168cb123fd4dee2cc9556a6e32a3c3988a90a64f0ebc56e5309945a10a48a4515790e6455a972c1f30e4d34860688d210d02168c33e52d3a822513c04c523d8b0227528fed32710ad151e0598547109945861a791fca25f06fc0e481508a8f) (ReplayFast.packedGroup 6 0x28543be42b5859e0ad44068857109a09ac4d88e330a261df43b98a15063a1e5c40081c508d61f0ca8182bb04c926c64d88db1909a215c910923d138221f422e8a249363215c5ba867d13820714512480d859e0ad437386e926be27844068d0f22da4d2c4d885830a261df450a8319109e20043e149b18f9239f418d884e901b1b9c3748ead059e27849af82b5101a144c00e85832482578a406cdf50ee50b3e406868313620ad442688591b6221c46d489b1059e416c15a93cf27cd416e04f905aa79f215c9e7846904b6489c2e98776a7cf26c442b82cf056a1a040e28c25279f31b42364db1909a21649d0480d859e26c442b84938cf6574424942838672129c14182fa892719f40e295dc891b2c1c57094a715650b3e4d882b5091a215c3cb884d10b221c4406880109261a0c35092210d3e0b446d88f09137a11b4319801b083e0b3a784c09f038a11ac8048681003e13347844db1909a21bc438885910ae109c3cb90e71b6258949cd8b0716862cc45658a7d15c22acc39983b9069e188c1be4493884e19f40aa93e7139236a49c08ff710524ccc55b8ac119a62b12246c48d0d3237e2246c7a313620ad433d867d091a4c6424993cf10e6443e33e867b10ae0714236825b221e2892249c67d02aa028442b884d084e116c0328859270112364d8867b201e19f43d182b513824f3c43e885723fa1174246849325a24cdc30e8a250cb2174c0a4828f0ef94f3e3d192dd10a2071400a95cc9383215c426845b10f926c64d886d30dd21b9c35482b51382489c9e7868324420b446d853cf93621ba437389c1244e343c3698c6d056a4d2eb038e73003a58143b98775260219fc26482630c3a05dc96883c90cb206440a449c193621b4c37386e91d5a1aa415a89c10d0648841688db11b3a586c9e74db185fa506468787b1a68e4e6ca1b89ab13ee2c945838ae10e0a1c0c0eb81dd0bc21ec26d4d39b26962cc24e0c9b10f2e1b9c3748ead056a36a46ce961b138136a637386e91b62144c36989b128321e5c15a93e70f2e2ee43be8da31da608dc50a8319109e21c46d44db18da626c4a0c87970dd20ad400e92b51b624f9aa0cc859229a4eca9f3d55927cd4ad603592bd211e05da6d8c6d3136200743cb86e70dd23ab415a8db1229a3acc4278e75063a1df426693010cfe18740bb86590322512a6d8c7970dd221c4406884b1daa50645dc877d1b4608dc18c8da99b524e6c76592b510520dec8378cd11b61506600e84cd0ee219fc18f817700ea0b324d8c9b12c0e586c3ba825925e14f26a0e8abe936326c49b3c683283126c637386e91d5a420c15a84a30da61b9c3748ead0f464c64a0d8513099a007433f815502ee26c403a8191059a4d9c213845b13924e067fb8b6f21922ada7fbcacb1fee2b829b3c84f279221f215ac2b512964d7c5fa885708ce28929afc6e70dd2289244bc80b112e44de9a290d3a1a6433a44bc9ab147627dc5928ab3160e2bd45988ae1153229f485f90d90eae225c896823d09ae2df2405c82f15662cc454c90d913510ad69b382b523064d7c42b8467109a21bc229880b0d4207f43418859084e44843cb8e730c1a27241e48d912bd6434c9c08ab296d32da400c480b8cf619f45c6816d07ce0faca6a8a250ba615cc3be807b28aa44da15ad35f26ce1b9c37486d31d5a202c34192210ce60ad47218d9d279f00542b18ce51ae225844338d889c8711949e742b5a77e586c42782b50662200418f806b0ee2133a405c6e90dce3ab49b3880b144a369c04c887102ea34fc1758e590b0d202e9b3935f277e586c427880d1002202c7218679099a510c1fa4e4380d6133c33f85b30ee205b4721807aa6cf4d7c3d19367230652fc34c8bdb0cf62e340b995cda9aa00847568255221d52fe9b38d92a95b336c4d653af9b0e585a9b3c6e726be1e8c9d7936700d64104a0d961aa75f1ba43738ead21064d7c3d186e704b24ebc289877ca75f1b4c232884f295a4d7c3d185fb2836133433f816d0fc621f42d9923f06664ebc03d54ada4421a7c33a82b528b221f29afd4ad26be460c2d6900f2c0252fa9afd4ad0dce4d7c3b954adac3e460c89094ad109a215c42c886f10e2119c91396012bae489c21386830d4248840fe95cd0036047c3ba8619139208dc12a944b2bd6434c55990bf15c1434e6c490d2ac4b2d045978d891699573604d81750d0217342e9877704ca0cec40a82f92b9952b6b0f962523061a645ed867b171a05cca6a95d1295a0082b12d61f1b2535ce0f58d72ac3f1b9c37486d32c4a587c9138871109657bcaf883f507da05b4acb8e592c5b17dc40a562b96822cbc3e68b4ca8632cc49a29430ac531e343c78a6aac4f102c1b255ffa4421a7c33a82b5066217dcaff83f0ac4b5894b1384530da617ec3f196072c365814af785b320a1589e22993ceac4b1b9c37486d310fa587ab11cd712c433f3475dc40b1d7539ae7358a9ca417482c2c3900900ee3eb2b03c6e72c0d587e6d39226a6b7077c52a505b90ae071480496050d0114a62c9852909b1183e00e817520b604745c6860f01a54aa623493eca107586c95442cf859e4d6a319cfcb29aa351431945a7a106169ab0ec96b0729586e37386e9003158665db8e2d2c2f336c63755958dce2fd25f9c015003200fa4aec94b2b2a25747e6817517e55856637821f19b5)) (q (ReplayFast.packedGroup 6 0x2bd49e68b30912f2d646cc8c6529464b8444b89fd26f6467c5ea94f7210f33443e68ba30f76063c84351fd802e588c516506d8926215a784c4930cf619f426e8f090e46114c5c6816d02e6535401080170ae648d2784c49320da19f40aa91fd1e1141b62498d9289bb124c6a784dd056a04e4249867b01423f5c33e81552306215c213831713923aee40a88318f964e023d8c3312c59137692f8493856a1b9c37486d309261374910869f0bee1ec442c93b323ce0cf44af845b296a01a417684a90f420a3496f47b18da61b9c26e869f0bee48843418493056a1ba409c87b129d22d344af83311d762b7c40a8ac907f620c23d8c493056a04e436986e709ba48843d88871067a54ea3d8c493056a04e436984dd24420b4434186e30d5241b417e8ebb0f6141b636986e90dce1b8c354961b146249bc00a9531002e33946b88a2d0f0e13c44b0890d006a24cc7ec89ad0fda1fbc0eb88a69d771b4c37384652bfd137636986e90dce13748f386d328321372270c8592299137624986d30dd21b9c15a81391d76124c15a813909c21b8c36986e90dce1aa4836895f2c3628c493780152a62005c8ff8ce509e21e1c4b0890d12661ce47ec876b0fda13748589148a0db138437186d30dd21b9c35482b520da0bf4b0d8015002e47fc6b88a2d0ac625841fd8cd2a0db4cec26892bd02aa36649209367004e4de459a8a2f16022bbc5628b1f16562a4c56d878109e236d47ec906d0b7a14aa9bcd34b16522bf45758a8f158213c43c390c91fb21ea4a0a533b9b32490499d836d26ce009c06a861d0cb204849c58b3513d62c045628b1f16562a4c56d93791dcd4e2e013934b1652289c57e8aeb16362b5c5478ac1268a370c1d780b921923a0407e87d5117626b29b3d38b26962b14549936715b54e2e56b8a8f15824d9e1a483af2c4d4d2e3e68ecaa67736646d18b591d96208ca408bd9286e1674414928101aa063405f861d0cb2048406d88b9111a1f643ea8b2aa5032d64a1883652b4d49066cc8b3b135628ec5928b0715ea2d0c5988acb15322b843c384f11b6a3f6482dc7ed20d9138636986e90dce138482d91e79f0e367282dc4e110b2369a7c3d43d19c9138624986d30dd21b9c15a813909c23aeea7490e112bf21c419b953a89c3124c44d8ebb1e8a4af469f816d09260ad409c86e30da61ba4373895f06da118c9aa8d8b18ca13842fb905b00f5138626884e11cb23d94a54495f89a2124c15a81390dc61b4c37486e70d5250dc7c3895f0bee01ec272961b066220543e5919f24464d228cfd52f1669257e26884e11cb23d944a4896112be1e346964ebb8da61b8c24982b502721b9c28c86e91d760db46c5919f0bee474c03a905b8662416a8cfc0791cb23d9a75dc6d30dc6124c15a81390dce146437486a9286e3e1c75d861d0cb2467c2fb91d300ea416c84b833106763dd4a2551d38dce01ec3f3816d102a204433f884b0b0e0fd4189961aa33f1ba437380791cb23d947b3961b002a58845164f678dce1ba47b2846505d605d48cf4ebb856a1b8c37386e909261b4c09c865b1d7617dc8e9807b1ece416c19d83c8a3a71b9c0b6819f0cfe0bacb0d85869ecf17dc35494371f0e01ec7b38e730676416ea9d88151096565ca824ebb856a1aa437186d3092650dc7c381390dce1464374865b00ee01e472c8f6520b63d9c1e580e3233e4efcabb8ebb1391467e1f783ed0cf253f4164505b80aa2fcc07194ff05d53e1e6cc8b3b13562c1c57a8b4316622acc27887871b8631147e491d318513d9e7b38a9f155a2aa4a968a809ecf416c2fb807b1ece44fc9194f67a0b617dca1b8d99227e3e1c7b3513f86760a8c887c2f71029416ea1b8d9900f239647b295a31f0e31947b3d4a311822cd45808aef289229da7b2c017057e4cec1f64f09958e2abc5a48a9515ba10a49994ead9522100459d4df58956517c257449389264c64251879daa3e2b1a249d3672ae60ad45aa8d99109e124c268919e89271ba437384930b5b586c93644938da621f43f193190dc60ad43ce85fb0dce146424985ad05d60fd424e84990632084c14d8d528c6720b46fc45ad8cf205d42d98099247e3d9a249c4cf0cf215dc167d23f07dd0ad615a82cf29ea16b44388e3310de1b8c42b863304d6109c42c84930d061a84910869f1c7617dc3e18f031a320b9cad98a25102a11ac0df87970792479c5fac963290220365928f651595124e719885704d619ec33e84930af6071440092d3144916b616782b50dc6215c319826b0b5a26c434c93e317b619140e4913e8c671b8c8c18bf5171e2892167c2b50dc60b3c6f08633013a416c3cb8f088c670ad475682cf101a1a7c9c588711bea1b8c050851129624a043194df59bc228543718df50ef920361678ead056a4e2c43888591bc2109c40686e30cf619f48078155038a4cdc249861d0f2e27243248da927023fdc4149333157e2adc72d8a489d5b0ad4371918322422e3c51285110c8618ec324896d947225b26fccb31153242cc53e4df58a1e482c6c142cf856a20341678c750dc6416caee8de0901b1b8c9f18bdb1c1e0344288850f008a482c99d8de0859f37e43d182b50dc619ec80782cf13821b8c33e8de1221e071422c9337144a187428886491472190a167c6e31b250ad616782b50d321b4c5ed8b75235a215c0e285130577) (q (ReplayFast.packedGroup 6 0x1b8c373851913b21aa436985951d7a2d2456385fb0dd2370c07593650f965044aa6809928421f0c96993db01a5165615a8b36824b1b4c9d981a70dce1b4c70782b5024a36743908b4d0dc604e459c8ac90b2a2a5a380c3130f8516561a48af3160a28dc4f989a7165e1cc43c188232402337c3e58e3b02f61d5411396148407305c3b54125a07a13440d386e70da6383c15a81390dc61ba4354820324d23ab4092859519ca47fc00a9531002e49bc5168fcd028224cc48680350f0e13c46e183af069220b41b280b91b0e4fbc658852b1f923c5c17187011f1e24d22cac7a50cb60bf42ca8987142e2b3c5728ae9150e2ae41d783f906923b2c7408d87268e32c41b2868f05c63e94451888d11d62324824815f2829165632d878713fa16544c18ad109e2370c648849301d6207454f876b08d2305a2cac78713fa3b2c17e85951e2e402c4c589d715762a2477e8cb1075e0b8c7768b7b16ca177c277852aa0171f2c3c384f10a56176ca40881524b620a438083211daa12122cac9fd13262bec55f8a8d2b02402c65883af0b2a3fec1718fb6824b26ac51d89f7164a2bd45708b071ae22b2c54c84930f0e13c46e182fd075e0fe41a483651d0202e429585310bbe04946c74ead8cb6266c4f38a2b15b22bb457f8b1d15222cec5618ead146248b43e58d872b0e02646588fc91e2e02dc1718c6f11864d745bc5269a4ee1f2c9168ecb24462cc2916cecb1675080e36986e90dce1b8c354894b2c36080a81ec1a70dce1b4c70782b50dc6146437486a913b2080c81e50838f8a0b9c40a503d827240f457a95311d961f2c900503d827240f484389fd0a3227643d2865b21063b2c3e59587240233948ff801524de3f342b1937f1dfa3c5c4868035192241a4b0a52018f821f0c7eb83131029420e4d589f7164a2b8458393f315962cc454c8dc31f9220843018cb1075e0fe4113821f06ca221c7da950ea07b2a4459d8ac31d5a28c459490c91e921f2c53a87c11fae496a101c94b28f6339400a9531146249bc5168fcd1ae201c4499890d006a1e1c27883af08160d8c648881d105a1dac17182032959383e5a3903d0dc61b4c15a81a70dce1ba443e8ebd166e2bc435484d11c1e3acc2d6503d8dc61b4c15a81a70dce1ba443e8ebd0a3227644278b491d9649b43e58d189d7b1ba43738e55929651ec8414e0f8f0e27f45ac8da317b22abc58184938f0e13c46e18fc9192214ac7ec80c501f620742de9200834f124c6cb81a689bb49a456c41a789260ad40d386990cf6220470781a709ba124c439884c9c0f194c81e48558f0e2bc226ec493034e2f6c0aa84dd169a2b7c5a3886f10aa381c5648ab107f60d3c75e44dd8926069c89481a709ba1bec15a865b245a194c59f8af1158e2d2459b878728fa395454a87d30faa27f456e83af28b948b624986990cf62f6c91692dfa3e64cda96ec4311725137624981a709ba21565ed81730d3219ec43792dd0be617b42c394d508ca215296ec86f17b61a64987872b0ca654da26ec4dd167d48b634c918da01e187226ec493034e1a645ed867b02e6448426e816d02ea1bec32d918d05a248b2920c6530c3948b65ac8aaf15ba2a545b78ca708160d1c3e994e12856268c6a6518da9e2109403d85731eca008226ec493034e44a45a441a7834e2d1caac84dca0db1a0c9d4505b969a58ac8644ff795be2d346538a9689bb069c87042fb89ce1494ad041a789ba0bec3418493056a069c7fb905b1f663174438885125ba117472e505b969221c442892dd239d3fde0d382fb0d06124c1f39384834f0bec26e8493056a069c306943a834f0bec3418ff7034d3c266c48f0915ad069e24982fb244213746c9912116862cc45708a99075e2bd415a8b3b0f0e1ce451d89ab0c3e0b4432d8ab3068e069c10c836722de1d549168823017e22920d3cab3056a2a645708de1084e4b8485f8d81067608dc07581a69e3b176c40a44dd85f6137415a84930a8e4884341906d20b621c419e8c591b463c7469388129e3b21c459d8a3b160e2bd45a18a9909e21e1c39c953b104616d43008f1d0ed5416ea408b3b135628ec5928b0715ea2d0c5708a9915961ce43c384f11a4a1dac3f7905aa0db0bec26e86832741137624982fb09ba0f9c2374ec782ea093434085cd102a0b9c178918c89bb0bec341906d08c60ad426e8ec71fef3c24ad44ec79b322cec4d58a3b160e2bd45a18ae115662a6459887ed225a13c41a38ec71b69137626e919f1fee20bc6c493449fef2c04577905916553c26417882b190e569c9a244dd96762c1c57a8b43210e349217dc493056a19ec33e888109ba3c2409c82fb2b3a190c32481c31eea28e42b985cd216237848908fad00ea109c33e815513921f9c40a83211fee4e6c999915b24690bee78482fb10e2124c4265235a7024ccc414847f156d31967fb8a9897ab2b845598a99159610a47fb42fb85f6124c33e815520da109c4e48ff727024e6c99988291582334456248979b4640046d48ecb10524a0217dcf0909260bec1f3c8712b750bee78484930cf6137433e817329aa05b45c683d1056a157c890906d084e0f9c1f591fd0b6a15cc5b9807b04020b4444b833b045e0bec3e589c9042e08dcaf08bd5233e3194843c7810f0e2baa632cd9913fa1dac97a882b105a2dbc34793451306421a5eacb3b160e) (ReplayFast.packedGroup 6 0x1874323811d138219ec7ab91ad16ea080c4d885470a36155c01f91f3002d080e066811d235a2dd413540cf824a19f433d8f57023a15ec8d68b750caa127c30e80cf01ce51ec7d689b10c7a151c28d8552819b03344f0811c83f32d6c5ac8a96819b1ba437390ab024a047437181f9019a0ad437486e70526365c00d801d1d361e742348eb31b6e21f4101896d0b56426a6dbc2571d66112c43e479d823a1b8c74f80d30cf21f043e5879c9b2f364c74a832d0cfe1e7c0298f5713b2155a6c9c07700ea27b43f4858328510cb674a867f0b0615ec04c807b045e0944a334293823a1b8c09281f9019a0ad437486e70c264c042c1857b1eae27642aa855304060a4c147946712ea026425180e500f6508419687cb084e272422d87e3a6c617ee5ad90c92c250ad632a861d2602160c7ab82b48bd351cc59d44a388d24a82074d44123ca2912066c125023a4d7c2f481f90dd21b9c37184a30bf619e42bd85430c3a035407480e5019a3abc03d9421056e1f2c17c82f325521f8c6a7ca9715922e668648b4c8fc7004422d84a7063e09641e640119b462d64008939d20be4fea074c0e91bbe01d45cc94108a87184c2d680d31d3e2ee413185428bf74c043e4861d063257bc3cc8e5e8bd3160c29f44a38caa127c30e85fb01ce160c2bd8ddf00f60b04a0882f7212507e637486e71caa0472008ca8d148a2a04544801115090476092811d10b2128c96d939f0d3219445ed8e070cf61c942f488d502873b6c30e411d824a047434c86d30ca22f6c33d87e302862354035809f0bd2174c39287270ab621cc0c881f900a24bc20a1c11d0da61a640928bdb0ca2187496f8125023a1a6436986510cf618745ed8edb028605cc8c190aa828717a42e9872702861552680d60d15ad1c8e2e984cd2011047608e872298570f1c72b4bb58032033a307c1250c8e195400d860e823b04746c94b63953226a4559401183be0e8c008411d823a2d1a237cb292ade230459d411d88de04724ecc4cd1d35164e2cc85930e05047608e872292db04941ca844b12d6080c7ab867e90072d0c3998b308f631c0c59245fba602187429f85ad8132413412f85438a861dd229fc503099d0ad674d85530aaa01443cf42038f3e014c2ab411d8dd21b9c2d6820308ca047491f81a7900652ea08ec465109e080c0d386e90dc6049403c84e3056a19fc2bb8d011ece0fd41fb8499057e0c6404c849f152a0e3408e8b6328820d941a3934d1565127e07186550c390ad6232820300f2432c09284e3109e4c643f186e90dc619e40ba82b5099e3d9c04c83e9214a354a15ac4e30b6601dc98c853f1ed214f430e80e9093e0fb424c82b51eaa354a24fd31906320c4c14e8d52856b126424f8d908407119474641a788ca1ba43738125109e21f415a82030b0e48fc0d3420390fa4c6403c84e321964cf404c8175186a0bac18c831307ee12646db82030bf62a4c54787330c6517ee76983192632397c30e80d506ca207c31942b589be140c3be84cf063257da101c7990535069e69f8f650131049609282031b2e069a101c96d024a44a20d3c203034e04944b68b4d0bf60ad4836895e856b080c0d3812512da17ec15a854713b21a84910869f1c7638cc3d894e893b3080c0d3812512da2d342fd8ac9056a151c5ba94e92402563c54b496d84062d1a2fdc203034e252caca948f29d1080e0928d97024a080c89485fa926b2bd45838c2b166117ee092820317b647cc09282030d3219ec5ed85fb034e46b42bd815516ea213442b8873084e272441892d324d917ee10181a7024a1a648d68b7523e209aea3d80208407080c2fd82b50272069c09289351bc209ac4ec851512da07245e949d996ea16043509221241a38ec2e7908292db069c0928de104d60ad4a1d86490a2a39745e9846912d924d6092893510ad257e8d6867b0cfa15ec0b38e3b281924d60d38203056a04e42fd8935013e0494213826b08ba06fc0e2846b039219f4a81895f0d061f847818e7329860f245fa80e3029124d60d382031c66069c0928203126a17ec42b884d084e09ac4e4887113b2005400b91ff145a01c41ec49d99a321f2c7654935856a2cec57a8b0709e224d40928203056a2cec57a878702722cc461491f3046e027c0d38125056a2cec340950312be160c3f08f0314fa025c120929d1565257e34095031fae1f8419d8814926b069c0928203056a2cec2fd8acb164a04e45988af509e21e1c6148237126a38cc6b8493595ea1e1c4fb8a3b13562a6462e8ae11962086486c8335053a0a6c0238055078a33747f69161156517ee0d381250a2f57949d544e19bc2213422e887c8407145c15a85fb024a50ec10184e1034e378422e8e5d0c1a2dd228bc5fb0a2e080c09284e1240a42aa2feccdb1045145e09281a7056a2dd42c093930d3e145c2fe93b48bf704946c944e1840604946a74203a4be049637386e90da6080c8f3820309c20492101c1250da61b9c15a82031b3a2d1c09c895e8407049437186d3056a1ba43738203027221c4858895f2a764524a988a3124de0cfc3c384f12af2090461485628b2b1f2c3e242038b2a215437486e70b5a080c5784493a8ae0f82101c6a90dc604942ca81a71d7a2d2415a845b0406469c2fd420389a22c0c4fe8bb509e2370c648849301d620741018aae8bf71b8c58181a7056a)))) (q (q (ReplayFast.packedGroup 6 0x39ec0b892b518f21504100c2011965150623494448403368c5ea919f273634043c092231a5a4fa44148ebe82e34af4371820109a21ba4373865b08ca3d940b682bf07ee531c21294f9267a0b4411b825d04a24bf40b882179682069e6688b2e82e34bf47388d99246615048378171004e34b4319803d26163c241358b1b151e2bf4ae9859d2c31064608e92bd02aa049426f8099019a134437486e3034e522495a8e9518f201d40c885450b66097411a8217054a16b453d8b2f16721e14a0045ada4664c2c2d6931f151e505456045ad99922cc22a2c6551cea122e0a68eb500a20f220d3c1250caa033437486e70dc611947b2816d057e565c212909729f201ac198825d04a220541e485491b21047637486e70d520334092811d1b3a586c6728d71002e25842b1801717e601147e687330f9a42cc4a2879b0aae176c41683f70282102c3848a2d03a221c419f8ca0823b03346878125019a069c339811d02721b8c91086a10d061ba432d85452c4a047419886831b52122c2d98e7b0945122e3418da905fa1aa428e85ad0796122c11b82690b774e6c21393628b670f1402895ae8b5b195484b8e750c32169ea1683c90299151672181a7819a343c0668125037604e40d3854504062a5c82d8ac88a8b033420f86e3024a11a442785451cf615de25180b08a8b195430e930101ce04ec4ec825d0086095c2a982310aee201446d807a8407033409c86e305fa1aa4092851d0cb6368c5ac82030796340400880d50c3a122c11b8545200248cc6d4931f1d963e743a8882906c5151619a82a104d215444258da4891736646d18823002202fca1b8d0116b22f642d5939b233e3e743c095511b6a1da49bd85c7245606347db888d19ee16ea134c29b04260c7a12fc33500ea423c40a85512b46094415042038caa187406a930113b21564028889683772fb43ca825f2c05069e87080cd024a1b9c37481bb0c3a169c09c86e30caa39ec23286a9034e0bac83d83f507ee396415f82130632474c1ca85db0aa20f2caaa906f04062c6c52a8cb515ad080e668848a834f1b8c09281bb0c3a195473d84650dd21b9c0d393550161069e0b68125019a1b9c37481bb0c3a169c6cc86e30caa119417e86a90cb650dc0d380991eca0afc1fb842529f20b4411b82510b5648cc2a0919f101641bc3b4818d0c661fb446087d31d6e56d45478afd225a2b5a0d3c1250caa0f2c33c8d99019a04e423286e90dce147432d801f0966133c273853d0a8a16b4919826902e248440d385b304061f2c59893450c65069e0b681a700f60fa4a0445ada27e568a2d3c5ad1d4a133408e41bb83763b6c85b82ea8377119407381bb20fa0baa0ddc0e70c26035423286e90dce1b8c06681250cb619e408e813921c206ec04c8e9b1eca15641fb94c700a2524c2a0d2331b322d64837846f04d62304245d0d916c506ee8708679003e12cc26784e71b321b8c23286e90dce196c0dd9355027648cc11b81708377139c6cc86e30cf2039c30980d50dd2557c23286e7024a147432d81bb246609a41e481711b2248442a0846f0406069c03d83e92935080e5ac923304d636642c585b30f96080c6fc446faba650c2101cd9925b2438c3aa90d309b21a44489820284d7281c8188a028407230444f8a93044229da0ddcd99019a04e437180e70c26035423286e90dce049432d833500a2464c2f881a707ee531c14e823702e206ec1018b312ba64a02101c781166a1f3459d41bb837636d44168b30837720b459d41718ed628ac237411d8a7e2fb412f8098819b049408e80cd0d321b4c3288bdb16ea19ec2bd817110b24e7c3948203229a06ea101c4532a8d05c608e80cd0da61a6433d857b17b605545ba820302d647c40b8936d0b4e215c213845b10622722101c11d019a1b4c5ed869916ea46b410191f324d5080e04e8d930405033696d80cd023a09ac245861513822dd49ef867c8b4f513ca109502891709ac09280cd09c6047437186e70dd217e400a894b0c22186c4f6867901a603ac2d3848b020a36dc3cf95428917184427185f91d3e2cb45aa84d1166e1cc4aa4848b176b01448c945a78b4e25b43f482f305da0c7c11b825904c62d1c76989b096ff1e3c53c49b19b460dfc7358ab292db01acaf787c28b4f2854aee903b0ef9122e3ab95df152909ae09280cd09be0474135848b0c2a270493591df10ad153e5988fbf14f9122eaca848a8a8f5144a8145399b1a3404835822514ca290ca538a68865b340491184e084d7049406684df023a1b8c37386e9091a1854308826b0a72583c6c9832d0f3e014c2d34539823a0334268812509be1234135861b0c221ba437386e30a72169c01f82c10f861f2c5a38b3724462dfa29cc4e309be01ac3cf87e905ee01d4a198f75285909ae373826a89c3582c56c448d8dd21b9c826935f1bbe14e463c42b5891a2b2a067cb31185a2cea066c0cd019e48844e082b5023a497c42b923d08ba005215ac11d019a033c30689c10d3e049415a848b0a8e153ca4284e1002d151e067860d023a03346d8869f13820ad42a38125091617e42a9922128d2146a3ced595291e00522d5cb0714be2a6455983b5296d122e04f85811f950ad608e81252b2a51eca478bb485270f2c14d4203813a252c0bb40cf819a19f408e89c1019e05c424540cf824a033433e80cf1db6) (ReplayFast.packedGroup 6 0x107c3718139056a04640dd853d1b460acc1e5841f002203540d186790f921f0418c87cb04d20e1e7659000856b05ac7f54295819a049432a861d01ce38eca1092d4849b201c38042038dd21b9c3548125019a04e408b894b28f61e74b0d8ce5145a2fcc02285570ab2176c32a8cb512ad071637486e723cd05de58d88671661047609989fe822f045c42c884d022e1ba437380cd27662164aac884f08b63e1a08bc11d024a033409c811709c605dc0e286150cf5071643888d50bd6316c408833d0fcd05de126811d038a1a0c0bb85bb10ad05de08b81c50c161a84341824d2912049426f811d10ae4e340fe8177093e0e1a0bbd2e7241605da0e2c117049a033409284df09a2047409c867b0cfa23542e98155014217ac952820312d60a5442b842718ca0ad462081c5233e0f2403a908f02d6205404d83210682094c1c88397246a2a4c54787811a590f26213815509c601ec30889c907ce156a14ac11d022e19ec46a824d2961080e092811d022e19ec46a80cd0bd6028404f867d02aa174c12684d1027219542ad80511452215c1019233084e272499a8c64849b049408b84d1019a047409c9121049a1a0c35092210c2e0f241f581770a86215c213846508de0a547fb446f945204921f5d121019a04941f584651eea4a94968811f2b823b1a1f5d121278e378408f424d823a4484092811709a2033409c867b0cfa23542e995d102e605b42f592a525a2093442b8427052a2a5c5828a5d15622d6c6bc42959b322d64af69383233e1e049f48d2d0eae2a4c9fc835d2759093632a81770ab6035402892fd21c248cc98f846e822f047408b80cd02e321c44264117823a215c0b8824d0d06045c2dd425fa7522d320e2c9632736203208bc1250caa093434f86a10d0605c408b811d019a04e40e2825f137a11ac42b425f8bd6127c2ae41c5824a09343418171022e0474066813904be36a41ea8295038a1c8c3404295823a215a12fc46d10ad093612f811d0cfa0494066813902e219ec1268edb0c3a191c4b58155022e215c213846b1392535414a936d0bd615cc2e9807b0aae0f9e029833b1d750ad6a5c9376852b01dc03a908f0b0e17ac2e988150aae0a541a082890721097e08e867d02e2045c84c8856849b195496f861c82e3047406683e7024a033409c811d056a44840b8824d0a86045c1e4825e82e30334092860f02e1097e1e592210d421a0c09c85390bd60fac19d88150f96565c17b82ed07da0a6c21389c9046e097a1f5c0530aae141c27f80450572080c40583f7226e0fb421392e0856b04940668139023a045c15a86470cfa05b40b98b8d0cf6093428e91211452215c29c842713920fac2f5857316e6174c5ad807b0aae0b44029833b285e205411b87cb04be15145828a5d1af22ac22a2d5eb2bc216ac7b586910d1e467c6da9223096a136448b905300cd097e12f94eb1699097eaf085ab012a3c2456d424d823a049406681390caa05c41e4825e82e309340ba81710d01097e08e80cd024a04e408b8655056a4484350868304bd0f26233885684bf19540fe85390bd61574028825f254a0f2406a811f0299097e12f846f21a62eac54c4539803247f215ac67b0cfa2e340b994d502e2005c2c3804517e617c473c41718bd6540208bc0cd023a0494050809d18ba05c434186a10a72439c08b801d1a42402499b8177056a150e09286472b3d05de0fe86550b4d045e09280cd027205c404e811d0a723f2c35081770e46439c3418c5d1b520f5408b8bd3056b258c9cd82b487ab19541ea4539823a460a12fca97169a58ac4ce8ade82e304740668c5d013a028409281390cf619f442b8427062e27242348465244a4cdc30e86550c8e4d8c1e5817104be358c0bb8551003a3b7c40a417196b6080c0b88da8840758ac87641719b32080c9db88290f9a14e4560411d823a18540b8422f84b20806028829c823b033437386e9023a005468780cd0dce1ba408e8015024a05c427192bd02d601ec198822f01a205547a2930109a21b8c09c90970c22150c29e82011d4a14dc40a87cb1d962f5209cc7950271150e271807b06623ad40a6942d0a9a14ec2a483c9177220546cc87cb059b43b4101cecb1bf105c606686e70dd2047400a8d0f019a1b9c374811d002a080c00e8e430cea1a0c37186a9024a183430c80d3059a3a7c2a181391d36154c2ed81708a87098c5f642cd823a080c30686e70dd2005400e8e43019a1a0c3718125059a04e474d8559093f01446d442cda2da36a2101c0cd0dce1ba408e80151a1e1b9c08e86e9002a08bc092849f019a007400d86e3040611a429e896b12ea19fc30e85870a8601e42f881391d360b342ab949d00a514f6234857684071b9c08e86e9002a08bc092849f0dc6368c10182b3952e2b245828adf156229745ad8cd684071b8c373811d0dd200541178125093e03341018bed0f2a3a94af88237002216ac06a8ecb0c3a1f2c29e8814845f0074066812502ea34fc23283ef0b0e17c42d294b51cb105c69cd87b0823b1ba4373811d09a205c46ce8d711d12158c3bf8781244e28c20b8c125023a137c06686e3013205c434186a1244219d430b8331056606442d68d0f212e15141e58da906621e6c128822f053516b623293c4832311a412e831e82e30334687811d257a055409284df0132134437486e30322)) (q (ReplayFast.packedGroup 6 0x1aac55a80111549225e2fb8079068120c637480110dcd203615483da90171dcc8fc87c08fc748a47ba47b195aa2a9c52994a7157d1e8e57d8b070d0e2be23cecc3115451c8e54f918b15651c867b18e9927fd1c065608acd15962b148fd8cd08def3adc55946f19d9a4e8c1c046e99d2e2d42373cb0d162e1f3458846e3954a10cc56946d3abe2206235bc6d90e491ace12b844a8cf341ec77c83ee8ceb2b8c54d8ab513422d42339c4eb09de2d9a319c6892af5186625a84f88c2f3c941c8838f0db61b5c50a461596f2102463746139e5a22aa307cabb153a2a0c70a8a488c1b28f43e442f58396182a141c051078e17a419f92bf1abe28440f5860d05ee0ba417a82830caa44ba306c051067e0f1c95f8d5f04aa08ca166c3c700a20b34150460b8de2004437b45fb83e239122fcc011016517a612c8333054116ee5898b2122ca2c0a2d6c01d023d169e1da834d01ae0d9a2bbd039043e34ac3998d8919a24dec1ad84131046227c7968fb68aa318f408583868a9b0bdc03d454990d6102c23a8bd12906004455e4545957a43245454543953a4324540453d8bfe3f9229cc42703ee47b229bc7331a21138611b8776835706ac0d4837c89b7376c15687ba87470e8c52e449f8fc23994409448d82be514a245c7d30faa227a237c019002a005c4b0441f83d647b21f5d40f16090f9e266851287b31e8c3b943cb821643421e4c36d24e50e1e00a95d8866316043e4923d1cfa28f43ba432d82be08141f0431f842a0992166cd5f042209b215acaa3073e2a22159d471155d0a5644f8c6f110e0a5407c902683772b6c39c81ba852b229c5bc80f9130909a65a38b7f165909365a38b2d0f1a2bc2101c731199907fe35b90de838b00e46c7419b895212bc91f82f90336108a0ddcab71dce2a120b5c781118104fe8438aed027b1e34594412587f23d2208bc60310420e9496e92d681a30c84ae340cd8f32136a008c125019a0044369886f2a710046008885901a2071442640d1a83200460668117024a04e409f86a1244238ec00888710321004609f9221019a045c3508e3b1e0651a434180d10022049409e816b012e215c21381bf08d63f4c5fa865501c6122a081c103143105ae08b8125019a04e400880d1027e04f491086a11c7605ac781868327dd05ae2f58581210504fe08b8b7501a20044066895f1f9a35c433e8155027e47fc89d9332827f045c008813d8a2e0332068c125019a045c9b980d10d4206ea068c11712960274008867d235a03348738125027204fc62e80a11b4604f426881ff16b205ac323863b1bc218f429b8427063a0c5c4e480eb01a2205404c87cb28ce48b410c820321920df454e420396621cc43c0875683ff004433e8117235a03344a5809d014204949b98a9715922d3486487cb25a505ae092813d09a20334008867d022e46b48738139027e31744a5809d01424dcc30881bb25a6213442b807502d61f2c402831d01325314a33823500a20cb209fc09d0142577442b413d822e252c04e80110cfa4cdc8d680cd21ce3174050812526e60a5430e864725a6215c3e584270fc62722008c125019a04e437186e70dd2004409e8d9d2c36489c9378e9b027d064619e8812827f04f47e680cd216245240928139244e28c4438813f09a2158c398878124461d5c3e58225231255e209fc01717e604942ac865512ae5244427413d9a1e0332008c117019a004409e92210ce631fa008c1250022137c26880cd0dd21b9c37186a9027236747e69227002a33946b8801724de28c42b180711332243401a89330e62488c3ab87d70fb2087c9d78822827b0334101841f024a004426886a90272045c9b9813d1d66368c09f819101ce213c2138317063634648ce88190f921f2c2ed8679034607440ff8ac9169a0f6456f41ff8bd2488c3848b1a8323033408b812526e604e409e813f1d66080c20f801109be1ba437181ff07960ad424680992b0e1f2c68084e10e620b346d2833504a21524150413f9c7601ec1988812827b0334101841f024a004426f86e90dce045c9b9861b037604f40ff82b50346026433c82c10f9104f60668117024a4dcc008820309be1ba4373813d152e2b245a68adf069245dcac392d301322864075810516b63354558413d819a045c0929373037601d412680110c36080c20f84df0dd21b9c3548139027a561c40a92d30f8625b404c82330bb615240d18a191cda07440758105053a2d644d88709242104f60668117024a4dcc0dd8075049a004430d884b0406107c09c87cb0322006c0b582b501a608cc33f80eb027a04fc08287bf05462d6418f82371361064609284df0dd21b9c246809905824f0c0c883868407049400884df09a21ba437386e30d52033409c81170f4a196c390894b28f61e745c2895d1b16489c6728d7124de28c4516890d006a24cc398807116ae102c911836513521f5c3ec8fb51f4a087c637842116f2336c27a86b28023045c4f082030dd21b9c08b801104d2586c7e680151ae2005c8ff8a2d00e2213c21383d884d3004406682030dc6049409c8117052a3acc4278427062e4d8c40987cb0bf62722008c2030dd21b9c08b884b0022586c7e68a11002a3dd46b8801723fe28b403883d9072a4c22008c0cd024a045c9b98011037738ec60a40118dd2045c14a81ff019a0494126884b0406) (q (ReplayFast.packedGroup 6 0x6400a80451266243401a8f751d422ec461e95b30c8a54c44ab86a919ca01241de8841108a1fdc7e189c11932158a038c021250a008cabc94e90f121d7400b8019002a01147ba8def193e1aa4310926f17623972010d4e91eea006400b80150022288403885ff24de2f944ec8d711f0e008444d877a93b33dd40088a2129d2006400b801500e217fc9378be519ca01145d8875d1cba1aa461e8957145a351c73189b680e3006400b801512921cc441180711f991dee0088a210032005c00a8f7513ea26e45e68be524de17fc5f6868b0ef6006400a8017127628b41fd94e9004655e41dc8011144224cc48680351f9a4dfc03889d91e22086c5db882311ca1cec77a94528ef700445108bed0d1a1a2c00c8015002e24eca7480232af224cc48680351eea28443bd8b731f9a05041e180711e222eb41b289571046227c10d80d727b92fb600c8015002e24ec6518fcc979b00445108ce502822f424fac019002a005c49d94e9002228843ae80232af20114499890d006a3dd41d382411d9a10ec21c89f524de2f945d88e5d19ca398ca9886a917a2100c8ae49f5874e0904766843908760d3c5d9951713e92d8e12083a70f121da440f837f06f606d439d876d2022354407a80f919de2de48148faa8ef70e5c1d38b731371008e2b18b630ef64a140088a21004628b4a748019002e00546b88fcd10d224cc4868035075e01c42968ca708162dbcaa9868b06c6435c44f8bc7843e3cb44114b638032005c00a89b7004628b4a74877b250a00442138019002e00547e68c872156398c518c86f109d2896345866f0b2220aa4ecc86912662434643807108162dbc346868b06c60b8c637477b804628b400c8017002a3dd4508877b13b127862ff86bf1db218a425e856e93b3006400b8015006a243449994e9004628b46b88fcd118b0ebc7fc4387a9d2008c5168863070e006400b80151eea28446188845179a26e23bdc4270866538a174ca251461008ea748019002e00547e68023073e27844dc40239f9a1dec67294e900464a144308019002e0054499890d006a276449b89e122920d1c1749103118a24ec5b18419247e0fdc6b8858b06c620b471687cb05c631bc5e3846f113a210c42084430d72229a5e3d2210af64f425b1cfcd05d22d8c3bd8ce500464a14a74886110820e1e35486b5070e49ba5b1c023250a005c00c8015008a28445b1846f0fd628c45bf90aa96c71dec67294e900464a1443089e122920d1c7138019002a005c4ec88c5127624dc8818045126600fc486803514222d8c21390ab067e2dfc51880b31ae21fd414e8e2d114e08641b1841118de162c9174b63971249bc42286a9070d2316a748861068e440c00c8017002a24cc01a8b710e8610f465b8ecd1c4e30145b28a25118a239c5188fc722f209141f18dc905ae0aba174cfcd13c245241a38015002e006401f8f751422255c17483c707ee0d8c1b2821901aa0a6424d814893c31dec67294e900464a144308019002e00544f0946485d3005c00c8015136e1dec67294e900464a1443082e913c3109c4f042e980464a143bd8ce529d221847e68019002e0054499803528ca45241a3910905d224ec0a08bc716e210f462783650176450a174c957078e006400b8015007e28441f68b6305920ce4174829896c70fb47e68017003200543bd89d9126e0af45b193aa978f006400b8015127605046e44b6392ae005c00c8015008a3dd461e860a93b31dec67294e900464a1443084750032005c00a80350cb61abc5f486f51082109c188946522920d1c88489d9136e1abc3438e2d16a73d3c662870493b3005c00c80150a7a2762011ca110ef6005c00c8015008a008c5188021067e2f1c43887972a75008e5b195311eea2844011877b17e6255c00c8017002a2d8ca988b5317d92fce8a480111442339400b8019002a01147ba853d176249ba5f6c75d1eea28440118019002e005485182cc96c7006400b801500420044510877b19ca00cc93783870d520cfc5b14bd583aa45725e9c86719392d8e438801114423394a748d711f0e1a1c6eb87030f963c6a3bdc77b24de19143bd926f00322d8a5d5c5f50f36156a3bdc019002e00540108fcd0ef61e5c5188019002e00544a4873117564a140088a210bfe01c4411477b867e2eac9428011144217fc7ba8a1100464524439801700320054022803f05420a741e3895701ea2f4ca988d4b0ef628c25e9c5f52b86206a5d5d4e90032005c00a803f14222eaca988bd3146242ac3c384f1067e2f5415083c1078e3f348a4895701ea36046e9883f0c5d2f565d5953117a628c42fc8e5114412f4e00b8019002a0114508929f0ef12eae00b8019002a011401f90ab0bea1e6c328855a970b0cfc87c4b7f8f2e1dda5bac37f07020d4c1a8957e96e711641c94b63802a005c7504b5981ce07cc0a545ef8bde39e22aac5f50aa92d5e3e59222943330f44ab49ed8c021cfc41149e18032005c00a884518421aa44ecd5b324dd270678b8d87135a34dc80288a6937b192c60549b18d4637c244bd53b112e49f2083c10b020e57ec02049998da657c46d749858c721dca4b6c40b12d721a4416496390420ed41b249618ad21fb43da495d868e208c6c0837b0c0e1814830494b8f1e40e24a2c5d12ba9236e0088aa515a642c458948d5943e004451f48c18d6a) (ReplayFast.packedGroup 6 0x1f2c5a88043159a432454d404382060a240218bed012a1e5c19f88190bb61f7c91f8b511c761f2c59384a51bae2c640b6833118be1efc8e6828307e23d0421395c886632d446eb8b1906e22d446eb8b191c921a0204ac1030086129455a8bed04de2b8c1988b510f962c9c5998b4f074a38ec0bd8a3f135e2a6c1a3809520d2381434788848663040c71d8bed16a21f2c0218b27094a2ad45a78ae3074a375c58c816d05121e5c265881906624734238825905d62a6c10083f7068e379a198cb51164e375c58c816d06622b8a265c1031c762fb45a887cb00862c9c2528ab5169e2b8c1d28dd7163205b43cb833508e20cc61988371106911c65a88e3b0fbe1f2c59387bf022216042c1816d002a2a6c205809508fe1a0c213867d1d8230d43728e7e822347e43b941038512129455a879717da2d3c8c4881110262b8c19083a516a211c4088810288e32b8c55a8ec31599040e3cb828910260cec03d8b51094a2ad45a7918915c60e9419a83211022010c5938bed0f861f042e691cd002a059423883ef07ee067c0d0848503be298432a81030c3a55742654471884e11fc198c40b15350b1e11b8b7e85132d44021887b08e21f8471d87cb0f2e2c9c2528bed22da1dd43b982550512375c58c82c7136e3d6c19842c7964e375c58c8015058e4a648579180858f144c2669221058d0a263cb877309ce1dd411b84a5156a2d3c4fa828888e31e5c19f81e90086129455a8b4f102a451411b877309ce173c2fb828985063d045308b09075203d470e862c83d31f7c40a81118b3e1f02021c79703d2010c08887df0be62052088cbed03d221d45718797008645b414487cb02210b1e0b3867e8513205438e87150bda00544af880a8223490c5a84043901e201c19a833b058e01ec0218e370029010e3cb877506760b1c96a8b1900f60cd42528ab50f2e095414487c10b4215e43b98043013e11c481a811117b911c62738b090a2617fc2ae865720fe18b2163c33b0f2e01dc1638bcd0f810b1e19a80151c9a01dc3cb880a83d3129455a879717da2d3c1638321067e0cec19a8ae3074a19d403d81e9002a11c42f688110f962d447618acd10122674af9872a933b07cc938953707dd20268578b5083d31e5c0f487748ceb1f7c2f9881083d31294163833f066a0cec3cb8bed04aa0a1c1448b4f156a2b8c1d2823716a22fd43e58e3b101207a454d8675133a2c2434190350e5519d655a8a9b0cea332c06a80eb01ea05245304bf58f8220442cf8bcc858f1e5c5f688131c2e20642f6916d002a0b1c3f087c9179b2f343b942c78f2e20642f688130f9638ec8b680150fc20b1c3ba81e916a2095451e804302ca480c0728dd903450b1e3cb88131c7620642f687cb16a245b400a81e90fc2385c00f82c726212fb69a0879717da1dd2163c09d17e60b1a5f6d341223a4c8c42c8797231238ec3f0833f1c2e20642f68259002a2fb43b94bf3a47e11442564bed979a1f2451e923f08a22e425e6d1f523f12eae0fb865718552dce5408a63048236d2516c871109a226c50cc5d5295e493c3e449f58a0e3a924eccb65111e2dec4ad90c30ff526e699c9352936f0284a5795f312af1e5c132494990e64532149c6eb0dda1424066801484030804149493b903a00f401c8630926f2aec1a78aa29267195c0288baa921b087c003806f06c6062c77947ab95c60044569477b80a23c940868d0703823cc2320c7ab0cd1189e01c803b1996271a310c841062221122b1c3c717f115668f1801485d3213c5a74045aa962bf201ad2e7109d008e36c884c80431e3c99f40198fa620aa00bc36706c6062c17290ee802b0ba400c8015002e01144dc8a110042109c9e9402180424a14a7480232af200fc51683b90032005c00a803512662434abe8fcc82830124a884045a9d2008cabc803f145a0ee43c48021250a218c00b8019002a0114499890d006a3dd41208433246e0e0485d881f06a630c42e288430ed61aa431381b70fee49bc5b28641110613ac3239530807f005c00c8015136e050401f83471f9900fea7480232af21e24010928510b6050412085c5074e00fc00c8017002a24cc486803510464e9c884873d0e76110c2ac88ab0ac6221a2e2cc390fea17143b64563a4de008cabc94e90032005400b8241074e0dfc0228f7501da28622acd10921223ddc455446f903e0d2c1a6888719da22ac3fb87688283006400a8017137200fca7480232af20084942885b126624347ba8a111f9a0ecc237881f016624ec0a0925300ae491c9998f11194643241b2817f21e111be773893b016711341ca4071904220743c48d13107e4e9a01fc81d29d2008cabc878900424a1442d8019002e0054499890d0ac649bc7bb86030c0200fc364862128f100fe3ae8021002a005c00c856324de17fc49b80b30c02180ca74928510b6008cabc8f7700e211bc40e8045126600fc486884521561deca98937313b233942ac8e231c4a24ecac989b88ab3006400b8015007e01143ae80210ac649bc2ff8937016653a494290ab121a24cc011957910b61e2440e8f770c061804422877b2a62276442087f708ea00d404788ab19da242c44385590caa255c1de93f7282e111a2acc045007e15642688949043a3efa4ecc65121091dee3c484f11b861dac0da8cec8ac753a4010928510b6008cabc8475002e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x18844208427086e22f45b28c390b8e2b0c7d48abb021a3c9c32493ed26dd234e54e8abf159615243438abd00222b345248e550d221a3c5608a83280625fc50789cb156e0f0c83488450c422dec63784271a6e24b41c681b5046e234c7898aba91a72394310906911a61c24608862b103a208466d821f041e0ac42f1878d207115265608a831596500c55f8a9d12fe283c4e585491492360c5668ca7158e390c56184a514ce1e3c4178411082644145bd88cd03c21c1472ac6a90d6a3c9c55d41e1a2aa0782721cca7218638b48348c831a6e38ce35d91550e09360e5419403194e2adc8588ac68a932b045418acb28062afc54e897f141e20ac2a48ac70fae2adc4178d831c6642c45664e3397d21abc71886211a11360e5658abf28062a0c4158ac11b12152450790690fae25fc7168b7b158e1f2c5628a9d13962af446d8e4d159a3d3c7188b6505fa18848ff86a90d6a2aec4af81151b0538c635d919a8ef70f14327877a8ab315647598e1d982a2142707c8e3049538167b687550ea6087c26a4df1836606e49bb480d869e221c44188ab259620320b1c04102c6034a6f3c64d1e4934060138d0092bb0e7c4ae41178c02045a6f0c81f212137760e391f292c31ce44b04be790ca2f9a0bcc16f2bf905a636a8ddc812b05a404a416382c602520b7c16f0129044e089809481c3038404a40e381c602520bac175012902de05b8094803b00740bc411b803a046a00dc01b02f1046600d8118823f006c08f4ddf94fa498c57a4dd388d628526dbc0a1013a182c8734db190e605aa5afc05116bd36be58b8b250d562c1a6d4d5f516a136866648a809b3b2c9457081df14bd1566759846b0ab1366e6368a289b2f399c4da809497eb4e945fa4d639a520fd25cac61f0df61aac6b192f68b770e9c5b19213211a03ec40e881f21223de471388aa87b32bc45a386fb0c3e048451989ef13460f6459b8eef25b62e521eccaaf07861bec30f83d91696004422c8ef70b750f6635a83c31b2e03ac31784e707b1365e61393569b27525c6e54d8f830e063c38248cf8c423e94467818d030a1c12467c0db116622dc45388cf03c230426c5c39f068e35e62088e311059100e34386ab0bfe361c41781ff1e321c142018ee09ae32bc437d8eef25b62d1c59b86fb0c3e048451989ef13462e560198b1300222d2c97b87870df6187c6488fc90c5e20743018c390ed64bcc3108b95036a363a30bc10d0c2d358e0088b129a43403c6904d518bfe435269fc6870149348673090410f81341e0ac8b7c9a0319ac334817f096e2dda672c08901161fea0fec38f02a2053c89780e703f9335e0e695dc99ab435459b4cc9950a10cc54d48c1954e23045514cc596de2b7265fc467002932d63578dee993b213c42681cd0c1600d475385d719e9316611d8f3496d32a8c2ff8aa4928b2c242ff8b18924f2b4c2168abc81a7034c04a45b19ee62a3a270c4e709c1108e22e84ac821f2b341a48a9a8083043c0204315862a204a1f4ca0f1396023a15cc5c1055a23ac493808f0d8a47da0cfc1f710ea12c20b5ceb318b1041622e855880d7067c64e819f14c601ac537810514ce29c47e28a7c820b067c5388ed31daa11341cb8a63076a290c7898a6d00d629bc92b80eb22c901ae0cf8a63076a290c76a8ed3072e00441168a67089a01ac082838e80d7067c538801114fe3b4c76a8a63045a299c2268397076a290c7898a6d0d6a196c53c85b107d24a241f6816d02e605ac2118a77198a523465a833d0572005465f8b6900d6251440a4cc5802229fc6f78a7482d7113450195071c7629f453b8a730e6632d40b58a74996b52341c6826105910fa62d8819f00223b541168a6707ee48fc53e83e9105932ce40a849d10210fa61f4857b19450fa63e5867f07d21f14651ca770f9a29ca469c6b5184218848aa84471216234c6c381e08b631a0c53e8ca50d3e3b54769819f14c600441168a67089a4a240b68a790d0629c453f8397076a290c7898a6d0d6a01ec19e84a703a21c120cbc5b100d2065a211cdeb24ee32fa0cfca63076a3b547698397033e21d453c4343894e53041a1838c833f29e452181f718be067c3299203067a12c4257806908ae00542f694b30e59067e0fb8c5f1946005422b8109095612bc1788cb30cae39cc0a4819f24ae108a659c1f721d64972651c1f70bda3286329872e98bf0cdc9604c5998b2455c62f4c9d94e2219c53e4c7f8e7a208c106876a8c2b01bc0fd861506d531960ab83dc98bf1b7400a4c5b983e3acc6d0801498832a2476e86b5186b004454d4c2b8682205260ac6dd0dbe0052605c5d7039600525fcc8ed128d03760998135017203725fad1f51c792fb60df81bd0729135644184d516f52f3635788408b4b1f0c3e485a50b092e36426884f1b4e073400a49b78c5218b43558e68933b0f04613492588be45022dbc4271b99075e0eb870302ba16dc492498588ce119400a48858dda00520cbc3ef2a0e065c03d40e581ca025241ad1ad101f2e3404a480ba18620b44178c830fb249121f9c2c507e5202643a93968e3b47e43e247158e763c8201fc45d08b600fa265c50308e3137c2a943718a1e0cc631f89850c750a260de87268223005413294ae82071694088409b88a2005204cc1cd1b35025e3cb833f0535025604b809b01320052021cbed0206) (ReplayFast.packedGroup 6 0x1dd454e8da3046e09541bf860f043e3cb441190a7016e03e46398aba8c1f26a41b388290172429c3aa45498d062b2412e8ab915821e345418acb12fe272c533932b22de1524414836b06c602f48b54549959225fc4e590b31e8e207c85384d106ce169c06a92411491097612e85490dba2b0a2a4ca8304ba1524533879b158d152612e875d0bf22af43078ac90766233c1b684fb0df61e7c2a48acd203e185c49c89b98d8a359230bcab715962b2412e877f0c1e0ecc3cf8ac10e6209bc995875709a2346c3e5875d0bf22af4467836d09f61524566901f12e217d44bf8a0f1396326499f8ac50ca226e455d86171492014c6dd8555123614140d293f523fd26e62ff86bf17f6208c1a687c10abe3b623cfc25d04de1d743cf48cf84ba2b241d9877f153a368c5c38241199606d413789cb15824cac398922b259a36d41b1897104f6171c23b94da8dbb1e54563460f90b209745648acb28062b1c434885b0f2a2adc56686dd15850976564860f1586097442c88cf159a2b2ca018ac710d22adc36ed0a9109a1b7401f48cf84ba26e4564425d9506097456543e98fee5374966425d8c1e2b0c5648ac104ba233c37d8d9f159a2aec4bf8a0f13963ddc6418d95156e51341d788d3105e202c1f4888f127223d44a090c30d2641a45c54d95919e183c6ca8ac29b3f2b0412e8abb00222af42ff88cf0c1e2b0c3988a831a22334e563854990de1522467c25d1576183c561851d09f60db44678acd00222af42ff8ac10e62368c411425d8c1e2b0c28e8cd3159a0974467cac115922afc43084fb12fe283c4e58acb2186320c712809316ca223c49785e3119e2dec3489560919f2b2c564886120d22a0a12ec60f1586334c566864b04ba0db44678d9f23f6371c354863d01d6368ca024e1583ee21d42b14d9f8c1e2b0c5418d9595823654563425d8c1e2b0c54e8ac104ba2b1c5418d958bea21d45c28efb1021185e1e1861684bb183c5618cd3159a47ec55b8ac912fe283c4e5825d0d521b3c61c8845157a10dc5608acb289a202a12ec64b0c1e2b0c6698acd1592365431d863d09ce140408a811323fe09746cf87811581367e64f8ac528ce0864a0887cb17522b02669ccd30db239fc4264cd38c8e3a3c0088abd157e324c5658687105e2b1ca268871007e367ca9f4c93a8062b22612c7d9113d183e60e8ac919a62b3430789b990b62b2a467cac9073e2a0a307cac70c1e26e461288751cf617d40f78acb0ca243ac396868324060734417833d1925183e4dc8c25157e2aec5648cd3159a218423a8ac71c4a1ad41b68a0f13962a0c6d1877513ea0e7c11b8e150c1e233c141932b06cd334e4dc8c2519a62b1a687c873129325242944cd390e2343c92a8a28984b2b2455b836d15962a0c560944d10d2334c5b78ac50f961dd43b987c10f8608dc51e8e6700f200448fc49b995762a7427d8e75184a26e45638a8315922adc1d78acb1ce221bc7218acc984b2b2c7388ac115061bec564897f141e272c6128a670f1e15dc5628ac710ea39ec24f9203243d39fe4378ac69cfb06d44224e7b8bea21d43698a289ceb194427d4e719592216442d8559159939b63548cbc9cd707d47d6463181d618c2733ca9d156e1c8485f4e6593121ad44d688d3114d1d8e40f876306fd398e0fb83c3095d397e3cd8da49cbb096c1ca4e578b920c144534e5588b20f042544dbd8f1a3a1a4dccdbd15862a745648ab70a922b348fd8ac71372390e2528a8315822adc533932b1c8651345654e4391a61e3c4bf8a0f13960d8c1b59073104242cc3ab859b159623146449069086a06346378bfd114d36f65648ab70a922b348fd89b909f61bec6de878915821cc427b88d312731e241378a83141e272c560932b0e62539c68d8757114e166c49c897f141e272c565840b1912202c1b5818d0d2536f65648ab70a922b348fd89b9150625fc50789cb15962b0420587310f0220bc8348c8309ee234c6c1d2a312352fe60c48bf89a8b1fdc31b49b9875e2a0a48dd0c319062df2469c4371b7918de21a88428a9313ec2ac8a9c8a53305442644fb95922b2c55f8a9d12fe283c4e5940315062b042a486830d0e1a3c3488abd00222b3446983b520d22dec637889f1126246c48989b90c6e2aec35a8c210c42351404581d501e63f0c8dd87090c5e180466d85250a52087c0278fbf09f535164828b65088e077c60849b980222b344bf8a0f1396109c7fc8ba5108a2adc35486bb08aa115c33d889d23fe16045624637824226e46a293ed04c6360c65e867b0cfa403c76d861d0c6e1df26c1c6390ef935166a286e10dca47fa6a2c67b0cfa360ca6a91ff0a22351408986429b0704543218dc50a1e4f524dcca0f12fe500c5608a8300222afc8348b7b11de0ed456689cb1586320c6c1867b1372390c8ff81a501262d92721c011159a283c4e585b50b022d9456286bb1bdd26e65608ac30e62500c5418011157e41a4050809d1c860e341ca89b904de0f044b28ab6937319f47d68075002226e411a91ad28ce044a721cac115861cc4541940304ba095c53389b921661f2c84d4d83941e25fc5bd8011159a272c35486e10dca211461c8cf7002a2d9421b8fc3156e01248d78a6691a72a7455f8acb0a921a1c55e8011159a292472a86910d1e2b04541940312fe283c4e588d3081620b43ec88c516f6)) (q (ReplayFast.packedGroup 6 0x28bc59a8edd15893b7e4f18a2716522b0476ed1d1116104f6843813c9d8f21c440b4ebf8dca1b8400a4ebd96521f3459a416b82d61bda75dcb2b0faa289c4cb868722ca17fc38281a9135a20bc33588c311763e2c77280fd07f6100a2dccb2b0fa61f5451389971b0e019c637892f1d76178c2dc8c0f006220c275dca2713c62cac38187090d0e075437380110dd244444e24eb7867a480a75ac7cb1d0a3abcb1585f51cea17cc2ed887516561f4c51389972312204c6518e73067a1e4c03d817b0916244c71786a50092367c3298b590396381a757c87522c63a82756c45d24f13a9e63981129d43005474fc33710253a662878511022a57ec0894d4986a2352274bd16d0029041e2878511020d3a561d78e1e91a3216c7478e89108a18847a78f171ef6361c404452390b63a3c74494371b0e3c5c4688f4f0a453a267448b1a91a33a3c42d859d286e210434885230116303c3f88bfd182213b44cf8b2b0c0618bc3ec878d113e22347f6852b117e2344093875103c203f45048e1e8a47216c4208621108a2024711915511a611140da87090dee18bc6e185250a463a54595899715ae2ca456087d509162dec03988e111de40b46514e958f9a1f644cf93b89013176459587d92b6d17663ea87cd2b6915ce43a85ed0bb21b44260857310113a3e30f86b51d1d202603d93a510113a3e74492ea9d1b05dc4338e898f9a2c7a740c65721d539fe3e687d9145e246c59a4e7b8d924712738cb010f9a2bf2733ce711946399c70f4e7595de1f345754e7194fa2a64733c3b32c55390e22a84570029387ead38a8e9b3f29643e68a549b2b21c440885d102e1360e36b91689acb1e542f5881099c333840e1801a99c351b40e1801c991721cc645442383de108a669c33b23c1280638187050b2e28024afc0bf1fa124e661c87f5227915266418d8289f7407c40541e5a2aa0792160ca8315922a746d1938684bb097455c8ac912fe283c4e58acb15062b043c684fb0df615245668ac710b615dc56282c102f6104c71d882f0d061a3455e8e4d0f864b5415b91ff0daa257a160cac904ba2ae4560878d05822b0c3988549159a2b2c42d879f150641a486184fb12fe283c4e5889f123645544678a9d1272139c27584f11576191468e863f1492456c075812f0266035c2908887170f087c3ab493995922a0c2a48acd1596216c4e58a0f12fe0b045618ac120d2097455c878d0e621e7c48d88cf2186227c4708c8318522e1c49c834b069a0924443822509a63efa5c3cac9150615245668acb10b6283c4bf82c115862b04834825d15721e3486184fb0df6019c49790ff113e22541d983b51fe524e656082c115861cc45648acb0a922b3442d882304ba2ae43c68c29046e2a0c4e58a0f12fe41a43cf891b119e2a7456384fb0df615dc56290c300ce24bc87f88a311ea227c47088b719062e1c05f80db0a5614cc2698049110e0ca47878c7d289a1f2c49c82130f852e1e1b3806f044a092249ccab915920d8405f80db024232ac02a8a67067e3382467c39f068e44223cfc7f5179d1b761a3839f0c1f104c70f882e8a9313ec6698011157a13ec56082c115861cc45648a83068e208c2ff8abb17ca1b64075913b1b0113ee56082c115861cc4564825d15721e345418acb12fe283c4e58abf09f6500c1cf834719be48ac7168c6f0dba2b340088abd0d0e2f4c6eb860f158a2b1c3e585488dbb0fa48848093114d1526438884f109a1f042ea803e85832b245608acb0a920b04566860f1a1e500c56388711b1249545628a2d2a7d183e5648ab7289a3212160c54915822b2c12e8ab9159220dc42d882b105e362456394830f960fdc56287c30f821d24533932b0c1e2a7427d879f0efa174c26686dd0a260e5494782c102251e7e5648237147a498c19e8a490786067a3a4c797067e462440a88752399183e5648acb10b62a0c1a3839f2212283c560906912fe152441587d7105e104c63789cb2182229c60788a311ea321c195889f116e097455c878d14ce4cac655836704f6036c11b80bf0efa208c27387490a551526564825d15722b045418acb12fe283c4e586830c1e2af40088acd10b641a42a486fb1c5a1a3c27d8c6f073e0d1c88486172182229c3cf86b914ce2704420479f9396283c4bf8ac915962a0c0088acd10b61bec27d8617068e0e7c8848ac120d238b463788a71a6e16d435c8841158e171c3f8916d1b822b148ff8abb0dca257a30bc433118915265648acb0c1e2af40088acd10b62a0c4bf8a0f13962afc30b8475075e23142a48ac7094a1c8230bc6830c1e2af455f8acb15822b240088acd10b62a0c12e8ab90f1a283c4bf89cb0aee2b14a2d9069156e185c2a4879f153a368c467821912723edc2098e1e92732b245658011159a216c341945b156e185c2a4858b127247fc71e86d50a8e160c33e93d504aa509a49cd16d158d233e4d4818f10523edc2cc875a8f3f1b746e5454995962b0454190691592097455c878d12fe283c533932b0a924414637841323211b7622a845723fd185e5418ac9072e0ecc8ad839f14ce2a746e68db308aa47fa307cacb15921a1c55f860f10d2216c55b8d0f1599183e5638ac91506183c1d9839f14ce129454e460f958e283c565868d12fe1a2c5608a8320d231bc44f8687157e2b2412e8ab90f1a272c2a48797094a) (ReplayFast.packedGroup 6 0xcdc7418841200a1fc46cf8ac503ee259a07ec85b01631b7470f405f9d0a1f2c05881d51ce203f4374805f094a399cb15885b0a461c040d286c9108a39ec0da85ff0c5e1b9c273857328491c063808e850162075402f84a51cce328c23a8e7101fa1ba41b6827910b61e4c2918e1f04d640cc44b89071012104c3b8882f0d523fec4848844920f13b43638c051f52015c22388bf120d225e3c9885b04f2012444b880909da303c299489788260364417818918d51c0674280b103aa017c2528e67194639c407e86e92c56216c38085230c421aa470f87719d0a21d4209882f0d0606240c68e0718d6367a380c08d010a01fc23a8e7106da09e4742885b0f26148c43a8e1f0c421aa435f86e72aca00a4171822518de2cac8888ba5084e3c04181830d158209fc0248d9f1bc607dc71f405f83aa39c407e86e9016252647708ca31cce58ac02f8e1e84f31f5c3e98b2a80bf217c46985230df61e4c64390310b3a1c0421a877100be449c5d788212c4e24546a6405f990e16743c990312066102c42f88a71012243c495805f1c72062487f8225090a09e471747718b3a17fc3468bfd10111c06643859d10be554ca658c05174a1fcc404446b8bae174c33d40fd83aa39c474280110dce1c04213845908d611a423180150b6a58ac07e8b5d09ce175c426886f00623a2207ed49910d217fc6518e6701fa1b04315939b035220a4240470180221b9c74290b1109e526442c886f1d120bc63438ca71c3d075617881d50dd2215c1b692971a7507565df81d50a1e0bc45e48115072a096c65187711b8a225c27380b1022a0e5411b838f072e20dc74287cb2c56335c6cf8db31c3e5264205805702f21c0266bc793009209fc8b985329793225c17881d50a22139c0588e851ebe00541ca838d05fa03ac74c810d072e1dfc3cb8d9f2c56328c024885b24ca14cc0998fc30b2e303c5e4489785e2075428884e701623a1444b8f5f002a0e541c682fd01d63a6408683970efe1e5c6cf962b1946012442d92650a66301442281330b2e544c5e4c1851011225e44b8bbf90b658aa44bc1d50a1e144442286a9112e579c37386af17923a2244bd62b05e204541ca825b194602c41c78397108a1aa46028237034a20dc07e8db31b3e387c9318fdf17ba505a07ed4992736554c414859d01f90bc60ea85111d0a109c93f9499177e005423584610dd2217c44b87971946399c1788325273620a423f489783aa49fc2888bbf002a11ac0e680b10a3a3a143ba825b179221ec44b4bc9822a2f725dfc1d524fe109c17e826308d2117c374877505e33a143cb8e672932217caa9939b180a20a42ce95bd101107563e58e8503aa4aac1788e890c860264213877d17723d849598bbe85e30264321863f0dae4d8418b801483ab075474482f10c862ee437fc6d70db60052178c1d51d1233d408a877d177240d49ba41d583aa52647428b5d1cce328c058836d0dfe1ba41788643177234ea5aec79716b91bfe05881d5293221ac6518e6705e2190c5dc86a91d7e361c3108f17108a1b9c21b86871e9e2022178c0eb021a3cac6cf41d599ea02c474282f101d6045408681131b3e31cc252877d17721dfc6518e67046e0e241c58015009216d413f813102660c840e88185095e129c42c887510e20fdc74486e9105e07542ce86ff0b73188440442f19d0a1f2c321863f05e23a242dc84271c8611643708bbf8dd21b9c5f4962a8b731f2c74286430c7e0bc474486a917723afc3738bbf002a1bb4374885d034a387c058928b1b664a3c6518d9f046e58ac9318841044a361c8028b2b0c4216e25dfc7cb1d0a190c31f82f11d122ee475f86e70d0e387c35480b10b6a1bac374885d25160e3c1ca8ca31cce0f0c11b962b1b3e012493182251b0e2cac31092c90b733c642ec42f18db61b5c38793f5002902c67428e7513ea39d40588e850a063a920dec85b19d502c673a80b11d4d0586230817881fb11fc1928808816339d40de8ee11cce328c74287950f96139c05880fd0bea58ac0b083c31c3e16e46e2839504c60054408881510de0d0437482e705e22efc0b783f0977f52642058bbf0f9a3d245624bbfa932278c4cb8a2727c23fe22dcce852c56195c2fa87950f962efc23085b8977f47bc00a45b9a93221a40f681cd08d61c9c341948282c33a1427380fd2c56195c2fa81bd0f2a0e3c1c88e43142a374c88b8cd703da11843938683289a20ba07ecbbf1ce23b846518e8902420db4b158e8d00621b9c00886e91d1e30846c3862f0c5200e40628bc9036a03f430088bd116a220c70f80db09d102c62738e75177e39c47708e671946367c0588e892c563a340188f6b0dce00443748e8f1b0e18bc31485b9286e00e4062881d0c021f643eb878f02c2019caa08756816302c43548e850bea139c0de8bbf1ce21e543e5881110b221bc37488450c52109c2ff83950dce098c36a801481633a142fa8ee1037a2efc7388e670f2a1f2c408881510b221d4437832129321ba43288d17084e02c268bcbfb09061b9c0e88d16837b2efc7388ea709ce141c28180eb0c5a17fc373862f00221aa43748e8f1d0a17d43ca85ff0dce194434c8727037a57eca368bda9d4f3a947424bbf9d0a1e542848cf31d4e2efa772c49110293b862528e849dbf1f343eb89eb145e267c9dd8ac49dbb216c76f87cd13d6))) (q (q (ReplayFast.packedGroup 6 0x52644348c470dd2004437386870d5617fc9cd882f0cd6119c1fb90f281ef20247168e1e81973adc40d40b181960694058805f0dee1d7474287cb01ee3a2443a91891022204c7338eb50be60cf43e6807b13d628bc07e86e910b6082491c8427087a225c91f8b9081fb1b7c75640f7819602c474287cb10ce03dc374801110e23ab437388110d521a1c78340f78df6032c02f8e850f9620dc20186e70a461a0c07e889701ee39c43728cbd03aa1d2471e40fd813a11d40b9867d1c3e3afc07e8e708a47100c37388670df6032c291882f02d20fdc2288e288a47032c04f80b100be1bdc74287cb1cce0ea419f8d9f102a0a0c8e685f70b5238f2201c05f0dee09ae357868710ce361c7a78572819702c423a805f1d0a1f2c757826b019639c407e8e1e8197032c00a80b118e9032e74287cb01623abc744826b0dd2032c3738337102a176c312426b90e2365475040cb8f963a140588eaf00be0044065889701ee39c400886e903aa3a143b985111d2d05a602f86f7112e0d3c21e8e8d1d121d740b441d580be1bdc44b834f087a3a34744875d1cce05a686081d481ef1ba47468e89189e1bda065c0110f963a140588eaf00be1bdc065844f002a16d463a8e7101ee39d42f58ee51ac9032e00887cb1d0a02c4757847500be387c07e8e7101960fbc91f8cb30be247342d4867e81fb1bdc1cf86e91d1a3a2413c8e8f037a31a47128d870c42189c7748809113a171c5958dc10fb234da07bc6e91d1e3a3474488d10d2215ca065cc7302ea31d4afd40b180be1bdc13c8e850f2e399c065840300221ba442d8209016209ac07e8a2f01621aa402f86f71d0a1e5c733840300221ba4104885b01ee1d740d28701087a53bc44b40fd81621aa402f86f71d0a1e5c733840300221ba4104885b01ee09e43e68523034a03f440486b90d8e1fc47448e71287e21d40f781691c7e12ac08583cc81fb004407e86e88a4702c402f86f71d0a1e5c73380cb08060044374820910b609e4135c0150b6a09ac2c340b180be1bdc74287971cce100c00886e90412216c13c8841108a111429187d50f9a1fc405895b48a47017c37b840300221ba442d8e850f2e399c0658845088a2104104875d13d628bc29180150b6a3202291c40300221ba402f86f710b63a143cb8e83112e03dc0b98c0920dd100e07b8e850f2a39d4065847500be1bdc3738523002a16242d186e910e249e444d8e1d0dda225c7448e8d1ce23ba420145a38b12032c2918015034a1b9c74287971946399c3ca8e7500be1bdc3ae827910b6188442085a31012020404390050fe2267c59587d9113e387c8378347121a20a479690c68b470164346882f030219b433584c30b861e9c2b789eb1ee116260658523002a069437380f71d0a1e5c733805f0dee09e435492790dd2216c36182090b0d148e37380f71d0a148c74485890d521abc93c86e88b13148c7448e8d1d0a1e5473a86e70d0e3df42da80f708ea017c37b8d870ae61ba493c889b0dd6225c73884039a3e3aec20187cd133d15ce13c8e250b71148e74285b50dce03dc065805f0dee09e443a8e1d0dd2216c2918621108a1114404868d105e0604336866b0abe17fc5c08e708a473a142f6809f0dce017c35486bf1ce235dc5c085890b46191439240f79d0a032c07b889b00be1bdc374885b08a200542da8523084e21141358279174a1fcc05885d88a473a143cb8e67019603dc44d86e908a2005442d8427108a09ac02f86f70eba28bc104870084d7017c37b8e850f9636fc3628e251ce21b9c74485110ae5082642d90c1068e387a07bc4271d0a1e5c6518e670196017c37b875d112e0d3c10489eb145e03dc766823d04d61ba442d923884d72cac3ec842704f2004422e86e7002a16d4adb840518c903de59587d9133e225c21386f704f2069423980110dce0564045834f07ba0f8c766837d1052101410580f7036e19b433584c31365082637b8897069e109c13c82090dd2004422e86e7002a16d4135815906fa0f741f181b710521ebc336426b8f9a289c4cb89e30faa0d3c7918ecd047a08e42ec8ef5080a0f72104c34f084e20dc42d8473034a411460290c1080a1762065ce850f2e399c02f86f70eba09e417e80cb084e113c22d86e910b6301444b834f2212202402c8405208a1c020eac85b180a211413c86bb1012016477e87710e01032e17e8e850f2a39d43cb8ca30efe11d402f86f704f21f2c06586e910b60754738826b0d52203437382091d121aec291858781622022104c09d01424fd42f982091aee482c2c3863d0e3619ea406c26b01961ba442d82fd1d0a1e5c02f82790f961b0c35786c510123a243468209105e101412e426b9d0a1e5c3bf80cb0dd2216c17e87951cea328c23a805f0dee09e43e588451d06111412e82091d12361c291880884130cdc43a93f50be6259c91f81f7079a4c82065ce85066e1e5473a87971cce1dfc02f86f70f9600444389279113652d437386a90bb6032c60187171ce212b42ff83f71c3e368c411893b21ae41cc1048bd906ca09ac7e486290c562cac56080b909da03ec40640cb9d123a340654897958a1dc63e68ac08e0327ac91c452390b6020404386b9175e21044e087f10fb22caa0eace850f2e399c42d82fd0f2a39d4651805f0dee09e43e585231b7e4fd42f980fd10121b1c742887510b6) (ReplayFast.packedGroup 6 0x11d422e805f1b32313413c955101260e145958a270faa37bc6719179193e1aec1869065111e3bf448f837312110e160428e8904ea1ba4058845d0126147462682790f9a1f64517838522aa246c3488187105d0e166418093070a1aec48d88a70d2224acab143859b0e0e1213fc2750dd214740428e890162117402f8d99189a09e4747827f1b0e13dc31089c51dd2202498691550fb20e166b4870884ff021413a86e91d1e02c422e87812acd09d60428e890162017c6cc8c4d04f2004437382751ce203f6355868701f909d6742887104ea307c742887104fe117213ac0851d1200443738687016206a42ed8e4883531aa40428e8900221b9c3438e850162017c6cc8c4d04f21f2ca5a816b1ce203f641782e501f905ae375888481fb17fc3158d8f0e0a3df4411866b0352030c63783d7254d02163e58e8510ea05ac2fa853501fa014c0428cf909820cdc90186510e5e487c0fa801500f6175c73c416b810a3a1473a8169070a0cfc04286a9016239d40b486e9108a109c1c28e8510ea1f2c67c8717095a12bc70f8397078209d437b41698d52117400886d90dce355c73840859d0a21d422e87cb02d205ac042827f807e214a0b5c45d0846421c07e8d9f1cea3a140b4887506420cfc6518e67009205ac13f442382d23a1443a80b10f9617d4211833d05e1108e62e8875010a00540f79115084514d643a833f0a6905a674288750f9605a41c28e750bea13047428169070a39d443a82f08b131f546f7917920ca327a27dc05f1b321174aa88c4d04f2202473f92c716550e1602f92330162399c6cc86e908ba24e465180fd1b3e3a1443a82790f96147402487a1070a0c8419e8337195609fc11f881105c6176c2f985ed1e9601ec00a875102f60694ada43859d0a21d43e5881282d33a1443a845d0f960cfc0b481ef070a14d484384fa8a6b17d48f044fb884e3a1419f86e910ea02c422e805f1b3231343e59551108621148bc930d145e462467c85f90bda1b9c00a86c5089e53cc27d438582d207d40f78e85067e1ba407e88750df602c422e805f1b32313413c83850be617d42f6807b1cea015400a82d11c3e04f417e9551127214d45178b2b0b120fdc20984a91cfe0f0446786f68b1302c402f8d990dd2117449c9551189a3a142d185f90dce202c2c48c628b470cfc3e58315053a0a8410c83c113521bda2c4c6e901621174626880b088a110437b88970b0f0f047aa45358f9a37bc3f59179193e289c62281b920ca22c4294c68d1c55117602f8ebc870b3a1419f913282d33a1419f8875016205a425684af07ee0e5c1e08e1f0dee09d4889872a84eb02c41fb83470dd21bec62682791d0a17cc91f8897087a491c41789a906ca4114171818d070905a62138e85067e1ba407e8d9f10ea02c402f8d99189a1f2c4218c05261a462467c87cd0bf217b45178b350dce390c37b895d1c3d03f67428875016205a462b84031c0e0cf434180fd194a55c207ec05f1d0a1f2c07e416983ee3a1443a805f0f9609d460a833708b6158c0b442758f963a1402f887503ee194c13a845d0e5e148e260920288bb194c43a85f30bea17b43d08e7310260cf419b807b002a072c5ac42758dd23a1443a81f70d5202c4694856281633a1442c962b10b63a343748275067a0cdc60a80b11b3e100e9018e068163100c73a962b10b61ba474682750642017c05892331cce328c70f8859009232ac13f8225165205ae120816a880758ac42d86e91d1a3a1413a8337182a0cf442c82f18bea1944901872484eb2164b158e8d0f963a1402f885b0dd202c40b48085002a117470e4169a96a17d407ec7a1102502c6b15885b0dd200443738e8d10b2017c6cc8e850f960cfc05894b518ba17cc36c871712ce39c496188970bfe333437b40b18f963a14b158e8d10b61ba419f80851c3e0044373885900be366400a81ef08ba12bc1e086f7068e208c2ff905d1ce102162f68ec680bf58ac02f86f71d0a02c4a4c80fd1d120214374826b112e10a405880fd010a1ba402f86f71d0a5264744816904d6225c43483a5189a09e4ac2919716f623349cd882905a61204075925101ea2f94738426b90de08266d3852882d321a41d29552810b02c4a4c886900be1bdc1d293072aa602c402f9307293221a413c8c05010a01f403f8808810b02c402f9307293221a437b83a5232e09e4058949910d203f46268b7b125a43fc4668c6f1286230c02f86f718621aa49838c05174a3a241d281690112021486087f3061e0c14410834f06a60d4459591c108fe120c5bc815d01d620a40f1812701ea39c436589bd0cde39d425b878d0a6905a602f86f7016252644348c310d524c1c60280fd1d120e943ae8c4d04f220244699155036e4424738848323820d4c1a8816916d639d20b4c03b18de2dec46e8b79125a092c87f879304ea14cc25a853481fb02c4a4c886900be1bdc1d2827902d203f410486e9260e311c7128c312aa62e946028e710d52202417e830f002a47042888d7c8413004437380b103ab526443482f082d3017c37b80b129321bec43483a5273605a4343883081fb017c37b80b101fa39c40ea8d9f0216027ca4c8869171e1ba41358c310dce1aa45f0850f2bcd075602f86f7016203f473881a5293221a41d282791f2e077c44b8b8f0dd24c1c608955309062e94182880881fb)) (q (ReplayFast.packedGroup 6 0x194439386e717b605a4a9b42fb84de387c042949910d2017c6cc845d127255446a28c4d04f2102c65394e1118a10dc40488a700c22fe213ac50108e1076636b92a483ab1b6c6a1416981ee39d474285f500a2157426f84e303aa0f140b480e701c601ec129833b1ab107560428e1f144e278ca4c8c4d294a1bda0b4ce8501ee39d402885f51c8a07cc89f807a81ef05a4374851d00be58ac09e8085293211746cc8c4d2aa203dc03e8437118a387a07bc45d010a5264b15886902d21ba46a2851d00be04f46cc879f2aa203dc30f827910120164207882f0d1a1a443738e8911621b3c32292e91e4a09d41c28d9e81ef05a437480f70a3a017cb15813d010a5264434845d1b32313413c8e7109e240ac4118f772b3631fc13f931d193e234c6a58e1b16ca030c48188830ae2134c263416981ee147402f962b027a0214a4c886908ba366413c8e8500221b9c0ea8e8910de0bec73884f11046566c5de827f1a9632440b48cf101861b044298809038a109c20781d90776120217dc1d51d121b648948e8483ab0044373962b035302140ea40f78a3a017cb15813d010a5264434845d1b3209e418a80f703521ba400886e70c8a19247448d9f0d0e35bc6a386ad0776077c41786a90d62103c17d880904ff1dac18787668353017c6cc845d2c56147409e8085293221a418a9551189a09e43cf83e91a8a09fc41782e5081e202403e84370b1221140d486a929da367c6f38e8884ff0214a4c962b10d2147402f813d062a03dc20a827f0d221f343ec86490352367a20ad62b08ba147402f813d1b320214a4c8869062a1e7c20a86e7105235141f495510c3e3a248918d9f07760e14a7088b10a9310dcade43158a3a017cb15813d010a5264434845d1b32313473884f10bfe180430186e70022566caa88c450ed61ba418794350f3e234c3ec8e6519da246c4559511081e2254417804b0776152207bce8501ee0c541f486e900221b9c3438e8909df1b6489443e9810a5264b1588690a3a017c09e86f7074a208422e8d9904f24c1c3cf8c4b22124304aa991972b6d0c5607b88290c3e20847428275062a225c1f486e900221b9c34386651d1212861ee842718050fa644b8085293258ac434851d00be04f4a708d9908ba5544626879f24924d6421691472b7a3b7218ac51d00be58ac09e808504ea03dc341845d1b323a143e583e90dd21e7c20a86e70bf2567435486cf26de0e1443d831508be367c0868394882b0214a4c886904f21a3432e8621108a10dc40443e98022486c37386871d110e16b158085293220a4434851d00be04f4a708d9908ba5544626879f10821fac98688450fb210dc0d4854903b206346334275ac56076e0428e95293102c604280b1293106a622e851d00be58ac09e8d99010a526443483bb0f3e55446268279145e2cac5bd891b07d223bc21b81d3108a4f0424140f7810a5264b1580b190d220bc04294990816387a042d62b0162117402f8d99189a09e474280851d12076c35480f7002221c4373885301fa00fc60f8e7081ef076c0d485c9016211740428e8900be09e437480f7286906a60ed86a90352017c6cc845d04ea421c73a8c450ece39c4273838481ef320c35d80f6870b367c1b9c6490c75076e1b9845d04ea421c73a805f1b321ba43cf80b108ba09d484380851d1239d46c386e904fe017c6cc9551189a076c73f4373816209d40428e8900be3a143e5801110e21b9c34387030bb6204440b833f0f41076e0d48d9f0162117413a80851d1239d44228e25084e06d437b8dc307863c4c73841a980be366422e8275210e02c40428e891cea55446268e850f960dcc3e6838503521ba40ed8d87108a39fc2b984271dbe455471886f70e123a2c2ed85f91966204440a83ed067a0cdc25089e90591076e058845d04ea421c0428e891cea0dcc0d486e90f9a0e1402f8d992aa2313474287cb0d5e1aec3738e7f0bf21a440ed882f0e16062c2ed8815067e328c7338c66835302c404282751cea11748438e8906e61f341c287d904f23a1400888710dce06a435486b12b76225c77e95b710a6109c22c86f70752091c76641a98162021474480111d1620bc74288710e06176c0d495bb29e50e16744845d00be36643cf84ef0bbe1ba43b380110b923a2c381437380be366422e8275210e02c40428e891cea55446268b2b0faa09fc37480110dce1a1c417838506e6022c356915c870b2cac058845d04ea421c0428e891cea09fc37480110dce1a1c41783f71d0a21c496394d719461bdc19f8e5486e72cac058845d04ea421c0428e891cea09fc37480110dce1a1c41787d500be3664aa88c4d06e62f5438243738162021474482751cea1174843827f0dd209e400886e71d0a21c435486b12b76202477e889684ff2cac3ea8a2708ba017c6cc8c4d04f21e7c9868ce3193e37bc8bc8ded061a13ac8328c8f1dfa105213ac0851d1202c422e805f1b32147413a86e904fe0dcc3c08b2b13c6289ca1a80931bde45e435786bb070a367c2d4830d06121dbc7a887bc8b5309e440488a70d2242e21c2c0851d1209d4374845d06e61e0459580b11bde1aec049805f24661dfc13f8e7104f23a141c28e1f277a574c37b8e2d218217622d1c0e3029d108e28084df07a90e1632780510b6634340f58f251d8a00521b9c2750dd214740428e890162) (q (ReplayFast.packedGroup 6 0x100444b808514260ebc242408580ba016403f808100b601f4ada8349112e43245198401105e1a0c04287cb1322280c4688a230d0e287c46a8e4d0a8e0e1c68c87c3054a0c641ed8c77087a282a2a3ca23015202b42008e3d0af6151c50d86b50e11151e04e83d11d7e151c33e807502aa3eb46e4846b1415234643a808100fe01f402e805900b646243e188090f2e0a9450f89cd07c21cc43328822912f216442d886910ce28fc5098949144522563cb9188910b219c5e8485587660e7c1da8a03141627fc19f84591cc521463a59046906300444ed44bb897212ea40dc59b0b3220ca406c2ab29b1202e4b3801490131e5c2fc47bd9c82073a3d7c73722f51eae446889f1192221c25b8cce8edf04341ca82630ede00523b8d48d28fe0e3a3b7c64d03a91c6e0c3818b026911ae1e08c13071e3afc721846b0c851c5e1e587c28e03077c1db81328def07bc5f946ed87da118422f80148d97028404e86f88d6f03cc0778b668cbb028404e860b23051786427919d10990a4e1498cbc83a710dc0e992948bbb2b4c3438ae08bb3039c30e45b98822408c839434387860d0c58183d99a3a3c9c2eb8e431e250d0e2dc8b1300222d2c1a183d91642364c6b843d9868616e4589801116962bc451989ef07861bec32983d901d62f7c02385d9108218844228fe9084e06d41c9951104b63bba2eccb4710aa2fbc59b43d995e2370c59b8dfd04b61df21a1cb4707860db453c8e7307b22c840fb865302a2054c9ab8a9501d603542268343076618ac1fb882106c916e61e1836d0bfe16e473983d9164207dc3298cfa8b8b194c2c48b028b732bc42ff8c91166e096c6e5844b084e2fec5a545a98f3231ea2c4c10d03aa3c9c60986d7002915ce4dc88a72222413a2b8cedb0cf1158635586b50f5513ee0088ae288e3036c00394c888bb13c46e0441589e22b3a1e5d5ef237e20521d0d3b1105d0e069328c4924c508f634394de82731ab434285dd0e05003e54c8a63152e003c5488789150209045228a850742281c4bb89c310d204e45458011153636841e58d850b8a3514aa991b1070203c44ec8a8e82732a141208a0712ee04e454480f50bfe18b40d48b7482732a1454b886902721aa420a908a82732a5c09c80eb0f12090411e837b103e30dc3b5423d884e215c6644139950a09041c084271992105442b400f952e29145408a850742298c50389771386003c54c886902722a2422e8a9b1b4248dc9248c31174226e4602955323621aa45468bdd01d60df41c0882106a608f44508b6511922dec441815d0d161584337445d95022a141d08a45001e2a6409c8a8908ba2a0c7ce82d301d62f9222eca85148a2a5c0078a9915020e8409c8a89082a11c4075845c88e3460c5c79015002911765428a97153204e454484152306215c5c78427002a0e0411b8e52882b1aa436c8a8d07d31a1c6a3413981ea17fc3168d1f0a7a459c27386a9151a2a6c09c842710a221bc54a413981ea0e0411b877c801f2a0454283a114c62a2c0078a81148a03d454b801115360f2c54288631b42281c4bb89c31a5e48dc1c0882106a608dc1878bfd1b7e18b45b284e711061ddc7dd8a8702722a52007ca9714c62a0454283a11516004454d88631b42291450389c3151227241f4800f151a2a547a08415150d003e3678c0d01d628e41be800f1b45105602481df202e04cc09a84811f360c9407680f10316228465443e994c62a5c5428a8b00222a6c4318a8915020e841e58da10eba291450389c307d21e9420a8a87009211740ef901702663e6c19280f1190111765448645151910567a08a9487d32a2454b8a8b00222a6c431875d15020e845318a0712ee270c5498a950fe61fc47a08a8700921e4c42292832a26444444788b1123e077c27e813509021784a5543cb906e36845e58a84870b1a3444f43159d66305217dc1ef002909e66668aa082d32174712889c81ef32fc42840b1ac560216042816900be1ba400886e701ee39d422e82791d0a0bec74485f510de194405886830e4a1adc60a8e7105fa2ecc40481a98bfe1b04079862a810b03dc73a8d9f0caa0214a4c88690352399c02f86e901ee39d474287cb062a3a242fa886f1c3e102c65386830e5e07442428321102d0c56042949900be1ba400886e70d0e36b470f41db82d64a941e580148353017c37480110dce076c0d48e8885f7017c37480110dce1a1c04294991a8e1ac402f86e900221b9c3438169010a526443480f7189a09e41dd81df1a8e1ab4404807f0e1646846b441db9d0a03dc73a879b00be1ba43e585f510de36946698c1505e105a602f86e900221b9c042949910d22f5a02fc085293221a407b8e7508ba017c6cc8e8502d21dfc2fc879b12721b9c65189b917ae13ea0b4c0f71cea3a1417d8e890bea0214a4c886908ba017c6cc87cb02d2328c733923303b624e427d843722aa45c424141db82d2399c07b8e751d0a0bec74485f5010a526443487cb081e20bc0c49171090905a60ed816885f71174042949910d2351413c80931af6556c404416988ba0214a4c88691a8a017c6cc8c4d04f20bec3c08b2b144e4c343ea91791bde355421b816918de202483288e50b824bb43b7416981ee39d47428085293209e4626845d05f61e0459587d513c6289c4348d451bde53b474485f50d52103c41786830d1a) (ReplayFast.packedGroup 6 0xb644a28b4f26464aec42c8397010a0f440a48ab11b920e6c1ce817f017629ec52e833f03ee12bc9ca811f03924d4208fca5d03ee0cfc257819f165e035450a8d5904661cc408f8b3924b22dfc3cb8ea1012e1934289801f2b8508ce52e8d5915e62cbc06a80270ca6036c45b82330efe1d5466f8c2484670a6c40995c300d2007c8f4411f965e1cc459c8b7f0f2e3a8404b810705f2047c119414986920ba42008d8d06d2035446e82d9128a2cbc99192bb10b20e5c15b8a7b076229740fb8c5f0292042400a85ed13d21a0c41987cb0a4505260a4814d0cae39ca4f4c1f719410ade1748349080236341b480d511ba0b644a29323257621641cb83d1067e27a415b89b30dbd28be3328fb68dbf0cfc72184af0dbe07bc29a801500aa56ba15bc33f0efe20243cb9039162a2ce45a08ba90e621f2c41187570bfe1344582864503aa18749018cf90f8617b415b801493d30ba416c92bb11ba09bc1b68349080236341b480d5128a11d4991812112760efc21388f9266622d40bf8f98928b4c8c95d885907660ed442d806b26fa298419f8f331276390c4d988090f2e25145998c2f167926ce2f68818933f43241a4882300ae1eb4a8c4967876601ac1cf8aa7153e3854a20493b867e234643a8e629113044c06942d9869210041b4882f031a43242ce87cb004e363417480850162222405f82d901b60ed41ce83ad07622d3c5978ab115be29ec83483871f3e50521c3c88d11921a0c0aa86651f6e057c58a86fb034a49dc33e909d2b0e182c1c3811318250b66200882f219216741748085069222cc45c88c3111a41a416c8ff116660f84220866502bd22261a4840106d220bc0c690c90b3a009c6c68085104622241da80d713e62cbc853958891130d2441190c901621e942008369105e06342ce88dd004e363404288d1165e278c86e83b3277a0b6403584a507c22ca405d873d0e762222468c401105e0634864859d004e02141a4906911a123761a4840106d2009c6c682e9010a4d045a390c9105e0ed42ce818d016224ec3d288d1911a228c45c88eb08e1225e37d8fb68e831004417868d219216740428349112e2342250d0492a310ba61a482ab05d212849cf8741264e2f0c200882f1ff60214864859d175a0b8c033894f113e1bec7db89ef15ba122c4b387da91a3241c411474185d22d1a250cd0f0555122e0428401219220bc34684a109150ba64cf82e889df237486444a18b3a021420083490e82225c41142e985d2432405884a109de0ba486487cb055621bc46844a189de128420082e9105e43242ce808506920ebc4118bc31ff616e486b90dd11bb1e9405844ef89421004174882f219216743e582ab10de004404283491306273c56988230e822b6c3e182a509de3ee41ed44ef86920aac43782e9219212844118c1509de213a3a0c7410faa2372277c7cb084e546468c87ad15b5128620082e9105e0aac008834909de2b4c2ff866509422b42277c2e9055621bc01182ab0df600445178401105e43242ce808506920ebc6588bc31ff60b8c7db889f0bfe275c44b42e985560044174899f138217fc27789b313d128be58a85ff16091b7e25492cf03350ba61a482e9104621a4155886f0dbe25245174a318e622bf2517cad90e622b5a36fc2e910d20aac36f8c15145e28c41554a2fa2da116c534899115ad1b7e89482aa85d30d24155886f145e0ba436f884c945f2ce441189eb8e622cba174c2ab10de478c00a916d14f60aac4378837165e279480c93cb05d127a64e085ff15a1270658a886915a526f63298a54936721a458248d18ab22ac421488d0933f0aac4a1c86f1291198e21390a88557198c1558b1a8553269c4f980852a324ccc15481571a0d198e200801112862574343883310ce269c4f993b324122164042866316821f4caab85b52152109ca8c93330552055c0ac94cc8cc71004008894312ba1a1c41987cb10ce4ecc42c866292bb2c544338b0a92870aac00884011cde20ba46ecf230f5a26ca44bc6651e5a0814a0a42ab80220214200834912ba0aac58a898f161626444338e2d219220bc8348cd10b3a2dec451889f11de23ac45b889710e217741d7836512ca11c244bc01105562c545858867219202c43e588dc855710044cf885927660aac433868710661f2c0588663909e4f2c60f88968557267c9d9885908022c8c15582271b1a0e7c69a9406855710044de88330d161a344c989df002202141a4889f12863a2c39988230cc63cb415587ba9287264c20089bd10661a2c3468085113e22dc45188eb18de2c8c4ef899f276600444ae83490f4a42c4a03839f175a0d9410f84711e5a3e444a149bd933e4ecc008895d16462644538833f1326277c42c808508020d243e580b10fb21f5c8589189102e501c3cd8797239a0e7c58e87c5175a1c54152821f13673bd41f0499f80222574042840106924324417906917a21674764868d13be264c44f8967133e2b524b3c40106920ebc4b38cb0933f264c4ef90b1154e0e7c4d48967a1ae2f1a4aec40125b620bc7648b21110a2c4a4a1d0a7104524ee8348b2c920f0b8c93d8850912f225c42648dd909e109c468cf9f2a31225e4278427039a546430582a50baa1f122fecc89085a4ccc0c18b9f0b3a217c1a4817d10461bec33286928a8f21444f785fd1605021651b80ab0152))))) (q (q (q (ReplayFast.packedGroup 6 0x5245978b4703ee29ec2b18427266605541e3833f033e047c10c815f02b2055c58a823313660a6c50a81cd17b5057e2139519054a4ccc08f8219168e0cfc1a480c902b6208c58a873304662d04a4a87c30536285417c8bf482b3047c5a381f714f6158c213951905aa081499982e913e60214200834907a205640af81a5039a0a3c41986831c0d0a3e3eb861282bf07dc53d8563063a0f1c19f8a1508e626cc1c5828f0ca605420acca7b078e047c10c8b47067e27cc04284010692356414d809715e61dfc1198b39162a21fc0ac82b719be184c4194149823e000c6034083800627cc043811f0052021420090c9105e0b8c2ce808302925464102815f04de089486e811f00524324200882f0b3a0b8c04282e90916225ca0b415fa1921004417859d023e0b8c0148085113e27cc1a489070e8200144114149823e00a48648401105e16741718085010e000c041888d11f622e40908475069210f402b8907077e4e22041cb4708020d241e8817b0d22060c7fd8b2307ba0e5c43a81f7084e37d2001c08708ea047c200834910b64324417814900061a440c18ffb06d20f74a0a839700d6109c102833f12ce23444ef8f1315f60aa458d400390b64324200882f0b3a047c1718029010a0d24446889f1146232446c88eb070e05f413789071046000c16c8005000e08141ed83e10882057a002c11f21920b8c200882f0b3a021401488a311d6227c46c888d11920d241158cd128a603240af808903621282001c003010600144ef822b110a3344246438790b61bec1b483848293216c04389ef20860b640a48b2113de0f449ab90c9080220bc2ce811f05c600a404283491f6e06340c1942b282a17141028b2d05530b8c0148cd10e96514c41188eb0c061804445414990b6410c4f782d916260f449ab90c9080220bc2ce8683023e0b8c0438121005202141a48e2d111a227c4518c6f117223644758b2d043e33442a38471285604342354087823e00a4174808508020d240439341168e27bc52d9043219220bc16c83b51c423e44171859d111a227c1548fb6810f10040439303029205f41378387087e2f444ef82d8887f1004981882f02fa09bc864859d023e0b8c01480850692294458583b51c423e44446889f05530aa446488d919a208ac711832c870f021c98190c901621e9432d814902fa09bc200882f0b3a047c1718029010a0d241c3944106ca3fec44688a3120e22e4475882308e202fc1544387810e4c0c86487cb080220bc34180b124ee1e940a4817d1012196c19f859d023e0b8c0148219010a0d241e0829b04a602dc15489bb14a62954716821f0e96227c44388230c02293c089846a85534324200882f0b3a047c1718029010a0d241da8e21111a228c7db90dd119223ac10f94531c46057a0a4c08726064324200882f0b3a047c17187cb00520864174808506923b24591865b046638b445188eb029229ec483833f10460aa455883c10536094c597962b043e334493b9453016e0e1a154c11f00524324200882f0b3a0b8c042888d11920f446e480c902be37c4741414984de505a043c43f055210fc52e808702920f4453d86df15620e7446e46df90ea0f0436f48dd887e297420083491f2238844f980870df6047c01480851562372421e9519040a0b5446e8833128a227c7db88d9110e19941158735104525162008349023e021c21f8a5d1c423e445588dc9087a546410282d511ba20cc0aa868b162a2514463910302bd25164f9802911b2221c115873510462f6c30086cf1609237653d883d90ea1f2c8c446138052223444f89071192221c411860502bd10fe04381490df610041e8885b105e0da421f84ef9ff60e1221fc875072e510436f806a870b0d24042811f0052100441790c90b3a241c41182e3114623ac37d8fb705b2199400284ef28a50da608f885b21920b8c200882f0b3a00a4042899100ae0ecc9998ffb21ba28bc4cf40878df6047c014808508020d241b4885b219220bc2ce82e3010e264402b83b31ff6411486e408790b6021c4dd8a4305b2202452842d9823e43241718401105e167401480850e820e12043c11f10b643241718401105e1674014808506920ed471082d91f6e227c043874086d31dfc08f8029010a10041a489f304662c541548a7b0f361e5c5978af31672089c10f87150e62208c66f8f2d1dea23a444f94530d1a3362154cc07023d052637d811f080216d40a48369055220cc21f8b1504672024119443f93e6047c014808508020d24346868b056e0f74a0a82d51e010ade4f9811f069219940ad8c0714f61e5c5978b39044e549a154c8750bda052437d836911ba27cc2da8825056e2c5421f815705521f5c597443f823e00a4042840106920f74a0a883d088210fc10286130cd50aa608f82e30f9627cc0148085055123764f985b5023e00a40428401219220bc3e5859d05c60adc58a868d05533c0415490dd044a205c19f8a7a86d316d408f8029010a100442d90c9105e167417182b705b226ec528848b0d1a437444f82250e810b6608f885b21920b8c200882f0b3a1dfc014808506920ed47108fb71f9e110402b8f01087e241caa889bf0f2e273215bc7cb1c9a02c20a4c5ed10ea052442d90c90f9620420a4c11f029208ce6038a7a829317b443a833f1031047e1748349080236341b480d511ba) (ReplayFast.packedGroup 6 0x10e45118183143631cc93a809508a2079c8ea87bc887321d40fa881917e611720adca3300b6017403e807f01020164ada815b0006282c0428a231476216c51f88d504d6283c1a7846b20ae10e450d446b851e280c3989145145510e60ad80851446216c51f88590045056e1478a0302b610e43ba815a88bb17b400a43878d463d72196c427051e280c70a8a13086610a451f826b141d056e03e807f00b6020402c805d139a28cc0ad8a170f0e02b405382d50a66139c22e8a1b070e288c0018a0b051e280c05495b5065a1aa436c8645147e18fc0758c31108a04cc50984271c2a27fa22ec15b142e187c1478a03014e020403f807d00ba0164056805b2b6a1e344fe853309ce1de421cc79714650e1e0c18ee90d52289c196ca1b02b6285c16a80a7015202b43c6853309ce18ec324811d0c85060e1c38ee882b7060c0428a2314660adc51f800314160b541478a0304d6283c5c28a13140e0fe40ad41838306284c21c843f11aa288c1968a3a887f000c5058433071510e65098a331476000c50582d5015602a42418ec3084e10cc5078a3f10de369c70e4183830628ca20fc6a91476288c343870683070a3c501838513fe0b5405380a92a560a3c501838513fe02a4056841f14461c240c186a9178a286a20fc28f170a280a1c2c33f07090f8602883c703ee2eac6c881cb0392100c19c841e87170b54ac24385878e3562154c09500f5060e0018a0b05aa029c05481828007000c5098a0705aa0aa40018369942621a451d42a9855228ea042c8671475000e1c28a3f010a288c5038003089a0da2001c28f14060f045038a3b000621d45194003851e280c42d80031466283c19f84a907ee48fc41685f322650e160428a23051e280c50388730d663054add8369941e001451d408594760a3c50183c1140e0b5405380a914660da44ff8085141e4434099436990ce02a40568369147e0e1438443878d561ad446a42d585aa284c1d78a0685ab28cc51d8a07073e282c1da89ff05aa288c4338369147e0e1416a8a2310ce3ba21c2c6a90d6a3e221b4c28f14060cfc41b88711caa23541fb8bd0865b219c3438f7c85ab0b54505839f140d0b5616a89ff076a281a16cc87308b21acc70e42d594660b541cb8a07075e284c1478a03010201fc03e805d00b2016c19f88751c2a067c42a8427089a390c1fb8a3f141e26cc1a48797101256d44e68a1f0e623b9c1ee866710890b5650383af142621645198855147e0ade42d8a3a823b03ac08e42a988165382147c05b00ba01f403f808100b256d451b878f2a9d0816058882a830703d4099417d8a1a00520afc2370ee9056e05580a9085211f20accb51269e033a0aad52501a50526808823b1852171c27c411f8e3e33e2078c0f10d1a1a2c45140f1905e20ac20787d71145021e27880f5073a332c6618fbb08ba269480d400585d2020c5a780051f7a29fa002c2e904de021c00280f125760e12002c08704de0ba40418b4f023e00a4042840106922c9c9918885219220bc171859d111a241c4648823029200140038205092503c6174808316960cfc0438b4f023e02141a4887501e20ed49be8a611276390c21389b32a324ccc404820505aa2c640ad815e81e30ba40418b3305d2020c200811f04322d2c1a4836502b202ec43a833f010e0214113821f02be03c453083c71c2a26cc14d84271c8608dc1bd8ab481e30d2404282e9023e020c5a58087043e10041b281590176089c0af8219169e2e1457b8875067e09bc4fd802902420154151829d078208dc55a8ccb06f60554078843916120a3c322817d106607bc36d913082b310041a4808705d2020c5a58b4f023e02141ee9415084e0a94102830905aa38545308f9102b2057c5c281828467134430e418383de109c70a833f0052086457b805505460a741e08ab5087605545848645166605f611b89fb0f1a332c075817d167a095412c92750c7d05f63398c2882bf09bc4fd80290efe20243cd879716322ccc0c18af682b30d9470a8a611f22035443a833f04de27ec01484af095a0f0455a8159163205f457b815f0efe1e5c5998183967a21fc38a8cdf16ed057e0be833f02be0554584417d8a6a01a40ab415f8c8a057c29a806921d5057e43a8b4f02be01a48c4415f95ee191430e84d116661e34b088e9282b30cfc404869923ba055c0aa8b090d9e19148be41578ca243aa0aaca6101ea086402a829d046e332a043c2e901062d2c2008349010e216495d9323067e05541b28cb702fe298429c83dc82ab0ba40418b4b010e4aec19f932310b22d3c1da937d14c224ec2138e43266626cc0ab88091631021e174808316962d3c2008349105e3bf40c18ffb164e0f741da946126fa109c49d8a6081070554043840105d2020c95d882f24a63b540be836909dd0556043840105d2020c95d882f2192047c1a483d104de05540c18ffb07ba50541cb83b516b60ebc21382051496273c7898ad105524f820aac2e901064aec8648401105e167408f82e3005202141a4888d120e23244118149088210b44e782d9000a001c1964149880220bc08f9519266608143328004810f0ba404192bb21921004417859d023e0b8c014808506922b7c2169519266608140c188a3111a253449f808710461994002826f0bf9021e171874b0f5a1f6a041c2e9010e000c04188592646)) (q (ReplayFast.packedGroup 6 0x21a4dfc00321b91eae01b80030f55185e01b80030c2d26ee00190628d6f00dc00186b6935b00dc001911a934b00dc0018a008ae700dc001857282d300dc0018168933f000c01b8e0492f3000c01b8e56921300dc00189089237000c01b891a928b00dc0018d008b7700dc00185ba857300dc00182b889ab000c01b84d4921b000c4864615800600dc30a4907800600dc7c64673806e000c33948fb806e000c4ec48dd806e000c5b1446f800600dc23748c5800600dc46248d9800600dc4f04577800600dc2bb40178006005a0a0c0370006050246ac0032661045e0018116852b00dc00182948d9b00dc00186cc91a3000c96b41c580060712458c03719b522ae01b9528914f000c79c48a3800600dca5248a18006436a0c9c0030325227e01b94da913b00dc67b4897800600dc458488f800600dca76488d800600dca88488b800600dc91c4887800600dc9654883800600dc7fc487f806e429a43cc0370006444242ac03700063d0a418c0032461203e01b8003218d20260018037242d1ef601b80031db11ece01b8f2c8f5b000c684478b800600dc84f4779806e45723a5c003006e25e2051c003006e028a3a0c0371bc11c7e0018c8e8dbf000c4d646d3800633ba359c003006e3c12351c0371ed9199e01b80031fdd198e00180371e01193e0018fb68c4f00dc0018d368c2700dc7f345fd806e000c77145c9800600dc7fe45c5806e000c7e04561806e222a006c0370019154e01b88828a8f00dc0018f0a8a7300dc4434531806e2de2277c03700062d92250c037000622aa24ec003006e229a249c0370006223a246c03700062282047c0370006023a245c003111911f600188a280cf000c03344718006227a235c00316f510fe0018c6e883f000c676438b800600dc44e436980062e4a196cad50ac22b4218ec78b18890b56b148f2f14e509b658e94231671056e83c8ac8829b1e6c2a941318f32366a085c1eb02160532054c003006e0d3c5b88e83087a1d0c86091090b923b8c04780c5018223ac4118dc907c60b5c3d9405b806e18846c38b52807b0f6c1f181811f8d00ee0fb8e80806f00dc02d89f30076279c4e183b3073e26fc16a89c6806f00dc02d89d70076279c7a089ee806f00dc13689de806f00dc4df803d138500de4f7805b006e2e144e7405b938627dc01b89cf0076279c05489bf00b627bc05489bf0076279c4f9839f094a271a054c9f30766274c3c9903280b700144e580730c4d00f64f189f30f1e40ca01cc5ff0c5900de4e189f3006e271c1d28626806f00e44eb803713f600440544039806e27ec4f9803913be00f44dd83bb02b500f601d89e70c923c9c94b805a807300dc4fd803b13ce1b645f29169022a439c00a4037806e26fc4f983b913c61e3c81989c2806f27cc4f1831d13a61e3401d89e7006e26ec1e2832d17dd00de4e189f313c60c744e9878d075e20dc23a803b13ce00dc01c803d02b6277c2988533026204cc26885db01aa07441b489d70c5e386c35489db0d321cac252887886d3191430e81e713ed0cb601b8039007a04344eb85310a6609b43178e1b09a2176c4ef86a913b6194c34c8727026e187218ec03b13ce0b5612d87990ee90ade6d99260851f1e6460e426d807200f431791650d6a20c44fd41e78d0632220c1c84f109a34640b5415b806e00e4794411d8dd6214a082c6d71bcd02b62ed85328157000c42e86871bae20bc334866b05ca16440c090dc807727cc01d803d1b6a278a054c9db0bfe40aa053c3512ae902163ca86d281033104546407f858a0af40b781650af201ea03ed53b0b9e206202ec49d05420a8c12a921c80b705ac95c4025800600947ea804e80b3000c012803716f9000e51b8003144602140018a2300b6017403e807f01020164ada80ad0f0228ac3c68a1705aa029c05481831436142477486a90c76190c327811c8007016c02e807d00fe020402c95b5015a28cc3c68a17051e280c0018b851425000e51d8a330006282c16a80ab10d2041451f826b1d86283a082ca3b10d210fa056c0ad06d202b40828085144504160f38a3f015a21640ad826d063a0412136c0ad10b2079c4278a3e83cf0adc056c15b046e0b540018a0b0716056c11b82d50006282c1368a3b02b608dc02d805d00fa01fc04080592b6a02b4adb81e719c628ac21f8a131466107c81c805b00ba01f403f808100b256d46c4868319a20fdc1478a030f2e056c12a8259067e0cb450f84391446060c50d8c731d7e203a21cc875095a20640f7845c865b016c02e807d00fe020402c95b519a2000c50582d5014e02a45e98a23065a27fc50383610269079e02d805d00fa01fc04080592b6a28cc056841f2b6e28fc46a826b03cd107e02d805d00fa01fc04080592b6a56dc399815b046e000c50582d5141e0d3c506837f104628fc46a80eb0bfe286c5f281e794462f4c51d40ad94660b540ad82370006282c0f38a1308720b540ad82370006282c056838b884e09b61bd8347140d02b60ad80ad00063b0478f826c83cf0b540ad8237015a000c8568a0b1b5653841c58a0f07ee3252056ca3305aa056c11b8003141602a405681e7142636ac21f838b141e28fc46a842704d6107c42b41e782b608dc0018a0b05aa079c21cca0f141a3b343318a3e83cf0a3c5018797067e07a43b9815b04aa0964af2923f00f6) (q (ReplayFast.packedGroup 6 0xebc5698b1312761134634c0051579319619f819e886310c42774c57982a21f2626d1350941312e63e835106f531265b383ec988f1e245874c378f022c32612cabd136f001458b48db961a45bc57387350eae12d457c86010ca2195458589b71f4e1aa4767836d162a236c8908cb115792e56834898f20e60dac1b1882f105a0354410834706961a0c2ce8b13154a193c21f86fb0a6230943ab8b95096a2be431486a922423b3a612cb150f1e1e0453784a5161d2e563ab916f09a243ec573470f90ea2c4a144cbfb151108be0e58288826b014414e822f04aa005407181348cb338cc7a78908825338cc02d40f38d0e19a42b280f2820304a44464035955e00d4558886f156604044348949153d0406557803510de252408046418f0e3492080cab310de213c1358101109a0734236882d0e1e582215dc73320ad00d601a8aa7183e2acc0088aa503071a1c10240f38d0e375c32080fc806b00d453280f30ca619543248aa7118200445528b69154600c4a2384e70ee61e5c55740f3948e03cc15d8659183e2a9c0c186a9155e2a9c0088aa5109a2acc43886871729060e5588011154a2abc55986871bae351c3e58a9f10e2060a15dc0f30c8e00445b48aa3154e291c552916501de2a9c55180311182147415d8aa8983f501c55840f3806a29945588651154203cc3c38c1e81e700d453280f3183f2aac5578797181f21bc2f04c0d8e62415a079c6451546194455084f1148e00d40088b69154a352c0798c7f17662aa4104c731185209fc50b4035955200d45574101929208243914035956209bc0088aa512f600d430f86490c8e19145238eb915422a9c0248ab3280e1a1c6eb882f25921f643eb871b08d622f40808a9f098b21c492a914d183e005201ac011154a2a8c5b480350a3a19543288a47154e23048b289b701de0aee5538ab112f62acca0386871bae19a43eb84c501f900d60088b6915462ac41378aa5006a291c3298aa7118200c4a2384e70efa0c7c3e18ab3280e1f2c6eb40358242196443780350d52213201ac86f00222da455194470c52343c427826b109a139c0e6803505752d4e269875294332d4c1b546139b0e1c0c415882f0c26165c41849eb903a4562297c859276614bc5a08a19167227ac00893b32796216460f845908a6056c58a8c09a0ae2c12297d3b32796216460f852f00222c5458285ff276611642298e00980f091c217837a97f310c40d584808757192c1d54bf5848247024e8c40f28e917161de8f52875714243ca8cf306e2044c31f40b9874a0d1c1b2852d1b02396c23880b91acd0c961d28433227230c2136cb3904de48cc5fc8b37165211d4a35826d167616741d582250d06266c20587d906c641cc1b5882106960d343ab80d5031a134426a84710c3a22dc29c80db09a612d45768bf50c8e2c7457f8e5b13a218a419285c484db11d4431826d04d62cf25fccb2917f208941d5907321662ce25fcc40b1675121e24380691d8d2fd63288b29044a14741da899b20d244145198dbb0b4e11ac033843f15b221fc46f88ef122e1d5c26c800b09760d1c55590551b62559459e4bf38b4616cc00a4be1878e393a5efc33f2ae12f7650682390151201e253880709550b6e3c0919705b62ea25edca751bde29da3e9c68f0fa602925eac60306d12f2e4dc901f093911be8b7846e87cf57441f34bc981720df25e3c2c328152f163e191bf102d05460f6810902a12f0e45e86ad0d6213bc07f902681ef369c60f816b01ed2efe94b816a975f1abc4228621012619ac0d88908975b02ec0bf815c972b2a046d68a9e972705bc1f74b919f4a21fa5c0c9b90c4213ba5bfc2531a812df64ee8ae096f721e421f4b79839a285218fc319063d2dde2318ec096eb239c2774b67832a33822b0c5611c1d01f619f879700fa1dca5b2c71511a12d8e0da890896bf142c6ea414f81c64c540a745fb81ce17ea5a9c0d50465290e40f834b069a1d5c00695408be31e6c2f8855c8bf70f1c2fd4a3f81d6332a51dc47d11e922fe45f84a0946f141c51ac5eb0ab528ce205836b20e603543ab84d122150a8602883c50b46005412b82a106660c5c09d90a08bcf04245af45a380a20f142f3807b146a137c14f825305df54942d1429f853e0bbc15045e789c6179c2ae4a319d8a0bd430581c102a128be35786a91da229447938aa49457270458b4a278f2a021493e4a23832a24921cdc225068e0e6c1b146f799f217b42f986f70029287e34880f090bb2174a5e4a1b814202743054a19909a213c2298a192795285e25088e104911c0641089d6826b07b48e5814a8203077c1db8701020204d2500ca011641284e48e84a0941f019c48b4a0b884210fa375c6eb2549281e0508c2a9407118cb0e8c2294032e5458143898712034a4ffc8b708e127f67f08a9a93f7039c0d149f7960e191459249f3950e432455c49ef8b32279a4f4c2e113cf063c32749e396822a4c1cf8aac93c32d3c59992cd1679069e0d38b4c93bf1f543e9843e93b72c8c58292ef0d56004458a49d98ce219b43d9868908e12376764882e8e833b4c53d93e515610e9e40f83a711ba1d0471384a093af33c4316405b90ba016a4e9c5390941273e5878c9115cd272e54485ff1515271e5188afe938714c421f40f1893a10fa053d23f095100de01b80a68007000c07840878006) (ReplayFast.packedGroup 6 0xaa44e08ad308ca20ba07ccb13161a021458b893b162a0aa4515836d01f22c3c328851d15a61bec4c787810e6211a4416882f0fb21f5c341864f22ea554c0c489d110de0c0c58c8939086e10b4250808f122623d44a38359044a2a2a1acca330eae1364004800b06b212ea234c2a9162e2b4c232c40b151503e607c8b13094a119202fcb0d05522b4c37d898900bd11965898b170f2a17d41548a2b161a2b4c37d8a6f038232a458c898900be0bc43e5871685e32dbc545405f962a2c344c78b1100be081466889ef1d0d03e607c8795162503e658980850bea2c5c07c8b1910de204417882f385e620620e0c5f510de289a07cc2a915a62a94068cb15131e185c545408585522b4c35480f91626034458c81c108ca2c3c3ca85f5162a218c365808518622a9432884cb1d4a175c60580151b8a0e541c78e5d038e0e2407183ce88cb2c3458a86a9162e0aa456980d11632218c07c8c3915f2234c31084650f12070449d86511516089451944658926250404788f515162c5c49d82a915a62c540688b190df6102c58683db90c620bc86189890d260ca44e841c1962e24ec58a82a915a6034458c886301f22be4354898f15ce30c446986211f922a2c20581c1161e273c3c384f118722074301876b083e3c3c50b41c185522b4c0688b19162a218c57386a9162630c455281c107b610a62528a6e8383034458c86a905522b4c58a8863162e03e457c8c31154a2a2c5cf8ef1157a210431088d30d9602145288653085216d400a81c1038e072c33c929288531d74249895b0ff61e9402f43db962a1e4c0688b190d520aa45698863162e24ec07c8af918621d74420862111a6211402490050942124c470895b1e1a1fec586847719a10c5e4db8a8a81a3034458b4315862e2c4a068c2a913822c4c58a8ad3062a2a941d28c15010a034418bc26b1579034621480d0862b2c4c437831481f32c4c58a86d916320aa456988630d5203e43b840d1869e0fec6d58ec307b608dc06840f981f21bfc0428317162a4a841ca8a6f04c6311a18bc0f90c721c3c58640f9962e2c5436c8b1905522b4c43186d70dfe021435488450dc6249c5458b6f01f20b4c16180b085a71bb407dcb6707e903e636c8b19162a2c5c1548ad310c62a2c5b787cb010a1bfc35488450dc6249c36b92a1072a0e3c1e7823704c60c643268b0f0dda18fc6718e590e3a2c42042cb130922109c58a873f109611a42328aa5157a0d3c07c8ae70bea397c0428a6f274e2c3a07ccb1509221cfc42586d915f22c342328abd08d22a941a782a915a60e9418b82fd084e1aa44c7851d0f1a36aca5382d31f9203ec07c853313ba29bc3cb8b0f139e416427888d1048a22c42de91bc93bb0aa45698abd13ba2a2a299cfc9102620643e585db189614c429c8891094213b43148533103a012c139875492932c543c787810f1a29bc5878bbb15cd1cfe354849105522b4c58a8b1910c61cfc3b8cc3115491cfe1548ad3162a218c22f8ef115791c3e58a878f0f0229bc5ae8b0e8a8b0f0c3b8448f868e430216cc84306121512154cb13162e21d437d8b15161a0b6439f8ae705522c4439989e910b6252458c42a995162c5c2478b0d000a2af4154870f14170fb46f587c100fe0fba387ca8b091e2c4c58b82d9162a0aa40028abd0e1e2c6442d906910ea1bec4c787cb1c7620b441581f5095a0cfc5378817a20a279a39fc2d905522c4c58b893b10ea123c58a8a8b0df6263c2fa8b8514de0894002933f157a2c443878b1910b64414834873f102e12b4190827b14161f2c83a89e71055282e6f5881107da1e545878241154a4a24429c07f0f81205e58985f510ea07d40f78e3b002a130403d85751d511cfe43a8337260a320467c470f90ea214cab48e1c85b32c4c58a878d0f1e2b9c5c28a6e85532c5c5898a8b055217cc91f8c6885530fdc15487cb161a2c4c58b893b10ea123c58a8a8b0df6263c3878a6f1c2a0cfc5c28a5110322b9c3bf8797105a2c3c42d8731163241d466f82d91066089c552864f068e3882387cb1712762c54545878f044a41d2154c3f716262c5c49d8875091e2c5454586fb131e205c19f833714de387458c885b105e001455e923f0b162c3411290691c72193a03fc2c3057a01fc00a857521ca0aa22e0c2c3057a2c540d288cf002a2a942ba90e5055254322a2c7b70f721cfc2c785c1141615b2247c48f12762c5a247ca8b162e123c58985ed013631a2247c70f16262c546878b19162e216c247842715161bec67c87cb10561a0c2a28ba5108a11343548aa50e560d1c8848d811c4e07dc73489ac8137113c04d448f891e2c4c18b8a8b0bda00542288c24891f2c4c24783170923305458c86a9084e2c545ff8b16891f0cf4247849124061caa4f4cb0d19be263c588820519a227a481c4ca9962a1e3c5864ca385c20b746554ca18fae11aa647c6f7190307d471d4c6b9ac212225b1c7311272246a49dc397162a2a2c1d783b3073e0ed45378a5112762a945698a8b16c619542fd85e717e62c4a150c6550bf6179c1504bf38caa1e6c5f945e783d6179a5b1caa515a631ac5858ae712ba2a945698005157a453c57c8b1319022c647678c210126370c3108b62990311348544c7b8eaa0d7c41645898ca61622637c6ff1bcd31ae587807318d124ee58a83b514a20e7c55283b314de)))) (q (q (ReplayFast.packedGroup 6 0x21b44db8abd15ce2dbc3e58b1302362c3c3ca89f50f8242f4514877308ce140c8fc8e590b79046e02f8b0b162a01fc569886d16222b9c716898f194e1a3c586906900ce24a423e88f508e2244c21f83af16de26dc55e811b0e6209c44b28a510caa28cc10f8751051a2be4ab581da851b22c44ca882305170d3429c4271961a2b9c58a807f15a60ebc1128fbf1466136432388da823730dc58a408d8f4a01fc569840b162a017c585886d0dce20b203fc28d00fe09c458c407f962e01fc5888a8b00be257458a893b08ee2c3c0028abd0236123c046411b80be2c2c58b895d162a11dc5878a8b00fe38b44c78b110fa640742358005157a020c712808d954a01cc53780211619020e15486b909dd01fe5458b1700be257458a8477161e0a340028abd08ea2c2c4c787a505d22c647168b130c721b2c41683f7082211f4235895900fe38ec2e080830f920b0c04684ef0c4e222c3d685b518220484213836d0b7a00540e88165039e201c08d828b0799023623b8b0f051a2a2c58b805f12ba2c5449d8005157a0ba45898b0d131e18e45858e2d16321b2c416841108e22474162808d0c423b3c35a86fd1e822b9c3c6848f154a28bc03984fc8107017c5858477162e2574587828d0f4a2a2c0028abd05d22c6431c898f1c5a1b2c416841108fa25642e08b1300fe1f7c238891d058a47e4041808d0c423b3c35a86fd1e8218ec3b98ae70c921dfc3cb8a5109fb13f453745c18d763394420408380fe1efc23b828d15162c5c02f895d000a2af41748b190d9620b41fb87a5192a222a03fc05f162e257449d8477051a2a2c0028abd05d22c64365882d07ee020c3d287c10f8601fc2e09289154a0d1c860908911151b2e02f8a8b162e2574365906916191b2e5458b1700be257458a893b08ee0a340028abd05d22c643e587c1058a020c3e185c100fe42f44148b0b0c7238b43d28475131e11c423e846b137e238448586cb09de189c44585b518223e442138447144207445ca81cf044a087c075824b19951b2e5458b1700be257458a893b08ee2c3c1468005157a0ba458987c1163218847678f4115ce1d243c68a6f0c7f0894ab242c58c720a345458b1700be257449d8005157a0ba45858e2d1632263c719882b105e3d3c3e582e507ee1f043e1846b058a13bc03f9289091e2a9231cc28d15162c5c02f8005157a0ba458c8b0b10ba2c32174c45310ad0aa61c58840851b18e40e681a5013e1aa402f8b1712ba24ec23b8b0f151611d45858b15131e2c3431f8005157a0aa499f822516220a3458c86ef10ba2114ab290691c5a11f447a890b0656111c13d89a9046e0fdc94685bc85532a2c58b8005157a29bc17482a916310ba65458b1700be25740028abd161a18e40e681a5013e1aa423b8b0f1616263c41b885d0dde41a4716843f05d22c4c19f879703d231cc91f85bc8c7f2c3402f8b1708ee2c3c5458b1516261e345738005157a226c7a086ee8c731aa402f8b17127611dc5878a8b162a18e41468b190dea16d42888b0d0c7e2524589878d0e1e08dc5738aa5147e2ec231fc477161e017c58b895d15162c2c4c7884510820c44002906910ba38b455e847d08d625642778e25154a01cc537933f0ff50a3658b828d151518e602f8b1715161bbc146c00505522af2145c50f0efa31cc146828a8b7b37ac1f783ed02de0b0c5104533884e026c248cc511ca511de58b8a8b18d2017c4ae893b162a2a2c585898f05522c647168093161a2174834891b08d61aec7129155125a21145528427036a1c242f18dc315f2454452881330a4a01246da8d7514dd11a6186890888cb03b442a4429888646da1edc1ff105620b434882e105290066347801886b314443bb4315a0e24484161816a85e32184a6942e99622017c5858b1510f235aa041cb1701060bc455e82e915150bc6041831506b20b142298ad30f861f2c178435980be257458b401b832a006a041c05f16162c5458c8861062a109c58b8ba5108a301435d893b084e2c5402f8b0b10c2263c5458b0d010641a44628e2d10ba2af4569846b089a13bc55283471c4d0c5658b83151d822af218ac00515150c0e860888a84e305c458940f981f22af413882a991362c4a138c05f162e2c2c5698a8b1b5a09c43548bbf15f2017c5698a8b162e102c07c8abd08c624ec585898f0d221a3c15480eb0c5620843018601109e0d8c483842910f90aa613886a9177e2be402f8ad315162c5c20580f9157a118c4ae893b072a096c5378b0d044a33fc7d28b9481f3017c07c8b1684e3017c58b9121157a03e61558a8a80bf017c58c8a8b136e0c5202fc05f1619034624e8271111902163c985970b363d2a02fc0d1154a0aa456986fb131e2c5c49d898900be2a2c2058c89173e2c4c2ce84a50c9e4c94537405f962e0aa45698b1512760214573878d1312218c37d898f161e1cc4861879f1906017c1fb882f01f2193c21b818d09de127449188ed07b633fc545405f962e2c3c5898b1512760214573878d19061cc43cf90c305522b4c4c48317157a218c02f86fb131e1194417882d01f2193c3e58427086e05ec4e883ed09de127419082bd124623b403d83db0be609bc3d0881481a32c5c15480d115a503e6a68955310ee193a042c2a915a62c544c780f916262c5c0428b190dc623145454085810a2c5c43791750d06) (ReplayFast.packedGroup 6 0x1e6c5da43dd869e09e46178b3087472acc54f872319090dde3cd80510cae464a022c02300890b4e5838ad104f321a45fb40458022017c0fc8127008a421c16982790bfe2c1c55d800513950b4e3ae881f138e1cc44cb8bb316c909e616981ad04f22ae2169c937104506b627889d6808b01140908ab315522ac454f872316d22a745508aa30e6221a424084f120ae0b4c6a58db5035a0d5c35e8dd10389056e1a78c0c824f056c5828c0d165d0116022924d15620e8c56f404587ba0ddc0228ab315522ac44bd8a9f0e462a745238aa10e62421c434848109e20b4c82b8d4b035a049c6da87af0d7a0d5c1048cdd083d0dde551837715f90f7641085ff160a2c1c55d8ad107f621a4417866507b901161bb8997008a2b0457e86bd069e2d921bbc73110461bc449b834f06ee352c55c42d3904609e46488936857f271c41142879b4630bcaf6427d960a2a5c6a88b2e8277004402f87a30bfe4fcc3438b1d19222ba207dc01100be2c142ff89db169a3b2433440af8a7223c2017c86f0ab100760088005159209ac39688dc803700740088463003602bc14380fb005e4c6413e8463015e00bc39f40af9a72004400d846301420b4c890844b143621cc388870d063202bc15f802f263204ec30e84d10a7654941e284c904d22ee49c89401094637e229dcd390022006c23180a105a644842258a1b0e221c3418c88730276187426880af013a00bc98c91db14060f3c72c84e50a76128c5a38b3124462cea29dc7992bdd04ee09d8570894734e4008801b08c6028416991210896286c43987110e1a0c6401793191b322d5441683f7268a280c3a9813b0465112e008801b08c602841698319224234e401793190db221f413ec44b1aa500be008802f04d6017c85887b8805f006c017826b01d6118c008805f13562d345a18b3110062a645928b3b0f0209f40508d3905a621c48908319057e2b843548a1b075e044c0868635096615c452f8d9d0ba21a0c34486850c3a34ac09784d1087e035c3ab821f0a6109f600d80eb2242094e008805f0d5205ac76b8b06805f09ac23180112242072c5df8a1b0c160a1c07d94ae8037118c008805f072a08dc00d8dc504b6098c00e802f04d642c489091b502d60054af989f50efe1ee4598880315322c1c5928a7d21b22b8457a827d006214843ab402f8036118c1ca825b25e10076231802e8037118c1ca8011003a08541fa8ddd0035007600e8463072a099c4ce82530e7d00766cc8463071e0e5400880a1013a34e42a084a3063244841f683f5093206541e78e59003a038c29d8a1b04d61c34388931916aa2cb430e86a789a21d4a29dc0111a3a192436c851522961a9c29d861c8ba3297c5928d4715c221c422593191bf10b266cc87b714ee2cac8598a92842f085c5a64287ab1a0b24624425388c60e3c4ce839504a61f4c143918f04d644848da816b0ba2182a3e9d08f1c6a56623dcc0b10bf917462e8881485935634164807519c1006e1f6801b07e91dc642987c28e7f213c62b88568e5b09ac44d93b28bc737e45a642fb90de1caa153cd4714bd03be161845f2939013e5a6826f14be2b841dd8b071356004402f85ff05f64ecc5928d9d1b5e351c3448685035218ac6dc80310e1203bc2738b5d1676324427a807f0bc63304495892d125e127429888b511321cf412182a7041e013c1a580dc85f70db4437873e823b1b641e0833f08b2322c62e811d05f5067602883c50bea195c60a81510e5a1c940ce8bf28e7f1564559443b88760da238ecc7f04111c3e008805e8dfb4d6c56b46ef93b21a1433646eda9ea3272373c16913891b8e5ba82ac8daf0b0c85e81030f91075e25b858d03ad0c7e18f92b707e110960d0842481f7085407d8df68d97230c21f4639a62646aa2fecdd7105a2a342058ad48b9738dc03d45bda03e2e022b5c56b0aca270a27ec73312aa11c409c87cf0aca1ffc3da4317875e431207cc8a70fba10740ee894d086e10d47cd808e811b239421082ad1bb61ee203fc46b1ab9017e58a805f161601fc569886d15162c5c6538b1500fe2b4c54583af162e02345888b0d16260c5c55e840b01f220dc02f887b161621b44c786910d1e0c94552888316de26246bd84350f9610fc447849d10821fd458784ed894a42f4af287c106822f14409879523990236545808d162d11de20583af10da329c41686910d1e1f54441846b1af610d404144678da60d344b443898b36229a162c0c50bf9082e124820b001632ea0a2c10d1e4a190c28792911e260e546e28145071205bc7af428d817a2f22138cc05069e02a400385fc83b710b443691391de103e607c8a8a807b0abc01e400d801a22b208dc59309b103e658b807f15a62c5402f8b0b10da2c64205808d0236329c41686910d1e03e458a805f161601fc569886d0236102c41687cb194e1a3c3488b11136e2af413890bd03b509c658a805f161601fc569886d194e1a3c348840b136e2af44c79121154a44ec05c41db962a1e1c3ae851d00fe2b4c1d7898f0d5205ac57c89cf1f9213c440e88210c061dac1b18f0f05c6270a07ccb1500be2c2c03f8ad310da0ebc3e58b11081626dc55e8b19131e2c3c07c87c1217a2a942af8347141202e45fc82e3084e10bc23e846b10ae13bc4ac86a902d6177c57c84ed0ff2172a08dcb1100fe2b4c58a805f1616)) (q (ReplayFast.packedGroup 6 0xfa410180fa8557004402f944d110a2afc1558a8c87d305ac8a98856874700bc0228475276600448a28203169a2b247648bf6840711d49d9801100be040ca269481110a39bc55f8a7113222a32081cacb24ce2cc201cc04508ea00bc00887e10072080c3768801020618343ba4375969a3b2452e89db1a05080e008805f005e01143e58039040611d49d9837515962cc45838b3b0bfe1cc441183491531080e01c8e3b0fc21f7c3e5802f008a0e8c090817b08ea4ecc008805f07d20dd44d58acb16622acc10186070c0a0d3c54c83f911550fa60868c5b00223c9c61e884b23f218341ca43a380721f2c01780450022017c21583e908c60e8c56544638022017c01780450f9600e423a93b306e910ae23a93b306ea2c921f4c42710ae1aa401c80450022017c2158acb15920fa4524442b884e215c0b582fd0d5200bc02287cb1c7605ec23a93b30022017c215846313562d345988b3b1b3a297c3c087310776351c5d486850e12330421f8fa30939118e017804508ea4ecc1d2c0111bae017a1d1c475276646cc9b1438f96462d345648ce914b90dd68d98dd7157d00e63e58045005e004402f8463007105c678f8014807300e407b88011c7605c45c783a302f61f2c017804508ea4ecc0088b2516622acc1ba838316750dd64d5861f07a2004402f8a9905b70e943c092230e621d541a390b3043e089c4118715180e181c3d98553118e23c423883290d0a542c2c68cb91786081e0ae866c80730e8c0178e3b02f61f2c02284752766004402f8039071e118c4d58b2516622c1c6d78ab31676488c2ff83a50e621e044eb8ba9104613d410383530a6245942c9837505b610fa231c47507ad0e3e01c802f0f96011423a801100be4484354849107ae011423a802f27661f2c1d1912116ee36dc1c78d39100a20045988b3b24461cc4a7d84d10bc6155c028804e87af4ecc2fe438f88c6302c2eb8395071e005413383c51c8237640274039805e1f2c022801100be19741eb877309ce00e44c288570d5211d4248d3b31c322c1c6eb8afa80730044017865d07ae040c5d3877309ce38ec3e5804508ea4ecc02f9601012a0f7441587a301ca034c075803887bb2c940188b0687af1e5c4008d39109a2e3442781cd0baa2e9c08843a38f9600bc02284752766004402f8b231bae2d321c1c6d718ea00520f9c16b1096380a0b8d121062a288c0b540458022017c0228adf165e42c42628171160a2ce42ff8731113638020adc76101f50116017801100be1e940ad81f30706260c56b8ae1276617741eb83a315b21cc43c083dd09222b4402283a106b60afc5d44491994a0c521eec7810e62260c008805f106e2a7c5ad8347105e20ac20984110fae10fc238882312a21ecc1228df31852171c71387fc87470f5c017838302b60e8c354832d2242215c54f8b5b084e26141a3849087470f5c00881f30706177401793b315c2260c0ad83d100be0e8c41085ff0c0e2b447a08acf07420fdc20984111bae0c5436f87cb0e0a2a7c5ad88c30f8206ac0ae855f0cd90e8e00881f30706177401793b30746017a1ebc38315090e8e1d187cb07531f042af86688747375c57043839136056a0ffc2871f5e0e0c59d8b2915562bfc1cf83471046419c6eb8d87047a1cd43eb81ff05290e0e7d7838316622bf47378dd71b0e08f4334859119222ecc03f870287073ebc3988823068e2acc55182d39bae0afe3eb80fc850f503c9f594071aa205da0f9c15b005e226c56a415b805e004402f81f3216213140b88287163a2a9c57d8b1b02b62afa143c1f302e200bc26290b10022017c143897f15962aeca018a9d15862b042ff86ab0e62208c6eb8d87068e2f443eb8830850f05c401784c52162004402f8287183e503c9f5815b02ed0a1e0b884c52162004402f88370f4a0a1c41085ff0c0e18145b4898b160e2bfc57e87811bae3bf45e887d705ca10fc23588bb12a214c41228df31852171c44387fd07063b3404483a901fd0a1e0b8802f098a42c4008805f04060a1c46086ab069e0afa101cb3b1566080c59842878022017c343866b13d62f441eb882282e31314438802f02e228b492a860a83e700bc0088ad50bba4ecca408ae0824f09fc3fe4045a0ae2b42017c86f109e09ac022894310de00bc973812715b2004402f804510de008c4a1802f25ce049c57f85ff15862aac1a78b3909ba2ca459d899b084e0fec1d281f3002a069441695530fb21f5c41187350e6e0a520f9c04510de250c01792e7024e2b0c59d83fb008a250c59c84dd167625f468c4127802221340e68c15142a0c6c3be87c9099a1692022c86f004600bc008805f22562614093802f10de250c213912b130a01142fa81f30efe1e0440c8b3115822aa456b832110d20e9476141f3805e21bc4a184272256261402285f50046004402f828712fe2b2c55d8a9d156e2b0443485ff074a1cc4aa9882306a20d4c0f9882b212a1f2c3eb843f102214c43cd84f514ce33c45fa41f3884e44ac4c28943050e21bc0118abb005e07cc0224287805e21bc4a184272256261402285f500460a1c551893705a64e9c3418a6d22ea397c60a4287805e21bc4a184272256261402280230022017c2ff83a303e71a0c0f9801100be17fc213828683e717d443786570e5e1c940f98c151c764a1a1d1c3a3069e0f746178ad68897) (q (ReplayFast.packedGroup 6 0x2a4c3208a87152a056e3cd85b310de067209dca93150a049c43483bb148a383476a81f900225184a1c813b1512056c0d78641150d06be2fc80510bea195c2ae84d10162488c547415b95120bc4546413b821a448c3bd8a870f0e382c64f412795322d341d78ae081f704341e28390818f0b0c6b140a382260e5204cc4d12445013e14e83c700a900e6609822c806f35ec310849c805f19a433781b3018d007607d801d007200bc02284752766004402f88370f4a00dc2598b610f82157c266815b024e1e8c2ff804f0d0e1a343458e6f13262c743c0873110462ecc04c8a7107723264001847112b2028c1a68252813300bc022803901f6007401b815b08ea12cc5b087c10abe049c00887a5099a013c737805f0d0e2c743c087a30bfe1cc441189930d161a342bf826f0132075c52983bb027619c47c583d7151a1f641a589c2827700443d1805f0d0e294c0d4826f176611d49d986a90cc206bc3d8898510ad0266008805f163a1e8c5d987310bfe04ec57486c109e21c0438e404f80221e8c23a805f13562cec0ef8099009e075e3cd83d4824f004402f8127160e36bc2ff8668824f11d49d98ca727322a4423a93b30022017c3c08be303f900de00e80fb007200bc02284752766004402f8037024e075c5a68a971d92329a0ebc4752766004402f87a52466080c5f183d1016a02dc0f981fd164a2cc45838daf21b21c1439885ff0cd219ac3ab81dd03ad07f623a85fd105e329c9a28a89151a4dc415f41f388ea4ecc008805f0f4a1e8c1298bb304f20262093c01100be00bc02280fb003a00dc01c8475276620dc0f981fd03fe049c3d18253176609e2093c4752766329c09341ff809e2c1a0fec47527660dd459141f3802200bc0228475276607cc5a694b911b907ce008805f005e011407d801d006e00e423a93b303e61e8c2ff8bb304a609e45928daf03be45940ff80510caa03ac1e281fc84f3004402f85ff106e1e94343868d0d1639bc155906913261e043989067016a11c421f80b70a722544061425395321a1c54641f38022017c017804501f6007401b803903e6014432a87c10f36094c2d085f084a716148fc8a3483e711d49d981df194e2a245468033150d077ea7d83dc835f264c008805f0bfe0db48908857157e109c1fd87af06ae0f7c23f820905fe1b4a027c01100be17fc6d7804f14be33f4559412788ea4ecc0938b251b5e0a9a093c4750f4a049c4c98b1b15f6294c3c087310bfe0e8413c882b081e103455f87d7087e2ef40d480b5118610844a880b702ba030c2b7866e824f11d4093898b15fa271c52787810776077c6a383a12a161ac4356840f081a11c421f870b116e127403f80dd0a4a09fa093c6ab1a8e25bc52a873105a5040e0ee8704818713d40939522814714e43a5901101121ff204cc47527662ecc2ff8b25166229f434486850062459439883b909ea208c061874b014606d48cb88a6806f11d49d98b1d05ce2cea00ec1af020603dc1e8801d013209bc30f80fb005e011423a93b30022017c3d2825308ea07e4008805f03e600dc58e82e798862a420f9ca8118862a9a01bc4750022017c2fe88370f4a00dc41786870d1a1a2c7378993151a1f6486b8347000611c44ac82e6806f11d4008805f106e1e941fb840b268a103c206897726e21f5c3c0800308e225641738351006e07cc46a885722de26143758a8685cf1e044118c070f6609146f98db50b8e1ff2129c47503f24ecc4d58b2516622cec5598a990f021cc41a388230e2a48ac3038c07042a102416d88a70d0a542c2c8859b0eae087c3d98553118e23c45e183290dde32e40ae42158c0e0d1c4d4821f0f6623c44a381dd03be22aa0d7c01d013203ec01780450f4a09bc23a93b30022017c0d789ab15962c945988b3b15320d241fc8731075e0d944118715245632c4303821f0f6614c447488f11166514c4a381df207d06be23a82aa803b011423a8b4d2972007454b410381324484077816a813302640d78f1f005e01140818215152e2a6413c8a82842b11d49d99481024b2d345658b31024a29f2081c01100be00bc02282150d0e040a10acb25157e001454641af813200e468c409981f605ac42b8099035e00540e482152a421e8210ac0990072011423a8011042a47e403c859f1855085601c87c0835f03ec01c804508ea14142e985cf0f421f1440a82e7140d02660b58857035e02644c28039008a11d43e095e504a502660b58857008a11d404c8857084e00bc0228643021a080c10a42538b9a281a0d7c0fb035d085653d8a5d076e0e3a04cc09908d906be3d0816b2a6503ee01c8011042a02d485e80fb171e05ac93a83832242255c3be40fb80721f042af802f01f6085401c87c107ce40dc3be90bd016a0c643cb8265224208dc3bf83d10abe00bc02284752766004402f83a313562c945988b071b5e2bd453e85ff077219a43388f9504a63c6434481af1f161b2c0ae43e78072085485e80b50f82011423a801113ea1e547528a290a0626148fc8e5917250e8e0178039042a02d43b890bd0f82157c02284750022017c18c8797206e1df4132912118460f5c35483f707421e8c346868b0d0e39bc2ff8ed713262ba454687d90ce203047e4906713850c661f38772842b00e43e0855f0f8600bc0228011074628f418c821500f247e43b9879704ca) (ReplayFast.packedGroup 6 0x1fc435c88408b7705cc1f745b78a32124400a45b3876229722d5cb4129a62ce22d4c7b308e1169654b8b5b2032129453d440d881a297a2d1cc6d0e7d13fe36c8d83171e460c00a415b82b62a5c54780f3150a1c3c54a8a990b4621a405884fe8b472a4c54b8a85153221a49a545a18e72374496245078e721fb45e744ff905609ac129445b96c22d7a079c70f1a1e2a5400e8a93153213145468a9712ee2a2404080f2882b03a470a874086671d04439845b06660e5c85a80e881e7219c2ff80f286b30ed4155800514bd0a7e1308774826b24cc28385f509960cec8878134836f1e5c12d835881f72a1400881f91daa0ed452580fb033a2b4207dc01103f23b5407d8a85076a292c56e83970c3e06dc567879b00a224cc32b85f5232613fc74d913f08aa480c97241bb89464b920dbc011150a2b740db826b053d06de00881f9150a40641da80fb15b22b7476a8a4b082a44743c386fb03762b8c0db881d127209fc068859f8d9239f46e141b78f0e32446a59127036e03443fb94dd0ed906ee387801d0bfe09ac0dd441589ce457c499841515a103f643380fc82931e140a4400186960002017c821005d040e34881028b0b13c42dd4583a6464cb200cc8670031074e42f81d28b0302d43b8457d8cb61be22bdc65b0de9156e32d858480bf19fc02f45578cfa017a2a5d3d500bd05d60ba805e8a8b15f402f45418d3e017a29dc6a100bd059e0b3805e82db05b402f417382e6017a28cc6e500bd145e36a805e89f71b4402f44dd8d9e017a26ac69d00bd132634d805e89471a6402f44998b02017a248c6e100bd123e2c1805e88ff15ec02f447b804e1eaa05cc86d01710526005814880030004486410390d6040a236c39f091d0c96432832487c319541f0405d89320172231d0e3133d0286050899888ab19542d1442b90ea26ca15bc795056d074e1d681d2881b377c5a643fb96e62a5a1f4c5ab16990f9e09d8d3087bf1e4c2e243d7877a319a1eac78117510ede3c98f4a87470ebc4b343a197821ada1ccc8631a890e4601584d485071e64141438f805223521c1c6ff26e90dd622a91ae86ab390c2a243458caa17ea197c795146d0cb61cc89a084eb191c13a42ff8ca226c2178c6510bdd0bbe3298b5885cf01e419742d385c6214209ec51d0279010e00e8042856b0ad4582417782ee2cba15fc4dd16710aae8ad8ac8854f4fac59c4279aa3a2bca0ffd3bd165d07ce9be8b4e835f45fc5a6413b9d622d3a035c06b14f503ee0fc8ed5094a2b72008c13b075e2b740fc8ed502760ebc00884a515b100469d9813b075e07cc00880fb15a100460ff813b075e2b540d78acf0f0e00cc7ed801100be1fd427d40fb82760ebc1da8a4b15aa3b540fc921901f6109c13c401183fe04ec1d78ad5035e2b3c3c383b503f20db42788dc30066324402f881d0c06004413f94611cfa071214ed21916f203ea0f9c13b075e06bc3ae83b514963b540fc839703e6175c28c829f1eaa486414e80fa853f2adc0028ae083e704ec1d78ae103fe07cc09d83af15aa0ed40fc8005156e0114a3081291bde1a0c2ee8adb262620d2022c045003507fe09d83af076a292c0fc86a91e4e0cb20f9d327027506ce33d805e835f04ec1d78ed5035e1e6c56e41af9daa07e409d83af076a292c3bd83970366095c0f981091eea1d740d78adc83e707cc09d8ed5075e0ed45258051072e027c32a8f3c83fb1f2c35341f383663b540fc8257142207e409d83af024e00140f98461156d07ce60c81f8836704ec1d783b514960e5c0fc8ed507222b742d9877b0eba04247ba81af8bd60cb45688655035d04ee76a81f9072e2a1454683bb148a0a7c544808103e607f40ff8a8700a204ec3cc8bef036656bc3f141ff853e2a240f981fe853f3b540fc8a85077629144e49218853b07342eb8a1084f33b540fc8257021a190c9598ebf28c22fa402f41ff951a2a1443681f9072e187c04081ff1522187c76a81f9072e09e4656862a84f33b540fc839713960044a3085b7108907fe30f8dc301d60e4c64884271396308461a41f38c3e020476a81f9046e096c70681f3150e1e1c278854a83e73b540fc825b03e62a120fec1f9075e0eec5228109072e4a6c1c9886d075e07e423089fc83e70eec522813b82762a520efc68100bd075e3c384f11fb23ea43fa87f7117d06be028879b0896156c04f84e71a7a3cf209dc65502760074a308a85024e21a40fc81af1506075c4fe842d00be1aa45fd8be71512379c54641af82760074a308a85024e21a476a80510f3607e41cb81af151a1dec5448a311882308423d870504a6145c02f41af82760074a308a85024e21a40fc8ed50f3616cc0288397033a05442fa8e4b15123f3489f84ff0bae06bc2138bfb29ca017a0ebc01128c22a1443181f91daa1e6c2d98051072e27f43548f25010205447258fcd0ba64aba0d9c25b0b520a7c1a28dcc835f07e41cb8ec105dd056e00e8a9482772a141dd8a451daa07e409d815b033b379c37f825701f504ee09d805f151a2a4c542812710d238340fc819d196a51820cec01b0555056e09d89cb1512017c7068a930e722a141dd8a451daa09bc0fc836d033a50e454a87ef0fda006c541815b150e1e1c278882306aa1dac64886c1142d04ee09d8a94833b2a2454281271c1a3b540fc805f0776291443490211536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa435c849d13be155c2c089e2828f3c74381410b83f2272420a407981d200fc3a081f9072e1f2c19c833f00f20e7c0ad8a9b1532216c0858a8d1bb2067a085c0790e8200fc1cf815b153607e407483391532216c4bb81ff072e0cfc15182790f1a1f2c090826f08ea0844415882d10ba1a441fb810b09a6051c71d89e320720b841c788a108e2001c6a48c4f1149051e0f889c9100d042e3a9875b0e6e0b841c7407983f20ce43e5803f152e0d1c5a682f9164601e438782f71bad01e60fc874101d20ce417c932303e601e45918397067e0a8c01f810b0fbe38ec0f880e708a6211435486af0a7646340d9410b83f21d04074833905f207cc03c81eb169a0e5c19f82a315e62a5c0ff87cb007e278c34a810b028d065622184450c4d042e74387590efe1e0c10c8b3905361dcc12a82590a1e49d4071810a828f2c8c4d386e7160901e617c8b2303f21d040748339169a0cfc01f8a97134e01e442c887103e6192458284a7072e1f7c71d81f108a60e8a03cc2f9164607e43a080e906722d3454b833f007e0e5c03c801d0fbe38ec0f9932303e22f8420d819508a601a456488451a6617e203cc1eb03f21d040748339169a0e5c19f81ff13c60dcc2b1819b028e01e4646877f0f2e34b21b9c9e305f22c8c0748b4d152e269c01f83730c922c141ce86870e1e1b9c0f9439d9a4e2d321b9c52f26450be60fc874101d20ce41cb833f054621d470a819f05f20c6e03481f710ea194c1c3840300f61f9c91f81cd01ce250c239861d063658420f5c3970e8203a419c81f9067e13440f5887503ee067c32982f9070e01a42ec807a83d70ce40fc8b4d007e2a5c1a387cb16460bdc1d2839703f21d040748339007e2a5c1a3833f05460bdc5918af303fe2d343e581f303d620042438373073a38ec34a8c7b0c921e0c2938b390c4a45b42db8106873b01dc0f8845310890dce1cb874101d20ce40fc833f0546121c32481eb100207cc01f8a97068e0bdc5918af303fe1aa4357810716721e0c1b98881073a38ec29d81b2820f1dcc083863c890f2c140f981f901d20ce401f8a9716462d344d3848703e238ec253c6e713c5121e0fc8339152e0e5c01f834705ee07cc4ed84871a52201a243c1f9067200fc54b834705ee40345a641eb83e607e419c803f152e0d1c17b8b4d0f9637641cb81f90e8203a419c803f152e0d1c19f82f7096212a45f081eb084e38ec4f185ef262e1e5c63a95dc85ef4c8c387801d0d2a131460442a380a21e6c64682f705450e765a68695152e07fc3e58c7a81d300fc074839d152d0ce61598b4681c305b41f981a301c2123c02f416782ce155a17cc33905f255c2229c427087a129c91f8ac887471bec2f7435f8f82278a199c4990f810af618c89d509aa06ca15ac4d503c3126427d81b2807f2ac4159803f156207fc0748a810e8207e41cb833f033e078455a801d10e2278c2548453153a2acc60f90e883c32ac40748397007e07e43a0833f033e2a9c54083b508ea21841998ab3000a2a7410882b503c205b44fd42b583f211d45588a81076a03a41cb803f0e820cfc0cf8aa710c22acc10881f103c108463578687025107860ff8ab1042209e40748397007e07e43a0833f033e2a9c4308a8106662acc15e83b51c5a11d442e897b20d211ac46681e11f360ad41d18d28857b084413c8ab10f1a2a043e58e3b105a278c1af9038856b07fc558821104f203a41cb803f03f21d0419f819f154e218454083331566001454e83b51c5a11d442e897b20d211ac46681e11f3610fc47b83a30e12211431085db088e20540da8797155637bc6e189e3056a0fb415e82c300f616dc23f81b2874725ec55886a90d7606cc48d874915550cce0ff8ab1042209e40748397007e07e43a0833f033e2a9c4308a8112f61a0c19981d11f361c1438586bb0bb62acc834882b1c5a1f2c48d8c5515550cce0ff8ab101d20e5c01f81f90e820cfc0cf8aa710c22a041da897b08ea129c2138ab318423014719800510ba41a44158e2d040a0ad43138a9d0f96246c17e80b508a22aac93a87970ee500fe55881ff150203a43a081f907ee1a74557879715561a8455383a3007e07cc559885b222621d417d86a91c0d0bee558885b1a5100fe07481f903ee0ccc60a803f0bda121c17d469d95620acc0ff874103f20cfc5588a8115661a8455383a310ea26cc04d869c8d432acc1fb8ab1150207e44338cd113c60014417882d153a1a0c34387cb247e11fc3e3805e8d3f1054159421195620acc0fc8741156203a41cb879b070a014419f82a304222a04646921d04260e14028833f0f360a8c108913f0bd60a0ca438ab307da1a760028a9c8d371e6c19f85eb10291a660b6805e8d0b17fc81086211cf646147bc8a128d030ecc035467f9566006c565402da91a00b233ec67901a519ee0ba85568ccb0fb456444d58992135403d4661800a2a5a016c02d002919760028ac88cb73944579465799222bca31ac1730a2e155a315c5ed09f61caa306c443093917ee2138e14873b0e7452e44cd899a3cda2fcc6a90aad17c60028b4c838f1a54688409782f2563428781c3038e190a027c33f009e025a2f7c9db1089024611b809084871ce46718df309ee090c10545dd86121b8a2eac3471592006c558403797fa00da2e8c6af0c25173e42187f30b9b37a460284ee8b8b) (ReplayFast.packedGroup 6 0xd9c1ff828d01b622cc43f8ee6823f047c25644ab813600540f784aa8ed30894399802b0eae36341b384d707fe27fc97f45c58f0a1e4459c8f4115e515ae43085c48a8f1da454d428f8c0a181c2a985470ad60a3c37747699506218411647618bfe3b9a29bc5ff0a6e2cca3a5cda320ad1cb658d8aa910c21cb222bc1ef08ae12ba3a4c09b09591d060b694588e7319442ae472da5d63a0a395c5b70d3d1c8e34185568b2708947a385931b9d1c765538a531a3e2bea34fc0970d3d1c4644081b28e1b3a0c9d18dfb15751c2e35187528d635454035456186ea29e2076c6b1155d02a650685610e8603b405446b199aa2a520d5c6b103561c12380c15d0ce11be61228ff48d5b089c2038a04851f1ab414746f59c66203a36bc43310461cc436b46f182c6182a376ca85151a31048dc42239dce2b22015c7330fa2088c3aa40298056009c014919512ed1bae7d889768dcb0d241fc904b19611b8e544943920411b865448a912872311454346df894a3b5236bc86313720c0a36ac79717891b46a9b85568a6f2ad45a28537153505868d287731452140c0b046cf95be0eb480c8a5d033a29ea365c3bb033a3b52234c1b908d1142626e863a8663192c3bf8b550a120cc2360c77f183a2d52241c48320ee120235ec20d0491033628480cd0dfe2daa35bc28b06c51aae1128f4c8d4f249400a46a18a2e005234fc01502e6155a34ec34907fe1a6e0c2836485170d2c14546779ca22bea332c3352a7519860ee895e8cab007459641f3891e07ca004c009097a1ef2326c79d15a119260b683ee8bf3171c2f7c08f1dd5177e0c5836288a71ccc1a388231a56120c20e8453217d158e58d878d15d1154610f87b2827b04f45a9453f88fe160402f452f8f2e09543bb452795121afc4fe43bb81f60eec67343af875e03ea144cda1051113f61a3905689ab177c3568708899329043dd44a7a04221043578afa890f2084337447397d22fec57d4453860213f43d98c4b04721f3c51d8328886311fc02f442f846e28743c18ce288573e8482c8b38882b07dc3298386871b11340fb8e630ca638241c3833d1a4654321b9c03b1d6e398a087c733021e415a19cc6e916de2d4214dc36506d633fc0878347043229fc5bf8ab4853306e48e1428f8d6213ba0ffc42f0861041608281990edd07e673d890883e7137c29f410b80be2e6c1f840e9891624fa04bc499036501de2268261071a0e541e18118803f007c7558ba700ee156a03cc7bb0f6e1fc42b6405b85320a6c3cd8054807f025c02d870f021607e49918b4d00f2276c59181f3160a2a5c4d380e9024200fc23a81ff10ba361c83481951841025e08581f906720e5c3a080e918ca07dc02d8e15169a2a5c147887509924b3c315809a80b7042c5a6810b06e62b240fc874101d200fc54b8347067201e404b81f3067e048423a841516721e5c02d8e150856026a02dcb050d7e2c8c99186871c4a016a20ac10b007e01e413e43738216198204bc01d0d2a302203cc1f9067213143a081f906720cfc0858a9700f203a41cb8b4d012e319467c85f3051f48fc32e4097821607e43a0807906720a3c04b837316722d340f98a97134e00fc591932303fe024c42e8e2d074a3894277906908d5100e24787c087c330b46f984e709d614c405b848f16c2133a1d2c443183503c65a689a70a521abc42e8093047a389431080f086e70cfc3cb839d013b1dcc0f48eff1029025e0fc874106720dcc1d2879718ea026c74b809d1ab6025a1d2c10b07472b241cfc5f1152d0e763cb91dc86e7042c54b8373159200140858b4c86e7042c5a681f30e8207e419c833f00f203a41b988592606385422786f686e7042c59c962b13c60a3c5798a97165e1ce43c18c7a851f1d040fc8339067e042c54b807901d207ac3cd8385059a357c8568251290e2d3490e80050cc9017632a8345051e1e6402881f700ba2eaa1b7d0ad0ced0d7e24c809a85f337cc17c873b0a710be66f987690ece091c33942b38c9a42f417b42838c9a0bda13cd0bd016a1f0424c848f08fe026c00a81cba47e2e4a085c2b3039607e401f80e9073e1d0408583f7067e01e43cb82791d2e27246b94279915220520f5c69b0505072e159803f073e2a440e5878103fd072e3a0803f073e056c54d810b07ee0e5c07481f9067e067c54688611522072c4f1943904f24ca20e5c1ff0e8200fc1cf815b1536042c1fb839701d207e419f819f151a21844bb8079024211d454c82112186320c0498e25093a072c0f5427986de210a0f5c86110560f5434882e10c4d072e4bb87d9087e05ec2028a8303931f04af2847f00f5042e01f839f12ee056c54d81eb03fe042c546886103922a443fb87f51532430c416882f1c4a1f6450f41c9856607fc01f839f02162a343a0815b153621840fc80e900f207243a48a9919a20d7a0e4c0510caa09e454a405d9b22072c0e482ff00f60f8402e91a882171d040fc807902164774159410b83fe07ac01f839f12ee1d040ad8a9b05661e5c54887f515320be40858a8c85f3216c416882f1c4a1f64348891a821700fc1cf810b05650bde37f855084f30cbc14141eb807e0e7c0ad8a9b23b207ac0fc803f073e056c54d8843084e1a7a0f5c03f073e2a6401f839f02b62a6c546886116e22a0c4bb8079105a20bc5d288411c4a1a0c12986910886)) (q (ReplayFast.packedGroup 6 0x20b41fb882b152a2a3c4bb875d0df621d441a881f0b621ccc88490c103d2222c24f807b084e384206eca95005609bc0328a8f01ba36845428a81153625dc54c875d075626241448c311086000c32286a911c618f407591c106fa0c3c106824a81bb00ac3cb826f00ca2a0454d8a8f15320cfc06e84790f1a2a1c4158b8504a511e623a897715321d7441582530d161a3443a882d06060b441708fe320722a0c549845f83d2206403d834f8bda07d43a4430388d6228446f834f087a28348608c4b04950376015833f08ea1e5c0328a8115362a3c4bb8a990f961f5c40a85db23ba2a3412986af105e3a0c3838187106100ae5478a630f1e01945408a9b12ee2a6454a80dd00562a146d08989186248dc4218c052aa61aa4131882b105a507c341944d0aae05b415a937b106a11ac2e68c4108be0bf439542b58f5616c2131c75d0f9602c43e687d7087e25443fd82fd2182368c0e4853b0d3d00ae06e8a95151e298c3c7806515022a6c4bb8a990eba11d406f882b105a1a0c1fb818f04c6505c5468a830d1e389445082e100565594549888b084e09e471d816d0d321efc1f8426395322a3c41683f70f1e20ac54a89770eba1bec43a8835103e16c439991092182222c213843d150609e4af285bb1c760ad400a81f52609037e5408a8f15321d743e580b10f9a09e45418da3087a442418140dd952a2a3c531878f00ca2a6c4bb8a990eba037454282891b42003c4c483ab1372360c60295531e820a0c54382fd111612743998cdf087d037654a8a8f14c61e3c0328a81153625dc54c875d08ea0374415882d1bae1a0c129868b0d1a0cbc543854b1512191406f82d105c23f8c015806d05ba08d43ad8a83152608dc6558d4109a24a3452280e30c39037e06f88a081bb11d45478a6300ca2a0454d8977153202c43e687d90fae03744178263282e2a3441882c18d5e361a131ca950f9611d44bb8a990eba1bec43a8801150e20145448d8304c610140c3818b15060f5c1598a4484c720c406fc0ad17b9037654a87cb08ea298c540897715321d74341882904a61a1c346832f08e22a1c45b88051512360c0568a4501be2f7415982c0815b012406e4065951e2a54032878f094a298a032ca95094a02b45428a9515362a3c54c875d04c6505c54685470756019441683f708f227243d783ee88f3298c54c8a9308be08744a5445f9532262442e897710561a4421f846b1bd22a4c8eb856b0b9e21e421a808c80cb2a643e580b1217a0ccc2c08065002a527c33c81c90806058a1d5ca8d1bd22a6412986af179a2fa45e9882f0c4217bc23c8f9284c702b454a8a9b151e25dc54c86fb100e20ac41683f7289a098c41a85b113923c7caf285bb056a0052131c18f153251345428989152a25dc3ae868b137211ac21f83ab150e212c54486451b06075400a82fd04c6117c2b9928d2562007c549484b900a21e481043ab87562a242ff86bf17fa2e02403c6fb15322a6c54780ad150a262454a89770f9602c43e687d710960ccc03288070c9e20bca4183f71415201e54c817b2aa6072440343cb8bea1e541e5484b950a2a5454d875d13721c5c5438805151219146c181d5002a0bf485e888b100f10b454147178bea1e5438b40ad952a2a3c2528a630f1e11d454a8a9b151e25dc54c8a63015a505c546854710ba1134403882b105a375c34883f711420fbc015816d0f562a4a403ca990f9602c413c858104a62602056ca63152a2a3c4bb8a990eba1bec056882b105a1a0c0c7832f150e39cc4038835109a2914425875b1956135c16e864e909b21d41e181f70ca6317c31581510029212e0c782e10e9a26ec7a54835831e1d549bd82e10c9d201e543818f0df611d44bb8a990d16152c544902f148a012465180dc8a9720145fd902100561fc433188a0865f1e54328803b243e014c1978b830a270cdc00a40ad952a21d45318a8f15321d743e580b10f9a20045438e73015a187c4028403066601942898cf5284a07bc02085170a96073a056ca87151219146c1902f03aa5094522801509ce012405693f481bb11ac23888cd116e079406e48058bfe2fec8108e7b224e0c442f748018bea1e5440845d58d2a175441147ffa2a229523fcc005158d0a8e635928883d70a8c0f547ed94a6454455f407d90e201f23f1c87503ee317c63745d5869217523eac44d15910a8e19f83c705451f4e208882c8f8f1fdcac547238f02208c833834d083d18b60bd8529082638ec26e882f0b021c8a20fc067087e24bc29885e509a613ac295404b8f02216c641893920d213c40e286010c0630a4410859f12361274446841f0c1e22441da804a897b419c641885b20d2430c00286bf0a522fec21f891b0f7a14c425e911e876718043018067087e245c29884d9170d07163c0885b190624e4834882320ce39ec1a3834d0da6246c3168209038a08941d98dba8f8b056cae9834900362b023d8c5570f5f05b43d5ce3b0b01192e710847088bb192c2fa95350e5e3dbc37f425790ea0cfc1e0845700b6095c22e8cf88f472a0401f864b0bea187c54c8a9b10b61bec26e953d0376368471d89ad221207246d1479d9a1e2b5a31fc46d0c7e29923cccad10f0f185c551477b89ba18f23bbc4dd16d51d2620d87488ee3231455b476f95ae2cc40588b6e8edb2d445998a7f00422d123b5c3491b1a) (ReplayFast.packedGroup 6 0x2dbc859882b0eb6375c6e79025103e1a0c2688b27009235b453080d5248101365a88a7f20d226bc882852908e208940268ae3081628cc65390d706c61a1c3ab828b164e134c3288af6809b2d4453f933f168a2d2c3e587c10abe441483489af0a5211ac449847d11ea10fc1128475204a01b457b804d1e82032c2d38b09164e21fc07e406da20a41a4294848b119211c4002822522de012414580011ada0d8c3d98829199d0106015804100da098c134878f05aa09ec13282b396de29a2119c2d1044e07ec901907301aa08cc3ac427b9bae29c2132d0af065d098e3ae882b0d061a1c00290e316de20b42bb83f7028a29c45338a6914f229dc3ae8875065e29ac4028a6d0c8a360c00f82350c7618f4392850f12ea17cc272861c846b21d4ab486fe828b20ac34690e30d1641a4238891308fa23d4471843f08d62dbc11290b30376559440e887f119e2fac27780bb0d86441c420406d808200ac3ae89ab169206bc53e90d90bc61d6c40e881f10061ccc39b873509a235b483a80d507ee062c11a806d15c2049436b83172bca2acc21f84710a62244c06b8dcf14be14744028e73160e09940a28d1d0a2239042bd406d81aa29f423a806d04c508d62cc858d09ae19a457a86bf03873d04583406d87ee06bc53e875d05a20ff403682dd046a2b2c11b82811a82011c1328b250d5e2f345f48621084e070c55988cf0bde170c879867083874a243be839509ce3c7c0e1927507b909965a4875d0df6480c059861d15ea20144fb4263831626ac23e843f11d6240429884170176015c1f1884306160aba020c02b0082098c05887d704ca09a43c782d50e8a25cc5348f4114da1f2c07e8005110629c4533842707961f92132c7d70fb21d740028529005211f4235843f11ea233446182650816220c65389b90c2e109c21a868709de16d436188410b8609ec532894703c604847c883cf02ba00b433885ff14d909ee1128cff06c62eb4410867084cb1f643eb852908e2244c23e88f511c629a40dd846d049d098e020802b135606bc53e90d915c204941e8820d030a03a405e81dd01ba1abc382418595c2465c0c28da8841b018c2cd859d0b221d5c8ca881d0e6e1cd4667866f118e02ec29c418595c229f40d787cb05a21f448cb8f95046a2d0c21382371a821df468292b0817b26e44d5806501d2102486b8cff06c61d5c05e817f030a20841a58487090219ac25b84350d86274a074c9b91356229c21f88790c6e15ca032c9ab01ba0192020c7cb00561d7423a80e9008200a410680b10f9a1f643eb80050a5218fc235824f14ca299c46790bd016a160444584ef04ca109c2da801504c629c43438f4e84c729e43ae80cb14d62014536928d0dfe07bc8ea81ce849f1f6429487d708fa23d419584711226238c23587cd044a06ec13d89a9119e08e441484ef0f661b0c407420d805211d43ae90d915660d1c467820d282e2c9400b86af0f9e166c2ce8f83101d08365598beb1352062c17288cf08da29f45a484750f961d7406580df15ea1f3c2cd8597100a2d0c44583b7160e4fc452f8d83056503a63e581af04d21e3c16a87450fae25cc7a080cb14da03f4538404186da11d43e5802b0eba00a4020852901621f343ec87d7000a11f423888e311ea242c4ac8913037603a453886af17d2170460040e994f2032c07441bb844a5594195827b049e002c0008737195613643ab40e990ea1d745338a6b089a160485e88050f824a24a8686f714da15d424a802c808300a41b6847521b201040749417164a1abc0c6cbe90c421962074ca7d169211d43e5875d01d2032c57a8e730302037c3e882df100a32ac801418182ce0dac1b38181030e208433583d70d7e400a0b3c0d501b2297c3298e08819721d43ca832f0bea032a074c87514fa1f2c2cd85970b221d5c40e88010cd22bd473986bf076e400a06fcb49114e11f4238873311ea1d5c81284d1008e02cc57a916f00920a2c00b8769104502ce3ca85f50e71010686c8a7d169200a423a87cb0b3a037406f9417164a2b2c00b86af179a2fa4410834d0c4203a45a188a7016a160485e82df0f82543413d85750af208dc00a8041016503a6357856b0f4e1ef206fc0dd0b3a1a0c37d832f15ea45bc34b8065127a0b9435b40dd831a063c1b5406581d21a5a015c02b04de01945408a9b151e2a5406e80df1b4208343c68a8702ce06ec5428a81186239b437641bb8f2e2a6437d84a30bea19442658263105504d632885f50f2e014409a89330aba138c03d81bb05de45b46054263950a25dc54c95531312507c618864f15061aa42c5867b0366155c297816d1d5613320b3ca990f9602c47a086ed0f8211fc1998797094617d440a925b0676005403d851702cd08365428a9515022a3c4bb8a992aa626246188843180a1aa4131882b1896507c3418a830aae05b415a937b071e1d5206fca950f2e09bc5408a8f15320cfc106878d01be20ac54a8a8703d6291423a8a990eba2e14546868f0d2220b471282d70f4a3d0454480811b8206f431085f885af2a3c4bb8a930b620c0c43c890f087e0b8416b84c90eb10c0e5b887b705ae2282106c475152a2a04547897715321d7406f882b105a1a0c0c7820d151a1a3c712830305a20b847f190390eaa2a0c549881f03d2430413c807b111605b434c842705131efca2c420d9532))) (q (q (ReplayFast.packedGroup 6 0x3a6252932e815301040048b2d0f2e2ccc598833f01522c6c066c6af01d102a6054810715f902a643a8b31009a129455486bf105a0fdc5ef8d1f14a90026020800916a22d2c02180b101522d446eb8b26815300ac0218b45135e2d4437d80a9161203340e18af68153010c252853680bb0f1c1a28bab00a201742f4810908aa0052013c73310ea0cfc3dd82a51c2e433491f843880130024020802b000a02a41198797004e21ec2fe87b90f96129440885db04ca3d0413dd1cd0f8109962538473107e1894ad54233a0d214a44d18ac715ba102c5cf888313724d343e587d7084e10d490a90bd08d613bc12d85b50d860e5400a8841022a171c70d8b02804f009c083c645020d088656d81c38f1a15da083c79706e21dcc6368d5b24ea1bfc8ea863c804f00140e1878d004e261c2528138804f41a4294802716de20ac4c18ad10d16041c2ff902117f60a645bd40278f9a1294083802713060cb44bd41c38df600143ae80290aee041c2528139100a1e6209ccacf0c2e2a82083c79720d214a43ae85f50ca2132c0838b6f01462b42083c75d01621f5c252847d0916256446481070d521afc3c39012820f21043108dc70c9a4c4c67287fb0bfe02dc2e187008153002401590690a52001402080a9020e268c5638b2100e61a1c357885d155e188423588cf1e9e13ba083c0a90f2e0cfc083878d02723d042b1809d1bad04e619f84a50f2e129c239883f01d21c740f58ae8820f0cfc2528797015241a4294875d0052041c7a0809d105620b46eb93c90d160fdc553857708d60d1c23688cf163e13bc2998c6d1d8216d46398264813b1f2c04e80b0820f129c239883f01d215dc0518afa81d3375c34387cb028d02a6834800501521dfc3c68107158e09340398aaf068e0cc458182bb01d1041e29484a5067e21d4026882b105a1a2c1fb8b85130e27cc550846b087e11b446784ef0b6a1b0c04d8841095a21e40fa91dd1c762bba054c6fb20d214a4002875d005215dc0548ac7167e01cc557846d119e222c21380e91b061914083882b105a1a0c1fb80cd1a423c7c1f782f70285041e3e587d7217a11ac00a86ff09de18ec31e86c30a1e4c4c8ea40e98eba028c58140a98f2e0cfc43a804d105620b434583f7170a11ac0548d830c8a03a435486c30d8a18f42778c6105fa0052074c33f0f2e211421391dd1ab610e4ae18259009d02a643a875d01462c0455d95e508bd028e2ff86bf20422ff473d86210bdd01363cb883c8013010401580e900122b845a4804d160e028c3c68f4115e9028e3cb80a9164a2e845f48ab3084e096c6398d5b014502a64dc87970c8a360c1b882210d521b0c083863d14be03ac66380a9027213bc231834d0c0e169c7c880b7104608641fc825510063504565413985fa11b400a8115156502a62038232809b17fc35f8bfb084e36a412d8b5d072a139c318400996920104004878d15ea2e140264009969201042528ab3005611b4467834701d21e5c4d5875d01522c943578be9179a3a0c21393f100122c1c6398d5b016e04e457a8f1904f6070c3448705030e1a6a13dcb490f2e356c3ae82271a5641d42f783f718da16d4132cb930029070e231848b087e13bc464887f0b8605743aa821f0ddd04e60268b4880132fa435785ff006204e45fe80090d0902a623688cf068e2d244d5826f0eba0e740e1920305a21f844018b430eaa208c791821f0bfe1ecc05488e909420ab42b487ba83872d2443a86fb067e1e5c3ae8b8515ea04e458389f71b060dc4820861d01aa0d948b683f7002a1bfc630863c82730aec40240e9808200ac09c80e910f62c943578ae10f962d243cb881104ca2fa42ed81c3084e36a474e8dcd078a297a074cae1169203a43c68af5019a2c1c35f822081d31bec5708b490f2e1d744dc8265038609ec58389f7019a2bd411086a90c76041c31e84e714be03ac66380e90b36165c2954221986208820e1c59d038509ee2ff86bf1d22203a132c6ad0443129455941c395c22d240748409031212042528da882732d243e584a515660e7459286af068e0cfc23a879713562f3440a88cf1d06176c0268af51e321c0c00b8689044e2dec453404d964a129455981eb14be14f40e14041805601045988b33009a04e49a441e580c20884193891506d612141a681e3241e036a09ccb2d166204e416a81e51bae2c6a0f2c265166104e623a8a73165a2cc44cb875d000a20ac56086830d0e1a2c3468b1b105a0cbc1fb841115d611f4235843f11ea23340f2813915fa360c1318a5500920f5c1b0902484c721d40fb9305050504e62ff884b05322fea026cb2d1662265c3ae87cb01621e94026877f05aa3d0409c80cb0bea2b5c13d82630b3a321a13dc81515ae29cc1688221068232bc85e8ac084c714a44df413995fa1afc2ff8b3116361a1c37a404d965a2cc405887a50f9629cc4cb80051582160429487c30f82013456b9345194e220c34186870d16109c58d89bf2342088419383cb0cf20a041b5900f0c3a04ac4de404d966202c43e58b2d000a2b043e0855f0a52579485e87a5132e1d740268b1b0d0e1abc5e6823d17d219b431089bf036204e42f7404d966202c43d287cb165a1d7490180cb10ea2bac4028afd0c8a360c37f91c900290106015804116a226bc53f813b044a14a4834910508fa11c447a8913009a) (ReplayFast.packedGroup 6 0x214013826f16922c942528ab300ba02a47a08af50f1a11b4712875d02162b2c187880316861d543a98d2b0ad6087c26984d709de239c48182ad00f1042e21e8a0d180a312c62640a9801202140158027169201742528ab3164a3d0457a878d08da38943e5861f068e2d243cb89ab04de11d43ae80a9159609e45a187cf0ad6005c0478219043e238c027824b04b20954665837b0b6e03ac21386430a1e05e493a40a988da2dc421e8c05111609c424e8d2b0f9e32dc21f405d805612945598347067e1e5c5928b0725f63a0c5658e2508da017405481eb15ea3f24070878d0215038613c87df1c7648fc29d81f101c1042e4d5880316861d54411856b043e180c4e940a9960e2acc52f83e909c2370202ec84118422b2c4d587cb015209e440a8147044e2d0c2ed859d10f21c240c4843e804f1bec251821b004e268c02e877709ba360c3228509049a143c0028577158e2cfc04d8ec10cf5017601389a30436128c37d8b03000a41a4563807303862abc415882d068e430446789e70b16163c2cc810b0efe093402e8a5b1712109c16c8b3f04f2541c3f442d98e662e8c3ac87bb0fe2087c2ee410ba0d21bec4d18005158e070c415882d13ce162c1fb875d0aee2cfc4458279084e56e43f48deb02160bb40ba848f0f91009e10d84a5009a041c5c282d90f1a2b945508347130e21d419f87970df641a4415882d13e60fdc4f38bdf0b1e29345c48427004e12b42dd8aef03ea38ec75742d989462e1419f87970df611d43ae882b000a438c834882d0aee0fdc41a89e7103a207c2cc875b0432013c11b825905b20a6423686210a862ab4354869e85b32a8c1bd842708710a668718e7b17fa222c27789092b061c2a10dcb49094a2e14559839d0f9611b4467810715ea1e3455983470f2e26ac137875d160e022411b8c7d009e092c10c88df11c645bc1b38553011e1b1c7d2408995660fa42fd837a810b0024015808516622cb45398299282e2b040e1808905aa1e4c7a08b1b1662265c57e92eb037a20b420884131056188434782e5087e122c4588603117213a406d889d1822171c091862e81132cc459681c31636265c23a882b0d061a3c348882d082211f447a821b1e822bac19d8b2b0552022446782f706562aa41b08cab0ffd0aa6598882d082220ac348868f132e15ac154838b05b256d217bd155119e0f5c3ff8aa88437265c24588b908fa23d421f8b1b15fa4bac310832b05ca22c4301821b09d2036c812812b182232ac44e42e59cf62ff4ada429994e62cc44cb86fb094621d41978aeb000a2b040e1882b105a0fdc208841313ce26ec2cc83b714aa07dc703862b260a1a820e1c7cb04f202c2042c475001200ac3ae8085038609a45a489a326ae29e45908225267e41a41728e2d2aca2cfc21f847d08e2254447a89130b82409413c87cb05ee373a0e1c085282e0024015829906063d0416a8f41038620ac341882d0826104423a875d00520b9423e847100ce10fc32788eb12b2244c494832d06621d5481c881f10fe17041b380d70c4e0bf4ab2825d0e5629da198c225043e3f7c198833b84f21cac3ef8e3b089e0b0c3a04331a3ae29dc3a684d30ad601e42b682ad0fe62e8a196d5e91b9d0c0ea0b8009005606bc53e90d915960c0c2f18803061f09e471d853b061756c43954303959626ac23a87cb04f22d0c3e780171e822bd48b782a5935611d41a3828b156623c48a88a5f009232ac16f902485330214a0b8475001200ac3ae829920d20a94415882d031e0a543c6802905ca279c21f847d05ba254447a8a6d044a4cfc81295650b820bde024862685cb21748828a7085bb1e34416882b031e41a44f3843f08e21ad47e4828b05ba1d545c8836685bb06f46108311043e22c41ed8e7b0f590a56416882b031e41a414a878f12e629b4538811b10ba10fc48c82d70eb2207439a918485af087c3a382b586b622c44114295905a20ac0c7906900520a545368225220a283c6e74295905a20ac0c7906902361d6c7a38753043e0d6c538881d0e6a217461081bd1cf60a5418887ac8237063c2cc89e708e21ad44898fa702350a9683484750eba1f2c05887cd0fae09e455f8abb2656518c5338c711b0e06f4310878f08fa11c447188f512b2244c81285c10ff606ec3138c1102562faa14cc085282e0024015875d21b22c1c97d88410c42211405485e3103a1ccc73d828397fa17ba054cacb135611d43e5827916861f3c3f8801710420d1c0fc4085801200ac04280a884cb1c9470387290a1e17cc0fa84e518a61872054c0090df600ac1348b4913464d5c53c82250aee41a488280a9167d059e06e864e810b128c19782d5010a00140e1882b20d2001401488750df6059c41683f713ce162c26b910523ae299caf2807b03ea05b431580e1260a4a241e684aa83871f2c058827904b9059e83480050aee29ac5778ab9044a4414054ce3904f2193c69340858052128c1978e7308ea29f486c8af522de02a40b38a5f081a32ac2d3808518fa3d1c83a853909ae0b74238416790ea128c0fb884d1c0e18ac55986a90a2e26a4741801507ee4c14565408599560b7c04280de8153010455989a903162faa020c4a3109a059c52f8cff00921c6a004c02b008200245988b3301522b5c0e18b1b0d0e321a0e1cb2d020e070a119c0b11059070e5968afd0d7e)) (q (ReplayFast.packedGroup 6 0x20bc34181db064a20b44418ac7155e1f2c058842704b60ccc85e83950e560bd434f4091969200ac0138add081600242518005105a4d3456387cb0165023601b8027001200ac3cb8091028e21ec072815f011a129407c87cb1c7614ec08580a10e55042e375813902f221745cf82dd15a103e613d8810811b0f4407280b101f2042c41686eb026e102c208841302722b6c54f878d207221746de856b068e43040b4821f011a10fa085c79704b6042c0db8665002903e605880f90235057e01584a50e421bac002877081cb14747a0800502be046c07287cb1c7620b429d869902da0fdca8440e583e635940e48581016a14ec2ab80e505ea034a0bccad5154e10cc441411ba0d202c4102882d173e104c4c18ad115aa2b6c08d885d0e663a1c3ac82d7087d057ea3184a51b8d051e3cb802b0946051c09a84a502be02cc0838e3b06321a620afc6fb016204de41686eb0816088409c4135894618d43cb81350ca217d409b84fb002a096419a8815094a080463c95c2828f1e5ca26814704661294390810718660af20a3c1350ca217d42528721186604de25186d10e4d024601b8797004e00ac57084a50eea0244559410b82e6045428c846117da073a071cae115964f641a483f91aaa3bc414b8549060a25e4476852d065100de0138009005600dc5988b2d268a20b459880e3010b21ec04240e3966202c43e584a300bb02cc0028ac0806f009c004802b006e09a45a489a326ae29e456e8225081625b441787cb01621f643eb868301ba42f483983632aca193c238872b0eae0a2c4478fa7160500de013800900561d7402e887b006e02140858f4105aa038c415882d0d1e1a44205841121c629a421f8225267e5594859895110fe17042d3862682170a5407ccb9f1056260c5688ad50d1e0b72042c7cb01621f0c3e080850f2a473464d8bc4810b1f0c24f881306260d0201bc009004e0174a0b802b035e43645658037010a178c83a880307ee03d471d853b02da0bac3954085835e0174a0b8acb15c22c9486c8a7d135600ac3e581851e822bd48b780f516861f3c0428ab31b522fac236828d0b9a107440440f5a17a072429d872a810b2b846f490d914fa26ac0428f7f01e900de004802700ba2c945708de90eba2c1c97d88410c4200dc2f1881d0e660a0a01bc02b004e002402e887b282e2b2c58392fb006e2bd43108841164a2b846f490d914fa26ac3ae818501ea17bc07c859d1e9d03d631088411bd215ac2e480dd134900de5928c21084e2b8453e81af0a3a03d43e585e30b26207401b890e81eb1e5440995f12b89017601586fb00ba1ddc26e8d830c8a0b5431d863d0a1e03d408580d901c5042e0928ae081eb128c33d8557036605cc80795fb0c3a050c09b82ca80bb1bec015805d01b2038c3c782b281c720ac8718b9f20d220b440b8a6881b3128c3e580b1016602a6002825c80bb128c01581af14fa43645708b07024a01742f190750eb6207c40183f709a235b405980d51c7618740b681a30e26155a02ecae111a600ac09284a30f960614059880300ba2acc6d483471862188c6c0405d8f96436402e80a881670ccc20190bd016a1a8433d40a9a1b206bc57a916f15c226ac4018b430eae1f3c26880850ca6187406a8367069a1852042caf521b229f44d583cf14be10341c080d9046e1acc6bf405d835e013426887570e2e200a026c7950ca217d426580b30c3a014c14f80e2804f00240158085004e265c5988b2d0f2e0cfc2528aa9009a2c6c02e8f41013a20b4864841108262b044158e2508da1a0c347833b08d6020c595405d965a013458d84a515522cc44cb84750eba2bf4975872d037a02a44168e250dce361c208882b184211b42f7868f032a171c840404d820e2e14598804d10ea1bec25295d315520cfc3cb899715fa20b486483f708222b04ab8882b14aa57b44f380f5084e162c1bf85bb095a08dc75781f50a9a013a013c085001200ac013805d02162c840a3815f13461d74002906910ba38b44158ac708d61a0c0398aaf1c4a11b4041888b167e109c39582c32199057e3e580b1000a09e456341479642268c23a8a01160606f40028d8720d2217456388450c4210fc0398aaf1c4a065424e85c71b81042e0138797067e042c7a0809d028e3d0430f84a50f2e41a4415885d1c5a1a0c0af83471c4a11b45ec843f08d6020c6398d5b016e21fc41188af09721d4c3c689f306762bba0afc82b0d0638b442e9069000a25ec2a18aa1087e0cec3c688e508422ab49f48733207215ac2698ddb0f6a087c03c87f30559051e4c9856310561a0c2bb93c906762c7a085c4a5004e11d4375800520d202a4415882d0d06104c085885d087e11ac0a3815f1c4a11b4313849d01061ae46028841084e171c8408abb160209e43ef8e3b0d3205b4144415f95460b745504147800a02a44168413094a1bac235843f07ee09bc23a851d03d600940a38e2508da189c24e80830d72301442084270b8e420455d8b0104f2192471d41479182291c42286211f861eb2085c027000a02a4416882b20d2129437584750eba2a9c57d89e708da1664085856315d215dc41a9101103a139c16382988217129455383470f2e07ac52980f502be0dfa054c4a5067e1e5c3e580b1038607a41998815157e2aeca318da3153a17dc4e28c2103d61c3202ec02b0012) (q (ReplayFast.packedGroup 6 0x1f60c5881d224e1cdc4d586bf22ce3e9443f88b311fa036c20b8cab06460e8202ed0b30eae00a43e582df04f20a042908e1a80832bd4583847513561d741a48f3f06ce035402084a30052207402e8a5f0ca607dc20a8e071c1218740a585170b5a139202ed12724c632ac8dd8301113d00a685987570b3600a2020c6bf0bfe415c7d291270d46199c4a988491eb21fea01ac009006a1c3c0ad804125b64ecc44d8c9300ba01f42528293183e0fac00285ff1006333202ec00900824b6c01a93b31136324c0ad805d10ce528202ec03502b6002402092db2766226c64983490e1e2d0c26282bb07d5010601a800910b2010402e80890f2e178202ec009008200d40ad805d0113343c903405d84d60014046802114cd010601a880300822d24387826b094a1d2c02e4041900600d40ad8b4914fa09ac565834916fa1c3c82b8b071b06473c601403580124c8c9a0911d006a216c54d876d00821e34032cb8515ed01063b68b8515ee129455a83470f2e2d1439989af104634ac749903919be12ec10c821f009e08dc1bd8ccb084e031470a85390c96298201ac009223a4d049918803168600d4020878d170a2bd2020c009268244742529323073a1f2c54c8ab3068e1e5c3aa8219170a013c11b82590112332c32286ff1fb900d65a88a99001244749a0932314fa43640d78035216500de3ca85f5065e032c1799202806b29f43e587cf0fa2032c57a8e73005326ac23a86fb00ca037c0148ab303020102014c3470bbe2faa004c02900121954004870f00522cc401a8183163500d601480090caa00a4598800902b602c45968b3104d64324560402980121c3c01b80e9005200d45908dd7049a2c844d1870f0fae1d1436080fd160500d60488008805303a401a80370012056c387800520d214a40488029158e2c843438dd71b5a08143e587d715ba42f43e0843f05d201cc2af88c30d5205ac557866d005e2c0c0d580e481d300d401b800902b603a43bf80f5049a042c6878cc482171c3c3e580b10f82343c63681312ba2168c3b98c15037e140c17f855a81eb002401b80e90efe303a074c6fb02b61c3c00280290aee023459f8ac71a1e2b7427f840b16de2c0c86b87cb0bfe42f44118c15068e564201ac037001200d4074809104d103a601a80370012056c387800520d214a4014809114f22b1c590933f220a1a1c6eb8b3f087e20bc6d687cb11860fdc56e87c1217a02d42c082e90abe308c354816b022219b458181a501cb3e2c0ae40918e1e007405887b91bae226c9e44035801200d413482d51a1e070201ac6fb006e00240ad8005005215dc01a8b6f011a343c56e408d803a09ac56240358f9602c400e8d0f14f22b1c56e90bd0f8608942c08a3314121cfc1f28c23006900de004815b0e1e2d2400e8803006e0234048878d15ea0a4c06ccb070bfe02864118ee7068e19fa048c091164a09bc5a4801d168626ac38787530eaa34ac10f80a11596226c00d8ae115660d1c79188230bfe1ecc10a8b0708120a4c23884d715e902861378b4913561c3c77385ff0f662c1c478829300fa2bd457084d707f211c434e894681232c945a4801d0e1e1f2c0488ae101421e343a78af519622b2c00d8ab3068e0a4c82b8b0681432d243e5809115c200745a187d10f9e09bc4d5870f106e1d740508acb00362acc1a38f2310460854204848b08e211ac45c89130f66087c03787570cc2136422984d503fd02865a487cb01222b8400e8b430fa209bc4d5870f06923b9c1fc8f230bfe085458383c9156502464388894811b0074401870f04d62b2c3b0805d90de008c583403780122d2400e880302b629f486c85e3006e01740428acb1136006c5708ab3081226a2042c3ff1e9101760d7815b1692007440190d914fa1d5c5a185e30fa21f3c4d5870f091611c445c891300ba006c559834717d63c8c41192ff09b21ecc11c926280bb26ac5a4801d1686200c2f187cf0fa211c4489848b117211f447a81af02b6436453e87570e1e080c565902506923b9c6b68f23255a4bfa01bca7d169200745a187d10f9e06bc4d5826b159604947a483ff01bd00ae5708acb27b21b92013c6ff0c7500663d98822801300ac004802716a22d2c59989af006e2c9c02e8af70f1a00148348e2d159a02143cb8043094a2d147498339156a1ccc00c903909a62b8c1a38823087e086410f804f0a6208dc0628cca810b2d4459990690f1a26bc5a58a7f0eda0894882916f08fa11c414588f506c6102c571902501c2546a02ec027006e2c9c4d78b3316962d44015851d00ba09bc02184a51e8202c45a28ab5161243244168733068e102c208841313da208c6c48ae30c061a3c0f58025087e0ecc53095c911ee14c416b8fc308920c34184820e80bb009c01b8b27135e2ccc5a58b51001200ac53f813b1ffe08948348e2d220a11c44898dcf0386021201bc027135e2ccc5a58b51001200ac37d84a3006e2bdc3c680050aee41a45668b450166010c3e58a7f105a205c41540378012009c5a58b51006e010c5c2813501623b2a01bc0090946009c5a58b5100560cbc57180d912d9009e004802b004e00dc0468b31165a2b5c9a2805d163602444168c870f9602c40ed80f51581024697580e880bb2cc49a2802b094620b43e5805d0161023601b8027001200ac0468b4913462b7420580911642) (ReplayFast.packedGroup 6 0x20b40bd864f043e0d6c00c847081cb191483481a503de1b6c48d87290a52128a020c06d08ea48cc5f1800514ea2b0c11295650082025e251830a80db48cc5f180050df6025c398893900da299c53680af015a012c535406da4662f8c04b90c30e6224e443a8475000a1e941128d1b0f9603d455d80e50f422b948b7806d094603a2036c22520d214a421f846b084223bc2b7806d204903961128fbf218641a4002851d01ca14a45b1843f08e21b1448c8913108a052452081b10f6619c207acd1b0f9621d49198be3000a02bc25180e50f420974074c6350b02155c40984fb0a250396056825c815f1cc42ff8823069a12f204bc47520d2001453a8ac315fe08948829565008202b4576916f1c720b7423584710f9623bc45b828b016a100c1958d6d016e32ac06d4041849e0512007c035005200249198a9512ee2a6c9b88a9114c6216c8618c991906010454180af1512191404b8a85001e032c06fc4a309ba30fc0d940cb90b62f2c5eb843e801f2a1454d885b1272320c5318c9912ee1e9405e8a811b42003ca458c312aa61e8c36288fa817b19140ea81d92b5a005204bc64500122a4443a808d012e1e841fd84e70cea48fc11a863a815f2a0c54d885b1272320c5318c9912ee02bc54288d3123605ec20795531c7620bc21386830d1a160429f907b00f502be541893914c625dc37d8875015e39cc543858509e22a042cf838d02822912057ca8312ee02b45fd85ff104602bc54083fb1b7e0d4c1a886d2815f109c43a847506da0dcc48481a9148902b643a84a30c6a45d40ab84fb1ede0052020c0291536216c004937124662a4449c8c8314c632648618977152a00d43d283d128262a040208097150a5134a3b842d0a92554c47d409794c625dc37d800908ea21d404887a11ce62a1c33a902f148a02b40bd8e3b032201ea048c875011901061e8802900122a44531923315363264861885b26e225dc54a80350f4a1bec5448041150a520ca268527085a325c327404194c6504c540885b1272320c37d80411f7e13440488e73150e13c4728859f094605044268a44812321d45319413150225dc3288091148a014c2aa84e71c361e2c25180898d5245d2020d4131502216c49c8c8319321bec10e8041150e13c46da859f04e62232020c8751906430c42d89770112208c0488a452376010448d8751080a20b2048c8752a7a4c6c1b940898bfe180430184a30aa645d43338c32808320841ab8e7b0da6124c2778e1b125226342a940358052002437d80350082216c3b640578f6623c2020c0b11b3248cc85989730aee29da01ac0b100122a6c5488a9314c647ac42d92cd10820b2411f823b244616fc4168ba310860f4c15c4029801248cc54c8b3b21b22d44014885926824474431803500ae01043228acb14fa2cec4d58d1b1f7e1f2c2cd8017068e2acc0ea80b501120e0c3d08e9e80832c1c59d80571596218c53e89ab1a363efc2cd801710420d1c559844d0086010441c93f280af1e9402b8a7c811b117492580898bea148c22e4085aa7a00ec1b992031c861f8419e94b280af26ac68d8fbf1e7e36342cd83ff114d00d65a8802910c6447486c8009153200d402b8acb168629f459d89ab2466346c3e7801700bb2d0c59d8d1b0f9e3efc4d58159096a0a94521405796862d449a78a7d167648cc58389ab1a361f3c00b80438e620c74a918a42806b2d0c59d8a7d13560d243988ee71a363efc4fc8d8d06ce12e43e783ff017e11c462c85388053002459d873116a2436453e8a9924661bec2f1802916921e9459d8a7d21b23efc2cd873112721f1c3e58a990df600d4565804315c2015c46989b9160e128c26e85810aad015e249894f0fba101c19391a103f60794095828080872a6453e8b3b21b23efc2cd87a5006a2b2c3e589ab08ea005c1a38ab3089a010c32281d5016a3c7c1c1404390422cec398893914fa3efc4d58b07008253ec57a911f08dd01065838347156621d426889ab0a3a19441b98a4300a612cc25a85551c36146c74d84a3012d00d64d580851e7e229a014cb3b1f7e166c3988b5112721f1c4d5934f02b22d0c42088431a2640444fc81b900ae242423380bd112d00260048029166205dc42d88690f3a2cca014c009006a00a496d801d264500a601a800910b201049a0911d005212943cb833f112a2e1402188191c761f8442d81070bda07d43a493f127062f7c18d8e14805300d400480412682447442c803705aa00a442d8a9b14fe2bdc0028acd2bca480c0448b091b061914112885b135e447423a934122de023439b907307ee1044131805d14c1023611290b30eae209c50c408980824d0442d8acd2bca480c11289af223a11d48b78089103e1cdc83983670822209c06a805d1e8e298426892408113216c5668225223a42cc3ab8cdf0f96209441387d903861f041b1836b0bfe157c1a5834d0cde05fc23d4029801200d40208a9921b200a2020c01d1a1e4e7a014c1af14fa21649a0911d16a200dc57a8e73008219140148acb2bca480c19d916f00fa1d547a3881f09a224841b3407d959611d44d582a5041a005a014c3d10c8a11d44d5916f1e7e00a440e873700ba297c0fb8d0d15664fc43b5405d8092169c057902480832bd423a87a5160e45bc0208acb2bca480c02e881f20e60d9c1fb80d500fa09e471d816d2b7d))))) (q (q (q (ReplayFast.packedGroup 6 0x18d43d7855700be1c6427d847f101502b60058009167a2a44009800f000a2b0c42d87a5170a2bb44028aff019e00140568ac2819f191471d86a503ea106c11a917c815b0cfc04cc875003342f437b401390ea002400c80130946137403691750e21004e004800b0026216c59e8b45153602c46cc800f135e1bec0028acd012e2984032802b8f022ea410f89611a56337c015834d06b6107c3468832812f21d404b402b976e38842d440278c8a0dd401340198012002c009885b167a2d1454d80b11b32003c584801916122cf43c08b45153602c46cc88750df600145d48acd0432087c5c28af70c8213c409e85070fde30a411b802b012f2f7c20a923e80572c2419f8a6100b60e841e0862f2b9206e436640198f0209bc2ff89611046043c1a3834b156a113470a8a610352082427384f115ee194404b4013801602c40048d9910ea003c37d80190c8a004c3c0882b0d062f8c9118ba926f620b426882e113ce0fdc0c7861d17be3b6c01583f70f022d8c3628def108a4224a794019801602c40048d990df6004c3c0882b17c62ea49bd882d05c2279c00c802b953615dc5a240198f0224e437180af0aee2c02009c00f067e002c004899b15222cd437d85770efe2e0c09f400b801e2d4400c9341223a00ac0048859002601040178b3b0e621e0400587f704fe342c273824701322aca017c4a309ba1c44036400b8026010457a800916761e04398879f0f4a2a64056878104de342c11b802f001502b6009804115ea002459d87810e621e7c32287a510b22a64137883b015a30a411b800b019e2acc1a391031b02297c0758bdf1bfe4962067c041067e0f042c4809900b6220410c82130b2a2ea2005c4a1005223840058715068e0922056c4e70eca02649718ab28133191431d86ff1ede4b0a014c7310f0226ac24984a1129e0a2c411922b0f66087c0968ba88027002459d87310f0226ac5838029019e13dc6148e1b107220ec11b84a30c5e18a407588210c022344559801303c2390a015cb4300122d449a78019223a4d0459d87811532003c0ac84e7005201b4015864505fa009a015c7810055025e2fa8535029a1f2c04c406d8c8a1422015c61f1a1608dc017802b12c2141c3e5853515e900be3628849084e111463b8ab2805734ac39889ab09261284277891f00562bd4275828b10461ecc0378c7d1e1e1f3c0c5846a8057147429a86191a2900a6273800916761cc43c094fb0ca217d429a81fd029900660048b3b0e621e045a88a99001e09bc37d87c7003200a45a48ae10f4a2a644d58043005e2c1c01584a309ba1ec4071402b95c21e94398878112721f1c54c89ab1372128404787b311d6208c0158347069a2acc1048673017a2bd2017c7310f0224e43e388d3005d010e398878113560d2c10f806f062e0d8c5d4875703160e22017c7810e62119c6da8209068e045c41140298df609bc59d87810e622d443e3801900522d24322804115ea037c3d28b3b0e621e0449c87c7005e2ea43ab916f0f96166c01a81a5119e1b140368eaf156621141488285088248ec56540359356124c250894f051600d2017c7a516761cc43c089ab0432087c036848d0942010c46487b300c6135c9bd88231dce00bc2c8875280db0cfc43a88cf0d8a2acc422819d0782095c21387df0335010e113821f16761cc44d584930942253c3d987dd104604f4145404190ea1174925853480531bec1378b3b0f021cc45a887c700322d2458387a516761cc43c089390f8e09bc37d8b85126a53ec57a80cf0b3e124c25080d1129e23840148a170d7a087c63e87570b3600d691587dc8053370441f8e4680332cec5a889ab269e2d0c0ac88411086139c35481b90e3e240c00c8b0713ee18ea00cc93909422384810824308cd003e0048029006a003c00c885b14fe089459e911d268221640028d1b19323efc56687cb104a209c3eb804306c633fc410834706960d3455a847b128a36ec3548a612a7a39cc1c64019801e00d4014800924661bec5f1906900322cf453f8731044a44140208ae30816329c519836301ba191432888210c9e2c2457b8bb30e45010659e8a7f044a2d2c68d87cb1f7e48cc8828005159a41a45f187a508ea21d40218529008211ac58488ef0c8a023481287a115ee3abc29081d507cd010e25180ad0c6a1e847574041844a1cc44b8910520d217fc2948823087e010c4a88bb30ff90066014800f001241a49198be3006a1bec00c8b370f8e430c53c822500822b7464480cb02cd01060049233005200d40078019166e29e40028ac700822c0c0368096818f137439581b30586113c23f905080db191453c82251f7e134439890b30f960014563906924662f8c2948b63034a233c3628aaf0c7245441188383018e4d0c901814280830894861906917c61bec71c80e480330024834923317c6001400c804100da03a45338a690c5a102c2a48b6281d319148348005044a346c51987cb156e18b45b181a5119e2a7c059c0b5217a0e0a036d0c30e6224e43e390690df602cc112806d0ca638e45b180e515a2074c52740e58e62012c1d981c4816741a45368a6911a6322448d849d224a2742036c005044a346c51987cb156e2b4405784a30165010656c8a7504da322200cd06924662f8c37d887500da010439889392186039404887a11d5e1f2c71d882b1752) (ReplayFast.packedGroup 6 0x48ac4d587dd00c64dec2cb841706ca02fc97f800d097e43dc3818c2d00bb048c41f8d80807b2d445a1934f02b212fc65d402996760f042268f552476309c6cb89b50b6e08dc08a9369259a00549a7861116bd00963c08821245609bc3e3873112722c9465a86af17d200a48aa8e25036a2acc1e091512476297c11b81330c66401c3848db50a4a009201acb3b0f0200ac410922b0f8e1cc449c8b251596388c246808f119223ac01a8ab327e228343a1917917d2091401e403596761e0439889390f8e2c94711808f11d6123401588212456187c137836d006a1e940148f8104120abc27384bf1a3a182452f80bf019203147c8812f07c60fdc0e88427091100a63028028806b2cec49c84a111c2124c4948b43269e32d41058ce280572cec3988ee710462b2c1a38ab3078211346cb8f552476309c11b8115259a00549a7802396be13445ab8b6080272d443c093230f8e1cc449c8b2513562c1ca698c211686002c2ff86010c06004c56587af002e2acc6df836913e236d200bc47506da196434184312a19004e3c087c70e6224e44d58e230cce154c10f83d50eae166c01a400b8e62208c833834d0015003e5a8800916761e0400193230f8e1cc449c8b25153226ac23a8a7d21b2178ca0b85830a9e1f2c2cd801710420d1c1a5834d1566002c02e800f0f5e54342a0853e801f26ac23a859b002e0d3441086af17d21ef425b807d1485002e5a889ab26462c1caed8e7b0da5000e004800b0e1e056c0078781002600ac9cf8be3004614a43fc906915ba000c5b788e30fae11c405680991606191490d8a330aa203b2056c40b0f0208947df8a3306c6194414584d315e100ae009800b02b621cc011802b0db256ec3fc404b884e3602015c00b10e6004c004870f160617fc2ac80ec80472d24009c0090016056c007801d10de004c01580b1004600740ad870f0096006c3988781175202b441185ff15a254b458040ad868e0d6c4b58a9e80975134002882d10d22ada015c00b10de00240ad800f0046007439880d90e1d004e005800902b6004c262804b170a00740588475001e1cc43c0870f0df600145f18ba9244602b441185ff16022b9455d802b012e293a056c21f044e0074058870f068e0d341ad883310361a3421f8531027a2ae40228aa080970074058800f08ea1cc438780051a36299c262804514da13f45324013801600240ad800f0e621e040098b8515ea00745a189ab10de1c3c05088210bfe181c3028507160e2f9407b811d01d62b2c5598d8108760dfa009c00b0012056c86c8a7d003a2d0c23a800f0e621e0468d8d2b0f9e2d0c4d5870f014220841b1801707fe20342d4400f966e2cec00e80b1001e2b6415f8b6e801f11d400e8d9916761c3c0028ac3098a011457f84fd1555002e004800f04de002c009934116aa2a545f18b371696019456e8b370df64d045aa8be30aee00145638b3f005e128c063934116aa1bec5f187311606011e023860f10420712023d0c320d20392017cb5526821cc449c8005158e41a45f180af0a522c0c5b181a50d8a233c31c8aaf0b0e0e0a009c00b001e1bec0048013223a00bc3c0873117c61bcc0258a9b15c6001419c8b6f194e2b343eb8683008e1ebc32786350aae1b7427d8ab501de0052023c78116de1f5c0028acd08161cc4379826f0a52000c23888e301322c243228a33043e1ecc411834706ba2ad414d81d5008d02663c087310bfe419c4118347051613d46da827f0491012e3c0826f0df6012c2518065150a00142bb8ab715b618d43d785570d5213ec4228bc7002901963c087c721861cc4379806522aa10dcaa98a3b090501963c0873112721f1c5b1808f081e23d45c5882e80971e0439889390f8e430c37986fb01d2032c5428ab70aee02bc2948adb15a2246c0d286c5119e4c4c54f804781de0e0a017c013223a002c0048b3d00122a4456c840b13361bec0028cd120d22e7c6448ac3166a1f2c3eb802f0c9e05ec0e4402f80122a4456c840b19a22cd40028ac3173e011c57f8645005e04fc3a780bd14122aaa017d06913362e7c3eb852909162324001895908e211ac20590d719a20014519821f118a1ecc2a48435104627341a6828b0d8600ba023c40b19a2028a017c84119ca05745c085670ce1004e005800f10ea0cfc009802f1536011c251800501be2b32023c02f153602b4009800f00160cfc0028acd012e29840238b09019e0262023c7310f0209bc2ff882320ce2ef40d48347041213c4032402f815a1e04009800f067e21d400586fb00122e145f180f5094600bc023800501be1cc455d804b1571011e3c0873110b61bcc49c87c721862e1419f88750df62a1c54484f11b6a167c11b849d16c62234495817b008e179471d852b19f2134c2f985ed00f6042c5408bd50359042e1e08e431e7612a207ac7810e62216c3798939067e21d407480f50a5202bc48d86c5119e2114213810b04ba033c087ccf90dee17ccab6410b867e21d455d8aa3078203bc64784ae81eb03a43c0885b0e6224e45c28a871506394404b8a89148a033c08580f51235042e322868d105e0fdc0c58187046a3f7409740f5867e21d436288450dee11140778a8081d3216c071c0e3080a09da071c85b1fc61e0439889392186246c3318c62815b004c007833f10ea002c0048a91000a02b456184a301bf)) (q (ReplayFast.packedGroup 6 0x109c0d882b12626003403e80c914d21ebc07783ef20f61094395400d800a2adc54f882301320a2c3d784b30cf22222000c0032646002400680130f021cc45f186f30042001402c8b27159a38b4a5e843f00462c2400086e90eaa20b410f82b4800311f44ac843f08e21e0439887a5010617fc1d988b10f5e02bc000950d010e2ad2041c823177a030c14540238f0252f47168005159a1cc43798be30106022c0478a7f015a2ad4226802318ee2d1411b87ef259902b6713824713c1023e398822512e1022e398878110461bcc71694bd00ce24a423e8959121623ac2388913087e001404586e9168a3a4c3aa8dd70972136410f850709b5022e39887811046187c45b8acd0f4a0ac403e8a7f00462ad4045842701360dec6c085b5048a03143fe8e130a71022e3c08475011611241bd82450f66031a045c7a5123a1cc404587fd1d821d9c6f984bf09f21ecc29883e1016e38ec247853b0d31008e226899d022a008a041c347156a11343c08be30e6211c423e846b05162564259837914fe1db411289710966020c27784f31b6a08dc1ca8ec10225020e3d2808b0ffa3b044f08113182d01663c080050e621bcc0048be30006430c49c8c8300b238b45b1847108fa019c245843f0d76455471288b711c224744758929108a37bc15881b50362020c30f808f00fa09740648f81015a09240588db5244612fc28f84f881931814343856f0cd902b64228427018d01f64108d6d00fa4bfa047c0030f0200245f187310de600148618939190601647168b630d7645547128845036a020c30f842708e22474470847510460a2c04c808f04de1af46da84eb0c32488c05880c704b9023e422842717c6023c05680c78f5e0b3c057c5410fbe14fa056c0b121662f6a04cc687175d023e238828b1b463f7c78a916f113a2922041cdef108a11d432c87090d0e01fc6e18b0115462aec3d7801680b31e0464190c3000a1cc43798577157e2c7c02380590c1e208c5b1847d087e069446788eb154e0ac43f6844d00fa29c4011c3c101de365c011801480fb0894a6c8fbf0b4e12e429840598f02001455f87310de60d1c5538059082614a441787af0d0624943954059868e2a9c0028abf089a320c861878108ea11c423e828b11ea12cc1958ec1022626741ca86ab14e1011e3988781008e2bea010c00d00261e04398800326461bcc0048be308ea2a6c54689391906008441080790c3e016477e86911506081441783f705821ebc94483f315024424277848d00fa235c7c0826f04521d5c25c8609016e184c040c48f0d52077a03eca811042298c1fd824106fe12fc062860880f31e04398893921862a3437980811512361c5b1806722aa167c8cc402180062a3454d80130f0200249918be3001a11d401080591dfa1a445418205105e0fdc87a87af07de0bac04d85b70932077a02cca8d15361e0439893230de62d8c35d8e2310822a0ca1c90c3151a1e045b188a11c4a20bc540868304a600d639587af1249008654687810e621bcc0408a891b0e39ec5b14013801a000c9918009167a00240018a91001e2c740098021027e191c91980051586208401a8621007a4304555403d878211346f285011b2d00d600480031522003c30f906913362c7442e8e2d0916004c010877f24660cfc0668f81000a1e3c21f842111ca11ac4a988df08ea092c156803d0b8200d201ec81d0f9a1eec2618078806b2b0c4cd846b120a22f441080831116273459a8427088e1ebc1bf80c501fe304409183ef07ee258a010c99b10ba41a47168471122610fc461846b12a623bc46f848b000a2b0c30f8475004229d401a803d08da2aac1e0844d22a2365c52b899d096603ac30480bf1f2204bc1fb81d1091100f6834899b10ba38b4245800508d6254c21f88c3006a3e0421088e5103a0ab401e85c10f9a34b481c8079027a064a01ed06913362174716848b000a11ac4a9843f118600d47c088df11de11c448980210496241445e8821103a020c44589cd088e0dfc06280ff0c1212ec7a78c110ea6048c4148364806b1abc5e68bd30c0e1a1c31087fb0b8633941034021903a089401081bb204a42cc4d495650b8201644148f4e802700240018a91001e004c58e4029859a09440a74013802648cc4cd800510ba38b48348ac308e200a44118d990e8a00964158dd70d060c2a009c99b08ea001442e8e2d20d22b0c235843f08e2254c0098a75004a00a44118d990e6621fc3d785c100561aa435c81df139a11fc236950d155500ae98980b7091e1f240ef82c30b6d00a64cd834705162aac25983c1089a365a012c6af17a61a1c2e0880e802721748348e2d08e2244c235895311de237c21f8225004206ecab28beb0b820d1c411887f01ae189a007c99b163a4be457f8d8710ba41a43108471087e244c007881d10421804458821f00020d8c009878d113a13647a788290eb1004e4108d8720d2217421f88b1043e0d8c2ff881d08fa256431083b305ba40e42e088290ef1003e73d94ce801b11d4001932300122a6459d8b2516a21e0439889390f8e003c009861f00562084915803507a200940148ab322121234249808f1f0224a447582ad007a1e943d7800d244612e430480bf018a0d946c083f7084e0fcc1f880b70586123c2db81de801b1e0439889390f8e20848848493129e12347c088ff1172) (q (ReplayFast.packedGroup 6 0x245948a8f132e321c5cf859d000a216c4628f7711a60e64277849d1206248c49888cb0fb601848d082e30d26078c2d388d88057000459880211666216c547876f00022cc454780051582008456b8c8716662e7c2ce87cb0d061e940018645268a216c4cb862d137e185c1718aa906d602f406a938f0c3900860008b31151e0014010802b15fa17fc59986bf0006216c0048b29132e21043fa87f717f639445758b8514e600d455495d31b7e0e9c411403595fa11d41b681f8805700840008b311666002401594351b322cac058885b108220ac32f87b48057000c0048001165200ac9198041210d00ae010800310ea00045988b3310b600245948a8f132e00142948ac1203e0234575802b0d8a008c55495d308521c5427784a111ae00d430388230b7256d43458a25105602ec06083670ec6484c169403586d20be441f837a8047033c05a8022805721d40468aeb019e2cc442d8b29262621142138023155200a41908337067e0cf437f8a732406381c12083df14a900a643a810e804721d404680cf0c8a07541c18eaf01de1e82010c003000200245948a8f001e00849198b85210d0086251887516622ccc42d80051582004ca1a931d01122102009c7af018e0d7c02f400f894621d4322806d09ba1ca43928e0722ea07d42f68c3b0a2a468c30e400380022cc4599885b151e2c6c0018ad7188600045988003268a2b5c58d8b3310b60024547899700264bac23b8c87105a040c007868f03b60c943e589bf05c62b0455491a106d602d420187af0dfa03540aa401395ae2c6c5988b3310b61dbc5988005190e2b043418325006a2aa2001c00116362cc4599885b00122ca4547899700064bac57e81bd261a1fac0028ac1108a109c06385ff0155000e0008b1b16622ccc42d800900061dfc919833f019a00045998b3110b600245948b1b00061dfc91990870042024c5478005158229543c4861f132e003c0098007103a207c3af8aa9220611941bf40218c8e0cfc02883c7070a0a8421180288027000458d8b3110b600245948a8f000a2b0405787af000e48fc55495d3104635e4598885b1c5a024c214910909de1234ada88b511ae3e04347822b014a2fac05f80db21ee048c02583ee800700045988b3310b600245948a8f132e38b40018dd7047a32d44df85970c49000e0008b331662216c0048b2901262a3c0028ac10c3e265c00780af0f5e001c91f83f31552574c001842922121cec39e84ef0aa602dc040802a801f2cc4599885b286a2cac05888410d760aa2003c0af0f5e5432001c0011662216c0048b29151e2aa4ae98d8b1662208c42d8093085244242468f8109de235c45a8e2d2b6a1a3c0528597000608ac5f580bf01b6182425f870321ee01743b3400380e21c0a000c009000600043878007054e2cec58e8687166e002e00e8204800f002c0038b48801b0d1c398847108fa1ecc475821f0df1001e3c080090006002c96d8be30002056c387800716421e940ad870f0f0214a439886f3000a1a1ca5e8dd71f6620bc238847d01fa0fdc4758b03062a03b455788210f66087c1228df306f6083c18882b0801700040ad800b000600240068c9306924ecc398870f104617fc26283ea801b4ecc23a870f098a0114143400b80020074398878102b61c3c001800917c6001c5928b43014234ac410800b15c2003420481dd0b420d8c2428225043e015c194400d8e1e1e04398801d014217fc4108b431a560034565801b15660b6c3e784710f66087c1228df30f52083a006c78107f232c42d0821f051e1ecc4b087cf08e1002e00180010e1e056c3c0801d00122f8c0038731014217fc2628b06800f02c46eb8577163d00060048001166e00240008b5500064c8c5f18a9516422d2c3988939000e2b746f48b4920d238b448d4007800600040048a9516922d2c5aa93230f8e1cc449c8be31642430c00290691c5a2b1c5b188cf155e001c58181c50b3e0eca003cb550d7646ac4228be322a2296c718889d1f861a0c34380490ac21caa000c00326460024000800716762c745488b3d15b2003c59d840b000a36b45cf8ac30d061a1c19280b1006a2aaa003c00100064c8c004878117c6001c5a88a9b164e2b8c0028e2d297a36b419c8acd0d061a1c3d7805f0aae123c24c800b0b6e005417a81cd293e19f2005cb51000a2b34205892505862ad41fa84270171001e99187810e62001c54c8a8d150a1bcc6f4955b16c5001e99187810f8e1cc449c800d164a2b846f484ef0026001c583800b29a6180430180430aa5004e3c087c70e6224e46f4849d11da13bc49884a100c2018c20481dd128e089468d8fbf06c61f7414584b5193d001e3c087c70e6224e46f484ef116a001c2038227245607ec83a834d1fa24682003c7810f8e1cc449c8de909de22d4235937b2a16004c00380db00dd004e52f861f0f021f1c398893909de22d4250801310424bfc6b680210866210c1628d8080432acc5b68208802711ac4118347069a0a2c5598463072234742c884e7098d00363c0873112721bcc861801316c6455400680470d7637a43848ad10b3e01fa006c00d002738b42098ad5105e019411280dc801b1e0439886f316c6003456a8437118900363c087310de6430c033892908fa23ac23888b716c6233c21f80050f8e24e435d8de9108a37bc56d8ab7153e) (ReplayFast.packedGroup 6 0x1c2029c65b1609011e32885f502ae487c01d917503ea014c2be85d71c7639dc036404590b219140228ac9019e02343d08eaf03de1b6c22880710e5101163228a7b165e2ce45a684010736346c55887cb03aa3abc04887a08033000459c8b4f001a4d04012885900162d3419f8019160a1afc02280671c7607d420d84b1095a0f0413e82fa803300349a0833f10b2002c02280cf0031009642c8001152e2cbc5a680471682009402e805b8002002c2518a97067e1e5c2f88ac90c6a3abc70b88190fce17b4176809b219a0052012c001008e58ac54b8b2f167223cc02380011f42002c007800116722c1434a800b188a008e5c28af2801f008c007401f867e0f047218e6300b60e4c254845702324872006c0250002007c5a78b470f4a000400680470eba028c582401390ea0cfc3cb889510320d3c71d400d8016000454b8b4d00c617c45648013001a1a2c415400d80022cbc54b8b3900c623cc0008b0500162cbc54b87a510ea2ce403185f11592004c35f8b4d0fa6269c19f80671c7605ec0fa841b001a12c41e08ab08027128c009406380022cbc59c8731160a002c54b8b4d0f961f643eb80470d7e17fc0318067104629ec1128b4d134e0d1c558844d00e201bc145852908e101c643a9203067a106408f406780022c142ff8067001501be259806d22de2bca036c87522ea17d40ab803b1d3607d402982f127f9019e29a865680c717fc3988223152d011e0008b4d00162a5c25180130cb9007e00f802580022a5c4d3800b0df62cbc5a685771681008e43a8645094613743bb850904ca1dea00fc001169e2d1c023800b0c8a000454b8875004a2e6456480cf0046360c083801e80472cbc5cc8ac9169a1f4c59c8023156220ac3d28b4d134e1a2c346800c808f002c3228001152e2d343e58b4710ea00940318d83020e0014564801fa17a007c2c095e50dfe1bdc023920309361ca2031c00b00022d345978b47004a1f5c3ec8a9700c6097c0118ab107a22ce43d28b2f169a269c294800d874a0d1c398800c80c72cbc59c8731169a2d1c3eb87d90f4a269c34680051592008c5588347074a00360068822804b21d432284a309ba0c3c39485571cd618f2005c001152e009400592db003a4ecc38784c5160a17fc2ea400b80022d1c0008b23169a00943878687001500960008025168d017e05787af0cf241ec1f7807b03421a7c02f848f09321bc2012c02500022d3456f9323169e2c8c54b8b2f134e018c4ed806116722c144ed887b15be4c8c5a78b23169a3084778936b15922dbc3e584ed2c55018e012887b00022d34a5c932316462a5c0318b4d000a069c5648b4115be2d347a09119217a1f0407c91cd0da9018e0008b4d15be2a5c5978b390746018c032d62b16dd018e54b8adf169e2d344d380610d521abc3d781e70aad01866f48093108e00f42774025800200945a3403da0d22174716846a804b00040128a97007a01845a7932313b621045a68b23160a015c5648a9700b201045a0877f165e269c1c581a51b7e2ac4252807714f61e440b08af280c32c149918b4f16462cbc59c804f0be22b244ed9323169e2c8c5a689a7008221142138e2d006900f6000803d168d012e7308ea2807b00040128b0513b64c8c5a78b23165e00f402b8ac9169a2cbc42e8a97160a01640208b411a56269c716843f00962ac4252805da67e29ea02ccb4d0f9658ac0e186870bfe0ea202bd323169e3a0ca0b84a5156100f654b8b4d16720e8c01e8041009f534c5a04041814a375c3418012807b2d343eb87d92c56269c716843f007a2ac41d280931b7e127201ece2d089a00d63e683d108ea0104063402580022d1c0008b2f006a00942e28a7a804b00045978035004a2ce45918b4f264600ac564803d16822a5c2528ab1169a269c834885d1c5a10fc025ce250716210442186b90c1900f63bf8773061e31d42e28c730136007c53d833f18da07a40e59274805700041cf4025a6462d3c5918a970f061e145798a7b0c8e0094b158b411a9e2bcc5a689a720d22174716846b012637bc8bc86bb007a13bc2218ab0804b2a5c5a6802b004a353a015c783169a0014564830f0d5e2d3434389a70fae1f6471680030055010e4ce83752b49010635780930c420102015c0930c4200aa01ad32300022c8c59780351672010cb158b41009600045978a97169a36246eb8683207208641128a7b0f2e3d04027825904aa16dc0d996050cf5012e99180011a9d010e0008b2f006a2ce49918b23169a01141878dd716462d343438f410f96010c05a90bd0b023294023d289063e1df4729928d24ea026c5c9404580020e8a021c33f0f2e027201ad323169e2c8c5a6875d006a58ac5a08fa11a7e1cc46c486831bde1aa448881b2806b4c8c5918a97169a0e8c18780351bad010635788450fae1f643438067000624a42778e25036203245d74035969a1f2c5918687169e1d74991882f07ee03c4558844d22a24a246f583ed1ac20b0c2448267072a4a3c089845b002900ae422807f173a13ba001c7d919410006000800316590086251802b0d3e11fcab6400380022cc4001801d0162008456b934512d500860008003003a00246cc87c500421c3c82b8afc80431314001c001151e2cc4599885b0042000c3b7402b894606ca001c7a5000200ac57e802115ae000c37d8b311666)))) (q (q (ReplayFast.packedGroup 6 0xfc1b68475077e09bc1168ac90066001a016c03d11f1004e59789db160a2c8c5a78a97134e2d34991801300c22b7a009cb2f0e622c8c5a78a97169a4c8c001803f002601ac1168785159200ac7338c7a805711d41b680070bfe0262013c00f004e2a449918a9b151e2a644bb8078804f000c34083b5001e0044991803f004e004c5278a5314c2297c52b896f14aa1ad43988781108a31ec21383591b0e00d40584027a64604fc0138b3316a22cf45938af716121cc4002803318f62b3400386e8804f4c8c09f83b506da00ac013931d0162366463d402ba6464bec5838b3b00462bd2013c7a5000a009c5618aff15da2014003402788ea0db40138007001a19dc57440279576518c55c80238b3e075a009c79b0541003e001803f0026003c54b86cf152e000c1cb803f0fc629741d88a7b169a009c00282aa801f004c001802300562a4454d8a9910b625dc0018397007e1f8c358800f151e009c07182aa8057000c0098023007e0e5c3f186b1004e0d62011c6cb007d004e0158b23169e2a5c9918003007e0e5c597803914ba0ec41d68a7b15be004c024802d15e6008c021923b085e011c5a0402d8f3600b43238275176218ec2f5804480930de42f887d480272a5c0018a5d075a2b7c1d88a7b169a00fc0028ac9089a010c00983790922151491f8541036500e61cb8f271a3a175c01c91c70af500e67938d1d0bae16dc01c9019053a29ea01cc10d2646454401c8ac8805b14042828e4306f100ae001801108ea4c8c016802b12ee2a6c54c8a8d04a61742015c00300561ac4008803f072e0ed452a8a6114ae1e041ac844d008648ec1bc823719c62964023c57f1d52106c0094045822a15ea016c003002211d4991803f06da00b44bb8a9b151e2a649b890fd151a2a443798093008a2a0c005830f1525011677e8e2316c500b6015800300224c8c1da8a5514be295c398878118f60d6418780b08057000c008803f072e0f62012c5f506ed008e5a686872751004e22691510545003635786870319002e8bc8def08d2338a001c0010006002c015826b1591000e0018001169e002c597800d00462164009911c80470034001877f00022d3c0058a97165e2d340118adf000a2b2401284a514f61e4457980650bea19442658775234a579438b82611452480c71d804d0c36058a012c9a7169a00b45a74023801600045978875002700942528ab100562b2400980970046017402d402590ea29ec01b879115e50036001800100162cbc59c87830f0a2bcc53d800d170a4472006c001169e2a5c5a689a7001a0094016cadf26d6220a012c00100062ce40058b2f0f062bcc3c28019970a29ea006c00b0002000c5978b390f062bcc3c28a7b169a2e14a5c8217169a52e456f8a97169e29ec32885f115922ce44d38045008e2c1435f806700a201545b7400380022d1c0068001169a2b7c5a78a97134e0064001875d00022d345978a97169e003456f911d000a2b240058025160a2dbcb1587cd0146011a012c6451b0604140ea8199005a00548b683ce800700040068adf169e2a5c5a689a7003200045a7800d223a269c5a68b2f152e2b7ca5c8005009200945828b391592002c02386bf16de20bc346800280cf444c5a640558bea011c3e58055013e118411785710c3a137c271855b230e05bc06940558f3617d43e5925b002a01540bd8003800616f2031c06308c204240f692930b0219e2031c0ef002a1f0402a900f0bb10156af285ca80a317d43cd80510896115476292e4808f128c023404980024382023c6350f5e0784353402580022d3454b800d15be44740028ac90016191401281d516de1f2c059962a808b19140ea80ef0dfe4da400a863b0ba62e9a012cadf169e2d344d3801991462ac2006c001169e002c54b800d10b24d040128019008a2c142ff802b1592011c5588049006e39cc02e81f700aa01d419e82e70dee38ec0e3405d960a17fc35f8cfd14b9015690181f7082a48fc03d82ef25a227ea024c3471592004c34a9056808f00045a7800d10b24d04012801900562b24022800b152e2cbc252844d14f600dc579805314ba012402387e500aa3b04161861100ba38ec3ef87bf2a1a02540b2817d099d0176112802906420a02023cb2f008e2d3202ad5e52406015471d87df03ea5434394872f02ca17b42be4055889a00a42c0950d07de126c1c34053889a07dc20a83c32b9d01160058001152e2cbc5a6802b1592008c53d8045008f4cfc5a040458c8a360c04d80cf00e242f437f80448047360c04d8645094a025c01180450c7a480c51c907a80471e5c19f86ff00a6206200cc001152e2cbc5a68019168201740008b4f167200349a080250016011c58286bf0bfe3244011404780022d3c00c8fa1168258ac5978b390e6200349a0802510b2002c54b8b4d134e00ac564802715620d1c023868324060b444b095cb0f6a20cc2b28413087e2394183837b088a1832023c00b0c8a2fc404d800b0c8a025c5c28055004e0cfc02286ff00a61cbc02380632a0e1f9c2d7814305d5018e91f84970b5e0dbc0a183f480a717ccafc40478c8a01149eb86fe808b2fc4394872503ea07bc2f98015247e52ea013c027089a010c2858378803300045978b39169e00349a08025169a21640058a97003229ec0228b050bfe279456490d5156211340298047032e) (ReplayFast.packedGroup 5 0xc00380f308b226d4007801b1eaa495c6d99525002a012c42b400780062a540018b4b06da048496d84751642001c002800d158e454458192f30d6a46ac31c86210252005c341817302ea123c73084cf0366175c305400f800602a45a440079692000e0018007001e1694001800f007e1b7c003400f800e000c01f84a500d6003ca8a85b3152d003e001803f000e003c2528875072e07dc62f80370ca61054739815302a2039c00a807b0bda0cf4260872f00d2067a007c0070006003c00885a4801f000c01f90b1001e2d3c9918003000e00fc252806b152e0ec452e8b23169a0db41cb8b2f1f0a089402b8ac922a20d5491d9257160a0984a9280590a1a01043b98b410efe40e2007c007000600fc252868102b6000c003803f094a1a045468a9900d60ef43588475072e4c8ca0b8a8315360d5491d925704c2549428682b705aa2a3c10880e10a8a070c5cb91d6800f000c01f8007003a056c00d800f024e0ebc32e400f800600fc8588007800e004c54b8003003e29741d68adf076229ec0078b05169e2cbc00c8af30856000c1cb8875007e0cfc54b8b4d000a2b24226802b0fbe00a200cca97000629741d68adf0762006200fc013152e000c00f901914f6003c5828b4f000e00fc597802515e610ac009800f000600fc0038a97003e406453d80250ca62d34a5c8adf223a2d3c0028ac900ce5514031401f800e21d40098a97169a000c01f80530cb9004e0018397000e008c1dd8875007e1ac419f8457001e004c5448a4515362a6442d8a9112ee2a3c9b890fd0de6320c27b80270d521afc36484a3123645d40bd86e11c7607847578257050a007a013ca9910b61bec0018b85150e13c42cf81011b85008e001802701f60ee476a812100262a6c54c885b001e2a2454880070df600fc1b68a8f21fa009454384f10b3e008c3638c8301a1009632980250f3611543528050804f001c43a800f00262a2454d80270d521afc2518e06804f004c5478a910006001c0908a9b1532216c0078a89007e0db40118a870076009c34190ce804f21d40424013800e000c1da8681075e004c52b802714c100ae22680a6804f000c1da8681075e004c52f885b007e29543988781076a25bc52f8681067e1bec1ac857718f6113452c87cb0051004e43a833f000600fc70a8bdf03ee390c2f686530e5e01a467c4007801e4c8c0138b4f16462c140038a5d152e000c59c803f075a2b7c5a68005159200ac02740078242003c01389db160a2c8c59c8b4f152e269c5a69323000600fc597801315e613c42d5802d000e406453d8031000a2b240778003007e2114989842700bd001e59193230006)) (q (ReplayFast.packedGroup 2 0x2a5400083b514b600fc4d18b37000e1bec5aa8b2d0ca615dc0028b3f158e36c42268b4b005e002c2f380210d520032005caf1158e11d41b69151089a0d0c58186a90d8e39440058021167d003625191ab03c205c2003c003152a000c003946f0001001e003800300021a0454a4007800e00fc0004007878e) (q (ReplayFast.packedGroup 1 0x160018b4700062d240018a95000e00fc00180050d0201cc3fc4007801200160018b49000600149a08d0f000d00160018a95000a1a0400040058006) (ReplayFast.packedGroup 0 0x18b4700062a5400283af0001))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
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
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h106 h119 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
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
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2896,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z792,Z3980,Z792,Z792⟩,Z1488,(R u57 Z2078 57)⟩,⟨⟨(R u7 Z287 7),Z3318,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z977 u148 148),(R Z4048 u90 90),(R Z977 u148 148),(R Z977 u148 148)⟩,(R Z1610 u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z500,Z3603,Z500,Z500⟩,⟨(R u7 Z1116 7),Z4127,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1774,Z2450⟩,⟨⟨(R u6 Z641 6),Z3912,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1347 u59 59) u155 155),Z1892,Z2649⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2928 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3998,Z856,Z856⟩,(R (R Z1530 u90 90) u126 126),Z2181⟩,⟨⟨(R u71 Z313 71),Z3376,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z4065,Z1002,Z1002⟩,Z1631,(R u106 Z2362 106)⟩,⟨⟨Z527,Z3661,Z527,Z527⟩,⟨Z1163,(R Z4143 u56 56),Z1163,Z1163⟩,Z1803,Z2479⟩,⟨⟨(R u70 Z679 70),Z3930,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1380,(R u70 Z1938 70),(R (R Z2697 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3232 u59 59) u61 61) u191 191),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z4014,Z907,Z907⟩,Z1550,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3427,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,(R Z4083 u114 114),Z1043,Z1043⟩,(R u1 Z1656 1),Z2395⟩,⟨⟨Z560,Z3749,Z560,Z560⟩,⟨Z1210,(R Z4159 u124 124),Z1210,Z1210⟩,Z1832,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z721 71),Z3946,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1406,(R u7 Z1973 7),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3270,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z939,Z4031,Z939,Z939⟩,Z1572,Z2280⟩,⟨⟨Z448,Z3501,Z448,Z448⟩,⟨(R u6 Z1074 6),(R Z4100 u126 126),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u106 Z1724 106),Z2419⟩,⟨⟨(R Z604 u5 5),Z3868,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1286,Z1857,Z2606⟩,⟨⟨Z760,Z3964,Z760,Z760⟩,(R (R Z1453 u61 61) u157 157),Z2022,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2901,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z802 1),(R Z3984 u90 90),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1493,(R Z2086 u42 42)⟩,⟨⟨(R u7 Z295 7),Z3323,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z983,(R Z4053 u90 90),Z983,Z983⟩,Z1617,Z2333⟩,⟨⟨Z506,Z3610,Z506,Z506⟩,⟨(R u7 Z1124 7),Z4131,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1780,(R (R Z2460 u44 44) u176 176)⟩,⟨⟨(R u6 Z648 6),Z3916,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1356,(R Z1903 u69 69),Z2656⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3178,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z866,(R Z4002 u114 114),Z866,Z866⟩,Z1535,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,(R Z4070 u114 114),Z1019,Z1019⟩,Z1635,Z2382⟩,⟨⟨Z535,Z3670,Z535,Z535⟩,⟨(R Z1186 u56 56),(R Z4147 u114 114),(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1812,Z2484⟩,⟨⟨(R u7 Z691 7),(R Z3934 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1385,(R u70 Z1946 70),Z2704⟩⟩,⟨⟨⟨Z161,(R (R (R Z3237 u59 59) u61 61) u191 191),Z161,Z161⟩,⟨Z919,Z4018,Z919,Z919⟩,Z1558,(R u106 Z2253 106)⟩,⟨⟨(R u1 Z386 1),Z3446,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1053 u69 69),(R Z4087 u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨Z574,Z3769,Z574,Z574⟩,⟨(R u57 Z1223 57),(R (R Z4163 u56 56) u126 126),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1838,Z2547⟩,⟨⟨(R u71 Z729 71),Z3950,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1423 u90 90) u124 124),(R u7 Z1978 7),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3277,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z948,Z4035,Z948,Z948⟩,Z1578,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R Z468 u90 90),Z3521,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1089 70),Z4105,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2424⟩,⟨⟨Z612,Z3900,Z612,Z612⟩,(R (R Z1294 u58 58) u154 154),Z1866,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z769,Z3968,Z769,Z769⟩,Z1462,Z2042,(R (R Z2805 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2906 u119 119),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z821 65),Z3988,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R u122 (R u106 Z2157 106) 122)⟩,⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,(R Z4057 u90 90),Z992,Z992⟩,Z1622,Z2345⟩,⟨⟨Z513,Z3633,Z513,Z513⟩,⟨(R u7 Z1130 7),Z4135,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1789,Z2467⟩,⟨⟨(R u70 Z661 70),Z3922,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1915 6),Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3182 u61 61) u190 190),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z895 u90 90) u114 114),Z4006,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1540,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3390,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1028 u5 5),(R Z4074 u124 124),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1639,Z2386⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3697,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1193,(R (R Z4151 u114 114) u126 126),Z1193,Z1193⟩,(R (R Z1823 u44 44) u164 164),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z700 7),Z3938,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,(R u70 Z1951 70),Z2712⟩⟩,⟨⟨⟨Z187,(R (R Z3260 u123 123) u125 125),Z187,Z187⟩,⟨Z925,Z4023,Z925,Z925⟩,Z1563,(R u106 Z2260 106)⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4092,Z1057,Z1057⟩,Z1693,Z2410⟩,⟨⟨Z578,Z3818,Z578,Z578⟩,⟨(R u57 Z1231 57),(R Z4167 u126 126),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1843,Z2560⟩,⟨⟨Z739,Z3954,Z739,Z739⟩,Z1428,(R u71 Z1993 71),Z2760⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3299,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z4040,Z952,Z952⟩,Z1585,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z480,Z3547,Z480,Z480⟩,⟨(R u70 Z1097 70),(R Z4109 u56 56),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2430⟩,⟨⟨Z619,Z3904,Z619,Z619⟩,Z1328,(R Z1876 u5 5),Z2630⟩,⟨⟨Z777,(R Z3972 u56 56),Z777,Z777⟩,(R Z1478 u125 125),Z2049,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2910 u119 119),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3992,Z845,Z845⟩,Z1509,(R u122 (R u106 Z2162 106) 122)⟩,⟨⟨(R u71 Z309 71),Z3359,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,(R (R Z4061 u90 90) u126 126),Z998,Z998⟩,Z1626,(R u106 Z2356 106)⟩,⟨⟨Z522,Z3642,Z522,Z522⟩,⟨(R u71 Z1148 71),Z4139,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1797,Z2471⟩,⟨⟨(R u70 Z670 70),(R Z3926 u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1376,(R u6 Z1923 6),Z2683⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3219,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,(R Z4010 u124 124),Z900,Z900⟩,Z1545,Z2214⟩,⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z4078,Z1035,Z1035⟩,(R u1 Z1649 1),Z2390⟩,⟨⟨Z555,Z3742,Z555,Z555⟩,⟨Z1200,(R Z4155 u124 124),Z1200,Z1200⟩,Z1828,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z706 7),Z3942,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,(R u7 Z1965 7),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3264,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z4027,Z931,Z931⟩,Z1567,(R Z2274 u124 124)⟩,⟨⟨Z433,Z3491,Z433,Z433⟩,⟨(R u6 Z1067 6),Z4096,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1715 u42 42),Z2414⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,Z1237,Z1849,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z751,Z3960,Z751,Z751⟩,(R Z1449 u157 157),(R Z2005 u119 119),Z2771⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3312 u124 124) u126 126),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,(R Z4044 u56 56),Z963,Z963⟩,Z1590,Z2317⟩,⟨⟨Z490,Z3582,Z490,Z490⟩,⟨(R u70 Z1103 70),Z4123,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1768,Z2434⟩,⟨⟨(R Z628 u69 69),(R Z3908 u90 90),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1339,Z1884,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z786,(R Z3976 u126 126),Z786,Z786⟩,Z1482,Z2061,(R Z2828 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2897,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z795 1),Z3981,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R u57 Z2080 57)⟩,⟨⟨(R u7 Z292 7),Z3319,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z979,(R Z4049 u90 90),Z979,Z979⟩,(R Z1612 u160 160),Z2329⟩,⟨⟨Z501,Z3606,Z501,Z501⟩,⟨(R u7 Z1118 7),(R Z4128 u56 56),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,(R (R Z2456 u44 44) u176 176)⟩,⟨⟨(R u6 Z642 6),Z3913,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1348 u59 59) u155 155),Z1895,Z2650⟩⟩,⟨⟨⟨Z35,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z35,Z35⟩,⟨Z858,Z3999,Z858,Z858⟩,(R (R Z1532 u90 90) u126 126),Z2183⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3378,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z4067,Z1003,Z1003⟩,Z1632,(R u106 Z2366 106)⟩,⟨⟨Z528,Z3663,Z528,Z528⟩,⟨Z1164,(R Z4144 u124 124),Z1164,Z1164⟩,Z1805,Z2480⟩,⟨⟨Z682,(R Z3931 u56 56),Z682,Z682⟩,Z1381,(R u70 Z1940 70),(R (R Z2699 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3233 u59 59) u61 61) u191 191),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z4015,Z911,Z911⟩,Z1552,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z382 1),Z3441,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,Z4084,Z1045,Z1045⟩,(R u1 Z1658 1),Z2396⟩,⟨⟨Z564,Z3750,Z564,Z564⟩,⟨Z1212,(R Z4160 u126 126),Z1212,Z1212⟩,Z1833,Z2511⟩,⟨⟨(R u71 Z723 71),(R Z3947 u90 90),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1407,(R u7 Z1974 7),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3271,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z942,(R Z4032 u90 90),Z942,Z942⟩,Z1573,Z2281⟩,⟨⟨(R u106 Z451 106),Z3505,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u6 Z1076 6),Z4101,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u106 Z1730 106),Z2420⟩,⟨⟨Z607,Z3896,Z607,Z607⟩,(R (R Z1291 u58 58) u154 154),Z1858,Z2610⟩,⟨⟨Z761,(R Z3965 u114 114),Z761,Z761⟩,(R (R Z1454 u61 61) u157 157),(R Z2034 u56 56),(R (R Z2800 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2902,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z804 1),Z3985,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,(R u106 Z2154 106)⟩,⟨⟨(R u7 Z296 7),Z3325,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z984,(R Z4054 u90 90),Z984,Z984⟩,Z1619,Z2337⟩,⟨⟨Z507,Z3611,Z507,Z507⟩,⟨(R u7 Z1126 7),Z4132,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1783,(R (R Z2461 u44 44) u176 176)⟩,⟨⟨(R u6 Z650 6),Z3919,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1365,Z1905,Z2657⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3179 u58 58) u61 61) u190 190),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z868,Z4003,Z868,Z868⟩,Z1537,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z4071,Z1022,Z1022⟩,Z1636,Z2383⟩,⟨⟨Z538,Z3689,Z538,Z538⟩,⟨(R Z1187 u56 56),(R Z4148 u114 114),(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R (R Z1820 u44 44) u164 164),Z2485⟩,⟨⟨(R u7 Z694 7),(R Z3935 u126 126),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1386,(R u70 Z1947 70),Z2706⟩⟩,⟨⟨⟨Z162,Z3247,Z162,Z162⟩,⟨Z921,Z4019,Z921,Z921⟩,Z1560,Z2254⟩,⟨⟨(R Z391 u137 137),Z3469,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1054 u69 69),(R Z4088 u126 126),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),Z2404⟩,⟨⟨Z575,Z3811,Z575,Z575⟩,⟨(R u57 Z1225 57),(R Z4164 u56 56),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1839,Z2548⟩,⟨⟨(R u71 Z730 71),Z3951,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1424 u90 90) u124 124),(R Z1979 u167 167),Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3280,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z949,Z4036,Z949,Z949⟩,Z1579,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨(R u70 Z1091 70),(R Z4106 u114 114),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,Z2425⟩,⟨⟨Z613,Z3901,Z613,Z613⟩,(R (R Z1295 u58 58) u154 154),Z1869,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z771,Z3969,Z771,Z771⟩,Z1468,Z2043,Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2907 u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z824 65),Z3989,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R u122 (R u106 Z2159 106) 122)⟩,⟨⟨(R u71 Z302 71),Z3352,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z993,(R Z4058 u90 90),Z993,Z993⟩,Z1623,(R Z2351 u42 42)⟩,⟨⟨Z516,Z3635,Z516,Z516⟩,⟨(R u71 Z1139 71),(R Z4136 u56 56),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1794,Z2468⟩,⟨⟨(R u70 Z664 70),Z3923,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),(R u6 Z1918 6),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z896 u90 90) u114 114),(R Z4007 u56 56),(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1541,Z2201⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3412,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1031,(R Z4075 u126 126),Z1031,Z1031⟩,Z1640,Z2387⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3701,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1194,(R Z4152 u114 114),Z1194,Z1194⟩,(R (R Z1824 u44 44) u164 164),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z701 7),Z3939,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1390,Z1952,Z2713⟩⟩,⟨⟨⟨Z188,(R (R Z3261 u119 119) u125 125),Z188,Z188⟩,⟨Z926,Z4024,Z926,Z926⟩,Z1564,(R u106 Z2262 106)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3473,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1060 6),Z4093,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1696,Z2411⟩,⟨⟨Z579,Z3820,Z579,Z579⟩,(R u57 Z1232 57),Z1846,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z745,Z3955,Z745,Z745⟩,Z1430,(R u71 Z1997 71),Z2761⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3300,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z954,(R Z4041 u114 114),Z954,Z954⟩,Z1586,Z2304⟩,⟨⟨Z481,Z3548,Z481,Z481⟩,⟨(R u70 Z1099 70),(R Z4110 u124 124),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1758,Z2431⟩,⟨⟨Z622,Z3905,Z622,Z622⟩,Z1333,Z1880,(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z778,(R Z3973 u124 124),Z778,Z778⟩,(R (R Z1479 u89 89) u125 125),Z2051,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z847,Z3995,Z847,Z847⟩,Z1510,(R u122 (R u106 Z2163 106) 122)⟩,⟨⟨(R u71 Z310 71),Z3372,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,(R Z4062 u90 90),Z999,Z999⟩,Z1627,Z2357⟩,⟨⟨Z524,Z3644,Z524,Z524⟩,⟨(R u71 Z1150 71),(R Z4140 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1798,Z2472⟩,⟨⟨(R u70 Z673 70),Z3927,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1377,(R u6 Z1924 6),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3220,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,(R Z4011 u126 126),Z902,Z902⟩,Z1546,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u1 Z373 1),Z3422,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z4080,Z1037,Z1037⟩,(R u1 Z1650 1),Z2392⟩,⟨⟨Z556,Z3743,Z556,Z556⟩,⟨Z1202,(R Z4156 u126 126),Z1202,Z1202⟩,Z1829,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z714 71),Z3943,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,(R u7 Z1967 7),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3265,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,(R Z4028 u56 56),Z933,Z933⟩,Z1569,Z2276⟩,⟨⟨(R Z443 u42 42),Z3495,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u6 Z1069 6),Z4097,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1718 u42 42),Z2415⟩,⟨⟨Z599,Z3825,Z599,Z599⟩,Z1274,Z1850,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z752,Z3961,Z752,Z752⟩,(R (R Z1450 u61 61) u157 157),Z2011,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3313 u124 124) u126 126),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z973 u148 148),(R Z4045 u124 124),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1593,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z493,Z3585,Z493,Z493⟩,⟨Z1105,Z4124,Z1105,Z1105⟩,Z1769,Z2435⟩,⟨⟨Z633,Z3909,Z633,Z633⟩,(R (R Z1344 u59 59) u155 155),Z1886,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z787,Z3977,Z787,Z787⟩,Z1485,Z2062,(R Z2829 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2899,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z798 1),Z3982,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R u57 Z2081 57)⟩,⟨⟨(R u7 Z293 7),Z3320,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z981,(R Z4050 u90 90),Z981,Z981⟩,(R Z1613 u160 160),Z2331⟩,⟨⟨Z503,Z3608,Z503,Z503⟩,⟨(R u7 Z1120 7),(R Z4129 u124 124),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1777,(R (R Z2458 u44 44) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3914,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1353,(R Z1900 u69 69),Z2651⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3172,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z4000,Z860,Z860⟩,(R (R Z1533 u90 90) u126 126),Z2185⟩,⟨⟨Z315,Z3380,Z315,Z315⟩,⟨Z1004,Z4068,Z1004,Z1004⟩,Z1633,(R u106 Z2368 106)⟩,⟨⟨Z529,Z3666,Z529,Z529⟩,⟨Z1168,(R Z4145 u126 126),Z1168,Z1168⟩,Z1806,Z2482⟩,⟨⟨Z686,(R Z3932 u56 56),Z686,Z686⟩,Z1382,(R u70 Z1941 70),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3234 u59 59) u61 61) u191 191),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,(R Z4016 u90 90),Z913,Z913⟩,Z1553,(R u106 Z2250 106)⟩,⟨⟨(R u1 Z383 1),Z3443,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,Z4085,Z1048,Z1048⟩,(R u1 Z1659 1),Z2398⟩,⟨⟨Z569,Z3756,Z569,Z569⟩,⟨Z1213,Z4161,Z1213,Z1213⟩,Z1834,Z2542⟩,⟨⟨(R u71 Z726 71),(R Z3948 u90 90),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1409,(R u7 Z1976 7),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3274,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z945,Z4033,Z945,Z945⟩,Z1575,Z2283⟩,⟨⟨(R u106 Z454 106),Z3517,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u6 Z1077 6),Z4103,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1742 u114 114),Z2421⟩,⟨⟨Z609,Z3897,Z609,Z609⟩,(R (R Z1292 u58 58) u154 154),Z1860,Z2613⟩,⟨⟨Z763,(R Z3966 u114 114),Z763,Z763⟩,Z1456,(R Z2035 u56 56),(R (R Z2801 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z806 1),Z3986,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,(R u122 (R u106 Z2155 106) 122)⟩,⟨⟨(R u7 Z297 7),Z3327,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z986,(R Z4055 u90 90),Z986,Z986⟩,Z1620,Z2339⟩,⟨⟨Z510,Z3613,Z510,Z510⟩,⟨(R u7 Z1127 7),(R Z4133 u114 114),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,Z2464⟩,⟨⟨(R u6 Z651 6),Z3920,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1912 6),Z2661⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3180 u58 58) u61 61) u190 190),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z870,Z4004,Z870,Z870⟩,Z1538,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3386,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z4072,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1637,Z2384⟩,⟨⟨Z544,Z3690,Z544,Z544⟩,⟨Z1190,(R (R Z4149 u56 56) u114 114),Z1190,Z1190⟩,(R (R Z1821 u44 44) u164 164),Z2486⟩,⟨⟨(R u7 Z695 7),(R Z3936 u126 126),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1387,(R u70 Z1949 70),Z2707⟩⟩,⟨⟨⟨Z163,(R (R (R Z3258 u119 119) u123 123) u125 125),Z163,Z163⟩,⟨Z923,Z4020,Z923,Z923⟩,Z1561,Z2256⟩,⟨⟨(R u65 Z396 65),Z3470,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),Z4089,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1679 65),Z2406⟩,⟨⟨Z576,Z3816,Z576,Z576⟩,⟨(R u57 Z1226 57),(R (R Z4165 u124 124) u126 126),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1841,Z2551⟩,⟨⟨(R u71 Z732 71),Z3952,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1425 u90 90) u124 124),(R u71 Z1988 71),Z2758⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3283,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,Z4038,Z950,Z950⟩,Z1581,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z477,Z3545,Z477,Z477⟩,⟨(R u70 Z1093 70),Z4107,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,Z2427⟩,⟨⟨Z616,Z3902,Z616,Z616⟩,Z1322,(R Z1874 u5 5),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z772,Z3970,Z772,Z772⟩,(R (R Z1476 u89 89) u125 125),Z2045,Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2908 u119 119),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3990,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,(R u122 (R u106 Z2160 106) 122)⟩,⟨⟨(R u71 Z303 71),Z3353,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,(R (R Z4059 u56 56) u90 90),Z994,Z994⟩,Z1624,(R Z2354 u42 42)⟩,⟨⟨Z519,Z3637,Z519,Z519⟩,⟨(R u71 Z1142 71),(R Z4137 u124 124),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1795,Z2469⟩,⟨⟨(R u70 Z667 70),Z3924,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1374 u89 89) u123 123),(R u6 Z1920 6),Z2679⟩⟩,⟨⟨⟨Z88,(R (R Z3184 u58 58) u190 190),Z88,Z88⟩,⟨(R (R Z897 u90 90) u114 114),(R Z4008 u56 56),(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1543,Z2203⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3413,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z4076,Z1032,Z1032⟩,(R u1 Z1644 1),Z2388⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3703,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1196,Z4153,Z1196,Z1196⟩,(R (R Z1825 u44 44) u164 164),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z703 7),Z3940,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,Z1958,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z189,(R (R Z3262 u119 119) u123 123),Z189,Z189⟩,⟨Z928,(R Z4025 u114 114),Z928,Z928⟩,Z1565,(R u106 Z2264 106)⟩,⟨⟨Z421,Z3488,Z421,Z421⟩,⟨(R u6 Z1063 6),Z4094,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1699,Z2412⟩,⟨⟨Z580,Z3821,Z580,Z580⟩,(R u57 Z1234 57),Z1847,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z746,Z3956,Z746,Z746⟩,Z1431,(R u71 Z1999 71),Z2762⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3310,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z957,Z4042,Z957,Z957⟩,Z1587,Z2306⟩,⟨⟨Z484,Z3550,Z484,Z484⟩,⟨(R u70 Z1100 70),(R Z4111 u126 126),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1760,Z2432⟩,⟨⟨Z625,Z3906,Z625,Z625⟩,Z1334,Z1881,(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z781,(R Z3974 u124 124),Z781,Z781⟩,(R (R Z1480 u89 89) u125 125),Z2054,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2926 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z849,Z3996,Z849,Z849⟩,(R Z1528 u90 90),(R u106 (R Z2165 u105 105) 106)⟩,⟨⟨(R u71 Z311 71),Z3373,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4063,Z1000,Z1000⟩,Z1628,Z2359⟩,⟨⟨Z525,Z3645,Z525,Z525⟩,⟨(R u71 Z1153 71),Z4141,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,Z2475⟩,⟨⟨(R u70 Z674 70),Z3928,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1378,(R u6 Z1925 6),(R (R Z2694 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3221,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,(R Z4012 u126 126),Z903,Z903⟩,Z1547,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3424,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z4081,Z1039,Z1039⟩,(R u1 Z1653 1),Z2393⟩,⟨⟨Z558,Z3745,Z558,Z558⟩,⟨Z1204,Z4157,Z1204,Z1204⟩,Z1830,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z717 71),Z3944,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R u7 Z1968 7),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3267,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,(R Z4029 u124 124),Z935,Z935⟩,Z1570,Z2277⟩,⟨⟨(R Z446 u42 42),Z3498,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨(R u6 Z1071 6),(R Z4098 u56 56),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1719 u42 42),Z2416⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1277,Z1851,Z2594⟩,⟨⟨Z755,Z3962,Z755,Z755⟩,(R (R Z1451 u61 61) u157 157),Z2013,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3316 u124 124) u126 126),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z975 u148 148),(R Z4046 u126 126),(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1608 u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z495,Z3598,Z495,Z495⟩,⟨Z1110,(R Z4125 u114 114),Z1110,Z1110⟩,Z1772,Z2437⟩,⟨⟨(R u6 Z635 6),Z3910,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1345 u59 59) u155 155),Z1889,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨Z789,Z3978,Z789,Z789⟩,Z1486,Z2063,(R Z2830 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2900,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z800 1),(R Z3983 u90 90),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1492,(R u57 Z2083 57)⟩,⟨⟨(R u7 Z294 7),Z3321,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z982,(R Z4051 u90 90),Z982,Z982⟩,Z1615,Z2332⟩,⟨⟨Z504,Z3609,Z504,Z504⟩,⟨(R u7 Z1122 7),(R Z4130 u126 126),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1778,(R Z2459 u176 176)⟩,⟨⟨(R u6 Z647 6),Z3915,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1354,(R Z1901 u69 69),Z2655⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3173,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,(R Z4001 u114 114),Z863,Z863⟩,Z1534,Z2188⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1005,Z4069,Z1005,Z1005⟩,Z1634,(R Z2379 u126 126)⟩,⟨⟨Z532,Z3668,Z532,Z532⟩,⟨Z1174,Z4146,Z1174,Z1174⟩,Z1811,Z2483⟩,⟨⟨(R u7 Z688 7),(R Z3933 u124 124),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1384,(R u70 Z1944 70),Z2703⟩⟩,⟨⟨⟨Z141,(R (R Z3236 u59 59) u191 191),Z141,Z141⟩,⟨Z916,Z4017,Z916,Z916⟩,Z1555,(R u106 Z2251 106)⟩,⟨⟨(R u1 Z385 1),Z3445,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1051 u69 69),(R Z4086 u56 56),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1661 u161 161),Z2399⟩,⟨⟨Z571,Z3757,Z571,Z571⟩,⟨(R u57 Z1220 57),(R (R Z4162 u56 56) u124 124),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1837,Z2545⟩,⟨⟨(R u71 Z727 71),Z3949,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,(R u7 Z1977 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3276,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z4034,Z947,Z947⟩,Z1576,Z2289⟩,⟨⟨(R u106 Z460 106),Z3519,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1086 70),Z4104,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2422⟩,⟨⟨Z610,Z3898,Z610,Z610⟩,(R (R Z1293 u58 58) u154 154),Z1863,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z768,Z3967,Z768,Z768⟩,Z1457,Z2038,(R (R Z2804 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2905,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z814 u145 145),Z3987,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1497,(R u106 Z2156 106)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,(R (R Z4056 u90 90) u114 114),Z987,Z987⟩,Z1621,Z2343⟩,⟨⟨Z512,Z3632,Z512,Z512⟩,⟨(R u7 Z1129 7),Z4134,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1786,Z2466⟩,⟨⟨(R u6 Z653 6),Z3921,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1914 6),Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3181 u58 58) u61 61) u190 190),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z4005,Z872,Z872⟩,Z1539,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3388,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),(R Z4073 u56 56),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1638,Z2385⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3696,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1191,(R (R Z4150 u114 114) u124 124),Z1191,Z1191⟩,(R Z1822 u164 164),Z2487⟩,⟨⟨(R u7 Z697 7),Z3937,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1388,(R u70 Z1950 70),Z2710⟩⟩,⟨⟨⟨Z164,(R (R (R Z3259 u119 119) u123 123) u125 125),Z164,Z164⟩,⟨Z924,Z4022,Z924,Z924⟩,Z1562,Z2258⟩,⟨⟨(R u65 Z399 65),Z3471,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z4090,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2409⟩,⟨⟨Z577,Z3817,Z577,Z577⟩,⟨(R u57 Z1229 57),(R Z4166 u124 124),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1842,Z2554⟩,⟨⟨Z735,Z3953,Z735,Z735⟩,(R (R Z1427 u90 90) u124 124),(R u71 Z1991 71),Z2759⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3298,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z4039,Z951,Z951⟩,Z1584,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z478,Z3546,Z478,Z478⟩,⟨(R u70 Z1095 70),Z4108,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,Z2429⟩,⟨⟨Z618,Z3903,Z618,Z618⟩,Z1327,(R Z1875 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z775,(R Z3971 u56 56),Z775,Z775⟩,(R (R Z1477 u89 89) u125 125),Z2048,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2909 u119 119),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3991,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1505,(R u106 Z2161 106)⟩,⟨⟨(R u71 Z308 71),Z3355,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,(R (R Z4060 u90 90) u124 124),Z995,Z995⟩,Z1625,(R Z2355 u42 42)⟩,⟨⟨Z521,Z3641,Z521,Z521⟩,⟨(R u71 Z1144 71),(R Z4138 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1796,Z2470⟩,⟨⟨(R u70 Z668 70),(R Z3925 u114 114),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,(R u6 Z1921 6),Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3211,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,(R Z4009 u124 124),Z898,Z898⟩,Z1544,Z2205⟩,⟨⟨Z368,Z3415,Z368,Z368⟩,⟨Z1034,Z4077,Z1034,Z1034⟩,(R u1 Z1647 1),Z2389⟩,⟨⟨Z554,Z3706,Z554,Z554⟩,⟨Z1198,(R Z4154 u56 56),Z1198,Z1198⟩,Z1826,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z704 7),Z3941,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,(R u7 Z1962 7),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z190,(R (R (R Z3263 u119 119) u123 123) u125 125),Z190,Z190⟩,⟨Z929,Z4026,Z929,Z929⟩,Z1566,Z2267⟩,⟨⟨Z424,Z3489,Z424,Z424⟩,⟨(R u6 Z1065 6),(R Z4095 u114 114),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1705,Z2413⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,(R u57 Z1235 57),Z1848,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z749,Z3959,Z749,Z749⟩,Z1434,(R u71 Z2002 71),Z2770⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3311 u124 124) u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z958,Z4043,Z958,Z958⟩,Z1589,Z2311⟩,⟨⟨Z486,Z3560,Z486,Z486⟩,⟨(R u70 Z1102 70),Z4112,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1763,Z2433⟩,⟨⟨(R Z627 u69 69),(R Z3907 u90 90),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1336,Z1883,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z784,(R Z3975 u126 126),Z784,Z784⟩,Z1481,Z2059,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2927 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3997,Z854,Z854⟩,(R (R Z1529 u90 90) u126 126),Z2170⟩,⟨⟨(R u71 Z312 71),Z3375,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z4064,Z1001,Z1001⟩,Z1629,(R u106 Z2360 106)⟩,⟨⟨Z526,Z3651,Z526,Z526⟩,⟨(R Z1158 u119 119),Z4142,(R Z1158 u119 119),(R Z1158 u119 119)⟩,Z1800,Z2476⟩,⟨⟨(R u70 Z676 70),Z3929,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1379,(R u70 Z1935 70),(R (R Z2695 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z4013,Z905,Z905⟩,Z1549,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z377 1),Z3425,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z4082,Z1041,Z1041⟩,(R u1 Z1655 1),Z2394⟩,⟨⟨Z559,Z3746,Z559,Z559⟩,⟨Z1207,(R Z4158 u56 56),Z1207,Z1207⟩,Z1831,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z720 71),Z3945,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1400,(R u7 Z1971 7),Z2736⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3268,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,(R Z4030 u126 126),Z937,Z937⟩,Z1571,Z2278⟩,⟨⟨(R Z447 u42 42),Z3500,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u6 Z1073 6),(R Z4099 u124 124),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u106 Z1721 106),Z2418⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1280,Z1852,Z2598⟩,⟨⟨Z758,Z3963,Z758,Z758⟩,(R (R Z1452 u61 61) u157 157),Z2016,Z2782⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3317,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z976 u148 148),Z4047,(R Z976 u148 148),(R Z976 u148 148)⟩,(R Z1609 u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z496,Z3602,Z496,Z496⟩,⟨(R u7 Z1113 7),Z4126,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1773,Z2439⟩,⟨⟨(R u6 Z638 6),Z3911,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1346 u59 59) u155 155),Z1890,Z2647⟩,⟨⟨Z790,Z3979,Z790,Z790⟩,Z1487,(R u57 Z2076 57),(R Z2831 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
