import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2476860 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 110016824868412175078228012) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 3440961) (lf 55528894275619) (lf 55528894275619)) (node (lf 105016045559979) (lf 139650057355316) (lf 105016045559979) (lf 105016045559979)) (lf 62127843434569)) (node (node (lf 385055) (lf 62129722499121) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 3391851) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691405495) (lf 128658296356966) (lf 106115691405495) (lf 106115691405495)) (lf 121510733373595)) (node (node (lf 100615582834835) (lf 140203773386943) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040468655) (lf 12885991488) (lf 16040468655) (lf 16040468655)) (lf 97926090784102505085681668) (lf 7181492323)) (node (node (lf 12684861595) (lf 3490077) (lf 12684861595) (lf 12684861595)) (node (lf 11437233557518980268054) (lf 12483436602) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 12175256455500821782594) (lf 108807751488355205353373736))) (node (node (node (lf 1597603) (lf 9298226494919463764140) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 3195211) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860077) (lf 119859250413626) (lf 68723570860077) (lf 68723570860077)) (lf 6107586579)) (node (node (lf 270353) (lf 16175145169) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 3457393) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7084410014100092207262) (lf 6241820749)) (node (node (lf 84122774184073) (lf 139654621692096) (lf 84122774184073) (lf 84122774184073)) (node (lf 91880723694654925561987088) (lf 16644087928) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1630279) (lf 13134550210374361710628)) (node (node (lf 6375596059) (lf 3211559) (lf 6375596059) (lf 6375596059)) (node (lf 35737953558553) (lf 16107315312) (lf 35737953558553) (lf 35737953558553)) (lf 5436448843) (lf 136905372803241))) (node (node (node (lf 1237127) (lf 69826438324271) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 3391829) (lf 100616656707747) (lf 100616656707747)) (node (lf 103916399665309) (lf 138551351017536) (lf 103916399665309) (lf 103916399665309)) (lf 120960574849172)) (node (node (lf 82814444134824463330082835) (lf 1745077) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009387) (lf 3187075) (lf 4094009387) (lf 4094009387)) (lf 11806208975238511067168) (lf 1135028616360984732)) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421747) (lf 12483354682) (lf 3691421747) (lf 3691421747)) (lf 8486430125394151096454) (lf 13208364209916567371814)) (node (node (lf 2214846493) (lf 3211569) (lf 2214846493) (lf 2214846493)) (node (lf 101717107974313) (lf 126454038577176) (lf 101717107974313) (lf 101717107974313)) (lf 14832771277) (lf 13355938164705535475754))) (node (node (node (lf 630829) (lf 131407411994831) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 3195235) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956091) (lf 136353669906516) (lf 69823350956091) (lf 69823350956091)) (lf 8120770585)) (node (node (lf 99516071190675) (lf 2072813) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 1089543) (lf 15906349229) (lf 15906349229)) (lf 5033746499) (lf 1144036915530023070)) (node (node (lf 981871590655615122) (lf 3326223) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 16107233392) (lf 33538930286629) (lf 33538930286629)) (lf 114912455598217) (lf 66528037642343)) (node (node (lf 2617548835) (lf 3359035) (lf 2617548835) (lf 2617548835)) (node (lf 136902151184553) (lf 131952670539816) (lf 136902151184553) (lf 136902151184553)) (lf 7449862223) (lf 68727060930667)))) (node (node (node (node (lf 286739) (lf 132507057873069) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 3490115) (lf 55528894341157) (lf 55528894341157)) (node (lf 104466222637226) (lf 116560447045686) (lf 104466222637226) (lf 104466222637226)) (lf 7583965257)) (node (node (lf 1302673) (lf 111225344864161882050265136) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 3178861) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115691372719) (lf 139653412798566) (lf 106115691372719) (lf 106115691372719)) (lf 122060556427418)) (node (node (lf 12282175639) (lf 17114833089) (lf 12282175639) (lf 12282175639)) (node (lf 12819226791) (lf 14228168788) (lf 12819226791) (lf 12819226791)) (lf 117111478853827) (lf 7181459491)) (node (node (lf 14832378013) (lf 3277089) (lf 14832378013) (lf 14832378013)) (node (lf 105015642742935) (lf 13422960712) (lf 105015642742935) (lf 105015642742935)) (lf 120410282221763) (lf 128108608659625))) (node (node (node (lf 172037) (lf 69826572574827) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 3440973) (lf 1368103) (lf 1368103)) (node (lf 68723839311925) (lf 131953878499386) (lf 68723839311925) (lf 68723839311925)) (lf 5704933397)) (node (node (lf 1319057) (lf 811059) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 3424627) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588483047582) (lf 8389369885)) (node (node (lf 88520954912905) (lf 3195139) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783085) (lf 17046741118) (lf 106114751783085) (lf 106114751783085)) (lf 12027628456416746422278) (lf 130307766132933)) (node (node (lf 10805829787) (lf 3375401) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542185) (lf 16912621692) (lf 35737953542185) (lf 35737953542185)) (lf 5436448837) (lf 9150666052579048063144))) (node (node (node (lf 40134926082057) (lf 110621361578709332567638062) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 3211609) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557138605) (lf 125357748158536) (lf 106115557138605) (lf 106115557138605)) (lf 1622166)) (node (node (lf 84672462880915) (lf 206716307046456) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315267629) (lf 3416479) (lf 7315267629) (lf 7315267629)) (lf 12953575601) (lf 6376087583)) (node (node (lf 10404369013426501148690) (lf 3293449) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3959873587) (lf 13422878792) (lf 3959873587) (lf 3959873587)) (lf 7047028807) (lf 131407277777095)) (node (node (lf 35736342732825) (lf 3375413) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719513) (lf 138548666662936) (lf 106115288719513) (lf 106115288719513)) (lf 15906611405) (lf 131407546245323))) (node (node (node (lf 1679505) (lf 140203773452495) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 3391845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823350956079) (lf 126458467762266) (lf 69823350956079) (lf 69823350956079)) (lf 52233044189259)) (node (node (lf 99516339658901) (lf 16980484285) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 1187973) (lf 3288719399) (lf 3288719399)) (lf 97322144410151951708749891) (lf 778321)) (node (node (lf 1946378261) (lf 3178773) (lf 1946378261) (lf 1946378261)) (node (lf 11363464594523139899412) (lf 16912539772) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8560226109437932765320) (lf 66527500754985)) (node (node (lf 2886000675) (lf 3522875) (lf 2886000675) (lf 2886000675)) (node (lf 9150449853405433594008) (lf 100067638165556) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14966989007) (lf 59930565189677)))) (node (node (node (node (lf 1204357) (lf 139104127639757) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 3293509) (lf 99517145063587) (lf 99517145063587)) (node (lf 104466155389082) (lf 128655075131446) (lf 104466155389082) (lf 104466155389082)) (lf 132505178579145)) (node (node (lf 1433735) (lf 132507192107241) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 3162479) (lf 1400875) (lf 1400875)) (node (lf 140200686117023) (lf 139653681234026) (lf 140200686117023) (lf 140200686117023)) (lf 6241869909)) (node (node (lf 12282224791) (lf 16980582641) (lf 12282224791) (lf 12282224791)) (node (lf 1450033) (lf 15301910628) (lf 1450033) (lf 1450033)) (lf 117111747322053) (lf 57731139264549)) (node (node (lf 8117414157133615939732) (lf 3424547) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552431766) (lf 14630920282) (lf 855785096552431766) (lf 855785096552431766)) (lf 129206509461699) (lf 136904835915977))) (node (node (node (lf 1220741) (lf 62129856897103) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 3178833) (lf 56628003282983) (lf 56628003282983)) (node (lf 68723570810909) (lf 109964048269376) (lf 68723570810909) (lf 68723570810909)) (lf 6241820693)) (node (node (lf 1543675923) (lf 2040037) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 3252619) (lf 129205167055019) (lf 129205167055019)) (lf 35738356260897) (lf 139103053766869)) (node (node (lf 828746454143238280) (lf 3293443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106114751766697) (lf 10201653272) (lf 106114751766697) (lf 106114751766697)) (lf 127007083520195) (lf 130307497435301)) (node (node (lf 10671579287) (lf 3522857) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 98966247473176) (lf 66524279119913) (lf 66524279119913)) (lf 7315497029) (lf 1925227))) (node (node (node (lf 7379382255801213173892) (lf 132507192090831) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 3440987) (lf 127005875364007) (lf 127005875364007)) (node (lf 9298023808194401697964) (lf 136352864600136) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 991317)) (node (node (lf 46731190509587) (lf 2072701) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 3539325) (lf 11879686315) (lf 11879686315)) (lf 12953559201) (lf 69825364451359)) (node (node (lf 102814874558611) (lf 3260685) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840787) (lf 14630838362) (lf 3959840787) (lf 3959840787)) (lf 7047028745) (lf 1071984270166769830)) (node (node (lf 87045020344130017658339344) (lf 3522869) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614297241) (lf 102265856147496) (lf 136901614297241) (lf 136901614297241)) (lf 5436465223) (lf 130857723322570))) (node (node (node (lf 1417373) (lf 8855513644349823500462) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582280) (lf 3539301) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823216705591) (lf 138553095848026) (lf 69823216705591) (lf 69823216705591)) (lf 12765570287955625001034)) (node (node (lf 7822230220957683957892) (lf 210015244632126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 11275378728) (lf 4228243499) (lf 4228243499)) (lf 111063963566275) (lf 761889)) (node (node (lf 4093911069) (lf 3211543) (lf 4093911069) (lf 4093911069)) (node (lf 12685058197) (lf 10201735192) (lf 12685058197) (lf 12685058197)) (lf 1663051) (lf 62129454227497)) (node (node (lf 87650737709102135901454371) (lf 3162431) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064487963) (lf 116560312827956) (lf 33539064487963) (lf 33539064487963)) (lf 16040714443) (lf 62129722662989)))) (node (node (node (node (lf 1335431) (lf 132507057823917) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 3227975) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311931) (lf 139650191573046) (lf 68723839311931) (lf 68723839311931)) (lf 6107603027)) (node (node (lf 1695919) (lf 16175194321) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 3342703) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200551866543) (lf 138555109113976) (lf 140200551866543) (lf 140200551866543)) (lf 51133398294605)) (node (node (lf 2214797335) (lf 139654890193136) (lf 2214797335) (lf 2214797335)) (node (lf 35737416605737) (lf 15704563818) (lf 35737416605737) (lf 35737416605737)) (lf 8412634141899923931268) (lf 59930430971941)) (node (node (lf 4228128799) (lf 3227941) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813353) (lf 15436226662) (lf 31339772813353) (lf 31339772813353)) (lf 1053955576194228418) (lf 132506789388457))) (node (node (node (lf 188423) (lf 69826438324327) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 3227987) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557187757) (lf 126456722931776) (lf 106115557187757) (lf 106115557187757)) (lf 14832804037)) (node (node (lf 1812127763) (lf 2072789) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 3449251) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 96716463925156082222497824) (lf 1135028616763703500)) (node (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (node (lf 7084346957107568115856) (lf 12080701492) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13893165251) (lf 57731273482279)) (node (node (lf 14966579351) (lf 3260715) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023577) (lf 109961363914776) (lf 66524816023577) (lf 66524816023577)) (lf 13758980293) (lf 61030076801099))) (node (node (node (lf 630801) (lf 132507192058031) (lf 630801) (lf 630801)) (node (lf 8486322024707362447494) (lf 3408225) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (lf 8120868889)) (node (node (lf 46732801187861) (lf 208915598639164) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 3441023) (lf 11879686309) (lf 11879686309)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 120407194820755) (lf 3211535) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638579221) (lf 15436144742) (lf 31339638579221) (lf 31339638579221)) (lf 110514274869385) (lf 62129454243941)) (node (node (lf 725166411895472272) (lf 3473719) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 101716973658265) (lf 119858042454056) (lf 101716973658265) (lf 101716973658265)) (lf 6375989323) (lf 129758144315562))) (node (node (node (lf 253969) (lf 62129856946281) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 3457383) (lf 128104447402149) (lf 128104447402149)) (node (lf 69823216672799) (lf 131956697071716) (lf 69823216672799) (lf 69823216672799)) (lf 12765561280206010400794)) (node (node (lf 30238650343447) (lf 1720444884026638398) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 12214902838) (lf 7449600047) (lf 7449600047)) (lf 55531042021443) (lf 6913040483)) (node (node (lf 6241624093) (lf 3195163) (lf 6241624093) (lf 6241624093)) (node (lf 34638441930791) (lf 12080783412) (lf 34638441930791) (lf 34638441930791)) (lf 50033081278531) (lf 66528037642313)) (node (node (lf 93469629776035) (lf 3326271) (lf 93469629776035) (lf 93469629776035)) (node (lf 11584834534455804051482) (lf 128654940913716) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8781650092566125297862) (lf 68726792429645))))) (node (node (node (node (node (lf 155655) (lf 132507057873125) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 3473729) (lf 29140078370853) (lf 29140078370853)) (node (lf 105016045559963) (lf 102266795671606) (lf 105016045559963) (lf 105016045559963)) (lf 7583965263)) (node (node (lf 647199) (lf 62129454063665) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 3441003) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691405487) (lf 131956831289446) (lf 106115691405487) (lf 106115691405487)) (lf 122610245001371)) (node (node (lf 10268893331) (lf 140203706269886) (lf 10268893331) (lf 10268893331)) (node (lf 11745452199) (lf 13422362629) (lf 11745452199) (lf 11745452199)) (lf 97926681079912863791333380) (lf 6913024067)) (node (node (lf 14832345243) (lf 3522845) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579666835849238) (lf 12885426193) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 12175328513094859710530) (lf 132506789404901))) (node (node (node (lf 873787397950718084) (lf 9298240007367613317292) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 3244363) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570860061) (lf 125356808634426) (lf 68723570860061) (lf 68723570860061)) (lf 12470404363979179180050)) (node (node (lf 401425) (lf 16175145137) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 3482023) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751548590) (lf 8389369941)) (node (node (lf 101715094462613) (lf 138555110064320) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494582086001678942224) (lf 16912449541) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56629748359235) (lf 13134568224772871192612)) (node (node (lf 4228112407) (lf 3227943) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023607) (lf 16643981329) (lf 66524816023607) (lf 66524816023607)) (lf 5167996997) (lf 132506789159081))) (node (node (node (lf 1368199) (lf 69826438291535) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 3424597) (lf 127004935774371) (lf 127004935774371)) (node (lf 139100906021045) (lf 139650862661696) (lf 139100906021045) (lf 139100906021045)) (lf 14966907031)) (node (node (lf 10134659219) (lf 1135043460841767092) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 3219847) (lf 7315234859) (lf 7315234859)) (lf 11806208974138999439392) (lf 1826911)) (node (node (lf 50031738707987) (lf 3178761) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 12885426183) (lf 3959857203) (lf 3959857203)) (lf 1646665) (lf 13208337187768711561254)) (node (node (lf 35736342749209) (lf 3244337) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107974297) (lf 128653061865496) (lf 101717107974297) (lf 101717107974297)) (lf 15906513101) (lf 13355938164705535279146))) (node (node (node (lf 9887797121271134814212) (lf 131407411994799) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339370061863) (lf 3309923) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356211759) (lf 138552693194836) (lf 35738356211759) (lf 35738356211759)) (lf 1549304248150851608)) (node (node (lf 117108257235091) (lf 2072797) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 1106053) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570617411) (lf 778333)) (node (node (lf 981886983952629915) (lf 3391763) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782372) (lf 16643981319) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128106595131529) (lf 62129454243913)) (node (node (lf 2885984291) (lf 3391803) (lf 2885984291) (lf 2885984291)) (node (lf 136902151184537) (lf 136350717116456) (lf 136902151184537) (lf 136902151184537)) (lf 100949364644900102929465414) (lf 62129722712109)))) (node (node (node (node (lf 548883) (lf 139104127639781) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 3178821) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 104466222637210) (lf 119858981978166) (lf 104466222637210) (lf 104466222637210)) (lf 101553901283135817486237712)) (node (node (lf 1433745) (lf 13577312605488510795824) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 3195245) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115691372703) (lf 131957099724906) (lf 106115691372703) (lf 106115691372703)) (lf 120960977551514)) (node (node (lf 100615985488019) (lf 17114800369) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452263) (lf 14630469637) (lf 16040452263) (lf 16040452263)) (lf 125907571876035) (lf 106993846205060452603936802)) (node (node (lf 12684861589) (lf 3293473) (lf 12684861589) (lf 12684861589)) (node (lf 104465954168998) (lf 14227767313) (lf 104465954168998) (lf 104465954168998)) (lf 129206375243971) (lf 136905372803303))) (node (node (node (lf 303109) (lf 62129856929871) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 3457357) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723839311917) (lf 136351925076026) (lf 68723839311917) (lf 68723839311917)) (lf 51132995624981)) (node (node (lf 1450129) (lf 679987) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 3473779) (lf 129205167038635) (lf 129205167038635)) (lf 9371806279240076607646) (lf 68725718556749)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 1187847) (lf 106114751783081) (lf 106114751783081)) (lf 12027736542807803314182) (lf 15638241477)) (node (node (lf 10805829783) (lf 3408169) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542169) (lf 17046683665) (lf 35737953542169) (lf 35737953542169)) (lf 6241787981) (lf 9150634525732254580904))) (node (node (node (lf 79791760533807327459983364) (lf 110621361574202983892762670) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 3277145) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557138589) (lf 126457259802696) (lf 106115557138589) (lf 106115557138589)) (lf 14899789974)) (node (node (lf 1220629) (lf 2040041) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 3441021) (lf 4094009381) (lf 4094009381)) (lf 12953575585) (lf 8523604047)) (node (node (lf 87421711769747) (lf 3178765) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691405347) (lf 14227767303) (lf 3691405347) (lf 3691405347)) (lf 44535120437257) (lf 131407143297191)) (node (node (lf 2214830105) (lf 3391797) (lf 2214830105) (lf 2214830105)) (node (lf 136902151184567) (lf 139648178307096) (lf 136902151184567) (lf 136902151184567)) (lf 8707854109071898132676) (lf 131407546245291))) (node (node (node (lf 1286277) (lf 140203773452463) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678582308) (lf 3424613) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823350956063) (lf 128657491050586) (lf 69823350956063) (lf 69823350956063)) (lf 52233044189211)) (node (node (lf 117108525703317) (lf 2089087) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 10200743941) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 778273)) (node (node (lf 4093878299) (lf 3195157) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608667668) (lf 17046683655) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1044945627757707400) (lf 57731273269289)) (node (node (lf 3422871587) (lf 3178813) (lf 3422871587) (lf 3422871587)) (node (lf 9150449853405299277976) (lf 102266661453876) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16040730831) (lf 68726792478797)))) (node (node (node (node (lf 1335429) (lf 139104127639725) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 3342661) (lf 125905424130211) (lf 125905424130211)) (node (lf 1548349) (lf 131953610063926) (lf 1548349) (lf 1548349)) (lf 941365585509941392)) (node (node (lf 1695879) (lf 16175194349) (lf 1695879) (lf 1695879)) (node (lf 32438613270563) (lf 3211631) (lf 32438613270563) (lf 32438613270563)) (node (lf 105015911309487) (lf 136355548954736) (lf 105015911309487) (lf 105015911309487)) (lf 6241869901)) (node (node (lf 6715326495144419672198) (lf 16980582593) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622121) (lf 15435874309) (lf 35737416622121) (lf 35737416622121)) (lf 125907840344261) (lf 59930162520101)) (node (node (lf 1302559) (lf 3522851) (lf 1302559) (lf 1302559)) (node (lf 104465886920854) (lf 15301640209) (lf 104465886920854) (lf 104465886920854)) (lf 129207314800843) (lf 136904835915945))) (node (node (node (lf 1351813) (lf 62129856897071) (lf 1351813) (lf 1351813)) (node (lf 56628540153895) (lf 3211601) (lf 56628540153895) (lf 56628540153895)) (node (lf 95507501207548606221221916) (lf 116561118134336) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5704818709)) (node (node (lf 1812111379) (lf 2040021) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 3375481) (lf 129205167022243) (lf 129205167022243)) (lf 35738356228145) (lf 121510733455517)) (node (node (lf 828750302635278472) (lf 3326211) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030833321) (lf 11274616839) (lf 132503030833321) (lf 132503030833321)) (lf 13893181639) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119897) (lf 100065759117336) (lf 66524279119897) (lf 66524279119897)) (lf 7315628109) (lf 61030211084331))) (node (node (node (lf 7379454313395251101828) (lf 132507192090799) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6715398561535624495238) (lf 3490139) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9298023808194401697948) (lf 138551887888456) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 696345)) (node (node (lf 46732801122323) (lf 68726792364093) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 3359103) (lf 11611234469) (lf 11611234469)) (lf 12953460897) (lf 14967070927)) (node (node (lf 120407060603027) (lf 3293453) (lf 120407060603027) (lf 120407060603027)) (node (lf 92484965266054652776169490) (lf 15301640199) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 99135754491495030974873608) (lf 127558852591782)) (node (node (lf 106113677910173) (lf 3359031) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288703145) (lf 105564391079976) (lf 106115288703145) (lf 106115288703145)) (lf 6376005711) (lf 130857723322538))) (node (node (node (lf 1679517) (lf 9372026984762365821102) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678565896) (lf 3359079) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 69823216705583) (lf 139652607492186) (lf 69823216705583) (lf 69823216705583)) (lf 104575551798932480008470554)) (node (node (lf 7822230220957885309060) (lf 210015244501054) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 12080021509) (lf 7449468971) (lf 7449468971)) (lf 1613893) (lf 6241787937)) (node (node (lf 6241394717) (lf 3227927) (lf 6241394717) (lf 6241394717)) (node (lf 12148056213) (lf 11274616849) (lf 12148056213) (lf 12148056213)) (lf 50032947060803) (lf 66527500738633)) (node (node (lf 11208532131) (lf 3211583) (lf 11208532131) (lf 11208532131)) (node (lf 34638576115755) (lf 119858847760436) (lf 34638576115755) (lf 34638576115755)) (lf 14966972615) (lf 62129722662957)))) (node (node (node (node (lf 1597575) (lf 9298240007368016167116) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 3342663) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064504365) (lf 105565599039546) (lf 33539064504365) (lf 33539064504365)) (lf 5704933443)) (node (node (lf 927837191354318982) (lf 16175194289) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 3375473) (lf 58827831861283) (lf 58827831861283)) (node (lf 140200551866527) (lf 139654620758136) (lf 140200551866527) (lf 140200551866527)) (lf 68725718605909)) (node (node (lf 1677910025) (lf 1144052860462170304) (lf 1677910025) (lf 1677910025)) (node (lf 62125695672361) (lf 16107044869) (lf 62125695672361) (lf 62125695672361)) (lf 8412670170696942895236) (lf 59930162274341)) (node (node (lf 6375612447) (lf 3309861) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813337) (lf 15704342545) (lf 31339772813337) (lf 31339772813337)) (lf 1053962173398221003) (lf 136904835899593))) (node (node (node (lf 319495) (lf 61030076833871) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 3277139) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557187741) (lf 128655746220096) (lf 106115557187741) (lf 106115557187741)) (lf 121510330671253)) (node (node (lf 5570224147) (lf 2072757) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 3473785) (lf 1417261) (lf 1417261)) (lf 11806208975238779568176) (lf 995415378645057692)) (node (node (lf 50029859676187) (lf 3482023) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855234388183685070992) (lf 12214255623) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 127007486173379) (lf 61029942616103)) (node (node (lf 14966841503) (lf 3309867) (lf 14966841503) (lf 14966841503)) (node (lf 66524279021593) (lf 116558433779736) (lf 66524279021593) (lf 66524279021593)) (lf 14832738507) (lf 61030076801067))) (node (node (node (lf 368645) (lf 140203907735759) (lf 368645) (lf 368645)) (node (lf 8486322024707295297670) (lf 3440993) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356244535) (lf 126458065109076) (lf 35738356244535) (lf 35738356244535)) (lf 991305)) (node (node (lf 83417800140907063963435012) (lf 1711436585126035516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 3473791) (lf 12685025453) (lf 12685025453)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 120409073901723) (lf 3244303) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834789) (lf 15704342535) (lf 33538661834789) (lf 33538661834789)) (lf 114912455614601) (lf 66527500755045)) (node (node (lf 864779649745649808) (lf 3522871) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 136901614280873) (lf 125355600674856) (lf 136901614280873) (lf 136901614280873)) (lf 7449731147) (lf 130857655943338))) (node (node (node (lf 385041) (lf 62129856946225) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 3539303) (lf 97318121824393) (lf 97318121824393)) (node (lf 96111964126363120197550110) (lf 136354743648356) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 12765570287405265141786)) (node (node (lf 30238650327059) (lf 17114718431) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879702699) (lf 12482723845) (lf 11879702699) (lf 11879702699)) (lf 55530505183301) (lf 7181475939)) (node (node (lf 85837127663781805736280084) (lf 3244315) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638307680295) (lf 12214255633) (lf 34638307680295) (lf 34638307680295)) (lf 58829174300739) (lf 66528037642281)) (node (node (lf 1351717) (lf 3350935) (lf 1351717) (lf 1351717)) (node (lf 11584834534455803985946) (lf 131953475846196) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1712209) (lf 68726792429613))))) (node (node (node (node (node (lf 286727) (lf 139104396091627) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 3522881) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399583387) (lf 105565330604086) (lf 103916399583387) (lf 103916399583387)) (lf 5436448841)) (node (node (lf 647215) (lf 13577312605488510992464) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 3457387) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691405471) (lf 136354877866086) (lf 106115691405471) (lf 106115691405471)) (lf 122060556427466)) (node (node (lf 100615985504407) (lf 17114833145) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226795) (lf 13422862408) (lf 12819226795) (lf 12819226795)) (lf 97926681115941660810297348) (lf 6913024035)) (node (node (lf 10805813397) (lf 3178785) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579116744491030) (lf 12886089792) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 120410416455883) (lf 136904835916005))) (node (node (node (lf 1089541) (lf 1957999) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 3293515) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221977645) (lf 126456320278586) (lf 35738221977645) (lf 35738221977645)) (lf 1744981)) (node (node (lf 663569) (lf 8892402629997261095088) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 3359091) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588751548574) (lf 6241820701)) (node (node (lf 88520954929289) (lf 3162371) (lf 88520954929289) (lf 88520954929289)) (node (lf 91882494649641645491191824) (lf 16912523388) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630151028807) (lf 13134568226422339960868)) (node (node (lf 6375596055) (lf 3309863) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136297) (lf 16644186232) (lf 66524279136297) (lf 66524279136297)) (lf 6241755211) (lf 136904835670185))) (node (node (node (lf 1630343) (lf 69826438291503) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 3490133) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021037) (lf 116561655005256) (lf 139100906021037) (lf 139100906021037)) (lf 1818822)) (node (node (lf 10403094675) (lf 2039929) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 3375485) (lf 3288703013) (lf 3288703013)) (lf 12953575613) (lf 6376087631)) (node (node (lf 10404224882845128286226) (lf 3211529) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 12886007872) (lf 3557187619) (lf 3557187619)) (lf 44535120453701) (lf 13208364209916567142438)) (node (node (lf 2214846489) (lf 3309873) (lf 2214846489) (lf 2214846489)) (node (lf 136901614297269) (lf 131951596797976) (lf 136901614297269) (lf 136901614297269)) (lf 14832738501) (lf 13355929156955920744490))) (node (node (node (lf 1286289) (lf 140203773485263) (lf 1286289) (lf 1286289)) (node (lf 31339370061861) (lf 3342691) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356211743) (lf 139652204838996) (lf 35738356211743) (lf 35738356211743)) (lf 1794139)) (node (node (lf 99516339626131) (lf 2072765) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 1187845) (lf 1433647) (lf 1433647)) (lf 5570650179) (lf 6376104017)) (node (node (lf 1286173) (lf 3424531) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782356) (lf 16644104312) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1044949476249747652) (lf 62129454243881)) (node (node (lf 3422855203) (lf 3440955) (lf 3422855203) (lf 3422855203)) (node (lf 136901614182553) (lf 138549740404776) (lf 136901614182553) (lf 136901614182553)) (lf 14027448523) (lf 68726792478821)))) (node (node (node (node (lf 548899) (lf 130307900350669) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 3195205) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855787295844155546) (lf 125356540198966) (lf 855787295844155546) (lf 855787295844155546)) (lf 114912858317001)) (node (node (lf 1695889) (lf 13577312605488242360368) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 3309933) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200686117047) (lf 136355146301546) (lf 140200686117047) (lf 140200686117047)) (lf 122060489179290)) (node (node (lf 10671546515) (lf 17114800321) (lf 10671546515) (lf 10671546515)) (node (lf 16040583343) (lf 14630821978) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 1876069)) (node (node (lf 14832345237) (lf 3359011) (lf 14832345237) (lf 14832345237)) (node (lf 104465954168982) (lf 14228267092) (lf 104465954168982) (lf 104465954168982)) (lf 129207314784459) (lf 132506789404873))) (node (node (node (lf 565253) (lf 62129856929839) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 3490125) (lf 56627600613411) (lf 56627600613411)) (node (lf 68723839311901) (lf 138550948364346) (lf 68723839311901) (lf 68723839311901)) (lf 46734814781461)) (node (node (lf 1712273) (lf 203416228479026) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 3506547) (lf 102816082649251) (lf 102816082649251)) (lf 1581121) (lf 68725718556701)) (node (node (lf 720660063086346376) (lf 3227907) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030849705) (lf 1187975) (lf 132503030849705) (lf 132503030849705)) (lf 113812943986883) (lf 15638241445)) (node (node (lf 12819112095) (lf 3424553) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023605) (lf 17046839422) (lf 66524816023605) (lf 66524816023605)) (lf 7315529805) (lf 9150666052579047833768))) (node (node (node (lf 110512261243017) (lf 132507192090855) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338427555) (lf 3359067) (lf 127005338427555) (lf 127005338427555)) (node (lf 139101174472877) (lf 128656283091016) (lf 139101174472877) (lf 139101174472877)) (lf 14899789974)) (node (node (lf 29138736029715) (lf 2039993) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 3473789) (lf 7315234853) (lf 7315234853)) (lf 12953559225) (lf 8523603999)) (node (node (lf 102815008792731) (lf 3195149) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691405331) (lf 14228185172) (lf 3691405331) (lf 3691405331)) (lf 7047028805) (lf 130857454854342)) (node (node (lf 4362346525) (lf 3424565) (lf 4362346525) (lf 4362346525)) (node (lf 101717107875993) (lf 98967321215016) (lf 101717107875993) (lf 101717107875993)) (lf 1695823) (lf 130307900137643))) (node (node (node (lf 1417349) (lf 9372026984762366017742) (lf 1417349) (lf 1417349)) (node (lf 89464347790445215167578120) (lf 3457381) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 34638576148527) (lf 131956025983066) (lf 34638576148527) (lf 34638576148527)) (lf 51133398278219)) (node (node (lf 117110136316053) (lf 69826438225983) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 10201636888) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 6376005665)) (node (node (lf 6241361947) (lf 3227925) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447589) (lf 17046757502) (lf 103916265447589) (lf 103916265447589)) (lf 1044949476249747592) (lf 66528037642341)) (node (node (lf 6644097059) (lf 3277117) (lf 6644097059) (lf 6644097059)) (node (lf 1531963) (lf 105565196386356) (lf 1531963) (lf 1531963)) (lf 13893198023) (lf 68726792478765)))) (node (node (node (node (lf 1597573) (lf 139104396091621) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 3162439) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222026805) (lf 136351656640566) (lf 35738222026805) (lf 35738222026805)) (lf 1080978823360118928)) (node (node (lf 1433759) (lf 132507192107217) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 3285391) (lf 58827831877675) (lf 58827831877675)) (node (lf 105015911309471) (lf 138554572243056) (lf 105015911309471) (lf 105015911309471)) (lf 8389369947)) (node (node (lf 1253401) (lf 16980517057) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 15436128358) (lf 62125695688745) (lf 62125695688745)) (lf 125908377215173) (lf 55531981545509)) (node (node (lf 2214846491) (lf 3178789) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 15302008932) (lf 1515577) (lf 1515577)) (lf 129207314768067) (lf 128108608430249))) (node (node (node (lf 1613957) (lf 69826572574799) (lf 1613957) (lf 1613957)) (node (lf 56628540137507) (lf 3342673) (lf 56628540137507) (lf 56628540137507)) (node (lf 95509714830349899919622172) (lf 119859653066816) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 51132995510293)) (node (node (lf 3422724115) (lf 2039989) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 3408249) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356162593) (lf 139103053766861)) (node (node (lf 828750302635262088) (lf 3350935) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132504104607917) (lf 11275395112) (lf 132504104607917) (lf 132504104607917)) (lf 127007486189767) (lf 1892455)) (node (node (lf 14966579355) (lf 3195179) (lf 14966579355) (lf 14966579355)) (node (lf 35737953443865) (lf 102264782405656) (lf 35737953443865) (lf 35737953443865)) (lf 100344827939109294114947140) (lf 59930565173323))) (node (node (node (lf 237585) (lf 140203907735783) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 3318163) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9298010295745849426076) (lf 139651399532616) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120868937)) (node (node (lf 29139004497941) (lf 208915598770268) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 3383707) (lf 12684992683) (lf 12684992683)) (lf 7121298999747529801888) (lf 17114587355)) (node (node (lf 120409073885339) (lf 3326221) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 15301927012) (lf 1482805) (lf 1482805)) (lf 114912455614661) (lf 130857387475110)) (node (node (lf 106113677910169) (lf 3408183) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288703129) (lf 109962437656616) (lf 106115288703129) (lf 106115288703129)) (lf 7449747535) (lf 1071986469458493610))) (node (node (node (lf 1679533) (lf 9372026984762097385646) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 3408231) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216705567) (lf 126459138850916) (lf 69823216705567) (lf 69823216705567)) (lf 12765570287955625000986)) (node (node (lf 1237015) (lf 1720444884026638398) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 12080685108) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 663585)) (node (node (lf 4093878293) (lf 3277079) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 11275477032) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829040083011) (lf 66527500738601)) (node (node (lf 11476967587) (lf 3277119) (lf 11476967587) (lf 11476967587)) (node (lf 34638576115739) (lf 125356405981236) (lf 34638576115739) (lf 34638576115739)) (lf 16040714439) (lf 68727060930637)))) (node (node (node (node (lf 1335443) (lf 9298240007368016167084) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 3490121) (lf 125906229502117) (lf 125906229502117)) (node (lf 33539064504349) (lf 109963645616186) (lf 33539064504349) (lf 33539064504349)) (lf 5704933395)) (node (node (lf 1187857) (lf 16175177961) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 3408241) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 140200551833775) (lf 139654889193596) (lf 140200551833775) (lf 140200551833775)) (lf 68725718605901)) (node (node (lf 3825410069) (lf 139654890193088) (lf 3825410069) (lf 3825410069)) (node (lf 62126769446957) (lf 16107217008) (lf 62126769446957) (lf 62126769446957)) (lf 8412670172895966150788) (lf 13134568226422340206660)) (node (node (lf 2080595991) (lf 3326245) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136309) (lf 15704662122) (lf 66524279136309) (lf 66524279136309)) (lf 1053962173398212802) (lf 128108474212521))) (node (node (node (lf 581639) (lf 61030076833839) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 3342675) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139101174472891) (lf 131954281152576) (lf 139101174472891) (lf 139101174472891)) (lf 14832803989)) (node (node (lf 3422773267) (lf 1876181) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 3506553) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779568160) (lf 1135028616763703452)) (node (node (lf 32437539397651) (lf 3514795) (lf 32437539397651) (lf 32437539397651)) (node (lf 8855301943827497320592) (lf 12214919222) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15503777987) (lf 61029808365607)) (node (node (lf 8191210140627843104918) (lf 3326251) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94300641436780481776779288) (lf 119856968712216) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 15906480331) (lf 58830516477995))) (node (node (node (lf 368669) (lf 140203907735727) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 3490145) (lf 1384489) (lf 1384489)) (node (lf 35738356244527) (lf 128657088397396) (lf 35738356244527) (lf 35738356244527)) (lf 598041)) (node (node (lf 83418980732527781374738436) (lf 1711436585126035516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 3506559) (lf 12684992677) (lf 12684992677)) (lf 5570601027) (lf 17114587343)) (node (node (lf 120409073868947) (lf 3260687) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834773) (lf 15704580202) (lf 33538661834773) (lf 33538661834773)) (lf 128106595147913) (lf 57731273498697)) (node (node (lf 864779649745617040) (lf 3178809) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 136901614280857) (lf 126455112319016) (lf 136901614280857) (lf 136901614280857)) (lf 6375989319) (lf 1941613))) (node (node (node (lf 647185) (lf 62129856913489) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 3228009) (lf 128104984289447) (lf 128104984289447)) (node (lf 96114251527134608856825886) (lf 138553766936676) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 122610379350219)) (node (node (lf 10256524826167014998022) (lf 17114718399) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702695) (lf 12483338298) (lf 11879702695) (lf 11879702695)) (lf 55531042054213) (lf 6778806339)) (node (node (lf 10805813403) (lf 3277083) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947558) (lf 12215001142) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 58829979639883) (lf 62129453998121)) (node (node (lf 29139809902627) (lf 3375425) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584825526706189451290) (lf 136351522422836) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5436465229) (lf 110016382146554406048989228))))) (node (node (node (node (node (lf 548871) (lf 132507057873101) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 3547567) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911211163) (lf 109963377180726) (lf 105015911211163) (lf 105015911211163)) (lf 7583965261)) (node (node (lf 9961593105864873607174) (lf 13577312605488510992432) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 3539307) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140200686117051) (lf 138553901154406) (lf 140200686117051) (lf 140200686117051)) (lf 999920078253801626)) (node (node (lf 10671562903) (lf 17114833137) (lf 10671562903) (lf 10671562903)) (node (lf 16040452267) (lf 14227767301) (lf 16040452267) (lf 16040452267)) (lf 112713432342723) (lf 7181459523)) (node (node (lf 12684894365) (lf 3211553) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091735) (lf 13422362641) (lf 105015777091735) (lf 105015777091735)) (lf 129206509478091) (lf 128108608659657))) (node (node (node (lf 73733) (lf 62129856929895) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 3342667) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738221977629) (lf 128655343566906) (lf 35738221977629) (lf 35738221977629)) (lf 5704933445)) (node (node (lf 1187977) (lf 811091) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 3391859) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751483038) (lf 8389369933)) (node (node (lf 101715631349911) (lf 3187075) (lf 101715631349911) (lf 101715631349911)) (node (lf 91882494649641645356941328) (lf 17046683653) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 56630151012419) (lf 15906709733)) (node (node (lf 6375858207) (lf 3326247) (lf 6375858207) (lf 6375858207)) (node (lf 66524279136281) (lf 16912449553) (lf 66524279136281) (lf 66524279136281)) (lf 7315497035) (lf 9150666052579048063176))) (node (node (node (lf 1122313) (lf 110620845065368920025317422) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 3178841) (lf 127005338443943) (lf 127005338443943)) (node (lf 139100906021021) (lf 119860189937736) (lf 139100906021021) (lf 139100906021021)) (lf 1818774)) (node (node (lf 10403111059) (lf 8121032761) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 3391869) (lf 4094042157) (lf 4094042157)) (lf 12953575609) (lf 8523604059)) (node (node (lf 10404368998033204142098) (lf 3227913) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 13422362631) (lf 3557187603) (lf 3557187603)) (lf 4899528773) (lf 13208364209366475784230)) (node (node (lf 4362346527) (lf 3195187) (lf 4362346527) (lf 4362346527)) (node (lf 106115288719529) (lf 136349643374616) (lf 106115288719529) (lf 106115288719529)) (lf 15906480325) (lf 13355938164155175485482))) (node (node (node (lf 1417361) (lf 140203773485231) (lf 1417361) (lf 1417361)) (node (lf 57728185999397) (lf 3375461) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823350956087) (lf 125358956118106) (lf 69823350956087) (lf 69823350956087)) (lf 52233044189267)) (node (node (lf 117108525670547) (lf 16980484317) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 1089553) (lf 3288719403) (lf 3288719403)) (lf 6644392003) (lf 6376103969)) (node (node (lf 2214830107) (lf 3522835) (lf 2214830107) (lf 2214830107)) (node (lf 11363446580124630417428) (lf 16912449543) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 936859236700815496) (lf 66527500755017)) (node (node (lf 6644080675) (lf 3473723) (lf 6644080675) (lf 6644080675)) (node (lf 9150449853405433594024) (lf 139649252048936) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14027448519) (lf 59930565189709)))) (node (node (node (node (lf 9518817198302440767492) (lf 130307900350637) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 3227973) (lf 95119098552483) (lf 95119098552483)) (node (lf 103366643761306) (lf 126456051843126) (lf 103366643761306) (lf 103366643761306)) (lf 132505178595529)) (node (node (lf 1302663) (lf 13577312604388730732592) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 3342701) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 140200686117039) (lf 138554169589866) (lf 140200686117039) (lf 140200686117039)) (lf 1810525)) (node (node (lf 12282159251) (lf 17114734785) (lf 12282159251) (lf 12282159251)) (node (lf 8781505959783715651750) (lf 15301640197) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840311491) (lf 59930430972003)) (node (node (lf 14832607389) (lf 3391779) (lf 14832607389) (lf 14832607389)) (node (lf 101167352037526) (lf 14630469649) (lf 101167352037526) (lf 101167352037526)) (lf 120410416439491) (lf 132506789404841))) (node (node (node (lf 1122437) (lf 69826572574823) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 3490127) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570810925) (lf 139650460008506) (lf 68723570810925) (lf 68723570810925)) (lf 6241820741)) (node (node (lf 1204243) (lf 2072825) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 3539315) (lf 129204361715875) (lf 129204361715875)) (lf 35738356260913) (lf 121510733455565)) (node (node (lf 828750302635278484) (lf 3260675) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132504104607919) (lf 10200743943) (lf 132504104607919) (lf 132504104607919)) (lf 13490512067) (lf 128108474179749)) (node (node (lf 14966595743) (lf 3457321) (lf 14966595743) (lf 14966595743)) (node (lf 31339638497305) (lf 92369177608216) (lf 31339638497305) (lf 31339638497305)) (lf 6241755205) (lf 9150666052578913616040))) (node (node (node (lf 6198790635083801870468) (lf 140203907735787) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875298467) (lf 3391835) (lf 127005875298467) (lf 127005875298467)) (node (lf 139101174472861) (lf 131954818023496) (lf 139101174472861) (lf 139101174472861)) (lf 696393)) (node (node (lf 29139004465171) (lf 16712016057) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315365933) (lf 3506557) (lf 7315365933) (lf 7315365933)) (lf 12953559217) (lf 69825364451407)) (node (node (lf 120407194837147) (lf 3244301) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840803) (lf 14630469639) (lf 3959840803) (lf 3959840803)) (lf 4899512329) (lf 130857454854310)) (node (node (lf 4362346521) (lf 3473717) (lf 4362346521) (lf 4362346521)) (node (lf 136901614297257) (lf 100066832859176) (lf 136901614297257) (lf 136901614297257)) (lf 5436465227) (lf 131407411765419))) (node (node (node (lf 1679493) (lf 9372026984762366017710) (lf 1679493) (lf 1679493)) (node (lf 89464347826474012186542088) (lf 3506533) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 34638576148511) (lf 136354072559706) (lf 34638576148511) (lf 34638576148511)) (lf 51133398278171)) (node (node (lf 6641530511650192507012) (lf 210015244632158) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 11274616837) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 761937)) (node (node (lf 2214830101) (lf 3277077) (lf 2214830101) (lf 2214830101)) (node (lf 12685090997) (lf 10200743953) (lf 12685090997) (lf 12685090997)) (lf 1044949476249731208) (lf 62129454227529)) (node (node (lf 6644129827) (lf 3309885) (lf 6644129827) (lf 6644129827)) (node (lf 34638710399027) (lf 109963242962996) (lf 34638710399027) (lf 34638710399027)) (lf 14966972619) (lf 68727060930661)))) (node (node (node (node (lf 1204359) (lf 132507057823949) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 3211591) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738222026781) (lf 138550679928886) (lf 35738222026781) (lf 35738222026781)) (lf 1080978823360086160)) (node (node (lf 1695903) (lf 16175194345) (lf 1695903) (lf 1695903)) (node (lf 58827026554915) (lf 3309935) (lf 58827026554915) (lf 58827026554915)) (node (lf 140200551866551) (lf 139654083887216) (lf 140200551866551) (lf 140200551866551)) (lf 6241869853)) (node (node (lf 18143619768341) (lf 16712081601) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 15704342533) (lf 62126769446959) (lf 62126769446959)) (lf 7822338331541218279556) (lf 59930430971973)) (node (node (lf 2214846487) (lf 3195173) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558581) (lf 15435874321) (lf 35737953558581) (lf 35737953558581)) (lf 981897982156300482) (lf 132506789388489))) (node (node (node (lf 73735) (lf 69826572574767) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 3162451) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557187765) (lf 125357211287616) (lf 106115557187765) (lf 106115557187765)) (lf 12544200348022960848916)) (node (node (lf 5570207763) (lf 2072805) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 3424633) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738221944865) (lf 139103053766813)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (node (lf 132504104607913) (lf 12080021511) (lf 132504104607913) (lf 132504104607913)) (lf 15503794375) (lf 61029942616163)) (node (node (lf 12819095703) (lf 3244331) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023593) (lf 105563317338136) (lf 66524816023593) (lf 66524816023593)) (lf 14027432139) (lf 59930565173291))) (node (node (node (lf 368657) (lf 132507192058063) (lf 368657) (lf 368657)) (node (lf 8486322021408760414342) (lf 3375457) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9298023808193998979228) (lf 119860995244116) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 5704851481)) (node (node (lf 46732801155093) (lf 208915598770236) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 3408255) (lf 15906218155) (lf 15906218155)) (lf 1597507) (lf 14967070879)) (node (node (lf 102815008776339) (lf 3162383) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638579237) (lf 15435874311) (lf 31339638579237) (lf 31339638579237)) (lf 128106595147973) (lf 1908841)) (node (node (lf 106113677893785) (lf 3424567) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184565) (lf 116559507521576) (lf 136902151184565) (lf 136902151184565)) (lf 5302214727) (lf 1071986469458493610))) (node (node (node (lf 918828892453732484) (lf 1974385) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 3424615) (lf 101716168335525) (lf 101716168335525)) (node (lf 69823216672815) (lf 128658162139236) (lf 69823216672815) (lf 69823216672815)) (lf 12765570287955624935450)) (node (node (lf 30238247673875) (lf 1720444884026638398) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468967) (lf 12214255621) (lf 7449468967) (lf 7449468967)) (lf 55530505150531) (lf 1585318752055590944)) (node (node (lf 6241361941) (lf 3162395) (lf 6241361941) (lf 6241361941)) (node (lf 1499191) (lf 12080021521) (lf 1499191) (lf 1499191)) (lf 58829979623499) (lf 57731139051561)) (node (node (lf 11476983971) (lf 3309887) (lf 11476983971) (lf 11476983971)) (node (lf 11584834534455804051498) (lf 126455917625396) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16040845519) (lf 68727060930605)))) (node (node (node (node (lf 1597587) (lf 9298240007368015970476) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3162443) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570860085) (lf 116560715481146) (lf 68723570860085) (lf 68723570860085)) (lf 6107586627)) (node (node (lf 139273) (lf 16175177937) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 3441009) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551833759) (lf 68725718605853)) (node (node (lf 88520954929301) (lf 139654890127552) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 16643981317) (lf 62126769446953) (lf 62126769446953)) (lf 8412670172896167501956) (lf 13134568226422340206628)) (node (node (lf 4228112411) (lf 3162407) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558569) (lf 16107044881) (lf 35737953558569) (lf 35737953558569)) (lf 1679437) (lf 136905372803273))) (node (node (node (lf 1122439) (lf 69826438324303) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 3375445) (lf 96218610196643) (lf 96218610196643)) (node (lf 103916399665325) (lf 136352327729216) (lf 103916399665325) (lf 103916399665325)) (lf 14295802005)) (node (node (lf 5570256915) (lf 1876149) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 3539321) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779502624) (lf 1135028616763637916)) (node (node (lf 50031738724379) (lf 3547567) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497287824) (lf 12482723847) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 15503843527) (lf 13208364209916567371846)) (node (node (lf 1318945) (lf 3178801) (lf 1318945) (lf 1318945)) (node (lf 106115288719541) (lf 125354526933016) (lf 106115288719541) (lf 106115288719541)) (lf 14027432133) (lf 13355938164705535475786))) (node (node (node (lf 630813) (lf 140203773485287) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 3514795) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356244511) (lf 131955623329876) (lf 35738356244511) (lf 35738356244511)) (lf 991257)) (node (node (lf 86321931657363) (lf 1711436585126035516) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 3539327) (lf 15906218149) (lf 15906218149)) (lf 6644342851) (lf 17114587295)) (node (node (lf 837756402579759250) (lf 3293455) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 29140480991253) (lf 16107044871) (lf 29140480991253) (lf 29140480991253)) (lf 128107132035269) (lf 57731273498665)) (node (node (lf 1335331) (lf 3211577) (lf 1335331) (lf 1335331)) (node (lf 106115288604825) (lf 128654135607336) (lf 106115288604825) (lf 106115288604825)) (lf 7449731143) (lf 62129722712165))) (node (node (node (lf 253959) (lf 62129856716849) (lf 253959) (lf 253959)) (node (lf 128105521160359) (lf 3359083) (lf 128105521160359) (lf 128105521160359)) (node (lf 96114251522628260181950494) (lf 139653278580836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 122610379350171)) (node (node (lf 87421443301523) (lf 17114587327) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 12885426181) (lf 12819243183) (lf 12819243183)) (lf 55531042086981) (lf 6778806307)) (node (node (lf 10537361557) (lf 3391773) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947542) (lf 12482723857) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 58829979607107) (lf 66527500509225)) (node (node (lf 55528088969251) (lf 3408193) (lf 55528088969251) (lf 55528088969251)) (node (lf 11584834533905444192282) (lf 138550545711156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 62127843434573) (lf 110016824881924623630434348))))))
set_option maxRecDepth 524288 in
private def p2476860 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x209439f4e818156029c1e78e1c9cff242c5d04e7d905223ba73dcdd10e3d39e6690871e9cef093c3aa4e75849e1d4a739c773171139c62cc86849cdf16643464e6d8156029c3ab8775051e2dd2502cadf097a24fe49f8a049cd716643454e6990721cfa733c917174139961a4837e9cc7237465fccbf14d5398630488849cbf18244474e5d8156029c1e7828e9cb720e43a04e5989f61c7272bc6c30d09395622d837e9ca71f9446b4e5184661d0a727c61b0c3a33b2726c6fb0fce13fc38e4e4b8df61f7c3b6871c92532b0c4944e498a6e15a267bc1cd137b33dc0434935937a160449a8a269c8f02b4055806900ce215448388211149391616582c50985390e1a0837e9c831f1c3e085a70b0138fe3f28cce9c7b20e46fb4e3b838e11942604e3981aa0d9271bc415097938d61d68343082a0d8a719c4091701252e4a580629c631d5c3c6878f17122dd41038d429983330455b4e2f8ee633c627e871c924f249c6784e2d972a22fc5bc4e2b88522362714c0d706c9389e043884712be295454b4e25852a0a6c33a8671027e050c2bf857719d923d623088f4943f2b0450f445389da16e428e445188a601c42284e238df21bec642884d1919388646c8ac512822b4c6694e1f878e3876124828c889b113c2264e1b90b209343a74e19878e0e2a70bc53718a137f629f8dfc9c2b14f4709874d0c9a216442b81110135384e010853d0e9a1d4c42c82529c23171428e4e0f9c1e38445ea8771189138463be876f17b5383e63c8c4f0eee2f82706c6c718dd382e34686850c9a031c35b815e9a0b1adc6824e098a6a1d32703c78d0e9d3816114826e9bc327446f088c89c0714cc3244e01847e0a2a6ffc241071d37f642b874c9bf708a43aa4df9962e1f945874df788ce23c26fac2290e9d37ce533882f12822b4c47c4df191aa37be6b58ac49bdb2b545334deb885235826f4c46711e5341e68388ee9bcf35145334de5962635745874de3810e11ec4fac95d152a27d26d8c5d31b61378649f8abe92c3021c49a89609bbf107c1fc4ddd89d615026edc84311dd37661a083669baf05742084dd5902e01da6e9c307081126c649f89b0935b2ae44d64dd19ad6299a6e7cdcb11b13576016802b1ab937362468d7c9b9732fc4e64dc9905e371e37c873e9b8b1be43a14dc38df220bc3ac87409b8312041c64dbf84921d3a6dec497081536ee6d589aa9b7314dc3a64db791de35ac52b4db58612026a683cd0715a536ce6d689fe9b6317544774daf93d610d26d6cac9139536ae5648a689b5332dc4178d6e9b4f20e43a34da593a62b544fe493992722ada4bbcac112ed368e55b8ab91401368632f8b1e9b3f06ec2544d9d91e617844784d9b810e051c4ac8979958625e26ccc7ef0eb235026cbc8ef05f211ea6cac4430815364e55d8d1b0e8126be20c88d8927724ec4d74d91915a272456a8aa49b1f1b4c2c9868c9b1b1b0c4774d8b91b2362655a8d8795922b1a6c2cd6b1391360e67289c89b03121c66a4937926e29d26bfc6c711e535f61df838c9ab7356c4d74d7b8dae19326bcc8250e9d35de2ca868c9aeb24fc4e84d7392822b4c478444d889a01da522cab51592272c1b3493d927a2912520cac9148135c653689ce9adf23c46b6cab31ad72b545694d699a8a2aca6b3c88d1acb2adc55c8a9e9ac71b543264d618d2a23626afc5250e7d357637c87209ab72a8c55d49a39562268a6acc3f713c325044f04d57805600a41b34d558a6e19226a9c5210c91354628a856e943b24f450e4d4f8a6e1d4a50ccab114313536290873e9a3f347c4e54d4b8c322c1a6a4c97d13732a544dc4d478686107c1b14d4595aa29ca6a1c4fd0e41350637c871e822f0d045698ad9128224e44e489fd13ae0d9425e811706fd34fe173829c9a7b287c5608a0a9a5b17d46964d3b90d617d404d4d3985661f6a69bc6fb0fbe1f0269ac2430f261d4a699c84d0fb534c637d87e50f7d34be5628a7f95aa29fa696c30d013534ae0aa815d02b634ac01182a7055a01dc2c2809a9a5705540ad85890b1e01dc151809a9a531bec3e34d278b7a1a2a692c2a30819348e24d8499013534865348d1f95922ad268ec9d91a372a8c53c4d19880e1a3268bc49b0dbe240a68ac0cb06cd344e0ae86889a2312142054a6d927629b2687c23306f934363428d0b8b921f42684c8e10fa1341e4a08a3e99d7003c1048cea9a0b1ad403b4d0389321042680c7d30fb60b842de807699ff14bc3244cfd861207e267dc8670fa533e64338865013533de4ac8cf580c624ae495894c99e7209c3a04cf1924a003a677c5950fb133b60078ceb80c62494560894a99d30df4673cab319cb2b544e94ce38eda1c7a66eccdd12ad338616b840899bf287c66ecac11461336e409881100ed33662c98cd78db21a1266ac4370815334e23888f099a31fbc667c42911ad333629b86448a5b14b4665c58f09e133264718684998f08d411b8cc5801e021c4948ac312b1330e4ac80869983235465fc939159532f627687d099770f340994cb98212192265bc761119132d629b8cb384921d4a658c76d119132be5fb876117f532b61d68c0499573014654c3b7179d329e62d876118bd32966518c05075a2fa2651c39d07462fb2650cca118f632143ac8c929943328463a876118f132863ad876d1905327e0af801100ed) (ReplayFast.packedGroup 6 0x3d56124838a9ea72ae453b87409ea3092470c4f4f8ee23a127a6c34908e20fe27a5ccd311e23d262308c04894b093c1c944a3894a02542514f479a3e0d8a7a2c4cd098a0e2a7a1c1bb094d3d0630488270ec61f844424f3f8eb623246b487429e7b122c082838c9e77309c20c8c3a9e730e7c79bc34908b60df2553caa7115936d60218db49e6b0d0c1a08c029bcf379c3a04f2b840e3cac7584f3396ca026a798c6f90df63202797cdbb04dd3cb656089569e5735c41b14f2989da1662793c73f1bcf379c38e4f239206121c4914a9195822a4278fc34306c53c6e24b83929e331f9446a4f0d863e223a77dc7590e39290e55c8a429dbb1dbc46a8edb997e1c7a768cab914d535466a88ec9174939ce7398ada9d5f0d0471583971db9391e37c875f1d5d38b63f78dc91dae23526a8cf0d1aa2250477d4d519aa2250476d4d5196fa3c7c7238bad175238b44a0806500d21a3c5cc8ed10d8235444648ab515762adc5648aa315722b1c53c8a5b11aa236478c88bd17293c66167841316fa11c45c08467170a11dc23c84591656027457286f90ff23c6442188ed010e25644ab8ac315822534518806302e21bdc32d860a9e3302ac05484d516fa1d0439f82330a422dd432683df1e313b7e38088391d3d3b4676880f51e353b465cc8b7d1c8e2eb45d48e2d174202b4055806500d21a3c360865b1da235445c488c9156a2adc5598ac915722b545638ad913a6235447883830fba20941198edf11493b765658e9b06fd276e50389da9ce7346c39f4e479c5a2e844838e2d1742250403280690d82391c7918abb154629e4739882510aa3b7478b8b989e4b007c0638e6e9ce725047168ba11752019403486c11c8e3c8c5598ad513a62ad45648ac70d1e240c22c890f170a26bc7478b81092e23045be864716f203d47214e479c5a2e8405680ab0eae35445cc8855114a391c3a688030a6e39cc5ca4d518eb635445ca4e47917a391a791c8c90cbe3b443238b7102122df2790c8c512313c2600f853d0226193277fc6f90fde33c2716c9411c5a3bee3238ea982123ae2716cf0d17523aa44a0868f16fa3c6c7168b990c8a14dc5c48eff1df6232277fc6450a6e2e2429e8b7d156a2acc5648ad5158e274c77f8efb9da23bea77fceef173a03d45be8ae9165a23646608413172a22fc5bc8ee106822e041bf845908123c641598103004538b65be8f1b01ea3c345d48ea912821a3c3228eff175a3c7c4648ab31e122b5441289d3120611641bf8341198238b278fc06500d23b443604f098a422df455a8abb15922a8c5638a790e7e1d1437c822904662e545ba8f0916e222f432c8b8c9e1302ac0538f1f07b20f7c7848b789e3f0a3439682849dff14845be80ab015220bc77f8ab515762adc5648aa315722b1c53c8ad911b21d144788cd3082608cc22c846717022dd478c8b851e3b0f7c26a4eff905e148405580a715d22cb446483951da20e941d3839d171a2dd45b88b790caa040c5c4852f00460844142828f04521e743a28b9514ea1fbc5648efe9e3725043234f0d9e1a1ac47734f1981122cb408980c708153aa63bc8ea917113c3603280691e1a1aea78bc73f1e2b14843224edb8c8a14dc76d4d6d9ada23ba789cefd11e53b9677286469d131d5c3d08e889e1b22e47864f118eb2372474c88f29e1f3a644774f0d80ca01a435f4f0b815a02ac3ee87e5114a21345ce4f099c562e12783c2430e9d3c164d78d89119135463ab87671aa13c0e41287d09d233b447488b7c9e0311641c54eff958e235277ecd6d11913aa605680a70eae1d84754856c9df719545c64ef995b6223477bcaa315413a2674487409deb11844784ef38fbe3bc637d871e92b7256c0434a5d94be2972777c7e111a93bb600f815d1cdd3bae69787c09dd32ad465b4ee78ca22e32772c0f506fd3b8e5b880ed07aa04d2770c41f11b135465c480ad014e354276fc7a316e93b7642a884f17321c045ce4edb8cb62e22660ccb10fde330276cc6f91ca13b5e6a28ac49dab23641038e8b95a235d41b149419d1625044598ba49d83221475fcad31d7b2b5454d4e9590ea1f424a0cebd011a0224370867f1d2a2df47608bad1d161b0c462891d1da23afc26384cd1282232432f865b16e22e241ef8ed516e92506559894115a623cc238840b17013b5605680a70eae1dd42b7851517293afe32f865b16e23afc5c44ed388b2104c26a4ed18152029c1ca839d074e2de45b880ed02693b3e6f788d89d9b37bc4774e959d922e9475e8ec1123a3a5475c4ecb99822322764c8b31d153b1e6c38a589d8b02a40538ec382120f440994ec19d16023404486b10dc13afe74580ad0152029c09981350c8618ec2b34ebd9d16019403486d511721afa75dc8270e021cfa75cc65f16e13ade07a8d529d6b0d041b14e838a423a0a759c0f50c913a3e05480a7072a0e8c1dc8e8f16f93ac61038d409bdb37b44e94eaf840e1c82745cea51d153ab612f88869d4b3a945c64eab8fba1c72754c53717313a9e05680a70a6e1e442b64ea58ca23a8e4578ba49d43035c1b34e9f84661d0249bc233115a1d0449b8aa69d3b2b6474dcab913ad3a6656c8e97957229da74ac0a9014e3a4e08483c902653a4605480a7072a0ecc747cb711d1b04240994e8b80d201943604e8984662dd2743c5210acd3a1618f88869d07)) (q (ReplayFast.packedGroup 6 0x2d345c6890d18c2329c3bc8c4512061d3c3a682470a6a026c7dcc1b508153ede403880900ed3ed615584089e5b3cb40434fb385ae0ada7d8c6a91f5f10c446c4fad91ae2354218842f0d4e018a7d5c2f905ee0df27d4c4791f4f1b344794fa581aa10c41b249578136255c205495380c629544a94fa3927223224abc15700451f564ab8c610faa3e7a7d0c7e111ad3e7e32d8c449a571a5462b4ad3917e2fc24abc9570faa311448689171226319462f8c630c122d345c68b09116231643f78885153a2a6c5648ad5158e2b4c46b88d511de104c34786950d8634aa7cec8b118b129ce2908a7292af20943ea8c451bce3024256825d169a2e2c5a58b8d1612243448b891318ca317c6318837105e20d43048c5b0f261d343a7853f0a7a091c121809b0046064c0868157116a021c06488b108162fc44ab80cb18b2104c1a08ac10fde26fc46b8acb159a2ae455189cd15420da4447820906413e6e271873e9f331be462c4a1189b22842494c929001d28464438885064216a44e2850114aa28427cbc68f0d093e564128b4d171a2c2441c8c5d10061f4c15588a505621844307807701360534205492b8642018c49589c09f27018c280894f141f2ac45074f91904a20bc7c7cdb918b53e3617582e906f91f563ea83e118c23e2e1ef8f6c9f130ac42044a0d958628327c3c7df18b93e16062817f01e13e0e0fa8224825701340954f8183ee102275fcebf110d3dfe02681329ef71a5446a4f79870207ec11482869eeb20944814f6f904a1d327b2c22907013d8e2f486448fab1f5462d85370c922e345a687d518b6274e3ca85370ea61d3432282471ec9272e3ca8537009a0a342b682470c92191408385e901351f563ea89cb13a53d6e11a87050e8136363ce804d03ae3dbc2b749cb8f3a22fc5f88de718120d044588c61073a232455a8ac91396285650a8f6c93eb20c4419808713ea11f250ac04d026204cc06584d306ce07ec14749d393a631643ea8a151eda318268ac83911dd33763058cdd010d29e6159840894d3102c7b884d4942b150c5838b4b121a245c4898c6518be318c41787ef0c8e28546c649d398b21f5402681331bce1cd45a684d309a2274c3d1828d051e07cc12d83030811274e584804d026204cc0c284d113a631842698de7181212b45c58b0718be3454632891914d232c41ce88bb17e129a641786f90a86097455a8abb1ef62b2455187f10fe629a45508a791eae372411482370a420a140fd872109e613642808567141e17ec558888d13860c8268ac13303aa04c46f38c091212318c68a839d17e233540708f7f0c8d34563f78cb119823dec34a88251efa315a4e9c8b501e2031420547d58faa22c46308de7181203d47b688bf17e21e7402688b118c20e744648341156a2acc5648ad51396274c1c08229051a0a2c26981fb1a2a04d23eacc591eea31843ea8f6c9a57315c204840b1a561a12539c8ef103b1b0c32247d598b220746328de70df21cd45a68b09009a040c7ad8c5f066e1e8c147828d03f608a40f9802304b614bc181830b0ad615b42798453113e1c843ea8a6718ba2b5441c8a730e813d6e62c881d18ca20bc02681071bce30247ba8c61169a2e345848f5b18c610f445d88e108122fc41ce88c915763dec55187df14f231746e482b305620aac290809b0c8a17dc7b187d09eef14bc3224f73873a32c27adc87719f3234448c481d9bce30247ba8c610df2150c256890f1212317c63187ef103a2eec1d388c9156a2aec5648aa314d22a8453c871f03f633e441288870e820c4417482291eb60a1a67ccde7169a345c48181131ef2031c7b9481d921e317c4848c630fde379c6048735169a2e34083804d02063ddc7bd8cb1073a2fc421b8cd51efe1914481853319f220727bfc6d51ef2075c0b04f7b8df22ad455d8ac9154629a45508a790e3e221c3a081fb1ef53df636a89029ef70c4411482849ef32424631890f18be379c6048b4d171a1b7436a809b18ae0cac34a8dd319813dde5a68b8d16122094413890318ba1b7404d82b11ba93dd62a18b071696245c486891318be3194631882f0fde285447786c30c8a14843718e2c942b20bc37c8ad915b63dd455c8aa3141629ac53b8aa115821c746e48885142a13642e885289ed714847b54f75905e1be456c8adb15722a8c5358a7715421c746e488850b5213642804f7389a2102a7b8c1a902fa07627b7c51300ed3dae2fd85669bcf0f1c6e08f6f1bce31827b4c91718bd3af675e8a729bcf0f1c1c5824918b609041228229169a2e3458481090222043c7b58bbb0136008c63285390c8a17a432e8c450f4a3da42b28917122622c42798c5f18c6316441787ef0eb2379a7b7c3c71b8204247b6c65f17753dae088810f0136008c36e85390c893da637c870118b231742858f678b2213c27b2c5f70372026a7b1c5870b2201dc011843b02a2102a7b0c88711ae3d7e6c38a9c9bab104420481811a01374e1ca839d17e210dc26a4d238fba1f4a40ec8711a46374a40cc8191ba9206e40d807510393d6e619890918c6243c62f8825188a2e2c5a587571eb62f5c3ca879d18b6316437c87ef0e3e1c7439f8885110e13642e882c5064214a44df8f5d958228527adc757104a08cc62d878710be316462e87ef0df6221c12f871e9eb31c7c39286fd0a013d5e37c882f0e81) (ReplayFast.packedGroup 6 0x1fbc76e4eb18df23c9a70ac01b1c29384e00d8e12998f00ec6634e818ec63bfa708c01b1e11249601589249bcf1be479f4da78e02369a6eec3e51efd374e1e48f3c9b1b1d7c7584d3b808a34ea07ec03901f90c9605183248647028c191432781460c9a0e8c0a103a1037601480dc8643028c190420b8056082a106c02b041908ee01d823a847300ec11c423d807608f2294c03d0a5114ae01e852a8a0700b42814501805a1402282c02d0a09012e013804a8c17029430540db8052036a69fc2d31f0529de0558a769a5b01146ee4cf98f263a02653c0351c21185e05686168a8301142a0451b806a146a029c03f00a5184e05686128c2b02b430a40ef806203ba078c03101e10cee055833a867302ac19c433f81560cfa0eec0a903b9013e01f804e80a300fc0284ad3857a34fa0ecc0a903b12b1e0228d2c82270104089425980860962129c04304a5145e01a851681e700c4079433d81560cf2113c033044d076e05481da84af010c12b425b8086096a12ac04304a9147601a851c8a3300d428c451f806a147a112c033044908860198220844700cc111421f8066087a55bc0a91ee12a860188f84950b16e47944453806a114a492c6f90e061c14007820d124a2b044ca4a7785a20cf2535c1cf075612f250ac18f0d82284603a845693a3164c34249cd8c1a159a4abc53f0ea91f5618888868a8b151444244c98faa13244e6878f171a2d3424284831bfa026a264c7d512ae31844e6848718ca2d345c68483090a026c2408c0908b213243c488bf15a62fc41a089d10a7e1d4c11489cb86fa3a7447844c998b2255c6308c5f0faa131c4e684c9090230242438c65169a2e342418485013611644e58f9e93af164c43087d093a7164c7cb49cb98c22d345c685350f2a3dbc4788ad915722adc65883a713962eea4abc8b10faa121c632891718be244c63189cd0f262d345c68483090a026c22c8c590fde255c622876f0c12274476088f093a314fc7b749cd8faa131c2408c09090e31945a68b8d0906121404d845918b6274463089d318b222fc5698bf114221e647cf834118c2183c5358ad9157227344eb837f01ea2852508cc5b18be329c4178a1093a71f544e88c61169a2e3424184850136274c7cf8c610f46183c32f8533177601342b64a6b91e223cc41288390d861b1c62e853318ae29a62c985f893a7316c3ea848718ca317c4e88c610902302422c89d318c620bc3ad88bb17e20e74508cd6f1191274e3ea848719f1274662d87d5090230242438c6508b212b412e8b8b160e245c4898c5f18c620bc4788ad915ae2b6c55c8ac9154629ac53b8ac715423e7441787591eae1be43f78d411b9208dc442871d11ae0b2c3048a108fab1f5462289d30cb631824accaa31509255e5a68b8d12b11f565c68b4d12b21f5243cc04d02691f566f38c0918b6255c43c87d50eae2e345848dd318c2329c3ad890f122a224c62c8c6518c62b4c5348413086e10ec21c8bf100ee0d04289873303f60d8c4e88a0715a22b7c46c86e311dd29a63ea8dd318c2329c62d875b18b2255c44c83370faa1d5c5c68b091f161354534804d1b1a086c1474dd398b61f5448b8c5f0eb23e724abc7d51f220cdc19584cf18be3e544ab8c450ef2374c630495796122d343ea87571f2a3e4426789569f2b3e4419b8c5f0faa316c65387591f3a31827c8c9d318c23e447cf4ad3873a2b4a7c8c9d318c21f543ab8b8d16123e547d6843d087610e403b8fbb1f2224627e2c3631f832ae44e64f918c2222942e38f909f771d5c5c68b0918b6329c3ad861118b220644524fad9f5a1f545848b4d0eae255e5c6874f048e255a7d6c9d318c23e2c3ea8c5b0eb6316426a8ca70eae2e345848fbb114a18447d64fbb971a2c2440c81d71ed92a065648a809f5b13544528fad04363eec03b4fad851e15843994f95921e3f1462f49d38faa245c62f8fc1122e317c3ea8b4d171a22c462c875918b625664e98d5490f31f543ab8b8d161221e462f8337121e245c6328c6112b210ec21c80771f3e20945c68b090c2222947db85c718ba20e462d8f918a6e15924acc87918be245c630865b1f2125367d8883f010e2564561894d1f5a1fb43f580629f23311443c8c5f122e31844878c65066e20943ea8757169a2e345848f9118ba20e462d8f8b1f2a22947e38f81048e3ecc2044fc7851a01345344f95866e255c12387510ab60a327c8c8250faa1d5c5a68b8d16123e447ca8c5a9f77075c5344f9588120ac44ab4f9190f2317c4878c65122e318419b87d50eae1d6c7ca8c5890f320943ea8757169a2e3458488790656133c7dd8c65105e20a462d8c5d1ba631843bc8f9118893ef628584f092af1d3c3a68f8112ad3e4620482b312ae1d326e9c757169a2e34584874f0e9a3e047e089578a6a14c44ab48798faa21e441287571bce30245c68b091f7a104c21b843d0876134421c8bf118c601dc1a08fc518ca20a462e88d715962ae44e68f910ef21db46e98363188a31640fd880d1f7f144c3994f918faa20947e28c6518c23efc3ea87571f2231127e2c8770faa1d5c4868c61194e1de46dc8c449f7b20947dd8c65105e316c7dd88770faa3ef463089190eda3f0e45b8c589f7b1f543ab8b4d171a0f8426a874f0e9a091c7de8fc1988a3efe3b78f9c9f7b14d404d81a908153eee43b87d50eae))) (q (q (ReplayFast.packedGroup 6 0x41ae1b283f9097629ac25e80b302ce0c4c06e896d12b541a62f78a84a0cf14dc3c69065909a1d32831c9e915bd1a8635286a119e940b61a1902ca0c30d9c453862d0e413f0e46487751f85417e4178cd2a0bb137c2814e4f83fa080c727505b89ce361437d86ff1252003c4c38a2703a21bdc2d090598b9e160a82bc61b0c3a249a82ac64f1861414e361905181ea191a827c6211259413623083b71e25412e3908cc30b6233d2824c7ff00c62a3a823c1091aa941165cb8b571379410e1928272a0831dfc624503f95722b0c5e583d1183140f60848646a077196c62a50398e0e40de30f8a38a06b08c41168cc49adb35b44645033999a35546dc85f703721b82818c31f097540be084838ca05b106c815c20306c540a67ae8a0aa04f188430f8141198940962c19023943e252a810c93f15bd407676c8471073208cc80e501f9d363f8a80ece9d1fc5406e18989bca0330c7c1d484baa02f0d941fc8a6b097a059c0598195028e03744b6897aa02b11c41bf50138e0220e4808ca3915ae23ba807c5e70c25403623a84731379402e06e892f12dd40261a48ff4a00f050c676500592da253a801c0b90cf52e465c8801b002e00645265001868628e27ffca0714fe38943e04ffd9fda05127fdc16702893fe64b9895a9fef3b647faca3915ad3fce0e8893313113fc637c8a389fdf261c0e84feb8dfa3faa6c2c461159236144794fed92f2330a7f5c6ff19893fa651085829fcf3f9c1db83ad17993f9e5e983b117d93f967f283a507622fa27f2cbcd073a2f3a564c41515913f8e1a4837c9fc31a546374fdf8dba1b7c00d4fdd8bd217cc2b64fdb856637527ecc6070c0626f27ebcfd7179e0eec5d94fd7874e0e945d74fd589da1a2a7e9cc110fca30327e8c65b17a93f3e0da81609f9b0eec02482729f971a546394fc998fe1dd45f34fc7860e0c2c0fc4fbb849a1d527d6cc1518563b6464d4f9785663edc3e94f959f6e1f427c8c0990bde1f6c16b82b49f171e343a64f85808a01043244f83839e1bda72dc7011cb53dc634a8c6a9dff3d2477f4f6f88c211c46024f4991e63b647a44f299e523d5e64887e518fd3cfe76c8c131cfa304279ec8270f7d3cae0da815e9e53324476e8c7e9e4f3cc4784c7e50e393bfe60d8de918053b7637d871c96c32d8464587e518f13b6623888f29b9331fc5f38c891db2306269fc897113a1f425b4cb6916db196c32f8bb896d32f1c32e8c5096cb1dc43bd8c7a80a3029c0284b618fc21fbc63b4b5d97c630ac5fe8b4118f52d6632f8bbe95ab1a54633494192821abc56a4b55821e0e325a8c69514992d3677088d516931fbc5fa4b45806200d43204b41883e1fbc5868dcb11ad2cf6039815e967301140218754966b1f4416b8822956307d45584b318ef62322596cbb107a22fa2586c2071a8d2b8e3ac8bdc95ab19f435982d700ed2b261a183a9040e0d8a561c45b073e12ea560c59509e10b5e3e882d70fb52ae60e783b509852ac6169821e955f08146a04aad8ebe3caa555c7591b91008e58e802295532c245544aa796022a9a552caf915492a8e5928aa2952b2c8454a4a8b96522a2a53ecb1914f929965828a6494c72bd45314a6195da298252fcb1514bd29565888a5494a72bc45294a4f95fa293a526cb0d1499026e574809a93f72ba44fd403f805e00fa53bc0331a7d014e17d8a7680a300bc029404f805e013a025c02f00a100de04f80370095026e571809a8037006c04d40198032026a00bc0170135008e5b0802295532d340114aa7968a008a552cb3d00452a8e5b48022952b2d940114a8b96da008a53ecb5d004529965a4802294c72ce40114a619662008a52fcb59004529565aa802294a72cd40114a4f9682008a526cb51004527ee596802281230244011408f811e008a022c0450045010e0218022807f00fc01140938126008a020c0410045018e4fd8062801f27ec00749f993f627e24cec9fb1339269e4fd89a6810f2954043493194aa24c2512ca551449262e52a898a929329544a44951952a2542499ca95126524be54a892e931b2ac44c6492d956224b251ecab114f92666558899892e72ac44b9496d956225b24a3cab1128d1c2e561870a86a72b0c1a94a3b95862a2a510cac3144126d656189b4932f2b0c4cb496b958625aa4c8cac1132127c656089f093672b044d9499f9582267a515cab9145525fe55c897e92bb2ae44ae4a3995922a9a0f8cac903e105ee564817a81832b240604a379592293a4f1cac913c528a656a8a2892cb2b544b24a0795aa29324b3ca0712cd258e503896292ab281c4aa49e9940e27a22f1ca5f0bc5260e52f898289d3297c274495f94be257a517ca5f14a516d655185b4915b2abc4564a2d955a22b2515caa9115928a655288ac94132aac456470b94c21c2a4e3ca650e15264e531870a8c4728ec3114991946e188a4c7ca3d0c45263651c86228bc728bc2f145b5945616d24c1ca2d0b69260651485b489d328242744353938e0d4a0f8c98f03e125fe4c881f092cf264c0f84965931a07c20bdc97f02f5258e4c1817a92bf26040bd40c192c603024aec965018125564b380c0810f257c043495192ba021a031c95500c5253e4a7806292672544031400f9266003a498c931001d24be497800e925b24b40074e2d8eb238b208bc39b022d27d641789f49d83) (ReplayFast.packedGroup 6 0x1c865865f174525261a1841f1dc2235c3538d59129243544798ad915ae3f044f18d5706ca2c341fc8933016625bc06e865f132543563718ee0a0f33ec45658ac51f82278483c507597162c1c3328343083e41d44798ad915ae3f0474d8d8713c60dfc77083f9033a1a9c867507596962e2c5838665068641d4869cd8720a543467d88dcb1f49432e36586cd0686107c83a8acb158a3f044f08d6b06ca0fe41fb88f1019a366a83ac6cb0d9a0d0c20f8ee111ae1a9c6ac8cf512a6330c546907511e22b6456b8fc113c6433c1fc50758686107c42082f3106e0fdc3fe89e51f822c326acc3431ab13fbe80280dc9c272e2c5838b09171a199463083b11b42232432f865b0eae1da43bd8bbb188a316c7098c5e9b430d0c20f8ab51566361c6d689e31ad63b847d883f911e61a9c36690ce99bb11c45e7846108b2197c5e990b7175d2db68178c1496bb20e464249a784060da22dac6c3207915d623984750686107c36588ed12b6330c4968cf520ea15d43f587070f7d14163db829e83db11c40f68acb127214145d18b7b1192197c32d876916de2e1c8238b968a0b107c1a181ed15963f041b28b0d159e29745628d6b127211cc23884750cca264c464865f0cb614143b4877b00be1aa40b785b50cb6269c37b8db119b9269e32f86c30f7a269c81e8b6d199a2f024e3c5150e65269e45e8c0c8f7b3024377d03d177517f608481308a0b2b2c49c84711192197c32d87690a0a16d65978b3b168e411c5ab4505883e2b2c7e08f1f03fa2c341a18365205a355c5678a5d158a35ac4f08acd08e611d428286a70dc6433c67a894b11de0ff466189b3107e0a7a282c65f08c211cc23a850519ea261c66181d10d9614ae6d886f68a0b197c230847308ea0d0c20f850511de14ac2fe883f0dee41d47f7452b92a2330c4b7907501ba02dc0598a2b0f760ff2282c65b0cbe11cc23a8343083e1b2c374895112c2330c4b78a1320ea03743f5800b016e02cc2828a2b07fa1ef42da41ed88e611d41a1841f1dc23ec446b86a7129207b47e089391aae3c7c8168365161a07f467a89531266285c4b786e30dde264c32f80dd001602dc51580030a56330a4c9cc610bc722f463d452b9192196c3b4852b132625343da88ef0bc62b724a4c41f17462e2c6f0873d917a2e4a0f6c1ed1b4207b439e865f16c51cf60f68ad9083e3b847d8847308ea0fb408a86a711ae197c3718b6918c223bc45e882518f62d743fd8c9319ea330c6ed90b1190907b620f81ed178e2eec6f088bd177d15460fe8cec83db118423884590aa207b45a190b71675154657f90b715ed07b656c89e51dc21a9c20f88d71f6211cc23a86650686432c37188ef129a07b41fe82c319ea254c66189bb151a20d414f87fd03de364458641ed91de1184239847108ea0d0c20f90cf139e272449d8a2921a2080c3fd82c903da051c004800b0e7a376c4c989c71292269c11e85508e7b021c4ad8993128e1cf42a841ed92f625f44a389a312a2376c2a881ed0479434667a8953126626844e08cc3151a25f46ed8835028e0c943fe8009040e1c3c11e826aa19f0d0c8168365126602cc4be8146a1972b644f28ee10d4e107c46b8fb108e611d41a186e311de253486583fd0586254c49989bb053e4336004800d0c45432e239847108ea02fc0a3897b12fa251c4d1898d12a224cc0068ddb040640b4164823d139e24ec2a8c26b04d2154401b50c986862b2c5628fc1145627841fc83f703de1eec14f805d0406051c863c0d306d1356681682c31ab22722709cd551bfa411c6dc81070206384c42c8019008143163dd829ea18703641b450c18d961b3436190950ca22f8a84ac6a31dc22b2c7e08665083e19443298b6317462f1c6618979217e0e6484a50bf868641fc1b280d3028d42f668d8a08a1771a8c7708acb1f82118423884590686107c1b280d70ca2305485ccbc7187e42de1e4902ea16b1bec5fc50b397f220a45fd50b18f1a36e2857c5370ea942b637f86fd125142ae30d861d125142a60fb82b4a14f27246d68d6b11e61b0c32390530212305a829c9d515ae0dfc82988f2a14b105484250a39886116c60c50a19452299c38f509f849e14fc83d509d813e028c139509b826e1a2284cc2ed05ee09aa84bc2f31379137e26f8a38a1270d0c5b18ba32126272467289e106fe3fe405c83f8a1270d0c83f836501a62d8c5d18ff9212627527fcc37f1f563fe407e5095a07a3052849c9e307f2366c1fb43138626194461f431395b23f04816907f0686355c56f893f15ae278c2308415210212ec1fc83f71e3e0d9418981e301a619440a38b6312f625f449689b9210e0a7a762cb7d1d8a2dc2848c4fd0e49423e0a38d49053d42361f183cb1765422e30386f6a113221c44283151fb1421e30d87071455421606b8a6b1b660d92841c2a90fa5420620a81c7097941fe1a1841d20fb03641b24fed95be24fc56b89e315b23f041a18461082a0fe41fb8365097602cc0a382e71fd941ee00d8017008541e61b2816907f141de3e085a70f8d41d64bc89b5053e0ff40598146a0d72ad455f8dad13c624fc83550738fe2181c442504b840e1be46c68845209541c60e886f6a0d70d0c230841520d5378610387751bc23c7a837cdab20db081c392501795be24fc56b89e315b23f041a18461082a405a6cdc2f31b35)) (q (ReplayFast.packedGroup 6 0xebc1cc8c1503da31844e38c6f21e243a24e3c6a31dc22b146b589e1083e0d0c85c88f311e20fe41fb8d9d0d861b34179909483db1bbc5f18313000e0ebc312841f0686271c56c8ad71f82361c4f18ee11f621a9c0f6910921aa0fe20f6c6ef06262f8c0038399075e2f1c1ca81ec96db25b406e49c78dde2f8c189800707320ebc4c68bc7072a23cc0f6c45916d9001e5f1841f0686001c0f68c611c1a1a8c7708ac513c235ac1fc83f711e2271c479400797c6001c7f08ee115963f0458685e2938f0bcc86046ef8dde0ecc1d88baf1fca0e5418989c717b244cc87449c78762436a377c313083e19443778ad915ae3f0449c8d871a8e232446b81fb0e321d5c3ee8cdd17ae3f444e38bda99bb0c4c3778ad71b0e3b843288cdd03da384c6954cdd86261bbc56b8d871dc21a5456c8939000e43ba377c3130dde2ccc5778b7319ba23c44798d9d0d861b346d0865f11923f443718baf207a33347708bcf17ba2b2c39d901e9b43252420f8ab51b0e3b8446b86a7212d1bbe18986510dde07b48748e1318ad07b67c790bb03d91bbe18986ef0d8e001c87590ef16162e3c6d040078c4a07b44a4862503da001a377c625083e378476c88f303da43ac34a8ee1159624e487643138dde447c7e18be319323184189839507320ea41d78c15187e24548898c93178e30fc56c8e97202a3214417913ca0b7180c2c1501598c22d8c58f8be315ba297456b8a370686416c63786190d2228e488d9014a0b72f1c61f8ba520f244ea189d11f0dde3f0c6308b63163e32645f18add14ba2b5c51b8ad91f820d0c83f831320d631bc30c86910ca628e480ac6710cea050c0a0905b227d0c4e3778ad9223e3f0c6308be319323a6c1a183130d86194c5e3864f2222314460a901508e244841be513b82120f245d28b21205e19346e9838f0912427a189cbe318c21994189891519262b6474b913b190a40744178c150ca62f1c89ec3c919262f8c6428765021244f437c913f916e31ea89ec74104520e3a89dcc6115b23a6c1a18653178e193c80a8c509f873f0c89cc65118c53f0e56c8939222e0ec43288fc2a26f148465c50159aaa411c80a511b8d2e446a89acc8d0df631ea80ac0f5202a3052897c46122471054535511f8dde2b6449c88b917ca32641d888c90eea447a88dc13f0ce91bbe377912322363b64897891d182e197c5e483c917923b6460b88f3226711648175131836a1a2a897c8b90ddd41c67ec9070a25b07444a88988a25740f45e051298ae21f42893c24b0715449648a8c6c81df05fc06280eea2371bbc88d912391723262890c2331909446e32f911aa23f22f463e511d910a22341648320a2371b0c377865b11722f945e48c53076240f46668c17190e11c488cc769046623246738fe2a1271e1c6dc4d9b86860d941fc83f701a606846cd46ef8dde41ac88d88f308c2424c6318c33122a317c76c8c0911de20bc62d8bbb18c2196c8238c44a12723cc23088ef1db2194464c8c15178e30fc48a8c93105e3214327904718a141ae3638c571f5b1944637470b8b6633d2377c3ed0dde1c2c76c8fad1c2f1944604470ba232446c36586cd0686385c6318b8b1696318460483b108e2334c7e18ab5156641ac6d68ce518663fe41bf8fe31f562454004800b016202ec1198cc318be0d9c51c8829040e1c2a70bc6cb0d9a1b0c332865119323054238839919a6424c20a8c3f122a324c4178c850c9e385c32246ef8dde446e329865f18c138e61a1841d1c7142961a190a4a2332f8c88bc65117ad1bbe37788f311de118488b8c6318c22eec619891518be196c4178c45208e316a88bc8f308c242e622c90b8a22b0a443e946ef8d861bbc889c6c32223194481e8bc6a173194485c510f922a2c72886c915187d442e2f990f2a213108446b82c307ed441e23a8473198544163fd8aaea2070d2480a510188c243da87fc48921e543f63ba8feb917a2fd21facacb158a281c33a867102860fd42ed8feb145543ee2da88f2a1f316dc30950f78832073c25e50f5a07a2fa41a49052a1e72de400b801b0032298a695c6a31a5543c62398475068631846378fe116c62e8c30c86c71dc22b2c5628acf1456281c6b58a5d0ce219d447785db0f72139c09f896112a2289c4c4858303a2168437b50ef9192196c3ab8769188e40cc63450ed9192197c32d8769117a2efc6068c49208e31d2875cc6f08c230d42388c0b08b2197c85b8bbca1d31a543638ee121cf37bc4794e0d8d463b845628d6b0ca238344794f8fa1ce315c63086950d8e3b845658ac5127235ac46488ef0cb61d5c3b488251f1e3112873c47308ea0d0c20f86a31dc219445658ac518de2c7c5b18ba31f82281c6b586c70c323c7c1b288ef0ce228ac0fe80d30bb6139c66250e5833a02e40a350e38df21d7c39050e1833e433a86fcc65083e378486ec8bd18fd436e1ca8b751fce3f941d98baf207a40bc36b86d30912006c00b90d98032294a86bc081053d425e1a18ab5156636b44f18d6b1e3e0fdc47882cd212d435658f8ba3129e25b445e8c7b040e0da405980dca0f340bc36b86d309123cca6acc0191529263660a85b5178d25261a1841f20f1001e3328343083e25245658ac51f8227846b58d571e3e40b41b283f907ee23c447981fd01660bcc366814712f625f44b689b901ba0a7c3dd8a2b131a) (ReplayFast.packedGroup 6 0x269c4588c9a938f297437b49a78762194486f47b9800e32743dc8be71226310c4888c97063e0ea420a88b118fe081c5648771139e36b449d89ff04e62b0c55c84c3207e011c60c8bcb037e3a324c4c64f18a9261e0e780dc8f73001c64d87b912931944632487d8c0e16c444247b9800e22e464e4505816203f2149c6f91911099e175827083df07bc28241ed840e431c85641678fea2212003c007068607b420f816716e62ccc4e38bd70d463b845658ac51f8227846b5826721d20fe41fb88f31b3a23c40d082f30d86330c4bc90bf05262f8448b8bd320320e5c2bacbaf207a2f3a149c82517ae20bc5ee90710c9e2f52133c47108c22f3c5e9891717c2099c361903d0ca62eba133c8ef0c9e20944178bd520e22f72132cd8713a9059e0f6841f000e0d0c4e3816721d20a4c48b82650f721a8c7708acb158a2b4474d89e11ad624fc1fc88f31b3a23c40d086c30aea261c0518b831586099a3dcc26521d230cc62b83a9202e2524479907507eb1b0c3de4265883e0d0c13283af21d230cc1fa901711e50a4e874841f06860a4c3dc86c30d9a1b2c43e86a31dc22b2c5628d871d3635ac4788575130e099c1cc90528aeb00e401d8b2f070a15d24c3c343158a27841fb82f307f22b2c7e090a5010e254466189bb12fa432430e90ab028e07f4861487d85261ee436190e918ae1ef41cc894920e91ee620f88f315ae361c85d4293a1d2107c1a1829311e60fd4132c6a304ca1ba66e58ee087eb0ebc1fa834321a243a45838b4b21950a4e1d783f50686434420f8ad915ae3f046c389e3214a09946a3902d1dc2235c1fc83f718be07f435387e112a6433c4dd90d682cf107c1a1845908c2059c6198f6f0d463b845658fc104ca2edc1e8902e84cb0ebc714416788e2245c0b386c305261ee43de826704ca2cbc2bad03d1675099e5b7903d16f5099623886c304ce0d0c20f8ee115963f0456289e1159a256477b88ed10fa09942ba87f706361ba4445457586863b8456289e1083e11d406c86cb220e25e436380d3028e0ff45658fc1214a2b344ac857503de18a45154267982640f45e2426586d2099c13282070dd2223486d487d8686107c85286c71a8e0d94816907f03fa034c2ba47b98d461ef2149c41f06860ebc1fa829316961a8c06b8ee10bab372c1b243f58ca62e2a149c343075e4344363841f05263b845658acd158a3f044ac89e1214a351c1b2902d14950a4e1a183af21a223b436586a70d461b945838e1318bd059e238841f20f242348608acb158a2b3c74b8d6b14ba23bc412909705261a540b3803d16962d7c8758aab0c9e2d5c8388b4682cf2b146b588ef06862b2c7e090a5159e297450389e108c211cc23a88c502ce186488d83f5145619c44c490e109ce1ee40308fe9220d059e4778fc108c211cc23a8c5f1cfa20d40b34293a1820d0c20f8acb1f823b441498b4b16be43ac3f782070ee20da4319906c852743045678a5d212e2b146b588ef13c22b2c7e089ad08c211cc2388475083e0d0c2ea805d00c2080c4d3898721de034c327905d220e25844ad912d12f228d44a389a30dee051c01b860b07fa20bc18d887d052608f4136505d906a210c6098bc5189e411c641498788e2116435190ec8bab43045678a5d212e2b146b588ef0686107c5658fc1214a435487785d500be03641b481fd040e193c4c390e1220d261e5218a0d215628ac82e86368bab23bc1a1841f1f824294230847308ea2624103836901a618a451590ad130e441c0e885d50ded2626870898921b543be238845921db30248178bbaa1ab1aa486a50eb91622d4a84bcb8b0d46425a870c83521b722c463c50d58d4e1a8c806883518bd430620f90bb9dc2235c3518c5f0fde3e7285cc5250e8941e620f8343075e41e45658fc1161a0d9406b8f9ca0f30d0c1d790d108e6107c77088d70d4e1a8c34a8b0717162d2c62f87e10fee40344a98835137623bc56c8ad71f82278c6a390e120f139ce42185251ce6376a853c31b0fee221a852c02900560da2709d107201a384c18d87f7139e3bdc4454a4b819a07f42ba416792a2441c52589b5214a059c89650a58dee18243315097814a028437b50958d2a3b827ecc0a51fb1059e02e834302de059c1b4907987fa07f414f501d914e1c8280cc3ab21493fb609881331b3706140ed41ed800e07b44578be483db001c1a189c7115e2d9c5d38c6303da31042308415075242945e490190d8e1b3436590a70b6a41fc60b8fed19a6414c4f18d9aa033361480e41ed922e32540f68ad91d2e4064361906b122e325432285210a6e321c555901d916231f280ccad90ca62f2483583e31d3641e480c8c87203a305c4588c7d226e3c4280cc343208e355480c8c16a0f31164238902f182d07b648b8c9503da1b0c3298bc90b6a305c3228cd3105e321c29b906aa0e31e446dc4b25939e346c55541ed922e32544798ed911de116460b81ed104a20bc6438b2520d7193c6294b2597522c943c8874d0e9e14c429a824f04a22a8c80fd07b02160e3280cc0f507320dfa80aca170a51262666189510d4226248384fc38fa2239c3424f8f8ca630ca709c3af1c7240b467a4e0d882a40626d0c46111e533762f38614938f22cc00349a78686106c4d346efa07a2f22189d1310d0907b61e58913182d001e18988d1123a12b43778be3000e)))) (q (q (q (ReplayFast.packedGroup 6 0x17c42fb88250fa946ce00a801300220d241a08a4f15ea46c621b84088fab00bc00a8013002200cc4848aa3235e330446a8395074a2b345788ef70faa0a128d7c01500260044347868516a146b61428af0a357209c3808936a3530c0419d508188be42028d3c4751f4d469641a86cb11dd468e36a8a4ca343091c8cfc32b061d46761228489072145e600a801300221e1c3ce917914bd466e1048362a33308242128362a32f11dc7d588f0a32b2b9c00a8013004a0044412884d11e223bc52f847722a21d6c6e3519385621f4a8c8c46706f9463e32a8b04a31b18d41b35187805e00cc8c3518b8ad614dc58a51898eea081c73cce791191461e19b828ea30b197c54a5183a0ae2654105518180d600c401781aaa2ff1bf437f8926a2fb194c58445fd806200bc2fe4ac3863e2b0a8bdc791162906ae09a81310356076a66ec035005e01bc2b58cdd0add45e61198a52a2ef24340f6517581b245ce27f84f919d945c65148ac4a2df17bc345516d835e076a778c2091de1203e407880d00ed22b61bf89db115945ae0aa868aa2d3102c16a8410a2cf0d043ac86f91b1a2ab41198a6708523514672874107020df40d189f4a2cb22146b288c885df0bbc0f4829ca2c710a41d4820722c1433e6d58a9c9de71bec8678ef2a2c33b447e0915f8e3e45764548362a2b7125c20451598b461402812d0cf0e391ed651b8a390cea19e427387b50d9e169c81251578d121a340c785bb00ed33ae1008ceaa29f08a47804ead885e1fec46b4e2d8dfe0d1451c45458fde1be43ac882f1d5a23bc2a2873f1c5a3a5c54f86e5110915164178ead11de1d6437c87ef0a8a17748a78a9f153a3b446c3871d11aa136480a85af141a18bc2805151807a45428a7c82f1d5a23bc2ee8545007a23c48a781a70eb21be43f790cb110a258450d91570e3a29b456686e511a9455e2ee915589b214a2756c82f0eb21be43f78ad915ae2b6c7688e971b0e3bdc6a0871d1aba370c75688d511ae432c44382cb03c216bc174817919ea254c4e0899b0642333c1054545905e1d6437c87ef22a623bc56c8adb1da23bdc2a2871ca2a7148440e515199ea45228a7c82f0eb21fbc17a82eb1b863af4443514d8dba21a4481514b8362044a8a4c5dd034e330a8a3c37f05ea0e028a2c0cd068e0d928a1c42907563f04768836b06c6035406688a9068a1c7c39087f90ff613d467651418f3a44fe026856a99e71c04679513d8eea232289dc01900360102899c6cf1bb537861d88de0a26321343a751218efe232288fc6cf11dd444e30c8674a21724546194d1f9a3e0d9287fc1e3057e0a7a87ec76d17b543ee0f3820c9ae735cc56250f58e0628aa878c8b31f3943be3f78884a1db2b145038670a1d727a456850e18ef62cc46ad8270a1bf050c09f80dc9c530eac71450db8aae13ac28c50d78ee23bce1038ef2a1ab392c868cdd11cf9433e5368a08a1970294051888ca19320dc47850c7a13a081c5c950c38df628a285dc27304de0ba419250758e0228e280fc343083a430a77cc4ff0fe241b2691c7df0e390c561d883a9187d098e5648c6683db07b46008bcd20ea28d4131891717da118418a86c3211a26bc5688d87127e348c5d8903d21ea0e7c5f44315922e2fb4230831511e5385637884bc9a470ed4880431595ae361c84689ae84c728d483a88d103da30045bb8b3715e62f3448f8bfb1c2a1b0c36686cb203e2fbc3be860921760c5479690c715962b345628d871d363bdc6b588f1104a20a44178bf917ee19745d890fb21ea2fa43228647069214f429f80f5020e040c1c290f314c6098c1578d23111d0c5641b83151df142ee361847117d240f485d50c7a14e43044a586a70fea2352860c6a920f3108c46c501f8c8a191c29085370a6614bc5fb882f20f211642388be90796044408790f3224e298a70ad07511a2247c0f68a3518022fec70a864f203d42fe507894ea17719745d850a78842405e3fb88d69c2b2fbc70a901711e53ab66e187ef1d5a350270ac45908e22fa41e58e1511de405e56b8d87202e4236351901f91662fc280bc8b1169938565bc8af5104a20bc5fb87910e9e1d3412782510a6214d480f8042946b41d446881ed18022ff448e8919202e423436189a717fa2f3485d8a35156633946b588f11c2a2fa47f28fe30466429a70ac8251c2a2fdc41c8bf90c8a191c2978533021e044453190f304960cbc24482af061d42ee5e68769214f33345fb508da02e23cc56c8939211a28d65fe8a351799405e5fe9017214b197c5d84e1596f21e3429b8e151cea19340878a62a12f09c413782c5064942365fe8bcd21fa40fa83ac1ed17fe22bc83a4ef99df223c283cc8f115b23a5c55588b117e941d60f68bff17fa417645c903f8ca22fc2816c48b21fd405e22c8471216e2fa2709c705045a1d026fac4ed0b72146251ac8c9072a3f941dd8bb1205e40f4084848b0912442c32449a78cb62fba3dcc6c717e507b61a18007164e2dac5d58be70f72107c4d38c9b1c260ea41d78c43122e325c51a8c7f040e1dc43f788d715962b3476889ad1f823bdc6c6906d0e3e0da464486fd0dfe22cc63284fd09fe07b406c80d318aa25144968791006e253c853831b104a37d41364fe9899640ba763cec70ded384e5f389a7193628d463f8b0d1aea2b4477086a3149722cc6324a3597ce) (ReplayFast.packedGroup 6 0x36b45008ad9199e38ac1b18afd097a23cc4788d9d059a16cc0b982ed033626f266ec3030fa5327e15887da968b0c342544b1d8562340a58ac25f15fb10a425d4a61856e103a2a8c2030aa11ed6213907c8f370e5c22d8e3681370c1c04d8865056d131600a801300224614459917c8067005400980110f6a2c845a28013002200543da8b21006622cc55440338f6a2c842628b29002a0044009864f14ca00cc5308b10806700d401780330f361ccc2b7889f19b9298600a80130022245c0118cdd0a8a45ea3eac5d511ad1ed63ea8031002a004c00880330f6a2bd421b837511822bf244ac2530ea91ed63ea8af9098a2ca401a802f002a004c008803314c2294c3da8b11193e1d5c3bd877f0ed21ccc58e8a65162a424c44a856e993f2be42628b290faa0054009801114c2294c3da8b11193e2a8c45e8b09073a0d0401a803311922aec5598d1b1ad633948c387332346297c1198381237220bc58e8797231d46e607a88ef0e8a1b0c290864ca34700cc57c84c516521f5400a80130022298452987b5162200d464f8aa3117a2c248c387330f0e463a8c3c39d11922ad46c387dd221f1a8c46a4e49907e3cb264fc015002600445298c9f0f6b0fb43da8e4913d6081c3ba839d068212b44648ab5157636ac6d6893b06ce0d8c0ba843500c20b1c1678273231241b437e865b1416250c01b80d70a0139260088013002a2a8c1038775073a0d04570802511922ad46d6836706c6443c8c486ff0dfa249c0698e48a21f05d40088013002a2a8c2568ae7004a0b3c21a89ef12a61fc488747b5840e1dd41ce834107da12b4573802511922ad455d8ab3157e36ac6c38dad127635ac6728ead06ce0d8c218918b19ea252c4a789c112ee283c8ca87b501ae03340a29187114e462439087ef09ba14047e68f8d0649465623c837f034b0694479518b8ff241b4574c5af11a91ed61ce820706821dd44648ab51b5a0d8c218836707da25dc57487b515e302cc0a247b5873a232455a8d871d5a00941a08dad06c610c457388d50ff2253c4b68ab31ad62aec68d8cc1163a005400980110fca29f48ca87dd08260d9c67280350062194455480dd016e02c43da837f149a11643e8840b0d021902574c39d040e0d043ba88c9156a36b4574836694c329848d18af0a30f0d045708025147238b437e892701ee03344aa501788120c0c15b4b05885e405a578ca6115f22bc400a80130022196c32f8a6515da1e8c8c34af1873a00540098011004633045888af1160a22f432a8b0895e300540098011004633045888035005e00cc3ce87330fba23545658939196e462a530c015002600445518af10cbe29828dbc6c711e619d422c91b5826e102a8d6c435126627b2578caf9073a00540098011122a008c5788cb1193f22dc5884af187be00c40178131156633941ef87d5087a2be41ce834100da01ac0178013002200cc07a837f07021164114840b08120a140d882fb02c20adc04d86d30b261a143588af08fab1f5464f80150026004454a8aa31f9f19447e7518787be461a7e7c01300220054724c8b91551327e0088013002a1f545a2c91315452bf61ea91ad16112ba601a8031002a004c008868f0c62190455447d5898a2ca457e8af9002a004c0088ae914c6004400a801308e243a4526841f11a21f545a28ee08fab11c41a4806b002a004c0378011158a361c6b589e11db20fe436181370d121b0445987d520a52ba600a8013002222d44608af11529131626288ff0022004c00a8909098a2be4486890f152a008c36a8ae896a3136c2c04ae98022004c00a8aa300d63f3c5a88c9f1c922ba4018803306ea22fc1ca8cc116213926036806b1c92115264fc0150026004466a8ae994c60e748da47d5873a2a52262c7d515f2004c0088015098a298c574806d00d601bc481848709222424486890f193e2a8c54a8023073a194455488bd16223304347868916a1131601880331206131426383748fab1f5400a80130022243454a91af95ea39264608af0963324cc4f684328fab2be400a801300221f544868a950922025c037839d0dbe24244878aa30046185472488c9156a361c58c91af16a246d66608b11117a2bc28d7c015002600448d18ee1149e45e60ad91790d19468e00a801300222d1634786a3168a2aa258cc01500de2c642cc91af1ddd392601a802f002a004c00887570ec21de458a8e4914c945e63e784109de71dc47794af18ca22c223eacaf900d60054009806f00221f5404c885d060e219c435859922f22bc445e88b7161218648d18a4d0d821a128d9cd1b157632da8bccaf90faa219c00a885d00de02642cc830b060245e28d6c65914c145e658880150022004c01188fb22f1468e00a8013002218648d14d9384660e946c98b30a2f300bc00a8013002200cc484890d15462a548d78cc1072a0e948d647d5904a005400980110136216c2fb85f110d2219452f91790fa92bc600a80130022297c58c8701002a004c008802300da00d403780331212243447e8aa3103e2a548d987330ec246ac5158af1153e1e747a08b04a2f32be458c8701002a004c008802300da00d40378033121a2a543b089091546207c8d787331dde2b2c5668e971dee1d047a0917914c91f563ea890d16411f5604d886516320054009801110b6008c58887df10d2297c3ac8af904b6)) (q (ReplayFast.packedGroup 6 0x2e8492d88250746497c5598d6b156a36ac4628467095a23ac595809d15ca35449308b990df21d6c421884510722e7493187a3171249ac5d491f31f5237a479691ef085610b44a5526b8112022c0468b7d24ce2e4440287d10fa6165493486890d8637a2934c08900ca49a400e82b302bd49a6045806713f6057415a52678d8e37a2932c4ef0a81498e05680ab114a201448e5261895a23ac05680ab0f1e2294470891ca4bf23243ad8773173242c45c4525b96fa02b4053925b174a0e8c6fb8ad9127223243ab875b0ee62e645c4925d8a6e15b26fbcdf716f9496e5be846711e2494c5d087a116fa119c56c925524b322d45bc5255a4aa495e4598b8ca4ab3a6c7e080ab014e0e5c1a091e504520a2414681fb07ca3a845b8525390ee12b447589211166494c5b883e5116a4912929c8b324a3194c5c6524f82e612f2926c0cb06ca03b45bc524b86820d92924c01d02bd491e35688d8a48b02a40538065026a04cc06180f0a4870e8c1c15157862e455a920c7f7063a221a91fc7dd0fa148f641b923b88ee23c291cc84511e148de56c88eea46b106446b45d38ba61784442523383f63502918c5950d0932ce3c48cb2a45f0c7c261522d859212ea915c39304fe0e32914c15d081d489e3f2871ea44b3b9c5d252239466182a908c7ef24221c72910ce970e7d487e7e784bca43b1a8c7774cf18ede33c290dc15d0d1548667a086a3153a361c77752178c1213f444290cf0e393a2674492159d3223c2909c84f173948465368acd11a9483e05480a7078604ca906c72111520d9a905c4ef0fa109d6240827502fe335213ac8bf00e212041df83750716102420581f702fa088413a84d4a413113c66d52078fbe1efa902cc03185e3b7c613516d871e45b41c6520385661f62900c43f088201da67ec7c905be33f46ea51ff893247f64338902a1930bac86451fb91aa23643fa8423129533c63ef8cf0a09f187c8274ffd8cf619c40cf816d1ff947e67688fc122ba1c828fbc78f23eb091c3a751f38ff239628f8cb7d0032005c00d8aa4a3df47bc37188d8a3df2b4449f86eb097947b64788d9d03360bb466151eb805a00ac39251e980c62a3c3fe4e4b9962348472551e7904a37ea8b7d16f0d1147961a0839706f9478e4138bf8a2af0c744de40118022455a89dc0112275203e008880ea13f004484f507b802241ea7cbc0111f2d3f6e0088fda812300440484f9580223e524a0c0111281023e008808e8083004402040938022024a021c01100853e160088f84808b00440224b3980222ce240cc011103137560088dd49f6f00447db444d80221132682c0111a0901de00880769a0300446804cdb8022336a8f0c18f030610328b3c39922cd3e4e6c38a3911aa3ec426e86a70d463e4a8efc5b90b2d47760c0815ea3b70b4c15a51d78022475a7a3c39d06823d1c46451d98ca22aa28ebc825105e2ce452f51d583d208ea675c42911bd2bb627f84f919d52abe37c8aed0bfa38dc8ea45fd9a822abc2fe51d5a06a330c13582c919e938de11890990e812bb610285fd83fe33b2017c3c709023d52012c201068a0d9a00ac3c70721004e088838c802300540098011005e38dc01780250ca62bb41e885fc805f005400980111552009400a8013002222cc54a865f15da17f408483c9005d1ba63748d46a327218c8c951d38ee2458a6dfc78f1b7d4746212820906d5473e36b8646a39b150432651cb8632081413551c9882a0d0c55651c782220e4a8e2c43101aa0daa8e1c5450045337612a830b19b9470626a88a3123146fe41c88f0a37b13d437e8720a37708a46f351b98f6a252a2fec5fd004946be38187051259468e34285f70fa1463e43286d91205066e0cc819b11e5461e1c4864ca30b0bfc19e5181912e240a8bec3c922f704246e0516d8612095283ec31f08523d82815c8d71f9f361c4ff4b29868e28e2588c2f516212c860f581e106c52c4617484ba96030d3430e8a3895eb1a6c46c4025804a2bd458088b516412c0601291ae95f318244464955884a40aa262c499081101b62128363058a12ea035c0d312a900ce3518ee08063213c4914025806613145768025020e00be0358031005e00d6096916d0c8d00962628aed00662c0457c806b006a00c40178015002600440ed806d1652119c0128aa9117219040968aa30d1e2c2607a8eae804b00540098011004a38da526c6a31c5500960198b0115f201b4594846700d6076c2628aed06820e5c018802f002a004c00888af025a2a8c07a802506fd01be3c7874e80db1314576803300da004400a80130daa293457c834116020e5c0378b090d22194459088af116246045518b1107ca10a476a8a5280df01ac01a803100de22e435f86409c6f194454a48ad86820e5c22d88ac9a070ac4208409b8c86159a036c06d1f9e026a573c99904192b862ee873e81372414590406d806601ac0ed835500da005400980111546115c04d8033160210a42628aed15f20d041cb8031005e00540098011230204b407a8ae1152a0dfc4ea8e9b13b6361c6d68a01157e0d8c25e865111922aa437888df117a1c645884ae180662c0421484c515da2be41a08397002a004c00883e514a60dfc74d890b140240c4011409b80662c0457c806d002a004c008845908b6293c204809b120500962148ae715c200944ea8e9b1b0e) (ReplayFast.packedGroup 6 0x1960328b95116222f49124b89877e12341c54b8588e23f8a5c0c42916fb0e5c75a4b758d2a26ba5b8c1c719ed2cae1a380dc958703341b34527892e0e2a056c10907860e3a055c41f0fa902a606b839b06c9023620c8ac281171b2c6ed4089883e235a034c2cb058e09aa032c0651166019445a8069175a01944828ba9171a1a8c4858ba1121a2e140548d9516e2022c044808d21e6491467583e51596474c5ba40a980ca01a45d6890517521fbc73f40a7928600dc1384065974a0194773409d9a9a159a033c92d0a4e1cfa032c8b9014e2e946ca8b71011602240468ba9013a21dc3f78923015a43cc032839507be0f245ba8b7d040e0d040338ab51aa236ac6d68cc120da0d9c35184f3019619045c64065813a21dc4918ba90fde01a45d680ab0152019424384d50826019c55a8d8711ad019e046808b011202b4879809d174a32c43288e5c80cb02340458089015a43cc04e887712462ea43f78ba500d22eb405580a900ce01945c08455083e135446b848d15962df449c8f72815b3ae45d2409d974a3ae45d08ba9015a01a45d68b2b0fca243c5c2808b01120234879842900d22eb45d0890f170a2e941d68897014e36545b8865b17121e8c8588b751732081c7a3809d16f93b1615987d2815b02b4595c069175a243c5c280a7174a022c044808d16562ad46c38eb9199e43ca056c069175a02b405587dd0fca484c4524eb98ca223045c64ea98852458c753cacb11ad3a965368abb11913a8e120838a9d2300740784e6588b63992747cdab1b5a457a745c4bd09860bac1914d95a4a222cc6ca4e8980421472736c3410701399e27e86a3242138c637f81e10e3d381e2468e189b2b197c5d24cb590aa381a034c069196a029e5d2877317121d6c5cc8757015a029c92e4069996a2e940348eb8973b211447882f51c6501a67188ab319ca2ad46d68dab011a022c0448d9521e632d45d28069170a02a405386510cb635445c68b891d263a445be83411cce0f7c5ba820706ce032c32088b909e62ea439290e30fde1f945cc8ba120ce2e72733c0ab0152029c099813501ea4934769837e9c63023404580891b2a43cc65a8ba50cbe2dc47188651119239767488b8c9c63365465a8ba500d22e1438680670eae1dd45ba83df1c6239b26caccb5174a01a45c28d95171a02a4053865f1dc5365665a8651174933e674c88f6996b495c65a8b990c9e3a9c5c44cb580d22e1465a8913175132d60348b850a8a399a373cecf11e101a60348d950dce01a45d28cb5173220bc41c865f16e23a3c04ec10901392b9616482cf098502763ad8b2b156a36b46d586f90152029c04e808b01122b94046812d0266483c06583cd21e647445ba82072312438c1b585b1084e10a48244cb5974a01a432f865b16e2411c5c449fb858e0c8a373c0690dce1d5c386806713f632d45d28cf917321d7c5ba83cf1cba38c6935822499f332d45d28cf91d4e2dd43bb8b88996b1d5c3ba875b0ee62dd45cc8cb5171127ee3ab80ab014e22d45d287750eb62dd45cc83c11c391b9e7188ba516562acc6b588ef00d21b9c2308b811c622e9459584591576346c6a8808b0112023436186c717221a24342815d1d5227ea719c6f90e8127ee32683930a4213bc114874513f612945cc4e3180d236561bb88b31b2a2e326fbc22703f136563298ec48dcf1b9c5d2808b011202344788ad71b0e22bc45988b517522e3452690f28dcf1b9c5cc86f916562aec5598d1b1ad61cfc5bcd15311ed1b9e03486e716ea33e45d288f115b224e4595ce8f11911b9e4788ad915ae24e46c388e9174a1b9c5d48b2b199e4962595c7ef17421e2c7854a358d2a3c62474c3b722791b9e45c8ea480d32df49298b75073e1b9c0348ba5227a2acc6b58df6919f1fcc4a5482188ce1be43af8233242a1d02034c8af00d11b9e0348b7d24a62dd41cf86e715b224e489e8ea28dcf20940348d5124a62df404588eb011212b4254808d24ce2e4437386fb1bd22e7436186850d12165493487d3117622bc4748a351c651b9e3738b9900d2209445784ad11d62e944908b7d24a62dd41cf877511922ad46d58069015a02ac0458089011a22ec87991890fba229445c8e3117191b9e044808b011a2df49338b9100d220949298b75073e119c47584ad095220bc41c823317422e7440289110fa21f4c5d2859524be49a45598ce523ca3f8c5bc8d95170101a65be925316ea0e7c23384ad11d602b4055808b011202345d480690dce1fbc3f28ba1173a3d4c4528757123a3b243c588cf0f3e2e645c486f904662084421884516562b649338de917221b0c34292650c892cae2338b2b0152029c04e8ae51d363a5c8c883830e860d2c1a680f50a4604cc4968b7101f2256a410c78b1d122e62373cb7d1752494c5ba8e8b16f212b447588b5123901a65d48b7d24a62dd41cf84670e1a2cac04e806715ca01a43ee882310423d4c92a8ba524be2ad45598abf1b0e35ac49f88d511ae3ea46f48d9d02f21a9c373842b2036130292acb7d24a62dd43ee92591d170e7c103834108523a2c6674f53904a21344788b9915b21be43af82331ea5494e5be80ad0156494c5d0925b104a49845d287a1114a24443ee8ba924aa4962936c6951be2499a92ac46724aa2b2c667526b8156029c14781f30519498e147828d03e60892930cb7d24a6))) (q (q (ReplayFast.packedGroup 6 0x49fc5fd928917ed49fe7e08d2b1e6a467493f8f8f9f1e2eda93fc4291d5e0e5c22d8365183e035c5da520780ca005c89d51ff90ce240c18287daa2b301944598d2b0c8e03d448688b1116a2fd461b928f207a041c0818c0d1d5e1164481920710ce44ea781c065116a22b4486927b116634ac46a8ac50c8e03d44588f0318ea43c45fa8c3718ce4a3c30c903d020e040c60683411d5e28a422c845b0e02481c6118c7723fe44ea781d27f116a22b4486927b116634ac46a8acb1d2e2334465852111623c0c299852f0c2a14742b7915918b6317c37c87590e7e3aec41287d118b9456603288b5116622b448688cb119a34ac781864701ea3b447e08e97250240f40838103009a44ec46a8ac522b22fdc61c8c0f17ba10a41038b7ca2b31be4945882512061f4424c915923c54a0674b88b3115a34ac48688b525264a5437c87590e7e3aec41289030fa211649078bf918763abc608527f916622b493d8d2b115e1ae432388cd121a148445888b500e601d422b927f250214bc942928d012a06dc08381b1067a240c205882510e21f6446a8a771cfe2b2c1428e97251e4a2c948d29518b54a2e37c928aa51b019403988b5115e243403a88b3115a34ac35c8647119a22c40ed9287250600740878017044a4a342fd85cb09e62354565928f25223b4494992951df71be477d52958ca62f02949c65317894a4662d8c5f0df21d64908528d916622b469588cd121a22d494888fd093246145cc87d1050a23545658acd158a3b4474b8ef7251e3cc494691e322b235366a68c32a3c72fec8f18bf6a2b33cd4514861922b231a2947c8b1251d4a4645988ad1a5623344588903104a219c180830b050a23545658acd1d2e3bdc946928f977e194c878528d9e624a2c6418bdd0ee22212945c73f0ebe1d645f052898df21d6439f528380ca44ec7c2928302254a1e08180f102694a162ac855b0b954a0e9079126a503185c69685caa4ff494c2f385390a36172a93dc0650c8e232c48688b3116222bc45a927124ea1a3434281b1018e060c3478a150d82057c2e4927f0ade14cc297927b227549fe03288cd1196243429088ad116622c445a8f0318ea31e48788c49243231dc3e8920323fe17d400d8a549e073c0c93ecc5f24f3193c6274f039e06441662d90858c9e312a781c7ef0df21d64781908517e230cc6758acb159a3b4474b91631dee36643a18bd71cbe07ec1148311050d42163ac86f909fa4842781cbef186233ac5658e971d761cfc7818c4c915b22cc4578c6320d622bc459890b190e4414465890d188232544568c7124ea22c493888b50aca15bc93e85ed09de191c84286890362031c926803f24fe01cc03a815f08ae49e293fc1b1249a031c2cc8867120649fc24c882300e2057a842c647115e2434620890b116a2ffc4598c63116223142dd86c10b3201c4411927f11fa219c3e791e1249a30b40888107082a0d0c5d28bc9072e116c842527f92061f4c0db8305249949f63468685142a060c92986470a5e06c4063924d02be49ee01f9279893249de1568408a4eb49cc34686850306170436052738bca16dc30a527188a61a34342818324d7171436048ad916222bc63e88b517fe22cc6318645115a305c81e9264915b148430c87590df20d0485e8c8f24d6240c37c926f0c32191c07a88ad185a1264926864f24a6314a937c1b70c8d49ae2fa8867249a194c5e49269820e191a882c8b1115e31f44858c950eb2243462088cd11961be445a8bff1166318c46288ff11f61b7436a86df249a31c430c9105071a19245d285210682194c5e48a2913fa27243278c53217a323c92e8c2d15921e6c5f281bf1bb942f685e8ebaa20b03d4321910524cb194c5e451058c321d6437c902f174a0d044568c2d24ba323c41387df222244148128c5317ca13cc89f5261848a0e2a92fc1db03ba06140268130a4bb01941588dd4a4b70aac92cc18b08ad495e2f985e90bde159459a85c70fa149561868870a4a71b74928c5330c89493603280190036005c55152458ad615b42df851ca44b40645e452178fba1f445b05213836e2b1a907c065093e127400c801b002e3e12903c6dd120647de2fa8644a3b7013414751d3809a0a328e4c30b172946ae0888646a33b191c0888107231330248b3c65317652e560328b94a2bf019436f8fdf0032005c8f8804300820e4a8accd8d17b1452e3f79166a2930d5489651058eca46aa793c25d2209001e1aa80069de31ec4793486f8fd23bc2436c06502fe01da35ec86d013221ba35cc6b900e61af2896c25d03d944463b79216a20b23ac0f650a98fde3d82733c76f1ccd2bb60158aec9b271da46c9507b86aa07b2727c02b1c9d001e4758006a08b194c8885035807640d280dc3b123113f36050912c9f232c4c8224f738df6481a7a9c3a9239125561d489549df31dc477c4f0b8bee3e423bfc77f1f9939a63808e689dcf1d7c8824cf18df633c2771c85923ed3b4e01e91489d93217c3aa4eb9878e467275ac4db22b107be16181ee9cff0c0c8544e5d8bda4992704c1f523b536d6063914a9b2b15ac2f3856e9aa3019400c80170036297a6a6c8b321e22f5c60f8c5f07522d0267bc0650032005c00d8aa6975b38245d4c065002e006c00c8b38974b305c4578c149743038c0644b9980ca36d25cac01920f52e365dd88b91791) (ReplayFast.packedGroup 6 0x2fc44588bf5166e194c3278bb117de41c45fb86f9105e376c8ff8bfb0f3e3d247fd86f70bf6495c87981930dae3cb45f98a310ce2168430552578df217cc7ee8565009a13cc9524ffb80ca1b0c45a85fd180223bc8388bf7105e2fec7a4879f1bb623cc17c908d0f722fe45bb88b317e22cdc0cd8cc312f23fec87985ef0da63f747ca8bf3009a059488981ed017b02f40a24ffb837e1b0c0dc86d71bba2fcc0f69113017a3fea7a4c8b511e611643dc8bf924ba2fac4668917205e3d222fec90b0bf9257e0dd88b50f722fe43e887d30bde0c1487945fd916a22cc5f892b90bfa257c3c892b092bf22d44578bff11622fd45fd87ef0bfa49ec5fb86f90376423445a88af17fe1b7490790f317d2126494b45fd916a2fec4578bff11622fd43f7908d0d861ee45fc8b7715e622cc5f88b37121a232c466925720e22fdc93d86f90eb21b5436f8bf31e0643cc5658ac524ba47fc9088ed1140e2fac1a4835109fe13e488d8be90bfa0e2c1228bcc8f7322d44af8bfb12161ee2951c2910f811ee695992bd0c8e22d495186450a6643cc0d88c01199a2fdc41c88af17fe22cc5f888b117ea1a8c95692bf0f714b0677a8def24694afe34686890ae21a3c6988d2f1e314af645a88b325722fc295dc24305154ade086815901914a8e45a88b317e24ae495b88b512be2fec8588bf7116a300495b88af17fe22c45fa87e511662fc435188d5158a35ac566895915963a5c04a92b3107246fc69892ad08b215c436386450c8e2fcc29786850d1a060c06386c1067a011403a92a2a56f22d44578bff11622fd43f28c0111662fc435188d5158a35ac566895915963a5c17292b312be2fec37d8b7715e62cdc41288590f822fdc8df92ad034e1b2c661895b0c8a268c2908e691b4e1d7c0f4823921560dec8ff52b3916a300445a92b710722fdc959895f17f622cc5f890b12573193c5f752b7a11a1b0c45a88af17fe22c49568bf4a56b09443a752b3a11a1b0c45a88af17fe22c45fa882525594abe51c8ad711f1423645a88af211a2ffa956cecd1e31257e3d888b510ee4abc4af85f7256e1af443992b306164ad49568752a56f4abc4af85f7116a4adc43586df21e5257e9578877116222d45fa86fb115e2ffc3d888b317e2399c5f7895f199a1af24afc8b5115e2ffc4588bf511662fc437d8e6717de21dc02946ed8d463c6456689591a6e34c45628a071dee2b2c7688acf0fca1bec9088e4d0e3e221444384f903c60afc30182e71fb2330c4da8a21215624a456985810286034488d84230dda257a957d2af256f22d44578bff11622fd45fb854518021d643d8887723c61f9437d8af311662fc459b927b0d463c6490891ff15962b3427984f91da23a5c77b89591b3238cc39f88871a6234dc0fd81e5057e08a4290825f0ae20a440fc84f10416298c4ca80af124d4ad645888b517ea1bec4578bff1166399c5f852b3916222d45fa86fb115e2ffc4598bf10f22399c5f752b183761d3c3a685f317314abe45a88af17fe22c45fa86fb11662fc4465874d1cce4ab629b8beea5470ab445888b517ea22bc48184091802115c8cf81f9253608a411f8bf72546396a8cfc1f3233e089a955c06502ba05540ad85930b1a1654879807714c60abc95387d3061a3f1c954c2dd08114a9e03285950b1a05540ae807719fa0242952c71d25471d7c5e652a188162faa94fc83910414a766b58a0711e623bc33882f90bb6389a94dc24d03f14a66465874e9e131bec784529797d60d248ff528f97d60d245f4528d92162fea941c5bb0b31014e6668052a4f722cc45a8bf10c322fcc90bc6d500a539561cb8e54a3ff45c446a519d9846081c5e84f79872e0ea45e74d4d836e12825a4c8b31a990cf634686850306057a029c8b3116222bc45a86450c8e232c029927124ea49ec2f68e5d09de15bc19e8903036e2e649079207060a0bfc5a48103009a3e140fc822700ea0b7c8ff85989693019432284ef0bda191c46688cb116622c445788b52506013c6da801d050e1a2411285bb0f9701c4360433d80ca22bc45888b30c8a191c0299271119649d493d8e5d0ade13bc2f688cd121a03d445688b511fa1f2c04a8111020e06c4438804f0d1216343e7868f0d821044038833d242e3de45a48bfa9ef322c494588b31e6a46747708acb1ef24a3c3f78c3ca51730a43f78c22a42f485c56588d4a42f485c5f8927f8ca62ec290bcf35233a3de45db8c3318360e6c06b80aa9ef33a6c7e08429072e3de45be47cba40e219c183859900e601d42dd84570d1210242cec0c702bd014e45988ad1a56191429088b1115e22d44868f031596167402992170bea1f2a2cecd2b1e062b4449f8acb0c8e03d432285ed09de16742cb807300ea16f422b91ff11fa1f3c4338409240e0444083927f25132fb45f48bb117d64a061d0845b21ed47fe48187d3036e0c149034f0391aa3c0c8acc7ef220b2fd47158c369e072fec7158c3c8f97191c45688b116c247fc90381070fba03d445991590fde4a0462f4053916622b493d8d2b0c8e2334465890d0a4222c445788b511aa2b2c7688e971e06206c8ac91ff0f96481c2fa92530fb629dc0299289220a3634945875d0eb2313a945c6f90e3a1d0c114828717aa13f45eb528997f62fc45fb8e8117dd1f2e74b864701ea06dc08881070362240c41287cb0822)) (q (ReplayFast.packedGroup 6 0x40b45598d6b08b223cc361926ea5571bec72987e51e32210438f91f302f20b2c95552c783661a2295fc155081d44ee15587d296f32de495f90f296f340b45598d6b156a361c6d585fd17fa4024600845916ee2bcc59b82e5061a0c2418290af17ee46fc5fc87d30fba44ec5fa8b790eb6350445c8bff11ae23546ce88f302f20b2c35392ab8d9a26f289dd009180240b45598d6b08b246fc5fc880317f620bc4784b79a01230048168ab31ad611648df8bf91576346c2fe8bf5118620145fd882f16f22aaa816c5fd17fa42942fe8bfd134e4aac2fe8bfd205a23243ab913b17ee1d6c962cbf5256322f481f513b80ca36e46668d55061a06ec89d52ab8bfa2ff481688c925562fbc92885fd17fa40b446492ab17de1d5c2fb8fdd256201345fb876917994aae3ab87790ece2fec6fe8bf6a05b17f45fe902d0cbe2ec48048c0125563f949618bef009a14cc3228fdd0f461e743ca865117f62fd45fb8bf10a8a22e45ff52c38bfa196c5fe52ab8bfa2ff44d385fd17fa40b432f8bb11c070424701502d8bfa2ff481692ab257f06ec93752ab872a43cc5cc92ab02120e3a955c2ff061a0e542fe8bfd201230045f48fe51946120c5f592ab23a6269a95cc83917f1474e3d191d2a5570e545fd92ab25720d242fe8bfd118e0e543ce8795009a2fd45fb8285105e1be42a281fb19a62ffc56c88b91da228ac5f892bd8c4e1c8295cc5fd134e2ff2955c5fd17fa1d3c1468bf7009a2fbc32a8bf1117a22e45fa854517fd44ee081913aa05b2ec41dc83a717da40b45f4529ba4be04ca94bc3a717d1402647f9008a1f3106457a50098bfa2ff482e90f90bfa402449150f9891e43e2804cbff121e402487cc5fd17fa197c32d8647176219145f781070a6643ca804cbed08b217f45fe849d09322fa45f58ca3069240244ea8ee4a01310646c389e3135e0fe43478695026e4a5a578c6790ce2068457849d39ef623544e98bf29e07043404747b9836e03222fec8b51e062fec3dc8bf9201221348588bef0f16419429e8dfd0e9e17f44598bf10cae191c5d88103020e3e1412690f2a01322d42fe8f0317f6242c6008bf711622fd437c88af17fe2ddc57988b317e22cdc95e879f0c8e191407a85330a5e402494d92ab21e6064c08881b1021a06dc5f484111f0a2fac0ef90f8a557019445a8f0317f61e7c2fe86450a6614bc804929b0f722fe442987d30fb62024403859725722fac9558011081d4ae603288b50f722fe47818bfb0f3e17f432285330a5e402494d88530fb61f4c40385971f6e242c4598bf124fe22cc45a92bf0d122a840be92b8a57f06240c692b983da4ace1f28878a53722d43dc8bf91e062fec48588b114ee4a6c87982b106060bec5f588cd25714a6e2fe864701ea22d43dc8bf91e062fec4858c0111622fd437c88af17fe2ddc57988b317e22cdc0c98111036204345f48f8503be0acc5f590f988e20d2487c868f0d364a5e3448bf2a1f323548ff8acb158a187430d8e9b1ad624b41c288f11b3a0bdc4ad50098bfa191429785330c8e22d43dc8bf91e062fec4858c0111622fd437c88af17fe22cc5f887dd21f21f443ec8825252e43cc08881b1021a2fa43468f8517e60acc30c8beb2012334a87cc7dd0bfa19142978533116a3c0c5fd879f0f722fe448588b125361f4c4668a7721f2245c95990f305620c0c17d8beb25730a1c0f652b3916622d45f888af17fe1a8c5f685fd0c8e1ee45fc8111021a3e141598beb25123f3c4d7529b8bfa1914299864701ea22d43dc8bf91e062fec4858c01115e2ffc4588bf5104a4a5c3e790f3020e04440d881b717622fa42088beb08e20d246698ad91d360dfc1d0891717d943e62fe86450a5e14cc32388b50f722fe4083810321e60abc7c250918bca43e2846cad719a53c0e2fe88b5115e2ffc4598bf111622fd443b8f0317ee1514600805325713c0e45a85fd199a2fbc8468065116222d45fa876f11662fc44578bff0fde17f43dc8bf911aa2b2c76890910cae07ec32386451762040c083853f0a7a44ec7c282af253517f645a88af17fe22c45fa86c3211a17f44128f0317f61fbc95288fb18014a9676688d49e07245c781527b83da2faa781c8b50bfa17dc4588bf5115e2ffc3dc8bf9252e43cc0da81bb211a1b0c5f68f0317d24a945fd884f24f63002952c8b517da22bc5ff88b117ea1ee45fc85fd252e3c0c5f485f721e6423436187ef25421b7c60052a191aa37bc6f4529790c6219c4298bf718023d262a28bfa9e0722d45f685fd0bee209484688af17fe22c45fa8f4917f61fbc7818acd1dee3d3c5e683cf24ae4724879830d0715495e0dc81bb07193d261bb85fd0bee22d43dc8bf911662fc442990f3037206ec1c686531659257e16883388bfb22d43dc8bf91e921f743e885ef24ae43cc0da81b9115e2ffc4588bf50fde2fec4af85fd1802423436188cd122e0e345f68be924f737a456b8d8711b226bc20992a0a4af22d445887b917f23d243ee87d314ee22bc5ff8bf50fde2fec2fe830305f60ac45f581ed0f4223341434f49916a22bc5ff85fd18021b0c84688d5158a35ac47984590f722fe44598bf11e9218645f986d30dae43cc92e8beb08c23b640f68bed17d23fee1228e189e9322d42fe8c010d8622bc5ff908d11aa2b146b588ef11e60be45678a5d140e2b2c7688b771166) (ReplayFast.packedGroup 6 0x4ede039807508a94ed610383a904dd4ece3ad8e331ad223229d8c46d08de330a9d7c231275b20f43a0535980324d6285ec70121794eae19b878f05194ea68b78a850d154e9e4288853240d4e962838569274716dc27852bb84224aea9d0c15b0d114e7e42f8902a73b1d343aa878904a54e6e42f8db8a73308641ba53978c8a191c29f9395820e481a9c9c9f708fd4e463c4874ea00f04fc8035031876e40c299dc53726754e3e1848252a7171b7c9c5538d999a355436f86dd240d4e2e36e8b94a71304041f553878fc241f29c2c1b508223cbc16a82b6a707243c5fd5337809214028afd3370dba23fc47d915f268709441c993690c863eea99bd337003a4d549a1849d093e4d129a1d35512061d2c7175337a66e240c9b584a526da193299bc49d093e23f49a193451752024c99b83890ea94e0620f808926ff43ac1fc537d82120f241c8537b839e10a46688e8aa6f309141c953779fbe4dd61228390a6e70cac1425337803614e499b530190d24c029b8c105072101be42a806ea6df16543e8536d8a7a01129b5c11126714da68e383931c5e4ce49af8040a38f127c8e35367885212f29b2c3cd00a204b29b1d1c90ea54d86088848b07254d7e29e8754a6bb1204205535ba4263d429acc01700362a2a9abc5f703760c3400c5355821e19329a9c48b17320efc2449207071d4d464318861240d4d3e42b8859240d4d364cc894ea6971b7c088874b0c994d262ca92daa5474a8c204534787823d529a2c53d0a7e005c0225343849e00644348956a13726bc1fc868f21354cae20c90f7265627fa9a0c86512054cfe1e09260a67b361c7bd533b8f2a1d4299cc86910d6481a99bcfdf0c994cd6299864aa667125c4814db79b6e1bda998c2fd067539264208e48a3db09241c7444b9146227417144498896112403b4afd8d121a140aa858d00ed1c2e2148a0115962b6457e84bd199e38ac16491ed02e61c2a7dac4451f694cbe9978bb707462eca997c3b9074e3012996cd7116193c3e41c8f0f1cb54cae6c38d60a6532b2437c8d90a64f0abc00c5325956a2322991c43b087201da990c78717594c7e223844500ed4c7637d8e530fca3baa98dc4810715389e4788d9d1c4d48b6167922ca6330e7c1a5822b23214c5e4288853002d4c563e887d9060e214486c5313a6262f6c3b48c74a6271d6c3ba8bdca41331f43ba8be480cb01949044cfd80ca33f2008c0650021203e032880ea13f019484f4f9780ca3e5a7edc0651fb53e560328f948033019400c401780ca005a00dc06500353f7e0328fde9033019440c4dd580ca37527dbc0651f6d1136032844c9a0b01946824d3b80ca34ea027c065009d012e032804a958f0194563407780ca01da680c0651a01336e0328cdaa6230b3c58c530fa61a31f44578c7aa61b22dc4588c98a61717f45fe88bf18f54c2630d861d198d4c1e3b4823319d333a4464530580ca102420582ab02aa01da981c75b041235041678362a60314d43a852ff80ca2e5400b801b003201143a852fd8df21d6c38e4e8d879a3a3297dc0650d661abc03b52f9875a32da913c6fb244d4bde16e8224a5eb0f348175145875645126acc06500363562799c0650db21b6c79952f380ca4bcc36f86dd002d4bce03286df0dba00647ef8a94a5e3325c2338c3ca403019490052ef85c20b7c1ba52ed8d463c62975c45912054366032801b21b1484e032838f0ea6484c3a752e99ebe2212973c5f125cb1a346b1868525c7060c2ce4fb98932102418389029e5f06ec7dc4daf9e5e438a257c39904661d7c37c82070e42299c5388d4519ca26c46ba8e330e860df41c08e3704d60d8c1b385df03460b1c25781751e5a36ba970ce991c654b7e4178cf91b854b76357868a9cf31db473c52db8fb21f4418382b4a5b3019400c80170036293a96bc96b12e14b562f684ef0b2d4b4e0108591056d40b63c9874e9a9f1e546a74e2f821e0e4a705c2131f8d2de643589028b3b06c42ce49d396f2274c2f792d493a72de48168ab31ad6402460084591c5e274c2fa87d117f246fc29f8bf693a74b4c5f98e2f13a622e45f88b79012e40b45598d6b0bfa2ff48048c0108b21b4c705868d080e1f645fc91bf11e220a45fb882517f63e2c32a8beea5a740b45598d6b2012300422c8d7e9c5f40b45598d6b2012300422c8e2f103a23ca717c9d30fba22dc5fa88b917e22de48168ab51b5617f45fe853f0a662fdc5f786f91c5d274e5bc902d156635ac8048c0108b2274c5fc91bf17ee14fc8048c0108b240b45598d6b17fe23c44e98bf910522fec8df8bf725a620944798b790b9a2ad46c38dab16ee2bcc59b8f8b0e9a2fbc3ab872725562fd24e9cbff205a2ad46c3900918024b4c3ee8ab31ad6116447986c313a62de2969d009180240b45598d6b08b223cc36188f1104a2de49698bf90fa24b562f68644a5a74024600902d156635ac22c88f30d862de48df8bf725a314fc32252c783764b1a967c7830e9d2de62fe8bfd16f22fbc964865517e14b2e34d88d4a5932de45f788bd11722fd45ff92c9259643ca966c4ef0c894b2e8048c01205a2acc6b585fd17fa11646ce88f3166e2bcc5bb8ab51b56361c3b988f125562fe418288250fa61f6c3ee88d711aa1a3c0bc82e50d862ddc5798b370d8e1b343538bf319861a249538cf508422faa964d0091802))))) (q (q (q (q (ReplayFast.packedGroup 6 0x523e7f388c8a91b30ac5fe834307f1522e6288c852432324aa44ce991cd1520e1a1841507f10e1e0968387026951de0f68c2ea7bf30ec8df8c389bef026425044a38a2e1164279875709464b1c6fb93a902ba22e4a39868528ee120c24386c30da64f7aa3bc4a31bee145c9d4815d28e622e496384f3290651daa43c83911f1520e3ab849919ae006c9268cf714fa295437d87e50e3a29b45668ccf118243ca9efd3590036493453e93df14a951ce54284ed012537de25188b9094637dca3988b3123151f68ce8beaa8f323040f652b9a5722fdaa3acc19073a30029efc6fb0fca4f7aa39d4791bee128c963947d095651d448b86c308b213cc3ab947327ee520c9ec54858cb63122a41c4591182274c9d48f35073a04dc6068c031822305c3f29380a8e71e3c4609472a8fb51e49638517091251f4a40c6d328ff006c00b8f84a8fb4b1c244864728f71914903810f0a720112a3cc4a31bee51de459891ca8eb02645428684a8e707b46138c23185a30ac5e88beb0fca4f8aa36cc8f27f720e46434e4b984e308c6158e4b1851128e25184530d0a4feca10851728da51c6369801aa8df088c171546d88a61a2ca35c15d1f0951a63c98894a8cf08cc67953fb8946114c22c84830932124c34293fb117622bc4e98cad28cb1b0c8b787571d665192656ccad182a0e5c61f4cad994632b2a32d46128c62b6447954639d3624e44648e431829518663294238ca2326a9fdc8cb12394f66a11944f11e62b6449c88c927f5128e2518453284251849ec8b3ca8c3114c3454b3d8036005c59e851ca8bf07b460f543f98fe31946488c55193a325c37d8e66898f2e6490384c7071d128e8b78453012a1a2ca22856328c250fc457809508a6145c345868511fe128ca22916f09e62484a0b84590eae1e343d18f310c920e1c2ce8071030208841ba89d303da308c615919d284d50fe04a84530d16511434286c308b213cc3ab945f11fe518c24494650f221e94a1f54658d860c24186916f08b213cc3ab946527a9505e0629416a8cb1d5432893f6a8c7114c34288ff123d517e04a94450ac645bc3cf945f28c3122426384cb0c925176063945d1b69517e47f891ca8bb505c09a4d2398fa323c6918c94a8b72d8446b545983da515e60f94558ca62ed2a29c98918c951462a28c92a89f3ca464e544d985a2ffc6208ac917c9511628d851f003e2cf22afc55f0b7e147aa1ac65118b145be2ab84eb0a35145e28b88b322dd50ae61b842917e9507e63f8c0118322f9c6448c431eae0d041cc8429155945bea0f8517117245bc96380190932120c48e541fa2de4b1c00c83051732507c39781f8a83f50bc28b88b3283d50a6a1484892869507e28b809506120c14a2281f903f600748b78a85067a507ca15845909e61d5c9d4815f282e05f403888b91182089c14188790d864fdc798944b11e62b645ac8ed10e41512e32f8bcaa88b0254010801d0a3201cca2254498fc20222a23cc530cba2f22a0fc30d283e155c7dd541fa2de2a14010941f0a3151160af93a8a87b2d84a1e8c7ca85750bc6fbd16f150a23fc3424517a2de0084a158df70e5e50eca22801902b606ec3438a850b1a0acc28b87d30f0e1e5c43a54458612510e15681f8a877126424d80189bef50ac8b7802108b213cc3ab851d08a6146c03a92030aae1a140dd935700322e64156849909263eeca1d87a50f3e510445d8df6a8831b0ca1fcf31286a50dc4798ad91da21c745b0943d991e1f7c64a543b8376006424c8483055a2e6448e88bb03f2089c3d18920a873326c63f8c911886325c60c83a31c954fd664e8c7f27ea50caa1bcbdb18ea31dc60691bf1d323b7aa1acbe7193a32246488c9718323ca41198a671a8a33caa19cbe711d2310aa15c72b285550c60f693fd185550be18683050fa550b64f18ddea857008428e8453283f01cca0f542997ce327463f8c89185e32446218c97063e209c20c90a8a84f1b0c3908a671ad650964798948a7ef4fdc64d542394ce29b46b58abb11e6232464d541fa83e50860dd81b30d0d507e00e815f0d1550763698644a837001c6168bd118464fe46135419a82a07b46178c23184a1514614541782fe057aa0ac1ed1859504e0f68c2aa8230d0c6ef4185826204cc0c280f0a81f1c043a0540d985230f45fd90191789502e62e870118b550262468922a80f155c32254059932500e32f8bc8a8031a8c62c53ff8e423bc45fc820717bd4ff67f288c8a7f7323463d8f0919314fe63f2901aa7ef323463d8c85193246fc6e88ef0a7eb348479453f3a7e223c25aecb5d19194fc663b883918e94fbe21b891ca7d74fac64e53ed8ca2316a9f5cc9b17ce31fc7ab901b18014fa663e8b67174e321c5f28c1717fe12be1a084aea7cf2eac5b58be718fe3224600914b18313cc67988c770e0231d28b7d16f27b217b43418644a7cb322c5f08c7919262fec9f1c6fb20354f8619882e2a7bf23cc9eecdd10e394f6e3298bbea7b31b4c34253d7992a327464c8c8f21aa31f29eacc5918ca317462f90d518c14f4e1a09306a7a3333c9e7c8d50d4630ca9e6cbfd17d22fec5fc8bf51946392a9e5c8b927931cac28e4447888e01da9e3c5bf0a2d4f161ca839d071e47c29e1c1550316103a8e1d1c314a94f0603b93bf8b1a3e529ded201257d4eee0db81b108214ee6643869b18d1) (ReplayFast.packedGroup 6 0x564a7e8076a7130e4c1c593890081541e11993b2aa0b2324a7fcd2121c5436686c924ca9db1a14a76868aa1e737d43d5884d0fa1436600b90d925b235648798a5529623782a7ed083011d53e622d8c16a51f3cd494754efaa160e32a73c471181153761038bce818b0314a6e85571172539aa76c1b5282d539ea6c9504a9bb0314a18c8b90a354fee45c8452a7b34f641ca83751fcd4f669ec88c929be539c55a8ab31b5635ac77893fb11dd3c266158c7b191a326460a87e51db2374476e4563a7b22324a758ab51b563c22062d4ef0d86240419f84f30eae53fc2b185570f1a1e8c79894f9018a53f4a7688c12861031627986c328963cc4653851d08a653f4039868b29ba53b4795859d119203141ca8130a9f33cc436184f32a0e5424a8694f918564fdc1df81eca9f33cc4a0d94f8aa1b1b4c36b864916aa542e90391271f0953e61ca93d911922ad45598dab1ad623bc9f892b9077e53e4a6f550991824faaa83cca72a0b147422995038d1601cc2ce8648a9ff37d428c851b00e64b742ce94ff0f1e1b4ca80c5410c9153fe46094f2a9fb326c9f594fb91822522a25d4fb2896326aa7dd4dd29da3f5c46454f990723bc464354f7978e194c6304ca3994632b45f454ed956a2acc6d58d6b29da3c2447954f5a5ea2da2a79c1ed185653c632d8c1ca9d730b42388c169e1353ac2388f08a89f31fc6488c9d289e32fc78c54efa80e538aa76cc2d190e323c60b883919a53c267848c22a9d753ac6064f099e12309aa75cc111fa63b72a74cc23184e51f437d8720a9cf308c2308c36a9cb056400b54e39bea14642e28684a9c330b42308c40a7ef30ac61f846127ed537e6138461187553766158c1508e24fdaa6dc20717fd53663588ca6a9af005c0af5119985a32645f28c1718820e9422d911892032404a67c557285151066468f0b8ca23172480cdf50a32171436a86848a2f116c61b44a3a95a236478c8f3a867f1cac19f4403880620bc4148c808807320c41c8c8a867f128c31c8517299e3c2c9f984ed0042240425185c509e61d5c28f879f0f4a1e4419f840300e222bc360440388b2341403b8155031e1a345309440867f008424c848729ae0cfc3468183080e100c03b82e3116a088aa5ec5c50c721472480c72b1201528e18282ff05c529862498a609203145ca678f0b09d62404a518509297a1e9a785c4ed0fb250bc65e84070d1a06ec78554a38abe2404a6784eb09da145c9f994bd29461af4490848300361b4c2fc54a38932006c36c94a2a97b52f43224df398f6323437d8df2a9af126436c801a9203240431c84a2a96f30341ce8bf49203533c27685170946240468294b729a70aac3ec54b79202145c2518d050b8a147c3d1878d0abe533c27584ed09e6245422294d70eae534c22c830505fe124c17181fb296e31ec64d8c8d17c6321460a929f187d52de7988949286e1c845338d6b0ca252da480d2710a2e533c27684eb0abe535c25185c50a3e158c27981bb120250bc65e8851003524060dd86d31202006aa6bc4990936006c36c885b0bf153563cc87a30a314fce0dd93f2a7a732045ef93d31821534ea6984a9036e06ec32554d3892a191436994d180325202a67c4a30c72128ca66c72b194d41f6413907c8a2f1cac28b54b3a96252cc77054cb98563b845fe5307874a4c1a263c01f0b2a131aa64c65d1775531e3278c1ca98b3194a61c6531795530663094bf8c9e3142a5ec1bb0da62e6400d830d0ea952ee32d8c52a96f3174a5b8c64a9732fec7778bf8a96f46fc62d5427812e509aa5ad03d16d152960fc8090a94723f42fc4f0b8bee006a28bc5170946529433e94a3037618e465380211e16006aa52c4a30c725292a59d0eb07ed52c620f841917d952be37c9210a23330b460b8c87193244645f254ad984626bc61b54298daa191228bc4a30c72145aa13c09909554fce04b81b3150a1a326f9cc7b1932484464945178946238c25185c50a3e158c653916f08a613cc28b94ad037651c4361868f08b21d5c480879f0f4a1e44a148f3127e632546918df3190d4fcea1e93f292031b0c22c8757120231f46478c9d19324f5c37d878d0f46321c5f28f0f27b20984a13490186120c34361868f08b21d5c3aa86c1031a062448093f727b22d841ca87a3026a24742448fd6a95b128ca52c453194e007c263c4c70d194fce22c89019e6223545658ac51da235aca27871d27e5145e00f84c711fe1a32263c1830366057a251c72b12024b1c26394ad294a128c28b94af0a1252747c254af9bea1a2c20387d8a7cf4f9c64b54ad898e128c28b92312957344ca54c0450082192aa10c3a31191240626384a30a2e114ca10921b0d0a52a43e889010bee006c28d8aa9012652ac3288d58a9571e7c3c88874a9530c3465e809093a3274400b44c7a94a128c96394a9295612ac25386850b26131aa55d4a50a2e4b1ca4054a9a94a145c25192c719b2006c00b94a7a40e01146b154a5a85e128aa28cc7b19363264a288c84a9470c343e844a38e56128aa50ce99237d527e8ec8a94a8e7344ca398684a93b005c2f7921aa89330ac6468c99192651245fe549b991e305c6438edf17c952666488c9d18ca315464b92191911525e1a19380a9173184646948b1931525681d8c9aa40b30949028bd0a92721cc5d450b3a1663002a48c59d0d0d)) (q (ReplayFast.packedGroup 6 0xa0c0fc53d78d8613cc9eb93fb28b6104ca18c409055a1b4c00c53fb95962b147688d6b1e524f2e20188ee9237246c87953c58a321cac062833f2a92056c9e293cb0f4637d466b801910ba0ab411f832d061d4f2e3958281299e1eaa9e2c72b0502547a9d4cc8d1932563463d51d788722472879c6850d1216e40aa8076954b30442338c3a8c7f3f9c6b64519850203148b7833f0eae51cc361906924362a545318a5f14fa0e4436a8a8b107235b21c8c04100860e541ce839115490a06062833f0502275c8c9872b0c7e1464159801920df056c208463f8f1a1e3c87945198502146439580c522de1d5c31f906f0d86475c3ca9430a3af475c9fd921aa0df1a142dc93ca8c7f0a0428c872b018a464c4eb916f0eae18fc3ca8df529c6486c18987d10d862a54531804300822a2c41293c51ad918fe14085190e5603148c9916f09e61d5c83786c323ae057490d949d08a606e431f80c8a3af2a5453180231516294c8eb90d5876235b2837cd13152a298c0118a5314aa2a8c1d8906f1661146619f885f1ef90a0639580c505021e34a718df506261d5c8b7878f2436435428c8075044e565286ac4f3152a298c52a8a7d14a61bec10383b11d4a1c82140c72b018a0cfc27995972752056c0ae951921aa56643ca828129c53afe73e88291d7d0a0636182430f2a22e4a4a93d72b3a0064ac982ad050210241878413104a566aacec5f30bee1d52acdcecd28b556669d481550f5e144403b891b854e102422284391235435627994730d864352acbc72b018a45bc279851d0a36114c03a879524360c4c34282270d861b5486a95958da6564ea21824d0031435654a8a55004629f486a8a8aab23100c7664eeb8fc23bac7d05237840e0c5441c91f9246d09e613c830ea9b7536c5f2506f8fde41bc55a53e398fa2f945ff93e3191d563e0488093011e524a978d2f1182555d661c8467181d55c6ab88c5eaa272a043e054cd88523e82a4fc2b3082145be460916ea86f303461b8467286d510661b87e5187545bea6688b522dd4fd63518c5ca2df1cac28d88bb22de1e34a898918a2df1cac06288bb0a360cfcaba921b09e61d5c8b787a3293e480ca89868506261b0c3698019055a1024209843727ea561ca2095852b1b3bc465f8e52ab0b32645f28c87188220e4ac2558798f62f6c61b93f12b09092e00c824b288545be39580c5117645bcaba921b0f52562c10894290d0a0c4c3699586ab1701046b1957eab132e744de529f98b62f5c6198c5d253e30229fad3f51935561ea21823f1aa1510ea218018ab0b0edc6b65583909e4f02ac0c7d12a5e21d2abac72b08a5031606288af2ae955fe0488093011e3542abad57511660312abec545184555ee128838aaaeb1cacaba80c50a361e7c3d28791283222d40625579a9da4ea45428097282d3a56a9791a31d295246a488646aaef31d45ee8c3915922fda132c265135d55d606288b32a271caca895573aade316aab8c6a3192955be3518c86818b1cac062556d8cb62992ab5c90f187d3ce61198f38aad32364a588beb1c56306aab0d4291efa17d42a0553da96254f45f54f3b91b2235479d87e1185226bc61e4e57a8ee07b4ab1956117a22fac41483b11cae35b2091c38b02460e4aab2cc1d08c230c2a6fc8f32aca537aab3cb95240e0e42ab2c8392ab5555e3f088869e7f3cfcaab8c26aac730a40038bfaaac3309c0038bf8aabf031c02050a3a14630baaaecc2d0d46307aaadcc2508c230e2aacc1b10c9954a6a9488eeaaaf39f46145555912e53f2aa9c46723dd468e2c991a2aaa30ca4171554fa64e07e200ac04100860052aa6cc01075a310a96cccf725b236849ac554b84963372a91c0972a461b5c34454a58fa64724a528874aa931a2434586d91509551e1fb9545833e051a917cc39245e2f72aa1c3fd07f20bc414f5541829e01daa9fc01702a652f6a5e8076aa7b10a460d553b9aae2bca13ec27d09a954e61258392aa6f1f4ca9a8077297a535aa9ac07102a6024415a5533a69a082aa6cd4d9181154c61a48c14aa072ea47dd8b389a3f347c46440c381860102a6cc45b1865031606288b9018a536428e845322de540aa97c7d1060e1f62a96c39d07662ecaa95cc2319a63032a94d1c3105e304c76c8c28a387309476c8c0e9aa3005c9268d510032470c9ac4d21981a2fd41ce8364818b03146908918aa4f083c0fc5525825a04c41ef81daaa47025443a94fcaa4330a47708bfaa97b219ca57c2a50fa54b6e63d8c99190a52bc6494d21a97a348496d80c52a3f533c3d352dd8fde022296dc79513ae4b6c6fa851929c61f4496e807310c606d4a6b4d21a97a03143d787a90aae4b6c27987572a3e54844608d20aa43275c36d88fb1d921f4c1818ba8aa3f52f406287a925b60cfc279875711824e7c690d41503da504c6118bd128fa2fac614928b0e4a0ec46908b30a5b7275c653851d08a601d43ec8313264e4b6aa5ec0c5067e2464a5e95198daa5462a8ec86b048e1d52a8dcfc71f75546648195110d09545e6068545182554562a28c3ca79b32b49e65513a2de50a2a88c5f11509543e3d194309203306c2338c02818b225c48080c509e61d5c3e8858d08a637d4a6a88c10f1a54160f68c2b18462f44a3e8beb184a0ec4a825063a0c60fdaa86c41f07f9542e99387d2aa130aa43ec54fd829e) (ReplayFast.packedGroup 6 0x1e8c48a93ef193622ec28653ef8d8613cc4a488bb286134962228d24a7b3241c2b14f09895e30522b1c5630daa24622b1c2810b8a4f24360818f03120634038867d018a008433f86c30d1e0cfc27987570daa1cac28f944f0f1a1e8c110840b0ac63c229e6c83925594f2631c8280a65b2ff464c8c2b083e4ea233ec0c5050219f4a9791c0818b0a0419f80c50b8a4f2433f916925f54776153841094a750f45298c94a3831b4c36b801a9e5717dc4394e57a4ca318a59ec4130811297e3518c0894a7323c6298c6327f631f2397c72f1dba2fe2397cedd20da2f7a32bd32314be01da286c50d03da2b6476894e88503232c14042b99892316432b8bbe85030a0427682b90d0913ae19b83c709a90ae614084ed0042007c19f84eb14a61a2c18982831e564774038817d11720ae439588bb0daa13cc189868b288a4704361875712421cbc3ca94611cae32aa397c6bd0f521cbc3698b3ca3831b0c3ab8907122a1e343d194612862504a7cfc6511f3d294e36a8a528a2f145c6114a5394a62462784d3d927ed294e279833f050213ac276831305061a2c00f91dd1e5605f4395891d0ac71b0c3ab91c10ac61e343d19505077e0f54a254563a3820e543ab8a530f1e52542b18c2b1932323463d8be31e121f941df8edd265a2ff22b1d495072a158c1df94f294a71d5c3d5833709aa0e541e394950ac63c22397c32b09aa09fc187450da9be23ba275c6d5050213b439788b90e5622ec14183130d8613ac010833f09e6294c03a85070a1a1e9c9ea93ef087a4f346468c9b18f6314464987df27f71bec4149110a79b1b0c3d787a70eae1b4c00d82470eaa2094a7a9439279a35b29f7c409278b0adc6e8c303060e1d52286c28114a601d4276872f050613ac010833f0a1a23946e8501797e2081c5eb4dd1912e405c3aa4a53850213b434581550e5e0c4c19f8077088a294a655cc8d18f6324c3ef8caa8a1b0a046e8850d0a0e13b4141872f0e5622ec19f94c10f5653d448a86c30eae328c9e2894927af23245598d6b1ada23cc41c9574a78b24545fc8c911876304423394649ba30a04276872f0e5622ec14186c309e61d5c45c89150a3e1e8ca309431191a321463d8be317fa20e410388ef1ba2438a397c6d50e5d434617e82e28e5f1cbc48c4cab991a31ec64990d11db9297e151955094a7294c204472f850213b414183130d161cbc52f93ef0f0632aa52fc72f112e05542758021067e102452f8075056e0c0c3aa53c1982a119c61f491b986e37a4606472f82aa1cbc48d93ef195724746559322a62b0914187491b8a1e4c8c48e472f867e246c3979237a9f6326a397c40905221cbc79884f30eae48dc64c8c8d190a31ec77887e51072299c53f87c0a46f10243978a5f0a0e14343d5891d22df194426450d58c9e312252fca5300ed246e39788a3112e0cfc48d86d30036297c03b8cab8a1a230a52fc2a304f20b8a48dc72f00421eac11185071235294e15194708e5f1cbc287891b8da601dc00d82a30895155e655851987460e945e94391987637a460842838626468ca97801a8503232c1418281018a45bc19f875712361cac1c887a70aae14649e285b9263e298c52f8a532b15146614083910506246c8d185192b0223ec3e84519867e031498a891a8723031414183910a3253542dc868b080a225c3eb451987220cfc06282831236298c395828122de1d5c28c4a63a4061a0ca4f451989e64f142dc931f14c6213c52987d30a320aac21d807694c74f143418411055601dc21d891c8723246c3618283018a45bc19f875714f24354a6a807300ea16e490d8313152a298c0488093072223245598d6b2b064f049ac882511dd4356140872b12360a0c062916f067e1d5c27990d514a6243c28c50d58d8643542dc930494bf4f14341949f0d86104415582b100ee062c52f92372939297e54a8a6314be008c5458391105e35b298ac6830815435690d83130fa24c5454a8a631516209486a53c58d1610143ec523783720322529c6db02ba2c74a4e491b85060a04062833f0d0a1a2457e85b90b260aac39590db1236535420482ab02b6344c16e94292949246e395916f0506031457e82ab0d12056c342859305020cfc27987570812344c21c82dd0a323f6c7e380188a332a545318a5514be294ca47820729fd0a0e141872b1236543c28c5069847e0c3a28cc91b018a4fec834868b02aa0c4c14093c50a321cac8b7833f0eae1eac9eb86c309e6104c222843d00ee1444a30943117fa32345f18c7b246e3212a18d48f156a36ac798863f2b0e4ae4390820717ba20e45ef491b818a4fec83483130a320cfca1882831236535403a916f018a4fec834868b02aa0c4c28c833f080a115c19b86d3003208fc44b830e92374f14395916f018a4fec83483130502146419f87570f56246c9ebc4091f022ac49eb491b9e624fac36184f3082651ccac3891b191a563464c5473a0d21a2c0aa843900ee144446153fba78a031428c833f21e60a9c204844523ad246ea478ab51b563cc4ac393ff29b61c82141c72b278a031428c916f067e246c8348313050610247c08a7727af1b4ca214283818a0cfc8b782810e5614649e2891b20d21a2c0aa801d0f4e1d5c18993d7088a01dc28880f1087a10142ab87a903b64fec3698649003236d411f88790506510a9fdc2410716))) (q (q (ReplayFast.packedGroup 6 0x20e4726800b095a0fbc5bd8aaf877e0e2a1f7c1a70bba2a041168233046200ec7698087215627dc51c847b06a20fcc81a84e11a51002e22c8a8100760d54332800b198602840518b83174e130c77a87e508264a8c5bf400b9502361c01d90ab1472002c1f683ef1ca65382005ca21136a002a546c8c9156a361c6d5883918c62e2c7788f190b5e4fe2544d44b06a624d6460943486a7512c79888770eae24d4468835317362d6c58b8c7719022fe45ef88b918ba2a2448a8c3a9513081c1d888c9156a36ac39084f9203616c455d8d1b127638dc55f893f156635ac6d68b2910862a242358a8c95130ec47968a890ffe01749818347155d2a3691687ff15122a3479689530336452621384bc9653081c1d888c9156a36ac39084f91576346c49d8e370762232455d8d1b1c261cfc3a08ab31ad62ad46b688f10bba069c769903521562ca21a9c93506a629ce45c93ec86a724d448a875714e5002e1a9800b0b021efc3e387e905dd29cea478abb1a3650da49ad44b0eae24d42568a7316ce2e9c6438c7d191e2f94a368bff076223246b693b315762acc11882331a3635ac8a48e6894e724d4256944b1e621eac3ab94fb14e631dc6408bf9275e2f7a9ffca130a014fe64648ab31ad62aec68d8d6d0e7e23c476984d9141a14029d7c2070762232455d8d1b127638dc55a8d8720361fe43fd8b17173612b42a188771f622a964a9894f138a251c19282730cbe00da539cf3127f22a941bb86251e62150c3328839275e29cc6d58d8715024ffc9138d5d1e32394c69885af059605e475a8a0b1426287c031807d16a129ce41c8a729f270d6c7c953af90722e4c5a98bdb17ea0ec44648d6d15762acc68d8d6b1cd24ebc8a4d1bf0bba069c8a48de2a9f753ec785504b9086412aa7dcf3129f64fe65ee8bf727f231d2780ca75156a2b5c72d88c9237e08a41ca8f00a9f72a94798883929f629ce53a8ad714e639a2a7dc8391b56361c54081ed286a489c72987e528fa104c3e0848129f52a969fe8ab51b562a945ee8bf718ea4f7e1039226954b4ff455d8d1b156a3f9479888391ada1b0c9e98bdb1d3e303249ad44b1e621d5c33293df291e2ad455d8dab1502346c49a8ba7190e31f464794e118822f94ac2946d17fe396c73494db07da11a4437901b0bba3b4c39087e7136a288426c82ef0b0234a249ac7572896523c55a8dad1b0e36ac7f38f31126a2a9463b8c3b17f22f7c9e493ff0852081c34784f306d6543e0658640954b1d5ca25948f1576346c55a8d87154a50de41c8e6922a618fa9e9ca811b0e3c64a878d30926b1d5ca258fe7291e2ad46d58d871b5a4f4c55d8d1b154a396c1148665126a4f7c22c838b072604241f553d39e6231dc61d8bf917be31749e493ff0852081c31a836a954b2fdc61c8e3f18e924d6a478ab31ad62aec68d8ab51502361c6d593df1e6250dc9e98f6f154a55d4a4d93ff173a489c47687e51cb639a478c8e5309b216bc16581e11a621f042ee89350539577608795db8a5e0112aecc65118bd575e9a9838cabab0edc1dc8baeaba7194461955d19866195461855cf983e3bd461955cd92b22b6a355c6ad0d56252aae5c0d72b6957265aa94ee901f1a340c1880eab8f1c3498555c582020102ae1c5d30bba2a7c74b8e68ab83003c4c755bf83061a32adec79d2a3d56ee32d95b997de0e7460355b797e20e7460455b5917a3182ad9c41f06860fdaad8c3b107762ec2133c23104cd56be5109106ab5b2f441d28c02ab57230462d47298e520312ad4cbdd17ee452461255a7a6464d72ad2d3230d161f3420752f191e623bc978882f2ae9338621c8ce0ab470e746b655a19dee3d029e0d3c11935567e97d8688ab375274689559990ba0cbc187544b916e512aacbc65518c94f5e24a849300314f4e7f393d7154a4f4aacac411061e056c00c53d3a7a62fe2ac5c59509e21f442fa9580ab0f480c15981f90b261f4c18588749be337c447855518a423a5c39555498a5e13c22c4c6890d0a05542c48076a897512c48c551f917a3e7aa8ccc8f1d763252a87c68f2a0b15c434254ff82ba344c8b4840b0d1a4bec0c785bb0d8153ee1488408802345a4008840a8a5b14b40494d59802e3562a7cd42f1f1153d672e8644a9e750bca6f421fa552087aa74ce5d0c99537e429925ca39b006c90391cca9ab164c42887d0a99f10bc46c54a5908a3cb2a25c8bd289551ce32d8c4aa8e33cb44df8324a8cb07f41a2822d12c9512e3cb94c10f2e3e7aa22c58f00351f2e03a87caa7bf3f9ca478ab3127235ac9ef54398816103c18282b6a86324b44db53dfa7be23c495c9431237e2e5c5ab8b130e16321aa18cb9b16b62c5c3858c8ea7f70b7422b50db8d1a057415382a3008a14e4140472b990a39a464642818036056c34640c58e560a042e280c521b61912784cb63174632145f18f0918f5391e6428be318f6391c5fe53f7987e10a45fe450d8a1a09529f7cf6f21454f663048c44a7ab2f5c1198c08a7932fe47158c3aa1a353e46164d25909e32f2655c7010e8519f632d8c4c8ac74c8c1558a790446147e19a932305c50cfe991840c818b232c33e86d5018a0cfc9e484f30eae147c36193d50ca232ac64d451f8a163e7ca60450d8606434219fc67d27b20cfc140867f0ac6341406291c11a4a4f2436185c509e61d5c395851f0f1a) (ReplayFast.packedGroup 6 0x2faca0a83b11576346c11886f925462ad46d58d5d1276361c5748ee714623ec408a89531c7a253a9dfc03704e5410ea378aefa6464c12518d3bf293918fe5188aef16662dcc5f28bd31182523c7f3863f179a2ad449c8843108a1c2c6c38ae908d6579c552cfb1137928c637c86250a8623040f6948f1fce18fc55a8abb15662af455f8843108a36ac6c3893b1a3635ac52e893f1aba491c9518a3117da31041038fb123163ab45524e3d938a251c01b9042946323cc22c8dad1b561be43d8846b19863cb44b58a3b146238f46168bff29b6406c87195ef0b620d1c98287ff0826017418c91d11572037271ecdab15d23b9c71e51538cbe2eda825d44b0f56002c544946f0d86412c40492fb2b3e21b4a038640a097512c3d5800b151251bc825891d22a651e46125153a2a651be403858d0c22144435785caa0972274a2587ab00162a243618757209651bc32f8baf118240f49fe546f97ca51bc36686cb16e62ccc55d8ab31a3635ac5ce808712b627dc50c94fb28f22f42a7dcd6b095a1be42a183ed209a209471988f10e7e11ec594837b145151be5b98b3315de2f4ca3788c1291d51be55a8abb1566361c5748d1b1ad6579c5ce94faa0972a24361875720962b6449c88c911824ff481e95b0a097512c0058a890eae412c47488c9074a0ec41dd95e522a6230493d5153912e4132825c6f92896002c54487571576346c48e946f209623b48a9873ea0971be455d8d1b25462ad46d58d5d1276361c47888c103da50549238beb1dce3ec4366904aabdb197c5b7549d8cbe2ed2a37d323209a209447884592609413699186c31182413457e83350556420ca37504da64641329d7c0a101461302826d2fb055657b43eb4a89a7da2a24a25800b0f564ebc8269434a0474c7c4028897260a535469f94f920464b1ca858595293a2952af8c1ed1845413688b8805018a1d5c82655ef8df2406c1db88e9156a36ac6d6836312aa438c21385b12091442e2e8873ea09b57a4328904d221557b6340840ea09b23a48268ab3183e35ac4798459088d57a6402858d0c221ad42e54fb58b1a18442e54447a60a3ed422353afa89650d488b95852bbe2a24005865118c630cc9d78395074a0ec41dd8c0917e22eec81795e920794efe55a8ab31b56361c5748d6b1dce43046ed900d11e54ebe3ab8d6d104a4efc5a58b071ada210c4648ab51b0e2ba46d58ee7156635ac47995eb183e11649d78bf11f62412c23c865f181242dc5dd55eba1824032af4c6d326a5578e518860aa77f01cc9df50798d5a41e29d7c44919aa10240aa93aea0ef33bc5544a89801641dcaf193ed222e1d5caf48a89119157a61db83a507762454af24a898eae194488586c3151211642308c1f1f6a3c02544c6f90d86197c54483f4abc7578c9f642eba13223c417582f504d5578eaf19116abcf1fec21588d6abc71d5caf195e71191578e83b944b0f56578caf3c3a5077619441fa55e58d86301481e8bb6abc721dcaef91392b0a2ad46d58ee70eae2aec68d82310df24a8c49d86c30a86194436586cd1e5a250c4df83250cbe00dc5dd8271207a4f52ae4c3bf0a6614bc9a995c8abc3191432385330a5e043ca8594a8abbf12b448e55858ca22e2aa7dc6cb0d9a330c67a86a9085a2362118c231108a38caa1bd20126094fe62d9871ca75f0aac03b524f957e24fc55a8d87085a493c46c4ae99b0e36ac3fc8ae925f94a8e01e803b0e85491e5bb83b1218d41dea259434a047201478082ab088a33bc9148a5514f25354a79840f03660062780cd0515f93b4e2c685ca86a710c4923400b86a6002c4608f0a9d571d5c2798eab018938f667a860b0d52073437b4a899566339455d8d1b04661d0c1c1852101ea192a116c00d045a14a43a1462f89fe1fe438e400b86a6512c3ab800b17ba31d45448e3d0c5e3b4a71ec757156a2b5c46488f3072a0e941dd8459181e40bc5e0462f9b56361c7788f190c5e56aa544cc750eae199471e8ab515123b4e45d8c869c7b1b0c46483a5077644ac6074a8996262d5c5cb8dab1b0e2a049138ef11e32394c16585af02f2018c4a58a270aea34c43668e488aeb17645a8400b86a6512c79887ab0a861d5c33288391512002c5778b730aea23bc6b68f0f15b208a474b8e69151a2f9448a8bd30a320ee45e780ad175d2a364778ad71502361c56c8ed1255a489c7788e531a6216bc16581790bae408c5a8457596e62ccc3618a8d122a2f4c71e8519077215d271ec83911924ecc55a8abb1566346c6b58e69237e38f42ee8469034e021c4ad89a5143208e459481eb14712a36361883917ca09869e98a751e2a39a2005cf310a86002c1db83a50776098448a8c05176e16d4787822901590fce4608c3284c30e9441c82610d860fcc5bd8ba727a63c02130c83911de3c3c56c82611da2489c377c8c122710fce1d283b710723cc42a186650dde29d456b8e69237e2a345338a6d14fe0fca377c3a50d860eec6c38ed30dde305a769c6e31e310fce2ee83f305e234a483b84e10a5216045108a1687e7177401e81a7010e256c4fb8a1908f62ca42948a0909c20fcc3e34a8d8d860eec72d8261244e1bbca4d400b917623245598d6b1576346c7348ab5157e24fc41c93b3046235b400588c115192ca62ee83ef89c614a2005d1bf034e11642ee8dab1aba08b411982310452)) (q (ReplayFast.packedGroup 6 0x2a92aaac7fb0842235aa5ac8a10b952a965598d6b1576346c55a8d8725562e6c5ad8b1719022ba45ce88c117f23ab455252ab9b0e36ac36187e527a647ac41c883f172e2d5c9558c4a954b1b2c3668aa4a95f024c2cc4445913a111406286c31e124becacf86850b1a21b432053bd9d5a252a811d4d5204600629a4c0212691408e429950a888b512c00587a3290a002c3d1844529753a0e2ca84f11d063e52222c6c3088a408c34493bd02b24c5ca5789d0a77b1a24918807100ea55540af50238d86111478482bb00161e8c3ab868f11824e9c55a8abb1566361c68d8d6b11b223543fc86cb0d9a408c770842317ee2ddc5798b372b11408e57d8beb167e2dfc8118c24a74f2324a5a95baa6df083c15482e2a3af165416b4d3f8b2a34fa826cc25135e30e2821cc1d135e30c2222c89d2896002c3d184452909147e2c69202888b002c3d18f0928e61b0cad28261055601d4821820f2106549c28f8444a0871b0cad282ab168a55b48eb9228a0473ec4ac44f098016391e3d18f9e9b0b1a8c55447b9a9fe1ee400b4b458b2a5354a798280965705543464a33a77a01da222c8250452090465193b284c310fc19982ab04320b8a005c89d0015019e0cc86f68017019c45c800b190a0984646883917c61d5c2228f0f11de08cc56c8c151d2e1cac2908c610ca632e45e347fd94661ff2222c067122a1b0ca25800b18c232141308c8d107231ec5f18c3f104253ea130c0671172019c48a800b28961eac642806704c22f8c63d8c3f088a30ac6c28a6991762ff2223c653178d1116a2587ab0016019c06295e911a20fb445d8bfd14d2111422381bb092653546ac4a698016019ca2587ab018a57a445d8bfd07da23442228a69088d11165f1831518f6081c61f8c61190a30549e08f0904660d048f289d507f736b4319836684c322e463d8c61122a1b0c06292470d9a1b2c5f18ba316c6150c3ab8c3f04c230ac1fd8b2b18290fee37c82331e7220841a489d513b2211451c8d1b12b6186c6e28a190a5109867808445055648a454a8a79210629a4207815b1689019e005944b18f6326403386650eae036c3618c8d190a20e413040db990a323441c8ba3163e2a344778e990e55019e005806728262474a2587ab0016019c5f18c7b17fa081c1fd80db28de189464c8c850df22e8c58f85430eae4c8c8218ad915ae3b446c38e471dce3ec48c580631426140426e8a2b06824c142408c149a3329a4a7f8aaf10a2214c6ac815b22d2567a557cfdb26de2a52534c495092635642c988511a321f5a06dd46f17fa32640628be30d8607b46158a69165630541cc80db26462ae453c8aae81b72ff49fb80da9657191c08893a72bc10fee03383fa955f491c54a856382ba53fc6c784110dae0ac400b43fba896230a116d20314f2163499140db987e2e8c5b18b1f182a4f045be8fc10e15019e460800b1932512c0628c7b190a2f8c3d5875718c224745958c2b07f62abc2b186f90c5e1a8c1aa8ba316c62c7c2a192470dae1b4c6ac88532a162a54057902315b22b5c5218e971b0e43040318933129e252c50d896f01b6210c709806681b71be4116892d20ae13e432980db0c6d408e4798ed908b230541df8b54955f158c37c862f0a8629a482690231086376c56c8e971d3e38cc60a8229155d408e2b186f90c5e2e8c58f95e515b22b5c6c390c100c6252c50d9022abcb3b64a7dd045182941365d18b1f08b223cc56c8ad71d2e361c86080631296286c81188431d3e4d4c60a50239d2e2d8c58f822d20ae28ac822953087f7002c642944b18f62f8c64c8c610f561be448e8563165630ac3ab862f17462d8c58f85430d861b2c366902307f601cc2c6868d2097167432350238d962e8c5b18b1f08b223b4af584711596305474b83bf1c6608a41c543fb8df20fec422921504610fee661895b14320fea2b1cee70ff6158a1fdc9b50f6233d40b290c108461b045658ac50d123a5c4f08137045a0a7c1fd4b2b886e2caca1b8cd50812163431f815b0562535400d4b2ba9aa2ae624184851ab129a6428860f0a6629a2544c495092635623feccc30c16071c37b463fa406057454a462f8ff218bc2b1ccbf221d0c667738cbf2bcd002ea2587ab0eae002c544946f0c7e2f6c18c87dd100a20247db8c7d25f623045fa83b111922ad46c38ccf011230dc8258c22863318fca2587ab00162a24a3783190d6222ec81195f08633512c31f8bdb18ea2d4c5c98a890c4a002c3d887ab10ee1d5c63e94fb17ea07b41d88c2311922ad45598abf1b0e36b46b5893f1f62158c6b690431bb623cc4228c3708d6330c66784291c5625ac51d86a70ffa080c18c895506d62ae45954563a8961d5c31f8bdb29f62fd41d888c9156635ac0058a8903da308c3d5946f0d862474826882511e211642b195a5a5f62bf2a7dc8c11511491e2ca95488c7f2a2445c863ea0970554ad2463fa096512c3d5800b15121d5c31f8bdd118207b45fb8c25076223245598d6b20862472518c65f178118fe3ab944b10ee1eac0058a8928de412c31f8a31118207b45e8932320862b6449c93fd09024c12821c8f308b2410a71ec65f175d28c63ab944b10ee1eac0058a8928de412c31f88c103da28c446493fd076256c46aed17d17d528c60f6887728de18fc256854315762acc49d8d6b248e23cc22c904328fa) (ReplayFast.packedGroup 6 0x22e474a92730ace14845558d1b1576232432895b71d260424265922a9027512c00587a92846518c35886b51a0a204c198936f2b5e512c00587a90f4e518c02694950eae3d8c46486512b6e3a4c084903d03aa496a7b1cab5157636ac68d8aab013a14847b18614abc3057404955af801655b4a115597889a019435a858d018a172c3069580aadb22e4aec554d9d2e396a755c75715b22b6c7688e971dee3aaa16dc2dd05b60a12755c8850bf602763ab86f9105e3aac04e4f6b8df220bc6a08a671b56351454e873f1ed62212a82ccd31829525645d9422a8f354147b9546380162482a19c6150acd50b616b95a49f27361c7c988d6a847002c48c40ef81de19029f5c6450a5e0f1c5aa8ea32afd4dce11f9372a74329dc142532d873a390a91bc2b303f1147e62f854518c5002eaa6800b1936578428f521b816e037228fc00b0a3e30bc91b81ec8a3f512c3d5800b17ce147c63f8c890df2326c3ab93a12b2e230460093eb0762406ca3788c90fba4c8c55d80c51a364cb436986d724354e86a25800b17ce327463f8c890df2326c62193a128660edc5658ab51b5636b4755894911823004214820706d6032c545ce2b0d1e190228fd56d122a002c64d95e10016565c28f9479185d147e005956d289631fc64486f92b5e508c28f93eb0f46525228fcd13285a48c49918a8b100e147aa11d5af001655b4a258c7f19121be464d942318ca4beca3193eb2bc31e8c81d5463887220241558b4528c6103aa11c00b284556be460959780165182ab6c91d2a9b002c45c9460aa130a9c10a844aa96b08a49d954638d020574a848a8aa85b344c9188a8b056629e420781b302aa3edc81153a1a896002c63f8c9b0eae24e4a1988c90f46553462a88c12b2d486e811935915160ac4914516b8e4235c45be4edf86821be410383991dbe445655c8a74a21b4afc0aa9107860a102a830c34314513c2615184089c4329fc5334ab99b5636b48308a38955f0f4c10c82848017002c45c8f08951b0bbc720489188c24432395c137290511161e38ea316aa005206dc7210b621ffa005d44b0eae1994222872b001631ec06d8c988017512c00587a3290a002c3d194bb00161e8ca3986650eae002c3d184450e562a344488ad91da23a5c33e8ef10a8e39a20b9c1731d152a365818b87189a20e44778a8d2911224647788390cf91cae710889118561d5c00587a318a2111464c8c85289631ec37c8e7317462d8c58f8f090c4a1ec43328aaf15b22b5c7688d8713c61cac8f995552182254c49989bb157234fe4608bfc957325f41a194112b6628ac05f81470c460204006829e955f23cc6d08ed908b230fc60a83c716aa3a8c69f8a948e5736ac6c391f30e5522463ab8f091c423214a258c7b0df2441c56c8e971da23aac9968ab90ac62a544488aae9573002ca258f091c4232648838ad71b0e1d5c6428c7b0df22b6474b8ed11d564cb488a8ab910a2214c6ac81bb27412ae6a258f091c42441c3ab8c8518f61be456c8e971da23aac996942d152a05746c78ab91239445634792fb11b2202419984131549441e7108f09088a002c3d1944b11de23cc4128459155e05748b492fb222a486c460858d220d2abe7ed8aaf152a20247db859525f645aa710d44b00161e8c71094849123527c448815b204550b61598d391f2e1f4c2c980710fba56946a086d703f62e64a21532d8b2a3a0c0aa86b30d15388632d8e20a5571634a5a5115818a37d48b58fb69c433c24222800b0f461d5c6299115183a23045f78e2115b22b5c49c8d8711924e9c0448b69075a56e436b87dd021230c4811925b9d725202710cbef183a312c5c38b4716061ec46ed88f31db2388422c9565180e4e9c1e38b690da61b5cab3824526f9445600587a318a6312c78484450eae23045f7925b156a2acc6c38ae91ad63ab47d89114a4b72fbc4648b69072a0eb4adc81091b8230c288acb03170e252c5a38ddb11de23cc42284591e5a11e42358c0718620f1c8178b68a20f19049828dd52646496a784c00b0f463c24a604e218686107c55a8ab31b0e36b44f18ae91ad63b84aaa88f3220e40344da817702da0da468cc2012a851caeaaa95ea888b512c00587a30eae19942228b631746321463d8c5119321be468c8c8d0fca20e43278c6111822ff47108c2b265a022427d84f515962b345628e9712b235ac39587bf11e21774ad785809c4332348288c8510721be46288ba316c62c7c1f692ab14ea2b5c3958e5b11e2177417a81a7010e3cb44dd8e20a0a321bc65f8eac9c431f94177931d0f8210c4541894b1da247ca68cc44519321b0c005956d2bc22ff468c8c2b0686388497d959f24621a1409b858d0b2601dc0a781531ab22a54429832d055e41a481184590fba4e02710cc2b17fa321400587a30576202482886e3158a278420f8c510cba26342388e212b66209488a50518d962ff4615834317462d8c58f86c329961a3c35386892bd6529409b942d15ad34665fe8c9917462d8c58f86c30eae569440483331a322d145528439187e4f04656870b20a2518aaf0c8c12ad9562635387f911a955b600587a3088a5302130c80904c1529636586cd218257ac4a594a511e12a96155922926de2a5231fc63f0d191116a25800b0f46521400587a329763c2422286c300161e8c552875711824e9a552c7a30eae)))) (q (q (q (ReplayFast.packedGroup 6 0x2c04e80e70932126c6ac885b089631843278fb518a1112e44e800b013a039c24c849b1ab211642258c9918f618fc5518c8c887f10fca844aa38b9a3054642875724a231445b8868f1e322b2c5688ed11f823a6c49f8ef109ea23045fe8341187e30545d18b1f17fa4fdc6568eaf23ca12f41b280b1032e331a31fc593168a18fa073c00b120e002c48780e691433edca6a40e7813a321400580e7112e3df464c8c61185630fc20c86a311b22b2c74d88ff0c9e31443d18be31e7253ea228cf391829039e00588971efa039c04e8c9918f630ac61f84191ca6361c00588ff08b230fc2288c2a81cf002c36a809d187e32340058c7b01ce002c427809d18563df422c84519a7e27fc4ea912306862f1c81e8647182a03d472a40e7913a213c6158c99187e10646c38dad13c626bc347828315461b6c47f8f332046039c5f18ac91a7d039e450889d018a3b4c460845101cd2a8e34488c1026e2a8ca46409d8016243c04e500987622c3252ac01900362952225c4972301027600586d50016225c225809d1f6b345c7be86471ec7126492892069c8f23047cf4ca3a7ea323a04ec09d16e353d4342409d9f3e225c00589070896027497d868f0016345c7be933308b2126446091cd0b9a0aec3ab8ca311922ad45598abf1b56361c672893f16e2391c78c91049c8f305c5ff83411dc92dc67988c771902323c5fc8b9b16b62c5c61d8c4d18224d9c8f991e5046e2dc271fd4d7003639ba28cc6d524dd112e00586d5013a002c483844b0a322ad46c391391467128caae940127ea1f9491a92ed186525065ed8c371e72303228cc75711923e7c6a287a30ca240f428c8c08889723040058907013a112c55a8d8713c625043448137146631046168bff29062a8e22c918094671a2409b918108b24024a088c23184e38fc60d49419b5a361c34784a318fa31046168bff15922f943d18a3288971d5ca4787a3274d027644e809c854b12647ed809084f352c446b409d8016243c00586d50139039e04880e71146112c1528278813b391c45080c50016213c04e923119b21a247698f62813b1d5c005809d120e391c4a0868f274e2ad46c38a338cb6410a4a0c00b120e027472384511546031442787a314661b6436d90230446250414190d928de024422580e780ee039c320444b854a112a519caa328de391c005884f146648c466c86891ec753f481195369d0754d40af4a338016460455192fb0016241c04e8e4708a21e8c42790830446112c152868f0eae523c55a8d87098e28cca6a926f002d391e0058aa30daa213c89d95a4850716541414d859a8e4a22551c00b120e230c04ec8c1013928ce5198aa2813b227404e4101891e566204ec00b121e0404038800b109e1f4c04e934900e63d8c6c290230db653f43444d85aa6a3612080c1011a89361636a86888203391c04e8f63018a002c42787570f563ed403b90830ca2316462d8c33183e2f5c37c88e915762acc68d8ce51e7230241e1916d02023a0c5544a4f95463614519ca4f135e2a9a04ecf630016213c04e807300e20554a1b8a33163a126c3e882b32b3616548ec409d9ec641dc130809ca0ef03149558076813b3d8c062800b109e1eac7da80772402420c155809d0ca241da7b1c00b120e243c7cf86511866318c62c868f00161e8c5eb88e9156a361c4d78c1f24b601cc0c1818f260a2c74a6a8f630936006c00b8aa8a4b71f2cac15043a086314a919c103008148ae36a94a90206191a7b6c65111723192174cd1b1dee20cc71982e9110d002ea1188b9001651827b5c0d315d9002ea259423001631ec755c6511172316274ccb51144a2712502ca05237d3a5637c8e948017508c45c800a9d2b3504576871c8017002ca7b800b284622e46a2c6511ed92a9632c8c5a87eb2fac1d98bb4813b0aac914409b8cbe2f12005d4232896002c3d387a90eae0134a3183df07ea3214649882f013632346a286c3154a239c342857124e63dcc5418ed11d2e02726a2c7df27963c3c75f8ad904520c446a24aa5954a031400583f51926026c64687df190a20bca2587a90f4e01343ab8eab1a2a1b0c342857124e63dcc2b3955115052a9600583f51926026c6468c8528961ea43d3942328c60f7c35a8d05089a0cc45524d459da248cc1424aa5818a1f7c417804d0eae3aac7b58d1503f61b0c1718285207a113e18181f704b5026ea25800b0f521e9ca11946307be013404d944b00161e9c1fa8c93190a1ea4a11946307be0134a4a80c5154a113c74c8a671d2a35149398e8715553a66005944b0f521e9ca11949528c60fd464280c5154a491c649882f07be013474a91a324e6163404e95231a36356456d94f9285e30ac8179504954b491c649882f07be013435886b51a0a1134198936f154a2a546158103026204cc55081d51b1e005c30a8eb90ace30542908cd310273a6455543f5a8460fd453948119172316a04dc81119b61adc04d444f887a1134227858d0d1653b42ce813087eb002ca2587a90f4e508ca3195af1026013408a88b90ca220bc2648c5d183e1f7c7558d1519a60fd27b1c2b3257d204ea25800b0f4e508ca3195972896002c3d487a72846518c1ef804d10263d8c4088cdb0137075c09a813301d605fc6c786150d161a24229809a9ec7204cad7944b00161ea43d3942328c60134a4a8757018a) (ReplayFast.packedGroup 6 0x26760f980428f5b1eb432340c591960312407d2ed197e3b723e7d4e7183d1eb63228e5d0e511cb695c8c008e4f4fc463f44b398ba20e463243d387322ff2062c09d018a324c2598c8d0e4e32643f083d3190a191c39485711e7a256456688bf28911ca634292e30d191c9e45b83d28a33086c17144b387a622dc1e9809d001612cc28c87ad10ce219439487ce8a33002c259886510ce0f4c45e879d101d12ce1e98b4500161c9c88243d3818a321404e800b0eae1ea4259851907a612cc484800a8a3312cc00589090016031428c886510ce3564a1180c518f6326428c88250d1e027464987ef11aa32145658e970df2002c3ab872c8967031404e8d0b0cca1d5c6498c2b0f52097461f899d18f632343ef8519104a32145b18b1f1be61a2434288b9026e15c42f88c611e7a21c45418a8715020b947688fc113d22a746a08887110a0b14534948308be12cc83f8fd89be719943ab80c5013a324c61587a904ba30fc685899d0d6e1ad400585191cde1e9a685cb4511762d1406285190016219c4328d59187e2ff40628c2b2846191c08386b102222f1c6308c1508b6406228cc0c5013a1ea400587570a32342c4848c8507a732642568c7b192632343ef88271856097433293d3153a221c1888df30d1e1a2434285711a622a0c4ac8ed1159a3664a248fa103f60f4c2098375282e12440d484d49be7324c646882718f61f7c4438885193237cc77785a915962b3476889591b323cf469b82c51d313dae06c8f6a9a17002c04e80c5185619943ab8c930f52097428c8c3f133a4bac63d8c8d0fbe321468586890d0a04dc2b88f3d150e27a4a418a689a1703143328757013a324c61587a904ba146461f88e313392a6e53f8a9a933b31ec64687df190a209c37c8ba316c62c7c64c9235083242a45658acd27523baca56831d1da23bdc4ac829b1b32221479e85a909b6173c5a88a27133a018c4b0800f0416117c09c8347270114660058d0b1212342c45d80c50016496c66c8d0b0d1230fc61592db182a116c1a49231117231846428c7b17462d8c5fe8cad082a40645e386f90eae1464323922b2a1603d42ce87dd06fe05944ea8dab1b5a1c746a08f6b06c94b6ea3194791ab1496e4718d0b818a31ec04e8c9319321fbc615800b0eae240c6858cd90d12496c09b81b3182a4dfc6ac848f187d342e4818c7b192632643f78c2b0f62321437c868f1a16235496d90d915962b34562925b1da227846cc82e9286230fca76c48f09223562a18c41928614dfe1a48419246a116c9bf543196c62c7c60a834908b60fe41fb8a2b03c643fc26e80bf286152b618b8833215152564db90fe9d0717c42cc40c5818a22dc7414e998b9e0a6474c83209d07027474194950f4e53b434486850be252b2a76c09d1d0652543d380c500161ad435b8e6fa5ce39baa4ac09d0f4e3a0c062800b1206242447186890d0a52546fb94ad8c8e167403986450a5e1662a4ac00b018a238c04e87a728f2494c963546198b2518462d4df7812e37daa3cc49d1205146628c8f7ca8c7127c4815461904e3dca847c18100ed3a0e0058e8310ce219484792c78c8e508c903508f91c603127e1c4bb097a0b9c0ca908e9a9335240a34e83818a002c48188e311c23f0c344923119b24b1c3e9858d2a7e542c74153f98b5e4fe2a25cbf50df22fdaa04c5f110e14d262fa85f109e2024a8ecc097012a21c2396c73f0a4250a2062c0c5013a002c8ec93490e5a50243d692e710e23f1c3238f25008214bca145409ab7a0312973c5f525cd3c960638f250d1a16ec3445349a3b20314394800b10ca219ca04879d0f9f1cb49238647240e06c4086811100821a3412c87cf03f1203e40791cd0f96508a407c00b239a1464ab085952462203c9a451d9813a47640059409286f14cca145409a8123e7aa16d50b2a7e0242393c5930e4e1f4279ec7011e7944167be91050c8d502645e80c4a80f164c16b525ba812240a86cc593166906b60d681b702650b6ea5688d511b24a2c3f784191879031616d9139013a496c40d80c51e620b6c86c87a70f521d5c8ec93ed104a50f493a940715062b2c46a868f2ae25004a3c8ca2a80f3a5c39f8e871a89496e86c82db0016496c4339406a8471a240d88646a80f35149cad3950c8d4e9e1e9821106e94aae3288c1ea4b7027486c91d8a443320c63a95730fde2352685c58d1a154766491800b1206123c2489181a40e191a16dc09d05b6206c06290d90f4e002c8c08871012a476435986af1cdf191ca14859d0a5e39ba8c0c09d1246002c8c084911205460604e892305b6206c06290d9001646048ecd0770d11460635986af1c7e44ee247890285b7002c04e87a90f4e436416d8922971b0cc426a42db8c4a1d5c32394072852491c290855d220a3df44128867240e041c0868111036252a4344868d2b3e0aa4107868f0f920cc41718413099a0b6c114913b159623646438c7d171a305c1d393b2a2773a5c3a28a30a20b123c28c92069d0f013474350d9813a49443d35077a82e19025a2c09d12452a8e2e4868488a31144642409d968a02745518c610f2e52fa821c49b29fe023a7dacc5b2ade4132799c1a902fa535a769c5bb0d192d1604e87971f3e2a8e45e809d8016241c00586d50016243c005809d230118fe9108aca8897164c45095bf19b1039e2c9942c813b)) (q (ReplayFast.packedGroup 6 0x2854886553f83b6061c8865537988630641cb8341085231fc6448be7283e2ab43ee94f2aa6b02540ad86890d1a16ec50a87cb0d82103c0c687b92a6a166401082b6aa6b1654159808eaa2f545c60b43db87b63192a8ad515186d3fde1a48ff6aa570a3c14582fd04b53af63ac8f4f1d7a3a7a9bac3cd26e954964828c86aa4737bc76c4aa9802e006c554550d8c560d92a84c8271bbd299600b801b00322992554c0191551402e1cb8b7d06ca08048055505904e3172a7ac803285d170e2e1861484370cc410d91daa9ab223c39b888aa9671fcc1048d409f2700ac7c9494d908225328fdd0a723f552060269524a33f467c1125463803a518aa33c6d729014d0e24e9342a70b06ec9c24e6f8eca519a035c34700d5110643b8e6e84eb110413a537b87564dea844d0cb21111ee60ae87b8a9631dd47544f59a3d63d62854c03f2151467e53b919e9b5f1d7c6d754ad8eb252b2174c75905d151c60519470a30700ac8c1545d836251726a8c01b1aa14d0e4359342a70b02549c252a78f9a4a9a5a4cb490bf933f61598cfca94b1d6c5ce4f2786aa3c9a225c6d9089508c63af8230a8cb18ecabc5365a6ca04ba972c6d525c902ae1a180aa9cab0d0472a406b8c3a01aa152c86705492abe1988aae9cdf1cd4737545f8e0a51929f7c3432a19131e2639230a13f094484f52d387da4fba2bac5a30ae932b61aa8caca593026496951df91824b225a8c5a316a113b627691dea81b0d0c35191711dc1476e1ef91daa7e3028405184c2a7d720c46615381907a08dca07529590065352949c0b32a850ae645782b8a44b55946188bef20322ee28cecc831902377c6255101a526317a7b7c6472bba191274ccc3b1bbe30c2741c4612819377e3ef91109b0b0a6c72042b991620ae26a4c83920ea2b5c4784b2d9bee240a4dccbb708b62eca28fc39707362eda15cc51f0572014c3d6462d89ba4fc228fc90b05710f1600b801b067a3a0c03985bb02be1a2215cc3c50572247a1ebc3d707c2506215cc2b9078a316c45a95a90c5a4a5215cc3c5116a506415c8c63078a18b493242b9878a22d4a0c8b450c5a0ae45e58c65192e31fc60080d70fde4ba41a180ab0a3e0e6c60c42b9878a2d141ed86a3057226e44178b4d0a8a37bc74c49b9a51e2fec6098bc52a42107c1cd80d70ba918b606283dd0f590ae61e29419207a147c93e92e90571147e323864527d60444299852f091235421eec04d24e249d42b743db8a3e31621e2c9170c5a0f141ca8c87191255ccaad904d1b0a361c81e83dd251e414c60743c58c5a245c4dc8c2d18c631f464e8c4129c20f145ff941520320f945e443c58df230b41e283db182e2f943af8f390466276468d8f150e8526e6316891713723dbc6ef8b2d28ee194c1f28bca965b1a8cab48ad1127e2b2c74d83950c8e03d46a48bed17d644048818b2c9bbf377c6324f6f878a0f743448db50c8d3d2e3298bb69d5f28ac385462d922e22d43168c25190e316c64495731872556c8268bf70686194c6c38bc1207a303c395c39720a518b645a8917137218b46168c63193a3104a708bff068640645e4903d182e0e5c829868913c61caa316c8b5122e18b46328c4318021a8c3298bcb207a30648518b090c8d18b645a8917137203146ef86a32ad22b2c76886470c8a17f434492710d0a1eb455080c70b3a06c427785ed295201cc0b2817d0b32408c31687dd113e308c6c6856f0ca62f440268bb49bbf307c5838b8b169631646198bf10686118434481371bbe4e044f189e90ff21fec56b8ad1294a36824dcc91713721a3c6438c5b191230e4aad85fd252a191c81e80f51d5e303a4dcc9170d1e031445a88cd0bfa1eb4322864724a214bc39485bb0b321b040b2818d031218b460f8c2d183655a42148acb1f82194c5da903d10f2300ca3e8b7c8c5b07b443c944929ea530c37c92251ede46747b786f906861ec4332956929662b2c5628291145635ac4f0861d234e3d2c6ef8147104a21144be87d313721f7487f862ca44b191c0878111295253bc2538b992046116419682870fba07ec316919da44a3102316c3432ad252c48ff8acb1da23f04391862d06d143de3af92269a930e5433290f71a9230b460d956908522b2c7e08653176a40f41f2928f233a0d8a6a4d0f7072a07b41f283cf28921be46a48c9d188630648518eaea1ef307ca2f83e529e936166128c87191230e4aad8bc1209a3f3c87b4d499ede35245e48c4120322ffa6a4cf6f251e55a4a588acb158a2b447e08a2b1ad6278449f861d237e469c47883f707f24a246c2884521fe41fc6a454f598c631945dd8c3317e255a47e7912e9dbf1d7c76f54e797ea1f7c5fc549997ea2f347a78beca81b503462f5463821e45b2a24cc3718462fd463f8c59177e118480c5021a04244baa18cc5522223192a11d207002e06129f8c2012b814ea61008fc2a5d727041904d839b062b226f9cdf3293255c4529854528014ba637c854518ca399c62a52e3aac6325a6f9d43d2932294c46a8df3159a31e462495a118ed4b6e184825aa57332544178c9ca4b731e44178c7ea45730b46318c9d179231045ff94e1203144162e488228127023c04980911c7d42a6022809328653a66a958c7e9cdf100c4138c909be752642a292790a3d342e97488d4968b2d146174a55802e29525a2d57d1851) (ReplayFast.packedGroup 6 0xfda553c8b5022e0ae436b86d3154e51643cfc10907a21e7a553c8af116222d42fe811705721b5c36986c3079e327c122838b154e0e3c08494c524564bb45194aa788b2327c55394c52456556ca174c9f894e559a595c32d048a0a32553c1090f3f57e481743919f6a321a125d4c524563bfc56b8adf1b0e24fcab486a32c29045eafd8117115e17f445a88b104960e4436186d30dae2a9c3cf95e92c0e2cac6f791c08f3f1b5c36986c3193e1e7a553d3c319391e7e3d883ed10ee5884b11879f0d4647c49508c0517a630dc5538341040e0e6437c875f2ac22ae456b479f98823de482a4391849622bc45888b50bfa0e4408b95fb2aa2191494195e90a420454a0f8b2b23822b2c74b879f187230145e98c3b0466369a3cfcacb1da23cc49e491b9181e2f3c8ce8c10849722bc45888b50bfa57ec1c8879f022e57f40278ddd04961b0ca6884932c164aa4297856b09e64f346448c4317ce32746488c7f08524afa9e6ce5725da328c9e8842911a630ec78c8c36a5db2b146b592911a2a31743298bc2a55349147c286432a71092e45888b5115e3dbc928953527ae092c53b92a9044d37766ee94d12aa14afe3af958ca3831a8c9765107a20e103a64fc5952382214c64f52a18ac6005c22c82b111e65794914529fa4e2191c9239232a0ab318c6438b2317fe31045f28ba7182e4fa463e8341046613fc8c889d51b5636b46c687b512aa41221c8c1172bf6231445785fd116a22c4950839128a64154595d29f21e10e461f6839116561b0c36986d7257e4f0ea9b9358a57f0fb41c8961f2c414a8608b95fd177146763f28d8c9bbb124ca6f4a4d9f0a040c324439198c631f462984fd27d1045eafd92bf022e319452694670722530c36986d71bb9293608b8c652bf64afca8694c2822f22c4afd92bf116a2934457946707221b0c36986d7022e377645a83e5009a508c196953f23a6377409a830302064f0c0784391915e22d48ce92510c8a191c1f295350a5e040c9038f85065a08fc8e941179cae4a8462d8c3318120e442338116a5433cc435192a1187230dc9e68c3aa5431a8c9ed916727924a8467bc7e517f12936afd92bf116a22bc2fe94672a1a554436186d30dae588472b8a4d19ee537ca7984592ab55546aa892510c8e54d4903550d915e22d41f2804d2a1a554492895352845543602686d30dae508ca6f832d1732474aa33c3cf2c365874b099251280304449034cff9f0a044c67f4a4da2ce29346f452bfa8a622d495f4ca391b2235c65187e528014afea3388b12bf6244446292bf0bfa41546198c5918ba302463184291ca6434e2338341072e434a82acf3120aa30e460793c9190d41567988e4d2c1241549e4c3410852119c1cb90531b0e36b451c950d11b146e65628d6b15963a6c5878b53172655946064e4d96464c3c6208c1718a62e9c5b3946d191e1d742338341072e272c8298ab9147208d46d58dad0412415c72691b8a5db4f249769619ac3230da95fc7a1122223142fe8b2b0d861b4c36b96212c464afc1f28bb8ac4730e4643957323e158866198c0918c6588455452bfac3e4afab10c46729e6556e3ee955aac3f1a8c82a91f19c562b146b58de911e647c422c94dea57f4c3c6208c1718a6493437c875d09fa537c158832d29e62e647db8287257e07ec209916a965755445955467a8ce2ee2b0ec6472c370f3cb0994d096572caca9a91ccac33235471593c90fca2fd2a33c3cf1bfe519ab03c3912aea23ca526cad71b0e462423381170ca62ec45268bc8822f2eec6318bf10852045a941c6450c8e581c29992829773586462286531771586632794c8872334541c856178ada15ac2df8614ac2b1f3c6198bbb17e2448c60f46298c520d92910d221190d48969128c1cabff30cc7218bf0a50736d490cc68d25061a228cec64724a23c94aff4df387b63cc4a1f92191be6100c8ce54d18da61b5ca68561389264982b08d4a11cd1583e3278c4c9d3330f474c8c36a9cf539c5fd4e43872e390ab06cc0d18221f7c609560b82ba57f408784930192102c0c580f2ac13193c60356078c8a191c2778db50d19561eac394f92c0b0b7411352a7aafa1a24342815b0b264a9c8e6560385be089ab00c8d1123d57fe32392512a6a044a693c2e11a4d37fe0848dfea8cf40f4817849328cd57f681e810907a240bc36993d722d957ee457891eabf32e641c755f78baa2362afac3ed18b62e2c5a584c917e2316462f8c6317ae452c60455e9993a51b4af455f398ea30dc5ed8c7d18ee1d9418f88271ec1486690c8c78abdf0d34496521998ea31f4624921918ed57ae7af8f4eabd3321c6208c7d193a2f944108c16abcb104c7675043854a0064a1d904287b70f6c62d4d279046441469355dd86060a1aa1cd20100ee0554a1c4af98ec62be2ae0cb95240e3c6c8f855bf884a3f62aded169056d0c5e2318317098156be4a1894b006e080c13955a1868228aaacdcf0d110a209c5ef55998936410a152c2a502ba2c72821c15b293e025436d90432b2f165414042a590ce0ac415285950fb5560e36c918f0b26219466b868d0f96441420387d6aafb1f2c88255798932219c92e55658682119c1cb8eaf1f520dfc4788d9d01763fe2ab0c8f311de11644128fda9d5f0d0423383971d5d556e87393d09657164c59588a0aaa353cc4048fb715fa))) (q (q (ReplayFast.packedGroup 6 0x10e02180450ea535de342868902b63a842778044967353fc893884d1f6e2ce40aa8d76a33f24443e580150f161d4c3a6885923920adc0ad88b5142a1032651c01525a200548e18913116a22c490b943d249a077c2fe8011026e056ca49959305ca0ab412681fb0812104c21c8227233e13247a88d4f104a50fc5298ca30c8e2b2c5668ac515a203d476889591ad601acb0792650ae21a1434790d50df61c8c01684fd09f22d1c5c38c07125a3ea495286cb12b5499669890d4a49b00548e1891329fe473290bd4ff002a485cabe868524621f247ed94a8999714ec66551e187c2091c1958286a38700549688015115e53fc4589271238655f490b91e1116a54d450a9277292547863e5958f26da13c42dd86c1278a478290bd4ff07ae464c8f8c01b003252a28e1d2d11a261a2445a88af02aa056c8e19493155610249fd9593239b4db432251c38d1205540ad86851a2648c42c694a9260a4fecac951b99c9a1a128cecbf506823032893d4ff07ae464c00d8019008a4152888c7530e9a0c2c439506f8f26091c3a95055a6c6540a7dac87328d13de64148c5c9edf1d3c12681f720de4bfa7a4c3cf1ea93a6661b8c3b0df63a6279acc09180e304460686fb22213a863a991c90e9939362f885ed0e9937ce3a785f50ea537761e796129aa317b42b24cff94c62f22670c7010f81327e1a08ff4964b23cc6f788d6962f0b7c1124afd9e1201da577c80329e52aae68982ad054616240484aa7984630946178c290a8a30b2054c3410151298e5e08bc50a8a2efa52fd5151871208e60c9517181d0f761a083972bed0f5e1eb815b29fe527c04743d7812a025cacb4391982e30146098bcf14be57ac46f42b9a87a57cc63c4015802a242c90b4117812e54d200ac117002a0ae436986d70722245c45888b50bfa22bc36188c507ae0f6c6a883dd28321e941958823191248846f791c2904750644118f35185e325c64e8c1918fe107c3518b4d15963b447e08d99015207ec8ed8bca90475064a948ad915ae3a5c6c38823261e32549328aab009a1484b0b48238d462d145a6952087bb1e7c244838d0716190c122804f1196585a1c8c117122e22c445783db20d6193c6258c4f25d23122125cbf718022ffc7a48bf4845b01cc0388822802b045c462801504960e4411683dd0d8617f445a88b1122e0fb4afa943d14c61a8c9f3959111a90f761ee8391045a092c00a83ed022e231494186450c8e245c08388b10a4214cc2978f25240e0f6c798943d2afe120c1568409082610dc21c82270bfa510c1148a6327ce235c2018acb1da23a5c3a38c7519062f7486b8c8094c7321c64e930f17ca323c76f8c16896712cc62d4a4f962e2d6c5cd89bc90eb2c3c5a98b9313790f7608b8917072208b44588df2845b045c48b822d0722092c08b88750da61b5c1ee88b51162354424182b124ba2bbc8e480750b1a089c3ec94430b8e491c7c248758c8a191c299852f10ea0acc9dd88b511623544241958724ba33841138fc690eb52a4061856309061ee2116c117122e08b235ec48329bd0f7636b86d30ac6120c00b422d872222c408b83db07ba08b41c8c913022d092e45a811712260f8400a88b104961b4c36b887507221e9448b86bd1aa2120c1958a4f14c60ab411f959494c733fc0ae916908220894aee4a4f809a476c1468a7703e64bdc204487584961b5c36986c31162045c48983e10992005446288750f4a245c6a8848306560ac492e840915de104441291c9082613442c68aa1050e4accac081fb1b6a1f743248521149e1a8c46f8acb1da2298c9528c8894c74a9464b8d9918fd293e6438c9d261e32545928afc90eb092c45881171226132448b83dd8dae1b4c3618d51154e120c92e8a4f14c5092e458811712260f74125839087bb22c408b8913002a1e9492889170c8e0f746da8011090a120c6a8424b822e244c48b822d9162045c12592a70566480c11687d30b26120c43a4afd97fe305c1a08bff182e2f24560c39b1d412a9e6a884830562158cabf859519de1f6c527c7dd104a293c6448c872ae64a92527ca4f0d464a9464b8c7f0df250c2527cc7d192a314c37c91108507025c04a815b011e0a0415b85bb067d092e938811716e255f4ac5957f0ac6057424284831b1e473200ac1170902244c1e58dc102222d541c588b1002a1b4c3219567239253bc181925d08121044991868309e2141c1c84015802a045c240891311620f2c6e0811105060e2c1258391922e37ca141cf6f24a2449c00c424b95de01d42c68afd0b92480c66e4015822e0f2c6e0811109022d541c5961b2c263a8c5ca80150b1e14e4346868502aa244c36085c10b8a17e456089170d79045e08b88af0bfa22d44588aa7049650540f695f12b5251dc60f8c1b18061be49e4424b822e0ae436188b5115e2a9c125928f116217f436b86d32bf623141f282831e62327c5198391149e318a64fcacb158a3a6c6b58ddc949f3274a708c4128da305c9268e4d072e272c1968a4e85074a3c33287b10506327c643428384960a0c4ea8ad71bbb3bfc96c90a318863064a29832d23ca293e11491d28507361c4f193d12ad21f74347955d20460a0c96995b3149e0a4498b87d2993f318c64e930f29c230b46208c171dfe1be420a83971fee2b6456b8adf0c3a3f044f1893f20fe3c7c03694832752) (ReplayFast.packedGroup 6 0x199496c8b710d1e4bec73588bd18f64c143ae88c1182a30fc64c8c850e022d8c58f8bfd27ee38ac5658cad1da23f041a083dd06c647fc77880b70c592dc60738b709aef1b5407386b116e119f646086d501ce1eb433e8d7725f61b5407384870872191472e90db081119f636a80e70f5a35dc35892fb0d1e1b5407392d91cd6415465288bd0cfa46e45658939119247363b39472a3733c64b0c50559aee1ac4a5d4e6b892e0ddc999916910ba216c0ad95c08ecf1d6c3b38c489c9b3d148ad4d7781ce1b545b8444b80320ab4a1d8408878b12749ba40e7878a35dc22586d5273e039c42f8e4d0d663edca17926f17513936225939f098e217c34286891c9a16340d9889d285a2ea26bbc3c50daa4fea073c85f0daa386c0738d1717510f1645e83c495371ca43234895953622121e2c6d5078a21547be8d77012a4f343c788949aef35dc1e288551cd61abc4879055165b1b5404c853f165a4d5459c50559efa2e6436a8ccb0ea939ae1e28d7710aa3df436a86850d1237d4a184d77878a215436a8e1b1a2e4e1a29dcc7d17fe406c5f2415982b248621e2c53b078a1b544348645199714f43a4d2bf0c8d0f161e286d525a21b549e6919f1ef914ee1e286d51c3614ec3a488690b7635dc97d8ccb0936056c8ee91cc999721a46658d3b20a935de3448d7702b639aa3a4c6d51c3622cc68b8f2325fe1ac48dc43c58daa0f143a486b111661b549e18f7d124612449c3d2d117511d263a48644878b1b5434286891bea508c9c3944310d21d24aac83c4a8871b543448f7d286306cc83b54238daa1a2434288b31c36344c0ad9445295222e400c88691e454fee9fd941f90be4e7c45992fb0d62501c9e1892309222ea29fdd39f10be3364344938703662ea29f4c77918914f9e4818b2d233d4f3604b92a69c9b1a1472693cca7b71dbc63d42e3992a1db463e42778662135413b82e2a79b1a240d9919e912b025c0d9849f24321a3401084ef11294f167298c26a7872de49ddc48f12454e1e4598b7926c7123c98bc8b91245128e6d68d870946513463e4ccb9996006a29dce1b29c637d429d82809e3b075478e5305991a31ec3f28c989a4331f4a158d20a5db1dcc3ba8bd4a5d3091c9c852d99166248a4dcc9b917694afe3948599243201cc2ce4751848e1d42954c1cd09794a9e48181b324321a34277874ca543025448181b324321a3401084ef28d12cb64348b2c96730cf4a228b39295d4a1621483dc8bab10a46758341072e175215cd42b057149de7688d988db31b6443280e6807f005c00d803ea4cb1dc49085213a51e2b2c5688fc1127e484c9445229aaee3092909c42906c5298600a924d14c147d643191f4a387218486c512784920f3c7b7d2131ea93b4e60d8c2917a2309c616938717d5349e72684ef1d411b6e43187da8023045c69386db09360042767c15b09361a0a693c1170daa349a735c019287621ac7b74d27822e005470d8e6b1196349a6efc6fb1bbd39ae00a81171c3600740ae8d13002e1a342c98585120a3b4a70dc49916f1349e6938019002a045c4348dd78a7e1d32693c117002a010c29d919f16f2006a29dc8690a761d3208bce6b122e045a341c095242d158e70d8018822f045c36b85628cff3b3c4774563802a045c735867f1226232c926919f1d4214f42b18f851162349c00c467f9cd6244c4658015022e49348cf94931ef2449c7508e6b116a375c0109593049a104420488b10cfe1a0c991881b2c0a0f8414692850a36185c2e54dd7802a045c926919f29263de46eb92289cd7045c00a95fb0f16244492691c30042386c00c815b03763cbca4f88b5142a284473551c3802a045cafd878b249a499442690650dae470a938cc4108ce305a8e1d19f23864bfa932c015022e57ec932809502b606ec90b52658f1649348cf92650086005c7bc8dd6a4cb1e2c926801f245149362f985f70e99349e8c9886305621f6c3418d27220d48a69b68ea0a42f56f420851c390c60ac43ed8dd70b2a0112893c30105fa1d3a7bcc303060e1d3a776cf7918bd1ee615588090fa517266278829189916ee0ae87b91a25045e00a81170f1617247768e1b0b76025c6f9824f122e12a27dac74b114928460398a109ddb005408b878b0b76215c726874d0d1a14ecaf045bb822e24442e480150f16467c24285ba9da71f2c36082b7031e48a208bc1171ce34b4400a4b398be217b473b4a6193ae164cabe86848f733b4c77641178b92045c3dc8485090600623dcc8af002a1ee43c28793022e29840108015116a16ecac9822700ea1f2c7384a61802a1ee43c28793022e22bc00a88b50b760064ac9960323251ee62e488af002a467c242891e8b7722d4a9a41178b92005408b84850906467c3dc9492822f005408b87b90b92449c2dd815b02ba2e649b687548b77005445a85c9022e1ee489388af0d1a1a242dd87cb142a166453084ef16723ed23dcc0150f0a22bc2e487b902ba101ca5492312afa33ba3dcc0150f0a22bc2e4868d0d1216ec2ca957d0d8250bc0c687b92951045e45785c9002a467c45a8116a33f3a845cc8ac70e9d449e186887299471efcae688f096730c243aa45c9802a328c3c58dfd1672245c2e44b399c360064008c15b0021172648894ff002a1e2c59c80431aee467c27782810d1a21640aa874f0d820bf42e485c11149)) (q (ReplayFast.packedGroup 6 0x37b497e44a198fa30b46208c170df21d6c20a916a87cf1b543448137012648c401f884f28f2243c15280950132039ca37890711662ff46158c99187e305422d94970fba50b20afc0950132467c9cf41139f6e52f2049c8c1012503be98988c8812700fc48780e701de144428485150daa00fc48388b30c7651940af88552a22217442d86850d1a1ca4799868f0d66535c251811327e6024c1c383e704820e4a1c3c04d0259057e31d80e701de144436a84a10d66057c1f3947912064fcc821415f81de1284359868f0c76519407385110a12145436a88b3007e3a1c483890327e6076c0af849d070e38fc2ac8561009a17e4251868126022ce41c48ba082bf37dc95f815e8c7703bc36a803f0c76544442e885b0d1a16ec0ad91f08c77039c07788b30daa4ccc25086b30c763c9468980e71ec63df2250c6d501ce195c077c03f121e03ba089c1591c7d03be25080ef0d5e1acc6a881130daa00fc1f3904b1206216c8d58e3ea097354407784a107ce1abc35981130daa039c24f9043a4a238fa1f3c6d507cd128645e86d5207a039c077868f1aa222cc01f8e87120e128442a84a3009a22642b744a181ce03bc3478d5102261b54459803f1d0e241c25093cd094644fc7be81b31f732bf434644a18942240a077cd510daa1a24077864101d6412a6a8c6d51166039c01f8e871aa23ee40ad8f250d1a2bf444c85649aa316ec0ae8d510d193ee636a80e7022649448f84f258936240a6a8c60f1aa1044e459803f0daa039c04c809510ba243c7bf86b31f7251e4089801f1e4a4864a0b8d1382be0f9e94180e682bf076c1f34113917a22cc073803f1d0e21747bf80950daa3ee419e86b302be2bf43a694790d1e243c48384a3227e044c6b144a38946344a7dcc03f0daa217424c89029eff1b5401f885d012a1a24481849920ed344e9828d129e8301341444e878f1a0272689cbfd185631ec61f8c851ea62f8a59ec49d2a71128e989948f09462ad2595c3cd009a2caa1f3d48107ce04ba4a0d19d1a4118fe5bb90c716e518e61969314854f2504611403f854e00fc459863f0daa18e459e8cd929ca1a225a6c77517c11b663f78bfa8c7f0a9c01f88b30daa18fc31c8b3d258d1ac663e90e317c918fe36c8f088c7b5504acf42a791820a9a248c7ef0df218fc46a42a998fa371c64342a7807e1b5468992fb1d0e18f415382a910ca4adc00b42a9807e22cc98b8903280e124400b42a7916600fc36a8d13283e22f46508e870d621abc97d868f01ce0a9c0628f090c2a15942b78521248e52a43238019055204440839055009e2094a938b4d04523d0463d8c99190a532c76bced71b893d0652288c8969b2ad455d8d871a36436c39f86f918f2308c5a68c7c9e13025c2c9833c854f00fc07386d9208656641534e87807e22cc59e4d2fa776240a1f4c3e9050d344e46086d50d1203bc073868911721a1401f858d2462336489d8641215203ac821904a967b219c7a04aab995a32945fe4a85893a4de2522d52d252e2ec201fc03f0c72039c01f86d50caf1a149288a84807f291401f86d501ce195c0628aab24e61a042b28afd8bda13bc90c4aab807e1b5454d4a458daa1a2401f865720ee19f68ec81b31205195e36a8ccd01cd17d61ef8f7e807f230401f458989323c22262caab098900fe45e803e8a5b291446442a7803642a201fc6d501ce150c45986250cca00fc6468c9318f61bec3ef88b919320a9c6508c85104e4f4c54e88850c0614b434786850ae24e1c209867d1e4514b637d8eef24222b344ac8d3d1a610a9e4598c991926386c791882510d235640ad86890d1a1a3c2b88eef1a5e34c201fc6d501ce22cc2c492fb0d5e1ac431c8f23167a00fc2fa849729fe248c9918afd22b621c4153852c8beb039c36a928301ce1b542c486af0c7222cc3588f2325f62cf401f85f50cae21c201fc8690c2a00fa59ec49b02b645a22fac5f50bd64b6232bc0e70b121a3c35986af0d6222cc65080990c2a4bec15184991e6250f440d8d130cae2b2c59e88de8caf3b4449c88c9296e329432b871e9a2732545ff8c17190e344c1ce91b28caf07ec32b4d139e6250f429d8c871d0e54622c4c6d511661a1434488b91e46544407786d50d12056c45988b91e461a142f891c92a222094a1e92730ae2344c0738641007e3cc4650887124aa3ee40918413124610e42c480911f8e07ec9ba938717f23d1c60853878f7e34bca2d537597fe3d1c60b403f9c3634ec00c803f0acd34f675a8d3d16a14d8e1ca8fe71fca123c1c65355991e1bec63e50dba1b6321a96cc5650ace01343d451dd97f61db45fa510d8f52013c2b44afda21a2bf289dc0e30c8118b65648be281cf18b40734f41a2764c5a316cf410c5a22cc15286d9117246e6acc8d58a1b7320c5fb8c2525ba31d27a0cf4121b6039a0a7d2310d0a1a242c6814f1f6e53f286dc62d0daa213c3dc95a4a0ab3df4248892281cf1b5407387ac9e831b5407387ad1e821b5431688b920aa121c1eb86d90cb6299282ac8b925b13d06316886711664d8c7be4e6baa8a0ff26bbcc39190e30949bf8c0e96e31f5c16888a48cfb3ee4a04462d8daa039c459867d18a232346428d77193218b44878c930c12209c3b187e11e822a745408f3d0ae21a143478d0a8c5b1b5407387ad116619f46bb80e7190a323462886d50c4a) (q (ReplayFast.packedGroup 6 0x5749738f7d08b2242461f8b4d0506358c0848bc7203229a2141c5ed1991057659c86d500d6356401f8c6124d2111a04ec03f1672318436a90450139053e9a591c6813b2ce403586d50ea2053c04e8ca5237102760a7870d167200fc630875119321a8c60a806b0daa05744878c3f0b76216c7be8459117e4c2c9fb8cad1c562b4449f84bb062202745848d62813b2cb42f685e7013a1a344528155103105763a886d51e4647dc36a8f2300d60a0c438414f8ea22ce4035803f029e46e443285931b1e463cac18d3902aa05742038b791529053e59c803f18c21d4403586d50b76191463d8b2d0a663214628875d029d16ee59c806b0daa16ec6ac4751967201ac36a8907116e31ec3228c9311ce323437d803f18c22cb464287512a1214cc6284b2d8a7e14f46ac815b2431161604b853f165a16149724ca590ca4a547914ba18f061d325bccfb719dd2d369738df71ef92ce65a6943716712d96aff8c08969b1b540359181007e49a46a24a7da9b229f259cc03f1f3d2bf61bb915e836706dc0d98fb91ac5202e9b5934b1ac61294717936c8f97309c6148c231bbe30722ddc15b1d9e008490c42838daa01ac2dd8b391efa00fc4058afd02b6486434480210f960a0a59cc49b2876006ca544afda40e34ec6b146aba14e1aac8fd40318062240a3a4c8330e912a6e0fb825294fb30cc5f89123177529969cf885f093e2ea252ac23304e1239e4738d59093645e479248e790ca164c66b8f0111ce0aac3eb49d9a3b607cc12d49d398260e745fd48e598a6377c63e489f828e0ff2405c90310aa248a3f1c2d3056d1d464388f251ab10c7618e87e3110d1d2611b8e328e5309249c846578fc60c6c44345178a2e3032011c017004518ee1218df2898f13146498b4d18f113165b290fd17c50cf61838c9318f21dcc62743078cae4f6c62842a5ac1a3cd2048cc5109fa31ea011caa9003600645328a5514fa377c011406b807e01ac00a86d500220242062cc9526fe304a048c09510d62de424e848f11964f9a035c09501321b5401f84c518c201ac64c80c5091e243c5bc89031926321443391c9060e3234a45921d0fc22b344ac8f3d0ae202447268e2f067902464878c93091e240c4338c8d0fc22de4642803f18c2487456689591e7a15c45658e970e0230547378be315363ddc41280990b76024432285211c16328439f40c580d61b54152849d098a30fc01f806b18c2326435186d5054a126461589af15a224fc56289e115963a6c20c830d1a5e116404a8c1506920fe49408137178e1a2422584c7167253d465380c508a22f8c3278c51009a4a7c2b78561913e408a225c68d15fa1912152c90310ba248a035c90900d61b5404a8099054a51e424e8867239238bc19e92cd11c90a9615288671efa112c405942e88971b5432285610daa241c262806b187e30ac152844b1942031463d803f18c21484323872924e6114c2b7863b17c60134223463b990a3054228823313b2346c6e24561898a1b5403582a50f5a112e01f88671efa0c246308ec9088714dca5f42a5898a01ac36a8907116e3234649803f18c2026463d86fb054a3214a848c511eee1d22152c03f18c252fc04a809916f221ac29b83091ac6158495f406b898a1b5401f8c61012a026424c8903239201ac1c98109088d01ae01f84c518c21b542218bfd121230fc4838c15195a0d0431d89cf0f6a22dc70d8c15007e31846498c85054a32344138701013216ec5d18b63012a31ec65087df2a1231447bb864524320244290813708963aec7588647082629ec07a8b7d00d62bb231dc6d51c36131464289071a3622dc31d44c58daa00fc3a8886728f2274c4878f7d167253d42628b718ca2274662d8c3318123164407c75b2841131601f84c525561d444e98867101e1b54a3c890f1efa116455a8d8713c62dc4328803f186630241a489d096e32acc67288671efa11644879479182e31041a483a31dc92ce60af889d285d274e36a875110ce203c69749d18832426a472c099257e2cf4048480f8daa131448387511212219ca3c880f116e32847be84590ca200fc60f8c3318120d241d1942115663394772480f8daa1d44433803f16f20c243aa85371f3d1d4626280990daa00fc7cf94290c8e14bc95f46578eda4fa2262c499098a21747be44c5898a126404a80991efa472418389231c9a00fcaec84c50daa126401f82a50cae248c7be88251c361944a058c090992364c5eb46578daa00fc70d93ec898b1b5447284c48c7712647be88250daa0a9470d8f3119423c5a2fcc3a31951110e22184c5898a16246824561803e1d54277833c8a2b0c7c9df44a38f2647d2250c6a32ad10f9e3b98c74829f314464c930509fa203c6464113882a3782086c2472059039e7ae8528818f1e543a84093a7b2317a01fc11325f600fc049884f0d663edc84191d70daa031c047810d0c8d031e04988b301ce00fc74386d5018e044c42792fb0d663edc0a7908323ae005ca54414f8c1e164c5b841138126336406386d5007e213c0a789d124620064a5340c781ce00fc049946f018e1acc08940c79182024c15280950daa1a2409b9231007e213ca3c88b301ce3a1c0af890f0132241c9478f7f09e614541f38ca50c8a3df4323855508b20c2417f89d301ea031c45280910fba553c6bb81fb0942525c6018c2306fe) (ReplayFast.packedGroup 6 0xf640838103071201125cacc650d4632725c6c1070206158c0204b798c8606e475047899aaa42c4083934e808732cc29e82490f1237cc3948e2f008612947059400969b15f441d87be9673362c4644b2d921e31b258acb8f002e2eaa584d1611d4d2b0e14c83f6955f32743638c7095473f2c64e4a959ad6499a480d0a325a62402546cc23278a30b2534cfd3182d29967ab8c9c94c3319c63887e518d5276662984fd18f927369698fe291b7106446d499d993a4ae447748fd848a381a0edd16924b2102a0c3c1870352076a472cbe9176630148978c02919f1fc446748998c9e3192438cfe91d851f2e48b8c428c9709246a74569840e1dc43f791608a4b148c2928cc484bf35044438e31058a097ca99455f9a5631c43488c62895723fc9bb42dd9b5a28e4716836b068e249c213894a84ef1e4c8934219851a0a2c198822481ff01341ef88e5066e4eac8ed8b9503aa03fc16f82d305ba06b413b40ff809a023c19b83df2756476c12180ff1c3e239403b822504322674298850b0ad222649ce421987be037c3e540ff80e601d430882250a2620647da856881870f7c02689d90519023e04783df009a04c42fa80e103aa03fc10c80c30c9614bca54421981fe023c99a40ff9176023c02683df026203b407f8fdd0f3a1e8c3ca87a50dba21c207fc08f0bea075402683df0262038406195db011e1922061c21126e60062047c8bb018608640838103011e03fc3d2800b14c2058408483df009a157c255832b06120a14557821100ee0104283858b2a9112ae90384ab0a6610dc20782ab056601dc02085071399157e2479253240d086606180ff0f4a023c3ce88c1020e040c3d183df009a206c10c804104224dcc47e92068433298408488c1011e03fc3d2800b0f3a0134010852f0abe159c283844900ee086455794a304b529861ef80e91017075c43c455f8abe13c42db85e50b35030e083810307be01340618a610a5e159c9d1880a91cf324c6428cf31919202e1ef88e710f2075c40548e787be03a408f88e694c301041089373240e14cc2b385e924a1030e08381031182023c07f87a50f461e741ef804d0186047c0eb88fd240e202c283804104224dca47ed25310e30f6c3289450818703fc3d281070f460f7c026887901d2239c28380c304224dcc90392531231002e00b800a81ff041c07f887111fa14cc90348fd90e20cac8ed8211020614bc32194a881ff023c1ef804d01da03a408f8389018603fc297856a8713008410888bf1c020064299924481ff030c283844900ee0cc41c4408f87be01343ca88e5011e481c29a856d0bd636e2047c79507be013495d80ff036e075404788790a6203a42b6856b0b7e239e2248b8d00ed2396123832b05190e2644a828d09aa0e2412d489581320254195828d17321352438c3df009a21e42b6856b03ae16fc405c449273201da3e5c0ff03aa04aa3d6c3b3068e2b0a3a8c61918e51b5636a8015022e30bc45785fd1162449c60c8751122e327420f8c650d463b845658fc101522f2c3d687cb020e481c75084a30a6e50fa3e5cd5513111eb6457801514c21b4c666943e8ea3327420f8c650d463b845658fc101522f2c568893f1886247c1ee879b1dc6032c0df8dfd025e041c9ac46d587ca53122ddceff1bde55a22c2c6250a3f4aac615444b8852119c715870b15a23f0474d893f06c62c548c840ab985602ac5fe444791f623f40de4443916600520ccc4671ade50820cbc199032e0dfa203c65b189d0e865a8829d0f8902460488c60854b1bec3ef93dd1cf90a0e28f837c83670e845e34153828e550a062ca9d111d02763f587ed129d01ae5e983bb176d00fe4db8a23151900c639f8d692841005e01888b100621b5401f8015002e24349cf890b02a60044035809d1a9a191a04eca650b26275c55191c2802f00c4458801680473f045be4017807e00c400a86d5002e06cc011880b02a600fc01880150daa005c0118855287a2094666890d0022027401f8031002a1b5400b802310aa054ca1e8ccd104a2434008801b0f96031409b844a813b1a3caae8689062604dc2b8809d018b3a64a1e80c5287a0a949bf815d91ca323a00dcc6318be3164049801b1889008e481849f012e00fc00a92a1254d005e01f8031002200540358017121a23f42c28ba880371dbc6854017806200fc00a806b0daa240c485882510d2008c00b801b00321e440214153920a00c204ecc5d18be31640498c450ede22547b940318daa0574141809d02a600c43224153807e21942c98d8f19b23c240a98d0d0d8100c61418b39007e31840ae8c990d460274615806b0daa35642038111093e00c46e68bfd083e0d0c9348bc701ae57dc1ca838c880f01ac59c8d59007e31840ae8c990d46027461586d5182a111c203890f187e26bc5689269127e4a045e34407880e148459c803f18c2057464c86a320aa2094221444796720274615834900d6356401f8c6102ba326435186d524d22f1c45f8bfd083e0e6c06b95f68887324c6428c7b19421242203cb39007e110c63042838daa191436a809d050614cc29f87ac85072ce401f8c610daa53ec36a86451672027461583490daa01ac6ac81b31efa00fc630815d19321a8c1418871121e30fc4d7841908b62b144f083f9026e3ee2141c6d5013a332a0aecb39013a30ac01f8c610daa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f846148e25192e22c463c801718da373c61e88e519062ecc30c8b489c4b30a400385fc9b9f22bc64a4db39166317a69ac0810106211a385c2070e1529f61a082072141294e21483411da923964728a338f220892472c8b324f921ce6e783628e171c2c2148fc48f3f0f4481e8cb90f3e2d54439479f997214fc81e81bb0f3d21ce9b68643094921c60dd919e8dab44041aa8c5f192e0f944588c79030631b436386910c3249f43d295fb009a21c41128c1319060d0437c901314723fdc5168c8b15ae30a45179561236e4bdca9541839162005414181170306128c00c463ba87a23545668ef70c76478ca4c463ba87a23545658ed11e620ae438e871f1e122b145038acd12b23bdc103820104122f645e98bdf17ba2ccc5b98b4d2b3610a479e88270c0e3d8477594ad0afe0c0428086530dda18647b58baf0d9238942ea8ed3179e146e24b902e8603282c50989b31e5a249c0318ad30d92188488d41d981da06aa0accbed08ce300208bc8b301e700540ac810d002a1e4c08b80f3003237f40ec40f3850603ca0acc0f3002a056470d8283820e473a0acc1d9022f00543c98017022e22bc36a85fd122e09dca1e822514a6056441282830d8619143238e710a7a4afa141cf3f254a2b5caae8d870111056600a8793044a245c00b91b90e9e146c121824702b23aea112cf5d1b7103ce079891701e600541128bb9199a4cec36b8e1a844b005c08b8015116a09dc480928f115e08a4a62922b14662b2c5688e9b127e2394141928881e703cc0ecc8af02bb005c48f40f382ba00543c983e1060218ec079828f23c2012c00c86d7199903ce1f0801d116a00543c992f7044a01c407992b7233e076231dc6d31ce10c06195815d002a1e4c0acc01d02b200649a2924d0c89056636b801f012e05620aec017002a0574010879326da46e48378753049236ca0aec0151f0a34d429b88af002e00543c9863b04861d3c4398301104a22d408b943f0096294c1468289224e0e541f081fb14fa0574741944923864fd28f8c0150f26476600b86d4a38720a46ef92249d0730f464b8e83185146e629e874c84b30c2412c51b38682112e1d4844a9e770ea466884290ad22b2a74cc47121d1297e52f8c4099ff33fc5e5486590ca219c00c415d94fa3a6479d815d19293cee9098f3aa05b40b46324f2b8d8e3452708c2431a9d36ce7958873012e384253ecc3317e2307c20a8a7d1b663c7a795d38b1e55128662084a1186546b63638c56a31f31a430c8c5aa303319c30c8c58a2f32f6430c8bd68f9f1f3c63250b59e6228e2064c0c91f09042e85a8bf48083042c02047518ea231928b5c471290d0a9e9478fc1054e48a27aec791144b14dc66685f71eb915d62ec829d1376289404386d10ae9457e26788a4a2772f7c3f28bdaa2472f341d98baf1fce3f941ca8bcd205e12342408be7000e2f42888c85b2665442e6798644a20b0ce445240e581ca3e1287ec555278d436e2f990a9837200627b7c2490f1e3dba853c3cd26e1428e42888530031426e8e88367004a0dac1a3842722e50b761d482070ebe1be46d58dad1b1a1c848e883670b6213e445582dca1071d64418910b110941de37c86ff0475415649484f719e90fa63d183e88be31f4c2f887d892af21844ab504b8fa61f6c2de8596a08b327c6f45043878e3702681c4931a0540de18f877104d540b63488c72a047244c621425f8eb252cc3f9825e9ccf229c30c8c6d18e2311c7338c669fdf193c6234fe98ca62ef224cc49b093200627e9c6c725493f2e991840a9f7310f42044ac186822b024cec99d190d3ed6159840e9f17211423988f09f0f1a547bfd0ed1ef53df638190369ec714242b24f5d8c922de43224f57918235166a294f69e830064129959c9e6b1e1c799d24d1d41356642f8d591d913ac67588c669e4b4db429f8019086e12140ab840a8f9316f496a87c89e471b1ca914f1791aa3272784d1eb161d3c0612181f89dcb12142044ecf90c2218c00c4ec3890a006275dd36d0e9a4d248884eb18eda31b2753c82919253a363c78337050d07660ec84d48f931f243a64e6f909a201c45285b70fa1393653b82889c7f09243c791309c5f318434d8c6e9c37216442b80189b1f14dca8e938c93af2fa45e68fe5114308cc6f341839b1e164c3698685030621844eb82d71142336c88245358a6a3e2a705d41b28ed38063c782529bef326433f8c9a9bdf319c3b88bd8818f1b7436f8537018e00626f6cc590eda317a1f4cf4107d10cee168833a9b17320c609950717c135f61e1902e9aef21548584d6f8cb630c26b4c61923fd011629780449ac70804004802506c605d47f74d599cfe1f6a659ca0715892b1e026903d02123a340d7925e8e5306ec93440438e52010c1248cb3158e06dc1c74d51820e35526a6c6df0dba006201cc039007639b459d4d3b91de0be44794d2f8c121a546854d13982630343ac8c0e84c730d41318bd8854f3a6c51586f9054d3436a828c5e9a0b46dc64b4cf39fba585a677cd6b140e46da66cc7ef1ef5335e3638da099973e1c62c4cc98eea4f7a654c36706c605d416791ac8bbb376c42185dd0e89329e45588a70ed23a7c4769306994b35f40f64c4f8cf2169c46a41c983923a2a5d9c34326512ea63618ed887131f7497e4019803251fa081ce3b062e56fc2614045809a) (ReplayFast.packedGroup 6 0x3c2918c53d0a7e04442b180f0a44b192432281071e652e3629e853f1719486670d88a48ddf1fb43f28874877748c4377913b244a4c141d28a6924320eec92ad2291182380c7cf524d8fca1fec5cd89bd190148969129218a4631bbc89d9219287a48c467b524798ba1f9462c5235989a1f9462446efa43250f45f286ef17fe48c61d892128ddf4864a1e89170dde4c12915c48909160062914d3531af948669148be524323102914d13b245230dc1db83a9261548a689d87e5187648661db83a90bfa4c121ddd2192276481c1da94412432481c89d83bb260a489648b943c99ef33dc5fa5219a87a2f945e483b507763104909c9172609481e5e187e5177d47ee19a8076a3772b6456b8e971272361ca4d88c9260a235213ac275077e12046e08cd5231b46340d8801ca31b557c0d881609bb702dc4c34ae19bb6210c57050bf84021c82850c39d068246522c2c78f066e127684888a4874f2d1461594f10a8612741d38c250f0e1e543c690a1156a161460f88b9118242fc6164585968a1612850c49d074e30943ca8bd10eae2d1461588c92b5a0eec8238bb48da31b4423588f2967f1be46d58d87147236641ad88d6893b289461283a7968a30ac8508c2f093a0e9c8c68c2323762d14615875b11922acc6b58abb1a362ad46c3849d15f62dfc59f8c2d15d252947d4808b1986481c67a8fb123f5481e6168b4518563ab48fdcbeb23ef19444608c1ea31b2d1461588bd2555428600b8c21168a30ac24e90a1185a1a541d3851f118222f4611875b19822ce4614890f2a790e9e5a28c2b07460e9c60d451f968a147a512ca251b710e9e1bb8b4518560e741d395ad17d6023c5da51018e2a463285fcd8718462fac7568b45185630a43b68dab17a251f48c58c2315f62dfc945910111ae3d640bc90be968b22cc60f8b451466531a8f0cb450f16089460e4b4591622d128e7c9171dfd2d164598015239e30bc60f8c210c32309461186f9168a306c24e86c7208a22d45f551cf921a241461188b5183600545f5890b239d2d1648b8b45122630b28e7cc21184a30a43ac86f90e1a2dfc59f8c2d251633445658ed10e3e3bec34a849d116617547b58c1e983b307432d8c2b0c9e22cc60f51c38bc20bb479651bb91724aaa4decae9294a26f2671c7f3084a08248ae8ce2a2eb11a4478511b996236246685101a516235224ec49d1856300c88088b32236483c36e903d28ad446e459911b224f23341c6511b8212515a880c49d185622cc60f8c0328aa382e45983d10f3e042481780150c9240f42f981bb0dc1127632f90eb093a1a5461080170ca2307c45e8c2311822fac46888c518062ed4a788109208e40f465c8c250016534429086f9168a2cac5e88e0b0762406c6f387dd045250bc1c9449d8ca2307c8758c030cbe2ed424e88bd18462304a789047207a32e461285210eb6440492b8dd3072a54f459c5101a9e2411c6128b4518461be43ad8e0317d6234446286e100323a1c5958bd11c160ec480d8de716721f74114953d285e4df224ec8bd18462304a788109208e380c81e8cb9184a1b7c2908019093a2a149b191bb072543ae61690a1917222bc28f5083879a2b1a83ec34701a60d9a780d0ad0e3e1c7410090548427084c780506f81123f7e87595b295870d24496892912b64ec4561414b83724d42020c041029603227e9c7e1105234ba12fc06104bd06163cf818499db23446764fc58df2420a15cc8d105713af637c8ebc939b0ddc4e6467d836a19f27c2c76520f92246488889085af217c16b4b4d8e022d32341c10f0d053d763ac94b29e7f21347ca47498eb21d220abc85f0fa105460a88f848297052c7c2410f82ae3e12078c10f1f09037e06f8f8481c7038c7c240e181c23e12057c0af1f09007e00f80f082c3007c0b0401d803a058224fc49f17313c265ec869b17ad3bae6be8109015a12749c586469dcf32dc464876917c132ee0268cba933b2abc4ce4ed597e6001c6104bc582ba2f12769d271193905660ac8be89d7730d430c8c329d0741ac6314e719fbe19126e7c2b1061d35667308e85186134169dc8c5a99db557491a93ce96ab47d42ee4a538bfa2ff2472cb551d463e122eec01910c22eb216bc2d71ab1061608483d100a2518c45a818482bb22cc62f815d24f1146e07a8e6c87c71a547e9415d91ca057467643dd8ebe08cc4d589d514ea2b5c135919504621774a38415d91ca320c0ae83dd182617f41a08355116222bc4598c79192a317c37c86190d3628e45158ad714a22b2c57a95210826243468243dd82ba24342fe88b111ca0f741aa815d07c6244c0848dc128310f760ae88b3121a1b520aec51b07ca05745638c1282bb22c42fe8a5311ca320c63c86f91b9e0574636851b04ba30f45af8b1b08520d041cb8e2b07ba21cc5658ad1019608241008a2b127e4acc82781bf1c4b270c745415d9b9e23440ae4a539b9e234448f80170d2a31b228dcdcf1c4a005c636869517c222c463c8dcf187a146c60985fd073f0e7c5294e25ac02373a385c39f06821c2a5d9d17506d5146e45a8bfb1b9e22c463c83d117662f8461e88e51906146c676c44318d9146e10383a908521d7c5cf8b5f16361a54715887315962b144558345068e3b447e0916323f2281c773836b0ff233b4363851b192d33b633a867102d2136c6764bb38bfa)) (q (ReplayFast.packedGroup 6 0xf9445991c9231e46ac83d88b1009a3cc4a0691ff184a0d0460784971bba4ccc1c690db19e546ae459921e9f9f2f746d991e11e7622c48d548db9b66209c9098bc0811b02347e788da9ee33dc434a882718d1487e32791c8a0432fe461d8e2b07564082909c6530cba22cc9095021959e2b4452e893f2041484e4658825188a36e48e45207818e3332810c8250852073c9b384c308b221fc4818eed8d861bda6d9cbc50ca636ca66bd02119ad0c6e3be831b0fee397a2e4c8b31dda100c41290710c9e1722414cc6d105231aa8f0cc3d1876209c61c51c99a1a316a8e0c64f1a1946ae63a8c77104e31e2890cc350d2a310288fc8c118c511062208c88a0f7312c4138c4ca00b321c64a8827191d1c2e61c8b57172e2c4c60795750e153f7e084902f22da0acc9eb933526ae17bc3ed4f85909a1f4a7b1c4f90e413c264148f729c3b1e5470e4ee18da23cb4724911e9d5f221444782c505da24aa740c0dd00124a4a6fcc8b30021374e41a86cf1ad9257e7bc895f1149354634a94ce975f35540838f350c892d862fe90a517f918ee0f6801116890e463298bc485731cd421484ad06aa234443b8d510fc22d847d0882716e62ccc5eb8f091596374c768893905724be42a287591b323a0476e8be317ce3dac2ea83910ca618ec1e88bae9aa321dc62e8d5117be0ea421484ad0eca2ce464683550e6a3cec45882b89ba72b2c49c92f916c222c45f14d519e121a6c6368b6118d533de34f894e96c31f847c2483390664faa5adc413083e10245a24a699fbe3b823a5cacb15b23ea44a643bb98922f546188ea917dd0dee46880ed260a22cc1bd944111a20eec53284a501da4c143a5920725061f945cd8b5b1e6237e4923801514c2186475788d101da4c141dd874b240e382c534474b8e96194c923474b91a203b4459930487772d84468907b01db448446884a506f6510407683bb156a361c7b18a65002e298434a8e2b118233da076c0ed11a23d8c532801714c21d2c91a837b288235442528f311bf2374c5b087a30d2a197c3289207248e44fc0ec894107b233dc8028b2b14d140167158acb08520e8c1a09285167228ac43980b70eb60b3406e8b93200925061968095009a474c11f9233253507666a69251272903b61bd944111a23d8c5328017085a298434f88d9159624e48d58d5101da1d6c5b0874b246a12941dd87a304ba2b4449f8fc102ca017443b8b590ca2073402692471d1644fc4e0899703b233dc4a083cd14d22e04942820d0196077c9198034928301340d58ac7019625020ecc3d903b146ae46380ed8e9648d446884a506f651047b18a65002e10b4530869f11b22b2c49c83bb02ca23241ca83b9075a481c67b804d035603b48904fa788d63e9a89dc42d0d522ce21ddc3bb01dd448632892469ec723ac462837b11a224726cdc52f1ec51d2e4688d9b0e9541a61a490b49cef1d0c17b873e9ceb487c46c4d9b9166193c9234c27826604c40d78d9a86f72d8446892131cea39dc2528d5106f61d6c3938b6126260cdc3ab88d114ca44ec5348b592242030c8ed808f009a0f7c3288099012a29dc8ce828d248e2e648e4906904524bdc4e58471184e103489f955f22a3038c098513f8a5e142489f513b9aa20dec3ad84a526261d5c5b08b591d270134749437b91a22d841bd88c90ca20eec32f92470f46481c460804d19ee0e745348e93a07a3a4c5958fdd035e00621bdce7711a229942a184ad1aa212947988df91ba62ad455d8ab31b0e346c6b592a3011644ec63b8b930fda345472d91bf1cd21b3417a915112c2430450d8de316520dec51c513b91a239dc5328d510116361c2528df90cbe19449039247118233dc7d8924d234e3ea4613917d14d144865ac808f296d427e0df86f69f5f1a7c7d74d51a51212964688d51260a22cc4688d51260a2d8448b9441094a29a484f8a65248e22d492f91c114c22a5654a8ac4a13f2d844688d5120f7242c9824d5196c2197c32d907b240e48d46a88e1aa0f72d8432d90b1246939de4878b609ceb196c91a4c27984e1f946114dd38ff21fac63b4a8d8be617b434244a59cea2d8446884a514ca242c3a5c65b260912963a5853d1cee41ec0888393049244ec2528e75151a1e7c94f4a8d82220e341ca88d1260a448455a8d870cc2481c6be8dd319ee51042148f270d062a3283dce770e9639d45b088d1213e0e4c91881090f1649649034e778e9614fc73b8019037646aa73bc4931cea2d84468865b260a22d48f0907b19ed1d2e3a58e771cea2d844688649021203c490391b90f16496633093048e9723443a593050cb639d23a5cb611c36044445a8cf720f62d1424a83930e96192273ad23516c21e3429b8e751aaa044492c43e78ece0f9a83dd27120f54a2663a87e5190141ee83d88d125125104945811714c14a2e94b928b0756481a945d28b246a4a5c94fc65d240d4a5e5b088d124fa29a44858e9914c94a2e5b087a10d2a107c1a188d125125104afb88b3248e035c903927d144a242c5348f3127922992941cb93161e2d4c5b088d11e624a0c5348917186e22cc485801523022994757ceaf116a33da941c8c511a222cc923801514c21a6c9389289186e4a0c214930aa513245c5b0528391a2299439385b50cfd49f64858e0aa4e3242c5b0525f802e22d400880f303da2d1292cce1b2372) (ReplayFast.packedGroup 6 0x25bc4dd8e810c56034c4fe45e382da107c6c388d111b222f4ab8416d8626278c6d68d87083e0d0c04488d91f422c142d986ab0c4a05b434f85e31e3e0da4014893312a625bc4dd811d1d01178e0b689e31b0e107c2508fa1160a236404485b306261a7c015895313763da4337899b0d561fbc1a18a390e263c9c86e416d89420d5489685e3113e361c04487ef083e23645828fa113c605b22f1cd87088602243f785e30d57361c189844315ce2c7c2508c610d5626cc4bb8353193638a420f88d90112278c6d683431e4e38bc1b4862b01a618f451c81ef07f12b9e7148d87094202243f78b05083e3e8446c89e3113e3f7c6328f2702db38bc0b693ef1ed2078c57389b69c5f00ac6c380890fde107c46c85b3160a3e8418989e3068624cc4a988f512fa266c4dd8a39041a3da405f8e2e9fbf227c0158d8701121fbc20f88d90b662c147d0831313c636b41a183530d56254c4bb89b313363da431e8365076208340048e2f83c6551a31ecd8706a6107c46c808913c60d0c31580d31472051c0cf863c913f361c20f84a111b202242d98b051f420c4c4f18dad06860d5478f8369072a0ec41d9802902ee448c4998953129e25f44b789bb1d0218ac0698a390c7a11640f78b6b28ea3d548d78c8883df11cc23a81ef113d18f6ad994110c7a07ba714cd87083e110c25088d9011216cc5828fa10626278c6d683430cca2bd434f8e2f18ca2c1c5a5893312a6253c4b789bb1e4e236c78f836907663a0246dcd87083e236434f80890b660c4c4f1834311b638a27d1d0ff2b653da620f834307f24fbc17890fe9c5323d451c4cd198b21a6c6334cc596c62c7c6624a7d909e1f4a46dc66f209e078c9f744a1802e361c20f88d911a2157c25088bd15a9128600b84430626278c6d68d87083e23441a184a111b631bc58590091f62022446c8ead1ca616cc3518cf512a6253c4e089bb12da243c89083ad1c6a0d9438c8e811192368c9bd48db9b0e4252250cd87083e02243f78d6118d9110e25084431162361c044890b11b527f68bf8a3891b7236c3f7909518cd26a675687f718f123d6166934d0e25128622184a11b0e107c46889a88cd719ac221c4a10885236e84a8c6c8c7b02040a344a19166361c01984a11b0e43c496e8f68894318f46c388d106aa0fb4250466b9b0e107c468855f11b118f64f18d870686333c2308e2b0fba56cca0882910c7a19ac386837b1fbe3e144598c5b002a1be48118c568cd73f7c878463d9b0e38ac4f18461282205b466785b32b660d0c88483131b5a107c31e80290166254c4a7894b133626ec4b689771166236c668866b1e3e0eac06e90f90c56051c04081ef147119ae0f1866b0419236e62f8e29178919ae715816d08c20d541f6825d2ac6533470690ff13fa020441b8d6b028e19ac47a463d86ca0da41d483ab0056078c5e2895319a229f2189cfdf17160c4c4598ba28627016402a807b00fa015c03c902110ea028c0508dad1b0e107c044831317060eb471a84c30e323e8c500431380b2015403d807d00ae01e481088751b0e0d0c7ef8b8b01121fbc5cf841f11b21a3c07687dd1b5a40245b989e30d2a2e3c58a91a306260064851942f0fa60a4418183f71c3211c45bd4313883e0c4c2c6809507da534431e868900e204dc2ce8f4d11b62dea811c66f147140867ef88bd17153f7e6c380328e271c4c87d44df89ba137a7e7c3751ee322fc1104443802e1f2c7b8879308853dc6459801723b21f2a688c8b711622462577c15b1a210f5e94a8aef0032121479783d69acb1074aa1400b8ace15bc29b800a91bf10c435488de958f3cbc0de4aa39aca223a546d0290a010d3e37f834f145129f64cd820c94971fbca58451592a6253c4f789470a2a10d24d4caa311b2327246dc3c71d720e34a68922b151a1932118c231108a11a490a487b8cea1fbc46a8ac51ad62b2c52188ef11e634ec41a819f1986288443d85a309f2160a43dd2650c6e02cc85647cb916222cc7b88c7f17ce22d460087cb193a21ec1d4902290f72f9c63f88b518023dc463280150ea2292c3e58c9d1222325c43d88db29860f443a88c6529862f9c600887b1fbe51da43dcc890df21d7c1038c19158e0d041198ab914fa26a41358a7510f63a7a3e5c01518e632241038db30f96325a6d9cdb319b11f2e5b58b27175632243af8c65002a40b43e58bb3840e0ea42148e2b1d5221cc56587fb068e0d147e08bb323f13dc65198a4a9b6749dc5654a4b9312292a563cac7183135ce204849509260062626c4671ae65332563c3411451236e4598ac717ce22d460088db1596324463288b118fe045c37d87510ca62f2c613ce0b2b423062563c8b51802324464b88db15963b4486b8ac691b7236c5254ac7916231fa46dcc91115e325c90e8c9c8b93241463844418fc23dea15cc2b9119620946dc88b30882244c45885c9121a50fa220c2b911661724412907128a6233446582b9104a1d3429f90710e9e22cc0db8d4d16f2091c0288c27177106de3a6853f0c8e240c0db919e857336cc2e484410572241480242b99b66172422082b9121a236a15cc8b30b9236cc220890d23c2005c7b888b523c638ac565882720422f0c63591c9057218641f291c1189a22c47988a2b06822b1c60848db9902236c6d98c810fc2172422080171ee2232c41285fd1f9e))) (q (q (ReplayFast.packedGroup 6 0xff61118b9f16ee0b0c4588ba307621dec59883d7157608a477b83fd0e9d0f5e051809f07624382111c2230aa60b0c12e884d088613f425c8b9310061ccc45e92cf20ca3de43e88cbd03ee16e487e92d5114a257c1eb8335056912e65bb8553174e0b0c89882290d5612e45c184290f4112e6161913104521aac49d8abb097218f23d0c93b14060ea49f844fd8886088c5bb82c304ba01f403d807900b2015402b87a109fa21d23d0c84d10061ccc45e9065197a43f48af895e89fb0b5416191311cfe0b0c2a98ba7082644c411486ab12762aec4d58d8709722e8c6fc8b8f15ea22cc5c544b9876244f2221c84d16ee154c5d382c300fa01ec03c805900aa015c3d08875088612e427e86aa8973104c05180a1135624ec1898a0316fe3754680845908762e0c1d484b88887015c02c807900f601f402a82c30f4221d44268b770aa62e9c22182290d5626ac1898b7f081e34cc3e98fb702aa1f22355c2070146027c13483a907622e0c31ec9171745110e161913084472ddc12e807d00f601e402c805500ae07ec55886ab10ea088c113960503e60b7c2218f85173d110e2a98ba70586028c05287ef0ee218f45d1874f1be62094431888900322a7c54e916308862e0c7728b7e8d57097455886ab173e1e864018f848d572ddc0fd863d11622e8a31ec3b10ef618f4598469f919218f66ad909c8aa7154c45b8b928aa7154c4578ba28aa7154c1d8863191762dda2a9c553173e1dc4386825d11922aec49d88bb0c7d154e4888ba30eea24545c183b70586028c04f88c9157624ec13884fd845244c2161c07d00f601e402c805500ae1d5c161887509fa2e8c31888bb0aa62dda318c05700b201e403d807d00aa0b0c43a84fd17461d5c05180a5174e18c45bb88c10c7a1e345cf87ef111e2a7c6a28939227a411c1d28b7a8c7b18c45bb88c11716015c02c807900f601f402a82c310ea13f45d18655170d18c602b805900f201ec03e8055058621d427e8ba30eae154e1d890c712762aec89e44fd8eae028c04f80a50bfa1e2c3c888af1166081c5cf8b87174e2e2c3f784fd20da29bc5388dab143a26c454e855304da222429091e68c570ec45bb85e38ca212864608b8a87fb2094865414b8a7a1d54322814b0c910b0e3c28ba30f0e0aa632d8b86852743241904153993a51b4154411d800a0ec4992408181021a7c34e89528103236446a842d0ff2254a021c8b3008501fe1628eaf064226fc50f8f2d0b0604ec3648676808722bc0218c9700fe32243e594c5116231fc37c91f10ea231cc64e8cd91596309c2fe407f8f9631943c982251311010e4598c652986010c45a8c00808722cc3e587a123b21d444888b95122e310c64e8e2b159622c463f889918aa309c1128292800b0d5425081ed01020974021802b0626278c6c3841f0686358404488d9059a16cc49988f512fa28e403f80050012078c73540819b0e430203fcd87083e236402189e32b6650440f1866f0009000e6c3841f11b21aa46c38089083e23642d98043059a00ac18989e3068624cc4a7895312fa26644dd800704ba23d451c8003023a001400481e307ee0ff423a8146800b010c6c38089059a107c46c85b3062600ac4a989bb129e2664499897d13c60d0c1068e532a8602fc0a38081033e3e8a001c00300fe00141068d611ca6054a0b6c65f177904760218d8701120b3420f88d90b6600ac18988db19ed010e6d68343083e0da40148f1f02da0c4c4f18d87011223642d98177023a1c342f182c3126647a44be896f00860ecc51c87b707ee0ff40cf80b30d56051a021c31302da361c20f88d9011216cc6d6834306d200a408e870d02ee0b0c8f485e30942110c4f18c9b0086305451c84710c55010e1a18443083e36b41b4811d008618c4ae58bc6808712842218c9b062605b46c3841f11b202242d98dad06860da4014811d0e1a05dc16191e90bc63c7c1ca8461075235245f18043190918c608a83770942110c64d8d87083e236404485b31b5a0d0c1b4802902ee0c4c1618cf513be18f478f462b8f6e56ca161cdad0686107c1b48d8711b218c46d68343083e0da44f18d8701120b0c1fe80b32212067c08e88d902ee3c7c468862b076603744b48977028e199445e855e8c57110c3158c608c7b3c9c1de462b917a04722f1c11d0e1a36b41a1841f06d2361c46c817701123c7c221831313c618ac05b85e3058644241fe819f0cde051c4bd896d01ba0ecc4c945e3816e18ac0bb85b3005224cc4b780dd076656d20f7c0f1019104766d68343083e0da46c388d902ee00a478f81ef0c5602dc2f1811d01b9178e6c3841f11b202242d984a10626278c1a1896912de25dc4998ead0586442463f83fd08ea19bc0a341ef9b5a0d0c20f83691b0e23640bb80890b6600a478f8443062628e40f783b3019a2d8c63d917f277907be1a18a391b0e02241bd87b11b5a107c1b488d902ee16cc2f180291e3e05b425084430626278c1aa863d18f62d4c63f91e9076252dc1619109224638fc1fe8c7501661c14381892f126225f44b789bb03de1aae57a80dc8c7b361c20f88d902ee02242d980290626278c1a18ead1c5a24cc4a9897d12de26ec74095430d3618f22f1cdad0686107c1b480291e3e05b4221831313c6361c6498b5f011223641d985b302ee178c1bd8c7913521ec449989531296) (ReplayFast.packedGroup 6 0x90c12387b9264601dc8dc934502a212140e98f03158d028e136805700b201e403d807d00aa1aac43a88c915763bdc05180a5111e1fbc2a9462b8552027c5b9824704520f0c5bd826d01460284315845909823f8c5c1848716fd18ae154938b1205178e29b8bae85870f0c5bd826d0146028423384c085530aa41618b97013e353c5b944a18eda1f7c8b242c38c560b0c5c185e31756027c5b984a10f4609b405180a1157e24fc26084590ca22e2c45e865f16de013489f81d912820cb442e830f07b23932315c26d0ca223245c5875b0e79178e1e18b7b00fa01ec03c805900aa015c2338651171622f431544a18942154e5d388b92b09128646288d112450b0e13680a3014202941618b7f0aa62e7c3b08cb715762af477b8a5d111a20944178bab162a121c48189090d862e9c34a86f688870cdc25042c388862e9c2f1826d014602943b08cb7156a2aec0028ef716ee223c3f782c2888724544848b9f08862eaa315c8750eb611fe1e18b7b04da11fa2f1cb9f0aa7027c5b983370cb6197c5c38b6f09430f7c8e9444384da028c052844288ff50846d193ae888720bc3b08d67196d0ff60a8807687870f0c04f8b730cbe196c5b79083170d0f0e04f8b732bda0c4e08492f50c9240f4157c5f3245509b61ca809f16e6178c5bb83b3073a2dbc5bd865b0ca22e1c5c581091bfe32e4026852f22a1088e05080a50d8e1a5476388d8818b24545d3409f818a2e8c315807900f6015c03e805500b2088c7c880c517461da41e18ba711922afc49f844316de027c5c1826d08fd027e189807900f6015c03e805500b2088c7c882af10722e6c41280a3013e03145d1876907fa0f0c5d388c9157624ec138823316f608a412e84a1077e2ddc31f811d10062dfc2408fdb1baa1f449b0839301e20ac42c880188943110c5b7807900f6015c03e805500b2088c7c880a3013e03145d1876907862e9c4648abb127609c41198b7b04524c6c5bf811d08ff2ddc32c84a0888701e403d805700fa015402c82231f22028c04f80c517461da41e18ba711922aec49d827104662dec1148abf127e028422184c117060f24056917b16ee04745bf444380f201ec02b807d00aa01641118f910146027c0628ba30ed20f0c5d388c9157624ec138823316f608a455f893f08b202b49be86ef16ed0abe03c807b00ae01f402a805904463e44051809f018a2e8c3b4831311922aec49d827104662dec6b686c3207a2dbc03c807b00ae01f402a805904463e44051809f018a2e8c3b4831311922aec49d827104662dec6b686c30452346c34f81fb0cc219143238b870a4214bc29981111cd203c400c8b9b055e07e21fec31300f201ec02b807d00aa01641118f91018a2e8c3b4825d173e20bc8658a9f12723b9a1e1c3c30c610f5e3b488c8878703145d1807900f6015c03e805500b2088c7c88769116e21d4103869e86272eac1898b9f0786241c5d343c3818a2e8c1898b9f175601e403d805700fa015402c82231f221da41e183d711910f0e1898b9f175603145d183c307af0edc31e43c387ae2ddc55f893f157624ec5d5807900f6015c03e805500b2088c7c880c517461da4051809f014209c4114823316f62e245c184c108b20e2c1e195ec87af2afc49f8313173e2eac0628ba3076209b431e4313975601e403d805700fa015402c82231f2203145d18769014602941898ba707fa2ddc1d883d7023a110c65b822904662dfc5cd8abb16f6125c77b888d111e0e4c41287dd0fa61f4499982b10bde42a21fec0c507f90c4e5d5831312122e0a189c8d10c6203145d183b700f201ec02b807d00aa01641118f910ed2028c05080a525f22aec55f869f1dee24ec49f8207111a3c342a993f10982209c20a880108fe27e454740c5818a0c4a27ec54509f9031606288b516ed1bbe5c1826d88524fc2062c26d173e031427ec8b11725031603c807b00ae01f402a805904463e443b280a3014a081c3f780c51b3109b627e826c8aa701e403d805700fa015402c82231f22028c04f839914a913f62fe807900f6015c03e805500b2088c7c8825d06aa0ea421493f1140226b445888750ebe18fa25cc90d175503166d580c484db245c5c1422380ae01f402c807b00aa01e41118a4f09722ddc1368ba309fa2e9c2a98b930d5722f4ac2463d921e2e0a2a9c3b1040e1dd46648dbb2139110e05180a50ef61f8422144fd84da2e8c25c8b770762154c3ab805700fa016403d805500f2088c52788b7117221d427e90c71716081c37d8b9f13561e346d58d43170d154e1d8805700fa016403d805500f2088c52788b7117221d45c582070eea1bec84e89ab1b56350c5128b8689fb01f403d807900b2015402b8875218e36ec86b426d84da0c4e4578ba684db088c25c8b7700ae01f402c807b00aa01e452784fd0aa62e0c48b822300ae01f402c807b00aa01e452780a3014a2e7c15c888b153a361c189844104d9154e21483a920564fc227ec07d00f601e402c805511621bba111c223097322d41fec5e317450b0e45f8b9284db2dfc6fc8b8e8447154c5d380a300fa01ec03c805900aa029402b8223173e0ff443a87ef0ee2223c2a98ba716ee088c5cf805700b201e403d807d00aa0ff443a82070ee21fbc16180a3013e2a7c4d69163218e09b45c18395073208a45bd8df324560e2a221caa31661)) (q (ReplayFast.packedGroup 6 0x232455a8abb1566346c6b58ce51b920acc1a48cd31db211c415491950bc200247fc42b3984a308c4508bd08553015401c89e30692334c76c84712206465c8ca85e11ff2021c05d80b9137628e47a683ff05824312005c8bb118a005c0a8803b011e09b474382a90566148429b800b023e22fc98988c915762acc68d8d6b1b92191c5d483a6801707542998019065e14bc29b8521118a3a1c15481d7002e054401d808f07aa002c224807706ea4bbc10a821d074e48cc98981311192156c55d8ab3114a346c6b5882519a63722005c5370a42231474382a903ae054401d808f0c220b543618647024a002c2dc85c529210b5600b88bf074e4c4c4648abb1566346c6b58ed91b910ace74382a9056618442b682c3824a1922159c1d711820f5422486c100ee0abc1ba82150c9204942ce92331faa15aa157c11f0c910aa60ea82830552534432242a9886e023c1ea8483220e102415182b1055a50e47e7946b02524e92141c4370a5e14cc00c8483220e1024156946a84db005c136428185f60cea136c8c511762462111cad915ae24e46c388c911b248220e9c3f707fe05ac872417f8906102417d84d482a3230470b403b918200ec1d28e16814b015401c869b0c321fbc7bf88d5158a35ac5038e7d10f500ee04788c1222d00e60a8803904da05fc5b1803b16ae197c59788c103a6411c7f2403984da05fc5b1815100762d5c0528ab319ca197c59788c1208e00e2052c223166605fc0528b6284470a040bf8b630eea088c5a9428182fe23245b1427b81da3dea136cb4702fe196c5b14223917a0542052c0a503a705fc5b1803b16ae196c0c18b46836f14dc849878710d21d4c9a58ea082a32d2c0bf815083071e5429b922482ff00ec5ab8a33168e193c4598b4a814b197c597403b80762d2c0528150807700ec4608b36807702945b1803b1a362aec0c188c9072a0eb41d9839d16862cbc59d803da05e40f41578cb8807702945b1817f014a2d8c01e803b1b8a2d4c45e86511695060e0528b6302ff1d6c5a988bd169605463288b62814b22c45a9815116d605fc5af8545014905fe2fe815116d622c45a986f91222245c5b38b4311662d2c32993c9165e382c59d415191622d4c01d803d002e24144858b4f16ce2d7c3ac8ed719b103162f984ab0a8102964578b66807300e459b40a380aa1a547bd88d90ce219d416785a702d647a204fc34b2bdd01f615982ab021e05342c58076803701f41f088af00b222cc45a85fd1162010c2518793044a027c48b80a1244a060c29e853f0abe006408381d50c8e04cc09786c310e2032c051801b1cce02942098f2f168a107c83540a59a0e18dc33f89d88147015406581930abe1ec44128837106a1d3c121827b01be3c74680841305aa115403b84c90b3e399c83588d915962b145218a070c6e193c6238b47189219c44b084f9144e160a00dc8b3115e22c463190f10fde006a050c8b30daa17f203ec79300fa01644579065123d01f603e809f91661e4c1128bb880fb0164251879307ca01f43a782432bf646e49a28283020e191c0da81af019204cc06f827b1f2a39bc96a407d909a57ea03dd15911a90166251879300b101e653b8b170fa5016642f8d4d036d015e6a6939680ab028c5d188b3171603145c580a31746027c00a8b8f0d2201545c180a1014a22bc2fe8ba7085238ac1118acf175629744858eed00a501560518ba3097205445d380a31746015448b8b9e80ab028c5d1807900f6015c03e805500b2027c27e8f9082a3028c4898ba2813f028c5d1809f16e61e4c4598b8b144a03163278b868147015c02c807900f601f402a86ab10ea028c3b98b870eb62e5c29b8757244a57b2051c2a9013e2dcc114826d00ae016403c807b00fa01544648abb1a36054452781d31cb62e5c121824701462e7c55f893f05862e0c55a8ab319ca05fc6b583c316f6031422c837d070623cc1a080f50d862ddc792864c818b028c5cf826d1192074c55f893f05862e0c06282a9013e2dcc114826d00ae016403c807b00fa0154355887511922aec68d8151149e074c72d8b970486091c55a8ab319ca028c5cf817f1ad62a046c38f1908fe209442b8e1b11de34c434186c30ae219a41408b8e88ff015c02c807900f601f402a86ab10ea3c64347809f16e61e3c1548243048e11fc5c791b929a252aa23fc05700b201e403d807d00aa1aac51a887483a709b44648ab5156633940518b9f02a205fc55f893f1756074c5c1847f08b2154c42a862a8aa70aa413693f108260f0c227840882ff015c02c807900f601f402a86ab10ea293c6c382a904520f0c5bd826d16fe3cdc5c28b83162a245451a8ba682a3028c5cf826d11922acc67282a904520f0c5bd86311706154c3188b8300ae016403c807b00fa0154355887504da0aa411481511f224ecc41283c3089e028c5cf88c9156633945bd809f16e618f422c92db06fa3e5c1a0843b16ee103c0bf93a68c7b015c02c807900f601f402a86ab10ea09b4154822902a23e449d9882507863f6c92e825a8c6309b4154822902a20f0c22788c9157e24fc5598ce516f63cdc9f8847f16fe104c22c840882a3028c5cf826d11922afc49f8ab319ca21340a88b83058618ac5d54151855208a41e18b7b04da05442a9cb7f170a074e4878baa82a3027c5b9878f066e39bc832884d0552) (ReplayFast.packedGroup 6 0x42b21eac03921110f0e01c80551c9d0e9602a803920190e0e01c8fcc86eb00e47ec4373807201547fc4371807224c2007c039001d0cee01c8928866b00e402a9026865300e4496430f8072249a186c03900aa330a16ac03900aa256a169c05500723cb2161c03900aa2582159c03900aa2542043c03900aa021a157c05512650a8e02a895280c70154031428380aa253a136c05519e9096602a894a84af015481a422380722492110c03900aa27d210bc0550072253210ac055198d07e602a803917ea30348ce8b0f186e2f6c2258c7c82ff2fdc5ee870b190d054667688d4825f4bb48208bda825336ac6c38129094a2352094cc7d18c64d544ec8720824b17e4782412197c631ec64c8c8d260a321473190f6820354c461540e9993630ac6428c7b182a1be47fb40e18fb617bc825403b8f2a2d52005c0e1086e230445d800b0abe054401d808f07aa22fc1b8821d01d20e9c1a484130abe048429b86490c8a289407a87570202232400c86e115663744435848f19ca133c7b2830e8243157c98988c9156a361c91088d918e2318c63e86191fe103a620981150f124c4c0748101874e494c92882230d862ce476c8c9c81d304bc48782af0c89038600588bb1182054401d808f07aa0454074810106ea049429085370a5e14cc07088bf02520484323817f025e3cbc36f82d482ff4c4c46288c912322ad455d86df1a3605fa094d3130a4201cc09488c9156a2aec68d817f03aa041c099417f9b0e01cc00e8019220e3f1c1d392210692088485a93270fb616f4a8541298252191c09981d5025f243c37041298a420454083918d0032243c88382d4824b0f54080837501d2230445d800b0abe00ec04788c50546191432486c3020e04840928383117e49143ab81290ace13cc2e385b9025e1e340bf845904b24d5c0fc87d1060a3534a2791bb11e504be3d4891911f63eec6a641298c1a184400c951b0f51049628393a30acd04060748075011e3dc40fd821703ea07cc10a837301d201cc00588bb1182054401d808f07aa045410e801d0252103c6a6848f02020e9c1a4812f0c86049499c8754824b231498987a9119204946798ab5157613540238dab1b0e24ec188922104e62f845f28d9917b504be080848f025e355432493130a42232455a8abb1b0e346c9108221216a219c269830e8443229c7289178843b0754083812e842b07d410b80e900e6002c46081510076023c08a864524d249446668521003a006420782d50a42243c24782151206229c8bc9181231e20946c98d8a842b4c4c247890311920acc4339069156904a60ef801d081e1b842f785f72b3a1f6c1e140e98016087409480e9042a08840ea86e105863f72110c0e90c920854074800b043a04a4460808f07aa041c3708fdd0bd204842b2837504420f541ba800b00e20b64169918d09aa103ca1342158c8a03a6005821d025222ec0a8803b011e0f5446285210a6e14bc29980e904ae075c03b8647023e48cc10a837484af23141ea8115117e0b5432381070032120c26a832f123103a61ea86e10c8607540dd812f09aa03a48fd8918825323041ea82570dba353436f826d03ae01dc4878615024a14bc321858902c60a0c094856f117e1472141c375042a0322092c649024a33ca136cd4d091e1b74460808f07aa135448783290c2a01dc074812f06ea190c2b28221917e3a2411042579182023c1ea864524d23ddc3238533003222fc487848f0a3a18542b7812509aa0ca48d48902843b002c0a8803b011e231413681d700ee095c10e890f061908760eb80770eae023c46286dd1a9a123c48788fb119218545598ce505060ca41ea81d7118a0a8c32482d305be087410a80f5024a463418792330ace335411484f3197a0e041a48e4a84af22ec462825712310c3632282838a6e0a0a157c52105a9095e19a87970f1a00ec460875711922acc6b58abb1a362ad400581d502a2023c1ea8115113a132c44b82570c8a1b0c37085ef05460b4c3eb8f31055e102490242af86923b643a88a3885470abc1ba4257912e1e5c3c685210a660b5400c843f0546095c187426d91760f54462826d0a5e14cc2ae8383026604d408380e9003201dc194821509aa528c247889d123109b63ab88bb118200ec04788c9156635ac32283d5118a1b0c1368d4d091e13540bf88fb06524cc43aa8283917e1ea2136cf2102fe1164a12417f91461352005c8c500163a1c136400b87aa002c19d844911760a0c255817f0706507400c88c10076023c32286c304da1e2419784d508b20c341d2807701d23f3a1d2c01723ae22fc98988c9156a2acc6c38d6b11e60e920bfc8bb002e002c19d8449050612ac46081510076023c1ea81150042077c45f8a250a3a15940bf83c3094611fa255c1071af5128e30785eb21b111fe2b0861487874c4c4648ab319ca35ac55d8d1b156a361c90282a9074b29945ca8f1682ff2bbc0bf94d10032183c93a4283802e054401d808f022a148429b88bf05aa2bbc141433b801622ec4628017067624621c1c0e1246604ba19dc07507aa23147438611067610dc577817f050653442b285c521e50cee3c48611118a3a1c00b81510076023c1ea8115067604bc1c185650a4222fc16a438380e616742dc85c50d150cee30888c51d0e005c08a88bf05aa14842b681210c910b5602a80392626)))) (q (q (q (ReplayFast.packedGroup 6 0x30143af883287c31be4214842f180a2f4c1a08399040e28e41ee42198d8e18643518ad71b0e28dc46a8af52b1219d41678413026e05ac205910704da12a40c9830c81431b1c33f88ef08262b5c51b8675026e102c88387290951027e0218625002a172436388d10d4622c445a882304960d04050811502ba027c1cc82190a8a20bc1198941254a2c3c33f88ef13961fdc3fa843115ba11dc23c886706ea271a10ccb13113d0286468865319fd01e60218625152a00442e486c70c3217f41aa88b10d4628cc03c8ad915ae361c51b86531c5623544948af50ce21f7420985712406028448b8c39180a30dc37c95a081431e944688a6314be0f94026821929f2096a03cca330086189454a80110b921b1c2fe835511621e944778825155e558456392f107c2028403c882f2a5601349484ac780861b1c55788ef104a0d543d28917133a0f9402680792a5526764ce8f4a955f4f2c48b9606952b17f40218625168a19ac56b8a950d8e1d4c5198014952b010c8e78043146654a24cec6a31c562a548b3495f8c4a2ee2456c8ad14662b1a456c8b3002a22b45578c6312be18644588c7d190e1be44ce8c9d1696245c6208653208a2d1c5e44b4b916a2ffa5a3ce0b182d26765638a33116a2ffc5a38c17068222b44598c63116231f46438015133a1be44af8ad90c3228aa5a3c8ad1166382c72b4b43a1c618cc16e4b3b821e102a59bc6d11a760c32599c837045e272a597c56104b12c5e6d88b16963315943904b1785a6578a58ac5010e41204e81e8cb90d86148440988ee95df17cc1c781bb83762e62576c0b30ce92b9e3cd8da51cc92b8e3ac8a75153a371c7ad8fc5145f0cec80a4a2d8eb21be451c8a09217a28b48128a75153a256417484d9145e3d6c7e2831d05fd22b64568ae3044a2b1a54dc30315352b8e563879111592b1e4598e82958726d41864aa383024632545c0d301b2225a53bc277002929566ac8e6117a9293e29c8f66944b038c9198130943b03ac40549fd999a14dc36b8f3293f30f1c124935a93eb22a41a283470e42003c9ff41a9876206a24efc7a30c2215ba405c3df101504b6096817d0191276612d844f10a61f4a296c2a3138906a63ba82070a5904ce0d481b102651836214836b22ba032c39084f315150c061008eb5001e284a17fc8271e7a3384839888706023ad2091c04d079a144400c8245051a0cac17f8123035504160828cba8a2301341e6851100ee365428482d9048257148a842d985160b6414645118a2218342b7463f879a21e22e4c95f0b92257c48688b311a2157c31f8c3513b231b44588c670fde2b2c67585fc8c7f30d44ec8c6d1162319c3f789df0c7e2f648b185fc93bf22c431f8def18da2766485895e937b081c1a0839906c62ab46d687fb07b926a641a830c931323045f9495f93121d4e457804318e218942af89a9181618fc5ec8b0b137a30d43a9895e937b010c63888b118ce245c63685450c9e311c5198c689353382c7f449939e1a433c836463f915e22cc2af863f131322cc62b463f8ca62ef431f898918d118fe7f7863f18da242c02188b118ce1be4457891718e2194c5de85fd186a420c9e48c0a8c7f22bc6388653177a22c463387ef132631a42a2864f0086311c4868c350bfa33ac5658ed11b323bec31f85d52106302a4c9c653177a26260c18fee92c34b84478495f916a2fca10fcab1043d256e16a89a30471254e22693e092a342c46668d550f1a215c5bc494f81e245b24a6ca1f04b1250611989409297026442d91048ee3252c3b88ae292972f843af8c828b433e0c2d085cf0cba09b42f54941a4ce3a748c84933a46604b2498c701105e570c4778ad915ae3a5c540873f0bae3cf2492c2b9124924be101842f1e8d24b66468bf9073a3042495d3131d9524a61bd88d4924f326c63f93b3191124967538c8c920b0d04a6e43c582120f1497948f5820228a246dc7ed0fd60962467c67b0cee12e434b828287a73f945f183d31829228e21392a891433e6462d489f814a31d244cc91707b5225e187825891130b4c12c41f999a207e20bfc17f18e9027e5ee854517b5020667c8e32807300e404f405580aa020203fc03900aa01fa43dc055198921c602a91e890cf01547f9451580aa145241cc03900aa3b82419c05500722eca400c03900aa20ca3a5c03900aa1d2a180c03900aa0c023fec03900aa2b0a3e5c05500723c023dbc0550072470a1eec03907b91e8601c80551bc51e1e02a803913791d4e01c8055236515d601c80550ae9097e02a825e8ea30154467473d80aa00e482a470b80aa358a2a8c0550072154216ec03900aa0b72292c03900aa1492377c0550072426a081c03902051bb601c805522e51b7e02a8ca88dab0154a99409d80aa0272360c03920151aae02a892a8d430154824469f80aa56ba334c03900aa455a31fc05500723daa31ec05500723a52318c055163118ae02a8f928c2b00e4a3845f98072460a2f5c03900aa1ff22cec0550072389a2c5c05500724ec22c4c03900aa401a2b2c03922fd158601c80551c91157602a80390dd912be02a8039095d156e02a93108aa70154984451d8072015494e4507807201547fe44fd807201547ff44b98072413a255c03900aa2bb2252c03900aa450a251c03900aa452a23fc0392155112e01c905688930154350443f8072) (ReplayFast.packedGroup 6 0x223c4c98a9f1da224e438f8cb1115244041e88c84893f0ea43f78c87093e2a7c49c8cb1115e321224fc31f040e0ea412e84ad1626223478685b30fe622bc64288c9157624ec81b82732132127c0bc88b90506316c4a386590caa00da24fcb13245e0dac590816f047a268c1414433990631d412e87710752280450189391dee0f966588f0d07c23212081cc83020631d412e877108660f944e78ef71e1a0f863f783e087cb040c1f28c7482070d041bb83a906aa320c18f825d162632143bd93fd156a2aec55f8dab1b5a3bdc49f849f18ea081c52581a9190e05dc0818f0d0ea222e462d907d0c6a2c6224fc355190632143bd837704ba4ff455f893f093e40c42338c89002e22dc45e8d04893f10a445b8c8688672c4c18f83a9020628047e083e5840e2e041f0c8af190d040e37984c302f2040a1e8c8b318b50eee1a09146872314445958018871715dc34c8670859f2f7468a8bde850338ac5628a0711e611ac69d8429166e0b544bc84b90cea0284afb8347028903ce12e8429006622c445990f101e6316c5dd85451a5646b40e783ab1c5619fc73a8ac5159e2b44422884308d619746b58a5d127e021c7c184c3138a2c5c03083228387070c2358a0484ef1b4489982d2839310a45658fc1228a0eac7688d8d0df22b4449f875d0e3a12948f984f50412080418789bf039209620fcc329144505f6058837e803f007c91940f3802a006c079415d8682119c395410d8df2057203cc5cf0bb6342a019c8b5116200cc00b85c902fa043413b8079121a0e2c30c86a30502303c5898c8318720d0466c864f0fde07e479d8397250a194c1c88acb159e312c4398bdd019603640698bc10dfe1bf47688e9b14ba1c4410492b30f962a2c0df830521150a0601980170b9205f4086827700f224341c586a30c4a1be414082cf0f4a0e441a083471a26304c6d9921103f6462425583e5009a0594a958e9103550e4601980170b921864351865323fe1fbc5e2438b8c321a8c63a8b0f181a467461b817f072e4a143298acb158a2b440698e9b1456281c49f87030e0a0cec194897112f60c1433a838b032e11949b3438b81fa3954050430592e21b14364830d01fa451a167c6f9059e2b2c66c9278859f186451583412c110a060be8033002e172430c86a307221be43f78db3120a47fa13bc10d02fa00cc00b85c917d22fdc579944b17ea4a340aec6190d46336432787ef0eb236cc5658acd1b0e47fc90881e51d2e3bdc174834d09f213fc007833b1f8a2b8c513830d104e1b242c18f86821b0434019862502ba363c5dc415d80660434027895f0f2214dc485910a821b28cc45888b502ba00cc00b914d00ae242c48688cb10d604347bc8e0f2372412c327837b0775057601980170d4628cc02b8099012a21ac2478309060a467c485935f209605743c98785057224a47af87570f0a0dec52a4219a68635320fcc429285630e40fc87ef0df20d6c8ff41f9987a30dc6d98c3882ff3dec46c8e2b0db250aa0bec17d006618940bf890b00a62ee20bfc8cd006605fc31286dd1a9a190c907890b0716091402788cb2c2e2ee20bfc6470dba483c893417d80660f44084903d205e0e3c36e849e818b32e4062903c80f71f846974079921600ce03d80790086189445a85fd00662d1400885c9122e05f436386190d462344715842915962b1433f8a431ad6281c4798d3b0da219c433a91b708b2176c09b8a1105a60c348b48a0b12f2288403b80a102ca18dc0a2864f09b6168c1a385032186160a0bec6251c163e3a08bc6c71ad6281c4798d3b011619d40cf87a0806717f403d887700f21a8c312866b00662b5c5628117140e17f41a188b1116a010c0f691a7145209dc53b8f310b921ec436386710cea147469d84e70286022c37c870505aa2c3c1944117916a189430c81ed14ee1d4a03dc0790ca601ec5a28043116a22c40f682771c16298a03dc07900f62b14503804311a2189445a88b10bfa045c1bb86a307da00442e483910c321b1c33886750ae205f40bf88f311de34ec0cf8825106a2cd43d084ad142105f64688043002217243638675026e4d7448f407b872218942fe8033168a00442e488b10d46236420988b500f633641e58dc109024d745ad8aa1231a05f426a82810ca6435443c8bbe822f1a8c3128ad71b0e28dc33588d9168a104c00885c907221864363867500f604dc9ae4079916201e2050c0b302d2051203cc0790142045c2e481f92c12010c3638619095a1a8c10c8ad915ae361c51b88d511b219c433a85a702d60b3c86a864f1606312c15186f913de28ac7fb83410865086602186c711de245c842882f24f107e608b85c9014201e448b80430d8e1a8c0bf92790c9e2c0c62480a500362f520bfc2b91d9a24a208bc8b50c4a00540bf801b022d05fe312863a814301e431286a301421d4c0bf8d870c9e00444808b450086301c618834920a60e5c45a8bee81430284021864f180e499c618417f8c4a236400888b52a7902863518ad71b0e23643278c31085217f204fcb170ded01e645880791466028445a80791466027c0218625002a172448b899d24fd028604f88770086189400a85c90d8e186446886a3122e22d40bf81f90b7602844228843043200a457f8af7250a2bca10cc6f90d461b1c2dd8619043223cc0ac83e115ea2b2c5158341179e)) (q (ReplayFast.packedGroup 6 0x31bc2a28bf304fe209441489c918160d041ce8cb1156635ac76c8c21087a1e1c1898097035e09f44e343138c7e31a42e48c6f007617fa13fc63f18d224242e48c6f0eda31cc2a28bf314e60c4c63589c92b46302a13ec53d0eaa46e413f827c86271724637854517e639f46b68ad9073a24e41898c0a952b18fc4c98c6894ef05bc1b24a738c7e31a4361899294c747540e949c98492255c9158f50938f29e42058409021e0ac45c8478788b221f4430853f12ae1d34114875719d11bce3a087450e0614a231fc5c918de1de44e3854517e61724637863f184200143288ab51392315a31fc5c918de15145f98b0b0de6315c31f8c7313922ad455d8ab31b0e346c6b58fb101161c546338ead0f0e282e7d48a0a893b12743e84a5f9eee48ca52ac2151cd918fe59685c918de1de42e48c6f020a32dc55a8d870c7e295446b463f94aa1cac08285c918de32dc55a8dab0c7d059e303816694ab1fbc3954a0b9416302a375c477247118fe3758efa8a8b15141bb85c918de18fc005816c949717246378105119115166058a4b0a8a2ef481e85f32451292e605854519722ef2189c5c918de232432f83b1177a0c4c5ec4a0b8b9231bc8be816c9407456c99982b11a99273e37188d4939304142e48c6f0ea623224e3c8b918e126760c0801c93271724637865b199a311a4afc5c918de06e44a6cd550bfd03b62e48c6f18ce31ac0768edc928323042af46018c0220c444249058452471a466c2070c19232e6b9889f95461042383c5c918de1dd43ad877317b231a499d8c468bb317247898c6e8b4b0d048cb43fd91e20bc42d2407d85620aac03e80190b0e4b241fe45a58f821f0c38385a50bb225342c0487d89063b0a419c7f904d920462098b388a8b172432f8c6e820b17246378779118204121c8cab709d5048e37c8ae10f0d04162e48c6f17e60eb41d8839d07662f645de87a5181630d431f8a1d020a0e4463681230f2a1e746348c670a8a31cc0848eb903b1048e50e810502450e463d18390820b075408247f38e3e0d861b088d68f4b1bcc62b47938b9212b4468887712451e46718834b06f916be3f78eef244e3b7437d882d0b5e09644d98a1f16a21f140f1829c8f0b38c411d47158b9231bc32887148dd71bac21487848dd71bac3c2cbf30b9231bc32888c118ad1bae61a86f90b9231bc20f8c210dd639e432f839d177a45f460546eb8b9231bc37c842f08621d845858361196e2ad455d8ef705d21bac72f862a8dd736ac80d86ab23e618aa32cc88710fa1aaa250caa30811098e25684a108b6302c32c85c918de0eb420a8abf127e1bac13184c3063e2f6432d8c470b9231bc32f9083177918fe2e48c6f0bff196c62342638cb22ad46d6800518e212b42ff8c470c7e22dc13147798ca2315a31fc659156a128422d8c0b039e2ef40df85c918de0eb41a184151b5a0d94065863e8bff172432d8c6e894310542e48c6f075a196455f893f097a0d0c55a8dad06ca05bc3758e0d097601b471a89e316160fdca4181e3032a02cc1738fc3028e25ec4be8999055e0acc10685ff1056128232cc6eb0b9231bc1d68cb125f223245988c6718d21de45ec8c47117a315c32c818317791c5645e8c568dd731b43c283ed0dd61c523c2c3ed0b9231bc1d687150d86197c5de8647207a03d45738c0a8e5326fc19147158b9231bc61083ad095a1c5432f88c90ca2196c5de8c57188e1ca44e48d6b1b4231cc0ec885d21621dc663487538eb61cae45e8c668e53172463788bd18ce098c3ad818318d11c566108ab5156600146b58c711b42241c639470989f21c5401c8a288de717247d646d98e120cea34cc5370c9919ae42688a48c770ac400c4635810e4e4a2ddc6f91b8a39dc4ad44ab8d3a12aa2d5c4f50e3914564598c09006623145d242819c56372c21488730dd20dac45583450cea19c433f81690bb60a0217fcf3d169a15fc17f45119b061142281c193003101aeaea806a895729445658c4e8953352c25c4463846e118c1be449f876e1da411988c919ce490a013c027005609ca219c3a306822ad46d68365157e24fc5598ce500da4cb4535828301622db21f2c3a308ce0f843718de887c32b7c49f8e1487a3197c32d8bc12106312a081c3d1020632121e8c25d26260f8463a83d114e6321a1e8c3a9227a2ad46d68dab040e1a3c58984290ff60d8c8ae836b068a0d1c39080cb02ee1bb4279864118b5040e08189112ade0f421f0c10304ba31d41aa84ad07c216bc8368a7114da35d455d8433291e10a41f243e198ea081c1d4825d06aa12b41f09161159610cc6d68ab511ae523c1f24433840e0ea48ae901b1d520f966428911190d0f8663a820707522c4c2148425190e244464288c920362ad445486ff0dfa36b41b38a8b1021040e63a83a904ba0d542568c830ee2040c1f08c8511922ad46d695770752232455a8dad1b56338c55f893f157624ec5258c870b560c7c1038b130de6182426181790a2a22e455243e1990609743b883e519120f8430486f30b560c7c10383a904ba12b4589843302f210940318a13093e280454f84c11e9e0be42358374893f081c1d48ed11f823d6483686350ddd10ce917916114010f9600b8c690d2a5492081cc8318ea09743b883a90206273c6d68ef7156a0f92081c4330206320c18f8c7504ba1dc410383a9093e) (ReplayFast.packedGroup 6 0xa06468831705010f2e1e588b517e2234418b8c330022031c0798515118a157c7158ac51ad6499c38343cb81e6145445a8bf107962f5c18b8c3300b2317446282b918be31342ec90f10ede363c62243cb879622d45f843cb84ba0c5c619805918ba03cc28a835521e21f9480b8b811f822b2c9e84317922e24340218a33188a13245eb8c5f0efa016462e8011018e3f4c050c913115901664598011018e03cc28a83ed115e22b40198b0700b212b42648bd7014222c462c88b50df22fc480b83410732128c62f890f008626f4218842f07ba36ac6c38dad1efa28e487195890c420964031830f14261c2c32e8500814322c44598011115e22b4019805918b6243402191ad018e316418b80a11d8a55843ee933d15ad028607985151166004406388af115a00cc62d8059121a010c62c83170abe22d45f8834109922f5c1cc901710e602845ad8a9b25310c5e412884d07c61fbc62f41e78562464c3e486da814322bc45680331166016426480f310fa4e3c4ab4059916a22cc45788ad00660f2c4858c5f18662c1c00880c70abe03cc28a83ed118a2fc41a08e2b08520e5c9428acb159a2b145678ad110e63a6c74b8ef7140e297449f805918b6118c22b849108b20c5c36186c512060b541868825133228644bc80a1094a079c453861f095208547ad87470ec62ca20f3ca2b0cf2079c2738328894b3a6c1cb8341001218840588a2b1cda1be439c82332482083218bc3170c422bb218bc3970ea612947c181cf0c0e180c18b44a5894a03723a9c1cd02d21bdc26186750c0621fc44188a70c3e08543a044a592d225ac1698a491002180c33186f7096a2be2248cc3317e20e5c5b288a3016a29ac06e92d701f9115e0cb84651ce9016602c90171f390f2e45788ad006622cc140cc330022157c0798515008646b46f48ad71b0e38ac2fe424f95364e3c20642258eb212420bfccd902fe30da079c8b301e5063e0c78456825307dc44f8f8081e7004445788ad0066089461988b10bfa03cc5eb90f1116a405c14083cb1b821204abd931b0452093c4568033018e1e7c519811101e22eec6228aa9075e01243bb826f0abe26ac6c381291ef64d442c8923e844b0a0445a80f3115e22b401990f1202e2f5c58380110bfa3cec62f878b0f3e2eec1128c450eee1294565855f1c550a0607988af115a00cc8788bd70bfa1d4c6198f3b18be49f445788ad00661d4c6198011018e17f42af8e2b158a281c6b580f317ae43c479d8c5f116a405c5838bbb075e242c02191ad05011d4e45788ad006622c4395c90d11311c1e48585d8830b06145dc40f3915e0f3c3838f6f01e51c568998b3681e722b401984c90e0e242c0218c330bfa382c0794707915a00cc4588c5918be1fbc26480110abe23545658e97123e22b401988b118b2125c7a48c5b0df21d641e784971e92316c29382291bba1d0441286699a9a4cca31fc0330bff22bc45645f7838e11ac25e45ef81ba0da218bc669072e130c18b8425111117765a28c2a8bb3010c64d45778afe15dc44b45c98cb6197c62a8183179515161d691988a6b26cc50f829d16a21f0a298d07304b1098e136922281db55e40ec40c784c6031c47585c901da24721b9c0bb06e505f611c81e9001a390205ac0b502f90aa66ce8349055200241b943e188c20f843718da0853f35f490781090dba4cd2063c5c918de031c3bc41d3853e074a24dc5330031031e0638988862739dc4248dc684ff003c4c740c7818e31c4131c5c918de22e43bc40c78b9231bc63980c70cb61e9463580ed186a23442e48c6f04c630841d68355188e09fc55a8d87199e1f7445e8c67223631b4427831318d21e3429a8157232617743a6849b0a624b5450889c68627172463780ed186a1e946358c4704fe2ad46c38fb1161638ac3538c671d5a0a8c4e283ad22362afc49f8dad1b5610a418985450de23a2a2d7c3470651151663385c918de03b461a83ad11990c4e2e4875318dd09fe2e48c6f14961d5c9cd8770818f03b461a87a5085231cc0638c690e561724637875b1ca6362452540c78f6203b461a88d10b9231bc13f8c6d10aa1c546338a6129622f6432d8993018e311a13fc0ed0f2630d2076c63f18d203b44c9427d820a1b2c18641b98d9a34d447741af840e0baa0b6c487273d03b607681b90c7e09fc6344105956a2acc6c38d6b042e23ba076c6c30b9218fc6348c6f01da31cc37085cd04fa319c08287750ee62f64623818302d904162e481af18e20414637854517e62c2c52585d91ada2ad455982f91b0e00146b58ead2b123ec4610826d14160c3213ec0ed0dc217dc31f8c690132172463793210bfd03b631f8c690b9231bc6a6886b01da424c2ff40ed8c7e31a46a6886b0b9206bc638854517e631bc63380ed000a107c55a8de114962f64123870681db319c31f8c691a9a21ac24782e50b9206bc638810518de15145f984ad161630844878c6d1d6232c43f78ab5157636ac6c38a811dee237c92e8c6b01da33248288659105616ba0d7c63f18d22a540d7895f04f909fe2e4894d18dd09f631f8c69152a24242e48c6f0dc214fc79a85fe835f44946338a9512121724637854517e606bc5ec83b116622ad46d590d718d609f437085f70bde342213ec545035e2a544848c731daa10f479741af90ee319c31f8c69152a24246398a730b92))) (q (q (ReplayFast.packedGroup 6 0x386008890f187e03840848649207a353410c88ff078a321472e8d7d17c654bc5fe87dd10063d4c63d40e1909e005c08486490a6614bc90789030726353418180e0802b00445fe8343120e213c4878c9927ee005c7f088d9158a281c5658fc1024229644ff8c3f163e21dc0638bc701e600541d581cf0ca6451471c86c308ba21cc2618e4518c21684338861f117a31ec586820106460ca44e141218022005c6c38fe111b103ce008890f002e031c481933308b200546154071802204840798497002e053ca1e816100e204a40ae81c919324d5429d8e190125072600b84970242058403881290a4e0e54079814f287a0724128814f012509460088017018e381c263821f8d2a3b2a0e4c01102ba005c24b812102c201c4094814f01e6031c64980931c0e131c0c2415d802e053c0ae41618022005c09084970132232c1818527072a0ab4079814f287a031c9b48f311246381c13a81610a761a54495414f802204840798497002e053c0e488c10abe087c04c88cb0606149c08482fd29ed087e24b801700e204a4293836f1b7a06c46a6911100310726008812101e6230c12881c9043e004409080f31186094433481c980220dec0a78f3110ee125c00b80c701322174465890f26660a4418182ad0482149c5658acd01e204243218395127225641f582b7163e323463d8c8517fa30fc5e387c5039215c4628850909e1094600881210572326210fc85b2801053e42a82192665048624b8393024209440a7821e84830dec7bd421f802203cc09084970726087c1c683950492131c4648ab51b0e50f400b80c7012609d47bd93e282c3004464980f302c1087e00880f30242125c1c98251029e324c1248161898e005c063818502bb09d4049414f90aa19a2090c011092e0e341ca8393045203cc00b80c702c207dc7c0824108220e5c209836f036a4ccc412815d029e31ec7f08be317fa081c090416182c2125c1c982552086087c049418180223a5c49c88c911cd058600880f3092e0e341c980170132025459e8a850606102420884cd06de06041f58a111186058407180171972150401a86bf0ab2190217ec395078203bc55a8d871252500a038d21700e2128210fcd4d0022410c24b838d079a0f041c98249072a03cc1f68377002e031c999882510b600640c9815d06f63dec5658939056e4fdc10f42b791922d6413dc75b07a1057663e815d190d087e0088017018e23ac64c8c8d18f64c146428c3f1fc22f1c46b931d039e2b3473a895905e22d3431a4185802232646468c7b17c62ff42208cbf27bd053e79880ef26262ad455d8d871a361d0413d8c8681e700440c2915b092e128c1c983031f020e3445e80f30a2a0f346a240f3830a456c24b84a307263e0418182b701e63ecc0a7821f0a19053e0c2849709460e4c8ad8303029e453400c414f830a053c6de4185892e128c1c9818503ee0c0c2029216843f410c04941858022125c251821f0309053e33e814f1a2d06160c2838c843f125c20884a3094a128c27381811032125c1c68393002e026404a8b3d06160bf41288161043e0db43cb950086db229439985bf0c261554324421f86da087a28ac25510aa2e843c193330be64e1497f44e7950a12966a6864680e3485c15b80712319128e0848493917a115e0088d4487b7005c0638c630abe444a1e7c01128090e5e204899d08210ae60849402830b1334491415d8022209464c838d07260e54a5a407d8fa601f43e840c581be0322050d25d0031024e008892280a70b0c54c40338562124c31c401b8eb63faa00ac011187e2f1c5fe8c9907564caa008c8b5002a22cc06280a10a8600445a288af0bfa22b40028033153a317c04990f10fde1dbc44282b90036014a00ac9170029031645888b3002a244c31f872a8143005445980c501423112062c015121a22c44598015122628cc48b88ad00660f6a029c015002245dc5a240438c421b0200ac011168a010c00b80c7116a00549478515115e22b4019953d0d2a35845658ad11f823a6c49f88b329b22fc4619839706ca115c248404382ba57ea00ac63f002a22cc62d879f14662ee200ac8b300a61cd42a18185002a53241e781090189005645a873502ba00445a280431166317c5f88c33002a20bc0638cd7177622c44098c58830b014c2a1818480a71cd40ae8011116622bc4588c45115a0f6c5a48053079e23fc9308d4c82bb242c0218911115a00cc0088b45116a22cc5f88c33000a27fc56b912f1b421b0c0ae87bc8603005c0634281919e1a4c33b4185916606120fac6cb1ce503ce0fa87e280b32b0c14e40119166016445880f3122222b41bd80330502242c021801109660f8c62b40f39166128c02c82b9060222c414080f30a2a18fc62f8c5b17ae31646198ccb1d79128e48988b1050222b401988b3121a0f6a1eecf5b05fd0c06459863f099230cc4588c590502316c02c8c5d160e004406380f30a2a0f7415c8c5f1996128c3ac8543116a2fc41a08a2d0c3e18845718dab15023bec6a0830128c1128e02c8c5f19960ae462c828118b600440638c450eba34bc2ff43dd9162016407985151222242c456804306f649b21e5c9bb05dd028601980a0850322cc140431786821b02140c63f0bfe0c5c619805918ba004406383cb0502242c15c8c5f0fc211046978acd188a3bdc7428d8f17ad) (ReplayFast.packedGroup 6 0x1bc050801510ee038400b80c700862ad46c38695135e47da13dcc870d2a4132132c6512b5507de63e8c2315aa26bc56581b39272010e460804281c31ec407088c1095a04860088d4521063e7a070c25d002e031c0708b23185a31f46438bff068610543ad86f9075a347c4648ab5157e36ac6d689e314723df449f93031c6a1864310820109720c3c4db89c312d2550c74581cf21bd03862568017018e54f434a84ad0cbe038463a8bf5177e0eb4841876716710386256865b01c22ec48418bee81c312b41d6827b1671005600880a104ba01bc4838161095a03cc00b80c710ee326463d8fe103664fdc09089ff03ee079c61580e1002907de00884ad27ee23645658fc117fa321437c8b1f182a2aac1a08b7d1456080410482ad0972073471241e78142213c99980331a9906ce0088017120e03cc63d80a100de058406381e70366004464c8fe11182004461589af158a321437c84ad18c2186447a90831a89079e008884f03ee1b0c48181e7093107de008884f120e006c64c80171fc2049448184990022079e4608c610c9e49446284125802e031c6a6821905622c7420987d7026e23642b88cb30ced028642780a103ce497400881e710ee005c063884f01e6241c0b0806f0142240c361812503ee09946be83392626197caea8bc91e0a2ed2132c011095a09945fe8bff17d64c4c7f38f0484cb004425681132ad22b2c7e0893904a631ec3168c2a84a74c4ca474113802232646168c7d02262f920fbc011002e031c079890702c207dc34a8c99185a31f45f2811317fd07de48380171281049600882e5095a446434a8125002230ac5f1826508a104962569313024a155c077892b29e22bec6118c2517a2300c59c8abd0ff61fe42a18233085a29741368de72766177c2f541e78142006ca1740a1909e353448180a103ce49bc00c41e7802201bc00d8161095a03cc42785330bda179c3d587d7114a0b444a540a19a9a1912037c01b109e005c0378ec52326345c6a6934503ce4ccc7008ec880df006c0ab884f0fa6005c0378e7f060607dc03a92d520ca1e3c0508252854f36b42568189185a31f45f28ac917fd06266c380170312031a050cd4d230e240a037c011120e05840798017196a01bc89887570142326463d8c2b1fc231445f189af15963f043278ac91a7e3182050c4ad002e031ca5d80a1156a361c7238189aa7a3582050ce47291d006e00b88090142006c44e87c9226239fc699401b802202847db81651012201c3ee890702c203cc4278017018e21dc17d801b193231ec6428fe11ef61be45658ac515a23f0449f818911ea186418982ac8313004405080e11855006e00b801b0212192496a87db1cfe05447cf903d01d61b749b28d2d031219020a8c533241e0e4a00dc4ad0036010c55a8d8702a244e2021c4ad16e1006e0b28017018e010c7bd8acb158a24e400d8c031846203c612401b802224e47e084ad08320d3c460928f15560a9c51488c90036512c63a871122b90d3e4608011002e031c30f8621115610643128115095a2aaca9d88c901de006c63a8c0f0d822fda00dc757002e1d9c3ad801b24a644fc28b906f0522412a021c625022a2c8c6168c7d190e305c3ad86f9069250844608ab517fe36b47be8a39082a010a17dc011120e50140088017018e03cc48381610fba028417d8695069e0ce619c8c2a869f004432f8bc1177e1d6c7658d45075a23048524339978e005432983139182318217dc011095a005c06382fb1372434499e865f13fe30ac9408c1485f712b40ae82fb16b2500c7bd8acb12720bf6464875b14610bee0088c9918564cac5e340a1909e005c68b889d03ce028400886dd24a219143238b691cba14e469c92328143213c68b849901410ae61d1875b11922ad46d592fd0df21c7c55f893f1566339451b8341203608041048a391efa118c31084b9067625ec4e1828306461a4c32f85a31c760c1415bc1450ced079e0f38dfd00310ab60088c150c3e188430c88ab163e12b49fb8bfd15560e7c5c086c1040208240e782518972389210ccd4d11fe3e220d9c8c12981058600889072ad603cc00b87b110ee05844878c37188244840d98355043230e43ad8251109e4ccc5018d4d082600cc7f38b3884a300443ad86f915fe005c06388eb180a32b41a08b391d962324218842f0ff22ad455d8ab304b20a0c51c8d1b19ca2a4425c82351eb637142ef8fab1091086648789511add06ce4878bed0ca20fca0b0c90f10ee03cc0b08c390cb6419c6184161802e44846208c370eb605841288ebb043206ca13ac049217509463ad86f918362bfc00b80c711d61ec410c88c916723b2c55a8abb1566108c21087f9146e28e468d834f04b20d441f88a91061e19e427085790625086639a8d6f072a30148a98109197240f4841852f1a9a2cf44a74161986e1d6c37c8c1b002e0d2410c8a39156a194446481611865086661b875b2242310475d816103672ce4460953c82c300441bb88c115550576008932f182a06cc61f40f382c2213c40187d101e6124c0ae951e8253345c76282b10032353409441c980222da20b0c493109e200c3e880f3029e05763cb8017121e05742db85e525aa13b48a08733117e2ac20aec8a505f60b4419c804d0ada15bc29984ec829f0044628864f2b6904a62c885ed24661932079c80314f9)) (q (ReplayFast.packedGroup 6 0x19220dbca530ca22fc445e8a530e16243c5fd865b17de2d843288bf103b206dc3c385fd27fa0cac0268bf7196e0e541808bf5289624245ff801719b236cc9088acb03f613cc74b9373050a08a46e285210ace293493984f08f0f060c45e84c727f91c2e487870a8ef34ac4529470b94a62fec38592c4836f4e0c246887714a606dc3438bf50e161de4464470b86022ad44848d8719b22ffa0dbd2c317de294c24681b717ee1c2c65b877996c20e54817470b90ee4b0c5f781b706022ad44848d8717fe005c7bd94b90fba12345b0903d26fa3534122954a8dc3353435dc11128f50c9e1aa83b307ea00145e443098c3245c457a40ad815a0c246be407f80fe223a149c293064d016e02e805a80030d14000401b9156006a171c2e30ef101f6762807c8ccb199437046b98cca1aea00ec66500391a2e33286b88b3719942cd45978cca165a0b1c66502c5031e34580c68d0b1a1406346898d12031a36bd46b018d163e2c780c68d5f1abc06346b38d66031a35bc6b7018d1a0634080c682ab0554063415b82b6031a35ac6b5018d1b4e36b80c68b27164c063469f8da6031a2cac595018d16362c680c680f71d8c43b88d1104e01ec18082d084bf21dc05e407f805601fa02dc05b04bd009e013869e8003000438545a5873a16923c1c47716651df68f587ca8ddf00b43774779a6aa348a3b8c9fd20651d661d68ce28ea7275c529474193a2079a29dc53b04c10e2e30c838a8c031d8c300473d80ea254a39cc02915151cae3d18e928e2728c40d94711805a1cf22a8c02b0aa103fe3ca80fe8ddb00b437646d580561b52383d13904c112262448ffa8dbb1e544fc46db877e575a10dc79d04351b063d18b2a8bcb0f342f246bf90aa4b3a349c2cd0e250f9e2a183e68d1b37b40f34687a3ba294a171c2e304c10fd61fa85dc8cfb56e40fb4669a96e051231fd5b703cd18e6a3a85d88c6b4824130462d9f921762309cb59028917fe7e883508bfb32bc52945eda2460d422f3ce1b1b7d179608491ec85b301343ca82d88ba30ee41d685d11add06ee97a81bb071d177e34380c68ba30ee41d683b3176e3f9c84185148b6f1a3406342d98492387416c91851ea90ee65f683b917623f9c28a9083134d0e3e08483cd071d100e20182fb03660c140a28d152b9a34da2d0c2fb03662be40fb45878ec21d022bcc2fb03660d443b284a28abf17640d9882f069e079c074864f0c3611fc4e08a170a52174488e455983d23f0a2aac2fb0bb206cc0a28ba508e23c422a0c0f10725031691980c48a4f105483140039db2000c56b401180222d72288c0110a21145e008892c8a2b004455543d380220f4a263c011098d1436008892689db004447a43c580220f12080c0110201139e008887a81d3004407444cd802244d2262c0111bed0cf6008833c894b00447ab43e980220fa2251c01111cd02ae00880aa81230044048430780220c1a250c0112219117600884c488a300449f2444180224c12211c0111511108600894ec880300449e043f380224fda1f8c01119590fae008945087b70044a46439f8022532a1cbc01127110e1e0089412862b004418a436f802226321b6c0111c450d460088be2869f004458f4339802230fa189c01112410c160088c8c8607004460a42fb8022324a168c01112310ab6008891c851300444614261802232620fbc01118a1079e0088c6083bb00445e341b3802232120b0c0110f4d05160088c7a81e700443d740e580221ea205ec0111941028614483df009501be75c84891949010e00880152bbd006e3388679034202f200bc69517fd00560a288c1028a213c00d804303ce00540378161120e03cc00b80a11a4a293a00bc0170abe345c24c801912062c743618137024a0f6c0d98a508143213c0b084ad0036010c0a280a104c2005c48386b90dba240c68b8ec50fa61f4403e84010b0e04a403b81dd01ca06420a2c011109e006c02181e707da0054050825d00de241c0b084ad01e6005c06387b110ee2aac0a281f7156a2324168875b0ece0ab45ac42d180de0054021801b1462196c62582ada9e607620fbc011095a2aac00b80c71b0e0ab40fb8deb17ed0ab66f58be883ef005c0638d871ef635846c38dab095a005c06388eb0f62104c214942b085a10ac579944b0ff21d6c02a8283152e07dc1a5803904321b5448191bd0932494c5f741f78eb623245598ce51576346c51c8463097208d47ad8de70bbe21220a2c011095a2aac5918c7d190e305c5ff875b0df20d044648ab515662afc6d58dad146e28e47be8ce5127e4c0c310846301c2109c15c86a10cbe169c2d88721040212e419d897b13860c1419182811c760512070c6210c320d047a382010972270c74581cd039e1b02021c011002a0284037890702c212b40798017018e1ec443b80e100864a3c55581f7164630b463e8c87182e43445ff84150eb61be44648f47156a2acc10089e31472339425c83f708c652520fbc011095a2aac00b80c72a7a062434a8d6113aa27fc5658fc10cb609ec6128c0f17ee28c46258e65250a07dc3cd427b802212b4555953d16724a3c3ad87671846145c6068b591a42399473a81f7819603d40df838680870ab4079890702c212b403780a1002a21dc0708017018e07dc0218ab51b0e09ec37c8c2d182e0d2451c8619223d0ab6079890702c2) (ReplayFast.packedGroup 6 0x1e4c48a803f00461f2418287a70bb21c343c984410fd21f9c37d834f0672020407c8341068a0d1c181814715b22b5c56f8e97150224fc0a4835d06be0d6406c80d70e7217dc25d84bd0546096437681dd0ac226ec8fc8ad30eae1f1c2bf857b09c202b43d581b31622369a0a4c3390c4a0d3c22b864f03ee02a484181b305ba0d420a3c35506720d3c8df88f11f4e36744798147052e06cc42087ab0d8e09644bc844907b60364213814902f627fa07cc70d01f2110214bc8f1108207a67d38d9d061902062ec830508021f5c04080f99176294a040c33908d611a422c88ab069e0d141a3864f02124bd4817839306a20e54114820701f220fc36588ef15b22b5c5218fc11502020409cc6a501b21bbc31b40f9840e045416984e7128613e401b81391b5e06ca040c2a304b226ec187829d0af634a201fc70d08821f2431283050f4e17643c986fb07fe06cc008803f08b22454200845702124bd46be902f07260d44529839504521d7c10391151c6500fe38684410f26245401f83030f9207a430d861d060a1bec3d385d900460ffc0d98011094e1fa41a791bf15b22b5c74b8a8101020d443af8e131c66371c19489b714460bbc69485d71c8102063d385d907fe00440d9808121060e3c0fb40818fae1f2201fc7c903d21e9c2ec83ff002206cc01183050e1a1e4c22087e90fce0ddc01f86cb11f22b6456b8e9b150202041be891511761452040c5d90d96186c30e801103660c141a7823508960ca412c89b70d4a0bbc69485cf122a0ce40e68db6807f186c30e86fb094e1fa41a782970d9a23e456b8a81010208d4194803e81031b3447c8ad91d36064c040838506fa1d743af80f501f20e540fb835103ba013448a8fec852f129c1a785532942186c3f386fb1b4e396c3ae87190a52285c50d8a2108fe0b0c2c082971a52259c54341e98f4e17641ff81b30e1a110401187c9060a1e4c3f486fb14562b648df85d9060a06cc00890130d961b3437d8a3914ea28ac54184a7122a0ce42338469061a0b544da8a190a4e0a740f4800d1b4e396c3ae85288a4f0c3451086fb1a52390400684e11cd2369c3af895a894f1b1c30c901287ff1c343c980a90f910f6e19c8a53069e23c46ce8147104a21043d582590f5245220a3cfa70ac223c209ec15b081502b681e839910b24ad2054c62508ae193c3c481f680471c343e483050f4e17643c984410fd21f9c37d834f094e008c36186c70d9a1b2c45d8a53015a224409e8fc107b602a4186829914561bec30e861b07fe018c1578a2712fa39040a387cb150d0ffe30d861d0df6107480f83f70402279c0078959144e3902054cfc1089209b4054901f040211fa1edcfc10df6210451590870c3a149a09eca53060a0d3c4f28a83027a0fdc1ff841d165d04f652983ed060a0d3c14c829b061a09b420e83db026e04f434485b709ce1ad426b92d10b3102b652985d90d961b3418286fb0022245405643ff87fe1f1c09b85710b6d149e1a7830d09ce09b4100901e815b0ce477a8461082a2b6456b8a2b210e278c30e83f705320a6c2734023860a1c3422087930f4e1f24253802301590e66369869f0031008e01187e30273193c82381f6815303645218fc10c6e1c6c80f40238e6a17643f487e70df60d3c18184711176294c011852705321ecc95788f90c3a11fc2258ad915ae25c44d082591f823a6c4f1841d20fe3d340548399027208ec07e83848a4f294c48a84bf860611c41f683390a4e3bfa011ca5306060fb4100891506723bfc20a802315b1105e327818303ed02b618287df0fce1fa438684410f261e9c3e484a70bb21bec1a781b3002202b4181916b08e22b6456b8adf255e3a5c4f1893f0f7a0d5448a8339104220ec409847f0896270412c8417039a12fc1fb48138536204a41dc7191eb617e23dec3030df645ac56b8b0113c62b648438e971f8211c49578adf0fd21f9c1a78a531dbe0d4441d844b0e72096420e901f1e9a02a41fb87190272077414c80811b8e08a429281f708861ef241dc6fb05360804409c23512cd02b638684410f4e1f243c980ad122a204a414c3af03b9204e52985d9067207b4230901903ba203e84188098c9e07da056c3ed122a02b43f1c65303b9129e48a834314a60fb425381008faf189422b44a78c4a0fb422b80ad9afa02b42538f4324d11f2e4f483fe82c706d40b147c98e1a11043e1c8b903cd1ef652983030a2a492a1c7c75d1c6608a41c747af89720a0a3d5c1cd038e22223d4ca5307e20c546df8350897f12fc14c83228f4f1c343c9890708811e9645f81448f3f07dc3cdc64f03cd1e4e18282fb0fbe05123bccccb18bd117e18287e105f50ee607a810707024ce46fd41e18cbe411c5d840b5836e02d40f08092816b02d442a8a530cb642c45f741e1a0ba294a05aca5320ba02d2060c65b0a0102d652981b707721de45fa80b5002a2fec5ff8a530602005c66040b594a62fdc3bc8bf50eb60c043c980b517fe0dec38540b5860206dc5f687790f26241c5fc8a5317ee2fd43ad944b15e62fec8f194e719624ecc73c8ab515762acc0f08dab15023bdc1748ce500b63dcc69b8b4d1d0a082c2bf8995133e26cc169830f04720a740a0845f0c420d3405a80fb01811e4e0db83b914a51e2e3808b1127591e1e380883b1abd1c2e00b8eca8bfb32f4527415182a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fca09ac12b06ae0f4c1ce80b52b7604d40c1824a826b194445c863e81bf05547da819101be1654063412b894e04aa00fc04d0bea07f409a8019003e062c44a412b829e1c341ab83d30a2a0e545298341073607740958639080a0cdc40a8819102e200c13081d70b32145c0b281dd069e1f7412e821310fa1774002841f0112525c8378ad7164a2b2c0d0829505360a644788d9d1f820b4c18687bb12d22654515820d08fe02fc2f7421383ae0cdc3ee84d5082610ec44988d7164a177456286c320de35ac109829111e200648d08010880b04ac68841fd820e17d2095c515121214544878515029e0d5c529839b03ba0f4c2e1812b1a9a0cac2e781f70f3a476c398856c82571f7417d83950a2a0f4c0a7835714a60e6c0ee842104c20c047bd8acd1dee170c0fe831106620cac2698019020e06f409585c70ada07dc3048f75111504ae40f886d273e04ac48188250b4107f617d851507a6053c1ab8a5307360774210826103fa084c00c857b036647f428b881f00f6086c0fb421383aa3c7408382e1211e06f20fec2fb0a2a0f4c0a7835714a60e6c0ee84210b86098440685bd0b8e145c2b681f700f606cc2bd81fd0032075478e8107276e06f43418405042515ee43592e88adb01343ce856e829f1f7428a857b0b7e24241ab80b5073a098417d856d029d173e32780ac8adb0d5c05a839d073607741a085150602026404b83d30f3a22f431f856d10d24c822b6c6910c3201347bd8acd1dee02640d980c323fe0c44a6a85fb0a6615b22dfcd110af71f7428a88151032205c401890f0c72145c1e987990a2a0cdc04c83570af629146fe80c32b7515ee1ca8a5304c20e6c0ee81d70af6166434f8dfd036600448df87011be22b5c651868f000a15c42ef81550bb9166622c847109aa4c8c2ee457b87c637f400845799dc6006229cc5930fa10d5e18183572b75110686f83688707163434241ad83360e0a099c10703aa06b409986d303790d5e2208357060629141e98183094e208c45c84790605129e45e8478803f3a4400f44978bea041c0268895018600641988d950a6601dc2df856c88f3194431f4449826a2a84063845324e6159a220c51507a60c0c52283950f46110c0268337051e07cc220430b88861e8c19b830b0186215c07f4441809a0c0c3288c09227e28921edc7a3066e0264307921901850d5e28a890f06020c0c52283d3009a150c5f48af70a2a0e544e983db182e1a5432888c70306302460788bd03b219a419587ef19b236cc37c8acb159a07ec10083571d2e3bdc14291ff1f8a08a430f862107ff28bc6e2416382c603221edc9090a290f160aa80c687871d943b0835087630d541d885ec871f305c0388c2c870b21f4205435faaf650041c643538dae1a220fec53d09e1035e23b82d2807f0e6c0ee4023804600fc22f930e813b0f1481e403f813a17640118305007e035c0fe4269813a1764134890704c109a601f809d0bb2035c1348a5300461e92134c30103ce0ce418281b30e0210a418441fd83661c040a2930f117a22fc487830103ce0fcc18440d78046051445e81b4813b008c0a280d7013a06d60f384570c9e178c0fb41818d06485c29e81b1036a1932050c33701423a3204ec8eb0046051404e88b7055902760118145116e008c0a2803f01ae06040fe830503ce06cc13488bf14a609740088261013a0c0c24083c7071a584c751811101e20e6490b80190b1e055429c868524d613c204ec701069e027456b91bf01163ea423b82c305a60c3451388db06a610c406c8acb159a3f048438a2b12b20da423f81e31c8102763f587ed0fc20d3c6c3907506a6236c04e826d089628f41af91bf01163ea423b830c86bf08d456c8e971eb6369c2a4878084d317740118145007e035c0fe830503661c0400881e7116e098435188bf14a60e7ca06841f159a187430d867f0dce256436686cb08e60b0c2738a271b0907f618281b3094e079a0c0c0d703ce0c1401f802306a206040a288bf261e4c2c1f987ed0fd61a8c46c831510e62b2cafb81fd210e1ce20c0c1810bba035c134917d08ad0b7648a826084d306042ee8351060a06cc380801101ae079c01f8023028a0c0c119835908b211e423b8269126e3c3c72d86190c3a186c3658a7514f60c3416a84e71b5a2a044ed8a2112e6390414881e32362294c1e98e6d158203f2134c3030046051401f835908ee11e41a881b3046612b406b81e7060a0d3c3b5876505ba4c3c98586a30ca609a406c84312bed09a63f587ed11b6027415182d3128e2714365808b006e0c948098ad9078626b4134435986a206cc18182330022272c16ec8bf07a506064758023028a22fc0f6405985e201620a3c48109d500fe0118145117a00fc22b40ad917a079a01fc03f01ae079a01fc03f0046051432781f70bc60b74056864f03ee042484181471dd6294a0a3c35103660ce41828343028e0c542ee8261092e241c1c982fb04521d9418f88270af2060453d8a01153e26c4446826b0dea0d6c26142dd8046051432781f70bc600fc2ec8011117e4c3c98586a307e60d0433f817b8b6a0c0a0a4ca5f0c8d051e46888ab1152503407cc3410bba01c4181403f8046051401f85dd0686571a01fc023015a45f401f40d7804622f40a240ad86060d0498540818ae21a1201fc02309260512011c70d0882) (ReplayFast.packedGroup 6 0x1d403983d3007e043c026839524c6133c2698496821f03ac08781430f85053615594d310fa1a0419f414381d6202209ec43d024b0d848c9886110fa04f400c410f85a203ac13082fb00ca14540a18487021e19a418387ef029a0c0413081f705f61a54697882512061b0c092414d81d6098417d810f0cd21fbc18382d102861454243830103ee294c1a783d304ba12b428b84cd20a2053c54e86090d2a33647608d2f1cbe48445628201104a20b4415832109f6281c48189bf13861aac36182d309720a940ca8674821f0b440a1851501d609840fb82fb00ca00fc1e981570366043c03d8516821f08b41ee84871a9a240c9a088650c2e07540838447029a01dc08794e90602172c45e868a821f16e42879203021d08b61588cfa82af08b4168414381d60b440ab8145028608b61e9857b00ae00fa0a1c0eb04c2294c2ee800514ea0b4418081f705f60d5c1a7806503661d8c11680230fea1fdc3f0814305e220943e9829108824fba178c5dd000a29d420f83411eb611049f794112a860bc41bc846f136a42e418644418bba107c18089e915a235820a1c763028204fc0a1826d050620047ad83290e06148c39f422d81d60bec0fb81b30ec6098452985dd000a2a7420f82d106020d5c1a0834f007e04540448601159608b4837949708820bcc1738f608883050c0a08fc1083e0c3416a896b08061c140f18309088108b60758a530bba09840448ac513c22b2c17d8005153a07dc0d986010ec6055c0a28a75083e0b44180835706820d3c03283d304ba1454256837908da11bc25182d305aa26fc11693ef0286100c3828439861202b2201c4b921ea0ca2116c2910fa620947b082bd0641055e075826114a617740028a9d14ea0b4418081f705f60d3c1ab87ef0ede02245658ac51da2055c0d987491f8a1be46a08efb09da080427a8621066a139c237949682af03ac13082fb0fde07dc3b782d1060234bc0758a530bba098417d87ef01122b144f08acb1da207dc3b7870d083e0b44180834f00ca00fc1ab83d30a2a0e5441281570a2e13349138edd20a220ac8f9820109ea1624a4b846f20c218843fe415794a6177413082fb0fde07dc3b78005153a296418081570fa60a4430486951cbe41bc1888459045a453402b93b72a3a13bc2cb43dd866210e41558518873b056c0de4361a3263b143e885930b2a163443e801905c34c8c59d42df906e26a2152cfb10d523b1a07fc8610a71025e07f809707b5092e1bc88f082571f443dc858d00ed03ae23c83d306ae0e7405a803f117203ac32d867d030622f412540eb88f20f4c28a8337007e196c33e87a3088628743c4913f23b6030c0f98095012348cc071948080cb02441e98515007e01940958395066e0644add4091807e0194048890f0a29024628a83d3007e01941ca812b066e06440fb809101bf193c31f40918a2a0f4c01f8065122a18e41308a53072a04ac19b81910fba0d5c04888071f6e075c0758599054a2c944798413083e2b5c2ee933d0d66037a152c6c30d8e1acc3428df50c81024628a83d3007e019448a8639012209841ca812b066e06440fb8a53069e19a43ee83570a2e13341528a6714da3b446b58acd0e96273c47742a59dba1c8c3ab875d03f606cc14392250486091c29e93450527038c10e4135a44a2e343234091807e0194279812b072a0f4c28a83370322024445c82610fba0d5c09a8015100e3edc31c81d701d61664320868f0d66235436390e6832301343d1926305be0a3a09ac03f00ca04ac28a81f7012215342a3890f007e019445c82610256133428b8a530cd21f741e98515072a18e40a78a7515ae39a40d9878f244a37f4771853d171a0064323821d0d86038c47782431af100fe1ab8a45007e294a032c065032204ac09a8293012222e41684293832218e40958065067a04d40fb82fb14a619a43ee835707a6097428a84ad0c12193c0f388b904c20d8491e8fa905c22a7473082a5111e20d456582d31da226fc149872485c336ac170436195b22b5c76882e19b0e0d8439242a585f6294c1a784ad0c12193c44781e71172098475695891f621aaa149c209052506460958065067a04d40fb86690a2a0e54484826106020bec52987dd0c12336434a8d2f15962b3456788251da23bdc52e8e5f062206441168459090e123c2ee8057292e41bc09f81b30286050415e877d100108b648184d50d86427a0c8c81b045a0b8422a84871206062eabc8d4c80cb14540328909026a0f4c095806506ae0bec33487dd14a60d0413083010d2a33645658ed10a860d3c08a818303661be46d98efb021a47fc10084dd0cc618841878a4680cb18e42a1813505f6294c1a7812b0cd21f741ab83d3031606440328517124a133420284a70c321b1c1528e7d1d7e060c56c8ad715b606cc2018e97146e2a0477b82e9057a0f72253c7dd0f8607e62a1834f0c3a186c0c181b312622b8c6d58a811df61c7c784820103f22d42202c341147228a45049025153a2b5c5338959110e39f4669871f10de1f0478490c9042708042ba40658a2a0f4c1ab812b0cd204d431c818b05f6294c1ca8cdb00ca287431f84050d6e084a202c3410c321b1c1cd818303650e6e37c882f2021084e50e81d7009a037c2fa844928ba0686321868883230f4c095813505f6060c12f418b83060faa0a7cdab1b0e)) (q (ReplayFast.packedGroup 6 0x1ad41c14029805a00a4015920d15e50f5e20088f0879b04845eb43ad83063e7a1cecdad0c5228e21cdc3b707ad0de662c8c5b09661d6c2e88efd2b9d0d5e6b58ce50da20d168cb859c86630134499432b840e2d0a185c4c113f612f20fec33907560fc418a81fd03b90c1e18682d304da1d4427f8efa83fb07f41a842f1869e36ac6d68e2d20fa10fc7b184e685bb07ac11c405380a6211a16cc343083a29da152c9b304b10a361a285ae85170d0c25c8589136e359414142878cb614a2142c1cd1bb5097e3a48d1d08c5095e47d88650c8a14bc59d424b84020bfa10dc7f11cb108560ba8362841f0f9c2d540c78b1a031c032c06502b6428a0fec3cd05b1075e8598bed17d21a1c0cc41959d4a1c920b0c04b02c20a3a0c6ca65199e32720abc6c71ad904ce364830c824b0eb455f893f114610ca08fc34f05aa139c12b8a191c261d1c3b5852881d7164c34240e380423e5c69c80730b2d037e1b687d2819f1f143e0883f0b01032614282870f46012a04ac69b1ad101d621b812480cb05540ea8f970dad00fe28a8075121e03ac1ca851507a600fc0328075023e025409981b3122a09843d8863903ee0cdc529834f06ae055c0c687570f3219a437c81f5032a060406781a101923ea4186826d1d5a1fec1048eda819301940ea80eb0a2a01d448a8261023e07dc529803f15ae00142ee8ec524661b5c06480e301bd07562ca87d0837b371c7ad85210a460c3c0578595197a13c20d0c477108a08dc4b040cf9f622b146b586eb1f622b146b58fa906821be45658a2b1f823b44354843102ca07d418682b3034246f41b48d43019e188a0d0c9b50f6243fc09585dd08e229a20c0c6f903ea09841a0834f0d2a1b1c74c818100ba10c47d784c515962b144228a2b1ad6188430f8fa909ce0c3410a820112ca26d415041818d8e1be40ca81f503022b2c56c8d511f5234ec44441818df2065476881810ff6082438f418186821be45158e9905460a0c0c089bb097221141508201046a25fa0cad589197e47ca0c0c6c707c623bc0c08ad8831b0cdc24e41819d2e1be43ae87f914563d6c3d74157922a098441290a310a2043c0ea81070bba21f426a841302ae06f40ad86950d8e13120abc2610d861b4c34a84c482670cdc3c78129a0ca39bc807866a812b18e403a80eb00ca00fc1e98515004604a4099891504c2055c04a88251c3621641f18107090a0e641ce40958a2a0f4c03a812902661e3c6eb887d0af20254783818082af1e3c19b81d51c3622948dc84d10996055c2f485630cca1b5c20541578f1e04d2099c51507a6019403a812901d6008c31c811f06ae1774238878f066e294c48a8261021e107ca4b8e99164a209409b86c3114a16143a685df0b82403a094c0eb00ea145416e863901d600440d980230a2e047c0fb8a5306ae04a40a2815715ae361c09988d482af23c41bc813311aa361c53a940f0a92369a099c6a3015904a6380875d029e29d456b824b281d047e1e9851500ea0cdc0758a5300ca00fc1ab8395012e1e8c18584430286030c8ed88a5089e08fc96d890f122a0f6c308863904c2007c97b87d30022043c20485dc821f0014846401f8f46086c45e807703ae007a03ac35701d6294c1a0834f00ca00fc1e98515072a0bec087804d00ea098408f85d9060204cc31f86190d36060c0d9810d028a1e740a18157281a47fc2ee802310ca1f4c09487d082af06cc380830510ca1f4c3e88129089e0a2c146832b1c11050e0ea81fc826722f4075811f0bb20c0403a82610d2a00fc1e9810f009a150c17d835714a60d041a78515072a19a43f78cd915962b347688e971dee060c0ec81b304be0cac6d986f91df63f140fd820123fe1374142862104520ffa08fc07511d60b4203ac03f07a6043c075835714a60d040328515072a234403a844d05e219a40c689090c7222e431f819502660bec0c181b3023e04c630c839a823f013408f81d7101617d42248aa10341047e0c1804d00ee050c19884cb02ae4dbc08f87d9026216549194133809a1b0c36386850d1204cc2c98aa10292006440594f92491065645c863f0a2a242431c82f10cd20f4c01f810f01d6294c1ab85170046133449282a5041e0652152c2fb0c3207e4107c1830179063645c8515121218e431f82f10a2a01d41e9803f00ca043c0268395031a1adc03b83310306055c39e820f054a1b0c0a442a587a601d435b807700ca14541ca803f021e013419882f10306055c39e81fb0cd203ac0d986f905f620bc12f8133054a23bc56c8ed125790a96032851511d603ac15280e9060e17c400c414d8be20532183c6b700ee02640a6418d8d72075c0c642f181d60bc20c6c18d10f10bc6468930c80eb00fc08783d3030601d2152c35701d6294c1a08517099a3fd473e41958cd203ac17d8a5306ae145c01184cd124a101203ac8e30a2a242431c80eb07a600fc08788d1009a0bec1ab8a53068206cc41780750d861b1c45c863f0d0a49cc2dc858d0ade15b42b385170046133498787570a4207e485e407581d614544848639007e0f4c0878357072a01d43ab879d0cd206cc484807311a2013417d825d095a22e40a184cb09a6055c7dc85dd1db211c42aa8adb25be3bdc11b82350abd055e22793a0823f2a8408f840b0c92177429085548287013494385f480eb03ac468930d0a2a) (ReplayFast.packedGroup 6 0xd0451c413385f6193c0fb8653060218640a28339069e2bf40fe81830a6e0c0c1a884c70682081c18f8133135627fc54e826b04e638ec114822f006e3b244a1802305a6180c7864133840e36ac5208dad1df204e44aa836720fa09643198b18824b3d746b88276806308d415081f0805b00ac45d80b51172174401684572ba60484483810915fa4c4c4648ab5157636b449d865118b2405c5eb8c5f1c6a40dc28f82291e3500b645d802b117200b470b8651016a0d0432f8f9f2ba6115c00a85d106022c1c62c868d18be508455a8ab3157a36ac6d68a3719ca29743ac82f11142316c23181330c42187c18e8031024a017c0e6800109520cec16a80df06250496a108ab51b5a2c1c32f8f9f08ae04941798316863b199c337866d27f200041404133aba600543469421156633942e880b50682115c7cf82f102662ad2189c6030ded00c6a108abf127e2af452e8ab319ca0c0436481c708ca38ec37b8e4310fe03d46a98030824b50845598ce50682118c55a8dad18be36ac3ac8abb1a363bdc5838543024a167c3f890731cf23f1497e880103f6405c16a84f309ee1df40268a190a521d0c1149237015e14bc5279432824b0dd455e8a5d15763bdc13680df10021bdc092888c85e314dc1dc8648824b12d425b8124805b00ac18088b905e23c2cae98f9f1c2e150c189861900590c4e01588bb016a22e470b834105e23cc451c8ab516e10bc632882f085e7105428f42f19172115c7cf818300563c2c45d80b518b22f5c37d901b120e1de213bc209084a2df2099c8a11471037e3628132805b241c05e9421156a36ac6f28abb1a363bdc5408a3718b2316c3bc8c5f25fa0ba46868f5b063a0bfa015c8b911a20c4c016802b01be22ec17983390bb2079c52986c70ca60774327810903ee419c84181b306a20c54987834f040e09dc56c8ad71da22d0a13bc75f040e08c430c86d111e644cc38a827708b20bc44a18393135600dc70242f39176037c0158313005a22e47cf894920ce22dc22b81091f3e150c09095d30cbe1744989825315762acc49d8d6b0da21b1c6bf865102ae34ec22c8bf118b22f5c62d884305aa0e4c4a38229006e4ed215eccdf0c15037e45b802b062600b440288b91176037a15ace170746574a06fc0df067217640f381450606294c93386c70d22186456b9045146e0db4894867081bf25243638f9f1c2e574c8338de900da2b62054c467156a2acc51c86f906ad01b649c8b70805722dc0168313117202a419c85d903ce051401583cb0bba118445d8a532032077406f806d062a203c1a8406d8796177420a83430bb2118403681b311e61be41ce8ad681bf02a42ec8339062600b401583cb0bba118445c81e71176294c80c85b503b901b61e583db0bb900ae05481451172079c2ec8339062600b440287b108020c0c45d8a53007e0d0401582b50bba105447984bf15b22b5c56f82911f82278c49f80df16fa1ed40368f4d16024ea215ac313005a20141e6802d062620140328333056a50bc6cf42b5a63e102a015c0a9060622ec5298341007e10040a288b903ce176419c834f005a0c4c43b86c30d961b3401582b503661be419985dd0a2210541eb89e514022b641fb84bb1dea0bcc15e87b70e510cce4028065263e0de4155840e856b0c4c0168805109a0e0c83387d30fa2177484881ed0f1e3b8c78388a506660ad2015c6c300550f5e74d8a2b0aa62732054c651062600b405483cb1172307c09083d687b738fc1ebc8bb03d90f2e402806507960f3635a80c68797340c98f840b081e1254155801900ee164c35b83c486f300ac34486b700ed02a6016831310ee22e47cf894920ce574c1bc865101510de645c8e171292119c3288313005a22ec2e8880500ca22e47cf90671292115c43b8b0718b2302462d874117e22ad455983411b5636b46b58ce508c60dfc687930306f223dc41281d51d8a03140954379957e24fc36186cb0d9a0de4159859f0cbe25d498f80fd0b6e3ed42ca80ae870700b41898805109a1f442c681d500ca464c762812b263e102c6cf86b706a50de636586cd07b502a66198c0918b61d0423383a3156a2acc55f8d6b19ca24fc60f95cf1db23ce47c591a70bc20aa416980a884d307b428f402d916e00b2102c76917ad02a60e789bf061500b601685d9060a05142668313117209a40f38339069e02a40d980110ca60de4200830307ae08144108ad915ae2b7c30d861d0c4e3b4474d8a81127e1c8c67081e3057e11fc19485f912e226dc1f88e4323ca03f484082ee86f3079c32781f708ae40f465c90830d8614841a88d150ebe5222102c8bb14a617641818c9f07ad02a645c802d03ce02a4189402d917200b44a441998df61fa4102402d9172574c45c943506f222e4016865111d206645eb8383024230221bcc8b92ba600b445c8f0b0ca22acc6b58d151bd222e462d83791811066662c8c5b09661d6c6b68199076e0f346044205840a1c7a1c1cde915b224e432f865b11d22eec622818317ad00b6363802c86f3115c8238f9e805b22e4ae983830d9a1b2c36188b9117619442e88c5d18b2316c259837917e24ecc3ad83ed033223246048ab5157600b46d58a811a3611a443780870796149a016c02d0cbe44aa1edc0870f5627141854383862622e4328865f0cb62eec3c48c44805b1d6c78a96108057))) (q (q (ReplayFast.packedGroup 6 0x29745598d6b0eea01045f48c0115e62ffc3fc81e1167207b42ad86c71f5205c404fcd3b0cb6027a0f0c027002d0106013804103ab21dc168404197ea01043b981e117dd010601381f917da2fec6008bf515e62ffc4648ab5156636ac6c38a812bce010412e8e3f17f2042c1bd8929244e394c9fc817904b21b5450f800d03ca078c51480cf0cda1f12020c1f917da2fec6008bf50e6a0a2431281ed24f60e8c02089a7004e2ffc4648ab51b0e562457995e71d961aa41418a0f11ae104c3478bcd1b56150c3c68f5903fe019442692b5175a3cbc0e34065804e2ffc4648ab51b0e579cac48af31d961aa412c826d156635ac7d38a811b562fe439782f3052e158423485348083009c1448bff0fba0dec8c980ff00ca21348ef8019293e076c09581d500810e8e01388c9156635ac7d38abd14ba2ad46c38bff002e1b1c0ab8d7f146a2ce469d8053096214aa0fccbfb17ea012c5e6877503f1012e36e804a83f3009c4648ab51b0e36ac2568bfb17ea2bcc5ff8bcd03da49ecac4848107463b2c46b8f7b0d52104c318840b033205540fc8bf88747009c5ff87dd06f621341b0807d002e20449ae439d899a03e45144391885e08248b042df861a0b7c6d890ee870745f45df437995f21bca144c02705110dd6013870686db009c1684191a2fa077204bc39126b9018636e8191012d012e030804b0492179c24590a686bf1cac22b4357909a0d82199c343068217748be830286570d946e588dc81f3009c1a180f8863f12042ee4191866e0f7c0c840d988621ab406c95f6863b10c459c81771a3d0c4e01380b5233a0d0c0388c22860f05540fccfb700c906be2d281af179d04c60138c3718fa0dec6674061866e1e3c70f40279176009a023c75f0eee06cc4a881f6805709cc22b4027917222dc01589090056009c48a8046804f009c0f38a5300c20c0c098803f03f2176418284cd00460d440a2820706820d3c17d84c7124a1e0c77990d71cf62ae47d488ef0c3a186c5388a9d0d96139c6ba8657004a03641ea40278056245401342f38d9620fc6b640618056245403042f18c3e188419d83350aee037c140426f88ae40f465c810907922bbc85b4061916e00ac48488bb004e17640a2813106a20bec529838700c20a440238925060a435c7108d3680b71be402d86590e3904c60158915026107e648a802a826322ec0158909116e04c20a6c155067d04c601382fb028a17640238925060a22e40f38ddf03ee00ac098813d845e115a098c02705f605142ec8047124a0c1445c81e71bbe07dc266802314a60c0c1a0813d036602f4098840503f21f8a09ec18308ad011e45b814d004e011c45c81e7004e00ac1c3917d0fc5011e0138a53029a0d440a282070bb20bec468803f060607b41a088b903ce011c0d98233095e370c1fd8a74808f009c2ec814d070e22e40f3803f14a60d440a28207027a1b1c32786190d221f8c0fb8537008e3b3c0838648808f14dc26390af04522a6c3ed857124e6114c338856714a2011c4d6826e829b009c01588b903ce0534178822f10110bc601387e303cd053601388b903ce294c01f830305e222dc01382fb0bb206cc4178341069e051405e86f9026205342ee847120be272c56c8adb046a3b447e08a2b1dee3d7483f844b0a6104c6363813085e322e401381e7082e115a013c02b1212009c7b6403b80761e5429b86d31e6509ce0058f9e84d348ac1af4027916e009a12fc1fb1bb1009e45d802680c300ac2408fb8804f097c013802b117201840f68f9f045f042465c81431d72126a030c8b9004e097c28f917d0055009eab6806104be00ac013800b2909009e0308c0d004e308c238825f007e07b46d48c7511720eb2030c8bb1172385c45c802704d2009c01f8cb1251e22e4030825d19622ad45598ce51ad6278c8d2923d232a0c3416a8979134608bc28f4061956635ac6bf86510f9d009eab68eab04be00ac17988bb004e22e470b402784be0bc41f68115117232c45598d6b234a19446588ab51b5a1db46d5802917ae2fc46588ab31ad648f46728abb12763bdc55a8dab0eda00ac25688d10682428410381a905a63d1c0ba89eb086a0b1c3a8806104e6223c836854b004d0bce01f800b11723e7a178c02b0ca222e4264414d805610f40a642778c321a44677425f9172115a117d05f170a440c1a4847114c500ee7088699007636d478185950b6d05360a688e129f207f61cc81c781d61a240ad8018833b1e546dc414d80561adc35a8cdb00ee0aac0a6413d8056238409e41518f2a1dc209cd5b10bd904ce5df8183189104966098bfb19060d047f8402b916e00aa016c2290a3500ae01588bb117200b448381e70c9e07dc3298457028a0ce405a82fb026602f409c89ab024a420c0848351062a081c18f826b04520542092c1b30df20c0430c80b5060600fc1a081251b221ed2092c1250682097c54e8a7514b227541808691069e06741ba81fd0d8a20c437b8dc7111a12d42908eb306fd06761a08a7514b227fc4ea86910c321b240e384651c761bdc1bf887f1102067407d8dc715c618f42708a67140e19ca0fec6910c320c1c1ba830d05a60b545378ed104da1d444b9893d09fe260431b857301a6141452a41398366079c32781f708ae0ce41a780b51b5604e4841832b06a104e60d980b50df2079c18086190606) (ReplayFast.packedGroup 6 0x2ce433b8d3b10e2104c0cf80530b3e4d742e685971536052a014c02700820a240148c9d17ce18b4103805520363b2c0ca88a90d1e13cca8781a880ab009c64e8be7227a2ad46c38dab1b5a081c02a860d188501560138c9d17ce44f455a8dab27be324464b884d0fba1f442b88d8723163ab45938faf0546271455d893b040e189425690bb00aa419c62a4055a27a2ad46d58d8723163ab47d782af12fa0a0c51b8dad023a081c8de8049051a00040d483630972234c57840298052015410f84c700d304bc1f1882521610156013802900822c8c64a863517ca536c29d88c9032a229c45493550df61bfc37e8ab5035236b4747841302ea03d402a8c41022602a42a28c1704b20c3c0668bc9207a32e429f8f2f0cc901560138be5095a01a402a40f5804e13ec8338c5280d3009c209863511922acc6728d6b157624ec55a8a3717ca325439a82bb083601a41138c2d045248dc36381571afe34ec22c80f5182e428402985db236a19ea07ac84d26ba1d541c994df03624d1202ac02702ea2c8c15189ef1e4e10d2014c0410512189407a805506f600a4263809fa0ce04ba014c73511922ad46d58d871b5a00a46f587fb0ff2232455a8d871f5e0a0c50782a3138a26945598ce51ad62aec49d8dad1b562f4c00685a502a9015601380f500822c8c64a863529b631044648113156a2aec5598abd157e0fb46d58dad146e24ec6b58a5d127e1b44059812b0216073402a86c7013d04ae0138c41245a04ac76940b380be16c42d985a70e42483445386ff0dfa2bc433c897b01660ca2095c02718822f9431a87dd05761fa491691cb044e323c22c8229246e21343aa920b072d042e01386d116461a8412c856122ea20e207ac0410e6a0a2431284ad01ea23240858ab515762acc55e8dab1b0e36b449d8d6b19ca2974014812b0ff61fe47d781af04da05545e790a1061a36c436786950dee197c43341558ff6232455a8d871f5e1fe415189c5064a0a0c50789a504da1f945598ce51ad62aec49d8dad1b56081c006826b1e8e428411588d3061a12e4367851c8257009c4648ab51b5636b40148ab319ca35ac256873529b6305c1a090a103da1b7c36387e70b6216cc80e851c81eb009c31a84c701ea04ba085c377095a010439a88c9156a2acc6d58d871b5a35ac014810b1f5e1f943fd87f9000a0a8c4fb8a970d8e35fc0dc8d96801b081c175832504d608f400680010dfe1dfc58a410b804e07b46168065a2fa0f3a02ac17702f20daa020c0270e6a0a243128bff15e62fd4600804117d2019412e805510ee1fbc6608cb10d1e2ad45598d871ad6235c085812b095a119c6f481d72a7a23c436188250d0a1a240e3858d0b2a055436b807d19fa01da095ccc10fde32c455a8d8711ae05e45598d6b247a2aec77b8dab0eda196c3538fa903c20b7c1658a0d1eb1042e66087ef19622ad46c388d702f22acc6b5923d15763bdc3b68dd30d3a042c13681e10da20b7a085ccc10d3a32c45598d6b247a339455d8ef7156a28dc6d587ef0eda0b2c16392271cf2221c45388a90dfa465416f82d5144210fc4d1858320ee0df41c088ed20050156032825d008230045fa805503320564085877317de197c0c18bb08217009c5f68bfb17d22fd45798bff11922ad4559924f1b56361c6b58ce52bce37a44788d9d0d8620940958ecb0f2209e43478beb0d12055408593f90daa1c7a0cccbfb17ea09743c7833703f2009c2568bfb17d22fd45798bff0e6a232455a8ab31b56361c6b58ce503ca235446b868f02f21a9c7d481e105760b2caaa92270e3e2fac5fc88a9109a39bc8cb836100ee16740aa83c508b21f3419f4055804e2fec032825d00822fa46008bf517fe06645f6805524da009c5fa877317de2ffc07ad06706f50156013815917da2fa46008af317fe1cd44648ab51566361c6b58ce52bce37a447880550d86269432380f524860dfc17b81eb047506660328bf5033207a40fcc77317de01845b041e9804e1c2c5ff41e191922acc6728d6b156a36ac136863113420d242388b85232e1e4411d4199804e019419b84ad0f1e01045f48c0117ea2bcc5ff87dd06f61fe433585fb002e1b1c0cc877302a22fba0ccc8c916722acc55e8d6b14ba3b6437b81710ab50196013804117d230045fa8bff051218945e68775227a2aec5598ef71ad601943f78cc103323c343728de88333009c5ff8cc1179a44f455a8d870fde235c0bc8af318022acc6b5923d15763bdc6d587750d4e46947d481ed05aa18c450782cb06363d62032c02717ea2f3489e8ab319ca35ac55a8d871b561dd40208be918022bcc5ff8bfb03c206645f681592bce37a498c88f11b3a493c361882502563b2c46b82790d1e54f4344815502164fe413681e900ca0b940fe410b82163edc03e412b904a0a246728d6b0e6a1f741bd87e50ff20964548884705ca465c947812b0d66071a0ccc02703c22fec5fa8bcd227a2acc6b58abb12762ad46c38dab0eea01045f48c0115e62ffc39a84ad03ca3b2c46b868f082605e40f68beb0d4e3ea431882cb03320bac5fc859d109a11641b08fb702aa0f143e6840c83cb009c5fd8ce51ad62fa45fa8bff0e6a1f741bd87e5109a0d845f5928f08e246541a241e197ea2f343ba8c010e6a07841d18bec83c3009c5fa8bcd0eea2ffc3858027095a2fd45e6913d157a)) (q (ReplayFast.packedGroup 6 0x66c235924f0a5a0c2a079c75b0df22b845ce8123010e10b44e28173167103863fd88d705961c7a06dc0271b5a36ac37c875b16460b0c16a8a8f051a28e498184b90402036c6a040b38972270a024c027191e321c6c687e721c62c8c49d8d1b02a6136402489f4813f009c61684ad1646012405986de80af08a40504051868208546ec40298052015c00a885f013e01440ce833c80a3009c028802900ae217c1808c7d0d2a02d459c8ecb0826107ca1587dd1846121c03e840a813f009c028802900ae005463c830118fa1a5405a845d17b62ce4765811d28561f740958c2280af009c014830100a231f434a837b1d96197c309865b026631243c4845d08a101460148301013e32c455a8d8719b20142029c02701250146013802900a2363ca5d4051804e027c6588ab51b562acc6728877005202d41808be521ae323c42f80e10a7622a40d480cb15fa305c016805101e6014c3a791b90e9a015c29f815f049a55e45bc812d02c500b66aa802d215d03860138dab016a2f9486b8c8f10be21dc3ee87d315fa2a6c3a790af01e502a60138112813f04bc04f80a90052215490381c91dc6015a04fc09f005202d418088c9156a361c00280e118521a547bd8e2b026a24a2097c0290296131c6bb812e8297027c01480b50602232455a8dab1b0e00140708be118524f7c34a8f7b191638ac09ac7dd187a04ae8c98d4d02d9038618080150481027e0138029016a0a2464a8855002a4d5404f812b01c1044e55a8ab3147241841a0838e81c3009c089825d192a0054647885516460c044648ab515662afc6d58dad127e1c7438f886f040204d4616890f00e2310460b8341207228e425c80e1084e481c14184fb18a504d6013825d192a2154591830120c212e44e19207121e314c62084fb082a0a0c16c8e8a8227009c64a88550c4a044c095c773240e314a089c027192a243c6208015191e1fa43f3825d16460c044648ab5157e36b449f8113185a01c460b8341207228e40708427050604a625c865f0001044e01388c9157e24fc55a8dad156632544878c41002a323c3f4825d16460c041a19061082a40e40708afd182d027e0138029192a005405a8be529b618d404f8113185a243c0388c41182e109c7a34113883a378204fc0270c6a02d464a801526aa536c5f2913d156a36ac3908dad1566323c29d87e90fce2c8c18082890c4a0abc141896f141e027c0388c170682376481c8a2924361984280409f804e2c8c64a8015191e4d5429d87e70fd20a0c50782af12de0a8c4e28635016a536c5f2913d156a36ac3908abb12762acc18082890c4a0a9c61690bb068641840d49039266e486a014c09f0051042e0d1847c813f009c0ea402f8fea1a747654029805e00a481d4041845202ec7364029805e150c2e48027005e2c9c63f8c97193a00a402082890c4a2f9c3169477040e44f455a8dab1b0e3ab47d8918b0506283c7ac809f0559019601382ac805f009c01782ac80a7009ca23402f805e31e44a89484805f0194014804100a6042c089802f01522322017cb1b0e6a2ad45598d87000a35ac6728ead2b123ec446a8c2904da1a3c0178c131f52169413e859d191611640fe886305624682089cb1b0fba0dec3fd87f902a2272419e8c1311920d0455a8ab3063a00146b58ce504b230a47d485a506c20b4c41286cb1ad9042e3c78951039204d4771839881eb4bdc8834053804e014c032405984020162032c0290082019463c81ed184603d409787890c2503d60138c7d18f2027c4648ecb15661a3c6b58ce512a2312407a8c77021604160138c7d11922ad46c388d7085e2acc6b58a811d961aa43538b0f05e6041410b83fd10e9042e85086610706303204fc7dd06ae0dea032c027095a00a402087350512189403284c7192a2c6c9718be11192081c55a8abb156636ac6c3893b1ad64f7c75695891f620bac645825905460a0c54889c5141e06e485d82d30d9623bc41283610fba41b42a78f5880cb07b414480290082019404f810b0eea04bc3c48e3c821718944648ab51b56361c8f58ead11ae2544ac484310bfe0a0c103865b141e3d6207ac35703fa201c7db84830562053204fc7dd06f6419c1ab8c1c80cb009c0f682890052010431a94db185a019429d935506ae3edc35980698d7a07f2032c02711922ad46d68c2d164612b43ee8357191e1f9c36f834100ab019460b4049804e2c8c2568341051a305c4e1917d179201243bf82c9217500a601480550cbe196c099405580521724014804100aa01a446487570ee6027c3b88c3103921a542f28e2b21a6301a04fc06911921d5c02a80290512027c054c33d0306026a04fc3370ee201840e483e307be04d491288250be614f478382930cc901a601382ad00aa00a40348151080d01a619b878f156a361c4a88f7b00c31f74094837a80ab009c0148c9500aa018403488c880c3009c6208c95156635ac03080698ee6314c3c483ce80c3009c3c792671afe055c60b8459104a09248dc8f070a810156013802900a73254a5d802700c20f3a014c041005231fc029802718f231f40348027043e31f2029c02718f231f41bd809f004e31f44648ab51b0e014c6f58c3680a7009c63e837b0fba31e44268bdb023a308c3e885710fa6232455a8d871f5e01f45598d6b146e1ec458787350d2a1b1c0ab8d511afe) (ReplayFast.packedGroup 6 0x21f41be932d0b9a08d405d88491f360ca20a9c75b095a054c23e837d046a12e40a541538f62286437c88770326020c85188491fb61cfc7ad84e30a5212e418781bd015e3edc2ca86b30789027e24090430222428c04f41518682306432f917d179505363fc86a71d9504963ad88c9156a001437c8dab1b0e03840148de5156635ac55d8d1b146e36b4144862515d22b84a528fb102460a0c1518063055e09643668fa912da268c50c89bb144e23cc68a82a1033e04940678135219a08e46f384e3050d04d630f86950b0619da067c8ab0352033c90d412585121d6c4648029156a36ac6f286f91b0e03840028ae9156635ac55d8d1b15c252947d881230d9a3ea44798459050628644d184ad14720a34094812504ba0b746f3852322aa4bf41bd814b074d049614488f308b2049409a814b860e3f2c0a1c6af100e031a09ac37b20360b3a094c695022d049694790b72939027e1e3803311ca027c00c40cf840e517c87187ad09ba0c3a00bc049001a1d6c37c88c9156a36ac6c380e10052379455e8a5d156633946b58abb1a3628dc2568877051218946008ae915c2529406788ab002e43043548beb1e3224a446c841302d605c4092830726ba2fa48ca830d056604a44cb8a0d219a0974105872109ba0302097c5950d8616da094cbe911562f343a982330702138c05d8622824b1aa4363861f0cee1bdc2c1865b0579033e600800d0eb600a44648ab51b5637945598d87009212b400b90c10d522fac49488d9082633bc061c3070816441c43e83990123164c2db401798021d6c37c88c9156a36ac6c380e1156635ac55d8d1b02461b348d38d6d17d61cb40138ae90eb6048c3188fa916722fa4347801700ab07f41838d02801b012401482891912003455a82fd119203bc1ef8757239a0cdc8e9913f028628748ed81f30121003600682890c4a00a45fb8b131b0e36b4ac48fb11d5a0a0c4b680550eae4c4c8e6833701862b6449c82fd0cbe08bc8ed921b04be303a061c2890c4a00a45fb800d00aa473498983370eae001461288ab019e0b9469d80f5181e030c8cb8ce705f903d61e38481103a14bc47240cf85121894014887717ee361c7568b132b123ec4157800d1b5a0a0c02a875726260cdc09490cd000a30948e6877504b2287c4d9826d152627cc4d08a81095a08ec14e80cf190206e4183859d024a116423d82fd293e0ddc8ed80f50185033e45387e50f8a1394067412595663394589826d13e625c44558877025d01560028c25095a21dc4648ab31ad6339402a85a5181e45f451840559b0e3ab458995891f620abc51b800504da2a4c12c8977024a43344648ab31ad6287c4d98a811b56229c14e805503721f947789227019e083c31540559b0e3ab458995891f620abc51b800504da2a4c12c8977024a43344d0828312da015411d88c9156633946b589f312e222ac097c27d0b3a11ec1c080bb0cbe03f2092c8c9156635ac3638157146a188434a8d3b108e176c69a82b680ab22ac09981a8801b0a24312802917ee00343ab9313239a0cdc02a8ab505fa01a611783df088644fc02680c3047e289202ac625001a4c4c5898d87000a56247d88ead184a0a0c0928a391e621c3c46a8f7b0d1e01a2006cb13095a21dc4648ab51566361c0028d6b19ca56247d88ead184a09b412c8283152600345ee8055024a28e479886fb0aca0c1c0dc812b0d861b2c2db8f910b1a1694ad38c0e825735b4ab08825015e16543ed85b705620e62092cb1306820a3460784d7078e120447240559ad61b1c51a869503721472006c8c9156a361cac48ead1f620a0c507826d138226844a28259156635ac55d893b1b5a36ac103800d217637641a08a390aca033432d80368093009c256887700520a243128bff190e32743ad86f911922ad455d8ab31b5636b45408d1b1ad633945708b9d00920494455930302560fb402a80db182e465415982c3010e433451389bb053a04bc3d88307026a4bf426e8623016e02ec68f932d082611647da840d015e0ac42ca83990b6d04d63ad88c9156635ac37c8abb1a362b845ce8ce5115646541618a8f056627b44b78ab51b5636b498187ff00be10d41b281338cbe486a097c027193a323ca36815309c6390206dc3c70902584c6e08ea307321aea02ac0270eb6232455a8abb1a362acc6b58b9d0df22b8479580db1f520152095c027190e1d6c4648ab51b5636b409288ab26062aec68d8ab31ad62e7437c8ae119ca278c61691a70566021c4be89bb0256305ca758b85220646fc6bf823503a504ae0138c870eb623245598d6b0df22aec68d8ae1173a469c1598ab5024a097454088770c4a0ddc09587b101b643342dd852119720f3a06dc61f01b504ae0138c8715c20b544d182c3144e323ca368f2b02fa396a092c027190e1d6c4648ab51b561be48008a39185a0d0460b83c709022394b09931b1b8208a408893b300322094a36809f949e13cc1c48cbc8093009c64e8029190e1d6c4648abb1a362acc6b58b9d0df22b8449d8ab5146e36b46d58bff164612b443b82890c4a2f94a6d853b03da505435887dd0b621b7c1a08c170092027c18395a70d5e031a04fc027164612b42d886df068e22ac3638d7f0a0e136c04f89f4822704943f78b3e81e71d6c4648ab31ad62aec68d8b9d156a2ba437c8dab1b0e038455f893f01e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4c0198766802f009c0008c7d001250ac0148bf5186e31fc63a801726261d9c0198d87004a04c2019c027186e31f456b861321063034aa9891a804b009c63e8d87000a38ac611868f07ca009200bc02718fa31fc59c80170d1e0f841f28c23004b01546064009800200a463a828900121d5c98987670c26003619b80688013009c256800118fa31fc43b802918ea2fd458788c9156a2acc55e8d871ad629747d8808b0012055c36386951ef63544795884510e216b437b865f03590026013800118fe31f40148c7511922acc6b5808b17ea2ad40028c2319ca0a242568877161e005c0a18307001a4c8c7da8c0d233a002437591950e061c14186833b015e04bc0954017804e31f463f872718ee0dec6b686cd020900360a183072b4d0026013800118fa232455a8d87005231d45fa82890c4a30348ce8009085e235c1668f468013009c63e88c9156a28e45598d6b01161bac6729195056643341698985061a265c4b58d871f622af452e8abb1a3624ec6d688750c2a1a9c46a85ad001208340998dd88013329c11982710dee0e0408d81d08003009c01482890c4a002418080b50002321c58986951982320c00a8f3112520dec5658ad11d96197c80d892b1f8224fc8e68bc103b21b04607834123fe188430f890f187210a42a285d517020c5c0b7820104a1000601380170126005c0068029001202d414480270c4a0c0402487b10eb6232455a8dab192a3d746f289e31b5a1be4019805f004a30b41a18e3914723df4000828a8093009c3ad88c9156a36ac64a8f5d1bca2aec77b8a81146e1be4a1e82e3191e0ba473c865b0495009601383010d2e017c3ad88c9156a36ac7ae8abd14ba2aec68d8a371b5a1be43d88025182e0d043a4805114723df4100862109720cec51180df0092347c0b581710502416437b40498d2e017c0b781690dee416c1404033804e12b43ad88c9156a36ac64a8f5d1bca2aec68d8ef70df20c04312805b0f6201241a18a390c42017430387f105d200ca02ec75b11922ad41a18f7d0df228e46d58f5d13c60a0c1458a0f04020304390405b804e32543ad8de51a363bdc37c943d200a0ba480d805b0b0d01260138c2d095a36ac7ae86f90eb60c043d88025182e0d043a48a390c4200c430387f10067406c3be92eb111d00c61a086f905060a8c25c89bb040200c2012c4870df21d6c0128f450452161c0c58f74801b1d6c014801711922ad46d58de500120c0400687b1016a0c043ad88c9156a361c7d786f91b5603840028ab319ca2aec68d8695029a3364a9088d905060a8c20989bb004a044c60988ab0972080411a8f5b06fa07c417c82a0804b280c4128865120a38ca00bc0270012005443b86f90eb602d4180802911922ad455d8abf1b5636b468d893f1bca003464780a910de22ac00b8c41004a109c0e6878b06c6130c103820101660c8a012c02706021d6c46486f9002a02a44558ab51b56323c4378abf127e2aec68d8a81146e36b45598877004a30b40388c1705721f9c14184b9040208d47ad87b312c900963ad84151c6a1e2c10082f109722d343f38282802f243c004400d9b0e0902004c02705a2009c014800d0012321c5fb8c89187210a400b9313239a009455a8ad705fa420c607957523de37a2012c027190e10a46c380051c56333c612868f0d2a0f941bd8055181d005e0138c87187210a459c810307ca2f741e88c0e8013009c0068029051218943ad88c9156a36ac6c38de5001232746008c43000a3ec40a68e2b031a30bc3478695060e1a241cc8027156a32740028c2f0852340c1588c19082211642194009804e1d6c4648ab31ad62aec68d8ab51b0e36ac37c800917fe2fb40708fa72276048a004c02710ee005c62080090eb623245598d6b1576346c5ce86f915c23e9c16989bf061a28ec16a8abf127e2ad46d68dab00ba017c21381cd1d16081c6c690e306c61ffc14684d91cd100263ad88c9156635ac55d8d1b173a1be45708fa7061a25ac55f893f156a36b46d5862500121094104930323a23a3c1a3898715c900263ad88c9156635ac55d8d1b173a1be45708fa7061a25ac55a8dad0c4a197c019800901ba0092019c02717921d6c4648ab31ad62aec68d8b9d0df22b84186896b05aa339455e8ab50c4a00cc455921b0352012423388f106e64cb2024c027182e44dc2dd4033804e09b46d58a3906820d1c1468c170efa1c4465c85a70a4213a200bc0330c4a005a019c75b11922ad46c38fb0802f009c3ad88c9156a361c37c8dab01c22ba40318a27054626ec141896d156633946b58abb1a36048c8508259000a2e745708a371b5a1b347d38d6d11e6345461d8c1b180a209422c819f0542558400b80cf026a2f4c1838033081645a40c781fc802f009c0028c1b180a28e4094828d060e135c0ed81ee801b00a41448049001a005c092875b11922ad40028c2f1b5637945598ce51576346c49d81510176054c5f381551832120404f8e19192208a441e93b282ab3eac11b850c82a71be41038e368177009c37c875b11922ad451c8dab1b0e03847d8814d00c6289c1518a9713ee26ec1418a0f04b2001455d8d1b1502189405d8a6519223ca438f8f7b09ba14041008787074102ee37c875b11922ad451c896d185e2acc6728abb1a3636b46d588770c4a1ec415080cf17ce027c60c815308b2) (ReplayFast.packedGroup 6 0x3d41868477060500260ee875f06a21d740fb86f90eae294c057834f0f62002400d83ed00921b1c7bd83e3267a2b2c42188450e76275456b8fc111e611640288303068246541c082d5061a03dc20189b5040225fc1b182c10541014603e84450c1e366a00dc1dd0ebe0d4419b875d03ee1be452980af069e17740558343000a02240668ad71596022c8d38fc11456351c0fd820100620c0c1e380c9048a006c363861f1a76139a00dc62504fe0e6426b801a806300144ea810f0e762e1200dc44524a248aa00bc0af000a2b5c479800308b2111418140098f621d7c1a8875d10ee12b4057834f0e3200242ee8049002e2b2c5628fc11ad6471400d40178d8e02bc34a834f001217743fc87fb0df221dc2568fb111b2005c20980511d36006c56b8add14ba01542e6808500fa0c0c1a08031145501f68218489280101561a78877015e1a54363805504c60c3437b81bf02320eec0a3830280ab020c0e282630ded006e00b86c70d2a1fe43fd808b1a76098c02a830d14ae006a028ca5b15b2022c69d80508037066c37b40098ff21fec002800915ae005c04591a7074a48e4186400f800217640a28289003606cc03e8023060a1334007800114a60514057834f0512045c5658ac51da23a6c6b593df244e3b741a881fb0402012c1818341232a28a426e80410d8e0f8c3108d3b107e139a020c78f0c4a254413f80410141045e000814514a602bc828834f2b123c647d88f7b0546018c34789c5144e044c9138a6714e23b446b58a7f136225440fb811706060d043a58a2911de34c436584e50b01045e43b84ad0002012c8be835104ea0772089c1fb040e0d443c789510142091c12183990d121a141a9815b1a4d003e00085d914a60514057834f051218942ee80ab0686107c0448b09159608047688a2b03da3b7405b84dd0096003c4c78e99060501f60008289028a006c0d985d914a602bc833811300921a54363807d1ef64cf45658ac515ae0e4476881f7036621343d88877015e0d3c479811b114e1c7c08b820702ca0d4479f8fb70b09046e503851d033e19d208bced123e61c7c38e8283040213d425c828d145501f60578695109a419c0a287dd00c23b148c9807d0fa20d442b88207022e104c43988d9115643b208bd35d049e1d544ab935f268a21f459d411380020a240a2801b0366176452980af0bba00144ea81ed0f1e012c898830304522e12030c3370f1e0182013c027064d04160138aa68087009c0214103804e0f3a038c02700e1037e013818481bb009cabe40d5804e0faa067c02729d503060138a148177009c64740b3804e305a057c02704c1027e0138c408127009c5ff4091804e2f22034c02718c5019e0138c8680bf009c64e405d804e31f2012c02717c9006e01385d914a609841a787350df2006c011830500224144012805d15962b345628ed11d2e25646b58ef10e3e34c46708b9d042623ba02ec3e320a21be4ac48f191f621a3c151826d1376016c36186cb0d9a1a141868571194634c417a954d1505016e68a8f0f15ae0bbca8940258df20d0c002841f021e2ab453a8ad716122b8472d8b9d234e08044ad401b804e176437c8877095a294c13086250f6200941f680490d8e006c99e8f7b07c6296456b8acb158a2b44421884511e63b441c8871f0e3a080402f805b00b9017e01382611ef62b14503834f0b4613dc7c382810c42067c273405d804e09841a7828304da12e41868fa90251006e01385d90d8e0fb43d886f910ee12b4130834f0ff2006c5658ac5159e2b4474b8d6b14ba2b845ce88f300aa016e02d82d30f42291c0c080270d8e098434a8b170dee072c331405b804e09842188695038204ec7d48963060603540c840558d8e35ac4798a070ff21fec34a8063002e289c1868fa9033e04d408b401b804e09843fc87fb0fba1a541f687b10bb21cd443b834f1f62236400b841300360604181848122fa4d7453c8409156e0ac4275825507264d8407890a30bfa006200dc2af12fa0a0c36386f90036296453a8ad715c22e74028c8f304c6019c186401b941e1be46d5801b1efa28e428090bf0971006e51b8dad1b56006c1ae835b1d6a4832024c14b060e21f434f8090804b009c37c8a5304c20d3c2ee8343000a107c53a8ad715c22e748d382d5010e0c344b689bb004a012446b80ab16122b2c56290ff145627849f781692435012620f83430ff6005c7d886a9158a57dc43989e102d23462012c02704c2294c2ee841f069e002400b88d701562c2456580cd04123b443be40178ff620ca004c41f06861aa406a95f68003009c0008c7d001231e401480bd002e0c045fa8c75196e2ad46c380051846009434a837b02fe2ce424384130cb63124019ca7924a6095c68b863b0811005e0008bf5005231d40048c79017a31fc92d80271b5231f465b8ab31ad623bc0d38ab51b0e2c1455d8d1b1dee2c3c0458fb102ce21d414190c905ea28641bc4009804e00a40008c7517ea31f4004801506260dec00b8c372856333c3ea8acb01963f0449c8363119207ec3ab8767004e0c0400a8bf518fa0dec61b8ccf15960a24929893904a63a6c7e08c750c261a540ec913f21060cb413d83e90932113c11f84110812061c1984025804e3dec63e4017921e0026013800118fa31fc0148c7517ea002461b942b002e1a547158b391b0e)) (q (ReplayFast.packedGroup 6 0x2ce200ec009003a22f4018401d801201fc0168079003e02d400a800f1e161c0470b80612ba63e7c026801f016a0d04004879900f20054180842906122c1c34a8e2b2bee21cc56580cb03f628ac929849900ae206401a81ab00d21ccc083812722d2142c00e833080af187c31080cb022a01cc0b2859b2436015c4b4830f03be04b4aaf80c480d320647df807680c3385c1a083012a7a062428f830913aa27fca6c8c3321021a5424895f6805b007c03c80b5002a0c04004807b005a027c05d8067004a1c041cd80a90c3222f4034402d80f6007c00a8071016a0c040048189156a00b4030807f917a4fb2030c8bd00c101ee00488bd024101e6487801e80c3107c34a8651040a2ce202cceb70701015e2978fbc809301245f84013892a004a02acd87150223543df868f010100b660d8c2507362f4200fc02d001e00240da801e8083003c018402d8012007c0078f9f0bc6115a00fc009001e007c0f6802d015e294c2ec81b303ce1774351804106720fcc0218e2b060a008c0088acd0e0237c41f1867f12b211643618ce10f7e0a442b8840901821a12020c5dd03ce0d3c05786530c9e115c19981f722fa1e5c0208ad71b0e0154011910e80830c0c0fb8797015e1a8c1a881b3069e022c7d48041060a008c00883590e02443c23b91ff1596186c30e8e97023d01067d4808b0466036425686a310ee01544d589d51a1e39b423b82d30566250c4df8975006e03f428290970c3a02e4afb8413085e010412c86c7095623bc39b8a2a80ab1ec4351870d10ee361c51b88d90826010430c86c70145010602a8041065e0e62016c00f129221dc004870d001e007c016865117e201a45838c5b18662f5c214839b0ed22ad45598abf1672361c6b5893f0d521a9c37186f127a234545728870805b003c4a4800f003e07b4328887717e2316c60f8bd70ed2232455d8ab3127635ac672808b17ae1da403484ad08ae197c32d917d18124f5437590a1125e0b4c30a80a6803f003c01680af0bb2079c351801f0672010c3298023002207746f8845925ea100200fc01f00110156401805508264c8c43980c703f617143994055860e01047da869f0732276443e88531b9d007e19b81e70f32193c22b81f707be110c8ed804d06be07cc12d8099003e144c4ef402d801e25240168064809301a40028c1e805b003c8b7802c808f12048be809680830c1c2db8593070900b6007903f0a3e00b4018c65100d100b6328800518b62ad446480311f3e0d7c604401b8d6601da007c8bd00130024007801b098e0cf46c780bc8037003c0298001015e0514529800f05f61fbc004830119b22b2c1c88acd1dee3b44562834f051212b400d81b3005a0c141ce80df21ae489c310861f04020c3c4df8d8f03ee398472f882d064100b60008289028a294c004800f05f6006c0d9885f0f6212b4057814505f61fbc1808cd915960e4474d88eb15fa0c0c1a0802d03ee01045a085690bba104c10c816c808333645668ef70fde397c73082ed0c122b3c52e8ac5140e2b2c74d8ed10d2a0c844df89c5133e27c4548898b0f0a212c1be80830ba601e423e865d0cee1bdc09f81d0803702bc3f7830119b22b2c1c88ac5140e2b344ac8ef71da20d3c31282e91b323bec100801b060a01ec17f401b860202bc34a87ef19b22b2c7688acd1dee2b1450384ad0df20ba46cc8efb1b1a3a5c7e287b1008e07dc1a8820107222b3c52e89e11d360d3c9298421003610c420f835b0cb217748ff882500fa188430f84b912060c0c27382830d86065c845401b8f620c04057834f003601042ee40478c12086c27a807e80830c04057925300fa0c0c1a091ff0c42187cabc850309cd006e1a191ff09720cd44db9542801f0004057800906021a545298145069e0a243128877002a008c26680f9125247fc56886210c3e24fc487833907e61f5443982070412080425c830f138625a41428e8a80130024032400d9d5a56247d8826c8007176452980af000607b4025830280130db40008145001e00240238350801300041448145001e00240d985d90eae003400d85dd009213341828a53015e012c181834112a207dc02086951ef60f8c8ff933d1596210441f86210c3e275456b8ed1232a139c100854d0e4501060fb8341015e0d3c02a8acb158a2b3c7688fc11d3628ac6b591950082016402b842f2335016605784310d523e94195887303ba032c0fd83df01420874912824704864d1202bc05704b21b2c02c40418d4e13ec3028723130607ec10084e5008101662b0923b05a5015e47988ef08b220942b091b91e0e096436b859f1f9501561a080af069e189475695891e323ec434782590226015456c8ad71da23f04515872306ce02dc26f899080ab3ea410b88ef11e21b2c06b40498eae213483280491bfa011c8dc887d01c60d4419b91f51cde0b849a2401b8002294c0a280af000a27540448acb1f82351c58681fb06a2012c1818b8512a2015a006c145015e008c833804700c20d42004c7570bb2294c05786250e6a1be43ae875f03ee0d44006800900460c14008801b07c60fb402a8acb159a2b1476889591ad63384698808b1a2a46fc69e86cd0e46082402c405587da07dc057834f1d5a56247d882a300c609b44dd8a1b00aa2b6456b8e971502338469882ef1b4e175c270852880ab022c68a91bf0d9a) (ReplayFast.packedGroup 6 0x34007c005005500360028031000a50d40028949001a4c4c0778ab51b5637945598abb1a36001428f93ed1b0e55546b5802c801b00140908005001a02f41af91cc801b00144a48005286a001428f88c9156a36ac6f293ed11922ad46c39555156635ac55d8d1b0059002603390eb00be017405980cf0eb6232455a8ab31ad6339447891a70cbe0aa2003c105184a2bec6178c2310ee03ca002c8c10001000e1aa80018006014c00b8001000a2bf401f4001800a00fc00380010012079c02380010fc5002645e8001015e001c0d98003000a0bec5298145017a1be43f7814f153a0004529814500060bec18080af036636cc103835103f61fbc05e8005007e0e5400e800903ee00940b04009800a00fc2468395004e2392003c0010366000c06a8001117a079c2ec8005007e294c00380091011001e00387e28013000445e8005007e002409e83868013001401f800122fa003406d8350800b00140008009001e06d2002c0010366005c18080af0d2a003c0f38619000a294c0578003005100160028001001e079c22b8017000203b440440258622397a002c0170602000400781e70c3202bc34a800303660bec529834f0bba0e7c1a18005083e1ba4012940d15962b1406c8a9d0ca6034c38187010e0a27840ee8403067626dc01783510786080c2a8954302ce0504400402f80020d3c0d987050e060dc44cd833b015e294c0028a9d00060bec12e801d0d26088c18182c5057e5354ad986030b1500a622f830501f21c048ff40258686107cafb400180020094017803f092600a2012c001005e00fc01480252a3d00be0008afd002d00960008025007e178c0144025a08e00060128103004a2d840128713004a00d4000801706021a5401b8a45078600bc7658b390fee1f842098431083e32dc5598ce5157624ec55a8dad07860c0447584ad0cbe00ca000c025006a2914000803c806b009400b81b7091a00d4389803706021a5409c83c31d962ce43ee8413008201c453c8a0319ba471c432404182720c0434a83c31672107ca4e40378006026a01ac017091a009422281c9004f009c47e8e70804b00d404980250762010201ac0250092005c0db830107a61a5401a803717ba1dec08e8ecb184a1f743f08c81045a121c6a6890324d2219201bc003004a01241e98ee71566339455d893b156a36b42568115002e06dc1808695006a0f0c59c841f0862104c76587f70fc200bc47580338096121c475865b00a20d046ab82a3050627dc4a38037006608cc983826702160e02019cbdf00662f52028cc110066301a025c00307a63b9c5598ce51576346c77b8ab507864a3c6018afb17a23df4151806304664c1c4fb8a1b0702068c110847d0e8a02147c68af90a5100d61e980348093005c023c48d216d00960238025000300fc0008651117a132201ac0010006194401a4047804a00fc01ec0010006194401a88bd00923ba462d4035917a317a012c01d002d007e34d88d5158a281c33a401d891a0f7c817401780060db2006d5b11052294a001c00d003a00fc00185d10672294c1d483ab06a217940ee4003921e005c00e800d007e012c2f68a53075e07741bb836f000645f42ee4017801a007401f804b076202d400e800d007e012c1d8813903da3572006c00d016a007401f80170ba20c5419c8351075602740ee4017921e003600f800d002e077432980ac802f007c0d985d914a6007401f802500ca001e08a80af06ee12b48be85dd000e43a4002825d08e611d456b83bd01160b4c4ee400d803e06cc2ec8a53003a00fc1448145007a07741d783ab06a20ce400686c7002e07243d180271b361924322860f0069005e2228017063d0036529801d03ba0eac19c83af06a218941a780af007e0ddc02881f7001a1774240807d008e111434f858f26461abc342400d8df21d740fa8343000a107c53a8ad7173a469c18682b3136a00345658ac51f8228ac4f090cd0b76256c2928e5b019a02fc1b482092a850146013864509120e6201ec395207a32e42f9802524ae1992012d03d197217cc1cc8025062a06ec1a84025821245f403785dc803f009400f8492804f14bc299922b0889009600f8b61004a0074144801f0272174401f839507662efc5e58bc10d8e1d6c0138013090201f498d844504523c3c5e190a30b223e5421d8046804f0ecc0488bcb0272174401f83f5004e43a456b84591e5611140e48bc30a5e142452786490c8a00d60888664804b007c01290a4805b361c86091a702450096144801f003a17441d98bbf17962f040e4801d0272189401f85430f4600942408050804b1d6c37c83b315d60244ad8803f06ee0fd4013834314ea2b5ca52808b234e0b5418682b3143200345658a2b219a0fbc2dd401f803a174401f839500790076012801f1aee072408a8009004a007c35f8229003a02bc03c83f3067200540118305016a03e41a78301199e1f545658e9b15fa0c0c00791e50702079c0d180b10a0a025484386d912e1009600f8015003a0c140d98701015e01e41f980b501f20c0421c8008803b007400f8d77001e3e7a00ec01d001e115a00ec01f00f202d400a802d003a00d404f80b30176019c01283410ed208cc1cd8abb1566346c6728059195500d600e802d00f2007c05a80150602003c7858e172ba60d0421493ed0e020c245eb86950ed2))) (q (q (ReplayFast.packedGroup 6 0x1c0422f80130602150c0078017860600fc00680110d2a043468582252422180c303915509b22a3200ac009000e06cc0a28015002600fc0068011000e0c0c180810d000a079a00ac0090022000c003800d00260c0434a848d007a06cc0a280bd0df24844279801501ca001c084811103ba013c43289030c8619742b581f6802b00440068003000e02f40a2801306021a540d986f9242213cc01e848d007623f475180f1149e00ba009c00306d90046001800705f5002e82384568007001c00281e7101225440048007001a00fc00b80130606000c00a802303660514005800503ce193c1808619060a1a5446a8acd12b22d345658e971da22b1419c887700321b2400883510ebe43dc9c080331de100460038003002a008c0d9800b000a079c32781f70f4621dc18083050672004c18180190d86004400e804d029200840189245051e011444d8d171fd90066006803f0e0202541a6834b0c321a5446a8acd12b22d345678a5d158a281c5658e971f0e0e2c2bf833b142e17ac294883d046e1d1a009c007000600140f3864f005a07da008c007001a00fc18181b30d2a23545668959169a2b1450389e10e02177408084ed0832116c9bf83f7027e0a5414d829905e1003e01380348017243c001c009000e00340018339028a002c34a80510bb1002e006800700920774001833900260d441da81450bb206cc11883190ebe002c1f68043000e003401f81b3028a1be42ec830500460044007846b03861b346f8817900b61a9c152400f800e00342ec801100460c140d981450df20064494800f15962b343658ed112b20c3477887bf14422d4200cc00d007e1aa435382a304da26ec18686cb00b5004e003800d00060ce40a285d900b2001c12e8003067201240ee81cf0366051437c8877002605742008043000e003401f85d903660c140118011140a46fc6f8817908562b5c56f86a705462a0449f89c50f821304173830a8027002c02480270026584c00c839908ae001c006800b0366051437c85d9003649441828023002207dc02a875d14ea2b5c72d914f11e1016634a80518d8e010c0074049801a001c0018339028a17640d9804906a200140f380430d460044007882102f50126003800d00060ce42ec8049080200140f380430d46008c0088df08093001c00290830f3d002e0038003067217740218007001a176401180112581000e006803f000e002c25681450bb206cc43b86950d8e01241f68037000a079c30c864f04ee28fc5628a57221e562457a87fb000605c40ba816b08ae1bdc31b911322fa1c5c51b830303422b5c7d48b168093001c00585d90d8e00140f3861901d2193c0fb84571c060142007c007001a176418280112559002e003800d0bb2002c00281e70d46012456b8d87001e24a2024c037001e001c00681b3060a008c0088929237e2b3422c895908120a44670400b800e06cc0a286f90bb217740058303020200140f3805f0a8601241a8875f0466017456c8ad71d2e28ac6c38e9f0e86186c02c884301cd017e003879e8093012422b4059800e00340a2958900b101760068007007e051437c862f034211c48d3808b11e60b4c1618a1b00b22b2c74b8a2b0aa62ca46e24059800e003401f814520f2555412c403f800e0d3a00dc143060e00fc883840f03fa0aac00d405789060ac402b4007800a001c22b40338e120b52003c033000e014a000c0750001015e8d8800080a348a4000404b9b020002024c08f0001011602280008007000c3184047ab920002020d347000100fe9008000807b3734000403b877e000201bc437000100c61088000804f0f04000401d87b20002003c001117e007400080070f12391a003c027002a00cc0038071060200141bd8f7b00da2b2a013c03300c9003e00084370185001e01881c9000e009c018815d00d60e5400780358002494c9078ea3267e1b841c64031804e003c00380350aae00140188655004a57441db8bd4806b00040038027006a230415a4035804e00140904027800222fc01380330391009e0008007004e00cc0078fd71b9a013c1ca890f02225724929826901ca585a019c001000a00cc1394027802e0004047802680674954000403198660edc5eb400f801e0192017c00128021b6a007c00b001e0002005c001118209ba003c0051f3e002c00380528053060c01d400b800200a4005802d804a005a005c00b094900ae00083bf01fe09a2014c36d000f25440038017800a115a003c007001b00141ba4007801a014c0038f9f117a005a003c0010056001a00bc017001a001c18080ef156a361c0148027000200ae012800a80531a5416d4017802e009e0028f9e802f000400680070602023c46088bf017a147c4648ab51b0e0b6c34d8016804b0a7c000400d801a007600088c10061005e5ba8c32801b002400380150002001c180800d002e1d6c1324017926a0002006c37b043d001e0038009917e0002003c005286a00340048017120200140038c8918ca30bc6218c190df21d6c20c83490612232455a8ab3157e493c6d58d8713c62c04672893f01c2394c1fb83f90ab23f8a003c00527da00340048017000e1d6c4648ab515762acc6d58d871a3635ac6f295550059001e4808c2515f6306c601875b000e232418c849f156a2aec559924f1a3635ac0d281228013003400440178002) (ReplayFast.packedGroup 4 0xc0c0468339000a079c30c853705ae15c47c386c3273e494c210401b95fa003a000c001000e0044006803f0bb2051400b83510d8e001405281e680030014032800f0006006c02b800101ba07f200dc00500be001c2ec800500ca006c0038011007e00340f38145002e0d4436380a48037001c00285dd0bb20044006800f000e079c0a287ef0a6e443c5628d6b00360c0c40e8ed88037003c001803b005609a406e869f01d5005e003800503ce2024007801710be067200bc009001a001c2ec8017002a00140f3801d00360c0c010926d06710086006801525962b1401b82768037003c1248957003500760038017028a17642ee8005004200741814021801e179422b401d802200347918cd88037003c003842300810066002805e802f001c00b81f7000a1e6a00bc00f0c9600a200ac011001a001c3f780090289003e0018053001200340088003000e02f40d98015060a209c22f801306020064001800d0022001c05e81450366005418288270e02117c00983010a86005c0078013007a00940888047000e0044006800306a202f40a281b3002a0c14413870108be004c18086951a1649942fd84f30941003e0068011000e000c00980bd03660054182882708be0c0400780199a5e07da007c0110006001c00680bd028a06cc00a8305104e)) (q (ReplayFast.packedGroup 3 0x3dcc17382c50036078c2be83ed00e20a7418189bb136e00e404382a306e203ec09d80d112b9006e000800d00320054004803f000e051400281e70d3624a400584cd158a18642ee84fd0012003401f801100321b242ae400b8032003400480010006001c00a8011000a079c34d892915963b440a284cd012a33c40fb88250016014c0098019002a003430c804b090e04dc48186c3003d002e003800f0016040200cc3010025005e0fb833d1a5d002600080070609000600480030002006c029800f0032000400b803700ae121c0b68f2f14f23d0200cc019002200340078007000205143f783010d2a177400b83510036) (q (ReplayFast.packedGroup 1 0x363c2634001802a003400880090002004c003803f0032002c2668145000a079c30c869b1252342c9088acb159a16a427c8ed11dee256491395571a6e) (ReplayFast.packedGroup 0 0x14003800f036a00540068011000e0064001800b002e000c009800f0002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476860 : (runProg 6 (evenMask 217) (s2476860,get4 s2476860 0) p2476860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h107 h112 h122 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476860 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3616,Z854,Z854⟩,⟨Z1456,Z4062,Z1456,Z1456⟩,Z2017⟩,⟨⟨(R u7 Z295 7),Z2875,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z3803,Z990,Z990⟩,⟨Z1561,Z4153,Z1561,Z1561⟩,Z2311⟩,⟨⟨Z503,Z3257,Z503,Z503⟩,⟨(R u71 Z1146 71),Z3914,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1715,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3456,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1346 u59 59),Z3988,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1874 u5 5),Z2673⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2804,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3663,Z894,Z894⟩,⟨Z1490,Z4081,Z1490,Z1490⟩,(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u128 Z2902 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z3829,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1581,(R u48 Z2340 48)⟩,⟨⟨Z555,(R u128 (R Z3315 u112 112) 128),Z555,Z555⟩,⟨Z1184,Z3934,Z1184,Z1184⟩,Z1746,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3500,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1381,Z4008,Z1381,Z1381⟩,(R u6 Z1909 6),Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z3708,Z926,Z926⟩,⟨Z1513,Z4100,Z1513,Z1513⟩,(R (R Z2165 u105 105) u108 108)⟩,⟨⟨Z391,(R u122 (R u121 Z2982 121) 122),Z391,Z391⟩,⟨(R u6 Z1065 6),Z3866,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1612 u64 64),(R Z2381 u112 112)⟩,⟨⟨Z596,Z3341,Z596,Z596⟩,⟨(R u57 Z1220 57),Z3952,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1795,(R Z2616 u59 59)⟩,⟨⟨(R u48 Z743 48),Z3546,(R u48 Z743 48),(R u48 Z743 48)⟩,⟨Z1403,Z4026,Z1403,Z1403⟩,(R u70 Z1946 70),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2844,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z3767,Z953,Z953⟩,⟨Z1538,Z4120,Z1538,Z1538⟩,(R u44 Z2243 44)⟩,⟨⟨Z450,(R u128 (R u122 Z3195 122) 128),Z450,Z450⟩,⟨(R u70 Z1103 70),Z3897,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1653 1),(R Z2432 u112 112)⟩,⟨⟨(R Z628 u69 69),Z3390,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1280,Z3972,Z1280,Z1280⟩,Z1838,Z2652⟩,⟨⟨(R u1 Z795 1),Z3589,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1419,Z4044,Z1419,Z1419⟩,(R u7 Z1978 7),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3629,Z863,Z863⟩,⟨(R (R Z1476 u89 89) u125 125),Z4066,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u48 Z2028 48)⟩,⟨⟨(R u71 Z301 71),Z2882,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z3810,Z1000,Z1000⟩,⟨Z1565,Z4157,Z1565,Z1565⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u107 Z510 107),(R u128 Z3294 128),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1153 71),Z3918,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1721,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),Z3472,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1365,Z3992,Z1365,Z1365⟩,Z1883,Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2808,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3674,Z898,Z898⟩,⟨Z1494,Z4086,Z1494,Z1494⟩,(R u44 Z2121 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3837,Z1037,Z1037⟩,Z1585,(R u48 Z2345 48)⟩,⟨⟨Z564,Z3319,Z564,Z564⟩,⟨Z1191,Z3938,Z1191,Z1191⟩,(R Z1768 u43 43),Z2579⟩,⟨⟨(R u71 Z714 71),Z3508,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1386,Z4012,Z1386,Z1386⟩,(R u6 Z1918 6),Z2695⟩⟩,⟨⟨⟨Z161,Z2830,Z161,Z161⟩,⟨Z933,Z3726,Z933,Z933⟩,⟨Z1518,Z4106,Z1518,Z1518⟩,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1073 6),Z3875,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1622 128),(R u48 Z2386 48)⟩,⟨⟨(R Z606 u5 5),Z3357,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u57 Z1229 57),Z3956,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u44 Z1807 44),Z2626⟩,⟨⟨Z751,Z3563,Z751,Z751⟩,⟨Z1407,Z4030,Z1407,Z1407⟩,(R u70 Z1951 70),Z2729⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2849,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3776,Z972,Z972⟩,⟨Z1543,Z4134,Z1543,Z1543⟩,Z2278⟩,⟨⟨Z459,(R u122 Z3202 122),Z459,Z459⟩,⟨(R u7 Z1116 7),Z3902,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1661,(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨(R u6 Z638 6),Z3412,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1294 u58 58),Z3976,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1848,Z2656⟩,⟨⟨(R u1 Z804 1),Z3596,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1424,Z4048,Z1424,Z1424⟩,(R u71 Z1993 71),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z3639,Z873,Z873⟩,⟨(R (R Z1480 u89 89) u125 125),Z4072,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2049⟩,⟨⟨(R u71 Z309 71),Z2886,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3818,Z1004,Z1004⟩,⟨Z1570,Z4161,Z1570,Z1570⟩,(R u48 Z2330 48)⟩,⟨⟨(R u107 Z519 107),(R u128 Z3301 128),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1163,Z3926,Z1163,Z1163⟩,Z1730,Z2545⟩,⟨⟨Z682,Z3481,Z682,Z682⟩,⟨(R Z1373 u123 123),Z3998,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1890,Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2812,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3689,Z905,Z905⟩,⟨Z1500,Z4090,Z1500,Z1500⟩,(R u44 Z2130 44)⟩,⟨⟨(R u1 Z370 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z3854,Z1045,Z1045⟩,Z1590,Z2361⟩,⟨⟨(R Z577 u108 108),Z3325,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1200,Z3944,Z1200,Z1200⟩,Z1775,Z2586⟩,⟨⟨(R u71 Z723 71),Z3515,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,Z4016,Z1390,Z1390⟩,(R u6 Z1924 6),Z2700⟩⟩,⟨⟨⟨Z189,Z2835,Z189,Z189⟩,⟨Z942,Z3737,Z942,Z942⟩,⟨Z1529,Z4110,Z1529,Z1529⟩,(R u48 (R u44 Z2235 44) 48)⟩,⟨⟨Z428,Z3158,Z428,Z428⟩,⟨(R u70 Z1086 70),Z3879,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u128 Z1629 128),Z2398⟩,⟨⟨Z612,Z3376,Z612,Z612⟩,⟨(R u57 Z1235 57),Z3962,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u44 Z1819 44),(R Z2643 u113 113)⟩,⟨⟨Z760,Z3570,Z760,Z760⟩,⟨Z1411,Z4034,Z1411,Z1411⟩,(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2855,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z976,Z3783,Z976,Z976⟩,⟨Z1547,Z4138,Z1547,Z1547⟩,(R Z2297 u61 61)⟩,⟨⟨Z472,(R (R (R Z3233 u59 59) u61 61) u64 64),Z472,Z472⟩,⟨(R u7 Z1124 7),Z3906,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1687 u105 105) u113 113),(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨(R u6 Z647 6),Z3424,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u122 Z1314 122),Z3980,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1852,Z2660⟩,⟨⟨Z814,Z3606,Z814,Z814⟩,⟨Z1434,Z4052,Z1434,Z1434⟩,(R u71 Z2000 71),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2792,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3645,Z882,Z882⟩,⟨Z1485,Z4076,Z1485,Z1485⟩,(R u57 Z2070 57)⟩,⟨⟨(R u71 Z313 71),(R u128 Z2893 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3825,Z1019,Z1019⟩,⟨Z1575,Z4165,Z1575,Z1575⟩,Z2334⟩,⟨⟨(R u44 Z534 44),(R u128 (R Z3311 u112 112) 128),(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1174,Z3930,Z1174,Z1174⟩,Z1742,Z2554⟩,⟨⟨(R u7 Z694 7),Z3491,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1377,Z4004,Z1377,Z1377⟩,(R Z1901 u69 69),Z2686⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2817,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z3701,Z919,Z919⟩,⟨Z1509,Z4096,Z1509,Z1509⟩,(R u122 Z2160 122)⟩,⟨⟨(R u1 Z379 1),(R u122 (R u121 Z2978 121) 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z3861,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1608,(R Z2376 u112 112)⟩,⟨⟨Z583,Z3333,Z583,Z583⟩,⟨Z1210,Z3948,Z1210,Z1210⟩,(R u107 Z1783 107),Z2598⟩,⟨⟨(R u71 Z730 71),Z3522,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1394,Z4020,Z1394,Z1394⟩,(R u70 Z1938 70),Z2712⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2839,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z949,Z3759,Z949,Z949⟩,⟨Z1534,Z4116,Z1534,Z1534⟩,(R u44 Z2239 44)⟩,⟨⟨Z440,(R (R (R Z3181 u58 58) u61 61) u64 64),Z440,Z440⟩,⟨(R u70 Z1095 70),Z3883,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨Z619,Z3384,Z619,Z619⟩,⟨Z1272,Z3968,Z1272,Z1272⟩,Z1829,Z2648⟩,⟨⟨(R Z787 u112 112),Z3577,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1415,Z4039,Z1415,Z1415⟩,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2860,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z3789,Z981,Z981⟩,⟨Z1553,Z4149,Z1553,Z1553⟩,(R Z2301 u61 61)⟩,⟨⟨Z480,(R (R Z3237 u59 59) u61 61),Z480,Z480⟩,⟨(R u7 Z1130 7),Z3910,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1701,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3443,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1327,Z3984,Z1327,Z1327⟩,Z1863,Z2664⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3612,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1451 u61 61),Z4058,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2005,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2780,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,Z3617,Z856,Z856⟩,⟨Z1457,Z4063,Z1457,Z1457⟩,(R u48 Z2019 48)⟩,⟨⟨(R u7 Z296 7),Z2878,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z3805,Z992,Z992⟩,⟨Z1562,Z4154,Z1562,Z1562⟩,Z2317⟩,⟨⟨(R u107 Z504 107),(R (R Z3263 u123 123) u125 125),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1148 71),Z3915,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1716,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3458,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1347 u59 59),Z3989,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1875 u5 5),Z2674⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2805,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z3665,Z895,Z895⟩,⟨Z1491,Z4083,Z1491,Z1491⟩,(R Z2086 u43 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z2903 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3830,Z1032,Z1032⟩,Z1582,(R u48 Z2341 48)⟩,⟨⟨Z556,(R u128 (R Z3316 u112 112) 128),Z556,Z556⟩,⟨Z1186,Z3935,Z1186,Z1186⟩,Z1749,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3501,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1382,Z4009,Z1382,Z1382⟩,(R u6 Z1912 6),Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z928,Z3710,Z928,Z928⟩,⟨Z1514,Z4101,Z1514,Z1514⟩,(R u107 Z2214 107)⟩,⟨⟨(R u65 Z396 65),(R u122 Z2998 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z3868,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1613 u64 64),Z2382⟩,⟨⟨Z599,Z3351,Z599,Z599⟩,⟨(R u57 Z1223 57),Z3953,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1799,(R Z2618 u59 59)⟩,⟨⟨Z745,Z3547,Z745,Z745⟩,⟨Z1404,Z4027,Z1404,Z1404⟩,(R u70 Z1947 70),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2845,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z956,Z3773,Z956,Z956⟩,⟨Z1539,Z4121,Z1539,Z1539⟩,(R u44 (R Z2247 u43 43) 44)⟩,⟨⟨Z451,(R u128 (R u122 Z3196 122) 128),Z451,Z451⟩,⟨Z1105,Z3898,Z1105,Z1105⟩,(R u1 Z1655 1),(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R Z630 u69 69),Z3403,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1291 u58 58),Z3973,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1841,Z2653⟩,⟨⟨(R u1 Z798 1),Z3591,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1420,Z4045,Z1420,Z1420⟩,Z1979,Z2757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3632,Z866,Z866⟩,⟨(R (R Z1477 u89 89) u125 125),Z4068,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2034⟩,⟨⟨(R u71 Z302 71),(R Z2883 u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z3811,Z1001,Z1001⟩,⟨Z1566,Z4158,Z1566,Z1566⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z512,(R u128 Z3295 128),Z512,Z512⟩,⟨(R u71 Z1155 71),Z3921,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1722,Z2511⟩,⟨⟨(R u70 Z676 70),Z3473,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z3993,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1884,Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2809,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z3675,Z900,Z900⟩,⟨Z1496,Z4087,Z1496,Z1496⟩,Z2124⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3839,Z1039,Z1039⟩,Z1586,Z2346⟩,⟨⟨Z574,Z3320,Z574,Z574⟩,⟨Z1194,Z3940,Z1194,Z1194⟩,(R Z1770 u43 43),(R u122 Z2581 122)⟩,⟨⟨(R u71 Z717 71),Z3509,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1387,Z4013,Z1387,Z1387⟩,(R u6 Z1920 6),Z2697⟩⟩,⟨⟨⟨Z163,Z2832,Z163,Z163⟩,⟨Z935,Z3729,Z935,Z935⟩,⟨Z1519,Z4107,Z1519,Z1519⟩,(R (R (R u107 Z2221 107) u108 108) u123 123)⟩,⟨⟨Z421,(R u128 (R u122 Z3089 122) 128),Z421,Z421⟩,⟨(R u6 Z1074 6),Z3876,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u128 Z1623 128),(R u48 Z2390 48)⟩,⟨⟨Z607,Z3372,Z607,Z607⟩,⟨(R u57 Z1231 57),Z3957,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1812,Z2639⟩,⟨⟨(R u48 Z752 48),Z3564,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1408,Z4031,Z1408,Z1408⟩,Z1952,Z2730⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2850,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z973,Z3778,Z973,Z973⟩,⟨Z1544,Z4135,Z1544,Z1544⟩,Z2280⟩,⟨⟨Z460,Z3211,Z460,Z460⟩,⟨(R u7 Z1118 7),Z3903,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨(R u6 Z641 6),Z3413,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1295 u58 58),Z3977,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1849 u108 108),Z2657⟩,⟨⟨(R u1 Z806 1),Z3598,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1427,Z4049,Z1427,Z1427⟩,(R u71 Z1994 71),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2788,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,Z3641,Z875,Z875⟩,⟨Z1481,Z4073,Z1481,Z1481⟩,(R Z2059 u112 112)⟩,⟨⟨(R u71 Z310 71),(R u128 Z2887 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1009,Z3820,Z1009,Z1009⟩,⟨Z1571,Z4162,Z1571,Z1571⟩,(R u48 Z2331 48)⟩,⟨⟨Z521,(R u128 Z3303 128),Z521,Z521⟩,⟨Z1168,Z3927,Z1168,Z1168⟩,Z1731,Z2548⟩,⟨⟨Z686,Z3486,Z686,Z686⟩,⟨(R (R Z1374 u89 89) u123 123),Z4001,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1892,Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2813,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z907,Z3690,Z907,Z907⟩,⟨Z1502,Z4091,Z1502,Z1502⟩,(R u44 Z2132 44)⟩,⟨⟨(R u1 Z373 1),(R u122 (R u121 Z2975 121) 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z3858,Z1048,Z1048⟩,Z1592,Z2362⟩,⟨⟨(R Z578 u108 108),Z3327,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1202,Z3945,Z1202,Z1202⟩,(R u107 Z1777 107),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1391,Z4017,Z1391,Z1391⟩,(R u6 Z1925 6),Z2704⟩⟩,⟨⟨⟨Z190,Z2836,Z190,Z190⟩,⟨Z945,Z3739,Z945,Z945⟩,⟨Z1530,Z4111,Z1530,Z1530⟩,(R u48 (R u44 Z2236 44) 48)⟩,⟨⟨Z431,Z3178,Z431,Z431⟩,⟨(R u70 Z1089 70),Z3880,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u128 Z1633 128),(R u107 Z2419 107)⟩,⟨⟨Z613,Z3378,Z613,Z613⟩,⟨Z1237,Z3965,Z1237,Z1237⟩,Z1822,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z768,Z3572,Z768,Z768⟩,⟨Z1412,Z4035,Z1412,Z1412⟩,(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2856,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z977,Z3784,Z977,Z977⟩,⟨Z1549,Z4139,Z1549,Z1549⟩,Z2298⟩,⟨⟨Z473,(R (R (R Z3234 u59 59) u61 61) u64 64),Z473,Z473⟩,⟨(R u7 Z1126 7),Z3907,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1693,(R u48 Z2450 48)⟩,⟨⟨(R u6 Z648 6),Z3425,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u122 Z1315 122),Z3981,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1857,Z2661⟩,⟨⟨(R u65 Z821 65),Z3608,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1439,Z4054,Z1439,Z1439⟩,(R u71 Z2002 71),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3651,Z884,Z884⟩,⟨Z1486,Z4077,Z1486,Z1486⟩,(R u57 Z2072 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z2894 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3826,Z1022,Z1022⟩,⟨Z1576,Z4166,Z1576,Z1576⟩,Z2335⟩,⟨⟨(R u44 Z536 44),(R u128 Z3312 128),(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1176,Z3931,Z1176,Z1176⟩,Z1743,Z2560⟩,⟨⟨(R u7 Z695 7),Z3495,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1378,Z4005,Z1378,Z1378⟩,(R Z1902 u69 69),Z2687⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3703,Z921,Z921⟩,⟨Z1510,Z4097,Z1510,Z1510⟩,Z2161⟩,⟨⟨(R u1 Z383 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z3862,Z1057,Z1057⟩,(R Z1609 u64 64),(R Z2377 u112 112)⟩,⟨⟨Z584,Z3335,Z584,Z584⟩,⟨Z1212,Z3949,Z1212,Z1212⟩,Z1784,Z2601⟩,⟨⟨(R u71 Z732 71),Z3524,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1395,Z4021,Z1395,Z1395⟩,(R u70 Z1940 70),Z2713⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2840,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z950,Z3760,Z950,Z950⟩,⟨Z1535,Z4117,Z1535,Z1535⟩,(R u48 (R u44 Z2240 44) 48)⟩,⟨⟨Z442,(R (R Z3182 u61 61) u64 64),Z442,Z442⟩,⟨(R u70 Z1097 70),Z3884,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨Z622,Z3385,Z622,Z622⟩,⟨Z1274,Z3969,Z1274,Z1274⟩,Z1832,Z2649⟩,⟨⟨(R Z789 u112 112),Z3579,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1416,Z4041,Z1416,Z1416⟩,(R u7 Z1974 7),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2863,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z983,Z3792,Z983,Z983⟩,⟨Z1555,Z4150,Z1555,Z1555⟩,(R Z2302 u61 61)⟩,⟨⟨Z486,(R u128 Z3245 128),Z486,Z486⟩,⟨(R u71 Z1139 71),Z3911,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1705,(R u57 Z2493 57)⟩,⟨⟨Z656,Z3445,Z656,Z656⟩,⟨Z1333,Z3985,Z1333,Z1333⟩,Z1864,Z2665⟩,⟨⟨Z845,Z3613,Z845,Z845⟩,⟨(R Z1452 u61 61),Z4059,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2011,Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2781,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z3619,Z858,Z858⟩,⟨Z1462,Z4064,Z1462,Z1462⟩,(R u48 Z2022 48)⟩,⟨⟨(R u7 Z297 7),(R Z2880 u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3806,Z998,Z998⟩,⟨Z1563,Z4155,Z1563,Z1563⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z506,(R u128 Z3291 128),Z506,Z506⟩,⟨(R u71 Z1150 71),Z3916,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1717,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3469,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1348 u59 59),Z3990,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1880,Z2675⟩⟩,⟨⟨⟨Z35,Z2806,Z35,Z35⟩,⟨Z896,Z3668,Z896,Z896⟩,⟨Z1492,Z4084,Z1492,Z1492⟩,Z2117⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2908,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3833,Z1034,Z1034⟩,Z1583,(R u48 Z2342 48)⟩,⟨⟨Z558,Z3317,Z558,Z558⟩,⟨Z1187,Z3936,Z1187,Z1187⟩,Z1752,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3505,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1384,Z4010,Z1384,Z1384⟩,(R u6 Z1914 6),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z929,Z3713,Z929,Z929⟩,⟨Z1516,Z4102,Z1516,Z1516⟩,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3052,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z3873,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1617 128),(R u48 Z2384 48)⟩,⟨⟨(R Z601 u5 5),Z3352,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z3954,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1800,(R Z2619 u59 59)⟩,⟨⟨(R u48 Z746 48),Z3550,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1405,Z4028,Z1405,Z1405⟩,(R u70 Z1949 70),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2846,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z962,Z3774,Z962,Z962⟩,⟨Z1540,Z4122,Z1540,Z1540⟩,Z2276⟩,⟨⟨Z453,(R u128 (R u122 Z3197 122) 128),Z453,Z453⟩,⟨Z1110,Z3900,Z1110,Z1110⟩,(R u1 Z1658 1),(R u48 Z2437 48)⟩,⟨⟨Z633,Z3405,Z633,Z633⟩,⟨(R Z1292 u58 58),Z3974,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1846 u108 108),Z2654⟩,⟨⟨(R u1 Z800 1),Z3593,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1421,Z4046,Z1421,Z1421⟩,(R u71 Z1988 71),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2785,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3633,Z868,Z868⟩,⟨(R Z1478 u125 125),Z4070,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2038⟩,⟨⟨(R u71 Z303 71),(R Z2884 u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z3816,Z1002,Z1002⟩,⟨Z1567,Z4159,Z1567,Z1567⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u107 Z513 107),(R u128 Z3297 128),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1156 71),Z3922,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,Z2541⟩,⟨⟨(R u70 Z677 70),Z3477,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z3994,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1886,Z2679⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2810,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3677,Z902,Z902⟩,⟨Z1497,Z4088,Z1497,Z1497⟩,Z2126⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3840,Z1041,Z1041⟩,Z1587,Z2348⟩,⟨⟨(R Z575 u108 108),Z3321,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1196,Z3942,Z1196,Z1196⟩,Z1773,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z720 71),Z3510,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1388,Z4014,Z1388,Z1388⟩,(R u6 Z1921 6),Z2698⟩⟩,⟨⟨⟨Z187,Z2833,Z187,Z187⟩,⟨Z937,Z3733,Z937,Z937⟩,⟨Z1522,Z4108,Z1522,Z1522⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨Z424,(R u128 (R u122 Z3091 122) 128),Z424,Z424⟩,⟨(R u6 Z1076 6),Z3877,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u128 Z1626 128),(R u48 Z2392 48)⟩,⟨⟨Z609,Z3373,Z609,Z609⟩,⟨(R u57 Z1232 57),Z3958,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u44 Z1813 44),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u48 Z755 48),Z3566,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨Z1409,Z4032,Z1409,Z1409⟩,Z1958,Z2736⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2853,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z974,Z3780,Z974,Z974⟩,⟨Z1545,Z4136,Z1545,Z1545⟩,Z2281⟩,⟨⟨Z463,Z3231,Z463,Z463⟩,⟨(R u7 Z1120 7),Z3904,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),(R u48 Z2444 48)⟩,⟨⟨(R u6 Z642 6),Z3415,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1306,Z3978,Z1306,Z1306⟩,(R Z1850 u108 108),Z2658⟩,⟨⟨(R u1 Z808 1),Z3602,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1428,Z4050,Z1428,Z1428⟩,(R u71 Z1997 71),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2790,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z876,Z3642,Z876,Z876⟩,⟨Z1482,Z4074,Z1482,Z1482⟩,(R Z2061 u112 112)⟩,⟨⟨(R u71 Z311 71),Z2888,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3823,Z1013,Z1013⟩,⟨Z1572,Z4163,Z1572,Z1572⟩,(R u48 Z2332 48)⟩,⟨⟨Z527,(R u128 Z3305 128),Z527,Z527⟩,⟨Z1170,Z3928,Z1170,Z1170⟩,Z1733,Z2551⟩,⟨⟨(R u7 Z688 7),Z3488,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,Z4002,Z1375,Z1375⟩,Z1895,Z2683⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2814,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z913,Z3696,Z913,Z913⟩,⟨Z1505,Z4093,Z1505,Z1505⟩,Z2135⟩,⟨⟨(R u1 Z376 1),(R u122 (R u121 Z2976 121) 122),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z3859,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1595,Z2363⟩,⟨⟨(R Z579 u108 108),Z3328,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1204,Z3946,Z1204,Z1204⟩,Z1778,Z2594⟩,⟨⟨(R u71 Z727 71),Z3519,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1392,Z4018,Z1392,Z1392⟩,Z1926,Z2706⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2837,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z3756,Z947,Z947⟩,⟨Z1532,Z4112,Z1532,Z1532⟩,(R u44 Z2237 44)⟩,⟨⟨Z433,(R (R (R Z3179 u58 58) u61 61) u64 64),Z433,Z433⟩,⟨(R u70 Z1091 70),Z3881,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1634,(R u107 Z2420 107)⟩,⟨⟨Z616,Z3380,Z616,Z616⟩,⟨Z1269,Z3966,Z1269,Z1269⟩,Z1826,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z771,Z3574,Z771,Z771⟩,⟨Z1413,Z4036,Z1413,Z1413⟩,(R u7 Z1968 7),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2857,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3786,Z978,Z978⟩,⟨Z1550,Z4147,Z1550,Z1550⟩,(R Z2299 u61 61)⟩,⟨⟨Z474,(R (R Z3235 u61 61) u64 64),Z474,Z474⟩,⟨(R u7 Z1127 7),Z3908,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨(R u6 Z650 6),Z3427,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1316 u89 89),Z3982,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1858,Z2662⟩,⟨⟨(R u65 Z824 65),Z3610,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1440,Z4056,Z1440,Z1440⟩,(R u71 Z2003 71),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3658,Z889,Z889⟩,⟨Z1487,Z4078,Z1487,Z1487⟩,(R u57 Z2074 57)⟩,⟨⟨Z315,(R u128 Z2896 128),Z315,Z315⟩,⟨(R Z1025 u5 5),Z3827,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1578,Z4167,Z1578,Z1578⟩,Z2337⟩,⟨⟨(R u44 Z543 44),(R u128 (R Z3313 u112 112) 128),(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1178,Z3932,Z1178,Z1178⟩,Z1744,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3496,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1379,Z4006,Z1379,Z1379⟩,(R Z1904 u69 69),Z2689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2819,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z924,Z3706,Z924,Z924⟩,⟨Z1511,Z4098,Z1511,Z1511⟩,(R u122 Z2162 122)⟩,⟨⟨(R u1 Z385 1),(R u122 (R u121 Z2980 121) 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),Z3863,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1610 u64 64),(R Z2378 u112 112)⟩,⟨⟨Z586,Z3337,Z586,Z586⟩,⟨Z1213,Z3950,Z1213,Z1213⟩,(R u107 Z1786 107),Z2607⟩,⟨⟨Z735,Z3525,Z735,Z735⟩,⟨Z1400,Z4023,Z1400,Z1400⟩,(R u70 Z1941 70),Z2719⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2841,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3762,Z951,Z951⟩,⟨Z1536,Z4118,Z1536,Z1536⟩,(R u48 (R u44 Z2241 44) 48)⟩,⟨⟨Z443,(R (R Z3183 u58 58) u61 61),Z443,Z443⟩,⟨(R u70 Z1100 70),Z3885,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1649 1),(R u107 Z2425 107)⟩,⟨⟨Z625,Z3386,Z625,Z625⟩,⟨Z1275,Z3970,Z1275,Z1275⟩,Z1835,Z2650⟩,⟨⟨(R Z790 u112 112),Z3581,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1417,Z4042,Z1417,Z1417⟩,(R u7 Z1976 7),Z2753⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2865,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3795,Z984,Z984⟩,⟨Z1558,Z4151,Z1558,Z1558⟩,Z2304⟩,⟨⟨(R Z496 u43 43),(R u128 Z3246 128),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1142 71),Z3912,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1707,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3446,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1344 u59 59),Z3986,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1866,Z2666⟩,⟨⟨Z847,Z3614,Z847,Z847⟩,⟨(R Z1453 u61 61),Z4060,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u48 Z2013 48),Z2776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2782,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z860,Z3620,Z860,Z860⟩,⟨Z1468,Z4065,Z1468,Z1468⟩,(R u48 Z2025 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2881 u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3809,Z999,Z999⟩,⟨Z1564,Z4156,Z1564,Z1564⟩,(R Z2324 u105 105)⟩,⟨⟨(R u107 Z507 107),(R u128 Z3292 128),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1152 71),Z3917,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1720,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3470,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1354,Z3991,Z1354,Z1354⟩,Z1881,Z2676⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2807,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3670,Z897,Z897⟩,⟨Z1493,Z4085,Z1493,Z1493⟩,(R u44 Z2119 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z3835,Z1035,Z1035⟩,Z1584,(R u48 Z2343 48)⟩,⟨⟨Z559,Z3318,Z559,Z559⟩,⟨Z1189,Z3937,Z1189,Z1189⟩,Z1758,(R u122 Z2578 122)⟩,⟨⟨(R u7 Z706 7),Z3506,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1385,Z4011,Z1385,Z1385⟩,(R u6 Z1915 6),Z2694⟩⟩,⟨⟨⟨Z141,Z2829,Z141,Z141⟩,⟨Z931,Z3725,Z931,Z931⟩,⟨Z1517,Z4104,Z1517,Z1517⟩,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123)⟩,⟨⟨(R u65 Z405 65),(R u44 Z3072 44),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z3874,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1620 128),(R u48 Z2385 48)⟩,⟨⟨(R Z602 u5 5),Z3353,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),Z3955,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u44 Z1801 44),(R Z2620 u59 59)⟩,⟨⟨(R u48 Z749 48),Z3555,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1406,Z4029,Z1406,Z1406⟩,(R u70 Z1950 70),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2847,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z966,Z3775,Z966,Z966⟩,⟨Z1541,Z4133,Z1541,Z1541⟩,Z2277⟩,⟨⟨Z454,(R u128 Z3198 128),Z454,Z454⟩,⟨(R u7 Z1113 7),Z3901,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1659 1),(R u48 Z2439 48)⟩,⟨⟨(R u6 Z635 6),Z3410,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1293 u58 58),Z3975,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1847 u108 108),Z2655⟩,⟨⟨(R u1 Z802 1),Z3594,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1423,Z4047,Z1423,Z1423⟩,(R u71 Z1991 71),Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3635,Z872,Z872⟩,⟨(R (R Z1479 u89 89) u125 125),Z4071,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2043⟩,⟨⟨(R u71 Z308 71),(R Z2885 u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z3817,Z1003,Z1003⟩,⟨Z1569,Z4160,Z1569,Z1569⟩,Z2329⟩,⟨⟨(R u107 Z516 107),(R u128 Z3299 128),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1158,Z3925,Z1158,Z1158⟩,Z1725,Z2542⟩,⟨⟨(R u70 Z679 70),Z3479,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z3997,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1889,Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2811,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z903,Z3686,Z903,Z903⟩,⟨Z1499,Z4089,Z1499,Z1499⟩,(R u44 Z2128 44)⟩,⟨⟨Z368,(R u122 (R u121 Z2973 121) 122),Z368,Z368⟩,⟨Z1043,Z3841,Z1043,Z1043⟩,Z1589,Z2360⟩,⟨⟨(R Z576 u108 108),Z3323,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1198,Z3943,Z1198,Z1198⟩,(R u107 Z1774 107),Z2583⟩,⟨⟨(R u71 Z721 71),Z3512,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1389,Z4015,Z1389,Z1389⟩,(R u6 Z1923 6),Z2699⟩⟩,⟨⟨⟨Z188,Z2834,Z188,Z188⟩,⟨Z939,Z3735,Z939,Z939⟩,⟨Z1523,Z4109,Z1523,Z1523⟩,(R u48 (R u44 Z2234 44) 48)⟩,⟨⟨Z427,(R u128 Z3096 128),Z427,Z427⟩,⟨(R u6 Z1077 6),Z3878,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u128 Z1628 128),Z2396⟩,⟨⟨Z610,Z3375,Z610,Z610⟩,⟨(R u57 Z1234 57),Z3961,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u44 Z1814 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u48 Z758 48),Z3568,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1410,Z4033,Z1410,Z1410⟩,(R u7 Z1962 7),Z2742⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2854,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z975,Z3782,Z975,Z975⟩,⟨Z1546,Z4137,Z1546,Z1546⟩,Z2283⟩,⟨⟨Z468,(R (R (R Z3232 u59 59) u61 61) u64 64),Z468,Z468⟩,⟨(R u7 Z1122 7),Z3905,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨(R u6 Z644 6),Z3417,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u122 Z1308 122),Z3979,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R Z1851 u108 108),Z2659⟩,⟨⟨(R u1 Z811 1),Z3603,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1429,Z4051,Z1429,Z1429⟩,(R u71 Z1999 71),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2791,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3644,Z880,Z880⟩,⟨Z1484,Z4075,Z1484,Z1484⟩,(R Z2062 u112 112)⟩,⟨⟨(R u71 Z312 71),(R u128 Z2890 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1017,Z3824,Z1017,Z1017⟩,⟨Z1573,Z4164,Z1573,Z1573⟩,(R u48 Z2333 48)⟩,⟨⟨Z528,(R u128 Z3308 128),Z528,Z528⟩,⟨Z1172,Z3929,Z1172,Z1172⟩,Z1741,Z2553⟩,⟨⟨(R u7 Z691 7),Z3489,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1376,Z4003,Z1376,Z1376⟩,(R Z1900 u69 69),Z2685⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2815,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,Z3697,Z916,Z916⟩,⟨Z1508,Z4095,Z1508,Z1508⟩,(R Z2142 u58 58)⟩,⟨⟨(R u1 Z377 1),(R u122 (R u121 Z2977 121) 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z3860,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1601,Z2365⟩,⟨⟨Z580,Z3331,Z580,Z580⟩,⟨Z1207,Z3947,Z1207,Z1207⟩,(R u107 Z1780 107),Z2595⟩,⟨⟨(R u71 Z729 71),Z3521,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1393,Z4019,Z1393,Z1393⟩,(R u70 Z1935 70),Z2707⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2838,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z948,Z3758,Z948,Z948⟩,⟨Z1533,Z4114,Z1533,Z1533⟩,(R u44 Z2238 44)⟩,⟨⟨Z437,(R (R (R Z3180 u58 58) u61 61) u64 64),Z437,Z437⟩,⟨(R u70 Z1093 70),Z3882,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1640,(R u107 Z2421 107)⟩,⟨⟨Z618,Z3382,Z618,Z618⟩,⟨Z1271,Z3967,Z1271,Z1271⟩,Z1828,Z2647⟩,⟨⟨Z777,Z3575,Z777,Z777⟩,⟨Z1414,Z4037,Z1414,Z1414⟩,(R u7 Z1971 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2859,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3787,Z979,Z979⟩,⟨Z1552,Z4148,Z1552,Z1552⟩,(R Z2300 u61 61)⟩,⟨⟨Z477,(R (R Z3236 u59 59) u64 64),Z477,Z477⟩,⟨(R u7 Z1129 7),Z3909,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1699,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3441,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1322,Z3983,Z1322,Z1322⟩,Z1860,Z2663⟩,⟨⟨(R u65 Z830 65),Z3611,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1450 u61 61),Z4057,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u71 Z2004 71),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3661,Z892,Z892⟩,⟨Z1488,Z4079,Z1488,Z1488⟩,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z2899 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3828,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1579,Z2339⟩,⟨⟨Z554,(R u128 (R Z3314 u112 112) 128),Z554,Z554⟩,⟨Z1181,Z3933,Z1181,Z1181⟩,Z1745,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3498,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1380,Z4007,Z1380,Z1380⟩,Z1905,Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2820,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z3707,Z925,Z925⟩,⟨Z1512,Z4099,Z1512,Z1512⟩,(R u122 Z2163 122)⟩,⟨⟨(R u1 Z386 1),(R u122 (R u121 Z2981 121) 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z3864,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1611 u64 64),(R Z2379 u112 112)⟩,⟨⟨Z590,Z3339,Z590,Z590⟩,⟨Z1214,Z3951,Z1214,Z1214⟩,(R u107 Z1789 107),(R Z2615 u59 59)⟩,⟨⟨Z739,Z3545,Z739,Z739⟩,⟨Z1402,Z4025,Z1402,Z1402⟩,(R u70 Z1944 70),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2843,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z3763,Z952,Z952⟩,⟨Z1537,Z4119,Z1537,Z1537⟩,(R u48 (R u44 Z2242 44) 48)⟩,⟨⟨Z448,(R (R Z3184 u58 58) u64 64),Z448,Z448⟩,⟨(R u70 Z1102 70),Z3886,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1650 1),(R u107 Z2427 107)⟩,⟨⟨(R Z627 u69 69),Z3388,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1277,Z3971,Z1277,Z1277⟩,Z1837,Z2651⟩,⟨⟨Z792,Z3582,Z792,Z792⟩,⟨Z1418,Z4043,Z1418,Z1418⟩,(R u7 Z1977 7),Z2754⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2869,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z986,Z3801,Z986,Z986⟩,⟨Z1560,Z4152,Z1560,Z1560⟩,Z2306⟩,⟨⟨Z501,(R u128 Z3247 128),Z501,Z501⟩,⟨(R u71 Z1144 71),Z3913,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1710,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3452,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1345 u59 59),Z3987,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1869,Z2667⟩,⟨⟨Z849,Z3615,Z849,Z849⟩,⟨(R Z1454 u61 61),Z4061,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2014,Z2777⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476860 ok2476860)
