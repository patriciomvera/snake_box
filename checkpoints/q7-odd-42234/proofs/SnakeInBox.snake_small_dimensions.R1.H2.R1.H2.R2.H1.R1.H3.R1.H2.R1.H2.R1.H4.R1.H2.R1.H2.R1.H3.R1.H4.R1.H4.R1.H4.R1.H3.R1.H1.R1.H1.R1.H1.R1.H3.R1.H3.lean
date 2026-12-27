import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 206716307046456) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 3408255) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311901) (lf 136354743648356) (lf 68723839311901) (lf 68723839311901)) (lf 1794139)) (node (node (lf 385055) (lf 3260675) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 14228185172) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779568176) (lf 123710025195727)) (node (node (lf 47832447049751) (lf 3178801) (lf 47832447049751) (lf 47832447049751)) (node (lf 91880723694654925561987088) (lf 10201251864) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630687948871) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 3391835) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023607) (lf 131953878499386) (lf 66524816023607) (lf 66524816023607)) (lf 62128917192783) (lf 8389533741))) (node (node (node (lf 1597603) (lf 1794235) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 12214902838) (lf 1368103) (lf 1368103)) (node (lf 139101174472877) (lf 139654620758136) (lf 139101174472877) (lf 139101174472877)) (lf 53332555817045)) (node (node (lf 270353) (lf 3260685) (lf 270353) (lf 270353)) (node (lf 1053944578930204834) (lf 16644104312) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115557105825) (lf 141302345490653)) (node (node (lf 3825410069) (lf 3359035) (lf 3825410069) (lf 3825410069)) (node (lf 3691421747) (lf 11274993704) (lf 3691421747) (lf 3691421747)) (lf 12175328513094859710530) (lf 62129454227497)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974313) (lf 14227767368) (lf 101717107974313) (lf 101717107974313)) (lf 5839151123) (lf 61030076833839))) (node (node (node (lf 1122439) (lf 1720444884026638398) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 15301910628) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956087) (lf 105181121531399715324264476)) (node (node (lf 82814444134824463330082835) (lf 3227927) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 12886089792) (lf 12684992677) (lf 12684992677)) (lf 5033746499) (lf 7181492323)) (node (node (lf 10404224882845128286226) (lf 3457347) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 119858847760436) (lf 103916265447589) (lf 103916265447589)) (lf 663629) (lf 136904835899561)) (node (node (lf 87046200935750735069642768) (lf 3309935) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136902151184553) (lf 128657088397396) (lf 136902151184553) (lf 136902151184553)) (lf 120960574849172) (lf 131407411994799))) (node (node (node (lf 630829) (lf 141304224751809) (lf 630829) (lf 630829)) (node (lf 89462576903014139050622984) (lf 1187975) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691372703) (lf 9298167940976811278492)) (node (node (lf 117108525670547) (lf 3309861) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 15704662122) (lf 16040468655) (lf 16040468655)) (lf 117111747289283) (lf 1892455)) (node (node (lf 4093911069) (lf 3211601) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091751) (lf 125356540198966) (lf 105015777091751) (lf 105015777091751)) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 3422871587) (lf 3424633) (lf 3422871587) (lf 3422871587)) (node (lf 11584834533905444192282) (lf 126458467762266) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 8120885321) (lf 141303419363505)))) (node (node (node (node (lf 286739) (lf 17181909176) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 57349) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187765) (lf 131956831289446) (lf 106115557187765) (lf 106115557187765)) (lf 52232909905947)) (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 14630838362) (lf 32438613270563) (lf 32438613270563)) (lf 11806208974138999439392) (lf 140202833862815)) (node (node (lf 100615582834835) (lf 3391797) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 126454038577176) (lf 132503030849709) (lf 132503030849709)) (lf 126457193447558) (lf 62129454243941)) (node (node (lf 4228128799) (lf 3178845) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542185) (lf 12885491776) (lf 35737953542185) (lf 35737953542185)) (lf 101553901283135817486237712) (lf 13429788193594112835628))) (node (node (node (lf 172037) (lf 208915598639164) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 12885991488) (lf 56628003282983) (lf 56628003282983)) (lf 7084401006900703232156) (lf 68725718605909)) (node (node (lf 1319057) (lf 3211535) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 17046757502) (lf 3020251173) (lf 3020251173)) (lf 141300197695649) (lf 123709890896033)) (node (node (lf 101715094462613) (lf 3522875) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959873587) (lf 126455112319016) (lf 3959873587) (lf 3959873587)) (lf 129206509478091) (lf 66528037642313)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 15301640264) (lf 106115288719513) (lf 106115288719513)) (lf 1744981) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 17114718399) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 15704563818) (lf 127005875364007) (lf 127005875364007)) (lf 34638576148511) (lf 123709890977949)) (node (node (lf 84672462880915) (lf 3195163) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719399) (lf 14228267092) (lf 3288719399) (lf 3288719399)) (lf 13356277955) (lf 7181459491)) (node (node (lf 120407060603027) (lf 3342663) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442524820) (lf 128654940913716) (lf 103366442524820) (lf 103366442524820)) (lf 14832738507) (lf 1117024664621465768)) (node (node (lf 123708011454623) (lf 3441009) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405433594024) (lf 139652204838996) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6376054807) (lf 9372026984762366017710))) (node (node (node (lf 1679505) (lf 141303956250849) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582280) (lf 11275395112) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309487) (lf 53332690034775)) (node (node (lf 117110136316053) (lf 3309863) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 16644186232) (lf 12819226791) (lf 12819226791)) (lf 954875284410613892) (lf 56631493189671)) (node (node (lf 6241624093) (lf 3424597) (lf 6241624093) (lf 6241624093)) (node (lf 104465954168998) (lf 136351656640566) (lf 104465954168998) (lf 104465954168998)) (lf 14027448519) (lf 8389533803)) (node (node (lf 11208532131) (lf 3539321) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026805) (lf 138553095848026) (lf 35738222026805) (lf 35738222026805)) (lf 8120967253) (lf 132506789224625)))) (node (node (node (node (lf 1204357) (lf 2072811) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 1089553) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665325) (lf 131957099724906) (lf 103916399665325) (lf 103916399665325)) (lf 12765561280206010400794)) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 15301927012) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744829) (lf 1843297)) (node (node (lf 819742003734659206) (lf 3522869) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751766697) (lf 138548666662936) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453641) (lf 66528037642343)) (node (node (lf 6375596059) (lf 3318163) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119913) (lf 123158187999296) (lf 66524279119913) (lf 66524279119913)) (lf 1080978823360118928) (lf 69826572574827))) (node (node (node (lf 1220741) (lf 140754468700348) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 14228168788) (lf 56628540203047) (lf 56628540203047)) (lf 9298010295745849426076) (lf 53332555767885)) (node (node (lf 1543675923) (lf 3326223) (lf 1543675923) (lf 1543675923)) (node (lf 401453) (lf 11275477032) (lf 401453) (lf 401453)) (lf 9445602264933595545760) (lf 1153045214564941984)) (node (node (lf 828746454143238280) (lf 3350935) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959840787) (lf 138549740404776) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 132506789404901)) (node (node (lf 1318945) (lf 3457383) (lf 1318945) (lf 1318945)) (node (lf 136901614297241) (lf 16643981384) (lf 136901614297241) (lf 136901614297241)) (lf 46734814781461) (lf 132507192090831))) (node (node (node (lf 756683911430455428) (lf 141304358969585) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322024707295297670) (lf 16644087928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672815) (lf 123709890928845)) (node (node (lf 29139004497941) (lf 3522847) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 14630920282) (lf 4228243499) (lf 4228243499)) (lf 1613893) (lf 6778806309)) (node (node (lf 981871590655615122) (lf 3457353) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (lf 990906280989769924) (lf 7449960523)) (node (node (lf 7084274890716363292816) (lf 3359091) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1531963) (lf 15435874390) (lf 1531963) (lf 1531963)) (lf 12617996332616565440534) (lf 7584211049))) (node (node (node (lf 1679517) (lf 9482770506747171700928) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 12214919222) (lf 101716705222823) (lf 101716705222823)) (lf 140200551833759) (lf 69825498701855)) (node (node (lf 7822230220957683957892) (lf 3457321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 17046839422) (lf 1450033) (lf 1450033)) (lf 1026937276964839556) (lf 13208364209916567142438)) (node (node (lf 12684861595) (lf 3473751) (lf 12684861595) (lf 12684861595)) (node (lf 104465886920854) (lf 12482838586) (lf 104465886920854) (lf 104465886920854)) (lf 14966972619) (lf 7181475917)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (node (lf 33539064504365) (lf 128657893703776) (lf 33539064504365) (lf 33539064504365)) (lf 8120868889) (lf 1153054011731607728)))) (node (node (node (node (lf 1335431) (lf 2089179) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 11275378728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100906021021) (lf 136355548954736) (lf 139100906021021) (lf 139100906021021)) (lf 14967070875)) (node (node (lf 1695919) (lf 3227913) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 15704580202) (lf 129205167022243) (lf 129205167022243)) (lf 106115691323553) (lf 6510321745)) (node (node (lf 2214797335) (lf 3473719) (lf 2214797335) (lf 2214797335)) (node (lf 7084346957107568115856) (lf 102265856147496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 66527500754985)) (node (node (lf 86441664369572614550798358) (lf 3162467) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023577) (lf 131954281152576) (lf 66524816023577) (lf 66524816023577)) (lf 5704933443) (lf 69826572574799))) (node (node (node (lf 73735) (lf 210015244632126) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 14630821978) (lf 100616656707747) (lf 100616656707747)) (lf 35738356244511) (lf 68725987057693)) (node (node (lf 1812127763) (lf 3195157) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 12215001142) (lf 11611234469) (lf 11611234469)) (lf 1597507) (lf 6913040483)) (node (node (lf 32437673631771) (lf 3473729) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782356) (lf 105565196386356) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 132506789404841)) (node (node (lf 35736342732825) (lf 3195245) (lf 35736342732825) (lf 35736342732825)) (node (lf 101716973658265) (lf 119860995244116) (lf 101716973658265) (lf 101716973658265)) (lf 121510330671253) (lf 132507192058031))) (node (node (node (lf 368645) (lf 141304358904001) (lf 368645) (lf 368645)) (node (lf 31339370061863) (lf 17046741118) (lf 31339370061863) (lf 31339370061863)) (lf 106115691405487) (lf 139103322218653)) (node (node (lf 83418980732527781374738436) (lf 3359011) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 15302008932) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 15571132580)) (node (node (lf 1946378261) (lf 3342667) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947542) (lf 116560447045686) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6376005711) (lf 7181262891)) (node (node (lf 2617548835) (lf 3539315) (lf 2617548835) (lf 2617548835)) (node (lf 11584834534455804051498) (lf 16912449622) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5839167513) (lf 7584161873))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 12886007872) (lf 128105521225897) (lf 128105521225897)) (lf 9371806279240076607646) (lf 69825364451359)) (node (node (lf 30238650343447) (lf 3195179) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416605737) (lf 102264782405656) (lf 35737416605737) (lf 35737416605737)) (lf 47834058006599) (lf 128108608413863)) (node (node (lf 14832378013) (lf 3277145) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813337) (lf 123157785346106) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 8389533797)) (node (node (lf 55528894275619) (lf 3506557) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723570860061) (lf 139653010145376) (lf 68723570860061) (lf 68723570860061)) (lf 8120770585) (lf 811059))))) (node (node (node (node (node (lf 155655) (lf 141303956185273) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 3441023) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 138553766936676) (lf 68723570810925) (lf 68723570810925)) (lf 52233044189211)) (node (node (lf 647199) (lf 3293443) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 704519) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238779568160) (lf 140202833862875)) (node (node (lf 84022336846697872777953286) (lf 3211569) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494582086001678942224) (lf 119856968712216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 98531217785703672605851654) (lf 127558852591782)) (node (node (lf 1302559) (lf 3440987) (lf 1302559) (lf 1302559)) (node (lf 31339772715033) (lf 136351925076026) (lf 31339772715033) (lf 31339772715033)) (lf 62128917192781) (lf 8389435469))) (node (node (node (lf 873787397950718084) (lf 1144052859522465978) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 12482723845) (lf 30239321546787) (lf 30239321546787)) (node (lf 139101174472861) (lf 139654889193596) (lf 139101174472861) (lf 139101174472861)) (lf 68725987057755)) (node (node (lf 401425) (lf 3293453) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 16912449543) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728433) (lf 123710025113761)) (node (node (lf 84626873552489231146975240) (lf 3391803) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959857203) (lf 119858042454056) (lf 3959857203) (lf 3959857203)) (lf 12175328519692063703115) (lf 66527500738633)) (node (node (lf 10671579287) (lf 3391845) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974297) (lf 704584) (lf 101717107974297) (lf 101717107974297)) (lf 6107586627) (lf 69826438324303))) (node (node (node (lf 1237127) (lf 17249067231) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 15435874309) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956079) (lf 123709890978005)) (node (node (lf 10134659219) (lf 3277079) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580123812) (lf 589841) (lf 846773498580123812) (lf 846773498580123812)) (lf 6644359235) (lf 6913024067)) (node (node (lf 10404368998033204142098) (lf 3195205) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (lf 630853) (lf 136905372803241)) (node (node (lf 123705863954589) (lf 3342703) (lf 123705863954589) (lf 123705863954589)) (node (lf 136902151184537) (lf 131955623329876) (lf 136902151184537) (lf 136902151184537)) (lf 120960574849172) (lf 140203773452495))) (node (node (node (lf 9887797121271134814212) (lf 141304224686305) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582308) (lf 10200743943) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117047) (lf 9298154428528259072156)) (node (node (lf 117110136283283) (lf 3162407) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 16107044881) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 61029942616163)) (node (node (lf 6241394717) (lf 3342673) (lf 6241394717) (lf 6241394717)) (node (lf 105015777091735) (lf 126456051843126) (lf 105015777091735) (lf 105015777091735)) (lf 7449862223) (lf 16040943819)) (node (node (lf 6644097059) (lf 3449251) (lf 6644097059) (lf 6644097059)) (node (lf 12685107371) (lf 128657491050586) (lf 12685107371) (lf 12685107371)) (lf 5839069209) (lf 132507191877809)))) (node (node (node (node (lf 548883) (lf 16712007864) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 1105925) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187757) (lf 136354877866086) (lf 106115557187757) (lf 106115557187757)) (lf 12765570287955625001034)) (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 15033171975) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 1008928926708908190)) (node (node (lf 100615985504407) (lf 3424565) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783081) (lf 128653061865496) (lf 106114751783081) (lf 106114751783081)) (lf 126457663250566) (lf 66527500755045)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542169) (lf 116561118134336) (lf 35737953542169) (lf 35737953542169)) (lf 132506252353743) (lf 13429788193593710182444))) (node (node (node (lf 303109) (lf 17249050845) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 589829) (lf 56628540153895) (lf 56628540153895)) (lf 9298023808194401697964) (lf 51133398294557)) (node (node (lf 1450129) (lf 3244303) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 10200743953) (lf 4094009387) (lf 4094009387)) (lf 141300197630113) (lf 141302345474209)) (node (node (lf 101715631349909) (lf 3277117) (lf 101715631349909) (lf 101715631349909)) (node (lf 3691405347) (lf 128654135607336) (lf 3691405347) (lf 3691405347)) (lf 120410282221763) (lf 66528037642281)) (node (node (lf 14966579351) (lf 3359079) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184567) (lf 15435874376) (lf 136902151184567) (lf 136902151184567)) (lf 6241820755) (lf 110620845065368920025317422))) (node (node (node (lf 79791760533807327459983364) (lf 140203773386943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 16107044869) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705591) (lf 121510733455565)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 704529) (lf 4228259887) (lf 4228259887)) (lf 13624713411) (lf 106993846205060452603936802)) (node (node (lf 102815008776339) (lf 3375433) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167217803412) (lf 131953475846196) (lf 101167217803412) (lf 101167217803412)) (lf 14027432133) (lf 1117024664621449384)) (node (node (lf 123705863938201) (lf 3457393) (lf 123705863938201) (lf 123705863938201)) (node (lf 9150418326558640242840) (lf 14630469718) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 5839052823) (lf 9372026984762365821102))) (node (node (node (lf 1286277) (lf 141303956250817) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678565896) (lf 12080021511) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015911309471) (lf 69825498701915)) (node (node (lf 117110136348821) (lf 3375401) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 16912449553) (lf 16040452263) (lf 16040452263)) (lf 1026932878448541828) (lf 13208364209916567371846)) (node (node (lf 85837127663781805736280084) (lf 3359063) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465954168982) (lf 138550679928886) (lf 104465954168982) (lf 104465954168982)) (lf 14966989007) (lf 7584178253)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (node (lf 35738222026797) (lf 139652607492186) (lf 35738222026797) (lf 35738222026797)) (lf 6510256153) (lf 1153054011731804368)))) (node (node (node (node (lf 1335429) (lf 2072795) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 10200743941) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665309) (lf 136355146301546) (lf 103916399665309) (lf 103916399665309)) (lf 12765570287405265141786)) (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 15435874311) (lf 96218878664867) (lf 96218878664867)) (lf 106115691389105) (lf 6510338141)) (node (node (lf 1253401) (lf 3359031) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 139648178307096) (lf 132503030833321) (lf 132503030833321)) (lf 4899512329) (lf 62129454243913)) (node (node (lf 4228112407) (lf 3342687) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119897) (lf 125357211287616) (lf 66524279119897) (lf 66524279119897)) (lf 1080987069898653840) (lf 69826572574823))) (node (node (node (lf 1351813) (lf 2089087) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 704517) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9298023808193998979228) (lf 68725987057749)) (node (node (lf 1812111379) (lf 3424531) (lf 1812111379) (lf 1812111379)) (node (lf 368677) (lf 12080021521) (lf 368677) (lf 368677)) (lf 9445602264933595480224) (lf 9445746397716005126304)) (node (node (lf 828750302635278472) (lf 3375425) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1482805) (lf 139649252048936) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 136904835916005)) (node (node (lf 35736342749213) (lf 3506535) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288703145) (lf 16912449608) (lf 106115288703145) (lf 106115288703145)) (lf 6241820741) (lf 132507192090799))) (node (node (node (lf 237585) (lf 141304358969569) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 16912449541) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 139103322218709)) (node (node (lf 46732801155093) (lf 3178785) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 15033171985) (lf 7449468971) (lf 7449468971)) (lf 55530236715075) (lf 13134550210374361710628)) (node (node (lf 981886983952629915) (lf 3490121) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 31339772698647) (lf 102266795671606) (lf 31339772698647) (lf 31339772698647)) (lf 1695823) (lf 7449960491)) (node (node (lf 8264866511433774596240) (lf 3391859) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638710399019) (lf 15704342614) (lf 34638710399019) (lf 34638710399019)) (lf 6510272597) (lf 7584211025))) (node (node (node (lf 1679533) (lf 9482770506747171569856) (lf 1679533) (lf 1679533)) (node (lf 128104984289447) (lf 12482723847) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588751548590) (lf 69825364451415)) (node (node (lf 1237015) (lf 3506473) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 92369177608216) (lf 35737416622121) (lf 35737416622121)) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 14832345243) (lf 3490135) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 7181475885)) (node (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (node (lf 33539064504349) (lf 131956428636256) (lf 33539064504349) (lf 33539064504349)) (lf 8120967241) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597575) (lf 2089147) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 12080021509) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557138605) (lf 138554572243056) (lf 106115557138605) (lf 106115557138605)) (lf 14698504347)) (node (node (lf 927837191354318982) (lf 3178765) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 16107044871) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744801) (lf 6510321697)) (node (node (lf 18143619751945) (lf 3522871) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855234388183685070992) (lf 105564391079976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 50033081278531) (lf 57731273269289)) (node (node (lf 10805829787) (lf 3195235) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 136352327729216) (lf 66524279021593) (lf 66524279021593)) (lf 5704933395) (lf 69826572574767))) (node (node (node (lf 188423) (lf 210015244501054) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 15033171973) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956091) (lf 68725718556749)) (node (node (lf 5570224147) (lf 3227925) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 12482723857) (lf 12684992683) (lf 12684992683)) (lf 4765294659) (lf 7181475939)) (node (node (lf 50031738724379) (lf 3522881) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363446580124630417428) (lf 12080185396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755211) (lf 136904835915945)) (node (node (lf 53330676293661) (lf 3309933) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614280873) (lf 123159530176596) (lf 136901614280873) (lf 136901614280873)) (lf 14765695172) (lf 140203907735759))) (node (node (node (lf 630789) (lf 141304358772929) (lf 630789) (lf 630789)) (node (lf 31339370061861) (lf 139271) (lf 31339370061861) (lf 31339370061861)) (lf 106115691405471) (lf 139103053717709)) (node (node (lf 99516071190675) (lf 3457315) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 15435874321) (lf 11879702699) (lf 11879702699)) (lf 97926090784102505085681668) (lf 127558718357668)) (node (node (lf 4093878299) (lf 3359055) (lf 4093878299) (lf 4093878299)) (node (lf 11437233557518980268054) (lf 12214517814) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449747535) (lf 61030076801099)) (node (node (lf 2885984291) (lf 3252619) (lf 2885984291) (lf 2885984291)) (node (lf 11584834534455804051482) (lf 17046683734) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6510272585) (lf 7583965233))) (node (node (node (lf 647185) (lf 3195139) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 589831) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 69825364418639)) (node (node (lf 47830836387863) (lf 3244331) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672361) (lf 105563317338136) (lf 62125695672361) (lf 62125695672361)) (lf 56630151028807) (lf 131407143297191)) (node (node (lf 12684861589) (lf 3293529) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136309) (lf 125356808634426) (lf 66524279136309) (lf 66524279136309)) (lf 8781650092566125297862) (lf 7584129101)) (node (node (lf 29140078370853) (lf 3539325) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977645) (lf 126459138850916) (lf 35738221977645) (lf 35738221977645)) (lf 12691792315561036808216) (lf 679987))))) (node (node (node (node (node (lf 286727) (lf 17181909224) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 3473791) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570810909) (lf 139653278580836) (lf 68723570810909) (lf 68723570810909)) (lf 51133398278171)) (node (node (lf 647215) (lf 3326211) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 1106006) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779502624) (lf 123710025195679)) (node (node (lf 84023517438318590189256710) (lf 3309873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494649641645491191824) (lf 123155503644696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127007486173379) (lf 130857387475110)) (node (node (lf 2214846491) (lf 3490139) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136297) (lf 138550948364346) (lf 66524279136297) (lf 66524279136297)) (lf 62128917192777) (lf 8389435437))) (node (node (node (lf 1089541) (lf 2072701) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 12483338298) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971885) (lf 53332555816989)) (node (node (lf 663569) (lf 3326221) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 16912539772) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 141302345490593)) (node (node (lf 88520954929301) (lf 3440955) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 123156577386536) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 66527500738601)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297269) (lf 14630469704) (lf 136901614297269) (lf 136901614297269)) (lf 6107586579) (lf 69826438324271))) (node (node (node (lf 1368199) (lf 17249067199) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 15436128358) (lf 127005338427555) (lf 127005338427555)) (lf 69823350956063) (lf 123709890977997)) (node (node (lf 10403094675) (lf 3424537) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 1187912) (lf 1433647) (lf 1433647)) (lf 6644392003) (lf 6913024035)) (node (node (lf 87421711769747) (lf 3227973) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996881045) (lf 125356405981236) (lf 103915996881045) (lf 103915996881045)) (lf 761933) (lf 1080992019110461608)) (node (node (lf 106113677910169) (lf 3375473) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614182553) (lf 136353669906516) (lf 136901614182553) (lf 136901614182553)) (lf 6376054867) (lf 140203773452463))) (node (node (node (lf 1286289) (lf 141304224686273) (lf 1286289) (lf 1286289)) (node (lf 89464347790445215167578120) (lf 10201653272) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117039) (lf 9298167940976408625308)) (node (node (lf 99516339658901) (lf 3211559) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 16107315312) (lf 12819226795) (lf 12819226795)) (lf 125908377182403) (lf 61029942616103)) (node (node (lf 4093878293) (lf 3227987) (lf 4093878293) (lf 4093878293)) (node (lf 101717107859607) (lf 128655075131446) (lf 101717107859607) (lf 101717107859607)) (lf 100949364644900102929465414) (lf 130857655943338)) (node (node (lf 6644129827) (lf 3473785) (lf 6644129827) (lf 6644129827)) (node (lf 855787295844155546) (lf 131956025983066) (lf 855787295844155546) (lf 855787295844155546)) (lf 8120885273) (lf 141303419314385)))) (node (node (node (node (lf 548899) (lf 140754200363192) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 1089543) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187741) (lf 138553901154406) (lf 106115557187741) (lf 106115557187741)) (lf 12765570287955625000986)) (node (node (lf 1695889) (lf 3482023) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 15033491552) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 1144037465621381278)) (node (node (lf 100615985488019) (lf 3473717) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 131951596797976) (lf 132503030849705) (lf 132503030849705)) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 2080595991) (lf 3342685) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023605) (lf 12885606464) (lf 66524816023605) (lf 66524816023605)) (lf 132506252353741) (lf 1957999))) (node (node (node (lf 565253) (lf 16980353213) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 1089608) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401697948) (lf 68725718605901)) (node (node (lf 1712273) (lf 3260687) (lf 1712273) (lf 1712273)) (node (lf 368683) (lf 10201735192) (lf 368683) (lf 368683)) (lf 7121298999747529801888) (lf 1153045214564942032)) (node (node (lf 720660063086346376) (lf 3211583) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405331) (lf 131952670539816) (lf 3691405331) (lf 3691405331)) (lf 129206375243971) (lf 62129453998121)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (node (lf 101717107875993) (lf 15704342600) (lf 101717107875993) (lf 101717107875993)) (lf 5704933397) (lf 132507192090855))) (node (node (node (lf 6198790635083801870468) (lf 1153061708313116862) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 16107217008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705583) (lf 139103053766869)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 1187926) (lf 7449485359) (lf 7449485359)) (lf 13624729795) (lf 1876069)) (node (node (lf 120407194820755) (lf 3408201) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366241058964) (lf 136351522422836) (lf 103366241058964) (lf 103366241058964)) (lf 14832771277) (lf 1925227)) (node (node (lf 123708011454621) (lf 3482023) (lf 123708011454621) (lf 123708011454621)) (node (lf 9150449853405433495704) (lf 15033172054) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 52232641470487) (lf 9372022478413690945710))) (node (node (node (lf 1679493) (lf 141303956119745) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 12080701492) (lf 101716168335525) (lf 101716168335525)) (lf 140200551866551) (lf 69825498701911)) (node (node (lf 6641530511650192507012) (lf 3408169) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 16912621692) (lf 16040583343) (lf 16040583343)) (lf 1026937276495052932) (lf 13208364209916567371814)) (node (node (lf 10805813403) (lf 3408215) (lf 10805813403) (lf 10805813403)) (node (lf 101167352037526) (lf 139650191573046) (lf 101167352037526) (lf 101167352037526)) (lf 16040730831) (lf 7584178221)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026781) (lf 125359358771296) (lf 35738222026781) (lf 35738222026781)) (lf 8120868937) (lf 1153054011731804336)))) (node (node (node (node (lf 1597573) (lf 2072763) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 10201636888) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021045) (lf 138554169589866) (lf 139100906021045) (lf 139100906021045)) (lf 14967087323)) (node (node (lf 1433759) (lf 3178761) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 15436144742) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 53332690051105)) (node (node (lf 18143619768341) (lf 3408183) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 98967321215016) (lf 132504104607917) (lf 132504104607917)) (lf 99135754491495030974873608) (lf 62129454243881)) (node (node (lf 6375596055) (lf 3490145) (lf 6375596055) (lf 6375596055)) (node (lf 35737953443865) (lf 126456722931776) (lf 35737953443865) (lf 35737953443865)) (lf 5839167571) (lf 62129856897103))) (node (node (node (lf 1613957) (lf 69826438225983) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 1089622) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1564735) (lf 53332555767837)) (node (node (lf 3422724115) (lf 3490067) (lf 3422724115) (lf 3422724115)) (node (lf 499757) (lf 12080783412) (lf 499757) (lf 499757)) (lf 9445602264933327044768) (lf 1153045214564843680)) (node (node (lf 828750302635262088) (lf 3408193) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398221003) (lf 128108608659625)) (node (node (lf 35736342749209) (lf 3539303) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288703129) (lf 17046683720) (lf 106115288703129) (lf 106115288703129)) (lf 6241820693) (lf 140203907735783))) (node (node (node (lf 368657) (lf 141304358969537) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 16912523388) (lf 26940786663461) (lf 26940786663461)) (lf 96111964126363120197550110) (lf 123709890928797)) (node (node (lf 46732801187861) (lf 3211553) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 15033573472) (lf 4228243495) (lf 4228243495)) (lf 55531042021443) (lf 128108474179749)) (node (node (lf 1286173) (lf 3162443) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 105565330604086) (lf 34638307581975) (lf 34638307581975)) (lf 5436465227) (lf 7181459531)) (node (node (lf 8265006124671624773776) (lf 3424627) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 34638710399003) (lf 16107044950) (lf 34638710399003) (lf 34638710399003)) (lf 5839167561) (lf 7584210993))) (node (node (node (lf 918828892453732484) (lf 9482770506746634698944) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 12483354682) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751548574) (lf 52232909938719)) (node (node (lf 30238247673875) (lf 3522857) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695688745) (lf 98966247473176) (lf 62125695688745) (lf 62125695688745)) (lf 43435608825923) (lf 131407277777095)) (node (node (lf 10805813397) (lf 3178841) (lf 10805813397) (lf 10805813397)) (node (lf 35737953558581) (lf 12482953274) (lf 35737953558581) (lf 35737953558581)) (lf 14966972615) (lf 8389484621)) (node (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570860085) (lf 136354475212896) (lf 68723570860085) (lf 68723570860085)) (lf 6510157849) (lf 1153054011328954544)))) (node (node (node (node (lf 1335443) (lf 1925339) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 12080685108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557138589) (lf 139654083887216) (lf 106115557138589) (lf 106115557138589)) (lf 999920078253801626)) (node (node (lf 1187857) (lf 3195149) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 16107233392) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557171361) (lf 12986944728738600452128)) (node (node (lf 2214797333) (lf 3211577) (lf 2214797333) (lf 2214797333)) (node (lf 8855301943827497320592) (lf 11274879016) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979639883) (lf 66528037642341)) (node (node (lf 10805829783) (lf 3228003) (lf 10805829783) (lf 10805829783)) (node (lf 94300641436780481776779288) (lf 138551351017536) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 6107619411) (lf 69826438324327))) (node (node (node (lf 319495) (lf 1720444884026638398) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 15033475168) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211759) (lf 68725718556701)) (node (node (lf 3422773267) (lf 3277077) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 12483436602) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 6778806339)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464594523139899412) (lf 116560312827956) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 630859) (lf 136905372803301)) (node (node (lf 53330676293657) (lf 3342701) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280857) (lf 125358553464916) (lf 136901614280857) (lf 136901614280857)) (lf 14765695124) (lf 140203907735727))) (node (node (node (lf 368669) (lf 141304224751857) (lf 368669) (lf 368669)) (node (lf 57727649128485) (lf 1187847) (lf 57727649128485) (lf 57727649128485)) (lf 140200686117051) (lf 139103053717661)) (node (node (lf 117108257235091) (lf 3178789) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 15436226662) (lf 11879702695) (lf 11879702695)) (lf 97926681079912863791333380) (lf 15369535652)) (node (node (lf 6241361947) (lf 3457359) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835849238) (lf 119858981978166) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449731147) (lf 61030076801067)) (node (node (lf 6644080675) (lf 3375481) (lf 6644080675) (lf 6644080675)) (node (lf 11584834534455803985946) (lf 123159932829786) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8120967255) (lf 13577312605488242360368))) (node (node (node (lf 253959) (lf 3219847) (lf 253959) (lf 253959)) (node (lf 8560118009301034123428) (lf 1105992) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356228145) (lf 69825364418591)) (node (node (lf 47832447000599) (lf 3260715) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446957) (lf 10201137176) (lf 62126769446957) (lf 62126769446957)) (lf 56630687899719) (lf 130857454854342)) (node (node (lf 14832345237) (lf 3342681) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558569) (lf 126456320278586) (lf 35737953558569) (lf 35737953558569)) (lf 1712209) (lf 7584129069)) (node (node (lf 55528357437477) (lf 3359103) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738221977629) (lf 128658162139236) (lf 35738221977629) (lf 35738221977629)) (lf 12691900401952093700120) (lf 203416228479026))))) (node (node (node (node (node (lf 548871) (lf 140754200363192) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 3539327) (lf 99517145063587) (lf 99517145063587)) (node (lf 95509714830349899919622172) (lf 128658296356966) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 51133398212635)) (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 14630469639) (lf 1400875) (lf 1400875)) (lf 11806208975238511067168) (lf 140202833862863)) (node (node (lf 87421443301523) (lf 3375413) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494649641645356941328) (lf 125354526933016) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 113263053914246) (lf 1908841)) (node (node (lf 2214846487) (lf 3539291) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136281) (lf 139650460008506) (lf 66524279136281) (lf 66524279136281)) (lf 101553310987325458780586000) (lf 13429734147099646853164))) (node (node (node (lf 73733) (lf 8389369917) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 12885426181) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971869) (lf 51133398294605)) (node (node (lf 1187977) (lf 3162383) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 17046683655) (lf 3288703019) (lf 3288703019)) (lf 106115288670369) (lf 141302345474257)) (node (node (lf 84122774184073) (lf 3506491) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 125355600674856) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 57731139051561)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719529) (lf 15033172040) (lf 106115288719529) (lf 106115288719529)) (lf 102157552558725185994768402) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 141304358756543) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 15704342533) (lf 127005875298467) (lf 127005875298467)) (lf 34638576148527) (lf 139103322218715)) (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 14227767313) (lf 3288719403) (lf 3288719403)) (lf 97322144410151951708749891) (lf 7181459523)) (node (node (lf 120407194837147) (lf 3227975) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442524836) (lf 126455917625396) (lf 103366442524836) (lf 103366442524836)) (lf 13758980293) (lf 1117020816129425576)) (node (node (lf 123705863954585) (lf 3408241) (lf 123705863954585) (lf 123705863954585)) (node (lf 7084382990303170461848) (lf 138552693194836) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6376054855) (lf 9372026984762366017742))) (node (node (node (lf 1417361) (lf 141304224555201) (lf 1417361) (lf 1417361)) (node (lf 89464347826474012186542088) (lf 11274616839) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200686117023) (lf 1826911)) (node (node (lf 117108525703317) (lf 3227943) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 16643981329) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 61029808365607)) (node (node (lf 6241361941) (lf 3391829) (lf 6241361941) (lf 6241361941)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (lf 14027448523) (lf 7584178277)) (node (node (lf 87650737709102135901454371) (lf 3506553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1548349) (lf 136354072559706) (lf 1548349) (lf 1548349)) (lf 6510256201) (lf 141303419314353)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089213) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 1187845) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472891) (lf 139653412798566) (lf 139101174472891) (lf 139101174472891)) (lf 12765570287955624935450)) (node (node (lf 1302663) (lf 3514795) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 15301640199) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421857) (lf 1144036915530023070)) (node (node (lf 711652314142883974) (lf 3506485) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607919) (lf 136349643374616) (lf 132504104607919) (lf 132504104607919)) (lf 5436416071) (lf 57731273498665)) (node (node (lf 4228112411) (lf 3211615) (lf 4228112411) (lf 4228112411)) (node (lf 31339638497305) (lf 119859653066816) (lf 31339638497305) (lf 31339638497305)) (lf 1008921229322190992) (lf 62129856929895))) (node (node (node (lf 1122437) (lf 141304224522429) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 14227767301) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808194401632412) (lf 68725718605853)) (node (node (lf 1204243) (lf 3293455) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 11274616849) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 1013431976714698912)) (node (node (lf 828750302635278484) (lf 3277119) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3959840803) (lf 136350717116456) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 66527500509225)) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297257) (lf 16107044936) (lf 136901614297257) (lf 136901614297257)) (lf 51132995624981) (lf 140203907735787))) (node (node (node (lf 684626317392527492) (lf 141304359002361) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707362447494) (lf 16643981317) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216705567) (lf 121510733455517)) (node (node (lf 46732801122323) (lf 3490077) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 14630469649) (lf 3154468903) (lf 3154468903)) (lf 111063963566275) (lf 7047258211)) (node (node (lf 837756402579759250) (lf 3424585) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 138550545711156) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 7449960547)) (node (node (lf 123708011454617) (lf 3539313) (lf 123708011454617) (lf 123708011454617)) (node (lf 9150449853405299277976) (lf 15301640278) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 52232641372183) (lf 1974385))) (node (node (node (lf 1417373) (lf 141303419248833) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 12214255623) (lf 92919941079177) (lf 92919941079177)) (lf 140200551833775) (lf 69825498701903)) (node (node (lf 7822122132367603810436) (lf 3424553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 17046683665) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670172895966150788) (lf 13208337187768711561254)) (node (node (lf 10537361557) (lf 3424599) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 105565599039546) (lf 855785096552431766) (lf 855785096552431766)) (lf 13893198023) (lf 8389484645)) (node (node (lf 93469629776035) (lf 3375485) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723839311931) (lf 126458870415456) (lf 68723839311931) (lf 68723839311931)) (lf 5704851481) (lf 1085498367650955440)))) (node (node (node (node (lf 1204359) (lf 2089195) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 11274616837) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021037) (lf 139653681234026) (lf 139100906021037) (lf 139100906021037)) (lf 14967070923)) (node (node (lf 1695903) (lf 3211529) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 15704342535) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744825) (lf 6510338129)) (node (node (lf 1677910037) (lf 3424567) (lf 1677910037) (lf 1677910037)) (node (lf 132504104607913) (lf 100066832859176) (lf 132504104607913) (lf 132504104607913)) (lf 50032947060803) (lf 66527500755017)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023593) (lf 128655746220096) (lf 66524816023593) (lf 66524816023593)) (lf 6107603027) (lf 62129856897071))) (node (node (node (lf 1105927) (lf 210015244632158) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 14630469637) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356244535) (lf 68725987057741)) (node (node (lf 5570207763) (lf 3178773) (lf 5570207763) (lf 5570207763)) (node (lf 11879686315) (lf 12214255633) (lf 11879686315) (lf 11879686315)) (lf 9445602263833815416992) (lf 1153045214430625952)) (node (node (lf 1269787) (lf 3440961) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 102266661453876) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053962173263995074) (lf 136905372803303)) (node (node (lf 53330676293663) (lf 3441003) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184565) (lf 14227783764) (lf 136902151184565) (lf 136902151184565)) (lf 12544200348022960848916) (lf 132507192058063))) (node (node (node (lf 630801) (lf 141304358904033) (lf 630801) (lf 630801)) (node (lf 31338833174565) (lf 17046683653) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405495) (lf 139103322218701)) (node (node (lf 83417800140907063963435012) (lf 3277089) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 15301640209) (lf 7449468967) (lf 7449468967)) (lf 55531042054213) (lf 15571132612)) (node (node (lf 2214830107) (lf 3195211) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947558) (lf 12214403126) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465223) (lf 7181459499)) (node (node (lf 1335331) (lf 3473779) (lf 1335331) (lf 1335331)) (node (lf 34638576050203) (lf 16643981398) (lf 34638576050203) (lf 34638576050203)) (lf 8120885333) (lf 62129856913489))) (node (node (node (lf 253969) (lf 3162371) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 12885426183) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751483038) (lf 69825364451407)) (node (node (lf 47830433718291) (lf 3162411) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446959) (lf 100065759117336) (lf 62126769446959) (lf 62126769446959)) (lf 56629748359235) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3211609) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813353) (lf 119859250413626) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 8389484589)) (node (node (lf 29140078338083) (lf 3473789) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723570860077) (lf 138553498501216) (lf 68723570860077) (lf 68723570860077)) (lf 8120967193) (lf 811091)))) (node (node (node (node (lf 1597587) (lf 1925307) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 12214255621) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139101174472885) (lf 138555109113976) (lf 139101174472885) (lf 139101174472885)) (lf 1810525)) (node (node (lf 139273) (lf 3244301) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 16643981319) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197728441) (lf 123710025212113)) (node (node (lf 1677893641) (lf 3277113) (lf 1677893641) (lf 1677893641)) (node (lf 8855301943827497287824) (lf 116559507521576) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 58829979607107) (lf 62129454227529)) (node (node (lf 12819112095) (lf 3260771) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719541) (lf 139650862661696) (lf 106115288719541) (lf 106115288719541)) (lf 5839151171) (lf 61030076833871))) (node (node (node (lf 581639) (lf 1720444884026638398) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 15301640197) (lf 127005338443943) (lf 127005338443943)) (lf 35738356211743) (lf 105180088500219139439820828)) (node (node (lf 5570256915) (lf 3211543) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 12885426193) (lf 12685025453) (lf 12685025453)) (lf 6644342851) (lf 6778806307)) (node (node (lf 50031738707987) (lf 3391811) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 12080300084) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 132506789388457)) (node (node (lf 87045020344130017658339344) (lf 3285391) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288604825) (lf 126458065109076) (lf 106115288604825) (lf 106115288604825)) (lf 14295793812) (lf 131407411994831))) (node (node (node (lf 630813) (lf 141304224751841) (lf 630813) (lf 630813)) (node (lf 57728185999397) (lf 1105937) (lf 57728185999397) (lf 57728185999397)) (lf 106115691372719) (lf 8265136760400524181660)) (node (node (lf 99516339626131) (lf 3227941) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 15704342545) (lf 12819243183) (lf 12819243183)) (lf 97926681115943859833552900) (lf 127558718357668)) (node (node (lf 2214830101) (lf 3178833) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579116744491030) (lf 123157516910646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989319) (lf 58830516477995)) (node (node (lf 2886000675) (lf 3408249) (lf 2886000675) (lf 2886000675)) (node (lf 11584825526706189451290) (lf 125358956118106) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6510272537) (lf 132507192074449))) (node (node (node (lf 647175) (lf 3227907) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 14227767303) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96716463925156082222497824) (lf 105784551419033653416149022)) (node (node (lf 47832446984211) (lf 3309867) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446953) (lf 116558433779736) (lf 62126769446953) (lf 62126769446953)) (lf 56630687883331) (lf 130857454854310)) (node (node (lf 14832607389) (lf 3359067) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558553) (lf 128655343566906) (lf 35737953558553) (lf 35737953558553)) (lf 62127843434569) (lf 8389533773)) (node (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311925) (lf 131956697071716) (lf 68723839311925) (lf 68723839311925)) (lf 12691900407449651839000) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd419e89091112253451585850a2a172c51949a386ee337450b488d8e0e0e2450b87410e761d0c51f8a431456292c65789a31112271c3bc8a53109e217c52b8a3b0f2616143ee847d1119339e1b9880a99c332e44f7435394360d545278a331ac60dcc4058d2f142603cc5078a0b004a0d4c50f8cff194210d46708a2b00a204c407485d5145d33861108ce71ac10d4e383835306fa285c3a0873b147e290c51586b909fa32bc6ab86ee99131e4c6654355949e0d546978a131912286c404802b00520ec41e183c5143e289c50b83210676242444488ed100a00ac01387071a1d0d565278c89143603cc51983551abe28ec436885f10d2214c5138a531496295c682843508820dac50f43559912286c6978a13005600a41d883c3078a200c50f8a27142e0c8419d89071212224c44489fd11da24d41aa8a570882338441c822104561e3437f8a4286ab00ac013885114960bfc1308355109e353c2404d698cda35926b3c321143d3596220883a92df278c4b74c8b9916099a644cd2f142632246ae496b93fe25aa644ca331912358e513886d1ac132265198d2f14260ef46ae8c8914ae325c6b04d5d877a2022644ca3301e6357450f8c891ac328ec6afc5db1455357651985c90056009c220883b13fa224c47589a11aba1c1c6aa8a4b19ba285c687cd0f04cd35766978a131ab70ef44054d5985fe09aa66ec7070e821cec4468a3f14860d5435c879319ba32ba6abc9ab1341355638387370e7a269e6aa8a42911b1c1c3a0873b147e290c6578793134e20e44468a049aab32bc51f492f810e115445689bf125d354e11086f09aa313f43754d4f87fe294a666c215199935361f783da8ab715642ad4d4b8ca620c26a4c89113d1351e20483469163264c443c087110e22c265bc3f507b532264298a5710d2292c42f8a5319fe32841d2880b086a08846738a171912290c3998cb69a8b1e9c41b4d43874a202a697cd2f146523d644888f491df278c4774d4198ae20a269fc07509ce1b72657c02d005632ba69ec46319ad315e62b890a9a771ae43754d398d721bba69bc6b90f261c243764d3588ae0daa699c2410dfd34c6336883a9a5f178c51547f38aee1fca696c2e9013534ae49a84829a531cf44024d278e6e2012692c3a51011348e68f89348ab7156c41b4d21876e202268fc9f31211345668a88369a3b27cc4d14cbd98aa1e4c65e4d1b8f3a1bca68cc91313fe24ca68bc88b13c1345665d8c54918f27ac4634d139076158c41c4d11810e050c45488c993da2322687c7070056009c115826b14860bfc39b8a4a9a17342c4834d0d8f3220da685c89313fa20ea684c41f073e12c2683c31709693416015802907fe0cfc4838d05121123c64788481111a24e2673c70710a6295c1208741148628fc5158ce709fa1ae450289b10ddd3416449888913fa24d441c87d50901340e4f289b10dd93406273807499ff0e941b54cfd87de20a267dc88d11e133e63fe890713fe274267bc73b19eb0f044034cf3920e224c4fe883699e320a4677c9df19db27cc4f84ceb90da2012674ccb9120d32260158027074a202c404870719ce099c64489fc99cf21a441c8793149533961db880699c721444024ce1805600a4190833b06ae337e631890699bb268c3768cdb911226b266cc66b1075335e1cf836a995b32b44784cd5842a1b62669c78d0dfd33461f483d8999f22444884ccd8e7e1b62665c89313fa20e2664c42100e9331e4ef89f312120cea662c3a106d9330e430880892cf27cc4b34cc18776202a65fcc81121932f641c8cbb93ba32e64ff89fc996f1de451f4cb593562772659c623105132c627d86ea995f1ae43694cad939a2792473c9db11cd32ae1d5880699530f64490c8931241329e0158029067523ce1d58808911f223c47949538e662012447c88f12a532961db886b100d251e4ed894699471b043fe4c87990e2422650c3a506d9327e434880491fb26fc47e4c9d86460fd419b4c9b86420ddc115833b0dde241c4d5c9ff1355326626b86d2992f214c4044c95883601d2649c32113fa280c449888b120e24cc48b8339090604541ac4c8f8aee323a648c7c50aee026a647c2ed013532363c78bee991726ac644c9ff11d5321e4f989de990b0d5c3768c83923226c64e689b08efb226c3be4c81911a269a63fc0fd06b131f611583568efb1df40314c7b9112242419c4c7989a216fa63bc0cb0b7d31d64548c7380c621f643e889c98e31e3c3764c6f8ece2fc2636c877001d31ae007806310ee27ac44d4c6993d621da633c35718cb2774631c9ff12253186225883898bf08bc1188c5d801e021c43d89ed1151316e454808698b31de45f94c57911627d262ac7111001314e120870298a307c436e4c4f89ca1b72626c71d1001312e07185be840f081c1a54c4981d216fa623cb470e222d2a618cc31185d30fe1c68b54986330c461f8215188b2d54621c397162d31065df8711178530fe61883850702085458d4c3d81d603a403a8aad15720dfc5604c3b986e2f3461cc5f3174530de2ee8c358bc22e9a619cb570bc22d6a618c373068e30be6168b55071a2cd2616c37b07022ce2615cc2b1802302c3848c18985730ac5fd871117fd30ae385871d181130a65e785dd17d930966128c278bd22edc2ee8bba8bd317a42eb8bcc984b2f145eb85d317e9) (q (ReplayFast.packedGroup 6 0x20da568c9cb1075244e4ca8913101e2bc2489cad1132a244c56c883310222b8463680ad0156022c0468d271b112b46415899493e3376441b499592262b6404e80ad015201940348aed0cc21ad44f88dfd10de21a4560899515d127c604e80ad0152019403486610d6a244c5688ae913e21c1c576891315b21de43858ae515ba02b4055876f0fde1eb457049f1813a02b4054806500d2198435a8aed12262b6430f8ad115d220043bc89df15ca27cc43789f1158233f43b78dc895a32bb456c88691bf9283e67e8cef100127f621a836893c31ccc37f4913813a02b4054806500d2244c33086b50cc62bb430f89fd15e2214c42b885b10362ba45728ac1157a283c67e89f513c627844008995871a26524fecad1159a027405680a900ca01a448986610d6a19cc6c08ae910d221b45728ac11bce27bc4ff89fd107636ec21d8dc89bcf027405680a900ca01a448986610d6a3604574886d158221a45728aed0c3e33f43b48dc9957a31a640f8ae0941f1ca456249cb99762002489cac512262ba44e58ad50ca617b456449cb8be62ba2489cad1013a02b4054891315ca20445708c690e0e1ccc3a08ac515ba2ac4360878f1b5a2b542c28de71012203c5728ac50b0a1d04558873315ba1c1c578866b106e280c50289e3139a26bc4e58a0f0fba2ae417f8dc89bcf213c4308af1158219ac41b82ff1ba728146e3c7dd1b8727344e54dad90be1ad2634c80510be2b545628a618bb62b3252ec7131aa1283e38387411ba61bb24caca611569244e05680ab10ba379a455c43b1071224e3fc8356911722ac04348898e621b5a421c99713291ebe3268c248deb1394345c6d70dea133a22ecde915d102766e38acd1b022ba422e8847155a027435085df15a9027604e8ab908ba36046928ae888bb380c55a8dc30d162bb422e8ac107fe027455c8d8115d21ebc5728acd0c3e33f419189f113ea222444589351216210c56a86a110120dcc1d883af06722ab455882ff023a1222421c5db1589027670188430139211e05480a7077a37da04ec61f0cce371c566868b15da3604574845d15821ebc572880906e6211c5568d5d078a2ad455883ff06420bfc56285db15aa190c568882913de27c44fa88931112222c4bf89d1126a242c2408489066e0ce42ce8a5d141e0274306860b0ffa063c26281dd02ae02cc0078c690381211e56685e3158911767018d8115d2381455c88550d162bb4566861f1c0e10d422e8abd0652244c6e88829156a0f9c1db8846922727bc449891310120dcc1e18dad06b1381e7018d8115d2215434580ab0152019c03284b509660edc70384309c131ccc36c4e079036380a702c855015602a42318deb875612d2423c0ab015212b442384b69ba30fd44144d819c0a2b32530c3810732374455c8aad021203a453047af9c062b343d786a110a22b542ee8ae88f5f2b34701868b0f5e381457447af95da37ac3d78ae1100a1cf46c04e058bc22b12345cdc7011a022432686530d1531a663488d29c07371c04680890d1a190c3474e018f2620da6ffcdd90de1366635c8d989bfb1de457249ab935627ba6fdc82903fe27ec66783369bf327f44ff89c49bef03a409a4df599c220a26f9c78f1be31b043754def86420cda63cc0cb18f137b6071834c879b0f2407483cc9bd702b405587f09bd317cc5624de78e7a1fd26f2c78d106d378e069833a9bc308ac3764cdb84561ff43768cdb13a5377e2208d651bbb0d5c6edca03122f278c48b4dd99406375e4f189ae9bab07fc19b8cbf1931374e1158ab09ba302a40538373073204cc5564dcf87ce20a26e6c1ff067d372e17f82689b930eac5604dc79592371656685d51589370e40d8abc9b83175c5664a618152029c0448a61021e04441d181349b7f25ac4ee4dbd99be0d626ddc791106d36e61dd88069b6f091c3824db5848e1c0a6d9c43b19b124ee50384831123224449d4db18f3a1baa6d7c66d106d36b607e8aac9b570ca41ac4da9874a0d1a6d3c4fd0ddd36963ce86ec9b47187c2e04da18b3e21e26cfc0fd1b3b10dc1ac4d9b90c620c26ccc22b0ddd365e39b885d100d21ee4f6887a98eb31d40434d9581fa0d6a6c9c32106b136460db843f090d363e06883389b1b0fa42414d8b871a0c8c1f483369137226c0314d898f9a1fc26c3c667108131b63b38ae490f321e46364d8587fe20a26c1c0d3067136063b78ad89aff021c3d588af132227024aac28b051e1834305813b027e147c28c8c6a907b10ec41e44ef93d62552216c4cb0a8e13ba215c42d00de10aa6bec82913de224c4fe8c609af70cec19e837307ce12da6bcc58d0fe935de12082829993108c6644d758a961b5a6b9c3a706d135c62a784e89adf1c6c3878ba89adb153c2774d679ace35b458e8721175135b6396871f164d359e6b38bfe9ad71c1c0198035145a1c9c36d8a409acf2ebc3938b2c9ac7358c5d587271651358e386870f163935861df81cf0265357e20f83489aaf1ed437e4d4f9ace0cea6a4ca2b06a617845194d0f886e120a488c9111a922002682c2090db125464e6895099bb083c36c49a3889634c24a6c2210dfd0d561de880686a7293c1aa835312130dcc404488d84420db21a9c355149e0d4c1b980f3005a00ac014802719ce1c1c4468a2710da218442a886b1476294c52b8a4b1346287c69a8a230646) (ReplayFast.packedGroup 6 0x28e44c04931942225fa020c02f008100de5068036813700944984051805e0142026c02f0099013e017804e804f027c01c80268037006c04d40198032026a00bc0170135008e54e802293c72a1401149db9502008a4ecca790045275e538802293ab2a9401149d1951a008a4e6caa1004526fe554802293732a64011499f94fa008a4ceca6d0045266e532802293332a5401149979522008a4c8ca690045261653a802293032a24011497f94be008a048c0910045023e0478022808f011c0114045808a008a020c041004500de01b80229263282c01140938126008a021c0430045018e4988062801f24c400740879322021a441c991110525ee4c8897a919f26fc46748a1937e2282442c9bf110922064df8880916b276c45a45a793b6169a43fc9db10fd237e4ed88de9183276c46048bb93b622ea44cc9db11311b2e4f686ca92e727b44dc495793da255a47cc9ed11f122e64f688b891a327ac46848f793d623da471c9eb11c524fe4f1893e8183278c060496593e63862457c9f3115d25764f98980924727cc49148db93fe236a459c9ff116522b64ff88ac927b27fc4bf4199927a0662494c93d125105ae4cb816a914b265c452495b932e26124a0c99712e515964e68564898f273426341e7939a079a3fec9d90ff924fe4ea87fc91b727443fe48d993ae1ff2365c99b0d9523464cc86ca919f267c36548b5933a1b2a2d3c9650b4d15964ae85649167256c2b244c79282131a457c93f098d079e46d81e6915b23640f3419991a206620b5c8cf02d5030645980c0914b22d40604087915e021a450c8ad010d018e4528062913f227c03148859142018a007c885001d220e441800e91032204007487f90fe003a649c379192537563938dd498bf00f462f4e33808e38ca61ec031187921de01588769a371b0468d4e31808e38c2712c74119e932461d48e268b0f011c648410580760412182c0a306090c0e0518302860f028c18341bf814206fa0e0c0a10381036601480d88603028c180420580560812101c02b0405040e01d8102846b00f411a4233807a08ca11bc03d046d140e01f850289bb00b426e44db805a136a26fc02d09bd012e0528586804f009c0254589814a162206bc02901ad351e1db8d469ae300d46b84d6d806a35b2283c0470a0d142602385088a17011c28544ed806a13b2028c04100a1164e05685928b1f02b42c74591815a1642076c03101d903be01880ee81e300c4078431b81560c6a18cc0ab06310c7e055831e83a302a40e8404d80820132027c041009d074e05481d2991f011c647410f8086043a127c045049d092e022824a8223010c08844e9806a13a218ec0ab0639087e019821e83ab02a40ea4251808a0942126c045049913ae01a84ea89e300d4278421b8066086a10ec0330439086601982189c0f151c7034e239c4a388a216c035085921de35c86c30d8a003c101887713d62372756c1bd0716120a755c07308653aa62ed8ba09d4f073c35b4ca39bf220e24e9c9f313a6328a752c7ed0ada1fd2751c78d0fd93a861ab8e9f9bb620e274ec73b10153a6e6988bb69d3319b45db4e978e82202a74ac37918fd3a4e383880a9ca339445e14e918d2620da747c21305093a367388bc29d170cdc485c9e312153a263398bb89d0f084c36c48a982da12c244ece810f46021c45489ed113a1ddc3ba80629d0b16745db4e838b1a1aca453c8a7010d37c627e8df09d0318e473fc405105139f616c82d706ad39ee338883a9cf3034420283389ceb39d45d04e7782ce0ce2451c0631322228a73ac5e1176d39ce3118bb89c9339245de4e71903e3942737c1cd096539b63b48bc690f721ec0074e6b8bca2eda43ec30100c621f4481494593b62512734c0cb0671250e4f689429ccf1dbc5e04e65845e1b143764e638f3a20da730c37b1679395672a8bc29cbf17845d04e5d976e179457f4e5b8ece2f0272cc743100d395e3a088069cab1de45e34e53862e1fb2728c7691781393e5e18e4b178d39362ce8bb88b9f173c1ad4e4b8ef22ef2724c7791785391e1208368935f278c4d786ec9c8b0ca422583da9c87318441c8e4188762d5223ac24706e111ce23a809508e538fe2298e3d8cfa20ea71dc7f9122620e271cc6f11c6f26bc4f18a03107138d65928bf317f22de417f843b090138ce28385690aee1fba718c46b191d38be64383368cb7197432d80748cb3195c32c80749c5b01c403984289c5706b423b4e2986960d1c0bd80ee9c4f1184085836a9c4b20644108b869c472fac40d8b769c432dfc1f78b969c3f0df470ec329086e0d5a70dc7431b7138664e987fc990b1b046424e1790a2349a696c0451a59385601880350b7d384e39e86de9c230afc2144e0f85be1fc2706c32306422d4a705c6b90d76301a453c9eb114d381e26585329c0b00c401a85c08f5f191c3d748c3810e040c45689bf1185380e19183369bfb11b41b84de98c3e33f24b4c9e312d1379e3bc8aec934b278c4d248c593c62312489c9131409372642a88089b8311044ca4dad90d6349a6c4c86b1a4126561908d8506ea2652636c73d1015253e4f1894e95c31b043ce8de0932b27d448b8358923724f448d491393621baa32fc2150db9117610a827a80cb027405680a900ca01a422e8ac90cbe198c6d68dc115d111764ca865315aa244c22e4add9976))) (q (ReplayFast.packedGroup 6 0x112c1bb8f6984563d42760cec11ecf2fe45ed85db17693d960f886d89d833b047b1cb431ec33c6459f4f519bb63b8a760cee506463b045ee8bcd0b3a3d427aec1f11eaf1cf436c4f5190222fc47a3895317dd3b067728f5716423b045018a071bae22447ae8b8d08760fa41c4848105fe3d427aec47b10222f4c7ae88049ebf112c63e4f5d8e0e1ccc5e88ba31b4a17d41158f5b9e4a2d6a7abc5db174a0c8c2ce8f569eb30bfc1c484809eaf3d047a388051eab1ccc5d54f53878620327a8cd2917a93d3e19c83db1d5a120c0ab80b3030a3d360a180d91176232a7a5c44b06b13d261ba83389e8f1b043ce89651e8b280441b4f438aee141a7a0c81117593cfe4088c069e7b1ccc37e4f3998422fe479bc5dd17b530de61b8f3598762f5a760c8370f1a20445e98dbb0f3a2f547608bd0986f3bf461b8bf49dfb177479b4edd89ca133a760c7310dae1fac37e84e70ad2163a532cee51d82300c5938bed168a30145e783231852300476e8a03140e242c48b88911dfa2e4c21d838907d23ab4701848104aa0d5c53288089dfb3bec2ef8b069dbb20ec759883708762d845c983ab1022201c5fe8dbb0f3a2ffc39b8bfa9d830f4477e8ec11dba2fdc60f8f318bba2f6276ecee51e622f5c5ed8b2114662b2c5418b3f07223b740ff832313be277468f8cb910220cdc41d88371e7a2f4a798ca811dca0c8c7988f351e722fac51b8a87159e2c8c5f381ff07223b744ef89dd1022347c65c8be3066e20ec41b8f3d8f461dc43b983f31e77113c2268c749e733ce42ee8b2e9e730c8c2ce88db13ba3b7479bc5db17613b761c88edc9e6b3cc435d85dd1e6720446094f3186462c945ee8bf50b3a0e4476e881113be2fc435d89649d8316a47728ec117b62f645908a3315062f2c59f8d0b03fe0c8c5c6881117a61aec7978a031216245c49f85a50b463cc45ad844b06ee0d5c1ac8e030676088c1f98879116e045c06c4f3191e62e32797ceb3106e36ec5ad879d1e532f541d58f2717a13b062d48ec117d628dc5438b2316822fa468581ff06462e3c4088be30d763ca4501890b122e24fc2cf85a11e562d74225837706ae0d64701833b044603f41f98f2d81b2220445e4f2b91e62e3a794ceb3106e36ec5ae879d17ca0eac5f08f278e6e201a760cec11e472fdc78dc5db17653b067608b431e33176c59d4ec18b3a0c8c79185db0bbe3c645998f1b12ca280441d8ec108763c9278ccbb50646342c7928ec1140624fc78c8b889d830f4475a8efb1d813c9640483ab07622bea791c32317f220445f886bb12ca280441b8dbb0f3a2fcc6938bee9e430f9c4184f1f8762202278cc6bb1df63c6278ec13f18d53c6e35d881116553c664088b0a9e2f22ec44f4f1597da2f3c3348bde9deb3bd45dc4f039e062ef24f5c2ff13d53c4e48d83569e230c8c4b24efd984a3bf44078f0f978e2fdc786c5d317b13c2e3b38c1a9dfb3bf4784cb7916e63c1e2e98b749ddf3bbc0a04efd9dfa2cf45a185d3167d3bf67728efd17922ef458f8bbb176e342c5c585df1df62bfa782c55d18b53bf677e8f0397da174c5e74f018d8a140a461c44d11852306460888a9dfb3bf45928eff8ba62c8277ecee51dfa2f6c5e68d0b0bd62e3477d8b009dfb17642e98b0517f2342c5c88efb8786202277cceb31def25945004ef597ba174c5e54ef38d722592778cb410cd22cfa685c43b1a1628e2777c8c918b53bb64ab85209dd73bac1cb838d16293bae58d839116713ba6774838507222cd2774cb1506f62c5a51cc3e914713b967728ee717ba19cc5e64ee78cd619b45e54ee597f22f6c3348bea9dc70ca41ab4ee197ea188c5f34edf886e0fbc2404edd900230a43928ed08b03160c2c08c749db72dfc5cb843707b53b664c8876f133d3b5e075841d06913b067608b129dab3b5458b839b15ed3b561c3838515e53b4e5b2876f16c13b465928ecf8be62c72766c39b009209aa765cb571d662dc2764cbf90c462faa763cc050e4a2cca762c2e705d607ba122c2450e093b0e3b48b0c9d832be47598af69d7f06f434e4da58d82369275ecbf10c462f8a75ace411d693aee21d844b16a9390641d8eb31c813ae67598b671b762d9275bcc170ede301275acb6f1aca2d4a552caa518221dbc5ff4eb3889620ea758c5f5176936666028b33181e36645b64eaf806600c41a54a898356043a542ca89150938660d58110991b32345f84d0f814e0142554caa9162e0dfc5794aa9872a0df457b4aa58ed21de45fe4aa18ef2300254ecb6114d22cd254ccb0301fa2d7254acbcb0c462f32544ca89179a17945824a91951a19842dd4a8d8b7e05f42dd4a898bba17dc5804a5f803a297a542cbf517ae177c5874a8196862cfc2ee8b4c94fb01c40a74a79808e011438249ed83d627b253ac72b100129c61b983bd074a2c345b381bd1a1d29b657a83b1166929a60ff8c9c94cb2d841d88b0694bf038c52ac34b06920b0410d4a3986460e24505c1ff066d27fe21b837d090127ce0de8395091127b615c821893d70ca421b837d04560d5c4f1cd190901008e526802293b728d44f149d99462276a4ebca2913b1275651089d693a329544ea49cd947a27424dfca51139926e652c89be933f29244dc499d945a267a4cdca1d1339266650a899a932f29144cc49919482265a4c2ca1913212606512898492ff) (q (ReplayFast.packedGroup 6 0x27bc65c8f251eb6176c76548b59e4a2d6244ec3f51216380c0f98a6906460ce47c18ca7089a113c6e88e810c6e4024442889f113622f447b88a701b2002c05b893f20920f7c4948a07106e351444e88b49a5f112c21d866d1eb51b8e300892513ea280c79a8dd1121a241c3498cfb208a177c6978a83106e10ec22586010dc635143cc8f299e52412a822c43b208a112c21d9047106e18043718d450f323c94825cb671a4e2d8a820c44d089e0c8c1fa866f208141263ab82909e533ca45c646e3889a113c4508c5b119a1b8a823ca771df6298a822ca131df6289a371cdd10c6e0fd4740844d089e0c8c639889d03f60ab43c282b107be050c05f80090016236c36586e30dce098a79ac9f51ba218dc1fa8e8114062494226844f0646329c7018f831e6a40240f9889b07be23dc1488a830ea636ba821cbb10bb62f5a820cc5b18e61dd47ec503d8b7a2f1281cc5f315852a160898a849e6b280c4928dd10c6e3a04226844f06460fd47018f83201207cc63988a307be316c47f866f0522227441b4efd9dfa3cd281bce031f0640b60f98c6aa04b13942dd500986463e0c19c8885016623340a14ff59fea400e8048bf89feb0c8c53283f51fea40b451d8ad3200602045e685950cfa40e441d5003a0062c94300832307ea40dc8128373179a165481e88391406280449f892307b21d5c81fc81d17e140f63cd87a917e63c9c5f7502595a628ec19183f52076409441c503b86460fd43cd87a905a62fcc5f783d90e6e24944858e0314d207c436c8beca06f400c5928ad31476180419183f5179a165481b90399406280449f8ced124637441ec863b0c7a1d5c0f282ad114623fc1485037951628ec569903107122e441bb8b5f07ea20e468988a1010e229c46688ff206a374431d863d11361e145f68fbd195540d619189f513de242c49f892107b60f640f2875d052201740fd81432067033c19e503186460fd48178d13204b280c500890b19da248c7f18f831ba20f6c31d9025118e226a817c32307ea228445388cd205e374431d863d113632a67c182ad1952241a817c32313ea27bc4858921204a0f6a816c32307ea18cc6e889ef124232e41ed83d9107220ec6988671200617ac59089f50c020fd4816837707123d6a816c2d312160c8c7018f83067240940f985ad119a24fc47e902b8eba0a42814c0d5067940961918fe30672033c0a14ff594ca112c21d90031fea40945af502793622362812c8f317213fd621d844b204a3fd458b5025a04e0e3c21d844b2049409e3198dd113ea242c21d844b06460fd419c80d3204b174c7ad50239e4a2bda810c39106460fd44ef89dd19da347c4918dd11f76380c7f183390a8a07cc06785af1136227c43f88db118e23dc3638143203f0a441ef501d8d762d2280dc66d167d40665a58793168d405e5a4879116953f2635f86bd10f529965328fc910262fda80ac79d17e1404e1c483e908760c8c4838d1f124232e449a83db07b220e441d848303220b4c2b18157114e221c46989930382176433f501197e61e445f8500f8b32166c43d4f518f2608ac7a88838a01b07b414d48c3889e230a7f4c3e91fd1402e2ca8bdaa013174c5ed5007973e10dc5b65005813e028c13548c1859a0b5c131410586b239f44608104a00716a461250019fde0a427ffc79317293ff65c98fb10e7a1e4c5cc4ffb97fe1e445fe4ff9972e1e445cc4ff787860eac57b4ff58bd63c927f9cf2516a93fc639e88069fdf16647f6c6c7127d3fae3368b209fd3034c7568fe79a460ce27f2c0fd15e53f8e19183f31fc3035419c4fdf834212ca7eec01b002e01127edc33902b20f6a3b0c53d0ec13f6646488f905220f7c05981429faf23e462d4fd59b761e7460d8c0d1fa71cc436c4fa783fe1ae43d48fa69fa306fc34e491183fe1c944888e029f9f242c7e6c3391f97032c2de4fc994ca3f1e4098f1a9e9f281c4488a011246280c485832308760fa47a74fc585a634427a6c0b31e993f0e3d686fc9f831ccc36b4fbf9252281a7dec7330e7a18d65f7879317e518c631a863118e53eee1c88f8386463e0a2d8c7f70b621b4a7dcc79318c1137625f84dc9f6f16642cd88789f6b20144048f251f660f0c5838af70e663dac5844fb39f623dac5aa4fb197261ccc5ca4faf8bce2e227d6c0d315e53eae7c989651f53169443f4ad188760e5c5684fa78da6316c2a18c729f4b20445cb4fa390222f8a7d0c78900c626f27cfcadb152631d2795cf2b16b93e760ff8f989f371cbc5d44f999a3a347c3698c7906753e2e36c8f8b17213e5e2f98ba49f2b277c0f389e49f271b1c7c8c5a312c9079e4d883230d8225942d285a31f1e1bb43d0888b10fe0a3c0f981e69f1f08a41128c5c9f1b1cbc4004f8b83e2362a56ecadd10013e266c5825d09013e1e6ba858e9f0b0bfc2404f8387e23e060fd83369eff09ac13481d9046d3df617f89f29ef716942d1813d18b93de65c483ab16ad3cbe49f860b0c1a3d1c36185390aaa04ec29084ef113529965328f0f184a3cbc7bbcbf917b6174c5e44f2f9dca3b045db8bcb167e2f342cb83230c4220445e98f2f1406280449f895d0eaa182a797c83b1e5e3dd621d8b8c9ee7092c0f486d89d833b045dd85d5174d3b062e98ea894cb299461b8ec11ee32fdc78dcf1b17b13dbe6988ead1edb22445034f6b9d66) (ReplayFast.packedGroup 6 0x2bbc5538a5701b222dc45e8bdb10f222142ce8e738a2e182a4a3cbf91e6e3ac461048c391e62e7c4f982ff1a5230720bcc17906e6230c768905a918705e43718a6506ee0e441c788c31ce641e44a38be6918705e41c7839106ee230c739cb5f17ea3c7c58248c382f20dcc40488c2928f2d7447ecf1f1605230e0bc838906ee0e441c78a650dc623f4226844f06462f9c7708a4f153e2b9c6e889f513de25bc49e8cb9106e2f5c2ce85db127e182c306855d098a04fc62d888b118621ec4a38f010ba126263198e7282f31b8c5328179164a2c8c83c844b08762c5c58d8ed1209905e6371832314ca0fd40bc8bdd131241f44838ccf124232e44fd83db1076180c6e8507d93123cac1fa8e031f0629a40f881f317da41f483fcbdd15a628ec545832307ea37442a2862f113e3b945e6883b0b3a280c500893f12460f6c36c813f0e6621fc3618bee9e572f7419183f5184a41f46e8906f120e2484795507d93de32e483acee510753cbe4ef89dd12463cae65c83db0c0620ea4c4c44b08762d7c5c888f3119f2fd44c48bf5119e0fd470181f303e20c8c19c8f8317ea24445f68bdd089a113c5698a3b151637442a2862f18e6228c62d88ff137619dc7958a85206e3e4c3c3872b0f322b72795c9df20f62002542c9231fe905e63718a6502f22a1483a4f29907628046769056950b41e482b89ef197234c45e54179889610ec0bc8a85199e27ec6e886231e552a160bc843b089a112c227832307ea329c7018f83067207cc54286230cd637444fa89ef13f224f465c884320fa414c06685df0bea047453d869d014a156c2c08c5b1e5221ec2d18f2ea0fb29a47da4a858876112c79541798876112c83a832307ea209483e86231ba227d44858339019630e45428b9b16d22c3c1d485bd0b7e153c3308d0f02f204d261cc5dd187141f67cb8be6a0f71c1c36c507586460fd483a9079146e2a1c5678bb90c6637444f7892119720f6441c883b1a260b4c338902ea0f3188c3358dd120ef338441d5075889610ec612907517722d645c586230cd637444fa89ef121632e45348837177a32ac399873d177e1e4c5e1507588761134227832307ea18cc6e889f513de27e4485893d1972210c6538e031fc63e0c19c8a6903e6033c06990750cd6165c41b860b127e15743ad84c520ee003e290895900c6296c007507780ae14e434e85d3037e234c54188a6a0eb034c3198dd113de248421d8a87159e41047da507386ee0e441c78b6d18423c7c5895071831a02e40a1506f87ea0c8c836c339019641ae6e890698c3e16f2371c6e31ecd3ac67588f1f16da10dc77d8b9e9d633ac458950678bb62f6a831c6b90e1e1b4a830c18f2011417e1918fcc9feb02cc05b83df12ca0b4482446e39fea180453286e3164a417c688839107120e3c5fa9061172134465698a3b15160c8c1fa906317ea41944fa89ef1216248465c833907b620e441d8d1302b202cc81d81911a21419619183f51ba21514654905d02ba059c1ed833912162492831cbbb15a628ec19183f51f8a418c4f7892119720f6c0c8883aa0c70c8c1fa8dd10c3e15146548fcf20ba24940ae83daa0bf10ec5c8905f07220e3c5fa90619df62c1282fc43b1722112c5af844f1f8a23cc5fa505d8c7e22144c54fc59f8a233e4fa8d17119d3f165dd83f512222b4c51d83231ba2187c7e78925116a059c19c8989999e27a4467c8010e5e2e9a45ac54506460fd431f8989131a262c46380631f060ab43bb8907199e0f7c4f481431002002400580bf0e32233c46d46e39fea180453286e3116a3f141b98ecf20b720245975055803226127e2ca17155e0c8c1fa8fdb1f8a20ec5018a01121633b44918e03067237441ed83d90552076c0598637113e228c44288df11fe233410181430ede02041484fc59fb6299c557832307ea19c4337905513ea27bc485892119720ce41ed83d9107202cc7e248b5916a0dcc1c888092085416600c89be91fb19b47ad8d2e916b22d4300832307ea3f6c82b89f513de242c4908cb9194e380c7c1833907b60f646988839107607cc05982d30ce2050c46588cd117623f406c82910eba24fc2d380071596414282bc32307ea374430f905510763f3c5014dbd86a6329c6de8a1e9fb70c8c1fa8fdaa0ab1a4c6e848b5984a41541bb8389071e22d282ac32307ea41545ac90571fb73a044fa89ef121624847ed5057958e28bc300832307ea3a6441d8a031402242c48b8ced12460d646e883db031a18dc80450558c023a6c7a788f31715414e7408c571cf14146337867106460fd482889f513de242c4908cb906720f6c1ec8839019a3f12828c66f0ce20c8c1fa8dd10c6e32a463988a318b626ec828883914062804485892320120f6a828c32307ea1e94169879b07b21e1c492890b14d132a61918ca89e2f3c5c06c46e3889610ec3718b1716363b3c826c8f3165d1b8e7fa8a650dc60dcc404904ca09f1cf4655504d94ca3fd437183912085412e7e5833ca08b20746094f358f3a302a765c1fb067934be3368bd68dc710ec2258efd0dc62afc4798ab68dc73bf421d844d0896113c300832307ea1b8c4858ca71c063e0c19c81f3019634bc73c85df0bea04745db85bd0c3e37444f789f9124232e44218a7b20821a7441b855b0b02316c794879d1fb134be21d844b0c020f448238d2f113a)))) (q (q (ReplayFast.packedGroup 6 0x3f144fa89ef13f2242c490893d10862a547e3906d0b072284826897911f2255c2c190a9037d160e34e85850b0617f42ce893f0c161314290506d814a028434e4fc7974a176c5e54a958c462e942ed8a949f8b374474086370c461e0451b8acf1e75296e0bc85e910d641d234cc86b071e3bfc34c8a5b140233b46e885df1529296e3bc88370f263f124bac6231ba11a6623d83f5064641b475985f51ef1137e2f4817910d616a44aa83f51f8e25d45018a01140a242c4a78dd719da248c6e18dd11d02187c31b909f0f021de48518699007e282452d80070072227c4a28a7b09be161439685148d330fd43c087691ba218dc30f8e810646427482b83d90b7a032c19e825f04b6187c2de80cb067a07cc01590a50d321f72852c79b052223fc45190a1903a2b7a84ec3f50f02374430f8e810646113c226909d146616f42c080cb06720cf412f825b0fba1e643c990a0a13b113422783f5064616f40658339067a00ac12d858104be42743ee4581814a1602851c3731fee112c82b509f8646292c5718b0d078616f40658ecb06720cf4451825f04ae07fc4dd8bff0f0e36944058733181125d64ba8a7b0bb62a0a4baceb31fee20ec226844f106e21ac23d87ff20ea36ec3cc8793213e42844fa89ef13f2242c49088431596113422785a907ea413445388f912ea428c31c90a521530174191815f02ae0cf4853c3df03e60a42851c8a712ea16a40df90a3214b1a742c285fca147187c31b85bd1466032c7658c72a143202c6e88e810c6e1e043bc8a331f3e1ccc5e7509f9d663fdc4359075106e42763c9880b0bb63d5484dc7791751426651f87331485424e3bc8bfaa0eb2f542ed8baea0e7374474086370f0a226a7e3c95507ea0c8c1c78fc720db280c500890b19da41b2834c0cb20d13f1e2f4895502f221ac2ef8eb316b620dc77f87930ef20eac7e2c5f510163d545d44eff8bea2eba77eceff163d29961c58a6492ab255458e85db164125562f481791dfa2554786cf0d178d2556191886110ba204c4aa8faf08760fa41c482ff090224dc49a89331216248c65c83391c063e0c1ed883b1072344c0ac81f3032219ac3cd8791150e2b3c7ec8c5a9f5f3ebc5c5495586462f0c5f28a9b14962b8c5cc8fc50cd6165c310843b07d22804491895d07b2255478dc811182118c662d88a10c62235c7e84efd9f8e3bf478d4a81871e2a047c18c729dfb16a42f4817910c2217477e907514062804503890b1122424c839909788763d661f48f58a12b176c5c6509392460c8c5f28a9b14962e6421d83e90712120c24083391c060f6c1ec8f8303760bcc05981f301b222dc47b88791f260a4283ad093087641d2849c1790bd241ce4309043971a176c5c44fc597ca36cc5cc4f31887620ea77ec1790bd2218477e8a0711223cc4795c5df17193bf61c7885d10c23bf4191883b1072344c3358671150e2b3c5c78be507d23cc4839879b126e228448588cd15020ce406681429dfb2174430843b171e2e643358dbb1f493b3e07e8bd89d970c8c1f88eca8bd317a4467cefd17e917a67678efd164a0e444678fc50bd1233e4678f2a9f8b16a41c886011a22113c7e24f8b9a622c82799ccef1ba13b3e0bc8f331406242c68b8ecf17ee2c945fa839110021c1c392872b17da2fcc4328f8a9d9f3b3c821508f91ee0a4280dc59d17ad1896312901aa00731cc44d8c5b10f21e6428d85649e97304c35d8c009e6310ec756c3e91d593b3e7988ecf1e66280c68b8a071122242c0bc83911002177439583911e96400c7c4c3e91f1141f61c48f4e9e673ccc5fb908f20f94246667872f13d22002847cfe917ed423684085bca0fb05e441d843b172221945f98dbb10222fc280dc13b0c1914ee306853b0c253cce0bc901b107610ec83e8c1f1736219460c8dbb1e65140e06c800b0162140c2e8508b8646347c4ae833d01b2002c09f85210c2541f683e8f309fab032c19d81f103fe3f546014fd18b023f420dfc1bf2113228446b508784921c1283ed01b107605e483e8dbb0bba42164088bd2a107090c1b4508182de0314076507d8bba400a839c32307d23ab41ed905b924624d280dc66d1fd22f62632c719045620046328ee2a00710ec7a54fe990263b927a5cbd510ca2e3273bc3231ced17a65fa85e9177539de1f98e769e6f15146394d8f98b6353647c829098cf07cc19d4a8186460fcc6c74a6586463fa20bcca6502f22d445a18c671682188c5408d4d200628026a6cb43168219ac79b4c6782f229945a88ab314362d0c58a860118ce3d2c5018a01140e245c49190030c6e18e480d8b350652112c1fb889b118e35341c1905b06b13536194844b1a9a0fde1fb82ad07b1353657a844b0c7218dc5598a1b1136231c404832906e60f0c1ac8b3920e2353282dd071104e0f6a80dc8911e3e2bd480d8808a09b113c2268c5aa0370dcc1d58eb11671400e6768cfd2006177c59f500396723bec57a4f4b82f22d446338b4320363cde759883b166a10ec4798b389e030ca47a54eb18876230a633c1791501251e38c822b18ce2002461c3ef037a120a371cab5002e006c00c899a82f329943718179166641cc59983f51d9237444f789210646251c5f583db027604fc80189fb112224f44fa891712162fe47018f83067229a40f98c051e6e30847728eb111862db408b83589d63) (q (ReplayFast.packedGroup 6 0xe2421d85a918f216a41c4843b15a628ec41d8d0b140628045f6890b19da32747c1906503e207cc300907e8c0f06fc0bc85e90b062fdc1fa8b2515a62a2c1918bf30c0e1d6c5dd8d111076344c41c8e3513de24841ed819118ae16b271ac79117e23744314881d17b935361fa8323071e0bec4838ccf124227ec1ed8dd1032218a48174d11977628046768dd10c521da481f8bdc92ab0794824475b8eb6255263ccd1118af1804772497992160ce24aac5a907ea2b4c51d8a8b064620ec5018a01121633b44918dd107ee0f6c1ec877f0ed21de40ae905d113e228c0318bed113604fc30288bb11fe256449f81e5052221e404286c317de1ccc36c81f1193a0e3c845494983fe40cc7e449438c7618f479d85b51d95227645188ff07ea0c8c63c4899920e333c65c89fb106e37443cc87d78c7618f44bc460782f217a40df858317e62fdc303875b9dca1a5e3b4903e8c63178c5e646078bd205e40df858310ea112c5af83ab089a2fcc5fb83f5164a2b4c51d8a8b064618c45008a0519da248c6e8877f0f021da43bc8bf117da2e9c396880b1f7a1ccc5f7881d17ba18bc5e68f3b113613e42bf891311ee15943628607203d13d6226844f07ea0c8c1c78a811cf2327419c904d20ba227c0f980cd0afe21fc27a90028c6f1de45f64631906e1de45f68fbd1015160e5928ad315160c8c1e8886110ba2e445f9843b07d20e2471a8937126a24cc485892319723e0c70183db07b220ec26fcd13107207cc0c882d318b61e446a641bf837e3bf40df89550bd205e42c190790c622cb47c5886b16362c8c2d48f4f06e6202c39e8b270ede137a318d0790b01160e2f481bf12aa05e4225843b162e2c6c1d5886b165a3fac40585831ba227bc65c88370f262ca439985fd8ef22c9a2c1cb2d0c461606591876909bf207459541bf92aa0fd42f4832302f2137c0df90790b0221ac2c186331ba227bc4908cb907b620ec6988d13107206442fe4583a0f22e2c1c48f4f1d35160683c83f50b0219c4337866d0b0618cc6e889ef197220e42feca83159616b619189ef12420f6416983db13ea242c52d80871142316c47f88cd206a166c807814303e640a22c1ce990b0320ec5008ced1ba218cc4c48bc30ed220745e0450389d21b7226ecc571ba106fe21d81bf1f5d0bee1c78d82837f21ac0df866d05122edc5658a830cda2f5419183f51ba227d448589ef124227dc6e1883505f613743c083231ba227bc49083f5089e0354337904d119219ac067814307be27d44858a5b208207942d6893e89bb0cf412f825b0d2e179c3ee8bae85f70c8c1fa8a5b0cd6327419c8f831fc617f2144c633176d096662b8338837f112c1fa8f291fee09644fc8843113a06fc3118f4d13de32e441b832313ea242c52d89f9108624f4490843b089a113c3ff82890b2e179c312893f0c1618c431b84c50eb60184776904c851320dc485843b089a113c1918bc31b761e642c141bf9e9a09644fc8843113a27bc65c8837124227d44b7890b11de10ec226844b089e0fd419184dd00ba01840fd8ecb0b02140c06785d30bce250c8268887111606fc46489631132239c34e8143004e16241ef879305f61f5c144823704c9250e3cc8bd48a0710ec226844f17861e643c9904d110e06fc45c89490d3a03642c28bb70b42140a2c0c44d089e18cc5e187990f26413444388b9129203645db85a10bb6140a26ec25913f2210c44e89ef197220dc19183f513ea242c52d89210b023f447ed805f01aa0cf40f981ff0bce137431b904c89bb25a44a1900f127e13742db4fdb906e0c8c1fa890b14b610ec226844f0bce18c631b8631175d3f4641b832314b610ec226844f178636ec3cc904d114223e446b8fd121521f4c34e45818c7216027a6ca7f0bce29ea44ecac70c6641b231bc799175d160631b86331e761e645e14259889a113c6e88e810c6e18cc3118a2f158e29fc5e187810ef2160479d8bbd0f3220dc5018a051bae22746e18e9310161f743998ba104b22efc27d86f09e53112c1fa8323071e3ca44fa89ef121632e45348339106e034c5ac8bc3177a0eac3c98bbf1e571ccc4054f2986460e3c829844d07ea374431b86330c4628bc5638a7f17861da43c08f3b11461e6447f883714062804485892318f3327483090a689bf25541fa88250bd20c8c0bc85a909be21d463c866b0ce219b47ba8f291e563f6c82b89f513de242c49083391e9a0f6a795c38917193ca61c7905706460e3c829866b07ea27d44fd890b1122296c4618abf14ee414263cc5a907ea0c8c7948c7920f220ec5018a0120fa242c6768dd10c3e415c2de837301960cf40ff880b0e7a2e4a63cc3f50646113c226843b1d76289c55f8a7715f60ec440587070e7a1cdc5c98b95171207fc35c8913114e41cc4fa89a512161b4c63c833c92271e9c27d89131a893ca61c78f2908763caa26fc5e912aa05e426f909f1dc942b63bf8a80a13f21ac84f50ab801202cc7658290a147096c3ee50998f021de484c8c72a13f19b484ecbd50ed23f1640e8bd2952b1de45834a5b805200ac19e49798f023cea2fec1f32081137e4aa84df0bfa28046768a951ba1255e2ed8ba48bfb255426f85fd007e00ec5438623150637442ce89f50d3325bc2e845fd94b620dc3cc883b089a113c6dd85e912aa137c0bc869908f616a41fa87ff0646) (ReplayFast.packedGroup 6 0x32243ae8b8d14722f3a3aec6790cee3e0c42f86670646254c6e38ccb0b2e2a0421d83e91fd6380c49b8935126607cc49f892319720f6486088390eba1e4c1488a9315b63f5a540c953172a1e4c5408f251d762d547b48e42950329dc55f8323194e20445cb86c1150224fc50190c099972e2c5df843b1fd61e4c66589329b8f217c4a986530d5a15f45c68bd108760bfc7f587150f26371c49c4c89971e3f6c21d8feb12a624cc6448be09c6b0c8c33e867b0ce62e3c5438acf08760fa41c48feb126e24d4499890b124632e470183391f060f6c860883903e6056462d87911fb117362e68c1b1c6a2f62824c4c909d53d4662d904d1d3538d63398be90cf619f44368f511806294c5758aa30cce0c8c4798b6b08960ddc71a890718c632e41ac90c1219538d639081ff14a62bac55183230676032c8098bc701a638d45888c5b039e422474d50138c8616f27a8c8f312a62dac606844b06ee3d422e6c5cd20c13ece3b38bd28b9b21b447990491f660ddc43688f320921ffc2e690c9210922c6458867e9f672d84408876716c91736191867d0cf619cc7d9844b1b7a404c501891706b23b8c01d85cd01fe089c111893f1fee1aec3638ad718b9404e339901318c1432e62d85cd01fe3f2446d504990da23cc23d9049071e0ddc7ad86731f654126436895311e60c8c8248a031216245c65390cb219a112c771822b17a1433643688f316b5432e48b867d0cf619cc83e8ff71f66112c1ac8ee30076173407f82270446222c2c1893ea093204443688f3209219cc5e9879118c22d6a824cff70f2231847d9c81316b93e965f2825d8ce62f520f3c75f0bd2079c12e8c1b20762e7212ec25d20763ecc5c987671f493ece81d885f0d9a41247d9503b871240ea7d9cfb31009412642f835110120dcc81d8f251ef23b3e2f18b8c8a3b17bc5c5425d90be2e6421d83e90712342c41d8bff1406281c4858dd71122380c240825d04aa20143998c091b4a3c6a0f3c75f0bd241240f3886d064623cc5b5844b06ee3acc501891706b220241e18ecf1621079e0f388110a3a280c48b881110da432c8648bd2a19723cc23d832321961d9c5b0844b06ee0d6407e8fb4a19723cc1918b6508960ddc1ac880901fa0f0c585451d90da432a0f3c86d1022433c4098a031bae2814500881110da434428e8923064623cc86687910eda2f447b587151e8e1b046d2822514de2d5c50f8ab716ba244c7d582290ed6079c44f8f7b089e0fcc1ed451d9406280450290d11bae245c408886d0ffe23cc19190cd0f22434c22583771ed60d647718dbd17562b6c5498be101fe040428e50d396ae2d8c3968df0a1a321b44a9451d844e088c7c9851d18b9433e75c909f0e6632aa866cc071ed62d9284fc8371b761e4c603504998362f54436881118220c8c824909f17fe1aec4b28a01219723cc75c509f90da41244088c111e8e254c604475f8ebe40d65908b2f0bc22c727e6c5d7163d137e26f8fea8ebf42bc81a85e90ebe3f3484f50898afa1ad271acf831fc638d2540cc5b0ed62a027e6d0891f9943263b38bcea18b07fc1334fcd872229d44ee8cb913be347c7dd90850f2220e47e690c51745431e05280a30fb943162f68bb69f9b194c1918ca710262b2c5418bcb0ed619dc79d83f31f99430e5d685ed1781430622690bf8f3620e2844c5e1211142f680281ff15ad42ee57f90b9839e0ea425850898ce6204c5d2475fa1121d7c5eb50b78bde2c3a85ac1750d6d1d7e8448bb115ce2a7c52783231022204c6098be71b761e442ce8a031402281449f892312ba3e4c3b686c90ed6147485a8f3b113621e409f875f07c142d619183f302760f7c3afc75f0c2514762bf84f90a3a1592844d08910220e4453a89dd197236ec5e95089872229d44ee8cb91b76422272fc5d71cbd42262f08f40813b027484450b3806200d451886530b85027605480ad013a1ada858c5e1175942be5ea90a7975e178460c4f89a0662e6421d8ad11076280c503890b1f11427e5eb867310262f9a845c033006a1b72844c0a9015a1ad283fc6530b7941f64098ace912b2254013507390262ee2830d06117a941b6135826705920c12830c6732081415e309860b027e04ec3138c6aa0a715f435b502986460fcc81450519786175c5ea50498b3a41064098be4a07f2e242f08b8ca07710ec7f58f6d107540d65ec8bb30bc2307a819c39107122e6a809c7911fef204c7d144df926e24d4499890b124632e47c18e0307b6137c1ec4feb87d23e127edcb8f1fa328e45ef4fbd8bca2f527c4c8911f113ebe0ef82909f1330647c48b989f171cdc405469b8d36120a7a7c3951d613a6e3cd82f51d353d3631c8f2987f220a22f4c5e91ec53bf615883049ddb09a413382af06093a6e6e988389d33176c59f4e358ef631ca6a6c395037a121a63cc22b1dc5089636282250dd9315e4088b488eb7132c2a384ea8c0f1de460245e982f23d9a028c0510269160e363887e837f0b2c1344179864605e42f481bf151628ec5698b250b062fdc1fa860710d62e4421d83890eb62eec62b883b1a2620e481d8d4d18f227d44f789fb121624844488fe307b6120c0c88d11a112070263ccad307122a2c6e88629202628e464e8f5d17d9315e1c483f50646280c5008a07121633b449188911fc637441ed84830c5218ec0c290088eb7))) (q (q (ReplayFast.packedGroup 6 0x23fc47d84bf010d3f5e0f981df04c53eae1fa83230d222a6c5258ae31f4a20ec5018a0119da248c6e883f707b20f6c7d58f8987120ddc7c44fab82ba151445189bb113e242c1fa832314d2327419c878703e602cc3ab887f1f563fbc82e4fa5889610ec7c4cb671732131643688f28207079c2f484c5020536fe33c867707ea0c8c6e887810c0618b431783db18e624a462d8a072181145e1fa8323124232e41ed90c11a26064481744c5898a36fc5eb8673098a36fc28b8be69eff3cec814825f21453b2e226844f114e3a6e4af85d5009538d6464832300be14fc2db80cf1fb2050c0f283de9b8f1da46094dbf87ea0c8c1c8872b14ea277c4f289dd19da347c4918dc3197237443c08a5b066e430473b877f0ed207cc6df83d907b620e47978191201242945674dbf9cee0c8c1fa8a5b106a431c44d889d11ee180c80f4aa187b21d4c41c48bf93be33b46e883f50a8a347c1c88e7712462444227844d1e7619dc81088b4898b131460c44f586460fd42da8338898b0e446e3905107220c8c1fa83390196404c7d2410383ce040c81984f5207638d45cd8abf14ea277465c883b098a20da27acf891831040e0f383f5064617a434890af020613d441d8a03140223bc4858d1719da248c6e8878107b20f6c3bf8769117e057419183f514b6327419c8a7503e207cc5738aa118e6226c442896111ee22f436c82910e0e020404282f51d360b3c804804b04d218a40248fda89eb13d445fc39117ad13d627a8a031a2e29d45eb44f59c6a20dc5658bd7098b1e643c98f830646329c226844b0e5629d44ef89e519da33ec6e88e770efe1f5444f8f3b097f239c01c8f7e820717a40f390af07ea0c8c27a8391071e0ddc5278a9f15ce2c3c0e784bf1076280c5008ced124637443c083d907b61dfc3b4815d18e6226c60988bf1b7e25bc2ce813d027e24fc08181e50ba2130c43c44bf89ea0e445738a9f149e12fc4838ccf197227ec41b8dbb1ba21e043cc8c131e6636fa25fc44d09ea0e441c78b0f15ce2a7c5748a4f06e60fd419184c5178a165425f8a03140228144b78ced1246370c6e887810d9618f431d87690f32221445188cd11fe16d4314833d0646097c0f9825b05221f741ef855720e2174225fc595106e36ec3c987991fae12fa365c7d71ba112fe82683f506463b2c19e81f303fe250c6e889f512d224fc2db84bf0d95250e31e863b1e75131627a8391071e2c3c5738a9f15d2293c1b983f5064616a44a18be7098a28045028ced1246370c6e887810c5a18bc799889b110a1e6447b88bd20060cf406c80091fe9400e12f825b0fba15fc5d844c58b3a20dc6dd87930f3213147ebc0cb00a1131682683f506463b2c19e81f303fe3ccc6e889f513de24fc49e86cb098a182a799c62d0c5e3cea4a1c3910a2f1da482244f587ea0c8c71a833909ea145c41d8a031402345c6768a751ba216d45e24517a0c2250c2ce8f330a2e280c5008d1719da29d46e8862917893cce5738ac714ea18a47994517906e1e6464e81f31f060c8c1fa8339194e1de48268fd714ea2f147f180cf0c523cec43d8dd10a2e27bc49e860a9faf20dc3cc904d11f21e4c6dd844d089e0c8c1fa8339194e277c4f28ced12ca374436584c31cee18b43e98a852005250e2268f830646329c4a18a031402345c676892314ea37445738bc50c7a18ec3b4889c92871134225844f20c220dc6dd89430f263f5a830ca9f0bae29fa7ebcc9d03e63e0c573908514ea08dc4ef8fd711c9250e41b87991b7611342278c9d03e63e0c19183f50672329c8268fd713be29d45e28fe312863f646e8892913f53f5e19183f5067233b44918dd11cee3f6271ac907199e32e44fd89e9107620dc6dd8dd10f0229d43cc8c130efe293c54f8ae71e7618bc6dfc81d17cd13d61fa83230d220ce4065901309ea20ec5008ced20d513d619183f5067232740f98f83194e16a46df8a031402281468b8ced14ea374454f8ae717ce39dc316889b110a23dc45e8bb1150a13d406c4dbf889a112c64e81f31f060c8c1fa83390b521de441b8dbb0f261e647eb8e350b3a41844728237210a413401f803b153e17446df8a74a10b027c0518ae70e5629d46568268a0c322e447c82911fb60f7c4928927127e256c36584c50c253f6e09f813b01b138d664e81f31f060c8c1fa833917ce38d453a8e771e653f5e41b87991b7611342278c9d03e63e0c19183f50672329c73c80cd1c6a167483789f513de345c49e8a75153e2b9c4458f3b10fe18b4739488f911e14527b4c097021d38d6226844f17ce2a1c5678a75209a277c4918fd88ebf1d7c5ea4dc7999e27a44008d838e5e2eba3afc5e1175d137e68b880083cf17a43af81e71662137c4098b23199719cc590475d839e1ac22e6c38b1b05137e42f890916422cb426f8b1b07d210ec191883b1402248c1ed83d9140e2244501890b10be299c34883391c06120c24080cb02b202cc0ed82a9030a0bdc83f8b1f0b2a034c49f8af3038221dc78f88d3162e238c11a8dde89bf217c19188f3162e112c590885f11e62c5c4088b2b1b76280c48b84df12120d6226fc85f11e62c5c07e8efb15e5079e3af83230bd2079c2e6875d15462bac60d8b9d08760fa41c484de8ebb418442f88131c6a2a043ae8d1f126a2e34644c43b1fd52a061c4838f06ee3d6a3aece3510be) (ReplayFast.packedGroup 6 0x2e041837307120e3c1bb816b07ea0c8c7eb800b13ea27bc4908cb907b20f6c86088391a2606443c885ad18b6165c47c893f03ca1e04148400b81060e241bb8fd706e60e3c0b583f506461a446e887811b7e18ec31e8769110a018c639889b119a258c654867d0cf6165462d879b05ea43045018a01140a375c49f89231b860f641ed87db059e050c00588d10e2a1f7437884fd009505ae12e816b157e25ec555425d944e284c12e8a1e82d7146c34884f5140220e43bc816b128513d61fa832319da248c6e887811b7e0f6c3bf825b82ba41720b5c97b1ffa202a041c25b02d61b2c1fa8323010614fc0b586cb0a2e241c27a45179ba218f43c0863b114623fc1fa87690c520c8c4908cb90a2e0f648608005052113d60b584f51ba1020e041807f010a19dc818416b8d96096c0b546cb8ffe0c8c6de8ca706a2347c7fa89351911096e3bc8ad704b62b6c4a9873310da2afc6448937121617167b28c9c84b71c543c98ca3218d05ae1fa83230d2205ac12d853f93ea27bc4fd890b122e248465c8891193a3e0c1ec83db218220e464481f303221e4414888ff010e00ec1ac8fd684b741943398a831b7d05ae33b8d1319c24192030c11f04ae096c19183f50b8a27d44858a5b13de24844fc86cb071e10ec226844b1fae12fc4a1877f0f021da429f80610cee413479d88f901aa42a409d816a80c31a4436585c513ea27dc6e189ef124210ec2258fd7097e1e043bf832307ea242c52d838f106a1f5c33d80611efd1f5e225843b195114fe21d844b097e3f5c333861f0fae19ec7a88f7480c3113c22688871326222c19183f51216296c3eb904d12d219fc2ca893f1d9614fc03085b71fde1b24067887e80c3018471a46cb887611342258ff51fae12fc2e289f513de242c4908fe31f061dfc3b48f3b0cee22722e2c43b089612fc7eb8ff50d9619ec8668f7484b710ec2258257023e17141c7825b157e2aac12e8ab684b710ec225838f0a360dcc41a866707ea0c8c4a188991d263d6c4fa89f71216370c65486731542404c32180cb067a096c3ee87690afa39cc43686ac9eb7112c21d8ff50cce1a446e887810c3e1dfc3b484c30c5e2a847398f5190da1d72739c43b1b1f20745cb45c5823e10ec225825707ea0c8c7fa8fd7097e22642e289f512160ce40659013154219dc339904d215a32a65c6886d1eb52a865c78a85898a2d722e2c44b087612fc7eb8ff5089a0fd419186911ba21e043bf8769098618bc73b815d120e24841ef87d90cf6413447c829103ca171446d497b90da3bea4a1cafb10da408a44ccb8b098a2d623eccfc51795130e82e86771e75095e08f8fa515c6292c54d82571f120fd419184c313ea27bc48589211972327419c8f8307b20f6c41c8d1303e6033c0c882d31116021c43f88ff2001130e1fa83231ba218ec31e8ca9114631cc4dd84c30f0e29a4483892119720f641ed88391a260644304c2d318b5130e191825f12163fbc19c80cf206d097e4928a031541095e7c4825684bb21b478f425797862b8c5258a9b07ea0c8c348825713ea27bc48589211972327419c8f8307b20f6c41c8d1303e6032c059819105a6222c043887f202623fc5f282910c123fb212bcae314960974832411f87ea0c8c3488fab2076047c41d8a03140228144858dd719da248c6e18a5b1ba21e041ec83db0efe1de43b4815d0fb222144518c731136095c46688ff12c20ddc7eb825f0c52130c3ed82911f6e02043cd82cf127e050c00588d10e2a1bc47a8850f00951f6e48581f303ca0cf42d7893e8987020c04290ab0285097e81d83771fae05743ec889b1bae0c8c34884c320ba1c543c9822504bd1f6603b807900f62afc25f8ad710da3dac4a98f9e84af242c19183f5067232740f981f102ba296c4778691110a228c63988bd11fe25841488081010a1e6c17a82cf201218a47ed82570e0e1f7413480490095095e36c880510da2e4a08fcfab04ae27bc65c88370f26047c81d87790985146e53b886d208d095e08f8373089a112c81d83f5064637443c0877f0ef21da47eb8ff5097e095c3178f331146226c3cc88ff106e3a4c2618a031402375c491822505220f7c12fc13f0c0a21e4361893e84af40ec22583f50ef212fc7fa8fd70ed21dfc3c08dd1023e1134227825f0c7a250c44c88851146233447f8799106e28146e18a011246280c6eb837320760c8c74984c3044a0a441ef8143019e0cf412b825b0de2155c3ee425fa07612fc7fa8fd706e60c8c348905d02ce057474984c30f2620dc5018a011216375c491833d044a0f7c12f8d8e89870e3c1b984c31f69097e12d81f304be0e3c3ff83230d221e6441b8a01140a248c6e183df0fba0a442bf88ff12f617fa261c80b10da3ec208fc44d0896113c81d83f506463f5c7fa84bf023e27d44f7890b124224f465c8c9d06723e0c41b8dbb03e61e6462d88f905220f7c0ac80b318e63f6443d862d1ef639ca25fcabf098a2ada08fc3f50ed21dfc6e887812076112c7fa8fd7089a0c8c25f8f3b110a227c4518799117a239c47f88371406280450288ef1216248c64e8339113a07cc542862910fe03642d1851b127e130c3618565046e1f643ed811f04d13fd650f84c5144d3f5e53b84c514dd12fe226844b089e0c8c73b815d121a241c67d892119720f7c41b87930f321f543e88fd70522)) (q (ReplayFast.packedGroup 6 0x39dc45a8f33098607c445f891309e9264e08181e5087611343e78993071e0fd4191890d120e333c67d892113f627a46e88545136e293c5738bb1180201240ff876f0e4e1e14133826b1dfa240448188f718e605747d783de936f0fd44888f8d1751264e1c78a691802250e2f28bce915b040c2f4886f03ca112c21a84a1115a23444a189491f1a277c4becced1a3e41ba4a4cb6921722c3a4a1c373072212c40e78b0e91a32d5c85c8afc915b42ec5ac44c38a8a228c26189bb106e1d3c3c344a1894217f62fc85fc913b2ec45d588998e3220023edcbb10bfb178c5eb44a197620f5e2f28ba283cb040c2f481e507ae21a42258b6b087623cc5ce43d787ae17f421d84a107ce21a422590b31a4e22643ed8ebb172a3c94402838f0e7a2e4c0ff8e03121a320441ad063105b13442dd47db90d20274664858d0d6e127440445fd8876112c1eb85fc8faf0af436c43d790d210ec1918d2707ae3aec5ca8f25100a0e3c069873d17262e240ff84d70ec30cec365ccbf20c50f5e4348d270876112c19188f314de287c55b8b63102620445508b650b2e1b043ce8f4711b624fc33b8673120e260c4db904d15023e0c7f18c730c4e14643b083d70c2117f64348d4b113117ee27388888b5b19dc41b44a18ca6195c3238065146233245c541e58876112c21a8103064617a40f2842314a22ba460f8b9b10c616b41f38cc90cae163435686b70cce12840e787f1161e1e3467982fa8b5b2ba4528886316d220c432c8bb1062a12bc1d490b680a3073c1d484b5057e10c40bd80508a7f163435b453b839e0ea409a44f59fa62e52211c5ed0bae2e8a1f8cbdf0ce62f3a1eac5970c19079621d844b086a040c2f481e514a22ba460f8bc516d22e6c43186530b7a366c66484230b1a1adc24e81cf06d6030c07641e58876040c2f4839103ca199c1ea8bc7159228c45c5886307e224445de84f5105a33242c686ac87e32f1c1f383f307e213d45de8a2f14fe2b1c409881117722f0433b87711e7513d6431843b171628c45648a2f14fe2b1c1c8844f086a20444098bc1177220c433b8659062a12cc35487f50e0e1cc44008f95177d0f56333839108760c8c1ea84f50a7e14ec400872f176514ee1c8832313be347c29d83388a7f0e44431865321660274356858d0b7a33240658b8921220ce21eac43b089610d41ea453b8196404c28dcbe90ce62f621eac3e707a907961c88103064617a40f28aeb158e218c3298f210a3620c21e9c9df100107961c8843b089610d408185e903ca0f4c5e38ac914622d645c58863102214ec2108cc90cb2163435b86ad093a12841b48d790fe21bdc17585790f9914ee43188310cb20c5425986a90fe21fd43c6870715b90f4e1c8843b089610d408183230bd20f4427a851b16d62e7443783d31622073c1d484b5057e10c432a80e70d6e1ac4809812f0b16042c347451b90c6194c859809d1f9e16f450180cb02f620dc19c878d199e27a440087070fda1fac15f858d00e913d621d844b086a0f561ea81e716d62e74588886f21710f562f283d487a717e45d942f5862a1fc20f2c3910876112c21a83e705ea0f4c0f28d1710021cbc27a8e6b0bf913d627a865317650f560f38bd887a7294c0f38a2e85eb2a8c53f81e790c6352a0f2ca03106e260c1ea83f107e60f9c1c8843b089a112c22784350d220bd42fe81e510021cbc28d853f1e76221c29d897d0b3a17ea0f2c3e705ea280c41b898307aa0fc41f983910646277c68f81e503ce413479d88b90a7616942d180d918ce21ea0f3c55d0c26183c2ce861f1b362f620f2c9df1a3e10d4225843b07ce0bd42fe8a03106e0e4419181e50b5a0f4c0f38d9b1fa917f65e38aff16b22e2c43190b88b5b0f9c0f285e109e916062f08bb287a73fdc5ec42f5940620dc4c183d507e20fcc1f38391089a113c3e783d3100217e438c82f50a7e3cec44389c30b5914fe3d1853e85eb0bd428dc1e509e90f4e501883713060f4c1ea83f107e6113422787cf0646277428d8581209a3cec44389c30a761fdc2d285a310f607cc4568f8f0b5b1eac28c85450c1d160650188370f4617e429fcf411765146e17a81e507ce17e427acd9b17650bd68398bc683cf16f40f2c6530c862fa2081c5e903ce002c59682f514ce2abc1fa832303ca146c41d90c11072344c3c88b2b020627d44f7890b12420f641ed819109e9146e5008ced1ba218a42c044f598b6232447c8517067a40a40678ccb028512fe643833883cb299c50b8aaf07ea0c8c34884bf165e079427a8a01218220e468987911656040c4fa89ef121624841ec83db0322228404388bd11fe145c64e833d06e602cc0ac80d910120e2c4368b1a8a2f076c15482908207299c50b8aaf1b7e040a0f2ca17155e0fd4191883b140628044858ced124637443c083d907b605743bf877920ba22144518605117a238449f81e50406327419e81211fb512fe50b8aaf0d2212fc41d88390f222cac5908673020512fe1fa8323140628044858ced124637443c083d907b61dfc3bc815d110a228c82e88bd11c2181449f81e504060cdc19e83931fb50bd6225843b162e2c6c262903484bb077410142578bfa2cb208fcb1d0bc22c82081c81d1645020e58f85d7164101860f8907a8017079c2f48103023e095c030808307120ddc7fa84bf0ef2002a0b5c94918b5) (ReplayFast.packedGroup 6 0xffc1908375006200bc0128359208e03fc096887b0362120c49b890b1fde3f843d586ff0efe4262817c3ff08820c841ba8a03140e39ce485891711220cdc1ab825508fd39ae314867320ee3612524c92b145228842208015002600447fb8a1520c240d41e289851c2a28c42ca832106ea01b4019885f1492265c1158357122a259435c8e6a949300540098011100a39cc817406b802a004c0088ff7142a418481a83c5130a2884190892b14520dd421e82f3044e0d5c48b893700d6296423f89d1149200440098015125628a451083751fee285481a83c5130a0c8411390098ce6377a23fc3ff090101ae510892b145210f41ba8321002a004c0088ff7142a418481a83c5130a089c1ab8917126e0bcc70a806b006200bc036885308fe04b470c86b1101e2064331447f802a004c00881b108fe0ffc80450619c2a28c400a80130022175c4df505f86420dd421f810106b140b60fd902c9fc30ff47f04d8d86ea10dc6c6504f8f2220e2823ca21064224ac5148375002a004c00880f306b240de21b84411302206c52c5035806200bc0088131026a40c60ce8110a03f20ec68988b0a00717944ed4ff78022004c00a8ff5a03e28d21e3c743078d266e40488050e820f1a495c99b1256422c5204fed8f46229a7dac03500661c1c36d492b802a004c0088fb51255114e2298359032a20ea7e7c0b302813ed600a801300221dbc40f899e9f5f3ed451e40f988a603e41ac492b902a2742203c407110a24aa4cdc99b002a004c0088fce9493204c4bf4a258026004400a8f7e9337004400980151f5e27445248a591442266c51e8a250bbe276a512ca15006200bc00883c3026a04c40e281109337289422583291fda004c00880151fea266c8188ff71332400c4b289151f4a0d62801c013002200544309003205f20444cf50038d761b04520895314893fde1e190349fdb3fdc8594faf944a2924510902f1f5e28748018fed14a1400e5108a491f5e287401880150026004401990029f5f296422583291422283401283f520623ebc19c8907121632e4631892113ea20e47598d1306b239f41ed83f71ba20654453854502ba226a7d7c3f508960ca45088a0d1f5e37446be89f513de245c65c892106b23acc68983db0162045c0c685c902093ebe00a80130022187c2da8faea06b00c40178912a06300c4017837306f2244c50a502f949229645128a21089600540098011147a40bc4cd8fb51ba227bc65c8d3113b540be0188015002600440198fed069626fc1da85f71331408e1a5848b0699400e1a583b520062662810c91b06b5407e2ec8f7ea013203c4e84fcf937e3f3c51a50039c2a17c451850018786325a7fec5d314693f3e01a8031002a004c00885d71f9d3fb601880331fd9292600880150026205c524880f13a200d401986dd0ede29027fbc015002600442ca89da9a0708ac1c28d0314e93fd60188033083e0d327f6c3b706953f8e3c786c119b539ee2278e7a9fb31e6433d883e823304642414161890e05842404fd7847a117c1b74d9b806a00cc6cd4fd588a239f441c4fcf8b7e27627dac0150026004430f86331f5f38144ec4fab93323e9607e89da823306c40798031005e04640968a149f2b11041ab4f89839e12d27c1c9bf0bae276a7bfce1513b13dee35e86bf10f13dd61e288089ed70054009801110d238d27adc7850d7a1afc6354f5183fe39aa7a0c2ff13fd3c864368d209dfb13f46f94ecb877a2852751c135026206740ea4e73802a004c00887330e6e29043b380229cd7140c5204e358ef2008a6dfc0d51b7b136426a8c6a9b371de436e8a409a0308ac361835b01fe21fa679c3bd199703a41a44ca989fe140462e4427884a109c03a4ca392361ff264ac5e3162532261788ea2990f0d6463dcc7b122931c61f789ea98cf066c3574aa185fe1cac3ee4a81880206e42444a5b8ff20cda0d0c1a103a1273656a8019002e273250bc22113f9270e35f832512c926de1d28368932700fc639855f1293065c62d4911819a0c9c19c40d187fe0e2c48589a5067e0cdc06880cd0ff20c9436987830f0a134c63548d190d6413a45ac5bd0b7e05fc680489d9dae325229dc6c118e1130e36a855089431c9440041e58032006c0214051820617a41e881e5104a130c215886f07ea112c21a809d094214ec456805116d114ee25081030bd20f440f28825098610ac437809d07ea112c21a8b6100a314ec02888b48a77264c250c1030bd20f440f28825098610ac437809d089610d4250853b16d20144587453b8942040c2f483d103ca2094261842b10de112c21a853b1a1e17b45ab88d115f914ee1c884a1020617a41e881e5104a130c215886f07ea112c21a83231a1e244444e89f51216345c19c8f8d01962d5c29d8afc9227073c09a491188562d6457f88d18752073c25a8135057e244244ec39107a22094215844b11a2333c4f48f8d16ae2bf444e83a9039e3f4c09a82c1122305ec21848d19ba20fd430f839120bd22fe33b8d448987130c21d844b086a040c2f488bf11a22e6c437894891a310ec2258435020617a42f68b8910de234245fc4c30be217bc5d848b5961e2c1c456c391122113d63d686fe898707941fa843b089e040c3e785e90d2222b48198abf14ee2e6c513891117262e247c6872f13be27746768d1f124632e46e88c9d1f06))))) (q (q (q (ReplayFast.packedGroup 6 0xd326f3cde715b143263968d5980920e546ac50bf813a217c6c08ae8a1771e4445550b9888231fa629c73518a542de17f8488a1670d2c0618e28a15f0ac4240427586e209d41b550ad836a120a855c9df13ba257465c860b0ea220da854cae90bc22b32852c9b1140a36ba851c1e10905379e42f8de6a1332594848c91518fd422e2ce8ef71419422609a813301860442842c0e90b7941ee36987f9067541de1f78b52a0e72d4c5c38ae116fd416e1b6841506d527fe21b832913fe416c1ec506f868e41ae208841300e9419616590bea0c31cec660504790521dfc1fc889aa06f0eec1de804ca06b1de45b04fa98b463ea20b6c61d1042066c0b6814e9ddf184c305818f02ba3bba807c9a51216296c36950038e723ff611f86fe9fef21ac18a84ae9feb2d943b48b669fc3215467b4fdd9572006400b801b13a93ed618b87f49f5f20e468984d9059a316a7d5c063137a1e1a7d2c6d114b5266655680190036005c4cc4f8386420dd41ab4f7f913a0d5c1ac822b01fa2c227b5cb15168e2cd45a58b3913d62cda44ecbd118f22dd217ec2fd18e90046008889c884f004421341e58022079245ac01111693b2e0088fdc9a7f004469f409180220242047c011011d010e008804281270044049404580220112023c011008d29e60088a788cb7004432d465980221962714c0111c5133260088cc880eb004403a4eaf8ce620da717c5470a610c7615f831c9c2705c40a74dfd8d8224fa635c2a30585290615c829a947b107c24a8175069128960ba84b292930dec1908e2f100111761d9845c8ab315644a441fd8cfa111441f41f583fa07d46354a15802201140218321064627546fe8980804b07e4192833a802b0e9c1b74013875e3962008c015002600445128f83144a3ff451e80252116290400a80130022202442f8a14804b28940128015002600441d889990bb2276a702c743193d137626e8c9c9b3719cc5684d6f8346043a6b5c6731b75296639c8d3294a3217c4024a4d87f6080419f4199827a10e40cc4a458cf220ea518c67b1a8928b60e484b494531e7441c4a2189a61af43694a1d85e21202446c0f3111928662c587ea942b3dac4e84a11888a31d2506c673107526fe2318e4692571b0c362887e89b306240c5883a882b0ba412642c98756330a0f0cced12690466110837080db1d4c1ec403583921aba018c2d5006100ce0f081d9066d00c61648480805f02c463540258022004c00a802f143a288408c8329130210544e884d9125628a4018803300da29642208025147a0d2c1a68faf07ce20a44fa89fb1a2e22444df848314a206f476540258022004c00a802f143a288408c8329130210544e88a15005e28740188033069a0f9c1a5892b145228840368a5908820044009801502320ca44c0841513a20cac19687f909b228445068025143220a44fa89ef13f6375c68b8cb9112226fc68988391076120c2408a51059a062c1dd88691a4e00d45228c5b130a265c43d8d6f0dde13dc5164a19805e28740188033069a0f9c1a58a1914a20ef400a801100263fd44cc4a198022004c00a802f143a288408c8329130210544e8861f1c0a28c431d863d125628a40368a59088213645088a0d004a26fc4ee89e91972224441c8d131076120c24082cd03160ac463a406d8022004c00a8a2102320ca40364415806200cc20a834c942b366c0114119802a004c0088119144224ac81b8a288233046426cc02f143a0dcc7574119805e28744958a290062005400980110066046448a8919122e246c68e8967136224dc4f489bf14a20d2c1a683bb077a0f9c4c289990906120417982ff05f206d40de81b9149a28f452288691ad6349c4cb803514821ae47bf8a11141a009437786ed0ac2316c63984d920c607d42a2900f023a16da01ac0350066384a4dfc031006600bc50e834b002a004c00888011f6a28641dc9003133104665108015002600441ac8119126e345c7d589bf005e2874018801500260044019834b1f4a28541dc898510023ed63928fb514813e965108015002600447d24fab94420d640178a1d00620054009801100660d2c1de8faa9f0318a44144f5190ba349a08cca2106b200bc50e892b145200c4019834d07ce0462522c02f143a24ac5148a2100620054009801100660d2c1a683bb07ce2614240822b05fe29145268f1390d2349a70cca031ad1385617f85850fb928d61fd8f80855f0fec19b82af090100be008801500263dfc51a802f0ba628f2524c6331ba1270646f8202932b157c37547ab926a33b46c2402f80220054009802f13b501ae3fe822b1e2500be0358a59101e01ac52c8015002600444e8802f125628a451080150026004421b806d90362602017c92b14520ffc830806b14b2214c00a801300223fdc50a9035078a261470a8a2106420dd4018802f00da120c0d8812d01e638644ca816b8c3e1ac2036c3ff002a01b4019893712163d4419b406b80d6005400980111fee28548309035078a261470a8a310b2a2884190892b14520dd42208a4913a240bc41c8d131c7e05ac3d5835682d728445068c5b12e60ffc0128915122e33b468f8965126e20a419b874f02d611fc3ea82b30c761e1a3d5c015002600447fb8a15206a0f144c28a21045629141118221142228344958a29088240bc6898e3f010e270462d88390f1a) (q (ReplayFast.packedGroup 6 0x46863ce89f11b49467e6768cb2a33b0bfc6a6519b94721ae467c4f438dfe3d0c38151998ede2f3a86cc58b1d4d3cce4ef89dd19da32e486090d91e661e642d64f33889e1e0479988a7208d43664ee8cb92182277c67687811076344c33c88a718b6436482351978ef22f3a0efc43703bd465604c8ec50a0e1c128c9c24704721d228c8c6af0fcb1f94358518f8f3a2f428c6c76917a5462e206840b00e9106620c841700e946263bc8bd8879b0d1c1e6834ca30f1dbc5e9518588ae0da28c1cb21072e2e328c0c4fd0ce62e926bfc8391a2635fa857c2b5215d45fe1be832b04463e528bed17d164e1c645fd517d8e161c94594503798061c94598406580ca40da837c06520dd00460328010884f019421341e580ca079245ac065116934fe0328d3e8033019400c401780ca005a00dc0650035196e032865a9c630194718465980ca1962664c0651991161e0328586809b0194026404f80ca013a647c065191d01d60328074a2f7019476580170036006402387008c970194327864b00e945e60bb8ccaa2ef0e3462a4139913e04e444551758716244282cc065003641628b9c5750af236da8b8c5d717b545be60e8441173145b65af822b17dd077e1c081de8a9b1ac435a854d0b21077e0ef8800a0d70194835516b858205fc21751699172235282ac06500364152880c06506da1c0c88086fea2cf08541a551658ed2301a8b1c0650ca2195403a483f888220fa8b0c5eb15f1457e0328019002e006c4c0512d878239645a588091d2e2184896515d8bb62d0a8adc22b0e361bba72cc3c110d63962298c56f099a14c28acc73b0dfd455e04a80990a0e455600f810ea227068c889515382ea07428a8c7310dfd453e8968b4aa29b1e745a4514ba2862d328a4c5e1167544b68968b44a25306b4894514790de394a8a2c3ef1f01238e47188dca2872cec2f08b3ea283073c35a513f8ed22d22847c8f71135077e4f4889113ba318c4ef892319da0fbc1948cfd0f023b8c1ed83d90a8a05743b4889b0062077c8474fcf8c22182c0c88fce86130c243f8513d862a12da89dc06505ea196289cca0118c10d7e225832906bd041e083808ea26f072435851358d461fc2899c23d1ae544c612486fea25f25945008840a25b1de45a7512b8cfa20ec0c985d0a2531a04371512799c23cc2892ccb9127a20ec41b860b05b215746bf51238ede2d22890cb3706522cd26cec3751b39447e5cc911d8ef22e4a88dcb7b03fe2c6254eca9d162d44661ba8389162d3dae59c8b3707de3daa88bcb81222b1de45bd5113818e053a888c37f086e230a887c77916954436032801703c9442e35c86eb0e1e1c24596498993122eec3148bdca213409c6f95107847a0da27f5ca391a463faa882ccf91471440e03280190036005c4e851018352323a87fc85121f543f65e790fb8ef22f5287cc2eb1d9542e62f58b009d9701947654f0b9e16300a028c33300a13f8e38a8fe28017094c00541039066040a0bcc33302f11f261bf90b88f8f1f1c04c87c8a0af165c82b405184a60142005c833001507d601581f49a071c646814ca9807e32a2081c333020505e641981789f1f00f47c74f9f94863e7a51ac38914693b363978ecc9b631b046d850f78e263bf2801c7b92005156605285589faf0e9c7eb4955855a2552806c2e3201929060f58a40a1eb301c3b48c08a1e71de460450f180ca006400b801b132d43be3bc8b2c93af019400c80170036275a785cf0b182935be0638d6e94f3019400b801b003229e2876cb2f0482302a696c0651a593b2e00c8ecaa1d70e7c2318368958b112c771406580ca2b12874c01d041e38a2873c3ff1bdf0dd46f750e5866e0cfc19380d8a1c7033419d4069a0ca01a2870c049072a09aa86fc66d1b7543762368368a17f38a4859801d20b542a639e8ca4a043034c1bc83389e930fbc7a04e958882324c6b2466f8cde35126f3c0e91b8b0ee41a54dab87660d1a6c0c4411f05334e1108cd298d340844da4c3d90d63d4a578c8551df52bb607485c095d308e41b44ae5886e36aa56ac48309120b2c1814acd86420d6a564c4631ae529863d4883905aa211a032c06514c22b52560c3211d292af677d8d2101d92ae66ec883e956b37d441c4ab1821e416a472c8e5046d2ab615882b50911211e35c86ec815b07a410d40a9872e1282053c77b114e05843be409d88821ae4387822b1c6e1bb2046c22b135d022e3358d6481131d0c66040698f361f72032cac500ca42a2033c163090501965668ae9157a2b0404e885315e210ec0548065015a371456486af0cce21a457290bf15da0fbc41d8a071122019c0348ab105fe3d642408ab5014e211c5564069813a21a457283af1d2e379a033cae9157a2b0404e885315e210ec0548065015a371456486af0cce42fc576883b1406245c485808d01121a3c80980cb07de022c55c832900ce3d243714067957211ec0338069108e30f485c8aac95d3360457490bf15da02744348ae50ed231a286dc3ff06420ce2560c09d158221b485450d98c5e18b463940659b8a2b243218064a1af100486ac63d105131ee448848885fb0ec440542f785ee0bf256cc733100d02ae1bf80d307fe0c8463d90b8814f02ac0538373072a0e2c5588ab50ef22b6410a87410509434e3cd84511071433e069833ea19b0e9c72350cb841e) (ReplayFast.packedGroup 6 0x1c1c93e881324c54a0670592cd10764a0450152cd976a17845ed424586ce0bb4010850704894b2e5eb85d9161d4b268d48800a58f2c9c5fd8bfd16c228a46ec8ae0a58b21c435652c3903a381a960c83b107249643c9925aa57f2ccc6108b5107222ccc6078c21128e2db295ecc232577301495cc77918394ade43787f0a56b32e441d9171a2e22f22958d2b1256706b40d2861ca563006469682e503dd4abe0bc8b8525472dec3b78b7e893305bc0a74367812e208404c881908f211dc1b392a30daa139c94784990d0230dc8f3c7412555126640e8097013211e48b98477003a12648f392ad8e821314955c5e925532dc45ba92a78bb62de28f3c7492326479c1d3836d009e049c2de44998132025c23b873d186e162c43786b302da12642b987f0a3cf1d248c983a703de479c13d52a58bd22e128b9c099012e007440e824703de45cc14f806f029e18742b785731b6d4a8e04b88210132206423b8021003a13ac03885470a96053c30e881d10261a042bc927324be49bc950c86b1011369e5ed8c0f1b4e2ed294fc5e9166e2e1c88d927ca53b0c8c65b4527968e2cfc5a490f716750d9e01083670a4e13a224dc6ad09361aba94dc769172d39b67368bc2a53346345ec529798261da460f52898d821bb2941cbc30b2a2f528b6cbc10d822efa874c76917e1123e8b68b2486cf4a2436a88210132025c010881908f211dc8748503075601cc9418681103a0a7c0f78367102601c43a08d0f003a123c1a380f1026217a494acb7116ea4a4e2f18af8a5231da42ca8bd2a51f106c946c39f068d4a2e5ba859516e54a0e04b8021003a18740a7807109d143a6410802109d2025c00e9282891f48ac247813321d14a2601084eca50f2074942c813142948fe91f8bbca50701c40a792470c3949f693e8e0b250326946eb86d324ed49fe93d927d940620ea93dc9a51bae49dc93cce0b24e949de5fe8bcf17f62ea427e8db0a4eb1b4c3b78b4903fe2caa939cc3b24d149c67748800a4df125c24987f0a4db0ed4665526b982a28a46065269982630043b78c1e9e6b3cd4609526797fa1e745fd526597b217745fb52639d6e308a930c31910e61fc292fcaa51ee149766118bd90cda2fda920d241179d496e5f7866d17a1496660e8bd50cda2fca92bc6f1175a13f45e95255a4922f6a929c5db17ed494660e8c0923423042927cbb317b249362f18b10a497302427e8baea49332545da4e0b9c162ff43608bfaa48f1a0461252459b8e3062921cbd70cda2fd2614cc29180149063368beca47f18cc5f64c6f98de2fb291ecbcf24773ecc5ea523996161d9c5835237a46e48e457f85df177548e62e985d9160948de5e690b9176d48d65a7913fa27e2d2a50acaa51e1526066008c190ef2307a4bfc54b09d111b60658043008a0dc421a80910126023c37192351302277c4ee8d1f197211b48f58a150f1a29e48788a29133e20744ed8a0d12fd285621a8838930320044c089850e5e26724c0c08f008e024c0488c5321e21c5c4ce446d811e024c0488a1508da118c19c898107d2275a91ac37306f60db47ee5233a2a61aba71ace35132148c60d180c7022148be2c886af0a6605b2916cc0d0c522f826abc7371aad48ae0388073086148a609a8e971a1d45060ff838904cd11264379140888f111c2248c5aa44f08a4912c7a10dd947ae00c91ea8a7f21bc29f52238a96153c35b51098d824422910c30b243f117c25a51f1862e1ce41414faf80ea106c7d7423b847647c290ec2150e6a1b6290dc211069d48663b38b66a42f2d9c90ac77916d5484e39a86fe9e3b04ec78e5211872e3e12907c2e9049548367698b6aa33346645e9520b82120f3a904cb7f240f1da45c0520589ca1b5a901c76918194806027827a951b16fc54680eca3f70eb48fd51ff978e399e7338bbca3fb1da45a751fb88e2042c1b751f997aa46245e751f787fe120a8fac3ad1a1e04b28f9c3cf06d947c639a8702a3df1de461150cd84820e9c39c90cca3db164435b50cda20243328f4d1e9183947ae00b801b137147861238db50e0a15e48f58475035644348f08ec5041e1d2a8f5c579035a0bb400c51e9a3ca305a8f3c311053d47963b38c04a3c71184696839f08be44341b651e18f6e1ee488651df91be227a8eec7691655476e3b78bfaa3b31ed442c884ca3af0e84723519f8036005c00c89da91870fbc461919f126947563bc8c0ca3a70e8488351d180ea473e27385baa39b164435751cb97522ecc8e4c76f1759471e5d68769175d0c6e15e831aa38b46ec5ec51c38ad2141a8e0c3191c6546fe8b185bca37b083c1a54cef99de33f28ddd1a517a546e6124846f06d146de6878132a36b085c36e423583b20b3c1548234a3670efc0e7812ea3630b7418d4fed8f4a3fb28d7c3a91a693ebe072834891c70c7c16147e78fce0b0a20dc41d083601d212ac3ff0062120419b82af04aa08d611a88e3040500be22086e70d8600ba79bc3ff126e27d4501847f090636141588faf02c63cda0b5c3ff126e27d42418d85036205aa8d6c4811a460cda8d5c3af101546a68d48afb07022bda8d4c399070e2d520d0c6b703421ab28d3c239008900be1ff8375064220e45018a01140e242c48b8ced11220d5c1ac8d85055e0ce401981670a8a00ba8d2c76917a9468e15d829e835f071c238810b035d))) (q (q (ReplayFast.packedGroup 6 0x4ab2246c12708be20649838245086a1c1c996848d248e4c6461286810036005c8cf85d713b14d0e340912923d6040c8af5247a48e29e63e58a78891b10b40938819265a091422f873f0e620934246497f8bc22672246d30708be30dc340801b12fe1232996c12710324c1c21686d5086a1c1c99d8e5f9cbe4c6473ac4231ce9397e39887352682397c9968b849cbf491472f932aa6834a945e45017a02e2d4299fc547099613a299ecb7d0f262e0299dd28f073e151c1a584990c394ce65c18c2102062d3244ecb5b113a2c8299bcbf317de2fc45af929f16494cd620d834c824f204c09353339dd62002172cb83169a0c8c1ed4127a60e206423b824505be0b9421686d5024e13942738091266316f4994c0e301c210ac1618074829f108c5c54127829e199c983881908ee0ba4239842d0daa10d438381270e7a1ccc3a09329263a4cbe5c28c23265b040c5a7531d9ca24c74952883b2656280c2ea85cb1bae2eac6d88baca63b4a9441d8a03140e25bc448932b0b2a175498e8b8916e22cec7ac8b1ca6572dd40818b3ea65332841d280f3068e0f9c2d59327978e4c965ec93238baa2eca2d5ce51254a20ec5018a0112de33b441485ab263a1da4990cbad263f17545e9531d97aa492c2e852a5976a17545ed4127829e199c983881908ee0ba41768099086a1c1c09392f90e0a4a9497a883b1406345c400914b2167108c1c68b8a824f20640a7930708ee0b7c17482ed013211cc21686d5086a1c1c97c870521660e8c1a5836d024e09ec98c8ad18cce45c42118b7317162b4458f50b3a60e11dc17682e901324be438284730daa10d438390b3256b0dcc95a531b81be032295ac6672632200495a89dca16742cc1b6414fa60e206423b80991c0e187440984990b7a053a98ccc2118262ec45eb8c0b145213f46ec8db0a62f2edc98acba12627178c57f5311972e1da45cc530f8bca2be2986cb8d17122e5487b8b98a60f025c70392b2829f2064239842d0daa091421a847701320bb41748e070c3a04dc24c814f003e031c1b692f90e0a4c1c2818ca123ce200c2a586aca60f0dcc36a87071db20d3496a84e89db34a9497a880113be277468b8923197220e476c914d23e6288c5398abb1e6e2e128f9c32307d20f6a0a7c4770132381c30e849905d20bb436a809102da053c26484e302e21c141a691f30e7a47348f351f388ee026421a92a525ea47cc43885910d6630ea8f9c49908ee0ba4239873f1a1e0d8c8f952f5978a2e0c6098bd718162d3419185951def1b0477b8a28a54b2f245ed85d718410d8e0968363026947ce97b91f2a4f34a9493c92f3a27e4ac60819208a4f317a45c3511b982e1da460e4ed9972e28a45ca442d904210b26bdc79d108110b6409842d142926a688d8b3689374ac424b8e070ace126a24bd2f30c3910b624b8819085a4ac421a84d10e0e4c1c4378ed908f2026417682e905be4bd43f886670d464bec98687430b7a032c77d8f211012498c1b9930f24f6280c420926724f226a4667914d1c1a35ec19c83f5223545368a68b46a61b4ac440c8ed908f20bb497a930705be125c43787f10d46199c383930ca61f30545b58b4f17b23034588879d1582376c420530d85be10d4934928706e612dc96c8c3306f6452a940cb6d06f62d4276cd307092e4ac4122845f25021a0476c5281885a4c1c958875b25021872985c39f14a94c1e40c92b1260e11e497a92b108f24c2604c868ca60f125c939930590d623ca24bc49714294c0e1d78808892f4ac440c847725ea199c04c8473086a1344383868d092e1d0c39b88691a4a49fc5c28c03173a308c5a78d0b166149fe93f92de892f10b4958881908ee0bb416f92f5086a11cc33382e9092d4a0624c9012892f026438392fb24d24a1c1b985bd09a21c1c1b680c3021e049c3a3849725014c065d68bf125ff17d458552fda3b6301a958c09725614bd604c8e0725ea187297dc70525f3132428352f7818e043a97ac42d012a4bce24c85bca5e33054977c79d18194bb65d48bcf0bc62c1a975c54b0b1d10b6410842ca5d3087416152e78bb62f4a972c01700454b4e2f38bcca53f08ac29d4c3f987e2da41ba8b9a987f30b461f5287a4c620ec5018d17100249a2937cb7f16f61d9c5c04ed98036005c76c9102885b10b40d28a7c891b44343e6926f06d910b69698819085a18740d6847708f20914972866725b6134427684f1003601cc3408579250e0eac21a870710d61d0c39b87f1043612341a3929ea5cb06b4923801b09d9125e0f8827a892b125c24a4499818a1262971c3290b2a3f8a970d245183d4abe93185e9255e2cda969d2d32509125624a86b6a5bf204c40c9262a5a74b4c176881905be025404c92db085a1fc453e88690d1a187296ec5e916e645845bc52d3a5a60ba41768705012a10d43838819102649a42168a7d0c3a199c931883b1406375c93b90c30ede2f1c2eb8bd894fb13b4278801f14f94b6e2a584f0a5b30b7c176841b0922152c3f852d782da1aba96ac07100e610ba969c4c909d909164108244a5a32e4c1ff8b448417082c16143679406345c938424586ce4ac400c82e51a5a091436a81eea59f2ecc961c5e117b14ac60d681a525861872122c81d048949f617f8b92848b09141b38e0710320254010801d09a213ac038814f0c3a4ac40f88667086a) (ReplayFast.packedGroup 6 0x2dec5bf89a90d761b4a9c0c61d0d5e066c24b537f96f610ec5c9537d9da64dbc3b788271c8a2dfa9bdc61d222609d29bccb8508762e729bbcb7f08762e5a9bac1ff169d4dce18787f09adb190c6b64c65970a307c5988b6b173a0e1421b8c64a6e310dc5c9536f9c1e20a43b78e20824f2084093536d975e2f549b5c5e316194da69b288391bb24da29b2d3650f261e446035369907228146e187dd26cf30245d78bd51be230429b2cc090f3a30429b1c6810af54d8639e84eaa6bf2d841bd8b44a6b71cfc2754127903a049a9a7d32b17b54d2e6d78b749ed73dac5a75023970637445a64dcf870a251a63ccb3316a20bec5894c6b8c9201d2245c3bd246d11ce67e8b8c85d34cb499c85d7265645c2093c2e90daa049c2a784d10e0e122c00f84e51032204c6358dcf0e661d04239932d26824cac2ea8b7102062cea239c61f086a05f48118473074a31e41a583e70196463e8c78829182a2f1c5d98bd9181a306c611879d09fa165471d9108a31f27d44f7896919724d2c2db93410b2a20e48c78bd2a6972f049a58bc89b9f204c40c86d50a9e187c21a87071b9e4d6c98c934f26aa4c9c9aecdd1227d4d6e39a9359a4d64d54995810326af2cf47c6c5d51675373e30f817d1b9e408c2394dcf886a31e49938dcf13de32e485f93412186108c41c8791178531e61a68347074603ba635c48b024e007c409881905d2139436a854f0c3e10d4383873f0e621cf47c6864918d611cc8118c78a17f2f145eb85d5176131e698c90bf1dd24d3c9aa8c7918ca37445018b35229a3182811d02308364d0e07783b5068d31ae21a8f8d0c9201d400f861f2686008421a9319269e4d54993882907ce3bf418a845f18d54d565b9935396e217545ba5343886a4c649a180ef07460d1c9a78dcf264d4d462ea8bd8a69f27bc65c93412186108c9a5ca29177d4d0e1a5834d06e620044ef89dd19da32e46e78c15181a28a46114f8d8cca3e340bec17d02fe0d32245c2e90daa049c2a793430c8616e4326881926962ac424584732046479a245c6d5091649e63a09278a40f2dfc9038b84891700442454479812e11e29a6c3a106954d2e093934305d21cf45584f8d8bd22dfc5be8b8316322e1c59b8b710f3a0e4441c8cbb1f194d265ba80fd15f14d1e2938b4aa68b30545d98bd9181a43dc60d53439ae2049a996cb731792040c59e53078be2175c58052e98c8e3092965d2cb17894afe1d1834a85d320741745049a22e2e1277ec3f507de2ce2632cb8516d6303460f8c651661383e5bd8cfd172531e648b8d1710022e0c5978c0b18f22da21a7c41b069d276e1768e0e891711cc20ac8751a490ba677e82e9024e153c4ed88190c9a192c32184eb0042497c15187430e6e1054824831510d62024690848b25d1412623b8473035232849574efd824e276c558c643186d0d8e31b8bf685d3049c2a7904913b6193c40c864d0c9616e43218099012a0bb417482df25d63bf400f80210e0a30dc1b18a1510d60bd21b1c47303aa0d8c3a2887526050d8e3a187f11a1e200c1b18ab09dfb049c2a784ea88f3026423c4e5f970a2dac5ce8c0d183627ac59849db824e27562a784f0932f2f1c5ec85d7183d049e40e812692ff2d9c5968b99205e2d2a24dcbdb092b1794589449187022002093c821024d11764ea89b9133e008c4c28997253e10b66ec8a2886cf25fc4ed424580660952093c813024e4c1c21686d51032117427382450e7a0d9c23c80991c0e164424b868d10da1254404436780224ab2122c42d08ba139c2728819024e4c1c36a8245086a1c1c1b3849108f20ba416f80911bda126c3338e5f1cc24b8440083730b7a09ec06e804e8923139498384350e0e117c2488667257e4c649668c3710761a04501801721e2467c6eb8023133e3bf44ce52bf88be29e4894c681186d0d9e216845d09ce139440c8127260e1b5412284350e0e1cfc398912908f2024495f86671bda16f406e924706ce42fa6f6c41b1bd94afe98384790132381c24b5129903210b4398873f08ba139c2728127260e1b5412284350e0e117c24d866700224afc41d8a031a2e10d498c8801186e1a0489480170722261295fcb8723d61a042f44011873e00441a3449b88ba049c248c49b186d12365148b7d06460fd412f445d9032049c21686d5091a117439e87330e824afc1db834709223482948d29125054b8e60a8b6b181a2b8459852d9905218cc72852bfa4d64ad695f92b5167d4afe706810316fe4a2c5a98b7d16323f8c5c052b596962cdc59a8b49167a2c549718b469cc349c499c4e5f93ba32e441d926a88bb2064246930708f20ba41768099024e10b421a87071cbe199c22e92fb26324d0441d8a031a2e200461984231cc149ae88d8c2286cf0d9c41d445d848a10b40938819091a397c983847901320ba417692fb24d60b7c17486d50e920ecc22e8347009e106c271809101b6408a935c819260e123423c8127085a1b5421a870725b24ad41a3524797622f5c2f18b0e9cbf4c1c23c80991c0e1b5421a87070c3a12648118e5e996f4c6493889df13ca277449189b1197242fc41c914d1c1a41cc65b926aa0e72df48398b18a17f2e1c5b68329257d1236093845f10324c1c21686d5091a1cf43998741267e491c85f934323cd42fe1d58347217e124478f524787561b5430e84990696)) (q (ReplayFast.packedGroup 6 0xc3c95b90f91d8a4ebc1b7449f95a24f42076c79d2799004601a881d10320a8400880ec824b0d1c1b9880113ba32e475a866722421872076c6d50e0e127c37b84e7024a1cd49e79365271a30cc61b85bd09be03b4333859315ba280c1bd8dd7268d03b626f8619092e381c2b380990d5e07340e784a9095603b4027827b003a094226fc41b1b55049661b849f0daa1c1c970926b09ce049420d86f90cce164c50184df068d1be62738ded0836125c30c922f0ace1abc25483468def4b842118e6d2185164e75c939716fd127e383849f0e6a164c2738c37279e4e349b288710b7a18643338add235203a461646198c321ab22c9d3cf271a4d9443884e9184a152c96a86ad0cce30c456e449f893e139c30d8593186d186e5c18c13165e307c6108c1917362da43c888ab1eda3d222c9c5930c36199c75a8a031a2e398484292c88c374b1430cc5910ace125a2c9caef14ae2e1c60e8fd71845127e274854b25c230944388ad10d590496979932e802b454c3584011903200d440e82a10daa049c0088735002a04948d385bc86172dfc6d28b7c824b4f3c9b2870710e24f4413a81e5186e1a0424b856702490796703910d03ca08f430e83690cce031e1b98adc802b14243e3933f09d2152c0638275002a4d8c61b4015874e0c2c88690830029031e03893cf26ca1c1c96a93c722964f44063866726f5031e8598adc8023206401a881d05421b540938c6709ce031c0088cd686cb2e040818b4a849f2dfc0818b48818f0a8409386d51032207401a8c6709ce1d241b28593049e031c8b993af0b79031e703868d14f218741249195018e010a127c475049e0c7c53c82a301260dc499486f90dee032430d86190af50d9640c82a1024e1b5440e803518ce139c3a48cb5196e1a048b98093275e031c30e849f0ade1c141b2834b19af4cbc979926a996f21c49e48c66996b0a8409386d51032207401a8c6709ce1d2423a824f063e29e415193310125319e3a48cb518ce4d641cf8cd726760d2c346857523c24eba633c4e90a9601c499f87490e0e319c889861d0cce1a0497c8a7904921c143c6836906e60e7c99c8add24d5319e1278c6714f21a041b584a90d5d32d6274887125aa30dc274854b00e24cfc3a48c672226187434092f914f2092438282e703de4ebc1a6920a98cf093c53c87e58d021ab2127c24906e100d601a93d5012a0a8401a873f0e62206440e80971c0e1c1c36a8c670fca1f34127861d0d0a4bac93088730fe20afc1e692aa849f02541278137029a023c0f791a3079a32dc803938d1d763bac4008cb520e5401e8038b86a7ab30dc34293d390de44da3f2c0950e621cfc04b8e072796049c1b8824d003a1f9461b53d197064f4498c47e58d0a05b43f2868525ad369e4d88da698cf025c70384e90a96319c61b886f0335319e04a8073012e1f34930868518ce18729e8c43b17354f365be843b17294f2e0d593cc806b20741508819006a4f4461b809709ce4f2a9e8c2a11032207401a80971c0e139c2c88871033630da921d24318414e365c1938d26314f3e9668c20a79b068c30e4035812e381c274854b006a4f32805d00b17914f364388c2503371a140cd861c806b00d461253979b762e029a5d39711564d2c5bc53cb8b2200d20cdc19b0d65251e1948385128d0056021804500293ffe7ff8b98a7931644092c5bd0d6e454c09580dd024a0dbc8c98044a78f0e841a353c5857e10c29e1c37b097d3f5e5cf81df16d90c2e1d38017047a3f5c1858109240100d63428034a6d70f640c78142a60f2fbc6a88ba6a5974dac5d742b185621f7263dc2ff18f627a272ed2cb260e39729e0cb95216e2ca29dfc3df07b60b4414853bd87fe2dba454c17111514eee13984aca77313f48ad53b796ea2d6c5c6843711393aa65db8ea917754ed65f8853b17dd28960bd8a24a7672e0c5978c0b18322e6c6388b6885130a245e653ada75a2d62150c813054149f693e8b26a7630ca45b444bf897e20029d7c0c300854eb621b8b8aa7572d8490cd21916c90a8640e82a0a75318cc5f753a7a7464e9659f85e515e9485e90b8b60a7470dec1c98af6a5ef05340474e35803238d2150c2a1142907960f2823d06d20dc41d692f6a74308441a3539f8bc22ed2943d28724d1469e13a8d730186469a9cecc5917d9127e2b98e06893b0d2c1a692d5093e127435b42a1903a0a829cdcb6f08822d4a9ccc3f507bd251e2258946a4170dc41b4920b00854e5e5cf8b8d1b5e2e42890c499069938367069120a72b2f4c5f893771a614e4e1b583690086090c88642a190260a829c0c44b16b1137e1b984dea5df44341b55287a50e20049bb937f13ba32e43b792ef106d0a8640c9381186e35b433381270e0e13ac276807305424e261c39262a5f72ecc6068bd9270e2ae46a84387a4d24e24619837b070e3794842914a9bcb2c042f08afc951349a49c48ed5210a3ba2150c6810d0a4bec3a386670e0e09d4886830d047a0da41b983ad25be2a24934801d10020a844ee82ef1972379297dd2fb03cb005c0f28ecb06e14bee3dc824925f54e465e7938fa30e2f62616cc2d187e2cd29c6c44b16d14e2e5b885f316f14e269439031270f2e142258b6aa0633b4c22592a294bf04d452f903102614e165c28c0d182a2dac3ce8c60a70330dc6b6875b09d613b42a59380a707) (ReplayFast.packedGroup 6 0x464098010894f4dfc9634011818600447c484a7002213b40618819024e37743a190b32555386624685e924f62de45b78b531c322dd2859d3610e86362403992d5103a33cc38390b31a4a424c93150b3903a33cc38388031ada0d1c05689b72127420c9a593951d6a1e7492d5083891a280c5038dd7112241cc121876f049d3da67b48c22894f004406184a71f131cdc0624ec384920da26b6c81d25bd129e00884ed2026030c6b6881909a21c1c6ee874326c221a4038854b0d5a1adc333881d1012382c09581a1076e13142539263256e1e3497d927b140640c44204ddd818603122b8ce0d1bba185c88b44ed818613b2127cb6108964b1a062c81d1429030e40980110e821ccc39e86d51032031427380c30b72190c12785709bbb38345c28c0d18362cc45a78b6b270e08ac3c98c6106ee3772471cb7116f217d457c461782062d2c5a38b1515ea2cd411587930706112c6ee8c608ae34d3c2f4834fa54e2dc2127c24f076e0d3a127c6430c3e21d4692881d1ee23da49b2934b140233b437c40c3818a004440c824f0186207495685bd01961d04399873d0e0e479c436897b2102159c333929524aa4d94246934f0c2e0fd42b845678c3a1ab42b38e068c2f38349a79249106e280c485857102060ce458c837716a515c66d58b3a8187093c00887410e661cf440c8707103a030c2b8848d184515c67b4920902063bf45a58b47162a2ce44f58b348187004440c873d0e82031412786d509ce207421581270b7a15c439e87330f8e479c28480c28ae3039c06e83b1025201d4022908303da238a061c5bd09ce1cf484085711f1218749b1868522a61adc401836b01864e4a2b8ce070c2e025c2b39232849f031427380110daa093c22ec3b708360d1a127c0c500221b5440c8127049e15c440e873d09ce3e2484287330e821c1c22e8ec29f13164404b856b092d117627385bd01d601d407190850e661cf43a086d50e0e4b5c0d086671006493c94a83471ed23aec1f382bb08ba07bc11092510ed22e5c5b28c0713d62caa2b8c1270022206436a873d0e66031412787410e0e207470380970ae2159c2de908501d607443578ec390ea3dc440483731ed24d949a58a03140e245c6eb8891276e41cc7fa82431d760ca463f8ec29ed32e1c6078c1d16662e7c6388b6c849f33fc1d2834b01d2038c1278d71a796043a127c81d1ed2381a062c0110daa206409385031ae24cfc03880730a962074062922b049e3e247ebc7330e821cf47d8c7071db13e263a0873d07560da48d884af10da479a127c7410e661cf43838ed90e7a1ccc3e387410e0e479c28493631e9e0da41b582212796444c9c9861d0212199c997934f263a492412791a127993d3e40183b1034103162a5933f1ae21d04399873d0daa1b347a780710e0e4b54077834d068e036c062837310060e940d0861d24d6199c2468eb51406281c6eb8891266e41cc7fa82431d863ac47d88ae116353d3e7908cb69db34ad437b4ecb97ee3b165ec85df16213b065fd8b29172a28e45a346cb83fe1b2c51c4eb9a1263022736cb27172631c45b04e61975e38865f985db17a9387e2ed8ded8bea2c026f2cb3b1bb32cfc6d5c5e315e9369e5c48b8d19df178c57d4ce1920e318c3f3436386c62fca65bcec117464b4c5db4cb5996a2efa144c28917b132d69d48c0c81df0d341a383bd01dd319e8938cfc986333f467088aa802300445588d70985b1e4c4554a79876a39724a3ccef128d00d601a8b72928f20041cb80828fcf08ac70f47e590523bf459b8d8516dd1c1677e93bd166d1be64148e210ed22e0467e8b988023204c00842a19eda22aa08ccb710bc22dd2063cf311ffe20da01ac5d716e9004640c82a10e0e207400887310e7e04640638034891b4b8c6ec9384818f4f3c9c693cf07ae421493889e513ba345c4d88cb920e64b8c0638c0716c62d1c225848c818f031c514844b1865049607e8f00818f2dfc595894716c900d661b8707103a0a8400887310e7e206408c86f7093a13a42a5933f006a049c092922b018e1bdc24e927113ca26c48398ee915a23aec30e81371db112765c18c13165e302c5e28b6917ae0ca457086c10b2a409a092c7071032207415080110e621cfc08c86f709d2152c01a8127024a21bc35686670d02127418792b70f1a2b741b98f891da90496274933f0daa1c1c96a81248def2e1c60b8c0f16662db4805832904561b046d388d88b2717a49c58b8284872dfc60a8bf1172e2cac7a78b0a823320641508011006a20740938119048630da255d3d11841090e38386d50e621cfc2738593279e12ac38387310daa139c2c9824310de0f5c1d481cf0d6e18663f484b488db199c358424388560f5c36a85bd01ce037469f846d0252090c0f68ecb0fce162c3f2412986d204a41b84593a51e4f3c9e8908507af37942fe83d689bf2dc421d8b8886df058c2444119986e0a8400884e90a964cfc40c87310e7e00d440e86d5024e1c1c1b7922b0232031e43786ad0cce1a049a080c709572e0c5979319095301445a640c790de127418792b7095e1e34063449d80320d9e00b836682334d042748071267e1c1c9e88eeb100227944ee89b1197204643338add01db20ec076937682331c1c30e813722263b649bb93cd0f3a1b0408c86ec86df127424c861d0d024d0424f839f25de)))) (q (q (ReplayFast.packedGroup 6 0x12ae4cb84ab128f00d44a3814e9c272f4c2ea8bc09ae32c7c1158b589adb2d246c28b9695734a2437884fd1759186e40c816d0c86193430d8ab9103a497a55cc4e52329186e30d816d0c8619342dc854f0e0e1cf43a19361004220744108ab91ada4abc52a83bd074a424a55ccd89255529f65948c0f234e3dfa37bc6b91aa11a3624b8bec8c372ac40b646158e6613c22d5c73d09e111766078b33182e2e7c5b68b87253e320c3f34387965a306c5ff8b8116962c340ff838f09b90c2e3b38bbc861346245ea421b96e22c745d58b570fce2e220f2c2e326e507463de8308833718540b6c127232a007c01084cb03ca207440981d10336086c65b8819104218740b687070d5e152c2c892db012e026436a87330e820e1c1268ed906e20da41d88d7084372ae40cdc4cb10320084410861d003e1344383873d0e861cdc1858a7d09e24b6c04a8147279601cc126821b06e21bdc0cd845d25aa03bc70c445d8e7a1d0c39b886b08b9126692084978ede2fc222ec7070c35066e434819a86171cdc3a1873d0996206401088210c3a007c0b684d10e0e13848c8830b1ada125c04a93cb049a0dc484990851c310c2e3a1873d10d63bec24c908c83a3206441081d1232a20740f281271c26026404a868d142a2ae4709801f0daa138c04c85910e82343c33387070e664d0404a92711406281c6eb8891268a11747a78fd71c520e944db8cff068e088407983e7061610ec2d54e298e0e41cc75d83ef2106200c3528e28a1071adc6ae81b11552120a7ebd34525624d1a22ec86d08ba23cc7eb4e139fee384a818c76f24ed3fde340868500353d3e9868b969c2732dc272925e9ae747245d44cd7a24e2fc2568cbc3157b2f542ec8b0c9573139450a41d190260742253c30f0965126620d83b71fee086c1a341d1a32a207441081d103ca1d0c39b873d0cce008400f84d10e0e2ae424c84f100e201cc96a821b1032498c07780ed0bd2280c4d293828933079409391950042132c40e81d110422ae439b87430e7a199c26887071032129c24c89b719fe09349e593088933498c24c927b140603b2253d2631c16129c75a848d1406420c4d2908524e92ae639b87430e7a1c1c43588190c37498c4798d21091a17a495141d19026465440e812703ca20840e84499982a2ecc6068bd926f21e7455c8df083a3206439b88690d0a1d0c39e8667003e134438384990d462af427880711012186c6b681d11e9e0ef4246903124fd186e0e78f2111e6186a55ec01f0b7a20240ba8abd0256074224cc8690e7a199c56884988c371bdc2468e0d0c352b4643486910e7a134430085a90b7a1adc3f48ad11ada1cdc0768a03140233b449187070e6e1cf46eb9277134a382c3a18d550da60acc66b8d2525c64df43b7936f0f06057456f905c99af375c93b927b24152b465128abc951321c453cc5d50bb22bf230dce0b095249d44d088db0c361654438cba30bde2c0230dd319178112a65d48bbd0bde2c1a24fcb2117a22b845ad4499a5b61ada174c8370f3a4baa0f2d195024e07941748c37103a4a14265881d1042187400f816d09ca138c24c849d0e6a204c36a8819070e335a24cc813103218740b68499093b025c8e644999c26126424e88710d6112763a4849d246246cc72e449d874e4eec6b942e985d230da1c3ce1322410ba68ca801f099607940b6919083cb204c0f242758ece2e620f2c821232a049c40e8387142a30dc27184e50daa207440c86670996007c38386810d0a006c0f2873504ea0ba424e824906e242cc1b4449d95a2186a13ac2e9083629e41a341e5903220743838749279e4d949388a031bae127413a913303ca4f4224ed38d0847430c2118c3317862e8487b8bb6870f0e1c8ca88211032207424e9272870f20648ca8821103a12742648127093e35b41c391cb24d10e1e34086850036199c38383870e722a221c3c7070e8e4a1c1c38373220d127e8ca86810d0a006c40c8821103a127433381270e0e0c3c24f92db24c64a9c934449f8d021a1400d881d1032199c2648707093e1ce45449262893f1c1c3a3913327111276093870709ca138c398873f186e127c89486850036199c00f830f09521a8c0e792b7021e43e41b89341254e1272254c86f22521a1400d830f0cce4dec25a841b06e64d042548add21861e7461944a997064bd42548b2e9b2b2d646ca8afea6e34dc45bd4a898cce1a0400d87b9210e2a229bdc86f0d0212cc187801a893f127c9a040ed81da20da9bacb3d03fe2c7a9b9c2dd05854d8e41d92eb1b76478299dcb6908822e6a998cba90bc22f3a891d123169d4ca60ff8b2e988b311498ec381070a2c6a8e5d1cb218617b45de93198ede2f1a97dc76f247d4bce2b585790fe14bae5cb8d6516c94b7e2eb8bc8a5af1b046eb8d509ba7374c41b52d397a24b262ed8baaa58f2f4c2ed8bf0a58b2f4c2ec8b0aa55b448c5a252a790de4adc3c68add06e612d40e783d6a4e34d9441b52618f7a21649b95249a1622f4a919cb6508822e5a917c3212211482e9ba8b30a3c345bc5b351a7972a11045b151a398222e5c85b8b2aa32b2084008517396c22e4c22092c6a2a721a450a4409881249b2769ced30882452e5c9876f172d449e3198bc0a1670e8c6b84f89977e175c5e84e29a11238a26eeca031bae4d12619cbab0bc22f42276cc3316d1) (q (ReplayFast.packedGroup 6 0x30c8da864a9cdb39b45bd53b9a6ca1e3c60b53a9849a26da9c8c20f0db94dbe5928b5f18e22e42781cf0316e54b9600c92e49c274c9c40e824f1c254d2e2f18b0a9c274c4c70993458ed22eb2709d3130ed2384a062c24f01894c8e2ea8ba8a6272f545e185d5175d4b1e3bc8b2d16ce4d145cc89150fcd3c0e5e18b1f16b231c45c54e559e060c2472a87790ba62fca127c81d049d49de68c87e694bf03a41de8a5ea393178c5794eb78baa2f3a30cc8690e86343c1e181cf02661ad484481a90c3137561c78dd49c77175498945678baa2dc2127d1cb0e7a476c8e5824f10d6206439e8e0b0e0e159c5c28c2317664bc45ce88ab1406375c6a88bd88acf093c00891cb10d221ac40c873d1c7616ec30f8eb726de27bc65c93950f3a4d2a127c5671ee21c1c8e5873d0e8620642b3824f23924b1c38391cb0ace1cf43a188190ede093e6028b7b049e34942f44e3ba3961cf440c926323fe48fc4f78cb924ee38ec5d684df145149de5fe937f145138ee3b785e717e1159e24691cb0e7a476c8e5873d0ace206438391ff264a35cc8ff8e0b264630145e7926724ee4dfc2ca84fd135a38ec4b25323a3fe4c7e3b7931e8acf159c8e5873d2721159e8e593230c8625ec2de8f210b7642042b35323a3961cf49918d730baa399a9c0d38116e54c8e9918bc6a72f2f6c3ce8bd2a4cf499c602538d922e375c9c65393970a2ecc5988b9d26322daa8edcc0723b630329c6cd5104354e2e5c58ba116b24c6458f5389857a0b04259538786ee2d329c2d02722b54e0e1c1835a990f03fc0678c86a6fb1194233854ca6f730245cc8b670fce2cb29b9cc07172e2d943f38b2aa69b08549a65361968a1d9c5a55359968a1ae45a34e0f9c1e4d1e41491170ef20fbc5cc5345a5064bbc5b35343862212b271ac01b002e38d297ad2f518154cee3de846510994c6627e930d8fce320c8ad5309913a2c841c28b5a9b2b2efc6b88d94a5eb1f9c5b452ef86522592974c39114d14b8e0808ca899af335c60a523fa6de48fc3b78cd6a5b72c9c5c987e716c14ac61df84b4a55f039c2de52ab830e0702953ca03122e1f2249dc93b14513d167888f44a5471d9c5bf5287927e16545eb427b85820afc13d527f967a175c59f4299853207ba8eacc0923aa2fea616cc1b173a30b45c2417782ea05dc1a4527b816e03626d1cda31b0922be27f88ae997f1b4c65f8dee9fbf06b47ef52798646236a89ac30f0f6644d2035c32900d549d62108830939b006c4e6527396ea0c8c59f525f96f20c8c5a15211974619b45d351cd82c62b528e5cc372396030c21951cb9cea42fa8cac1f9277d14be2c6852e9b8b0efc0e784b692c3036c6e2458992c216228c8c9f51e6e28462218a108a031e9c28086eaa31f11ac234854c8b13316c2c481b70d39082e14b820aa31302840518486a0ab005c82a51299a8a3cec41d495f92be1622893c5d715950b2e460883905960b54131452f802214ba423c2290f52211a297c52f0c8a1542033c9e91122277c676840100ce20a2890c03f007a1bba86ac40521a9284686b8a10a20f204c60650f78c9a42ce00885ba9f4f1e9c7d35093964e37845b04399872e0e64579508d96fa1e745bf418d865247cc6ce818d0172317a82ccb67162e48445aa4fd78c7a18ec44d4fb18212010a458cacb150622c27d7c5d716e53d3e36186ea98a3347c6284ed996760dec5ab4ebb967a0dec5ac4c5198a2327272ec3f506460f62680c6c51a0131ae1c8839b15e930962fc8af8837f08a40df41b9837231d2558cb2b163a1e746f88b2093ab0e4408f49ab87ea35f24cbc83b106e47843c991a6928f4d9441c47c7a67630823d7c32116764ee458a46af976613f45ec46658f761fc230dc22b15c20c846418f948c2b1ab425286ae8b570ed47d7454d802e41621b3c01900360d9a278c64518d5129e22c84a68957229c4808304891b0044219c6430b7507965928bf115c22d7a0cdc2f500e905b61608432802305b42a780c300221ccc39b86150c9a03120bec7331429004640c816d0f5e030c0b6854f103a2084008817d156213c20bec01f0a9e187c38386d50e621cd4272935925c205f44a3841b26864cd2093cb5b0bae2d62061c0c30c3627540b640ef97360ffc5a640c382da030c323861b196d030e40c84ab0e8205b42a7861b0b5620840618021003e1b540cd812709a22074246866503ca13142a6841b01dd15363a08fb0891b19240be927883cb1c1c30f848d00ea19940f280ef07ce26dc1d282210696032c8c7926b26ca4de49e693770df226ac944448d891a3da20f2c70708563b640f2837106d2200c1d8810f012e06742a641e583ca0932246c48d0df24d944fa89ef1bae32e47a788ab20e512ae30d816d25d212aa354cebb200d12ae41080c30992132c30d819b02da153c30f81271032207425587490f8e4f3c61292e1132e4d943248035186201d40a783111cba073c1df84b5095a1a9c1f3857b1afa13b4899859399224bba255c819103a186c41080c30daa05b409387070e7e187c2558d0f0042007c2a785930c9201d435483e708363f5c07889f51a2e42fc4008e5d06e6244a354c31510de12cc16186a905460b9c17a45938a9e164c0be8664a1072c845e88bd316b608ac9444fd79052265a4a3c947132d38a63ef86b49c3330845c18c311735) (ReplayFast.packedGroup 6 0x2c6438a889384560df44498de0991303140b58d5b0156337c6ea8c89172a2e645c68b55173e3ffc6308a03122e375c66a8b1b0e2a08ac1af85cb0de13226062816b1ab602ac66f8dd5103a394494890f524d64d944558a031fea0ca466a8e3e94fb369c72a8cd524aa2aa46448917276e39b42ca90b716c60ca453e50b7955242dc64489171c7e367c9b9821b0ff22c5c3ce871b2719322621d83ef126e280c2408c89107142de5858af715fa2bcc36093189cdb2efc70d90b68157031496380ab05fa44147368af90bb22dca736d2c7018a02ac17e910524ba39b459e8f538bb22bd2736c2fd1cda4eec5e44e6da356040a055c81d015539263c0889b118e23dc7364dfd9eca37ba055ce0d258e02ac5118abb16fa29cc9458b6f170e2cdc5a98b7f08820dd46fe40ab9c1a497496380ab172a2e2c5c68b55173e3ffc5cb85951c923182055d25d258e3d4c8dd80c527d202aa7a9d2b51ed102ae0558f5314862a4c56d910ea58f337c6ad525d9baa356a887cb47181e3bf45845105976e2dd45198acb15062e3459f8bdb1dfa2c0287dc79d204d42e61e2880ca16f45b49c540ab815629945ac8a1f156e29bc5a98b6d166a2bdc77ec43b216d2996245837f15e902ae7068a6516e62e1c59b8b5301562be2532cefd1ea642e450f8ab714de2db459a8a6515ed42e621b85952172367c48a8d1f13a617345a450b995ea2c4c5098a6315562c2c6fecdfd1e6d3d4e5178ac714fe2f2459e8b59275a2bfc07e81bc9e130af43fa4e4993a628024e7c8f5139d38fe48b893f0d824dca6adc0c51c7e356c91b4e3f9e12206406285e927d248da6cecd191b3d05ae0b5932699bf03142b3c853100906f619483751b3905ae71f81bd018a05ac2b38b7b17fe21b440c880d180a0edc1e093d48acf38fc88b8e3f0ace43ca2b8c86d1ea5159e0de816b10da031465586b9037a05ac4368e3f018a20341b983b707820f0c7068819196a159c3fe8571199e29a4596416b9c92337c5e7859517f62dec5c983ef1c7e2ffc56b8a3f037a0314300816b10a630149e5937f107230c45018a010efe1e0431e8923110a228c46688ff1cda43ec5b04e6d922e0ca4722893f07b241c44aa823106bd05ae71f8bff17f606f4062880d02d6206485c416b86e62e4c5bd8b611cda0ca49b883c507762c1c5a28c7f122e05aa66fce3f19be445a72ac3a5100d337e71f90f319be031417e8cdf1c7e03149f48e5499bf38fc66f90f2a16f0fbc19193e69b3f0ca41bf8d9e99bf06f471f80c519be42dc42990fb901642e61d783a527ad42de71f80c5101a34941d7910499bf38fc87d86b9037a392471f80c519be214c85b8cc1258d42de3bc8c1d17322c345b380ab1695392671f8e489e1b29e45e84f038bb22c2275cc81723b5397e5e785d9160d38fe0de8dd590d2337e062880498bf37545904a718d72245448c891712ca26c4501859f0b42140469c8e3f18bd299621d93e689170dd41bc8afa84b70fdc12d83da837b031424581bd0bd72154402448f90aa201a0dec48f0bd62e146068bc717ee2e7460d93f3037a2d3c1d283bb077a2dac5988b11086e49dc8ce41bd98362e745fb8b8507d206f458883c50762397a0dec3e906460dcc0de8a6501a610dc19c8b6b1a3e0ebc49a90b7166117ae24785eb27e60e941dd8eb927b217ac9f983bb074a123c5388b7926de2fca538c48f0bd64fcc1d283bb19be445c319934713f622443bc8b9907de29c272ac6b9258d337e7818bbe996b1de494145eb891e4fcc75c939d1c9217ac5ff8bcf0bb22c1c1e283b11cd917ae72485eb078a44122f5c6b9221e18cc2f58af9064642e2247c48b018a338a245c48b06c63c3472a848ba7e60dcc2478cb509162fdc51d8a8b15a62fb45dd8b7917f22e445e686b90876165466f8b4324be3c1e49f8f3699bf0e941de8b5f27be2c12245c48b170a2f1c6018c2317b249745ce86b90b2a3cc45018a01127e3c441948b4f074a2daa245c48b19be18cc9f685e91e0d367679b89171b394f9e1c580d312f325e479b53e1903a125a9efc32912ca24543e44cb5996a4f9a8b0c2c100e9337e40e91fe891f4f7c9f0837307820eac1e1916117ee2fb45bc8bf916862c945af848f14d2112c66f8ee2a7c321ac9f053df90d64f7a9f4c3c510153c1e78393e8a7e7031440553e9a7d22dca9f8cb890bde2bea85cc7e513ea24fc2ca90b8a7df0e3c58953ed878a48da9f5c5d316b54fa65e38bc9176e2e2c3368c66a7cf2df46068c0f24b6319c5ca53e596ae17545ad53e396e62ef45db86b927154f86062880ca2c34f842f49160a7c317a45b953df818a33928f3c71b164d3e360ff91ac818b204c0624e1397262dec5a28c05177a2fb4583843b14c9278e3a08102818b2064062461786ee0e3c57b424f93c63e0a062d1cb018a030c709824f0866479a2b3ce0d166e185c5a8424f849e384c8e580c50e824cb49a78f8d0ace1d040819340a04f409c6a8418d886e06329eecbaf27b7176c5f953d99cda2ffa882c7790d722e049418b2d16962e6419191049d6f3adc5d445718ae2181a9ebd3d7265e445c9ea8606a7af0d9460e53d58ef2040c5a253d198361e4c61153cb97fe1e4c60253c9970a2f1c6118bf716222e745a7937914c94ef65e48bdb27771764589538d9bae4e348414e139c26030c2dd80c51c26))) (q (q (ReplayFast.packedGroup 6 0x2ebc5d98769103a2eb24d5cbb7178626ac5d0510f81561a0c434873d06aa395440e8a7d19aa1662883c0ab0d064d0262fd10f220e2fec3b78c5ea21f411440980ab0d061a043428667221e2f6c5c68bd9179e467c79883090ede280c4348bd3122e1ecc9cc8d2516421f9c5ad510fa21e2074705510fa252443c2ea8bb3103a2a92887d12901561a0c33388691a4a1654887916d8b2a3be42ea8b56a21f21a45cf8b6d221e0ca41aa89650e8624543f38b32a253204c05586850d024eb48ff8e4f10d21ecc9cc8d2527c541169ab8b3e9df30ca477c500b842a3374128c28505020b741284f03903a45b275bc9ad22b533e61dd8e9699eb1de45c24ce996364a7c5aa459ba2222c022ccd39317b1096e437830f0f661fb2078d045196e16640788b7d0d8220745bf40f18d061a04342825b102603c4606859b18f330243b48c5f903a301a2cdcbd1177e0ccc63c40f190260ccc360859b268203c465a81030e8215c462f4cb58d723ada078c33301e2317e40e92c494bb4d1c5ff425b90261fe434186810d0a1a44333860104b629745218adb21e2303c5ca8c0d058a4f34633883b0c7618f4500892307ee397445188ff12a9297630086670d221a0c12d86c1103a4c82017c02f1f2916668228cb70d061a0434286670b322efc5e88b7d181e16547888a0114ba441c5df8bd10b2a0ccc62f8c7981e23c0a62fcb7d07ea303c19188db13de3c445008adb14862a4c6048f45105243543c0883b0a8a1e6479d4a5d9e622e52512c743217116662cc935493571e4c52e45999026411465b86830d021a1433383330b32166c99283330d0a1a0434186670b32166c4d58a2518be31e45e78741269d31e62ca85d526824dbc5d74c5f90da15c467a83f506460ccc081900b19f231e2512c323196a236c4b289ef1402374486a87850c761de454d8a4b15c644a460e49ab87ea0ccc2cc859b01e226ac53c832317b62c045e788d116b63acc674902081e321b42b881cf07861d0c6879089026a04cc084910d01e20c3c22f8a2493570fd419189ab16022e8c72c8c5e93570c8c2ca85d511b625944f78a011ba243543c2863b176a2b0c5158a7b2251166e9d68bb710da166c727932d0e8232ac2b889aa8b370c3c43693170ae2073c1e18743096a343c22f90888b330c8c348860104b64ee45658bdb14662a0c5c68bd918ce10ec1f4863b0c7a3cc45018a01121624fc491859b0b3216bc1fb83d9067a227c0ed887ea77316541918965140217545c48f3117694e66186939884b70c8c5c58ac7145e2f245e383e918ce10ec79885451402248c12d52d9903a4b629d6c01700364eb2670cce11471267600b801b003226729d6c01913b13cb61ba8def067207e4796539d878a395a9ccc7430fd94e3639e8ce2a08b02ac6059045102602ac60f881d01562f145c1832317ae165449f8a0311b627bc6058a9f15ce293c6098819184243545148a310eee1dd479d538b940222aa822c6c120894dc644d889f10f2237c0678339067a0e24101536f8f263d127d3c70f1f4d4d8e1ff93e6a08f1e0482352c190664b029aec69102f11bde38686f6a53f1c5494f53198f9e4c620dec44103794d1e3e793d4a67720cc9b1402f807a00ba71fc39f1c7d093e1ba824e8f5f1fe43d740519066014230cc6190ae112ae05184aa8c370e2430d513b90de44ea89ac70b14c1002e199800a845b1b1411646a58d4a44d2423c70f108d489e3609226a3eb47d409753198dc24ee293ac323273106be34481aea4430e9c91046a987a21aa2532c47b14c921964329274a5bb216499d513388be44ca61fc333187d357e1cf8d5e87af1ffc1eb4e2f899638ba963c0a101461222116c797045a1bb295ac79518b51e863d0823125114a4605993bea51710ec4558fbf23e51176607845d0e2a2cca92ecbb717162bfc6cf8b58a49b2fcc5ea85df1619443e5ed8b8716262e7c8058b6d0652328c6cf5105842e1b62055c813015543d63fa8ea50b1d42de2ef8af49e1f0ce493c89069d63213c4024e9f99062b82736cddb1e01392667e81e11d6138fe10a93c709460a126eacdd50e361c4c5964dd5975e1c5458e4da196be1f9c5924d7da1d22fca0b5c86d101902ae06280ab02d6356e1db880a99bf1c545924c89842a4f1a643c5a11b4130b62a786d682d702ac062816b10ef0eac405416b815621dc0b549ab977e2f2459e8b5917864e0457f87931d3e2b0243bc0c519d517ae8ad8af282d73c3c43b85eb103a05aa144c793089620e4500892314060fd46be863d0c7639220b5ce0d02d60a245be416b935605ac5e849ab93562efc2e98bee935739442ca911b26ca26ac5008ced13a6335c9ae49ab9b5e31845af45eb815603142f548778156031440c8c3d1cb24b72144cb7916ea4a2c5c38b7f0cda3d1a0b5c28916b62cfc5ed9397135502ae0628d5b01562e146068b9d02d6337c6118c9f27a222ac501891710ee350c5b548778fce330459842afa49a2eca0b5c0ab181a2f645ce8bc7170a356c0628b4f06460fa492e816b05fa2c442e689071972159c6168c2282d72e745c28b4f07d20c8c5e38595181a2a8c5b58cdf086e0dd46438c23185a002c5018a07121624fc4488e03055e21da055c0c50156350c0b58d5b0156337c6ea80c519122df45b78b8717022d4c3c984411072280c48b8dd719aa) (ReplayFast.packedGroup 6 0x19ac5ae54af96ae2bdc2fa8b5e9fcf0fa47f38d8c9c87390c9cd8838a9572d0c5c894ab16bd52b68f08b991696364c5b354ab8882364a9d0d3a100e93ab67b68eac8efb1dec3be49b98c3e16f42dd80dd01ce139c27289b9287a01d2a54c21700e9529e01094a583d23d0a4c4c4f709f63172310c98917d22fdc3108bc6a947270c19287870d9225924bcc3ff12f1528639d8806a93f1ceca0645338ade14ca0dcc48109060bcc0dc549d97be1de45f2549b8b2e16545e550e387260c9c87154998ada15e435a5497a9264952a4ac3b71dad524e9ab8d0f22f303ac1de9179026952462f18bdaa77b4ef4a47ce9d01554ef61e293bca91b0ffc17f87ab090139ce1ff84411b0a3cdc73989faa9170e2c22087c92913245c79b41878312061c1ac54879026306aa37d46f178952164a98a14a5cb0dfc5874d1180364b920c2c143277d055e0c281571a21520e3ba8777113d52062eb8c5517a151fe58d839b15f551f617f82271a22121a4a6c94d06ad4ac62f08b70838b0714958547b8e621bf26d0cda117dd411e0a181db07bd3f5e3c08fd7208d51e65ad837b167d51de0a183de85730ae414e51fb98a60904a3a91fb0b0d51d61209212a893042ca24547396fe10dc5b254718e521cac58e54398ece2eb238ec71d18322ffc3918bae8e3b1c74a1c8bb0a8df2ec426b8c00a8772de45af843717211c7638e943aa8db1b64109807498870e0462143eb87d631ca2b9c7330ae51f9631987e4a8d7510c5d594698e462feaa33c3e91159519697c86d6a88f511c5d587291811518e18a87eca8c30ce458a545fa2fa2002a2ec3130585516e4ef9332a17b2acc85e8aaea1df43bc5985459a22a2e12a2bcc031a763032a2acc3f185e2d32663ccc71001514e60a86bb18050b6e16d8a40a8a32dc45bd86f716e9513e5e686f717d951366438964a897510c38b871919aa2c72a24c3a306d5511e3888717175d3a3e1888e8ea88b2e241c68b3aa8871c2c38b8ba8a87f1c44a1f544189624f1425a543f8e522eaaa1ec20d0db150ee3948ba8a8731c7c600543797122d5c7a08b1ca86b2e148f98b9ca8671c8c3928b1ca86308fc909542f8376120a7f5cb9d1662300c5c28feb169d50b61c48af2a8574d5c598536387fe4d8aa0bd4171399410e8218b90a8532f3458294278bc62e9a8afd0551fba27ac8af5425a6ae18daa11c0dd0b7d50861de8c490022202aa0fcb57283b176c5ad541b973244745ce541996ea177c57c4d9d9b3a4442a0bc5db133950561948c68a8272e5457d8b8d17122c6c6348b548b33166460654119d822df28bdc3c11b9131a627e822b070603f4634915a9ffb1cdc8bd47c18f823ff2a07c5070ae5503612083af2202391a8bdc7b522f5502e93e8480a8131f0c28286fca80f0c643f75405922e364a6facdf5106d500e5ce844116d550062ba85790df94b46414877925a10b8617082dd0dfd4ffe5d7879117594ff67fd8c049d5701c47554d2da05e20e2647c5731a5a323c37f4045808a011c38153fb90c233da9fcd02116094fde17f824ea7eb2d141908b60a7e71c0c37e82eb0f9540468088bf8a7db110475045738e0643e437e456f8ae615bc37e53e78dfe15dc38153e3877a325a822d18b096126ae4348a248d074e64588452f84563a82078c22b0f263a82055ccb70ffe02ac41080f113564114341852f26a9479e6b18ba923ce2fea9ecc2dd0fd94f5e2ea8b8ca797175459f499f8dc641544eb801b21e2267c7ee53c78b2a409a4cfc61b133d46ee5ad8a7916b102ae65b87ff104203c44d59045098a02ac2978813209102ae65b87ff01e226ac055868510264f1c98b881d249e29e48dd53c78ae20f0c0e790890e82343a9ddc3c3039e42229dccf750e8a20129d6c9071bdd40861909020a7332a545864d6d8ed235b29bdc71308594dbe26c8482a6c70c841ba8258a6af0f1474b534f861e1fb29a3d09b175d4c963b79321948e2a5c56f8c74a5f728fc5478ad718e94b161e08e9685070c3411e8282a3ff376c75a4da196f236845c851d58fea1fac170831883cb2fbc592871b03c9335e41492fb19ad45b6585876f160d0ba617491a7107544a61ff8c92a21f0c849b15107a6f62e02805c7410776402a6eacdd518122ca43968baaa13b0ebc72b442d885a36c27f8c37506fa2c526c9c3751b253f1626486d69efb010c022836c84b309644144f4f90d63fc270dc8511c353c1e3a1880a9e0711ac0868cfe9df31b7400886d8996b0ffc7be42f78b0a0bdc3ee44ff89fe3d3a63cc3af1d2d317e39e86d6805f0c841ba802f0d4929f658f838916b235c41908f948d4b0c8422083751e0d1a0e1db886d1fe114be05584c510261a0c333852f23aa204c35291f9242e393c2ca8cb51df11a9640992bc8a5f204c05586850d020edc43686a521e214bc8ed46a5815613143418a7d01561a0440983b710da1a1462f8bd9179e467c8c3852f861e1ecc35284b7083614bc3f64c5f81561a0c333934122da1ae49914a7d898a2ef45d08bc9176e199c5ac84fd0e1a3acc5018dd71a7239646b849aba6aa411462f88131356303463c8813135602ac3418c0d10d21cf484e83550e9a29f24d5c9ab0d82427478191290baa3f1284ec0ab0d0621a439e8355103a29f460a49aba20e02ac333910f018e280c6eb89ab2252175484e8bd8a253)) (q (ReplayFast.packedGroup 6 0x44348afc6d90dae085c2738074a21b03ac32a85bca2072c4c3c88b0aa1e319ac5dd445b88b6005a85ac6ff27ce1f2a672c86119c941563c88c189dbf478c8eb43b387663b5c20d93a09a332e7c5b68811103e308c5c38edf1a323c0a7fec7391ca53f768c5845b09653f46120873909e93df65e2862917cd1ee63dc87b7002d3c5e5808ba30bde2eda454c4b1096a22a49e24cb590aa32aa0f0cbd91d8a2c0459f8b211b0a078465a4e3596ea0ca45ad4a8d803e2a32688d0b50341341e0f4824a93b303a483f46e395c2320c371402583f20024012833702ca3c5a4ebcb9f10322e3a4e8c03b007a2b3453742d9906e0b6441d49cd8e6e1cec08143bf877e341a4cfc741091d23e647c887b027e4efa4cec59d204d1d860ff865320fe16ec06584d10ec10d0e42f93e516b2194c83f88090686526a4ccc5ef15ed26465b68eaf16b526163ea848888e311c400b4931971e3f44591490fa1162cfa22ec3b71985024e22e8c1c81230e941a4408f812602440478016914b16745c64895a8722ea2203c33b066e059415a84068dc70e141158ac48abf35143d3855f0de10d9e3fc8325064e21fc7c7888b0f521bb20bac9dd18c608ac1c289e513621c6437687f906b60d5c0c986c30de2089467d85e101fa03fc6548879112a06fa07bc1f91f52259204dc38d1e6d023632c8830808f219c4184045845620e4750804194061fe4046403790723db423f40238646167409f80f7019a2444452890e80370c8c8cd40198642522a00bc01b0032005c1b380471332008c1d88f7c8047011c4cc80451a22005c00c801b06ce467c0118fdd0082275c01b91eb1ffa21446718f751aba43c44ce873d20aa1b8c11584fd132234e40ff86b9135a26d468e88f50da6144c8a04041808e266400b801900360d9c8cf80412776505a01bd19f282e3f741b38175008e26641de86e306420f1482a837313ae110400b80190036011468880231262026c01b88691a4e43c44cf822b06ae245c79b881113a105d64eb8fdd008e26640228d1106ce2614011801b0032005c020910d1f1604cc09880e91c6a05d44e881d5135620444cf4047a33e178c4ce404586ce467c4ce8045008e176c2f189cd1332325c42f886d23d6440c4eb89d91fba38d64c2801b0032005c4988041013600dc886813101d2032c09586e293b3006c00c80171ef904ae2208375064225e2023c04510120d9a022c045133a1f3c4c2801b0032005c8cf85db0bc627344cc804713a2194c83f85bb0256488c8f64047808a0d9c4ce80170032006c8cf85e313320f141de87cf008e276487885731c6927663718367133a467c2f189991df6275c1ff905505fe3c7c7ee822b22be093c220881b23d501164ce919f0bb6178c4e6899906ce214c8f588030032006c00b804521e221b44eb885f22060bf41de83c51fba1b8c82a822b08820ffc9fb49858032006c00b89d9233e17544ce454d81ce072c096436786ce1532011d4cd21e2008c2a687171339008ea6690f10032006c00b898500461c4c4ce4985933a5334878801b0032005c38d8985233e176c2f189cd13562662a66c7070036005c00c80449ba719cc3c98dd2a5d74bac40454cb87763e2a975c80b0e8621d2852c77917d133c667888009c932b3c40c8aee9c2f19b43348b6d10322d726cbcb6316da1e4c3358836994b42946a846618a9e198224bcf130e6e125c6528ce317f1329624b8ca51c2e2f6a652c4971f160ef439b85df19c62c4a24bcf8b077a365c0a68737194a125c72492eb299139261de83730cd619b45c68bcb160239244108b74a5d7125c7c583a5077a4baca61caf70bbe2d6a975c8331f160e9424b83bd06e61cdc652876f25d6280c48b94c70f5a1bfc11094cb0d52530aa65cf8b077a207ca6352eb9d6a207c97554c797a6177c58543eb87da0faaa62cc230cd62fa28c3c7510c15365e39b8d431b2d3b267648c229d8b2f345ec86231795365e39b8cc10e6e338c30f939b1b2e3e2c1de84971d8a125c7c583bd0c46531c30f939b092e3e2c1de8737194a3c4c6cb814d103a2084a6486a924c6461c33694c4a9932c1c2ef8bcea98f2f2c2ef8b02892f1cdc0a68496a98b20ec503876f1122090a6cbc737194a365c42e949b084a0d0c21391d50a961702a4dc85d10614e6e7898cb6a0ef2d5483b8b6a9ea3141c8e18f509c9b3934a4d8bb6a00f1e3472146a9a00e1aa49cd54c39dc64d241ae54c197be2fa4a5fc76f17c52a6654c8bcaa97b16348ea531b96ba11045c7414d829a3f161078fd29ea31edc3f5414d8e6e05347a88fc51e793d467a8814c9c9b526c72652b3973a18a45c54f038d523b8a0a6c737100a1cdc0228cf92636025c04a814d2566043412585070e05053698d8095012e214442e8737008a33e488280750dae151c2838fc30e06092c781814d10454c6e39b8cf9220a32949f086d726364be2a5dc09906314f86a3d87b70ae54c6e04c91c0a567051498d4f518e6e1b5c3dc8cd509921c0c6a1824a829b04340a68cff01924acc06f854f00e9125e40288691ea2202c1db8b911a86338c1de837317ee2fb424b8b5f160a2f3407e8bf908821bfc110835d122e280c6b28ee517da4f845fb44978f5a125a7f3c3211fcd52e661193d1106d52de11584fb0f2a1bc2a5ac23d159152ce6b28441280b501450154b196be) (ReplayFast.packedGroup 6 0x2bda651d3d90e86328c9ddcb1d236f47245904ca3a36e1ae47068c8304564eec5d18b3b15fa03f41bb8ca306b54eee8db86b91c1a4eec57a94eb98d22cfa9ddcc83113946de8ee92ec80d701ac5444619aa0e2c72035d50d29d601ac9ec87431a1e0f0c9dd8619035646daa75d50500d54f7e32b8cc89c4f389c00b406b901e01aa1a1c43729a501ae9ec874306862c745c493df15fa0e545da8737175647745d486b91906217440a8b7109be53b4692806b16ad4f7e9ec83430e6e320c3a191dd102a542ca764343aa1e53c49ec873723ba4954a8493d72a1a53ac9ec87431552205439b8c830e0e0d0c40890fb27be178c5ba550faa1653c2a86c5a9196d542e42e8d5caa13217469255078bde2bcaa78c81527b21cdc641874323ba53c2641c81319063932a82c85d11e543c68788bb8aa072f842cb8bbeaa032e942cb8ba0a9ff2c8c2cb8b1ea9f32bfc2cb8b02990721746418d2529f153f65e891a117a553e642e8c831e3e204c9ec87370e864774404837329f21fec5e78ba316422f445808b3f0ec253ee2fa8bcc99074f643a18d0f23ba320ca7d8a0b94be282aa7dcc83102a1fdc40993d90e6e1d0c3838c8b20e72e345ad8b2117a22dd43f38919136237844078811272d320e40993d90e6e1d0c42e8efb1906322c6908b3e99171fec3fb859d174a2c8c5818b5d18d22f82641c85d1df6203c408881320e6320c5ad859d16b9320e40993d90e6e1d0c3838c8329f22e8c5908bd117a62c040ff8377009208ac6458ae0a9f31674a7bcba529eb178c581507397b616745f5489d901e0c8450593d90e862054383885d10221cdc8ee94f3135a41cc77d89151c16330c1b992551e0243ec22580fd113953ce7058964990747749ec87070e6e2fec3a18b2704560ddc6414ce19752176c5e74c83902a20445bd8bfd08963b8c6418da48a1b24644d88cfb122a347435c822b22b607fc8a0850d20c5282e40993d90e6e1d0c8ee88151c1a282c5d48ba3174a2eac10d859d0d72328a505c81527b21cdc3a191dd14162c9c5bd8bcf16c22e4c5fd84fd29d64c32505c81527b21cdc3a18a0b16ea2cfc5c68b5b164233845e84a0b902a38349ec873710261d0c8ee8a0b17c250442ce890711b653ae4088e0a941720549ec88130e86282c5aa8b35162e2d4c5ae859d0035282e8ee93d90e861cdc40994eb102a53cc27e86b91c1a456c5918b1916362c542ce84371fe20fa446d87fd0bb6241c48d8b251416194c7e554f3935a347ca79859d168224c45bb54f393621ae470688d8a9d720544098e4d27b21cdc3a191dd29d653b4a78c5d529df2f3c5ba8b3f171a2c8400d8bd0a9db2ea459d8b71163a2e2400d8baaa9d72ef45b98b1f177e2cf400d8b8a9e2f3c5c53c93169d5b1aa45ba8bcd16022cfc5c68b5b1d5a35929efc32927be259448a93b6a1f72be45808b0b15fa2c2419490faa9d3025c04a87cca9cf2e3c21d8b76a9cb241c70140c98192023a80ed01d1689538e23384b2821b2e1c1918b508087043402154e196ca2e5c5f8808b17c535ee2258d7aa8c32f443398be094173834a088a0b18fa5182505cb3516c2282c58b53d990ba20128eec85d1a5146c617593d8a35f073c43784b6a1b30dac684819d02ed1a8e35192609da30c3c23284b4895b33b44ae88290c1a0f9c09b83e489471fbc25187ea856f2cac3b78b2681073b4458a8eeb06e63ba41c9808310ce2cc44378b2d10b62ccc0818b19103e4772084c4ad236201bc15b83e5104232448d7810902a1020e57981cf162a020c86c84b50962436415f91b1a3620da286cc46308ae2ccc0818b1881072bcc0e7921f21b2020c8b18315096a118400b858b25e61ad289ed13d0cb143660e7921f21b2005c08591b7839e46da89ec4212279487e187921ea9bf30745c08be517aa3db63398f309c572ebc5d684df209d1276715849d08ed353621d8db31eda3532493c3e1124e1842778cb3f1de219b440c8b50a173217c85c54dd89c601d26dcc7411b71536e15e8318a9b3320c63e408d842e0232072c0e507460d223c5c9bd0f15037e06f808ea9af107c02354b99aea47524adc68712b538563968e14a9370ef479553ef8e7a3952953d2a710713566a54834691e31cb41ca82ff07de10ec4788d5892b71a2400b492792b6249a3f9c50723861fca8d5c743235526e606580e727de0ce2070c0e11022308a070c6d903e203845998b8729362c4ca5c8b9f071226e426e549b970e0fd436c81f101c22ccc4028bb506460ccc1c78337121a33ec2f4886910da30748648b9e81c316a436b86d909ce1394109820900ea023c070949b0b790b6e3f587ed0b1638bc16d87648f674f9ca3287028f631ec43d98016a9ab217c78f54d38652328c77154d1835a005a867c3ff219d533e073817f0b791c8617f872104c553361de80e9026152e62b88f66a9372f2432a8f66a9170f0c6615439812e026423b5417a14a2f929fbcbaf21362eca19ac9a512d224fc64c83350b6d4f961e28e9ca7971e4c75753c5a7962cea9d4d19f0b7a40949d0c0e1011d492e3bc924b1a71491e434881f24e147b6a5c8c0ca3d70e9482d809503524ea20bbc17703a5478e3d4844d1071475e40e85310ec93e463618f909f7b119c23280169c33386460f4c4b9f7a2c32275c4eb1896023a8e8c3d7248d467e8b191d0a337)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ade52f90409c43206460e8ae31536292c80980cb0256521a52fc207169622345b38e6117320dd41908d6718122b8c54d8a4b14be41d45f98567183a2f542ce8673132e3c6c5018b2d122e42e40178c1a94bf297c60e8baf1c42214c7ba8b2d111a2d9c1038b4b06422ebc6b38c09102e30445ea8c4989fa167436089d31d6d297e7308207111a359c5cc8b67088220cc5a58375064230245ea859d0ce6283478d8a01165a1d047798bfe92c30f0c40544e1975e16ec2df861f019625842708c1a92c32f5432993da89d720645f244e1840e2d2c4468b671cc24d8c5cc420781d216fc446811109d603a41de8de71996081c108808f09c2533c03a44eb803a007ca118961210a08542a784ea822303a41de8d0f22f2044452f84e7199645841a54111a99a0ef46fb819d28460442446c88d20f231245a5507997aa398483c8c1d175e359c60484fd066622341d8880b0e0e3c7c5cc93dd29aa10cc5f28673248e280c6eb8db118224b8c40f874106c9491e5cc8c1d1ace491ca6f507987624a145d7488d87622ebc5ea92850762202c44686d5277a2d2c5ea87411e3e2ebc60e8103170241e443693daa77b03a495f50799e3e41e443a8d670762202c0618be517aa30743398c090e0e2ebc9238a03103e375c60893651be141e65ea835120f22eba446cbd506a22ebc44690798bb641e2446c3b117aa2ebc4469285992e4f6a446ca151ace0ec44058e611732307460d8bff17aa207c44686670ce64a12446cbaf181213f43868b8108762234925c81d17c922362ce8a0d140625bc6eb85d1111a492a971cd672772214c60e8c1b08662f945ea867325c51a6634c8a02a5c716ec30f8c6725c539864bd8e609f3b0c8435c83770e1e3e72255c70f045623b448a89ad1402098c22988470abe12aa862c22b06ee1c3c86252e3903e445a7c1c13d18e937ee40c885317ca188c5f9435d86fa37ea196d4891f050cae35c8a0d2116280c195832d122e375c1ae92e31a714eb61be8321275936fe6df833ea50b03145f24f1b983a30245b391e1132e376c63e4d6797aa359c4bf8c1b10be4f724bfd3131ace4a1441293bd10ea4f94687897f16960ef4355cdf70d5642124bfd3e5250a4ef460e8b9917aa0ccc78d836517fe20843998be505fa19cc4bf53bd9ace2f5443693dc9e374f949428c1d06663c0c1b2497f96ce25fc6b24f038d9a207c5524d679e3e4a1460e8bd515c62a6c5258b671df62e648b7895317fe20241b983c5077a2cb45a5832103fe3a2c60d8baf1ace20545c08a39121a241c6408cb918c62884a56917f1e06417c07f85c910fe089c420888b0f463c6a9d6c1ff1d154a16942880f18354e5619081ff11b64eb2942c825250a205ca424dfb87fe0c846fd528590a639826a0cd41066d3a2e79b83ff1d15323e0d68c8ea47f03a475150159026206480a83c524c61e74a6351538bbe2f4a80acf072509385e70b8bee9fef38149424e17a02a2fe211fc819047e499c409876f25e1384e72c8a14951b2c141bc8b5e8fcb1f9457b8b3507162d523adcb3908822d42138cb5f1c2e2d6a11fc23f0f1a384c39d88051d3a0ebc1e0837320c24f94409881904e221d43db875b0e062a347a1475b9032088441086a91c1a498c750920c84e31cec402881322a508fe138823f22b109c6709873b100a3a741e0881320c24f9440c875b10ea1bfc37e82711fee025c2838a8da5f22a327fbc0170a0a38ca3add0130866190c840875b0c3a3fdca008685281d384e70983c5291d384e9428e5910264ef48ee9285015620644108f131c264f2491f89ef19721dbc9ca53bd8156204ca658a14a3bb20649de42078776081a8dbc17b05820d142145141878a528287dcbad1c2a2caa870c76917c541e60118bf329aa2d9a839c79327d901163708b39162a2d4480c844100893f261908e73871239ca760c321088246b274fc3c11d39333e2259078990724d484b4a6594ca2beca168af494cb29941c7838b1635299659c83951629282e0818af8878f20141e38808913b2154479485d97862c7c5e08bbf1fc62d623f2ca6509162ce2035cb9d17161f945c8402390ba01ac479881500d6217444e802311cb2dd478f929280472274035881310ba3c7c01194f51795008e44e8a0b10ba01ac78f835119064f6439b87430e0e4774a778e9f14862fec5498b2916122e547608b47009207fc1c7890d199e0fa41918cfb0ffa008c8a090e10d7e3f2417988e49d3f47749ec87430e6e320c44e8a0b29de21740358f1f0bc6006e5838af31e4a006c57a4a0b90ba3494035489d80d6320c9ec87370e86477442e8d2529d901ae44e806b14164f62035c89d1d3e01ac9ec874323ba2ef45d08b1f16b22e2c35c8bb709fa4c3440a8b72913b227442e8efa9d3f227442e8efb00d64f6439b8bbf141722743a18d0f23ba282a44ed3d90e6e2274651cbab1612178c5e8489d913a20549ec87370e861c1c8ee88111c1643ec6518b5715ee178c8394ca3913a43ec9ec8737101e204440a87430e0e328c10d8b1d176a3a7c5d64ca3901e20549ec873723ba204464187430e0e328a87dc85d1a41328e70591b719462f6c5c394151625328e1158e0b21f60e0c65184fd16ea112ca694ca39c16456c4d694f30bc638d244ec81519064f6439b8ca3168e22745b14ca3994653c65ab8b5b0bc6) (q (ReplayFast.packedGroup 6 0x20b41a78f1317020bf4a6a873328b120b6954935316e60d3c5118abb14e62d4c471885f10a621b45c28b870d522dbc4168b3702560dd40658f372026245c5bb8b751b2628349a4902f27ca2c62472c73322bd20b65ba834f26a62dcc830882c91c74aa41a7895316f63c4c5c088e3069e4aa44a98f13222d0bde0f4821885cb1c7c17b879b05c9238e85f8b848a2719ec686435d8e2a31f43fc8de0869f2dc45ba834f0baa2dca1a7c513069e1314954434f869e144c954852f1702238c42f8b8516de2df44298b870f260d7458c88e5166e1dfc17f878107121c143488a2315762dc45ba84fd13522be477c8b770b3a19cc9e585e31bea280c503862f12de224463985d1091223549554af98daa0bf494949a996ea2dc41ae8b1916de239459b83892552238c42f8b850e0a0d3c5be852f1702214c5c387930e2a10cc36e8b7703e24f2c501890b1bae296c6a8431f852e0b0c0f782dd063d23961a792a911c6214c5c385130a5e2e041ae8b7d1a862dc4687848d16ee2dd427e859d0ce64f2c2f18a0315f225bca6680f30ba1238e28988e516e114be39e8c9e8a270d744718b7d06ba2c645a9851317022cdc4d48b870a5e2dbc94a8e3d12f62de2297c7930a5d26a62898817101e481a289c34f0e7a338c2898b3706ba238e5ba882d96e20444949451380462e141a7873d16fa0d7458c8b530456144c5ba8c3d0ec31d8457c4513970e2d4c5118abb14e62dbc354832c86bb2dd41ae8513077638341e28af907822dbc5be8b53069e1d044168b810bbe2de42b38b870d521e4c953482d993e238a289cb750a262dc46e38b7910da364494945139cae0d3a1aecc79069f2dec1a7835d0a2620b45c08c75260520b642880128a270d741a7882d0a26214470d8f75078d20b61ae917b069d0d761ae92948ec3178c5b84513869e203c824435da6aa0d3c2898b79192e0dcc4298b7d16f62c6438786b915e24f8c78f8b6f166e38344d48b5306ba1d845c2435d8e0a0d7465f861f1059144e58c834f10322ddc5bd851316de49bc0118851170a188ca0c8f1f1aba2d4c1ae8b368a270d3c5789418869f0d3c5a98b7524de008c5c28b8714462aec5398e3d16f221a428987431cb226ac4068b6f15f20eec00c8b368a272df45bd8b190e1e4d541a78b5316ea1ae45b884fd0bc6456c57c89ad136a044468e88f5166e26a486285130da50d3e937834f098a21ac77d88e2869f2dd45c3926f16fa4a8c434834ea547008c5b78b8516f6288c55d8a731a4a3c7c0098805166e26a457c8a650e0e1e145b887830ede03445bf89f514063cdc6c28a310d16110c62d8c730c5e20745bb5297875e4baa937d117170a204493750bf90224a8a85cc86910193b763a086d89c7b2dd46e3c5db16e136465be89ab170236445c387931b8e2e14a6a90b91c861d045018dd728a1371e41289ab170a4d5c88b4d91878a325a2c8d421015515ae3fc86e906b500562c880970ad60052297c389064211042974d61839e0ea425a4cf58ac60b344534c75909e33d24a6c7a90aed1d8e3c1913518e91a2e2228e3c8cbb1e6c2bbc4431071029e17f8d91014d0b96453877c84df039c36b84e709ca09bc03a41918322065c172423ba2c616ea0a9cc1902a630844078c1f102e371a0a9d0bf0e0e30645d8871d0e261cb46058b2f02a634cc87692b30aee3d0c97c84cd0d15054e94b83d116d20ca4225815309e608ec989883317ae2ec441185e3161e30dc1afd07f0ca6039c812919f04df50f406e423b96d22f5c40e8d0517ce16743398a0d1406280448b896f19da174407991d1186e335432e8b4d2426253461f86d904de35820a9d297089620cc5eb83d10e061bf411d82210f1a31845018a0119aa245c6768b4d06be2b040798b0f02a61976408881d0ec6307c36c86f52046084c06e91bf1dc1054e94b83d127e64b8404b856f10263b7406e85bd019219740a9533d80860514064531390264b8294bcc191706205440f9296a5c716f481280dca567302c383872d21da1c0a867c37d28f906e61ca81b8865b0dd41964ead90663ab2680c7f91a013b061ba8ec08a1b1c9c2864fe787125232371c3751fcd05463ff805082971c6437140e38716433a047c0e3011d05160a2808e821f052c04740dd81ba023a06dc0db011d02be057808e803f007c0a8401d803a043a942caff16063e04588524d964618a458f5247a5662e3a916cc5510021c6459651ed840e49328b7d4c523d9458640f80e0a21f20dc063933ca0f3081c58640f1964603c45f04dff9d5e13f46ff5075a806308a3adc75b166941065258a9b15c6306c60e820716962c345b3916f1732443c5e14f1b971e165c5c54ef397a21c545904eb793f6032c448922903621222730c5df15f9388632a93a8918710dc4614aa995522bec58d838316a931c65ad8bd917a22dd45908c711719359e10781ee95a330245be8be116522c245ca8bef05fe353252fcbe516462fac5818b77171e23c45d24a0ba45a2efa16fc4b705be12c2446c20715a105260a4808e81bf337406f83488aaf155c37844eb94162bd2070c0e116a10c6e348866909d6496216fc2df0635138610385dd1831081e98984e114be2f94008888d16ce359c6048207169639845cc8a5f17ca388440c91e1183a0dd45718a9b14963adc60d8875065a203411583c51659) (ReplayFast.packedGroup 6 0x63695386b90ace006c40d834f031a2cd459d8b3905221d0c58a930d09fa2cfa148cb3b2566214c9dc8dd8831b4a9c42985670036448c959881b10320b5c3a193b9031a203c184859d282d06361a7936d29e21ae46d3885310120dcc21b818d1746426457e418d8d72214c4048373052213ec27e84f7159628cc49f89650686249448a818c852310dc1f486b910a620241b985670e0e23cc5658a3322120a44640c80f17b123ce21b90990ef2203c58842d7a54e214c40483730ace006c89192b31036206416b881910a6206c1a78c8110120dcc2ce88f299032e945ae8b23171e14343f348f397464edc5c68b5b0a1a2c8216bc6b90e8a008c2cc8707069e53bc49f88d912ca236ca768925190233ec4d88915120e13f48138d550f0642f48908931193a29a454e82d703f2080458d843720be47cc09d8f1d18e6134c78284c680374acc429881b254e206440b880f10123c7c1d7938f298216748ed88f3069e006c2f194eca247203c953881710360d3c1919122a567203c40b8f1314294ab60e48016a5570adc60150c5902e4312148c3750f02534c4b2893f11b608c41178935124a241c6c683d90672057c148877f211d4a9e4078c032543205c15b46dba5f21b6a8d2c73d23494986191899c9f0b0e547c252078bc62eba8ccc6c1202945b69778b568c2f185c57a8383166915ce7b98099012a15ca7b9cf730f65452e8988d44a14708844f05015a6962eb22b9d4650ae53ed658180d31771173e11585cf0de53b4e11583429d470d941a7883327aa4cba73fc73b1a65399e0818b389bf337e47574ca58f3a32926e3c61f21090ade15b8d729ad3458c84242d78dde0b5c375468d888a4dba15bc825056e371c93444998746332a15bc2b723311126851882884cf07d413342b7835a11248628e0b104a13f473f920d1cce530440c92631da612645018dd722b60adc7fb868d0bbe40548b686f71d4512660d6914b104a206493190c5015635a441d868d093210cc00888049ccf209473f920d089213f48628e0b154a16742ed868d10d2399c15b915b0bc626b48b68965064235749564e678bb61a3455289ab1ccd1266552882510a221a424c92629cff2a942ed85e30d1a45b44348f1e835b466441281ad24d22a944358d730bc63bec8b64e678bc645b2484c32103fe3e7425541ada54235cc0d69206909718bc73f4449a18a4bf20d6caa510de431441281cf2556399c0d692a90eba11246b98073062a187c2c59261109624241df8dc522020f9c20d920d1f6a33c2484d0c51ae649843ff8aa5104a24243a38cf10fda45cc1f382ed0965212e41292ab1cce2a9443781ad0eba43146b992610892162c30f92a9062a073c96e801708ce33cc1df83e7121233c20d6c1cf154a21bc3ff90c5035a256c1878465077e4a9a0d6caa5218a21bc0e7884b0cce4aac73387ff104a498c0d6890915ba1e3495986b705ea458a959c86f0b1a162c3a38d0f0fda0c541878075002e06ac2a641ad904a498c55290c510de073c4258667062e0efc9798dc5086a44040d6883b241a005c50189db1a2e1634400841b1f6b0dec956484b8e0e45f47da83bf1ca615b4176884b0f994aae2eb9198a553458c3ae52a78f7a1d1c3f646658b161992951c303090d46c60e4886f0fc616347ee46898d1246c2950c68d0bba4662862d199104a35cc8628aa51ae646642ed8f130d194a561ff8df4a527043c1f251f1809e47c2930d44328d1199642c8664a2e71fb475287cc9a4f349c42885e8a1270e947c54fb58e0e3ed48be4ea38ffe20949348bfb17fa424c75183c3078a0ec41de91e727ea45cc4e99263103253042ce8bcea12720949348ea3135a24545fd8e0b07860f141d891e721264b6c933881b069d3a8e4129269154a3e2c5fd8e0b104a2024405885110d21c1c7518d72a17f17a41a74a1990de1ee450c90bea40f17e48b651b188ce476285fc7b9269e005a72bc7770ede4bea24cc66d0931371e2f09198921342fc8cc90bf121249a42f08d729213242472b8dc7142a21ac6ae4909a17e395c50a82b7255a0e44934886b121145ee4358f26a17f395c1b98a15166242fc5a78391254249a285fcb311b8e42fc906838524d20444993510188be118400b50c58bc249a285fca151b8e395c85f8bb3258649a285fc86b1e3d395e6e38373142a395c5988b9d072e0df41c49269241a2d3c6878bb31c7a2f1e9a88bc69caf0dcc50a82b71cae2e4c1cb92691f16479c5d4880917f6382c50a885110d23a8e931926717da32945e74e57856e371c1b98a150ede2e5c1cb837d071249a490692ad1a1e2eb498f8bc11c7b03a478f917910d23a8a6e3ce3d056e45b41ca914b1b8e483471e916d056e0e6c9349305142938f66e3920d142a2cc4588838f072a0e6c5a78b9d24d221ac6924dc79b8e2cc41c18b109b8f0adc1c1916c9b2321bc20d84b1095e073418a80749a8b256c4264d0da2a246c46834cf38392538a65fc44924c2256a4cacd450f4e265264bd10106d131d659b834f17062d4c70693c296f30dec190845296e71e9c6584af98882026a539c679088a20ea4d4c1cf10de0efa471c3ff1f0120b69f28110894b1ccc8cd41d5a2be085c1078e2082630e949f28f1f01d24ef46798d0f02620b048bc8df7021601d425281d510be4b523b0c1a900390d3e5ba87612552))) (q (q (ReplayFast.packedGroup 6 0x21841db841f095e12dc0cf8a3d03a5123e40a834e82fb06dc24787d10036305c3b4817c912b026497c417d8fa2006c0db8c2302fa29423e8c17d091e1f44758929902fa1f447588f23091e43a4247888f8bb64d123e9c5e316091f460db8bb520ce40423cccd850f1f1da475e448f836e307400d91ec80db248c036426d876e123a0dbc1b71a1641e20dbc83302fa1e440db8c1504da202c40283c310ea1de47fd826d02fa15c47fc8791036e305456f8a47152e4d94419878d2936278417e901704422d94919832c89e704548fb426d82fa1e443c78bf1101633ac7fc883322061e440db8c1526ca05f43c68aa50fa61f4479e8fc109e6278436c93ff09a209b40f88b2b21920124447478f9066225488141b782fa1e445288833202206dc8a99102836f204c3c7883326ca05f452890110cd606dc7fc87990f361e443c6880b27ca0dcc1d883bd16562d9480b8abd06423fec8518dde836f05f4430880482fb05f40db8833191a3fe44308efb2042440c83c5021836e4ffc81087910bc62f4a810c1b71a17342c9ff4c8d836e4ffc646879120f2342e2f18bd4991b06dc9b2873b165605f4409878f10661ccc9fe8c8d17e2217c4048bd306e619cc40a834f1a163cc480b8a03077a349448b8b0b024a2d92646c1b725ce4ffa55ec3890d222b7c5238a9708f653845b29233140e224405348958bea4ffa3c7cbe50f222f8a304c207157906de0be880f036d0b7e0ff8b1a833322545d740fb81f606620dbcc1d182e4424399876727f905de86c82df08c205da0bec17d036d179e1de9179247d06de9b29021204e431450a87412212206400d90fb191a4594687878f172e3af42fa8b0b036e2d2489185e6836f2cac17f8d8507fe0e244fb89fb1b86224424481bb036e1822891c3bd292648fa884d319181d43ee813902121f645922f3c5e7178143ee98c801b191a1e3c8628af125fd43165d5878f1759409e83c8baf26ca307400d85f517e540866068c1b0f1e305280ac48d101540069e88c0c95b72e545498adb14862d8c8d393ac9fc70fd481042f388060acc52d42df883e0b7c1a3403787120bcc22187a5006d16b653988a71fda16b27bcd0791ef2006c77f8bf29ef30d3c5cc8ae314962a6c83c8373183a10ec0818f37075e245c5b3812517a93c163b493009db7179457d4eb98696085c45a834893af19a433689d69bb3036400492909aab1e6433b8adc9903177c57d4ab9957223e632d842511f12ae62dd85bd01d22bec07584e7084e01d45c48831042e44141a388030bf22e6a47cc65b042e0d3432d82170b721b72479cb1716ae38545aa489d8bd2214e410834e8f2f17bc59e4045968e2c544198b4b0e2a0112304d0fb0f2a1e5c3bf878126410d0e1a78343257916668778b268687040c8a7404596722d1c59a8ff1008906b61a78f6902062d1c0228b348037006c42981ad1e3e14bc10388090786159c3a0895306861664304889d0ed2203c606489d8d82203c3b493928c13214c00d88150b3214bc0d6820712a6480c00d88150b3214bc0d6820710a635748fe801b0b320d0c42981ad1e3e14bc10385670e821c1c40c8609163a2c8c58b84fd0b3a48ba304c599003614bc4298815068606b478f820710321da45d98b6b17d20c8462445998686006c42981ad1e3e254c40b852f040e357440483c30ace1d04383881917c62cac6038b49103616622f5c62f113d16665b2822b06422eb427e8b97148e2b7c54b834f28e60fa43f3930d122a246436186c51a3e248c4d88a351db60f6455c94b711f204f43044343902e2f4c00d8853035a3c7c5ad85670e822c844a98bd110120f0c297820706e61da494f8bd9136a205448d93b6855f481c83c41ad90a6006c40482af113a3c8440d8e0d102e203c23d85670e821c1c4a9852f1032493c9b6918d035a40543c786c11916409c58e8fe31ef10abe40b88530036254c1578bd10036214c4a981ac855f369c00d85670e820abc9dd4309a3922c72157c01b0a5e0abc5e98bd50ed23202157c01b0a5e40541578baf0ed2203c5d942afa02a006c29782af069e2054927876926d90abe27e82af202a006c2b3870710a614bc40c930d0612203c927430989fa0c243b48b4b1a4a2d9a184c32306121da45f243098b3a442496542af855e214c00d8953194506b60d68baa85af1e5c95a42af8d8246645e94267902a285200dc26710a6006c6928b5b27c60a4657b85e316ad099e95388531036006c79093e31a4a159c40483bb10320dcc1338ca3102e3c4c91d801b27c60a4440782ae8523214c40d801b1a4a3c849f192a70ace20241dd881906e6099c8628ca284cf0d3c19487070dc21ae43a29413004610dc2cc829107de10dc35c86e1065208ac7bf8ed3122a2464645892319f62f2c5d18acb15062c043c183db0b461694024813b04cd0a465918af3164206362ce909880374acc0c68bd1256606345d5856710a6006c3a193b9035b178c584401b90324acc0c68be10b3a006c5b1881b069e2d1c0d68b9507d24a9c5949395102e382a0d6d2b3031a159c429880907821d140118eb8831b214c40483730ace006c89192b310360d3c95388190d72063480083c10e8a008c40b8291241a0b5c0d68bd885af1ae464588d911b626c448382d7163a29a45d942d789fa178c2f54291966a2cec57a94eb1629) (ReplayFast.packedGroup 6 0x17343a18c9f0b9a1d0c6768d8508f620cc4128ee51d8a4a5c7988a03122e180c6768d85124610ec94e815d0a8a397419183f7090a347c1fa880b06e6329c64e8fa513a2226c0ed944c899b1cdc3d68fc30eca13342b785068c0717343e78ced1b0a248c21d929d02ba151419183f7090a347c1fa88250c06329c64e8339114607c44dd87870e9a0adc7e9863f0b5216bc0558ef7141518fe67685cd0f9e0c8c491843b07ee36142a28485253a057468f8603194e228c4dd8787193a39743ab88e103b6080c1298063131a18ce6768d85124610ec94e815d0a8a0c8c0bc89650d22181431f46038b9a0dcc1c4860318da2c9a301c5cd06e63c1a2e6cced1b0a248c21d929d02ba151472e832307ee121468f83f50c6600a405988a3113e226c47088ff1176231c51c85cd0ef2180c701838b01b245142d78143010225544b2460383b6180c10145cd9786173483c46039b0a057421d833307a2094c1b287691eb2145c49980810f3632e40a18603107928e66768d850a8a248c21d929d02ba0c8c1fb848507ea347c72e86330052227c45d88a311c2226c05985a901b20e2c64e81db00161b8e101825d0ef22a6ca268bd48c670ce419e8389071600ac0ed907911461de476444859a3e33b41fa83230142028c3198ac71b3a2b9c8338abf147210ec371848515c624cc3bc8cb915ae43640658339067a0e240f88edd155d28e65778e49003625d456946e3a0ce2afc3198ac71b3a2b9c05180a11a3e0fd44128323106610ec2428933197228e4557874321b2032c19c86e306e62adc85c9296a1b32b2c6988a0d15a6404c5674a3994720e2456b90a19eba3272833cd9d15ce347c8509067193a396455781ff15ae1cf461e90c595862b2c2f18aaaa14336745738ced15c6428455b8ae31b3a2b9c68f8ced07ea1de456b90c5193a07c436c8ef90e822b3c0818cb315de006c56950c586ee0de455793571555428e3bc8e9715ad42861fa84c515a632cc3b490a1159d419e8338aef214639640bc50a390d6131455b8efb06f22aaa833caf11cb22aac1c78aaea04f1ae43028964a0431de45714f778b7a3ce6065833d03e23be2711cc8d1595367656189138bc22b2a319cced1ba216a468f86330c522b4c5678e49224e2b9c0558d9d0196034c555891315ae14bc9ab81029227347c7118aaf14d228e41b98913157d388e4d5877912fd36762d480ab00f601e403b80570142014c02a83f506460ce419e83731b3a2aac79592fb03fe2abc39d949f0ae22adc3718abe9b3b16a4055838f1fc62abca4f8ab684bb1b4412e464d8c5e33c2278c81909e230146ce8c1d0c9a3dda6cec819021a477440c8f390c8604345ed8bf90046308c5b686011cb22e7c81083c516263674711502190323c1c0864f39903204348d58f391eef20648ee810c9e7313c440c8c1d180a193632691ee8c9720648e59021021913c640c84f11e7220642788c210c8645c2278c819021a13c440c810d0e823ddc743864a89e313c41098ef8a0431d048e54f7790323dda808c10d16660e44610500f8e62472a7fcc73923953da61f993be95db23e45764f238d7e0cbc46d4ec991c2080a75ccec91052308a5bbcb231682002c5bb4eb7858205ec03a4e898882283271bc7791cbd211e42387a9088638da6dfc3f10ce6505a6ccc5d916b53466339929498a318a43398c66942f3a245db49b9903e0d3a281c1ff07120ffc6c28d4113ea1e141938325121636fc80743b7841a01d2086c10d1ecd0c7e0748eb8835b3e744d6410d976a038460e8869268204346928111076d06862c681a0821b2ed459980e1183a3c4c607871b0046308c4348b51193e1cf460281ff17b613f4a488b131e3e2db47fc8d99173e26b468f90e681c34d043e780931e4630144088c231a3221b45cf850316a20ffc5998389035a0bfc4dc831f03e207a440f810d1ed203848d6880313f926e6602873322c10c7e3e78093103e06b468c886d1e4630143e780930db21ccc4088f690a0610ac086834f1006308c5cf8b5107fe2ccc1c48bb50e5a0c7c8cf91630b7a039c4dc8b13121a347c0248cfb126a372c50b8f588a0706b468c886d0f9e024c7918c0510222ed410786d9100646f41a3850301d20eda281c0210a06207c96a41ad9a323c8c60281ad2682525c8cd919f1006085c75c86dd09ca023a0d6c7cf01263c8c60288111a322ccc4368b9f05fe2d441c49255035a207c611886d173e2d441ff810d18a21b6477c880317d640446c28eb704b1404630f8629179213947fdc0dd0b7931460f886d5235a0bf435441ad8f9e3c8c60280931022308c68c886d173e2d441ff8b3307120bfc5da872d0dae3f0436e880303e2207c1a7810d035a31448d688ed086a098c11083689a332ed45ed8d191e3e325268ccbb51e4630149a08953181e2f6c3e7809316662db41159491162604445a883771ff22e7c17f8d189ff32ed477d8c949e471f3c7914f3d83923f72791c093102247ba0d0c65103413bce1e181cf096a12c491582bf00ea05ec489cd0f122537e63148d0b8ce637d2646cdf90fb901161a7810300892b7e10c86d8957b3bcc8414a3d90da3892049cc17183a47949528bc91ece49ac42f865301265354164907f0b76139c418817b002a0682049cf6724d6217c4028741102a254c5da809312f60edea488b12833f)) (q (ReplayFast.packedGroup 6 0xacc82e889f0b3a2a0c3254a69a0362f9a52ecbbd0c522f7a51cc6b9179d266e3de895b0f76266c00b48dd91ba2f9a505ca9f149e31724e8ca9f149e2f9c7c987751e391a263448a1893371b6442b81c91c51263627888172492304a4bac73f1ca524c62788a4f153e12144918e5d253a0a3409d8f8291bb2f5c605859d13a5164e1d4846325ba21343dd8592907b274c60548078e7e0c5c1d382848d2f206467683f510521a5c5ee84f11f2e3b8234bc81909e233b41fa88291dc220946598c351d8917364918f930eae1732325c6051f52076c93a45cd9e3a0f7a07bcd1f07ea0c8c1c68d8b1f4a03da278c4f102d64a822e2c2b323be0972278c2d302d601ac67683f5104a30140868eb90ef2381460e44cd85a601ac67683f5099a2fac7c08bc8899b0b4c6768825003624c2169c06b103204348ee806b10320434169873b09e2347c1fa83230b990b4e03584f11a3e0fd419180ab0b76030c2e642cfa802323a0b5c06b19da05ac63c810d1032006c169873d059e2fcc4ba8be4859f05ac67683f500d631e408688290036206416742d39a3e0b4a0b5cd1f02d60b4e40583730b8905ae0358ced07ea1cf43a08733021a192c414801b02d637ec167c769102e3af20b5c06b0e66192c4128741021a006c67683f502d61cf441486210b52151424289231a3e0c8c19983d11012266c1b98f790226329c19c8e770ed21e04451888511fe22f46ec416b9a3e0fd4191806b258a04346e483730672032c00d881919da2094414861f0b7a1882035c16b059e21b403588090782040a167c06b099a347c5cc877917260b3c1b98e9702050b3e1998c9d03e21b643a08e6680d705ac26682cf00d614bc5c9406b82d601ac78984cd059e2e544348d1f07ea0c8c35c896505a62c6c534838f06ee3fca169c869066626ac00987e5171a0ce42ce80cb20262e3a167c16b00d63c4c43484851246347c1fa83230666131472c8efb0c7e327419c81f10196404c34b8a690a5e2f7c1698a8f153a391422582cf1cb90b4e7c88f5717f50b3e68f84c51cb221a477d863f067202cc0ac81f3019607c4653902d10fe23ec3ba8517059e0b4c1ab8917140621047ab901307e11a5e68f83f5064618fc19c8c9d194e12144918b1715e6299c5948b231c8a112c0668f911cba0aa40ed8f1d10f223743c182028c7f0ccc30b8b1706f22bca0b5c4cd1a3e0fd40b5863f172221ac34b8bed100e380c41e8b250e86004c61e8a8c907b0e3c1bb8b051e3e2d7a403c1ff1cb22c9234bc16b099a18fc5c8873d187a50a2318c631160918fe0b5863f0e7a3d9467683f51052187c0358d1f0646412a31fcced07ea20a430f85451d0232cc0b587cf00d6133424289231a3e0c8c15b874d0c7e2e4c5ef8a3f10d63eac15983f7067a112c0658b610b820044655463f99da0adc3a683f5105215147408cb302d601ac26684850f0a180c51b8b8f1146221443588ff117a18fc0ff8e59164518fe2d489231a3e0fd41918e03067a37641bc838f16ba004c5914603903a0ada2d8c3791cda3aca0b5cced07ea05ac3668779154a2fcc659924a85f702040a1416b99da0fd4414861f00d6347c191816b17da05e43a086d903e2412a0b5c16b00d633b41fa88290c3e32cc7e383231a3e3dda144ceff20f105ae41293f70bb647e2035cd1f19da0fd414480ab00d605ac17d85b11492180c34b8bf28c0721ac5f688d115b22d7c1e193f88b630a2467686cd02d60fd441285b085f705ac035828919da0fd44128bbb05f61b342d8c81d19ad0bee67683f50156347c5de87330db207c4701837315b221ac96c416b80d60a24055886d02d60bec5de8cf70e6632ac2b942fb82d601ac14480ab1a3e1de45e187370ae2396457f863f071e2c7a0b5c06b051202ac0b587791a3e16c4436832307ea201c39b873b20f20bec596416b80d621b414480ab1a3e16c456c833302d61cdc39d8a5c8b630fd4191837307820f0c64e83390c7e07c40698e09160d01ae14484cd19da209419983d100d602ac7898b990ed2363a144c4cd19da209414492471ba10a26676898d0512347c1fa85b112f6180c1b983c1193a07c431f8e09107918fe1fa8323067232741998a691f5a4dd2301c2890b6221b41fa8ad9107a1de47938bc30c06292c54d863e907b33b47c08bbc8b6321b468f85b1078615c456c8737293916c65dc83f506462c0c7da82fb06722c8c1b994a0851313342428d1f19da0fd419185b1107a2ee45ef8be1171e2634436828916063f8c17d8b5d213a2c8a144c86d146e2ee478f857116ba1cf4726828917c9263641289318c42374241ec5b1099a347c67683f506660f4441e8b8b177a24c439e88d116b2333c5dd857115fe0de4850493190662094414932d0c421d042b89316907b33b41fa8f808b6316c45218bbf15262f84a81863f8ede1e0c3c284851246347c1fa83231e22270c35e86d11e3a4efc814908e8b6313341fa83230ef21ae44b28f1b0c062ee45f285b11cb253fa2d8cd1f1a3a07fc38785b10679180e67685971786374443585971246347c1fa882506460ccc1e886210c0a0f6c72c843526ea49347798e03071e2bfa266c6030d9a0adc40e84cc8b9b202c2de83731cd113366768d85124610ec72e82870b9a180c36682b7099a4a7423d863f0d9a347c191833307a224c481394108c7f) (ReplayFast.packedGroup 6 0xe3c0278b2f100e1cfc7e882090dae0a0c60584e512ca1b143618a0b0192154c0218016816f347c19183f5067a33b441481670c3e032c70184f1090a248c2d780b703ba0ab41fb83df031e18140a188cb117604820eec0b70b5e059c30f8545019600a444288bd024303641c9903c819b347c19183f5067a33b441481670052380c06685af016e077409080d883bb33b41fa88290a8a03dc2428923064622dc45e88c7110a1e1415683f7180a0f7c22786050285033668f832307ea0cf4676882902ce15140148e0309e212144b281dd0726033454f8f5b18010776191896519da0adc3a68d1f07ea0cf441481670a8a0b440148e0302fe03dc278848512460ccc0ee8c01151e30147d5839126be0ab41fb80831fa20f7c5fd80b30d8a1b0c4408883119a22f447f82fb08633e0406c41dd99da0fd441481670a8a00a4242892306461e144e188851146233445e88ff1bb24efc31481dc85a305fc5ea84f1214e05fe24289231a3e33b41fa832310521da43c0854502fe16a4218862f05a2380c19e8029110a228c45e88ff02423762168c431124633b41fa84f101ee1f3c3b4878110521514242862f0056228c47f82d10c0a238444288bd02fe16a468f832312ca0974129800b20220ce46ec85fd176910c60bf85a919da0fd407b88290a8a1e042428d1f066615b4218802b0b9a094c1c885e91cee192e348905c8b9b15b42188ced0ef20fd441487810ed2248c325456d99da13c43bc83f51052187c0bf85a91a3e0c8c5f38c011e7240f20bfcced090a13c42e68a4f01ee1f3c5e28fd711ee231c86a8c2102fe0fd441489231a3e0c8c005856d067a16bc06781dd12ca0bec1ed45cd82fe33b407b87cf0ef21e041fa87691052248c21885cd1792002c325c56d02ba49d416881db138223ea2b6c02b19da1de41fa88290a8a1e043b4848512460c8c44288a30b8a233447088ff12ca080c16880bf0ad91736218802b19da1de41fa88290a8a1e043b484851246347c19190d51fae228c46388f711c20b440ee83390722080c004856d83b64daa0eecced21aa0fd44148923064616bc06789650286063c0ee443199da0fd407b88290a8a1e043b484851246347c19183331c060cf41b98391072600a40b38083110a228c44f88cd117a23fc6ec85af019e25940ee843505f62a9c9408e471256303a17dc44d089e2554a3b41dd9cba4a7417d895482ff33b41fa84f101ee1f3c41485450f021da424289231a3e0c8c3008f810c5e3df45e48a2f14fe2214451889f117a23fc005811d1c060cf41c98dd8823b33b41fa88290c5e151424289230646192c21840f7890a248c68f8ced07ea2094191881903ba05fc41485450ada160c6538c9d067239dc15988851146233445e88ff01ee491c08e876905a202cc34b81431f023f6c2e68bb68d2f020421c85178a2e397208ecbe51f022f0a07bcd1f064633b434b81dd02fe15b42c18ca707ea20a473b84850a8a32741598063137a227c34885a920ba047454d8b9905e603dc3c3411d99da0fd40bf88291a3e1a5c2b685831cee12141918ca70a8a327415986910b52417445188ff11c2221445e833912461da46ec82d10c0a25942fc811d04ba2e2463d8a7485a30fd419183db24ea0b4428b45cd8bca15b22c1c38d207d15b62b68ced07ea077427888290a8a293c40c8be70c5e121460c8781114623fc44288bd0ed23e044918d1f06460ce43ed8dd88adb13c40bf8b9b19da0fd40ee882910322f9c3178545090a293c60c8781114623fc44288bd0ed23e044918d1f064640cc1c58dd9067a29a4218c5c512c905fe27881dd02fe30643b4817f09e2205c60943118bae2f2a0bfc17f102e49220bfc69710b60774412833307a21da42c1837307220dec1c98b2d16ce2c3423181cf1ac222a42589221062206bc218895b002e35140bf856d0d65160e0ee876914962a6c40c8be51a3e3274179c48519da0fd4414862f0b9a520a0eec6971032121468f8ced07ea0c8c3e788290a8a07744c6874d0eee0adc17986c7194e327419c8e772906018c4de88a511ba160c5438f8114fd160e19185cd177216bc067858312c923763bb8545000a528c2e685af1771229634b81dd131a1d3415b82f312fa1b1e42b833306e60e4404183170e7e19943f687bd002e119c51645cd8a8a121449183f506461734325896485e733b40ee898d0e9a0adc1fa88290c3e1a5c40c84f11a3e0c8c452885706e60bcc5b48379161e073c3ae8ed112b50bce42b8463153a206446e41dd903213c41918a8d03ba205c609877705e6274436387b511b9274640c84f103ba205c15b8c131a3e0c8c452cc9d03e23f4c46e46c7903240cc5978a5911b90bce278848512460c8c5b484371cba4a7414789d083bb2a344528ced07ea20a42a2869710ae1f3c24289231a3e0c8c1c68d8b12ca329c19c8e7705e63e940ee889f1f561d344e986c70eae0adc1ec83df086a10dc059887f152629bc54ec7b50e62452a546c8a519da0fd44148545103212141918a2714ee2e3c4b285cd102e2e5a2e6c6c90eee1732452c819151a22945c74a8d99da0fd441485450d2e1a4440c84f1090a248c68f8323151a3df41c68d8b194e0ce473b82b30b5e417444f8a7f0c952a362d48a698d2e1a4440c84f114d233b41fa88290a8a12144918d1f06460e346c58ca71cee)))) (q (q (ReplayFast.packedGroup 6 0x2dc67682b307ea20a42a284850056228c47f889f11be221446689230646080c3b793bf017e050c040818f0a2d01f6001807d000a2a2c1018cb30ede061212fc0b7005633b41fa88290a8a0acc2428885119a226c0c880cd12460c8c199869110de073c09085c504be259404183bf086a397494e81db017e181482e814300fa3eda0c8cced07ea20a42a280b7005605fc24283231536002c2188191058e16a486a85c525062592163c17f17e62f9454d8ced07ea20a42a280b7056600ac24289231a3e0c8c5e1905d02ba49d45ea81db03e62ffc154cf39202507ce159802b12461dbc36893bf12ca23fc2d0859f110506460bf800b153610c467683f51052151405b82b3019a00ac242832314923a0444f889b0b8a237c4b2819103f21b8a0c8c8df0566080c004800d09c2169a066c17f09e2033460c8a9b161a002c21885f103e5033667683f5019a06440bc825305520b1c6598a8b08610b1e58185f717b90aa606684f102f202dc0f88ff90db2180a0f9cced07ea20a42a280b7056600ac2428d1f06460e4c73c85f720b9064667684f1019a0fd44148545016e00ac0f880f7090a0c8c5878ee117ea18042a98e8103e62cbc2e2831712ca06445b483a7009e0a120c8c0b7005633b41fa88290a8a0acc2428885119a13c4491833307a2391405f814320e206442d841f38666094c2f440cd816e13c40f982c7019a07c40ff85b4819b13c41638b0f03e60b4459780cd16d20de415440cd90de0e9c06642a9858e13c45878d1f07ea0c8c4888e7903e60b4405b848512462da4722844b1cba076c1548b2f062e2a7c43781f11ca6013c13f90f9030615b43c185b58db230022b6c02b110a227c2e288cd10fe25942d18142858f07cc16886911a3e33b41fa882902420b1c226ce7704bd0b1e437833306e64e8c066808284bf0c8c24280b7005633b41fa88290a8a17144b282b30d22347c19c85af20ba10c44be8a7e824302dc67682b307ea20a42a2802b02fe12144918d1f06464ba40a88391253a0ce473b8fab0ada16bc09041f38d2202dc015817f090a347c67683f506461c1c0f988290a8a0acc16392e902a20e4473b88011f56345c12f42c789e20b1c5318af308623fe45814431816e33b415983f5105215140158485023a17aa163c0b719da0acc1fa88290a8a00ac2428d1f06460e4c2f88e79089a417444f807f023907ce16880b7005613c4242892307ea0c8c54f8b0f0aa62f9c0f98b2f0e7e1ce46008c0b040207e47c886b912ca1e0c7d48f1d11f61dbc9df41f389e202dc2a98be70e0e121468f83f5064607fc1c78c011cf2244439884311762302c2a180490a8214f40f984fb0cee1e9c459894b0a2907ce27880b70aa6347c19183f503fe30045f38485071e39e4488843103e21dd460986dd1c5e07ec0158a9f03e61cc46058f9110fe23ec49193bf027a21ec5d880490e0e21bc8268f8f1416397416282c70f520a1c00b82690eca072447587df1972210433386b48aa7403c7fc9329180110c654f802b03fe40b460087311f22302a168c86f0b160b4434885b509e22a7c2a98097016e00ac0bf848519da0fd44148545056610c45f3862f1e7624c46098fab0f6207fc3f88317165d16d63838553016e00ac0bf84f1090a33b41fa88290a8a0acc21885b50b5211345318b0305e618bc7d5889f03fe0472226c0b719da0acc1fa88290a8a1c1c01584f1090a347c19183931cf2200482e89e51e5e26c422780511e7611342e2912114ce1ce47cf45b5816e33b415983f51052151401584851a3e20941919285072617c473c880114fe2ee479d8f2e8863403c30142d18b1621bc67683f51052187c156c7eb0af21ab2141c58b0af21faa090c60520b9033618b9101096a072400b804f050502de68f832307ea0cf40148e0302fe12144918ced105215140b380cd0d9a02dc09088851f56233445e82ad072625943ab83d907be063c059843102850ab6242817f19da0fd441485451a3e0c8c19e8029019a1b340b381211f5602dc07b84f1124630841688b6912ca112c15642d1864613c405b848502fe33b41fa88290a8a347c19e8029019a1b340b381211f5620f437082d11c060dcc2e68b9b0b6a2c3c1c78b2f21da47c22e6c0f709e2308454f848502fe33b41fa88290a8a347c191833d00520334366816702423eac44d80b705a2380c491843b0712397494e8ef7165e0a3c0598c0b21da1cfc43c84b91e8516d6089835101ee13c46108ced07ea20a42a28d1f06460cf40148167090a0484639891d02fe03343668fab016e380c1ce856d89e2248c191896500a20ab63ab8e5c8243347c19183f5067a33b441485b502410776199839101060dec2b641219a3e0c8c1fa833d124633b415683df016604dc1fb818f086a1ddc066882902ce0b440658e03104a0ccc09083911b160dec1c9808301b222dc46381430c0232cc0ee856d96be2d544d493a283bb077457f8b8b0c420c5c17dc86f1ac1077639f83d10db21b5c10484e501923ec40218b0516162bec3d8886f05b5048668f832307ea0cf44918ced055a0f7c05983f71052059c70180f709e230845e2844b0876048406c88b9123a01441ce412185a20334278877718260c8c49183f701ee308421d8b9b08962da42268d1f07ea0cf415683df016604dc0c780b70196380c1b984850226) (q (ReplayFast.packedGroup 6 0x47ac9d782e307ca20840b7801e824705fc559807700f2015403d805300ae02a47cf80a3013e24dc47781230e0e1c3c56b8f571a8607c455b822b04c1048e47788c5156601dc03c805500f6014c02b80a91f3e028c04f80a1200a09a40f8822104562adc1d28ca1069603cc0658123155603a45618185958e1754565417f80ee01e402a807b00a6015c0548f9f04a60ccc1c483ff258e24dc477817f25f61c3c85e417f87fe0e24963893711de01dc03c805500f6014c02b80a91f3e3d5c0f890050e362b0a06dc4e515d902a602a805700ee01e403d805301b64bec0f98ae70e4a05fc0f8839d01522bac06d81f315ce05fc0f8805500ae01dc03c807b00a64bec3928301070a0e5c55b8abf030a357a054c05500ae01dc03c807b00a6036c97d80a9264907ce054805500ae01dc03c807b00a6036c97d805500f6015c03c805300ee4c843b78aeb00461d9c57140db82fe07c40548ac301b62b9c39982d115c605f439681f319ce4012168c0db15ce1ccc64f80db15ce10c40bf81f105a2053455982f307a510c60a68ab306e60e2456c886b157d0f4e56982d115de028c04f8261044227843c6814d1566008c5758dad157e0ffc9638935126633b465c8e911b090bce5698aef00462bac4768ced00d62aec4108dad159e2afc3118d8485a31ccc67140db95861cbc0bf81f10602036c577817f06e60e441c2839707362acc55b8abf1556085c1078d3d237232442d58fb1002e14942718505099d036e561872f02fe07c402a807b00ae01e4029807701524c84051809f01b62b8c3c890c7139227144778cb9200a09948278373070a088421a8369156d036e561872f02fe07c4180873102fe0dcc1c88385072e0e6c5598ab7157e2aac10b820f192216ac3dc8d750dfa128c36b83490992036a163d389043107ce4e790c682ff05fc0eecd9d15cd05fe02a807b00ae01e4029807701524c840ee8aeb004605fa0eec05500f6015c03c805300ee02a4990807b00f201dc02b80531c12395a0bfcae30ece382456b40a984a605fc0ee80a91ab62b9c0f98ae71586343c2f685f9158e2aac1da821d839e37da054c17f157e0874573839701522b5c1638ae31fa607c4180872f15850b1e7b282f281532044575902101462afc10e8ae7072e027c392817f058e02a210ec21d03230644561421f9556177c565421d82fe3c4c5718ce7043a1cb4561421d9e262b8c55f881115d60b4496383ef086107764088aeb00f601e403b805700a6015410e8ae303ba1de497d41dd83ba05fc36c421d83ba08747e98ad6843b2acc4088aeb043a088410f88ed090a10c210fc1ff0146027c1328727158508760bf84f483bb05fc129807b00f201dc02b805300aa27b41e992fb043a087c0f4807303ba2b8c3d691d70e0110c640f8aba877f0efc36b43d39566094c4f683d302fe1b5a1e9c1f102fe0efc57183d315ce094c40b881f0126040c55d43d387220bca1dfc7ad103a1d942a385311f850bce39582f314e90e76559839106032004179ccad20090b460bf80a3013e24dc49c88ef1b8609a466990c6858f279467d82690553088427a425f8ba62b1a0f9d03915a505fe6ce8ae70e6e2b8c02a805700ee01e403d805302fe4bec0eec77910222baa0c8cad3031f176c56541859596175c2f28ac701d22aaa0bfcac30e66244c573415d950e3abc5414143a0ca0c02090cc2325e2515a08ec08107220f4a086c08f0b79024e049934081ef1b5c36c84e70412084c710807481273d9c07b885f184604740498c1d021a0484660877922c23012090cf6701ee217c611811d183a04343a0860681ef2ed440480f717b504767b38e05021903de08683c5192903360668c05021a3d9c3218ef90412084c9d440cd9ece043436680bf903a3fda05bc3c501d2332c84294210b7e533c330408181ee01f427893ce80fb33b403e8253016e4354040407d817e33b41fa807d1052347c199935d1dd605e4090844c816f02fc67683f500fa20a405b89231a3e0c8c1e88253010218e40ae8e770c5e0f6c93a838d171e076c5c58a7717222e340f982a926fd0206676807d07ea20a42a280b7056600ac2428923064622142e288cd12ca0334227843b14ee10c40408009208d033667683f5105202dc4918e5d253a076c3028080817f33b4278807d07ea20a42a280b7056600ac0bf848512460c8c54f8b9b0876397494e81db02ba228c442889b1376262c05f89650c0a3edc04082530c6502fe15986d10eae1e1a03ec4f102fe01f454f80cd016e00ac242892319da0fd441482b30a8a02fc0a18e5d03b6047412981ff1f561d5c05b802b19da0fd441485450566121444d80f706460ccc17989650bd23edc325411d99da0fd44148545016e0acc0158485113e13c454f83230b8a04740408964828702dc0158ced07ea20a42a282b3090a033403e80bf110a247c45e84f1022611ec68f8323089601442e2839d067225942d7927a817f13c40bf8c191246347c1fa882506460ccc1e881550c72057473b8bf507b60dcc43781cf086a510203ec0cd08f6248c68f8ced07ea0c8c1998829032201f431c815d1cee04841ed8083086a0c5c0ee82fb187501f667683f51052151405b82b3005612144918323110a227c45188cd11be23fc12f817904a617144b2807d0862020400481db07b20f7c22781428103) (ReplayFast.packedGroup 6 0xc09c45538006007c89245478006007c777453180063ea20fac003003e07d228bc0030ab10346001801f01a114560018d0089c3000c00f90568947007c6544485803e264a226c01f00063e9a224c01f00063cea219c01f20b90416001801f020910c6001887a87a7000c43f439d800621e21b6c003003e316a1a6c003003e222a180c01f0006229a179c003003e221a16dc003003e2282043c003003e021a168c01f11090aae00f88a280c7007c0314265803e227a12fc01f18e5087e00f889a82df2e444eb8b8c82bb1cf48af415b8e3635420a2cb15163613c49c54123803e000c5198b3f16422e345ec8fc916b5030e00f800316762ecc5158b1d17123f245ab40bb803e000c5a28b6127ea28fc5c98b271ce6300a051cb4716522b6c60640a1a8663e6c593409f9886283a03fc7f113b60c6203dd2f30d5900fe1b6876106d100f69d88b82807721647684039803e000c491832918c23acc2258f011faa114c2b18105010e02ec05c88ff12ca39141f082ab2055003e5f286291785001e0038b2114ea2f52003c5d710022c7c3958bc2800b4e840a28180800729ec0018a9f0bc22a0a001ca7b1506000c549803d0072001400385db0bc62a2c531897b00764f9453b8a6705fe003c4758dcb04ca0e241be81f114d64ef4537400f9506178c53180050bb62a2c4bd8a77001e2a9c01e8c63007e19cc543942114d6360453783b1202900fe65c8007001e2a9c54185e314c6176c545897b14ee36ec79889b9152d00ee00280070e0e1c7c3968a8f01ee299a007ca830036028a003ca8300062a4c54d8f130145001654185d514fd000e5418003154e001400d809e800b2a7c002807a800701ec0018a9f000b1c5c53d4003807e00f40618a870b3a00ec33985d112e226c468d896f140625b44ae8ced00fe001c0028003141202845458e011536008c55186230c16183409188290f0a1e0c0ad800e8247030c543859d007600fc33985d112de280c4b889b101422a2c7008a9b00462a8c01e8d1b12da25746768a09043d028601f80c3150e167401d86730ba225bc501815d007e00f40618a870b3a00ec33985d112e226c468d8a9700f602843c687931536048c547870d14f5048e4348c5f1eae207c16d407b81862a1c2ce80a1007a00e401d8a09007e01ec54f8123154605bc2e8896d12e233b44ae8951136234e437786f1151e1b043c68a970dae134440b8aa70f262a6c10f8a8b10d21fac2be851514f5087e00f86231052182c30682b50a7a056c7d5416f8ce619a4049801b1515048e03d8a9f014220140118a9b01862a1c2ce803b007e217c4278aa71dca038634c93ca8187030c03d8a9e8187206455380a10dc202ac04f8643193e2a6c07080c314c50386050803d210a0bf42b88a6b14de29dc1ba832120e5030e2f18a7a813f027c54540a18dc229ec2ea8a7f01422a1c06184330145028603d8a9f14f600fc01e870701422a3c69c89b3128200ec2ce85db0ba22a2c339801b0125028653d80a10147176c54540a180f62a7c53d873d15361d04383803d007600fc00d80e10f261bc44d989410baa29fc2468a870b3a19cc2e8409f8bb629ea03dc5e114f501e67788b4280ef2f940118be680af3184138883680ab4b443bc8a5c80a72f742ef8bca803f2b0c0b782d115d63674573801f155e2aac1e2805315a626ac8518ae280a72b2c555825f15963674573805315de006c0504053813e3674573801f155e0f140298f0715c5014e03b807900aa01ec029805702463e7c05187131585027e6ce8ae7003e2abc1e282d115d601dc03c805500f6014c02b809f101a28943a0821e813f36745738acb013e21b4050cad30bb62b0a04fc1231b3a2b9c00f8aaf159e164455988191c920b445658abf01422adc94b82fd10d21c1c561809f15c502861688aeb07fe02841ba844105e641a422442f385a22bac1ff8375258e348c86d42d1a0fa43146ce8ae700462b8c00f8aaf078a0b445778e9301450b466ce8ae7003e2abc052c84f1ee9028e565807700f2015403d805300ae048c7cf80a3014a374a10fd02125f5048e00f8aaf1b3a2b9c74e8123003e2abc6ce8ae7014602841b983bb078a0f041d78ab315562afc55b84410642121c49b89170f922b2a091c01f155e36745738aef00362b4c0918aeb109e450410f412385a22afc5778d9d15ce006c5698e490c460bcc6ce8ae7003e2abc1b983bb15661eac09142f39b3a2b9c00f8e9d155d0b465778d9d15ce007c7f08aae84d333240f342618b16005a108c6510a7d07ce47c85c109ce109c1a641dd81ce467a0c8c73f1af1063e42d8463296a35120bfc0e91bce08448df40a9883e4a3200fc1dd003e2bac0bf8ad30152204c567807700f2015403d805300ae3e7c0118ae300362bbc3c987150146029471141859a1e179c08888611a4905fe0c78ac2803f2b2c00f8ae300ee01e402a807b00a6015c0548f9f0e2a2b0c0c8809f80ee01e402a807b00a6015c7cf84fd0146027c052801b15de1e4c8638c8d13922b3c4a780ab0866134428a416f8bc62b2a091c3ff258d007e00f8abf15862b2c43585e31df62aaa00fc25308f605fc559801f06e60e541be8aab156e2b0c6878e3d0309007e0bf8ab30152094c09192c723120f9c1f784351576007c55b844110362bba00fcda9012226dc67f81e9049a))) (q (q (ReplayFast.packedGroup 6 0x8146eb82dd17c203c41d88ba5179613f4378822113fa0d745f4801916460bfc23d804110661f3c43a82dd17c208146eb805301e22e945e5815b0f0213f4378822904421fe43fb84ff044a1a440898a37107228145038dc311221f7423f8481090e05842a0857f16820f9c0ab821f194202441ce80f30196030216ec05300322c8c1ae8be908f61ccca4d82fd16822d7498d8d2c840b0d745f48a030ed22f8c45589b880a70064591835d17d2010451b8b03072a014c4348be505fe0b745f087150f26081432e8839106e0c7467d88ef1272272454087dd0f021dfc12f8516863b2c0c00c8b23008211ec02982dd174a01244348be517c21e4c1028839086a0e5407887152192372c0f8822106d2200c36c420580820d7400c8b2316060e54029886917ca0b745f087930e2a0bfc5f48a371406281c4778dd7112208943c0876915021dfc5f182ab11c20814199881f16ed0816020886917ca1b3410290c9174903c65f0879316461c545ae931b045603c4406883885bb1ccc020805310d22f9400c835d17d220cc23d86d903e2297c40f90e0850b139439e814d1fa627b41df8823136605347e989ed04320b0415e828508d64a4a142c73d1c664f82029c05316050a0623d8a3716ba4c6c115832c84a308543a083bb05020a1416e921d063a36a4128401998f24d5c027835d17d200645a09061201500665818b5d146e00645e5435d8082217c1aac957179501063ff89cf171e274404988fd06a21104020895317c20d5403b848f0f2636e441c8a99280a2d021aac3551a522f921aac9d10126273c5c78be912a62f8447e804116060dfc22087931072280c48b8dd706ba2c8c6dc912916810106020895317c101065d2939d1646273c5c789d1012623f42208351146e1c6c115848f17d20cb45a0835502221cf40208be4891f1b845c78b2306fa1ffc03b89c1091d23f65ae8ba51796178c47e49d7860222a24e8cbcb0036255e4ab8bdc939f3bec5818ba50bc62f2a4e0c329089603c24ddc34d11ce08ca096d28924ad041e0e38107025926cea5286d8877f1cc41df465f8cbe139c1d9499f8ec2087a023ccc9008d09de1e0899e82ef21449f740a980460e940548861033e09dc0bb49af82fe04424c9c5df0bb62bf24c6c44b105d23c659c88f1167526261d2821720dd25f64348d2492f3023c8f5915492e30ef418f482fa9b24a7a32dc8f316cd0ee6074865b105e0ee24b7c22b0115254604c87bb280d0ee61dc921a8deb1bd47a1494f81320254a07431b86362f524a5c4e71991250e14785a68dbf42dc59f40fd960a2f345af80fd295517d607483b922cd163e8ea90f52976163a2c4c4e70dbd14e675f85390aaa17d412f858892834d5c0278e2520c238fc80549318bbe2c22495c92b174d24be5d1871b17a124ae38d8bee8117022c6ed8f948e5b2c5459d872d16951f5e3eb87ee88e352a4947446f88de11c213dc23904f5247e0ab8482923b32ec630491381d646d403a49098e322c7247cc0e703011e2e031878a916f05f445b48eb94ae290c3ce8a4691bb250c58348c598262d241bd8b64916f415460948b3807a236a454c7770eea087a453cbf517ae490c334881917cd14567748b2f270e2da21c2c7f913ba318c1c281750a2a39f41a648a5960217d45d147638f0a1d8a451c3d3069922867308ba2913f0ff4a17489b967e16745a0487194722f422b5c09304a637542b545cb8b9621c2445cbd117aa1e4c07c4887a3f217549fb488586ea164448b802e91070e7410f48818baa2ee243fc301043d01063c9887f164208ac1be9073008220e243fc87f107f1e4c115837d1c72460441f8a03122e375c1ae487f963a175458f42df85be2cfc2ea8b3c90fb297405d42df8642393435c896511b628044d0883b195e285c2e982df1931028e0518bfa90f7322c27e91c90bc64e143608b0a86571ae41158aa909fa456c4d68d1d195e178c57d8b030882211c195487994662f640958b3e907b1ae4845480d94061fe44d74807855e2f522e5c67329ed15ae07c879326d903e611588371406245c6eb86ed1cca1bc43fc85cb14662e8c58083831d4203e42b5845101ea1ad22e5c22b09fa2bf42e593828fb736fc8fc47ab981a146c80086af13e2515a00fc01f1415171600f85c48f23007c7d540038006007c57c477d8006007c80f45ad8006007c2d64503803e000c28147638006242216bc003003e0b5a172c003003e0b923b0c01f000633d2255c0030955029e00f8003014d1cbe001801f125d1c7e00f80030ec50cb6001801f06591b8e00f80031d150cae00f832a87d7007c1f546c7803e1df2012c01f00491ad6001801f131105d6001801f02e90d9e00f800306cd026e00f800301351a96001801f1b7904ae001801f02551a66001801f12f106e6001801f0371101e00f84068033007c001801882af000c00f81568d2f007c00190ce8cc3007c7eb464b803e520a319c01f14e1181e0018c868bfb000c00f93708bf3000c79645f7803e21f22f5c01f1f4106f6001801f0379174e00f80030d4900be001801f005d1736001801f1df916d6001801f23211626001801f0b1116c6001801f142116ae00f80031afd111e00f8003088d169e001801f1e39164600f80031e6d15b60018f7a8ac7000c00f8fec83bf007c0ef4559803e000c7994139803e) (ReplayFast.packedGroup 6 0x300c18d8c2314a6347c4ae8f9906761fdc06585bd0b7e187c36380110ada010428d80b30c190aa65ec880b077a0c6c6118b6b049e20144b0837308ce306c43485e9170a2cc45ce9075169e0c845fb82a910422fa2154c96f2116022c60682a928a5119e127831b20ea1f3c7f58417903e3c2a127c31b18462f6420b8b9d1ee2119c399852f18363cac1b9924f29360bf49ab8b4f0f662dac83a8b310642088417f9009049e2fa41f488211709123e39980f688cf3dc420b831b181a119c83a8493182a14bc2474493903a2ecc6068f710a5e306c38984170636119c83a8b6b173a2f64611924f107e50aa233cf710636119c993852f18f24cbc4b8924e891f1abc5d9831b18464dec60d4467981a3dc45ec831b18462084020852f18364f2c40f8ddc885b253c7b944179ee210b4606831b1846105c28d8a3d1662119c39e84c512f615ac5b544678ae2493a216c73319d63dc2210c73310ed105e9938f7106ff123467541e983d2093218dc01b1ee109c62828f5082f3132c36b4079882e05e403c831b047f42a415b4079882e0adc03c81790cce08fc772885510360d3c27889ad122a0c8c578841708ce09dc247831b06fe234424982710c7e1b041158c7d086a21343c685cf125e1bb218dc417063508fe20b846702f2108472c823e8843206444e423f8ed208fa20bc817103a3b921d7c77f04bd0c6e1d7823f86362fca02bc057047e3c543a0841719aa01e220bc41700ae3b944288053085a19a45f9816f092e27d4210449782de0ffc02b823f1e2a1d0448584971bfa09c224bc057047e31e478a442d80ae08fc78a874102de2094762842d19aa01e46c289f51216439c63c8270885b015c11f8f150e823d921d7c76908cd08fe02b8053082e3b94428823f0cd2316211fc057082e43fc7724179882e015c772881708ce21443b491ec80af105c0b78825103221d40498821069e05e413883af0e8610b424b807909e224545008d8100ae08843c684f5242608fc233442d882e209440c8875075e1d0c0bc827110420d3c049816f27d210b403c84f1122a24d407e84650b3510b61d78417104a206443a874327d205e4027900b0c050ebe410834f02f209c4194881902de024c21d8417104a21d4247837d0bd2125c055925b284208ac3f38ea1122e24dc40e879d048505e60bc881d08cd05e61d7848f02de20640498821069e10ec3338179018a496c17e86c10f3a28a45018a011bae02043b7807924820e9466e921120b647ac38d815b22aa10b4112922714662f3405786710d6905e61d78819012620841a78417104a21d4849817900f10ebe20b8825103221d40b7809310420d3c21d881d0e864fa402788190126119c1d7857f24b50ebe1d787431aee1f8473f457f94522804040876f00f23354920449397de11945e8448f964a1194590446797e211945e94417882e2012232c66d0cd2024c40c8052882f199c20b84651dca024c336846706361da43bc8bd324821ccc40f80c488cf119477286670e6e2084062446588ca1cf49504465882e206402986690636205c8c64417882e206c4108ee4882f199c20b8ee5018a1cdc399863724b1108640b8798882f105c5f98769102e2fc220bc819102e1cf45f8876f1e290dfe8ec846508ce005c39b8d5722f6502424987f2838b119c0e2435d974e513c5f7435591ba312c3b38bd30bca2c2a195cc3b101e032c32987ff06560f9c0bd85bb233e47442128421082e0d7c38380111002277465c83550bc22e945c48bb51eda2dc21aad273097e2cfa195c80f1876194c40887ff0b764744273835f0e0e20040f3804713ba205465c832b0bc22f6c5e98bd516ea42ec5c6432b9c562ed20a6c39102990c76957807485bb10ec8454281855624120a6c72503fe331a078c3ff067e296c06586d309a2368a060c81f17a5024640f8b7480a702440298be88123010400c8bdf102e52fa03bd277222101060a6834f01260104591801917be1ffc51b809100ee2fa40608b8f29ce03c45a081ff06460e2437140f19f8e2f740488be5018221a46ae897d01e103067e38bdd01823c845a040c181222f947e38bdd018205341a787ff012201dc5f483f500822c8c00c8bdf08f63f1c5ee809305022a12029c01917be1ffc0298076850307fc1908377066e347c3c284aa840b4adc2c5858d1e7a005a0a6c81f029903c65e5809316ba3f1c5ee8041164600645ef8f1301e22f841958ba4829b205400c94c081e30104591801917be1c3c060cf1317c1024600c8bdf214a00645ef80538ece3e8a020c01917be014c5818f7527d21d0c5f28fc700822f72029cbcb0bbe00645ef8bdd00a621a442f941680a7006c049801917be28dc4048805174a0f041d783bb0e0e1cec5c78b5d16822f841908bcb0f9213f4319404190be429200cc04100322e3c43683548033010400c809310a22f944278be90ed2205c5f1401988f628dc1ae8be900322c8c029809117ca1cf406080f1029a2d0410282fd16b90816817832d107208843c6915081e32f84078809117ca1cf4029801916460d745f4897105fa0a045a040f1808202445f288691de9030617e931a8123014c00c8b2301820b745f0871501220e245a08ba512e222045e540c188f60d740298be9146e1e343c98be10e66526c37f82fd168208845ae931b0659024623d80530032)) (q (ReplayFast.packedGroup 6 0x543405d89f50146165c2d4893f23760c841dd40bb82460114a868e5900aa014c2cb801b01263e0415a80bb1e260eec2d490d51cbe46ec190893f11b623643fe8a03134226c448d84530c32479c7868caf089a378205dd50d0b52048c051cf131e1a1ae425440558b52543478980aa808b543402a8869078e543402a88690f9e051409188250b52006c0498f13144a02ac8f380a310fa014c35c85970c52011441480c313ea135c19a4055828a048c41285a92a1a006c049904101a60b7c410805300aa02ec4f783c519723a743ed899685bf5434091814501a620942d4801b01260d3c1a184cd078a280474e8eb501561f6a069c8252a1a006c2d4904101261f9406980ab10420d3c70686a9099a2454500903506ae318416f810281a7543400d809301a6014a0a2c123104a05148a742df8f1a08848ac4145aa1a006c0498b350eb62cec0918b450b5221a40a28f13144a02ac5a391e705bd0516a868869078d048ea86852f08ce100c0a280530c522094a86801b01262014405886d01a60f1409185d50185119e201814500a618a4a86801b0126209438387330e82119c2ea8a7912f6030a233c0530c522094a86801b01262c84091886d1df62d6c2e5888a88074f14a86801b08ce1ccc3a0873d0e0e051402985a90126124c83c84030762131424b88e313de32e42558ba327963d52255c8e313ee370c4fa8dd70c5217545908bd11fce0bfc3c984350fba0da42878d52892f4f5c5c4449382262a22233c2fd1511100e5808e3b15f90516a8685a901561ccc23382fd21a2100c410834f103a006c0498c9f0db20d940be810309d607c4478814488cf16a40558467080754342d480ab0e66327c410950d147a0d3c40e801b012605f42018a0118f2390a201c5a9104a133491a40d381a60eee7a98b3e81a7034c5808afb15ee110473540d38c52034c1dd93631b310eee2ec8b8c86a717342ec8a32861716a471b888c817718a441287790175019601680290b6d0136026806522cd0a4640b8bd284eb20dc40f914c849f02cc0ac814081eb093c34e408d966a36145aa40458d720ffc2018b5516360c841bb81ff12ca12aa020c81f056d0056008802310be011413a847b082e124c24b80410ca616ec2de8d110a960052020c01b01260d3c21d885f00822cec4088813175a54040468bab0d8228a45008d2522d9023642f8811175a1d9c4a98ba880830114020879715e9010642f8d2510be2024022804113322d62020c3bb06e6006c40888130082008c0be8093069e10ec02287ff065231847508a031402281c48b889115ca0d4c046923901ea0a442f78bc085233e4c3b6876b061611ec2cb8767127e49f40f181611105023600d8093069e008c408817d18c2280c48b83bb08f6294439993730036024c1b9834f004620440be8c611406245c57287ff06a6204c0208a0106523e4c1dd8291127e1b244ae892308f61ccc3b6876b011a2172148c01b10260104049802305221ccc52844978022008c4034493882e0044249801b069e024c01189e314a1124e13a8417069e0fa4191801b012610ec008804510be124c24b88130ca6010440888090b7a0dcc06592ed0672241c65c8a0d1f65125e02284a9069e006c0498023102205f44098041092e382c19188ab140624fc2cb8e5a892f006c04989cd14a1124e13a8417069e0c8c00d809308760044408801b00462ffc049817d1026304402086bb17aa1674339912e882f205400842758022205413a42918b2e2f045ac938129fe540c4178bc284eb00441a7827507be3c8402284171c1a4bb400d88130082008c408817d0126011451e8497099619cc9b68291089621045018dd7092618fc2934493947a011448b8a791b2a194c249894b0b75132e59f8bd317aa2d6c5908bd10c7e263224bca3d08cf1ccc2b9441780220b2413a43df9e421b3400d881300822044049834f008a008c2628e0d0332008c0be923b0b3a19cc1ef86bb26950f7e3668417225d09d60228afb1712119c13a8b9315721472046c01b01260d3c2d3808d0eb20a3427086110cf219dc315887e811b006c1a7885f07be0f841f386a9011a36a213ac81104ea2e5a233c81108ce2e5a249c85f1a95119e1a78b390036024c0118275172629443a0800b163509d60118274808b008c022885f277229446ae88150036024c011834f139a4d8462b404590be20241e194d50036008c7ba8d5d012620544a98044882f112c9d5431b94e60b641b642db84720a620d6c1ad038100465d98011178d089e3cd82271d41093e2ad830112bd06b616d88d680c7136c369404b8096018c4b140118022493a053c6b9035a3782008cf71063600449f293e90e861c1c1e2824f184640543d54011814e004478f82fd049e2f645d9874510d2494a154d1630b85029e05380111e3e0ec417e831b0e6e343c43a86ab049e0c6c61184171d45029e00884c51ee10046598824f18060c6c6118b6b0022303411580a712f63bec5fb886b183634dc4d689b1140a45bca108f9d169d029e0088111173a2cc45b58c0d04560c6c611824f18062d3c6c0850d17650046008897b1ee100465b58111169e0c84598837705521cdc60d824f1806482c18d8c230226294c5ce907505fe3b041fe801111da245449a8a010e42121c113818717b23f64053869680231cdc60d8707049e) (ReplayFast.packedGroup 6 0x2343a18b67210a0ee490a443f88f60f0c046880309423a745ab8019087d128623d83c3011a200c19a84a90e7a3cac5b38b6300322d7c265884f16da1e4c47989c519721282265cb6716be446423d8a1f16d621d41ff881916ba188c6c289f713f6370c448865b0f0226140c4877f0376097a254c3c316c212a45b5877916ce21a4255d41f16bd023619a808d101512866cb90f700a50f0e5ab843f1aba2cd477d8b55100a005400c873712fe1ccc81a433596b2011400a93eb16bd02361e28b1707862d541de8b35100a12845b5808d066a20645b6886916ce1de45b080a310a502361e28b17077a2cd41e18b5509422dac0468b670ef22d841ff8b5d095600642b38b6d01460d3c26590250859132e2b38b6d0ffe187c41489ef1972207c45b899089570f141de8b3507862d542508b6b011a2d741ff880516be21d4311882913ee370c5b388f3102e05f2250c4a10953008c5b0881124311286402882b04df09bc2de433590320f141de88210bd22d4a046c02316d610f458b8b5d143e30f4405880519c62d541b983bd10d22db459a8b5f2962188c04689f513de242c65c893d066a3d740ff8b60866b0ffc6a084dd067e1fec192860d0c1637d40ac855d066910fea0e8b5e887b1d0c9f4439989ce2bb21abc7311fa61ed468642d7873251fa118c231087a0d5a0c3c9e911222774631843f030e120a0c4c7d505ae12040c4848886df10041b744978c5e18b49e58793140628046eb892309fe08943c0821f0b4e23dc1ce83311e8e209c9df4493940e224434d44678926119c605449384a60ccc23d917d0926347ca2d449384a645f45fd833308f6504424983890942277c68f8d1d03fe187c52183ff0f0a0cdc52d833f064a0c9c36980cb02ce1a9426885c3177d119e233847b0032008c5f78c0d0c46180c029446788ce3022249c8151819119e5fd87790ece3cfc606444d903e301a00cc0190029100e00d92d317dd0f1e18a8fdc87771464313860a86b30e7c2c6858b220236421a6c53f008d0c7618b8dc483ef073c329821110ca0c7207ec1b70126003c41b833301fa17a41a78a6500a6207c70b80931b0a27ec44889f9108620dc3c683ff008a49c484f88eb069a07dc0dd869d091215f417882b70e7a1fba0fbc31b117223246c289f9108627bc49e89f5121620ec22282d907fe0cd4004832502820ce419b860f01b207dc29c434d8cde1e8c60343359b0a27bc49e883b088a0b641ff831b069a2324298860d049e0964193814081fb003c41292eb252e0dcc03c8045001e06dc1ff8093066a0ccc1ac8a031402242c48b8ced1b0a187c2de80fd0196436ca0f4359801e06dc0498d65295d0cd60558aff16b243c474a430b8126209419983d10bd213c494b8a011d6906de821800f8032006c04981b7001e2094a0d8c79061506de007801910d22e247678f24801f006c0498019172a003c5aa81b716360ddc19a87cf0a5e1d8c5c94335803206dc00d80930617040c1a7881f262106de00c800f104a3814068941a803306dc00c801b01260cd4185886910120dcc40e89b900a610ec278832314023cc450683f1164228cc0ff86e2866b3814185c01b012606dc00c8825103a1f6c40f834f221e13c450041b7856e0066007801901a31d0407b40198a5e0ffc00d80930d220ccc0688103069e208400c881f036e0c2c3b48a4716560e2417f87150f021dfc19a8a01140a281c676895d1b8622446b687dd234611fc317844508860b441329321119a235c33b85550382280c4858dd7044a14c4309917502810cd67578bd2861714bc40342df836a111449d416b93ea280c6c2802f0c5e22a2068c52f0036024c6048b2901460d3c40f9164814705ac64140139f9604aa007c01b012601145c58a2f01562efc00980a301a2003c5ac8d71056b1104196400f808a2e2c068801b06660ad439e800f1ce24cb215ac2fd028b011498b40d1808a006c04980d118f22d62068c045145e11047268884814701144128e4f1c0a011400d8bbd01562ee4009862d0c5e024c5df8b8b07fe28bc1998b1f26ea358c1c488470f0a2e84168821f117a00bc501890b01a24392017ca73117e0c02009c01b012601145df80ab17722e2c1ff8a2f066620946c289f513de26946eb8cb914e622fc05186cd1c9e21a45d0870d005e004c58f937507123504069ca2106cd00be00d80931b0a27ec44889f5122e01145178b5914fa00bc6e0936308820dd44d584f329f1028e0228bbd0036024c6c289ef19722efc0558bb90a5e2f0c9e58bb6808b0114a868f2101a6028c87e80a30c12034c3bc9322824702c41ac40d3808a16a4051950d0036024c544949b040e02ac0298629092e034c3398c67069e1da42ea80e3903e2eb2069c0451512526c05182072a1a006c04985a90156014c24b862917a21e4c618834f01831da406040bb80e652f2051d50d008a21a46ae8a8880ab071c0858132808b16a409180a30952034c02a80530c52165c05d80452a1a21a400980a3024605144fa8969121618640ff82b515fa038c26293f0856b019439385ef0a063c920a2c0530c520adc6e889b881a7028c1dd405580aa02ee05d80a3808a048c412950d1e3e21a44434045aa1a01144368efb0145030e1e088088147028c05dc1230615028e0228e590146185c31f8b148147015402981230b52))))) (q (q (q (ReplayFast.packedGroup 6 0x29c40a801100f2030c0458037103e05f440d809324e2280c6eb8145157a03e45f78cdf266d051605391ec81f32054008881f111d004e06180a7006e0574009808b103e2e345cb8b95036e2e440088023173233a44d88a05101e437c04940c3814e004c0618011066a2e345c880f9078a320207cc81f1026014c0098335171a16740458b95172e029c0b78037011a05741908809109e3d1c04940c382ba004c045881f104a06dc9628e12814f05740458015001e21b40618821002a207c15b801b0126022c0539461002a05740078ceb03ca207c01b808d0e7a05f407c40a780a6022c00a815d001e051467587070036207c01b808d03d616745e98b21272e029c8d28bce83d7005440f82b700a6022c00a815d001e33ac38381e50036024c01b808d0642207c39e817d277615ac66d86730d822f4a0a2c1e5028a00520f2c15d002a022c4bd800e82bb004c01b815d002a01140f28b39171626bc0098da703cb057400d80930116207c01b808d1e422cfc5a48b4719d644b43838b15045646840e9c67302d72084029415d82ba05ac43581d31df637920e9c0230022207c11f416b8026410a0aec013103e05745cc8285172d057640a8f631a8e057410a82de82bb00440ae80451d19057600880791036024c204881f02fa022c01b808d01f34eec6518dd501f101360f582b88027004c366881f03a6207c00986cd04cd004e3ff80131036140a009c417006e0234220847b085a280c500890b122e375c676816b009a05741908d8506ea329c30f801282bb207c15b8037011a11040458b47167e44fc2978b430dbe4d5c58a8ff10f5e31f2026c47b006e0234220842d140605ac40f82b712e2022c027900b009a05f46ea815c809b00dc40f82b7011605ac4b8804f201614bc250847b006e0234220842d1406375c045816b103e0adc29781e512e201341a3c93117a101366eb808b0a5e00dc40f81e512e220cc1a385db272e0132250c8a1174d0d1e6eb871b01ee07920b5c81f056e01145e08769178614bc754415d9bae245c01b808d0882022c40f897119f2328c4498ab0809b022c01b881f12e20574026900b210605ac2ef8e61068e37c4584442d9066022c01b881f128e20e417492670a5e01e21a3cbfd12e22c2a0aec0eb02b90a764978b2083a7008c0e9408b806e0a740458347082b1ccc7e083e389ca10b21b0c94f049503de57985df1641022e8308e9f0e76201414e873b011603dc1a3408b90422054008881f01160ada1a3c81505bf0104008408b80a60a749f28037011a1cec40f82df0bf621442508093068e0884a1487e511421b7c190808b21290d1e37a915085bf205440d8874853b0a740228416853b105c40f8bc10ed24e6c5e14285902a09d63b48010849b1de467041ed90f22e3201bc821006d074e15b8010806f206c01b8416833b2c845d18e1517a905ae5f88bef179a1b04983403780a60d1c14280370756115c8c2822100823d3c40f8e971baa05ac0f6809300f249c4a7e9251140628042ce8dd7095a188c9da416b806e0eac2b78041050a0d1c69a9185103e3a5c22b882502d6093404c8095033a3ec428584e5204a133c2a48a90833b35bc8aa83e5275e102c45a416b85c60f8c14e824d00de4d0c9ab80fd833a074a01bc041103e0d1c1428037104a024c0298d7d0cd649c431188751e3e105413a4037868e0a14029873d05fa03f470b8bf117de1b040498b05174e2e4451d88251a864a5c5328b43164a0ffc01b892b05be05ac4858dd722ea089429a40fd80a6188c39e82fd050a350c07e8275940233b436f8d85036d03f639e8d430126014c335862305fa0a1407e8274850b0d1c412856f00821ccca06881f08420d8414286d686c32094049805310ea1f4472a91ed0f1e14721a3c053068e01042b784c5104a3c4ca4f80930e663cac17e8d43103e05f43d9824706c21b5c27285710b7a187c28e8b99169634645ea4571a1024e8436c816d93da05b41f2451da5361da489f8d1917a50d1e262800f008214bc1a3881f227d0d1e2b783a50ae2458c9d4820f0a3a0d1a2b8c073131115be40f8815002215bc0228bb71ca221a478f93148adf00440228ea88acf005465b4555947e1c24657454b805200ac19f4519869e2e0a281c0931841059628f8519110505360ff814d066e0594363412389460c9c28140e5816a048a01cc3a3084e03946ac40099a260ca401c80090209124e21d84930d263cc229fc6b51be514e619383d2888f07fc16544318862111a29ac6b50dd5149e5208fd28a3b41ac27386dd068a170228dc6f10d8a26ea286c3a3063d12ae3c18432865b037404783ce80a7014c2558be6815b474c07492bf074612641608369063e02b2122c3ff065a0c8412245038b42259227ac07300e2467a279c86f1d06011a0c8c3170321116e1908fd488b3116422d44f18efe21fa275c78304bd13860b1843289b7073c108841b24d9135e86083010cc1133635c89950e3d0c465dc805306222f9a265c317235d12ae5d285e117950c0e480830289531b141e944a18ade14d2247c103162910fe38b8df0811b0234a7843c3802a0f0c7898b67206a0f0c00a8045091e2d621e1c3c316be00547028825242e4b1467c800f16690f0e04694c2866b0f04661408d811a2cd421f8b5512f612aa046c33502220cd44b88b610786) (q (ReplayFast.packedGroup 6 0x20440078013069e00440668621008a319c5c5411583261ffc08a801302de064c8308b21001e06f45808131196d06f65c6807700462f54009834f05fe35340dcc81300a5064e0b78077002600440228ba3176e04c46f6416f801e05bc65b4185801e48da0b7c01302de04c6098882c82df264c03b416194aa25e482d415d8ef20042068c081140101de0078bcd284e003c58280d127ca003c03b8b0501a2008c5c88013069e203c049843b0c6a4b045018dd726ae0d720a2c013217d03e649b8a0302c2121c6898a73035903460078cb700ee003c5828185001e2c9403b802320f22e44009834f0ffe2d0c0688bef01f20456407850281f3057484b40d18026003c582807701a250ec0078b2500ee008c83c8013069e03e45f687331d6217a207cc00f17222d0c1c48013069e0fa492f82ff1f190346009834f1e3e031642785e880ef003c5828b91002201145dd80c501a201dc49a8bef019a045404683b11f163cac07c4115964a004c1a78f491a4e2fca062c00f160a00449ab843d01f101de0078b05002201145dd86e100260d3c03b80cd16862e9c03c830b10a2031483c40f98c6e41e2066c00f019903460078b05008a2eec009834f01022d0c066cd0f0bcd01de0078013069e3c7c6ae8076818b003c5e684fd0dc22064029859d1686004c1a780110102245449a896d0ba203cca12800f1722004c1a78b251b423d641d8843506d5030e0079429017f264c45240a3801e410a035c2ff00260d3c3ff919d13e610ec1f7808b0a05006609e83dc801f0054022800f0146006459e8015008a20947028cf91c9d00660518015008a003c5178b8b003202fc5e1806b15fe4d5c725406b802a004c1a7801b012601ac49a891507de10ec1c584830186527c1e140c387163c0408a812a817f3814051c015008a003c009834f17162c7c0518b3d0036024c0358935212e2f0c78980188147003c00a8045163e28bc5c58013069e006c0498bb701460df41ca808d15fe0bf478f870710d22f0c05f80ab177e014c50b8e4d032502fe00a8045001e3c7c4348bc32936392a051c015008a003c5db8b1f1716028c0469315002a01145db801b00260d3c1f7809308763c7c4348bc30ef20bfc3b48bbd09022f04a4d881d12662efc0298cb92795028e0078015008a006c009834f17160fbc04980a31aba21a45e1877913d62ef4a4d8bbe81470ca41a88bb717160fbc21d8a2f24ba2bfc48a891719da248c49b8a0319fa0fdc689868b0185003e009834f002a006c04980a31e2614bc4348e05100a20241b9800f12fa0ef435480a7122e24dc5018e411a26199c062805307e219cc33c878516422e345198b010f060fbc0dc40a780260d3c04683291efe3c047f293b6801f004c1a7801501463c4c0078b39168e21a459d852f26b2381458a880906e620142468b3f11363b4c2f18a6c8147028c05f80cd0026006c0538c790d5202349ab87e501a1029e05180bf019a004c00d80a7293e3a749f2808d0d520dcc068c01500261c14412801b01260d3c5c68a33167e2c040f6806b037a045469540cd802a209467c91f8817f005441280a3017e33e49fb85e302fe1a0a05fc0a30036024c00a8013069e0344053949f1d3a4f9404686a91c1a0dcc05f80cc81a3034405140cd80a628345018a01122e01ac63f8af48147005400d809300260d3c06680f90146040c0a28365091e1cb43b48b49103a0bfc50d801b0126004c1a7801507de10ec029889b0ce62834503889109020dcc795901902de2d1a0a2c0a301f203340f28145055d07964b88308828b25c400d809300260d3c00a83ef08760bfc0a28d430e0e1ccc24680530ce616745068a07112212041ca8a131612064e3c9816f892e30c20a2c97100260d3c00a83ef0036024c21d808d15520ca47a08937122e12947bf40a3828a004c00d809306ca2c84009834f002a03e400d8093019a028c59f414580260d3c00a80f907de006c049843b019a25c40a28d4316422f54580873305fe0e545e8848102bb1e4c150414597aa2c84009834f011a4434066801501f20fbc4f588e517a103e65c480cd0036024c5c68013069e399c4b88cee819b005488f8807019a004c1a780150036024c07c8053232e0fbc21d8a0d140e1de4448940a81f3180c00a40cd81f203345cc40f9802a447400a88250b32004c00a801b01260dcc4058745104a0df41ca808d1d4604c454a40cda0f20e5459640c38a8a06e2053c015104a003c8a74037902e00dc00d881900a6004c1a78bcd1642029c0118e591c3610f40088b8d167e122c4618b00814f2f4c5ea880f04e900de40b80370117203c0084037803600dc5e640779b422d0c0408914806f094c009834f06a22f4c5d1892f006e2cfc0888b0100ee2e343b4823f17a900de360822b04a6004c1a7832906a202041bb88ed122a26b45668c7d1c3a4edc8ad87a1253e064c57884fb06022c0448080491dd9004e00980f910d6029c01b8efb114900de00980f910d6030c01b8efb061100de053808b2592057401b808d102a00440228321103e03344108311178231245d040cd814e004c07c886b02ba030c01b808d0642022c40f8efb028a2c2c57e86c10e3621ec40c8ca5019905162ef80a7802603e443580c3014e00dc046815d0642022c40f8bcd17de2fc459286c11df62e9c6348b0481f3) (ReplayFast.packedGroup 6 0xb4c500407780d6204c008869100f101ae035800f0ffe01dc2818af1017d01de03580530046004c1a78077011a02240088ccf1d310226035800f291602fa03bc06b0046003c16493050bb6003c00991f9258a4caa035c0530046003c044807700a60224035408b8bc6008a044c00f00260d3c430886d10d621540088b4317de2f345f98093010228049e5407780ee2cfc4bd8daa80ef006c0498013069e005404089150646003c77d84c5101202341b983c108963dfc9dd406b8046003c5e68efb0fa5008e0118ba1008a159a02bc00f07560dac07e8dea80472e8c0078013069e008c5d3801b002a1314436897b1e42024c046880915fa383459d844b06e602048484023801e008c16480230022015c03b8093293e01aa03bc00f196a1ccc40b8d7280d7015c008800f00460eac8bd8baf00260d3c0818b3b2136003c1d58ed711c9015e0078013069e015c4c98af11df6024c435810327ee25c459d4057975600440078013069e39645d7805704ee33e40498b3b0f2602045008dae80af4d1c008402388ca003c009834f011a264c578948b1df6024c008886b089620ec5008081167604442fa93f6801f028c0638089011a1ffc02b8503001e030c08980a5002201145db93e5006e2f42007c0771326003c009834f0112023421b80cd06ea022c48b8ee30ffe015c281881900a6167403580c71c1a008c49f86e90189008e04480771bae031c03580131c1a176c9ab893f27d21c1c5d58ba90dce34ea007c0c727ca1ffc02b8503018e205c39d8013069e02240468437019a022c48b8ac10046003c8f68b0b0ed23ac4008408b80ee004c1a787ff00ae140c40c8053019a0fa44fa8cb30115029658080a5018d015e044808d019a004c1a783e900ee015c49b89f5140636346d98f310d2a20a4076805280af031c00780b700ae00444198fe8816f02dc044808d019a0dd403580131c1a245c1a78f0101e60fa448583390196031c0078eb31d5a281c1e288911b1a06c409740b7819a0344044808d06ea004c1a783e9121610dc48b806b1c1a0ce4072854b00ee003c05b89a31402281c448889f01ee48dc2d485f90b3e1af478840f781120234066837500260d3c03b83e91346281c4488d8d0362242c48b806b1c1a3c0407983390196031c1e2812e81a30344670807681a302240468013069e03dc75980d1140503de07b80c681a3022404680cd06ea01ac0098e0d122e3e54110890b022a0d3c1f48437018e003c7598ead140e03444488a1c822b02240468077019a0dd4009834f07d210dc063806b1c1a11944d18a03140e377c485889104421204178899301a31d04009834f078a09f40f88e02819b01ac59f8f1900ed031e06680c70112034420a8114828b0f8c36b41158046003c8f68115028a2e4a08ac02300d6003c8f68115168a05163bc808a822b008c009834f0112003c8f6808d07d204547a08b27101e43ba08ac013069e24d4040808a81a3100c011806b00260d3c044800f23da01dc370880f00223dac63887050102176c49a9436818f031c0688010818f033440c80c700a5034640780cc818f01145c58089011a004c1a78437004601ac03b80450c462f0c59e8fe7163d022603580771ec2008c03b8089051102de21d8f6e8113004c1a7832301a20224a4f802300ee003c0618f7527d24d5c38380b7012621d440980531dce031c5018a05134a375c6e18555022a176c26f883d175104563c98b8d174621c45e7928b16e61dec09e813b05c902de04480c326ae3dd405b807681a3022403b80bf018b01dc9f292d2811302240618f1f018a033440c8053109e100c03b80110c46003c03c806b00261c141a78023040e0ec467e89fb112203449398b3f1642465c17f8389091209640d880cb2451034603b862300260d3c67e89ef127a27d42ce85db0c4a1834515813f01a20c8c49f86c30d8a0f4c3bf878104c903460358b3a818b01ac0078013069e2ce40db80c50021022604480cd80260d3c007806b0bd10226011807701121ccc0618f1f040e02de427824d0021022640c802300d601dc00782fd100a213c00891ed102e4c444c981e08047008c0088089012602dc21e80cd00d601dc0078013069e01e436f80d11c8103360079296816f003c044806b028902260118011271a4a82035c16f00d6003c2f38d0f037a02da035c06b0112033403b81151c3e066208ac06b009e1d0466e825081ef01dc00780571dce03b64098010814f2064029406b822a01dc1a38077022a01ac04680a7030a264c01b406b819a01ac00880f7014e05dc15b40a780d60044007811501ee01e406680130126029c0768a03140e375c44882431a861c1c39e903081ef01dc144806b002203340078f0480d7203c009834f00d602341948aa9019a204c08a802302fa01dc00780930d523a84568822b01ed01ae4098023022a003c0098d25109e024c5688077019a204c0298d25109e024c3358185022a008c6ea817d00260d3c0b08ab9018e280c5028a071bae370c4488ab1033a176c144806b15f90586066817d074a045470580770026024c335910f1406375c3768221194226dc0d4801d02c1029e0078079014d033603b80cd017d029e04980130d522aa48ff80a6819b205c066819302de06f67ba83b92109064e1de800f25d505be0078cb6819b024c007881d1dca))) (q (q (ReplayFast.packedGroup 6 0x11a4124816106d1125e1c780b682730f4c09c448f908244bc50085a312460f6c4a183d888cb205428c445d8b3a03120f6c0bf03da05dc52c815c87ab1e8c3d287510c1e04f409d887e80331d4c00c8562854f2574153851f0c150a9e4ae896507aa0cbc2d34271901e205c1bd8271054e1174232848d806e122e2868e7483671f0c0d9947a88cb1f0c04c8a151876215c6a2445d86f609c423287c508b9121ea388d83165911961bd827108ca421c22ec45d002d119622e801704923b0c1b883a322ad1176a248036854f033400d80150f6a51ec39886d70992141c0d9c5750ad247640d94271901e205c237884510920a9c066801b04e20052153c46f08c6203c40b837b054e117494c85810ed242c222ecc3908b909c6a3d873104e1117623285e117aa11745e64465975e2e9c22ec58b0365116e08a80ed0ece0292153c2b7259d06ce90e8731220a25420c5c439027a0f741ed848109060a9c14787fb066206cc0c581650c250e4e360803124490b9e360879f19610a8e39f8313287a1fb4151821328b90a8e17382a2870b0e9c18b9133255a12d21bdcb3f229202fa080c10107090ae640b8333135a277c4009177207e0e441c9808305722b2422d82210a762c2a15cc9df10020dec4078b6b102e0ccc4ef88010ed20ae222dd1331922005c61d81cf10b652640c7437d988603dc1be815c887b0c8c7874307848e325a16dc5410fb908261e485ba836b082416d414382860c1a000c3250001042622b810881f706d407d442d8c021a3a210c6011045105e3008662882b180429b4053a5ee014a0a4c14900a5100e3278052828f051c02943f18a56014a1f1c68500a50f7e3408052879f192402943cd8c8e014a1e5c64500a50f263218052878b2074029402588822212000c0010049089e1bd845a834311441134021804226ca084c3a9021103ee33a80fa80e301c40d043c38752389a1e0d30901890ef682c80f687771cfca3643b98b2e0eea1d8c86722790eae01686a4874b21642c9437586ea436a1cac02b0b890e3642d8cf2870f1cd4682437f8e0e512a1bbc7b522a1049e09380f684bb0acc12e4365902e064a1b1d4790189053e0a7812e86bb3b64063434fa6be02921a3cebb01850d0e9408502866b30cc054432da06e0332188cec70a050c2e62080c28613311c05f40838106057217ec7b914b10b9630e805285bf2d3c066838d17390b4e38886ec80fb3acc03e8a00801f003c79a42c9801e0cb215cc00f11890abe00794548543003c28a4289801e229a142c00f116500f6007803c803f003c00f427d801e3d2a0a9c00f02a509de0078e1884eb003c38e426d801e51ba133c00f231d094600792f4849b003c9434243801e4df211fc00f0f8d03be00780ee840f003c61441ed801e30fa0f5c00f1301079600792e083c3003c63241bd801e408a0dbc00f2765067e00783cc833b003c99c4193801e4f3a0c2c00f232505f600790ec82ef003c8194051801e01420b7c00f1a5d058600783ce82bb003c5974145801e2fd2098c00f149d04be0078b9a822b003c6094111801e0f2207ec00f079503de0078b6881db003c60c40d1801e21ca066c00f183d031e0078bb0818b003c5eb40c3801e2f1205fc00f169902de0078b0e8157003c3a440a9801e302a052c00f1801028e007874a8127003c3a3408d801e30aa045c00f186d022685792a280f3003c60f8b851806519c59840778276087a035c8010102277a02bc00f09d9011600791a916d24b945cd4037801e4742011c00f119d006e0079268802b003c92240138f7a005a008c00f173e2e545cc8b551736506c65e91a9185e4c742fa814e801f003c00a80110026006c0988f21004618c40118011002a004c00d81311c3d006e00d8bd1001e004479080a317dd006e011800f00223c8401b94fb003500de01185e30037008c00780111e42006c58285db1601006e01b82530dc2006c00a8011001e25844b88744806f003c008803708ba01aa01bc0370036003c00880151e42008c02288610bb62c144b88362808b003c6908010806f044c370800f00220054790808b008a21541368037011a2c84875846304e6525402b40458dc2022c0898093008a01ae00d8011001e2c848fc87411281011600d800f00223c840118013069e2044672819f008a1c1c178808d17aa2f34225858526d1011600780111e4202a4672401b801e36240084015996e003c7908011802601dc00a8011008a006c044800f10da01ac67b932c80ef32dc008c06b001e01dc39d8fe1293e4fec6758093011a01e4008407780ee02260358dad001d01de03b80130ffe02241b28503101e1ffc00983650a06006c5f9881900a6081c0088623070d028e2ed8022811301dc00780130112028c408948b07be02fc63740a382ba022603b800f0026028c5fe88110686006c578808881471da403b800f00220054a458089a9922fb203bc06b001e434403b88610022215404980790842023203cc0790046004c1a78eb3140202048ae8b3e80ef003c03587331c4a32ac0a2406b80ee003c4358805001e01ac40c807701563964009834f0112190c2f4408980d642cc055407780d62074035807701560dfc007407780d6206403b88130022024c009834f168601e41698a0124e101de0358813002220640498013069e1a4403b92711ec6) (ReplayFast.packedGroup 6 0x55642b884c81fb008c05780c301fa458c18a806d050602bc061802301fa194c00d80c700da19543288471017e0454066877522c60c5415283c910de04c421a846308ae44042818519051a3a940aa808107ea0c8c05487070e7e26b408686c1091e05743758225244e24fc33c85a50d6903f6011822f10de1d7407e42a987960f3c03a4295809e3a3c03a428d8046162c43787b722761fac398801a850b136c01b42198e6222247e9802125f20b046298218845f008c036822f003609f44078285016e205428c81b9014a21bc062859d051a44041c2842d02ba07240d58d0906d602fc1b9832324f207fc48383371bc60f9c0f380c2851b02dc40a851910de162c9798579062e44ec0ae94d7106202fc1f3927903fe0e3ca724285839e0ea41d8834c846b1754061422f845e1cfc6878235004601b422f830f05070bec01b4235818e008c437806d018a17540618235002e162c2bc82f522c609fe7538036846b00dc1d48054845f01b4011886f050644041178017061e0bec07e422f812e02541e1803683b30b1c36c419190de064207ec0fd016d07561f19136833f162c1ef86b2831b030c057c0af018d055600a802310de0adc08a81310f1a003c3988a190fda1fac0c183150b1a158c03a81551151062e39f886f062e07246bc8fdc82f71754063413d86f202da09cc5970f1618ac09d8139124a260c1f087590c2104e62cb8fef127e1b243ab87550b4e249a086c92514060f6c1ec813d02761d4c146821f108219dc180406d818e01b406fc0c3015f1754062406d804606340c581d900da1cc40ea8fd280db07640c580df031a008c036803d015e085c1079163204a0432057cccd033e10442098d3e80db045405486c103b2008c07b818d01be062c0bd80cd0eea1ddc09780c7026208d428c83ef086e01b439f85f5042a48142c48d05016e013c022822f015e04e4110827f062601d40aa80c51152181c84c4139886e1b0470e89151232248c4d883db07b21d4c14686f309f613dc09c406d81ee10dc054815d06fa094438d822b122a01b46424235815204bc06380f7199a05741be871b0456206c05480f7022a140c11f800f190908be21b81d7045e0a3c04783d9069624941b989171c39076608a802301ee063406f818b02f603343ba8777025e1b3409880bf01de0abc19081d90a06029c42b881b0a3210ac21b8081122a08d487381f11fa602a41288e1d02ba08bc39f82a30406162403a88e102aa0aaa11ac5190262241c49083db07b204ec3ab828f0c9614c414241d981ee0c843bb86cd0262110415a812b0dc616440f881d9122e3f4c054893b18fa057c10188df0c9505ee097880f0ca6079c40a85030b7641fc27391b702f6109c1dd8fd30db202fc0ae80a90e0e186a0c5c0df025e03dc0118115002a03b4066880f0ca6140c11f904f1406245c0c58815210a146405b8d9f0189062e0c680df002a03340118115101e140c076823f209e280c48580f7025e245c5038891140225744918dd70d9a031c09880bf055e0c846c08d9320fe032c40a81b902a614641f491f3212e0f64018833f031602e4147853f0469037e0c6802301be005406682698ca6473c02340df831a008c27a818d01be008c13486dd05823adc15442699112045405486c110de031c07b80fd016e136c18e86dd0dae02fc0ae81f10e0e031427e8c77193503f606285e3018d037e0c684e7004621bc13480df0a06041c332838d01fa005c36a87bd0fd9041e4378315061e458c03a895b039a1ac207ec86f0cca0e341218017133612cc351884c81bf139c08380a910de031c07b81151066003c06f82eb02ba1c6c1158ae1136a26c448d8a050db20bb41bb807505860a542dc9335017e0a841908c7d086a12cc25781cf01f90a5643782f10392073c05b8383158a146414a8205002e1f7c03d4377839a1954178c4b30d6210d46c342ed90de0c543f491631a7e073435b42eb90de0c7439f831712ea013c8b982eb04fd037e41984e710de1b5406f831712ea0eec8b982ed1cdd037e36a81f1106602a427384e510de03dc08a815d0e3608ac57089b511ea037c3f6917305da12cc25781cd039e457c07e40df85e20c54131807506e6037c150410789ce139443787311fa628640e483770caa458c2dc83bb22be0c54a1e8d0f096e041c07e43779432072404a886f0d621adc7ef87e3062e470c683870084d30454011818d01ee0ddc2738269019a106c05f918b0a320204500886f022a029c1e485030b7a3adc7e980a91af6199c30a875d0b16420470382e486ef139c8c5803d10de031c07b841f0a061284054845d12b603143de8c4906ed1176063845d016e178c06244a18e621a2222ec86f197e4aa42c582c10486266c426441f89ce09a4066841b017e462c28c8081140203dc759867301890dde4ba815c831b03dc011801b04fa116c40781e7102a140c0dc8519007a112c1bb81f7083e02dc05f8379031a03121bbc1b903ce205432988630b7a032c1bb80e900e301c421343778a320f9c05f82af08ba10f2170c13d13ad092e39a8d0528ea090462986d70f8613242c3846f00860dc20d9d21d0e623f4c1bb87b5041e483c12581b305c23e1c3f74399848242d21b0c73f1a0907ce39a8e8681b717d4074839901b62bb40f98039041e1b541b08f4288d324f48c34249a006)) (q (ReplayFast.packedGroup 6 0x35440b680c28177031403d80a90176146440d8503001e043427e80c6821b14641f380c5019a0454086816d02e7030c0b8cdf902d505b63839205018e1c6c0ae8d05021f3fec01b410d8a321b0437580d79362281405eceaf02d502ee03d83d1085602bc0618093a10a00da03dc11501521b044078503001e06e40c6880f0a0604bc40a8519087602a403bc0c7018a19cc4208a031bae354401b870706bd01be011806d01fa0064026801b00de01dc05f858b101e140c007886310620f9c08a80a50ee61dc405486c1025e04c440a81b90a3210ec191848f0cce1ab203bc8631062203c40a8427287201dc04980ba80ef162c1d0836900f6162c13982ac80df006400d802310c620c4036880f009a03f403780170f9a01dc21384250b1a1fc43f5831904f209cc66281a906d101de052804d0152006c40780c70e1a140c00781150d8202fc40a851903724984062406f809a01b4011801b101e140c007801910c620c405280a901fa0454037826d00ee02f411e8863084e0e842c689db06d102f60638071102a02fc06186c10a320c8c9e380c480ef218c05280a9025e057404980bb0832109c28c86cb017d01c638680c680df008c00d880f0a0603f409788150a3210ec0dc801910c620c41f380c50b3a035c063908500a7178c05b404d81fa01c400d81730e62008c036817b009a025c97c8888809b01c400d8173009a08341098731220a01bc011806d01fa05ec04b80cd003251ec3da85031112381c02980c300ee02f41f14077804601b407e801900e2006c398817302f60134037910504260834a3d87b5025e033404b88891c0e014c281815d017e05dc0f8811500ee1464210843b193a0b944838137124247ca029c097240a010c086805301920b94164842104ce0daa029c053021e1082086c3e3034e0b3c0b68420809b05cc011806d01fa01c400d873102f60254026810d0032068c3da8889034a17ec03a8171038636d40d741a5804601b407e807100361cc40b9817b012e04bc066810d012a01340d187b51112381c2818019022a05c46da807708420f8c172814729ba014a03bc0c3012e05ac3148077018905c604b8e070df60694235817107c9069621083e305ca051c88981a506e106be902800483471cc40bd8097045d05ee3dc8a592262005c2c594db0fdd05ce0388fd3003505c60d18370827302049c540bd817a0312086c07100363f4c011806d01fa01c400d8019021902f631480bc821b222416087310216025c703810d09c61324117807518a61c0c3da817105ee41ac21083e305c904361608889021601fc3988097294e13a402192d51d56099c1a0836a82171cc43dc8a5928f644c497c8505238101fe39885fb240a3f4c1608eb700ea529c7a1894f267a090418c80170f72162c3f74071803203f40118863106202bc061810b00e2008c0dc806d01fa0064431883100fe2054062859d101e140c097851908760f9c10c80d7817e0c8c08a8131014a09f43b8877301ad042e01180af018606e407e801910c620c440a80c50b3a203c281812f0a3210ec08a83e7026241fc07480e7236e02fc2148fd306460a94052827d0ee2035e49f810c80ff02642c587b70fe21fac15f87390631006601180190ca6063200cc0230032162c07e806d003601fc04c87b70e6251d43f787d7063101fe03f80fd019a006c281861f025e01b4011800f031a0f240628eaf140233b46c280370a1a02fa03fc0230032162c04c80fd014e215c407895b0f76006c6a287f10fd61cc439f807f00e6035c15e8c4f0a1210542bd401980460064350869f031a0f2432991630036031c09c810b03a2256a085c0c50cce042c21641398e623c247e9410b8a060454054800f29d2398c3f58a030e0e4b5a05ec115018603f4097806d00ee033201cc17b0185006607e806d00460a0c00c8039017a140c053881b08de05543da87bd002e035c14f81390a9e152461686dd0e7e142c0f484cf06e20da4021810b1ace058209cc283003200e401180bd0a0601b405380d708de05543de801700ea05cc0d78f1681af01cc0378416817b0a0c00c8039019a0314061861f01fa04bc0368023022a01dc15480d719fa02f206bc06d01fa04bc08a80cd00ee20cc2ca89ef02d6146413b874f001e49e414640bd82d6146203bc595026219cc633851904ce035c05f807707ce100445488c7027228044ae84ad0c1a182c3aa8965017a05040c185d9002e02dc17183a302520d2209cc2d90b5901de3398d0b00ee20a206bc67307fe3614685807788d227ba01cc6cd018603142ca861f01fa04bc3e7806d004604540988825101e0f3432c8657102a140c15285190ce610ec01c80bf07d20c8c09c82eb07721d5c4c3892907b100e601c8f1680330a0c06180c50b2a187c07e812f00460454098801b014a09f440783cd0ee21dcc281867305d6205428c843b054e0c8c198832f140221043a987a50f460f544c1898712d224a406b83dd003201da06bc59507da0fac13283ab06da22ec2db80fb01ad0bae49f89830c161d44897843b08c90b1e35387ec8507187c07e806d00460f2432991630036031c0668115018a0a0c01b850d017e03bc685850310ae206c23785190856055404082a30f6a26b40ae80a90e3637c2146c0bf042e3f4a141c78d045e003c281846f02a908be44492f928f5) (ReplayFast.packedGroup 6 0xb6c025414d989a277c68f8301029a26ec0ab803280f7061403d818c8097012c3ee41998d221df20c2c07b1ce905f65e08bc31ad62eda03dc81100f50596192853882b70c8c29885a711f63da4132415787fa1b1a094c37b014e0dcc0ad838902fa437207fcc3b003101ee00c807b187501fe1d68ae880f7203c0948815102203fc0d1803702ae079c71694cf00fe41fc1dd807b1dd60caa0abc1a3102220540dc8157025241fc0f383e7019620540d191430b0605949398bcf17461c8c25f4165825206e42ce81a3102a20448a1907f03ce0f9c06585e1175a2ea45b886bb0879055e0978503017e031428c827d06460b72094c1a3025202fc281812f01fe194c40a851906460fa421d8157006e409483f826f0b76037407381850daa467c0f78287052e0f640dc8fbf03b9055e09785190876068c05f8323018a06e40d7908a8297121c9994129829603fc3298815006e409483f826f0b76037407386d509ce06148cf81ef052604a423b81c70939052e0d1814b037220440ab8a030409055e13a8d17247a20042f094448297207c91e85e1033104ee0e88a0d197a2f4207fc80f006e044c0d1800f0ca6069c4088863102a06e470686a9029604c409780f7018e140c05f81150a3203141f48691141a19cc5018a01140a281ca5989171246224407f8f9523e60f6424180310276055c147828b036205943d184f920a615920a5c1a7102a1aa401b92cd034620547068811001e194c106902503ce16ec1f38e2d20fe09bc065870726b61cc425f8c75162a2d1c5a4814b166908360d188151c1a06e44088653041a16f440a81a31c1a218c00780cb01ce079c1f38e11097e0ce438389070fda32e4803420da03a243a0d3c1a9102200dc329820d259a068c007826f0e0e06e44e581a6841b068c00782751002277465c91e9034e06e20e8cc1d141a2f520d3c1d1034e2e32102c1dd23d107a63fd861083bb07745cb8b8d1ad62e620eec1dd17a62f5485d8b7483bb19cc5068f3126ee35ac5c041d18ce64cea0d3cbd316b62f54220904e807f08e401f41a38116276401b40d786fa31140974099839e084203bc247007d008e168898a801f022c0ad8077018a031c00783c9034d003e03b82af00460dcc15080d70996073c0ad80a71352026406680bf0346462c28c8081135a031c4378343018a07447fe897501520d3c37b83c5001d074603b82af00460dcc15080d70996073c0ad80a71352026406680bf0346462c28c8081140210d443783430f1a11b442041a390de0f2c915819f08b1056e03b81a302b603320d1c077034601dc06282af0542035c02b80bf004607441a1867300f9074618b808b0cca090c4d441c5a93208120e1c081227106be408827c8353204400c40238046056e408815a834f17541a3402380ee008c0b9c817003101b63bc80ec804701dc06680ed01ae0a841a1802302e61e3445b8793015201b439a81a70eca207c1c381f30f820a6a0d3c6d7267e06960d281f322c506962de81f303b905ce03b80cd017e0d0c0b98a010102068e28c8077021905ce03b805718c204f20b6d0d3106e145c41c415b80ee006209ec519021b207c00c40e1903e146206dc0850cfd008e03b8022808f16ec911804681af015c9d3813d017d02ee3e29430815f19cc2ce84fd01c1004e0e28859062e394c752801280ef01dc1ae40ad881610348cf409990de332420793df0b1a11e44ed94d109e501de2f0836280db1de41a7401d819a303460d82df1a290066011806d0032116c00a80cd015e0074061404da7ce01ba00ec80f0a06194c07688150372146403b80c50ce602b404b8099009a05742dd907f204a139c023812f287240ec05f80db011e007423a40ad80de057440785030ca603b42dd907f204a139c97c8047025e40ec05f808f048e36dc3e5808f221a359c149919e80ef205428c81b9101e140c45b81150ca602a436085bb09ce011c097843b00ed01be629873528c90136125873507310066011806d01fa0064026806f00f6033408a80a90d8204c406280bb0cce02bc06180c709fa035c28180a710ae206c343895b0b3a146423782c50f7a04340ae871b015a1d443cf815b0dde08841b880f30ba225b44ae860b0c2618bc170415b935a020404980be815b031c062815b135a020401b80ad017d043639f830d0fd9035e06280a9018e199c08a86c1001e398c5018dd702b637c40ae87071a0a481408740bb809a045401180fd003201bc03d80a9025e02ec42b8503001e04340ae816d0a32031436080c701ae056a0b6c0c501521b044558a031bae05b2086c503019a04bc08685190e7e03140668d05199a03bc0d1920502e5068e062816b1bf2043c061410d8e7e22ac500808119aa02fa05dc04d018a0454011806d01fa0064037807b019a02a4360812f0176043428c83ef0346140c053859d034a0a8c39f8ccd0db202fc0f8832324f2241c19e80cb237e00e20d2c02300da03f400c804d00de01ec06681150176043428c81a30a060314053859d025e0fbc05486c102ba069405f832302ee49e43fe890712520cdc0f886d90e0e031c4ce878d0ea6055421a8e5c834b02bc0618499006d068e062811501521b04097800f1156280c5008dd7010202fc644815d02db056c063410d818a045405486c11036140c00780c702d63abc5018dd70baa)))) (q (q (ReplayFast.packedGroup 6 0x47e435c89951a3a269c06c83c903fe20d2031c00128be277c676917d1a3a269c4f4889113ba25ac65c89e51362098403181210d72265453087cf01e233b43c28b2116361a2c6c2871f06020c0c1b740f19a3e33b468e81ff20c603c4268811b171904865ca8b2908ce3612048c86f0f621fac3f6858b04d1018e8be945f13be34744d389dd12d632e44f289b119f6020403186b9132a024458c8b2101b205aa048d45f13be45f44f28cfb13ba32e468e89a700c61ae44d88995010202444ef8d1d03fe418c268917d134e27744b58cb913ca26c408dc20901b31ae42ce8965064e08f2031c47b0f9e02042d48b2916fa07fc165806302d5034e40089dd197200bc10f84010c9902ce40f8b3680f7518c03a4023856e002e0238001181a1ae4611920b16622d3c529917d0d2209842d4945f13be27944ee89e91a3a347c67d89b1197225ac448906314c22654011807b1836002c800910b197a34dc6818add0976065c1b3814d0e5d01ee023874d181a2cc490590630a861ae44ca8a61169e1a442d487cf00f62e74059868b17b102ce17989bd0f120fec17c8aad149a02cc08d826a80f7011c5a78b31181a482c83185430e9a1f3c03d8a5308f6101c02387fb181a1ae44ca8b3114a62f643578bb32256034a03dc04714a605a403d4023808e303468e90630a861ae4611899514c2294c9788121182a2b7441c8de1044a1dcc3b3819702a21cbc0918023116100060008817008e036495541b98646334206cc0d9254200020cac81b16fd0366000837b008e205ca2980a710362e140af859d24f2277406c880082d30fcc456415f808e2f62000c26d00021de499841418ce6277c4ee8ced1972212c3c08513075e0c6a082ccb90882359441c8d13032a1724082411f808e3dc208ec4410489017e023924e80030004133826c80034cc4023800118460d9415b4001823e200413a811d023e2004391805f0002450c5d18a2b1712167415b86cf1fa2174c02b411f80be00048a189df13ba345c08e811f14962e642c8843523c2391c1d68c4a823f347c15b8fd1023e00a45138375143d047e65c82b71fa2047c3398212823f207c75a411d80be000461d875f016b1ce415b87ad228d017e000914300be011c05a80d98e462eca05ac047173a306c370880113be277468f8cb914e6036405a80f517b102d62a280b481eb27742ce86732156154a06cc0470ee606e460a8fd116d502d602389e91122277465c8b9d1836094c08f83fd02c6120c56a9075088624047e885ad1829017e0238c1b219a2dac9328047062e1ce443791470fea2ecc3c687b90e4646c4400891d170900068a1800100bd02ce02e81fb05f228d419f8489064e07048b480d880bf02840238c03056e2c9c08e881f16f500068a180010622017a03cc0f1173d017e0238c2316661dbc60b811d005b207c5c3400d8bba2fe2000d14304c216a4006805f01421e0c3c286e11002277c4ee89e91a2e34746768d1f12ba020465c8891109600b4155825f043e241446a88c700020ffc2c88d8514e6110c311836d0cee2b742ae807915aa070448881410c261674590407983fe373419b824f0ff6184a000c7850f0620044ef8ced109609944a282ab120a23a44ee8c631972279467d8d1f1a3a2c6c000822700c5017e023800d228609842d48a53065a2cc49058b9d100201e44ef89dd13ce0f4468e8d1f12ba32e44218a7300be02d408f8023037605a433580f480bf017c2a185450a7a1b4c83d87f70d7e1af47e78611119602cc1e940b5808e1dcc40f8c148047011c40089dd197229cc4f4889113be257468f8d1d14a6008c08f83fd1f4a373419b86d3016a05640af87fb064a07a4241860d097a110c33b88a2823f011c5398a530bd6087c2b185770b59008e0238a5302d2008a006d1430dc209842d4847b0142200400689df13ca277468e8d1f19f632e4631802d04da086408f80638f0a20044ef8ced10961e0c1558905060a09944a288e904be1dbc4ee8c631972279467d8d1f1a3a07fc000826312922de4111882706da14c433b8552801b0d4423d91430dc209842d4880113be27944ee8d1d19da347c67d8cb9005a09b442587850f060aac13288e9120a251408f800183fe0b2c1828263046e003400086bf1d9a018a136c047259d05a60b38169067d008e0118640834f112c22981a681eb0b642f980f484d30c3c00b406d80da0292119c6c5154208ca042c373001e26fc4ea404b810a41940254267878a0ada130ce750319092e28c801b808e207c00d40d5880a18f406a8258848736c46d28a2905aa128a11ec9c3226a33b43c2878301022574339884b141a087c38f8547073a13048954239880a33c40b384be845f011c993421190de0c5c1d3821124021ec411e8261256d08661138447162d084e5c6800316b507de4378317074e084417e41a9808e006a03dcfbb0bd5011e0d48e7500f6011c10981f7006d084e61d81a88423072423084b4808f20440238018841b13940a4420597562d5c7dc8b7083bb07e47cc40479876011c0ee8e74808f204473a83550ca601ec43381cf008d07be2cb8e8483cf19cc5d141dd84d201ea0e8cf91095225920dcc20107f637ba016c02d005200ac83d8a1a83630e5c44c41af87be1f320d3cfd50b55068e8c1814f072e3f320c2c58324fd055e0e08aac8097) (q (ReplayFast.packedGroup 6 0x1cc40a3812f087622ac371878d03e21b6c37e414787c61cc4437810f028e072423087b3048e0762121c35327a604ba100c19f0a3203f43dc819f019a02fc04089150a06009c398808b02f202dc12180f72262080400b4243824a0312100c0cd017e020448a80270e62162c062812501ee1bfca3a82470fae2b7a0bcc19f018e03f4013808b02f2037a0d6c5e502b1067e04580fd004e00dc73a81798bf60f242de8fd325c6039c1db4147879221bc2fd83bb039a067c1dd87312006005c0a382e502f214ca087c731077e096c293408787fe277c4f289dd13d233b468f89b1197222446c28777146225343458545010e10cc482816702c60ce456a8325064e1c6412140238046277a07ec16b021e4d04087808b0d22080405f80a90186146406a83c501f903560668081140224d41fa8323026204bc06a85cd087622ac34684831a261ea40d64201821e39d20ffccb9112242bc514879083232dbc5be81b11631043e045810f0322140c08680cd025e02fc09883c90a320c8c21d8fcb0d310646966816b032107e638c871716390646087808b004e1a4436687cf03f206a48a1826d03221d344ef808116de2df40118b7483f30f2401381bd806e04f61b092e2821f022c013816b021e146406680bf0a0602a406380c5010213f448a89ad140204f40ae871b1b620f1408a413d90de0f2409e83c501ee04546bd81250cce1d7405b410f84da043c0b591430352277c0408b87078a06420d4c801031f0a7419a85e11211043e04583c9004e1cfc0c79025233e50f4087419193be279404089b116fa2dc45ba908d087e2dfa0c7c86f006e533c18e413d862e1cfc0c883c9074e04f40e781cd052904f6437819f220212d205acf650dc5026e1df89ed1fa501c65a4923301362e5a013c00b004e205c0d4402d90ae118c1c287bb031d009e03887cf004e002c28180bf014a0334098802d025e03bc09e402d805a002c05280cd016a057439380c680e3002c03880278016009c0f4413d837a04f2013c00b014a009c05f80cd025e04c428180ef0f9e06f428c881f001600620dec323010210ec49a8a01107611fc41c86e30d1a1d8416681ff04020c0a0add163039e02648c580750a9a48c447c405188ae073c04c83a92089009e00580190016140c0f4800b005a02fc02883c5014a033409880b502ba009c070405180160294054874d018a03343c28783078a207c2ce86730d7202fc06681310a32056c1918f450c5e422c3d38448804f07fc04084dd00a223b4500862f107620e468980270cf223041b6415b817e03340988519037a0c8c26e89f513de07e449f89210b46056a016c00b02e600b400580cd017e09dc5008081049509de144812f0a063cc409e402d801607a4016800b051209cc038c0a500e202a2016c00b03d2002c1448503028a02940168273827a140c05f80cd00fa17a486680f6805b02a408680cd0ede00b2137c76f0229011e040891503861b94562401d808e0072131c0470841096602391c4849f011c16f423d808e3b2a008c047002108de023916a844f011c8004225808e31c2111c04720e9086602382768427011c9fb4211808e41da104c047286907ee0238e4e83d7011c97841e9808e07aa0f2c04703c9078602381e083bb011c9bc41c1808e294a068c04701a1033602380cc8377011c5ce4169808e2d3a0acc047162105460238c1a829b011c6064123808e308a090c0471765046e023842a81b3011c2174089808e300a031c047166101760238b84805b011c35c80bf019a04c428c8081135a28044ca8a611cf6021c1b688ff07ea0c8c3c280271d0218e44f782591a8224840ac9194804f1e14275402399da36142a289dd13d232e44488a310d1625341b6830112e6234c3c3805d155a17940e0400ba66230ec005881700c5002e023800104da002c8a78047011a20044ef80811e064122005c04704da002c000802700461c2c40089df1a3a269c0448b51010200b493140898e1620044ef87cf04a603640448b39010205ac5b740898e1620044ee8cb913ca26c453087830f0a27a4448811b09b2111403382810111046e38586b9132a29842668087080224148e68cf081b31c2c40089dd197227944d886b9132a29844ef87830f0a25ac0698b3901b22e32011c26d0002046c4ef8022823700045a380810ede11345be4027a59a009c3858063001609b400082611002277c68e89a7078a1c2c35c880113be33b43c289dd197227944d8899501e2046c425871f0cf220ec21a881f135230945b8411b81e22cdc03c93a481e31c2c40089dd197227944d880f107f21932078c7850e161ae44ca87830e3e1124522402780c6009c4ef83c504da00045a3806300160984a35808116fa01e45848ced10961e1468f8a43175603c43c186d1043e438c2b640f181022df4521878304ca01e468e8a4301e225940ee853081e3290c190816516c628840f8821080f321bc18e80992315018e15b826c804f0004011d46b1001002e8a1800b000245f4130945f13be34746768d1f00462ccc0ff807928be277c68e8c0f166645f40408b87134e279467d847b02d62f6c68e81ff20c61de435c8ced0f061e142ce884b12ca097c1328165112e240c269906d0bca009a011c04704c200048be800b0046450ca2f89df00c643cc3bc8b2d13ba25ac65c89e51362) (ReplayFast.packedGroup 6 0x347c65c8c630f0200a48698b7900dd01963148597100235544ef89dd12ce33b465c8c6300ca02548698b7906d901be6aa84f080ab08ac4ef89dd02ea2594631879502020d6a015c26d066a450c015803b00971da406085e101c500ae01d87110056015415c92cc8057012c015839100761c44007835108f61e4c02a89ad138e280441b93cb117e19e45ba91e317460c0448080970a1e01ba04bc2b102861f72025c16b014e4b34015839100761c4400783510ed21e4c3ec80990cfa19ec2e38097135a280437886eb10720b5402540998f2620dc500809781024ac2037c6f10dd6012e0f189ba805700ac01d876901322d22015c02b00de012c40d8c0e8097025c0158bd1007619cc025801326ca026640f806e809750fc56e402b80de00ec61d804b012d00a6014802b1a9d012e23d869100161b341e8804b10362f6c40d939e809731544ef8ced10961c443bf878113ba32e44f289b119f6370c4ae8d1f0ed21e4c65e93cb1aaa20dc0cb8a3304be087c1558265125a0db446384ef11c2434c11682d5009614c416982030ff21b0c19b833b0a42209c7e7409782d601ba041c0a7032500be65e87110f262b740cb8c5513be33b43c089dd197227944d88dc31a3e1dfc86a80830642114465388b1005e08ac2af4083943e020c04ac7810efe435412f4083832e24b44c780db08a901be8a1803b066a3154034c9df00ab020408c404b8e221e4c65e8add0cf211540348229009606fc28886f080a329d462a8b28805f1c443c990d3005d010e33e844f107500ee009875e805f097c2fb816d0fb900b60a68027997a0542009c013005a009c0178042804f00ec0168013001e07dc041802718d6125c05f403b805a004c01d8c3b008707b43d68018807730ec0b98c3b0a0600b40a2816f04e500b60098043102e0dec0168583003100b6028804306f6004c007802d0076020c4ea849680a3010c40b80fe808700dc01780c5017e022c009802702ee057402181250071010e01780cd014a09bc01780a9018a02fc01380a5025e140c07086b908760c8c84583c4804f00bc062801306e6003c04580271a1e00e443781cf243e026402a8135002e039c2c59499033500be8a1808b002627542c183d7004f21bc18b8013001e26a40e791010b16526495b402199da3d3473d84cc8027004c0b9802e8027004c61d806f006e39d4017881b0236215c40b802700420144088804280df09b473a80371876009c017885700260dec40b881b0236014408c808113be06a2028c13d0546458a009c02f02e630ec0178027094239d401b80131876009c037802f06f601447068335197e02640838665039e014440b924910b2029c36081f91f7a12cc1f394cf00ea4e2415d899b02aa351434f82ef0b7a4b8c11080cb03ae0ce448689071362318c46d86ef025a16742d285a30ac228cc5ad8b7508620f02009c027005e00dc42c873f062e004a037c02f102e0064017806f18763c5c01dc3a50752073c01d895a80df00bc40b8019005e30ec01b846310b202640838d60805f00bc13040619a66314c1d68e311c8d011e0ee8a0d02bd010e6878046805f010c0308027005e022c0378d0f022200dc023c0470bf61cc43dc908903961b6403a943d057a1f5c16392e280df009c01785fb01160eec32a81bc80870184013802f0e62022c0108095013611ac0378161060e0dac36b84e5008501be04b806e81370184013802f0116008404a82490e621ee400b858b0fae042c36b4095804e00bc39880fd012a34cc3db806e812b026c13140218e6248147e980211f6205ec06e81c723e90186013808b01fa00bc030803680f326447578c6116e90186028810f04c5011e04a87311fa6341c3d9402f805e0434023405180f201846878050805f03f40458027024209b48a18e75259a0cd481f8691006e044c092802f0351049609e86510caa0eea017c3ff13be27744f48ced1a3e32e4448884b1b0a152c539894d005e18b44698157043d0486023808b024239d4013818b1a1e00dc028c1c910de014404c83c702b5048673a8047011600dc030c86f00a201e40e780991a1e462c0ad84a7062a071400b404781fa04cc0238c0f02462d445c3808113be200438b8bb4808f011c030818301fa046409281c102d205340dd81dd0646048438b880113be277468f89231f2232e46c581b90412478c45f81db027e228a092c119008e03f401386cd0f9e05e450d8b47167210ec59d8717024905e608c804701fa02044ef8a01100205e419a4047a59a450c030808b023209b404b808113be20040d48335006e26a438b804722022d5a030c0fd00c204ce06680bf0a0614640408a01026604bc21d8147941a0312099c0c701be009c04580fd017e031c066808112da245419180a90a060314339859d09fa174401b80f3039e04cc39f83612366481406e413382ba343c09983a91ebe03da030c26d2286051c30f802702320fd426e806119e1051e07e808b22864b34136811901020cd44ef8a011002051c0bcd03f1e621c5c0f34147806e21bc13f858b085a1d72092c801141e27744f480670c5a07fa07ec16b033e022c06380fd0792037a07ec08b04020f8c0cf85190a0602fc0668179016e03f412180c281fb03f40cf80cd017e146404089150a0605e405b808b0402031409280f7004e025c50083230262))) (q (q (ReplayFast.packedGroup 6 0xc3708013149647845b38591064204ac15a890b122e00cc12a8d9301ca24cc08b8104803b004c00e80231036207c88d40238076007400085830016000c009806b0046277c2f0814b006e47ec5da402381021da45c3881716fd007600085830016000c00e80130076008c012c00707fe00042c1880119e2277c4ee89e90c5e347c65c88910f02152c346865d00dd007600180010b06002c009801d00470134243401d8002160c0b580a7000e0ffc009880113be345c68f80810a962e045c387690b220f149bb4007802600045cc80070e522e22003c0010b0620044ef808116de207c00980012621000e0018817000e0262008c62d0c5e087c2d3807c800f09b4001881b000e004419a837b00d245da008c00300020dec2c1881b00262e0404089df00a1001e000800306f6160c00981bb172a2e6462a89df0102206c5b740038026000400180cd026202fc09780ef01da02a428181e90f26001c15780f7047e0c84012812b056a1da40e18839156a1b8c2d78221022a1464649861f03e2030c05b829925c5001e001801302a6000c062800701860044281801301da02a43c98001025e022c348801d13ee27bc6e18cb90cba07f441c851308fa0c0416d8e9b0fb9001e00180bf000204bc008838b016e05dc0ae8503002603b4054879303d2033406280c7000e02f43898a031402375c6768df11b0a045430f81b525c500460018503002603b40548793019a000407780bf01161a4400880c301aa14640b880c4803b000c0668001025e02a400980ed0a061e0406287930ef203bc05f813121ae1dfc04a8265003a280c4858dd709fe059412686c50bf9007632e81fd0a260db2008c0030a06004c07680a90f26022c0628007017a28040088713018d00462d480bf019a1a440098ced002a004442583c48023033400980ed000204bc05f8ced0efe361468f87810f2603bc098843304be09942ce93cb12ee280c6eb84ff02ca0ce40e89175016202bc2ff40038026000400e82af00161b34001812316a2303c60e8a57173e2db4388917707fe0c844f289dd13d2061c67889490472370c4d88c6311221e04118877f0046099412f8e6511be0db4101822b0aae2a82001c001003a0abc0458691015a00b4008807f00062e2c2eb802e800701fc008801d00020abc01680ad00161b34045869100ca290c5df8b63234e0c84001812b0be2242c48b80cf023a364c082893280cb0ffc00082af0f261c448bb8781197a021456e8cf113be279422084430c7618f468f8dc31362287c132825f090a237c28b86eb1542097452d402f80020abc0098b9516aa3ffc5c58711038601940174011803a0004157802d015a022c34885a900fe004419a808587fe0004157871122ee1e0465e8cf113ca27744f48441136232e44488a1f0efe021a03fc01d00020abc01680ad0026292c0428d1700a3511c4004011803a0004157802d015a004c5ca8b9916aa00443b487112466025c1e2401d803a4b32011c9850312058c12f401d803a08bc00e8001030a00741a880130182008c40094810615008e02880c101161a447c489df19da1e044f4889113ba32e44f289b11b86347c68b87930e2232f441b807f07fe36144a6854b0a8a021c86b80950b6a145c011407f8002053a028c0130002286c1848b4716722d2c80c8b3d10021e0465e844313be27944ee8ced1b8626c465c877f21ae16c4132855b132a157c473823280472654550839514b5007600980010046093c0a68151044e32f400e81dd03a6057a011d1430b520d4404586910002160c03f80b307fe008c02889df13ca27744f48ced1a3e26c465c88910f0236142a58545010e2f449e0814109c1021e1ff868d0cba1e4c38880d3017610cc17f836e804700042c1800b0d9a004c6048a4b17aa2cb491680230e321e7456e8673010d01fe00085830016004ca23880113be345c6768d1f01660ffc6c2854b0c3e164421a807f006d02ee069843304721fe419282d3132a26ea03fc07f25c502ce000903e805b00040098223005902b60008013168e1d6c65e8b4a810b000400991e10b222e62015c817013100060008013019a005440b802a80fb23dc9df406d81360332015c001005602b403680850026000428180bf019a067428c8081140203143398eaf00fa1e34a3a80f6815b000400983c503c901b600080cd002601b204dc7790149026600981e4810b000406280070057004c07680cd103e1da408a40078a06004c07680a90f2602fc066819d0a32094c04081c3018e26b4500871309fa354402190c10a26146a000c02b000e0dec042826d1cea001c1bd8817002600ec00084871002277c0408769032900060038c3b0056000442d80bb12b600dc0f992a880d72e8c5ba872900d5001e1369143000e003c009802b13aa01343af80990bc2426a04cc013232e1d7a02bc44f1489001e01b80990026026c0038a1b16962d4459f8b150ce629d43958add0ab202cc80b4007a59a026c04c803b000e004c2438056800f004c04c8103013630ec0e780ad000e277c4ee8ced1972032c08483e71f02207c0be40cb8026040c08c40ad9876073c01580010026046405681088137450c04d92cc8183004c828409b80260264081816b0231026601b8e75005600040d28c3a80af025c02b404d8e6a090402640978642200411c89df13ba) (ReplayFast.packedGroup 6 0x1784112402580020094013402f8c3e004c01b4027800a003c046880113be33b4707861f0026312c54a85e5232d008600083a1007d004e8428000801f30ec01b800101d20ed40e7813502fe343a002c26d00020014383800f19aa063a002c0370026003c0028817004e007419a80210232000481f8dc7013d009e000848b001d008600280a703de430c0a781270922277c4e98e3506523eba009c0370002004c00083b5001e0c7c613400fa5420012005c00101d24ef424c82c1237d0016002800f029a048c0ee800b004d007639f8042801700040078005001600d466681e0801f0004002800b003a00840078c0f14ae2e1c5cf8c1d0e22077c5078b6d0c522f24286849a801f008400e800f14862df4604855900a1003e010801d000a002c366802f008e10ec65e8a4b288e003a023ca2317021c4465e877f0f02110c069402f96de289c5cc855918a90086000801d000a002c0178c0f170e00845b686a90652373c6668b3280432e7c0108bc90c52283c383871900862cca010c00107de295c3e786cd199a2ccc38c81b1141e27944f4862d0c5e33ec4d888910a1a2c4c5da80490042011c3c8825f07260b9c1b6404785f20acc135402f803a0014005802f16fa00045ca8ccd1652063c6cd8bd080873354000402f8002011c00e800b199a010c026802f03f22002017c43b13be27744f4802f19da32e44488cfd117e28a402b91e3215e1514990404d803a00145118b7f03222c644f2871913621ddc3ba922701a5011e000800b0e9a1f3c00e86cd06fe20044ee8cb9117e010c539894d05e626f408c800f00b2016c3c34043800a40fa01dc001004b143401b4021887242b200ece75000230ec1e48092801f10ec0104005800a0534091800f003a089c0a8871115ba19cc0af401d800a08bc0008005003a136c02f401d800a047a007c005045e00040028025000a002c006823c800b002c0028b87001e00748b88c0f183a315452b80291666005c5b6832917b6167402a401780020e7c76b8016803b00148b88001000a007461d400f8106001608c8005001e00ec02889dd005632e4225813a8077002c01ac48d0001003e08c8005187600d434883c5288e4d9440089e513ba26c465c800f26ce31841028b63087e2d9201ac00b000a30ec01a9447100227944d883c5084500d60008035002f11c4273800122be1b7410a80aa800b005c61d8e750002002c66681a913ba32e401d80790f1a010c0e6841d01d6195486585c109ca008c002809104c5010e000886f0086139c20d807b00ea008c18a820b04c5010e00093910dba085c8b180750b82163404785510a5a098a01dc00110de0e7c1ac8ed708e2139c32893910b82154404785250dba44041a284b1095e07241344017801630ec73a800110de0f241e2803500764e4410784e71a7e106c18a82c30526010c2c581d5002d010e43782f5035e1ab201dc035006600ec011c00109ce139436a8022807700041e486dd0b82244c047858d07e2130a01ac0010792073420e80eb03021704865820c8067457c000402b943e15645b340298cbe0002011c08f2669003600083b5063d002e006800b029a0174091808903761c2c40089dd197222ac02383c503d5002e9668001001a002c5fd8b9316f62f3c51f937f004245f42eb92ed040e05fc5de4021997a200450789dd13d200bc65c8891145242bc2a28790801700340108a4316fa2e549e68bd128d60fbc4008a0f00162774017849319721e1450684aa80430034385880113be27944ee89e91a3a33b44d88cb91122269c3c29135005200d407880210056010c2668023005e2e2a014c001001a1c2c40089dd197227944d8913513be34743c289a713d2224401480f1004200ac02184cd07f233c430f90851db600be21d806680572e345e683ef08761a340cc402980020034385880113ba32e44f289b113be34743c289a716ea2dbc34584cd080233c430f9085261d0036006826c804b057c1e490850359004e26d8e74801f003c5ad400da66230cc0098bdb25be004c5ed800d2572000400ecbdb09b61252009c01d0025008e31e8f28803b1c2c40089df1a3a269c0788266802749bc5ba8c3b1f5e000426d930e801f112c1948cb918c63acc7ea8d1308a622c2005c3ef1002283c4ee89e900ce18ec65c88910f0a3cc4455868d133e1202003c5ed0425000e19980018026000400186e1000e033405f812f01da002c007817702ba00740948503004a026a00ec007000202fc005817702ba003c001812f071602dc00980ed019a146400e91fb0135007600380bf019a02045008001025e03140098503087622ac50683c5116d002e003800b0056140a005c01d00161b3400380c51066004c0768001025e02fc09880cd00061b8407b823f025616444858917048a417c49a893319da32e46c287810a261974011401d800e20cc0058025003a004c40f819c804b001c00187351a661e34012851900c200da012c001000e04bc05f81390199008e3bf816710fd007600380988017004c0f4800786f609b4003803b00261da414888170bc2471a003d2cd0002160c005801d000e008c01287070e522d5c5158321088202d2012c023003a00042c18801004a277c68b8d1f0ed200a41e28070805b307452b8bb516da2e1c39481de804720cc00e800707fe00042c1800b0d9a)) (q (ReplayFast.packedGroup 6 0x248c65c917f15ca3e547228d1308a603cc11081370172135c017801f018612e401880c8800b000c0c6802b001d000600980030a061464002812f08760f1400080c3228a001c4f740018026000c28c80050a0604bc21d83ef078a012c0ae800f000202dc00b8933000f32e40a340058006012c0458d0f018e037c0028025001e0024008807700460132002c003018e037c0098003000e00540018013000e00640068005103e06da00cc003018e037c01d800e802f000c0058f85025d003600380130006005440b800c801f002c001806c801b001c0058003001e03dc02280a9018e1c4c281879303d200340ae822b1bfe0312006c00300190046012802d0065003e003800303d2031c06280170469003601480de8017001c00180ec800f000c0c6800b001a1cc40078011000e46fa008c00d0016009c023800b001a1cc400785fb006a0142005c037000605cc0018019103e000c00980410036008400e8503025e029428c83ef0876002c07b803d018a19cc8458e8918ce1aec35e86bf14021e1449180108017002c00dc0030036000c009801d028a04bc28c83ef0072280467682b719660f1201cc0030a0604bc28c843b028a34c4062401d807e022a006c00302e6000c00c881f0006031401c80030a3201140248503003a0574006812f087603145068a03006e245c0008250801b000c02480c50006031c00680528093000c086800300260104024812f0152029435c85030a3210ec025815d0e1e1e14423804f016e03140228673141a319c5018a070f0618bc6eb80fb04be14041b6404f8006004c025815d01161a4428c8049025e02942818113009e031400580c318a2004c0208003018a165405486b90a061e0c09788470a32010c3a680550432319c67e87a70cfa27d44fb89ef05e6093479189590662128c00f852309aa131a02ac0030026010405485030f06031442387850c7a097c02a867d0cf60db202ac0410026000c054870f0d72140c3c187850c7a087c27780c50b2a010c3a68f31140628042d989a51bae09348318501066207d429188ae809f004c001812f01520574423843b07de03dc06b8251013a245448b87a7124624dc48f8e448097000c0c68005800a022a024c003031a011e045803f006d011600183c50031010e00180188083000c098401380060332003c0130065000e01b826d0006012c3af80071036000a000c50d000100fe26d80008063023c000402f9ace0002016ced7000100961cf8000802703ac0004007a59a001c00e802d031e0094003801d005a1c1c0078012805b001c0168c3b004b39d40008731220a35a2009c013004900b60168003000e0074009802f188a20044f289dd136232e440f924905d219cc24f402f8002122c003402d9876008473a4007800e09b2010c00107924212009c0010006102473a40078082000e0018021000e068c00080030042001c16b8c45277a126411b8012800f00b478b800100060084016804506e6001c10a934d1912313c075804f011e09ec06c402d9cea00040bf8c3a804339d4000802100060dcc0188ed51dae00b423884e7009a30ea016c021000600c4016802f27320e6c12b403180060dcc0108d0f1876002610e8000800f0024016800703f500be031839b02b100b60018047005a022c0178003024e0e040a7402f800201140bf8c44805b011c0018c3b00420b5c00581a2804339d4004cc3b000b00040bf8036800709b40018001005a001400480a7007e0084138921d102e3fd4243804924124c4421b832910020fbc507806713be27744f4892318c622441fb83d907b62b9477186051a9200c446d821f11ee2552016c00500120084013c003000209c490e81b310ae0d5a004c0091ce9009606894b90b1d00260008027005e009401f8021000a446c9048009243a1da42438b99165a366c12c40278e9a0026000802f0042001490e8487100227a444889dd18c632e468b89df004a00fc01b8113063e0e8c354802d0086009c5068e431d6a336486987d50cf203e40048b6e805f001401085fb0e62003c017807480a303442c7402f8002443461d4025800200140108025078a00fc90e84871002277c676802f0df10096000800500421cc400780250bf601d407584030b8213947e28149019214cc17294010356503a01fc03f1ce9013600091b5047501263bf8775182100fe010802b801a00da012c731001e1eb41df8fd30dae403452088950e01008615b8817004209d440083c5004a1d7a010ce75102e4b3401083c5005602843e780050dc20464017880113ba32e402b89df19da03d4239402b8002205c3e7874d000a3f441b286a9005627bc81f8037023237a4842402b800a1b8465c8c63141a00fc5ba40219cea205c0238275100227746318cb9078a1d340248001008e00840518005073e0c1c98580e9006d008673a8817000a00840238275100227746318cb9078a1d3402192bb04ea20044ee8cb9222a00ac2ac844b141a28ca010c0011dbe44cc1d987bf00e614a43b28a4105364ef40104049808600963bc8a3f0049010e00286e1183a010c5c040479cea00041428c3a807f00fc5ad402d805a2e7a021cb67007f0ca40d34035a43a0002013c2110779009688b87790ab23012007d105000100161368e75006e00040128005001e511c40089dd18c6009c2fa821b220e) (ReplayFast.packedGroup 1 0x43103e205c00580130082000c28c800f00960574281800101ee00f42258005025e035c1f782ff1e9206844ff8937126a24cc143891719da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h100 h107 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3882,Z863,Z863⟩,⟨Z1497,Z4150,Z1497,Z1497⟩,Z2276⟩,⟨⟨(R u7 Z295 7),Z3323,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3958,Z1001,Z1001⟩,(R Z1609 u64 64),Z2410⟩,⟨⟨Z493,Z3545,Z493,Z493⟩,⟨Z1184,(R Z4022 u107 107),Z1184,Z1184⟩,Z1763,(R Z2643 u113 113)⟩,⟨⟨Z682,Z3735,Z682,Z682⟩,⟨Z1382,Z4086,Z1382,Z1382⟩,Z2019,(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3910,Z898,Z898⟩,⟨Z1522,Z4166,Z1522,Z1522⟩,Z2330⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3376,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1055 u69 69),Z3974,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1627,Z2464⟩,⟨⟨(R u44 Z543 44),Z3589,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1220 57),(R Z4038 u107 107),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1875 u5 5),Z2660⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1403,(R Z4102 u100 100),Z1403,Z1403⟩,(R u57 Z2080 57),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3926,Z933,Z933⟩,Z1541,Z2355⟩,⟨⟨Z391,Z3425,Z391,Z391⟩,⟨(R u70 Z1100 70),Z3990,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1653 1),(R u57 Z2499 57)⟩,⟨⟨(R Z601 u5 5),Z3627,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1306,Z4054,Z1306,Z1306⟩,(R u54 (R u6 Z1921 6) 54),Z2688⟩,⟨⟨Z761,Z3824,Z761,Z761⟩,⟨Z1419,Z4118,Z1419,Z1419⟩,(R (R Z2168 u105 105) u122 122),Z2845⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3303,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z972,Z3942,Z972,Z972⟩,Z1566,Z2379⟩,⟨⟨Z454,Z3495,Z454,Z454⟩,⟨(R u71 Z1146 71),Z4006,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1724,Z2594⟩,⟨⟨(R u6 Z647 6),Z3690,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1353,Z4070,Z1353,Z1353⟩,(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3860,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1454 u61 61),Z4134,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u44 Z2231 44),Z2894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z3895,Z875,Z875⟩,⟨Z1508,Z4154,Z1508,Z1508⟩,Z2289⟩,⟨⟨(R u71 Z301 71),Z3331,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z3962,Z1009,Z1009⟩,(R Z1613 u64 64),Z2418⟩,⟨⟨Z503,Z3564,Z503,Z503⟩,⟨Z1193,Z4026,Z1193,Z1193⟩,(R (R Z1796 u100 100) u107 107),Z2648⟩,⟨⟨(R u7 Z694 7),Z3742,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1386,(R Z4090 u100 100),Z1386,Z1386⟩,Z2034,(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3914,Z905,Z905⟩,Z1528,Z2335⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3384,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3978,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1632,Z2476⟩,⟨⟨Z556,Z3596,Z556,Z556⟩,⟨(R u57 Z1229 57),Z4042,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1881,Z2664⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,(R Z4106 u100 100),Z1407,Z1407⟩,Z2117,Z2824⟩⟩,⟨⟨⟨Z161,(R u125 Z3252 125),Z161,Z161⟩,⟨Z942,Z3930,Z942,Z942⟩,Z1546,Z2359⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3443,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1116 7),Z3994,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1670 65),(R u57 Z2506 57)⟩,⟨⟨Z613,Z3651,Z613,Z613⟩,⟨(R (R Z1318 u89 89) u122 122),Z4058,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1940 70),(R Z2698 u100 100)⟩,⟨⟨Z775,Z3828,Z775,Z775⟩,⟨Z1423,Z4122,Z1423,Z1423⟩,(R u44 Z2177 44),Z2854⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3307,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z976,Z3946,Z976,Z976⟩,Z1571,Z2383⟩,⟨⟨Z463,Z3505,Z463,Z463⟩,⟨(R u71 Z1153 71),Z4010,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1741 u100 100),Z2610⟩,⟨⟨(R u6 Z653 6),Z3710,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4074,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1991 71),(R u54 Z2755 54)⟩,⟨⟨(R u65 Z821 65),Z3864,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1482,Z4138,Z1482,Z1482⟩,(R u44 Z2235 44),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3136 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3901,Z882,Z882⟩,⟨Z1512,Z4158,Z1512,Z1512⟩,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3339,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3966,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1617,Z2435⟩,⟨⟨(R Z526 u107 107),Z3570,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1200,Z4030,Z1200,Z1200⟩,Z1806,Z2652⟩,⟨⟨(R u7 Z701 7),Z3756,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1390,Z4094,Z1390,Z1390⟩,(R Z2060 u100 100),Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3210 u118 118) u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3918,Z916,Z916⟩,Z1532,Z2340⟩,⟨⟨(R u1 Z370 1),Z3390,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3982,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1636,(R Z2484 u108 108)⟩,⟨⟨(R Z577 u108 108),Z3613,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1235 57),Z4046,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),Z2674⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,⟨Z1411,(R Z4110 u100 100),Z1411,Z1411⟩,Z2126,Z2835⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3295,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z950,Z3934,Z950,Z950⟩,Z1552,Z2366⟩,⟨⟨Z433,Z3467,Z433,Z433⟩,⟨(R u7 Z1124 7),Z3998,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1693,(R u54 Z2548 54)⟩,⟨⟨(R Z628 u69 69),Z3656,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z4062,Z1322,Z1322⟩,(R Z1952 u118 118),(R u54 Z2703 54)⟩,⟨⟨Z786,Z3833,Z786,Z786⟩,⟨Z1428,(R Z4126 u107 107),Z1428,Z1428⟩,(R Z2196 u59 59),(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3312,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3950,Z982,Z982⟩,Z1579,Z2392⟩,⟨⟨Z472,Z3512,Z472,Z472⟩,⟨Z1163,Z4014,Z1163,Z1163⟩,(R Z1745 u100 100),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3721,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4078 u100 100),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1999 71),(R u54 Z2759 54)⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,⟨Z1486,Z4142,Z1486,Z1486⟩,(R u44 Z2239 44),(R Z2909 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3143 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3906,Z892,Z892⟩,⟨Z1517,Z4162,Z1517,Z1517⟩,(R u125 Z2318 125)⟩,⟨⟨(R u71 Z313 71),Z3353,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3970,Z1048,Z1048⟩,Z1621,(R u44 Z2446 44)⟩,⟨⟨(R u44 Z534 44),Z3577,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1210,Z4034,Z1210,Z1210⟩,Z1860,Z2656⟩,⟨⟨Z709,Z3765,Z709,Z709⟩,⟨Z1394,Z4098,Z1394,Z1394⟩,(R u57 Z2072 57),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3922,Z926,Z926⟩,Z1537,Z2345⟩,⟨⟨(R u1 Z379 1),Z3413,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z3986,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1640,(R u57 Z2490 57)⟩,⟨⟨Z583,Z3617,Z583,Z583⟩,⟨(R Z1292 u58 58),Z4050,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),Z2680⟩,⟨⟨Z751,Z3811,Z751,Z751⟩,⟨Z1415,Z4114,Z1415,Z1415⟩,Z2161,Z2839⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3299,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z956,Z3938,Z956,Z956⟩,Z1562,Z2371⟩,⟨⟨Z443,Z3477,Z443,Z443⟩,⟨(R u7 Z1130 7),Z4002,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3670,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1345 u59 59),Z4066,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1967 7),(R u54 Z2710 54)⟩,⟨⟨(R u1 Z795 1),Z3841,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1450 u61 61),(R Z4130 u107 107),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2227 44),(R u54 Z2871 54)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3318,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3954,Z995,Z995⟩,Z1586,Z2398⟩,⟨⟨Z480,Z3519,Z480,Z480⟩,⟨Z1174,Z4018,Z1174,Z1174⟩,Z1751,Z2630⟩,⟨⟨(R u70 Z674 70),Z3729,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1378,Z4082,Z1378,Z1378⟩,(R u71 Z2004 71),(R u54 Z2764 54)⟩,⟨⟨Z854,Z3878,Z854,Z854⟩,⟨Z1491,Z4146,Z1491,Z1491⟩,(R u44 Z2243 44),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3096,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3883,Z868,Z868⟩,⟨Z1499,Z4151,Z1499,Z1499⟩,Z2280⟩,⟨⟨(R u7 Z296 7),Z3325,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,(R Z3959 u107 107),Z1002,Z1002⟩,(R Z1610 u64 64),Z2411⟩,⟨⟨Z495,Z3546,Z495,Z495⟩,⟨Z1186,Z4023,Z1186,Z1186⟩,Z1769,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z686,Z3737,Z686,Z686⟩,⟨Z1383,Z4087,Z1383,Z1383⟩,Z2025,(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3155 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3911,Z900,Z900⟩,⟨Z1523,Z4167,Z1523,Z1523⟩,Z2332⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3378,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),Z3975,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1628,Z2470⟩,⟨⟨Z548,Z3591,Z548,Z548⟩,⟨(R u57 Z1223 57),Z4039,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1876 u5 5),Z2661⟩,⟨⟨(R u71 Z723 71),Z3776,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1404,(R (R Z4103 u100 100) u107 107),Z1404,Z1404⟩,(R u57 Z2081 57),Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 Z3240 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3927,Z935,Z935⟩,Z1543,Z2356⟩,⟨⟨(R u65 Z396 65),Z3427,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1105 u118 118),(R Z3991 u100 100),(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u1 Z1656 1),(R u57 Z2502 57)⟩,⟨⟨(R Z602 u5 5),Z3633,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,Z4055,Z1307,Z1307⟩,(R u54 (R u6 Z1924 6) 54),Z2691⟩,⟨⟨Z769,Z3825,Z769,Z769⟩,⟨Z1420,Z4119,Z1420,Z1420⟩,(R (R Z2169 u108 108) u122 122),Z2849⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3304,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z973,Z3943,Z973,Z973⟩,Z1567,Z2380⟩,⟨⟨Z457,Z3498,Z457,Z457⟩,⟨(R u71 Z1148 71),Z4007,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,Z2595⟩,⟨⟨(R u6 Z648 6),Z3696,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1354,Z4071,Z1354,Z1354⟩,(R u7 Z1978 7),(R u125 Z2740 125)⟩,⟨⟨(R u1 Z808 1),Z3861,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u125 Z1463 125),Z4135,(R u125 Z1463 125),(R u125 Z1463 125)⟩,(R u44 Z2232 44),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3896,Z876,Z876⟩,⟨Z1509,Z4155,Z1509,Z1509⟩,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z302 71),Z3333,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3963,Z1013,Z1013⟩,Z1614,(R Z2430 u107 107)⟩,⟨⟨Z506,Z3566,Z506,Z506⟩,⟨Z1194,Z4027,Z1194,Z1194⟩,(R (R Z1797 u100 100) u107 107),Z2649⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1387,Z4091,Z1387,Z1387⟩,Z2045,(R u54 Z2779 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z3187 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,(R Z3915 u100 100),Z907,Z907⟩,Z1529,Z2336⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3385,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z3979,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1633,Z2477⟩,⟨⟨Z565,Z3602,Z565,Z565⟩,⟨(R u57 Z1231 57),Z4043,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1883,Z2665⟩,⟨⟨(R u71 Z730 71),Z3784,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1408,(R Z4107 u100 100),Z1408,Z1408⟩,(R u44 Z2118 44),Z2829⟩⟩,⟨⟨⟨Z163,Z3257,Z163,Z163⟩,⟨Z945,Z3931,Z945,Z945⟩,Z1547,Z2360⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,⟨(R u7 Z1118 7),(R Z3995 u107 107),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1673 65),Z2511⟩,⟨⟨Z618,Z3652,Z618,Z618⟩,⟨(R (R Z1319 u89 89) u122 122),Z4059,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1944 70),(R Z2699 u100 100)⟩,⟨⟨Z778,Z3829,Z778,Z778⟩,⟨Z1425,(R Z4123 u107 107),Z1425,Z1425⟩,(R u44 Z2179 44),Z2856⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3308,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z977,Z3947,Z977,Z977⟩,Z1572,Z2385⟩,⟨⟨Z466,Z3508,Z466,Z466⟩,⟨(R u71 Z1155 71),Z4011,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1742 u100 100),(R Z2615 u59 59)⟩,⟨⟨Z656,Z3716,Z656,Z656⟩,⟨(R (R Z1371 u89 89) u123 123),Z4075,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1993 71),(R u54 Z2756 54)⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1483,Z4139,Z1483,Z1483⟩,(R u44 Z2236 44),(R Z2906 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3903,Z884,Z884⟩,⟨Z1513,Z4159,Z1513,Z1513⟩,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3341,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z3967,Z1031,Z1031⟩,Z1618,(R u44 Z2436 44)⟩,⟨⟨Z527,Z3572,Z527,Z527⟩,⟨Z1202,Z4031,Z1202,Z1202⟩,(R u44 Z1814 44),Z2653⟩,⟨⟨(R u7 Z703 7),Z3757,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1391,Z4095,Z1391,Z1391⟩,(R Z2063 u100 100),Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3211,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,(R Z3919 u107 107),Z919,Z919⟩,Z1533,Z2341⟩,⟨⟨(R u1 Z373 1),Z3405,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3983,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1637,Z2485⟩,⟨⟨(R Z578 u108 108),Z3614,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1269,Z4047,Z1269,Z1269⟩,(R Z1901 u69 69),Z2675⟩,⟨⟨Z742,Z3791,Z742,Z742⟩,⟨Z1412,(R Z4111 u100 100),Z1412,Z1412⟩,(R u44 Z2128 44),Z2836⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3296,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3935,Z951,Z951⟩,Z1553,Z2367⟩,⟨⟨Z437,Z3469,Z437,Z437⟩,⟨(R u7 Z1126 7),Z3999,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1696,(R Z2565 u58 58)⟩,⟨⟨(R Z630 u69 69),Z3658,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1330,Z4063,Z1330,Z1330⟩,Z1958,(R u54 Z2704 54)⟩,⟨⟨Z787,Z3835,Z787,Z787⟩,⟨Z1430,(R Z4127 u107 107),Z1430,Z1430⟩,(R u44 Z2224 44),(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3313,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z984,Z3951,Z984,Z984⟩,Z1582,Z2394⟩,⟨⟨Z474,Z3514,Z474,Z474⟩,⟨Z1168,Z4015,Z1168,Z1168⟩,Z1746,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3722,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1375,Z4079,Z1375,Z1375⟩,(R u71 Z2000 71),(R u54 Z2760 54)⟩,⟨⟨Z847,Z3875,Z847,Z847⟩,⟨Z1487,Z4143,Z1487,Z1487⟩,(R u44 Z2240 44),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3144 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3907,Z894,Z894⟩,⟨Z1518,Z4163,Z1518,Z1518⟩,(R u125 Z2322 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3372,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3971,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1623,(R u44 Z2448 44)⟩,⟨⟨Z538,Z3579,Z538,Z538⟩,⟨Z1212,Z4035,Z1212,Z1212⟩,Z1863,Z2657⟩,⟨⟨(R u71 Z714 71),Z3767,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,Z4099,Z1395,Z1395⟩,(R u57 Z2074 57),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3923,Z928,Z928⟩,Z1538,Z2346⟩,⟨⟨(R u1 Z383 1),Z3415,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),Z3987,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1644 1),(R u57 Z2493 57)⟩,⟨⟨Z590,Z3619,Z590,Z590⟩,⟨(R Z1293 u58 58),(R Z4051 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1914 6),Z2682⟩,⟨⟨Z755,Z3816,Z755,Z755⟩,⟨Z1416,Z4115,Z1416,Z1416⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2840⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3300,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z962,Z3939,Z962,Z962⟩,Z1563,Z2372⟩,⟨⟨Z450,Z3483,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4003,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1715,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3680,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1346 u59 59),(R Z4067 u107 107),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1968 7),Z2712⟩,⟨⟨(R u1 Z798 1),Z3854,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1451 u61 61),(R Z4131 u107 107),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2228 44),(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3319,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,(R Z3955 u100 100),Z998,Z998⟩,Z1587,Z2399⟩,⟨⟨Z481,Z3521,Z481,Z481⟩,⟨Z1176,Z4019,Z1176,Z1176⟩,Z1752,Z2639⟩,⟨⟨(R u70 Z676 70),Z3730,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1379,Z4083,Z1379,Z1379⟩,Z2005,(R u54 Z2765 54)⟩,⟨⟨Z856,Z3879,Z856,Z856⟩,⟨Z1492,Z4147,Z1492,Z1492⟩,(R u44 Z2245 44),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z870,Z3884,Z870,Z870⟩,⟨Z1500,Z4152,Z1500,Z1500⟩,Z2283⟩,⟨⟨(R u7 Z297 7),Z3327,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,(R Z3960 u107 107),Z1003,Z1003⟩,(R Z1611 u64 64),Z2412⟩,⟨⟨Z496,Z3550,Z496,Z496⟩,⟨Z1187,Z4024,Z1187,Z1187⟩,Z1784,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3739,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1384,Z4088,Z1384,Z1384⟩,Z2028,(R u54 Z2771 54)⟩⟩,⟨⟨⟨Z35,Z3158,Z35,Z35⟩,⟨Z902,Z3912,Z902,Z902⟩,Z1525,Z2333⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3380,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3976,Z1057,Z1057⟩,Z1629,Z2471⟩,⟨⟨Z554,Z3593,Z554,Z554⟩,⟨(R u57 Z1225 57),Z4040,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,Z2662⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1405,(R Z4104 u100 100),Z1405,Z1405⟩,(R u57 Z2083 57),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 Z3241 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3928,Z937,Z937⟩,Z1544,Z2357⟩,⟨⟨(R u65 Z399 65),Z3434,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,(R Z3992 u100 100),Z1110,Z1110⟩,(R u1 Z1659 1),(R u57 Z2503 57)⟩,⟨⟨Z607,Z3635,Z607,Z607⟩,⟨Z1312,Z4056,Z1312,Z1312⟩,(R u54 (R u6 Z1925 6) 54),(R Z2696 u100 100)⟩,⟨⟨Z771,Z3826,Z771,Z771⟩,⟨Z1421,Z4120,Z1421,Z1421⟩,(R u44 Z2171 44),Z2850⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3305,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z974,Z3944,Z974,Z974⟩,Z1569,Z2381⟩,⟨⟨Z459,Z3500,Z459,Z459⟩,⟨(R u71 Z1150 71),Z4008,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1727,Z2601⟩,⟨⟨(R u6 Z650 6),Z3701,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1356,Z4072,Z1356,Z1356⟩,Z1979,(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u1 Z811 1),Z3862,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1475 u89 89),Z4136,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u44 Z2233 44),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3104 u108 108) u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3897,Z878,Z878⟩,⟨Z1510,Z4156,Z1510,Z1510⟩,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3335,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3964,Z1019,Z1019⟩,Z1615,(R Z2433 u107 107)⟩,⟨⟨Z512,Z3568,Z512,Z512⟩,⟨Z1196,Z4028,Z1196,Z1196⟩,Z1803,Z2650⟩,⟨⟨(R u7 Z697 7),Z3749,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1388,(R Z4092 u107 107),Z1388,Z1388⟩,Z2051,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z3194 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,(R Z3916 u100 100),Z911,Z911⟩,Z1530,Z2337⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3386,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3980,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1634,(R Z2482 u108 108)⟩,⟨⟨(R Z575 u108 108),Z3608,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1232 57),Z4044,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1884,Z2666⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1409,(R Z4108 u100 100),Z1409,Z1409⟩,(R u44 Z2121 44),Z2833⟩⟩,⟨⟨⟨Z188,(R Z3262 u123 123),Z188,Z188⟩,⟨Z947,Z3932,Z947,Z947⟩,Z1549,Z2361⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,⟨(R u7 Z1120 7),(R Z3996 u107 107),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨Z619,Z3653,Z619,Z619⟩,⟨(R (R Z1320 u89 89) u122 122),Z4060,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1946 70),Z2700⟩,⟨⟨Z781,Z3830,Z781,Z781⟩,⟨Z1426,(R Z4124 u107 107),Z1426,Z1426⟩,Z2183,Z2858⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3309,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z3948,Z979,Z979⟩,Z1573,Z2388⟩,⟨⟨Z468,Z3509,Z468,Z468⟩,⟨(R u71 Z1156 71),Z4012,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1743 u100 100),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3718,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4076,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1994 71),(R u54 Z2757 54)⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1484,Z4140,Z1484,Z1484⟩,(R u44 Z2237 44),(R Z2907 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3904,Z886,Z886⟩,⟨Z1514,Z4160,Z1514,Z1514⟩,(R u125 Z2305 125)⟩,⟨⟨(R u71 Z311 71),Z3351,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3968,Z1032,Z1032⟩,Z1619,Z2439⟩,⟨⟨Z528,Z3574,Z528,Z528⟩,⟨Z1204,Z4032,Z1204,Z1204⟩,Z1822,Z2654⟩,⟨⟨(R u7 Z704 7),Z3762,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1392,Z4096,Z1392,Z1392⟩,(R u57 Z2067 57),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3231,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,(R Z3920 u107 107),Z921,Z921⟩,Z1534,Z2342⟩,⟨⟨(R u1 Z376 1),Z3408,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3984,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1638,(R Z2486 u108 108)⟩,⟨⟨(R Z579 u108 108),Z3615,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1277,Z4048,Z1277,Z1277⟩,(R Z1902 u69 69),Z2677⟩,⟨⟨Z745,Z3792,Z745,Z745⟩,⟨Z1413,(R Z4112 u100 100),Z1413,Z1413⟩,(R u44 Z2130 44),Z2837⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3297,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3936,Z952,Z952⟩,Z1555,Z2368⟩,⟨⟨Z440,Z3470,Z440,Z440⟩,⟨(R u7 Z1127 7),Z4000,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1701,Z2583⟩,⟨⟨Z633,Z3661,Z633,Z633⟩,⟨Z1339,Z4064,Z1339,Z1339⟩,(R u7 Z1962 7),(R u54 Z2706 54)⟩,⟨⟨Z789,Z3837,Z789,Z789⟩,⟨Z1431,(R Z4128 u107 107),Z1431,Z1431⟩,(R u44 Z2225 44),(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3314,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3952,Z986,Z986⟩,Z1583,Z2395⟩,⟨⟨Z477,Z3515,Z477,Z477⟩,⟨Z1170,Z4016,Z1170,Z1170⟩,Z1747,Z2626⟩,⟨⟨(R u70 Z670 70),Z3725,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1376,(R Z4080 u107 107),Z1376,Z1376⟩,(R u71 Z2002 71),(R u54 Z2761 54)⟩,⟨⟨Z849,Z3876,Z849,Z849⟩,⟨Z1488,Z4144,Z1488,Z1488⟩,(R u44 Z2241 44),(R Z2911 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3908,Z895,Z895⟩,⟨Z1519,Z4164,Z1519,Z1519⟩,(R Z2324 u105 105)⟩,⟨⟨Z315,Z3373,Z315,Z315⟩,⟨(R Z1053 u69 69),Z3972,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1625,(R Z2459 u64 64)⟩,⟨⟨(R u44 Z540 44),Z3582,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1213,(R Z4036 u100 100),Z1213,Z1213⟩,Z1866,Z2658⟩,⟨⟨(R u71 Z717 71),Z3769,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1400,Z4100,Z1400,Z1400⟩,(R u57 Z2076 57),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3235 u61 61) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3924,Z929,Z929⟩,Z1539,Z2348⟩,⟨⟨(R u1 Z385 1),Z3417,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z3988,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),(R u57 Z2496 57)⟩,⟨⟨Z596,Z3620,Z596,Z596⟩,⟨(R Z1294 u58 58),Z4052,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u54 (R u6 Z1915 6) 54),Z2684⟩,⟨⟨Z758,Z3817,Z758,Z758⟩,⟨Z1417,Z4116,Z1417,Z1417⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2841⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3301,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z964,Z3940,Z964,Z964⟩,Z1564,Z2374⟩,⟨⟨Z451,Z3488,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4004,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1716,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3684,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1347 u59 59),Z4068,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1974 7),Z2713⟩,⟨⟨(R u1 Z802 1),Z3858,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1452 u61 61),Z4132,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u44 Z2229 44),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3320,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z999,(R Z3956 u100 100),Z999,Z999⟩,Z1592,Z2401⟩,⟨⟨Z484,Z3522,Z484,Z484⟩,⟨Z1178,(R Z4020 u100 100),Z1178,Z1178⟩,Z1754,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3732,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1380,Z4084,Z1380,Z1380⟩,Z2011,(R u54 Z2766 54)⟩,⟨⟨Z858,Z3880,Z858,Z858⟩,⟨Z1493,Z4148,Z1493,Z1493⟩,(R u44 Z2247 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3100 u122 122) u123 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z3886,Z873,Z873⟩,⟨Z1505,Z4153,Z1505,Z1505⟩,Z2285⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3961,Z1004,Z1004⟩,(R Z1612 u64 64),Z2416⟩,⟨⟨Z501,Z3563,Z501,Z501⟩,⟨Z1189,Z4025,Z1189,Z1189⟩,(R (R Z1794 u100 100) u107 107),Z2647⟩,⟨⟨(R u7 Z691 7),Z3741,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1385,Z4089,Z1385,Z1385⟩,Z2033,(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u54 Z3178 54),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3913,Z903,Z903⟩,Z1526,Z2334⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3382,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z3977,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1630,Z2475⟩,⟨⟨Z555,Z3595,Z555,Z555⟩,⟨(R u57 Z1226 57),Z4041,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2663⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1406,(R Z4105 u100 100),Z1406,Z1406⟩,Z2086,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3247,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3929,Z939,Z939⟩,Z1545,Z2358⟩,⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z3993,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1661,(R u57 Z2505 57)⟩,⟨⟨Z610,Z3645,Z610,Z610⟩,⟨(R (R Z1317 u89 89) u122 122),Z4057,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1938 70),(R Z2697 u100 100)⟩,⟨⟨Z772,Z3827,Z772,Z772⟩,⟨Z1422,Z4121,Z1422,Z1422⟩,(R u44 Z2175 44),Z2853⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3306,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z975,Z3945,Z975,Z975⟩,Z1570,Z2382⟩,⟨⟨Z460,Z3501,Z460,Z460⟩,⟨(R u71 Z1152 71),Z4009,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,Z2607⟩,⟨⟨(R u6 Z651 6),Z3708,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1365,Z4073,Z1365,Z1365⟩,(R u71 Z1988 71),(R u54 Z2754 54)⟩,⟨⟨Z814,Z3863,Z814,Z814⟩,⟨Z1481,Z4137,Z1481,Z1481⟩,(R u44 Z2234 44),Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3132 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3900,Z880,Z880⟩,⟨Z1511,Z4157,Z1511,Z1511⟩,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3337,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3965,Z1022,Z1022⟩,Z1616,(R Z2434 u107 107)⟩,⟨⟨(R Z522 u107 107),Z3569,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1198,Z4029,Z1198,Z1198⟩,(R u44 Z1804 44),Z2651⟩,⟨⟨(R u7 Z700 7),Z3752,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1389,Z4093,Z1389,Z1389⟩,(R Z2059 u100 100),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3200,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3917,Z913,Z913⟩,Z1531,Z2339⟩,⟨⟨Z368,Z3388,Z368,Z368⟩,⟨(R u6 Z1069 6),Z3981,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,(R Z2483 u108 108)⟩,⟨⟨(R Z576 u108 108),Z3610,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1234 57),Z4045,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,Z2667⟩,⟨⟨Z735,Z3787,Z735,Z735⟩,⟨Z1410,(R Z4109 u100 100),Z1410,Z1410⟩,Z2124,Z2834⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3291,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z949,Z3933,Z949,Z949⟩,Z1550,Z2362⟩,⟨⟨Z431,Z3456,Z431,Z431⟩,⟨(R u7 Z1122 7),Z3997,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1687 u105 105) u113 113),(R u54 Z2542 54)⟩,⟨⟨(R Z627 u69 69),Z3654,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z4061,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1949 70),(R u54 Z2701 54)⟩,⟨⟨Z784,Z3832,Z784,Z784⟩,⟨Z1427,(R Z4125 u107 107),Z1427,Z1427⟩,Z2188,Z2859⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3310,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3949,Z980,Z980⟩,Z1578,Z2390⟩,⟨⟨Z469,Z3510,Z469,Z469⟩,⟨Z1158,Z4013,Z1158,Z1158⟩,Z1744,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3719,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),Z4077,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1997 71),(R u54 Z2758 54)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3873,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1485,Z4141,Z1485,Z1485⟩,(R u44 Z2238 44),(R Z2908 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 (R u121 Z3142 121) 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3905,Z889,Z889⟩,⟨Z1516,Z4161,Z1516,Z1516⟩,(R u125 Z2316 125)⟩,⟨⟨(R u71 Z312 71),Z3352,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z3969,Z1037,Z1037⟩,Z1620,(R u44 Z2440 44)⟩,⟨⟨(R u44 Z531 44),Z3575,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1207,Z4033,Z1207,Z1207⟩,Z1857,Z2655⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1393,Z4097,Z1393,Z1393⟩,(R u57 Z2070 57),Z2813⟩⟩,⟨⟨⟨Z88,(R (R (R Z3232 u59 59) u61 61) u64 64),Z88,Z88⟩,⟨Z924,Z3921,Z924,Z924⟩,Z1535,Z2343⟩,⟨⟨(R u1 Z377 1),Z3412,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1086 70),Z3985,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1639,(R Z2487 u108 108)⟩,⟨⟨Z580,Z3616,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4049,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1903 u69 69),Z2678⟩,⟨⟨Z749,Z3805,Z749,Z749⟩,⟨Z1414,(R Z4113 u107 107),Z1414,Z1414⟩,(R Z2142 u58 58),Z2838⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3298,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z953,Z3937,Z953,Z953⟩,Z1561,Z2369⟩,⟨⟨Z442,Z3472,Z442,Z442⟩,⟨(R u7 Z1129 7),Z4001,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1707,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3663,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1344 u59 59),(R Z4065 u100 100),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1965 7),(R u54 Z2707 54)⟩,⟨⟨Z792,Z3839,Z792,Z792⟩,⟨Z1442,(R Z4129 u107 107),Z1442,Z1442⟩,(R u44 Z2226 44),Z2865⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3317,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,Z3953,Z990,Z990⟩,Z1584,Z2396⟩,⟨⟨Z478,Z3517,Z478,Z478⟩,⟨Z1172,Z4017,Z1172,Z1172⟩,Z1749,Z2627⟩,⟨⟨(R u70 Z673 70),Z3726,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1377,Z4081,Z1377,Z1377⟩,(R u71 Z2003 71),(R u54 Z2762 54)⟩,⟨⟨Z850,Z3877,Z850,Z850⟩,⟨Z1490,Z4145,Z1490,Z1490⟩,(R u44 Z2242 44),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3909,Z897,Z897⟩,⟨Z1520,Z4165,Z1520,Z1520⟩,Z2329⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3375,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z3973,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1626,Z2463⟩,⟨⟨(R u44 Z542 44),Z3585,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1214,Z4037,Z1214,Z1214⟩,Z1869,Z2659⟩,⟨⟨(R u71 Z720 71),Z3771,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1402,Z4101,Z1402,Z1402⟩,(R u57 Z2078 57),Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3925,Z931,Z931⟩,Z1540,Z2351⟩,⟨⟨(R u1 Z386 1),Z3424,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z3989,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1650 1),(R u57 Z2497 57)⟩,⟨⟨Z599,Z3623,Z599,Z599⟩,⟨(R Z1295 u58 58),(R Z4053 u107 107),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),Z2686⟩,⟨⟨Z760,Z3823,Z760,Z760⟩,⟨Z1418,Z4117,Z1418,Z1418⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3302,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z966,Z3941,Z966,Z966⟩,Z1565,Z2377⟩,⟨⟨Z453,Z3491,Z453,Z453⟩,⟨(R u71 Z1144 71),Z4005,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1718,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3689,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1348 u59 59),Z4069,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1976 7),Z2719⟩,⟨⟨(R u1 Z804 1),Z3859,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1453 u61 61),Z4133,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2230 44),Z2891⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3321,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,Z3957,Z1000,Z1000⟩,Z1608,Z2404⟩,⟨⟨Z490,Z3524,Z490,Z490⟩,⟨Z1181,Z4021,Z1181,Z1181⟩,Z1760,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3733,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1381,Z4085,Z1381,Z1381⟩,Z2017,(R u54 Z2767 54)⟩,⟨⟨Z860,Z3881,Z860,Z860⟩,⟨Z1494,Z4149,Z1494,Z1494⟩,(R u44 Z2249 44),Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
