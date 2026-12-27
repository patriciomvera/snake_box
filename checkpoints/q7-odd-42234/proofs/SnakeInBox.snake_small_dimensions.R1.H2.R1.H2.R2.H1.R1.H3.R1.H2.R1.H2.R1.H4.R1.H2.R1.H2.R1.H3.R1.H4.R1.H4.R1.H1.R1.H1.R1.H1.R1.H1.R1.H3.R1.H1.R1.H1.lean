import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2440934 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192074449) (lf 286739) (lf 286739)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (lf 5033730115) (lf 68725718605909)) (node (node (lf 47830433718291) (lf 8389500989) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405331) (lf 131955757547606) (lf 3691405331) (lf 3691405331)) (lf 113813212455107) (lf 123709890961617)) (node (node (lf 1946378261) (lf 3178785) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 131955422773452) (lf 128108608413863)) (node (node (lf 11208532131) (lf 3359067) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 53332287348821) (lf 59930565189709))) (node (node (node (lf 13825851550) (lf 811059) (lf 13825851550) (lf 13825851550)) (node (lf 11611234469) (lf 1474612) (lf 11611234469) (lf 11611234469)) (lf 5704818755) (lf 139103053766869)) (node (node (lf 118208171532435) (lf 8389533793) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464596172608782356) (lf 126459138850916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755211) (lf 6913024067)) (node (node (lf 2214846487) (lf 3211569) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 14698602707) (lf 8121032807)) (node (node (lf 6778429477) (lf 3408231) (lf 6778429477) (lf 6778429477)) (lf 9298023808194401632412) (lf 6510288921) (lf 130307900350637))) (node (node (node (lf 12013756563) (lf 16712130743) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 117660227125306) (lf 7449600047) (lf 7449600047)) (lf 125358554316997) (lf 53332690034767)) (node (node (lf 101715631349911) (lf 3449251) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638307581975) (lf 138554572243056) (lf 34638307581975) (lf 34638307581975)) (lf 15906480325) (lf 59930162274341)) (node (node (lf 12819095703) (lf 3391803) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 121510330785941) (lf 136905372803301)) (node (node (lf 6912598055) (lf 3391859) (lf 6912598055) (lf 6912598055)) (lf 105015911309487) (lf 1117015867454570648) (lf 1957999))) (node (node (node (lf 117108257235091) (lf 2056315) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583834161) (lf 1572928) (lf 7583834161) (lf 7583834161)) (lf 126458200121538) (lf 1004422578034032798)) (node (node (lf 10404368998033204142098) (lf 3326223) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653869361651925142) (lf 14966972615) (lf 1062977070778040484)) (node (node (lf 123708011454623) (lf 3244363) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026797) (lf 119311441748119) (lf 131407546245291)) (node (node (lf 10920940892388130586632) (lf 3416479) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 106115691421857) (lf 122610245066955) (lf 131407411994799)))) (node (node (node (node (lf 1597603) (lf 132507057856689) (lf 1597603) (lf 1597603)) (node (lf 1053944579064430763) (lf 102266661453876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97322144410151951708749891) (lf 68725987057749)) (node (node (lf 30238650327059) (lf 139105067180253) (lf 30238650327059) (lf 30238650327059)) (node (lf 12550840499) (lf 126458467762266) (lf 12550840499) (lf 12550840499)) (lf 129206375243971) (lf 1013431976714764496)) (node (node (lf 10805813403) (lf 3375401) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 6107603027) (lf 8781695141208057757862)) (node (node (lf 11476983971) (lf 3277151) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 6510288983) (lf 68727060930661))) (node (node (node (lf 1812127763) (lf 2023651) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 117659958689846) (lf 12685025453) (lf 12685025453)) (lf 5704884293) (lf 123709890928845)) (node (node (lf 963857191877664914) (lf 8121098305) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 103915996995733) (lf 138553766936676) (lf 103915996995733) (lf 103915996995733)) (lf 7315529805) (lf 15504023779)) (node (node (lf 6375596059) (lf 3391797) (lf 6375596059) (lf 6375596059)) (lf 1116998273120780440) (lf 14698569875) (lf 7584161893)) (node (node (lf 125906229436579) (lf 3539303) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244535) (lf 136903762043093) (lf 132507057823949))) (node (node (node (lf 29138736029715) (lf 1117028512710705334) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 5839118407) (lf 12913153249393756454942)) (node (node (lf 119307817394325) (lf 3383707) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437260579666835849238) (lf 2064508) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449747535) (lf 13134568224772871192612)) (node (node (lf 1318945) (lf 3309887) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 121510330671253) (lf 136355549880550)) (node (node (lf 100617059360931) (lf 3252619) (lf 100617059360931) (lf 100617059360931)) (lf 864796144299262110) (lf 104576584825608357357961290) (lf 62129856897103))) (node (node (node (lf 99516339658901) (lf 8255266907) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 125358553464916) (lf 132504104607919) (lf 132504104607919)) (lf 5436399625) (lf 6510338081)) (node (node (lf 102814874558611) (lf 3162391) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 1712209) (lf 1892455)) (node (node (lf 123708011454617) (lf 3375445) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504349) (lf 119311441649815) (lf 9224444023324234498250)) (node (node (lf 58827831877675) (lf 98966247473176) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 120410684874907) (lf 1080995317645164718)))) (node (node (node (node (lf 1417373) (lf 1085498367919587504) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 119858847760436) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 68725718556701)) (node (node (lf 10256632915856673923090) (lf 139105000063196) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12282388643) (lf 1785946) (lf 12282388643) (lf 12282388643)) (lf 129207314800843) (lf 1013431976446263456)) (node (node (lf 10805813397) (lf 3506473) (lf 10805813397) (lf 10805813397)) (lf 106115288719541) (lf 5839151171) (lf 1908841)) (node (node (lf 15235113123) (lf 3514795) (lf 15235113123) (lf 15235113123)) (lf 139101174472885) (lf 66526426882073) (lf 68726792429613))) (node (node (node (lf 82814444134824463330082835) (lf 2056403) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 126456051843126) (lf 15906349229) (lf 15906349229)) (lf 117111747289283) (lf 139103322218653)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 136354877866086) (lf 103915996881045) (lf 103915996881045)) (lf 14027432139) (lf 15772475619)) (node (node (lf 86441664369572614550798358) (lf 3522869) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550665770) (lf 46734814781461) (lf 860261)) (node (node (lf 125356406513826) (lf 3309933) (lf 125356406513826) (lf 125356406513826)) (lf 34638576148511) (lf 136903762043033) (lf 139104127590605))) (node (node (node (lf 29139004497941) (lf 136905775456441) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 56630687948871) (lf 123710025195679)) (node (node (lf 972878684850667668) (lf 3260685) (lf 972878684850667668) (lf 972878684850667668)) (lf 135802505339063) (lf 7449862223) (lf 128108474425509)) (node (node (lf 53328528777241) (lf 3547567) (lf 53328528777241) (lf 53328528777241)) (lf 7010609527555859234970) (lf 990909030104334484) (lf 58830516477995)) (node (node (lf 100067236438178) (lf 3449251) (lf 100067236438178) (lf 100067236438178)) (lf 35738356260913) (lf 104576584825607806998102042) (lf 13503521126143666798638))) (node (node (node (lf 810733705035423890) (lf 16980599003) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 131954281685166) (lf 136353669906516) (lf 131954281685166) (lf 131954281685166)) (lf 12101532535097922191368) (lf 6510223393)) (node (node (lf 120407194820755) (lf 3408153) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136309) (lf 7583965261) (lf 13208337187768711561254)) (node (node (lf 1335331) (lf 3490133) (lf 1335331) (lf 1335331)) (lf 35738221977629) (lf 122609976533143) (lf 9224435015574619766954)) (node (node (lf 96218878664867) (lf 116558433779736) (lf 96218878664867) (lf 96218878664867)) (lf 7121298999747529801888) (lf 9224371956933029609626) (lf 7584210993)))) (node (node (node (node (lf 148439304618014) (lf 1085497268139327664) (lf 148439304618014) (lf 148439304618014)) (node (lf 7315234853) (lf 128654940913716) (lf 7315234853) (lf 7315234853)) (lf 14161633475) (lf 123709890977997)) (node (node (lf 100615985504407) (lf 139104060407996) (lf 100615985504407) (lf 100615985504407)) (node (lf 6863008549520194945170) (lf 131956428636256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1053962173398221003) (lf 7181475939)) (node (node (lf 14832345237) (lf 3309867) (lf 14832345237) (lf 14832345237)) (lf 136902151184567) (lf 14430150867) (lf 7047274597)) (node (node (lf 6778298403) (lf 3457381) (lf 6778298403) (lf 6778298403)) (lf 139100905971869) (lf 8120901717) (lf 132507057873101))) (node (node (node (lf 14161191059) (lf 1728691) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 138550679928886) (lf 7449485359) (lf 7449485359)) (lf 116561924366530) (lf 9298154428528259072156)) (node (node (lf 84628054252200188107210760) (lf 3260675) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846776247694688404) (lf 136355146301546) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432133) (lf 15772442787)) (node (node (lf 14966595743) (lf 3473719) (lf 14966595743) (lf 14966595743)) (lf 94905178124557991190806554) (lf 12544182333624451366932) (lf 991337)) (node (node (lf 3154436131) (lf 3342703) (lf 3154436131) (lf 3154436131)) (lf 106115691405487) (lf 136904298930329) (lf 8855504637150434525356))) (node (node (node (lf 10182981046451145187346) (lf 136905708339384) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 122610245099679)) (node (node (lf 50031738724379) (lf 3211535) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 16040730831) (lf 130307766132901)) (node (node (lf 10625756967207516225564) (lf 3408201) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9224218816401005428890) (lf 12617996333166656897046) (lf 109412288176133265261412394)) (node (node (lf 1035927981531652258) (lf 3187075) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 4362575905) (lf 121510733439179) (lf 132507192090799))) (node (node (node (lf 954862087519273109) (lf 16846119099) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3557187619) (lf 123159664394326) (lf 3557187619) (lf 3557187619)) (lf 58829979623499) (lf 123710025212065)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825655833) (lf 132505178595533) (lf 135805726957799)) (node (node (lf 3422871587) (lf 3424599) (lf 3422871587) (lf 3422871587)) (lf 95509714830349899919622172) (lf 9076770979996205891734) (lf 68727060930667)) (node (node (lf 129204227498147) (lf 125354526933016) (lf 129204227498147) (lf 129204227498147)) (lf 869299194036617376) (lf 53332555817045) (lf 111225344864161882050265136))))) (node (node (node (node (node (lf 141841429446674) (lf 132507192074417) (lf 141841429446674) (lf 141841429446674)) (node (lf 129205167022243) (lf 138548666662936) (lf 129205167022243) (lf 129205167022243)) (lf 5570601027) (lf 51133398294557)) (node (node (lf 30238650343447) (lf 8389369917) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (lf 120410416455883) (lf 123709890961569)) (node (node (lf 2214830101) (lf 3211553) (lf 2214830101) (lf 2214830101)) (lf 66524816023605) (lf 131956429430988) (lf 131407143297191)) (node (node (lf 11476967587) (lf 3391835) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 5973401685) (lf 59930565189677))) (node (node (node (lf 1543675923) (lf 679987) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 102266795671606) (lf 12684992683) (lf 12684992683)) (lf 6778560579) (lf 121510733455517)) (node (node (lf 118209782145171) (lf 8389533761) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497035) (lf 6913024035)) (node (node (lf 4228128799) (lf 3244337) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 14430134467) (lf 8121032807)) (node (node (lf 55528894341157) (lf 3424615) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 66526963769369) (lf 139104127639757))) (node (node (node (lf 14161240211) (lf 16577781975) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 53332690034719)) (node (node (lf 119307817394327) (lf 3482023) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437260579666835947558) (lf 1966192) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906611405) (lf 13134568226422340206660)) (node (node (lf 14966579351) (lf 3440955) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 121510599237829) (lf 1117024664621465828)) (node (node (lf 6912663591) (lf 3473779) (lf 6912663591) (lf 6912663591)) (lf 105015911309471) (lf 1117015867454554264) (lf 62129856929895))) (node (node (node (lf 99516339626131) (lf 8389615723) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678124) (lf 117661971955796) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 126458200178887) (lf 1843297)) (node (node (lf 87421711769747) (lf 3391763) (lf 87421711769747) (lf 87421711769747)) (lf 9076626847213796245654) (lf 16040714439) (lf 1044961022799544484)) (node (node (lf 106113677893785) (lf 3178833) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 122610110881991) (lf 130307900137643)) (node (node (lf 10920940896786177097736) (lf 3441021) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 106115691389105) (lf 122610245066907) (lf 1080995317913796814)))) (node (node (node (node (lf 13020446866) (lf 132507057660081) (lf 13020446866) (lf 13020446866)) (node (lf 1053944579064422562) (lf 105565196386356) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 53332555767837)) (node (node (lf 47830836371475) (lf 139105067180221) (lf 47830836371475) (lf 47830836371475)) (node (lf 12148170915) (lf 128657491050586) (lf 12148170915) (lf 12148170915)) (lf 129207314784459) (lf 8302034753247350751392)) (node (node (lf 10537361557) (lf 3408169) (lf 10537361557) (lf 10537361557)) (lf 4362543129) (lf 5704933443) (lf 9076843046387410583718)) (node (node (lf 12013854883) (lf 3318163) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 53332287348761) (lf 62129722662989))) (node (node (node (lf 3422740499) (lf 2023635) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 119858981978166) (lf 15906250925) (lf 15906250925)) (lf 6778626117) (lf 139103322218709)) (node (node (lf 963870386017198226) (lf 8120967233) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 103916265447589) (lf 1867876) (lf 103916265447589) (lf 103916265447589)) (lf 6241755205) (lf 15772459235)) (node (node (lf 4228112407) (lf 3424565) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 8043744303020015894674) (lf 7584161893)) (node (node (lf 125906229502117) (lf 3359083) (lf 125906229502117) (lf 125906229502117)) (lf 35738356244527) (lf 119311441764505) (lf 132507057823917))) (node (node (node (lf 46730922074131) (lf 2039929) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 6912860231) (lf 12913153249393488019486)) (node (node (lf 119309428007061) (lf 3178765) (lf 119309428007061) (lf 119309428007061)) (lf 101717107957927) (lf 6375989323) (lf 13134568226422339960868)) (node (node (lf 35736342749209) (lf 3350935) (lf 35736342749209) (lf 35736342749209)) (lf 138001528610987) (lf 990910679573217476) (lf 136355549880548)) (node (node (lf 127005338427555) (lf 3375481) (lf 127005338427555) (lf 127005338427555)) (lf 864796144030826654) (lf 104576584825608357357961242) (lf 62129856897071))) (node (node (node (lf 117108525703317) (lf 8255266875) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 126458065109076) (lf 132504104607917) (lf 132504104607917)) (lf 5973270537) (lf 6510321745)) (node (node (lf 120407060603027) (lf 3211543) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558581) (lf 6510223439) (lf 61029808136231)) (node (node (lf 864779649745649816) (lf 3391829) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570860085) (lf 122609976631495) (lf 9224444023324234498218)) (node (node (lf 58827831894059) (lf 100065759117336) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171361) (lf 9224371956933029675210) (lf 1076488969238724782)))) (node (node (node (node (lf 1679517) (lf 8892402629997261095088) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 123157382692916) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 105180088500219139439820828)) (node (node (lf 87421443301523) (lf 139105000063164) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282388627) (lf 125359358771296) (lf 12282388627) (lf 12282388627)) (lf 129207314768067) (lf 1013430876934635680)) (node (node (lf 12684894365) (lf 3522857) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 5839151123) (lf 62129454243941)) (node (node (lf 8338730055520019054755) (lf 3375461) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472877) (lf 6510288981) (lf 110016382146554406048989228))) (node (node (node (lf 10134659219) (lf 2056371) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 128655075131446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 139103053717709)) (node (node (lf 13745439023113) (lf 3195139) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777897163571364) (lf 138553901154406) (lf 846777897163571364) (lf 846777897163571364)) (lf 13758980293) (lf 15504007363)) (node (node (lf 10805829787) (lf 3359031) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665754) (lf 48933972254741) (lf 8121098345)) (node (node (lf 1026919682631049378) (lf 3342701) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11732417495893935505438) (lf 136904298930389) (lf 139104127590573))) (node (node (node (lf 46731190542357) (lf 136905775325369) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 1523770) (lf 16040452263) (lf 16040452263)) (lf 12027736550504854511682) (lf 123710025162959)) (node (node (lf 972878685320454294) (lf 3293453) (lf 972878685320454294) (lf 972878685320454294)) (lf 101717107859607) (lf 14027448523) (lf 130307497681093)) (node (node (lf 53330676293657) (lf 3490115) (lf 53330676293657) (lf 53330676293657)) (lf 9224227824150620029098) (lf 990910679573102740) (lf 109412288176133265261609034)) (node (node (lf 126455515504802) (lf 3473785) (lf 126455515504802) (lf 126455515504802)) (lf 35738356162593) (lf 122610379350219) (lf 13503521126143398363182))) (node (node (node (lf 954848893111279762) (lf 16980598971) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (lf 12101532535098593296392) (lf 106389051217826615441096736)) (node (node (lf 120409073901723) (lf 3473689) (lf 120409073901723) (lf 120409073901723)) (lf 4362543159) (lf 7584096337) (lf 13208364209916567142438)) (node (node (lf 2617548835) (lf 3539285) (lf 2617548835) (lf 2617548835)) (lf 68723839311925) (lf 9076798002144061571270) (lf 9224444022773874507946)) (node (node (lf 102816082665643) (lf 117657945423896) (lf 102816082665643) (lf 102816082665643)) (lf 869299194305118384) (lf 9224362949183415074970) (lf 7584194641)))) (node (node (node (node (lf 1433759) (lf 1007715) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 131953475846196) (lf 7315365933) (lf 7315365933)) (lf 15235375299) (lf 139103322218715)) (node (node (lf 118208171548823) (lf 8389599345) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 136354475212896) (lf 1482805) (lf 1482805)) (lf 1053962173263995074) (lf 6778806339)) (node (node (lf 14832607389) (lf 3457325) (lf 14832607389) (lf 14832607389)) (lf 136901614297241) (lf 14698586323) (lf 66528037642343)) (node (node (lf 55528894275619) (lf 3506533) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 5973385241) (lf 132507057873069))) (node (node (node (lf 10403111059) (lf 1126035161941164210) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 1490998) (lf 4228243499) (lf 4228243499)) (lf 125358017388738) (lf 9298167940976408625308)) (node (node (lf 84628054252200188107194376) (lf 3293443) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846777897163456660) (lf 138554169589866) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832771277) (lf 8634112179769926238370)) (node (node (lf 10671579287) (lf 3506487) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 12544200348022960848916) (lf 132506789404901)) (node (node (lf 3691307043) (lf 3441009) (lf 3691307043) (lf 3691307043)) (lf 106115691405471) (lf 1117015867454570708) (lf 9298240007368015970476))) (node (node (node (lf 10182981059645553156114) (lf 136905708208312) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7583703087) (lf 128655746220096) (lf 7583703087) (lf 7583703087)) (lf 127008023109831) (lf 1008928926708973774)) (node (node (lf 50031738740763) (lf 3244303) (lf 50031738740763) (lf 50031738740763)) (lf 135802505322663) (lf 13893198023) (lf 128108474179749)) (node (node (lf 106113677910173) (lf 3457353) (lf 106113677910173) (lf 106113677910173)) (lf 9224227823600260169882) (lf 12617969311018801217558) (lf 109412288167125515646877738)) (node (node (lf 3825524745) (lf 3219847) (lf 3825524745) (lf 3825524745)) (lf 96716463925156082222497824) (lf 121510733439131) (lf 132507192058063))) (node (node (node (lf 1237015) (lf 1135045110511911098) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 125358687682646) (lf 3557187603) (lf 3557187603)) (lf 58829979639883) (lf 123710025179345)) (node (node (lf 981886983952629915) (lf 3244315) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120639543) (lf 132506252353743) (lf 131407277777095)) (node (node (lf 3422904355) (lf 3473751) (lf 3422904355) (lf 3422904355)) (lf 106115557187765) (lf 9076798002144061472918) (lf 62129722712141)) (node (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (lf 869298094524989600) (lf 53332555817037) (lf 132507192107241))))) (node (node (node (node (node (lf 1335443) (lf 132507191877809) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 1245208) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 47830836387863) (lf 68726792364093) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (lf 129206509478091) (lf 123709890896033)) (node (node (lf 4093878293) (lf 3277089) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 1728595) (lf 9076870068535266394310)) (node (node (lf 12013838499) (lf 3277149) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 66526426882133) (lf 68726792478797))) (node (node (node (lf 1812111379) (lf 1666398938913718322) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 105565330604086) (lf 15906218155) (lf 15906218155)) (lf 46734412128323) (lf 139103053766861)) (node (node (lf 118209782210711) (lf 8389402689) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608667668) (lf 131956697071716) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 7181459523)) (node (node (lf 6375612447) (lf 3309873) (lf 6375612447) (lf 6375612447)) (lf 864792845495992472) (lf 14430134419) (lf 860263)) (node (node (lf 99517413499043) (lf 3457383) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808193998979228) (lf 8120901657) (lf 139104127639725))) (node (node (node (lf 7748434236364146507923) (lf 16577781943) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (lf 5839052867) (lf 52232909938767)) (node (node (lf 119309428007063) (lf 3514795) (lf 119309428007063) (lf 119309428007063)) (node (lf 11437260579666835947542) (lf 138555109113976) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8707854109071898132676) (lf 13134568226422340206628)) (node (node (lf 14966841503) (lf 3178813) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 121510599237781) (lf 131957033582820)) (node (node (lf 56628540137507) (lf 3506547) (lf 56628540137507) (lf 56628540137507)) (lf 864796144299327662) (lf 1794139) (lf 62129856929871))) (node (node (node (lf 117108525670547) (lf 8389615707) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 119860995244116) (lf 106114751783085) (lf 106114751783085)) (lf 4765294601) (lf 53332690051153)) (node (node (lf 102815008792731) (lf 3490067) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651826838) (lf 16040845519) (lf 1062975421309026468)) (node (node (lf 123705863938201) (lf 3211601) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 135804653084887) (lf 131407411765419)) (node (node (lf 10920940896786848202760) (lf 3473789) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 106115691389089) (lf 138003676356811) (lf 1080995317913796782)))) (node (node (node (node (lf 204809) (lf 132506789224625) (lf 204809) (lf 204809)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 68725987057693)) (node (node (lf 47832446984211) (lf 139105067049149) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 131956025983066) (lf 12148170899) (lf 12148170899)) (lf 120410416439491) (lf 1013431976714764448)) (node (node (lf 12684861595) (lf 3424553) (lf 12684861595) (lf 12684861595)) (lf 8120705081) (lf 5704933395) (lf 9076870068535266164902)) (node (node (lf 15235080355) (lf 3342687) (lf 15235080355) (lf 15235080355)) (lf 106115557138605) (lf 8120901719) (lf 62129722662957))) (node (node (node (lf 5570224147) (lf 2023603) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 123157516910646) (lf 12684992677) (lf 12684992677)) (lf 6778691653) (lf 123709890928797)) (node (node (lf 963870386419859607) (lf 7584096321) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 103916265447573) (lf 128658296356966) (lf 103916265447573) (lf 103916265447573)) (lf 7315497029) (lf 15369789635)) (node (node (lf 6375596055) (lf 3473717) (lf 6375596055) (lf 6375596055)) (lf 34638576115755) (lf 1744981) (lf 8121032805)) (node (node (lf 98967590576290) (lf 3391851) (lf 98967590576290) (lf 98967590576290)) (lf 35738356244511) (lf 136904298930391) (lf 139104396091597))) (node (node (node (lf 29139004465171) (lf 1693419987324829752) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (lf 6912925767) (lf 123710025195735)) (node (node (lf 828750302635278484) (lf 3195149) (lf 828750302635278484) (lf 828750302635278484)) (lf 101717107957911) (lf 6375989319) (lf 130307766132963)) (node (node (lf 53328528793625) (lf 3408193) (lf 53328528793625) (lf 53328528793625)) (lf 138001528610971) (lf 990910679573217428) (lf 1925227)) (node (node (lf 127005875298467) (lf 3408249) (lf 127005875298467) (lf 127005875298467)) (lf 860289795624386718) (lf 104576584825608357357895706) (lf 61030076833871))) (node (node (node (lf 117110136316053) (lf 8255135803) (lf 117110136316053) (lf 117110136316053)) (node (lf 105564995961004) (lf 128657088397396) (lf 105564995961004) (lf 105564995961004)) (lf 5973254153) (lf 53332555735073)) (node (node (lf 120409073885339) (lf 3277079) (lf 120409073885339) (lf 120409073885339)) (lf 3825655861) (lf 7583965263) (lf 13208364209916567371846)) (node (node (lf 1008894837821505688) (lf 3424597) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860077) (lf 122609976631447) (lf 8781713157805590528170)) (node (node (lf 58827831861283) (lf 102264782405656) (lf 58827831861283) (lf 58827831861283)) (lf 106115557105825) (lf 8191345281055680184474) (lf 1974385)))) (node (node (node (node (lf 1679533) (lf 1085498367919390896) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 125356405981236) (lf 4094042157) (lf 4094042157)) (lf 14161600707) (lf 105181121531399715726917660)) (node (node (lf 100615582834835) (lf 139104999932092) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824099) (lf 126458870415456) (lf 12550824099) (lf 12550824099)) (lf 981897982156300482) (lf 1859683)) (node (node (lf 14832378013) (lf 3162411) (lf 14832378013) (lf 14832378013)) (lf 136901614297269) (lf 6107586627) (lf 66527500755045)) (node (node (lf 1351717) (lf 3391845) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 66526963769429) (lf 132507057873125))) (node (node (node (lf 10403094675) (lf 1859795) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (lf 125908377182403) (lf 139103053717661)) (node (node (lf 84628054252200188107210772) (lf 3219847) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 846777897163571348) (lf 1884262) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738507) (lf 15504007331)) (node (node (lf 10805829783) (lf 3408183) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550600218) (lf 12544200349672429731908) (lf 8121098345)) (node (node (lf 125356406571173) (lf 3285391) (lf 125356406571173) (lf 125356406571173)) (lf 11732417495893667069982) (lf 123709622493337) (lf 9298240007368016167116))) (node (node (node (lf 46732801155093) (lf 136904835801273) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 116561118134336) (lf 16040583343) (lf 16040583343)) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 972878685320454292) (lf 3326221) (lf 972878685320454292) (lf 972878685320454292)) (lf 135802102669463) (lf 14027448519) (lf 125909316706469)) (node (node (lf 10625612834976808796184) (lf 3162439) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9224227824150620029082) (lf 1761367) (lf 109412288176133265261609002)) (node (node (lf 126456052375714) (lf 3506553) (lf 126456052375714) (lf 126456052375714)) (lf 4362592289) (lf 138003676373211) (lf 132507192090855))) (node (node (node (lf 954862087250813074) (lf 16846250203) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3691421747) (lf 1736788) (lf 3691421747) (lf 3691421747)) (lf 12101532535098593280008) (lf 123710025212121)) (node (node (lf 120409073868947) (lf 3490073) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558553) (lf 12396716473473078771788) (lf 128108608643271)) (node (node (lf 3422855203) (lf 3359063) (lf 3422855203) (lf 3422855203)) (lf 68723570810925) (lf 8191327264458147414166) (lf 1941613)) (node (node (lf 129204361732267) (lf 119856968712216) (lf 129204361732267) (lf 129204361732267)) (lf 869299194305118368) (lf 9224371956382669815962) (lf 7584194609)))) (node (node (node (node (lf 1695903) (lf 1007699) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 136351522422836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8338874188302428700867) (lf 123709890977949)) (node (node (lf 118209782161559) (lf 8389599329) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538661720085) (lf 138553498501216) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173398212802) (lf 6778806307)) (node (node (lf 8117414157133615939732) (lf 3506477) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 14295916739) (lf 7584161895)) (node (node (lf 3557138469) (lf 3539301) (lf 3557138469) (lf 3557138469)) (lf 9298023808194401697964) (lf 66526426865689) (lf 139104127639781))) (node (node (node (lf 12013723795) (lf 16712130791) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 105565599039546) (lf 4228243495) (lf 4228243495)) (lf 125358554259650) (lf 1826911)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 1917034) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 1876069)) (node (node (lf 12819095707) (lf 3522871) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 12544200349672429617172) (lf 136904835916005)) (node (node (lf 6912532515) (lf 3482023) (lf 6912532515) (lf 6912532515)) (lf 106115691372719) (lf 1008925627905638552) (lf 9298226494919463764140))) (node (node (node (lf 86321931657363) (lf 1121531562716496056) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362477613) (lf 136352327729216) (lf 4362477613) (lf 4362477613)) (lf 117661570228418) (lf 1008928926708973726)) (node (node (lf 50031738707987) (lf 3260687) (lf 50031738707987) (lf 50031738707987)) (lf 7010591510958326464662) (lf 14966972619) (lf 130307497435301)) (node (node (lf 123705863954589) (lf 3490121) (lf 123705863954589) (lf 123705863954589)) (lf 1548349) (lf 12617996333166656798742) (lf 109412288176132714901618730)) (node (node (lf 10920724719606016802824) (lf 3375485) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 106115691421881) (lf 121510733373595) (lf 132507192058031))) (node (node (node (lf 17044108140563) (lf 2072701) (lf 17044108140563) (lf 17044108140563)) (node (lf 3959873587) (lf 126458199326806) (lf 3959873587) (lf 3959873587)) (lf 58829979607107) (lf 123710025179297)) (node (node (lf 1286173) (lf 3277083) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 132506252353741) (lf 131407277777063)) (node (node (lf 6644129827) (lf 3490135) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 9076798001593970114710) (lf 62129722712109)) (node (node (lf 102816082649251) (lf 128653061865496) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 53332555816989) (lf 132507192107217))))) (node (node (node (node (node (lf 1597587) (lf 132507057856721) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 100067638165556) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 47832447000599) (lf 14020088513050138345532) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 1753174) (lf 12282405043) (lf 12282405043)) (lf 120410282221763) (lf 123709622460577)) (node (node (lf 6241361941) (lf 3359011) (lf 6241361941) (lf 6241361941)) (lf 8120639541) (lf 5839167571) (lf 9076870068535266394278)) (node (node (lf 15235063971) (lf 3342685) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 48934106603545) (lf 68726792478765))) (node (node (node (lf 3422724115) (lf 2056439) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 116560447045686) (lf 11879686309) (lf 11879686309)) (lf 55531042021443) (lf 139103053766813)) (node (node (lf 819742003801809042) (lf 8121098337) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 101716973740197) (lf 136354743648356) (lf 101716973740197) (lf 101716973740197)) (lf 6241787981) (lf 7181459491)) (node (node (lf 2080595991) (lf 3375413) (lf 2080595991) (lf 2080595991)) (lf 1116994424628740248) (lf 14698569923) (lf 66528037642341)) (node (node (lf 125905692565667) (lf 3506535) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 123709622509781) (lf 139104396091621))) (node (node (node (lf 1220629) (lf 16577650871) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (lf 6912794691) (lf 52232909938719)) (node (node (lf 101715631349909) (lf 3547567) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437233557518980268054) (lf 2031736) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5436465223) (lf 13134550210374361710628)) (node (node (lf 8191210140627843104918) (lf 3277119) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 119311307415701) (lf 136355080093924)) (node (node (lf 56628540203047) (lf 3539315) (lf 56628540203047) (lf 56628540203047)) (lf 864796144299327646) (lf 52233044189259) (lf 62129856929839))) (node (node (node (lf 117110136283283) (lf 8389615675) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 123159530176596) (lf 132503030849709) (lf 132503030849709)) (lf 5973352519) (lf 6510338129)) (node (node (lf 120407194837147) (lf 3227925) (lf 120407194837147) (lf 120407194837147)) (lf 9076653868811560468630) (lf 8781650092566125297862) (lf 1062977070777794724)) (node (node (lf 123708011454621) (lf 3342673) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504365) (lf 122610110881943) (lf 129207851638955)) (node (node (lf 10920940896786848186376) (lf 3383707) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 106115691323553) (lf 122610245001371) (lf 1080995317913600174)))) (node (node (node (node (lf 147339658756124) (lf 1085498367919587536) (lf 147339658756124) (lf 147339658756124)) (node (lf 4094009387) (lf 117659824472116) (lf 4094009387) (lf 4094009387)) (lf 14161584323) (lf 68725718556749)) (node (node (lf 47832447049751) (lf 139104127525053) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550856883) (lf 136354072559706) (lf 12550856883) (lf 12550856883)) (lf 129206509461699) (lf 1013431976714698912)) (node (node (lf 14832345243) (lf 3457321) (lf 14832345243) (lf 14832345243)) (lf 8120639513) (lf 6107619411) (lf 9076870067985174806694)) (node (node (lf 12013887651) (lf 3408225) (lf 12013887651) (lf 12013887651)) (lf 106115557138589) (lf 5973401625) (lf 68726792429645))) (node (node (node (lf 5570256915) (lf 2056419) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 125356540198966) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 139103322218701)) (node (node (lf 963870386419851410) (lf 3162371) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101716973625493) (lf 131956831289446) (lf 101716973625493) (lf 101716973625493)) (lf 7315628109) (lf 15369789603)) (node (node (lf 6375858207) (lf 3506485) (lf 6375858207) (lf 6375858207)) (lf 94902964506261946789871642) (lf 51132995624981) (lf 8121032805)) (node (node (lf 125355869642914) (lf 3441003) (lf 125355869642914) (lf 125355869642914)) (lf 34638576148527) (lf 123709622509721) (lf 139104396091565))) (node (node (node (lf 46732801122323) (lf 136905775456473) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 56630687883331) (lf 123710025195727)) (node (node (lf 972865490711134356) (lf 3244301) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015777091735) (lf 7449731143) (lf 128108474425541)) (node (node (lf 35736342732825) (lf 3522881) (lf 35736342732825) (lf 35736342732825)) (lf 102816351084699) (lf 972894631594852500) (lf 59930565173291)) (node (node (lf 127005875364007) (lf 3424633) (lf 127005875364007) (lf 127005875364007)) (lf 1581121) (lf 104576584816600607743361050) (lf 61030076833839))) (node (node (node (lf 117110136348821) (lf 16980599019) (lf 117110136348821) (lf 117110136348821)) (node (lf 131953275027628) (lf 131955623329876) (lf 131953275027628) (lf 131953275027628)) (lf 12101532535098593296452) (lf 6510321697)) (node (node (lf 102815008776339) (lf 3375385) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 6510223437) (lf 13208364209916567371814)) (node (node (lf 1008911880453079196) (lf 3473749) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860061) (lf 118211661586583) (lf 9224444023324234301610)) (node (node (lf 10994736874783114616866) (lf 105563317338136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115288670369) (lf 9224371956933029675162) (lf 7584211025)))) (node (node (node (node (lf 13691617436) (lf 1085498367650955440) (lf 13691617436) (lf 13691617436)) (node (lf 4094009381) (lf 126455917625396) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 123709890978005)) (node (node (lf 118207768879251) (lf 1139548160517701820) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 128657893703776) (lf 12550824083) (lf 12550824083)) (lf 1053955576194228418) (lf 6913040483)) (node (node (lf 12684861589) (lf 3244331) (lf 12684861589) (lf 12684861589)) (lf 106115288719513) (lf 6107586579) (lf 7047274597)) (node (node (lf 3557072931) (lf 3424613) (lf 3557072931) (lf 3557072931)) (lf 139100905971885) (lf 53332287332377) (lf 139104396091627))) (node (node (node (lf 12013707411) (lf 1859763) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 136351656640566) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 8265136760400524181660)) (node (node (lf 84628054252196339615170568) (lf 3227907) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 828761849185206420) (lf 131957099724906) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480331) (lf 15772442819)) (node (node (lf 12819112095) (lf 3424567) (lf 12819112095) (lf 12819112095)) (lf 94905178115550791936065562) (lf 12544200349672429731860) (lf 925801)) (node (node (lf 1368103) (lf 3309935) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 136903762026649) (lf 9298240007368016167084))) (node (node (node (lf 46732801187861) (lf 136905708339416) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486173379) (lf 122610245099727)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (lf 105015642841239) (lf 14966989007) (lf 130307766132933)) (node (node (lf 10625756950164884652056) (lf 3375433) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9224227824150619963546) (lf 12617996333166656897094) (lf 109411845445267746617638954)) (node (node (lf 126456052433063) (lf 3539321) (lf 126456052433063) (lf 126456052433063)) (lf 4362575921) (lf 122610379350171) (lf 132507192090831))) (node (node (node (lf 954862087519248530) (lf 16846250171) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3959857203) (lf 119861129461846) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 123710025212113)) (node (node (lf 837756402579759250) (lf 3522841) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023607) (lf 123709085573325) (lf 128108608643239)) (node (node (lf 2886000675) (lf 3408215) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 9076798002144061571222) (lf 62129722712165)) (node (node (lf 102815948431523) (lf 123155503644696) (lf 102815948431523) (lf 102815948431523)) (lf 869299194305052832) (lf 1810525) (lf 7583965233)))) (node (node (node (node (lf 1695919) (lf 811091) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 138550545711156) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 121510733455565)) (node (node (lf 100615985488019) (lf 8389599297) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782372) (lf 1835104) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 7181492323)) (node (node (lf 1302559) (lf 3178801) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 14295916691) (lf 7584161895)) (node (node (lf 6778363941) (lf 3359079) (lf 6778363941) (lf 6778363941)) (lf 9298023808194401697948) (lf 8120967257) (lf 130307900350669))) (node (node (node (lf 14161207443) (lf 16712130775) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 116560715481146) (lf 7449468967) (lf 7449468967)) (lf 1026937276964839618) (lf 53332690034775)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (node (lf 30239992635415) (lf 136355548954736) (lf 30239992635415) (lf 30239992635415)) (lf 14832738501) (lf 59930162520133)) (node (node (lf 14966579355) (lf 3359035) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 119311307530389) (lf 136905372803303)) (node (node (lf 3691372583) (lf 3359091) (lf 3691372583) (lf 3691372583)) (lf 106115691372703) (lf 1117012018962530456) (lf 9298240007367613317292))) (node (node (node (lf 99516071190675) (lf 136904768684216) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703085) (lf 138551351017536) (lf 7583703085) (lf 7583703085)) (lf 126457663250626) (lf 1008928926440472734)) (node (node (lf 10404224882845128286226) (lf 3293455) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653869361651925158) (lf 16040714443) (lf 1062977070778040516)) (node (node (lf 123705863954585) (lf 3539273) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026805) (lf 119311441748167) (lf 131407546245323)) (node (node (lf 10920940896786848202788) (lf 3391869) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 106115691421873) (lf 138003542139035) (lf 131407411994831))) (node (node (node (lf 30238247673875) (lf 8389501021) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405347) (lf 128657222615126) (lf 3691405347) (lf 3691405347)) (lf 12175328513094859710530) (lf 123710025113761)) (node (node (lf 2214830107) (lf 3522847) (lf 2214830107) (lf 2214830107)) (lf 4362543157) (lf 123159329751244) (lf 135805324288167)) (node (node (lf 87650737709102135901454371) (lf 3539287) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187741) (lf 1777753) (lf 68726792478821)) (node (node (lf 129204361715875) (lf 131951596797976) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 51133398294605) (lf 132507192107185))))))
set_option maxRecDepth 524288 in
private def p2440934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32de0438558995f32bc1504cb5885a14d2659c35d053d32c62838534995f25d44934cad8a5203da655c83d10b132a62838536994f2c5c3624ad5904a2b544264ca5905e209c651c1cd0e1d32860e6870a993f21c430d8894993b1984347494f892e17d2463c8c7129d326e18a82870565326622686f0992f0c441fd4c9588561b0a649c423088a11c2648c511115d323e0438c8d87520b12645c1c30de1322634c8781085e1b0a499c93313ce23ba643c86b04fa2092642c8711121320e439835299031a643bb87270d85276e2ad8465016d22ce4ed88b2919b233400c4c7f84ea0b1263ec05105410c0e181827706be0a7a63dc5090bf214d2465c8cb001d31e631e868e98ef141c63ac0550a6d31ce21686c291632e4c36148af916222ba638c44d0aad31be4ea88c50a6d31b602a82a098d710b4634c6c3133214d25dbc8750a422eda633c1e903da172c2e480d901ba319623e847915d1318e5c186c4873f1034259843e873b0e7c008839c85a7060416982b698c3146c2f74baf98be2e5c3d68bae98bf2254449863517b12f7627e8bdc98bb00f40534b97872a2e5a62dc4bd09721b7a62cc5210a3218e262bc7dd03961c1a629cc530c5e1ec44484c539766314a62ac1670c621a32629c891112618c45cb4c51963a125260bc45b182d313e26180170c621ef2626c0e70bd9312e25f84389893210c2918459188a1c142be87dd0fb6311e0528020988b002422c8c438e0a310638587dd03a130fe54985ad14f530f625f843e986f1cdc61b4c3b8fba205a61cc731155530de3988aa4986330b43d887b3186130d635486e2986730b43d787ad18632be400b8c2f872a2252616c89111260e4c57c4c2b860a30a600680ba984f2a1c612c5a914e9308e13a8a3a95f3189c57c4c2189be134c40b4c1f87220ad260ec5ab1755306e3298688979704542618bca98330924407495b937a256a60bc7db0e0930563ba86de98272e244e64c11845a005a607c32110b53036190885898170ba442d497993a225e2604c1c303c5301e57e855692eb279c4ba4c0584c2079a601c321180316c442d4bff969a264a4a3c8dd136a251a5fec4f709892fee3d78bf9872e224a5fbc44d0dd92fd6355883a91d323a44ec890091c30a241bd82b2917b006445e88e097e7210442d4bf186d60cca4cfc99f13ce255a5e7c521179d2fbe411853897db102c22f4beb90ea20ea5f4c31510b92f9e1c3889697cb03d41ad4be38f52005a5f0c39111292f7e0f18913918e244a486c9d112192f763d4881897b70e443d3889297b31eb45e54bd78d2e1bc25e1c3b717852f564ca890a928b09440104379928a0de25e9c31f10b524a64f0892897a31c844264bcf8c9a15da5e6c959132b27844ca4bcb8f5e005a5e4cae3121123d64c888f4939f20fc59d48c19182273a47cc9d911f12f1e147838106a92f161c8831107e92f0e14782e09783152c5dfc83111212ef621b801697772104143831505c1243e49681e31187230c4874bb9904a249c4f389be976f195c24885f4976b10c42a54bb38f66005a5d8c183040d2ebe319889093bf27844ef4bad862a216a5d5c5190af12ea65718926974f265437788bf917e26825d2c28706220b825aecb5d03c52e8e32c857c973b146c5ce4ba1908221625cfc4930be92e7630b85ee97370a8c498c8c712612e662d68856972f0e4c00b48c5918a25c25cac6c7172714e44ccc999137a25ba5c8c2a3171f25c45c6c991125d2e2e4ac8b8993c225aa5c3c83f10b12e163638b83960e24b25c0c5ad16ff20fc42b4b7d962e21325bdc44b0dd92de64ad89bd13a52dde4208b7296eb16cc42b4b738632216249fc8c9127d2d765ae890e96e32dac4884b6f8e7a215a5b6c9d508e22dae462895c96d31e74437889296cf11442ab84d10dd92d9618f885896c719543484b618d3e20925afc50f0c8a11442ab4b5d91862d6e4e9884c96b3272c4264b15962a24a25abc28710820c541714b558e7e215a5a9c27706d60a7a5a8c27505da070c15186f1169f249c5a6c9e7133d2d2e25f8016969310b43634b478d2e1b125a2c4370a8e2d0e15c8b41871e2cfe1c68016967b21a42848824963b12d458e4b3b8a3216a42bb4b398dc61b8426087ab002d2cde37186e1098210e259ac4e316552cce101877296631a643bb8754965f1f543b94b2d907a20ea4d5c9e713552cae12a802096531a643ae4b27896e089400b4b258f862a52591c4b70be52c864cf8b1f93ce242258ec4b711212c6e0f9835696331abc41d4b17932a2c564f089cc962724e44d2c9bd13492c460e281c715b32b640014b0f808e14da586c04705452c2e1aa81450bdd2c2607a85ee960f230c4cc4b05810e0b12581c81d085a160c29a4b0183860b0a57ecafd12e92bfe45f896b0a6d2bf6464896895f706b43724ae78006068c5734af98c4a005a57bc38b15bd2bd63b5877304622bce25b801691b309440c948cd91b222d600788b511992bc63e186ee915f22bc0014aef8d6e124c3b84aed809e2bae02b8ae980062b9e00788af13b2232a572c00312c627644574ae393ce24ca570c7270d892b7e3d287a3002d2b76144837b06a92b6e246841c95b3006445989db11b12b5e46c801895ab26fc4f389ca95a71044206876895a302742bc4acf80da153a566c30d14492b2e2c6859f14f1) (ReplayFast.packedGroup 6 0x370654d85a1140136fe0a180ae964b1acc3824a97964a2a5a6dec2b505760a2c0d74d5b86160bcc4f54d3d8ef21e245514d2f8a9e04642a54c49851a147c41d4c4581460b82619c26f0456087c3b54bc7881a10c44f349d9800a0a344ec4afd802603da4f3c769137a1efa4dac183136927860d08b5293b3019c4e4c2b7056a08b40d749c78a36124c24585d30876152a4e2c27705fe270e0d0829e937f124c20e49bd8ed208943b949b5844206b24c8c19f168d262e38c8d2e93071acc62449818d6631124a7c879129d25f62c18afc92a721c46194951908a356a4a5c3b7178d003e4a5800e8033262c00c40039316000a468c9b511a122ee4da88ba917326d445c48b7939222da473c9c911cd24564ec89149283278469e403193c200c248ec9e11305246e4f0894091c7279c471417f93ce05fa483c9e7130104c64a8813091ef254447b44099322102246ac99111a923fe4c8897c91bb26f446e4825938e2092472c9c51049238e4df882491bf270c412440992a6102210ec91d0439237648d821c82ff241c0bf413191fe04c2018c8e30061235647280308033237c00c48d191ba0062007c8d5001d233e467800e9177234400740039176000a45cc8b9000522de45b800296671ae443b8b3298cf21ac6334b3d8d322cf257ac87715e9232639888c897ff1a5c5ff4c6b8e2e31aa66ac04119a9342e38e8d0a98df0c24637494f8a52253a6ccc6ab1b310b4e14882d29b7721cc44a4d5b8522356a6a3c3171a8d343e4228d0e99a71c646694c578d6a315a5e3c873178d2cbe3588b2e836708840d943c5907e0f126dcc31f11c136de4538ac695df21d45774d2d896634b26dacd45152136ce08d863b1b6300541d24daf892217aa5e5cbcb07f52d86347868902d216fa4e0c9e113822d826d6c16707f536ae3cb88929b53139426b88169b4f204426c88189ae321cc6b84da589221ac43ef87689b470bbc5824da1836e110c3854c179086305a4e8c7630be524ae4e8892a9b3f210c41d49ad93c226b26cec10907e9366e0f982569b331e7c3b484b30dbd365e09f83549b2b143c5314d9389fa1a3a5e5c893179622526c8c7990f36005a6c7c1fb06a5235e46b80189b1b12143b44d8b844a081a6c4c4bf0dc933862268ce08483090411f82c29b0f041c1504d8583060d4a469c00f1316234a6c1c50f0aad360640f86c29aff20e41aa4d7d8d0e20626bdc811097a205a6bcc275010e0bbc1638cc70ab935de03d82c69aeb059c1fb48b39166000a6b9c047054135c61c088929adf00d408580768367060c0d94d6d831606241a94d6b810e27c24a3c22106a51f2e0e286a30ddd1f2641888270aed0ece3e487cb0032251c1d94d6984060d4a2bac82b0ae9342614b8d089acf148441d4d65826604240b64d6382c203cc0a34be397c61bb26b0c48f0839357e2878a6497c7207c2ad4af586b60d4c0868af48f6f1eac5f147b58f6a00543db4cd5808633524aac9d912a9357643a876a9ab707341734d59802600443dc4d578a36188444a8c61167717ac11883c7821a2c7400b43c58282051459d42e5878e006c1e242dd85ca20b416e4ca18d6a21146504d55810e163c2ad4d538c6a18cc00b4d518c5e18c400b4d4f802600541cd4d4d828a0f226a5c5811961352615b82b3022e01ca6a3c3bf01320b826a2c87914a5350e25e84fe98d71a5c6354d4185e609f41d482c29a7f09cc41d4c698a12164c6344d3d9382209269dcbcd08e134760e18d1d0dd932d62c9850919691b9e3a086e69a7309dc13a8a229a6f14642d4854c967b10b459e86c3160e270a69ac4bb102934be0d08d2f19a534ce0a0857c883317bc2f88419092d34c634b86991559330608685f2990f321c6608cb697ab2f540f148d793b2235a697cb83053d34b6206849697ff1bb45ff86c29a57045c5ec4d29904a33042ab4d278886347a692c019012223744da88ec9a4709dc14f4d218a6a26643634d1f80f6156a68ecb130585346e389842d08de2e2c29a4d1986d6278c4434d178e261b0a68ac35d110d25b64e8896c9a2720f442b4cc5851e20ea4cbc9d1132d2576662895c8ecf1d9c2fa493d92a224f2688c04101ed343e3548d0d850e20ea685c6970f1231ca684c03b06a9341e2268d058aae1bb4681c9a512f52d5641e8b549a031aac43b883a96df20f45b74cff982614d267ec28d10752e3628c857292e325c45c682a092d725ac4f08cfb939a213267cc77719e933de00280090a5533d634c86c485830b0437948db91b60062679c44d0ab533c639d86de99df1f0440a494f800e03d44a74ced8a1e32da58fc82503c62c7c4df4c8b8d2e322a675c7e90ed133a6144835499cf01b406a4ce58636034a671c7c319c31a7c3764cdf84ea0a7a66ec28f06a5335e0238cd699b7019c15c4cd9813a307266bc41f0a9d3356661883a99a706845a34cd18e7a1fa2667c535169a25a2666c0550545332e0e186ee917f070c41286ef117e270249bc9d1126d268e4e889a29193068414f8b83169114ce41289bf1192249c4c982a30a661b1a664c09d062e034a637c59d00aa31bc4264cc792fa33164c8893a818b032c06280449987001400386ba998325dc4f089c095fb141c226842d0aae2bf429a4c07980e32a265fc1a1054932f613081e499770c3c65c4bad90822eb265cc7391099)) (q (ReplayFast.packedGroup 6 0x16942c78a829eb316cc5f94f57900e1a4a7aac43719e139563ba87971ca93d4e27e86929ea305a418b80d49e9f09ac1fb4f4d8a12172a7a5c03300e13d261358814962b2c541504f478b0a399a7a2c8c511c93d0e0b4868c98db0c046364f418c56154c349868d09ae12e42804f3f84620e6a79ecd370a9e18a479dc40b08753ce628d86170a9923ce4798e5c9e6f1cac67c4f3586ba348a799c63111293cc6346869309ae140267cc1a119f13cbe5c785389e5b240c0ac4f1b9c0a18c478d4f2b8caa194c0104f29960e237a793c1a103c52ece3d88bb29e4b05a418b83f49e4710a42374f218c563c7e28c854c9e3b05a42d78cc89e3738146ab8f198726354278bc50904ee013c06e88d49aaf21bc6ab4f1590e230c2789c1e703c608dc1314f118ba2172406e80d90bfe2ba2787c42f0f16395a786c86f16d23c2e1ca8c529e1320c42a64f0782c20fda782c5ff0a6900b62c6802c9e071dd444b4f0180aa14e277fc83d0e7e2172762c2911d8908e611c823f03c93bf60f281e30426098a77dc1c31bf53b6676c876a9df3103477bc4b308753ba6774846e9deb2b4c21c4ef38d4a22da778c4451dd53ab628d86210a99361e4378d8682fb05f47564eef88721b92776c30518d93bae28885569dd325d44ab4ee78f22232a772c5070aad339604e85b119c93b8e1828c7d1c6222d2770c4db092d3b2676485ea9dbf1e5436f4edd8dca3b6e4da87709db326d43704ed78a520a4c41d4cd9908e336276ac73b0d521e9c3704ed395721a645534ed185223b3e35c883a9d9b00342384ecb827e0112764c13f0be53b1e0e7870e9d8b072416f4ec3821600d4038436984ee0da26c3c79d112d0da61b48d869d83110c2394ebf832e0a8a63ec27706d231f275ec4eb089211ca75dc79113213ae625884fe9d6f0c5c75ac09d108e0b82759c12b024602e24c2c6970e321b1a309c61311762612016c55d0aae00b40484eb18046144c2ac4eaf8e822dda5f9c31917e53ab63a781ee9c87211c7214eab925e23d405b4ea99a4638c4753c19715d13a9628980290ab13a8e21a854a9d4324a46b9cd730a9923e647c88ca9c83210429085b11c813a7e286804f0a6d3a764d288de9d371a5c4644e99899e155a74bc83d0e1d3a5602980ba9d2721c444a88930f662be2704c8411c113a46285850d116519b649788f5118a24b44ad8b0700aa165c006842d1cfe30ac33684749d1f1aac3704e8d8d52387c22c8b369d1706241024e899cda2b7c6164e878a0e2a1a742ca61075228ea741c8e313261b1270bc83f0b62385a740c45b004139fe21687310a6a39f640f8b489cf708e411f81de9cf310144a044258a16109429a4e77908e390273ac5350d2a107c3724c2d90e230b2739c42d0d9539c634c8a7e9cdf0c8c18c89ea9cdb21c43138c2e98030c8c41f8c009cd71d0442c4e698d7207e46ae4e678a0e1562732c27706d2398e02b82a09cc300340f24e598d521e5472c4e5f8d561e843724e5d801a11d272dc6a91cb31cec3704e5783421b2a59dc871112a224459d85ee9cab33d45364d5795be224a660c8710c42225444882310a36355c660879d0f62005c08681170be61544729c4dd1a5933064388621112a2244118851b1aae330408b8017163a17cc01a8dd0998308c428d862110e21544260843b002e10346604e518faa1c12727c3071c6309dc71845318546207c29886c691e7256c4794e4d97060a8a5c8c055172231d2725c50b0a1a22ba724c731169131d62cb8c749c8f145c45b4ad1908e2b425bfc5a916fd39160d08cd7932a24a43638cd70545390e28c85ab1c8302742bb4e3f8d4a38f628a89409c7707040de8ad89c7316ac2a54e3782920fda71ac6e30dbe08bc0d64e3398b613fa718c367033a0a7a628c86f0f3a31446a988909c5f145c28a80db15b131463d986ab10de224c11682230dca1dac3b8843509be3142716c41f032a30d2715c11b0c6d38a60e8800903022cda713c6ab10de1e743708891112608b46a94e258e821b82711c32310bd3886271845c9c3f1aa439e883d0e09387628e84350839386e11b892104c523764208e1686c3067c1b0825d03d2237270cc8410b6e385e18d885a9c2b03745744e138b6e3832708cabd12c22982707c3a914c125864378e050c6a18cc56f8b97112511fe4b0847e9c1b0c8c42d4c67920e26ac63387549c17048401480ff01bd23763c188dc9c130c6c42c4e0790da2a42702c86f112222541ca8ade91d30a440e941558242036406e815511d20242701c50f0ab138061868307141537fe17d8307140d27161af89c49bfb2a7c543863f152137ee13e82c29bf307d43b74df78a9e37d620585789be7080c57a4df180de0e3c15a4def810e15726f6c2fb061e27aa6f5c8271056152420685f29bd30c3c00681e69bcf04e40b64de58f6e005c6f1c4370dc9378612782530325377e0e5870e9bbb080c6c8876a9bb736443b44dd9803e13743b989bd0409375e0a180ac9b9f373c6eacabd0efe2aaa6e9cabd15862ad43e187529ba304fc07b4dcf957a2adc5554d3d9a621dfc3614ab78d321b0a552cd3d156e1dfc5524dcd89e600342394c8b95562ad46458a3a9b97006c32f465d8d720a2c41d465b8cba007432d4dc990ce294a6e3c51d0d6e20ea6e2c1430151370e66382c69b8337042cf85a513ed) (q (ReplayFast.packedGroup 6 0x32da7ecc5090c0214da7ebc2010ee53f5612a83ca9d4f081c1ac4e63833a3a9a1b8c3711cc53f4e4e5897513a6256c2268c7108de18f4274868898ef04d405749db8a0e161c02a8f970542249c497897511ea276a4b8c0550b0e25c463b4fd1864a216a336c0550cd924ce05b8933058d35e60e1844d1af13f3e26d857c9e5f06843988f2e9f9b074438740df804a037a7e5c51b0aa13d862dc8f609f930adc1ee82b89f8f24f41634f738a123dca7bfc72b1efd3dce02a8f729f8b0e4415c4fc386f60d4a45fc7c30d3e22fa7e0c24904dd3efe28485369f7b16146544fbb894a129c6584fb98a1231ba7dbc2010ed53ed65c489410d7e14d27d9c145027e0d5a7d8c5ad17a53ebe34b81c31bf624d449c89951186256c4d286c303ca11d4377877519df09642748cee9f5b1a6c34e88ae8cdb068433682a29e5f10b45a482a3103e3cba7d5c9710a793ea62d888569f4f1a6c34e8ae89f4b1134006871100aa161c283892d124e24bc4ad8975118a23d42398c710a6e30ac7d1c4e90c7a17dc0a4868e9d573aac1514fa191ca23fc6aa4f9f889a338a657c5070b0e01546578cb69f3b10b40d08d209f3710bc2138ae89f3313742f94f1f8b4e3c7a67ac1a319e93e363d0879f002d3e1e0e186a1058e023445b4f838642389e03682b499f3004c00887bc9697156c4cfcd030de111462268725001a1bc44cf847287a7070c043844d0e4a00346aa897b12fe230c47b893d03ca02e41e982c8889f113c2288ad896070e5c1cc801690a7224c448839707322d2a332c83d156a210451d883f150e214442988271606107c67c81c31c4e3e0c3328aaa9deb224c44886e102363042332ca75083e113439286650de21bcc34f87c1157a36643ce8ef48ccb160c28389a1134e2e245b588ff196211bc2ab85f709d219947c34e27956a28ec0e1841f04ea383c548850f1f062aac7138abd0d3e21a42268725128226843784ed987120e2c76c4f89927a209276ccd53002e13044484e0f9982188444a889107120e2c26080169ae714242fc8c7499f3210467c8f9905360c9267cc8291f122aac4288cf90eea1b840ca8ac9108228ec13a829b107a2ad4413882d05d20c8c4da8a6103860dcc14f892715c60b0c1d383a914a60d6c1a9822d1c1d33e65648ed9158633e46b98935108228ec13a883d156a20fc54382e9140a021c7c64d7395922c0c20f8841147609d441f8a8710a620ac1748f9b140a35cc7cc8a609e03141c2c38f009ae70dcc6b98f9714e93e6e76c8ac3159233e61918cf89db33e245558ac91606107c4208a3b04ea0a6c41e8ab5107e2a1c4288853104e20ac41482e9089a3e6453081c30e4a3b644d089a7171235cc5b588ff14ea141c2c18cb108de155c2fb860909d23e1e31e8689153d3b6637986f10f821a7c55e87951db135ce1b989df12523e1c6b94f99907e2a1c41e8ab5089a2c0c20f8841147609d41748323140a021c2c781c30e4a0034163895d08e13e5e283858700aa3e4e4b885389f132c0c20f8841107a20fc7c18a869f0f17dc4438865114a2a4430b8a9e9f072ad435e81a10e3226144c98b4d174d2c0e4208a3b04ea0a6c41e8ab510a2209c416882905d22c0c5648f83064629840e18f8706e60a7c49689271186269457182c3074e0ea45298f8915561a5c4c587190eea1e240ef86ef158609643e088109f131b8c71a81a7136a0d4c1ad8e0f821a0e92581c841147609d441e8ab5107e2a1c428882710520ba40e18f871606294c7c487751c1e22547c98aab1316334c1af899314c22b8c19182c71f2b021c5024f938f662da474987a71aa62af45488e07158629d434f850912821c7c3e189a10ddd383e3ba81c304ea0d7414f898b124e2aac5718bb305860e547074f899f0e2ad451d827511261b7c1ae8aab053e1c6449689a5174f11346454b039052214441e8ab5107e2a1c4138b031126224436f83890bee2aac57c8d511aa637f44be8a749607210451d8275107a2ad4174877516060d741c5898b17662aaa581c8291056214c428829b107a2ad441f8a871082209c416889516063e4c53a8aab1a5e317c7c48d5715862e9c55e4b038bee1dd42838a3b04ea0a6c55a8f9315561a5c66989931336238c4628b029f271b8c5d989b51f23043c1ac4f8f8b0e31da7c4c54f1aa63b0c11283589f0720ac4298a051f0620fc54388411476021c13a883d156a0ba47c4892715c63e360e182c69f17209c416835506b6088c1d24f89908228ec13a885110520ba41518f87832a1b8c0d08aaa9f0b0d54111835a9f07011c02a854f14e90ece13a87130d2e334c4c581c313260dcc5a68ae30dde0b1c161812b076533e64518a60974f1f0c389869906420c6c5108a3b19f2070c5d34f8199d20d641268d8a9eff1a647948cf89efb208414f49c790ea146c79c86171d8617bc4e385f29e8318ac448889504623d0400b84bd0d121a4c1f58f7b827205aa7a0c113022e3d027bccf290d852b9e0cd8ae69ca31ac47284f778d3a09e44a04f75862a0b7a7b9c36b0c022e3e1508b8f0a6d3dc618e88e09edf04ec0534f6d8d663dae35a800a847b0b1411e82c69ed31444222855a9ecf012413d82a09ecb15342a7811b17792cfe6f88b3e95e31a7c5784f638db21b6c2624f6182d203527afc7d50e0d306e27d8c1a9ebb15e42708bec9eb7) (ReplayFast.packedGroup 6 0xbae1758c8ca247004431d5121807603da88fc1a119bd345e34b8d16a23b0e7c2fa85eb021e12fc31d4ce39d3a338a801c0550602400a88dc35b0312074a63cc2750a0e021c02a858705de2c1449a893b171223d447f85370bee31e288ccbb91389445e0a08b34a1a306845c8508d84a60082788c0a50aed3a364368f1087671e241d948bf8e3e22fa336c3050cd90f4e2c783d297631adc5d84caf84ea32ba69ec73d1d1933d63a68d3c988b1e0c67a47e585263112386c10b002d1c2638687088fc71f8c00f87e49e2314247884f2f8e623cba336c7310cd90f4e17983d29a0f1c846834bb189022ec2808c58720213dce13b8f7288a3163c2284caf85de32ba5e3c411178d37de28e8df6a10b1a64846500f85fe403a1d6c58707593d563d48f549e1f1cac7874ebd8b123af271fc8691c7d37662728dd89bd31ce46f449819086260275dc7191d753e7e38e8f9e98e71a646394ddf8d6a377a622c84718893fd635c90849b4b21d46d24f21908e3fd2108c5a71e4105f6108817c9c3b1ab470e4e8b84963a2a84ec4db21a11b4e369909ca063060c8184f6f80763dba80bc03b202d445647b89729b770e046dd511384fa0b1a6a5c6091a95359e4388d66a2230c5442c510f800a06a46a4510d86e6337e1758cdea2170a5441d510990e6224a883c00d0616079a882c1810e15440e4da8352a2030a1c423809d06260b8a87fc00500e1243e006890f1999300e41f8c02a1670a1c6a490b3000a422a87ec74116c943ee02a82ef054143e621a8550842f085c10a81dea1ef062c0e850f59f8e26a2879c73d107a2172878c2ed0342395c5c18d22a1df060c0d750ed808e0aea875c2030ed536065c489951b0143a60028076a1cf00140c08d489b03360429a50e584ea0b1a871c5530a9a147421d4bc9858e2f240f14da384ea368a870ce1317a601c286fc00700e143765f98c01014d3bfe2db8efea1b7028c02250d98d2e1bba86bc2871ee933162908cc4a1ab06040d750d3907e20ea868c41308bd433e3cb8890998b211c6624bc7886a2f1a5f1c44d17c5433630784290a69432e18d885ca19321dc67448e985c223a416e50c78e7a2162862c3cb03120d6a861c5271075430645e898d0c9142fe02a82a49d33134474c50bd8a5203d443c85eea17706a415c4c058e6e00341858c04a173107c36f4c15883e305285bc073057142d624985ea9f2f0c147cb50b3856e00cc6a450b1882e117a857c0f506b142b63bf86c4a157032c03c4d078b1a341a21fc411087d31ce3948c72a15303d42f950a78c7a42964ba8c70a147104421d50a185da262a84fc99512ed4276208903aa13709dc182898aa133250449a8b04a12f35b40e84ebf84f23afa84ac0d501a600cc057470d90521c32849c84510754246036854c97631e7c219876909c610721f8c3b706220044847810b02222b741a883f110ee090c5d882b2a11f0c4415a4c638e62068463189c4a11b1ddc3a94ef795a63bda845c2e31fe20b82844c1191896421e0038072a10b21dc1018770a0fb0adc159811720f9420e14482b321030e0c1c28016a0ff0a2c35782b705661b843718117098241f6118801691b31ae43af822f11b22bd283dc827105a0d541ad811b0446005a83cc37f01da047283bc255079a00743f34c738eee31ca839c51920e541d635786e4a0e716a42a550718a5241be293800aa0db130c08d80169c8f1454723506b821203e2834c5eb0bda21e4099810901ed419e3ed865309cd419683088730c6235445ec90638712224a830c873112a22441c58bd8a0bf14242cc8ad4a0bb21bc56f83991129416e44a8899106220cc2a886dd057132563c78c9482b741641fa815b002d416613583f298cf21a46334fb1907e3ec282bc6ad0d5e002a82ac143014d414e30b8f1ea0a32b24827c89f14c126ce00789b30f2541360a080a6a097019c03780f89f33146c7cc8c60807f00fc6e25049907220ac16f82e3208f05040545045807201d2821c11700e1410650d8a0b115a284a775c2b7007235221ffc3ff1dd540fe08d810f06ad0ece17683b2a07b10ec2a8503b898210ea81cc833112140de2598494a06b043407b50338c562242818c221040940be113826ea05b0e441f2811502222254815c833056940a608883f6a04f04540b65025821e03e2811c1af05714086421870e95cf10bc2138ae6a03f05ac347501b8ab613342ac4991968e264480d4e7b838239ec3774c798ab231e405a501d833e406e0cc8ae8982721346098538972701545c94fb790ee1ac43f08fb6a03325940068e5d1fc211c280bc13b015140563fe868e97271cc42168b931e5d404e226850f0c7e155a1d6c085202504c606d83ad0261404e3238e66a0231c64226842d1d9940060069000a01f0d7c13b898aa01b0ddc02882a4a01709141fc5009877e02a2797c1a11e5e20845a4500788461a6c363500589f6203a801c1530169400622384709fff143c31f85589ffb1a645a44ffb8bd63fe627287689fef0c5c04e8bc29feb02742d78bce9fe70c5c0544ff184a2074a7f7c25303a53fb618b816907e13fae0b0868a9fd305e40b9829e9fcf0b147f2ccc70ab53f8e140850d12813f8626384f49fbf10845744fa3801a24d449c893b1712256c47a88ff1962397405c8fa31ccd31e60a48c789fbb218c4e04fdb8b0e)))) (q (q (ReplayFast.packedGroup 6 0x218e4318abc8dff0a5443c92630d5e1b6c92f8f990a360d2441d81930dfe1d2292fc87924be2a6c9314d4b953e352c53a4a9ba4d21b6c357829510f2002421c8a9b09663fd42f887e306921bf40c9526990f2002429085eb24cf120c21c52638012498c932c4830875498e43c925d1f320cf444b851b0bd6193c45352618dfe064a92fc64f1122229a92ec009087946e645188a114ad2b1643c8ac5090646e2562c8790be20cf444b4a9b8db61abc14a8879001210e425984b90be2139c1a484610e02064a453ca9b15822b144538a9ca4b712e421c5259908615e292bc0ed022e0d6292ac6590041494e26191989bb7005c2458ddaa4a30a2443c876b0f3236448abd08122ad493e0a0813b06b5493612883caa49704ec01d80aea4931ddc923c6991ef11dbe226850708de2dac472476d8ede20bc3b65245802600541d14ddd90ee3772921c1a105fe078a920c29706b548fe174884d20a2167418e8a04a16b21d429390b4961314a45844f33875e0ec456b4c539e66314a91ec30917a148ee41a86a90af215dc27090b0a47307043e786eea46f05a42d7831d246e0fec134826b1e561a3434884fd002e046406a5237863a16bc0b48b41071a13f47a9869120da1954329802104d20fe474a8814a46b12e425f869299c71a7c6715233877a0fe2918c73f195548be28d8f991a5a17ca916c6210a363a4c448879d1766043408b8f990be634b42a848a99152226c5308f151591413e8278ac6a45732c429a850914ed48a600b8b410af5489e1b78886a44b0a144715223a3c220ea910c837056d487e29280a10af925268df85ab21210ed600c89490769487606c8332a43701b48d24e158e1e1c24354874a81b3036470a5219971214d28b2c2930042073c8b25217813a485618b82dca427153c6978070a4231164005520f814a0efc173520d877e0ef4740520b88b21c3a904c6930ca61402903c3b706a948162808692a407226c561520181ba00c274ac4e5028a2caa0a7c14f1d2947fe05185250af947f61df83bd004147ee53088a9158547e640b880f045609b28fbc5a714e947d63db8812a3e7124c8bc51f1822605aa7f0c4711fc211d28f7c017086e152a8f6cd4900e647ae00881aea3d3135422e51e78b6a460c2a651e583520ada8f1c1ab20fa1b928b3c65122cd4786146828b0015477e2838d28a3bb09141374889898622248ee83f707e604541918017044a0d5c1a98d6502660a5c30d80f8a3bb130c444822b002e043c81f835504860a541378797040d1fd63fa88869f7721bc3b7876903220812791cfbb1e4515ee03482b48aeb15d42bd51db8c02173a8ecc06b002d475e2f785eb01da122c00b4043871221cc41c8893044a40940218358a3ab20c441a8773137a3a2a8e9c529001547463a28c0ca39f20fc2d48b8c9b1f21dc1c48d8e9ef71a4c7bd8688948721ac4348a42a387317c8e191cd912622443198b02a39721cc41d51c986720cd4141828506de0db457451c7872220b441382b311262f8411784c30f71471644a889123871eb45814bb9938a1a5c5dc4e218e0e388438551c183521b920ffc1ff004146f622e870e9bc707343a445418a820e5c1cc8de28a8320e441882b9237a15045d98896a37f146454351bd907201bc15c51bb86fe0df400b51b9912e46de1c58389002d233623c88cc9bc720d400b8bb31bc546d61db82dea367113469451b185d20adc6ff51af8fae46b63ec8020a3571cbc3918aa0a04b0d641a9813d204946a634b87150d85469e311861f002d469628c85ab0a9d468e0368113022a389c41c854c99e7163467951a190e22a42856c6992159467e08680f8a33b2c0c449919b845e0ae2652c4e109ca32928ccc8750ed1465e6a987baa32b15c46eb5193969a2b8c8b78821058d464651681c31529463e3468691097614028c6c231045e0aea8c5c069063a36f288bc84505c61c2c88b8706a313043c8904a9b9536226c44e8a9895372a6c4508abea30f43642bb85190a4a01ca86cc033014d365e0a28d9697ab2f544c243d1889613ac239437985da070c38c869703421b1c4c9899d169a2b8c489893121b21bc416182c71cf6077c14f82a3099e04ac10a83d1020a235c1bc518584a60742774cee90ab5460e314862d002d4606149800516ae0c5401989c8a2ff1624638517d8c3e17ca8bdcac910ca2a428bcc7710ed2093c10251778156051a8bac7690ede1ae48b9c24d0409417682e8890a2e34144562516f83861c94378516d889a163c7cf8d030ab945ae26d8413092945a6004848f040d459e24580170c3a039c2f7516581460b9a8b1c29722c30a54005515f800e02a2890c13b2241419e22d84fb20cd4576088816aa2b71cec38351598b321cb4216846ea2af03b41ac412982d21a4206fc5cf0b9204a406f51558d322b528a9c26b07f54546408880f04d613f46a8914f972e22628a6c0a10015452e0a08044a2931dd4274880ea28f024c00551458a021a228a1c1610d1945060a1814505c144fe408821f04d944f633f81671b22205289dc5ad0ae544e60e78706a26f08b41a948d98926122c07680f5002e23640055135839e44ce18c82dea26310b42c185070d2e31c44bb912f932a2e24361887f0a6944b6216912b889a1c5c5ff512987ca1a42893c5070b0631aa892ca0904fa281a646c4b5092d) (q (ReplayFast.packedGroup 6 0x229e9408879073e0b6c12a82510772091c83885f30bd603d419e800b1132104482088a7083e1c4440a92b922e23a5c960cabd158646e45438ab5252f264c5a68f9ea5034a0494b52bf850e307a6dbcac31b6e2a7a94bc39f251a2bf41cf85f30a4e10f2940c871250204f457e5281a52e0e7c2f6814507920f3416d92bf0c7a209c419841f0042195c327926f06321c4439f908b00f64a028efc44d23bd4afe0a292bda4fe008295dca5310d62af2640caab157a2b0c6408ac6a52f006c1cf929705b641c457e85f28dff00d437f52b98c9a49ba94dc507117d4a5e94b929aa5570f9434952a7955629d455a9131150d4a6e41788a704a20954413870f0e89480e5649203158d4a5e12a82472082205292ec59914d946e66e78ac895fb10f4220800715f9410625c84409af3091c12a8b410972205255fc013002a0e82453c40b08790b6e16d925d256e008445388791af24a5c55f4d798d5e1b6c9554abf914e0b6c92e92b7004221e4917833d112e0ee4123825500122afc9504ca59556288451d8ab514c2375413a82ed06e6262a560c1a504652afe40a84b90875229e16d925d256e0084123824d04aa251428d8009114e1abc36d84371aba064c94292a71a5a20b41458291245e17ac2bf8ca5021a042431e88972572377c55f87410b6e21542d485b307f62b0482091b91af12b0655d8ab3150a2b04501916d147135e65578a3513fe35e45404abf928a008412686af032620b412a80092572377c31e82911aba091c94d864d0b6a19ec40a8abf24062b2294dc4ff25352afe55f8ab1157228dc5418a0122db021c8b652b98ac6117295bc145027a31842f688751a59229e45386b910ea4a8a95ac2cf10b54a9e28d8005254e4a164179284914f229c1238255001210ec25c92b3902a1d12958c5b30cbd4abe40a8742a54f153437f922e914f1ad416d8d2d04aa006c92e851b0012001421d8013002a12e465280f7245e17b44138ddf08ba19342b1854d114e06d4157885a954b2a949538aa8914f21c445392ad848e095440a52978d724a8a92ec2db00124a5c92e86af0db64aac01080f3028a17b4696848b08714aae14a8251255307f40c952a795761ddc56052a595922ad455e8ac31476373c0e18993169a2bc2431c86315914a5e16d9296a5470954126876aa5432b2494fca6111462b0a94ecdc915914a6e40a88a6a52f002421e84390d5e1b6c00984b3194b3294946c145027a17b62f688310be132960108945194a0934942c833032532960028021128a03dc12685f31072064a37fc10b01ed0b6e00e82db003e0f2437f92850db610dc9468ca50c9e3e549324ca58a36007400f83cd0d5e32941e48005252e1d2494ccf5924dd4a5e00f801d07921d0493284fb0d1e41a41f3929589be2052652c291003e00740028da5108a073441d8193194a082400880f70bda136c26f8ca2a50b007416d801f079a0a441e486ff0a360024002843b002612cc25c80f71f3217b4413887510e2195c32784e5194a4994937841f0e2249f440a8e1310b60f7c054854705c60ad40db92951552287c5598a0303420c1494252959546373c4c98b4d19332a1c64c8ab497e309dc5f852678efe43c61b590f08dff002493386fea52714844238572a5230344069811100ed4a3e34f86eea4f329bc2838a80958b29b434f8a6a8dff497436d86af05b6007400480050dfe3bbc00980f7158a193c6428f958e8249ba562d2790be11bfe16d925d003a007c1e686db0d5e1bfc7ca84e523322b12946c871172e225a945cb4125130c441594de39482141c51f4ac58522002421c8de315893e5600e8009000a49e47ca85f0a4f300740048005106249e2943c009000a148493cc5ed1f2b03dc0098438958b064c00a82088dff007416d801f0792002400289530872004c07b86ff24fe17c237fc01d000a004c07b801f0792254c418927f0bd90b6e00f8879052a1bfc5628f990a360d247ca86af0db61cec16d4f9590f22b147cc833d112e146c37f82950012107c38892790e7e10ec00a84b309723fd42f586571f2a061c0da883b1f0621049355285801a2f52935cabd15922aac5438ab5147628142268cf50386021c17c919313253e5643c851b0bd6195c39f84e50c9e18f47fa8f99067a225c00f871124d620a494283b71c262a1c9408f9514754a1600f8a9aa5072a8c3638cf503422862940cac9150e2ad454f844d1b9e162484f855ca4f321e45628f99067a225c93c927f8c9e499293ec3e3102949ee18e8e26a4f31bfc56288791f320cf4076851b0bd6120c26f84d3002e225c93bcf4922e149a658b8dce958b1bfc0048ac50e8210f2562c879158a193c4489264958b1bfc92e8009087212cc39d86db0d5e0a5443c801f158a17c41a4819303ae0edc8b8d04f22e1499654f8ac7113a2b2254dc26d10291bfe14a8879003e1bfc54d8f990a360d2493892650d5e1b6c934883aa4cb21e454d8f99067a225c93292758c9e49ba932c8791536146c00492650bd549ce5548ab31472287c1bcc27506f10ece5558ab514420ecc51d52718d6a2cb254dc87924ba2a6c327889124df497c564526d889a2aba935c29510f217cc41d834924d32104698c1d703252a8e6988aa30d3e2a8292fd25f1585498e54f8a750b022a1a16dc19303ae0b6c41d525f91422a7a6a5cd4b150d) (ReplayFast.packedGroup 6 0xf941e6801f001634b4280845f247e4abc32f85b30a9a4aac42d86ff104e48ba957cd37107e16a40198578a47f4b846bcc5b31f290f967ac8f948077480c3a18041086e146c21a92fd25d21b6c16d841f0e221cec1f283cd003e0954123800b08be00ec66d92650c9a4b4440a854d09d2018491f8a870b1a2db266dcb41051a336a01dd2e9079a007c696851b083e4b842f585ed0afe151c419882700763f242be8d7924c90f9697e92e9077a4af41f24b3f850e0c4459f82b287cb0b6c97e8743008210dc28d83e5104e17ac9178d2d09be134c83b80eb23ff3d2400b43e58e861cec020851b07c935e62da8b6d958e288455a8a87140a113491e800d16d9010694e92fd25d21d0c36d86cf05b61c448ff83cd003e41c46968d790e821cf4020882d104e20fc2f986ff1f924a6a020d29d00824abc937864d25354abe31e92e9079a007c6969071063e4c345a0843317a6002c2bf828d1f92017c937864d22db4bdc8b64041a5d20f3400f8bed1a5a41c494e80410bda20cc37f8fc924fa4a6a68ec2ed1a394a6e5298abd14ea2b0c5108ab5150e28ec13b929aa4fb15f42b985b11edd35e697491ff079a007c69682db20e2091c12a92fd0e861b6c20f8d79105a209c2f585f30dfe3f2493e4d79a3fe4ba41e6824704aa4bf43a182db083e4c2c6bc927da4064a74388873b24ca193440a84e91fa74c1c9724d7985b61d0c97e91ff26164c243a492e923fe0f3400f8d2d05b641c412a92fd0e861b6c20f87111af24c3418e927d09d24a0433d864d1fa648fe55c8ab1146e2a0c500869f255d3f4e53a8ab5150e4c1c2838fd3247d4c3615982bb10661bfc2f9530ba5d20f3400f8d2d20e21b6c36780410bda20cc37f8fc926124b5e69685ed253a107c3888bed25ae49945b084e9097210e400390690d1a15fc972ca53157a29d45108ab5150e09dc34f876ea5af15f42b98f6f0b5e49928ffd2fd25d20ef48ff882b104e210495e93050bd547fe97e83bd25d21d0c16d91ff260a4b5c9728f94a5af1cf40e987410fc60c6436785ed25ae3e545f985b925960b8c41c883300814b5e2f685210042010496b88330b5a422c89085690026140c27351ffa5fa47fc97483bd25794b763269264a3ff0b6c83892fd077a4ba48ff920324ca4b745b053098e76480a983d2f914e947fe3a192fd05b60ef48ff83e524054c16259840d08714b5e2bb92d725250f963a192e925fa0b6c367804110660ef4010926509f61a3c1f3816707ca205484584df260744842f651ffa5d21b3c74091ff0afa4a4c83b802105b20274834870f0b86136434753019e8a32c297ecc8525f94bfe1198016a5fb1d0c8b892fb8e824a8297cc583150d4bde55e8ac3150e2ad422685070d3e1f0c68252f580c60112979cabd0ef22b0a978ca4907a627b28b6ca6d14c6289c53589f122da29ba974c01d1a5a4a32926c27706be0cca453c5ad24dd010641d85ef0bd6010483b474385b6229c28d92b70e8621e491780f5067a03b444b90770bd649341dc92cd25ca4b5632f800b09ca135c21880171e9249ba966c65700414936453851b0e8621e416d922f01ea41dc2f5833d112e0d1c0768349256e107c96683cb1faa493400f82470016102c2188411002e08cc86991711d2e1c440d88f8324d54abe0e18450a1a7146c32690212502434c95752cd90f2146c8b88841107610440055077881a002a3a1cc85114e4adc28d92d5259a4ba41e69077003e09443a1926f0c9a4b3c90185b30a9a1bfc917882f1d2e1d12977c287056d4bae5e68e5ca5d349bc7ac874aa5cf34b42698688a5c3146c97385eca59b4b5445392b7083e1c4496692e1079a007c12a8251048e1d0c40a92d10c9a12e421d92e925d6438c37f8deb25db384c93552eb914e4adc97083cd003e09541288743259a091c968864d0e8e4ba628d92c9245e4b9e37f854ca5c34b3496a88a7256e0ef497092e58c9e0082970c8a725aa4b347ac83bd256e4b843a352e395562b245438dd5156a2ffe2268bfea5c34b7434783e700421f6c40a52dd89f6008296dc31113914b3645392b7259a0f34963c01f04aa091c96352cda5aa229c95b82db083e1c4496692db0a8e4b7432f84e509ae49f493285b7102a09ac1ef8dbd1592373c510899d12624b7e5558a53140a0c144f052dd8b52499296dcbf324c94b3695b851b24ca1cfc4208ef91fe22fcc2f585ed0a8e20cc96652d9908e15dc5c6802125af028c22a800aa5ab4a8445392b707921d0c1238255003e0b9428d92c725a245c439f854d175a1bfc91792d395922aac5518d459a8a29845108dd518c54b4633d8814a593209c41792d0a56f007495b4743914e146c00f801b04aa094469685eb0bda20bc41386ff0a9a4b2493785b30b4e1d0c968c70f259f102c22e52cd9a6e16dc42a82e3259700ec05452c9914e146c00d86ff0a9a209c417824704a2095400f92c70b66205425c843b08161c3c3a352c7902a4a0625c84fe914f4a0495c88a6a58706c411952b990f22242453c8a725020e7c94682db25864b1c95c4fcd907a3f32963d27500414b1643c883aa5870b6c94088a7258621e41cf928d2082107c388873f087a11042938021002a17cc2f5865709ca06bc40a826d07ce0edc6dc927d249635bc066926aa5870e7c94692bd257321e41cf8b0920de17aa578c1c315e1))) (q (ReplayFast.packedGroup 6 0x4c5e30e926ea5fb00ec25f843f25b64c5c36786db25f9347655a8ac314762a1c55e869f089a1f0c13a8d1ca6b74b348e75347851e210441d531d85124d1a96dc741087510fe167803b263a10fc96d9202a66f09341238232a5b74c7436d82cf10f24b6c2939359247e102c206803b097e499430e8017266e4d3629388790bea0d2419e8233101a4d32753c3c1051e3a9a9acc411081a149c43c877125462b4c1a4930f8bea051498753578c364d56616933ea6a7210c2b95351851e424a9a7c1fb0ee14ace53a8a8725864aca9a6c233255a200c2738020a47f051491f534b9086458c41d4e719ce229ea9a4cf6f0ae94d1e14a81b0a5ff0a2497f534590f24a8c0fd8d5d0ee212443f4534382820082992c32707f510fe57c82d787123a4a167c03b097e0b5c36786db059e21d4951843f25b61d0497ed3251ddd10fe43a800925fa10fa9a0c5d3233213943f453358a86312a990d265256f30c499f443f8a4e21d40038493256d0b3e16b86db007612fc16785d5028a4c8421a92bb266a1d0439e843f2682193c30e861b0cea008400b824d048e08cc9a1839d077a4a6a9a1cbad16820b929a0c1450cbe007c1e48c311f2910fe3a081450baa195c32680211f2a10fc1de933f953e4cf6561933b915a298299cca211dda281299ac2d7059e051401d85d5266a4ce430d865f003e30c41e45339a406051493293378c9e19dc9568020a66b0b3c0a286570c9a008494092ad1b6d4cbe30e8016a65705144218657128a008412a870ea5b700ec98d92da887f30c417242cf85ae1b6c01d84bf2642001c293840d081610d421f85f510c220cc4138871059e4cbc39e87e32656229c7ca92a125360ef41df8bf300421a0427348a7914e15ca995d3270c764cac172831521664cce2dc88dca65f10fc2fa931190e2480a826c2b905660c4c03942cfa642149c206803b000e10fc2fa8871104e20cc43082d7086a102c36d84bf0bee107c388873b0e82499430e82cf05ca4cac99693110afa16bc826532da65a4cba998c58325654cbe5388a830b064cba996d30726594cae7e48b4100e60c7415942cfa4ca187400b85270bee4ca4995857f0d061a04167932d265f29c45278ab915062ac450e850719621a7c13b8f44a65b2a1c5108a75060e4aca167d2ad1e4215f40a082cf079209ac1fd835d1f574ba45388a4f1402287402a830504ee3eaa974ca53156a28145108a7500aa0c24974923ca65700248b8826b077a0efc1058021046613ec1f08690a6534a2c8b853278232046c15c532180764b6c99093258c424c8e30b926ea6270074989532180764b6c31082d70c2e1d04932531f9482021c4f652db989600ea945c28725154b0e2ce858513e54ace4b58cb09fe309f445f474386264bba16bc03b05ae21d47f881450ba61d0c98b930f15a53fc616b887505b600ea668c28725b50d961b5836514150b6e25f84411df210ec28d86230bea001c16d42d78076376430b85431fe2051498e8cd100763764310861705ae49ba869cb4105690b5e7f88657028a00ec25f8f3b1bb2146c2a1931d107e15e4010824704aa251430b92810baa469c7a490a321a60b5c1724ff1a63a4acc01d84bf1bb2146c2a18621234e185c77c843b000e002421f85f524de209c105873f1fe24c7c135885b17a60f74961531f95460f24172814116ae35165558d4515914c7601d8dd92637188498cc61724c94ace01d84bf1e76376428d8617003e095412882471a5a4a0498b8007082210fc2fa88270e1e4aca98bc03b262b12fc21d5311a6224a4c2ba8d2d02824c4e00f83cca62315cc2ba8827224217d295bc43f0be948fe00e813d1a5a17d26ecc03b1b0f12fc2204cd18cbe007c1e48bf3079910fe08782db827a03da01dc2db007621d421f8dd90d9e4a8c6c38cd1086a4adc91f90a9001548fe43a8daf9612002a6c3cd8707120e2c19d801709661dc2668cdaf028a10fc01d88751bb21b3c9519305247e139466892bc9b5f00ec21f93051b5d4bfe84082b89bb310fc6ec803b1df23a5491f43b387662b0a6eccdd90a3600ec43a92fe9bb310fc01d887505b60e7c9468cc51b5e376491f930f89ca008291fc87523321db441a83490be5376612a8ad3001536be43a85eb0bda20d41a48770887f10fc91f843505b64adc01d88750d9e4a8c6ec8875254636bc0054cd18e82334291fc03b10ea10fc36792a305b648fc97ec1451bb33764010523f807621d421f86cf05b642d477b4daf90ea14a46d78020a2eb04f400585290bdd3bde982923f087110fe97e82db007610fc95b8875261645d4003802109ca3bda8bac2db007610fc95b851b10ea3be42f980f70026004485191789def3bdc8ba843aa617146c97fcef90bd54bf601d887504aa3bdc3a152e984ee2c5221fc875073e4a343a1802120e217ac6ec84e5087e45d600a9174a47f00548bc474384aa37e48ba403b807621e444882db0e8600ec43c923f086a48bc972c0f5001548fe16d87430db600ec91f92e925ca1d049828cc50016149c010927525554b9616d87430db600ec91f92e9257a21e4584906f25554abe95e92ab90f22c2483b85eaa47f21e400f824d048e41c46968cc50be6002c19e80ed08664bfa854c02109ba331643c85292151010643c8cc48077321497e92e90e860b6c02084350a3610dc01d87410e7a) (q (ReplayFast.packedGroup 6 0x4bec0784f9581e21cf43a086db0d9e00ec7778c4b260a004c00a93871f2a20c441988271fe6491497d939124de45b439e8741253a4a6a9d7cfa506d63bb29c8c74106320b7c8ee83f2a2db16b432693029fe73e544138833097200549828c4b0e7a1d0436d871125420c7c15b8ff317a64e448b68fb124dd45b62bf916d0b794e4602f80c907f209bc1218245250a002a8b6d3ad189a1bfc2f6863d22d94c0e98185769fe70c7c9c890b29f2b4a7425c801500264c14625873d0e821b3c68892fb275e3e5441d883f10824a6a7cac7410e7a1f8c94e85210a523e54230935f189a3fcc94d53afa60a34443a086db0d9e0c7c15b936b105614a40398c0f01920fe41378243048a064c83853ad8b722f4a9c8c31f056e2eec05f8bd2a6f71e248785371850e0c54977883b030e2722994c5070b0234828d8c2b905660c840394d11907217cc7648d1081e303c48d8862118954b765c48cb0a36303c493286171895414e8f08b429a83070c6a04e6981320082078cc8501e12db62b2883a85fb148432685ea81e30bf43888e6901e2480c39d8b6d2362414c943cac7157a2ad451d8a870d3e0bec2c6844d25b946c65b682fd24061cec0788e690db61c44982843900264a1c93285210c9a17b42f586ff224234444138bcf0afa15fc2218ac7157a2ad451d91b10d3e4b769c8884ca50f0bf49018b6d0e7639a494e87111d43294c55e8ab514763a1c13e81c30d3e4dc446f4b6d85fa480c39d80f11cd200ec5b68ea120a7414c9324ea1a5ba10e40099305108e148494385ed224234442be82e708be007c0e94b6d85fa480c9bd9265086e146c39d86db083e1c449948ac714a62b245438a21060e16341b58277109a2db44e685b51d414eae40683f8a75316d40b4863d0d194d967ad9364a74f16d4848537ba4ca0bf4901843909724c1439d80f11cd21b6c367803b26f64e965298ac7157a2b2455a93071d0e288413b83071fba4e8e4e68cb8a6f74dec37f85ed0c9e45c41438311004209a440a908d1bc24dcc16e50a5956a29d49838a871d0e14e48528968a6f70a1c3a185bf26f54e86270845ea73f2de472e5053a0a619342d386ff25c248bc69684db26df209c5c64b3fa2ba1a320ebc529271d03c673482fd0db61b3c01d801d003634b409d92030e76117c8d68ba326de10dc59f81d722e2499428d865102c23134078868d101a2d042da832707f14e767428a52967f0074696851b1d9220cc21b91ad0e761b6c20f871122e22cfc6a392650ca20584346857f16d94dc64d28c98a6df0074696843909724dba5d1c52117454dbe6269264a35b20ac4138ec88277050c09d4ef793a628144ad8e5c827704ec2f64e879d0e29d2626c651273a17b2078cec9106617b462680f10266005c00583f7043e064a734c2fd0d9e3bdc21b92030db600ec73492650a363fec43a9171235a35749b8939f18c24dbc7a4822304d619fc1fb536f840a4dbc13492d10a994e7e9c58de503ea0082734c2fd1dee10dc901926510ea19446308e69026620043474ef785fa480c43a86cf260a10e477b87690ee212e43eb81ff24ca19442f8939d82661a3a7fdc8751ff54e6e03591e69ff712447fd539984ca08ca7fcc87509223fe29c1d3830dfd4e1e43a930508723bdc3b48771270a004c0029387003a1fa29cbc10d1a214e5643a84910c9e17aa7f9c83910564d9c7f9938f80424e3c00552c3a5862a0c538858714014b0e9618a630b2227c29c9c337066608ec0f7537790ce4dda6cec10d1b394e464e989a522dd4e3e41c882b03920b9a9c6c27d1a5145fe5358a6322fe299a814c11720514e2e075800aa71300846ef800a85fb30f417e538790ea03dc0ff84e50be14e163b4824f0ee14e0e00d87e91cd14e062838f7885fb0bf4901537fa61648bc9b1854ca6fb137c696537b856e0ae455f83eb0d254de63289264a6ef0dac19b42fda24a0bf29bac57926e700cc00553718d7207fc6ae4e6981ce03c47348016a6df005c9b6c06500154dae2f593630be5449677c87470faa1ac48cc4e699cd2002a69ccd3922490bf617e93698a3610f29b3c2df001607240105363827e1bfa17ec2fd187b30f464242fd85fa499421d84b926c54d962c689f2a6c719443a39171257a4d863ee91b984d220525adcac7150e46e451d858d160e0bec5ad52c980421f740e792c8a6bb195c32c88470fca0084762800aa5ab211c2bc42fd85fa4b1a63bc0d513b231dc06842fd85fa376493242fd8076107c38892651df210ec21e92d509724bf42bf85b5158e28ec8dc8a05160e0bf45ad52fd8bda1a2c09992e0a5ab209c4198ef9087617b400984b922420b9c3a389510e021bf40e7800b09ce03c401052c79df210ec25f85eaa47f068450f4c3d8c4230f26ecc617187910fe00281ae859f0ea452c403b8e220e9c01d84bf059e21e421f92fd0a4e10342089359247e376436d84350e821cf49a3935d00224b1c01083cb1ae236e431d864f0bea0d1c41d883f1a3b347451052c787724cdc1c492a09bb300ec6ec86170c4249bc1678879087e4bf42938411007637649a391a70a92185c9ac923f00124b1c1e5837d25aa4c740d8934d863e0ad296ac03b1bb2469c1678879087e4bf42938411268e4d6491f840d0816185c96383cb26b618843118009000e4b549a6535f8c9e139a9aecaf9002e) (ReplayFast.packedGroup 6 0x16ec37c8daf10f21b3c448834322e212cc8dd4daf90f235a46d788791ad22f9c43c8d692647179c8928354a5c321e47fa85e716d935a614a8d68a24b0a5c005434390f217cc1a1877096db0a545b646f98df21d1c078887911221be436786db224a4da407888790b760a5441d803b26fa394c2f98ec9264607dc1a982292776212497093bd89ae139440a53bb852a21e417e865727754c8e0768295002e12e49919264a6fb21e414a85eb276634b49be81f709a60d4c1148814a7774a0497e53b390f217ac2f784b324c303b400b51258b7603c49558e5317cf331400546f981e221e401d92611b4a3edc5f391250df20a5410180211b1f03cc1ad46f9a4c21ac42dd80f110f200ec90193b30d6220b437c88971b1e1da41c584b3002d4ece0058879258f0a5c41d527f8b7603c443c91d70712225a930c5bb01e221e44a38be7087a3be421d922f198a00540da800b052a1ad493f889710760d0c930527f8b762f9c0788879258e3be47648947198a002c21d8015036a0a5493f93b2a7730bb4006808717914ede27084e50e1d4da69b480f0a76b0a549d9536990f24da29d9c6b5216e072c010538783ee064a9b4c891240516ee28d85bb08794c0e5558a2106f228ea2ddc51b0a5203c49828dd901e221e444885baa5732ad45438a3b14c20f4c50245bb906a16ec28d86db1dde12e4290917d08c24c143a088390a0a03c44a391d30fc649bc626935f25c24abe55e8a21156a218c94ccac3147609d445f517d8e7a10f22ddd36917ce16ea61ecef311b516ee294800b01e21b6c61e851b24b64c1429085bb25724aa441c88350e924c8c5b09170987b30f45f3cbe7261130f636d852917ce30f400580f10a364c149548439097200540098521107220d44a3803b0e9245f41d2932316c145f641c887906aa178c3444c3da4ca2f9e95c80f096db080c1ad494781e221e401d8289187a2db425f8549234e42044a392fe96db30f428d80f1051221e45b692af17ce151c42a884f1df20adc41d8cc5030e002a5f3c0f110f230f428d8b6d051215340338be724e2002a5f3cc3d0a361534033909101e221e45b692af051200ec77c843b258e45f494c8be700154a6641f865708be4a647b7857897cf2db420f80f1187a21e45f3851b255e424401d854d1df23fd403387111af22eec93552af85121b3c36d8437107621448414b6d81e221e461e851b255e151c9818ef908764b1c662801509724e1c3a3800b0a3621e476482890d6a2db441d85c10df2197c00f93b115361d2a9d8c28906f649ea9c3cc3d0a364abc07888790a8e4c0c963843b09723be47648be7270e480c327802126c245c29c3cc3d01e24abc2a3874726071b6c21b92fea55f03c443c8be724ca30f428d854d00ce01bc84880f110f22f9c01d92af270e4ec477c843b258e3b2425c800b0c9e4c0c01082691ef54ec601d80f1187a21e45f3851b0a9a4abc3a553878a3615343a392af80de146c1448879086e420400b835319d207cc0fb80f3255d30f66258c3c96db14845b685eaa6f721542dc8d48a6bb0ae406582b2a647193c97e4c3d987a10f2981c28910f21ad401081cb03fa095c1ad86f90bc620ea97ec021216e37841228814a5c300840e490b6a5a7178c1ad52a981e619442f64c3d81e21b6c61e87411b7221e45f392a0a5332eec18a813b26cd42de9548020987b03c401d8c3d10f22f9c36d8439002633148b8907785120dec7b890b69bb33fd40054cd5a3324e143f44c3d851221e4259839f21021b6c1a98ce925fe03d438681f720ed03c61f28c3d01e2376466a8f838e7e49ba6bcc13b015133566ec80f11af2146c1f2803b25324b6c77c8013002a12fc7c1924525c216dc2d48855109e335496992fd07e933562f585f31d92374432f800519aa007c3eb9322a5c3146c2a6804726d6209c9818bf31c2634e49709390a607146c2a6936b25a721d49694dcb803e372a7c1cef925b6004c25f8d11002a146c20f87111f060c7c97d85470b6e16a442782b7139243540c38f75107621d49354f83897e00540098ef9083e2afc7c1854710aa36f27c1cd111f06146c2a6806726d6209c9bd93030cb2195c22f8579014e0c549ae537b90ea3e0c3888bad24d54c8e102876ca5fb379c6b285ec9a2320cc68852fb8a36153442d882726d54a669378dd981e235e41f2841f0e22376439f929925f63d648b652fb8e7e4a8297bc1cf05bd4a662d9883d17a64a826ecc0f11af216cc79c83e51bb2146c20f871125324b6c77c801309721a4c9b592fd104e21d442d80c71ef63d64935529987ca1d128b6caab14a62b247f9cac314424dec51d4f95a6e6422a6bcc43d07cb0f94438922d07ca21c462588908bcb4bdc53a43e581e21d047ca93231f2a10dc28d80f10e7a1d0436792fb1fe64a646bc854d270e0f949d885e522da4bf493752e19d864b842f652fd8c9a4bf29d8cd390a3635e42a69387104e011c39e8e1327214b9e97385eca5334a649c1c5b324dd4a6628d8875253234e47fd85010a9a011c9c18c6124de1a4c326816927232a1c55a8a21147628140e1800d05da021c2c78932a70f146c9b5922f1a5a007437f45e5a13a17948e752fb9f2a10dc07886db1fe60c7c5a082bb0566151c4168bd2a5c3196432b90d908be15e28b6c501003a135c9704ceb90ea4e147fd8cea9fe7))))) (q (q (q (ReplayFast.packedGroup 6 0x4aac2f690690d1e12e4280801d01ee4a846ce88550d1904ee20685270bd6209c419886100124aac2f6840b0e221d0439f815b15fa006c09d81d317460b9c75044319a7e287a0adc40d0a4e17ac4138009255617b400390690862366c45287411c26056c761854d10aa36741fa83f90452005a6cdc5b30d19251e4a38d9b00e21034208909116b600ec89a926ea5af01cc4e45135a5c64b5c20685270012001c986801b083e110457e80130be6344441380150e221d140d792a1226a45b49bd8bd2a61b1934971863d0e221cf42f252fb863e0aca971d26f25ae007c2188501003616cc97d8692a5af49ac93752558cae495286bc84121ad4a9627287e6a4d7193c6e8c6510041251e6cd894724dd34fe5398aa9153a19b4501494780e2103429388790be603b47648d9b082242445ad803b0c9e193401092a11ba2251c208841f0e223a1c69f526785120dec18f8dea9a7f2b246e78b0715562af434c8863268e4a9446f883d1a7d37ae1a9824307e5251e36d84332376251c00b4dd1800e16cc218854d25ae07cc00b4d9b990a37ac6cd8b5b0e7e1d0431e8071081a1044848803b083e1c4494e88a51ba211040098a75157a2b2454f8aab156a373c3bf860922622c1c54389e50cae19646008887004205b41ae905984d20fda6e8c8a5081a149c004800708621d040ad8dd10e82107c3888a53157a2b245558a2124ce28ea6e8c84117e60c6470c85a91ba237142f9883305c1056e5a0831f20b2056c0d7930c9ba336746e84deb90f222446f5509190ea0d0a6f5cd9b16b61cfc3a0807108221034293803b083e1c4419588790be60d0c55188631bd6424442a884f268e20ec1398289068249cc6e7899311c63a1c65285b11aca0fd2848cd9b212222965648a9f114a2982848cb5b0e8237ac038840d10f2149c764873f0c7a102c003871114ea2b245558ab522622a1c41f90dd0af137ae0388b5b0a4e103443c841106861cfc3a0841f0e224d1c6f585b70b5249aa6f5c071081a149c43c85f301da10c400b841116b64d1c76483430e7e1d0420580070076107c388854d25c637ac564926b21223292971c879107e4d6c41d826703e643861a0931d046537ae00b91bb04d6438442883f29b373214038840d0822194432780211ff600ec5ad873f0c9a1d0429380070e22218c6cd8deb15fa17cc419882725c621542dc8dc505c23a82971c8270882004c551923510b64b8c0b583211a894b8e4318bf31d4137ae39f87411546149c003841f0e2216cc2a6937f25f61bfc6f58693101a4b8c6a28bad274e49aa97dc40d0a4e001c2a692fb02221bfc6f590e1018e05aa971d02921c1366e038840d0822194432780211ff6193401d8b5b0e7e1d0431e85270e2221e42f980ed1b3619fc97192a7a54e2b228efca6914f6477c55052e3883e10c400b8267102a1f049714d9b881a149c43c85f301da194432780210c9a1cfc3a08411083e1c446cd90410d2616e49a3926aa5af46ec87092c9905a0d4a6cdc73f082200242d98431268e1a4c00b81d5101a20046cd4ffb90ea4e125adc07116b63fec2068527262217aa7fdc071081a149c5ad85eb10e2002485a92ab0bda001c834803b083e1c4493291710d1e1a347fd84b9101a15fc81a8b4107f20ba49648ac715922df46e752c9881a149c2f58827081604ec5d1887124ca001c834868f09f61a348b88833001242d495584350e7616fc6a392d69ff70fdc406868e96b701c42068527000e3fec5ad88710be63b2481a889896b73fec03893692406218443a92650c9a4ecc328864f083e1c443a392c916b54ece8b887110db610d4219873b274a4a2c7505369a4063fec038840d0a4e001c01d85f31d92374481a810924ca4da48b853998b3e299a9becb07156d0b3e1678a469d8f211476353698c9e4c8e1fb92fd84d200827fdcffb11320e0495e92e1a3f62b1a95ed06525632b1c455ca9f1156298292ec1a114193fee038840d10f2149c2f980ed1d9200ec901926522e24af41348ffb26c212e433f91bb07ed3fee3a386db0866005c698d171257a46ec4a34d2d86e623225d3c24504652b36840835294ff0df44a3c1f327311be65368aad14fe49742ddc50718e10e7e17d8acc8687149c7648ffb270a0082038c0f110f216ec1cf889100e22c242f593b306864aac6968ef9052a49c40fb801f0db64ac21a1c0f109664b6c43c803b2542002c1be8d6880e303c443c85bb073e22441a18e531d92331431e803b00160a549388071254249bc327864d004207f41a991bb0e8a1c4421b85e5a60e1792038c0f110f216ec1cf841f128e22441a18e53198a002c14a92710be603b4764803b0e221d0496d843d002a12e40da86f906a60e94038801f09ca195c6988815105206341f48e1305be49aa37cc879065607f40c88021268e195c9398dcf13262d3455a8ba7150d0d0e01d80f125c20d0c37c8be6a5631b3c698527f8d9e20ea698d3471a6101c697e88291c2601c42a68d3725612e6e4ce827505da2e6a1a1c03b01e24b845f38ef9007603c4970839f0b7621e44a386cf06864c1489284b30bce0d6c68091bb03f6213c7c581171ec936be3f4873d1df11be643c9322873f1be42dd80f110f200ec6d7839f23ae49fc1be9170873f00ec07886f91b5e4b849b48be710f212cc1cf8ed9237645c29b4c03b01e2) (q (ReplayFast.packedGroup 6 0x19343288021250e0f04134828f1a0e141474386170a9615442da867d25a20fdc127837b25c73b0c1ad4d07956a2a1c226858d18e2341c4bd88ff0f82256c4d289d5102a326442684e903b611ca90ac3b724294b2e1dc9058a567146c2bf8acb24ff185c2a5415b82b6499293bc54b0aa201b42e0512391ae247c131415b82b6146c1058617173a2c242f5854b0aa216d476190570dca06ac0d492610e1905fe0cb8279037a05fa83bc48d0041418e00a91229f9f16649cc415b82b649921a4cce906b20934103415b84161c440ad8b0922e23f3c5b084fd09f6418c20c80ed002e41dc1a44fcfa2e2056c584820b0e22148417e8d870bde42740768fcf0afa415c0208f6e9f9f20a442386e5032a3f3c0d581a9002e4986243800a9f9f49dc6ff8ab514ea28ec5108fcf140941de0d59076a0c746ec415906324c217ba93bcab114e2287451b8a0121230bb47e7c2750386243a6c3c5af1e852e8e11683a482b7082c38886190c3a005c8b891bb1b0e418c1a481ab20ee056c07a8adc869345c45d183b7250d056e0ad86e5069220d435685f5092e137c27d8f489b0f186430e8017041614847e785210c3246ec30e8017105220b442386e5034e06ac4da909106b20ee407a85dd1b0e002a7f6c4fb22512e8e13591bb21220fdc1478fed02c23e141a992cb03ee08845d182e6a0c720a441688490dca0edc0d591029f9f418c14481ab168641dc07a894f00663f3c2fa50638a42186430e801720c615cc84e85f501ea415c020883b068e4242831c6190c3a005c13591bb24fe1a0c2d783b72649361e6c3841c9f0714842fa80f503ee07cc0058d8788aa0f9257ec22d06ad1d2618f89c8841700ec1058071097e367430b86211f050f96293802101e617d2105c071097e082c310844100e2082c30d887100761cec990420b84164c64038420b8416361c038420ba61200ea078d06315f100ee57e8071097e1104038803b0c362bf410584bf1a7e2c6a065c83f0af900ee1058071097e2bf469f80cb07ca102c2938009000e1b6c078803b0e9249dc4308833104e21d498b863b25424acc94d8b4123614ace18c8bf305be1a0c80581d297472e8c0e9527780e212fc0788afd01960f94293840d041634fc003803b0bea043c07b80170c76007409992a1231e21541fa822907f1229e427918e8e9320fc453420b80e2082c30d92b112a61d227d5cb0326b9082e901927710ea209c4308afd01960f9400486db01e201c425f85f70076107c3888fab22e2499430e801704162d04996420b84d60fdc11986850416093c7a44fab8816149c25f85f7083e15cc2bf917124ca16bc93f835d16823eaa93fc61d0d063d3c00b5277a406032c1f2840d0a4e03c42fa800700e2043c07b813315fa12fc00b840b00121b6c01d871124ee2b4c577880304460fdc8b852778bea043c07b801b003a12fc00b841f2576082c3f5927722e209ac40a823309d22d047e95277897e043c31d8017224215d4340927696b721e441c85db1f09032e06588790db61b3c57e80f100e212fc5ad8eef260a001c293840b268e17d40878017269e44d49ab927ea5033a1c95c527f821e18ec431904d156a2af45108e87253144d684082892361413641f913a96b7032c43c807116b6186c9904b5b8196480a16bc68507ed032e3a0887915fa03c403884bf260a10e40038527081617d4087801701960b5c5ad40cb8db6420497f8289209a420c03980cb24fe02f42ba884896b72bf403884bf10f24c1407884390a4e17d4087863b0d9e005c2fb803b083e1c448b8826b237642441f980411fda0ba45ad51258386289a848c26b23760fdc1f98169064d41a627d935e95fb01c430b8b1b15fa01c430b86210a8603c425f841f0e221d0479d91cf20d2209c43a88a517e64bb2834cafd01e201c425f874125b6001c77c86170c42469c311851b007617d4834909101ee007400d92810fd63d244525091a122229286ed2ff05120884566509184d646ec1fb83f306463592834cafd0e823be428d80f10bea01c425f90a325b6185c31091a700762b4c5778ffb0fae200c111802102660fdc4524df78d2e2fda2eac69f0de1056e13591bb046503c603884bf02b603c42ea8d9d8e7a11022eac071097e03c4220815b00e212fc0788d3f163600ec36786db0baa3bba58dd35524dd175600485d30baa186c33a861d0c9e19e493592a1002e33543f18b1a9a7f1d0422040f182b601c425f85430a92188430b8f8301e220fc32c88a524de4b6c00390dd1bed03c603886170c42469c2e985d5097e00ec452926f01e2372c13590a3277a4a0432f8f4902721fac1fb82230ee134c655a8abd14c228ec5298af11626350209dd1bb06ad03c603885d70baa00ec21a91a7027603c258dc26517e60fdc0ea822304ad056e038815b0c362c6c9aa4ba7849e092c8104ba384962e9a58dc07102b6186c4a992b0928f0e2458d415ba4ca480c03884bf15fa11040ad894710c619349d98071097e187400b86db0ca234c257ed31b00e1251e0ad8411001201c42e985d500762bbc7fc8ffb24d6008409c894722f2088c10f8afc96b74acc5634afd87ee4ac24a3c1fb15f249920adc071007603c425f84390bae17548d3813b827644947c2413b852a07dc1ad4071807601c400380090a4e10342088b5b212232144a3813b24de) (ReplayFast.packedGroup 6 0x16fa9bfc42d14a90b062bf82c11b814dee0b483faa64b1adc24989bca61303b443a92ed26d24ba6089868ea567122c7fa514b8232005a584c2971612452c010528790ea455c2458770a4c321d435b84931a0e4c241f2523781da17d28abc28922ae005a2ecc875106a17649a74d8789fa361a84dc36b2135478e43a91e2a3ef148443a80f5052e2c245db835b0cb208040104df38d720a546f951e39fea35a424591baa3930a5c5844ac183f22b027fbc8471fed44f614490811e4143be5818896a14b06640f35035845209b2790c8751e413e563ec8269077244f41fb4f2186aa0d4c0768f209f0f1e641058d86937f1adc4df4f2396820a1c1db83f106a63c860fd80169d531dd43624d878f32122c30c84c49a0b08848774b1590e2186c8e24ae5870222624f4c13311d704240b541db834242b2016c02d10e2480c0168875157a21c45648ac70b8a36d44138833105e00ec388926522e2227458a928706222b944b392ed03b627a46f887b7002e379426281a924c1076e15e83110fda2b1c55a8a751a0a2a1c4758e8716c21f3432781db23fa01ec5d24d0594ea166491b8d05140a23d418789d519712c56016887122e249945648ac70b8a36d443c8875106200ec3888a211d520dac13b83071b0e4e949598fcb109a011c58a4d878c9a361c50285a525d2169c2a54d0594ea166418892370c9a2814887868f061e0034845814917c701ec05c4bc98b3216944f84ae5862213f440684fb168247f41f94acfa3fa0b824b3c01523c522a627e8016805b00b456388a91e2a2b0c4b392b093d3019c7e5498d803a194420c49678f4e4c92016c02d24051f3e3558493233242d42fa810f1f19192604a800a89eb0a1c37282b710521ab43578f9485ab1b643cf907c8583146c567415b8b1a11341608be2805b056c01d8711005a1aac3ca8a5309ea1b940ca81ab035245e42458493002e4784005852901d6018c41d804505aa01ec5638ab51476212413e81c305f6025c5e4800d140913d65648a530f2a1aac01d8a2124ca09dc1b586e5158e28841838d070e2206544da829f1aba24a440087d9139a008442686510afe16948b8812914090b5616a82b5071e45c2252c8471a190ed645e8967076904be3518f8680e30c1c18789e8805b1fb40ad8711253a01c493291710cc62ad45638a5315922af434f9287057a0c447908a87089a163447587cd0f9e04bc01684a5140a05a48fb8a751d0e076c03d812d024e022c0668c711a52011c4bb8283214a2e2448d842108523ef445791c90c2207a446541db8b1a113434f8cf3169625dc4bd88ff037a2e247ee895b13aa4334142884d03b611c4239842115ca13d2252c58d061e0034042884d139627544ba88f50aba049405c402d950e163455a844d0cc6171445e88d112ce26344768649094a281401691f712ee25ec47f8a751712256c4ea8f23109a13d423989a503b63262252c30f001a21344e9895b076b11c423984a509e904be543858d156a11341888287057a0f3c1d383b5023e04bc095855d12f623fc4d289d5193221340db830f05ba0b7c5028095105605a41fc83f504d209ac81a8b4100424bb424185f291d72a1c2c6844d0d3e33844d089a7134a2e2447f89d3109a0c3c502816923ee29d47438fdd19e63414141828500f604b44755287956a2af434f8ac7079e1fb49438a3b246e0bec0e18a050b4a003442689d31396230c4d28ae303c6079491c916f251e37ec10984cf0762448a475c0cd008e024429c88eb084222ca8fbc51b0c2e4e9a790c2870a42211c68686ad0d5e1b447ca922080771b5c01d407182b63aa479086d700e13c86388815b24ca3aa45638a21060e4dec8fb89cd109a16942c68a051e422a1a8fbcac714420c1c5648a5306d609dc55e8ab512523f741508505008e47dc2a893a4a3ef193417e8f21213a4ce48fb9292a6f72b245108a5306d62b1c388917124ca3aa494385210c9a0bf46c385ef213a28147b785a50aea169c9744ea99d52499430b8ac714a62b245108a75274a0dac2cc8f2125d13aa62fb929d1a72499430b8ab5158e294c5648abd144228ec6ff8a750d3e0dac2cc8cb9139a277c4948fdd1fc6221c732850b0f0a3aa20adc15b24054de68dd9206a6d3475c2f688390ec60d629aec37d26b708941a9415b82b61e543d587a90f6e201c076917123764d6c9ae9207851e481a9aec71124ca1934943535b81da4d549ab85ef0a422d849325357a5da49929aad1a718c14cbe24b8cc4a65b10740055321804212361a3848d0be94af627c881482b74af40ad9321264b186c448531d87864c6e1e08020a57b056c4a992bca15f0a5c85753178a4e4666249841d2332138c66a415b82b6480a988c5270bde17ac0768487002d2c2607a8b091f0a0d542fa91a725da046c25a863a95fb0df46b6938682b7082c0ad86ab1a0e4c2401093790d56341c984802101e62bf414486e5035606a498b85210bde34042fa848b0926005c83d931100152bf63558d0726120084079931b16da2bf4372531b877645c257ec9b515fa06b298cc31d24514c460a09310a62f41c40798d0123ae17d4424848b078641ea988c11900894c362838cf2a6131f641008d5ca5db186499752d18b5e04a289bd1370359341e24887d72331056e105871102b618f455a8abd158e1a7c93291710c9e))) (q (ReplayFast.packedGroup 6 0x238c4c98969169243b429c4b95885a0ad41598047032a2e5268ad0491a0f06040054a5b863e21d43a0884117e60a1c30685bd106a14a42938d4708c2296c24887d71a0e201c2734a5b850e47f49b349918a42508c2bb460d862a18323bfc521107e21d418f865d0c1a1dfc84e85f50bd6043c8318d91035e47cc8bc800b006a48823bfc521107e21d432e911d019649f44df91890bde4dcc24590630c76046c6de460d8cba0a1c9b8883b21161adc9b942d3956a2b2452d82d3005a1d04551929d0e222aac5298abd1baa2a7c6a28a87089a22943068e19140a1dfc84d8a208eff0c644ec8d148c1b113451d8c8b0efe09f44d089a50856108c46f899513be144c4c8860d244d345618f8a870b12210470c8287140a003476189a1134e26544ef8b6b215a11cc0ca866b1a2a0aca761cc99036e2d5c8048f749a8b294c28d8aa3107e16a44e791cf088642748c48ec31baa35145108bf3214228ea761cbd3175a366e53093ff1475296e16988a5159200b43a08aab0e2200b43a082d308de29d42168521005a1d0494e871114a637546e78a9f13362c1c3048593118a279429e8887008e0d741b58a21063e36f415a801120c64f12237ca7505b72aac2168d4b1332373a169c02d05a6146c30b85b30d12152c403820a85a72ad4016874105a62a8c38882db08de16b45e78bad1a8911be2378ac8820f2e240838cb088df2aac53a8abd150e10b467a899b16d62a8c2c1844d08de13a4a0f42db805a1d045518711252620fc290913b08860b6c52d8a5114be4ffc51c4a5b95562a8c52d842d0efd296e5258a3327fe296a3bfd0d319e90b6e52a8a3f27fe289a169c02d0e821c4416d8831104e3b0c1698d9b14922a845568a6b14fa2acc3bf85ad1f6210b45f98a1721e228c26cdc2d3005a366c169802d0e820b6c41888271d861c445438fb12276110c5648aab1e52434c2169282a1a7264c5a68c8a9e5328fc5368a2714d228343bf90a09b372fcc2d68a8698c3001c05342d3805a1d0416d8831104e3b0c4198aa3253a1c442aa82d31b3631845248aa1155a29ac559938109f610b43bf85070b060c6467a8f791162266c13b8047118a285c15a8cb107c217dc3474ec38c2e16cc709854d17a6152c76192e69b37155401687410e220b4c6308ac9284200b216dc02d0e821c445e782db173a2a1c169caa3253a3ca45248aa1155a29ac5599381085a1dfc283858310820c647bc88b104e609dc02382e105be285c1698748973b146c30b8b9d0b66366c9fc854c9e534a74a0e8ac9063211344208aa314ea2aac2838583085a434c03d8bbb05c24a0c1398f28a1a72d2c2ad81b712ee0b7c139894085b71c440168bcf05b6434c6304107820e14e2630cc61150d2f3e41f85ad0a422f3ca11c573213a4622630d1fd28390b6e3a0861705b63182a0ec55525274a7475050d3805a4c4c8698a87108216b42908bcf2526136c8c450d3a83a00b43a093131eb20c64551929d0e22508c5248aa1155a29ac559877f0a0e160c2168f79116209cc13b804721a6285aa11cac9005a4c4c7ac942189f61d04551871114ea2aaca0fc5070b0610b4a0f912f0bee256434490110b722812a0fcdd5224d507600e80130c32120c656540194a2297ca008a38a7032a8c94e8a49155a4e04559541b844e08b41fb496b8b0a25ac7de54198f6218944484107820e003a9c0caa114d629f4518877f085a09f49c0541789fa2d02a0ac2ed143946262f591890be9504e04382f9058d338e13b8ce295cf14dc02b8ae6a8231ecc0d386e4a00706ac3724a45948a28fc5048a3d200627b2a07c4df092d503627184df265908261128208a8174bb42f75409a5da459c2f5530b8d564c2c6ae5407892226f2a02c49113cd4fd693c93f51469494e2459252a807004c2618caca80311349ffcd4116272c4c8b751c98a5247229fec6ab1a0d4fee0998020a7f304cc37f4fcb896a17d2630cc611f9604f437f530ba0621b92850c27d06d6428216dc2db26154fde6c88d06a79f21ac9e753f584fa25029f9c30713c14fc637882bf11c54fbe5508a690b7629ea9f6c27d06654fae0b3868e86871adc24983428ecf20d407a8767215d4fa66ae883706b54f9e41682b4937f149c4df53e5812e002a9f1c35d07020a8413b8a5295cf013c57341578242055a9f0c6210a3621c444a8891070e2c0c26084b726d63f2a9efcadf0c4e21c457b889498ff208c66649d183f642ba0ecc24b031207624c3c06b1e71185607689d122ad003e00789870c290bc61788c7ea7bb044408982b49d73205475c876ca78b20b44198d110bde42749e253dba44a232a980ca75150e3a1c98052259c96489445753d98f324aca9c3c295270d4f5e14a8358a7ab186c44892e9900e4ba45ec4cdf8d8e2e0c66f53d38a6226829e8c24d06a94f3e13b88e2a79b120c9e684c4995b17ac65685f0a79b1fec27353cb927a0b22917c8710c42317c867889117b234ac086922f1f953d0e2da8f42a7931ebc9e3c39311314f16890857ca78736443ec8df8a78346ec1dc83f6805b00b43a34531932a24a42988940a77f001403952c799864b1a9ddc51b0a954ece5208277141d3c868dd8f20a2b3133c2649158a4ff325440f90cc9f0f13f47c342c18afe146c93f82c0a1db065487651f390ea002435b91f2a74b1a249ccc68f02ca) (q (ReplayFast.packedGroup 6 0x12c49d58841275e1bfe37f8ac8a75f217c2bf8ac91a72372453a8aab1d0e4d0a9d5c03b10b11bfe3048a74896300ec5b2831f1056209c41f885f0bde17ac2de86ff1682122c25b84b10906203c40c82490fd54e0601a810b00e51bfe9f380c90dfe04f41fa4b0f84e6208c58782b48da32aac5028a3b0d2e1c643684991932222929a1c697252710b489d499180762ddc4c882e9063e10c61918d3908622ad28c4c4c32311264601d8859107e26445bb8c392525462625d8818932300ec5bb89911a722ad48c4883f180221641748430a6530dac4644431886229d452992f314423a6c55552f386d628828c4c9910076462419185bd25d3215c914c6651441462643a8b7720c6217c42c85bd105220ac914863b27ee376c25a87d90bea46249fd92539ade0332914c163023604641fa83fb019a4c4c1349342932300ec18f899110bd32a61c7811927cd26462bf803b16ca20fc416882b10520c7c43a90630bee16f491480130f3212d492993f7270a17d48c487c127f603340238ab514ea1c945438ca912d22d346fb8aaa807700ec66089909a3711342798d1aa24f285c5068a15224e283a973c85b25bf03342de500990e2189457c8b03186308bc4494991807621c44c88c310c36327ca0c88910f3a2ecc2f8c10d022610642f884d30d1d30c601d8871005a26446188741267d3f4e051908a979f21c474994191605264601d8871179e264430d8c9f11224ba41188a571a9e0e6c3dc810d022617c4656c68f0922140252bcc9f0c3621c47368b97163a12f46268cac932300b47e9883f20122f3c01d88710e8a488c4c889530c4e16c45ec889306ba2ad45558d390d2e29d452b91f3944219b45024a579426295c6ad88c89fa73f4c55a5009956a3f4c0168e410a422f3c01d88710e8a2cec3138bd911260d74555869714ea294c5108a0504ee402289dcf450a693f4e01d88710e8a3f4c9ea8c9e9fa700ec3a28bcf10e21c4455591f322764aec53a842d1fa619ac54f51f39556433c8e8c5f72277498c34b8a751f3b28847438f9c9f8f21c430d8c9f11222c0c25b84bd189a500a7d2d28d19592f3e01d8b9d0e890b565ce8871185a0c7c736839117c2471c57c91d1045e463416a82b2973b21c45fd8af923891dfe18a84f51a190b5601b8072807700ec55a42d3809e3e9a01dcac905aa00ec290802d107e0b4c3888dc9173a1dfc5e7913b0b5a21d484e8577254230047b785ed0bee28845618a5314764bcc55e836b25ce2bc25cec03b005a0b4c96f926e807700b45ce803b05a63f1c56482d5005a0b4c93791f31f4a4c5c9504fa59a722884529836b14ea2a1c7d28a04a62f16e40b48323231e007484a51f385a60b54937802d266628845298a75150e47cc502530b9d3a2fda980c08713b54b9e4d089df110d4b7e2d6910ea583372455586970f1229d4743842d1ef1488e41f85210bde17ac84e927c949b2934555510f97e64a825a8c4c30f7d1f0e13282568da3068402a8b5085ab0b4c5ce82d500763f1c01646cd8f862af227ac6d10d9a13d27bac2871082006c1df81d31ee9434e1058fc7a4de366e28d861719fb16cc2a542d59b360b523e7cb4127ba0fd216acac905aa4a740168b9d05a61c443e78ea092cf1a2426984b10a011f3e4208315050e49bc5618e87150e4c1c55e844d1f3e228c4d38a6111fe4eb42ad910f00f6422a16ac02d173a00ec16982d50d5621d441f85210f9e488a16ac02d05a62e747e3803b12ce33f43d08f8d0efe4bb485a90d32502478418f82d4a5070c7c93cc28b221d434e19085b900d2059406a4967805a3f1c3558875007620ac4168851109e1f3c4b382d50dca06a48bc84910916434c00b801b00164f7403180eb212a49b6056804499fb1aac43a86e5262e06a48388cfd0015434e3f4930a9f8f1aac43a803b10820c541438d0d05aa14a429386e50352002a794d3731391366e169802d0efe2ffe7d892a09503089c11482b8820f141c21685831bee2ffc4d0878d0f16041a526ca75085a4b0251aca4d150249e493689ff146a219c6aa93f512ed33be43a8013002a122c30c940919592e76169874494b7065402392ee8eff49bc169cab505a621d401687410e22294c5648aab0d2e1dfc28d8b9d25062a7c543844d0b12296c5108277034233bc2db8e191476322c176922699df2aac0d08a5306d609dc2268a0525be0034182892d1316230c4ad89a50eea079c2398cef1bed296e5439221147631dc645827d038628144d482f9010e3f1a3bfc02d0e820b4c55586971592372452988750e2229d43bf8f87179e4c1c7438a5b1e52288252dca87089a3a1c53a8aab0d2e34548698d9a8eff00b43a08aab14ea10b434b8ac914a61c4454f86090efe288413b836b034219b44649329140a0bb45438e4114751dfe452802d05a629d45648a9f0c12164c3a08aab085a1a5c6e48a530efe296c51d827d260131de03683210b6e31da941c83f0b522642913ccd713414886420860ca3e709dc9d74fa59f4a3bb2878cd55010e0be49e5897e9f4309f47d050ed91fe239268ac87510822eb418a860d0b7214a42938d152165434e18f8b411a8942865139125141a49749dc89f0a1370c8c0b485b901a61a4484a81412755402618288c89e5309dc0d088e313262d22761c1690b72034c84a814107e935162168b9504e6) (ReplayFast.packedGroup 6 0x449e1539790ea501a2ddc5830b75274643b89d0a69f21dc9a752f7908a4bda8abc87922ad05fe351817e9e4721dc791494790e6251a9bbc7af1e914d9613b9376a15342a485e4bf190ce2fc2867c86f219d48ee414923aa4af21e492b4ca38d6a328a994c715109925262aa8948a41f211c90751978986465a809c58920253afe1838ebe87e30a1c1f84ed990e63b62978c1cf1d01377635c8ddca57f1abca08522d8c424eea857c879215d35a643b8d6896db21dc5b651e586224afa8b4c84b26c94226438922ca0db0a2c8f2506b803e45a281bc54921113d563548f548adb0d049cb4133826641aa01fc56d007d3a3e2069036995b08c48364a578f3a3a3a20cc79527f90096012939281ef03dc20c8a571d124cfc74488710c363f1c64f88911a9e2b7c0868113195a17b251ac6ab0f3a1b7c51a86e0a58320d42938b369a632ad438f8d308197427406552b794c629544f882f5144d4a6e25b87b8a3e729d49608ac29f5720fc2d8885c94af106407b803b0be23eac5bb933e8be321c430d8fc7193e22441188a571a9e17c41cd4fab883203dc4388fab256e03dc01d8b3b1056215c42c887111222254118852108321ee48048d4f064216f2804c3230b793eae20c80f710e24adc07b8625083200ec8f9929b06423034804885f105a3eaa94dd2bb267e300494d52c195562a1c55a8a9f1d0e346a8f9c0f70832444416a933ea22334e483fca9f14ea35ae8f98aaa883303dc438803b0832433c30d8d6a883303dc4a98b9d10e241fc30d8c9f1122353c5ec8113021a1a3c27d8418896321c474987a7096222443568af9045a08a4373925b103141fe07b803b1ad6254c4388891167622545ec87ad0a4e04342f68419281e007c26991f89ad721c4312862715f22f644498229170d32461928858970f20646d384fe95670a849e78926896321c4a0c87a71de90b3e6b58a6281ef00ec07b883f173203dc41f803b10ae12c44528319059e0c8c18f83cf05d200ec93788eb8fda2bbc5648ab51a72288453a88eb06d6294a475ca210afe2a7c5028abd14764ce402a869f03861c94006892d121e24cc461895b134a067404181e507a248e489144b1970e03de167803b01ee23ac18f84b10ede2d94414882b105a209c5598b410c3217ac9828abb896e1b7a559c2b3056a06ac9c0940a896312c49374a5f8a263242528c8750d5634324eec1a920fd12c601d82cf01ee23ac18f8b65096220a465487b70c76276e25f86de91d703dc01d8b7701ee23ac5648a8714a6288401d8a751a720dac3b78a3b13b62812475cac924de0b3c01d8aef156a294c543803b059e03dc69c8dc914ea141c54f926314422af4304836b0d3e44ec471841f12d2277463a8887140a1dd419186df1052216207bc03b114a03dc5398a850a0e23ac52f8a85156630fc7d08a3907a6280a475d2a101ee297c5288a1f06be09dc5398a850a0e2acc45282cf007644444758a031dda2bbc493929d15761a7c471511181ee2a1455982cf00762bbc55d869f280103de45280f70076432e7d08c3f25013e862dc832110bd03de07b92a091d721042dc90ca86cb1a3c47585ec81ef2294167803b01ee38245778a87156a2984529836514e92bbe43a86ab0f2a1b7c37093051db50d9628383651b922814510827718da249c471869f157903de01d8a87156a34e488888291056209c5778cef1ade492c07b8fa1147a29544f78a2514160d944edc08705de276a07bc5b9019e05940af87b701ee1b7c0039305189617aa677c827105620a42f785f525da4c143d586de95df20ac414879519de1b7c3708439136a2bba888c85910ae16e41924fa19a72294c1b28a751476141c50282f5126a24a47ee8c6d143134b643a86ab0f2a1b7c3709305035606a48bc4c8f83522cda51ad30508634e148188770859f2b24218803b17022aac52982cf15691dbe2dc8e22859f1dbc01d8b770d2e10c43b782cf00761c5c647885f063e0c8c69c92c11469323e34b88670b723e8261fc84122210bd613e82f5191d1dbe95082cf886200ec16782e914ea1dbc18c831f06462e0469c8c3f148e28bc53d8a1513f2021c1b589da987f34e49788d2d0d2e30fc9948a0e987f219c5d0c583187d1dbe218803b17020b3c53a876f062a0c6c5d08a471a5b29046f18a091a5a27b25d0c2cf0ede0c6c18a8a7517422a84978ca7d142e27ec7f3c5071a5b161c5c94ba195560b3c3b78315063629d417493ab14411dbe1678a7505d21dbc5248a471bc628f4511869717420c845048d391a592e8651e92f114811dbe55a8aab059e2a1c34b886714ea00ec2838ba1064234e44a089a10b061dba74ec819102e1e6c3f54c3f8a0e1a5c74e42cf94a610c401d82cf16ee30fa5c9c305172530fe42f85ad0b722ad45558ba190ce4eba167c43100762e8455a885f0b7215fc33193b914d2296461f8a2f13f2141c043827d059e0bd42268fe6a773219c42f85b90b5a4ebe34b8fa19d0e2a1c5028a3b089a3e825d0c03b17413a7674e876ea7570d9434b827710ce281402a82a1124e3a1c4715149832a2d22824c27d1f123502218d26f086222924c8c2870a52149c8248d071a9110c64c884b122920ba418c8430a2934eac54f476f8a0e1a5c46f8b07085a1c5c6fb876f0d861f048a453ab970e4eac55a4b8780762e1a9d5c03b1322)))) (q (q (ReplayFast.packedGroup 6 0x3abc414926701260d2484180f50f521b7c219800a812706ac0d4841927f21e5488e800b01260082a0cc49120e217caa08d1d126b23c549b48a75156a2b242839411144209d455e869f1fba070c4d08725193150467578a3aa7b338cc40c5359a3a2494678a926e976349445d8534181da3e325d8d071176149463cf92b2a23b10cc9ac913c9baf0a0445b4c07851221e435c8203233249443eb802101e60d649ec90808ecf03d441a88790ece44742fa433b8a0e301a049c0f50a520a2443c801d0126375c15890af1b2e0cea6ebc0f50a5201146eb8b088127017c0498044a3331f641009250a29734140d7822d215d4476245908096471efc5a88b22867703d4294828910f2475c84485f50676122c8a582b499d7149c2498ceb23324e149a0911ca81700440d58b38a107420443c801701da0d2266ac2892102420c15a81ab27020d225d8c6ab10f21e7c245938519aa33ac9a08bb10bea03d46ec54098512420484182b5035601a400b54078f3e455aa01c6e504161b82a00cf85040d4fee9fd88a4a7fb210414782dea7f712c499f4dcd889a37329fcc74115d547468e8933e81e321e40788890a75f124c1f25221a0c62d428e8c84b027246ce43c88a520c2189431391b717b2224a8d6c841051e446c17350c38d6e430a865c879092248dc9fb42db8e2e0b6a696c4930406002a3e7c0f70ca2193c805831f0e82217c696867d0cf61f3c13483f904aa205a3e7c7eb079a1f3a7e9c0f70ca2193c805863d156a0b547e98a871d0e432a805c31f10822fcc14391fd05be19f48058020a1972aac9838a3b0d2e46ca84ac5b921293b7e5108edf179e4a843a090ca9dbf2ad451080f70c7a3b7c5ce861b1f5e2aac56187130bc93b7e76f8a869fa7219c5644edf94ea03dc31e8ac91bb73f4c555413982722b1a575c6ab1dbd04e655a8aeb23a204e49d7926f15d6474409c8a210d3e1a5c55587411a5a2af26e1ca3b140a4cac0e182f9010e370a237c7411a5904e655a8a2105aa49bc52982d501ee04e432f8ddb1d5e2ddc5f987110b7a462c910846f1591376e54382d51bb62b223e7c741063e2d94407882d0f521f3c3db4ddb94ea219c28380f70c7a498c8d98a3a827329d416a831f01ee05140a1813917760fd41fc838f16820e348d68a871bb62b228d6c74121fa1edc41486df260a12fc8d64ddb81ee372c9fc871110062024a0e848b1bb61db435c8204a7f3219c51d8aab04fa2e82910c875244220d49fb42d59e2a3a2416a53f5934245ba8d9c27d236544ce13991331a714f0e5ce88a4a3a32bac8e8933ea77327e45179311996e331c17a51d1914a2e7451050ed84fa43b465b500f8eea20427fdc2690f2a1f644084aeb958e237698891d1201e294c32786510c7a4ee455a829b275e29d435186a10d3e1a5c410881f150e2b240108aab157a0dac9e193070b7625dc5c48929219a2bac46e879f1f1a14040b386930b724ce246ec87510421a5414d8ffb0686122c77781951efa4ce417481690b72237484a53b9a77221c430d8891156a1a5c34f93c595561e7455e53b9956a0a6c34b869f27864a829b4c74115dd403e55a8a5326224744327863d04ee4f148078e8925764ee453a500f90e2186c448889504620d7413b829b1a9e0e6c089900f14ea140434985b9150e4da49dd46658cca215a9eac85710be2104192500f90e2186c448877504ee12c43cb92bb277229548078a68a78b4c4431e93c4a7732a1c28393b8a79705a419185b9212a03540698095004201dc13483bd20514f1653a8a871592141c13b886727711996332885ea77729846368a04a3a3474455a93bb275e1a5c34f926f05364f0e555874115de2af29ddd33f0d2e22942588aaaa75f3c547448aa29a87205c6a18810a3a32ad498891d1150e294c53a8507275e18f413b926f1d124aec9dcc94112ee16ea9d7ca5312a618f453a9263150e2b24283827710ce46ca9b8cf8f14094cae5028cb71475474699f8a53114a2984258887105362aac995873123a14da649389750b754cae4488775201d12c63a084b095d717dc97685371d3e0834575531181ee2b1a305c0570c1614da93ec0570a6d3a8695d8ea08c2b21d430a415b8e42056a584c8791611343e2838d0e8eff21043bf513190824dc27e9c7172261264629089908d9f00147e944f58d9e13d2444c8891ae1462e1c7918a9bef1c5c6fb50a190f24c42844c8792391417622c927c95e31c7c57848658a122192651c84519453ebe437905c87e30e141f84c51a1123142785cbfb1aa24712629cf0b18a53e8e2c38fa28e531c5c7d741078e52041a68dc7172141185630a8016961303d45844d0f8b26346a3bfcd0f0efd4c260089308a5b321dc9b44cd590ea3352487c305121d2f5638c8bd49e8316cc7a04fd385263f4a27ac6a909e9426e84d876e9b5f137c6d74deb877237aa1a4c28906912bf614a8afc911f146496c4889911e222246cc76311b1467600a919ca327070c8c9518b8022462a800c72520013e061448f80a4cf0ee493343e590f20f9286ec01521b949f6359932aa2eb05148ba523d907e49f20ebc52703ad42de14a90b69727166c5c94cb98b3232e28b2c84522c9376e43a8ddaa4731a7c91c51db8b4a48f28ebc87723ad219643291daa2cf21d48b342eb84ea0baa707c8711c1d261e2da8986a757) (q (ReplayFast.packedGroup 6 0x124c85a86190882279c4df940d08c51eee55a8a87225a2aaa286c8790bda3e141ad930503fa060c010907509061eea27bc52708c220e485e887900c6143407685e920de254c9af84f7002e10e40fb81a706a608c483a495390724d9c9c7831b202d143641c90bd10f2018c2f6835b20e207f40c48021235a4ff426980a901821a3a237d10b268e1ab40054419a16a42f443c910b00150f46371822f0dbd0f0e55a8a4d0e2e2aaa1d2c2d501e642245b6800a85ab006c00e93ae853303cc43c92a90bde26349828835157503c6079801b10f20a3c1e191ad06b63e14844835501324bb48508d79001634b40c4898d21ae032e00983a4812721e430d8c9f01e236ec1c591b7097a2c743478689255216e40b5406380c6024c06580f70cb2195c14c883f05aa254c600841908de3f5c5b28bd30e2215fc0108ac9046a29d45298ab5153e28ec5558dd5140a18240e1800d05f231ac2168bd50a1614346c08729033225641d888b707a2236a475c9c91076330c8f6446f85320b540498c01019603dc32c865706323b1220cc09305320b54600883f12a6032c1e78eaf0e8243f442c885705d223aa16ac09301960a6420c926f05aa3004888874516ed1066928829880c70a6443a8093019603dc32c8657107e1484619846f08323004549831f0cba2d945e985630042018c41b828d0016124c4df9385098234fa031c875218627243ec82690016018c6c88de71d7209341fc4a939a7200843ec82691a861c445108a751ad627dc8c88a930342243a237c0cb083211bc9b447e9879a1fa220cc419053130ce14c8e890126032c07b86590cae20fc18c8c3319d63004762c021153b09a41de8a9c99d721d401083bd0fca3b1400590c30d6e124c67592211a22004c00887be98670a6474485d39d5e49ba065c299019621e404985d324ce49522e9c5d301260a646008c331faf2a7c6b5ca2114ea28ec13a8d6a9867024c14c92cd019649bc60086590cae21e441f852122161d0487e885910ae159c610800b24aa1ab41dc82691c6a38cc40b8433049e4f046b2813a984321e414b80f5004201149e8811721551b4651d8aab19160bb40d0827527a5032e14c8c33259a21e404985d32446418c7eb883f0a42300461092c701960a5441d8187032236e48d983bb014e1b442be51b386b648f4368c4430da229d2065cc0110f220fc290800b284e20ec06583bb07724c82065c521107e002c43c93c3204e029c065857d0bea11542b693229843024c6008879244620fc290874110b24fec1f183bb07724624010863b184248da7ebd2cd0ba621e414c80930a4230cc8d98fd723ee20fca18cecf001547de32c865723ee4eae1dc8020a36721e4049883f0a424eac76791b30f3249840054c33a59a49ba3f4c7e918660fca8d9c879012614848d99222a59b174c0498299180212c41dd8521107e3c5443c8e89258e029c1dc943108864b342be543194ea0a6416a8f150ba6024c60086d1956a1b4451053fb8126148441f88792216418c84493c3014e032c2be85f5001603b4a13840b0c76130c36f53c390f2007400d80f300160f9410384b502754eae8fb80f507760ee45db8020a36718ec07685f51113124c00545d385320edc147831901263ad49fe88790a424d1c0c681d3048a092c1ad8d6507f112c64448dba85334cfc9e18093236603dc32b933f107e4fec69c88a5096221c42e98aa30532189c5ec8893155650741ae85b110b60ba453a88c914410a664388521112a22446a78bd9021a17cc24b80070012106c14c8d668ba721d404991b301ee196432b933f219e2be42e993ab00414fee9fd91b30126385ca0e5195851221e48d880ed27a11d9e2908879051220ec767800b01ea1d9c32c91950042011415693d0a2171abc88553d1a7a20d627ebc8790d6e124c92a87d91fad46ce8d9933ea85f12eca16c819101e092413654278836105ca13542b81e241843138bd8a853208c5c94a99953229caa13c521247a17d2767c2951d9d50962c985a113e14d6629085730aee42749ac54238f6e1b7aa10c3211f55507e5ab8945177550765298a75153e288413b8d6a955f1c9439b8aae991b17d464685ee97c72f8c2be5411822e01e29efc1c3121d4d667b785f4a56708b40da52738a4215cc84e85eaa3e708c41d24b2384622c8a8e8c4c1088144769ef80f09c8316c441f85211c8202740208657216215e254ec3f907e6044c0b6409381262a1a54bc82b10b104e67a28c74820f34141a94093956a29d454f8507020e474418f884b02720a241bd80930b022aac16dc6970e2e2e52083cab5152e474408389530126212c09c832b05b629d454f85070b022a643048aab1baa31aa16dca7523a2041c54b89530126447454982db153944764258139051e21048e883b706320b8403d93fd036e2a5c0498aa316ee16042838711089a2d2a54bcab514ea2a7c0838a97012647444a9884b02720cac2c08a990c122aac841c6970e323e726e1cc231b852a66554842d24e52a5e425813923a20a3c1db8f210f324acc420831905c221e45f990c3001602542de4107a4de420c04985c510fa447454a8a6715262a6454b8106a23b29d48e8884b027236ec2fb80930b0247ca868d0d11409420e8e884199d1249ba049d1d1109604e443c8f15282236e41bd831f035206ac9ac874121fa) (ReplayFast.packedGroup 6 0xd3c83280cb24d60cac5428d1d95322ad453a8a61155628ec510837305e609d474d46758cea16e43444d0b9b162c9c00480211a1311848344c19a6123642542c06320ca422443c8841051e4ccc0788caf004202a427d82e70cea20540e98cad1ad911be065834f00c6419443c846f187e2a141e5801d01e630643f582d5180e10f48ba800b1b0e4bb484089d098330a2443c91f909fa42041ac913f044a4bb496c87bc950b018c1a7846f1f420a24065906510f242246578a851762008427d8da70fae19d467c92ed00e64372542c2891af62044840913d0f7a33e411791b088df0d3c031906510f234249ea8a85064a2164415882d08de0f2c00e80f30bde17d4976868123f23a743f5876504520d62237c82d10f232bc2378bb1004213ec6d38c190ce92a161a7806320ca032c6848a8501e2008427d91f90f821f5c3dd8a74950b2a145398aa9143e3f9c5014d0980c616e4974885e995f09b410f822906a530669768cad26b52ec600e83a50fd511be8fc8d7b09f611bc079802095274bb485047bb9baa1eea237c82b10f241ec2f7429989fa1a044c640cb80c60d3c3a080cb0532193c3288a93004211bc5d88fd5048e09345ee88110f56455a5d8c879176203b49c087b721ba005c27e8c1917b92ec61448ce906b642041218bdc88df19443a0832527aa216433d846f1faa2e8e12388169527018c14c86510c9e032c1a7874110f216e47d0885715de20a4415802108de3f54123881717ba204433b87b701da17cc98284970fd3002471a446f905a20a4832887908de03b459c8ba3220511be416882b105221e47c5835b0c3a07f42f993051c69106653a8a87147628846578a048533032c1a7874100c6419443c82990832007c27d83cb211211bc33a86190c3a4bb43db8a931b4e0c9410f82292592216233ac8790d1e27a40b585ef022635fa20cc063069e0a6420c80cb08de19d401087e90c321874976894f15251fa685e87e9232a06a40d58bb099df42f40fe81f31763428400547e9a1020e1427e901e8ceb11bc3a0906510f20c9401093d510b220a4415882d19de03b43db8b390dbe2e8c4da930506a617ac34092ac88df1d0483288790b723e8442b8829105620b467780ed249635bc3db8b39019e1b7c5d189b5260a0d4c2f58fd50796091c342881688334fe43ca930524c2312c21c84fd0d1216e41b242998e82018c832801d003603cc677885708320a643f5861d0d021edc4074419a7f20b541d2930518964a32065c34f0e82018c832887910824ccc61f885710b22bbc20c864f0ca219d401083c10fc611bc0658d0918411f8e01f81d681970a3c4208879268e11bc35680f50196331220cc063069e4ccc3a0906501e2106400f84fb23f2137c1b286190c3a4bb43db8819044e1b9c59c8411882210e220cc063069e419407893332636210443c908908de02a40eb434f80c6212c1a788dd01ee3b7c32786511442402c20c850d9fa6294a20cc0631096237476f8a21063e03dc328864f0c7a30cc93c841910ea1aac28687e90fc6091c95183fb02ce3e323f1c6ab07ea0fcc0b3824904863e343b5450d8d5621d45a0838d09161e7c8bc434f80c60d3c32786510a1a1f8c33c861925da0084132c26527811f8e1a7850d0c7a36ec5d88a750fc62b225d8c34f0c7a2ec420c4c33864605a484a4bb18a1a21e45d891bb18660a246dc831f24ce06ac8178ceb856a005c66ac11107f530ce2868bb12376018c1a7864f0ca22abc31e8ab514ea2a1c74392f91442370c579c3231d852abe5f983b7063219f41fc93fd048a00824b3c6ab03f63e343b8450d869e18f4286841890a316e43a288568fc72ad45438e8725f22b0c5558c71213e342a286d11d2541106655a83c395861c742f240cb892e3e14065434f80c6024c20c834f078513de18f93e6869f10640318c3310f20d3c42084f70c324bb498b87e3108221441d3850c90a346ec416882926ba0d4c10f89b507e6214437044f7905620a443c85ef0bd603b498284f7109e259a27bc3d115e61b7a1a7c41900c630cc43c834f0c3213dc1d383b7262e14343f1c31f24f23352286caaf1a3913de031834f25da187430c8093083221e48448b5b152611bc74392ae869f018c619841901260d3c1dd83b707724c5c27b850520e24a0c95744f7a17a21e488585eb20ee002a1a7d0bd00c630cc20c87e3012613dc2869057069d143603190bd262e02ac6b18505107241c42869381255e0c7c8364953956a1f0e55e929914410d3e85e8879221620ec2f785eb2556075414480f301da0d3c4a9801700161f0c83b4953802a12dc57d44f7a17a21e4147831908de13dc9fe8bc30a4e002c0c4924e883330cc03180930832376443c861925da46ec4e88eb907760ee40108ceb106a1ae44a94ceb94ea21e49a28ceb28093ae697689d110f235a45ad89529bb3106453a8c33217a42d40058eb907760ee401084911bb233ac5994eb9a17a42d400582030d720a5453a91e315ea33ae3ba87c10f75330e13a90fa8833018c61986ab1762330c85a843919d61244280868f0d1210640b3884f07a2005a20cccc319d612445d8841910723c846b5c3bb275533ae85a90bd1bb24d042f64cc397621aac43c861d25da3e340fd9345269e177409d4c3380c62aee04992a0952706ac89a4a4da5da475a4a9c00b0d6e))) (q (ReplayFast.packedGroup 6 0xa246dc837b063e0ad412b83b705b62bcc9c0833d9a0a0d6216dc879063e095c1db83bb06f636e487e8c33035206ac415938125da0d242f9930527f1095e1bd8add07ea05a49c040f181960d3c031906510f203c41dd83b70772095c19e802124d60fbc27d84110fae30641b2810684af018c3a0802109f6193c08384df03aa369c3d587b725da059c80a410789f6193c40b826b07ce4bb434740f1869e018c83280cb020e007c00d93cb01e20b6c1f782570fb2104655188630822075e39881d684af0d3c065810701e2018c00f801b2796419416d83ef08c6095c388841b1546218c208cab5150e288422686d085b7210418c8aaf17864224054425784d221e46bd881723764f04343867f0d0a215c67792c881e309a443c80630e8203c45ee824f23764f041a98167105a1edc6be8856820f0d3c0319065019621e419581070f820b6c12b8a99067a49ac5d880210fae1eec1f7ca27141a09d420842db90f2018c3a08aef0fd613ec32784df03aa2f746d391bb1aea1eda0eac26b25da1a3c2f583ef152d041e1a7806320ca032c43c80f1020e1c4412b82db1546218c19e926b211202ac6b1802109f60d943ba880919f2342c0ea91bb06a60fcc139829510aa002c34490770bee41a489384430da210465318a6b1a3629a20eac0150c3207521b2c4fb1e92082c97690a10d1e11840b393cd002d0cf684d865118650b6e7c38f21106e20e493590cb074a008212bc841051e0c649998bc305be405c88d410780c603c4832876f16ee49ac84481070156358c01084fb102e203c13592ed0f7a075685084831a11041e93583a5004213ec60c880e81e321e40318eaf0e821dbc57780f109fa46ec0ea8811020e09ac4da81ad052a0d4a0eac4fd23761eac3db880b25da059c07690290239041e3a086e708221b82078c879102e203c13587a90f6e4bb48dd816701da0474347869307ea263403a90d9208a193c61040cb869e018c8328879019603c400d810705120754127825506a6420427e86190cea18f42ec41d580c60d3c065810706ca0a240ea84fd21020b6a0eac34f00c64194078810701960d940ea824d048e095c20b92ad19f22b2419e863d08dd0b6e55a8a751d0e4be4555928106420b6a19ec24d051221e419e90af27a246c411792ed0d121a3c2dc89e8867b420419e8cad096e17b220bd199180e3e1c35b9081215e002a12bcd7b102242048ab90af0022213a0eac06304ae420427e81d50c7a105c38892a68bb32b24237cab514ea376c543441780c63e849404257851221e4674835301da03d468291b083af1c94550410781e20d3c0319065019621e41958107049e095412984171a39041e078834f00c64194065832b04ae075c078801f08c60d3c031906501960cac08384e90cfe13f433b867b08de106c68e80cb154603c400d801f00c621e4420828f26661f8c9638dc505ce06dc55a8a8708a22812237c01f10f24f5442b9333105a11bc2ec8007265d17666df80cf1ade01dc08b93d088df20b4414820115e9041e0eb80f1003e118c1a7806320ca032c19585d90836347400d801f20ca21e4420828f26661f8c9638dc505ce092c122835306b6041c40a441b90f208047c3841b1a7e4fa407a846e8bb321e440b880f0486099c20d8cf90f7a47cc25b84c106a642bc41b8839052a4cb220dc8790f32364422080ed248211ba20bc841051e4ccc173901706b5075e078834f00c64194065832b03ae095e1e08d1c83af105c38880f1003e118c1a7806320ca032c195908903aa41042378d1d069e018c83280cb15464224078801b003e21e4420828f266602a40eb82e7268e072435d841b0bd617dc53a92f91afd075600d88790cea4bb40f98267102a095c6568d6d06a60a3c0ea441781e20d3c031906501960cac20b8d1c88df37cc4df800a882f006c832887910820a3c99983c1211202a4173824b048a0d4c1ad8811020f03b48f940f181960d3c031906510f249ac23780f105120d9420b88010bb20f2c84486750c3218748408107226917663fd820b100200745d884630fd604dc6038f87137e1a3c840800b13a24bb220bc063069e032c078836524d611bc20b84fd09f6201c0109081051221e40798d2d06b218749768d0503f6253c8d844178512419443c84170bb20f2c8448caf0cea205430c861d25da213e11791348bb30a2400e85d9026e1a3c34886190c3a4bb42dc8855129e44d40d292d68bb303cc1448879195e33a47c2835b102a0e149768b272551105e6038f871832420440a926104da27440054365851221e403188412666345418a899121664d1c0c388ea81e3018c1a7906524d611bc43c8a85082e20043fd80f10796007409b87eb0d1e1a4416a861d25da16e442780790bb23b3c584800a81e3018c1a79065019649ac237841710021c4499980f10042137c3eb8365154617dc30e816b0d2215fc53a8d7f9f3a2aaa20bc32b01960d3c031906524d6105c68e4d2d81e621e485e92a9131a17bc69688350ed5105e031906510f20a3c99980f1004213ec6bf881504da08a4008821f082d35fe27d906501e24ccc1478879183233e468591f3082f05ac1ac868f0bba176c8349347082e1182542c063069e4194065926b08de21e41959089150a20045d8867525da2d6c68e8841051e4ccc9a380a905ce06340e94a8580c6) (q (ReplayFast.packedGroup 6 0x1ac435a86b3106a03dc39f801f0fb613ec8fc407987ce010406086b10d521ad43598837106a123403c80f791ba002a03cc09310f2010400e82d5001603d48e490bd22960edc30e8db9262e01e493640c187ce21e4020883d018203dc39f87db09f6106c40b880f04564bb434786890bda16e40ea89e881ef01041f380c104ce007404980f70012095c2828521091a0f7439e917d0f6a0f441db8c330bb611043ec8db9030606948ab463b950e288451d8da31409176e14a88790c324bb42ed91bb15dd0f4631d844123760f4231dcb5b25d90f7614a800910f2010441e841710b206040c492c1087a1ed431d83dd07c608cc1ac92ed01da110400b463b882e060420d887915fa4bb43f1444189062ff21e8c29510f20d4c1aa81f701da17a45fe801684af095c07b42d588b6413207bc04107ce0304133801f012621e4838848d01ee1cf43da820b11d6002c07a91c90bea0edc26f8adc81ef41c400f8879008220f420b841b0bd617d430c80f52376002c22b841d088203dc9a39096853329d49b88a8684cf21e459a84910fbe4e5c83892ed0bd503061f38879008220f4060873f05aa099c004829518ae00840798c8d0a42216442b85b9053211743858ca103120d641ad83dd026e0c9434786192101099e1f38041107a030439f82d520e223740058a93137e099c1f2841307a1099e39f883d04ce0e9461d43d1808220f4060873f20e221e4382870b0fba20ec14790f6874b1a0442b42d58e7e21e441e87d51ca206c45268a930a4211720d8c1fb0f361daa060c879008203040d8800905aa148424683d10e7a117431d8021276a499c95983a48c770a54004800500360eec3f3850c87a320f422e87ba874b0a540c081831d2e2a141a942d58362095e14a887924e201020d8d07107ce024c060804104ae1cf43da8879109623740d8800b091a2a4c00a8a7f06fa0084079937911ba002c39e8879109606c404987b50bea17bc20992ed0cea07cc99b835684af03041f3809310f2010441e90710f76212c46e800b137e102c20992ed07ca0f443da848d036229fa060c041107a03040028009074a148422e825700421f849c4425780820f9c060809304ae0b521d2c29510f249c216ac3a50da1095e1dd92a0818341c4020863b0e7a0f9c049887901822934280825705aa42f44e88021195a3eda16ac6bb0016124c4f34257949a004402088791096024c00d82d504ae002c584813700f216e4348463b87ce024c020883d20e20304526863b04ae0eec246463b90f22b6c84487bd00161e8424980210fc2279a246cabb07cf21e4020848d28560f9c41a86b50d623db407a90bd11ba17d4831801f090618ea46ec87901ea253c85e43e78082123439f88dd10f220f458d800500120a5462b8a97003a1f6c60b84170e0a07340c0818923d20f2c0578db9102e0f9c1f183df10be0d6492985bc9727004c6d84b1b8082123439f8879107a41c454b87db08361c142fa845725c92a5e246942b11ba010441e873f15b60eec452448d90f2010454b801f091a20d435986b50d62002c07a90bd0bea12d458d90630c7718ec103811b215d2c6e54b8879091a20d402086b50d66002c07a85f5217a12d4358801f236e42bc6c58b1a966b124459a448d891a49ba59ac7df166512362468295008220f48e5933f1b76176c5794b2789be136c6514af3852a21e43128af9236e2bbe0fb835895bb136c7e6448d808220f446e8a9724de41c443c898d23961234005494f9f96253a56dc46f128a2cd43834a9791ba35ac99f4a8584aa1f9a4c6c529052e472a46ec8790082237439f942b21122a142908f6d182e26344c8c29524e126364c8898c950b2374a15908900821cfc43c883d1eda2a143ed84170e0a115c26a800b1ada229440b83e910b12a16a15908900821cfc43c883d150a264414a8c57004203cc1aa8b7710b20c8c1f59176932350ac84480410e7e20f44c8800b0a4e26fc83193c3004209a43ee8d42950b010439f8879107a2634004829518ae0084079835b03121174385498da8564224020873f10f220f44c8800b0a4e26fc4c6841307ca17d43ee80ed0e0e18ec12284c30976204a4dfc8790bd617bc079846f0826002a4c8d08910f21ef46c8800b01da41c45cf498da856418c020873f10f220f4385870500161f748468527040e03cc4258db306ad23ae22b8ada91bb4cfc427c4b124dd212e1448b2c8fc7105c6b691bb098a136426a87048fb329d43e7ca21140a2e4c55547bd874a3edc01047bb8e161c1412987e68da337cc35dc7e1004119d63f38fcc8bb31a647ce450d90f220f474b93890312363a237c70b211a1c121a3c6a908ba0d1c59b441b89be136c38244178e0e138c38543479a0e1c2a07bc5f501ea0d1c82b883a819746ec1fa40c1802a18648eb404180c6032c41f864d0b5a03dc43c804118022fcc9ac404180c6032c32680f701264a8443c883f0c9a14842d68577209a215c42d9273213a1d0497685f51f0601049ac80c10d2213ec403880d2162438441d404190f21934290904d213a17d42d680411c8242c44f484fb0d2110468d78d910ed903c643c80f087df3f545d183ca86cb1a7c3aa434f90f24f44857916085b750449e842578ca20e92078c29717c9032e031884b069e032c46e8edf14421f3c28640cb80c60d3c43c80cb01e2) (ReplayFast.packedGroup 6 0xf4c0378011063e43f46f8883923c210d42a88d53230649ba1e9c82d07a6346e18f8df087a721041e98d1580de0c842db91a301a90f4e5308a05147620f441f8ab525722a1c40f83d29a1709b4121824706a50926684801f049238cc4074d099b4e4f62677c509152133161c88892995f224c4488ca18c5e2c0a646ca750afe16642cd9307158e281441f8c0e990f15dc04d8020990b08bc00b4add907a1aa439e841715b9315e18083730c0225c2610c9750e16110c6aa4c19831620cc4168839106e105c38387e10ebe3b240104c078d563e3437281ab035245e425a801697fb1aa46cf4123824604841624be594ea10b45554b09961229c25f1c1ab0dc12ec60ca910697474c9c8d84b9388261172167ca63147e289c1678fe5256d2d6e47f855a966b1eac4094b238d521cec382432f84ee0d7c1974b1b8312074258cc1a920e108861108206961310b45534afd8d52456a579c9b70fa12b7635491bc95770fcc1fc91bb168208c408983a2955f0d7471b4a978d32321a53fc699279d263644a898d1121297e1358810949b0fdc06383f2948332b48cd4037806e002a3acc1a920e91d5e3ab875893cf297c4a04469888611a45f149d18d5e069c37049bf9766005c44b822d0dc1264603682ba931b356479f494f9db222523abc81b0ead251e36b820a91d727145c18f3691bb0a2497f838304420d62444c4131649213e22e87048fc71acc41d47bd8dee0b8a38fc69918c51b4e1488b188da31a5c13a916f0342489a35dc0610a9d19fe77c876d1df21b4c3b943d387de208c1e9467b84fa0fba33ace0f2459179e28d862127c2225470790430aa1178e02380b68bb70fbc226881f1aa914362c5871f1b990fbe22681c305f2021c87a916e869f117423742db966e38d40d6801508710b5620d841308dd0a5e02085db0415095e8f689c882df290451f8de314463f6c4f640f58fc21dca078d3dd02dd02b643c804100f2095c35986b50d6202b40798145052d02b602080ad0e7e03c45bb82d501e202b4a1580410e7e095c35886b50d6620dc03c80f50cae3db401083c122c903d643c865f1b96002c26b84e501ea42a4133906304da3a9c656881285ab03c402080ad0e7e095c35980790c9a193c935845d0fba073c38440f1808202b439f8257106a01e441e80f105aa2d9442c885706463db42de86570ace308216ac0f1015a50ac020873f04ae1ac435a86b3106e20d403c8879107a3db407a856d003e1f746e593d105b60d3c384894505a90d3e2b88563008a0ab442e42db972636cc99740f1808202b439f807901e20d3c93540f1808220f403c80ad0e7e041c32783ef05b60084078824318750b6e0208f6d04ad02b6056850d00f20b6c32b80210772213a16dc041015a143412b86b10d6a1acc03c8dcb001649bc61683811b1642ba056c50d0082095c35486b5106e20d403c88790c9a193c5578c33015a3db407a914b004201146dc82da8a1b143499f456d8796099a286c0790c9e010412b883710f23db407a802127a24a8443c861b236e123658e8cc485ab092c07842578082024c12b82d500f2194432c848c852f006c005829704cd123639f883d16aa0f9e804885885ab010441e807904ae1cfc1ee82d507a3315c01042d58126010412b873f107a01e41ee846f07a2197c22c8adb05aa123400543d187ba37441a7c7dd04d230ec6bd867f27810d0610f820684af01e412b8145012612c4328926e84af01e4020834104ae149c2948521069e002c59a865e869f178c2908527107221e4020864f07ce41c212bc07901260d04744926f00823a2441e864f04ae1cf41a7802084af193c56d86d10c9e095c6e84341812601e40208341096236ec1db83b90bae00849528af309c23f321a0c07910f201041a088390a4e14a429085e3001649d41f34341a4de024c02080790c9a21e442583410e7a0f441478c3308833a1c3ec43d1808220f4962434180f221e4020883d07ba008456d80c1068220e49694341808221e44c88041107a01e41ee8adb0042030407881d508de024c00583d108260d041fb867d10ad0d06020883d012621e48dd86190be60d0441d409380f2010441e80930e7e50ac1ee844118ae14340104441808201e404984412856143632888a4888320f439f83dd15b611040058021091b03040784441907a1cfc1ee800700420f443ee81d5020e205a1eec4e109ca1c12049c07910f2010441e8093254226341ee8009052a49c46b385e307ce006c0a28b6d0fce117428643dd808220f4950898d20de4a84049807907ba194499f43dd808221e403c883d131a472c220800b004215b432f921120ba0f742f3894706ae2be424691b68bcf01042eb85e7190a10742edc4c11b3915b643c861b193e46dc2b6848d890e17ca220c83d00160f44237861b0826327c2b685f287cf20f401081fd06b6095422e8dde869f21e47db87e104021dcc2f3849316460d3a1eec24b049e3a5a1e8c65f242211ba16ac65f1d0211ba133d40106b5095e43c87e104021dcc078888883ab09241228706820f19ec42b40f794ea2b0c55e8c7315550306125824f0e0d024e03c8879008220f400f93b701264a848e5934721ed024e00f801d10f220e483885e3039a431203cc04107ce024c06088350d661ad435880790e7e075407b887900161f6c08391c883ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27a69c089e90572357c6569015027e198253bc70903a20914128824b1af62b32295c83d0e7e30fc0498c43105e3c2c172c0a1107a1cfc5cc88570b66394461f82c981ae28ea0eec1dd14ee298a06bd2bb17ca3a1c55e8a5315563a14398827d248d024e39f883d1ca2216417488570b6630fc5cc8fa116ca001414586b501561c1438587db211a06dc0498cf90a56194403c82e51d020ae41ae8abf092e3a6c06b939d1476218c164893512364fb45294e9b8ca217b43418146859337ec98f82c89d034e040398111028d14ae050873f107a215c2d98b651f422164002828b19f22e642bf852b24e23a04742cdd515913a0643d832b188138ce2168aa89b6b10b44584d5f85724bfc1c18d5e99f333e415c83971606357e27e942c99f30ab4626c07302322262049c73f107a215c2d9857f187e2e647d080a116ca1ff4049906517b218c40ae868f0c7a298451d8a871d0e28149888a528743291c5258699085a1cc445840938eea1ad4145800519f246c411883a10656024c295927118832b245f28a75157a36d45558731156e18044cd88c52455028639f883d0d52028400481a910ae31042d98b36988320f439f80a10352396c3d38c408e072dfc59b43d98fb647e20eeca771abd028605086a90e7e20f45b28c3f10ae1c0c20586df0f4e07742d988a483bb1aa4050883d0e7e30fc381841510b2102c61a82a7165a218436f87b70f4e1dd415582af27f2115c209844305d2215c2bf8981181a2d942de81dd0e0e1f743fe802102ba313443d80e5023a17dc5648a6114762a1c7438a05001a3554043897712fe277c47b888707b202e2626c61d18990776050883d0e7e30fc3818c0d13021aa420a8859081630d41538b2d10c21b7c3d38775032a110c1748b65036e38cc0498ac914c22a4451d8a75150e3a1c502800d0c0235544bb897b13be230c44383d703b938ce51d8a871d0e28149ce90f09a873a146fd40a18d521cfc41e80a1187e1c0c8f4845d1876074420b4c4196ca229261dc1d518751c0e3548c411645028639f86a9107a002c60b8e810142008484681d51732350a1c2c38506a10286292873f0d52305ca05883d16ca006c050826d0e063a747538e3323e93a0639f86a9107a002c29287070e161f7474080a11d3a3a9c3db8e9a9d4f0a3407192f49d3b19542d685769d371aa439f8c17281620f45b28e33285939f688a80ba8e07028441e870303a2487c0a28bba981314940508ecb0aed2fbe38b8bed003a4362577c8730c56253a460c1430ae5182e28c85790ae6050c30546bb8b52162c35d8716852b0a5457747178b52146441f8f5d139d1aee2d485190c1600740a18bed239d182e86c80a70a9a001c319843a8b17146441f854f242600cc00389cf274215e228fc0870b163ffa082ca0505de09d415e829b0d7a24ac4868997064a0c9c0d083cf199a0a7c1518a750092041428f8ac31e6e1cac0d08e1115920dd43c48e570d8a10ac7d3451f98722d540068c0915690b4e2db851f0d75068e5558a7503462b1c2cc88c10e5a0a76183884c83472aac0d0896d155629d45f28e9d03460a7454f82d3132e30e45a442d3903e1a6429a8abd0bee18248678ac8853b068c53a8aab0536265c74d871714c22ad439f876f034230e473e87d883473a745f28a75155625b44cb8ac3186e0b4c54f829d159249fc3c486c30d96207c34e869b03462bb429c42d3932e29d44b681a11ce62d243c5878d103e182c1698538853b265c53a8aab18e62af45f2892b1e36298414e8bef2666447c51d4e9d94ea166c5028593153e4c1c555892b18f6300414e8a6098f74ccc6008a3b223e298214ec8c1155629d41e78e9d158e2f944cb835d06e60d7c5648a5310e602b463d8a91158630dc2848c73157a0a742c98a9f1b861e9644a87a51aa10a761ae896d132e14e429a829d0bee3c0c7394e9d85361cb42cc8e01109931ee1af8a5306e62b245f28a7512da3a6ca158a9f1522164c63d4e9b9d3629d4555892b132e0bfc0d08c391efa2d225f7c92b12da28149dd80550b362fba38bca75132e1a5c38b81a116913a6e1b9835f15923a5e8328a529c83404c5484e37813a4a42707ca3b156a070c8724df392ae25d48094de39186441a6efc1ab002d376e413882f04922e1c44c8859044e0fa41364dd9a62228ea6e8c827105e00246e6c1811c410d8e4378abd10e6294c28a85171046207c40e891b132a1b1c36187810f0606840cc901d144203645e98bad14c24e741b183329b132aac55e86ab16d24f147028d89172d112e223844b15b1372ea12859b13ed370e439889311220e246a847939f5a1a943c94dbf8d4e25026d9ccad239936c602389c89b4710b44ca8b891ce6296e52d8538892f106c24b4d9d94ea3a1c29c4d8f906e20e420e4a778a12141c53b4d87861209ec02482a29aff16cc3324d7d95563a1c53a8be525f222c26b7c19508621a543634d63912212f43494d3f89b213943484d2da0a23c2c8fd4d1d804e041457443d380de004468e8d2d1ac60f4c15c81a91ade460c69f4d6f8aa6153421a8be98a3e002a1e9c3d31a2a34746968d6317d201bc008811b1eca34dc2828b6f25712fa6037831517d24bbc15a86db0236154a6b1cd1d0b6634fe0378011002622945818d5320b534b668e806f002220e48f084350aa2354c8c188a49a3b) (ReplayFast.packedGroup 6 0x1b7c0d58bbca01701bc316854c93bb15fc5e488c11066210c6e086a92016002c0d489dd186a10dc81487050e0e116c0e681cb00421404194865520a605842a4868aa053378495287e709c64d4a805c6a9001210d480548c190861aa45fe8c491181409628c9168a01308bc0d748c191824022775c8391dd52f265e48a010b3629c280fc3bb06a540568b9824d07760082805c84324221c14a0687baa013210c41c828b242215e22e1c5c30aed34ce0a28d329d4b24040ac4d89898215426a5c5530aa214642e04ccd97ca352a63fd1bb07760fda2cbc3911e89128e53a8a0514421f641828c7e85df01542cd81a105da09d46668b831e5d018e6008a3b156a20fc2aa8a0500c629d46138b7f17a6216c3a08a210b160ba4555800d0386107c0d08bd480c728ec13e8ab5107e2a7c296859700c62a4470385090bf20bbc51090fd26862aaa177c5f90a12165c13e82ef02722bdc7b986970d3e06546c48ac888ff14b443e8a9f0dfe09dc1b58867150e3a1c9318d4b12d225cc4b68975120e24c44f1888724ca49bc8048041156a44ec5488dfd0d421a7c5af86a30b923d3475288b7094611fa804c27706d60a6c99c8fff8e7e20f419188589ffb16e45aa4fe78fba1f6c0104da58b7e1a325a8c5a70ae526f65db849110ea195c29085eb021e1f7c3588da5137a4fdc56f8b509ebf1ac47af421f843e09ba676c59119d93cfe18a831f1e7d3ad61898eb49fcb01bc00b4fdb90664f740b54acd959a1a227ebc2ad11313f560c081d09fa705945ec4fcb856222627d6c06d0b6a3a027d3c62b11293e2e287930a871721cc6e18bb30c620e2c44a4da18e6e230c4ad8cbd1b4211c27c3c6ab0f3a21bc44886df1f0712fc77a4f5d907e3f427a2c86f112a18c46ab43a590020e9279fca7b14b24ee45234f2197a64cfa781cd3115853bfe260854a9dbf007c1e54edd862a0ad276cc31514752e8e1c38873112a3b645d186218c4202b276cc38710e6224c44a84c306920a240028ed91aae005c7c0803523393b66008811920452e8e1c38873112622542618349051240941128d53002e2e8c08c818320450d26144838710e6224c44a8b6917661ecc087932703520d2220ace21082a1c2a765c86f19893b2635c81ff0ed53b1639781da9d8700341da49c190d2270275cc79d0d563b720adc9cb15c6070c17d89d3134a1c8c3778821058625d40ad4e75971239d44a047a58f4a370a57bc5f90a122e423d2caf70f49235613b850f01ba02040248f6711aa24ba5dcc27717713a9e41e873f1ca13a760e182ed04ea021c2ed8cc721c93a6e31590ce9d0b01ac0b280ce9d0318ac2a64df3863e217a6bdc5110d4a25026afc4e126b134f62a784bf1a6d344e08d863899f312e425f868e86af16d4751435186ae20cc1a84ce597b201bc1084107908615c40a1846e81af041c06b4c5d885a1cc42cb84f318874bac63948c1850e0a2c62e9211118103c6190828719ca3ad409b80f0988320f43548e1f181b461438548a7907e21043b78169213630cc00e88a6973b28ec5438a75140a2984529858726212c5e3448691159b04540b54abfa37e1532540c62b0422410c44c4a77995a046c35b86e50dc212fc206820b002e18e4111886f0ee127a628e84350aa232b4372484f8e5e213458b90ac8da316dc1918c011dfe217c5438ab50e221d0422686d11555212e6f9850c8adb152c448889509822e5a295c9471b35101e0a180d287cb384c3b7883d0e890f6670f84590d521cf469e818105b50e862d98f3885cb07ac198426791123dac20d884e806727240198256820f17dc13382e5020d0cf6359840b18850b96050873f107a2d9491891c510620b3c1cb82ad11162c0ca1684b90aa10b3e8e28833106222643d78bd90f5a01bc2a89023001210ea133c267020e2e74164ca750bf22a42133c093153d035e06b810716aa15fc91882e90142099c5ce873f2842024c41e8b6514c22a7c5028a7502a62aac5488a5318722f942848e07001a14d44b4896f12e6241c583895b11ee397423880bb029e199c2778443009617247288407157a40747fe4267851221cc830838711262f64993810f0679041e39f883d16ca024c45240d78e7e20f460680930e7e16f4689409381421cfc41e8b651f422e6461f885710b215fc2d98093000e00243598c430886041c06b8f0b20ca2e7443788611066077467c82cf0eea1ebc4459023008e0e845f28a3b157a2aac6ce827d0d323d1206bc83d0e7e2e6461f809300121acc62184130886215c2d98fa116ca035c3ea8707036e0744060877310ea21dc0ee939d14762a1c8788a0481af20f439f8b99187e024c00486b31886105442b85b30afe028451d80d7065602b4133884a820f024c41e873f187e00243598c4308ae104c20a8b9910b2215c2d9857f01420aac15382af035e2cb4540822f102220643ee87d5020e1a0444c82c906560f94133ce851881024e39f883d17322d94133809305ca1ad488242e5907a1cfc0508c3f16ca2e64133809307b2216415382ab1a0a310c4178f0b05ca0d641a9813d1fa90f6638287090d6a074486a8245045e2042133c45d23d2007c1ec40938e7e20f442b85b3187e2e647d080a116ca39440498c430d2a20bc41a88371e1614ac0568a770fb61f744f482670ada05040058045008e2aac74287311af9)) (q (ReplayFast.packedGroup 6 0x2262710c6b121253036606870499ef0e4444c47a38f4638820c5c18b19ed2fd64378bf4991f00243578c8e90a7414c1cc8bb310a61b92626c2b1189917966fe85e49bb7002459b4dbd995e3e241cc8bb299ab21bc51a498187222f643d7880919aa36f23eec7971d950e964488e2b11250e261c487dd0e821e9c41786e110e622646a783a51bb51f763a0882710b21e9c41786df16ee1f741f38d0913020fa4625889887131d043d3889111260e245cb8393097e1b9c36f86af03590e263d3889311221d0482b8389285e46da82bc7a71122046c3a08d4f07363bd411686ad18961b9a124c249044e09b282ac7a721fa1d04a0590451a1209241364cf18d5233c2829c893112a2ecc36c9326a08b3544a16889909fa2c0a1a4c34910de1e747d78b6910a6046c6034f89912622543d98d5097c71ecc5f147dd8d521cfc3d386e116ee20f45b2915117321f747ea87e8874b1aa439f87a70dc21b7c7fe883d1732024c91883250fd2073416d81ad081608b41138b2311320e9440c4edf836e1fa2767c80907f515ee190857a9c4b1aac3ca8e249d730444735c3f507f6091c1374e2190de1aac3ce8b691122046c00b822d14ee3bba6fdc6ab10de3b6a3d1c86f0f4622446fccb1d097e3ae25adcb5b11c9357e00486b51c41338e17a8a6088631aac36f86e1086226d474784df0ed5016e05c80bb0046016a3f4c4170e16388496787e898431b1c58389d30a5a34844268ac700822a442fc9333153d23be54f852d00822a442fc8a61156a2a1c6fe88ef12fa2aaa477c31b108222b47358ac287873c54548850907862a7c6298f0d071621844198abd14a6160438887410e7a2b0c55a844d19c6288418f839105661b640d58d51113116062aa852d260e209c417885916ca2ddc3b782e9144228ec6118a05001a01540439391016e24cc47781b7184110665bb876f08310f0e1e18f150702294c7038b970f622a4431f85810a12357c4148827107a21044488b1d156a28ec25f844d271a1b9434f84311579357e1e1838114a60e4451082771e2a381c548863f0b0217e433185550a1214b41f38ab5202625dc5c4891d138214d42e48abd083e11dc4378eb887873c54548863f0cc615542968b69157a0f0c1f38ab50d3e404c226872512f617944d28eaf22de28ea1f3c73d07ce2dba1e1cb69104e20f44498ab50f4e0f0a5fed04117f926f609b813505cd1d9e00e8ede8c1b0a241ac43c184fa3e246fd410b8ed6137c3b84035937a21dc144803502161ac459685192082336c1019381056a0c54306403590ee20fc144801f04024f441a983c104aa3dbc01a82b9056a34cc767883b0ece06bc80486b70b5200546fc80ad092934ce41a85230a421dac3b984b709291d9e00f887705123b3c41d8579035e402435b8767002a12546fc4035851221dc9e8883f006a4e0428c8dc72861042e43b82891a660acc15a8d0506a60d6409e810b004134ce4de8877107e0a2418a860d1a0a080c15c904110761adc005803506aa357c01090b11a65357e00e83ca8c1b21dc7ef410b907e00d4085938101f214642d486570c1a461a4dec877107e0a246dc837b063e341415a8353203e0d641db83b9004200d408593811ede03e428c85a90af226f46af50418a4a148c005502986e642fa812d1b70c664182068c5b7064201b40684e238b6e388a7f5c01d003e0f22650cfaf19423d126becac315562af43bb8d7c9fbf0d641a9813d079533de67b92709eeb1a7c13a886902713d6e1aa935d021e005a72fc5b320a21534751936c99070e046414e3d956a298451d8d4114a533ae5348a6b0d2e1c64362477f90820a1c18a908b003605040e990d689eb16c442a85a924f21cf4020883f050e13d436790b31eea422c00581ab0db615842b4841d0efe385467590d723ba0fe270ad3dd02d933ae14383b723fa0ef42478481205e21ec5818cea9b8314242cd8fd90a6a4334029804b1fbd2e7e2938b9e99b721dc10193d6981335748b5876c95071a8471e49dd87c247c24a3c6551fd523063598459020f4d4c3299259020e4d4a160d169058108965e4857f0d5208947aa873b2816005c460900b1b8123065e48519204a0b06541858f140108965e48cdb1402089428c8f5a844b336c50086a9179215fc6e0900b1eb641444608015035620cc60489470a9e1b8c37282c100ce08924a3ccdb140215fc5e48f5b181223044198dc120161aa44a389dd1779251e5e4843519b628042bf8f5b181223046e0900b20a206ac00a86a9128e3852604c57f179223044198dc1201641440d5801510861aa443a88771f1a397c60486e099b71aa45e4857f208237048b488430a322304805883320a200540d5902910ea21dc72f8c09886a41140338cdb18120adc19480fb21b5411600581f9208941468c191eea05340a42bf8bc9208245a428c88c11b821aa400a81ab0dca082c21a8e159c2a084497f887a9c2b00544198bc90a3237042bf80670a92002c822818903e2385422d8501004219543e481350d1538564219353254a3852814c57f179241048b48519118220cc35486d70db240a42a582c100ce465c2618225844a41140059211083a4d4c26e8498a08b064c0e6870124b241549a950418d522f242bf90251b8245a4460883320162ef47c689dda052019c4ee50298a9a29048cb4bbd8dc2) (q (ReplayFast.packedGroup 6 0x291c543883f01261cfc12480c5148a0f8c5238a870b521414305844314762ad440f8a8b962638f2305c5730af2182c0a190d90a9d29161f180930e7e09245d788271c2629145238a79141e0c7c5e9839120560b3e2a282ce94f32ebc4138e1301261cfc12485a917a61aea523c823103e143c4fa8a2b07de2a22522cbaf104e384c1f180930e7e092414d86bb147b2a1c2878a90944b46bc40a49f38bee1a024e1caa314862502394c24915550de61248aab01261cfc55a887d0e5228844e18a2503860bb46a18a3d06f203149bf49c38e5228ec049873f049221f471e8d41018a2f949814729944224d44ca869701261c4439489f3138634e40d080c51692289a394c939134a230c49a89950d2e28940e1916f03420bb439481e2938724d4494899504920bfc4f989c319a627141ae87752212288a4f9c0930e2225f649c89a5118624d44ca8697038645bc0d092430e5311944c244ff94ca21b427f457b8b061a5c226897d1a5217dc8678a428aaf28845558a5314c22ad47038bb889ff29a451f8a6b141a2ee452a43e381261cfc9178040818b21cc8128c5e81270314438882710ae024c2d485b31bfa16dc2bf885910e60f8c18a831f15222a1c2878a53140a376453043e3818a21c44138857012616a42d98dfd0b6e15fc42c824907c60c64437887323422aac5438abd14a6281451d850f152d0f8e062882710ae024c2d4824910de21cc43091a114422aac5438abd14a63e1c530850f0d324462049c0c5104e215c2bf88590492024c2dc83210b6229d409cc86f23422a7c2fc85d88127031441388570afe2164174886f10e621c41248093062a0c7c53a80d715220f8c5238139145d0f8e06b939d14a628145f28a3b156a0e2600687288273142413e857a812703144138857012621cc09c422983422882049c0c510e209240ee87d9018a209c42b85bd10b20c54049831f2501075600e801b0fd503161148bd9018a22541ca91c520c21e5c3ba824914422aac55e8a530e3e298209cc2490b5a5072022c0450015031612482290f2e1ebc6278af920aa37f46a981dd09fe2f6408c8115021e32b42fb87ad0eea031409c81d5151620b41c441d5954637f40ee85f707c6155c42b81d51486250446f88e524c6449c0eb91df12ee2c1c4628f790d8a2b9c8bf4557954637f40ee8a91157a21a44a089770afe4fbc46f8b070aae497467545578afe4a4a0eac82d20f6342c9e881d487c709cc69c8d0b27a20d540eac35907c60eec103885f000a02bc96f413990823822062c24904521e5c3d78c4f15f241546fe8d5303ba13fc3ff8bd90232043c2fb883d24622d5406b926313e609b4123824504860754384903f0d2a20d441b86b31ed6110c5218045018a01ec09c93b30aae25fc47b8f83148904e65ad813893e70ba40ee831907c60c8c2588d3915562a7c79f8a748273283c5318a7913e639c409c5055845213fc3d78d5304921e5c627883f10b2215c54585b120aa0c641f184b12221415641f88570b622a2c42c8e0906493bd6087903f06aa063c10344ff84521e5c12484ff1516215c2bf87af1aa62be42fb8ef520a93826114824915161ebc6a98af91c12415641287d89f0f294c7c1c2771441027e04f800a9e7f43445104ef58b6217665558a75157a30e42ec4a8b90b208a43d78d5315f209243cb8b65062a2e8c77a4a439486292c4368a8a9deb035c412857b1a13294c677c27d147520966778a748af72a8c95d8825127a38f227fc22917b204643d78d5315f209243cb8c4f195a17dc3ba882d107a20fc6fe81dd071213fc40b82290f5e354c124879717b204540878cad0f5a20fc41e8841105a075c2bd87eb27a23a8227fc2290f5e354c57c883f03ba09243cb8c4f1bfa20f44168bd9023204540878cad0bee1eb43ba84ff071215ee41f883d1082075c91483fb0ece41ec7504389a4c62e8c2bd82b514ea3cfc6358ab484530e244488893045200548c4863309763424662942c9a1320fc41e85f7049250b41f4885f0afe1a065558a7521062ad2114c3891122224c08d8017160608a440c8b870d0248a442f49c3940e270c51743899122224c08d88570712005c11488190d022e1a1c4c859002a462425d83e9285909263a087a707120924414882f10b22244449811b04520fa4a17801684931e9c3a086df0c76209c12488568c773e0c44842498c760e243a087a70dc2089c36f882720aa21640d6824900120fa499a88988c770e243a087a70dc2089c36f85b31aa2224444c882720aa21641f481ad285a002492d43898f4e1d0440c88110712006c12a82531f0e1b7c3708c5b032a3bd4419882710e6415442c885705d234245cc85b30b721a0492d8899000e0d745cb80a905ce4e7469c8a21053e249c571863a9f0f1e9c3a08819105220bc42b88910d0246245c343898f4e1d046d388111f0e0e2435487ea87131e9c3a08da7102220647c38c5b1dea209c82a88570fd634242d98681071141be12982451021092668482490dc141a691a8f3aa0c7463c009811522892fae2908bea953b006c54e4bc5850e0b845e281351c293d6e2618cad1eb54176413835287270e4c6a8505782d2034a1c9c39322a5414e44c83df2779411e13492329f1305a418e839107f6462c1358bd91aa233da0bcc6a3128205e43784ecba1ae411c5ab4e2b8c56) (ReplayFast.packedGroup 6 0x103451a8ba31bf5095e51d8a75152228144128abd144217e47ba4249951a27fc57b8a1a845301cc99f40c5850e0a349088c0c818721dc9a540bf88f62332049c0730b663d0442d407381261cfc55a83e3018601cc5f982570b5216cc6fe8093018a25845218249017e15fc1b1873f1546288452983c111fe31c454340bf818601cc18c8bf307c6024c12491e5059e0e444c0889919360e2452390d516ae460405f8a4480e7030c03983a9045230945d64229818a030c1d48e17108201cc1b183e301261cfc3888249079216a428c885b0b16107c38b82cd15ce21bc5558aa3045229845108a53170a27121e4c4ff147d031603980c4875301cc1d480c5818a29d21d4c073075229d21e0c27711c90ea612480930e7e0d8c1d480c31c320d8c1f180930e7e1c441248315175a470c4ec857f0b6621bc7658dfd154606dc55a8a8705bb11344cf8c7081870b7412b8249152e030a1d4c3e30aad0b7616e80c300e60d8c1f180930e7e092460083a914d229945138a630d2e11348b789a1134e23fc8098a6720ca3c6c5408d3913850ea65d788271c250b76049873f1569030e049873f156a28ec061825723862e8c049873f049221bc16e83a8859f470c413883304920c7c1c88c1f059e2f4a1d4caa3150e294c33d8a0485bb024c39f82490186095c8e1886f1546209c4188ba30b5229e430584431515095e0398a74818701cc049873f0e2209240618257018a29ac4f88a0d24ba4494182800d03c6242c49484a284af024c39f8ab51a72030c039836307c6024c388869704ae29944f88a0d147e49748928305001a21b458f425781861a5c69c836307c6024c39f871104921aec12b8a2b144628a4436844d11be2694645425781261cfc12486bb01861a5c69c8139940a0fbc54340c380e6024c39f8249142a2a845348a2f13f21aec74e8a7a80e70d8c124852d01861f6409c807304ae30041918c330b72426c0a190568273030c049873f04ae14b4124813907523004191926305ba27cc44843a984920d8c06187ce8273024c39f807304ae21cc5298063012601cc439871110de1cfc2968ea08187024c39f807304ae0d8c1f1824917460c7c3ee839113022a8c52188931132209c81585f717a6011c2bf853712d23424471407384ae14b41f1824917e60c6406188330752291c1e081390722479415993dd019210fc03941398752030c12b8bf30afe14b4124813904920d8c70b87ce87830ea412480c304ae2fcc2bf852d07820e441e4852d04ae09241e0839106c61f621e0c09304ae0c6406183c1208e0ea45f988410a5a0f8c39f889907ea0fec1df880d100600841f081190c6e12d423085bd0d9e01ca230c3a9018620cc12b831917e621041f180930e7e300405f865b2116139c004846087c3095c06183a917e615fc2968363049247943e783c9980204e21e0c88b1d9d0ea606182570632024c1d48bd9111620246d643a984ae2fcc18c83890b5a4ccc061883310820f8c049873f11322e5c27e83a9208e1a3c1d283bf20a619821d2c2e105be0e946e243a987da0f840b0881505c20b7c0548253074b00140e943898d060e4a061c2570632024c16e889311223c64124809306c6030c70b852d04ae0c6439f88410d9e29143ec42dd8f5a20245cb8bca81870f8c2968257148e0c645f980931bfa196c2de82dd074a02fc061809923ca411c01083a907121eb44048b9707f50ea612b8319208e024c39f8bf30afe2104296836307c6092425883f507f22e5c4068809163a22447dd84e70bee2a8c52184610012074c899929323bd0e9616e82570632210429683e301261cfc1d48891074a0e2425d91b911d10ea612b8bf30a5a16f45ec81630126202412b8319108214b49738d2b07f50e2612b852d07c6224c44883a507be34d216ec25717e6024c29685bd0e7e15fc18c884104921fec66288910bee0b741c487d70bb10b7612a8253208e030c16e4389804202641df88e886f30ea41e0425787c62a4429683790e5210b45d1836301261cfc38882490af623bc41f8389062a2eb414390b30d9e15fc2d6819504ae061c0c08b5721ae02942b083c9107621bc5518b951a421b1c44585f913364ab44fb8b6b09d239721c4c8ef107e15ec29683790e5210b45d180930e7e4e7458985ad1476216c1748c8d156a294c1c48a0496270de45d1939d0af614b4394842d01261cfc6e58a61156a294c5028a3b1ab60e22477c57b06f21ca4049873f0e2214b45438ab5140a4a04808869710820c544ac90b3132a45222bdc3790e522e8c1b183e301261cfc60188ef150237f45438a3b156a294c13e857a95033c2c2dc8827181d23be049873f06f2300c99988ee86f314b41b1824906f22a0470b87d895030de4296836301261cfc388824914422aac5308ab5260e1f645f281a105fe1a5c610436387c60d8c4124a47802a004431b93c8948b47941438981189a35221b1c3e306c629145f985a914790d8e5228e1901261cfc52385a9175a162c38b80a3014a0d8c3158211150245747ab43638492024c28280c5148a210452385a9175a386439f858b10b61c5c1668ae700f6107c17483e30e220d8a573cc5f1076353c851436395562a445308a0506c62a7c2d08153001a23c405c4a4787c628f2522c249148a291c54bca9718ee0de254bcc0306f1291e1f180930e7e)))) (q (q (ReplayFast.packedGroup 6 0x29d455e8347158506d616a81b50692010441e887105fa1cf43548bcf10b23b5c19242fd80e60d240da82d5015a21c44c6852911222254118929b26d644c459d863d267e0bf47438b9c868f2a7c5028c5d15550b560da852900e60d24020883d015a21c478a8c2d1ab222545f08b97163a17cc688912110760b5469c844105fa41fa16ac83d06321ef45bb41b580e60d24020883d015a21c416a8f6d068e3c546168d5917c234440da883a87932af45108ac31efe2aaa1a3c34900823db416a883d015a21c41e4873d068e2ecc68889bf112e1b8441d8b191a9d0d1e039834900820f2439e8f6d107a02b41a383dd0be24cfa1a3c07306920b541e483e100124cfc020873d107a21c417e834687c321c483885f3021a3a4a1e4c073069202b4438898d00e621c41e480131ab243ba1e4c2d50692010441e80ad10e234441e4800b0a4e1f8a1e4c34910e2010416a80ad1a2249c441e86b51ace35e428282291f8e18f43278651283e2e7216ac871112201cc1a48041107a21c425b82d50e7a1ee4118889485ab0b544448f6b092d0b5626f87e7281e006c7b682d486930d2466043a9822e08b4158839a869321c41a4436390c2010c43192bb069318840568675112a16dc8db848d0bcd010e55e8869152100fe01f8c010692010c0398ac28087010c1d48349153e2b0c0fe803f0b6220fc5cc874110b614848bd85190a0a0d8c52a8a0b14b209d421686970342238c4c9898486c72884290917b0a32141413a83e106c646bc400815f16c50d8e28285190dd214848bd827507c2148c1e4845f06c6026c32a85748793194c1e443e18dd22a8c4a089351a82329454c43c98dd214642908523079215d422f84d5003e138c348868902ca18e400a84c315350f260e182e90e2201ec872897d15550ea651d81fd83fa00fa1a4c03f069207f451d4349814e0af428c87ed00861ba401f85b1107e2a7c4288257071634c212bc8570f461d12053c7ed2541010e0538a9f04ae01cc561803f03fa28ec5308a2104ea00fc2d8883f10b60ba45cc871103fa41040b885190a4220c455a8a7500861cf40d18be51556250c0d08c7b119224b440d86990d362c1c55e8f0f0d961e943c6939d14a6493406c8a90808720c41ae835f112a294c0218d5084af2a7c053803f25423ff455a41fd8b621464292831b1c6d029e600803f807e2a7c2918519014e2b0c41a85050a4200fc0fe8a21054e2ad49378a75152228146b98973126223dc4b4805505925094418883f0fb20c140068c2b007a4f8c05b8669157a1b3412b889300f61a7c18c8bc30eea319c52942a7940a1f64182873d16ee2cdc0ca82ce83fb029c01f933e814f00fc03988a51442148428c803f03fa3abc29188350e821c0c0ca883f10b20ba4053855f0a4a341c38582a6859f2a7c53a82cf15210a9e53a8a91054e0b3e50282cf14750a9e54a89f7145a46443928275121d07f628c81b58a0a1f62053c83f0a3214141f08856807f14642828b8107c200fc2d6883f10b62fcc5c085251062029c6298745036a07f4329834883fb04cc8208839106220d401081cb03262e9c0f8856b1aa2463c1f58894836b20c40da92b31861029e2d6803f026620fc42d8b8117e6146428280a70e7a1f62099c01d02c219548c740a78e8a148417487110a3214942918839106220d405381fd0aea117c26a91290d221a241f581670266312c31c835509860a9c37241fd8a421c4428c8525208220e44188505106a194c01081fd07520d8c6f082a7832a0a9c69c8ab5079229d41c4ca0514420e2452943c99406287c53993df14710ea68bd89528713166c7b94249a48a0fac689920483fb07f41dc835b233e0d4a01fc83f1732146428283e10b5a20c401f874504924a8201fc3890ca6195401f856b0a4a148c820883f27123a544a883a8871316b441f83891fa10ea62d68f5c869300741a443898b5a0ea45c083c907c64c7422d838887931cfc82085ad12a215bc0528ca3079234fc26c8acc87c71cfc2d68feb079204dc8c743c1829e180c57f88f08753141428c85ad107e215c29183a90aea02941e083c907c31d043ec43c9a31e418c0b543c18b5a20c41e086890d1a13ec8f8889525410f062d6883f10ae14642908831078205ac34884fb09761d141248638878318c408a869109f64a821d4c45f09aa007458b4389907e4ad42ba4363a08220c40ff8d328693116c0538574859f09d457b42a793ea2a245328a11212228aa124c2490f662ecc3d882cf106a20e48208519054e148439e803d107e01cc42d933f06322a7c12bc25715690b3e0398d51112a044c166d2090d19092641a883920821464153852304922244449862f1aa208b477742a78352214a124c5190a42148c28288350e7a1c4401e883f00e6224442d85f718960ba4372819504520c646b88d3914860a9c1678249059a39bc4fe88bf13f50b3e5378a6d14d622fc51342cd9722092450b8a19117e281a153c9f714ce284c8c8890e807b00f40c7c3490f4500f6153873d0f3a21bc41f80730b5214645fa803d20e6162c6978ba3180d00f639e86ab086a1c5c01e800b0522063c05387710ed6006c6d742a78f3a21bc41f8a57059a0b3c2d4851910ba2fd41538185006e458c7568430859f1aac3ce86df14ae21bc51a930517463b6a166c6ab0f3a1b7c52b886f086a) (q (ReplayFast.packedGroup 6 0x1cc12b4419a60e3e721e0c05307810e867d884f4871301dc1d0433d80120cf21c2d1e11e510c06180902885a741049ba42cd80e63d020c9c28b03250a4e29188c084df34b4455426785120e12124c2871d69077628e8ea283973a2404a40778a3a2fa2033c29100ed002e033800a81d303a400540e381c6002a077c0ef0015028e051800a80bb0174005406180c2002a02fc05f001500e601c800a80ef0a4c0054007800e01da07cc00701f102ae00380aa800b001407c40a9800a02a2088c62d1e3e0444166408f8c8e023c7a34113a2c63402084c1130212336a075c0eb0f3a01940e58f8d0f421e7c3ca81dd14ea2a445108ac9253e49bc999831902ce2814735830523760e220eec79d0f2a4e0c88740eb83ba099c3ce806522f6072c3d08f8d0f3e1e543ba80eb02ce14a455a8ac914422a4451d882514ea180413a82ed160224d45c489df1282221c351835d06ea39ac6e083231409090e02a859b1fb107763ce879524de09242b58565074e099c0e580651f1a1e740b3824314ea0774656856f05a507763ca806503961594133824917020e9c7c68167048629d40ee87a10f3e1aac137835d0ae2106431e868f0a02134c26c857b0ee61604543457ba062376c102441997021062137c3f704de15c600f801b0a023272121c7a10f3e1e543558877237635a41fb8e3504de3f0412193050ee509262b58565074e099c0e580650f423e343cf879d0f2a092443b91bb24de059c73583f710aa09bc121801f207e4812124c3a714ea092493781671cd615be1748ac907122a42124cd13022615bc1fc885524de092434984d70d1915be137801f0036140493786930d1e16b4330456b8f2a0e9c1338f8d0f3a058c19183f5022e3d84937456584ce1e747c6879f0f2a49bc294c62d0b66101e0b38f3087ff50946e58a6687430b6c2078e34832706a40c942d19892371c00542678f3a1e5495041cb8f3a1e54950879f16820c7c0e587a11f1a1e545b286d91d720aea0e5c82d1f1a1e7c3ce8795039641f441693dd25422d040adc3fb02b60fd20e5c79d0f2a0c7c95040eb8f3a1e5493740798dfe2a7a03ac60918e901963ce879524de1e743ca92030f424bb443a8f8d0d56019400280070a5203ac2f793951cbe19343288041107a1cf41a740658f424bb443a86ab00ca002c29390b5092649ac72f8041107a1cf406080f480cb3e34032807500f2010403783a080f306a414588750d562cb439e851b258101963d092ed00ca21d47c6879f0d561c3407383a1008220f439e8c19107617a403c87df23aa105a03ac7a125da1aac03a882b0a361484020873d039617b43af8266839721d4328864f0bc201e601081ff01e901d63d092ed10ea3e342f985ef272a459c3af864d004201e4020898700ea0e8203cc00903962b7203acf8d02221e8497693950f3e1e5403a85b3240901963d08f8d01da0b441ff80ad0a36469c03c89870742397c032904319b50ffe3ce879524050c865b68e95166501e603c8f8d01da21d43d0851b234e17cc7cc84930ec6458c1ad835924ae34040a28f650aca197a03ccf8d01da21d43d0879d0f2a4d5403c920285a33e3407688750f421e7c840832119b61d8c16885f5173e474a168c7a106421d847c680ed0f3e420466d887505124f446cb802120e22edc168941909c234047918ca9264e3f5418f86d90e122122190c6ab280e4a1a168c6ab051241c47fc8d010f3e3e34840913d0c2a04649f382d10ecd0b4e26183f507e604541158016857f1cbc8aa4241854614e41ff8e62831b20a441b82e3031a422a0adc247205d04be17d89d31396056c4d28ae312ea464c8b7808f103e20840978e990482236a015c8210b0611342848977134216ec5af855b17ee1bc4323802b057e08fc692428d889a143c34f89c127e9034641f832302d230cc20388a6815f01b419085b71a2a339c068813505a6300c0578c77051a10dc7138c11056d0b4e06883210b6e339c09a82d3243602ba2afc06d0e85155e43b93468a4b3be45e3903b0ed113fe13a869705da1c6472244e383860bb438c8f2689770dec4709267205e0fea246c8950c6a355a230c9991cad10fe13a81a11d0510c641e90c6812f3db437a809724b10d26004845918810d1e3f292110ae22542114c5f9085a1cc463441b59fce1c22064c09524dd031614580c4812b06d406480950c3601cc1a48f1505a903c61fd83f3026e409a064c0950c4a2be40398349008220f405680f1036a3c546168c0110b62e5c11583fb019246341b18abd1d0e3e1c17e41b5812a186c11440f1812a186c0398323267d02560398349008220f40568871036a02542dc8b6f10b6303c191898c812b02541a481b5068e03c418d8073008220f40568871106a20e429385290016073417182df013210c45938feb276e39b47d2443188ba2a149c44095868e06d41a48041107a21c404a883b050e10c204ac31b107a20dc7b6809505c61bdc42c4431868e0d2402081b5063620f442c887100e60d24020883d107602b439e8895131a2e5c1ca8b1d1a2103c618d8041107a21c42908c010b62027456880f11f564a4437a8ed6868f06d41a3840d980208a21f1ca61115a2a7a1f0cabd14a63a1c51d827d05fb2b0c61b82fc868f0d24056887100e60d8c1148f1517c234e474383c885fb2aac5f2924885ab) (ReplayFast.packedGroup 6 0x1cf41a4485186d6330a14bd1fd25ee0082062c83f0d622fac8f080c50926116414b8d8e903b20749e885ef0be61374010481d81e62c2a37fc723138233ea202c39102b60aca15dc5a90e7a162a02cc30f0b4a00345ae4025804a06ac7b2854f056a10d48f04025856e1bfc15d400180b2000401240b3888a10147b480b308e10536322864711b502fe05b80b900a2053405f478d850e3b7237fc83713d2478231ac635073b354c1cb839c8c6b150431a8bb300de0e642a886dd086a15ea31ac6ff0c6a17a47e586e48bd31abc2f446ff8a82154431ac437160622621cec6351aa62ecc0d5839d057220dc8f084bd886a1b921cecd53035618d45d985490dca4afc2f44245802a1ec457d41a7834e0e7443d8f8d048900de28c80c70b5a20fc01b904d0af2195425e878b21b2207225ec519006e413432a8451097a0aba37ad0df21fe0b4a157c0c70b5a20fc8398f1f22ba1a4c91a8528806f16b428c80c7018600dc228888922ba12f48349072818714642d68f3c806f20fc2d6885b05d22dfc38882af0a32031c0238037083e102c81b8f3b17de40ec009923509721bd47bd83eb113245b40618ac9155628846118dcf0d770684726432595923fcc5554037907e16b442d8b7f055e1464063858b1b36152c697845b0df61bd422c85f70c52460c31590ff064a12548bd9373006e04cc4e7883b00420994529887b03ea1db43ba8ac9155628ec51081051a310abe28c80c70b5a20fc5bf885b0d762eb431491830c561d143c58f3b0dea1164380854f23c2002c157883b270e1bfa3c5c5190b5a20fc82685790caa1a0e86c8c610876153a12bd07317de3c7a063c5ad107e303c04bcac30b5a20fc331803f000e2e04388825710b6214404b80c7107e16b442d82e92666198c01f8c0114c22aac51081a114ea068c4a186831ce626744988c7b138a0d745298f45193e370c43991d12696225422c84c326a6107432984988d0728ec13a8a610eea1e343bb878b1b862af4529939d10de0d7c44888c90c36206c34e869b243a2a42063c5ad107e084431580c70d261a0c839425798024a8205ec5ad107e21848bd864d0179001e2d6883f000e215a05ed2730c2e0102003c73d107e16b4331803f180202f42bb85792476194c5f6845f0012095c00381650cf223343728afb045a226495048cd97664a82003c0cf0d26046400384bd8c564a8212bc501097a005457d40bd907e16b442d80bd2666300439e8ac304ae0e2c9504257907e16b4950821104ae34c2460c01723061a2425c854a917f058401048ab818e358a01ccb2d13923bac01c91eb210d229e62d85008cd738a43f445618c02370227ccc8f18190de60e1837888a316b45f943a595562af451d8b770e7e2a8c5f985a90e220c644538ab5140a2a1c22683a51442076c1828993133a2d3449886f113c206dc52983b727f90e9651d8b770e7e229c7ac884106322a745f9857f0b522ad4543844d140a2a7c551871106c6375443e828700760edc27c83bf10121ee470a8561192e4bbc1ae83a5036e2d5c38180a900150e96226845117ae26844ef866b110d00ee1438a87156a1c4418c884121ae2eec1d281b703a6060403d8db9169600ec51e48a79c3228ea44bc50f0c8e02142ac4889908e1954788423f8de208fc37648718626389a140c59b227614d413f828112de22bc4ad900090bf004c27e84bf1ef50c6e2d4831b062a162a105c20b1b35215641f85a917a5214e8c18f429053143c2c68ad48ec7210c3b1480582c2201427e8c7e85b3328c42280a305b21acc387481d8c5234da3f3c26b23051f8e7f390050fc51f964228ba48fc73f9c010826910211f3e13f8dbe87bf2d041ef92bc8f8b2e2401547bd850e2b3a27cc3bd077e00841db923117e6210414387b90ac2326c7e4928b21660f7c27c85450a8e4a54262456190820a1c0d790d5030e2d5c05485a90ac2010443d883a8f7321049188287002a0e34135928b192e069470a908b1eb200ca3d1cb4107ea0fcc0b387a184d6005a3cfc27d05f60afa3cec83d15691d9e4158cfc8ec7169c22d85728ec321bc5d7475fa22e0b7a3adc5af15a11d0e2da85528e630c6442f47298b72215a38cc83d07cd1c2e2d98b548e070c5414382df16ae05048af46f7862a0a1c41e81cd0ded1bfe6cd918310f606940fc92848def0b7c5ab86cf828202a2365c41f0d96147421d801309723dea365c00d201615347bd804709d223cc05b46bb8b662f4c28c907320163dec341c4b90a5119ee39e8cd48ceb0c2c00686a9118636847168c048cbf0204025865b8a72445405b46218b72303a30ac5b9107a3832138c195180909160fc8233250a091413846098e82215a2f8c0a30e2d17a6356800a8bcf12346d98fae8bb31c6434b8995192a401c2ec45e18b1e1134287895912ee156c5af8085076917664ca89291d7640347b38ae88adb18ac2d9882b104e15b22d8cbd3063e471a298c5b710b9135e280801d09ae2cfa0cdc19b0a623dda2c1c169062e0fe22bdd1e1057115062a081a900ed14c640e881f104614c22b8cf8d177915be3ab875b0f8e1f1461e42e584fa22dc45988db1e660b922b5ce810c5601ac0ee8bb320a22744030409f813e038c02245658b6a15340ee80608a53140426a86531719099631491830cf20992291c5af1ced13d673e853684af))) (q (ReplayFast.packedGroup 6 0xbbc18a8bad216616b40ca8a87220e2c8467042ef940a0034185859b14423e1c1af8055267224b4493892f118624fc46288f5180a14dc29c80bb032e06742ff842107aa4872107c52d104a2a4455e8ac3059a0d8c5c08a87041e0e2c1778827107a36f455a8f870d3e1c747c542ef8716294c296818b17024c1c5438a61157a2b0c1b188590e520ba450282d505de28ec9ce82f5010e426449d86950d3e23fc55a855b08861c143dd84f909b231e451042ef940a30fc510835f12e223547cb82610e6e4ce430185ff084224b47318de285ab294c13e8ed91f0d083e5438abd15561a6456187770a5a209454882cd06c62f9461b8d7d260e31cc896899313362ad44d58975118a20f4842922b0e52171c502932b00aa30fc510418b8a5a2af456182cd03161dbc5c08a8707862aac3bb88e5225a2ad20c5c52d0e22062c1078aab0c162af45558699266635f43ec804723c9083e1b18fb108a228841ec8a3a83170f0c39e8a870a762ad20bdc52d157a2b0c16683630ef24a7c177888706ba0b54548882507c2062c388873d156a1a7c27b89a1171226b46e9836508fa11e4107853b150e4c1c7c5853702f6347229dc3631f6211443e144f78d3e33846658a8708a228ea0c5c52d104a1dbc5c08b77140a2a1c51d8587010e13dc4b48b4d12ea156c2218b81150e2ddc2968825157a2b0c7cf8ab50f3a1aa460687bb082e16040c544f78ede281454385870a5a0a6429b8a21008e13dc5b243e18a5a4a7c16a882505de2b0c55e8aab0a5a2f94639899b118a14ea16ac363008202b441e8a5306d628845b28fb10e7a0b541f042efa53e14b4300888315220104056883d05de1cf42188b8116ee1dbc5b282e9150e28ec69c8a0526022882177c6011522183c3088abd15861de45618aab0e562af434c852d015a294c02082cd06c62334639899313561d540f481ed1196392c16a86150fb10b565618aab0e562af434c883d275a3ec414386f70e9235f2166c675253e0b5417788f1057a2af4474883d059a1f041b18b7516ca288413a8e87107a0bf43548e1f0e0e237c33588f3803e4b3a478c8e9107a0b3451d8b73253e19d616a82ef150e23a441e82cd0f8222c45648a3d0e522dd44728675147630fc3ec86a91c3e1fa446f81cd08160b6a472ca75107a2d941e187d88ceb0af41778ac911d220f416688570afe1ca45028b7505aa2a1c561836314c223945d18a5307c20bd433a893891cb0bbc16688e9107a1ca415e8c9091630254564485d9dca4b744bb42efa67e0b5442e8a75150e0bbc1e1926e90bb0b34474883d0a620b5456187c105de1aa470f8707088606dc42e82e906320c7c45848df8dc6060471a48b1953e28145438a3b144213cc2d08737001a021c872895d08e514c6191853085df23a441e82cd05de2d9451043e3950e504c51d42ef91d220f41668b7305360b541b18a9f05de025451d8a3d07b309d41e442ef9586228456442d5859a2dfc17783e310ba0c8c1ec82d485df23a41f1885d06460b3418c831f07b220f45ba8aab140a29d451d82ef144121761668cab11d10f663e082cd11d20f8c41e86a90e0e2d945bf83d887c70b34474883d07c621742d6933e87c74a844588abd05d223a441e8ac3059a1f045cc88e5062a29845028a9f11be1cdc55583e305a923963e082cd11d222c441e8b99012a2af41748ac3144229845028a9f11be2aac3bb8699186e16845bf8a75104a238602a8db491bf20f43548e1f0e0e110c0db85a10e6e0034279847316e232f2458c8e9107a0b347d448ad8d661ad400544b1876e12c2455c5b310b618ac4398aef1f4e024c2a988ab236d1fbe4ca8b8914b61b1a366ccc7160904c60428130859b237c04a871115862af4366883d0e7a2aac3bb8699059a1fbc9998a050fe229d44128be50fb2166c18a8287175a22c42d688e08fe34ccc7ac85b3012629845d688731442318c52947ef859a2af456186cd0e7a2aac34c8777107a237c04a8a910e222a7c1148a750fe21fbc50247f18b6e2fcc99d47ef958602c400688ad14c20c643658a211e6e0684182899d12261fc40f346cb850e2f1420283bf1c290b3655e8ac30d9a1cf455586990eee20f446f809515221c441b18a3b059a2a7c99f822914ea0f8c7098dfd150e28f45028589087e28845d190ed14a50b3656187ef0d9a1cf45558abd11be1c441668a7517ca182c63980c7133628145b5859b1cb9182e04a882514762af434c8ac30eee0d8c1f08ba311e50b3646f8a3b157a2b0c366873d15561a643bb883d012a1c441b185b3006e250c315885b18162a1c51e843f144202bc50282cd0b1e021c41886cb0a950f8e27985190b520f8c5108f37115a266c5308b6b18022814305800d0b423b021f1c5a917a60f8a46fc8e90e7a23c447288de91e32af44788ac88e93011c3a448f191d21cf49508aa5107a1c44472926f15222aac34c836311e2266c462894314ea20945f286010a7714d429d859b008e28141918f60928728ec2d9803717a628f4479c43f144123c65618f3718e6288453a88ef8b662f4a474cac30d9b1b3455a48e5a4de2b0c3668ab50e7a2aac5648abd0e224a7c3f79333119211445028a7517ca4c1c62148e18dee36c246fc0950f6a1c4486988cd812a0d8c0568be524de294c1f08bff0649232692f8f5924051e9643787a48693) (q (ReplayFast.packedGroup 6 0x18a47bd41a3827a00120c5c731254105ee5298a3b156a497c0318a870cca05ec7118e9d140905ee2bf8a5310fa0a6c92f8063150e28ec7c38ab500f2010453a8a9108fe1a0420f93f9051a2af20b6c76b0ee2137c24a40c9a63a0d4a05fc01f0036198204bc0731149024e13a88e2800f001c04a8a9102ee288404989e3134625b44cb8abd15863cdc55580c9012e1cf40bd8a9f017e35cc99d83c3140a30045434097957a024c4f1899702ee28845618f371556001c4d1892b156a3e7c5788a87147607f40b68a6126762a7c1c585ad012e294c7c38889140a0d7c6368a750c560aba0b6cac30126278c4d18abd156a2bc451d8f9f150e03244cb817714423cdc5558b7318021144177816c82f7001c04a820f16ea29d2003c1771442024c4f189a312da2af4561926f000e2a1c0bd8a7503463e7c55a879d0e7a1aa45438a210fd24a8446f876f083e3c04502417ba4de16cc0038a8702ee288404989e313462af45618f9f156a20f49508e1317e6216c5b78a3b020a2aaa003d26f157a024c4f189a3059a001c01b92a10b5a2e045b7871109ee2ad2003d26f159205dc04989e302f62a4453a8a2112da068c0038243140905ee510804103461cf45c041778126278c4cb8ac302ee05ec555872b03162b249508dcf24de082e4778be483172af40bd8aab0d322b0c3bb81770126278c49b89971746294c0c58621140a31cc53a80370fe223bc5438ce31475062e55e8ac302f62aac04a8a910d321ddc54f8229017d05ee0bb8ac302f6062c54f82ef16ca4cea0c5c17b0a5a0b3455e809313c6268c0bb820b012a20944868ac3041e062c310873d14c20d24502831504e242ca105cac30e6e4a849378b6509ee1cf455a417b82ee29d40bd92a111de49ba0bdca7507a605dc05f8541176616cc3158e811fae216a0bbc09313c6268c55e8ac3019320f441f8ab51f3e2a1a049cabd15860b341b180c914ea05dc2d9817b15561a640498ac90f6a097c12d883d108220fc55a8a3b0e260a9c6658df31342082c4ca8a3d215a3fc40ca8db914a5096e12f80931592032453a81770b66096a153c0932541097e0bd80930f6a2b2455e8aab0d322b0c3bb80c914ea05dc2d983631442228c5308f590cca1c44105894302f6024c3da80c914ea05dc2d98a2115922b0c55e88a314c219941058a910e223d6451d827515561a641668363107a20fc55a8f8b150d024e55e8ac302f62aac3bb80c914ea05dc12f8a21054e22ac0498a531c2623ac53042a78c56209c2b68767129e2632049c5b30cca1c44315885b1156024c17482d510623a042a58047083e1aec55b425f82ee032453a85b3054e303c12f42a78c56209c3b38fa7195e1304581425f819229d40bb85b3175a05ec2d88ba30c562b0c049882f106234c4805854b1ef612e42808f3b0876007c26c80091f9905ee0648a7502ee16cc0bd838b16de097c6de8bad104e2f4c781425f819229d40bb817b0c5616cc510866504be21049998bf3012620c4740854b0dae10dc44c811709ae3dea12fc0c914ea05dc2d9817b07163e1c5b78ab5157a2b0c51d8f0315e215b44d38e1311fe28142ed816c82f7032453a81770b662af45618363159205ec51088a314c23d6451d866516de09d42958ab50f862bc40e182ed147a26a4003858b127a35dc38b417b9592032453a81770b6605ec12dcbd3253d05ee0648a7507a605dc2d9882b105a4144950838d03564bea0bbc0c924de02fe53a80bf02f62ad404a825b147a16dc0bb933e84b7300499f417b817e2ad45618abd02f62a1c41f8c271e4205b499f417b958602545028a9110962a7a0bbcbf305f905b65028a21060a2ad453a8a87184e2dfc28c8bf314762bc44d089a909fe24f45558e0f057601ec38b40bf812a2a4454f8a75157a2b0c1668363107a05ec388873d155613cc3bb933f1c2628142d0800d054e26bc4dd8b31210a1fe423e847b04b2096c12f816d14420c1479b81a11336267447a8b6b122602fc23981e300f6110c0bb8365150e309c5d54365810a020456c416d863e0e441f983fb026e40b40b642a794ea384c5028a9f1586265c4bc8f3714420c7c5e986cb184e147c51d417ba67e20f404a836316ee14c45b28b7f10ae28ec5028a21150e28f46fe857f04ea4cac1e4897f0d5224f43f481b707c50326296817b153e0d940648825059249bc99f8b7714760e8441e8b6510b22884174832304ea3cfc55586a9054e0f9a1d0c825156a0bf651d8abd15860d8c17e4349956a0d8c7818ba30f850a9e1a482a6819305ec064436582f6032455e817b05de2aac34c8ac30eee2a7c1148a9085fb1f0c7f88ba314a50bbe3888a9f0a5a2b0c1b1873d156a49bc020882505921794279859305de28843e1933f18020c64502800d060a31d402a896f12e613d44ad88f71262052423a80b727c6056c735841f00f61ecc0c686e485df1c4439e80410bca20949378ab5157a2b0c1b18ba314a63fc451d933f107e0e845e9417b8a5a2b0c166817b11622b2454888250316083c17787110a5a2af456182cd06c62aac3bb869906ca28841ea8a05266628ec13a82fc87ab166c4704365957a0d8c5d18a530d3214b4639842d191a264c4cd89ab118a2cc4842853503d207b4250847d0c064f6a177c71114c214b455e836307161cf45298ab51a6209844209333140a) (ReplayFast.packedGroup 6 0x1c2c55a8a87089a35fc3a08aab0d2e06840398ac90e4a198c006858f018e0c147ac8a6106e6024c20f8d9b152203fc14f82790bb2268406840ff889a24b449489a501a308fc2f040938e4a34ec4c240399442000c56180371afe1d0455581a100e62b243858ab50b6620fc28c80bd10b60ba401c8a050b16003420f8bd5130a070c4ce8b07147624c44f28f5913c2298442f8a5306e6428c2ab82a51baa011c44385f721c500e601b8519107e000c561870b156a35fc3a08aab0d2e068439285b300e62b24709933314c228ec1b984ff19be242c4d084e308ca322a01bc003158600dc5aa803714ea000c561807315922ad40208a910c0200e4510809301a22aac3a0866481a31c9453a86970831024e01c8a21008220940018ac300e645ec55a8037107e18245558be50fb2068434b898513264ccc0498a3a807329d40018ac300e62b240208a910c0220948bd8ab5006e2eb451d8039107e300c7d88609181628145308aab17ca00342cd869718d60f04140878f1dcd00e60018ac3006e2eb453a8073159201045488601104a2ad43928a87260e031c2268a051f421d045f28ccf191500de53a8003158601cc56486630afe16b42dc8a871d0e281401b8ab500821c940638a911082180401c8a21187e0c543a090b315562f9401fc1950d2e348201ccac300e62b24300844d0e4a00340ab8f8f14c225a45c48c57169a1784410823e806f16e4502800d0b5a3a1c543857f14ea000c5618073159220f439f80d71442110402a83050d5210c43f4803711be25cc4b6841f11ee24c44f1865f0cb6021c51d8b77039a0b2c53082db07120dcc0a7830107fa20ec0ca8e6310c2396c3078775110d00de5438a210fd23c0420f88de80071fb40038003155600dc01c85b3221e000c55580390b662dbc55a803f150e1fb400380370e6e031c50292a1014f28ec2d980d1014d031e51d8a870b1e03fc40f882307dd029e2d98e1317a6281474e8a20807f000c55580390b662dbc55a87ed000e00dc5648737107e031c28c80bd10b62814174800d007e28ec05381c31f6204cc510858b04ea10d438b811300f6436452982c71e3e0dac49a89390bee277c46187f503c900fe5bf852b0b6620fc42d851916de00dc3558bf306362eb42ab8889086a10dc2f882af02223b440d3918280731fb40038003155600dc08285ad221e000c55581050b5a2dbc0208a91107e216c17487ed000e03ac55a8a75007228142cd800d006e2b2435587370cc628ec0e180a71f62288401f827500aa3dcc487893314a6065403d81131bea1b92082c7ed000e000c555803725423a1c5438a75007228142cd800d0fda001c0018aab006e2b2439b810510822ddc18c873d156a0104226917b152218040ab8a21050e49e43bf908b22be01ec9b9855b0f1a25dc4bd835d13be256c44387f308e5055e300831910820c147b98f8f14a625a45e189751a3d04167438a8714ea00e4502859b0fda001c0018aab0d561cdc07f8ab5107a1cf45b285810fd219ac46f824b260a03d207fca871476021c22681c31aaa2d2c4bf8821127a0f8a01cc7ed000e000c55580370b724ccc053832301a2216a01bcc51031d000e3f680070e9a1cdc331803715921e9478d8f451942294c530835d144209840d082ff138a24b44938929160e230c571893f129a401c60281df140a4ccc2dc80c714764e7454382eb037606fc1ed807b011a052406788af0006045c48089190736055c10680ff03de0cba01bc6bd0e6e1fb43c4929f00723ec408280371442068435e8a7509462e0c73941058fda4a7c01c8fb1144206842d687890d7a1cdc1f2832317e629d47b08a3b1ce6011c5cd40398fda4a7c3c486bd0e6e00e42dc83e50ede0c8c5f293070e8a3d8441e804717a636742308a2080731fb494f86bd000e00e443b810505120c7c6dc837b269a12ec682860d02c24e04825818b1b3504163f68007007221dc1958a87140a163c006929f0e6e1e24107887d0d7a288422081a1060a16cc464818b138e28ec1d98275010e20f442d810513c607841ae8eab008e154c2a791830c5a20e403b81fb052a068c1a941e1853e221c49785f711ea178c2a94039950e28142c787ed253e1cdc3c4820f10fa1af40038a53007228842208f8703420dac18285b311922d4c4e38a3b064a249c5488a3d087e021c2118ae312ea235434e8559047a04e645b814c80731af43f68039156a1d1434b8c3f147609f409c40398fda4a7c18f8a87140a163c00687370f12083c35e8007107a1ac4477820b14ea3a1c10f82870dee00e46d189c9006621d44858959008e2d5c5488e5d1fb206dc30087f712da07844f18195110e0d7464d421f950e163c0068737147609f417c80871ef2197c7d182c50d361a744598f33089213b47744039862a0a1c37b80388317107c3f680070e6e1e2443e86bd0b6600dc543824304be087c55a87451a2e11344c98b4d0316322a10fc007040601dc10f8877107a1ac4292883b0fbe0d1419f80211e0e4a8212fc0070d7a00dc54382431df2107c43b867f0f8244ac55a86b10fbe1dc401084c10f7e08ac950825b82c231fa121c41f10ee1af4100867f0f821f848958ab4841f21f435e8007103621846e4917b015a146c30b93951b3600dc20f8ef9150e1b0c954899300422d34100867f0f821f846fb8ab483fb))))) (q (q (q (ReplayFast.packedGroup 6 0x16f45e94037863e48c401b4007863e281454f804101421aa439e90f3000e01d42de4041950e2ad439280c710823abc561800710962a44020851b14a101d61e9857080a300e4502800d00062a7c01a8a870b120a6c182805114ea3a1c220805500ea29840a984f5059201e405680410cf6025203ace8714ea2a1c54f83c3159201d44b489750e32018a028c039140a0c140068003153e00d4543858900a2001c55e8073159202bc5558c390342076c4c9899b133a2b8c47a89131262079c12c88a5074a021c13a8b0501720a7c1d38aae815f0144003807315920d8c01c8a05060a0a6c0068003153e00d454385890e8202ec05e87750f6e22947578665147602bc74e8087126a24ec55a89df11ea23fc41e86a90fd202e405b851f11be05240238a910a8641e452992f30cde221a05dc051000e1d04039800312122b8c05d40bd80a2001c3a08039140a0a6c0018a9f006a2a1c2c480bd1352257c0618ab5107a1aa47aa87e91cb606040d68227170d030e0038741157a00345438725089a3384063847308e21f0475784e9083e298440986e704b22ec205ec051000e1d040398003127a02ee0578eaf114902be01c8a05060a0a6c01a8a8714763a740438275156a0b1c41e86a91dbd01460018051015e2b22028c87d00a21aac14d8039140a00340018a9f006a2a1c2c480bb16d649bc05e87410f2a38949fc89b5083e10dc2388725156a20f43ea8c091ca102ee43e8003125e49bc02886ab00722814182829b006a1e5471293f9032a26d421a843716a6294c43b876b02da1f5428d8ab50aae021639280c680a300e45028305001a000c5558c39034202bc564926f0fda01444cd8911125e401c0f381e3201a06dc0428cd3156a20f439f8f5e810b08dc3c78791119e234c492826306e63d9c7f488b680a300d45438003007228145558c39034202bc93780bd1592003454f858911ea2dac47f8ebd192611cc23880c30d7e1e4454f84ef15920c140068a870b1222943388667110202ec05c8def009201440428a3b119e232c5bb88b711ae1cfc13c81b9053e2d3c64c40c3807228140068003153e00d4543858918722dac55580af24de02f423988ff11ea2b24182829b0ce2199c45280b91bde01ec51d884116ee0c6439f8bc3156a294c7c392f3131502f6221844d1d4e2ad2057ca9f00e6258499e40a796aa2fcc0638ab48073000c05e8a3b014e02bc51082ed007201cc4528e1310561b42053c035017a28ec0018a9f150e162453a8e87018601cc03c88a5014e1d0438c8ab500821c940e1844d1bfa0b7442e869f083e2bac55e40a780e62b2454380a7153d030e53a8a9f150e16245618007267e49bc27983230786072c702886f15562a446fe82c91a1e32d455a8969171220f43588975131e399c339807b02924b9c08c86371aae2b7c00a84b507020e448749178817b00f41e780351c3229d415e80b100062a7c5438589017a2b0c93784f30786072c5558a911bfa0b2465a84b112d22e245298975120e263c7038f4d0ce6055473340bd950e2a7c0398eaf1592029e666896912ea3ffc031cab50082390201fc06d004900d601a8003007e3004452403f806a000c206403580062a7c50285a1006a29d401e803f00e6072c561800715220b240c7873709e62aac5f28cb51716397201fc03d006a29d4502800d00062a7c2d08ac900f200fc51d8063053609d402a907f24be1d040538a53253a05ec428836b0d5224bc49588c513c614f460a8886814f2b2492f8a75140a015451d82f900f22a7c19580ad152220948bd82cf1ae613d40ca819d12d225cc0a886691c4a241c47b8f4d0b922af405b8e0b08f223e2031c03f007a00d453a8003153e28142d08a21014e20948bd926f063e20fc87e9231155630e455a80630d2e294c1bd8d44807f00d4001803d007e174c5f2403f807a0c6401a800300f22b2453a8a9f140a168492f8eaf155630e401f94290cd900fe53a883f144248c40538ab52166209401f40a78082031406b8176807b000c04b4035800600d401e8097812e4cfa01ec5a917e500d628c85a9140a28ec17c8035017a110c0538ab5038600f42a78d2f0b1617a406187412845030e55a8725001a000c54f85a11586001c27980eb08e61b944af819517bd029e01a85a916dd00f601a8437086a16a441f8003014e00f205ec035000602f401ec007007a49ba05ec5190b5220fc2bc91cf028643642a7843718c2029e96d8856806b14642d4883f006a029c8e785790286436469e40a7806a30e45028a3b05f200340018a9f014e41cc3198ac911422b0c45285a916aa21542c540a7888616a454f8a050b42107c25f84711a6e257c0238bef11ee02ec0a98a6116aa00de01b8006806b00d428c85a9107e473c2bc81430d0500d600180350073001c99f803792c249ba01ac44318722aac51d85190b5200d45108b55156a322c27f89a0806b01cc00188551149000e0018ac300e62b2401b870b0b662ad43928039175a28ec05781c3140a003406382f9107e215428c80bd0c12216c530900b15561a5c049878b0886030c12b8c8b27fe0ab42fb89a11352294c01a89df122637540f283d7110d024e27e81fc8073000c56180370e162ad43928073159228846bf87411556068401c8a87089a024c50293331476029c6458a61134224a488640939586) (q (ReplayFast.packedGroup 6 0x3544054818703024114383841707a22f643fe865502ba1a3a021c0a90006025c0d28181035206546a88faf15462c5402190650e8e075c822877519ca02fc8808bc9158e08ac187830d13dd02fe53080bf151e29c428481ee817f0c3451d8a53104a0de455a40a98006025c0d281a9032a08ec121917104ae02fc054801f04da35443a3904502ee36a49cc8bd8817f45c46a88faf15463c2c27e874703ae2c0c00b90450eea2b1c0c7822b05d20c3c815830d00d227ba054c243012e000c8b881a504ae06a40548747208902a604b81a5000645c46a88faf0352095c55182431e16209c58a9065047606040ca828b0eea2f6405f816527ba0574961832901520ba401082e7048e095440b8711158e08ae42689cd132a1b1455540bf904e45c47d786930d1e15fc05f8d4d0cc2050c173822a84af090c04b800322e23c2c4138b15034a35447d7823b030e0604004825f055622645ec87ad0936095c9db84fb2749097e1218097000645c47858827034a35440c3818104be007400f93b709f61f6c136868f102a3f4c7ed425f8486025c00191711e16209c58a81a51aa23ebc11d8009093a095e0c381810352002421e8d5f08ba1c3c3fd88011132131458141ef83de2ac2121c00325c108ee00192e1041e00f49f08097034a460c001818103520a2c00490651e1620c44138fad0582087c3d68899055608ac11bc2e30d9e0b7a115cac7008628ec51e8a5315561e7c55e421fa3063f9481e41fd83fa152a107c00322e1082e8c18f1e83fb217c21d4097812e4ac20f7ca4f14ba412451b41e7a10e4dca0f0c37b2191072e8f081ca83730e442028e6b037220cc5fc41cb80be0ad20dcc3fb045639aa0d3c5f719ed068e5c3889904d6354a0cec43500cd065e13f8dd6831f16342cc8a6281cb080c0fd80ef01ca122400b418b803600740648fde82ff37e45cb417d8dc6102c59b417b870236aa0bbc4fb1b521a220b6c6291ea5055e41a841482ab16d42b54153873a154421b8435160615ea0a8c5e90aa1053e1c08827105a36ec7ad8892826703a400b41138c0232c2082c82b0b6a479c035905081ff1ec467b40eb851e46d2070c28707224a2206bc0550b3630aa062c62b0f4e453a061d41b035902f6397884c81771e5457586b10faa1dac6ae876d104e12cc8b58e508167088c6a840ad8aa2107c6b740a782c21a145124075863a4dea026c1fb06b100b63db87ab27350006433836b10fa09dc4ef89291236000c0628075032a2b1c561807924ca4fcc0cb82a11556011c06b800101fa0da463e8e65020201343db8887140a29d419993650e7205a42da823b1e72396c54880cf1ea22ad403d8a3b1506383c0e183b1116e24e42258917134a05f4378400181ae24a41b5827700f20a840238003158e4fcc5558075032e393c43e9265018a2b0c0ca891b13be2e24433802d015a234c467891911ce391c4a080bb110e17dc3008a751e3e1ce4543858d109a274c4e5895b12ea029c9c9800101660362053c0471e3e2a1c13b8e3f1cc6029c75893a9140902ee05d89b2815b171403c82a1008e02b430288870eea12a43c28abd017a29d441285990a6902f635580790e721b9472d843500ca28140b485b5019e3d4403d8e0f127a275c426858d150e46fc55f93e50136479c31681f9235e09ac208881509a63a3a032c5a5273e32ea016c92906d609dc03c82a1008e000c56393f3155621f493280c5158601d40ca89df10ce2a4401680ad00ca221c30784a714ea3ce42bf85b50e723bdc42640658f0a030c55e402d9252000c56393f3155603145618a91005a0dac13b80790542011c03a81971c9e21f4932819513be219c4658065110e1dd405e8a751e72169c3708a870d2a279a05ec8d31362232c0cb8e4b009e25043c98e6280cb01d44948003158e393c45d88fd11a6246446593f3155603145618a91005a035c43e92650cc60dac13b80790542065c48d88670c26392c02789411cc602f43508abd27262ad403280e1023e1f8a06bc003209d034620f855281871e5406140bd8c1e14bc05e88ce818f2a9c5388b0916921b24388900e80eb000c1b5892900ea348a062c00310fa1fb490140c38d56500a05ecef3128102ee43386a70f0e246c71f874f01b20cda057c4031cf102b625684ab110d029e0018ac7061e169442689cd125231f471889d312b6272c0068ee3119e232c4908965014e2ad40578195015902be18785a5109a27344948e3113a6230c0068d871bd2078c18188af0372098a056c6a915861cec72d87a70dc62b2420f889d1fc1029e13b86ff1c8e02860f6817e812b0a1c8474079800601d61838ac680e70bec51d402d8e7600b2031c8430b85014614392888083226482d806f176500f643785e680771a7401cc28311c500de45d88cf11fa22dc20080de806b211497b8e6905c1001e1168117002d000e0018035007228140288a21007a0c7c0038aab187200dc55a8697018e210401d8957169a32640db8b5721ae1c0c1df80a9070900ee0288a21000600d401c803d000e30e45028037156a031c1438a9f063e010468d82bd15561a5c543844d001a1624286847308e22b0c274841f00e6029c5bb8ac9153a00ec1d291fd077e36443eb83df0f721e3400b8545090a1312020caab156a1a5c543858914ea3a1c5f280630fde25da01bc83d006e) (ReplayFast.packedGroup 6 0xc16044bd80062f22112c003044912ee00192768967000c5b044b1800636da256c003190112ae00192c28953000c52e44a580062ae2193c003064d128e0018a368943000c2e0449d800616fa24dc00314e112160018a1c88ff000c500447980062a9a23ac0030e951196001874688c3000c932445580ee002c14693150a9d0cce1998704879722e44764359800227320aec58d089a05721a1c8b71245061e0c38862862b458c18a40e58ed603943b443218fa222f44dc4187a2f6218494e818701e60c848b192e504061ae41a1877315ea105c46c84911ad64c741e5434380064a7422a818686434a740c380f310c20c8400186b724ca480c54991af03610c86001929d030e03b443085d7068636449014187a53a21840c38321173e124c23043218006061c430852709264d5c2f9418780064a744309163030e0d6466d81fb20e24d5c40e418780064a740c39171000646ec2459265166618645f3418780064a748b18861030e12443b2835b1ad645c20c3d29d10c20c842fa85ed20e2080c0c38cad19b50c860018861253a458c232832126ae2f9a232c1fb1f0a0d6412a82310ee220d49874461a64a139435b81fb269e08c41a88fb31655115607991af2405114600192028883167429a853700a63e6a020c39d008103c60788898887f036409ec13d0bf617320e4c1c91e5508862878a868307060c11041d18d520b343f4828103a110f62618efe8863130c25a876c8847363400b441b80062b1a20cc28705c6439c84544178d7243aa0a8c835073a10dc0a844158d5a12f2208c27b116d10364688988880b0dec144902288070c4414382de8803169461443ef862e0a3c01a43e78ffa1ffc3d68bd9172e18c40b383f71d2a1a3a1f2cd93229d0f8605e872f0342329a16bc2d7172e18bc27e87ad0d1e0fb440a42d782660b5c5ec880b1ae90b5e27e9151229e203416b4133868a22649f58bd881cb08040fd80e500421214835813282bb05744264215842a37a21efc78f11690f669c092068247048c0ac40ff802e354407f43d780ee2ed414643d582d216d467343d3917224121e4cfe715f90f160608206859f0ef41fb41118026169c088428d80ee0a32030c061059d0f0e4ba8e99003226dc3e98721089a32ec5bc8ec287671c84670431b90d22504142831a874b3a643e38ad687431a6441442d1a3c20b421cdc4230d85034606882a487130a1c71043798f4e3b5439d81ab20890dce8e188311f5a4ac21b4c30f1cc10d8e0b4831306f60edc1fa434d84d631fa13fc275047901ae5d9806b04fd0d2e23c85ff0b910d2618884fd09f647f43d14345a6ee3542057cb89103e2b1429a8537015e10a457686a70d462ab2176c1690c5616d40b693c923b20bb219fc87712cd0cde50c805513f90cce20d8b92865f1a646a2432982321a4a0afc15f0132034a192c02109f6194c9684323a17214d218fd0df20750c6e4d588e30ea61d54141847d08f207a4574431992622c34740431581de0d520a2c4e105c605144a2424b84962c6a182c18103a50a2e14590ba86031ea44ed42ff802e2d0408c902a85fb0c744c842ef88aa3582068c04701a10bb67848bae84b7205427d84fd04b600820c6c6af0d52063216ec9b5226d0b6e1448fc285ab04641cc82b4859f057c8a380ce859b1aa46e686e081771cec05d42c985f22c02163ce8b0eda1bf47f74103802610dc12290ff0aa102e605b80b911ae040c75242bb99ca38aa0d1c7a71eaa1cec5cb80c503450a463d68898826b209c419915d026e04d41704237852208da157c0670146422a130c5190949063635686490319016e130805a855b0a2c35a883a8557460c2a842a7850e21c2146c00b0a9900fe036803f20da01da140c01f00360d3a13fc5530a9e354c95f807684e32f6444c8d5304d603c2131c84500ee14640e68156844f004459a82271671098647388ce84bf211438342579bbe4a2a126c06f0bd2400c00b4247906a470403b423b87521b92115cc171fce44e4010420980d604720fcc68d026a461a0f7c1eb03da0d920ebc22f001206ba0c3c6b90ee105de9a9845b231d054e84093d0827b17442e68e470bfa233a07dcdff282a28da012c45b08b220bc012800b00de075c0d48187186a1b9400d87011f1a064c1a58208804b116c22c8827106620c441781ef027a2b6c39e80fb01464f942b480250a9e0ca421b86db168503ee22c81ef027a20cc4188045069a054c2a8810f0bbe03ea0a9c1ef08b6116421b817702a504f64198831229a04f402241ef88b620cc41781a9030e3f240a08145078a1f242d392b083af20bc0058547030e05040a287c8830f00844a2824d0325054e00b81ab106620c441782b925fe054c1118231177a500c37d8c0910f505de4138833106220bc022810d01c60ae436d8ada82cb06a47b8415d939625d44e989a527e2156a063c1f9002d02fe001884881531db425a8c088087000c8b8800325c2025c0d28d511f5e02a40018187030206a40ca828b00122c5402180bf02ba059440380c682cb419444c8b03075213f426282110879057624e84db0fb64082063c7111e16209c7d7877517b233943fd88090e1e110c0ae816527ba2f2417480c71da621344e6899515561dd47398e54818f08ac5848a01018e2f34766415d8d26158c34740bf8086025c7858827034a))) (q (ReplayFast.packedGroup 6 0x4c6415a849d0651029e2ac85e1168209ac3cd80a707f5183629e848b0ee1078614582b500ee43e48f040e581ca07822c5c54306f618347db8d6b004203cc674458981da07ec6ee85a084b717dc2c541fb8a7a124c35b8768827f34fc12d40f58c1a122c8bc85b10b5a04fc07a413b83f64d3c6b585890275112e3e581c70d4222da0e3c7cb0dde1bb40e3844a8c371f2c22586f28c3316bc309460990ee124419f8ff50c11185e7db86b10a7a105c3b484910926122c6b5802123760c52306c6b10fbe183230ac53d0ed206c424580168c273cac643460f8c5616d45e08437229d03d601081ff01e9183624887688c171aa460b46098bc21514302c4910ae216b21bec37d06fe4142149c5af052505de2d781768beb35ac1aa41938016402c0c981f120a117ce2ad91a118a6019a2f8c5050a1246842d64227801233dc113914e8bdf17dc7df855a8af3211c97b85ee8393211c2bc82e70aea072482045ef988e0b822f6c523108e169c78f888903ba15cc8ae845f09f61a2a140c5430b4216a2136c6531132169c5e08bed013f084408b85a725aa1d6c1a88f4a80cf224410740078e761aa44228f550b9a098c72d8067045a001c41d801704163744140809f04da00847f384fb102517ae15b81350d1e45042de41fd8b4e152c44480211fce08ac0e78ec70a3e07f479d82411a9d007e00f84fb0fb640d440a4039807248922f3c0090d661164820841c84571aa439d822a8bcb18a4316862b108e31645a845679032369c34285668bc315642b580168acf47f41fb42f998a6209c4198f2b077a09a42f0914f113213f417c85df0ace0b7c1f58f528bc319e444683f689cb13ec272880e87d313ec26f93eb23fd0be627e82e105ce0fa41f585df05f21a3a2efc26904a620522eec73b0fc50be627e8bdd102a4ef439d87ea849f09a4127881483cb003417c81e48bb7150c079857b02c216a429084c08bb313ec2b8868e8baf0c9c1fa45d384d20c9c1f944d58d4a13522e8c73b03691606965802081cf039c277441388263b8226ac6a715d90e7634f904886b709d40ca81690b1646948c1804728360a8c1d3892715c62c021a8c09316050d3e66c93a11c850cf6354873b067a1b7a16ec843181a11bc0528500859b13642d484b5092d03068b1854300420f44060835a848b11a44c185810455089e219824483070e7415740ef9eaa1cec2e680ef2376396c0c183bb07723f9c7ea81b523d2203a0c1c73b0b9a458c35486df1cb6060c96782271ba23612113c5cd22c61aa4606882705ba0d540748bbc8307007c3ed8fd50306417438340efa376396c39d86a9076e211414082cd03060d4407780e91fce0d3c00b8b2309aa089a2e6c6ad086a1b7a2c5c5191c71161e2c5858686b716841ad45c78efa1dec46545c5a34210fa130c3111be2095c21b85510a9617a413084a0873b20bc41388310866421c24381dd09763d5420e856921150d06413882f01c206ac0d491e506220e441ce82d505fe03c484384bf26e61b7c20c82e30e764772075c3b706a603ac6f583f31ada0d022c3c587002d170e30693d10305153e2c0854f004104661c880e123ca128c44c81190b6600540d790d522024efa2e0c1a114fe264c72444a3a342224c4488587172d10fe2d693630b6107b63ae85c903da145421f428390d22474141847d0b910a0e48e89411e9a0a0c06c42d985b215f21e4c69f0f9a2dea18dc9cd0636272a179c30d05e6128a0a2c9450791027641388331062027456881451ced16fe13b8ab28a0f211435a81cd0ebd09be8d08f0a84a3083c8d0826e8483440412882488297141c120412f889a04ba098c14b0261046e008811a81cb105c072434b90d20d2a28fc8430a3d1476329851c891b21bc246433f80220cfa2dec5c50cc116e62e2887a8b6f171431c45b38b8a18da002c5c5000903e62e280f88933171424c44958b8a12522d8c5f3152116b62f58a908b5317bc54845a1a5ca2a422cdd38b1521164e30f8a908b1f188c548458b8c4e2a422c4c5dd1521039e0738a9081db03b454840f381e62a42243c4871521161e3128a908b031964548457b8ca22a422b8c64f152115b63268a908ad71874548455b8c362a422acc6191521155e30b8a9089231244548454f8cae2a42241c4831521124e2498a908917122c5484545a0e22a42290c5211521146e28d8a908a8721e4548453d90ea2a42234c6b31086002422c8c0c85cb21ac172446788ce11a229dc6a90fd10b3600482cc878314241e0412f8b1a04ba098c647026114c64358ff08127004c049452990d61e7a203c013080d140e29485028237046c77a452f8df21292295cc391915039643b80e4869714241a543698e720da2200c30f08010abe42382ae84572114115409f80ce027a032c73900c9062e80f818a8a4f1ce420d40598e720162292c01511b90fbe8fe83ee87ab0c741ea42ef8d6e0bba28fc6b3241505ee43b817a82af20ac0ab40c9851e032228ec5190ec514362d28cba8a030c443de44ff908a44e227cc5b51d090d5e28e835681eb1ac407a41b190ee06c220bc877082d13de397841a83271abc0c944f59c02106a279c40b24b504de09b89dc89df17b454844d98bea2a421b9c6ad0d5e028a001c00306e503ee00180fa89af000c6a540638006018a269c0031da513060018da48583) (q (ReplayFast.packedGroup 6 0xaee1e4869f0a12113403385bb0baa191c71d410d821a3c2a137cabd15561a640018a7514c2003c12187ed0cc630e40368599109a27344e98995171224a44ad8c890502294c1b089c5144209bc2848be50fde14d41898603140a22d480c42a18eea2f6436180fd1f350a460d088690a121a6442682bf139a09e413d899517123114363810b1f3508b6785882f0f4e08b2124c84d266227342fb89291e6a2262086c24906260272085c5090c0649f2083c5710fd5003e20d82430006003c083886f1e1603ec150810d016629d451d8ab514422aac28482750d2e4194529886d1282273414840b390de3c2c3cb800320ca1aac5b488910166353c0858d508543090c083886f0f2e1f54358876b0167433c0598f44820f003c00182812576041c0868a6114ea28ec55e8a53156a14241ce4291800629d41118aaa845b2f8c822410d8ab614842b683c6820f0a0495d939d001e090c001810d14c229d451d8abd14a6142417b827d045a2aac3d38ed50e761aa46788379032a182c20f863b144220c4181835f020e0a82116c27d05ee1a644a089cd0447166405e4107908615fc25e81070c2613cc61d410d90864684137855b0a4215b408685a9045a104c1119352845b353c14842238afa16bc7b7400f8486000c007886f0f2e3c2c15d90650d562da44488d4f1aa2156c111810b845a042c3b88a7709290aee121800f10de3c2c07d80030502298453a8aab150e294c51084f70b0a21344e689291389003e121800320ca4aec00782f314ea3a1c5438a3b157a294c55a85850d3e09f44a089cd17a1003e121800f20ca4aec9ce87a700063b5439d86a919e2065420f863b23422984179818f14ea3a1c51d8abd14a609f41bc8a2106be0c0c150cf93124e24bc49f88e3118a0cc435386a50a6a07a414ac5ff15d90a06832824283fb03cc2bd85a8801f198c001887d03fa03ec0c78a6114ea2aac5f28e87150e28ec55e8a210e5a1a649988275109a27344ca892912823114644837110d2003a0fec2431e1609bc832886103fa2982136c5090a5107f61cf82ba831714842b6857281f31a64570401f870e0a244398d510ab629040c580f900be007a0fbc57b0041049e284842f1e0904362b6855b0a4216b2014c029024e15ba033c42108fa1114204401fa77e4e047c040078a8a0a02001c00304863a6c04b4003803e106c5308003012e090c83287a71c560d74315806723422efc95d8a2109ea2af47c38007156a1c8434f8829150e084402382a1124e2b8c71e826d0bd9001e04b824320ca294c0018a210c561e9c5df8e2b1daa1cec003819507520554181821117520a5200fc41b003e298204fc4e900c9007e00f91ab1546000c04b824320ca4aec3158a2109ea2af45298f870c4a0d7c0868e2b2066353c41391a110522a1c10885a7008e045c2a582a10876102c49390df183a027c571807b05d628ea086caab0c561dd45ec810d10522a1c10885a7008e152c150841f26fa24b200fc41b14c2025c12181f7206646844178e2b003e0d743158bbf0006419495d8a2109ea2aac55e8f870e5a1a644148a870b4e07f42a58a3b083e068466f41f794c2090c3ba8003012e41945108aab157a1c7c529410d8c5646840868fa68033236c00c8af3089507be13c841083af136c24a41d5881a192a0b5d1ab073505462c480f3235d01060208adf022e1232035c6d700d504c63549350821b045c08680438aa23be42d840419ab20c7a01ec1f70aa1000e20d8243012e05440eb8b0309fa127c001855f05823c2c445839906ba209c430826f20ca0104315803d0086298412187ed0cc62aac5028a53157a2a1c396884d0d32143c4e689d31396275c414803b123626b44ba88c7026205ac1d583c3065905ae55e8a05050e05ac347863d1b06380c778844903de0cd41b080d882d705240b583db137a096440a88190dfa07520a8c041007a025c02182431e164194137800310c20aec20d4041812e18ac0a8804085772aac5298abd14762a1c396869904fa20a2001c003012e169c1a882ba865b0a141968b2908fa11ec56c429594c2281414a8a3a85530aa4456883a85eb210c156429594a60bd454341f78b62394c2d4418b90e607dc14a818b00090c362f38459093213745c6430b8c7e2a1a11dc4b90a0503e60048f8101f2006c6c5818a81271284049421f9c8e236a0a8cb03070e15043d8843702a208ec2a841d79e1620c41438e2b00821ebc09acbd90f5a01bc10f81d70571024e26b854d081e40ea036c30d14c1010e17982e906162c0c1cb863300da4bbc02180770aa210dc0d7406d84860c2c158806d012e2c0c319813504a20bcc14382e901250c2e179828705d20ad40378639012d04d617984a9012e157c185847e81273c2c27e87ad0126209c09a85a70a8e1a3c2f584dd098918e6315889917b2090a2afc62b0abe0a9c2da804307ae2c0a31bc48700150e7e17b8a3a85e70bcc1cf84a88c5f05a42da816c8b070edc0b485830b6a3d440b6826b0e1a4de2313c41b237e06842c6884e8c4b106c8df851b0486083c04b90651f0e20a211bc1cd046d188e3218ad6861327f419b830918251886372903705710f1e8d08891112a08c42d683c70b51187e7d384b0821313ec004916310ee3774599820302120dfc26e8f910d1d18760048ddd1666004c24a4329802e) (ReplayFast.packedGroup 6 0x2672045c00f011316945024081862e027475b40298052000a027c00318a620c4315854b080e10dc110404180060e440aa82a7058100a618e81b8801f000c020800f18a63c341c591a1005229d45618abd14a62ad4284871b0d3e013c07b8a21279e272c14e404f8a6228ea014c003001e314c8d0838b0082198c1e78a7514a614240278081144200a403c873919723c744e689d5140a24a447a805518de003463e80d7016e17fc0908ee31e5900a6001800f071602047c38a21009e314c8d0804114ea14245298f0d157a2b0c4188861147603ec399905f109a1a9435389cd13a6272c5c48929123624744d6895b15c6042c727808b0052036c1d8822d05e217fc0448ae881172b0c23d84ed1d1a18f42668473001a28140b48176805300a404780dd03d60ebc19c4081809e000c0078c532342010453a85090716294c7868abd158620cc4308663079e03dc39a8a3b04fa0bec42689cd139627543e78e3f04222b8c47a8d5101fe004c07e8167080e4c64502803111722414040804702461002040c00319ee03dc1c88c53104e20cc4178fc505161b64606845b0ac6229c347403184fa142406e807f009600c2027c003001e314c8d0804114ea14241c58a531e1a2af45618861150e023407b873514423e1c03c884d139a272c5c48929123a25044ba810b1c9e013c323834b1c061354045814a809f142439a884d139a250435389291c9e2e240858d7b123a013c3a881eb1d1a1914047404f8a121cd442689cd12821a9c4948e4f1712042c4ea88f51af626b448d80030cc60f3c0ad804f01ba4f8c0408339140a0e9c792415b915e31942e3856e811f236c56b88b7116a17fc74f408d950e000c007838b14a63c3455e8ac3008229d462991a110c228ec0ad80fb14420234399884c811b09f428489cd139627545c4891b123a26b46bd87cf15c625d4085808f011a22bc45985c7074a00a4322847b0eae07a47464029915e171c45988b704fa0b9446d8f3306ce09fc0f5833918ca00a2046c08d1e2d056e007838b14a628ec13e804114ea2b0c39a82fb109a27340ad82118006314c8d0850910c21ecc0d58cf70bee39d20adc00318a620cc6a880ff0026101c98c849c81ef000c1c880e1062206ac0ad816701fd003e0018f1b15562b0c55e86990e4e010453a800f0422288403c80f684232aac0018391029a0c4414385091729003e5558ac3157a1ddc3938a3b0082003c07d80f7909a27344ca80f6801f29d40a6800f14a609f459e41cf971226540018391128209cc58782b30bee06547548cf6801f000c0078dba829b000c8d0855b17c1044636280f98eea1b046598898809314246ca401f8a0e4022007c6310006165c00f800e8083000c315804118a620c402485a7022241445d993c68093000c0208c53106201ac31a823112c218ac6dd92bb0cc60f3c39c8ac31c22294c7c38a871442281403c850d105227344e589d50d4a1a9c494897511ea31f472788970102011c0248551116e107c46784f100c902060068401016e056404083d280830534001862b01f20844423804102aa169c28c854b022208ec34486930ca605a45f686f482ab169c10885190c56000c67b80e100de10f46424041800614748fe85a70a32222401081cf242e211c201862b0a96084408880411e9640e417340f981f2055403c8a2082ab30dc07c8231000625843158dbb25760f3c7088f87150e0e8455540f9829a000c31583cf19ee03843ba8195045e05545618e11150e2aac55a929701f1055614380030622038423a8507035d05363158003029a14642d3854b02aa10dc08882219766453a0aac62b029a14642d3854b00062584110841f01f630dc0aa42218c56053428c85a70a96107c0018961129230dc6f6815596fa12b20a6c231000625843158dbb257609bc31a8d3900d62b0c5298abd044203ec51d8a87144228143998087109a20a44e689cb0d4a1a9c5718975047a4cac0a688b700924802035c00318a620c430785b500d60552140c6cd196d09be11880030c5636ec4b0826f15862af452980fb150e2aac510850f0d321c9c9e78b5884df08c400189610c5636ec5f08391106649ec6f68a53157a4aec51d827d150e2aac12ec50f057d08c6001862b1b7625848d0851b0946314c7d3823125362e5c2e28d8881bf14245c485370a6a3a7c48e886901be109401b40df90d214245c4891d1d3e14dc45b8c6511f6037a121c6410c4508b643485cf0ea20ce204bd1c5070e0a240078bd9264e043c2e140038006025a086c7d5021902461e5809084331344190410d90862bf2059c6990f06067c3624039a34247145fd8586801f21cc1c388928007106c0018a750b32003c1218039155613dc4378f0b144213d4530884d139a24a414089c514a500e63cb80b30be5003e0018a750b32000c53a824304de1e9c2f9850920ca2af400784f51f0e00e4036c6ff156900e6121826f20ca294c530800f144213d476a8195060624a49d1400f800629d4121826f0f4e17cc284906514a64aec55e8a61001e0de4785822d156a01b441787110d3e213437f89cd13a6272c4ea82851712230c4ad89a512ea0aec543810d140a003401c83c104ba441c1b4819504321b9418d841f0dd611c2086c5af021900e6284800d07820bac03285352002129c01c42eb8852108401cc0391195)))) (q (q (ReplayFast.packedGroup 6 0x7e00f814a80b7265449481110d8d007e5558a2100b62af413a830710d2007c53a405b94420c1c53a8abd10d21cbc510800505221674502906500b5018e6b5802102c20fd202dc005000605a402d857f0b32289c18b904707261a34795818e80b71a64397800302d202f44e689951252016c0d082910d8e1b145138a3f062e09dc1c980f880b702f44e68b89132a275434c872f0006281c5068a090a12322415f82851e3a10b47248a0f0a6a019c301901c807309dc02a859d0a1231bc42686030bfe27344ea89291c7e23d41518ee31cc6240c78b807d02b2035a002c039012e18d401c809700060e4400291a10296187a002c41b012e000c01c8391053600141e7800f175e022c430883300c649ec1748aab153e28ec61c8e1114a628142d18529109a27344e989cb132a230c57180b300b6025c001803907222ebc419927b140a022c5298c39000a28ec54f8aab00c60ba43f683cf0c820034041405b8b4621344e689950166275447a89cb15c6274c4ad88c3135a247429486990fda14b4006805b010611ec275806508e610ac26781ec8107145428b827d01d60b0c16281bf0376020c10f40eb87620ebc7999123214a22ca02dc5fd0bf619bc02d40978836000c00780390722025c3d3889917b6209c0028fcf01161f740a58a3b14ea2af452982fb0a1209f437f8ab501430cf46258cf0812f000c00280391f9e003c04587dd02962aac51d8a75157a09b4529408b80061f7443980968073106c54f859f000a003c01c80030f4e022c07581a31a72052c07d83cf144228ec708852714a62ad442686ff13a6272c28b8515134a2b8c05088b307923ccc58040eb9f9e03ac51040f194961bfc52440eb801e00e407b87a701164aec0028d39029603ec0758cf1083e28ec53a8abd14a603c408cc9cd197103c62848b8912521f3c71f85390a6a393c14a40398072167c54f4039800a000c0078039175e21cc69c8861029603ec1e78aab01e22a1c12e8e1081e3001401c8aab144203ec001800f175e21cc69c8831079e30e47088a53034202f434c89cd13a6335c4ca8929118616ac3628d23064e28143ba835d1bd209640784039801e00e40a54081a3562a8c56a40399f9e2a7c00280fb155629d405e85f90a1227345f29218803f14240d0872f0d3214cc1484005883612c4002828700060c440408831105e018c8f2804701c20e4401c801f159604643d381a9035622642fb834105fe072c25a84bf083a110c54f830b150e0cec53a41198962000c0028039050e0c44031801f00922b2c04088610fba0e4439c8aab157a0cbc53a408d80060c44070839108060fcc13590d48103018c001803917c2331416a84c30b65007e2588005050e000c188806301c20e44423801f0f4e2f6c44c8341011a351c115406380060e4493d8df104e1007e00184b1000a1f741438311108e03848f283910072007c551808d153e106401993bf05aa22643ba8aab045229d200fc0030622038414381191302007a002c41b144212c40028063159603dc00187a70116052c183808103462a1c55e8f87156a143c37f4081860e12c4002806315961e9c045811b1daa33c40ca841f150e294c0408a74823703dc3d3808b01d6052a040c7390491018e5108a9f0962000c00287a7011603dc95d814b060e018c5d781a3157a294c7c38ab50a4e058c37f884d139a274c4e58929123a269472792390792028408d8c7d140a16ac040411b8a2a145c4598e2f18ca090c09e406381ee1e9c045814b00c603aa07bc00310de2da40bf90ce81d70c1c55e8f8714ea2ad47e785090dfd018e42387a7000608ac76a873b0d5233c41df80a50c7625444188833035a030c6a380111bce018a045cd710005001600184b1083603ac0a780f710e60e041db894b051e022c7fb814b175e35940d983ff00e24b2c1fb826b040e06446b6920f216e001408d8ae50eea202460b91ab109a27344ca8a211556334c55a40f79442056c0a784b101d6106c3f68003079e0c1c5558a9f157a30e45298f870d3203dc0d08a75175e14640b180bd139a274c4ca892919ae230c36280b30b561e045028ee31bd2386c02c41638afe168c5028081906602020a7c4b1000605ec00184b10ec2106c0ad8a21060e2aac54f8c3914a63e1c53a8fcf10da17e428480bd139a2e244948f771f6a36040858e9f1c9e3e6a075c0030962058c0bb8381076e252c147808b029e03ac18b90171aca0b9c96583f7031209ac103417782b6058c20d92bb15962aac5438abd144201e47c3825c82c7106c00184b10ec21e5c0bd8acb15562a1c510807914ea30e452981a1085a09220adc14b096103ae0018873070203aa0aac161077e0fe20a5c0032342128c3d78bd90b0e30ba09dcd6b07ed048e513844113d503fe51986ff146103de2ca8290801f003c25840d5863a058c03480d481bb0bf493d81852011036e21a859a813b47f42bc408f8d5604ec248833e811b09041829100806b47f401a408b80060edc641404f8a3222b46cf40298a4216b42d4909d2691003e007857f0052013c0204029801e00a4020c59914e900a65558ac3001e15fc00183cf0c5608c47088dbb10d200a40208a211f0e01e40464029800618ac6dd8a53079e3844118886915562b0c007857f147609f417d808b02d200a4510808d9efe3cdc0d085050632) (q (ReplayFast.packedGroup 6 0x1e4403e8769053e0a94287847704f209ec2e78101006d00be001820f079e11443f6874d0002273405e850d0afe16345028a87237e05a466488430a3a28ec30c8235005e207c34e80f10aae15b47a140f1800a2a1c0d089e1125a2c1c803892b13c6249c483893f06d6198c0788e57110e107c12d40f1800a21fc3c8878f01b22fc42e585cf0762132c0ea402f800a06844f0892d160e401c493893f0002242c1b582770d8a1b1c471879108da078c78981bb123e2454457802f2725031631780c481db00346c383431e250386001806708c21144107806b14422af461c800f03b6189c4ce8b071262274c9f9850d0b1a294c5028a870c5e210c28e80c5a376025a059c54303f901f63ba807d1ba902be18a8020812f05a49658618811b3e54795403982ce00e2045c31702d216d482385d902be008203ec7d50c2d01c6001846080af0ddc3088057171d01b60768d9102a101ae0018ac880cf106c53a8599155628841838739109a27340338929171226545f281a11cae2d2473f88851ef9019e001800512522e244ca8aa91c66066c001923f1e5e395c5a48e7f200e3df4257821b15d9016e2b685210aed00e61bf813a8063000c107401f8a8603cc2ed8f850bc1003e0018ac915562af40d0884e800b061c001c0670006007c1c88005001e314c419882f0f4e33dc6a8826b035601d4310401f80060014007801f006203140334031800a003c00f806b0c56000c6298831105e040a00fc0670836007c002800f071600c469c80fb00722884020800f0006001462988270f4e02841c581691e32354413583f726260e9c8d088311e1a016c2d78619255a095433b91510f921c4403d884d13962b8c1788a270a1203fa01cc0050006007c0b4800f071600c469c80fb0f4e314c413882f044e453c7a9857f0b5e00e402dc003000a003c62991a11e1a2af4024806c80731cec0e8401f80060014007838b006234e407d87a718a6468478684bd064e01c444c914f003e016c01c8a3f0a1203c201cc031064e00e4038c00f0f4e000c002838b1e3235441c9826b02c21a141f992ad079900e60018005001e0e2c0188d3901f61e9c62991a11e1a198c1e78899229e007c02d8a21157a12f453a85090dfe27ec39c803880b70014001800f0f4e453c27e88990e764d8440c8f2b07da0f92018c00f000a000c3d38c532342209c419838b1e1a00c40b483171e3a351c82383930092063c01083e520a6139431e82e10e221cec03d8a21060e21344e589750a5e294c70182770dfe29f2018c00f000a000c3d38c5323420e2c03884bd0062282451f89ed0a12015439c8cb918de27342fb86030bfe2e2449488990a720d7421082a51ece398a018c00f000a000c3d384bd00e23c3401885f71e323544106826b0ace1c4439d884d139a2e2402d8a6d066e17ba02dc003000a003c62991a101c212f4038884d139627340018005001e314c4308f0d144209dc05793ce8063003c00280030f4e12f40388c532342209c419882f1e1a22648a7835d09fa007c17c83e507d6058409b83ed04560b7c16b8819036e094c182908d0f821c4437284df109a107c4e689d31252269401886ef251e2b1450c85f1061100c650b8a6b13f609dc776401f89fa12742598f5302c20fb49de85bc801f106c002801f001e016c0188aaa80b73c2c419883100060e443158e2b279204d2018c003000a007c0078f8900fa016c6f6803080b7000c04b808d07ce33da018c005003e003c39c80031942022c95d8f89029a00c45258a3f13da1a64284859d017a27344ca8b89039e02cc1888a230f9e3f8c22082a1034d00c6002801f001e000c650808b25763e240a6805b0bee354404b820d097a038405e89cd13962e2401d80f714da27f45198031088103de05e89cd17120afc29482850245016e002801f001e000c7c4814d19ee12f402d80e18a1229d202dc005003e003c03e800307ce02345ec80fd0eea1ce4650808b25763e240a680bd139a272c4ca8b890076016c15f894114da27f4519869b024e00c480e8e72811b3c2c4138003072202341a483bd1e5604ca03ec01f000a003c0018f8900fa020e1878a0480fb001400f8003001e3e24045814d1942020c04b8a530956012495d8cef00f9025e3188f0b104e20cc0018f89011a4794188834923fa4efc8438385068a1f6c8454083800a007c001800f1f1212ac05e89cb12ea2734397814d0092328404592bb19ee2f640b384c10c7a020c5258a3f02de1a6418881ce8107003c002801f00063e2467b8bd901fa1dd425580bd139a26544e5872f029a0124650808b257600ec02d807d857e2af202dc003104209f414286c50d8606540cf8f9b01c2289a00fc41b1556007c0018005001e0bb40388baf106218ac6dd8a2100b63c7c2d3807d008e152c69c841f00060f3c39781a1054624b458386c70d32384202dca21003e000c002800f05da01c4315872f0342020c40f882300b6273416080bc8107000c002800f05da01c44b0862b1b764aec1e78e111f0e28145438591057d01f60018baf0c56169c03e8bd91116059c62a86931e56202c167407d8c56000c5d788310b4e152c78f882727920bb444c914f072a05b446086f507d604dc329834717d9007e00f8067801e106a00fc003000a3c6c00f847909a6052c24d8485094a142400285c11d2d) (ReplayFast.packedGroup 6 0x1424051859918de27345028b8912523fdc0b483250216433474f853514764b2c210827506ba398c14f4097956a1c8451085190b4e02a41be862d2306025c3db826b157a02ac34f8a050182476c33c868513a63d244d287c10dda332c22185e51475043e0b080cb0c5e0d3409b40f38b6a032c0b4862f237604dc96587ab04d604fc01040d78caa05842d7809b25a21a340a384fd021e04aa067c65502c2169c0b6868d0fce31fa060c3fb07ee0edc19340ab82d24dec96583f700423cac7f640a98aaa46fc2d3837d1836077455f80211ad6458c22f8269149a0fcc01c8f4b03920c9a045c41b0062022c00e8071001e2ad40358a2114a600044e687210146476c4268a75140a15fc2c68a87237e195404d8889005a15d451d845f17da0d6c20a408b8116106a04bc62d0f6e460c2d386ab235e3d2427d8677004207d43b580a926dd022e0358a21011601c40078ab514a63e1c0008721126a273444f884d23b6028c530857f0b1a281453a8169150e46fc8c1802d1992383c51d807b160248ec06783a70a92506c372408f8c5a2ce2045c08f14422ad4045806a811f00c45108071000e003c55a806b14a63e1c000836b0e4224d44d089cd109a476c051857f140a29d40ee8c1b069e18bc28c8f1f08be12540108a3b0aca011c047823502e22af4580869f0b7e0f241d8821e811f00843558795235e4e143b6882703fe0b4a003c41b001e001c038808f0062025c0608121019205842bd83bb01e6007c0a39163051e02aa064c73b1fce03240b380d68243025c39d86a902d203240908559069a1782090c0f30af602cc25984ef1056201419940c98e763f9c06480d78f6e203c40884fd0f4103262b5837f0bb21602060c0970a863d5428d85570192054409891bb016635ac2e98020812f150c39d86a9108615b42908c17048a025c07980b3059a15ac3ea87950c29025e39d86a9028a0302047c03100d628845298001139a025c0078071000e01ac5108a53000227340478cb914e903262ab851b0e7605a47a1802d06ae15942ec857b1cb611740c081b4811f155c28d873b1e8600b42bd87e280ab1cec05d87951ff640c472d4007883603240038071001e28840188a75156a198c0478abd0d3e1c8c02a8a871d0e161442689d3139626944ba923916ce16ec860812d19e50156391808f157a01ac53a86630fda053c25e8a050146015400689cd13a62754494895b134a23d475f92390792035c05b8121076a2b5c46d84471d2207bc7ee40af876e05a418b9215208e03341fa81d3022e43a2047c5430d561e5403686091ad602bc5b691af0a8a02cc2ac808f0bc1053e2b6816925a216bc34684fd09f617848dd8d6b1e9d03260038ab51442294c53a841b00d600044e680a38e4216644264067908e14f4290856d010216b484e84930afa02940a780a2800f00c420d806b001e01c40038067156a2884045ca8714a61c842c6800119f5001e03385570a36150c0598151004209a401c8d6b0f6e022c05f910b0aca0c9c1fc83f306fa46ec343867d086e131424380068117150c0a885570a3602cc01082690072022c1db828f0f6e032427e8437049e4b8c2a840c9a376005c0f980c882a3155c28d84fb0ae24fac2d687b709060fa20a7d1af1d9101f63ca807c829b02ec4da8e58815f01b45b688770ed61da430a81fb040212441bf80ae8297150c03684d9092612448b185f4827b163c2c98016827721dc0d88422801f003c20d4137a30605a431791bb002e13e4925820881970edc0b4862f062e032a09ac3b719b9020629e8604800b00140404133800a0baa001c0030b7104ae00185b6824f00140ae4123800a1f3a01dc0050075046e0028a82822300145ad4103800a05e2080c003157503fe0028ba081fb000c22840fb800a417a07cc0051fc503de00288e281e300144a040ed800a1722070c003074503460028886811b1e441ef400f801e2aaa033c5570b4e00a42b6868d0d123d0c0b384fb17da117c86f8552801f000c0078460806f01b41aa93d11ad6153c24884d8805f169c6c8862d02ce0dfc046868c8053169c2ab856d03163d0c41388470051003e001802f00ce01ac0078a21041e2ad401b890b13422734994858d150e476c5028f1d147614ac23584e2806f000c00281a1156a083c2288995125224740008cd31d762614529877510fe22043c7887701a20a7c65f882304ea09e413d8a3b006e40342c18a0481a3146c2ab80b3018b119403ed1af101e204427d92fc801f000c035802f23562a8c510820f113e226c55e800f1d8a06844c9899d160e2d3457189131262274c9f98a530b1a2a1c03e8ff7012f1434502407d956a39ec51d8e0f04ea070c5808ccb02560a7c0ef82170f9a448a017caab0006118400180e108a21f5410786b100ce1ce40358a21005e294c0d8918300fa2a1c8df88430a3a025c2d280c51409025e00185a70342083c1e784510fda02f44e689d3132a24a4461900701a21a747be835d06ea025c0768a0481a302f44e68929132a06841f086c71102034203ec00308a21f543588a530362460c0d0820f079e1fb42c680bd139a274c4ca89291186401c03e88210d3a3df415183751102011c0768e57140a107c3a1407d800600142c680bd139a2474494899514a621dc0d084510faa083c35883e10d8e32543ba887f1102))) (q (ReplayFast.packedGroup 6 0x146c0b3838f00de04742a8828b01b5022e00087b7177a173441b86af0bd20a342a886d5168900b600085570a361aac29e865d01020b44231802c80fb0004188801302ce15ac3d185d923f901e6000834906220a1c28d8df10aae1edc12b84370eb2131431b855080af000418882870a3637c412b84370b2612ea01fc001050e211c18883491e3a49e420c90b320820abc05283731076000c3ca807d235e1b6c40a82ef25f900e6000856d108e0c4401c8349083242cc93c82af035617849f582572242121c277403b800214642d3900b20a2005412b838d03561edc1358415046647840ec8b43032609347958549183622fc346400f8002003c28c8287062237c43db8257086e164c2a887590306098200cd1e100162d0a007c001063a16ac01f4007806201ac000801900e2226c55a8a8714a62aac34b8715000e28ec01d8a0507aa3a1c007403b84fa1644043884d139a274c4e580f1134a2b8c4ba85130a222c14889823d07620714588844f0dda37bc3e68218800f2aac55a87150d2e006454380071d0e29d42c2884d139a2f948974007800203f40388aab156a1c5400c8a8707aa28142c8884d13a6272c461895b134a25d4003800115562ad438a8019150e03f403883d5140a164442689d511ea272c4ba89d3134a27344ca8697113a146c2ab803b1baa2af46e78b47083e1544023844d02d60f245eb823f02e60d9405a855d024a4302003c001150e0f545028591112e2d7c00083d5140a1fb43318007150d00ee000851b0aae02048fe8311050e37c46c887a3000214f428d8593091610fc05682b6803301ac02b8ab514ea028c529803b14762ad402b80fd13962b8c77d89d3134a256c5558ab50d2e29d44e680f9132a1c543f683b1075e2f940e38cf522b20062030c0010ada05a418e85af014e1a3201dc06b00622aac55a805700e246ac07e8f1d14ea294c502859d109a27344e5899517123aec01d806117ca46a201dc59d0a1218047ec803b00cf012c220406180020c443ba8dd5014e019a02bc06b000246ac038803101fa227c44d805707aa294c502805d0a1a28ec13e8ab515561a5c4e689d31396265408d80f1118626945718ebb0a2e14ac6658b01099e0034075405d800214642d3900b111201748fe83bd0ca6306c44788c10c520694945405d80020d2418888470a32169c80584030f46005421e88c10bbe3caa02bc5190b4e155c2a5803101fa306c5f6802880ab09947954001800203f201cc5210ada148a016c4931c39006e05980810041000651080790001003e3908126800f1134054400180d6288400380a1003601240168a3b04ea29d420d8a870b0a015c30080010656003c045814d157a1ce465c80fb139a1a9c01c878701bd00e630089df0246037c1ba80d08003006c035841b144229d45298001023100b6018801b0142003c045807100aa00b402e83bf02c20074422873b0d5214ec0e680c31cb62cdc59c817d00721ffc59240558036028400780710116001c02a8003005a01741df8161108a1cec354853b039a030c71a8e5b166e05f42078b2510761ffc165815480bb211439d86a91fce13fc591849d0042115c27091e90d121a4440781150f6d00b60b48317208e00b400e83bf013205541fa80cd04d6045c1f780e0805b211439d86a91fce008412f8b2309f6073422b880f0c921edc02e80cc803700c4045800f1eaa02840038071015e058400d802d00c20eec8dd85d680c3106c0078071000e022c05080af0036035a016c161003a3d5439d86a9108a030429d814d0006073463f80ef1c6a1ffc96787048037058404b8055000603042da801b0e76023c7ea81570a7600b408285cd13a20182047c5b50e761aa459c808f028613e2060c73b019502be038800f01163d54050873b0d52001c03e80af058203b48dd80ef0f6e18b40b392cb0182008440593eb0c7a13841ee85d1105a209c422824b06a60e9c5108a87147628142878275050103b6007808b014201c400380af0836035e0358a21140a294c1ac850c81971aa442282630da620ec0ce8e34815f3f9c39d80af105604140168a5e815f3f9c39d86a90e0a02bc27085bc815f16d40b4812910a6023c27d8145283502860508030811f1cec354808f0d19028620d800f00e2001c04580af019602840358a2114ea18042848a050e7231ba050c0a10f52195400d873b0c16210c35482930b5e04a406b84390ffa47f461a8fd50e0d028632a81610e76182c42185af01ae1a348fe80a0819702bc39d860b10861aa4010846f07a230ec2798e34815f1cec30588430d523d5428c80af1fce00841158adb0e0e09a4837802d064e0402057c5a70a32210c39d86a902c2195434685772306023c0a0941a815711dc076408b8116106a04bc10f01e5022e018808b000e01c4331800f0fda2ad45108097150e143c055811f0e4611342c6884d13a6272c09788c312b626944ba8a3b16be33cc03d80a9140a032c05740ab950e143c0358ab50e42163442689cd13a6272c5c488c312b626944ba8b5f19e631c403d8647015629d4300896b0532011c0b480cd062e04bc51d40ab956a2a1c22686630fda03cc50280a99d8600340e082390de5025e510806b156a022c00380710e42025c1dd80cf01ae29d450286011f71025e55a800f00e2001c0458721144201ac04b8a750c02) (q (ReplayFast.packedGroup 6 0x17845a0826b00e9004e2b881f68017000c039807100063c7404140078a42169c2ab802918362fb42a5400380d600c407e8739000e000c040873b0d5200640388a53157a29d465c8599139a272c5c489df123624744ba800b0c02142429a90cd00f2108400980d106ba0db400788b5026628ec41086a701b22194116847b1e65002e000873b191e015c2f0800b00b62a1c743803f0f6e0e3c0b38021098218f4995403f8e761aa436f9305007d01e63ba887f0645016e39d86a90ada11a402d803f09de166c3db400b801601e2022c1430a0100fe39d86a90dbe015c2ee857b02c200fc67c80168033001c001873b00ae3d5400b8045109a272c5718975000200647aa8b410e76015c00b806f051601dc04a807114a628ec1ea91830416059c13e8a050aa22a1c08e83e3086a143c6aa80e3036e110c2e84045800215fc06a8224803300047aa8b410e76015c00b806f051601dc35480190b1e15440f0854d086a0c748f0859b0942011460b856905b9020639d80570faa02ec72c8aeb1d1640c408688f30e11004e30380128007000c07e407f80020c44143884305c62e942be83bf25e101f600088451a19000e00180308013000428d8acb0582155c9d340038012000c5558a7517ca1cb493482228043000418e807502d209a413585d907ea00840a0857b019a12cc03488a880f300041438311069212cc2bd8571052d01865f28dce80b7210c234849709fa12dc34781610fc5002e000856d0a420a1c18883490d1e05847f3800b0af21e8c24190668017210c90682d88007000400480070016000c39c807114a62aac55e83d5140a1694286884f139a06544ca8dcf083e016c543850f0a5228ec422831100a24a2c97780790c520f5c29f82a880b70004421851905ea169c2a584550c520c32005c0010012001c28d800b00b61ce442689cd13aa265447a8071150e373c1ea8557083e28142a8800d008e100405b814900f6021c2ec8a3b23fa1f9202dc00115960f54160400b8002146c003884300e20f5402e856d0aae169c78f900b03f2016a004c03101fa0024030807d0002002c3cc8b411b22018400387d5001201bc39c80dd012a0b044268071139618b45298a871476281457189750a1e33b46aa827d07c618f422181b727d6201c384400b80c20024005807d831e1ce442689cd1712019653a8be502262a1a005c00100c20f3c004800b00e222741ea8a53150e28ec50282c10a1a143c13e8087001a272c4ea8ae312ea23d411e8897203602e2005c00700c201c40008311050e37c43ea83d5069201e49b08f4919a2081400b800b09121db2030c061001229d45f28509197218042cc8cfe80c300040308d910f3601bc105807080c3001c03080710002019403e8629168101f600088430faa169c032918304d63d24560867708aa11645c64065800214643ea86b10b4e147478f854b1df21db412590210a3e3cec00584b9128e07fa030c05d00e1002607e800104a2001c030800900ca364403e849d00e2059c2b5869317ca027c502407da3160002032c00100c2001c004818f0e7221344e68b890faa14f435887690ed607ec2458d0523c22d0415c804717ca3672004c0010faa14f428d80650f3236443cd8b4100de163c8c580930102154481e81670cfe0024102901520b10196000853d0d6201f43b581fb1a0a47845a1806f018e002a030c7ed000e1ba42aa88430a4201fc39c8071113a01842b68aab14ea2f9450284bd1972003403289cd13a6275427489951712256c47a927f1d9a3f84263846712c605244aa868f08a617dc285853480ff000429088430faa14f4358807f0cba0b4428f849304962cba03fc0010a7a0e2203ec51b0a7a1ac400a859301e901e6422823680af0004354940a807f17842bd80e6805b0004354860b05b9008e2268b5f112e02a2009c36f01a1001e018806b000e03f2007c0010c0202540238fd91f7a16745438f1d1409001e0078a53156a001c391801314ea18040118a3b00e2015c51d81c304fa29d428480a30b3227344e586ff171203c45718abd0a6a1a548898795083e1b9403d8195007201645024023801e004c53a85090c022ad400387230fda0af40388663007e2a1c983933112d6028c2268421139a274c4e588c312b626944ba810316be360c9868647004602a404840138002001c55a8013147600b4543807107aa2814097850c805b00ec0384013800e022c038400f81fa294c55a80070e46003c51d801314ea01c40168057950e1614097884c805b070c13e87230fda0f3c051859913a6272c461895b134a2b8c5809113075e0ec403d8039140a00b402c4039800205a418e85af01a500b61b4807f001a084c891861b099e1324239401380e200ec05f802c801f00040038ab5001e29d40388039069201f45438e87260e095c05185591396429c259400f80f2003c02b40118002004c0088167071e0ca2045c001050e0c441a48df10f6e095c21b8629048e1d642a884c50bd2002c24086e523fa0ac41fa83f302c24bf2016c0010aae00b404787b7003200243ac81a90d5e478421b8de5168a2d04135823303e2022c27d80210af6450a045cf49020e1a2200cc0010a36155c047808b0f6e00642a885e9012d00660008437086a1b6c00c40978002155c28d86e50aa2093400584fd090e3d8a047c0010aae) (ReplayFast.packedGroup 6 0x8361ce403580010022000c010803101fa01c4502801b0106004c53a8041109a27344e98b8913be230c0028ab50d52005439d800b14762af400386010a123f6403c8123008e03440148195042a1582003c0110006008400480c8800b004400080030062020c07e80710026010442689cd171229d400d8a05004200147ec800f008e28ec01481c3032a0162002c0110002000c018808301fa01c40098041109a275447a89cb15c6274c4d288c3140a227c44d8543000a001c55e8a3b0d3e48e40e18ccb0baa1f34006805903ca111c77e82131246448c0cb8eb30591004e0018011140a022c00b800b0025005e0458ab50076021200ac003003600444228033006a014401b81e71785004e44e80030042006c39d8f5500ae005c0158049005201dc00980ef153e1b74155401380361cec02b8f55002e00ac024803500421aa45fe8843005a11a41e2802501d200fa005c8770d5202ec39d87950faa092c575806f0ed21c246cc8ad303ad001e001801b00220f6402840058032007443b802100da013400c400180d60014008803101fa01c45558a05000e2af4000800b097a29d430085090106213c05e819f033227345c480671fb1002e55e8003003600445028021010614342d2800d109e27540ca88f5008a00a451d8047005602dc200808702922a1c96588431e56033c2d391868003001c5558011000212f400940098776007a000c007157a000c018801b002228145558071000a00842ab80010012002c5438083109a003451d8087109e27540ca88f50bc600a2003c0030062006c03880fd000a004401086b10faa06c40418019002a06bc00384bd14ea21344e68b891fb2011c01440078362001c031802b1b210056084861c80030004001400b8a36150c422807d00ba017c35985a10079000628c88430042150c027800100ca1acc2d08038800f06c403484171ad6018c015813a800b03f40118015000e002c0088a750c0214245558a0501062af405e8005109e27340ba819f171211040138fd88047010400ac031002a001c3f6800b0022000c010801b113a01c45558ab501062af405e884f139a274c4e58195132a230c4ad89a512ea01140148dcf0a56107c22180230022000c28c85a7019e152c86c80550ae900560088088800f002c003804100222aac009c08300b602f2003c0310006150c008806100e22ad450280070109002e07e802f0016004c00884ab14ea2aac55a8a0501062a1c300933112d602f434b842f084e014c02589cd13a6272c80e8995118626944ba86c51cf60eb45af808d15ad004e0188003002a151400d80430296004c038400b806200bc0088003001629d45558ab5140a020c28486970b3a21344e6842d225d00be0178030804700445028023150d00be0018877002201840388ab5140a021401780cf0189018600d81351a0a011202dc9cd132a0182021c8770772080402d40398a8600e409e851b0085013e01085430a3620ea000c04f000101be2c5800080d30394000406585ea0002031c4050001017e4568000804b0094000405d855a000202dc2db0001014604a800080930a2c000404580a2000201fc267000100e62928000806f49e4000403587e20002019c311000100ae037800080530ae400040218512000200ec3830001006e1bd80008033178400c4011802200c200cc0010a860a2403680150a8a16c400d848b02a50056000806d0406336c35c90810f321832008c0fd0002004418e800328120a241bd82b502ca017c219804727621ea439c807102d20d8c27e92cb07ea018c1dd8481064a13142fb8a8714ea01cc4b5401181fa0004001801100e20d8c039401180d6000400193b1063a0dec39c8011109a27345c4807102d201d496583f507760c9403280208023000400193b106f63f3c0c7816900724b2c04d832480170004290854306f60a2401b400381fa002c0398002801700c400082870016211400182e900e20d2400a801d00321aa439d80570022005c3db8301101e12cc3ed80451fcd0066000801d0016000c1748071002a0a1c422806b150e020c61c8e8714ea00d400c85990fb601944b4896f12ea2c1c0308029039a328c69382e280530004143800305d200d43ed8349005201ec3248f4708ae123c31e84e68053000414380350fb605a41a4884505c60334034805f08ae2c946c8848f1e920b1a00ec001000601c41ea8082802b00041438f1d00ba005400e87db08b6194c1158ca3208200cc03f401580020a1c04e400b806201ac00180730006020c000807106920a1c014800b00060ba405883d502d201248238739031e00fc0c680110f6e095c00a849f156a294c5438a750c02016c25f83010eb21b941028195010209644018431157a1a7c015800f06ba0ac4066807b011e4c343c381e911fe0872015c969171200ac07b408f8d3e113403d8649261a2d2c08883fd12ee07040de828502720a0a040c00107aa29d40b4834902aa4dec40a82b10f8246bc0668abd00f60ecc681930c80b71134347863d0b7621744bb841f123a02ac262403f831e1ce42328ab5150e2aac53a80650f8a03fa014c003005201ca010c00107aa09a413580130bc20084a0b84b2805301c400182e901060066000834902d2411c009868f0ab2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440934 : (runProg 6 (evenMask 217) (s2440934,get4 s2440934 0) p2440934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h58 h59 h63 h64 h84 h100 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u20 := (R (R (R Z4047 u63 63) u84 84) u127 127)
  have u36 := (R (R (R Z4112 u63 63) u100 100) u127 127)
  have u68 := (R (R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84) u100 100)
  have good : Claims4 f s2440934 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1045,Z4029,Z1045,Z1045⟩,(R u1 Z1647 1),Z2335⟩,⟨⟨Z478,(R u64 Z3173 64),Z478,Z478⟩,⟨(R u57 Z1232 57),Z4128,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1879,Z2472⟩,⟨⟨(R u6 Z638 6),Z3469,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R (R Z2060 u72 72) u100 100),Z2630⟩,⟨⟨(R u65 Z821 65),Z3733,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,Z2224,Z2759⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z2927 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1089 70),(R (R Z4062 u63 63) u127 127),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u36 Z1695 36),Z2361⟩,⟨⟨Z513,(R u64 Z3278 64),Z513,Z513⟩,⟨(R Z1292 u58 58),Z4147,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1914 6),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z691 7),Z3546,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,(R u121 Z2102 121),(R u36 Z2655 36)⟩,⟨⟨(R u20 Z860 20),Z3786,(R u20 Z860 20),(R u20 Z860 20)⟩,Z1531,(R u36 Z2241 36),Z2786⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u121 Z3029 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z4080,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1745 u66 66) u100 100),Z2384⟩,⟨⟨Z559,Z3333,Z559,Z559⟩,⟨Z1339,Z4163,Z1339,Z1339⟩,(R u70 Z1950 70),Z2560⟩,⟨⟨(R u71 Z729 71),Z3591,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,Z2150,Z2684⟩,⟨⟨(R u20 Z905 20),Z3835,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1571,(R Z2274 u100 100),Z2806⟩⟩,⟨⟨⟨Z451,Z3105,Z451,Z451⟩,⟨(R u20 Z1181 20),(R (R Z4101 u63 63) u127 127),(R u20 Z1181 20),(R u20 Z1181 20)⟩,(R (R Z1796 u67 67) u100 100),(R Z2434 u127 127)⟩,⟨⟨(R Z602 u5 5),Z3390,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1371,(R u71 Z2002 71),(R Z2589 u122 122)⟩,⟨⟨Z775,Z3665,Z775,Z775⟩,Z1483,Z2200,Z2730⟩,⟨⟨(R u20 Z974 20),Z3875,(R u20 Z974 20),(R u20 Z974 20)⟩,Z1616,Z2313,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2898,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1054 u69 69),Z4049,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1661,Z2341⟩,⟨⟨Z486,Z3192,Z486,Z486⟩,⟨(R u121 Z1249 121),Z4134,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1884,(R Z2482 u128 128)⟩,⟨⟨(R u70 Z661 70),Z3508,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,(R u57 Z2070 57),Z2643⟩,⟨⟨(R u65 Z830 65),Z3754,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R u36 Z2228 36),Z2764⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u121 Z2936 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z4067,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u36 Z1704 36),Z2366⟩,⟨⟨(R Z522 u67 67),(R u64 Z3282 64),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1301,Z4151,Z1301,Z1301⟩,(R u6 Z1921 6),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z701 7),Z3564,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1426 u84 84),(R u121 Z2109 121),(R u36 Z2659 36)⟩,⟨⟨Z880,Z3792,Z880,Z880⟩,Z1535,Z2252,Z2791⟩⟩,⟨⟨⟨Z424,(R Z3050 u127 127),Z424,Z424⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u36 Z1751 36),(R Z2406 u63 63)⟩,⟨⟨Z566,Z3341,Z566,Z566⟩,⟨(R Z1347 u59 59),(R (R Z4167 u63 63) u127 127),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1968 7),(R Z2566 u58 58)⟩,⟨⟨Z739,Z3611,Z739,Z739⟩,Z1468,Z2161,(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z935,Z3854,Z935,Z935⟩,(R Z1584 u127 127),Z2297,Z2812⟩⟩,⟨⟨⟨Z459,(R u57 Z3122 57),Z459,Z459⟩,⟨Z1198,Z4116,Z1198,Z1198⟩,(R u36 Z1806 36),(R u64 Z2445 64)⟩,⟨⟨Z612,Z3422,Z612,Z612⟩,Z1375,Z2011,Z2594⟩,⟨⟨Z784,Z3707,Z784,Z784⟩,Z1487,Z2205,Z2747⟩,⟨⟨Z1013,Z4016,Z1013,Z1013⟩,Z1624,Z2320,(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R Z2907 u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4054,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),Z2348⟩,⟨⟨(R Z495 u3 3),(R (R Z3205 u122 122) u128 128),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u121 Z1257 121),(R (R Z4139 u63 63) u127 127),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1892,(R Z2486 u128 128)⟩,⟨⟨(R u70 Z670 70),Z3514,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1402,(R u57 Z2078 57),Z2647⟩,⟨⟨(R u65 Z837 65),Z3763,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1520,Z2233,Z2771⟩⟩,⟨⟨⟨Z391,(R u121 Z2940 121),Z391,Z391⟩,⟨(R u70 Z1103 70),Z4071,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1724,Z2371⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,⟨Z1312,Z4155,Z1312,Z1312⟩,(R u70 Z1935 70),(R u121 Z2525 121)⟩,⟨⟨Z709,Z3570,Z709,Z709⟩,Z1450,Z2126,(R u36 (R u20 Z2663 20) 36)⟩,⟨⟨(R (R Z895 u66 66) u84 84),Z3816,(R (R Z895 u66 66) u84 84),(R (R Z895 u66 66) u84 84)⟩,Z1546,Z2259,Z2796⟩⟩,⟨⟨⟨Z433,Z3087,Z433,Z433⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1763,Z2412⟩,⟨⟨(R Z577 u68 68),Z3376,(R Z577 u68 68),(R Z577 u68 68)⟩,Z1355,(R u7 Z1978 7),Z2571⟩,⟨⟨Z752,Z3620,Z752,Z752⟩,Z1475,(R Z2168 u122 122),Z2719⟩,⟨⟨(R (R Z945 u67 67) u84 84),Z3861,(R (R Z945 u67 67) u84 84),(R (R Z945 u67 67) u84 84)⟩,Z1589,Z2302,(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R Z468 u66 66),(R u121 Z3137 121),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R (R Z1214 u72 72) u84 84),Z4120,(R (R Z1214 u72 72) u84 84),(R (R Z1214 u72 72) u84 84)⟩,(R u36 Z1823 36),(R u64 Z2455 64)⟩,⟨⟨Z619,Z3433,Z619,Z619⟩,Z1379,(R u36 Z2023 36),(R Z2618 u59 59)⟩,⟨⟨Z792,Z3713,Z792,Z792⟩,Z1493,Z2214,Z2751⟩,⟨⟨Z1031,Z4021,Z1031,Z1031⟩,Z1634,Z2326,(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2911 u128 128),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1076 6),Z4058,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1684 65),Z2357⟩,⟨⟨Z506,(R (R Z3210 u122 122) u128 128),Z506,Z506⟩,⟨Z1263,Z4143,Z1263,Z1263⟩,(R Z1902 u69 69),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z677 70),Z3524,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1408,(R u121 Z2093 121),(R u20 Z2651 20)⟩,⟨⟨(R u20 Z849 20),Z3780,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1526,(R u36 Z2237 36),Z2782⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u121 Z2944 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),Z4075,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1741 u66 66) u100 100),Z2380⟩,⟨⟨Z552,Z3323,Z552,Z552⟩,⟨(R Z1320 u122 122),Z4159,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1944 70),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z721 71),Z3577,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1454,(R Z2141 u58 58),(R u36 (R u20 Z2667 20) 36)⟩,⟨⟨(R u20 Z899 20),Z3825,(R u20 Z899 20),(R u20 Z899 20)⟩,Z1562,Z2268,Z2802⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z3100 u122 122) u128 128),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1163,Z4095,Z1163,Z1163⟩,Z1786,Z2421⟩,⟨⟨Z590,Z3384,Z590,Z590⟩,Z1365,(R u71 Z1994 71),Z2580⟩,⟨⟨(R Z763 u8 8),Z3653,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1479,(R Z2193 u59 59),Z2724⟩,⟨⟨(R Z950 u67 67),Z3866,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u64 Z1603 64),Z2307,Z2836⟩⟩,⟨⟨⟨(R Z473 u66 66),(R u121 Z3150 121),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u57 Z1225 57),Z4124,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1860,Z2465⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u20 Z1383 20),Z2040,Z2625⟩,⟨⟨(R u1 Z806 1),Z3719,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1505,Z2220,Z2755⟩,⟨⟨Z1037,Z4025,Z1037,Z1037⟩,(R Z1638 u128 128),Z2330,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2892,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1048,Z4030,Z1048,Z1048⟩,(R u1 Z1649 1),Z2336⟩,⟨⟨Z480,(R u64 Z3174 64),Z480,Z480⟩,⟨(R u57 Z1234 57),Z4129,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1880,Z2474⟩,⟨⟨(R u6 Z644 6),Z3470,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1388,(R (R Z2063 u72 72) u100 100),Z2639⟩,⟨⟨(R u65 Z824 65),Z3735,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,(R u36 Z2225 36),Z2760⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z2928 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4063,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u36 Z1696 36),Z2362⟩,⟨⟨Z516,(R u64 Z3279 64),Z516,Z516⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1915 6),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z694 7),Z3547,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,(R u121 Z2104 121),(R u20 Z2656 20)⟩,⟨⟨Z863,Z3787,Z863,Z863⟩,Z1532,Z2242,Z2787⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u121 Z3039 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1139 71),Z4081,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,Z2386⟩,⟨⟨Z560,Z3335,Z560,Z560⟩,⟨(R Z1344 u59 59),(R (R Z4164 u63 63) u127 127),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1951 70),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3593,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2154,(R Z2694 u100 100)⟩,⟨⟨(R u20 Z907 20),Z3839,(R u20 Z907 20),(R u20 Z907 20)⟩,Z1572,(R Z2275 u100 100),Z2807⟩⟩,⟨⟨⟨Z453,(R u57 Z3110 57),Z453,Z453⟩,⟨(R Z1187 u8 8),Z4113,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R Z1797 u67 67) u100 100),Z2435⟩,⟨⟨Z607,Z3403,Z607,Z607⟩,Z1372,(R u71 Z2003 71),(R Z2591 u122 122)⟩,⟨⟨Z777,Z3689,Z777,Z777⟩,Z1484,Z2201,Z2736⟩,⟨⟨(R u20 Z975 20),Z3876,(R u20 Z975 20),(R u20 Z975 20)⟩,Z1618,Z2315,(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2901,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1056 u69 69),Z4050,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),Z2342⟩,⟨⟨Z487,Z3193,Z487,Z487⟩,⟨(R u121 Z1251 121),Z4135,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1886,Z2483⟩,⟨⟨(R u70 Z664 70),Z3509,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u20 Z1392 20),(R u57 Z2072 57),Z2644⟩,⟨⟨(R u65 Z832 65),Z3756,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2230,Z2765⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u121 Z2937 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z4068,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u36 Z1705 36),Z2367⟩,⟨⟨(R Z524 u67 67),(R u64 Z3283 64),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1306,(R (R Z4152 u63 63) u127 127),Z1306,Z1306⟩,(R u6 Z1923 6),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z703 7),Z3566,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,Z2112,(R u20 Z2660 20)⟩,⟨⟨Z889,Z3801,Z889,Z889⟩,Z1536,Z2253,Z2792⟩⟩,⟨⟨⟨Z425,Z3052,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u36 Z1752 36),(R Z2407 u63 63)⟩,⟨⟨Z569,Z3372,Z569,Z569⟩,Z1350,(R u7 Z1973 7),(R Z2567 u58 58)⟩,⟨⟨Z745,Z3613,Z745,Z745⟩,Z1469,(R Z2164 u122 122),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨Z937,Z3858,Z937,Z937⟩,(R Z1585 u127 127),Z2299,Z2813⟩⟩,⟨⟨⟨Z460,(R u57 Z3123 57),Z460,Z460⟩,⟨Z1204,Z4117,Z1204,Z1204⟩,(R u36 Z1808 36),(R u64 Z2449 64)⟩,⟨⟨Z613,Z3424,Z613,Z613⟩,Z1376,(R u36 Z2016 36),Z2613⟩,⟨⟨(R Z786 u72 72),Z3708,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1488,Z2207,Z2748⟩,⟨⟨Z1019,Z4017,Z1019,Z1019⟩,Z1625,Z2323,(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z2908,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4055,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2351⟩,⟨⟨Z501,(R (R Z3206 u122 122) u128 128),Z501,Z501⟩,⟨(R u121 Z1258 121),Z4140,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1895,(R Z2487 u128 128)⟩,⟨⟨(R u70 Z673 70),Z3515,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,(R u57 Z2080 57),Z2648⟩,⟨⟨Z840,Z3775,Z840,Z840⟩,Z1522,(R u36 Z2234 36),Z2776⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u121 Z2941 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4072,Z1105,Z1105⟩,Z1725,Z2372⟩,⟨⟨Z529,Z3319,Z529,Z529⟩,⟨(R Z1317 u122 122),Z4156,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1938 70),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z714 71),Z3572,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1451,Z2132,(R u36 Z2664 36)⟩,⟨⟨(R Z896 u66 66),Z3817,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1558 u63 63),Z2261,Z2797⟩⟩,⟨⟨⟨Z434,Z3088,Z434,Z434⟩,⟨(R u71 Z1155 71),(R (R Z4089 u63 63) u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1772 u3 3),Z2413⟩,⟨⟨(R Z578 u68 68),Z3378,(R Z578 u68 68),(R Z578 u68 68)⟩,Z1356,(R u71 Z1988 71),Z2573⟩,⟨⟨Z758,Z3629,Z758,Z758⟩,Z1476,(R Z2169 u122 122),Z2721⟩,⟨⟨(R (R Z947 u67 67) u84 84),Z3862,(R (R Z947 u67 67) u84 84),(R (R Z947 u67 67) u84 84)⟩,Z1595,Z2304,(R Z2831 u63 63)⟩⟩,⟨⟨⟨(R Z469 u66 66),(R u121 Z3138 121),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1216,Z4121,Z1216,Z1216⟩,(R u36 Z1824 36),Z2457⟩,⟨⟨Z622,Z3436,Z622,Z622⟩,(R u20 Z1380 20),(R u36 Z2028 36),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3715,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1494,Z2217,Z2752⟩,⟨⟨Z1032,Z4022,Z1032,Z1032⟩,(R Z1635 u128 128),Z2327,(R u64 Z2873 64)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),(R u57 Z2923 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4059,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1685 65),Z2358⟩,⟨⟨Z507,(R u64 Z3275 64),Z507,Z507⟩,⟨Z1269,Z4144,Z1269,Z1269⟩,(R Z1903 u69 69),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z679 70),Z3531,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1411,(R u121 Z2096 121),Z2652⟩,⟨⟨Z854,Z3782,Z854,Z854⟩,Z1528,(R u36 Z2238 36),Z2783⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R u121 Z2945 121) u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),(R (R Z4076 u63 63) u127 127),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1742 u66 66) u100 100),Z2381⟩,⟨⟨Z553,Z3325,Z553,Z553⟩,⟨(R Z1321 u122 122),Z4160,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1946 70),Z2537⟩,⟨⟨(R u71 Z723 71),Z3578,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R Z2142 u58 58),Z2674⟩,⟨⟨(R u20 Z900 20),Z3828,(R u20 Z900 20),(R u20 Z900 20)⟩,Z1563,(R Z2270 u100 100),Z2803⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R Z3101 u122 122) u128 128),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u20 Z1170 20),Z4097,(R u20 Z1170 20),(R u20 Z1170 20)⟩,Z1789,(R Z2429 u127 127)⟩,⟨⟨Z596,Z3385,Z596,Z596⟩,Z1366,(R u71 Z1997 71),Z2583⟩,⟨⟨Z768,Z3656,Z768,Z768⟩,Z1480,(R Z2194 u59 59),Z2725⟩,⟨⟨(R u20 Z959 20),Z3868,(R u20 Z959 20),(R u20 Z959 20)⟩,Z1608,Z2309,Z2838⟩⟩,⟨⟨⟨Z474,(R Z3155 u127 127),Z474,Z474⟩,⟨(R u57 Z1226 57),Z4125,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1866,Z2466⟩,⟨⟨(R Z630 u69 69),Z3445,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u20 Z1384 20),Z2045,Z2626⟩,⟨⟨(R u1 Z809 1),Z3721,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1508,Z2221,Z2756⟩,⟨⟨Z1039,Z4026,Z1039,Z1039⟩,(R Z1639 u128 128),Z2331,Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2895,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1051 u69 69),(R (R Z4031 u63 63) u127 127),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨Z481,Z3178,Z481,Z481⟩,⟨(R u57 Z1235 57),Z4130,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1881,Z2476⟩,⟨⟨(R u6 Z650 6),Z3472,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u20 Z1389 20),Z2064,Z2641⟩,⟨⟨(R u65 Z826 65),Z3746,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2226,Z2761⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z4064,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1698,Z2363⟩,⟨⟨Z519,(R u64 Z3280 64),Z519,Z519⟩,⟨(R Z1295 u58 58),Z4149,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z695 7),Z3550,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1422 u84 84),(R u121 Z2106 121),(R u36 (R u20 Z2657 20) 36)⟩,⟨⟨Z876,Z3789,Z876,Z876⟩,Z1533,(R u36 Z2243 36),Z2788⟩⟩,⟨⟨⟨Z417,(R u121 Z3040 121),Z417,Z417⟩,⟨(R u71 Z1142 71),Z4082,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u36 Z1748 36),Z2393⟩,⟨⟨Z563,Z3337,Z563,Z563⟩,⟨(R Z1345 u59 59),Z4165,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1952,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3598,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,Z2156,(R (R Z2696 u84 84) u100 100)⟩,⟨⟨Z913,Z3840,Z913,Z913⟩,(R Z1582 u127 127),Z2276,Z2809⟩⟩,⟨⟨⟨Z454,(R u57 Z3111 57),Z454,Z454⟩,⟨Z1191,Z4114,Z1191,Z1191⟩,(R u36 Z1803 36),Z2437⟩,⟨⟨Z609,Z3408,Z609,Z609⟩,Z1373,(R u71 Z2004 71),(R Z2592 u122 122)⟩,⟨⟨Z778,Z3690,Z778,Z778⟩,Z1485,Z2202,Z2742⟩,⟨⟨(R u20 Z976 20),Z3877,(R u20 Z976 20),(R u20 Z976 20)⟩,Z1619,Z2316,(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z2904,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨Z1057,Z4052,Z1057,Z1057⟩,(R u65 Z1673 65),Z2345⟩,⟨⟨Z490,Z3194,Z490,Z490⟩,⟨(R u121 Z1252 121),Z4136,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1889,(R Z2484 u128 128)⟩,⟨⟨(R u70 Z667 70),Z3510,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u20 Z1393 20),(R u57 Z2074 57),Z2645⟩,⟨⟨(R u65 Z834 65),Z3757,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1518,(R u36 Z2231 36),Z2766⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u121 Z2938 121),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z4069,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u36 Z1707 36),Z2368⟩,⟨⟨(R Z525 u67 67),(R u64 Z3284 64),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1307,Z4153,Z1307,Z1307⟩,(R u6 Z1924 6),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z704 7),Z3568,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1439,Z2117,(R u36 Z2661 36)⟩,⟨⟨(R (R Z892 u66 66) u84 84),Z3803,(R (R Z892 u66 66) u84 84),(R (R Z892 u66 66) u84 84)⟩,Z1537,Z2255,Z2793⟩⟩,⟨⟨⟨Z427,(R (R Z3076 u58 58) u59 59),Z427,Z427⟩,⟨(R u71 Z1150 71),Z4086,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u36 Z1754 36),Z2409⟩,⟨⟨(R Z574 u68 68),Z3373,(R Z574 u68 68),(R Z574 u68 68)⟩,Z1351,(R u7 Z1976 7),Z2568⟩,⟨⟨Z746,Z3615,Z746,Z746⟩,Z1470,(R Z2166 u122 122),Z2700⟩,⟨⟨Z939,Z3859,Z939,Z939⟩,(R Z1586 u127 127),Z2300,Z2818⟩⟩,⟨⟨⟨Z463,(R u57 Z3124 57),Z463,Z463⟩,⟨(R (R Z1210 u72 72) u84 84),Z4118,(R (R Z1210 u72 72) u84 84),(R (R Z1210 u72 72) u84 84)⟩,(R u36 Z1814 36),Z2450⟩,⟨⟨Z616,Z3427,Z616,Z616⟩,(R u20 Z1377 20),(R u36 Z2017 36),(R Z2615 u59 59)⟩,⟨⟨(R Z787 u72 72),Z3710,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1490,Z2209,Z2749⟩,⟨⟨Z1022,Z4018,Z1022,Z1022⟩,Z1627,Z2324,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R Z2909 u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),Z4056,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1681 65),Z2353⟩,⟨⟨Z503,(R (R Z3207 u122 122) u128 128),Z503,Z503⟩,⟨(R u121 Z1260 121),Z4141,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1900 u69 69),Z2488⟩,⟨⟨(R u70 Z674 70),Z3517,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1405,(R u57 Z2081 57),Z2649⟩,⟨⟨Z845,Z3776,Z845,Z845⟩,Z1523,Z2235,Z2780⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u121 Z2942 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4073,Z1110,Z1110⟩,Z1727,Z2374⟩,⟨⟨Z550,Z3320,Z550,Z550⟩,⟨(R Z1318 u122 122),(R (R Z4157 u63 63) u127 127),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1940 70),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z717 71),Z3574,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1452,(R Z2138 u58 58),(R u20 Z2665 20)⟩,⟨⟨(R (R Z897 u66 66) u84 84),Z3823,(R (R Z897 u66 66) u84 84),(R (R Z897 u66 66) u84 84)⟩,(R Z1559 u63 63),Z2262,Z2800⟩⟩,⟨⟨⟨Z437,Z3098,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4091,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1783,Z2415⟩,⟨⟨(R Z579 u68 68),Z3380,(R Z579 u68 68),(R Z579 u68 68)⟩,Z1358,(R u71 Z1991 71),Z2577⟩,⟨⟨(R Z760 u8 8),Z3642,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1477,Z2170,Z2722⟩,⟨⟨(R (R Z948 u67 67) u84 84),Z3863,(R (R Z948 u67 67) u84 84),(R (R Z948 u67 67) u84 84)⟩,(R u64 Z1597 64),Z2305,Z2833⟩⟩,⟨⟨⟨(R Z471 u66 66),(R u121 Z3148 121),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u57 Z1220 57),(R (R Z4122 u63 63) u127 127),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u36 Z1825 36),Z2462⟩,⟨⟨Z625,Z3437,Z625,Z625⟩,Z1381,(R Z2035 u8 8),Z2623⟩,⟨⟨(R u1 Z800 1),Z3716,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1499,Z2218,Z2753⟩,⟨⟨Z1034,Z4023,Z1034,Z1034⟩,(R Z1636 u128 128),Z2328,(R u64 Z2874 64)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),(R u57 Z2924 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1079,Z4060,Z1079,Z1079⟩,Z1687,Z2359⟩,⟨⟨Z510,(R u64 Z3276 64),Z510,Z510⟩,⟨Z1286,Z4145,Z1286,Z1286⟩,(R Z1904 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z682,Z3533,Z682,Z682⟩,Z1413,(R u121 Z2098 121),(R u36 Z2653 36)⟩,⟨⟨(R u20 Z856 20),Z3783,(R u20 Z856 20),(R u20 Z856 20)⟩,Z1529,Z2239,Z2784⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u121 Z3027 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1127 7),Z4077,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1743 u66 66) u100 100),Z2382⟩,⟨⟨Z556,Z3328,Z556,Z556⟩,⟨Z1322,(R (R Z4161 u63 63) u127 127),Z1322,Z1322⟩,(R u70 Z1947 70),Z2541⟩,⟨⟨(R u71 Z726 71),Z3579,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,(R Z2143 u58 58),Z2675⟩,⟨⟨(R u20 Z902 20),Z3830,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1565,(R Z2271 u100 100),Z2804⟩⟩,⟨⟨⟨Z448,(R Z3102 u122 122),Z448,Z448⟩,⟨(R u20 Z1174 20),Z4099,(R u20 Z1174 20),(R u20 Z1174 20)⟩,(R (R Z1794 u67 67) u100 100),(R Z2431 u127 127)⟩,⟨⟨Z599,Z3386,Z599,Z599⟩,Z1369,(R u71 Z1999 71),Z2586⟩,⟨⟨Z769,Z3658,Z769,Z769⟩,Z1481,(R Z2195 u59 59),Z2726⟩,⟨⟨(R u20 Z972 20),Z3873,(R u20 Z972 20),(R u20 Z972 20)⟩,Z1614,Z2311,Z2839⟩⟩,⟨⟨⟨Z475,Z3158,Z475,Z475⟩,⟨(R u57 Z1229 57),Z4126,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1869,Z2468⟩,⟨⟨Z633,Z3446,Z633,Z633⟩,Z1385,Z2051,Z2627⟩,⟨⟨(R u1 Z811 1),Z3722,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,Z2222,Z2757⟩,⟨⟨Z1041,Z4027,Z1041,Z1041⟩,Z1640,Z2333,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z2897,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1053 u69 69),Z4048,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨Z484,(R Z3183 u58 58),Z484,Z484⟩,⟨(R u121 Z1246 121),(R (R Z4131 u63 63) u127 127),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1883,Z2479⟩,⟨⟨(R u6 Z651 6),Z3477,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u20 Z1390 20),(R u57 Z2067 57),Z2642⟩,⟨⟨(R u65 Z828 65),Z3749,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,Z2227,Z2762⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u121 Z2935 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z4066,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1701,Z2365⟩,⟨⟨(R Z521 u67 67),(R u64 Z3281 64),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1297,Z4150,Z1297,Z1297⟩,(R u6 Z1920 6),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z697 7),Z3563,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1425 u84 84),(R u121 Z2107 121),Z2658⟩,⟨⟨Z878,Z3791,Z878,Z878⟩,Z1534,Z2250,Z2790⟩⟩,⟨⟨⟨Z421,(R u121 Z3041 121),Z421,Z421⟩,⟨(R u71 Z1144 71),Z4083,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u36 Z1749 36),Z2395⟩,⟨⟨Z565,Z3339,Z565,Z565⟩,⟨(R Z1346 u59 59),(R (R Z4166 u63 63) u127 127),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1965 7),(R Z2565 u58 58)⟩,⟨⟨Z735,Z3610,Z735,Z735⟩,Z1466,Z2158,(R (R Z2697 u84 84) u100 100)⟩,⟨⟨Z916,Z3841,Z916,Z916⟩,(R Z1583 u127 127),Z2278,Z2810⟩⟩,⟨⟨⟨Z457,(R u57 Z3112 57),Z457,Z457⟩,⟨Z1193,Z4115,Z1193,Z1193⟩,(R u36 Z1804 36),(R u64 Z2443 64)⟩,⟨⟨Z610,Z3415,Z610,Z610⟩,Z1374,Z2005,(R Z2593 u122 122)⟩,⟨⟨Z781,Z3696,Z781,Z781⟩,Z1486,Z2203,Z2745⟩,⟨⟨(R u20 Z977 20),Z3881,(R u20 Z977 20),(R u20 Z977 20)⟩,Z1621,Z2317,(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2906 u128 128),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1065 6),Z4053,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1675 65),Z2346⟩,⟨⟨Z493,Z3204,Z493,Z493⟩,⟨(R u121 Z1255 121),Z4137,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1890,(R Z2485 u128 128)⟩,⟨⟨(R u70 Z668 70),Z3512,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u20 Z1395 20),(R u57 Z2076 57),Z2646⟩,⟨⟨(R u65 Z835 65),Z3759,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1519,(R u36 Z2232 36),Z2770⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u121 Z2939 121),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z4070,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,Z2369⟩,⟨⟨(R Z526 u67 67),Z3317,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1309,Z4154,Z1309,Z1309⟩,(R u6 Z1925 6),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z706 7),Z3569,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1449,Z2124,(R u20 Z2662 20)⟩,⟨⟨(R (R Z894 u66 66) u84 84),Z3805,(R (R Z894 u66 66) u84 84),(R (R Z894 u66 66) u84 84)⟩,Z1545,Z2256,Z2794⟩⟩,⟨⟨⟨Z431,Z3086,Z431,Z431⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1760,Z2410⟩,⟨⟨(R Z575 u68 68),Z3375,(R Z575 u68 68),(R Z575 u68 68)⟩,Z1354,(R u7 Z1977 7),Z2570⟩,⟨⟨Z751,Z3619,Z751,Z751⟩,Z1471,(R Z2167 u122 122),Z2707⟩,⟨⟨Z942,Z3860,Z942,Z942⟩,Z1587,Z2301,Z2819⟩⟩,⟨⟨⟨Z466,(R u121 Z3136 121),Z466,Z466⟩,⟨(R (R Z1212 u72 72) u84 84),Z4119,(R (R Z1212 u72 72) u84 84),(R (R Z1212 u72 72) u84 84)⟩,(R u36 Z1820 36),(R u64 Z2451 64)⟩,⟨⟨Z618,Z3432,Z618,Z618⟩,Z1378,(R u36 Z2022 36),(R Z2616 u59 59)⟩,⟨⟨(R Z789 u72 72),Z3712,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1491,Z2211,Z2750⟩,⟨⟨(R Z1027 u5 5),Z4019,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1630,Z2325,(R u64 Z2867 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2910 u128 128),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1074 6),Z4057,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2356⟩,⟨⟨Z504,(R Z3209 u122 122),Z504,Z504⟩,⟨(R u121 Z1261 121),Z4142,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1901 u69 69),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z676 70),Z3521,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1407,(R u57 Z2083 57),(R u36 Z2650 36)⟩,⟨⟨(R u20 Z847 20),Z3778,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1525,Z2236,Z2781⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u121 Z2943 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z4074,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,Z2377⟩,⟨⟨Z551,Z3321,Z551,Z551⟩,⟨(R Z1319 u122 122),Z4158,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1941 70),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z720 71),Z3575,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1453,(R Z2140 u58 58),(R u36 (R u20 Z2666 20) 36)⟩,⟨⟨Z898,Z3824,Z898,Z898⟩,Z1561,Z2265,Z2801⟩⟩,⟨⟨⟨Z440,(R (R Z3099 u122 122) u128 128),Z440,Z440⟩,⟨Z1158,Z4094,Z1158,Z1158⟩,Z1784,Z2419⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,Z1360,(R u71 Z1993 71),Z2579⟩,⟨⟨(R Z761 u8 8),Z3652,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1478,(R Z2191 u59 59),Z2723⟩,⟨⟨(R (R Z949 u67 67) u84 84),Z3864,(R (R Z949 u67 67) u84 84),(R (R Z949 u67 67) u84 84)⟩,(R u64 Z1602 64),Z2306,Z2835⟩⟩,⟨⟨⟨(R Z472 u66 66),(R u121 Z3149 121),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u57 Z1223 57),Z4123,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,Z2463⟩,⟨⟨(R Z627 u69 69),Z3439,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1382,Z2039,Z2624⟩,⟨⟨(R u1 Z804 1),Z3718,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,Z2219,Z2754⟩,⟨⟨Z1035,Z4024,Z1035,Z1035⟩,(R Z1637 u128 128),Z2329,(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z313 71),(R u57 Z2926 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4061,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2360⟩,⟨⟨Z512,(R u64 Z3277 64),Z512,Z512⟩,⟨(R Z1291 u58 58),(R (R Z4146 u63 63) u127 127),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R u57 Z2499 57)⟩,⟨⟨Z686,Z3545,Z686,Z686⟩,Z1414,(R u121 Z2100 121),(R u20 Z2654 20)⟩,⟨⟨(R u20 Z858 20),Z3784,(R u20 Z858 20),(R u20 Z858 20)⟩,Z1530,(R u36 Z2240 36),Z2785⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u121 Z3028 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1129 7),Z4079,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1744 u66 66),Z2383⟩,⟨⟨Z557,Z3331,Z557,Z557⟩,⟨Z1336,Z4162,Z1336,Z1336⟩,(R u70 Z1949 70),Z2547⟩,⟨⟨(R u71 Z727 71),Z3589,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,Z2147,Z2678⟩,⟨⟨(R u20 Z903 20),Z3833,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1566,(R Z2273 u100 100),Z2805⟩⟩,⟨⟨⟨Z450,(R (R Z3104 u122 122) u128 128),Z450,Z450⟩,⟨(R u20 Z1176 20),Z4100,(R u20 Z1176 20),(R u20 Z1176 20)⟩,(R (R Z1795 u67 67) u100 100),(R Z2433 u127 127)⟩,⟨⟨(R Z601 u5 5),Z3388,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1370,(R u71 Z2000 71),(R Z2588 u122 122)⟩,⟨⟨Z772,Z3660,Z772,Z772⟩,Z1482,Z2198,Z2729⟩,⟨⟨(R u20 Z973 20),Z3874,(R u20 Z973 20),(R u20 Z973 20)⟩,Z1615,Z2312,Z2844⟩⟩,⟨⟨⟨Z477,(R u64 Z3172 64),Z477,Z477⟩,⟨(R u57 Z1231 57),Z4127,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1875 u5 5),Z2470⟩,⟨⟨(R u6 Z635 6),Z3467,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u20 Z1386 20),(R (R Z2059 u72 72) u100 100),Z2629⟩,⟨⟨Z814,Z3724,Z814,Z814⟩,Z1510,Z2223,Z2758⟩,⟨⟨Z1043,Z4028,Z1043,Z1043⟩,(R u1 Z1644 1),Z2334,Z2889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440934 ok2440934)
