import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1144046262788374734) (lf 286739) (lf 286739)) (node (lf 100067236446375) (lf 1490998) (lf 100067236446375) (lf 100067236446375)) (lf 106115557138605) (lf 119311307415701)) (node (node (lf 117110136316053) (lf 8523726942) (lf 117110136316053) (lf 117110136316053)) (node (lf 12684992677) (lf 128657491050586) (lf 12684992677) (lf 12684992677)) (lf 106115691389105) (lf 16980287645)) (node (node (lf 50031738707987) (lf 3326229) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834773) (lf 118211393167559) (lf 7181475939)) (node (node (lf 10625756950164884652056) (lf 3162479) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136902151184565) (lf 1695823) (lf 130307900137643))) (node (node (node (lf 13423149193) (lf 132507192074449) (lf 13423149193) (lf 13423149193)) (node (lf 101716705222793) (lf 136351925076026) (lf 101716705222793) (lf 101716705222793)) (lf 35738356244511) (lf 123709622509781)) (node (node (lf 10256777031044749778962) (lf 141304359002337) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819243183) (lf 138553766936676) (lf 12819243183) (lf 12819243183)) (lf 9445602263833815416992) (lf 69825498701855)) (node (node (lf 1286173) (lf 3309861) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 119310502125705) (lf 486445941139210276)) (node (node (lf 2617548835) (lf 119856968712216) (lf 2617548835) (lf 2617548835)) (lf 33539064487963) (lf 14966972619) (lf 68726792478765))) (node (node (node (lf 1204243) (lf 811091) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 117661166649416) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405495) (lf 136903761928345)) (node (node (lf 18143619768341) (lf 9482770506747171700928) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 139654889193596) (lf 62126769446957) (lf 62126769446957)) (lf 55530505150531) (lf 140202833862863)) (node (node (lf 1286293) (lf 3277117) (lf 1286293) (lf 1286293)) (lf 1515577) (lf 58829979607107) (lf 66528037642313)) (node (node (lf 29140078370853) (lf 119858042454056) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844155546) (lf 12396716473473078771788) (lf 139104127639757))) (node (node (node (lf 46731190509587) (lf 16711884985) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009387) (lf 131955623329876) (lf 4094009387) (lf 4094009387)) (lf 9371810785588751548590) (lf 122060489179290)) (node (node (lf 101715631349909) (lf 3178765) (lf 101715631349909) (lf 101715631349909)) (lf 864788446912544936) (lf 125907840344261) (lf 53332622835744)) (node (node (lf 10671579287) (lf 3244363) (lf 10671579287) (lf 10671579287)) (lf 66524279119897) (lf 5436448843) (lf 1117020815994978472)) (node (node (lf 810742502202319010) (lf 123157382692916) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723839311917) (lf 5704933443) (lf 69826572574827)))) (node (node (node (node (lf 1335443) (lf 1144045712696787118) (lf 1335443) (lf 1335443)) (node (lf 2066251531580122365960) (lf 138550679928886) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 139101174472861) (lf 52232641470487)) (node (node (lf 954862087519248530) (lf 69826371108926) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1433647) (lf 139652607492186) (lf 1433647) (lf 1433647)) (lf 141300197744817) (lf 1135030266031079580)) (node (node (lf 102815008792731) (lf 3277079) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 117661570236615) (lf 7181459491)) (node (node (lf 106113677910169) (lf 3342703) (lf 106113677910169) (lf 106113677910169)) (lf 106115288604825) (lf 7449747535) (lf 1071986469458493610))) (node (node (node (lf 1417373) (lf 132507057856689) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 116561118134336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823350956087) (lf 136904298930391)) (node (node (lf 118207768879251) (lf 141304358772929) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 2031736) (lf 16040452267) (lf 16040452267)) (lf 6644342851) (lf 69825364451407)) (node (node (lf 2214830101) (lf 3162411) (lf 2214830101) (lf 2214830101)) (lf 279253966913945622) (lf 128107668906181) (lf 129757943210180)) (node (node (lf 2886000675) (lf 128653061865496) (lf 2886000675) (lf 2886000675)) (lf 32439015923739) (lf 16040845519) (lf 68727060930637))) (node (node (node (lf 1812127763) (lf 2089209) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 1638472) (lf 129205167038635) (lf 129205167038635)) (lf 106115691372719) (lf 9150593986187843141784)) (node (node (lf 252215324504653832) (lf 3162371) (lf 252215324504653832) (lf 252215324504653832)) (lf 11216124835161333678124) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 2214846487) (lf 3350935) (lf 2214846487) (lf 2214846487)) (lf 66524279136309) (lf 129206509478091) (lf 136905372803301)) (node (node (lf 10773132750418941878306) (lf 128654135607336) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738222026805) (lf 132505178595529) (lf 132507057823917))) (node (node (node (lf 46732801155093) (lf 2072701) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315267629) (lf 119861129461846) (lf 7315267629) (lf 7315267629)) (lf 9371806279240076607646) (lf 15101288605)) (node (node (lf 101715631349897) (lf 3293453) (lf 101715631349897) (lf 101715631349897)) (lf 3691421747) (lf 1026932878649893058) (lf 17248821471)) (node (node (lf 14966579351) (lf 3211601) (lf 14966579351) (lf 14966579351)) (lf 66524279021593) (lf 7315529805) (lf 61030211084363)) (node (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (lf 95507501207548606221221916) (lf 5839151123) (lf 69826572574767)))) (node (node (node (node (lf 1122313) (lf 508967238281003088) (lf 1122313) (lf 1122313)) (node (lf 3837174995301750308872) (lf 116560715481146) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9298023808194401697964) (lf 47834259308566)) (node (node (lf 47830433718291) (lf 141304358887615) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449485359) (lf 131956428636256) (lf 7449485359) (lf 7449485359)) (lf 141300197728433) (lf 53332690034775)) (node (node (lf 102815008776339) (lf 3277083) (lf 102815008776339) (lf 102815008776339)) (lf 270245118056103956) (lf 44535120453641) (lf 59930162520101)) (node (node (lf 123705863938201) (lf 92369177608216) (lf 123705863938201) (lf 123705863938201)) (lf 7084382990303170461848) (lf 6375989319) (lf 62129722712165))) (node (node (node (lf 385055) (lf 141303419314353) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 125357211287616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 34638576148511) (lf 136904298930389)) (node (node (lf 100615985488019) (lf 141304224686305) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13356277955) (lf 105784551419033653416149022)) (node (node (lf 10805813403) (lf 3178801) (lf 10805813403) (lf 10805813403)) (lf 12819308727) (lf 7969930299079227113608) (lf 129757741613220)) (node (node (lf 11208532131) (lf 139648178307096) (lf 11208532131) (lf 11208532131)) (lf 270248416591036442) (lf 53331750412361) (lf 110016382146554406048989228))) (node (node (node (lf 3025491222364862709779) (lf 2089143) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167022243) (lf 138551887888456) (lf 129205167022243) (lf 129205167022243)) (lf 140200686117023) (lf 51683154083914)) (node (node (lf 84122774184073) (lf 3227907) (lf 84122774184073) (lf 84122774184073)) (lf 132503030849709) (lf 11953940565911115702338) (lf 8265145767599913156766)) (node (node (lf 6375596059) (lf 3293509) (lf 6375596059) (lf 6375596059)) (lf 31339772715033) (lf 120410416439491) (lf 136904835899561)) (node (node (lf 125905424130211) (lf 139649252048936) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504365) (lf 132506252353741) (lf 139104127590573))) (node (node (node (lf 10182981059645553156114) (lf 8389492796) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3984766962290204688420) (lf 128657222615126) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 35738221944865) (lf 16980336845)) (node (node (lf 7969822190145161576596) (lf 3244303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959873587) (lf 1630279) (lf 141302345490593)) (node (node (lf 35736342749209) (lf 3244383) (lf 35736342749209) (lf 35736342749209)) (lf 101717107974297) (lf 1679563) (lf 61030076801067)) (node (node (lf 1324083581899038754) (lf 102266795671606) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115557187757) (lf 46734814781461) (lf 13503584176538449985582)))) (node (node (node (node (lf 145140367032329) (lf 508966138500743216) (lf 145140367032329) (lf 145140367032329)) (node (lf 128105521160359) (lf 125356808634426) (lf 128105521160359) (lf 128105521160359)) (lf 9298023808193998979228) (lf 14967038151)) (node (node (lf 47830836371475) (lf 140203773386943) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449468967) (lf 1867876) (lf 7449468967) (lf 7449468967)) (lf 9445602264933595545776) (lf 53332690001999)) (node (node (lf 837756402579759250) (lf 3293473) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366442524836) (lf 468418346611163144) (lf 486445941139456068)) (node (node (lf 1008894837821505688) (lf 105563317338136) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9150449853405433495704) (lf 14027448519) (lf 68726792478821))) (node (node (node (lf 1433759) (lf 8892402629997261095088) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 136352327729216) (lf 58827831894059) (lf 58827831894059)) (lf 69823216672815) (lf 136903762026649)) (node (node (lf 963870386017198226) (lf 141303956250817) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 62125695688745) (lf 138554572243056) (lf 62125695688745) (lf 62125695688745)) (lf 1613893) (lf 123710025195679)) (node (node (lf 10805813397) (lf 3277107) (lf 10805813397) (lf 10805813397)) (lf 12819292327) (lf 8560262142083443753096) (lf 62129454227497)) (node (node (lf 1351717) (lf 105564391079976) (lf 1351717) (lf 1351717)) (lf 103916399583387) (lf 62128917192781) (lf 132507057873069))) (node (node (node (lf 84672462880915) (lf 17249018089) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064422562) (lf 123159530176596) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 140200551866543) (lf 423388398255423514)) (node (node (lf 101715631349911) (lf 3350935) (lf 101715631349911) (lf 101715631349911)) (lf 106114751766697) (lf 117111747289283) (lf 1843297)) (node (node (lf 10805829787) (lf 3227975) (lf 10805829787) (lf 10805829787)) (lf 35737953542169) (lf 981897982156300482) (lf 132506789159081)) (node (node (lf 99517413531813) (lf 109963242962996) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860061) (lf 1080987069898670284) (lf 9298240007368015970476))) (node (node (node (lf 99516339626131) (lf 16980484285) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218155) (lf 139652339056726) (lf 15906218155) (lf 15906218155)) (lf 292766964886405152) (lf 15101239453)) (node (node (lf 1269787) (lf 3178773) (lf 1269787) (lf 1269787)) (lf 3959840787) (lf 1468216364308684866) (lf 17248821457)) (node (node (lf 53328528777241) (lf 3195235) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184567) (lf 15906513101) (lf 495455339819909162)) (node (node (lf 100617059377319) (lf 117659958689846) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665309) (lf 46734747664404) (lf 140203907735759))))) (node (node (node (node (node (lf 548883) (lf 1144046262788374702) (lf 548883) (lf 548883)) (node (lf 100067236438178) (lf 128655075131446) (lf 100067236438178) (lf 100067236438178)) (lf 106115557138589) (lf 14295802005)) (node (node (lf 117110136348821) (lf 8523726910) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906218149) (lf 131956025983066) (lf 15906218149) (lf 15906218149)) (lf 106115691389089) (lf 1135030266031145164)) (node (node (lf 10404224882845128286226) (lf 3162391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 29140480991253) (lf 118211393151171) (lf 6778806339)) (node (node (lf 10625756967207516225564) (lf 3211631) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 101716973658265) (lf 5436465227) (lf 131407411765419))) (node (node (node (lf 630813) (lf 132507192074417) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 138550948364346) (lf 128105521225897) (lf 128105521225897)) (lf 69823350956091) (lf 119311441764553)) (node (node (lf 10256777044239291965458) (lf 141304359002305) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040468655) (lf 139653278580836) (lf 16040468655) (lf 16040468655)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 2214830107) (lf 3211559) (lf 2214830107) (lf 2214830107)) (lf 1499191) (lf 128106595147913) (lf 130307766132933)) (node (node (lf 2885984291) (lf 123155503644696) (lf 2885984291) (lf 2885984291)) (lf 33539064422427) (lf 16040714443) (lf 68727060930661))) (node (node (node (lf 1543675923) (lf 811059) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 119860189937736) (lf 129204361732267) (lf 129204361732267)) (lf 106115691405487) (lf 9150593986187843240136)) (node (node (lf 18143619768329) (lf 9482770506747171569856) (lf 18143619768329) (lf 18143619768329)) (lf 62126769446953) (lf 55531042021443) (lf 140202833862815)) (node (node (lf 1548445) (lf 3309885) (lf 1548445) (lf 1548445)) (lf 35737953558581) (lf 12175256455500821782594) (lf 66528037642281)) (node (node (lf 55528357437477) (lf 123156577386536) (lf 55528357437477) (lf 55528357437477)) (lf 103366643761306) (lf 114912858317001) (lf 139104127639725))) (node (node (node (lf 46732801122323) (lf 141303956185273) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234859) (lf 136353669906516) (lf 7315234859) (lf 7315234859)) (lf 9371810785588751548574) (lf 15101288661)) (node (node (lf 119307817394325) (lf 3195149) (lf 119307817394325) (lf 119307817394325)) (lf 1080961229026328744) (lf 125908377215173) (lf 53332622835744)) (node (node (lf 12819095707) (lf 3293515) (lf 12819095707) (lf 12819095707)) (lf 35737953443865) (lf 5167996997) (lf 1117024664621220008)) (node (node (lf 1026915284316102818) (lf 125356405981236) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723839311901) (lf 5704933395) (lf 62129856929871)))) (node (node (node (node (lf 1597587) (lf 1974385) (lf 1597587) (lf 1597587)) (node (lf 3837174995301750325284) (lf 139650191573046) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 139100905971885) (lf 52232641372183)) (node (node (lf 954862087519273109) (lf 17249067247) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288719403) (lf 125359358771296) (lf 3288719403) (lf 3288719403)) (lf 141300197744801) (lf 1135026967093543068)) (node (node (lf 102814874558611) (lf 3162395) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524986916) (lf 117661570228418) (lf 13060772240729089523746)) (node (node (lf 123705863954585) (lf 3252619) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184553) (lf 5302214727) (lf 129758144315562))) (node (node (node (lf 1679517) (lf 141303419347121) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 117660629778496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823350956079) (lf 123709622509721)) (node (node (lf 100615985504407) (lf 141304224751857) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226791) (lf 2064508) (lf 12819226791) (lf 12819226791)) (lf 5033746499) (lf 69825364451359)) (node (node (lf 4093911069) (lf 3195179) (lf 4093911069) (lf 4093911069)) (lf 252231819058266134) (lf 128106595131529) (lf 129757943210148)) (node (node (lf 3422871587) (lf 131951596797976) (lf 3422871587) (lf 3422871587)) (lf 2287666513556575436826) (lf 8781650092566125297862) (lf 68727060930605))) (node (node (node (lf 3422740499) (lf 2040023) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 128656283091016) (lf 102816082649251) (lf 102816082649251)) (lf 106115691372703) (lf 9150593986187708924056)) (node (node (lf 252219172996694024) (lf 3187075) (lf 252219172996694024) (lf 252219172996694024)) (lf 11216124835161333661736) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 4228128799) (lf 3178821) (lf 4228128799) (lf 4228128799)) (lf 35737953558569) (lf 120410282221763) (lf 132506789388489)) (node (node (lf 10773348923201055662114) (lf 131952670539816) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738222026797) (lf 132506252353743) (lf 139104396091597))) (node (node (node (lf 46732801187861) (lf 1024108) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009381) (lf 123159664394326) (lf 4094009381) (lf 4094009381)) (lf 1581121) (lf 14698586317)) (node (node (lf 119309428072601) (lf 3326221) (lf 119309428072601) (lf 119309428072601)) (lf 3959857203) (lf 1026937276696404162) (lf 15101321377)) (node (node (lf 14966841503) (lf 3244369) (lf 14966841503) (lf 14966841503)) (lf 94298575369917379513745432) (lf 7315497029) (lf 61030211084331)) (node (node (lf 30239321546787) (lf 136351522422836) (lf 30239321546787) (lf 30239321546787)) (lf 95509714830349899919622172) (lf 6107586627) (lf 69826438324303)))) (node (node (node (node (lf 40134926082057) (lf 508967238281003056) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 117660227125306) (lf 97318121824421) (lf 97318121824421)) (lf 9298023808194401697948) (lf 51682885550102)) (node (node (lf 30238650343447) (lf 17114718431) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (lf 141300197728417) (lf 53332690034767)) (node (node (lf 120407194820755) (lf 3178785) (lf 120407194820755) (lf 120407194820755)) (lf 270246767524872212) (lf 44535120437257) (lf 55531981545509)) (node (node (lf 123708011454621) (lf 98966247473176) (lf 123708011454621) (lf 123708011454621)) (lf 9150449853405433594024) (lf 7449731143) (lf 68727060930667))) (node (node (node (lf 647199) (lf 132506789224625) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 1572928) (lf 1400875) (lf 1400875)) (lf 69823216705591) (lf 123709622493337)) (node (node (lf 118208171532435) (lf 141304224686273) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 138554169589866) (lf 1450033) (lf 1450033)) (lf 13624713411) (lf 123710025195735)) (node (node (lf 10537361557) (lf 3211569) (lf 10537361557) (lf 10537361557)) (lf 12416639143) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 11476967587) (lf 98967321215016) (lf 11476967587) (lf 11476967587)) (lf 279255615845777434) (lf 62128917192783) (lf 132507057873125))) (node (node (node (lf 10134659219) (lf 1761463) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 139651399532616) (lf 837765199746654370) (lf 837765199746654370)) (lf 105015911309487) (lf 51683154083866)) (node (node (lf 101715094462613) (lf 3260675) (lf 101715094462613) (lf 101715094462613)) (lf 106114751783081) (lf 112713432342723) (lf 9371954918371161194654)) (node (node (lf 4228112407) (lf 3342661) (lf 4228112407) (lf 4228112407)) (lf 66524279136297) (lf 129206509461699) (lf 128108474212521)) (node (node (lf 99517413499043) (lf 100067638165556) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504349) (lf 132506252353737) (lf 9298240007368016167116))) (node (node (node (lf 86321931657363) (lf 17249050861) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 131955757547606) (lf 11879686315) (lf 11879686315)) (lf 292768064666533936) (lf 16980336797)) (node (node (lf 7969822186296669536392) (lf 3260687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405347) (lf 47833655337027) (lf 15101272273)) (node (node (lf 53328528793625) (lf 3277151) (lf 53328528793625) (lf 53328528793625)) (lf 136901614297269) (lf 15906480331) (lf 58830516477995)) (node (node (lf 1324087980348203042) (lf 105565330604086) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 106115557187741) (lf 5704925252) (lf 140203907735787)))) (node (node (node (node (lf 110512261243017) (lf 132507192107241) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 1523770) (lf 128104984289445) (lf 128104984289445)) (lf 1564735) (lf 14967038103)) (node (node (lf 47832446984211) (lf 1153061708313116862) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 128658162139236) (lf 7449600047) (lf 7449600047)) (lf 9445602264933595545760) (lf 69825498701911)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366442524820) (lf 468418346611146760) (lf 486445941139456036)) (node (node (lf 1008911880453079196) (lf 109961363914776) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1531963) (lf 14966989007) (lf 59930565189709))) (node (node (node (lf 1695903) (lf 9445818464107209818288) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 138551351017536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 69823216672799) (lf 136904298930377)) (node (node (lf 963870386419859607) (lf 141303956119745) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 62126769446959) (lf 139654083887216) (lf 62126769446959) (lf 62126769446959)) (lf 46734143692867) (lf 123710025162959)) (node (node (lf 12684894365) (lf 3211577) (lf 12684894365) (lf 12684894365)) (lf 12819292311) (lf 1663051) (lf 66527500738633)) (node (node (lf 29139809902627) (lf 109962437656616) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 62128917192777) (lf 139104127639781))) (node (node (node (lf 1220629) (lf 17249018041) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (lf 140200551866527) (lf 14967070923)) (node (node (lf 119307817394327) (lf 3178761) (lf 119307817394327) (lf 119307817394327)) (lf 132503030833321) (lf 125907840311491) (lf 53332689952801)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (lf 66524816023605) (lf 1053955576194228418) (lf 136904835670185)) (node (node (lf 125905692598437) (lf 116560312827956) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977645) (lf 1080987069898653896) (lf 9298226494919463764140))) (node (node (node (lf 117110136283283) (lf 140754468831420) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 123159932829786) (lf 11879686309) (lf 11879686309)) (lf 106115691421881) (lf 16980385997)) (node (node (lf 50031738724379) (lf 3195157) (lf 50031738724379) (lf 50031738724379)) (lf 92484965266054652776169490) (lf 1468220762757849154) (lf 15101206689)) (node (node (lf 53330676293661) (lf 3228003) (lf 53330676293661) (lf 53330676293661)) (lf 101717107875993) (lf 1679557) (lf 486447590205374506)) (node (node (lf 100617059360931) (lf 119858981978166) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021045) (lf 5704810516) (lf 140203907735727))))) (node (node (node (node (node (lf 548899) (lf 1080995317913600174) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (lf 139101174472885) (lf 118761551593620)) (node (node (lf 810733705035423890) (lf 8523595838) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906349229) (lf 136354072559706) (lf 15906349229) (lf 15906349229)) (lf 141300197744825) (lf 1008926177527169180)) (node (node (lf 10404368998033204142098) (lf 3211543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538930286629) (lf 113263121064130) (lf 6778806307)) (node (node (lf 106113677910173) (lf 3285391) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280873) (lf 5436465223) (lf 130857723322570))) (node (node (node (lf 630829) (lf 141303419347177) (lf 630829) (lf 630829)) (node (lf 128105521160329) (lf 139650460008506) (lf 128105521160329) (lf 128105521160329)) (lf 35738356211759) (lf 119311441764505)) (node (node (lf 87421443301523) (lf 141304358904033) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 1917034) (lf 11745452199) (lf 11745452199)) (lf 5033730115) (lf 69825364451415)) (node (node (lf 1946378261) (lf 3227943) (lf 1946378261) (lf 1946378261)) (lf 34638307680279) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 3422855203) (lf 125354526933016) (lf 3422855203) (lf 3422855203)) (lf 34638576115739) (lf 14966972615) (lf 62129722662989))) (node (node (node (lf 1812111379) (lf 679987) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 123158724870216) (lf 102815948431523) (lf 102815948431523)) (lf 106115691405471) (lf 8265118743802991411352)) (node (node (lf 18143619751945) (lf 9482770504547611443392) (lf 18143619751945) (lf 18143619751945)) (lf 11215908654132681343016) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 1302559) (lf 3162431) (lf 1302559) (lf 1302559)) (lf 31339772813353) (lf 12175328513094859710530) (lf 62129453998121)) (node (node (lf 55528894308389) (lf 125355600674856) (lf 55528894308389) (lf 55528894308389)) (lf 104466155389082) (lf 132505178595533) (lf 139104396091621))) (node (node (node (lf 29139004497941) (lf 136904835801273) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 138552693194836) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751483038) (lf 15101288653)) (node (node (lf 101715094446217) (lf 3244301) (lf 101715094446217) (lf 101715094446217)) (lf 1080969475564880044) (lf 125908377247941) (lf 6510215200)) (node (node (lf 14966579355) (lf 3342667) (lf 14966579355) (lf 14966579355)) (lf 66524816023593) (lf 7315497035) (lf 1925227)) (node (node (lf 1026919682362613922) (lf 1474612) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 68723570810925) (lf 6107619411) (lf 62129856929839)))) (node (node (node (node (lf 1597603) (lf 62129856946281) (lf 1597603) (lf 1597603)) (node (lf 3837174991453258285064) (lf 105565599039546) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 139100905971869) (lf 51682885648454)) (node (node (lf 1237015) (lf 17249067231) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 1835104) (lf 3288719399) (lf 3288719399)) (lf 106115557171377) (lf 1135030265628426396)) (node (node (lf 120407060603027) (lf 3195163) (lf 120407060603027) (lf 120407060603027)) (lf 270246767524986900) (lf 1646665) (lf 1876069)) (node (node (lf 123708011454623) (lf 3187075) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184537) (lf 6375989323) (lf 130857655943338))) (node (node (node (lf 1679533) (lf 132507057660081) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 119859653066816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823350956063) (lf 119311441666201)) (node (node (lf 118208171548823) (lf 141304224751841) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 2080894) (lf 16040452263) (lf 16040452263)) (lf 6644359235) (lf 69825364418639)) (node (node (lf 4093878293) (lf 3260715) (lf 4093878293) (lf 4093878293)) (lf 279253966913847318) (lf 119311039013001) (lf 1062977070777794724)) (node (node (lf 6644097059) (lf 136349643374616) (lf 6644097059) (lf 6644097059)) (lf 279256166205636650) (lf 1712209) (lf 68726792429645))) (node (node (node (lf 5570224147) (lf 2039991) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 131954818023496) (lf 129204361715875) (lf 129204361715875)) (lf 140200686117047) (lf 1794139)) (node (node (lf 252219172996677640) (lf 3195139) (lf 252219172996677640) (lf 252219172996677640)) (lf 97318524526761) (lf 11953868503918762827842) (lf 140202699612319)) (node (node (lf 6375612447) (lf 3195205) (lf 6375612447) (lf 6375612447)) (lf 35737953558553) (lf 129206375243971) (lf 132506789388457)) (node (node (lf 95119098552483) (lf 136350717116456) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026781) (lf 123709085556937) (lf 139104396091565))) (node (node (node (lf 10182836931263069331474) (lf 8389492796) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315234853) (lf 125358687682646) (lf 7315234853) (lf 7315234853)) (lf 35738356260897) (lf 16980336853)) (node (node (lf 6789122479188201341064) (lf 3162383) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187619) (lf 1026937276964839618) (lf 123710025179345)) (node (node (lf 8191210140627843104918) (lf 3342673) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719541) (lf 14027432139) (lf 59930565173323)) (node (node (lf 30239724216359) (lf 138550545711156) (lf 30239724216359) (lf 30239724216359)) (lf 95509714816837451367415836) (lf 6107586579) (lf 69826438324271)))) (node (node (node (node (lf 145138219417609) (lf 508967238280806448) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104447402149) (lf 119859250413626) (lf 128104447402149) (lf 128104447402149)) (lf 9298023808194401632412) (lf 14564384967)) (node (node (lf 47830836387863) (lf 17114718399) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 138553498501216) (lf 7449468971) (lf 7449468971)) (lf 141300197630113) (lf 69825498701915)) (node (node (lf 120409073901723) (lf 3211553) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447589) (lf 468418346611163204) (lf 57731139018789)) (node (node (lf 123708011454617) (lf 100065759117336) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405433594008) (lf 7449862223) (lf 62129722712141))) (node (node (node (lf 647215) (lf 9445818464107210014928) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 128655746220096) (lf 58827026571307) (lf 58827026571307)) (lf 69823216705583) (lf 136903762026697)) (node (node (lf 819742003801809042) (lf 141304224555201) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 35737416622125) (lf 139653681234026) (lf 35737416622125) (lf 35737416622125)) (lf 13624729795) (lf 123710025195727)) (node (node (lf 12684861595) (lf 3244337) (lf 12684861595) (lf 12684861595)) (lf 12416639127) (lf 8560262138234951729288) (lf 66528037642341)) (node (node (lf 11476983971) (lf 100066832859176) (lf 11476983971) (lf 11476983971)) (lf 105016045559979) (lf 53331750395977) (lf 139104396091627))) (node (node (node (lf 10403094675) (lf 139654621479094) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 117661971955796) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 105015911309471) (lf 51683154018330)) (node (node (lf 119307280507029) (lf 3293443) (lf 119307280507029) (lf 119307280507029)) (lf 132503030849705) (lf 117111478853827) (lf 9371954918371161129118)) (node (node (lf 6375596055) (lf 3162439) (lf 6375596055) (lf 6375596055)) (lf 66524279136281) (lf 129207314800843) (lf 136905372803273)) (node (node (lf 125905692565667) (lf 102266661453876) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860085) (lf 1008921229322191048) (lf 9298240007368016167084))) (node (node (node (lf 99516071190675) (lf 141304224653501) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 136353804124246) (lf 11611234469) (lf 11611234469)) (lf 292768064666533920) (lf 15101239501)) (node (node (lf 7969822190145161576584) (lf 3293455) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405331) (lf 47834058006599) (lf 17248821465)) (node (node (lf 53330676293663) (lf 3318163) (lf 53330676293663) (lf 53330676293663)) (lf 106115288719529) (lf 14027432133) (lf 495455339820105802)) (node (node (lf 96218610196643) (lf 109963377180726) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472891) (lf 5704925204) (lf 132507192090831)))) (node (node (node (node (lf 11275534473) (lf 132507192107185) (lf 11275534473) (lf 11275534473)) (node (lf 128105521160357) (lf 128655343566906) (lf 128105521160357) (lf 128105521160357)) (lf 35738356244535) (lf 14430036119)) (node (node (lf 47832447049751) (lf 141304359002361) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 131956697071716) (lf 11879702699) (lf 11879702699)) (lf 9445602264933595480224) (lf 53332690001951)) (node (node (lf 981886983952629915) (lf 3195173) (lf 981886983952629915) (lf 981886983952629915)) (lf 101167217803412) (lf 128106595147973) (lf 468429893160960036)) (node (node (lf 1008911880453062808) (lf 116558433779736) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 34638710399019) (lf 16040730831) (lf 59930565189677))) (node (node (node (lf 1695919) (lf 9445818464106941382832) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 139650862661696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96111964126363120197550110) (lf 123709622395033)) (node (node (lf 963870386419851410) (lf 141303419248833) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737416605737) (lf 138555109113976) (lf 35737416605737) (lf 35737416605737)) (lf 55530236715075) (lf 140202833862871)) (node (node (lf 1319069) (lf 3309881) (lf 1319069) (lf 1319069)) (lf 12282290327) (lf 58829979623499) (lf 66527500738601)) (node (node (lf 55528088969251) (lf 116559507521576) (lf 55528088969251) (lf 55528088969251)) (lf 104466222637226) (lf 12396644407632502292552) (lf 130307900350669))) (node (node (node (lf 29138736029715) (lf 16712016089) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 1736788) (lf 3288703019) (lf 3288703019)) (lf 140200551833775) (lf 14967070875)) (node (node (lf 101715094462601) (lf 3211529) (lf 101715094462601) (lf 101715094462601)) (lf 132504104607917) (lf 125908377182403) (lf 6510329936)) (node (node (lf 12819112095) (lf 3162443) (lf 12819112095) (lf 12819112095)) (lf 31339638497305) (lf 1053962173398221003) (lf 1117024664621449416)) (node (node (lf 125906229469349) (lf 117659824472116) (lf 125906229469349) (lf 125906229469349)) (lf 35738221977629) (lf 5839167571) (lf 9298240007367613317292))) (node (node (node (lf 99516339658901) (lf 2089087) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685025453) (lf 125358956118106) (lf 12685025453) (lf 12685025453)) (lf 106115691421873) (lf 16980385949)) (node (node (lf 50029859659795) (lf 3227925) (lf 50029859659795) (lf 50029859659795)) (lf 1482805) (lf 113812943986883) (lf 123709622460577)) (node (node (lf 53330676293657) (lf 3342691) (lf 53330676293657) (lf 53330676293657)) (lf 106115288703145) (lf 15906480325) (lf 495454789460115498)) (node (node (lf 95668787273890) (lf 123157516910646) (lf 95668787273890) (lf 95668787273890)) (lf 139100906021037) (lf 14564368581) (lf 140203773485263))))) (node (node (node (node (node (lf 141841429446674) (lf 1144046262788145326) (lf 141841429446674) (lf 141841429446674)) (node (lf 31338833158153) (lf 136351656640566) (lf 31338833158153) (lf 31338833158153)) (lf 139101174472877) (lf 1761367)) (node (node (lf 954848893111279762) (lf 69826371108926) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8707709976289488486564) (lf 138553095848026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115691323553) (lf 1135030266031145116)) (node (node (lf 10404369013426501156891) (lf 3227927) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 31339638464533) (lf 117661167575234) (lf 7181459523)) (node (node (lf 123705863954589) (lf 3309935) (lf 123705863954589) (lf 123705863954589)) (lf 136901614280857) (lf 6376005711) (lf 130857723322538))) (node (node (node (lf 147339658756124) (lf 132507057856721) (lf 147339658756124) (lf 147339658756124)) (node (lf 6789194545579406164104) (lf 109964048269376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356211743) (lf 123709622509769)) (node (node (lf 100615582834835) (lf 141304358904001) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 1966192) (lf 12819226795) (lf 12819226795)) (lf 5570601027) (lf 52232909938719)) (node (node (lf 4093878299) (lf 3309863) (lf 4093878299) (lf 4093878299)) (lf 279253966913945638) (lf 114912455598217) (lf 130307497435301)) (node (node (lf 6644080675) (lf 1245208) (lf 6644080675) (lf 6644080675)) (lf 34638576050203) (lf 16040714439) (lf 62129722662957))) (node (node (node (lf 3422724115) (lf 6577340466) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 125357748158536) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117051) (lf 9150593986187843240088)) (node (node (lf 252219172996694036) (lf 9482761497348356702400) (lf 252219172996694036) (lf 252219172996694036)) (lf 11216124826914795126824) (lf 55530505183301) (lf 140202699612375)) (node (node (lf 2214846491) (lf 3277119) (lf 2214846491) (lf 2214846491)) (lf 31339772813337) (lf 113813212455107) (lf 66527500509225)) (node (node (lf 55528894341157) (lf 1376296) (lf 55528894341157) (lf 55528894341157)) (lf 1548349) (lf 123709085573321) (lf 132507057823949))) (node (node (node (lf 46731190542357) (lf 1153058409375531192) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094042157) (lf 139652204838996) (lf 4094042157) (lf 4094042157)) (lf 9371810785588483047582) (lf 16980386011)) (node (node (lf 119309428007061) (lf 3260685) (lf 119309428007061) (lf 119309428007061)) (lf 1080969475564880040) (lf 954875284611965122) (lf 15101321425)) (node (node (lf 12819095703) (lf 3178833) (lf 12819095703) (lf 12819095703)) (lf 66524816023577) (lf 5436448837) (lf 61030211084387)) (node (node (lf 1026919682631049378) (lf 128654940913716) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 68723570810909) (lf 5839151171) (lf 69826572574799)))) (node (node (node (node (lf 13020446866) (lf 62129856946257) (lf 13020446866) (lf 13020446866)) (node (lf 3837174995301750325256) (lf 109963645616186) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 7084401006900703232156) (lf 51682885648406)) (node (node (lf 30238247673875) (lf 17249067199) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 128657893703776) (lf 4228259887) (lf 4228259887)) (lf 106115557105825) (lf 1826911)) (node (node (lf 120409073885339) (lf 3244315) (lf 120409073885339) (lf 120409073885339)) (lf 252230719546621972) (lf 44535120453701) (lf 59930162520133)) (node (node (lf 106113677893785) (lf 3219847) (lf 106113677893785) (lf 106113677893785)) (lf 136901614182553) (lf 7449731147) (lf 1941613))) (node (node (node (lf 13691617436) (lf 141303419314385) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 34638576148527) (lf 123709622493385)) (node (node (lf 118209782161559) (lf 141304224751809) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040583343) (lf 131957099724906) (lf 16040583343) (lf 16040583343)) (lf 6644392003) (lf 69825364418591)) (node (node (lf 270233571774644244) (lf 3309867) (lf 270233571774644244) (lf 270233571774644244)) (lf 105015777091735) (lf 8560262142083443769540) (lf 127558718357668)) (node (node (lf 3615787041520735256611) (lf 138548666662936) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 279256166205636634) (lf 53331750412365) (lf 68726792429613))) (node (node (node (lf 3422773267) (lf 2089175) (lf 3422773267) (lf 3422773267)) (node (lf 129205167055019) (lf 136352864600136) (lf 129205167055019) (lf 129205167055019)) (lf 140200686117039) (lf 52232909905947)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (lf 106114751783085) (lf 11953940561512800755778) (lf 9371954918371161194702)) (node (node (lf 2080595991) (lf 3227973) (lf 2080595991) (lf 2080595991)) (lf 66524816023607) (lf 129207314784459) (lf 136904835899593)) (node (node (lf 99517145063587) (lf 138549740404776) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311931) (lf 132505178579145) (lf 139104127590605))) (node (node (node (lf 10182981046451145187346) (lf 1024060) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315365933) (lf 1753174) (lf 7315365933) (lf 7315365933)) (lf 35738356162593) (lf 14698586269)) (node (node (lf 7969714099905612644488) (lf 3211535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 1026937276964864197) (lf 123710025113761)) (node (node (lf 1318945) (lf 3211615) (lf 1318945) (lf 1318945)) (lf 101717107974313) (lf 13758980293) (lf 61030076801099)) (node (node (lf 30239724199971) (lf 139650057355316) (lf 30239724199971) (lf 30239724199971)) (lf 106115557187765) (lf 1744981) (lf 13503521126143666798638)))) (node (node (node (node (lf 145140366901257) (lf 508967238012370992) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168335497) (lf 123157785346106) (lf 101716168335497) (lf 101716168335497)) (lf 9298010295745849426076) (lf 14564384919)) (node (node (lf 47832447000599) (lf 17114587327) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 7121298999747529801888) (lf 53332690034719)) (node (node (lf 120409073868947) (lf 3277089) (lf 120409073868947) (lf 120409073868947)) (lf 101716973625493) (lf 468414498119122952) (lf 59930162274341)) (node (node (lf 864779649745649816) (lf 102264782405656) (lf 864779649745649816) (lf 864779649745649816)) (lf 9150418326558640242840) (lf 14027448523) (lf 62129722712109))) (node (node (node (lf 148439304618014) (lf 9445818464107210014896) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831877675) (lf 131954281152576) (lf 58827831877675) (lf 58827831877675)) (lf 69823216705567) (lf 119311307448473)) (node (node (lf 963857191877664914) (lf 141303956250849) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 35737416622121) (lf 136355548954736) (lf 35737416622121) (lf 35737416622121)) (lf 111063963566275) (lf 140202833862875)) (node (node (lf 1286299) (lf 3309873) (lf 1286299) (lf 1286299)) (lf 105015642742935) (lf 8560262142083443769480) (lf 62129454227529)) (node (node (lf 93469629776035) (lf 102265856147496) (lf 93469629776035) (lf 93469629776035)) (lf 105016045559963) (lf 62127843418185) (lf 132507057873101))) (node (node (node (lf 10403111059) (lf 2039929) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 119860995244116) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 140200551866551) (lf 50033282596890)) (node (node (lf 88520954929289) (lf 3326211) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607919) (lf 125907571876035) (lf 9371954918370892693662)) (node (node (lf 6375858207) (lf 3211591) (lf 6375858207) (lf 6375858207)) (lf 35737953542185) (lf 129207314768067) (lf 136905372803241)) (node (node (lf 125906229436579) (lf 105565196386356) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860077) (lf 1080978823360118984) (lf 8855504637150434525356))) (node (node (node (lf 117108257235091) (lf 17249050813) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 138552827412566) (lf 12684992683) (lf 12684992683)) (lf 292768064398032928) (lf 16980386005)) (node (node (lf 7969822190145161560200) (lf 3326223) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840803) (lf 47834057990211) (lf 15101272225)) (node (node (lf 35736342732825) (lf 3342687) (lf 35736342732825) (lf 35736342732825)) (lf 106115288719513) (lf 1712333) (lf 495455339820105770)) (node (node (lf 100616656707747) (lf 116560447045686) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665325) (lf 46734747664404) (lf 132507192090799)))) (node (node (node (node (lf 13423018121) (lf 141303419363561) (lf 13423018121) (lf 13423018121)) (node (lf 128104447385737) (lf 131953878499386) (lf 128104447385737) (lf 128104447385737)) (lf 35738356244527) (lf 999917878962077846)) (node (node (lf 10256632915856673923090) (lf 141304359002353) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11879702695) (lf 136354743648356) (lf 11879702695) (lf 11879702695)) (lf 9445602264933327044768) (lf 69825498701903)) (node (node (lf 981886983818403986) (lf 3227941) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366241058964) (lf 110514274869385) (lf 486444291670442020)) (node (node (lf 1335331) (lf 117657945423896) (lf 1335331) (lf 1335331)) (lf 34638710399003) (lf 13893198023) (lf 68726792478797))) (node (node (node (lf 13825851550) (lf 9445818463007429755056) (lf 13825851550) (lf 13825851550)) (node (lf 96218878664867) (lf 116561655005256) (lf 96218878664867) (lf 96218878664867)) (lf 96114251527134608856825886) (lf 136904298930329)) (node (node (lf 1253401) (lf 9482770506747171700960) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 139654620758136) (lf 62125695672361) (lf 62125695672361)) (lf 46734412128323) (lf 123710025162911)) (node (node (lf 12684861589) (lf 3178813) (lf 12684861589) (lf 12684861589)) (lf 855785096552431766) (lf 58829979639883) (lf 57731139051561)) (node (node (lf 55528894275619) (lf 117659019165736) (lf 55528894275619) (lf 55528894275619)) (lf 104466222637210) (lf 12396716465226540220488) (lf 130307900350637))) (node (node (node (lf 46730922074131) (lf 16712016057) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 128657088397396) (lf 3020251173) (lf 3020251173)) (lf 7084410014100092207262) (lf 14698504347)) (node (node (lf 88520954912905) (lf 3227913) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607913) (lf 117111747322053) (lf 6510329888)) (node (node (lf 14966595743) (lf 3195211) (lf 14966595743) (lf 14966595743)) (lf 66524279119913) (lf 1679437) (lf 1117024664621449384)) (node (node (lf 125906229502117) (lf 119858847760436) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311925) (lf 6107603027) (lf 1957999))) (node (node (node (lf 117108525703317) (lf 69826438225983) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906250925) (lf 1785946) (lf 15906250925) (lf 15906250925)) (lf 106115691421857) (lf 16980287693)) (node (node (lf 50031738740763) (lf 3277077) (lf 50031738740763) (lf 50031738740763)) (lf 31339638579221) (lf 118210990497987) (lf 9445746397715736690848)) (node (node (lf 10625612834976808796184) (lf 3342701) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115288703129) (lf 1941709) (lf 131407546245323)) (node (node (lf 100066833784994) (lf 125356540198966) (lf 100066833784994) (lf 100066833784994)) (lf 139100906021021) (lf 14564368533) (lf 140203773485231))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174c41e4ccd83ba25da665c4e10e5133261e283bd026a2bfa5bec78f0f0d1f563e48b7c8fa71f4c01687d492ab26344aa4c338e7230ca663c2f108660eba662cae311061f5e21189f288c700ac01487d688c3118c01c84609987025c3094cc190de32fe09586de997b10ec65dc6af110932e64e18a91152e285c161842308e532de1548254996b1a0433f802e996719ec33e802e996316143064caf863a0c6409f8086995b28741e78a34995715e42ea4ca985e2329e20e8326994b07443954ca385aa1fec41e4ca19422283c50a8c9f8bbe2c2264ec2eb05d227c264dc701154923b64c688ec993312cc2ad4981931a260264bc037013e23cc4c28908992b0bac1854c9389921452648c2c31031323e34d8c44991b07145974c8b811a2fb25f1cbe3110532261c48496990f106c4414c8582fa1b92641c013041932063ef888298ff1794348860c98fb1a546224c7b8d4a30b263cc85910f531de45086fe98eb1a446224c738e962dda638c695110131be211888298db1d2c41f4c6b8e021c6a478c8f1006d2b6e00381ed15b531a63e28c1a98cf1f7c41d4c658bca1a443074c1d8016045c60e4c638bca30d2630c78f0e55317e1ea886e9127196c449878498bb023402c4c5b9872127262cc7a310d5315e04080f698ab1e3c4354c5385d20c2a626c05b1899314603d831e88db11b436f4c4f872602041cc4c4d89721812624cc491075312e0e2871c98931f7c4404b37966e00da623c069061d31162dd86dc988707141854c418836221261fc37701e930f61e483ae987705f436f4c39878e21ba61bc5dd0c1d30d604b860e98670b0c4094c318fbe20e2617c5dd0be530b63f0888098571c043c8871a985313242fb4c278e762caa612c4b90bed308e2ee85f4984305cc3714c1f8bba211a60ec55b0cc1306e44f887a98331a6c4404b7f89922dfa60bc2f1065130562dd88189827020418f4c11898e1c62607c5e71191303604b8c0b883a0ca2604c2f9108d301e3cc886a980b016c2fd4c038bc2178c5774c018e021e6c265871897ff1e644364bfd85e2211a5fdc429064d2fe638087910e6a1c625fbc007124623364c788cc97eb05ec57ccaf9006d2fce278861097e309ac132847897df16ec4084bed85d20ca2032c06506192d4e0348b5297d70d6c17583c90615238647080268e2b1c542fb4be98f2621aa5f3c5dd17cb01a42fa48cb8e762f72464c8cb11912f8e20d83c709392f861ef886e97bf01a41864bdd89921c625edc0370fde23d44ba898692bb26344ae4413896615bc2764411882600a42084bd991662f5c33f8b4097af21ec5eac68116d10c46187831106820f1c2504b738ba22dca5a0c40916812f4e2bc85750e512f4633d8b4b10f619f45a04bcf8ae215625e6c57f005e19f43ed4bcb8af6139a5e4c57b09d92f1e5df8bc58fa22c0a5e1cbbf17831f345814bbf90f6101c5814bbd86ba004c0664bbb94921cfc4e34bb982b6059c24e4b038ce62c0a5dbc7f90b9220f25dac389032a03d25d9c63d0dfd2ec6202831a975f04f45b44bad85be12625d5c2ad045d2ea641f8ba7854620d25d2c1f504592e8e3c7872897431a4436f4b9f88662d825cec281005d2e6e214888297331a6c5cbc42911092e5601b843d11e626144a34b9383ba1d343954b918f9a102c43d4b8f83ba1d343d9872a96d7161c5b54b8d8c060c7a5c5c37d16892e26169849692ef0fbc18c48f792ee236601b88d911ed2e1e2dd86e2970b179434886529707045c3304b81896214125bfc5bb0a352df63e3802e96f71cc45bcc78f10d92dde271872896eb1f2c41f4b738f8e20fa5b8c7c510f52dbe22083be96d31f2c5b44b6d855600fa5b5c58911012da63e6802e921726344854b6782d6119a5b2c8850b2a220a5b1c037020a23bc486c98f12192d8634d888496bf18342c9888096bb1f9c4404b5b85be127a5acc3fb077d2d5e3fc85cb10752d56272802e96a717742fb4b51879e21ba5a7c6c50aaa19825a6c3f5077d2d2e3e8802e9693111c5724b478d2a22125a2c2df09412d0e1be83189683101c0174b3f86fa07741144b3d9316249259dc74b09c614e259cc7bb10f52cde47889599316256235ec8a90c4e1af437f4b3591462cce202887a925b24444c2892c96630bac1ea830a965f0ba41a2830e965b15ec0174b2b89921c72594c401005d2c9e2ef8846964b12942b18543099e2c8e4ae898d12952c86397872b0afa1f240174b1f84a21e3258ec7010f221dda58dc79915c115ce2b98279005d2c6612083c0962f268c03489e0962b2b6c0034b1387761982588c05b0be92c3e0dc8730961b050c1df4b0b812e0ca2584c4c90be52c1e2bf8784960b222c43d4aed800e071c5764b038ce200ba580c45907892bfe3c3878d050a15cc0174afd855606da57dc7ff0f0d2be64778af7804e233e46788e295eb232c03188c99192001a579c5570f152bc60358aef800e2bb601388c9131a2382575c7350e352ba6476898d12cd2b9e13c83bc8f831f0c3e0802e95cb0fbc1df4ae38866220a570c3df10d92b7e2648a4495bb13f42a884b695b700dc466898f11dd2b66477803695af12cc3c24ad586f603d2569c1cf06392b460408604959f0d6c4f94acd93e62b2e1b289b495930d0418c8ac7958a27cc1ad89d2958b0d241a789d695872aa454c8735154d) (q (ReplayFast.packedGroup 6 0x3ec7054e0d95561c046db8e0d1c1f2ad46ff8a3c9c1b21342198d871bfe280a705c39f02fe0d7464a4e0980921962703c4351102164c59b84f89c0b2a544e189e11b6e0bac701ca2f1bfe2a3c700c701108d37fe340867f1bfb1f046fdcb4110f537d63298df50ca137e6536869114f937961758de49bef270454281c506be37426e9c4cf000e254a287c4ad0b0a17cc2878567129537161758846994337144248db31ba6284450c89d5142a284c2ef8ca10be6308c32986510a1a130c03580631beb18343078ded029e211c08182ed1be723444874df18292012409181029bdf130c27c4dd39b66374c4ed89e313be27742ef85f30ca6194426484c3020218346f6884705ee37626f6c7051bb137ae42689d29ba736cc6e98a67109a35ec4fb4dd385d636cc6e98a8b14da29f46f2c5e5108e17cc32884a90ac618346f28de98b16252e267894b12ab255427c4de7886a108c6e04de58c1a378e28786dc9bc310d464b4ddb920e23c26e9cdd31b66376c5374ddf82fe377646b89169bb7177c17588470be6308c32887030e0a1324031860d1bb3162c27c800712b5374e4e08a691bb20d146e94dd98bba375e0e28dd09bab35ec6e9c84d13f537461758847061e3254381870500d6018c1e888c911c2373e26585f29b8b2aa450d8a5d13ca29fc53785df1532271c175835f038a17cc26584c3108e308c185870500d6018c6e24dcd8d22284a6e5c9df0d2227726e4ca5914ae1a4452a4dc78d222a326e2c3d115dd370e489817e9b83177c36e86df16d6239c48b817f0246194a6dfc3c7192936f642385f50ca6194438187050dba01142c18b149b7736ec1b2835b136536ee4dc835f13ad36e66dc835306be274a6dcc9b3069226d26dbc3c9130936ce6d98db514f61a945354db58d2a1a6c5344db3952e29e43488a889b630bc41934daf84861e226d6c59b0b4a14da6d5c41d079e11ca6d4c2511991369e5498ab7135a1b7c36e81791b4b05cc6d1c5b90b662be26d0c08308060c6a6cfcd9f136a0da44ca4d9f86aa0d4c4c84d9d94061e644ff4d9b86d2004c1084d9982be06626cbc7d5005e13943984d9585520ab40db4d93940e28846bd8abe9b2334943c24d8f807a16843c6897904a536362d285a1096d362e0b480ba9b1328746bd8a029aff169428547d78fae35fa6c3c423086627ca3ebc8851af61f5a6c1cd83156a1e645514d859af628146168a029b072ad46be8aa29b03326c3cc87189aff28345cb89f09afb1c0438c4d6f9ade2abc3cc8a9c9af710cc4424d7994362804178843307591b4e2d4880700721b5a367c6d300761b3a6bbc81f104a1e126bac169017935ce39c8743153d35c66b889b5069a26426b8c363069626526b7c7930f462a6a6b6c9ff169a274a6b5c6891ad30504302498f8cd6263a6b3c2730f0d2636004898c9acb317c43587a313c5358e3c289790fb92f4639889638366258a5a6c1c51661263e32d866f12f200ba4c6c07b13170c7418d828103c526161758357188525f620e834b08e525ee2ab84b692f31e1413c878c92eb05f41b1847892c709d40f0495f916a2f424a4c4411699009e4a48026800f252400349019292240201bc975006d23564ba88d4928b25d44b1491992ea2462473c98511cd235e4c288d691a7261446948eb931623aa468c98b11a1247e4c5891e920f262c48348fd931623f246fc98b11bd1c2e4c7870a9273263c4af492b931e24aa48ec98f123923ee4c788fa925326344a24903931a24a247ac98d12051c2e4bc870a91e725f438548eb92f61c2a17dc93905f500de47a803691cf23cc01b402791d6009a472c8e5004d235e4738026800f235c00348d591aa001a469c8d3000d234646880069ac315fc0174bc391662f0a67ac38f19e933be13a8cee9abf22bc67b4d5d870225da666c37d199932662b78c989ab705f41ac84749ab3050c346802d0831355e5a38a589a9b22cc6a64d55803603d26a9c7e1110535462aa878a9a9f170c2984d4d87ea2ebc2504d4b8f6a21ea6a4c5550f09351e0c784a09a8b20dc2ce883e9a87006c29b4d418aaa16aa69fc347161534f621c88829a77006c07b4d3983b61caa699c2330eed23be098849a91c734343f5803711de263c4718d3310d534de3c288391a6b165c2b685d49a671e843cf80269a6309041584d2f89ae12da696c7bd0f0a15bc3944d2b826e0efa694c165077d349e2f28a54975f2ebc43d4d258f6e1ee40174d238cfa34863e0887a9a3f09241de48ed91da00da68ec27904a9346e2bd87309a331fcc3db854f0f09345e0b786e489a3146428d84a309a1345614d8299064d344e21d8d118d422212687c43915f134361f3886e91d3009c4ba88e89a171a94684c5e50c19341e42087189a0b1e4c4364d038dfa20fa680c8370af220f267fc19309392336466800692a325d44a848cf858a009c4678932929f262c4a74cfd851e0a341934cfb878e0ef2492c98b124a07c267cc969129b263c4a64cf787ea21ea67ac75b0c82219a679c79114bd33c602a8133011133be0d981e699db006c0764ceb836a0ef2674c0971339339e0ad80bc99cb09d41de4ae995d200da671c25107793386347888099bf135c3944cdd9096295266dc1590262066266cc18d022a05b266bc2331639335625c85ad0a61334e2a984b699a3179452b4ccf917a) (ReplayFast.packedGroup 6 0x3a3e3808a709d1b0bac64a830f078e01a4746849904fe2c0a746c38d06f22652745ce77038a2b8c73f8e89909a3312743c84d13e53a164258a6c9cff213473f4e83909628aa740c73917862a9a73fcbc713fd39f63c7867316061f045b487d1146a28dc5188701038a1ce438d4e779cee39ee34d884b137d39e612387869cef220472d8e719786272c3f08e709ceb05d423a4e7387a20bac0e3825f138a0eb45e38423137139c62b089c89cdf0bac1e98cdd80d60c324efc3a519ba277c5554e6d90a629da735c013041d39a63bb85650ef939963df87309c77004c28d49df9c7619b44ef8a629c1f1e942dc88109b7b1c043f68e0e8dc305fc37049df937a0d7c4ef86a10d3e2c0c6fe8a29080e2f1c43d8a5b0f1e1f0c0e2873d1b7937f61758423079237f272cc1c51929390e0e2872099bb0e9466e8ac11c7b38c434d884b14ed337666e8e3b8cda299a66ec66d19ba26f270ac29516c537f618683af08e6356c23a804502460adc03788fd11e133764ef869b19b937961bc84989b7b31ac52f49df93be296c5e38e2d1451277e0e28db714522f0c53087391856297c2b0c6710ce637f21d2cde50ac227bc4ed89e113da277c6de89e313b627844ef85df0d2a194c328888511020e943ef88471c761dbc4f34dbd8bbe1a54329888501fe10d41d28dbc8ac315845464ce18fbe33826f3c6ab0d52394c38488cd1bce2b626fbc5df0be6194c3288885110203fc2b1858f1c29379e21a8ca18fda220a2c1c7e115c515861758de5194215844e88ac114ce2a242ef884b157e0d7c4238be50bea17cc71a806b00c612a42c186930d2e375c5518de717d632541e38b39156a1c2446988c9122e23840bf85670dc9379e25c81b903761cbc39888c911a21ccc3c787bb0f8a23844788ab51576159c3f288108b0712a432886dd0ac6160c470895d11921c242a2456185d6379465089c71cb2379c34a86a10d3e295c5438df714fa399456c88f111da244c4988561108e38d45f285f30bea12a4035806315ee23442b381a70dca2fac0bf4e3586be290e1758e3c8ac3237c52b835f05d621042f085e311a206ec5f5830f192a01ac03483d102fe2bdc37285ad0b6a15842dc8a43002e2a0c164874b041238d472181a915021f7c3be4de794ba379c53f4df786be215c17581c50e7a37dc733c30f1cc721042f8871c9b8339846e04e599cb2398a732c43511061f7c3f68e3b1501398e1cd884b10a6364a730c5df17c9397e2f085e3119139762f688d09cb738b44dc4e598d2a212c5424e578e8e291a72ac85313fd313638e8c4d061d37965468de5155a1a5453f4e538e0e17ac4234e5182fe1b926f2cde51559393e1e4830c9c9b05ec36f4e4b85ba16b441d4de5994237946bd8853141139262da86dc9c8f05bc24e4de59c5a3792722c72f0e520a0c0f04e438f8a20d26f2ca3317b23792720c2c308e538f61e88e2383820c2a6f5c211041e06840f94975858625d25e7ccb50fa221ec14082770e621e1c3c584dd0b462f3a6f2c8850846388c6168aa6994332846f5870d1b6638f454b8a7914ce2a246f289ee9c7b36cc71e8a5514d227745358de78bbe17d4329888500d203fc6f34e3d9b66279453f8a8d110a10dc21a84231c7938fe3f08a4b188a2aba71ec5e514ba2f946e04e3b8f761e1443d85711c6538e6267806d1202254a71bc84d140538d63dd887b0e5215ec719c1430d0938c64268d7b141138be2d88af89c5b108c4424e2b85860d5c2394e29871a219a713c8fd121d389621983289c4728cc6ff8aa49c2f1d243954deb99421c346d98deb150e2a544f68a77139e2b042f282eb11d6211a6f5cdeb13de27844ef89dd1c2e37fc4f38bd913d238863f08c709bd737ac5564e03988a294a6f5ca6f138e36cc6f58e029c3f137425b4e198f2e2bda6f5c70d14fe22142118435086e220442088eb145e37fc54787070e121dbc3f5865911e2040446848eb910a108c21a843711022104306860f095a164c70588f1037637ac4754e0385d6211c6eac5e514fd32866d9839b1942375455089e31546380c53e4e098572205a701ca6d0bca0bac54589c5108e183430788851102164c2568153086a108c4788a311c1637fc0dd8a9b1bd723443b78e089bab0e6c6508db31baa37ac5438a9513da29dc4e78ac10bca380a6f5cdb31bd629d453c89bf13ba0d7c39e81c51b6e0bac5158dff061622144408a7107a60f4421b84350e021fac707c71b15b21e6c57b4deb9b6637ac4f789e113be179470c8c71108e0bdc17c860d0c1e22142c98153086a0e944788659095623426f5cdb305d637ac7078a8913822a140e28db706be1cf45168dff15021c6c185888511021fac3cd879d07a6387621b8e15886a2be2707c2eb1c1b17944234deb9bd636cc3808e0f1c1a27045408dff1b6e28b2707ce0f13a138363808e0d139237fc70a89b89c0707146db8e029c3737fc5584e0d9b6e07144208e03910a1834705860e9bd70bac4e18a7b1b6e17947014dd59b66375453c8d7b109a27e26eacdeb1baa2a22702c8d311fd37ae2f28e051c1a27bc5b084331bd5386638089e71bfe385e4eb8e1588462d82709c10115dd38364e38e0d1c262d845604e1385d61794423870116c2383e6db8e0e9c1b0bac2f28e0d108d384647e88e49c17054c21a88810b26239c48b86530dbe))) (q (ReplayFast.packedGroup 6 0x1f840e2870a8dc319345548edd0dc208261af8dd104111b861af869f0d4210cc21a84231b0e282445988ed0dc2281448985b91ca1277e175812f13be3a244428437086a108c75289cf139a26f44dc836100d222cc4e58e6f061a1b741e88da29d4b22142118435086e369e1ae8da714ca298c5148e35116629840328eb09b4f0d744428423086a10dc7528abd147222cc52180bf1b4d3b860dd830e9d4b39fc76f4e898c9a0bac350869f1d4a273c4e689bd06c201a42fd8e6f061a0c3c25c83c907a206e44dc88b313963b8444187e11d1227244e28ee38f761cc2770c69f0d4210d443f8ed911da368c57b89310ad60b1440a4ea58d363a945b1406585d60f4c0324ea58c9a3a9474a4e7d9b7e28e44598ab70fd21a8434f835d00d22b64175830f037639f274ac06906ba0bac74a830e9d4b1a8434f84351d4a3b7e034835d05d638d418781bb1d31277e4e389df1db729745548e87910a108c21a84371dba3a024efc69b13be2d8e4298a5493bf04bc76d869b1d0e1a7c35082eb13be0f241ab8473075e0adc3268e9316c5277e34d864d10a629d4104c35f13be082276dcedb0d363a1e7438edd86be39ba76dc69b1db600944298a7506be1b8276dc423086a1a6c34f86a110a629dc51588b311da29cc6d189131ca1098e1eb886d04c60eb2704c7e91c113b6621b843515b13b5e5b585930a3138961788e24825f04bc4f24ed5910a10d421b886f10d61b7473f83d70ad22be2769c17d08e9370e73f86df11da04a46e14ed189c61812767c13d01ed3b360a7804902093846708806e9d9710cc7624ec9808617a43074ec795ee39fc56c4ec5909a2802761c54f0ba93b06271872c8dc3108c21a84370dc13afe64a8a431d7b06ec5774ebb8bd2012430746e194862bdc56c869f122a2b645b586e09d73052c36f4eb78ee208f2759c3451d6504be62f812e96bf1ab45af4eb58b261832759c84d109627e273fc69f1cfd04be09789e49d63368c36e4eaf8e02279a756cb6910f53aae4f387e113d13aa603380cc9d4f2f1443d406191da2b6473985f50be6132c26188e100c22332751ce730be53a664768ad91d3239cc2fa4e9980ce017c47084bf119932e6382870311990e9634d8c36825f0e940978a95197219b452c4cb993862a5c7518a2f08460d5c1e48e5915160e6c44188851d321f1465c4e998b2a0f2474c814d08e93a8e5e38a8b038a2f0c5df856115221e3c547873918d53a7654887e1151d04be0978aaa9cfb2f94739c5e10bc62332738c4b90e5d395647688f111a212fc4704e37836a094a6f0c4371bc1374674a8bea93bf290c73781bb1d2a39f421b843510fe3a02097c9df074a04bc5564dbf8792356a38fc5dd14f10e9e51e841d141504be6df871f1ba227346dc8dbb025e221434d8853137d04be21a8437178e271417586731ce22f0c5df89cb0f1e1f0439a89c90e02211c5fc871b163a204444085f1060a39cc1d386db025e368a6e8c71f1b7e0d141af83571472281c75288810ce62f0c5df8ab70f821f84558471f9b7e0bac3268e3708d63744751871f1cde0c3c0348e9d041210dc21984351d021a6c5e38e5514d93a06740817f0dbd0826175830f00d2018c5218e6f11062214350869f1d4e39dc4768ad911b6244c49888e1121a05fc08286e5076616d42dc81a9002e0b241044ea785220a5414c82090766082c0828747121e237c00b4ea58d363a1a38fcea30e3d3a7e264873f0be62104595471f85d61c7c1874dd785220a64105471f9d3e1c7c6eb4ea38c9a06ec0e08e6f1cfa3a5443f8437086a39fc73b4e95910a1a7c35088831cde06ec1758e949d33193474c4e959d263a542f085f31d4312a44234e9591a6234448888f1020a3a5274fcbc7153d37461758bc7138a3a7c1878dd10e3f21042f8871f0f1e2efa74fcbc7138a39cc0df8e711cf93a5614a83b29d1306fc73782eb1d263a541848e889d2b17d42fd8e5f09962382748c8ed11c2132c2fd4e7d9cde220444186a10d3e10d473bc8ed11e2238425f8e9311a138de6df864d1cee39f4350869f0d3638dc51c8a2b1d2a21fc74e8e911d313a7617581c50e7a399c6e84e999cde0bac43d83c7075e0eb47498e149d2b214c6624e938bc6018c2fa44bf8bc212fc2f94e379cee39f4350869f084638dc4414ddb865234546ed80a09c6f0f2421182eb0c9a38da744c3af1c2a0eb2743c85314e93a162f984b90e6139f61758885086e10d42118e6f0dbe3a040bf8e7d1d293a0648988ed1cff2dac36e4e7785d619344dc84230792220c44286a10d3e38de737830d075e0eb40318e149b7f39dc6df834506ae3a1c73b8345177e39fc0e2878f0ce63a0438d87010f8238da6dfce771d123a147498dbf0d362efc3398bc30f823a6c3f08e97909629c26f2c84d1b0936fe6df8bc310f2221420d867316061f0413f8de51b093a4e73b8e891d0a3a5c34d887f1b7e19cc74983c916d23a72749cb690f823a2a6dfcdbf10f53a160e28e851d262efa742c1c51d2e3a14748cbc50ce62da47484e85873621ec339840f146621fc34d887b04fa0f1c0e287df1d0a3a6474ece411d3524b6082892d04793a6e4258a729d331d2441b4e97873621343eb4e9590f60f1c5ef4e938ce62f1c5e18e918f823a3654e87e115353a2e51a87e1146d3a26745888315c6106c7448e8d177d) (q (ReplayFast.packedGroup 6 0x22f478c4e4b817e0d7c72c842305d60c34440805b0fbe19dc51d8aa1003a22f459d860514a219e433a84b90e8e004c28d87d51c9600ba7a1c2dd10752cee2e98b3a8e171794307860d0e16164c76c4f25832a126a1cfc881073e0f441e98435086e202c7928f431c3a23644c487ef0a7a19527a1c881073e163c32a4f418bca194a799c905122a028c0c180c69e4b3c947998a649e4b19dc3318a8684bf0eb40d1825f04793c8639a89c49dd3069c0e54c61837231823b5c3ad0ed6220a370cc5f0dc13ace08080fb00dd3a6e6bd8a048dc31b844e34e41857611ca718c35917bd379605083288dc31b847768de51c62390455c8ee91475390674d86671e423acc790884b1c8228aa790c6a51dd228b274dc66715061a9474d4e319c622aaa76fc51d096213a274bca4315b138c67188aa68e731ce47a14e31917621344af8edf1c622b8c3f088bb1e723a5a47bc8f70d613b7e4ff8f390e723d0c5014e318d4a38c43528ae30fc23ce47924e318cce27ea6f2c6e11bca3c84774884d1dbd37963708eed1c623d046f24f43838a30aa7a0c8bb1e713cfe6168aa48dc31b844e34f3d92ce16f279cc67d1e793cd63c888109e5b10d478a4b4b8f9e2d2a792c66715013c660ca83770935396e2628514948732e442346e19dda290c72d86e11572390451d46e19cb61b847924a439e320bac7768aa714862af433e895f153e199c542867714c6177c79e8e011561290e555835f05d61d0c7768f351e722a640e28f2d061e398c52188469e7b348479dc40719653ce64af8eec9e6f2f1c5344f3586be1d0c79a81c51cb20f1c33b867d1a4230ac52f4f359532257e33e895e94871c0c3828a429e67199c52b4f318ace3872797c211041a0a341644af5804e25b2521c2eb148639bc1878af511c13cb626587a51c853cae204895e9e531e4438c48f3800e23ca793c18d09393c9672d8f21146639062118e409e4338b451b4f1f898a17ca78dcb6b0b22146278cceed1e363c6446086e11cb70d7c1ab8a388dc33c7c72d86e11c8228ca370c4231b0e28e41af8e3513be108c36c86a50dc23c845164e418792390272dc2eb0cee297472d83c914653c8e3338a7e9e4319b45144f1f85d61b6455b8a3706be108c1e48f1f061a0ebc1d68b65110611d40948151052a23aa78fca3707920bac72d867714c13c7603485f68dc31a943568e6f1d261b8278dc885084628cc78cc8b515553c5e02e8cb89e2b1fa44414f139e163c4678688e11e1f1ea44354f0d87b221ba785c3d71e131eac4364f07897230ba782c7a110d90d8e1b18f0382fa11da776ceed13c93c06259856f09d13bfe46f88e49df3346c77c4efd8b7215ac4084efb8e12211a77cc7310e56207c3a58ad709cd3bde2ef85f29deb1c1c4234ef38e0e2342778c4f31c793bbe587830e9ddb04bc556417382e61b7a775c04301413a0e4a784cc91d723ac0c0412f825e2a3273dc72b0e621d3c2734e5b86ba2f7a71ec5e70c1904be62f812e8413214c502412f841238f473d8e3d025e08244e788af1cb538f6104812f1d0638f2773c5dd0c1913ee00984fa9d0722bc4558e829dcb12b427c4e839dca3b9c34d8e831dd3108c7154ee7910a108c5194ee5946e108c5b08e9a89f738ec28c84bb09f538ae1e48e2a9dbf35ec4f94edb89c61d2c758c7b30e513a9647e806e9d2b09dc3c34e89919a3b62104cc5f04113a1e3988e7d92c61e2a728c06b184538562dc86dc9c172ac43808a9e9bbb1b7c36e814902fe16e46ee4e07884636fa104c209151916de2db87951021370e0098bbd019601740514da781f6194a104caa9155608244e349c182fe23ae47389168e17024446685e7108e12b430642099b862214211820905d604bc3368da70e16270470a85e5108e23ac306860f038a382a385c35f1c6a1c2a6fec85313e937464298a009b8314ec3c24da786be22142118881025e38d40328dfd1c2a37046d3874700263b5c7248e1c9b8335ec44284231b82143470388531ba1385651688b31505381e442843705d61794423860d11d61c0c7034dfd86be019471a8885086a10dc7584de1826601540424dd1945622cc5394dc395561a546c982089b8327cc4598a049b4f289c4598a4c9383108c4e04d938cda29fa4e0c433138222cc51588531b0d277e4298a2a938328144298a7284130824546497385d60c341d783ad00c6054470a46e1886a10cc21b8ed91bc2395447888e715ee00144ac89730d62177430885f3098a13e2104c12f0dc208244428437086a108c4ef89c11b8226f24efc885084610d421b8da71db51c2e4428435086e22043f388e7122e108c17589df1b860f4c18642098d2a1a8434f89c1150e295c542870b1c6a3b7410484350846239c5168917116605fc5418da30dc9277e0bf8da30dc51b86097839b13be1b846bd8d93136a27dc7528e868dc30bac350869f0d361b844e689bd136a36e42198ae31d26376c6d88d1500d22f9456c830f034239ca370c69f0d42193417586e106ba37445328a6313ee38d42198ae31bfa28a403283291b623454459808f03d62b64530890d12561f84082823d07653746326870b157a281c2198e7d15c51c2e34f86a11dbe10d474a46e18d361a7c35082eb0dc2299453189f706be10cc5718dfd1452376c1948d15116600040018043009a2b64530830f108e) (ReplayFast.packedGroup 6 0x15fc0a1802e9cbb17ac72e505985ee211a82bc67d19662da482ac3fd10f5414e488810298231eb4608492987aa0f9421e892911c116c672486dd0dbe16c40958af8a0a322cc16f883ea09f220c5b2814d05222b62826c02712fe1ec2825c07b0106046a824c2e906860c9a823ca6f0652025c4d350458a522f2a821c2c115f138f62518e3ca083050c09b83c0a07f3d94611503d8d4a220281dc63701dd40e62b78558a06f09f4172503584b20a1a819c1410d0a180c2ff8530a0631f7c571502f84ea094a816c139093940ae09e8198a05304dc08d502783c60c62629c34918a539b62c38e6ca04b0504811c31b063e0e140f15021881a407e0a0831aa03b06a40f8501b8d5e10b44434aed8996130c57645918c2216443074f39916a3ce280cc1bf05da0c3a80bc375067d405604b80c68e7f01a439f50138c763eda808c75710cd40160b080b68e7f1cfc802500f87b6071c1894d178b5a345a806c2f90759402e1f1886ea0131aac4424fcd83fa0ab47e650078936125c41888be9fff17947ff5005838a2dc44218b2aa00712f4381871ca0031a447644fff8d4a183a7fec2bb1b453efe7df8ffb908a2f927fcc42d15f13fde35288849feb169c44d4ff38bba18427f8c5a90f0905360a5814d11093fbe1b9831c9fdb0dbc18e41ab835606841854feb85ea178c4234fe98b0a17027f3c6e50b0e16fa7f2c4bb15dd3f8e26488cb108217da7f0c3fb063d3f7e26185f29fbb16ec40b4e2387b6388a27bc4f717ef2fdc0f84fdb87b60c2c7ecc26508e53f5e03180509fab0f747e9c17b08e93f4631286049f9f093c1e24fcd854a1e1a7e5c2af08cd2c061278b009f9307b41934fc785d20d0c213809d06513af60e08ebc9f8b0f7466e4fc38d5a13d43064fc1910a2d9447b4fbf87be2f7a7dec2a907893eee2f2869118693ee634d8f5e9f6f22e43aa8866991b01a46464fb58fd623b27d9c8b310f53ec621d832902aa22127d7c7ad10d53eb602281029f570f947844fa98876024c1944fa78d2a22147d2c653083603e41df4fa387d6250646b8940975b22cc5d649098c7e242223dc31d08f60c7a7d0c4a50a853e7e34e8eb89f3b027430743e991ae25041f44f9b80320322765c0691d953e661fa83bc9f2f0fbc1de4f95886e34427c9c5df0be93e4623b812b08e53e3e2b38c2e9f1b3e2c23a812918453e2e0968c229f130aec68a88129f0f1ab45ae4f8587aa21b27c1c1f908920cfa7c0c1c707b60c2a7bfc4391a2a220a7bec24f0f0d3dee387886a9ef3211c7bbc7130bed1c3e423870f0be53dd618787170bf53dce39e81c50e3505960b5816507813dc672f891b03913dbe381870511913db601d850492fb0b0c4be4f6b81ee03cc0ad819a9ed31ed43c24f678bba2c227b2ce93038e06fc7b1c06b1ec3132c2618aee9ebf177461a4f5d82be066a6b0c2831ac13d6e3d783e110e131ae0e38c6a9eb31efc3de802e9eaf020418d4f55805600a43ed4f538eaa14e27a8c40b081a00ba596c87b081610345964b9d90f61cac0a18b9c9e9f12c42854cc38d32330a7a6c3bf078a09dc20c4f4b877e09dc1e24f49877e0f0c1538d1c9e8f07743954f4585861d0c40b4f3b8e363cce421830a9e63158c2664f2b83ba1efc3de8319063a04fc0174aed837e2bb278cc3e51dbb1ebc4364ed78e0a0bb44234ecb87aa0c32756c37f12ed02d60b080b49d131644736c15715b139661948297065513ce2f384f30c21392e02e82ef061937de302814316a9379e6d08b289b87006c29a4909832a03da28cc35f1cb10e7e62f8ecb084610cc370880b05d63bb41cf8909078e370c5048a3b157a0d7c185830d0376016c28c8a6517be018c4d7863d0c5606541bb802114a229dc07685dd011a30dc30886ad09e63a2228cce3506be18cc4d780650a31312635488809213108c21984370836202c17586d912122af47a2835f1c6a019428c8c4914c914662118435086610dc317862114a229dc3a380130a3213d44788037167a24dc1648dea8a33146428b8b6b1e612426211843308360bac6f38a390cee24245314de79cda108c71a8edd05d622c420d86f70cce19f47498e4b145a177c6fb8d21108e379c51a4e4b9162392a736c8b1084639b45eb8a289cdb22c420d86f71c97127416e8cb2882f1a94536439f884610cc20d86e105d63bb41cf8417157a28e479d8909940e22c478c89ad00d20d744848a9f16e307141874417884610cc20d82eb07360d7c5b883c717be370c5048a3b135e22f40ca8377093e09f40a184169b87108c33d8b4114652dc61af84230866106c1758b711cb22f7c7a288b1121228c44ff8f1913492dc61af8423086610dc20d82eb0db20f4c5b88f45189301a418781bb00d23a4c5f385f51ce63cca5b8c8b10cfa3ab259dc2dd093924264588b708e17177c329439f88461b841cf8abd14c62f6451c439f9dda0e7c52e8677086628243318a870d4a39b21cfc35f0846106c3708eed073e39643858a651452296c3e28f2b116232cc16e849d0df63122385c4230866106c3708eed0736392c33b8a09147622f438589af032a0ddc24f827d0cf2105a385c35f1cb22a842118435086610dc17586d9017e007459d8a510e8e004c032830b11023b5c0dd88e70cc6242448b8a8703061c2c6e14e4b884610cc20d8e4b0cee3d165048a3b135e)))) (q (q (ReplayFast.packedGroup 6 0x396e7c78e5aa3af01f418d446d8d3621bc2368b60906320c441282869653100c59451d586ce3b4a8e9c3fd1a3d47461b7906697af2f5c4cc834f13292f5e1b3835513e51f2e5eb87cb239f21ec8e6c67f1ea1472e3a18810a39322bc6ff51c785860d8a8e1c1cf06311f2e3e58f50a3833cb48e091c3238b1f9c62451c3886e3c467858f10a3833cb4785888516ca1aac788c8ed1e2146fe3fc803ea37b093401f51bb88460eb28dcc1f70ec546de1e18163023546d61f983f1005d46ce1ff83fd005d46c644f91af97ae0ff465a4c4f8632313c18f50579162415a8d6c88316ca2f6a84dc26f21353f661358fd8a3570d2c17981eb17f546a608d802f02c60ff412283bca34f1fd43fb803ea34b2a6439e89c6a34709bc1f4502987860ef40b19028a3431ed43c4519f8cde19ac017518f8102463a84bc701212d467614081e6a3373d4443d919985060c7a8cbc6cb0d9a00fa8caccb50fb1464e0ee8f470e5e15f48335191957610a451b45d78dfe15dc2eb518f9eae0c746f3918d8502050c20a518b850a0a0c190518980fa0dfc18d51878d36177460c8d0d0dbe2f9473f8885029a0a6c4e051858dba393484951838f821e1a8c0c3fd160545fe09b91229a5305ac694517d8cea19e4017517b8f161e141548252a2f322543c25177854e094a8bac6710ce645ce7a88d20a2e322bc2b04d6189c61ca43978d691ac140461c588b9202145be2cf84b50ab145b6006855304a945ae2a791698cd200ba8b3c08d01660e944ee512382c2448a8b2c1b9050d458e09c8196a2c31e4c4f34c938e76324a8afc10f078545761248786a2b71d64886515986aa274a8abc3e1058211ca8aac1950dfd3eb600d864682a3195c32881511f59454e3ac883ea2a308cc143514f85a220ea8a6c4512221452e16e84a0a293059c02c50cba1960886110801ca28f0e3c69d5145814a003a8a1c837228309cc170513f8dde064c692883aa27b16945b6477f8aae153c0878117005e1dfc007513b910a2204328829b0b1e2f6a89cc7550ba618ec7db838d071600747a9853709622f2289bc7550c7614ba89ac9d505e2274a899c5710ab544c634886dca25f0d0c605512d943207144db4d6d9ada26d2895c16708bd44a633081370231449e014868ca24b287c3d18a18a247015c08c435994ba27945198359134d4486054808901ed447e2f081bf15e1447688c8661026e446e2bb868ca233165c2b685d8a22f104c33081370af61a3288ac50b222714d429b857509d94446227803ea21f006c118510d803608ba83ec2ad007d143e420850e92530f7c494439f85fa0e7a370c2050dc12f7e1b08bde9b0321f483e412f85fa04ba635c7651b01200e3ce8c6a900304cc0174687900200f440146838d0600ac3434df58bca37d2494c3e712510e7e102839e8dc321f4370507d85fa1b8277cc7b31df104be43e812e8a8f151c83e507385d63b2a711c70120e50d5e1ab8e229bb312ac6ec4ded895e37b26c7c5a91b1d366e3a38d9aa0bb1c0482e4f8386ea3e0a798c4a51e61442e4248aac9c6f0a9471b50bf8b3e42fa817c1b3205d02d602b80b4a21314d42cc8538a00b015c802510780ee0162882c72f097217ea7fdcffb188d3afe3838ebea20710cc6d85101878e43fe02d831aa1fb05f480a508f90d61e3c84750fb8012075c6574bf582ea2fd287cc4051f6543de43786df04de43d60a685b0a1e7017418750f192c60ef2877c69b18592d7634f8b5ca1db002c08c50eb80d20d1c18650e98102439e1c1831ca1cb1a4432850e383ba2d0a870c4292091437e45c8e28928306cc0f143ed92820fb286ec1b90bf6016c19050db84a21e1a86cc0090111305e20e8c16a1af0e0c31b80811a75341e68385f286570ba419550d58126032a4c4c70503421c6a3f8c9890fe130ae39a8c2a9dbb0f5c76e50d386fe3d5a868c69b1869433e1748d3ea19b002c04250cb9ea63d3c29b50c98ad21b92163c267058d3efe021830c86b30d647df50c78f321c045ff871b078e06e418c50c58f4e2382619c7e11865430e118822f0362079a860c695172d42fe25a8504a17b080c1134b0f8f1e2c3a62bc63318ad42ee44290b982a6183a85bc3e110da09a423c50b581ee03d40298088a0870aec82150b38e521cc410e8762a1631944435853b0f1e1e12857cf7b099d42b620d8c80a157216c18d50a98fd234f2784c3e11e113ad62ca8eb4a14f075c18f4ba389722e8a852c3cf10d9428e1f08472a143161c2ca8810a13f1f84637509d8fc22e6a84dc26908e5426608b83c2a12f1e6438d509591fa01b23b4c6510ed22202849caf50b7d417639b905c9dc30bb4770509188721fa444342fb91a60bea847cc2f211b12e4394508b81ee03d402980bca1132e8c435508780260322842c69b1875420e38e8843061d420629b8f4f0a7141fe28584b50f0941f63de84db0f0a169c25b507b888241e40998ae4a0f30db418d507785be20da83ac3fb077941ce3c88774a0e305045e5800b010d41be128878aa0cf0c7418c813f20cd41b618c906b87ee0fe40175069863a0c64395872f027e15f4833c285005d3cae3998f2b0e55262646c898895fb1a6c440860d0b2613e23bfc77f05062bf46644afb849e2bea832c24f077a0abc3c35063851e3c52830c3bf078a050c82fc277005d41763c88bdca0b7) (q (ReplayFast.packedGroup 6 0x28ec55e89ed135e0f248ea5327a64e285c5068997144227541ef91d4a64f21bc992c3d5079e275a991ce7922f249fc32f912b26394c864538f42a63f058c98ec059001d4c6e6dd8d7114714a6650c8b51146149764278d6f24ba05ac32d92eb10a611a292ecd6f0af63b7c92e852910a6187c0b39295a4fe11a292ec57b09de3c0433785fd261d35be92e868f1ade4a643369294a44b4a1c4359224a633119446191ef855e47ba98bcb2906354be62bd8f0125f213a298ac8b91e85497694c86630af63b7c33785fd1ade4c4c33684b90e66106c92e5313a61e214c30f8c9902ce4c4601e8468a61f187c89186609adf225c6b79309801612cc97b4d6fa5324bd48cf866d0af612e427485251ade4c0c399930926164c3664d92f3a50e4bca985c8a70ff23d0a984c85108bd4c1e9828a9f156231ac55e530590de2a5451d91d5135d4c0e01f92f58076058c794cc990cc135be94c8525233e19b425c82af054e0a84399888f109220ec64d875f1ade076414383c7250e21b479452998af612e420992a11792002c97892f50cce19840b588972532212c956c6d7007a21342345299912e05ac3478b03255a00fc23285a925324c0616e92a8a55b199c581873305420a9c95684611682495692a8286a55b05ac95652ff985e296a97acbc90826106c25c873325ea4a2c97d52fda50e21aa97dc41317924be600592f7a5e2198297ac00b25e2225c33052f390d63ca2978c13702c60462977d06b063d4bb612488950f0d4bae1578784a5d3136c198906ca5cf1a3c96952e5965231426f3c36d1bce0c62971caad13ca2a945558a1b05d60f543b58f84a59f49b42ee92cea5c327946c08a1aa5bf22148fbca2523ee2b0296ecac1156a2fa455d52db8bb616aa755ceab13dd4b662b784b309cd4b5e5118ac1139e1b844f651f7956a2aec8fb89eea5ab2ca418f52d3910a2ab2968ca131b022772967c79314e14b3655a879315754b2e9338a13186a265a61ec2eb18794b26077832f01ed4b1e1e48bdea58b00f422f52358d1e12e439986d7001e16a42cd84d9005e21647a19234a5871b1401f52c188ae1a3c20d84b925114afe259800ea52b106c25c9294a57b44b44ea52bb94124ae64f68a77219e26ba956c03d254d4a961e392a49adf488c95692251ade3e1295bc38306354ad629285750ba94ace2088286a56307941434c4b95462ad43808c4a959f2b3c503834314712b3e5628acea55f28a41a789f6a533106c94c52ad943a28645108bf9143d4aae1758c1ea55322cc41d52a790a61b5a93cc05524f14a966b7886ca547288c4f68a3b1b6e273a950c5250aea13ba94fc1b90e394a76015802d082913ae28e84b109d54a463929290a53728c41ef89e2a533221494252978d1e106c94ac73325114a4e1618a30a50f35bc9438aa0a5230aac947c24b036d4a3622c845b007d4a2e3479289910a360a943cab30f222ae2942cabf25072a8c55a8bf915754a065108a1117be265a93fc2af054e1e1a93ec8bd107549ee7768a22a4f304cc08c52778ea249d67768a1aa4e706dc4288200a4e31e4c409526f81e603d409c8088a3e72a3450d8a3323e62792936ca610bba29ca935cb2924d30db418c526794261774508526599361c7463589e7038a2722931c485090220ea930c71d1541497e3cc8f72a4bb495c6c1525b95562a646359259946a2f844f35257a4862212781ca35151e3c0c4d44d839b062b0292ac1b924a7326c38e8a989897312c4f7524da49a2aaa625c9d118962a8a928c2e1118620ea927c1b706722152926ca8d14ba2794925ca6f230f11b48c35235955648d45535245a48a49265538f3f1559491e5608a770d362a52922d243155948c69188a6ca4872a3434d8a6ea4832aec539869b152148fe8778aa49e532ae45598f291541326e64d8a98a47748ec53c523d85b21d8a913d22715722b0453b8ab321de2a52913d22724762d84546523b985e299a91cca750d362a4a91bc2d9050d48d679f8d82a4672acc6158aa0a4631a6c545522f86320c7c1c18086a45b1c0438e522b94b6297c5308bf914c548a653a8a6d14e62fe4538522794e62fa45385225a44a2af2911d22313d5489655c8ab317f22a82911c9e913ce2fe44f143ff87fe00ba583c54f160d4886017854f1b21487e3c387b71a4a4876835915ea4370aac233405782c2015c05e5219917a4552217c42f08622b6290bc1dd06fa0c8290ac449093d484e2648c01223f2cac74985fb223e17ca908c83b106a0a74139874d05c1483e61785f30bbe29a2906c4d30a66482e2b684b6a41300bc59491d6a40f15ec5944bb38ba62eca5d1c74d232514564088ba30a29481690180810af632d47a88e1383b20c8207dc0fb1c25480e0408fd0a403104c29951ff913e1f2a8fec115007d47ee4858102a3f30ddc19f51f787aa3412042c6051ad202128fac2d3044d47ce6df89a6a3e30f7c23a51ef854220ea754c1771d5147b641e883504fe0b8248fc91f11c947ae2ab917a9a6734cc1de51e9878e0c6a8f3c3cf145547961e68da29fd31d0c4e345178a2e3fa428d42e5845e08b413d82e4a3c732bc043802903c5320e1b48c82a3c309ec17151df83be419c39851dd8a02187a8edc57f115e476c24e813d15ce00ba8edc57f04fe34ac01751d98716126424d82d9027a00ba7dac7ed1f69) (ReplayFast.packedGroup 6 0x7c00780f1007e016423f8d4101f20a1c3ef823326d24dac50b8a2526db3064509536b85d60eca9b4d25713dd4d9e20d8eed142e28945b0936590a6284a895c7250af612e45e590450a3a1d4c3a5912b26c711a40b391f78c3e2152895c853267a49ac79488c523ed117e61f88991092117a44cc65b11321e1222fcc3f0972213c89586630cce214422f845126472aac956d33b263247565a88a2888bf49fc8ea845ea25730fc7f7832f24fe4ab427186030bfa19b48cf932310a24d8c89591d5a2f215548a6512b8836117c89591d502ba03bc11280f0a6c730fc93f841b0ec600843f987850f0e155413992b51076229c8ea8393225603ca991cc3f1fde4ab48cf8603065e138c2bd885126c61d8c9a19322a6c70cbc61f87250fe61e1c96fc277063d4ab64278c3f065e1c942bd8bcb0ea61d2c956927f0af64b7c22892950d1a4d8609b935b8cc24bde2aa803ea5bf106c25c9319142226f45308a291c56276a956c88f1e5247de8ba868c9fdf002c2ab92f6987f0cbc392857b097230fc0b58fef09ba4d6c96f87490ea2212c95686b50cd2199c01f802f054e0a8414391f7109a2ca423052ad82d64ab29acc8af178d4d5651f8a59188a29829a5ceed14494b7e9ad832f1fde137426b800d187e05ac392857b09724b7c9a58b030cce1b5c01e846504b22f1c5a08489050d4d2e005816b08364d643b1935526962ab4230846924ae0df459482a10dd21bac2505359801605ac3a69359269649d49afc6b50dd21b9c8f7803ea6b305ac230931108d21b5c15782a10dce49f29a5cf2926954b7e9ad832f187e05ac392857b25be2c0c4299358a6af22145298a97188a2aea96fcc3f0d664d6c197868f08364b7c1978fef09ba15ec61f86b30d1a1c947945319985e29ba7f7cc3f02d60cbc39293570cc6180c9ad931910961b5c93b8fef26214c669ad93570cda0cbc3318c3f02d61a3c392857b08364c6436b803d262211946f392dfa4ea1d3496f5319a6b64d5c331866d0c060cbc2718c3f0d1e1c942bd841b0d8a4ad498c876310a611849a192dea63305ac3a6931926bb11ec93a535b912e30fa9abcc3f02d60cbc392857b09722f2c73d87530e96225c9ab8b030cce4d6c9ac885326794d662308469178e2d042449358a6b73d4459688c524d612242349359854e0a1a9abc68f08364b7c9a4d30910aa0cc49a453098d663ca43464c3fa61230fa9aad33b26264d4e62f935193d22fa44f351f7a3ee4cec9688d81185e276a9a7c31f06320dc4043534d90de288c5328abd13da26bc1758bdea6974c0c043837126930c6461c931394ca30bc53b5303a67e0c7a794c1411e5130fe1978c3f2606198c2fe866f09c6106c9a493110a0a4c4a988c03b26214d264299336a6830cc418e5303987e21449818849233e19b4301832f09c6198c392857b0ec64d049a1934795564d164f28aa718be2fa450e53439652485a9a0d2f50836117c15382a1050e0f1c208831d07064c145545303865e30fc42892f50cda467c33786630e4a4c0c95a8833007a165c330811900120964143933f878e21bc5555303a33e4cfc227930b26054cfe97a845f055e0a84447883a9adf213c2834c3f865e1c942bd841b1796411473d852b0a3a14943a9874b1ade30fc333867326274c4c99b533d9dda4cee50892670be54cde92b8aac987f15ec61f8461266e0504346848325024ce659483188907120c24286fea66f118423d9281a5c22ab261fc57b25020504346802f22c649ac044808b00a6065461f516391821bfc0ae916308ca0aac15382a1050e104403a81b7001d4a06429857b083612e49138669005e4a0423d9328a66b28445338d8113b54ca6555932793ca4ace62f8a1aa503230437f815d032e119497c82a705424aca794c143063d35be2bd8e7b1ade2c0c333867310a24a5494092f508be49e401e8f28a52b228c5e35281a5ea106c0cd845f007a0a9c1508c99050e19841e38f5101f2448c4f280ef193a0ebc9404d6f909e4a543348d6f10a24c9a8aac8a922a94c9e97a92790cc2326401e845f11521bfc0ca848308fe0c640454d6f8af6213c94a8669005e214497a84b915564c9c22f88a90dfe120c23f83211ade21ba993c2a705424bee61c8286a5f30dc418e52958af612e434690858282050c555886f063e35be5378c2f13ca0f54508432f9ade42140b5865b25d60cbc56b925d8b5200fa197cd6f210a196c975816b252a467c99686030cc6197492e857b09d214ac97c86d708d2119400785a90f1201648178273065e0cdc972822724e94be644c898ea52b2f240068d8f007d421692e8d6f0af63b7c97c85290a56149497d86630cde180c336919f09aa4c9c8429329233e4c7c94a5333952a29dc5049331973e2b02994d31f109a4ca298fc03b00724c7c4038e78a65322fc99482af08ca00fc2aa875f0cc20b641ba912301e6336c250932f84ee1e2a996c2471aa3354401f5329a4fe4ca2842d19f0cda198c3aa8759210a2152964caad14262d8450b5085a65a1fdc3fa9085249f112c01f5085a632057498f92c9048e493c0e98eed1426285c5068997210a2892996cd411cf24c7c98c8449007d4c7e0b3931ea64f35bc97c92fb09aa180c292857b1dbe4c9c228844f26524cae3fe803ea653350401f532790a2467c991c895264547569938a23152a))) (q (q (ReplayFast.packedGroup 6 0x1c6497f50bf88b21b2c01f433b867212cc197833b233e312c19c833b09aa467c33684b109660cbc25c873325ea42fc3b082db220e110442a919f07e2110c9618661077649528b2c9ff0692278a883c33b233e0ce426a876105b612e419784b30962198c33692f5217e1ccc88392c10cc2494c1dd83b722c9441e46192b108cd42fe3998459088e186c01f88330b3619843b08c9b07760edc14381b903b2322e930871d112f28c45f089e286770ce4259832f112e2c0c19d8c4b84921e2a19dc897065e2c0c33986670af613bc3ac852b0a524a8419c84b1096612e497a8bc307fa186c3998c8b08ce002c22a819b007e106c399887b103e0cc419d85ab01ea1a3c043831b110a312a645c2a70542495244bc57b09de0cbc19c84b309624a8430d8529001612e43998897222e198433483bb005e2bcc6454f6d90620a1c8f788231aa316ac01f4c8b876e0eec645844124324bdc42a4c8b99162154929918103724d3a645cc9b26922a64150929f050d225e1978339096612c4950861b097205ac94b927f15ae1fd401f461b88b2116c01f86cb0ff216aa19cc32f0af6106c23283390cc6180c336919f112e354499688bf26c61c9427190b525de4d9c429861b1eda11141f882d9050e0eec12290bf0406441c6458aaaa20f1284113902b01ae441c0074c8b86824d5c34793511402322c30f461b865e15ec01e9291001e045c02c861b18394d9e92b92dca6c70ce444b857b1aa24cb419784b90cda467c85a9224a65b1d343ac84e89aa3354419c932d26c54bd60b592f4a6c735443af4e8f9d1e29b2996c4e30ec5354619c866d0cc6225c8cf825b0c060cbc2bd841b1aa21c94977932d07e20b741438249155a4d765558883110a2d94435886f13ca0f9c552935b0d422a329adc79f0fda2be285fd0bf0c321982996c3390cda35442718663112e119446192b11eda106c99b4f6d90a64d247b68466a56300f495a91ee9aa30ce43368897233e180c232832f0af612e43998edf1aa2110c222844107e20b74958935b10a94ac6555845f04924cb4958535ba33e0fc497790d304ea0f0c32e92f7816a187a6a8c57b09d2149476f88970672467c33686030cc6119419784b90e66230c8f792f72692215422a925b049235429a4c85308ce059c0b5861ea5ef467c781d06b25de09d40e99332912f0ce433686030cde198c232832f0af6106c22c8457088e116c0cd92f70e4a138c97788970e9a176c427850726563c0c00f822513ca03c45008acf19154d065588ab7260b2fa455e4f03955627945008acf05d20ca4193808d03d203bc1ca822705663c0c5f48be1146d225e19c92f709c61d8c197845708ca0ce422d92f709c6008433184470cde066c301857b0e4a4bbc1c980f70cda467c44b8a3913d62f8455e4897865e115c22c82010e4a111c20d9305078e4d0444b92b51066165c5898286a683111c4478895242206dc999c3c3263f045c00752f78672198c19784470cde116c0cd845708b2467c33686030af612e43998edf09d214ac292884f263e0a0413a92f7261a4cae6a0803ea5ef1d6497b831b07860e6402b903aa63f4bbc98f4d418d961ff46a052f78e661d64555845f04921fcc97b8788a63f116c22c8733263e4c34124932b0f0d4c7e39987591556117c976c249187f1fcc3c3445fa4ca2a6219cc465065e15ec25c8bc917961c94295851d0a4a1d4c3a58339187e19a4017845f216b49fc12487870f161554403445f8cce19a420d845f15564a9c9a8886b14ba4b34442868f09064bb40ca90b4a5db17ec03489a6a3032974617912b945627745f08a7688bf199c835906d26920c7c24183311182117c1cc4c3f979215ec25c9181187e49fc23d912b25da1554589878aa5db49fc42a861f25a3059c01f512b88820b9c19d912b0d1a3564087814107860164128800e987f106c61f92d116060ff475388c50886111442a92ed011a4b0c30f52ed955236e452e85f3108a0ca450052d188362aa46dc868d117e2aac0148141027a050c95392d10886023417180ef072e1282968c86b14ba17cc42283292593280c3c98a04a54f4d44913cbe1146546062bd8f2920da1a345968485118930fe20d844110a62314913889996060ff4753433997922f2c3a587530a4a14ac3928465065e15ec4278339113219a4976802e9133116422382e7113230fc895cb03230241161248286987f116c22c868d021e4d6a19cc57b06721adc3338457088e106c61f888f0dfe05bc5558aa91b724d448f88d8f946a2fa451b4c3f888e115c835906d063e0e64447845f81c21bfa19ccbc9088e116c22b857b0672117c58183fd111e3a9a22fc3930d1a0d6409e908a86b30d6455543398af63ca4346888f16590cbe2bd832f0e4a30fc93f845f1b1e0ce43a88e7b0cc6180c426935d08c1363e0068fef1b1e05ac01f433988be30fc93f90450cc60ce40b5898f08d216a4953504588ca117c61f832f24fe1c942bd84b91796147429287530e9611ec89586690cce00bc9b18853208a458e99a8c2f25a229e2822d26b22c64d0223dc65b0f0a16a440344658bfa411219cc45f187e0cbc93f87250af6106c89584e30c0617f4336919f06721184988846902ce11ec282861f26d24b2462f9332867349fc20d934126ce1d342ed931f265a1194429837505b2141c19d8339044e) (ReplayFast.packedGroup 6 0x36044f453df943a36044f35161a2c227a29eeceed142d0e9e1d38a24a7b70eec9ecca0127af2b8c50d53d58852283291cd239157d1c7e38f8a66a7a730b450f53d18dde12729b6d32118de4db450b53cf84864f3616782869fe315547f853cb88464f2650b869b14254f1e92b93c594664f0e2118a1aa7830dbc18c53bf945230bc51553bd94de30d44d353bb986a26a2134c81704d220429dcc3b1075e0a4c11e53b7807e04349dad37d005d4ece1ef8a0c91df1fcc44d4135826a23ba9d8c39301d94ebe5328c3714ed40b609f902ca75b043400753ab942e2d4451753a994522d4450853a7893212741c48cdaa74b32649b886cb11354e8e48f81c8a74328dc20e8a04a5274a4c4e2539f85e2281a058d29701614e7653c8a6714163d7c4d852cba59627c29cdc053001d4e661cc898aa72f1a3c9429395877622029c9c37d063902c692e80b0a7170cfc42a52538f0a0aa43c54ed386920d844ca489394322b8c4ff40b1a4a602c47698893271600e423d538b8162494c769889327161b4c6a486d6a717494c9c58ed2a72335ec50f538f94364e366bd8a00a7171b1401f8bc9233e196c121878a9127494c4498ed2a7131ffc6d7538793fe278c1a4830ca6c729dc53289ed16a626ba769c0b126c61d7488b84df0c06467c9bf81d91fda3b4a9c2ca23198a2b029c1d03b01e60e240cd53818072201a769c1d9063e0c7496a83c706820e0c4378a2314762a5450489af083a3b4a9bfcaab1acb4dfc6b28c5914314dfe50f8c5f13d14df63ff82430f0d4dee3d18f84a6f31e8c55352538162494a9abd35714394dde0ec8318a6e3168c64c53638ebe02c694b80b0a5cb103c13b9182969b283421489f081634d8c0f28b4d016215ec2328bc9233e497476f932d05ba49d4594937125ca207c24e8bb90932057c1b691f6a5cb49d473c800f25ca4dce13a8786a6e315ec5948bc9233e0b7492e936303ca4dc440f849d09320dfc81553718af62f248cf86030f0e09d496a51bda37a1e1a058cb4d26c615ec5e48603233e4974274932d0a4a4dc401c937326ee197c3c1927526f2003c02c898b016202941cc537983a606dc18e833304014dde9ba800f022619840b48058a6eb091c3c5537391864dba9b8c8c3234e4dbe6b3883aa6d7104c3c25321947a47ce5158c19145d35b6004917a969b4d8c3f9857b1792467c274852526424d8c3f98bc910a22aac4c793630af63b7c27485251a8207943f98bc9233e39e4996925d0c06226c6bb87870cbe090c13a8277063e00fc0078059011a02945a691f31442281c20e8a38969b32746dc8a1b1ada0ca420e8a3113722d344eb5369a4f20c7a89ac41d1411327664e9134a6cf29c454792b116c14d8e94b92e8a6bf10cc4fb5289a5124ac497b92c2a5d312e439992e8a6af10cc501534986a6272297bcc6b15552b3e5628acf13a54ba654c8aab1b3b31ac5524ce79b064a246738a2308662822673cd9d08664b9a4c6c0f7131a339c07952e7a5ce28626cecd9d13fd4b9e6358a1c9b3b280c6ce8d7ca58728642118a30873f271c50d839f13c94b06511842314754ac650e842314694a7e0e289eca52f19b45e4529185ae20ea945ccdb093949763318bc8a4ab0cbc55543b78af613a219cc41d14610cbe94c886f180e32b20f2c41b065e0ce41db925503ca1d244249235955a48ae44183bb954e1f8455241e5865e0edc92a83bb0cda07947b6d28718f321ac55541e5865e0ce41db83bb109a467c301866324aa4bd40068757109231e423383f11eda079485fc38106353db61dd919f065e0ce41db884d24aa4bd425984b11092198c63c8467109619b4337800d001648d47b64c7990b24ac21ddc32f076e495425983390af612e427787550e6621241dd861b2619224635a85aa8c370ff463c43bb88362c0c017810f251619821dbc339065e15ec19d83b707761c9473d919f109242d21ddc3b70af60ce419d832f1dbe13b4274919f0a4a42d422c845b26550ede2bd8339076e1c9473d88490836198c4259336876f15ec19c833b09721ccc276866d26190cee3a4875509d10ce6197857b08360ce425984b124aa4bd419d872509ae0edc581866707fa3a9c91e803f0c36176c44888c509120a1c1dd86610d1e4d5a448d0bf112216aa30dc339065e495497a833b0e4a0edc58183fd247a00fc33384dd096212cc20d84b918363db4362925724750ede19c833b09ba135c392832f24aa4bd4259857b0c3648ac334802f24ba4a441db8854a47b0a9c1508286876f1acc33083bb076e0a1c150923d08cd4a4622092e924c327949138aaaa4bb19a40058459088e42fc33083bb076e0a1c173922f1b1f27945558be11b1d48ae20d868d021e198434790bf26ad186e19d8725065e0ce492a92f5096212cc2bd861b0cd200bc9af8f6d8cc20eec1db828710663db230dc33b0af60cbc19c84b30962495497a84dd0c36106c346810f25ce198230dc4590c3600fc2cd85cb0cc204dc346433b865e0ce492a84b9067648ac3369224a4ab12cc3c5927f15ae0eec330816b24b948ae950833b067212c4259832f09724bd492a8b0307fa48ac343922924c2110c01f86c50b55498658183fd0cce4982915c459007e1b2c2d5889110f548a69158c2f24514986462887aa4ab0cec929c4b90e664c328c0ca5b185e29b2883d2872452)) (q (ReplayFast.packedGroup 6 0x1f5ca4086c704ae51ec1cf86670d1e12e49cb84d7229e4e547018a96a29f4e5455d4ce78cba41821cfc25703ca1974581948128e62c643479403073e2ab258cc3fd16310e7e12b866716061b2c366889f256a00fc3fd914e84af4ba43eb868f0972095c19986c7272a4b72199d31328aa2fa49f842578af64ba41cf868d028604f43eb865d0d1e079425c873329021b1c36482571b064184673928884af0e7ca4087d70d8e51eca39857b25d21a340a1813d0052003432e868f03ca12e4392874d077e095c19993ed27cd520e0a585b0a9034ba4374545f81de0e62374c4b927e90e7e35b839f0fae1a3c924439f8af619a401786e70dd251c43eb84b90e660b4441d87df073e1adc34788811b050e7e2bd86b70dd61a3c0f2874d29020e7ca2f54818af619a4017865d03ca3d2aa3fcc0713cd4ba63eb866d25d251eaa3ec32f152a28ec61d89aea5d3137497448c19b062aac460886e8faf51ec32d8ad71fe2494c3ef9473007e1b343eb868f0972220491d54619aee21ea3ebc65b24a63fc401f86cd282a51ec32d92531fe200fc366866d15e6467c13a827304ee092426a84dd0c06057c56b87df0d1e07946bb8761093a51fca3e8fed0fae5184512547fa65651f64408ac0a8f719742bd81e520c202c2a3cc245078951de043898aa8eb0e0418c54738d8a1b2401f54718d6a1ae401f546f87de0e04a35546d84fa0ef2a35c3bd053a1262a34ca4b1392279c52f873f1351519e39284db279b46d49e6802ea88f0b5c24e52f795324bdca23546386a627da1cfc6b90d1e519c5948aad073e221219cc3391431339e347873328ce401ca31875924ea0db46735467917a1ad424e946585ae00faa31c7330ec20b7c24b837519cd0866169849704320ac2a30cb511479517e9f68aac86671d3416b849d092e207c158833303fd51764ed81c5137950c68da83bc865750c453689ff134a278c04b832aa8b722fc9d3545987e24f32a2bc885288e30b48c8545594c230bc53953cd84824f32a29ca07085228e2a28ca31172e27fa10ac241042a0a1a566cacd069e0d4c4dc544f853a0ef2a26c2730779512e12083bca893166c2d4883aa88f28d45cb8a02a8830b4ca205445827e3d32a21c2e1107551060fa82b09183326c54c88810e3231ac14d87af14e2292c4608a8ea87f2a643cc8aa488bf117c555543d95322aac635942ea5231fec4539290a877509c4424d95a56a36528dcc245285a0ef48dc83f128732ab4a1bc3bb286b509c4415433940610a451a5431a45a35f43cc929ea85f2ac454d89e71392280c0e28c52a85b09140db542b8e7226d210ac21505614a7e94f89cea83b50748c054299de623c28c8d1911409509e5198429140150961ef8d04a84709441e2480181620794400857b0c06467c672d06b19ca4bbaa10c3ef21a5200605881e50af62f245e5906b077e045c400541f863e039c18c541da5e61c049f84d95807e4a3c6ca829f1075506e5538be915494a3e947803ea8331fcc9105417a0de003aa0ac78524a6201a400c72509c241ac97783bd077e2004a08c245001d50361d28a6ea55b3bb49ef93e1143226dc39c89d4876f490c3eb40b1a6060edc058875b255a504493a80b1281a180c8cf941390be4ecc140831aa8234c0c92e540da6062f22a04c86d15554c0e05887510e4a4ab498186030cc649d49d9c85f06394c266c089e4a60702c43a78bcaa55b212405850859532271c5198db713c93036519841d1401119618f8319070e021a058c0b10e4a11943368bcb0ea61d2c606866724ea199c336857b09722cb484288c4981b119425c884f0cda4fd2232cc0d0af602c439284650e961d345e586030cc64ab498192d79dda4cac51152ada5aa49d2460cf9f0b611196606857b01621c942328bcb0ec6180c4605163a6562aaa460d3b328111196232857b0e4a12e428e84e30ea6458c46092d726122ca4956861f0282014c18c80d3010d4b5e99392d6a55b15ec96a48c18a4a1474232857b1182503498492ad0c3e0504029868d010e033c37f540da6564b5a956c5250a3a11942bd93090c3e214c794831d0d1a0e6406c86fea2c74c4c8b1933b16a24efc842d2d500b617ec52e4c0d9552079405892ad210a467c301857b0e4a30343a69409281a4cfc16e88a7093a126496a88512816503e0c48396a81b229c7a1889b0b364ad2a05c7fb237d50265558c3926a5303605892ad210a138c42786030af61c943b18c0d27674d0c99453a598be2772606cc0d26d32aac9a9c31f265721bc99293b313a930361e3841110a2439c5eb886f144629dc51d8a09135e0bc460650858af61c9425c868d109e4212956c46501621c940f286631796213c28e85250e9615ec334802f0cc61adc25c933f2626502437f92ad031a4cec99593a526a64da4330532ba6fa4caaa04c663280f22a49914cad955621bc4358cad0f26287c5a88a36a80b1d3493a540390a64e3aa00c3bb27ff4f1444153fd846632043c353fb9b0231bc4eb53e7a6962b0453385fb27ce21ba9fcd3c715594b8e9718aaca7ef20cc24f52e3873e4b8a9faca6f27e730bc52e53f194e24fbe6178a5ea7db4f1444253eb877633129f4cf8513c94f4e18e848d063d33166628b4d11052d0e5948b429b0b36149e98a1ca7cf0f1c02d831ea7cb283457089d4a7c72b8c50053e1943e) (ReplayFast.packedGroup 6 0x1f5e8b1933f245d149628e93030966057c330800b026e04640ac80b10af61a3401784d70962003439281e50972149477c8ad715e6208441182770dfe1274991857b026e1a34315907126d1149633081370232056401c803b0af61a3401784b904b220242929323117a0b7424f8287165221541bb8c3926c514962bd81370d1a00bc891861f0dea1bcc3158f43107641c4555827d26a514760f288331606474c0f2883316063d2c32f87d7100220cc292851d16060ff40af857b03ca2c141de85ab048234c2400c83316061f5c33388010162057c2bd81e525b2139c2ed84b10cc204541fe8b051b074db41de48338fae2004058857b03ca12e442783331066322c34648338cd2365401747d790021c94058815f0af60794419874f1cf64b6400584b10cc204dc08a802f189635443eb83fd10b23a9a3ebc1370d0e1ccc3468d8f236a4f3401f85ab0b5a1bec3eb8aa705662aac40b881907764b326a8d06b08c920ce40087250162057c2bd81e510662c0c339866707fa3a9c46293cd1b0614742928d950d0e3544698c4d7183a34c26c1d2d909ce176c62584b10d0e19842d591fc906715ec0f28833005e322e0879060906720040af81e5106614742928d950d0e322c6a8d2dd0b55322e0f288331b2a057c2bd8c1d191534c601f811528f2003a645c4d72372003a419c1e502be02c42bd80290d1a4b6427388010ec6312c3438f4b022a322c00584b11066363a645c4b1005215ec8da946705b200fc2d586f911831bec24e48018162057c2bd81e50e921d343a5880125b2139c00684b110a2418429581ff026e045401f802f0ff60b4469848018e4a02c40af857b0e964b64273800b0962198409b8115005e20cc40083fd1d4e20bc40f936d106120ce392906b25de4d3c836808701ce034c8fb4801816215ec3a592d902be198409b868d005e1d340f2845f10a61ba4930432b8cc20454195833b1a6200fa374c8bd05ba46d424e8499032a0e5a22fc0b10dd10ede4ee8be114550cee2e58890865720cc1688d5081630cac424815f076e0cec336866f09721ccc22f80b1001612cc330811900765054986445f876e0cec33681e509721ccc973441184fa0ac21dbc32b0cc60cec336919f02be15ec0f2874f09ba176c0588d951e96197c08a884b15560edc12092e8876f1a1c2838d5086770cac0af857b0e92212c19d800b0eaa3c04331866d233e19bc0f284b90e661984208845f023200ec01c92b510124c546c1884d076d117e426845f1b062a645378aab25ee1a6c6038a8e88bf22e416e91b5093a12641c68cda88230cac3a487551e02057c330857b0eae0cec331866d233e180c0f28ad715e6494c62587f5104609dc13a803f02b21f5c18f92d6865719b42bd81e509721ccc944832b0eba135405888c126190cae22f92890cda198c8cf86030cde057c0f284b90e662144195800b001a12cc26a86610ec2200408c803902b24c6c12c841103b24e4c873831f078e4c1c1978a3b226a288a208cc9b0ec20b6c25c87332642104414381b919154c863b082db114e4cfc24e531b8fe62b5a400c1e502be117c2bd92891dbe0cac259852b233e13543b082db0cc219b408a803f0ff64cfc10a452b8ff2226c41785aa8657117c0f288510bfa15ec944884f0cda198c8cf86030cde12e439980b1100213a499690610a56149408b865f022a015c6259321033603bc98d800f048a0ef41e38281285e06dc0f4832aa6434a44985803e9183467c4608c4aa37309149cb445f8cda079425c873308be46e43ae84d501624b9e973930ca373117c8cf81e50e4a138c26e80b11b2a46e498f8f4aa4b72fa45554d95a5ba312a22fc6630cda467c301866f0bfa057c2bd81e509721ccc22f8d951dbe4c8425984d50cc24c3c6258761022a4e1492d81d925dd4e1616d91b5274e0ef4417881f26db09046a8532188be15ec6ca88530cda467c0f284b90e6602c4400932d20c2045c32f800f189609141de83c72879365622f86630cda467c0af857b03ca1c943a684dd0162214c4608661022e04540078245036e4ab410088c3007a3652460c65f20c1117e33692890cc6467c301857b09721ccc460845f09aa1d849908c9b15560cbc4358a990f321c7451a81b917c24bbc4f2532189662b5c5798c4b0fbe09d49d98fed270a4db4990886f079e28929d9d32b26da2b0222fc66d251215ec0f284b90e6602c4400932d08be4b9e8cf824925cd230633692890cc6467c0af81e509721ccc9d984b309aa19843b093e71b062aac4358a990f322a3c538869b11822d829f3c2dd15e635dc13b93a6a767467c2bd81e5016246d41df83bd022e5042944c66d03ca13740589289272f2aac974cc3907794b9e8cf878b25bb197c7a552ad85ba46d4143528989ba467c2bd8245263e418212bc7490eaa13ba0afc2571096057a93dd1b50781057e12b884902bd4926924885916594926956934a9c0722bc5df47d7893a218c24b46d395560e7e5528c071531057e0af865b0d1e0e7c369878524910e7e0af865b0d1e1ad4a0a924882bf095c424884b04ae1d242bd875509de198c336919f0c061d5c32e81e509721ccc0af906128263bb4973927a82bf095c3a4857b0eaa13bc331919f0c061d5c19d865b03ca2b5c5798ff11aee1f7c411824904ee09d436b815f093a4ecc9b6934a84af))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c6c382fd0d1e0e6c12b86b50d722aac4e38a49154a2974537803f0bba0a245af8f1f1102221461b81531f6a23e421e80bf1f3f308c437812d008601b221eca6f186e054c473894711e22cf42ee89a7277a0da4009843d1bd63aa415e8af89dbf1494106874b0d1e3b7c6c3caab1492198c6c34edf910222145528aab149229744f28a6f05361fac2ee8c371e3e054c76f4ef987ca3c1276fcc2310de01ac1f28af88a4b1d2c106868f0d66149417e839b04af2204442825705361fac5558a49151a33044358e4910de1b7c3d08af902ea468a6c3cd8715193ae61f2886e9b0f2214440829b233e21bc36f825b21e9149644088850536279412b8aab151a3ae44714257910a220414d8ab314962a3c87b886a841b2ab412b820d016214946c38aab154a27949218a6f151a221444087ed1f3e238a292c20d0162361c2924e038012045c03d8c6b0cd636560ef92ee9b0f467c687c1df0e611496106885304ae2a345008d13155627946868aa5233e21ac73f825b0f3e343c9ae432b9e96467a12bc663041b0cac12b820d0a4a21546c1c3ef08820db483d8ae5077a25dc18d9007022e077c0eb8087019e095456dc2a5067d14969268aac841b095c195874b0e9a1ccc2928853155a2aa417e846b07362aac4e38a49154a29745008a8d10d60d4c689886f1cfe1e7c8d1812d025617d42fd86e50bc2178c28980cd134e3ab40dc820d03d62b6a292caad06561d3405885249a63154401f46e9805a449a292c73112c62aac437886b078e09bc1de841b26b9095e556874d06561494058825684b33ca49a74257955621bc1e382571186096442a873103ae31ac09b868d0aee186c1de841b08a6220c3ef92508c3732dc90842579556493412b452586561d2c3a680b10042096442987310a4a075c63586e90c3531ae330857120d62e0e1df83c3054e0952374c117026e197c08a819b0dd21854418c4b7001d1ba600784b70c3a03bc18b80f48c370e64555886f078e0c6c0a0802f010e15c45c145258e623564292896322bd14ae7a1802e8a532d7c57c452590a61cc44b1845f077a106c555852515522b3c51989e521362b82292caa9155a2b3c4418a3316ca279480591f1154a2b84276c14d26b5117e140841886571994334802f0e9a02c422f91b5065613b228ec5cb090513b642a87310882077c878432b8e9a02c433291b50cd200bc429873103aa077c4b186e90786110c08b865f001e0cac25b445f816219943348259005d0cae28181e4859b0a041e042598e62077c930425793de2f8451e42158702262a0f2c03f022a19820afd259156502c60f28849065607940af80b10af6117c27784ed0eb6095c20986610cce19cc0058215023200eca0a9248842b0794195861b16050796058845f0af613b41958b030972079442782150a4a48a210ac4ef09da12e4399931b113e1d64596852a83cb02c422f84130af613b40af832b0cc219cc00584ef0a523b7c25c81e5261e046401d8215282a48a210ac0b108be104c2bd84ed02be0cac330800b0ce6079408c80390cce3b7c2778529261e2c0c10a8af304ee518210ac4ef0eb213b400684b90e66326c12c933d165a3d4441881b90e3a46020f2c0b108be104c2bd815f0656198458192a11dbe07941fe8c4b022a14743af86870b5600fc16682148a3b02c422f84130af6057c1958661022a2c0c1fe92a11dbe079428e887a8a57326c53792ff185e517438e451d903e360a195c51d10920cac058857b08be13bc28e825709da002c29492a10826057c88b86610cd2046401d8159282a1bfc45d92548a3b02c422f857b09da002c27785292542104c0af84b9222e1984334851d109e14ac08c8159280e1bfa295c1e50af602c422f815f222e3b7c28e884f0cd200bc209866109720454625852b245120060ec922e8a5714ac452803f0ff6226a28ec57b0162117c276815f222e19a42098661001613bc29492a11dbe12e41958119261e00ec0ac86ff0a3a35dca0a451d8e66326c88388bd26450cae195857b0162117c209815f222e19a40178c4b09721ccc9898a6f25fe31ac9f7432b8af602c422f841309da057c88b8669005e312c64d84ef0a523b7c0f284b90e66214c30f92f30cc202d400687330eb207fc54c832b103e2ecc0678ce524ca2aaa22fc45f1092200433380b10a3a4c0c0af845f0ce612cc330857b04ae380c3a8800b023200e4173800d00762c0c392941504b20a1c7a8934b109a4faa400c45f109215ec0af80b10a3a4c0c25984d708be095c00581e50cc204dc08c802f0d1a00ec0ac9415195a22ec2eb8865093609f424f47d790ba21642eb452595ae2bcc13b8b0488bf117c28e93030016149433984b302be198408c80390076199c58184d7001a1c942bd8d3127f215ec392851d2606003425984d70a4a2c0c005867302be198408c803b007234c40ac912301f2199c25880b1261e214c32587d701122002698cbc316821d8ca0a82d92069200664e88010e9a231443d83c714360ebc419cd87074d200601093b08faf3d44a0f45258a4a117e427845e8a4b147498184b302be19840058137023200e401d857b005e02c426b84b1001a1c940f284b90a4a1d8ca0a82590fae4c4c99d8b51277e0b6497d47d78af604dc346811902b200bc891861f0c561bd483887d705b2127496a83c72699) (q (ReplayFast.packedGroup 6 0x4a2651988811106055c21591df0d3e497e3338a8ca3bf2be403082ed1f8947461748846a3032aac0868aa51936271c4f2925f15313a6622083bc963727945198b1b15312c3e1af8b0e978f13fc0074bc5805a477a4c8d1d1253a4f02106c36506ce2642086caad0e4604345e287bb0e623a641064ad197d6286a106c723021a2f143dd873115a208345e3881f1e7249d25e3c7bb25122f1c4b187870fbe4fec50d4bc785021eec0eb8f510a9e45ea5e2d181021a2f14966836d080a207c18c4bc595a2043495a92cd178e22d43a983bb0e662f143c78a49154e2fbc5464bc58e462f12966c20d15a2500295ad18115a208340869401178e22d49ef93e11dda285c8779364a5133a9c33388c4a49b287c5718a04a3032b4410693da978b4604581420d821a2f141064ad1821a1c8c3e28ad1103e1cc289ac8532485277e34d89de95a3043433387c5041a5012086c10d15591dae35986270c3d05de31b8ad0821b1dac926913502ee0432635c0a7001d04369288aab0e4621ac3c78c6b0e62077c0eb917b0a9e0434017525983be401a928d41b155549363b5913502ee1c8c50d93db15564f8c9c7887f14021f7c62a82f118d61cc43c3878523ee077c0eb82330a9e0f1c1d9800f005e03e403c8059063602341a08e24a4930eec9f151f9826e198262ecc5f15552c3e7c28b0f16610cd64ed834913ed05de5568aa90e461dac0bb87b30e62077c89a81d722f6153c01785570e9a3174086c00f021a01e40a18059066a0c6a62ec85522f6155c2a7802f143631744da800f05e210cc086807900b202340548d9f065131768bd854f18ba0d046cf835306ca48244f94c5da2f6153c0178557143628040078e25021a01e462e51f7a7fa0eb23b5d135265113b61af8369132505de5568aab23ee44d43a6876b0e96286c5248aa502ee214c8fc87eb0fda21bc1e3831903be13b44429007248513b61e78a3307b20f5c20d843710fe38747248a8d117a13b28fcca6f18de220c4408a33083610d421b92430d5a22f443784ed878e0f5c1ec831909362be40ef81930abe00ba0bbc34106da0dc451993c5134e31bc1e790a508ea05dc84d8b6509d91dae5548a1b154a2804178843323f21dac43651f994020bc44e383530866098c1ec91f918f11c8e39180b0a3f32a94500879f05e23ec45718fb511c147de89a874d25c547c68da8b6ea37f1e041e14ae787e22b9a8dcc279050a0ef289ac20d1c3f1e3c63c4abfa8a62afa30dd28d077916663a5820d01621cc42cc861b03be075c99f8b83022e197c427888f077a095401e800f0a1212da30dc8a7114a1d344b1861b233e356444783bc8c371d34140888f21e117163fc883a8b3302c4398874d041a16640ef81d70b8a41ac1f785770c36387c22c845b05c246fc41d4e1f878a197408a940b113517165c1810f0cba00bc2bb85c508b2111c44a94428b8b0ef444d87fb04a916663a6820d12c644d42cc919f0b8a050c6ac802f088e15dc1e292910cba04548df889a8b8b0f0c1de810f08b2111c946802f05c21fe42e2883a8b331d344b1820d04f60a040ea86e9213243c422c845b001e00fc3fc85511076166470f51358e9a258c803827b05020ef483dc45908b641065ab803e8c2b1154229803e841b083405887310c2a3a660ed8b028c2b083405887310c2a1d8c74c8731103e07841408ea70cce23144b181e10502426456e90411fe31114221803e8c2b2ab455480b1041a1cc430a8e9983aa2c0a30ac74d041a02c4398881f1786258c0f0828121321854007868f02ca19746c6803f059a114ca1d481f83be2c0a30ac0b1041a1cc482b8bc30e961d340f0802905023a9c336882f103e022400781e1050200a412d89631fe2410452e86151b77197c1e14615883628cc6dd8661096e079408a85090512114c0cd861d0c2a0e4c0788b6513ca271c50089a705d23ec482481eb1d3141060f0828121e13fc62a885ab0a06360e1de83b98836495a106c3b9041a360c7f8865b2829360e058820d07721cc4635907b282e360c2a7855504a207543c3802f100e49fc820507b822e45ac33090b524fe153c2aa802f20f600fa6c1c0b1001e31ae2ab84b70f0a169ca0a43b9955a083489a83b901621cc410683bb190e07740eb81df22d631ac32f919f200e1d8c9ca91b9248e2154920886b1b061e4c51a8a8f08da29c28dcc00f21ef13fc25b43b9841a0eec89a8c8721ee08348dc8d2903a24e5c1dc86610ae241821dcc25507720a74803945b1b1d46e687b80b12303076c398516b822e3d2c1df8661233e401c0a191698ae21a3289ac68f272943de10690f7220f0eec64350f79a52258c9cb4add95ba003a694c0b10e610c561f88ceb285908361068aac859b258c16681e0841b441c1068f7d0e9a02c489a873103ae07f487b816b02d21b2469483152715457e1bf9208a26b2f446708786a20f08347be8d870e9a02c401f8115220e1cc40ef81d70cc245ac8cf854f0aae4184346800f20f7059c83d51079b0e3df401f81150cc2153c3988963220e00bc893c1430785441e14083c2a1ef3df487acd87007d41ee0a080589efb1fdc7be5035887223b2803c66522d13b7e31592189b0f15543fa8784841b08345564525888247e212bd19f10de1b7c12d9482841b08343a5874d0e66149476f8257155110f6221944684af) (ReplayFast.packedGroup 6 0x1624649535b9822210478f534f860617da95acaab269e141408680610eb24ad45248a1b1dba2204442841b05364f1421b9353151a16c443752b585fa1d645238a19110a38b420d92c326a62a2c72492b4a6a719949a94c5b9dba316a9a9c2df06fa22f45948498a69f018497b8505110222143ef841b244225ba9a6c7b9200d447e264911e980717ec2f9806b18054bde3dc92f68a0b043454c8aab0a0a35b299ec3f726ed398e1eb886c9adb301c55245059c3e14148cf8aab1cc635b4993533b9b0e4cec01f4d6d80c2398c28291eb267a21bc1e38d6d0a9e00bc10ec1411e52087418d51eb801a47aa99ec86f00c20f1c00781cf1e52073c917533b8fee46f27f7c8bd17151416555868f1cc614140308fef264d4cb650b8c5f13c13fbe0ec8c3918a2198c16d8c39265a155c7f78d770cc24e9c95645058a0a1ba2996cc39001e4bee0e68247050d1416731806125f62aac16d868f265621bc45e83c70a0a155c7f78d8724a61274994c18d007d141699582db26420b6c99588bd10de0f1c989868f0eb21274250841b043a0dd444193cf08d24c443ef8bb90a0a49f4379861f14de4c8e52e89e517ce269a990c18d0df6469c93e531387120654250530d8aae25e297dc0611cc62aac0ec82db18720a1c1218d87007e4524956ca1b16a228ca8a4c8bd031a2e2a893ca0f16a2289a731ce1f0d1e043403093071cc62a84893919f25ee4ab44f15127821a398c55080610d1e4c1c8a489e325f621bc1e3912704a2093c007930d022e1a342a78660a24f449c84c868d001e4c0e2a7906ea55b00b495652fb954219948039307255b09245f0886f255a28c28a4caa10d1e4c1c97b92fb246221bc1e3930304a2093c00781170cc22d3c8a4854f261f05040174e638d1e4c1c0308e63233e092497b8aab13ca00b45f0886f14664ab61e392ad213207340074e6380c21d643998a4914ba2aac264886f0be617ec1e3805b1cc606e4184c309063e2792986c141021e19842aa800f229345ac8a4803ea24f043c89353078aae361c7be81e4a44300ac9105303a43a0ef42a7841b19021e2290ed21d005d4bfe7be803ea5f7401c97bc3f705b609240ec82869ff300fc08a832a99f746d48518884984310ac7fc406180c22aa24b6c02715ee25b456c85bf184103162df86dc80c304340308a988187155c87b4061818619b40628061018619ac3318aab25ee3bb450d8885083633ea97bcaab151a3304442841b12de3b5450d52d7802e08426f3d1b5041d33ee8cf886f049233ea062c061018603146ebc7b9233d0316399810d0ec20184061866b138e198c9218623151a1a8434f8aab0162375c0628a1b1dda3c340bb8d69134e00bc1b4825b10d61eb457c8e1d1bde220c0dc82991bce36c450040c58cd603143ef87f50fee220c01f841b022a41826ebcaab1466375c94ecb511435375e0618aab14663d6c3318a8d1bae10ac7d792f2818b46d406250a38836083a6ebc0610186220c3ef915d233d03168cf82491b761e22061c061021a1d840618a99018a19c433388850836096477683ff14350316286880b155603142af8665151a33044358881110a39fc85140c5955614344058dd7146603145468cc110d622044428e7f0f5a428e3d7829b25ad375e7168a1b110a106c61c820e87ff083c8e983fe98b73c3470e49df92ce16fa417c82f0a6114ae692852a92df41ac107c3bf077a043c97340c3821a01843b0850d10161ccc85180c30cce271c52e8a8d13be0d8c50d820f056f2f0c519420f8d421d9423582b718de083c8d681c31bad0d8e3da8b0304920ff46c3906523fa0f0a15bc41b12de4f12107c6a1235a220c15b8dd705323e441b181bd041e005c46d88dd1cbe373c57b49df86ca0d4c5e189de92df474c58140c3a146043403087610a1a202c39989c714ba2aac0618a8d248621ac34f86a110de1eb43d7896f18b637bc1a98dd09bdf375c441828f052e082a62dc1bd0e2e17ec2f9812d180525be47692f715f1030e0628a3306ca030a062c8bd25d21f7c41187f50fee220c01f841b031a316a061c6d914ba1d94286880b0e661934235900b1eb6030c30388531402509c4418b651bde00c468a86b1108603144b74def91ee1fbc7d88983108603166de8af681873d6c52e900b14de1ab435785dd25f62bdc94e891512ae0adc21584771106060414c820f018a030c2fb8def1fe54bee52e84cb27e94bde4b3812b0b7e1b924efca2f13be27ca979c69f0d422b648058af6a5d3174c45e90070f723d0a973c249005d4b8e42989f6a147043454c42bd857a428a96ec56b10d54b5e0138af712da2b642df814d0dc50fb657b83ed1cea2b62966c27512814ad64358cc11daa468c4374ff9a0163fe2030c06115494a763578ad915ee497e7c5886e9b7b132c3d6871880c336f408689c7153201846038aab04b22212030ca990e66301c555866d0cce490c64d8a99178628cc12c8a5d1ba246ac44187ed1fd601845b28d7d0986234492f88f080c3220c3f68b650f3a497c03042599786106ca1393c507f641d45ac8117160619b413a8258a51316347d051df917a46060ca8bb29b7b2a94086918119361ccc4e389e515323dcc3ce879b0cda29745e189e5138e0d7c54c81c514664a243f591df110a10b46de806b07ba0c4a8efc7eb0fda477c92fc6a124bd))) (q (q (ReplayFast.packedGroup 6 0x29b44ff90fd1349346651d8a95141229dc87e89ae82bf057c44b8bfb980e2aaa44bc897154114ae6eb875900c214ac68c866d0e66030c64d8b031722213c4288c9d14de2fec60f8a5b13b626f46db8a2897f7327450c8a11136e2fec4ea4e958ff600fa6ebc0610a56213c68c866d0e66030c64d8b0304b62e444288c9d1532297460f8a7113ba484c5204d199556030c1974825909e0182295c0c300c2227c92a410d90a22822061c0610fe6043441288291a4a030c03091270a561b2c68c4d598712127a68cc13d02863a52295d1271136113c9b040c3821a1ee48038061021a14ac692810f0f6a030c68c8dd70d9a1b2c6ac83bf08b200fa6ebc6611ab246fa68ccdd702192d5e22c8da9001d14ae08687b50f1e030c55593e5264a21b2086c10d16ae01844538d190fe6198c337852b1d8617244c791272222226a086c10d21e945de3f9898ea1eb2d5c061866d22c504365ab810d233d2d5e03087f322ee1d6487a88a705be20ec68c8b571d873b0c36585d49d871fcc44d91791b0e3b0a5abc7f3114e1adc5ab914d113543d603092ff21ea030c8b1533b911e018287ad1770eb201843f990f5114e0b7c223883b11361b2c35b8ec30f0943d603090f525ff4ea458150f5818601843f9933b21ea226c36586cd25fd43d622c845b21e94cee452888f1ab20ef412791970fe636a498392eda2d6003a8bbc0c300c21d849b793f117864bb4453941923d61fcc893933b109e1e1c8bb8253275a226c94882d7001e1a3c35b85ad205a016404693af27f71b7499653f180c21fcc223810d0f0a50642a783f3041d4dbe9b78b030186458c9b78b0301864dbc03090071ab21fcc6c38785251a15c4107536f80c24dbc9d4c0290fe6460c13b8c1aa6df01843b092ed8dd21fcc45285d326dd043697680608187030c6eb80c3021a4ea49d8c029233d4ea603093a9005a50629d4c02f0fe63dc40ec8e790f0a0c7c2ab936380f6003a086c0b1018601843f987610cd6198c0bb919f00520434453912716520b747a181990b923a56888849c821b018406187f31d2a21443c38275189d030e030810d1c3e030a852d0a51465449e22886cd1135324e53b8a2b16a2284a061c0610186043644f91748187030c0308c93021a1d8210ed12714a10436086814304394ba6054800ea3cf191c2984c938eb2030c03086e90fe604340a081430f0e250418f410d8dd25062061c0610fe61adc452866511364d346c3927f0f0e030c2238b2925d240bc3b08319044a324a061c8a50fe61adc427889b0cce1e1c80380c304924ea453240c38466106c333900704ee092413a831f00b617d442285dd24ce0eb48f38a7680c32ab40868a991552030c9d89363021a01843ae850d0ebe08144f289a706c219b4581866714ba096c546806917ca40642fd8e731cbe132c46e88e1003205e406653b393aa2f944cb51bba23217642ce8784a20f092484c4cd78ce246cc43d40c381862aa20dac2a5036a080a061c10d00c21d7c3ae936323764ec44f280c3154a0eec553838919ae2c0c43c887305b2441c24c4cd78ce22c0c5a082d9185606e466b82868187199c5468aa708d602fc061862d2765030e3338a8d154e11ac05f80c3276729bc3368b0314ba096c9d940c381862d3e33987c08187006c39980b101860e243368671160629745a082d925f6003c05480f301ea016c02a81890bea2d3c4208845007e4f3c7c181b914020d2415b53b38d360e9461186df025237728ddc06123760eec9d9888124864f9e4299434a3774ec49b18b030ce64f9c1fe91baa7df28cc1ad89e4a37746ec9ff53eb98de286a9f3c06126c6199c46286731a4146ee3ef8a3313ca460c50d823307920bac8dd53b1a6c64ec408680610ebe0df4202937716054ece3339362a7634d8c333936300c22314086875f22ea0eec3388b031ea2076443d93c104f248ac662841b20e94e5e0ec802ea72725e48cf538b86061c729c2d377005d481e901920721a54db662c8aa6a3eb07d48fa536986922fb29b2c251036d4c0e9818aa6a6c70184086935d954e4d4e54c930398b22aaa95ac13902760c6a910c99713322d444d7514988024dda604ce5f1812232289fc7b7260501860308aaca23f09241e15067854e0efa7f7c3f1200d3dc613b8afe9d470b5c3fb913e9ccf0a0c8334daf8fee1e1a649c2df0cca4d4c7f7914916da064c12b802e97f707141af82b6930334943fb8dae87ff46d4221849c856f399c42342598012021a12bc37d03b2089a030caa90e660434030875904ae096464d8671160619b412d8a99040a29245528a5d18021324613911f0bf617cc0dc89e51ee2016c4228f5106423fb40d08bc314660d045fd8a0084b3096412b82b7110222143ef841b07fe474c91042b7943638b415b42599552043412b806104b22a621b1c3c906b611ca12cc75904b10c2650b82eb13c109663368a4914ba13243338a8d04b221042f942598d421a7c26483631436202c61383091106096476c89e5037e3a8a184c76510fe46b414a81b90be617ec422805b075a0f1c1844257821a095c369450584d621b212bd2b50a0a324c4c08881110a0a6c555825715194ad63318980992701843ac8a4893032aa43b28505021a01843ac880b0e664ad45248a9914ba2aac4f28f191a1a2204442829b26b623844c087ef0b26) (ReplayFast.packedGroup 6 0x29742ee8a6e866b307c51543078276326c037821900c21ccc336892d0f1e213c9148851193a40fc2f89165066a1c6c4f28349060e308c4fc45f1993645446e28a5d1cde3a4c60f85f114da2bb41874acf80764b12496c21900c224b44518bbe925b0864336806f0276326c0308851193a2b3c427922922a241fc51b8a31145224b451a507f9936327450d9151079241fa8a8c9db183e277283fcc9b061a37142f88a5c925b24b4515503f9432287c5088a1d13aa284c496d03f1855154601d800b0aa20464330413b843201bc09d875f00c21eec3918731103e258c3c38b0305022c121b1cbeb13c904ee10c813b0e460934581413b8432199c10c8061044a018409d821906c6222c8ba4825908a0bc418f8b1113ed0d8e10c8b0304b619cc33680610eca19341b1884f1a420f1c4288c9d159e286c41283af075a2794185830d034601140928561146228a457693be8ac311cc23a828b028e24b21b1c061111604ee10c80610276089645185608277018410c866d00de1d7411282190276286c41283629a93279461e8a3286c72c0c33987c31ee20d8a412cc0d14350d8e51989e505d62fac1e4836303720eb41599150844b213c8ba8061160619c4439887703b202c473c88250076176483f897b001e0c7c18c8075044a479a412d37d267600fa1acc1d927810866555806f06b2086441287232616401a418c5a70b4620c2402c03b00722012412caab00c24c943ff821906b220946a4872310a2222c44a9361200e1cc413d81df25fd4c9610c83590e464c949b0c6691eb14c96398878704ea401a6a4c7fd2676401a5dcc7fd1a91209610c83590e4609348034219843201bc928421995560d644128753043201843ff87fd0e4601bc428888b112a00fc62a8731205e4784579878b0a9e4bfc0eb81df001e00bc089807900b2050c0528bb907320c6a97fd36f265520961ac821915561c8c03087fd0ffe01bc3b1803f18aa1cc40ee932b00c21144391806f0ec60934437886b078e1e3c859873103a2086c8bd84970a9e0614017424d83b6399210ccaab00de506c030835910a208643a9882526c21c8c992886b10de1e3c1e387850f0e4bfc398854f0aae090c126803912c64ea4017800f00f20c6c02c837f01754c96037835900c21c8c9925361807600f42aa878526c23d6210cc21900de1d8c1ac87231adf21ac3c7873103ba4d1210cc3590e4601840378d6f264a453403083590e4601bc9b99325043200e462a92fe843301bc0308d6f043200fa9d4d1bd276e003a10cc76305a61c8c583868d027a04dc0a18219092e19843c090b2a64b231c44d8c55264935be01e855526761e343c282530f7a00342ed8d6f1a814dce1ac806f0e464dcc985919ea6e719bc8cf8f5926e6399299dc55512f14c2e435878f0e62077c9a252ed8aaa358a20acaff04ee105294cc15d02ce03d2892d29910d621bc89287a3079e28da8fcc37d262d45de553916998b22a627cfd26d17fa28126c3c2d9092d1666228803e86b34d74037c06f155104ee428806081871fec227889a80df030c3a6874b004201840378f9f1b0e1b2c36686c70d6e45a432191770b321f1c3ea810f10a200fc22c83bf20d646d409d813f06b20e4c07b5177a3f200fa8b4c0611f3e45dc79385989b0f0184061806f1b0e387c2cc4d878fe61ecc57d93070f0e361c128803f2223116c9764f9f913e2262793c7c9233d01be061874b00c201bc36586cd0d6e3c9c3e2889f18362c0c338827d0baa3a5441d4f2780c201bc35b80c30e961b34365868f1e4e2aac9568f9f222200fc16b886f10d60f1c3c7849d09324a441bf85d5005606627cfc86b27f600fc3c785ad25213c9e030888d00df030c391806100de1f1460d8b0305021cc2037c0c30e9a1c8c030806f10a24c2c44d881b0ff6208c3fc873126762aac44d87f90ff621448b49007255a3e7c1408f26a727056401f5169a55a4dbc61c849d09320dfc66d8661027a45a299dcaab0e62410499d936f987200fc24e940f09314cee820932aa61701844538b0ea083077c8cf4b0fa55a2aaa037caab01862c3c0374f9fa00e1f2416e9040961f2c3c39190070f92343a587c7230e9a271c4f28b0f143501be03780612676213c20d80c30e961d34321930b255a214422882fd0dd221bc1e38f9f0682367c18d920924f24c8e2b886609f3f21ac437826f14de29749fa8a1b14023e2c2b582f106522c2c47288fd1f3d4c2e427874b0e9a1c8c01086e910d64cac3c7885108a2113c537803f0ff21cc40f0800925e219842cb883b24c6121c845932286231fcc3d9932480df4cec2f786630cde467c555806101861c8c3ea884f0e9a343c43783c710d61f549b7825b265a4cac235885105ba11442278c9d14de00fc98585ad0b2e1cc49fd86e50cc206e434e816f02564bc42508041072e02fc0bf891511f62bdc037879f0622279a9b7c7f3264b49fc97fc78724ab40bc398521388b22c0c32e8f4aa3f33df4692810f160146fe2aa91f90a5543f62aa939297f71ed497f40c381862aa2295cd251b0d030e54c852b17862aac60380c28a57030c87e852b1d862fec54c4ec397222c0a061c0c3154914ae030852b1d8645e658187cd07fa306a58dcb1b15490cae32e832aa1fb030c5528a9900c2227c5fd50f5946a0f7ca174ec38186057a6ebca311516)) (q (ReplayFast.packedGroup 6 0x30e45380c2a513158c94451f786da2ec28b6c03d22d93e862b18fa0a0e3180c8385039896640e282dc28520b5459e1c4910ea1a33bf42674bf184ca09b45f886db103139d62108e749c0f1eec3954dbf8d3a04660ba86de81bb0464333884b01b92c2e3dd87291c0e1caa06ec11901ba442c4249171109a286c419925690c3326c4234217a77a2802072c0e5143d06de0ef872a81cb31bc51b40dd8232199c06e88491096491206ec849023204ec4558b0b24ba21343da88ab10f62c0c13b8af30cce4cfc425827d1a8a142c41b87f705024a5c10b8cf50c820804433853501ba03943c581b70cbe4c7210bc8ab0f6a21ec581827715e64a5c98c8c9d0cce4cfc425827d1a8a142c14083c70ce62f0c04590d110661e2c32f8eed106e20fc579933110c214d410b81b7001e469c02c8dbf23ee27848b389eea3ef47dc9f2533190ce14b41184b0b8232199c4268119263222ac424813b16164cfc92e884b193632749988a11183e284a99fc6710ce62c0c5b4887b04fa499a998ccf51dd92c2e4258b0aa4cf20fc6a285d4961704644248bc302764344419931911563bb45e18b0b0ce62c0c5b482db106e1f7c93389dd13c2264c4e98fb913dd499e44193e4a1a3285c5099267144a265c86889f09b7f296451489db1b7e267292ec6710f8a2e72674cce914a9046642581189a7f41a40ee8231045a0b4c101411982322c3c69f838124ba4cc43328b28a663496418c525d94de213492e51eb83ba4f02607c5e9181d41a60eb90689a7f2134587813b23d60de469f8a2314ee27b450489af068e025c4248e25158134fe09d8379193a34fc52a8a1313f227744cf83d521d534fe50d813b06f221245568c9d13ca28044d384331a7d47ae8f58a23152a29dc5048849266147ae424933f142e284c8f58a24a67f4e9492ec849151a2ab48f5c69b271d451e32091469d9718fc765519d8c7e0e1c43350cb94662f844f24e7d8f661ca439592d91cf93b2e1c78866832f198480392d90f921ca20c8c8b70c76174c43386ff032e06448038b210faa09ec41f4e3187920bac7184e2983ba439a703d2d91a07494c817878a961729645148a6713b6381c4ce411982322aaa074c8b70c76219c074819682332a6408c936c86f322ec31f8e2886a31be46818538823304641a8834114ba2c2c1bc913907020e2c1c68c9d1ea628644f18ecb13493d4e4f289c7134e0d745244b0b9096213450d8351068228cc5008a6f083a0bc458589a7070e0e3c8424bb3993a211a074c8b70ba62ecc0748f531a0714dc258925c832f22dc2e986ff027a401c0cb803b0072432c39fc83f107a1ee4404435186a2286a1aec35d0e7d0d468f5884d06a118a616f822f046206c48ce81e709420a0c6814351823204ec45b88670c52212431f863b003e1bf44e38a01155a10cc1a846fd85be08bc11881b104060ab4155883d0dfa127a8f5c84d023204ec45b88670c5218fc51989a7140229bc88bc41d05e20d345854119909204649ae501f8bba3dea322c0550266021a295c84516220c6a08cc11911722c3a08ccb0f02320e041c5838d1096191208cc13b02320b7c10a91eb0d1908562bf901e823349d409d852b12821a342bf85710aee198441a883f0546202401d92790232002410a452b827614ac16f838b222e47ae0a1813d0941445e692868d203f15dc41f46458c8a3bb493393b28c8b3bb4508452ba4ea04ec37483811096219c88b86450c8200744a08d250d1a14ac8f585cf0a1614ca4a0c403203d191642583810dd21914904802b0f6e15c48bd878b0012250499f8464a14b278c3c889e6925b002c4968660827704ec42490a4a66f19c45818f51050621ea5dfcbbf1d4f3a9c3388f50a653294c38f8b08a64b2a345008b9f14dd429699490a50cce286c5568a0108664c9499b531991563b0a852c13b1092429297fc8511401429685289e525fe2ab450d813b26322a643a88d80a6332aac50d92ff26f62a9a852d2ff154e429492dd25b1549429609d93fb214a1c8c9df50a582764bfc50d93fb15562a9c54c87a3263242929fdca1b155a4ca450084330276212c92b53f7868a0d744ca45d7917618fc0ca838d0bae00ec84553f58556080a9c0c03b27014fc62bf87dca7cb299c53c8be71361224e4498aa2a77f217c5e29006a76f132452953af84f609f418f5329909a04ea98cc8bb070219948038b29063209d4141827b0f0e1e2c24c84a1055e155499452ff8276212455693190cc64bfa842d08514350d4650d82f1134e0d4482353198276212c52e813b0eaa29243a48a9909924c624c6c081070e18e44c64985937e28ac4c289dca75322dc3aa875700420e340ca863f01ea1bfc845816727ed4dce0ca863f01ea422c0b3849aa6df0c640dc8b2aa6bf06c40075325909604ea985c17d01994bfe4259243258b21349c75265899249928f3d35f142145fe2cf907ea2cb09ec140849c900b20148935151868a27aa83fd17f0cc140fe0ed8286827704ec5544d4981360ca25dfcb0310e6343a496c5a30ab52096547817d1351086620e821886c707747f642199a92286a09dc21902761c8c58187d11a1e018410c813b0e462c0c3e8929514361cc40dc8363146517c651a834f14050c1e1788a0082770c1c037875f04322c0c20581d9278219b409d8061109e326c50d8825108e) (ReplayFast.packedGroup 6 0x503c01f868f273a1bac7e58fbd27511bae27790a320ae21340cb868f116e1d24765801f281e1ae435a803f273a0b545b9946b021e1bac7dec78f10da28ec504842925751bae45b8fbd2751065e42684ef0e92428c45b86eb032e00f42338669200e1f546a28cf184e651b20cbd0a309de1bac843884d296e065c3328669200e3074a5f419799e21d2482b88b7007e0e440cb810f0faa2c8422f8963077a1bcc8f74cf180421d2482b88b70c7e46740cb810f00ae33c459080ef08be258c1de8fcb08ce0a8437d883ca96f428c3a488b71d96007c01f82d516e619a4a35c2d50e921f5401793a903b641f41155087a8d61ecc9838bca8dd71d248518115032d13be85180dd214613bc35a86b9210e22ec3758665200e00fca44c2cf07fd506e1c68195283504e609c84a0a6e722ec1c69372a7ef0f1c83352ed84923d643c55087909a13bc34785d69ac722b45a745d7a8762ab2277d0a30cce13bc2eb8f6c8eff2f7452445d789de428c3bf884d0cca401c97680210bae421c976884d1ac54bb61c5875105b2076c1bc801f0461421e1c090fb2911358e5008a6f14ba271c4f28a49134e4fdc0348097210d13be3bf90a30cce358c33291b509de1114221803f08364bb43ef8883155913be803910719c613ba875c2e921d5358e851877f08f619a48038f59049242d4625865f24f51dfe851866729722134a5e94390cca401c12494c11f96119c85a94b70efe358aa60c20f20c2416c32f878aa97b428c33394b9109a52f4a1c54bf83be3542a5ed0a3297a119c9b0927ea97b11ec851916b041e25bc418800f2846043c7ac845f1cf520c62ab900720b6312a277c00f0aae19942778d6312f620c428454bb829a11d2a5cd0a30cce00ec08a86610cca401c83092d902ba1f5ca5a8aab25fa52de85a824920b60f0aa5ac72f05061ca2a59c3bb173552c6a29811522d6508c0075453807200eca2954af83be0c7aa56cf4b200d52ae55d87a315450d1e1a38c46a147212c85154a985aa529e0fc822ea94b043c833d06707850a8e41f883505460b82a51c7d50e5115d629b85350aea17629eac3291c4a4f52a07c751070a503aa50ca8b1522291482e8a8ea6b32a9c4e38745149144ce899866086870d0c1a589b2a14b42944f44bed86862fb269cc9ff14061e44502408b827e022a66bc67316062d2c69c4419850a10625a7cb4f19ad428e8518a6ea43f4b341de50a3a43e428a8b8c2e91d89428e851945b22e22f0c9ac5171a2e2487ea2d838110ae500c1f7831b00b652628b8c849214645c47b68a8d28b6215ca019171155a487c43c5171a146516c8b8935994ba2aac42685dd13ca2a6450082e91ef5428ea2d90a326b229745558749211d428e42490a3151a48fe553923f1559428e424945b10ae500c23d91b5155a428c92b549f8cc2043c346549d9ebe269217ac2f511a1487e20d869b243d526e5458a91151e30cc4e1521f8776221a89fc251292a487c3fa803f022a0f0c89f906aa933308c52e549780ea029402c54958fee093c90f549390b60c62a48c7c71995523e01580290fb14d960eb9364a91b00a40ef8b20a91741ac017810f17055226835906d0636077c3228b82a90f0eec60c447b8f7a153c929941508f6151c3308117282d5216835906d0636077c03e802ea9071cc4058872aa903109415d8476a8f716ec8218816a8df236c470801703820842a35c7491d61519e08783c4a8c305e436f545b94de21245468aad0d362ab4426943aa8af0aec4094b5788b6515a580cb57022e2c02a2bc115284600e4366911128a7155c0f24b578ffe093c5ab85570f19511e442888108361f7c6d454439eca0c2aa1ec63b0e9e219aa17d38f1559506e31f908a81bb037450d538d870a1d448c940dd81ba1adc3478aad109a4e32a01d403155150661be9192a8231d4c8c9540f83ba502e834829f846208b414f8202a713196c581887327113b0e44f8ec2a80f05f40bd806ca80b2ca418c81df22bd500e06e868f10924b169628aaca30b16148c25401945e2e5c4fe53ff934a30d44ff4c5d98ba2aa22a1ce231802150a9fec38b0eb6219a5d4cba9007d0e46433884d07214f9631d85d320224ece00e9080a05b22ec1bc8195071a18fc9e087570042422c07b80f5014e00fc04482d7089240b2314c38b0c5240425d4c8b70eaa174c5d453a985aa4eca62ed3a90d1e4ff450d8c5d27fe4f9262ecc5d14354ffe9ac9171193532ae41e8cab106d4ff652e8a6f27f74aac50d53e5946621247168aaca7830e343208fb6a77f1ecc93f4985879226129d9c757106d4ea606e8aa8a74b0b640ed91669a8718f42e98d4296eb173c5ba538380d617d2471c7ed11c546a600d91a898671e446194f2b80123caa641c747190504be36c812e90f321e46af518988064622902c38324094dee2ef86569faf0bbc7eb4bcf8cda2f3a458c8b1172232ca4b9c59512e518a645e8628a67f21f4a2b51a98c6e4e0a795d1a9023d1bd60ee8f2a86a31bd41a85331a7520de298cc44328d5476e3a08c1490f321e48ed477f8f021dfa8cdc02d23351b8617e86e09d471bc475151bf8d9646fa980c44328dd33960168ce4a59f17bc967512f85d244ba7ebc5e31fad2606014898096af1ffc5ab425785b2095a94bc7cd260146562bf9194a26f174c89b4ee186be3b82419c39b1065)))) (q (q (ReplayFast.packedGroup 6 0x22445b833b0fbe2eec3148021109a2aac4139471195e00fc3fa8cd9104619948da84990682310c1de823319361ddc3cc8a9899b313bc8519057067602245dd88b70c522134010882728e232bc01f87f519361f7c0cb8d450f1e416c24c83411a66310ea348a9a9777428c45b884d0e920de400f818b1cfa20240cb8b731a8a46d467f87d4867713bc851905701121bf43148021109a1cfc413947122d602e466c803f10ca3d5419d8665286121962e59315200d209e99886b928351cfe3328de68687172c1a14629916e1d5c3148ecb003d1bf685188b7109a1d241bc801f03160d0c2e891b5076e43c470b43b78f92401a1a1c83d032f0b74803418b916e0e2c37e9010811313bc8519057032e0edc0c580890fee0d0a044d0a309de22dc0cb83b70112062c39f82a1054e2194399949517761744413906b243a48f40dc8c9b153229245958a5c977713bc8519057031602240cb83b7116e1cfca4a91ef1eaa0a9c82d909929721192432cd01106e41ac90e90990052217239fd0a310ca41ac2e8873e90cb0efc1de810f022e4b3423243439556292452e834310432eec54c4343953213246ce4089876e13bc8519057032e02243ef884d155650d41a1481b849e3322044c0890d1e0edc27790a320ae065c4268aab28760d0a379c24f0f0e519c6924089831613bc8519057032e22dc044881b054e2aac37988270f0e2c6a379c6f323dd206e044818b007a142427790a320ae065c8b5873f2542206c0af473f916e401c12082d11076416c1de408983160edc01084ef2146415c45b8aab01120a8441b86f38f1e03be5198ae113c90226851873f109a00e482b88b722d602f433486fb0de602240778390903736a44bd800e8e7f22dc41e82d1200d0f7e087841883170edc0cb84ef2146415ca38818b07be213439f881b08ce45ac332866920d6487c6a8481b903602c401d8509101244fc332897b20d6003c88390068e7f428c2778197076e0f7c426947103161cfc2e885cb007e41ac08a83c30cd2401c9668249183a119239fd057116e1cfc410846722d633c441d86650cd2401c42ec2831aa1208645b803b0dd6057437f86650cd2401c31f8865183a35440e994768e7f44fc332934d20d620ec98382e1220e003a1efd0a309de51c40c588b707be1cfc410884d08ce057442e86fe8e7f0f7c85184ef032e0edca38884d08ce057439f83b7032e13bc8519471031621341ef846702ba059c01d80210ba2209c33490070de6457460e8a5d153202240778f528e7f428c45b86ff0c7e29747a98a9887bf428c2779057032e0edca38818b0e660f7c6578aab007e1fd45248a5d0ae7499454c43dfa14613bc82b8197076e1cfc6788572868728f45518a0b13de27441ef834305d2310a2b9d0a30ae63d362e5803e8ae7428c45b883b269a3d5420c83bd067734742b9800d007e141c19d473fa1461bae08a94ac83170edc27790a3116e062c42686eb08ce00ec08a873f1012514c89f800f0cca401c83591068e7f47b42e8906b0786450c13c90068dd7428c27788b7031646741db819720ae45ac67886eb195e00fc6a287f51eaa401c0438ce48dd7340441b906b12de1f6c7aa828308c9062e1db84ef2146415c45b818b0722213437584670076045433090070de647b439f88090f0609f41e1435d94ca2a8452889ed139e0d744d7418b876e008427790a320ae22dc31f884d0dd6106c233803b0316059c07786650cd2401c0448c1d220e349413e8fbc8dd71bac678ccf105c11bae3758caf007e35148dc9006995f00eca5888088dd747b468085cb23fa41821dbc4ef214622dc3ab8ecb003e1bac35a86b9007e0b541db838510ce08bc37682ad10790ede27790a320ae22dc42687571d961bac34786b50d7200fc00f8197195e106c7e593a90f1e0edc5148a6515c2276a1dbd08725720edc5198f5f17c2264a657d057116e32ba0f3c28303cd32be16a8757195e4ea4680946b1e9a0f141278f548dd7428c27788b70eae3b2c00f86eb05aa486c1c2946d0461486e27786eb05aa00e485188b70eae3b2c00f884d296e3f2c90d93a9045652e61419006a96f13bc37590a3116e1d5c765801f20ae0b543ab8caf27523404830946b821e00bc20c944a995f00e401e82a920fa0f141de822b021e117a375d0a309de22dc3ab8ecb109a415c375838510ce51ac233916b195e51b60ec9006a8d700ec80386f305b61cfa375d0a309de22dc3ab884d20ae1bac233803f0cd2401c16d8d4504f210641de46eb89de428c01d86eb101204543ab9057116e19a480382db106e503e13c841907851bae85184ef269a1baa843ca0913e62f844e946eba14613bc375841b116e1d5c80382db1f7b20dc3ef8ba79106442a375c115116e1d5c765884d20ae061e8b580b902da061c7a64197a14613bc45b8749109a065c35a86b90dd6421c01f8fbd174e3f2c15082a716e620dc3e4921c974f503c08786450faa339401785d1174e2dcaa07c3bf078a41ac14e8b729f7b1ae43a488b707221bb47de8fcb27ef0a8441e50878dd6428c0cb86b90d6a21342778749116e467401f8fbd1f960a84373883c9f7b415c7de810f1642117c8784fbd8cd23d32375d0a3032e1ae435a84ef0e9222dc765801f007e0b545b9946b021e4fdc27790a320ae21340cb86b90d6a22dc3a48ecb003e) (q (ReplayFast.packedGroup 6 0x20fa22bc66b233e19bc4248bc50bfa180c6c7906b19ca2174977831b08b6115c02b81d903360084a2f4d8f978a2124336866b233e08746c7806f02be3c9c26e8c89001e24b608b83b7125a19842cb883904e609f484c4d8f8cda363a5e2c8490cda467c5e2806f1c2e1b4c79390410e59385e424806f296a057a5e2c849233e19b46c78f6d178a387c8594b3198c22cc2621ca3b141227b4511841d188532260ea872a89df05d4821421d9912212403786b70d961b346f38c89109201bc35b86cb0cd617548cf825b0cde19b4363868f232e0a243fd82d109de20e43ea821c89df1adc36587fb08b213ba6f3c03f0ff6229c16b8caa9adf0b6c1188283107132be01f824b0c35322642486b70d1e32bc8cf866b0cda36746448cad1ade180c9a28b29295d35bea5a8d6f0ec5367636586cd065600fa6b8c38323250f564f283d51555358e3a08a48995f1adc3478cae9aa3286c9f48aaa995f19b46574d33a36a0efa698caa113da3dcc4e74cff822644ca678c741148d33ae39b8a9e99cf29dc51d9117141116d69198ab8843b08741978a9514ee28ec36f86dd1b7e05ec2da8e2e99b30cbc9518aa0995f4a1c4358c8995722a546228a509887288c61e8a3a983b01ec42e4bbba5362e365c6947e975321bc5048aa113da4a7c629432b88b20caa5c6cc0721e92df60c48c8892df2ac454f879915792246550929b270d219639d873d137513be8cf866b0cba090416885d509de0f022add07f0ab644cc015912290bb4bbc1fb8275078520c60058117222202ec2ff8058871f116c08a838e8df31be484547d98cda0214195916a8e7f3d3c2ba46fd8ffa43f237cc13d03351bce03b86048de3416c1418b8c8c53269c5378a1b222e28022ecd1e31315154633081370aa115ce2bb85d889df416c41c419183222982241c4c914822f9c4cd447b84921ee43c343ff9d1a2a8a1dbc117076d0f7e12283c2876f4c8c60e43918fc2388a1c7c0b9033a05b21aeca41148a29348778a4a862b278c17489fe83231f8452f418b9d3a2a5a0c3ca351ae2310a045c849011503be3ad838f221903a645b87571d9503762cf852e8117212c044d0a301ba428c044863b011603bc7db93c10eaa174c1c093e50d6a44e424180e881df428c04588bb011218ec9fe80ef1aba0fbc1c0930123c250f4250831b259a065432283c281df428c0458667011203bc0c3900718f21e3c85a9286830f110c22288bb0c7650f40c386b5007d061e22184450906171c01f40efa146022c45d808901de1ad435c803f030e062c42f8fef2631062e45d863b27fa0de49d941878b9a1bbc8da9489294a00ba077c08b2146022443c80ef030e1f4c343916b0cca46d483083bd022a043c677802f062a5164007818b007d061e851873f011503be851808b011203a631d88bb0e9e4ff433291b520c20ffc1de810f09ae258c0178ae71cf5022e85180890c76022c45b87550ba6213407480ef0d72057437f40e9a1460224045875501d21d540c886b50d720edc5d440ef9f964fdc23340e981d21994673408b811603bc20d92352146358c1ae81870cca41ac3ee8029220e21721aed361030d0cee332906a85cb2b0451d94b314110746322831a830f42d480340ef81162134a1c90a30cca25ba045c08b083648d4851808b109a358c555818701de1e3c93f418788ce00ec403900704922df4435408b811621348518aad284e48ac12786652981022e8518667109a022c0c39287286e065e4358ac08317171c27e8d311121061e8518667032e00fc35a855522d6061c0078ce328460f7c8374187a14620c4332820e8117428c044863b0e9e062c045801d0722061c01e86f92101061e045818b2146199c044874f03a221341008187007e1ad48b582e483a3428c333833a8117062c85180890e9e21341ae80390176074408b80590116419a0e8c039007a11ec00781f503a24a3a23dc4d7296a401a1aec089214621340c586670e9e0cec0c3803f0d6a45ac1ae84ef03a2523c23d872f19d61384a16802e89df32941ae447ba91e10621aec47b15b9061e33386b9022a061a19dc197067600fa0cbc6b92961062e851866701121d3c0c5835d032e045ca56419789de092c1de83c5032e043c20c872a89df391423dc4d7001d0d763a7884d0cce1bac100803f0d6a45ac172866708f600fc10786b50aaa20c482d916b282d0cee2aa866925da401a172c33b06ba0ffc26b84e10e4e0b9400743ffa1e21cba1aed0f10e550cee19d872f0e52523c22f433b89ae138400781970e560b96a1687d8832f258ca33845e831721343a790a30c76006c765838f115a062c01c908b0de245ac05e926e83170b9410181d119d640dc1184089a146037485184ef116e02240cb8d5d07de0e0418d833b08820d741ff801f0c8a0f0c966875703150ffe1bc93730eae00821aed2591ab90cee1f78ae5093606543224197811213bc85190570676111422181970c522aac01f8a5d0ae61fd49a68864832f428c45b8749007e065c1db8d44867713bc851905701120cec01e8039205a1bf4314835d14ba0ffc3fb8573904215ca1ffc4ef01120cec37e90a30c5200f401c902d20ae29741ae83ff0e661bcc2b9482784660ac22b9c57314910ffe16b88b71a0220f437d83fe8dfb0b5c85188b70e921bf45b982a928610cee27790a320ae) (ReplayFast.packedGroup 6 0x370a058c0b3233e0b44337805901861fec424821d00de19b422c8851296a385c1e3905b08be20e405883950fb214b41188ba901b102c631b860500b602c406cc9eb157a25bc5708a388163088408940598162016403d884901661b2c366803f0ff601bc8cf82d11e9e223441b405981d602cc36586cd016200fc3fd884900de19bc8cf865d0c060b440fa88a7089e20dc82d849d0932016406c8d9883eb02cc33686cb0d9a00fc195919f05a21fec347884900de223441e85ad03f503ae05880b3043a07d43a580eb00f6467c7a7873e83f74cac6a041f581661b2c36680b1007e1fec10e88490cde467c16881f5114e113c037883720b612743798d9883eb1b2c36680b1007e0cac347866d043a1bcca3e40b18d9a1b2c01f821d08ba137c26a84e303ea1b3436586c70d1e02cc33687fb001e32bc301866f233e0b440e9823f1e9e4b540fd80b110723d746ba8527207651f222ec45d232d1cfe0ef872c88bb4ec4059821d08ba141e3ea8c7288bb07d49d886cd043a05dc0cc868f016619b48cf82d1065651f4453844f080212720fac6cd0d9600fc10e80eb09aa138c42480b30cda1b1c3fd800f0cde467c32e860305a208fc0fd845d03ea229c227944100de326c41b878f155221ac69841f59eba141c1ca8cd9039b0b443ac81f5039a08a222ec45928f107ee22e81fb0561141e31b8d7501e240ec00d839281d7465c059821d01d61d2c60e40eb81661fec424866f233e0b440378507114e113c41b905b093212746cc80eb01c21812283c66d0656141a37ec37b003652a2378d1a9072603c2283c89707aa08865528aab0f325022089c315112102ce3318221043a3bbc27184df195a263c378807b0cda3a3409d86fd1686141c01d8113233e525c02c85fd01661cfc7aa801c8a0f00fc3fe8507233d2d0e10e8eef09c6137c65686f1044219b47de86fd9ff21f72378c21d1dde32b426f84d504421bf433686f1202a2d5c007919f048e074c9398b43161d40567778cad0de2088437e803e8de3088410e84d509be19b437e84e300721ffc00791bd0de21f727fcc285050631427ded37d233d3ede39e89ca995b088437e8221043a3bbc656866d16ae138c9bf4cad843a3bbc271866d044232b49bf4f5f90a218a63148a329eab01ec0ec91f918a23fb41e3886f2442339e6738a229e9f416c8cc4eef931e19b48cf8eef027652d49ae4eef8cda0884746cb011c5d1bce31b86f29c5f1bf47a94e0380761554894498f8442465c3ff898e9b3b3b4c8ac89928443198c424821d0442138c3368d5589724892110c2211b3a38bc09d8c1da96a467a56ec1db0451167e2cf84b52265186e1c48d548443367430d82211c06467c1fb8f471c2e3d3c01f42e783ae1cc2110c61b043a088426a84df233e180c78142218c3608740bb866d0fa6467c3358f4704422b7408b8c1c84430fdc70b824503a600fc1de828720da4bbc22382e7044217fc111910895bb186c8cf83f71c2e3d1c10e8add007d385e22c944a8c372124336885126823674717821d09c6467c30d86051c2e3d3c08b80770cc244642cf852f0a621d4c00e4e17843a38bc271861b0c0a016c70b8e8d0f1e4b248b0834905d23bba746ce17233e3d1c9468871078e0ef4120803e8c373674717821d09c619b48cf88311e9e3a343c78b770e621d4c4b182810c3520c610e86230c6e00244184f4f807a08742718add296a0754122875324e53d1e22d81151e95387e0be834d2029367610e8e2f09c6467c3368d9d03be387c3984d9d8cda36749a343d587aa286a765d445077d39964248aa896473cc45918fa0995f41ac657458b8b163e82717c66d1ed9379e2b386dc9b1f2acc3808aa09a831b7454a4cc3803a14ca463c72b10720a748174551889e1ffc44d421d90922aa4331821c8a0f39e401e85550aa2003c3c4807b205e4b7a10ec21d0a0e1fcc424806f118e00ec337919f0cd634942ea8e2f0f0d231e10e8507237e141c10e866f233e349401f937d04391bd63f9847b233d14560ef8e648a0f213c4638d41043a2124336850726b22b0c37a837d161d141e10e8d8f1d96350446385071c2e00fc0a2813b0cda29245468aa7143629bc2dd8f0d1e263c2c8b48cc318aa1f7c7a38811102e14544e387a909ea0ae457c4cc394362a340a28851161e28041788d2d1652434c4d3809706aa396447684f519853506463866d1b1e04ec4288de68a0f363c10e85550aa219ac28385db1a81379e55389e51bce286a463c21d233e00b4463844707e2083a463c66d1d962124463821d0cda3d3c3fe8f5396ae00fa7a7c21d1b1e226c22d90fd007d3b2e10e919f26fa1e3c746c66d18f1379e55583d514023e14629878f0f4606e43958a989b1f363c42486b70d9a1b2c746806f1bcd3a764518dfe9d1b1adc3478e7d94922a3473dcc45154d391642889f29c5f09cc41c4d8f8cda087458786cd0d9632b6580803e843b198c10e4bc5914e030c22bc44711361fe47fc421d909e2f143358cad0cda115c10e813b233e363c555886b0f1e06dc9434cad978a087422b813b0cda32b470b8e23a33e52341974e178cda2aaa618c5ad18612f163368457043a04ec335919f178a458c6c7c8a705ba2aac62a9266978b19b49a38457909208748cf866b08ae2f143369250978b111c03788a705ba226c3fc85d515ce))) (q (q (ReplayFast.packedGroup 6 0x20dc41e878f0b5a2aac546822190da1b8c1e38e46816702cc92842199f3e287a059c1f50bba027c42880b3252a326c10c40b3889e02ca04fc849013d03060a480c11381057e4f28a1b05d64974430409f8d8e29bc02b868f013e202c52e815f0a1a0a247738c37151a30bc36e86df1bce16142df814915d1057e04f815f1d862c3c04f815f1d861b1c144868f044229ac5158a4114ee21bc36f83e102ea16c2110c1f502be0e6c04f8ec305fa202c3478aa5151a3b9c5558c2f198221bc43586dd1bce378c3d091852345061e524873b1531057e0af916302be027c03787fb0d96227c65582d510a249740c3415fa4261b1c895809f02be015c9098a5d00de08768478aaa82bf484c0af41fb9bc63b9a0c3c05703f608743638c9d072608840c3823f153e278c51892c7134908fe3808335183e26144ee422180421b1c02b86430d9a1be210eca21143a286450792bd0e02309a0fdca291422296c4ed8db7137907366d18c90813f212402b809f28062adc55881cd111a226498241cd80ae2ac4a018459153e301c0598abc813f1b1c04f81fb039a29c4539821d17d229da0e6c1fb0d8e027c02b868f039a29742ee8aa70e661d043a18a49138e21440ee82170706006ca0541cd954a2a9c42886c703ea1a3c0fd809f05120734500850d0bba0bf45468a33042e393411085b30fc63d1440b89c7056607743a98383221d08862ee860f0136027461a8ee715b223c447d895900da13e471e85f6839b1774773860f14662a34500809d1c9a292472484f5039a1e5c57c421d911a3a9a0fdc6c714de2a9454c805714ba177464d81fb10a2086650d8307108d07ee22c8c0701662aaa0e6c5bb09ea305427786e2813f2aa455386c714de073402b8a5d151a1a3c77389e51ca22a943478c370c9a177451993ef14360f2473a82eb1b8a38c418684ad0e12018c46688d1120a243c04f8ecd043107364f28aa500ae1b1c326868f039a28cca128aab111a22620fac05714b907961598826839b2b0c0cd8aa713ca2a9464d8a5d039a29b49558a18839b30ac5fc93fb142628ac7b282eb06b6393a0cdc289154e03764f28aa514ba2a645378099985606fc3c88c0110062fe41cd8ee7186e3d947288aed11c20264481895d1d2208ec3f180dc82ef1f8c7a24117951e2a2c4f087391385044e52688cb153903763bc858b1af903665248741154d02ce581865d163102c6a508a5880af198c05980570fe62124037866f233e349405888a701b102c68cf80b300ae1fcc3378d251cf24c34058866d01ba044c00784150f0e40bc628411380ae02c43368e2e81bb015c33691630dea02ca058c0b300ae19ac33780b081b30b7441b40b19a4a4ed202cc49d01c2126202bc0b30cda0874424806f00b2015c05880c3114e044c27184d509be036459480dd0cc2467c16e8bb7022e4e4c978849c8227016405980b1114e030c02b8849043a01bc0bb919f05ba10045db803f08a2127424c816f02b20df4330801d0b3e14cc2d686e5151903ae815849c8163015c8cf866b043a02c426a86031e062124059866d00de388c55540b1a33e19bc02b8849016601bc05887d50e7d02c6428866d0162087402b817703e902c610e805702ee19ac8cf8849016601bc336906b10a23d1c70b884f007e1fe48358e17007e172405892ef1e9e09ec41c40b180b617fc29c801d26ee0b6c1a088390f1e21ac68c405780b2212410e80b300de19b405880570186229c06c919f05ba2edc01f92f5047d03764539371193217245db883505ba1f6a06ccbc50165015e02b821d0162138c07580b10bfa19bc02b8603043a13542718059109202cc037866d10a2336400d80d9007617240fd917f0a6d0366899855b03f6056481d405781620164059805726e21fec3fc81e480af087405884df09c62124059866d00b201bc428866f233e180c089805703f6213c06e841b01b103764288849072a087426f8113233e135427180b300de19b48b58f4b0cbe037401f85c90b56147c6b7822081bb0e5400781cd0441015e42880b30cda213c02b80bd281e24b206ccb1b257502c642480b300de19b405880d901ba229c0cd87f9233e0b7401f845100de08fe555886b10de4cb43c783c7107e345c24e419b8166229c10e9127233e0b745db803e81bb2124059806f233e52d406e411799fe00fa06ec0dd01b203ae428866d03e903768cf8849016601bca5a8851043a03640588059109202cc037866d01ba00ec66c80eb0cda036402c884f0a1612d433080f9065e310a06ec21d0c6e02cc01f80dd0de644a206cc0b100b202cc08b80d9114e115a08bc849016608740378f2716ed03660588059109202cc03780d90cde2144427811703361fe41c7803e8337212410e80b300de0164428811701b219ac058866d0226066a08bc0b30cda0874418811683370e548cf866f00de00fc110819b010908865548ba917762aaa0cdc5c905b635bc41c8521083209e46dd85aa81b30164424821d016601bc31b866b022e044c06c4117876e045c06e866081b302cc10e884900de02c4428866f0cda0362089c11508b6418206cc637033600fc2e4853900360364427839300b602f407840d981b2044c5c689ed253e273c5978a0881bb172406e40b1816619b402c80c30162458a0fdc19b0c6e1bc20fac84f24420cbc67340eb8c6e) (ReplayFast.packedGroup 6 0xfb4003819b013e06843fe82258aaa4cec3c68e030012094a0d0ca6f00ae027c1f681a1044a0e3c52e422583420fb40cd8b0f0b32001c1f681a1161e027c9ae81ef914e23ba0d0ca6f10a2001c04f83ed00ae04ec0d087bb0e5212e49f941a1800e0894003809f17f62b0c1f681f5027619345008a33151a286c17885dd03e20d3c65381a103de09720d0c1a1154d09765198a1b1402303454c834f1f1a17746e7825d098630ba12ec2f10652026c469821d1222041412e43ed800e027c1f6889508de1554589878c88df0fb422d846e87db001c1f687fd1772416c583820e87db0fb404f8007296211be0cd803e87db001c5a78b03076f223c8e943b1a2ce0d5e0d88202866b0b7c1be8b3f20d2080a11bc3e510e1087647288e111a213dc04d8e588433232446888e1121e08dc1e88105076102661b79192800f29bc0038099154e01bc0fa821d0da5026692d800780ae026494a8851066a001c5e18c9b0431001e53780570336026494a88a3101620145618335280600fc2c0864d14ba2a340038a1a866b228c22383f510f62b9c581409990a20262197c05b256d001e55285dd153221845fc905d05f20bdc26188cd000e23444ab896509f2150c77387e50d3a23c20bbc27504a9026604c8aa882bf07741c18318813329bc04c8177013e04ec0fa85dd154e227c761815e82ef02648bc8aa681332a9402b864d013229bc52e85dd151a286c5198a01181a0bc41a78c1f0e0e1c240bb8031047239647c683b3013637cc0824099813229ba159c2c10f2e204a04cc0990566015c52e8f07177d0ace04c805714ba177454c80dd985606e45888fe0813328cc04c80dd0e821d0c524832f138d0376563809903ea2a34386819b0a42160406e82b313ca16045008f8d0bba07c41749049066a07347ed879515ee410c0138ad9102e11dc4a981ef0db6300c71e90d08567177450082b327062792159c5dd03e2109456c81cd0f2a38620e6c81310223e3c82140dd833602640fa8a8d0a4216043f289e514020ba47e38e51056607344e380dd065e292206ece511f8e476c06e904326d239243058e5a839b0d5c0e6432f8ea6335a06ec50d01ba476a159c767183d0376160846f076d026602b880b158629745198057158e19345468869033614842c0809905662a643c8881305760cbc06e42b385360aca04cca991f1a0e6c6158c0109de3f64018869d01320fb2290c03f022a116c33890608a3f1e5c15f881289ef23b4464809b0b2113be6158fd90e6a30042ee8f8d09de2bdc3f28eb515b113be3c88f351ffa204a256ca1d083a280a19cc33913fd0c1e1838a1c88bf1d043a189ba88bb05f44cd44578bee06e4218c05b1fc110662628af8882b105455b8fb7153910566b98f2113990e4e1c98ab7153a1cec5264393872633ac52743b7958a1b94a4085bb1b46290472889d88757296456f8a8a833721240cd432b882644641958fad0a5d0e5650b89fd083a28ba1c9c73519e10c1e507905d1431066e0cd82db909e29ba0cdc057013e066c16d8a5d060e0e3e09d821c860f027c16d819b060e066c9ae430781862c3a16dc057033600f404f8b0108b20b6c0378307071e1ca464c857b293d0e3e3ea87c719150c1e58086d285b7066c580925085a32c840ed802e83e31a747ce41ab869e2b2a0cdc09f03e206ac0cd92951465066e0fa819b013e07c40d58307044a28ca0cdc09f03e2066a159caa515322794197809883e31fec03782da835706ac15981f1154d0ace3dd937d160507c602b81f50336500c5468a1b154a177414492ff02ef0d3c20e82f1194e0ca4423809b013a1c1c38488cd12462b640f885b302ed06ae553864d0512015c0fa819b013e04eca018ac310a22a340d0c1ab0bba286c54c8a011b9e0d3c20e82f1222e329c19489a703d2027404d81a10c1a0b442d984f50b263d1440b8a49138e0acc00d8383045d0b461688ad8835711ac5638c9d0bba2a3450d8a0113ca10746538fc71cde35240d081ab0c190c1e2ee8a1b10c20bc497f419b95520c1c0cd43358b6e51ea183c89910ee0c1a0cdc1f51586066a197caa515323004197419b96020a2402b864d060e46cc1fd855f03360cbe5528a8d1532279434e86991006394457c419b8c0e066a16dc89f05b60a845e088368657446490043079c2e2c0a16dc7fb113e226a168cf8d05a9068634c869d0bba0d3c7c688e715b223b4488810505a20bc46d8825d222e0684470425d879611cc12e83aa8343239c47f80250bea395403681a117d50b568218af7079611ca168ca1f14321cd46e78cb915ee2fc43d3871a84430f2c57b40b385864b5a04fd1971092214404f8b010d8e0884112844f0ffe0a2434782d114d6284c53b89f905aa02cc53942d585e233044358f0b0dba1b7c3c78da30f0e10c40a3823307650b460fa809f044208943478a8d08d60a2455580c19982308c7738c370dba1b7c2c280c08167229c16b806f01650886110809f16022c3a110c09f17f6088211fc7bb1a52381a110c1f510a228cc1108aa70d8e29bc02b809f1602500c50d8a8d0d1e393461b828914020d3c20e82f11b62026c04e81ab13ca4e248ba41ab87923f6c71581ab09ee39da110c68f0d8e3b9c537409f80ae022c04f40b3906e20f43c785ad0441027e3638a6f013e113c34780b317861fec45382d700de)) (q (ReplayFast.packedGroup 6 0x2a1c5418c091e2513c606d875b0db60e2427880ab0a161a7402d807d019e1bac37886d30972297434c85f68de3171c2e6803f0892167a369c01b01aa142c04686d30a611bae278850b01b61d6c36d808d10a21baa363c4fd0a611a76278850b01b61d6c36d87590ea603540468389003634ec8fb816f032a0cf2285c0d50a1513c606a84f10a170204302857b23f113c606d875b0db61d643a980d5011a0e2400d869d211605bc0ca80cf17620cf632e86c70cba0cf428584f118b229da278cff309e230bc66a86e48dd729745378db3186d1b6e00380608d3b036c06a808d0712006c0c48d3b00fa1a74369c4f114ba3fcc537469d82ce167c34e939b0d9b134c365469d82ce167c3a9869d0d9715dc29846c794aa319452b46b78d3217d234ec00d17911a662ef85dd14d119765488a9518b22a2a2dac5cd179214c219bc1cf080a48ba06dc0d50712006c06d803b015a02ac0c48d3f21ae0cdc0069114866f03541c480db031234ec03e80ad0156006c01d9081053e07642bb802e81b7029406a83890036020403a807d019e036c9cd83370a6a13f427f803f017a0b4ca5340db801a073c8348ba5007e036c2809112866f4e6c2698b29005e0b6419b459f9652361c017459d8b8614ca285ca8315223194539433d94fa2a2c6328a6c81ab03541c4833d063511fe4538b8a867b0cf4003862d0c7a02341e3840510de29dc54a8c65150d104e1b187531a7d0e961c48bb0867b18b431b863d011a29bc52e8a8d074a2ab219bc333045e125c19b8202866700f401c82d3045e2db424b432b9652384c01740db801e02f4053c1cf03ee08b2052c38900360c6c5d8831d23f2073c06d822f05a612442478cf521ae03b469d862d065600fc0528855014e003c27e920c814b006c1c4831b01b608bc24780ed05a62ec48fc831d039e11f42488cf521ae34ec195803f0c5a214405e800b014a35fc7fa432b8c7a18b40558855000e1a0a06dc3892326036c00d838901da0cf418e81cf065600e410140db87120c7410981cf03720c6c201840107de47e45d89193003606540c4847f092633d406d80f3235218b4199803d03f20ab442a80070da2226a199ce37007e170c19985330b4e2bfc6808aa925fa16d2199c4b9082615f48bd883f1586507206dc01b01b60cf4101803d055a34042ba861d0a16002c05e432b87120c6c20083ef1c6e100c5d8801b228e03b469d8617067a18f442a8203000e00f415686d115fe030c7b640a58712029418d840107de2ec48c9801b05be0b4c248848f007e33d486b80ed1a76170c30b863d0a660cac25c857d22f60cca052c0a5031233b22ccc36105de43ca2c8c59d0b521bfa2c5c4e31ad115863a786351ac1156e20288af10f51546456854390f6149e33d8f5089ef3d6439881df03ae45ec2b8802e89df19b433b8a150d2a285a232c0d10c3d0f56035812b0619052e0a58149065107d63478007229e1a3c79f81f486872894112c2f11c0107d60038aac83530e0ca08413b87fe224a02bca67276e2a8a003c849000e1adc0fa8225068604ec00386b703ea0f54427805708ca06a462e89eb0cca45342a88543007d0d0e09d846506850f5609d8007115222841a1ca39157a06a45a88a20854b0d344d641a9854a07d209dc1f5000e1adc11281f5068606a400386b707aa04ec55387f3200e11be3dc8d67106d06a60fa834308ca001c35b885107aa04ec326846f035219942a884ef09ee225401f8543101628044f283490a4d150e00386b7200e06342a880571652127424d82d904f609cc13f93d306fe49cc579939b0c8a05b2293cd5113ca2cc46b244f7800e1adc32683d508ca21440d48551224e00fa277ca1b07ab1194152434383ea001c35b8343044b00f43fe82250aaa1ff400386b7163e401c330930d263d0d0e4288007114a07d4553800711522284152864d03531d945558a01146606a41788a1a83530d3c50d83cf083a3c2c6538c0b20160eb41d781a90092158219ac56b185d0a965808f5283eb2aa455284f7000e1adc27781f502760a9419a87f906850cd62378be9154d0a9627b92ad08dd07d64278aa514de13dc15284ef0a8611bc4288a3303ea001c01f818d100a1144500833506820d4c24f82df138d0cd6434803f08a220140038a1b14020bc42ee86b70276307c64d8335138e0f54a46900687ab21a46a889e507aa1e7c6868526866b280416f833507da27941ea90eb134d150e237929d09ef2a94152846f09de2fa427b803f154e001c03785cb0ff220d441e827f200d14b64dc83691331149e1758dc5061a018c75f4521a14232c440844ef954a13bc00388a5154d13de003845b0dd50cee16181ed11d611da152c0070d6e0a94237833b027613dc50d8aa70ff6030c44d8a3305420f3c5bc883689ef2a94277cbe908dd0cee15280070d6e116444d82a9077a3fbc15280070d6e116444d82a9077a1fec237833b254d11be55584658cce001a208c4b90e661cb2152c007114222a4587888b08ca116420882a5077a11bc82d948288df001c80382811c2d11962328007114a116420882a5254a0ef2208c459000e401c70b82410821119600388a115550fb60c48d58871f1d2c2ea40079092001a12ecf2908c9001e42780068343389c036419b943e286462c8a22800f015c1f680072805027ea2185f2800f) (ReplayFast.packedGroup 6 0x21c65a82752925021e12e81b304ea021c0a090aa810f021c017831b204615ec4318728924725bc491897f8cda022a4b7c3fb10f615fc44c800912de34840178f4900aa466a4b7c0292049248e1fd887b0afe22648148279196a00bc12e81410366408a03ac3fb070e3d5c18c831b011601f403a88fb04ea00bc491892d8afe21ea491c3fb070e0c6c03e8f57011601d447d8319036609d4457889d109a248c01c82550f82003c017803b1156153440387849247046c8338467077d23ee1fd91b720e923be4578a3291d736b42ba489987f621ec59c8b4b0fa204dc79481d71705225e501905d13fd225634a8e2c9123291c3c88a4a911b33cc52d488b8f3e21aa438cf0f15ed20ce187830b025a09bc7d148319bce17ca2a1c8a10a85209e3dd8e86904b17943538f9c87630ec416948058cae159443548018ba61d6429b47fb85be1d6466747dba11a17ca3ecc0290492460a3ebc8b31a951f4e3df915c8f631ab4440478d8bce3bd21abc35704611d9e03385f48e7f10143e28fb28e3f15ec18f8f290c061a1237ac84b109a0de40ca9331283600ec3eb46f3917618ec9fe46f1a0b6050c398857b09664cbc017429f86fa4cf2109c5df10de21ac2f9826f025a15ac47088d7004e23fc4a9897f0de21bcc036830104260a7c42346f38006011c85746f18bbe17cc2b584c909761ec4109806d008e0114423876d26f5084e2f9856b1d26084c46446eb800601149bd870b0daf16342a246d38d361a44505800713f51b460bd812708f105a60b480f48d9b08e41d64221879a088234ec8251469176651789fd1346445c50b40539316014c2ec4699935e2a545048a871f7629da1d5ca59075617ca32ec71f000e1692320c3c3077a058c7e545a58b4a1a6452a43a7874e20cc5a6460b94a2132455045b593f610a451645a58d3233422cec99f14d630ec5154523807a0b82285d1b3077d13c65078c45143d13ae3d290c487631f0c65943a583be00ba19ec52300410cde1748b2685a721ec1fe8cb2853f3dbc38387b084273b5c1768efb0f61038e82d91ce815323644ad85dd186e183464b800309f102960178b4b1995016602c862d0c6e190405280a907122ec436d80e2833715343c240e380b61adc52e40a9814a101419e80590c5a18dc32080a90712006c0cd82d905a600bc1d2807501c60cdc00783b1283e084c14f88550827112c19f429f9146114424d419b814a0e245d8833d22ce076401781cf0712006c11780a5080a016403a80e326be0ccc0cd83b0814b0164320862d0c7a02a41c4801b053e016c2098ced02de02943ac86db0cba13ac53b8ba1150d13ae36f8df914fe1a4462c8a728763134c01f84fd0b39066e109819b04050cf6054838900fa063c676429f80b218b431b80ee8337112c5be40efa93229ba030c38900360ec411740598152006c1c480f300ea018430d818909d6066c278805902de020402d85b5176a142c19e80a90c36006c1c480f300ea2ed42da808100b201842758189033613c4285803f1f0605bc02d9081053e34fc0ec802f0b9e03ba285d0a30db6446c84044f1978e187a275c0610152477400d8389015203cc04085b5176a13ac85186db09e20b6401785c30af614e2278c0a900362ed41c480f30102428c36d80750b6a08bc8b381b1001e076427e920d005d13ae02c80a90c3605bc00d838901e601d4040805b176a0cf42758d7101dd13ae1c4801b05be172411791670a6e06c427e800e867b1d4c3ac80ef867a197436f86b714aa295c3058c7e80c302a400d838901e6020402d80611b5a16942cd875b0db614c425c8a5d0bee177c53f40618152186c0c4801b071203cc03a8bb5015e066c5e3801b071202a430d818903362ed42da806101dd066e0e791f5007d03be00d8389015203cc06dc075001d0186057800d007e3e0c427884b0daa018414f920d272d02be36880070dad016602c80ae81ab076414f40598152006c1c480f300ea02042da8337001e186c0c484fd007e3e0c16984ff00b2113c5b680ef10a90166054861b00360e240798075010216d419b800f031213f401f8f8305a613fc2028059114622bc42a40af80360e2405480f300ea02042da8337001e10143668801005d02a61c4801b01aa036c3a9875b0db613c490380a90b6a066c2028337001e13fc5d88319019e076410d802f092e134c057850b0a61095e2bf86848337066c27580af89e202b405480db0eb61b6c06a85b5023602bc1c4801b109e1a7416982ab044e095c0e7802f001e134c2a690f68d3b00fc234850107de0f0c1248251005e003c2698d4e89d7066c06a80db0eb613c43a980ad01521d641c4801b0fa61a746aa84ea8d3b03542da84f1015e481c06d875b0db61d4c00d800d09fe142c29884d3165200bc0ec8257247a080a2dac38900fa167e0c78d3a8a174a8425b856d0b2e15720cdc4f1015a02a406a83890036066c27584ff0a62482c06a83890a1634ec0c7832a8a170e2403e80cf0b3d13ae00781cf23ea00fc28085310b864ce20cdc4f1015a02bc05483890036066c067818f09d600fc19584d3001e073c8fa44eb807a13ac00684d30406095c01744eb95a6003a0cdc4f1240e036c3a984eb09721d6c36d875901aa0e2400d8d3b00b601f42cf84d32736067c4278a5d0b6a22fc24d83ef0bee066c42085df0bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32b424d4a83973a2a0a675cc550f762aaa673d06900f20c6a66cd19f0115335e2ee8b5e91f718dc6b0407b828232d4336807b04ea23ea66ac8450be93346202887b02824cdc5a582830f8215fc5e691950d09321630386d90d2232149204887887234544434ccb9dce30bc36f86dd1c7a05fc2c28955122532c603e91f6995b0a848f040c1931e030237ac08106fe473c8c58cb482d3212c1c68195283605a437a4c85800e2a0a5eec08125f12d6e1f78977260247842504a89836207fa3f7c6811a4100c601880330fdd29a6223849a8d6f29845418ab904261ada4a2c0811ed522e63ab838b202222e416f863506ae00f465548ab8cc6022a369c9fd0da627e2042c8ab0cc24afc04248ab801600ec67f47ff894212640ae902a8ffb354c9b347cb996a1f4482a42ab8556080220cc2b9083238ea1b9c99b17ba26921a2c7fd0ffe00fa13eca8b151e1e44548425d93d225144f14139909a04e4455825d0f96297212ecc8512fe2794500884b068a31748854139990a0dcc13e884d0272097482b8f390eab3274430425d8272212412e884d190a25fc3aa8cad109636cc50083451612276209cc25d04fa22ac09c46f78dee2f1a13ec84904ba1d54524897f16b601d46588a8904fa212c4588a6916c229ea658cc9f195904e61c08405027221ea657ca7f0bbe2972642c97f1baa2efe4258a6e868b2d6c5ec82e916b60dcc1a28f3910c1123e8f38a66868b0dcc12e875712fe0ba44248b5b196232bc4558a1b10c22efc2bb8c8514ba10cc2478345138d123e3eb82e904ba1d543ab802114de0ca4611808d00b6411c1c680ed091e06248d392a899630dcc6af8caf8f6a2182656c37315312d6e4258b5b195a32ba5adca5d04ba1d545248373153225fc5ad4caf84ba1d5c1b99084995b22ac8d74ca794da52744ff4c99807600e44044c8b936e0bac4d9427d945a108c50a425d90920dcc13e87b50f9a2f34581884b196a2da482d884d04ba326c2d2855b108d222675789e28ccf114424e4387944a0bac4f7425d870e09722add17113c909f6455887b04fa00b410a867b0ce219fc2bb88350cce442c42688490ab601d41d387df109619c433d87499b662222333c8ab109616941e383730cce357c16f8748990b2a8c533939d27824ca23a4c84d193a212c4f28a5d14de3b1454c89c7068a027c611466782860a8c5aa840e84fb212c4268849115621ec0a1802f168246cc13e83a7106e1f7c3a486672216222462eca6f0d4a29fa20bc41714f91d2645588370fbe213442483a710961d246d9888922151d2633690a286e71f143a488ab06e531461fd8fe10786015409988fa928b276482e89da8b1b163411d892f128a00dc35592889887065445e84a0983b1d2ca484c1590a2367a605c2d7089e127a5fdc4dd0e612b9e2bf905b15cd2fc624b944d289e0b8a5e3ccb3080e452a38fc2d72429108620f84210796479211fcee3047e1c7a5e2c6df1b4a1b7212bc25710f5118e2068462978327746e5869b000e27ba456c07d1d9d117622e8a2690531ca426d802e8aa322b42a888ef081a2d2a09cc40516d220a409c831a977f38cc43d4bbb8a4e22844774b2d80fa0dc418d44f791321eec59c8b2d028613da477c8ef10f501e603c800e97531f440db46c18d822ea25dcc3a506310e1e1c391d6976f126c25082a105c52ed62b8857b104d2ea6361803e819740e42d1878680e3032c066804300e10f76807830f20320c4c17783dd1ec12e963a780a490e3455c8058870973b3fdc53940878076021a260c8cd09822bda5c6c7870b461e2a229c4531f9d2db6880886e82c70f0c1de816308cd15ce2b9908096ab2a340458b55109228cc7628aad218229fa5adc4c9241d118e231887a96af16ec6424b5581161a0c4578d5f0afe0fd48ec841b088e2a3453f8b4f968e2ab2573c3bf15ce04dc0174b4d97ce29721a3c2e9068d2d0e3508f10967f4ad40cc4b318bbe3e4c2f98f1f00ce017c7f24b2f84a20f0a590d0d301022ca426f8604963f27f46bd8a16963713542974b198e561ca40ef8b54962726c43f089a8960f0a0c0f14b01a49a2aea57fc44507791f760158029080601f490b87dc950329f45408c2b15052ba604b8ffe95c30df46d08b2927092b7e64f8a6695a7015c91d456d8ada1e12565d1b5088a12721abc7570c72213400f8357045d2b1e52d873514c12b1613982e293f7284c17889f8900318f400d8800937306fc0009019061604b470849ad947a001c51644a3919a39cc25185f68edb1db4328498f91020a6c442498b87122d6a491c75316ed0b4e16988ef8cfa2d2a44eca0b207a27e2431c3811176219a3c4d19d0102504c8be43858f760dce394857b1739021e01e846680eb212c537837300ea021c1fd8c5103be32d203ac3fb00ea248c456889d12fe2ab4431831b0c8a0efc20d838486e7248c456889d12fe36cc04388ab115e01d41fd88ef0f12106c1b98a9712df30ec4d84789810e00241fd8b5900aa339481143739b660dcc1c2c84d070a3fdc53d43859fee268452b8fb913f50dce005800900f6314418d9023070a0dcc016828304ea2174320811108ce00f42ac8789293625bc8778a83130b26ac6318a0492df26a45408c63140509764d3825d1559218e42d892284bb29bc52e8a011f722a32043c92300ea0fec439897f2052) (q (ReplayFast.packedGroup 6 0x3e7e1bf8c429287250c5514f9d86fa25da7c6d05b1a893e0e4278a729ee3302c3604f6b909e28aa7b1c84f0cb916ae25885aa9ea71d3483b4ee98b4240e43984de98e9a0b7c1ba8230923f001c53f44d18b761342136c26d123e37a2750c4e524cd37a63888ee8894f129c7504cf1916a37fa676c2d7117a0654621849f20b647ba653c80b0425158e01680290d1512a625486511dce158c6f68de88eb73a4c2f993831ec115ce3ad801b00c200f42b94ba594160d4c4e84301860233522d9c5b30d261b725adc1bf0e392d3631686db0a71250e62c8aba8d97188c90186051ad200749b1802f09fe1b2a431d2e92639046634b81188ffb1c1482c474f8b661f8c08546f19bda194231dcb39070a3b8c3788753179516d67b085f2882f235c472891111a212940a840b3838a1d0c1af80b31dea099c7b7946e816723a4472894311be02cc1f5440d825604b406642e5801a3cd2065c417194d022e07780cb26a6212c045884d174903be0658aad01de212c45d884d01162d6c50d8c5d140235ec55640ef955a212c426808b1b6603bc02d90bf07de4e3a065caad0e9e16d420680cb1096022c1728db327290b9631d88628197022c065840d05ca2ab442587fd26a22ae64d38b4d14dd103604585b5081a1d3c1c0906919d61cac39481df09c2135c5948f53005d10363a7840c8ffb2a1c55c8a7718f62aca2dac84d0b6a1d3c0459439081b33ac20645b5811616d23a4c9ab146e281488b8a728b6b212c4268aad0e920eec3fe888319e216d25d2d19119d91ff63a487fd15591d26426874895071734455c4e10a711d26675874f0e561ca40ef81d70e92138401784d7010e22ac835800f077d22ae0658b0e8e93022c81c94148aa340bc01e9038881b1cac394896309c2135c79a40cb9096022c2a88db3155a1d3c20680cb0e921ff2065ce070f76258c39480cb0f151ff6426933e8e931ff42a8808b0e9e2ab44578879070a212c20d83bb0e911ff62a8840d24e915464af88aa881b25fc3a78ba9174a3ca43a78ba9174a1034541884d0aa21d3c03a8f5d10961ff2541c381115e334418d47fd955a0e9c3fe8a829ebb381c3dd8d030e5240e427084d7007a40bc79a4f5789723b8a7aac08106393d4e03c90be900f41944034f4b8e6213749b14f47831a2b2a5adc3811aba0fbc5ad92cd217e0f0c57f81950c8a198c8254f358f0e1e2c2d18558915722ac4248aad10963cce4268a7f284e34026dad03d14dd185630a83bc85cb3ccc1728aad1e6a17bc3a783790116212c53d8db527293cd642694389e672a9c2b08a6517d2297a172caad1e4e2ab47998aa7109a1d3c5f48a9506f20b92799cf1f109a1d3c54783792866220a793c6952729025604a809116293c8665a905b04fe1ffa78fc3bb22153c1e9eb8aac9e0727f454b818b15c53b2e03c931c9bef10146568318994310ac6504c499b9623b47da8c489bc33784765431d863a077c6fb831a935b1a4434d89ac8d4f1a8c35388f09df732d42058cb503be0c7c65a81df0d022d2c30187309deb1e9c57545af8d2616bc36e4eef855e4b42767c9e514ba41cc4d34d439a26238a688c5e50d4e0254307494587062512216c42d1a21029e00d80a70ba618f46a185390962036c63580f2963713fc58d48098b4e2022761c85328753afe21694ba9d5f0dc47ab4ea780ee03ca65fc69110de09bc2f2860f197e1b7c42386530292012c47083a123f53a3645e82df0ba6454a743cf4322f939e62228115077d171645385c49ceb022c45588b89cb720dc6a288089ca30b748be4e4f85e63bea723c5770ba938eea1f8aaa9c671abc85d463f8c7e05a2224c449249d38c645e8b29093612640c98e2f85ba00ba715c6c11135389e34a8d7a8ccf06343334e23a4324a443604e198dba1b7c2b48bf49c23238427581c70e41380e264873b10821c7446581c5038e06fc72f88db11c215a42fd851b00d200526fcc14d030537561a482e91f61372e355842d1109262e0ca88bd13151fbe61185f31d263d8a31cc63921bd038e07187ee9b8718c480893c1004205a20a3c147144536ee0df8d551dad348e3f9867d19663dc469141478bbe17d4437812d0be621ac2b5826f11c2242c32980450206051c36f4cf9899e33e42df40338bbe194c32886eb020600cc2a24db785be174c3ac883f1b4b1ed43e287cd179936660ed8cb29aff4b746174d7da016222c4708c211aeb3ed44414d738f4e0f6c0e38f3315d532ee2168cba9adf1fa46b3c42b11053596350814d0dbd05ce35081729abf04b42fd421384263e4a6acc2ef00c60c3a6aac841108a0ada260ccb90e361c640df84c09aa33d6458c4d4f8c463582366c7790ef61f943f19428885f0bc446888cd11e210bc3664d4b9c7a133a19dc34b067525ce7378972823f181c10b410b8e6a3cd2044c0070111003e085800e82230444007407380e6003a03bc077001d015602a800e80830104007400b8016047a08dc00b023502e600580b88013002408d40b7801202da05ec00901793526280862d0c3d350639285308b8f171c280852e9a7f177c78f4d318bbe159c2f94ad580362b52694c6a7013b027461b4d19950e2a543488a769a2f016c7c94d019fee29ba67fca01138e28cc4be8a1a99eb28b42ef8a2899e7093c1584cf18d4a27e42148a2a99db2a0c55d4cad8942) (ReplayFast.packedGroup 6 0x18b4842424b8c1e01bc3038a0120be02fc1678b29092622a41254493a0e60654903805906fe422a167d05f1402183c03781950b9a1af416742b1914e302a0fac189015a03c2037c60f00de07d4903868280df01bc30781f5240e1ba48af40d7800e183c3038a0120be02fc1258e79056101be06b81f510ae001c30786071402417c02c837f017e00b403788bf176e0fbc125426181b64ba4078406f8c1e18b442b806f0b9e09841f78e79056215ec2974261800e183c3038a0120be0982167c60704c302fc125caad14360bc45718d7b0866037c7d8859502df00046ed40df85e22b8c6bd84331c4a3dfc7d885951bb600dc0268049125e211c66383b304c23ada06bc1f510ae001c3078a0106fe063c0c4816f00de092c06b84ff0a0200fc16b82cf01be036c55684930b9e2d342be88392062286a249cb29005e074c18c42cf86fe4c5c0c4860f10ae01bc1bf8501007e0b5c18d84930429035e03781890c5a0dfc06b82d7059e173c29b852f01be15f441f849306350b3e0c792070d19092e0c482b10496035ea39803f0b92035a125c3ef06fe110c83383bd0482093c125948b06364c7c06f920c85630fbc27f8501007e110c83383bd04964c7a0b7c1890c1e001c0fa920706fe215c45f82cf223a035c280816f056200fa06bc62d0c3e1b6c06b853682df183c0fa8189000e28040b78501007e0a24556938f151a286c35082f108662aac43590c91e1a098c76342cf8c1e51cc347800703ea215c45f837f0562001ca1742b187de4c620fac60f140201641bf8857080a166c0038bc303ea06245d880df019e1b6c1678d49063200fc668881f1512122c24a92cd077a0ac2167c62d0c3223aa0fac37f1762183c03e81f5080a0dfc316831900b2207c9668bc31bee001c42b8b0310e609ec0e9849701b6106c27f8af30c3e1b6c0688535097248ac94241f5978610141bf81f528e61f04581865b059e4bac24b459b880a183c90390b514ae1014307862d00b20dfc42b8bb10632037c0678a150a0235246d6859b0a621c943af4a1594ae0dfc5d880cf080a0c640c4818f00b2183c9038a150c5a280436a803f0c3e095c27f848b092a2a2406d81b320ea0ac615887df1e0d295e52b805906fe21cc6fb4a5780b2183c9038a15080a0dfc42b8bb1063201f434285770af615c452b8a8d0372183c02c8857282a29a427f80db03ae2ab49ca8695150129a6316852f0ebe075c25b80da94af18b4280852f0a6203446a4875f03ae363406d4a15880a0dfc50a460f80b20dfc76680071642183c2029073142b228c85a825710f6063c846460fa0be28047668b21000e01641bf80bf05fa11ac2868f710c1e04d46658a690836113c228803f14ae285450b8a130d22051a52bc5811016169428682f11b620ca45468a6f03e2026c0f688ed12ce295c011812b1f45295e47688f9138201b436f85f514ad07b60f689c694d311ac05f800719960f1c453880b093612640b7818905ae00fc3fc889b0d1e051c54386df216504d6453800706fe0fbc5a4844714d204d40c4811b00121ade06d831a8c1f001c23586b70c1e412c0a383ef1692111c07c83bd158a125c0b786df14b21c2c53d4ac5853a2b12825c0070b4a0bf42358d19209629542fa886f10d604b478791a2a097001c17e846b14ae21bc4358f0f2145183e2d2839b05e2332c3078d1910d63c2c1ec87a9218a412c52bca570d222962307c39b19960bc42d28a8710d63c2c1ec87a90c1e431652a904b804e254c862460f8c1e1ea40138ddd12a6431452c4ccba09621bc68c8a878b4a2a1c53b8a6519962a527b8c0071642169402c837f0a1a065431e88a91ee229a486883c716521734825915505e21a3c423886f150e29dc5328653185e040425450d1800e422a534c3ef14d143162f98f7b094e15ac26750bf92b613e285dc9691f4542d6459918904ad42ce52c821314f53a064c78cc11d01051e50a8a11028e285a665cda703e2332a857c9bf0e8629ca855c00d22f53b3642b88549287250c5604127875a0ecc0938ecca1473e2c8d1505fa0be0d4c5005099a1fe3e4a269c37f06320c6c0ef81d701b6457c26984ff0ae212da847d0d3080245f27b8c8a9032a3dc48c0508d894209fc5db508b8ac62eda843c1df063142162e9921919da41fe35d86bf007d41ce0ca805906fe22d45e38df6a0bf01644e34b218c6e2c8282ac74117dd3a5e76081db19690bd617982f4864b30dc04d8cd7110a263c1928e96a09721bc5114b0588b60ef41df810920761f045828784a0932f044f050418e661ca4561503b84a2092408881090a9a00ba81bc039007618540b1502d8f0a15c45a0502b82722aa2814c5710f0940963ac9076a0472b8c369888083cf33bc0f38786a02b1e8c5454eff9dfe0062807c3f50fad2f8e5f1886c8b17188c2c54ca38eb2174c65187fb1d1a0b7c3fc803f20b6199a7fcc2df1ff13ff63a694189ff30e248ad4ff587ea2b9c43d4d618ea635827f9c00f005d3fbe2b891b29e4b0e247924fe7832a0dd431e8753003634ec9d28a83261d2f4e5e9926688ff229c2028baf08fd319e2bf8c6711053f963a68b729f9f43a40ec917c9f7b10149344bbd80d22ef27aec40528e92ea6703881f17521eec3948d031eba32d496c4fb996821f5a7dbc7850f0e15c482f4fada0c60b127d1cfe70dbd))) (q (q (ReplayFast.packedGroup 6 0x137c2e185388db70dec69d40a78eb2029a35ec81b1c551a0e93e85cb0ba23d1c01f465b8fce2b6225ac4b50cb50a861508caa8cb7140ca0a40af807a00e4057463f8a4e348231ccb41246d18d64a68ad88c63268434889a28c3305ac89e460f8f2228c20b2c1650da917f63a986810bf9162e3a9858b0bfb2d2c74b45d9810232d443b85c68b9b073c7f645c78706384a2d2d1452639166e5368a2b137e30cc5384595990a29ca2bed23d289515ce04092b68ac732d416e87fe8ac32a4c34a866d1509148e0408e2885470a8c93385230ba90dce2728372874b0e94935455b8106343c01744959a061cc2241c8ed1e790e363a58ec08703138c491882686f300f41ba844917110dce3e3872c838307041f28c5286af073c7ce433d8f3620ca13fc28103a60dc435b40d781ae211a12bc7a10f3e2382107ca9314ea48e43488007150905a66dc89cd22a2281a09cc1d71d59022e4598baf1715021645184471fe901d64248aad1d8a022c03a8169177e021454a8b9914750216424884b010a022c6d98169155a3b1409c8b97145d04e6042816904ae28b410780bf177e022c424884b1b663b1409c8aac84af2efc4248ec517322ab20b4c84b14de01d455583570bca2124042884b011636cc7628c3510922ab40458a8d06ae11ac042884b1b663b1409cc5e503e23a0203ac849109602140458db3155a213403a943a81df176453540e996ae267a03ac0e9115e04e4045808510962e9c3ef8f1f239203bc5aa83f500ea21e43ec844304ae2794171813d09420e3455c40ef8116212442580851b664b12074c8af1d8a2124556841b08663fd450d40cb8cfe32d45a087d110f5022e042884b02d2169424a808b1e72257c64d8847011604e40b4849501961bcc42480ef0ab5032e24a808b12be3ce464d81391176212c04281690b4a2124556884d1966101c43d878f050609fc5538f5d13ca297419e80cb01d2120c78e433d91760e340ca9313211903a61b980cb0e6e266a045c08b010a12540b4884b14de297455589e517ce269c1bc833d138e03a43a89176867b29745378be7134e08141bc838d1556297453f88bb0b4a3e4c2f9805b0972242419e8021226e50f48bb408b909202144258aad18ba212c537884b109202141c08169092a022c01085610b4a213408f4561892a213431f4381870221240b484950116212c9c68a6f14923d9c54c438182d22972045c3810de6404c0454495909602144248f33155905a60b484951d8a22dc3c489a7109629bc04b808514fe21247ff8aac892b05a409c884d041e370c930420f909202147628aad1096083a1c5c5e523a10d5e0428a7e82d3212c537816910920214556884d284e3fdc53f4169810a3b144248aad109605a41c6820e83ab0174468416982d219dc9ae416983aa081442480850c623b14556884b109a15840108169041f29bc53f8ae9134d07564e386311176219c33b875126b902260168e66810b212c24a835703aa212c044866b071621240428eed143646d473c820f088600fc20d8aad233e320499d40858716212c04480850c6a19ac0ea8ec510922ab4426856313ca29bc546869b233e0b642b989a71af6286c8da820f0836433a1c5c84b011219ac570884b011202142b08a6f151a07544248aad0d36212c4269257271e306420d8d5d0fbe4b3466443579096516a142d243287507564258089010a15841cf81d484ef28bc4d68a2a83ab25fc55540bb951a521c53740859096022413b897f19b202143c7828504f20a0c55580bb06320c7c42f8603296902ee4f280bb1f0a286a05dc84b1092360c556408599b209dc4258849155a520c0ef8275050202143948d8324ed021666c82772906076c010828103aa09d413d81df005a0d5c425808910922ab4426872309ba17f4301838b07864c7450d930924ce216c2be8d8b010a02ea2bec84b109a451431c86f88717212c044827709ba3364a4181db03aa077c424931f24e90d5e4258089233e09dc67594831092076c0ef827503aa0a04579933324e909de4258089109221342be835707161fd42848cd9005a1ee42ea859518961e2c9ba8a1b1a0606d413b82730b360084776898d063e41c44bd93628b371d5c41f885b045116562be83570716469c3ef8849155a1e0c2ca8115190e0f122cac38b0fbe3b144248f0687170d5c2be884b0112467c3dc89790f0e34d4139883b10b220e21abcbbf151a25fc5558849155a1a6c2be884b011221341c5835710410e2e4248aad0d3615f44258089109a16541abd43b0eae404473a838b05be18e41ab801f1755165654c859514362124556869b109a50eca1f8849155a1a6c64d8ec5110a220420d886d078e0ef49668d5d13ca50fc38d81c51a8627222cac849155a2e7c762457d9092212c5378a8d247e2a344258a6f10922ab434d884b01123b14426866b173e286c67d943a8ac722e4808838b05be1fdc31a835689a71f5458c44958cc60222249c3ef15fd0d464328e571389092e84b8aa114ca363c305871c833318f466140d7a73e2882068c029033101be1bf860f00de0b3c0ca805910ae092c36d86651652134c06b876b06360c6406883511959092e1bf860f00de0b3c8398195240e18b402c885704960fbc24988a90ac6134c3af894327e23db483282e3092e106c2228883007e1f7c9b585c6859f) (ReplayFast.packedGroup 6 0x23e4194806d025a3f4a194c04706510a6647a88ed1dd60a641964c858bea33542f18dda99033d44596938498bb0dc47a88b2d177105be5b282f102de037a628c6231da1310631b8ed092eb21047bb40179d3e3e8c00b8471042110860be91c712ea10843724c359bce133245dc3bd049232d22eac7f30f6a22ea2b6c7f3113e226c41d94490ada1752619c2ef11a100c635080311101309647188809817126c24b88b31589049e80e81268197228c0654c05931e25125eac3ef063e0c6c1be81e28a0b1e842824bcd8f42398a045c40501152f0e20287d685cb1a041724bbf86b62ebe7e2806b19a92eae2648e030be5024e0b88093018d2e9e3a9872887bb17cc035871707b92e666be83e11e092e269c585f696fb18cc1b88f5496e311ec8be41e5883a07925abc37116b22d563228fe083cb0bc41e78ca91b560eb40f481e4969b4b9c79a4b458836354a59fc2df1fc92cce1748f7e961b174c3a58834960715e43c24af390d61e3c3c2878710de0f1c1df8579849e092481d803f0a9245b47f9456d8af215b2227c8bd0b96174401f8b290186113c16b93d095e30b7c1be849895d3099c6cd4ad58f5a2bda55cc7ab10d52a2685088f6950f19145b74a85916a3ce4599828317992a06206886e82b70db42248497167e056c01c86f9067d29f67968f1094f7016c612873094d3020443783c7256d295e02c827b8c6e09ea116c63700fe08b42e1c1890b850c1638d830510d928b616f8c429443109c56c4925924a23c24c4c98905e60c9a50ac12d07d11c4e261871305ea211a290ceb50a41277e48f8aac935b29f40038aa293432d7c6bf8af8931b0e2403980ec92ff467c6d9497b8f161e1c9c085a320f925166b28e7f1729250e6b28e808edb194429e876c92571c04706476d90d61db465f490999821b74435886f1daa15a48d148eb908242c245dcc1b1fde3da2296c90d0f110836106852c917321ac437900b04de22be2b5904c90c7109c0a5847488a311440f7484986d239aa40ec34f05d20c347ed93691ab623940218ea48ff301d455445c588fa416c24e447d914a0b5c40e8e2a889b111c2278451089a11f450d803f1402064c24385cb05e217143ea8d251936001c53f86f7909e22ba23ec4471436113450082f1089e114401f85cb0ff2001c53f86c1114a1bfc23e86f722fa19e43108f430faa349445b447d889e114401f847d20b6171237bc44f08a200fc3fc85cb114a218c5558447143611344248aa90dee271c5c582df262627947698ece8def001c2278451007e172c3fc8863089a2804223884915521bdc2bf884f06a6286c178841b15561a2c62f814113ca0c6c1bf90468def29742278451007e172c45286c10dfe1fe42238a1b000e29fc41d926308fa1bdc5558c5f2132279245bcc9b115f383453742c585d23962148c0250b5e383c3d285b910321b7437282910d2e05f416288ad806e24da43ccd991c0d219e29e865090cb0e246a3485786da17442e584491c6119ee1dd867b10ae3eca33dc85707761f7c2028b4107ea27942bb867b14364aa454682df025d218e94b8cb290bf210452e85f30bea129c26285310e122a9242dc2df2625216688181eb01bd20ae24b882b0935215e42c8857134d21661dd8b690cfa2a343398bd514fe1a5452e8caf0282416c42c8a1b1af628048fb8be513c9215e1dd8b690cfa2a343398a7f0d2a04f482d8857143621666208d2a90af21f44598d7b140232c41bb8b451dd921363f58aa490973784302857b0d1204dc586482193ce01a44d4432980860ca235dc787228220ea155c03f0b961aec76f425d84ba279a100c6a516be1d5c329890d020507fe0ff820105560ab46d4481f9c0a01b2403c54502a1143e773850f22610bee07d82fa8fa32764034899a8f8f12e46024789808a0494081476b87b238723afc08f07960f3472a411182220efa3abcdcb131e2b623a8cc9f14c91cb65b5872c8e6f3dbc38e472d91da277a391caf50b791be60d881fc8dab520447640e981d22902336c92b15b1167e2ca8a908a63018c57843ed88a20fb2259ca37069e2812245cdff0cda32d412491d318a2121403d8bb088cb31f452440f197b22a9c67880f10cda29fc5248c7d151905961b089a6823b16ec52440f398e22a32078ce9d1559033e6ff8e9d19e2189443980f1196a19fc336887701e6033c9a593e11dda283c50b84ef188903ce1248c4b0fb23cd42a9880681e337fc31288731d3a33c407983f5196a19fc33682470492047403b92e9077a122c24280f0823b189426a84ff03ea3f448dd816508ca14c2079c62501e6286a067c3890cda3a746788dff23921a0465a867f048e21dc16c811d0c0601dc0fa84b3007e1b5493f92531b0e45bc067861e896702b45be816b096a187a0fac50319a5047616c83891fa207d408e886309ba12cc429878b1a061d740da822881e719b4678859f0712006c03f87c10cfe091c8dd86f91fa203cc26a92e88df301dc27f90328b3f3a746788eec80ff01fc2cf42e58cfe32d433691b31e560f7a123c67f196a19b412382e48de70d7c5b8459f8712167a1bdc203036a36ba13dc01b070622b44a2416182b2058407a422d80360dec13d803f03f208b401784df0aee14e22e1c0ab15a909ee00d837b0b8600bc88484d5045a07dc6358ea6845b08b413d822e8b87)) (q (ReplayFast.packedGroup 6 0xa9a20cc745083115de2bb8c6684330bac10c424b8e1a092a04fc09f06192a4e1a48b3294eb10e47e44a6386ee2fc2527cfaf18b51dae1eb876a947321cc7904a0786b635ca089c1130ba90b463a682d090cf159c67c48498bbe219a1a6c7471091024e1a680928c7300b431c452f95fe40da0ccc1990a5d029e1b880a693db22d45e3485d805a21724f5c371190101fe31b807e939b229c65146679152199a311c623163524b6202892c91d722d46db46f591461bd2463c75327490cae1be832a8dfb1d6437e47bf805a52222bcc2510af112ce25985d48aa342bc2a841b78f7e06da462cac708b1230e9f787f88be317c431846618cc229fa45fd00714fd22e69748d2a911f0d544d34169805e01e496a91f903c501d603a8168882b01d420a456180ea158206bc07501ad215603a9398909701d482047f380ea382a1c9c07507251d8e03a8abe8ec301d4914475d80ea4a12376c075189d1b0e03a92228d7b01d470d464380ea190a1ccc07507311aee03a89cc8d3301d4549464b80ea28e2324c0751189191e03a86468c6301d4558439780ea0e5a300c075140d175603a8ab68b4301d445f459780ea230a2b7c075149d15b603a86488aa301d453a448780ea192a22cc07514c5114603a89ea876b01d442a43a180ea1d8a166c0750eb907be03a8a9e83cb01d43b0414580ea2b0a099c42d131e23b2039c5e50ca1001e42781e5028a04cc039800703de29fa107c5e51d76194a0f7ca8d15562a6453785e50d2221ac43787af0f5a0f8c4708cbf0ca63aec7b7413380ea07940998abd18aa0794099884f0fe605146e0820e83cb1fcc3da8c1b205a07942ea87f302864b920f2c7b5113e1fcc43d90291ea104ce51983a103ca0e6c03987f310a2213c223813303de1a3c1da89ed13c621ac66082cd10dd0ed66d4800714fe0ed42f28af314ed0ed65558a99140229bc1a482e9108e3b5c4358cc11d721c0c3d681f104390e860a28a8c862347444f041338fe611ec2238da900e62d245ea8b03026634920f2c145151a079450d42cd8f5a468a0f2c84f000e29fc0f282a58bca29ba0f2c84f000e29fc55581e504371a4453741e58fe6001c53f865311d621bc1d08846828b1fcc42880bd0436051435e8075114a38ac5548aab140228cc50d834f03c9086e4528d22828b31e40038a7f0fe62294427814514de179423d928d0b9602f40398a9910a2280455584590f1e1ebc3d690db0f0e1e1441d86bb106a0ed42a985490446086c020802f063204844f288e105d23dbc4234145817a28cc03a800714fe213c05e8851159e29bc2f28a1b14020bc4554807315322aac1e7834f054a00fc0a2886d20161ebc3d68847054f1c0c382821c854b286c55583cf15562de493f414780ea2f5c50382a5147102f622688a50fe638ac0f78ea305ae127482d86e7252101ce3f980070f6630fc3c28073114a02f47a9814703de38ac2d086c3252240e42278bd0828f01cc22680bd80e622943f987b30f0a30fc00392110b9640e405e93bf007e116c18840bd80e622943f987b3187e48442e58785000e17442ac884f0a76226c715868f0dda090c56b887d0cba001c3288a7e80e702f41538c3f049e1fcc3d9878500e6116c01f8597111e4842039c0bd187e1fcc3d990db0f0a15e40398eb10e621d3416683bf0ae241aa039c0bd054e051c2ea8c3f0fe61ecc86d87850af2213c0038a7f263615bc5a683bf00e60f1c98e808d10de348454a42a7987e1fcc3d990db0f0a15e40038447114e3d4c5a481ef059a3ba20a3c0bd0baa213c3f987b30f0a14ec386800714fe21f43b2880b028e19743288d191b9209dc45c85f2828f01d461f87f30f6602f486d87850af21754427800718e632ac324888f19f60efc425856f20d502f605e8cf5109e1fcc3d98785187e001c53f84510e9634d40a3902f0e6215bc96c82a703de229c4288f4324c6106c0178da114de179408f86310da6433c82442a7817a213c7af414780ea1fcc3d98785000e30fc228874b1a6a02f442786490a7629fc01e82a710a20a7494890390ada1a6467d8b51028d11463d98450817b1fcc3d98785187e001c05e874b08a31cac2a88eb0817b1fcc3d98785187e34d446387f30f661e1469a8cf5109e30fc3a68021192607bc4538851252211447a19263107640bc12984870e6202f407a92d90c0203b2649c7f30f661e144278d350a7630fc908889f1a86001c53f86510bca324a6a1c00714fe34645a8c27727562d446e64cf5909e1fcc3d98785187e001c2d080af207249520a3c00714fe051c32885df19ea2d44532420f80ea001c53f8a750bca083c3284c3f8f6630fa581cb030f0d34ae039931c9a43319453b46bd914a1af217dc5f30bea019c7b0404f809e150429e82fa9687480c2bd857321d24814835918c91233cec4018e4b00ca06fc577466d8d3e2d0a0d9c891149905de0d98176847719b411d499994563eec4cc445d8dba1b7c2dd845c895f12bc4684d0f94da31d45234ad78f0a2b5c2a68d69005d33ee6b5857f205133c61a28fca99d72a34a068a5c99b3150429e8aee99a72ab4665d3c5168d168e832878b0f0e058c2d18614998f0d6c7c04cc38fca515a658c1c51ee61bcc185812d09d532be36e860d0b0a3862655c7b30f0e31cc3c28d352421321e36f92f3065b432443542998532) (ReplayFast.packedGroup 6 0x3b4c5a3896e80e732d434080e30cee19243e1824726c6090c01d907110161d946c980e91da2142425b853b00e61672005c6771b261b3c65a868101c61924121819d1df63a0405c8461001605b2121d1a71b22460c2a98243007d03a654b8a2f14d617943528cbb2275013e027884f1df6013c8ff80e90cee0e4c6c98273154e29bc63a8a4884e72a3c545827d0e0239e438d40e9809e214407480ef9df6215465a40e9809e213c027885123fe19dc00f8d9304e61d24077845d0d2203a413b4273a3fe3bec3408cb51b260b9470b807b26c61bb41668203045609cc1e19075041f116c08d404f9df619fc3408cb51b2619dc2e3804f017e0204757840b041e181c90184e90a7a1a741d38b4e8d3b2a5c4fe89c310b2285a29ed2ef1cd62172107c20f074e3a8455a8aa3141629e451285e50449083e42e8ce501f2106c7508a9714f23b447a0414990a63b42027c6771df632d476a825b1b26214c19182fd151a2a64768859d0dbe1794632869d0292380410786510ca614f4027812311ae1ff48294855863e074c42a4ed58cee364c5468ed3287625be4b78a3c9da71a545564855863e076442a4ed18d221a5453c4ecf94163eec53c4ecd942e062c6374ec59c5a3a2c4404eb79d6e28d45158c7b146d3ade75b8a7114e63b0684f8a129d6f1a947fb8e2d256231ec50f4ea7801a3d2408d80391a3a14ba3a4c749143d3a96352933e9d4729c44fc909d14e53a865a38ff714d53a5e5a38a8c9d2b0b340da822a9d031ed412380e310ee32d497b86ed00f6215273cc1b9182539d68d391a08b8f19fc2e34e6d947a0d944e845c78ff2171c1a08f511d5e0c6c18c8083005e07641064231803e0b341184e6b96a2046a2e3c1470356020465a840b8816171a0d5c1ab159a192a733c1572171398e33b8bd9151e395e1dd8d9894431a5c56c4425884a28821adc35b1faa2072725ca8f15162fe45484e47880a434a71ccb471b2538be2cf8d5314e138a6006803d0a8e095270dc665117e2ca416e87b926421282114c22704521d6400f4e19a3864d8a709c54f0f15383e5548ae49c17155c3c24e0591664c442348e4723dd1a0e2c886829bcf153ca0a462d971a378230dc62d0036448430d4de18492312c7f8865f24f5375e2aa8ff09b9b3bf42fd4dc9a152220473688829b870b641f88249207d37060ca8db91fe222fc1f88d869b73155434488be9b6f21ac3d487ab1a1a2bda32dc7e90cb536ce8548d130cb622026d7d0a91a2622043f389c09b5b096c45f4da99b521e126d5c78508f636a62a7802e9b3331c46c94d8f822a469c554406180c240926c6ccd7197a2b62618c88118621b726c5c7190e421c1413593a288130b7c5b488b308110a0e00d875921860a0c11844a98952211a415c7d5031e0fcc415461b8c5a186a69dc63d028234ea432c74110da3c3c40990a904ce233a204c40910c90d2650087f9069227926c1c8a705be41dc6a28e949ae7213c36948ad87e245f2134c6a10d3e21fc40b826920c622b41654d6b8d2a250a364cff71e450ab620480a482c302b40c4929902c21b240b640619ff21d6416f82ad00c12cde2f2903d131e38cc57e8eb5166d3576553879315550d7e1af89c68bfb17f49284d5b82ca279247dc75311f50436174810c9a933fc41df4d479f263c8a6a1d057143534c61b89484981341646044d2b8a6e169c8404b3f917a2cfa154c2d7055220ea691c11b00a9348633286691c5e22f46a2883f1fe2230267dc70719f531b62e98c6c96e71d3445e82df031a2dcc5654d199652174476f4cfb8e1214c23b1caad0ec6354a67ccc1d291a482267acc730e9a0b7c7508728997f480c26e92030af61934794813703ae22e2651c31b063e07741cc498d89ae02940c7898c992741843958731022a29fc32f875309624b6c01f4c8190f619c48d94c6784663e5a11dc2930475316e26e8728989f19cc5e84c3f87f61c9618d83190c8a2f1a151c4e525de1c940ef82a298371e5c3ca88e082672d7c0994bf1985a17525ebc695121122ae2e788aa96f3220c3f68b7897a319c40174bc78786419c0bb4b79885a2d9456c4b51807205dc2974b4d8fd61a7c4404b33885a35d258dc6c90d8a00fa581c8b315ff21ec3388b408c0335ec3004af39356167c61d827c8b9b09642e6460f946e183c51a4ad7914a38aa22fc45f13961d1c5264acf94e21e445364901911a298227cc4f900da24044ad43a9908a210c3bd83a90cad2b1e33c850695871ca4398875312c52afe7648e38957b026c466476d9fea32721a5c5e50ed906ae0d5860106961aea55bc5871f1e34c447b450f902615a440b42a790820a9a20cc6910a1d0afe15f841885973eb4165424b8eca092a4dcc2ed13712ac60a38dd681831a6c0604a638882298a51cc67714712aa686d8b02925b228c496468980524bb2326c64d0d111a2e326868a8d0b1934342400b8c9a002a004c64d0011046e326811a8abb19342ae45598c9a1562367c64d0d9d29fe98f8a7e953f4eb453f466b8cd629fa337c66f14fd19ce3398a7e8cbf197c53f410f821e29fa08ac11514fd152e2a58a7e8ce319c453f46c98d9229fa35cc6b914fd1ad635a8a7e8d671acc53f46698cd229fa332c66514fd198e3318a7e8aab155453f46c58d8a29fa2abc55714fd153e2a78a7e8e8b202c0a242a79086)))) (q (q (ReplayFast.packedGroup 6 0x3a61fd800b19663c8c3b0805701d202e46a3805b063633941b7841b033a3fdc2cd40b994be298463d8a54809f09643228f48808728c454d8aa3153a42744ff400b8ff228cc00589e505220edc02184e3009e3b8c0dc8ad0809f0a44005867727de02e44f283b70086013c2fe84e314360bac1e4830d00b6181431b80ee809f31a43e28cb505020e32021c0b90caa0d6c32a80430172001c427804e808702e433b8a8d00860d6e427880b14de107c52440438172213c05c88510085013e526841f14e5010e00580b913ca19dc9f783b7151a247c14885ef193a010c63483c7149229bc34886cf1402392450d8c0d1039010e50f8aaf149a013c50283c900860d6c3278e48876f02e414887cb076e195414880b9236210bc2fe850d0736002c4f2891f27de213c55389c714de0b0c3a1869118ca1b3c5d08b850dba30ec6f885b9121651ba217ca49017219548d882db083f247c3488e7a876f0edc65a40b9946602e46c98aad0cee117205cc29101721f146398aad0caa364c34a86770522107c42985d6883f107c76887cb155a21dc2f5441f9da22ab45528a4914de10b427487eb1c921b3c4c78af904b632d21fec2ed186502e633b8291155a19245e787cb07fa108c05c8ecc87fb285c50e8a1f0fc23662148c2910ff10a9620f8e4085232a641fe885114660ff4427860d0016327433b93ef07fa279448f842f000e2a3455382a514360f24186891f05224004537442f80160ff43068c9d116e247a148c8470e063b5c39a8cc70eca247c2f78f6f11aa23e4497842f079214649dc830d01f60a44759442f908e1c0c76b88d31222001c48f8a1313e213c463f86cf1f8e14346f681030cad010e1e4886306b6393c72985af061a2fb4021842e8d3b1c048e8460d87fa213c5378a9907fa19dc00586d10d3a2a3448f8c650bca1834428891f0bca14343e188471402026c37847c393ca1dee1748a008e930ba497f46d18cee0ff48d8869d1cf91b3e0bd8ba08d3b0ff448f821b0ca9193e3278c3c87fb0ff455645eb8bd622121fecd930caa1a5476183fc8cab19dc54643fd9b2619dc1fe850d1d4213a45468a6f053621fc2f28d0b1cce2d7c478895915fa12ae25586508c5318a45154653821e0efa1fecaad07fa214ca1d86771b2617b634a8a8c87fb19dc1fe8d930bda334c54b45ed9b260ff433b8ea119a610822c7c25b15f110862108a2e87fb163c5568d93196a0ff433b8ea10bd7106c45d458f996a096c6c986770016163c4f78ab515462a5c53c87011da2179470682ed05de2e1432886df024633622c7c7f91b2632d41fe825b0cee002c2f793ef09d23a8443f841b04e602fc1df80f90ca619542f685e50bd6163c4ee8a2b14d6290453687571c9226e44664629972e27e2311c6a514dd0e1e53c8aa3070e24ac55a45ff8bfe4fb443f8d008bff40f44418a2b0846284a2e3c9dd13de279c63d89e88b3b0f2450d4573971a15622aec701071508ee11d8b1c89e3247c34884f08a6b311450744f585e2218226aca8b142e27f41128a8e801747340054421952e108c50b42e59576108c50f4277a7862ab2121d1c514a629e427a86a31a1106765ce8aba80f727cc4cc8a2e809f4e8450f400b809e002c0408637063e01ec33b8cb503a6181426a884f123e2a34071ca6f18ca023498e80f9170901ee0ce800b8016214433b807b0016038c6c9864910a6090c13b85e50d4a13a432887df0a763da2005cefb196a002c42a4247932e3eec509400b80f632d40058073109e18a2005c07b01c621cc12393630bfe180c02d8efb1b2619dc02785c70c92002c74084ff05ca0044417853485cb0e9c5468b47147a4c2c4d840ef94662a9c5468a1b138e10844d3407b809e1fe42e3807b123e47fc77d867701de0204757863714ae304c0dc8cb504b6074c64d860509721354020884f1c96105438e8a31153629b44ff8a9d138a4a4c2f28b850d22082c368865103d63362077c07b10a203bc03d8851109e01ec33b805b1df647fc48f804f0a1a171c5008c9b028a2ac454689990aba167438d862903720b9410286ec85cb32d412d80830bde0b942b993628b3b1e445794573923e0bf438d87190ae6106c22d8989023607241e1892104662544798877a8ae70efc29ec0f90a7915764d48e1f14e114f65c28a6e80f701ec0ceceaf0cee15cc6098efb259a364c0ce8b4f1519067620d9075074d01ee03d8efb196a0674429885489d340f4440869514d501ee0ce8853009e19dc0ce8d9309d201ec22e8aac80f7180c6c9867f05ca01ec37693630eb213fc31185c90aba12da274caad08c30eec079445d99962a32205c24507be14bc004419d8cee364c13b819d0cee364c13b827384e6090a13bca97147a26c47688c3a84e7179475086a51f49090e5358ed10b3906769f68ea1279609da074cea51d4628aa05cce391559013e02791ff0cee213c6c98a49154e29bc63a8a8c80e72c141a287d8809f32d402787c301c6096c77d867f0d02364c33b85c70c9201cc0408eaf017203a49018f011a06304a074c3a71d422a5c5298a3d154629e45058a251da217946df82f11c92369c1538e0c8173474c124885d0a5e021c08d85591ce901ce0278073017232d43e18efb0cee15b43028f011896340c18f4073809e01cc05cc853009e19dc07186491df6364c74083a7151a) (q (ReplayFast.packedGroup 6 0x214c6784277833a214ca1c419d8ff22ab413b80e5033a010c28686d91e4610bc3ef8605207a28ac15982758ea621e212ed03d14a906760ce8043048609d4791850d04b90ace2a8838d137d09d653982b31e45097653785df0d4a3b9c66b8cbb1ade0ec20ceca35146e28ac63d8f2281cb1fe451980e510a60674104c34f140106765198aad033a03940058aa710a60e9c6628a9916ca35bc30386d91436297450082f11f623f04110865a833b2ab40728f2300860514553850d0db2214c54c800b287650d48e28d6f1b9623c456c8a5d10fe280410489e505d236ec0ce8fc517da438413a8cb9011e0cea104c87f1ade47146e588ed07f609744e382c31f2213ac104425da38a35bc6e588f111be081400c82fd0bbe2b6448e825d1d5217d419789a6858f11dc163847485ab16142c38ee681cb2ab4072827794de4fb43528f2284bb23b44b384eb0b5e132c55b87210e321c140ab41c98a1e0b52072c7f901ca28c4515825d001628a451b85dd07361f9c3f48f230d4a3fdc7198325172906762ef884707fa130c5c440e5833a03942b78882833b0674021850d0fce1fa40e4824304ee29b42ee8f230d4a3b9c6e583b191b212ac85f42778fd21f9c53789e51186177465d84c111da0f74275424380162972104c7350bbe10c426584570e41072607283b110e6108a0cec0e5001629cc936825d14e63ad465d87651e462f6c215819c81cb090c0728aad03923a2c0d941c9841209dc1db40e581ca2ab20abc81919220b040e440e58486010c1dd81570776039451986530776193c6378a1c8c9f05141dd80e50a1a1b643c8864e8ca72a6c9618d528c9f1f844408bf91022161c2b385bd12ce0e4475b895d2511090e1218aac8c6f214c1a4448390222fe45b584cb090518363818530857736ec11d424384860aec3068aa48c1f214ca19460d9aa6214ca1343138e022baa15dca37048608261dd8b9b0411090e02186d90016090c15d852106262ad455d8791154514865678a728627090c00586d900860aec3fc90a527de2404307850d0a4218343fc8a9b07fe1e5c3ca901b19ae35bc57c8ad911da3e2c7e2806b123a259c18982ed0b7a3d140e5460d8bba1e9c3d283dd19ae35bc65d8af88a4317745578a9d0f3a3b5c3f742bb873614343fc8aad14de2a9c54c82bb14650e4e76b880304750aee39a860d07261774409881120360aec7c78520834b1cd46158e01034a08ea1c9c39314bd18360c88eab09831cd45038cbb0cb6308c03580630981090e12187f88b370fec2cd42439e462ab400583bb1466181481e8a71159e090a302d03d14e5166e7f083190706013a121ca6d1736090c4fc45218a42120a205c3fb19663c8c7a7840b1d4e036c027443192ce1812211c3fb196609242d1427596ca35bc6e5892521c1053e423934f165503a61a78ca880872ab402180e9144e053c13a8431278909d63dd800b04ea220a0a7ca310016053c51443258bba0c92074c04301d2108c2b78a1a883f043c017436f8d7200fa074c043001603a444187bb04e903a6074888285ab1c8c40b40e981d2002c52e859b1532107c1b742218bbe171c11082d508ea04a42fa460589d616ba2e3c5df1b9d16be2de904310310dbe3f486070db20dbc524459b81d2002c52e859b0d9229b22cdc41f0b350276357809c8b371fa436c859b0d9229022cdc4c9185e0dbe264836e85cb1f046d440e98086002c2188a1f01d21eec63782758fbe1e1c3c292d91dc609d465940e98016010c3b28431143e0b942cd8a6116ca31bc44284b3140a3894074815517b510c6021856f0861166e5268a61153a132442994548adf106c28cd1d3196510c6218804289e30944088443191061f7c217c7d91965107e6e58f2281d32a745268d15108a2c22021c04301d22ad41dbd2b124550dbe77b8fc081d303a455642778fc206ce4298cc482af4fac32540e9808603a451982771aa503a651b82e524562aea021c0e9008618c42ea88530ec5010e36c800b154e010c55a8a351496297c0ab8a9b1e46177c69f8dcb1ade06cc4f393ef177e471447388f120862be448b83db08f2060478e8bdf09760ff20abc00b0086297c525814f993e3c8a021c04315590126024814f0d99010e06c8aa7008603a4005836f14923c8c5198c2d0d521f842db815713c90dbe3f0836e8727223452d89db0e022bac0e38057837e08ea021caa701d2010c02b8aac871b0b0c8e288810d56143c7a28d6f0905015e0d9838c8087002c02b8aa701d21f841c68043144e2e6c6fe4043a0ba214c021438d8fc2002c1b7ca2917364b8a121c70107f62bac0dc8319168a2d5a074c7f9155a036400580e91e46171c05c836f04860acc5158a4114e234fc0ab436f94e60ace1dd903c82af30b46a981570fc20aca1adcb4b10ea194a12ed03d1e4503a6074800b04ba06cc533425d877636d479141b39966351c077c1df086103a61cd800b01d203ba089c3930e36309c0d940ef81de015c1ad825d02261c0451a8a4b14be2efc5d5435b81de0e4c12e805714622a6c5238a6d153a296c1ff85b71976335c159cd6f177e0acc57c4113822606cc48084c90ec1044e1c9871b038e06fc089823b1496232c52f423b985a354c3f090a102ae08ea089c11314c10a464fa8a05140641744fb405780ae4a0a077c1ef0c6215bc2ea905d08b1) (ReplayFast.packedGroup 6 0x16b463b40438016010c0a1804b035609cc0a4864b0d321164556837103de1a5444a8a1b0f6a220444287df083615bc2854371955a114434c837107361a546e583b79d26163a0a4c27300860edc0d5814300961ed4005852d14ce177c2f984b902921ca4771874d12c64d2c4138b8d1fde18520a4ca67152e27bc2ef85f31f26018c51e811915463d945f581490b1f177c2f984c31dae37cc163414982922a5a285caa90a1515be60e8d2d0e9a17fa296c04b0016010c0a181ab09ef2a34210c80b0eca128c52e4371912a286a139caad0356050c02587651016010c005852d076e06ac0a1804b0eca202c021800b1b9615bc2ef84f70016010c0d583b70ade09cc21088531d4109ce0d585df00860edc1fd85f500b60c6c1b8885304e5161e96685a28adf29645a38895083628445ac80f9170a2d8a296ca29145e128e2ef8695094513de34a913a8947359489d43b78bae2ab40d580430bd906ae3fc8a33155a050c02581ab076e010c50d91351c590ede3da8d8f0ce246cc1e182490ce600ba0d5c1ab15590e9e0bd83cd08e906ae02587650286202c02183b7074e28cc0d58a8c88bb39cc56c43b78096050ca1387b511061f7c3398daa865f21147ef82f48357280450d834f05e235ec350832e80971fe455680430356117402541ab955a0e6c02582430b0e06ac55242c78bbe14b20d5c6951102263c51987eb1b962b64099cf93121a13da077c85309d1037e52c8a29218227da025caa501be214c025804327f1012e06f8853155a012c06f8043151a28cc53783230e0e1c24421824324860edc9f789e5186e393466b8cbb131e025473b8c9707b63efa06fcaad01de0b1c02582430266037c6628771146627942ce8d7881bf0e9c30387091086050c3e28043172606ac6628b650fda1dc45468a01146635e450d842d01be1d7c9ea40ef955a010c09982430096210407793ef0e12210c546943b140228cc4f29427085a1a7c7bf8fd51fb639da163caad00860a12077c6730ce203bc2fa404b80962ab2077c0ef005d012e1638853058e0c8c1218043001615bc5199243151a263c440842d14de33ac4f287eb183e3b9c0258c9715b20bb403484a28adf0edc02193c6876f090c09986730ce200bc0ef8fe100b6308c53742c7955a28cca1d8043151a090c14286070286202c50086a10d3e10a41a78feb11062ccc5bc87ed12620edc4228e731bb646ac0be82c6876f1fb47f5834f0d421a7c72788cd0ce619c42fa85f3097e00bc25d83b70b1d04ce09987f888f3311c0348714876f05ec0968fa308f211d44b3828f11d904ce0998aac86070edc40187011b76397c42382ef1ec217dc181922c83871c043ce81c28a5b17d427bc7890e15103e36e8d650e59031664f80c4826728cc54c8043081e002c0a1880b19362974a1d8a8d154a0c8c42988810fd610b44c78e4d14de33ac2ee81328387070c38d4133908e373c0258133192e232c0be872d0dc5103e2078a3288ef39cc423440f8b0e002c27b8a5d0286202c9f38c9b1532214c552887f0d421a7c34d87ed1f6a280447c8931069e103c39e82c702f605f423b43b798020eda23bcfeb08ee0ba46ed44f78086490a23bcfeb00da3212207c9671802103c470856f17ea16fc23a84c91abd103e3ce8fd90e3506ce5c88c4e82871fe40d980430c922ab4005847709ee2ce40a1852d0fbe181451789d718e20f74506840f025e0a0431d4605808619240d984770a5a1f7c5568a8d18e231bc1ee8a1a8a5b1eec59c81431f6d11de519800b00862ab429693ef151a29744f28aa708ee2a62296c1b300861924556800b0b0e297473f852c8bff1eec3c3878512c64b6477145af9cc236bc36f452d8a1e10b444a86951f261c2c29687568adf2fd4372450f8ce619c48b943c99c9a385447041b38ff215bc0218aad077619242878a2f07923c9c1ee81b28a1f15bc0218aad077619242c38f2707ba3314429850e8b0f010c546456f9466010c55683bb154e15bc5468c710b0e183c9154587885a35bc5ae8ad912722a6428cc51917f115be02192448aa3490c44045199f420e42287caad1d9a4d9c28790ef1d81143e2cf8ec5143d13064f38e2113c111de39a8a071ade10b45ae8dbb08af2b6473b8e73270510be15d8a8e88470fec43d43dd990219cc5a541338d361e7409988e087932ab474591f284bf0bac1e4825f17d5010e0218aac84eb07142ef87011c020bb417788030e3a0ec47b0404384ea3c8c02188530bfd0ede40188e08763177c9c1438d8f1e2da438d871902422bb2033c06715e909de2e084fa80872ab451980431e4609dc45883490eca202c82b83a7193a280419dcdcb065f3dfc8d64277955a28045198043065e09dc79182750c0e002c1d3833b1086372c6628b6527aa0c9c7bf8a1b02de06b44788aa5011e3bca19dca5d0bbe2ff450d427780860cbc13b8aac865f22c41a442778086415c1d3800b14ba22146628a33143622c42ff827713c90ace52f870114b509de1e4897284eb415c021419d8bbe0892072c34f1415010e02188530339010e13b82b32502010c072827528710b0e52e89e517be269a159c04301ca067413b9439074e181c0058ba91e461d4c0d58aad154e33148e293ed19fe1fa45198a5d0d56280450d89c7079a0f2c8d5816f1c4a023c72a4277833a09dc21793810a32))) (q (q (ReplayFast.packedGroup 6 0x27949f78bdf108e0ec4186806301f6010c45088ef078e01041698c9d13ca4fbc18581a7123e286c500841d01fd052e34b814b0dbd06064828ad901420b12039c2e9023239842ef8e531c9e211c46688d10832241448780a1225e396403982c681ff0ebc07f83ad08ea11cc0c0828b1226240c4648e5304bd03ee3fc804310a203ea0bdc3b10605052642382ef1ec22e2207dc0410086002c07d800727de279448f8a9914ba28cc2ef814882af16cc2f9869118fe31d471e88311295055668a87f082933b5c0a4884705d22814503875a8293210c2e38cc71dae1c0c2988975061d040620c8a8a81f7010c42780410086279443e800b0cba326c074c77b108d013e45088b108c6013a073c3fb165e073c5aa40738d262882024c3990e4901063fc804310a2010c4278043123e090c2ef804901ce1eec5dd8041151a17cc25c84950a76439453740418086247c12185df0092039c3dd8bbb05fa0e6c1fd8afb00e62c1411f8345007e075c2fa87850aa61524020805b0a7600bc6518121017e01b447c890b02a1039e0aa8a33020203ec021891f01d2177c0248bbb0e1a0bf42f980e7101629bc3488c7f2262378c71e82d510cd039e500834f01cd040607d80e90086247c1fd8f9300b63f8429e8bc681f7010c0248bbb1519039e2ef85f50be603ec20e82f119520e9c19488470202129c0d680e711e504062cf8a7303f605ea07dca13143e1a442d98c751c7a06aa074c04300922eec48f887d0016297c52c8a2913ee055406e40e785e2394c727884701ce0f2c074810101fe03ec1d18cd90f2a1b32074c6570ee60eca06ec34f0cba2954727869103e231fc63286cf170a1b74328809b0b0a150466c88cd11a62b64212909b1fb208d448882b504e20f2c081404981c2010c06e8765123e002c0ab80491462296c4ff83391432177c1a782f11f26211c19485f31b62129c0d688f28093055c02480dd05fa002c52e8a330086001c48f85df01d217cc2fa84c3029227c43fe884f0da627e461d8e4d1d92207a0a4c043123e001c074884f069e177c2f984c3023217d4584817b0e6a16cc0d58a1313f610740a441ab9f7631fc63286cf013613e20bdc5df143e167c53982f11d9212a2074c5df152227f450b8395069e0bc42f985f5108e132c261870501d20ca40738f6f079a0f2c47041578092010c06e800705fa247c005815715162a7452d89ff109e177c2f98a311f26343c536850d0d223eec3678e3d10622afa0abca330086213c121804301ba001c48f85df07f61d9443e81570bea016c7f0831b03720d0450085df0be6130c0bd85df16122a9c53785b30f4e1a4463f8955079105ee0a281190e36210c5378aa71f121b3c2d987f10399055e0248a8c82ab213c02140dd8086214406e41438e02211c3fe85f30ca20be468484c91bb10386428804281bb010c48f800b01ba227c09280e11432296c0a189fe81c3010c06e889f024a247c00580e114be280c50e81438bbe13d2070c0490086247c38082fd0486177c07089f317fa2832070c043123e177c58487011016038442381430ffa171c2f982f105f21e7426189fd0b6a23340bd90ba8287247c2ef8701108e0be42f984c305ee23444b583a90a7e0bc44fe85c71ae60312070c5df16121c0450b89f101c217d2092c3fb08462da47948137178d03760248043123e002c06e8a3115162a7452d8a9b13fe177c1a785f51c9e04642d98125067228641d38db106520bc472980e7119a23241e58ad9183633643f282390ef1049648f85df0bea016c1fd8fe1178e03e45c2884f14d9037600580490086247c17e81250e6a090c2ef80dd07361ff426a85b3028628d450185f1095a0464178814984421c3c7c48ad882871cd42ef85f3098616cc3c88e0105e20be44f988d1028503760058043123e012417e81250e6a090c2e385df01ba28d45478a030be228747c9811907f6016c2f985b31fc2130c5e380f90cae15144b2896111b20cbc3878f8881bb002c021891f00920bf409287350486177c615879117f2037426a89f10e9e1c4c50681439986046447840dd8092002c021891f05fa049412185df01b904965488a3714c22abc50285df0e023e4c58480e19c9e3fac42385c70be60cbc261896b11a63e8c47f94068093010c4508049009719f431f40498086214402188b11142118c0278a1b0a861e3c48f804b0bbe03845188a9d153627fc19c834f05e2393c72980e9182e039c1e683cb1a8e0ca466c865707460122073c2f1054a25f41d7810117ed0386021891f0096177c45888a108c6013c50d80e1146a08944f940e18086247c02588b11142118c0278a1b0a861e3c36c80e70bbe2c242fa80e10ffa17cc2e3870b0e6a130c092810101fe03ec46482c1086220642c4881281cf010c48f804b11622284231804f1436150c3c786d905fa039c25985f1185606e42938ac881cf177c58485f50ffa17cc2e384c301c21cd485080e7140612b41788c1706523e240aa8b1481cf1cd43fe87011856302448d89670b7a055a070caaf044a2812027c543123e0fec65982791e9e41d41e1845b0012348a025c04311622284231887d0016297c53088c513ee296c61581b90096286c1788f631c01012e02183fb00961b0470b8cb28097002c5148043116229842a1878f07f6166c7f08319137a013c07380e11922) (ReplayFast.packedGroup 6 0x32c2093c1a5024e0a7c09d85ed03a104ee02b829f027627fc4fb89d3132a26d403481e799aa1bca09dca99134e04ec0f38c8d13c9079e02b89c682770a7c52e412780ae049c09d81d103ce2a7450289cb14c227a464689aa83a3002c1fa850f0ce619c4017824923a60f0c24281d083cf06940938057082a079c1668d9f13fe27dc4e98995136a01a40e294610de640642cc908310863bd47b042cd834a015c09381e71b3e0b344f289c7153207141a389a6859b424452d89db137a2674a2e82e90b323ec45ae82cd1b65079e54589fd14b2268c4f08c8d138504ee02b81a5024e1d941cd9447110a106c17281e702762982172c00b15ca474c3228bd48277367c8e2898f110a079c09d8a5b13ee276c4de899d28ba36cc21d82e90b320b364768cb91961049e00583f50bd502c64fe89a318c629aa02bcaa7034a015c05885ed040a049c11ec88f1401049e546869f0d42286c79688f111ce2cf44888a01020b440c71282f10866049a058d38f00af002c058837d034a015c61f8bb10c8a2b9420d8e97058902c608280b127b508c61108a608163041402b81a506920e6c52e823d059a1a8434f80b106922a745028aaf13d226ac38082e900d2211c549901908b902c60d2834900ae04141cd8a5d047a0b3434f80b10a1a08c41728eab13c6279c4e9810b0a3224e46e442e580ae0d24082839b14ba05145528a9905771e4440182ba859b0d241608a9d140a2abc4f489ab05d2221c0348bdf1f52311ca30888104d61fac74842c1869230b450189a913ce0ba44438bdf188e51841358bc4847b2a2c5488a8f04fa278439a8803085d08c60f3813b0d2a30b44c78849081d04160d28057069208c464e82c102321d9416686a10d3e297450d8aa71e5a279411e88e71cde24447498104847b06941a48c9d0232286c0a2869f0d423cb44f28037125e4f8c43f897307662a641e88dbb04790b36118938e858304ec34a938e827729642ef813a84631d9402b81a50736297416281e78bbe04ec34a8d6509460b1c440890d0cb504ee1a48a8b13fa268c4f08b1705d203567bc8c468163069402b800b01aa02c409d837d187e361434a86730ce200bc16c81d9046104ee02b80d503ce04ec14883bb14ba4934571830683cf002c0d280570582035400f86730ce200bc16c922b08363e646778e9481cf002c1be84050ce64ddc17240d581ce002c0f3837d00ae007c16686730ce20cac017825901a9039e0738765034a015c1948343168e1a54247833909450d0e52c85df07550ce658f8d7b188a27d2194ca191422327c50740e78016079c1be8057003e25dc0738bb10c8a33445728489059a4fd411741e9a7924b2a0f3c00b034a015c16086710ce600bc3e08b4105b24bec00f82c5059a0d2450d8a0115c6440c3ef81e903ce08aa08cca8b152227f408c8a1685ab155c25a84b6816b02d433042d393fe274c4ca89f500d23f8a162c00b0ce619c43e0802f049218b2160ca5d058239844d589a318fa266a160c9e113d231f44ec405780ae364a15acd850d2a09c202bc057034a09962f6938e80af002c132829f1b2606941cd8cb504b605147938a8f1522015c4f0429f853e364a153ca6f0bca085a152c00b07ea22ea14fc00b07ea06942f685ea851732e438c4279940a167c9c840578fc231c4545827d00ae30aa139cd8504e21a546c942719e06285a132c29f1969097612e800a84bf13b44e3425d86fe37da11cc37f032a37da0d2c00b12be069211ac00b080a438a0fdc9e713a6160c4ea41a580163ce40d24063899230a470880631edd06960d2885303f506960d28aa315762ad43c88a0b0cee299c11a89ef0eba0c4c7b28d46846b299c79180dd03e3177c1a141a5953219dc0d28a5d0bbe3c8a0d2c23519362ecc0a28aa7046a0e6c0d281f1154908d633b8aa70db23c8c06e8221271e48ac355823508663cb411c4243801611ac43480631ab20c3413583ea834b1cd44f38eab214a30ac4098265034908e639a8a031a72225c3f08482846b1cd450e89f10fc21e4482e90a90905088652f848f1aa507ee0058f39155a19dc0fd8221154e279464d81451532002c45a823502ae3c8a11ac00b1b8a07c450e822588823fd2110c1fb01c3038400541fb8cee1b6479183bb028a2a9c54c903d04ba340444e90a914e2148421d905d090507c63c88392839b1c0419b41ad9a520ec42e382e9108e36ec38182a7038e0c2c1878d5907a223441db890f12c21a8c40341ab9e72002a0abc5df1a4d04667968fb1086635ec5718e251f82196c04d8609148503fe34e89ee81f7026c7ff40e1950a3ef206ec67d00163ce445a840b084501ce6c093df143244b461540438bbe17d42f98e93008612fc20b40438bbe3a4c2fa88d119b2243c0a84041858e3a4c6f9400b8ff228cc08c80e101f6010c003804113ca4fbc386891f10fa002c07f884f00e6297c06e89f68233010c08c8e450016010402189e501fe046451480fb123e1c347b582e90832307a08cc04310a2010402189e527de03fc48f82430bbe17cc25c8119175e06ac07d870d10fa01cc3b287bb1dc6212c0dc830b07b62a9c2d985df0be63e4c0318e611402055c0aa81811dfa2bda039cf9300c62a940398a0083570104021874913c903fe519804310a22a341218043123e177c07d88a111de0f1c1698041193a)) (q (ReplayFast.packedGroup 6 0x325a02ec127004a286c028c323001611ac1cd885300c631c434a87e90fce22145ca815318ca29ba000c02506460694005846b00a2017454589a513c6296c0348f930002286403183ff153630b46a98b5d0d422e54831829701f610544e28dcd0a3e3b841a68e9317ca300c2f08dd280030d8403486e11e5a3e5403282eb16ba2b6447688f117be311c48e88db120e0f440e58af9184600042fd80a3098a3e6a031c00b088225248e980e680bb06940288025001601740598eed00c6110452e8f99046603547558b1d13cd035639a825f057620840f389c881670694028805d0166009479380fb16ba48ac06a8a1b1db224e4082851906c226a206ac1a500a2017401280b31e4e03ec9158b5d14363b6406a8939020903ee005837507ea11044a48cdb021e361c5e840d58e6a3e545ae8f2d15b224e407d8e6f01aa0c0c4d4410593ce130428c40fb94be0644638851881671cd454789a313c2296411d83610165039e0878bd080c7097c95e9335132e3fec4ea405d9ab606940288a8d16ba017403186a114363cb452e89e5134e03561758e6f00d22f7c1e88e9080c71cd45ae888513ca297450d8ed9134e0bac0348dbb1ce6035202ec00b07ea0b1419c8a5c80af2a6c61688532461014654c81a500ae014472b8735151e268c0c5827d142e2784031830906c2392c08584a70ace22441ce8d5280a3356c09381a51c72015c2f78025001603c428688531436269c7968b5d1f2a23b476c87350aa2253443f89e514de0bac03284eb00a2129c61a40518e320a2c420805d1d76014204acf2d16ba3e5447687350d2a269c04a8a6e80e71a845ca4057804a015c012800b08823e6411983bb163a398a031ca8f03162c7202bc00b08820a92012caa71532009402b800b00c601bc03980e70522088418385831549039e0398025034a09ca039c00b00ae018c0378735004a02fc03980fb01ce2d7408289f113ee27d47968f95099216ec476851b11b600541038e9e820b01cc031800b00ae01bc0738b5d01f61cd405f83531a2642a447688db002a29745bf8a4881f701cc005805700c601bc39a802501ce2d7407d89f113ee27d47968f95099216ec4768d070bf61b9409484ea81f7002c0378b5d017e04ec68990a901f62b640828433173e04660b78ae2820b28445078e9f161206f473940fb8e6a2d7468990a915b223b4478890d11b62cf4082801514222dfc50740e79c8e002a039c00b00ae018c0378025017e06944fe8a17148a01cc1a989c301f6296457187df193e039a07dc00b0bb237fa039c9fd142e0bc408c40638e6a009402b80bf034a0d2464e811900c6361434a8d93046207ec039820502f6280c4f880b39cde0c0a031c1a500ae02fc0128349193a1cd408c80fb00c627c44e989f71cde3cb47ca8b5d1b7639dc1e881c71929018e07d81a500ae02fc0128349193a1cd443481d11dda4af499a89b713aa314c6aa8d591b9e4e0c4238063016507460d280250692015c05f8c9d023203ec09d820502f71cd45ae90a91f6223b456c88f1127e243459e810513aa0844508413b8d2a2d1c6bd8133091d04664fe8a1702323ec42198ae30c0e05ba07dc349034a009464e80570016033c08c800b08d602fc0678e391b262d7464e8695131e03ec4f889f91f2a179468588f1108e369c4ac8ee513822e1a07dc6951b6610cc07d8a1282332c7c53586a5023100960128aa6822f06fc6264025804a2a62089c5bb04d1009609d8057017e06940058113004a01bc1bf8ead28422ec40dc805b1856292c52f8329184d00961cd8349022e009452e817b062607420bdc3490e6a1304099817b140500961cd85ef059a364c1a484c1238a1ce40128a02822704ec02b800b0712099c0378ead28422ec40dc8a5d00b630ac52581130653210461442678e6a04ec1cd81a50692099c6c98a5d0652280c15d89d2865306941cd823b04ce364c52e83138e6a2d748548d1311da236456c893f12ca084428c89e684cf3c9c11dc735151e062c13e89e110062c7418981a30475090e34a8c05168d08461748dbb1ce64e0c4238243197100968548735001611ac43482e91baa071437988ed18a604b449f83eb04ce13ac01282111032390c289946e82772804162839b024e04cc09d8a5c82671a54099413b80160fd46c986950bd503ee07d8cb91c19049e0d28a8c80af2a9c54c8057140101460488050812b51842f28c6509d61ff404880951c7a0a2a02bc0571b3e0694093813b151a0ca40f49023220638941788433173e3e540b7865b19d2023c4df8cb903d611da194cd9f151a181c9c786a10d3e297450d8f2d22063894178843315c605bc56c89c703d6023c7398a428267344c0998db2827706940938a8d1c7210cc277938e824f2a9c54c813b024e002c1948aa48673177c7d343299aa61f8420d8c6716390b364e189c9185a1f841c88bf90f222d7434a9055164504ee5538057024e04ec4ff81d1940650ac4e9413b80ae069420a8127022e0e6c6cf813b14ba0b04350869f03a20ffc54d89a513c6271444180690a3e10e4770845683a310540e88eab214a279c36189b3111242a43ba8aeb0eee070c0de858c83a30aec4e48c8d135104ee02b81271b3e069408b813b07fe366209dc1a5022e38e46c9843b08721a5426091c518e230b46d982e911da2c4c4e486f31e2e) (ReplayFast.packedGroup 6 0x16ec00880d5189e076c16c92fb279e42f2008c7330022087c7ab851a80a3364c01dcaa70076000c00081a500a63bb4028806300ae02cc073800b07ea298c02e818f12c62d2c39884e10d0901460298063024e01449704063807606940298eed020a049a029c0d1000600043dd805300c6119409340638016231c3a9801b194a1ca44c684d718d5014e00087bb0016000c1c4803b024e014c46387530036329439482ad014a263426b818f228a4ba41998157007e2e347d3825280a7049c34a80010f7600ec44087df0f0a4b64771824d037202544f2403b954e0694051803b1e4e015a01dc0010146018c0d287bb0076258c02987868147028c06840b38d2a38fc63840a380c6000c00081a500161eec06784e91d421f7c43f841b0f0e258c77184e509c62d0445d8b1f1dda14d2031c1270d2a000405985fd1c7e2202001c003154d009608480fa8007000c000800b00c63ef40ef8c4f0006002c012806323ee19144a480011f7a077c0eb805b06da069405180b718e23e4c0c840b79f262962051c7bb22f640842b8868480c706940018001016e3bb4051806314360426005894900ba0454627865f0482091401f8a7f09fa34ba031c0a3034a009405b8eed00c6000c000845f01f64f7c99a89d5142e265c4db8a0f0fc230b45ae8bbd0b761a840bc82bf102d03ee005894900ba043c4b18b4b07421caa073d3df1c42285a05bc063034a009400180010776039c05b8a8d13ca286c1758a5d134e0d845ef922b07a20f4c1ce8437086a311c5ae8e771c3a069c7348aa481cf018c10281a5001611ac06c8a8d245602a479f40a38006018c0d280a2816f1d4c005837507ea11044a4805d19b60de46c38255014a07dc0848853016e405a051c3bb01dd018e01280030002028c03192e100c603ec3a980e71c0d03ee3dd80f1989e19cc338824d25b2139c3c29415270216a4876866081ab002c5a084070922384c2a78e371a06089a051c1a5004a000c191800b08d6028c776824301f5028e00087bb0006002c05187531c0e1ca40ed84e109ae0ab40528137027a25241bc8d03205e15ca051c1a5004a119406a40259b26028c34a80252729028e0128003034a015e0c580ee804b364c00087bb01663bec01d89630f0e1f7c63880248077002c77184e301e100960008efb0166028a001caa70002069401d8003004a11849ed800b080a226461f8485077e19146728c4e804b002c0018405034a00040128c4f03be08fa012c0010016000c3dd81270d2a2d1c440841b0fbe383c9c74003834a00ec001800100163bb4094810b024e015c350869f004a1a6c3698e2f1782284c79b899f137e295420d843900d20d1c770835b15b206e47398e84804b049c0d2803b00063bb409480570d3e1a84347810b00020eec3438a1b07ba21cc012850d14ba2794500870d134e01a41a381330bf606e4208413380d22f942fd8dcd0bc2133c8548634804b19c41ee887300160e8401285db12c61ca47cc92d9179616ac7f841298006002c00087bb0216313c33892e1023b37842aa8688821700ec00181a51dda03ec082ca010266297207dc1a501ab268c4f08e6114b100ee0008efb1b2600ec068c1a508c100ee00180d50002069407d8e390836364c3dd8397001613a43ef87870f0a258c7718bfb09ca2d042ac8cb5181600ec06840fb93fa268c53580971ffe364a06ac0010f76002c07884e318a219fc1c08d930d022b0c8668572814706944f08d81053e285a001c001046a0814000870d034a000c06a80a301f6015c34a869b0d421a7c3698bc114e2267c52a8e2f08721f8403490eb068e23b446c826b123625940e585fb0e12068c944877c81f7268c4f08a6b17ce2962051c0d5034a000c1028001001611ac2fe835d0e82495c0518a8d022630b206ac1a50006000409380b301aa0b1499281e881ab1a540ab821681671eec005892301e1000e00081a50006049c1dd868701663c9c02b868f27b20354073c1db189d035600583dd004a1d4c4398c4f0ce2329416c94590406324c05ac48515b9009624388730ce21cc427392d909620092059c003024e0814000800b08d6162c06c8e39014630b4054c11d04d1028e731800a80af0b0452e4003824e000400189e500ae06e40ed809586921dec005846b06160c3c0968c4f0d2a28042d78a5c80af000400187bb034a3b8c7038753090e4b64a0a87850fbe16a42d38c71004b02d430f40038016162c0784001954e000c01281a500ae009400580011f7a000c0dc8c2b1549000e000809500062a6204ac02500163ef48fb8405034a2cb475787c1012a4b3405181d30f1615c48af40a3a59a036c0f1802d0f161a142ab4095801610140128b2d0f823ef48fb81a513d6073c33880db0336014e3ef80ee80070094005800106da3ef48fb81a50006028c09388531e5a3e545ae925715b2106c04a8d9300a619cc12c4053a59a2c1c029897b067d028e001800b004a00042028359024e214c7968f9516ba2b6404a8c4e8007009400580011f7a000c9668a1b00bb002c2208f988007002c7de81cf1436002c220848b05c900060008025034a214c05d4001800200940d281270006017405f83231e5a3e545ae885314ba490c5378c8f0151000e0128001024e02fc191800b019e2d7402e8f2d1f2a03c42868d930d2a29bc6328b370006))))) (q (q (q (ReplayFast.packedGroup 6 0x19744304061809a002c012805d011201840518a7913f2277448f8bd9000e2954747833680c3002c23f80608147009402680890142028c00580a5010a32742f28860814b0224012804d0142028c2f28aa3141603fc55a40a3800e2ab2044c04d00e72144556404d804a02a482b8073004a02a400588eb011222c41a4805d014a028c64e80b314da27e45388a131d1e2774520899f0e76211c0328e251f5201345ec8156809b01340058bd919d230046dd85e1043102ce05086a50bca029401280a900e6022464e884701661c049ff40b3a776280a054c0a500e621f4012805d001611ac03080a101660e6c5ec815714ba02a405b89f91d1e47444ee40a9801600945ec805d0142055c05280a8816f1a947fb8d65131e0b1c4a2890d1b1902ce050807300ba02cc53589f91c4e284a059c02510fa01cc03080a100a6327405285e50d4a38046c440a995162a3c380807313fa009443e831100c3002c16f88b3080a0df45c58af1027a35340ae8b6900c23812052c073140206ac02e802500162f6452e876510162a349218d7b1436128c16240a180a20092030c00b05be22cc3ac8b7500c22d043ff40738146002c0128375014202a40528c9b016623ac0c3805114ba2a6450d8a4900e6002c202936e80e729744f282eb00e502ce01280a100160dd416f88b300ba01440ab8a99151a29745848a490eb22dd45a08bad08362d1a028c00b11660142052c025001622cc3da80b30fbe029457f40b383561ed400582df116620ec8128d351ed102a6005837507ea11045d640a5835603ba051d02b00490286012808b97b2002a035c0011cc90176005802511660b7c427808b00d61f143a6838520a2017404a80a30149025600588b30f8a2f4a02ec00b11661d341c287c500ba3d4a045c08b001501ae012800b17b2213c556806b0016009404a84090142002c459867b01e62bfa051c85300c1028604a8025109e028c05080a915462b7c52940a9804a01ac04a84f70143002c2048b02812b0094427806b0142028c05287cd012a313a052c00b05be1d644598b751682409472d8c99055e03aa051c00b05be1d644598b751f71028605080950ff2214c52e89e51532061c64d800b004a22cc57f878f071a3fac16940a18016009445987b515fe025652e85df00762792035c00b004a02245ec806a8113002c0ca838913d901ae429806a80e7177c430406b804a002c47581ab19363c8c52e85df108e0c546a385f309921f4202ec00b05be22cc6d28e5b20a20abc2e88b411181015e0c6844b093d014e54589ff1c4e2862028caff0f9a313a027cff1093900963fc80018016000443e88a30022014c028895f150a012c02786771966326c7de8a1b04b6009432e8239108e0bc417c82f713fe27dc17d899480a3014c0058001002224b4451891f00a21a140a0813d23ee0974012805680a3002c00080110dea01441b68025123e015e5468a6f0bca1a4408f405380160004008892d166a0df40298089005d014e005801106fa2502028c00b166a1bd451c4011954e0004008800b12be214402980cb10fa009432e83490e1a279448f8a8d04360142029c00b11463274223876c80a31b742dc8c450b6611ac52e8e61076217cc7498a010dbe052c4e0817f1cb2244c48a88f5129a352c050403b94ba2f944d34025909e0002008c00110a22a9c0128001002206ac64d89e510fa213c32e80e88023000400883490016279448f887d08d6213c32e8085193a297401d8a6d0202211a01dc5c7013e28047309383029600ec5d08a6e8077377c1e88a1a80230d2400089e5123e29642ef884f151627f452c801114d61cd43b281ac804b000448f800b1d3a326c0428c9d0ded004654589fd151e1574535400180022ab2001c37f031e01f407b4001834a002c000800300223bec01291f71f7a317402d81d703be036c429803b0ce23e4c05c403b8f9e066c62787df09d10096000800300220694005806f004a00ec22f8aa700a2014c1d083bb14922fbc3c7872b03be313a029c05100160dfc138867129090146005837f080a0ad409c8ead290a2f1c5d88b510056348a01dc00b002210148718000804b000c005801100de0dfc20280bf0002069423587651df600948438c4e804b009434a8d6526aa263c36f870b0246128c2d989c0804b426452c4011954e004401d8001004a042497080010076009400180530015009609380110646014401d8001034a002c23580571dda009422f8a0f136e16ec704805d143a30b46a98b5d00e5015e028812700760004005846b040a015c1dd88811106036405440578f76015c0784011954e049c02881a5012a3bb4008803b0006002c2358c4f04b60d245528a5d13ca3fa46b28b5d21de354c05f89c71d26028c5008b5d215206046d1806b27063b8473940a39c121b944a289c105d20f5204ac03b000600040058053024e0814008800b08d602546c280d91492044c9154095834a002c008803b00020f7462786730ce221cc0ed93cd0d0e18e41228aa5185a354c347841b1925018e26285fa80230d2401d8003017e00040d280570022287c5488279140a10cc3038d7b0d4205bc9264011800200ec02b80510006069400892e080bb015c1d08b0a80af1eec0058c4f0ce20472008c00b07120044029c8c7189d0046162800b0f762bfc5858a49151a) (q (ReplayFast.packedGroup 6 0x21ac7d78d651cfe3dd48498069010b377c372406b9a1a3c6442282ed05de16d2005c00b0ff1019e16f8389050501961f38cdc8017002c52e404f8bce17a401388e112a623242668b5a801700040058007009e0e7c550404f8016013c00389e500ca061ca1f8c9b0efd019600081871936247c2ef8a510c16053a027c00b13ca013c03291a5139a489a032c00b009e27945f0800713ca247c5528a33139a09d44e3404f8002002c0038c9b123e177c4f2810d108d002e0058a988083043c6928d8e80172794005818700ba2924264804110821c143818c2926b63c642984041984e06fc0e3814f1c06008c601401b94de3d9c524400b93ca002c020805d00ca013c31e85d3138e1d6400d88010a7213fc5e4404193ca002c032804100b901969f7835f23be20047fc861913150106027863d0ba6271c3ac801b1a562f843fd8a328017279400588530692017403291a5134e2ab4500806905d22f845ef8a3307ca0f9c0288c9b00822a92032c06100b9002e02e8065134e29bc1b085dd08f22d4c78c800a80cb0594030cdbb00c221044218f7a80c33c646868dbd11c2397c0a4405d80022aaa029c8bd05be0dd402b8229234e07e47a6927c80a322f474682df0ff61e3c69287df234e06145f1404f8e7a07146dd8f191a1a3ebc6ac88e11ec21cda026ce331341012e6c5886c80830ba47f58847111640642f08aee804b0fcc027401188f622fa005c76705da0bbc7b04001801600944af80250cee0004020800b004a22d4008804b00d63c8c3f980dd08b2177c06b802501c20042020c02511620042000c025002222c400040118016009445a804d0082004435d806108a10046005804117b20042020c00b004a3ce4020800103de114400085d5009a017435d40418016009479c80410fe6014422c84510bbe00946e28d4280830144026804100a627144e489b3039a26f2029ca99004a415c0208323069232740298a5f13ce28740e285df0e7a36ec6e285c71c6a1834187405380a6025452e405393b606744ea4041804a01340058041032a019402989b480cb2a64012800b0082065403280531405019602080250e7a002c0ca806504ea014c4fb4065801606544e9805386ee27b2020c025009a01044e289c9137a1c042ef884720ae322a020c04d04be009482b80411536297c4f38a1d135207141758c46808301044ce8993012a2692020c02520ae01044f18e6114b50106026825f1016009436c80410a1a1cf40e1805313b627542ef8e010ffa0be417d40538e7a070c38081c504ea1c7438d8a110f360bac0328e531d062392020c73d009a097c0e1804113b627642ef8c010992004c28b80670bed010639e81c30e02002c23581c504ea010438e8a3f00ca131c05040418e7a070c380800b08d621a413a81c50e3a28fc38d8c831b36131c25e828d059220cc1fe8934804b002c029808917b2000455685610082014c044800b010a2f640008aad0916286c0128600810b014c04480851b2502260058bd900d5021604286310d322ab434a8bf10116014a042c05300162f6400040538ff20094020800100a2002c5e1808900a6213c2028c6910fa197459a8b692312021404f84f5048d027e04f8a8a810b280c4ff89f713e227e4369814280a7002c00080410e7e002c0128041000202245e18051101611ac0298aa31416299c0f88ab480a70214029809f0d2a2d1c6bd8d890172123a04fca59151e067450b408980162f0c4598124810b27f450189ff13ee1a542ef8c711b9e35943f58fb512ce0312030cbd900c21af2020c0410ff101860f787390ba90106005801117b2279400880410152002c45987c50146009464e805106920134030884f18d2055c1e38b410abe15ec50d87290e96211c4e38e35061a297442f8cfb1495018654680110082002c45987c50146013405240418022002c5ec804080a7014c5514041802201440088025001602cc0ab8041010a001c3aa4041808202cc0ab802506923b440308aa314f2282c4f78a6705d230bc04f8c23011238f42648f8b1d920e6c6fa4061808202cc0088025001601841cd83f50fae02f2020c0b3002200941a4804d1516270c53589fd13c2296439e81c504ea0ba415b8a8f1b761c0c0038d29152e0224352839b008102f6008880b017a128c52f40bd86920134005846b10d202e44ed8a5b137a27dc15982e928ba0cf47b940b98d2a22043f5898f168e177c7c989450e1619446b28e4f008a150458a40b3909e2ab4008884f151a108402691a501662a8c55a89ef13a209d453340b3801619ec63840958e7a09d2012c00b004a02541b680b2816f3e4c52e40b38166002c45981b321f240842bf86848167002c20288b321a6158a04ac9e5004a0254546800b11661f14051804d10a20292054c00b1166013459c8bb516810296556812f1435028e67b800a812b214c04a40a191d2004c49b8f2e812b002c01288b3044a028404a832310a202940518386814b2a2c5478a6b061224aa051c04d001611ac7688eed143a284c2f284e9110a1fb43f58e6717290256005802517b2001c050900f01132ab402693dd00c30134005846b1dda284c05b8a1080bb1ce4318404d801601344af800b004a01343e2874d20a222cc16f809516ea37ea026c02500ba002c0268061011222c40518a7913f2277405e8bd905d2) (ReplayFast.packedGroup 6 0x2f452e81a310d649d44f2886f078e09bc23580c10e1a34340e88a6f10a60692059c46b0646090c05941db808206c459786c516360dec7f887f719e502f605e8aac83a3202c3b2904d0ad215ac36e85f30d1e177c0d840bd811602f454640b38f6602ca0e6cbe7042502ce220804101660f143ef878301ba22020e5c68f036102f605a8a5d017a11ac02e81c5818229ba05ec1ad017a2a32059c04128461e1c3c28dab1c16093c2aa83f3016502f60d1874d00ba0b7c05e886b0f1e21bc61883c70d1e06c442981a513c906c602086610aaa3522078ca1101e2030450941ad93ca054e50d8c5f00b902d63fc80b5011503860918cab0fbe22044418695083619ac0209060816b2ab402e80b51dda03840d88a8d034611ac50d880b035a495c4f28d0d248629245378aa5138e263c7248ef9184a1d1c4708af7014605340a98c0f12661b8c30981bb0a223cba0d6c7b3035a19ac08e81c38cde00ba0d8ca8d034602d477680e114360ed43a5846b0646090c0e240e193ca2ab405a8eed00ba2a3450d885301c206966868aa514023be444581a511c103860708a8d034606b634a87b3168e2204a23841b0fbe11ec55481e11b2e0fcc1df40b593ca017405a9226835719bc3ea40b593ca01740d683b50362068c0d692b30356070c55684dd09ca4acc16f874d016a1f540e5866e816b46d416f874d194a499c0e58a7f0786419c1df81b5016a09520e5c0bd1519070e0d1874d0385071e337866b005d070e84481a2836718940e141ab85be1d343d98eb10356329462d84e506f646d4168800f11720efc00f8485045d06c60d181ad076a1d346a741ad88d6068c3a68c5f2566214c0d981b109c61cbc0ed897f035a2a5c55a8a79069607165bb8c1d0faa043c8f841b1837e06cc429844106ea0b7c3a6801f0ada08bca548de9036205dc0e284e509ba46d4168800f078107163a681c39ad2528a0dfc44106ea1d344158ca518b631ac03b931d0e52003c27282d083671d343d98eb1194a316c27282d1001e47c20d6c323110a263c4a28a8c83571ecc67a41a79f6a34f447641a59a26238c44088830d3e40d20d1c0310ff100060008d5c833b000465f419b800219320cbc0010d15064600087508317000463c41858002092a0c0c0011c7505ee000918c82df00040cb416580021f720aec0010c15053e000925082930004587414380024d7209ec001132104ee00086e882670004943412f80024b02094c001231d049e0008ab2824b00042d041238002165a08bc0011411044e0008a3a822300044d7410d80022992085c001152904260008ac0820b00045284101800229da07fc0010d1903ee0008aa081e700044e740f18002288a070c0e100823fc4362804e81df1ebc56a403180622a62075cc65174237c45c240e98cd601048f84031800200c45558c59154e039e003839e80630004018930281c301043358d3281bb1a3c330405180820efc8338ff11636013e2aa866080630174556800b0bde014440589e5009e00c454640bd8d2a02f2018c80b00622a4c6e840319e323ebc6868af713060374603803081bb3c647d78d0d1d8d013e546924314de33047d78f19131e23840518c0f1372013c39d8e7f12d9013e4228cc11e323ebc4708c0f037e0c2c42088e9130e263c0279097006216c2051ce330a51014e58d866080a301444f2800115564db40038c9b123e213c4288a6f07162802028c05d26da022c005866300ba2ab44f280dd0146002c0298051030d014e62f8a1b01c2269c6868f190eca202c0288a4900ce29bc31080e700a621ac3d6871111c216647b7405398be286c608805311c9039e33c8d2480a703840298847022e3972029c2e907fa280480181b900a5038645e88ad10b503766b6805c8147028c55640d783ca0352051c05d13ca4db400580a3244d035645e91a7106a20dc2e5946481474694235880b0bde271c0e28def0cc6028c43540d1a2fa19d43dc82dd01a24c8456591a681a3174c74340cf8d4a3bc42f286a5207a3fdc76b8e67131e3ffc32d8abd1729032e3c3846f106e0a7417040c58026103205ec86b0f1e30c205cc5e50d4a40f45af8e33131e2f6a059c111007d02a62f286a50ed244ea04fc5e5013e399c7fb40a59b963ed46b38c4881471ebc68687ad11d224dc16488e5129e249c57b8799038a028c1058dd503d62b6472e86a92275028e0e28def0592082c0f9800513721c146cd84cd0e3900960c98024814304ac8d1409f80ce3ed481e40678bca3fdc81e8e331f860a6c5ed40619f2601a4109400b9532002c9b6805c8037263c04a400b8ff22974000800b101601841a4801b1542278c1b08213135a214c050401b80c20d24033885300350186000800b00ce202c0308aa11516278c5238be118be28c450c8d0d073e21bc4358765000e0f1c1f2878f209a2a8c26290c91aca39fc25185fb1b1e01a45b789c1152627fa030c00100ce27940c38061155501ae0008a951582344c923832514ed019e52e806b0692002c9f7809f13c60d7c1b0875905be2694429806701422a8c45383ed1b0502860008a6d1516461c550409f80ba01ac1a4885300d6279404f901f14dd027e17f8cd4812b38cc5ca406b94ba2a64035808b93ca0226913805c80d7002c4f2850d101601ac003839f00b901ae235805d1e3234340358a8d155a))) (q (q (ReplayFast.packedGroup 6 0x3eac8548dd515f100064298607264e032400a86d90076247c5008aad05d201944e38743038229d46868dd51f82106c0008f0f1b6e2be432d8dc90b02472c3c794150a9e46d41de8579077d000648f8aad154a3cfc0008a8880cb214c50082e9123e2ab430380c9002a1b64235820500ca198c4d382c314ba01a41f383e501da10ec21c8f0f1b6e237448a865b1bf2041c06687410031019610288531402247c55693270062032400a846b007602d433183bb154a01940008d0d10ca292205ac3891b8101961c4819500c901d635784371109019669d861a802b017454689e500ea005403280b50297247c50089a71f760b6a05ac0c91b3a054c556408b909e2ab203aca8d011601d448f89e510fa00540328d9d006200ec50089a703160ba43c787ab0f261ea47308d0d0b66052c52e815515f2248c67e80d91fba2922045c075123e0054032803b140a26ac7dd8f8280eb27945468aad00ca34340648fab16ba28048548d1301d1019642889e5155a214c546803b08d6317c191808b14de490c50d8c1901824e543ef806514b9005602e8a8d08d602fc00a80b5031a279448f8075019228044e382e91a1a3c3c0e0884f14de052c6ef8ba0831b2ab454689e500ea03240a9ca01138e0ba453a8d0d0382344c09fcb5d01d33c3c57c40b590a22a3455680b510a611ac07481c514b903a601d8853017e11ac6b58a6f248630649ca87df00c902d693a801580ba2a340d6839b01d2279448f80b5069200c43868205017e00ec23580c91a1a21ac75c886f17d216cc3d4802711ae23944a989651222237c00a815314ba04fc47d80d909a229043488ddd18c9054e2ef8f93060217cc0a884a70a8904fe38685ef0c4a358406c84d1149103a602e89e501d22a32083caf7119e372440b40e9816a2ab405f846b019234347d58b5d140242a468989c1065a2be2064c03b154d02d64288aad017e11ac546805d10a629bc34d89428117090c546406588823324124866b00c3107c8f84043838a2a3201dc03b069221443fc89e5008600ec1b0835f27de269c45e82df00760d244c5885b032a11247c685cb0e9a002c319859120b649f2021c7f913ca00ec1b089a700c200ec1af804327de0d240328aad14ba2a34925805c80cf03c450b4065837e054a030c03b06be0d8402193ef0692002c0328061134d0196556818700ba019454c943f19360c12032c7651016317c50d8a6f1492019c07440618eb208b2021c63700770174865805d027e041c05a806113ca247c04581570076247c0ab8007089a2a9452e8a0105d201940648a49164e317c42f87a1008503260ca88a70ba618f42e28e22811704fc08380b500c22794003891f03462b1c0c68aa5011629bc5008a49134e271c17480970026383438487071cb20a9c06481d50d4d022e09f81a313ca022c959418d827e068c03089e525661d342238b7315ce360a09fc05d1016068c3868061123e001c4f28107027e05b6537809f151904fe5478a710d2217944358cc11d7219442b2904c820f213c03040b590a2018204fc6910695010e72782370085022e0d9810680c3018404540898ad60f848264061955a27940d68089016a202c030805d013e06cc0c9409f8112018402e880b0326022409f806100ba06b405a880b1a1a05b45378a49154a027c0e8416da34e2dc2083c8bd0c66065433a91b522fa10f43e482dd0d0600fa030c1ad011202d40838445036605b403081111cc20432030c80b00c229720b6c6bf031a02b476f816d0ba204dc0cb41b3831a22f433a8e511595041e02e813f035a022405a81070366269c7308a5c836722f40ca82ab187210f2083c0b5117a068c31088ad020e19e48be87d505ba06ec0e686fb24fa1f7c441841b03650736250849d08820e5a0ddc8bd032a310c21e849d007e41fc28e41b38932214c1cb4107917a1d34083413f80ba02d40d18ac7035a0224405813f023a064a09fcac7101604fc0c9ca5d039a29ba09fc74b117a04fc0d9801d059e064c8da848d042906ce3138ac70e96174c45e8537150614040cb803f05ae00920c9c8bd23be065421e907e827f189c56388bd167e0b7c3fd819703261644012411d831a22f42e986bf0c4e1bfa083c62122fa0b7433c87d501aa20fc41b8d451cb6041c37d907d055e007c429849f22ca08ac1cb4107a2fa06cc6448c5b107e351497486e71702187a076cdd515263f02044c7f9155a279404481ad0736076c05a86d903461c34235811d03de017455289c714ba04fc53785dd1afe335c6868ef91c662bdc4708027134224544858fb5034e254c0c181071106280414981f1004229243a38bbd1bde269c0dd80ed011a13cc7eb88c883e314340f989a716a62c9426787070ef904fe02e8a5d023a2a9423586d903ce07a452489a71a1a222c77c81f081db110445e819506ee149438f80ed093607f409f90d883e722f48ef81950d6a1ae445f87bf007d04763d98665023a22fa0f8cbbd15ee24546fc41ef967e1d348da86690faa34820f4c6b3117a065476f85d10b9622fc8da8ff11675079e0f386690fa9079e45e8c6d03c30b7445f41db8cc602d206ac7b301a9074612b886a834b297c0608a70817b1a54440898f1aca39fc5ed8c251211014e02080bd07e646d46d5854f0fee014a05ec1db03620b5c58d40b581162ab4546805d016a) (ReplayFast.packedGroup 6 0x1e406a8853019e2b8c435880d154d03560008079019a1ccc0398ffd0232353c429806f003a026c31385d301aa2a0c29c811d032e1c9c0a092d4830729f4553414f87ae2384826876b1ae904665248747138d033650d807900660334429938f0d52033c178843315c63dfc91588ed0eca3c4c5ed40cfa3822812066c00100f2033c3038a1b00e61c344058ffd01361b6442980cd003a2974786886f10d6177c1eb81190f1e04742f982130ad6413457b876912ae25a452489c70d5209da08ec8bd0e96189c2e98c6d161a14dc16b88088233202c3868765115e17ca06ac74b023a0352066c80b0066181c05f8119042627da04dc46b01d901e630380790db2214c04d40798002033c50d8073019a214c0a9814f031e00ac0148403032621ac3c790e3003a01e40c1819f87421ca20c9c00103ae3ca203cc001005646ec014917b0aae155403c8a9f25aa4c7430b861d1a8215d20c7cf59031e003407f418f80023d6407f84e105ce062a0a9c001024a0dfc037924902a600a4201807d031e485c5db415382a63d64006418d80020db40148403256a47ac5db418b805a3d642a7917a819b286c4058853151a50bc5008f0d1f2a03320c1d2d92156139a0adc7b3001a50120aac02922bd04662198118801b0004016854f22f600345e582e682a700045948bb8829b0c6400040fd905a056a067ca1b00e6033c07e8103022b4704553407f8002138c03f8c508207000433c917d005a077c3ea92d50c06156a07ec85304c903b654680e980d22f5a067c073143602343318a49151a033c5538f2d0cda3112067ca1b00e6198c5468f951e1a202c051942f1402033634f82f108662b8c7bf826317b6222c57c40a380020db46d080958cd60e92047c00106fe18947aa408d8002138c628866b00ff31542ad407380ba2ab454c8073143628cc9e283cf08ea21b480580ef209e11ca039c05d00e601fc1da4073953200041b6846b00fe286c5568a6f00e629746bf80c10bba2a345af8edd1e1a01d470e804d14fa3fdc44187ed154e2a9445e8e1a80e70004235808d011e46943a28ae1005a45f4039408f800229bc1b691c1218e02e2046c00114de02343998145234a061c16f8ae10b9e00b42af917d151a490c60c8cc10fbe3b7403a898f10722be43db884c811b198c000836d218e2a9453780751dba3684546924318323c347d78b61131e238457c841b027e028c2c98aa7181e184c692819f011a19ac19f8ae11f9901fe02e8a99155a01fc36c8853011e181c50d8a5d01363b7404a91c10425026e50d8a0108660bc4a178f7f16ca026a064c001117a50fc1be8e1a817b01a44378a151f2501fe54c8aad10a6286c5468a011dba3c346898faf1cfe0bc403f409b9f6223da04ac5df1f261ff402f82fa80af000442b88bd06da015c3c7943f234e20ea047c05d155a214c04d80950c0e198c50d91c10066271c500942f10b20bc457191031c4a1aa47bf8bdb03d6023c56c8e531199026e02e8aad10a6025450d809b23822a6450080bd05e210cc1e78bff067502f60008a33016b0df48a4917c8137198c04ac85300ba286c5568a991dba2a34500942f1f5e3c347ca82f11efe1a7c57c407f9efe2be203bc06915462f5c5454073817a2a32034c2fd000101968548d6f13e5000602e89e50002489a030c7d322f900ee45f803b1bae1a2201dc8bf006b0fc468f400180021fe2019c437201100c60a690d480373c6c44040158dae00ca005d1c501d1000602e8001069201cc00a8001069227941af8361134e214c5378323019211ac01d800b1fce03645248c5f1f0e286c22080310d4a179400d8ff6806302d40a98aa51e7e48ac93885b71a0a1abc831892880170054000834913ca0d7c1b089a710a629bc064846b00162a643d193270736198c0188a491f0e033a018c4410c66065436d807f0b86301c4368aa5078e338c5b7811b00ed00064f29327073600c406480150db211ac01d800114de01842f28065155a22a4223885114020ba403489c70e8607044238f0f1a1a2bdc04a8825006a1a8c57c80ed03da0ae4286820b10260e846304035904a235c4a3891111ca271c17485e5019a00d421f9369064e026c0f58103095e1962066caf7138e1d0c1748af901da07b415c8e591de2082c04d8ebc812b23843ef8d151c56226c40d868f154a1f8c38487070ede2be446480fd0cb101a600a932700ca2ab44288a01088e22a40308001019208141748a6f0bca3c3c4238d0d1f562bdc03483c71e4a269c9de8097219e184472c8e8880d3314c136886c80cb01840008a6f0d4a2204064800100c24c9c1cd806900ca2802034c7e70fd229bc2f2846b0646025468040618002247c1da89df264e247c0008a6f073600c4064801508d600ec191844102a601844e3874311023e1c44186af172a0a3c144881324e21e3c5528db9282a00fc2a7811523e1018601d801500624c9c4ef844102a6000453780c911021abc35680691f56343403040699afe198c52e4061840a277c22081530db211ac46b8af7122e24cc4b4818300c2358c3a08fe71dfe16f44d382cb019a2054034878f12462972030c20513be11040a9891f08d60b2c9388813154a1e3c6dc8dc3282a153c03041538fbe0eec6648107849222fa076cad905720722000c0c90002214c500884f155a019678791c51a1a)) (q (ReplayFast.packedGroup 6 0x6540f080f11885015e00080c9013600cc1a08669029e035405a81e101fa000442b88bd03ca015c06740b58136063c0f080b482b727141b489a4829f000433288bf16520b747cf40f58d6a0dba064c03301ea08f400080c9015a026c40580bf211e262c20d8aad01ff221410986a514a903d607a809a819f21b41e380ce81eb00047fe82df016b015c43540ad8002026c45e8033068202d44298d9f174a01bc3158195004203d405682ab05ae1284078c49f1652106c2bb40d593a20da44d840cf907a42b424c40b58136202c019834110a6032406780b5040e070205ac0b50001033e000898b145a033c0b584691652174467640c980023ff404d80c910d5033e0008d191459026e0ad809b076902ae0748aac81372ab404d8aad000203fc0ad846b101600cc1a080ab0e1a028c06781f721f603c406a81a5111603740a740d58002250406a40cf8002056c07f80ab0146033c32180210e1a11ac40580bf00060e942af8a1b151a053e7868f9512861a7c0a740ab81fe00cc0558169934e03761b489c681572a3407f814b00660d041cf80dd005600b43db854f1b22384c8d38e370156104a06ec001165203742ab831904fe457a0a5c0011d5e2f741e38b29259a21b43c78e13030103fe5468aad00023ff416f815b00660d040bf814b073e03fc015802d0f6e153c2e6917a81ff000459480dd0aae1554224831b092e0d6495a825902d10376235806901fe04dc06e890882ff01a4102832308d600cc05f836b127624f448c814b01e23e54786817f065a2bdc76e8a9882b711ac0198853039e367c05f8ba502c235ac0ad416193860d4c4fe415b8002073c42980331b3e01bc1a0816114363c340f9870d017e11ac4058f9512861a7c0ad886b029e1e7c9a48a02829f21ac0a7886e82b700040198d9f0682056a0f9ca8d0002073c42980331b3e01bc0f280bf143611ac55689430d1e0e7c0f987df03fa46242a7802f1a4a0b7469b41f3912607ec4414161800200840478625240646240b0866b1e0200bc1cf91a712f1073e429880b006608f405f81cf042607cc556848f1aad081e1aa8a00839f00047fe839f0002052c0198341040e073c61c8318840f00041038941027634948bd42078002153c2ab80db23f107f633081371b2107ee34f8a4e83f31d2c66f41f793860da44d141f380022b842bd920283df17243fa8838809b1774026409f8002027c43783c71a2e41e20eac7a90f3e2aba04ac001123e04940c680948387000428a81c2834701a44378a150bf5067e5708000829700043358ae082931914195409f94ce027c50840f7955a03a450b91c11521027e8e08a60812f22fca46800080670174956800103aa025c04f8033123e21f407b884f0cba29747c9886f0be621ac02d83c709721e3c90b819e81ef07543868097013e00cc48f850d10a2068c07b8f0b1e1e3c340f940f788d62ae40f740978292052c04f8033123e21440fb80f7154e286c42789a7140229bc15382f11a22025c3518e591e2107de0008033029607540fb809f10a201bc48f8aa71e1e286c78589a7109e29bc2f28d1114022a941788d051c9e1e341ec821c83ef0004271851522f903de000863301020dfc0ca80f71f9e00820f9c8e5129e280452e82f10bbe17cc25384ce83b7167c4c28a728347027c553414b8066068c54688510295068e02e81a30291072600080811881068e0ea81c9017e027c019891f08d6068c1d081db10d61e3c0f88f0f0f5607bc0f98a590bbe1f6a0f9cf0d149216ec62286e50d2e377a0f8c21314c107be50f8a1103db3c3c05e41db8002027c0d181c907420dfc0ea800120d221ac437878f078e316c35b41a38002068c01941c98002027c019891f03b644940ee852310d61e3c39884b903923bdc8ea41db83aa000443783c721c5075604f9176839b4054548409f813e017208ec11d019d072677b8a10835b00043a68d708333084c52e41979746000204fc09f2559033600080cd00dd027e0cb8033000e247c50d8aa50392269c04f88511402066452481ad020629720d6c5df1c9e2f3459841998002214450081c9134e3ff448f874b158e174c52e884f02ae29bc04b8c2f09722fcc0cc409f8066001c552891f151a027c0d68a6e83930004453837f0392065422682b1093e38c456b847d0af6208c39441c9817e001c552880b123e2a3404f8a6f0426023c52e41c1842626720dfc9a9013e267a0ddc00117ba3abc140917c835b213c01941a390a201ba0cbc033000e2a9454c8a1b123e214450082f1109e24ac53740338066052204cc0990001064e5c98000806701740198aac822b000433c8d5100f201fc1d0404380022ca48714033808600cc08a8a1a80f300b48be403380f2286c01980428153016c05b40338066202c43580a914dd063e000885706da3ff43a580cd003a063c015840319ce38c426b844909fa14ca0c7c0011ffa033400e874b10ae22f43ea83a5161a31b427082d70a663ac4404418b80020db46d086750749050607489fc823b00041b68da10a0d010e03c8043076901ce26980008087000403980430cd203f633283a4808701cc03c846b0146010a06ac00103160e92021c04314b9033e3a580cd0c8e00744558001019a00743a5836d16520e949358ce709ae14e488480fd0e510336000836d0e9633e203cca1b019a) (ReplayFast.packedGroup 6 0xfc347804e801b000400183ef06fe0034a42813902be0c6c01580db00a2247c09a8b49088e046c7cb8189158a125a028c05d00020dfc00183ef0636016ca108051016e00041bf8003001a5214332800106fe000c1f7800d063604e406d94850a96057c016831909b612dc5568125176e4c640c491e1007e126428183b880a300040019421017e202c0cc8001001a000c1f7815f019a0dfca42831b0272036c26d83192842152c25b8051076a00842818b511fe200fc7cb8289046607a4000800307de0c6c02d83190372297429585f513be21045468d651cfe2b6473981af138e07ac5004051800204e41bf83ef0636521401680db09b6152c25b88531d3238a4284404b80d2000c1cd8a8b153a21ac2dd886f1e1e0284372400d80ba00348bb4043954e00ce3d18a98801b01740008003026a202ca10837f07de02fc0068033032a22f47cf843d0936106c22282ab03c203fc5694033901611ac1cf8033042603f4533400d8002000c006837f07de01bc220839f006a338c813400d8002000ca10837f07de02fc02c8a2d14ba0034025804301f6045c082815d0e7601ac0c88021024e43740c2404b80020b7c1f78b49088e229c9d3404394ba202c1cf82130067000400183ef008200845728ad30836072c442402180020fbc028400d8002000ca1083ef14ba202c05f805d04262dbc020839e800700cc0018021001a21440a3401d9e960002006c0330042010c000801d0042000c48f803303ba148c00680e5021a0d8c09e85df14f50036000801d0a460774006804b0002000c48f8033068221bc1e38d170641012e01092af0065010e001885115990086019805700423054001402180ae000c0198075003a015c001891f00660d04033800d0086177c01088a9032a012c2f9886f09720f1c8468cad0e61012e019805700ce00340218003017e027a010c0010066015c033800d008601bc0258003123e286c05f846b02c2027c0108c450b7621ac4378d3f0d2e1eac1ec8084813f329c48f40959fd22a9a03ac85101e5019e000803301020d048f4886e80af017400080570006247c019834114ba2db47c9405780020034019801d0a4608f200ec14300ba039c001400d90a2000e0198003016a00cc00180f1001a007403a8a1a801b02b4001c0030066003403380570216007404a8d9f014e03548e08665000219a41d240678066265c1b489b680af00cc00e800d000602546cf80a701aa015c23581f710a6019c7868f0b1f2a3cb409f404b93760d4c4fa4043a8c626f2010ca0506a6272a001c001001a007404f806f004200cc0798ba502160d0402583a10176010c0008195036e41a4315800304c23d6441440bb801a007404f803301e62e9450d810b00ae11ac0b0810902a5027e02e810b018202ec02b809e818300040aa83a481770004085805708d600745568125031a0e940168853018203dc03380bb1eb247046f340f7801a007401e82e3003a049455680330682495c20d8c39093103065308a91018229ca04ac9ab06d2272a047caad151a29bc52e80c100b9015e006803302d201740198341001a007402b8021025e04440478aad08d603dc04a8a1b02c23e540948f0d1e5a3c2c09f412f8002065462b411182220172094c5951d350446088801d08d6003407b8aad151a286c537814b173e2802088c00100660d04901857b02510036006805c8087007450d8aa714de28047898f2d197a3e1c476400d825e00340888043155a012e00e80d907764e3c9158b011e1e4d5c3c98d05143642843b540438002077402187bd1a350036000800d025e081400e8033143608f452e8059149201747868069028a2a9c54c8f0f09921e8c025409f803a027c332412f803a286c006807594ba214c03a8a6e822700042aa86690cca0524330400d80022b8433a800c80eb2ab402e8cd700ea060a084cd6b06aa0502006c033001a042411e411180021d4ca0c410980d22ab42358a8d10a629bc34d890900b900360008109003a2ab408593db001a05947ac400d8002007402c81090216148c2358aad00ba03dc9ed938f0d1e077439892d9022200349c0866124f24d0a088c01d155a1e149ed410b803a050a084c001021247ac1e3886f00b9042642980bf155a11ac546805d1ad605fa080cecb000103ce0798353022d03f610980e914b1029e07983690221007600e80a7006603c61048a3281cb044c1a781168193039451e40a7803a029c01989c706ca28ca053c05d003a00cc05a800110a603c4064801d00660d040538197030e286c5568a99149229745378a33278a0f3c6378edd26b6177466b925f19762be43fe85b5052a4032078c001019200740198fcf016903763c287870196153c2aa838f2421032600e80c90212042c097885316c20402067cc391d5d032600e92ac816b28cc1b389a6815b0004757817b17b9026e5a18000803b007402e40579642000200ec001101600cc04d80c900ae00746cf80bf211e066200ec0570192202c019801d01ba066200ec001016a032400e8119015a00cc06a80570136202c1a0818b02b6431c05c8a6e803b00cc06480b5003a015c04d880b0682033c06e81c0819f000442b862f22fa19d42008e3124d641e422481d30c061b1c9b140b58002026c02b80bf211e202c0cc40578002032404d88bd00660d0402b8d9f174a)))) (q (q (ReplayFast.packedGroup 6 0x44a558075008a00444298a01001a02fc519900b10de09bc6e581f12152002a03ac003001a0044024886b00d7247c3c78133117e092405b85a280c719ac33780ef013e00ba024c011017e0124031806b02ae21ac0f8886f0f521e4c3d58a5d00db02fc2fa812d004e23944b288fd0dd601b2035c91f001a2ab40248a8d14de11b45194063809201d4031806b01162a3400881c907420204435886f0f1e0f1c62d813501c5022e008917680d7247c1da4063802204f48bb40498116214c031804900060e6c4358a5d10de01ac2ef826f0bea17cc74b812d0ad610a407d404990a6003448f8aad00c6181c546942714ba28cc5008d6516ca0122035c00d002227cc4fe8a051aca3c246b7900b027d018e0318011027a07240a983a10cde01a6435878f01fd018e0228063109e004400680bf155a2a345198695110a39340f88d6510d610ac3d5800a80c70114303800d123e2ab452e8a8d1466359473f8dd1009302fc1a78429110601a46424045801a0044001808101363f44435857b0f1e04cc06e80ef109e161a008c05d0022000c022806300d6247a022c011000e011448f816d15490006024800082c30b9c000415fa3d600020aece190001056e651800082ab34c40004153833a00020a7cb8f000101a6034829882972bc40004149835200020a2cbd50001050e227800082830d5c000413d8a46000209ccf97000104de83c8000826b429c000412f8d960002094d4850001049e6738000822f49a4000411189260002086c1b70001042e18e800082132d2400041079aa20002082d3630001036e06d800080e301a403840ff9632000207ed365000103ee03483e881ef4bdc00040f399ca0002078d0e7000103be977800081cb1bb400040df80d2468a06ed06b000103568368000819f333400040cd92ee0002064c36d0001020e04180008103020400040c195ca000205dc31f000101b6034806c816f0fdc00040ad87f20002053c3ef0001028618b8000813f077c000409783ae0002043c1d9000102160ee800080fb0df4000406787060002031c001114a02048be8f4f19ca4ebc83d4045909e004602e80111559005e09180411efa03742d18b1b0f061982008c0110006005c405804500c6019c1da806f80020204901917d09ca3652031c001008a004400b880b017e2df40cc40458002004400b800d10160214053819d0509004600b8011008a0ed402cc00100061994698404794de011c2ee8e32808f29bc52e8aa50bba2d7c5cc404580220114546846d14dd01160068a328023000c0228017035a00344298acd008e198ca138b6511061f7c0088a5d1466271c524900b057a280455291ab111635f447288e11f62397c17a84bb0be5011e034800d002e06b44298acd0c0e0114386880b017e048c023942716ca220c3ef805914ba28cc54689c71492402c435842d057a35f48268a030532018a02cc7b301b9011e0008003035a0034040920303560a8a022c017101602fc0e4805900de005c001804700b20724386880b14ba01a400680bf00060e6c2ef886b10de09bc5198dcb2016509c5b28d7d209a20142b585650bf2054402281a080b3016400b874b012d016600b800d0006072440580bf00b201bc00b81c90006003402c80471016028202cc001024606a402c87b300a201040fc80dd01b616948d3405980021d2c60e948d20d600bc087807d214e2e0a023c001183a34c200bc05d00b2005c4058067008d0166006809f00b2005c000800322fa19e433a839f07ee09241de81630a5e0f0c04389810236156204fc059002e202c0dd806680b3000400b8003073e010433288bf20d6447a023c00310de0e7c1e380298082041c1e14017901602fc00b81990002011c01481e5001a01d4091800310de0f1c60992cd077a058c32080870541005e023802906a20034405809f002e015c405804700520d4404f8059002f003405f8aa313a228f47368016813f00040018081000219bc335839f005e010442e402980522ab200bca971f5e299c0b78f5b10de402c07788e111ba25a400b8717037a397c2f94029808e202c04f80850052029e00680a1817e084c06f4029810a003405f800300523a84274829b10fe5004314886b28a235ac2f28f5b195d00a600080812406137c1cf906b03364bbc0148137165e078a04fc00d00b2015a023c05d008e01ac5348000810b202c05f819900eb033c000406f8426299a035c80b00cf02fc0cc404780ba011c001839f00024bdc45f4047801a011c5568057873e000c027805180020104028404f8006010461c83c320ce0efc20d8b6708ce220c33081670fbe015a023c0470006013c02c885315a501661cf802b800601042298c390055013e0008eaf0cd641aa023c0010006003440580bf0a1a09ec023804f1546282c5338a3d152e03240b7900b1eb621bc1cf87ad01de23941e38041120a25a419783bf1f463dec20d81750bba178c6f2404f808e1d640068123073e0004001804100a2000c020804f0786419c1df8b6708ce19840b3878300af155c3c081011b5501461288b2f20d61edc70940478002003413d88530dfa011c52e404f8002000c83585cf000601043db854f106a3384330404780d202fc0278a79154619740b7925f0f5e3dec6118dcf11ca011c84a404f98720e7c015c00300820efc20d8455110a) (q (ReplayFast.packedGroup 6 0xc06780488027006c009801700322ab42f780471465006e00b8aad076a1d9400b880b008600aa00bc0130032001400b801b1559008e0058171084e024c01184748037181c40580050016006c4298a3300662a946509427140200dc650886b02fa1e8464340379f823afc0498023878e016c0ad401b800a1c34437886b04de013c8058ef70ad6008c82640178016000c429801710de0f1c68b815a802f1ecc7be814f0082009c00b8b1b0cc215c406e401394ba012c1da8aad0646000c00280350096006c00c800b00b22b1c51989a7138e2a945378a49194232ec00980370fd61ec201bc03711ce23b449388ff1bd6402c038825708e221b202cca3300662a945469243169a3284445842d02fa330485b8af88097006c00c80050016000c4298a5d006a0e6402b917d00962ab202bc02d013e0352025c003000a00d40058a33151a269ca1389c7154a05f415e8ca1190d00d6042874d03260dcc3ea808301dd006e00d8a5d076a006c00287650032202c00180430082009c33581231956418422a91a68037006c52e80050f66053c00c800b0006214c1cc81ff01fa00d40258aac806b188401a810a8097000c09180e1195627f43ef8b9a806b007404f917c803728cc00ccaad08d600d400c801b0bde202c027803100962a945378a011116497c66b809d034e36b4470404b951a071455640318006029c0058a87026d006e001880b08d600d400280cf003200cc027860710a6012c36c81e714922ab402789c7154a2804009888b0062015c3f5801a80af069c4b385c109f6256c4ac88d912e21ac44c7404b951a00640198853009621ac4378aad0a1a000c429846b10160e6c6b28e7f154a280444581a701be259c0bc8fa2803300d400180a708d6202c02780410031013e001839b0bbe21bc109886b1dee1d9c2b580de806b001452e8035009a013c556800b0c460a9a029c0e91d9d013e002846b14ba00d4026818b009d013605183b4806b11ac002803514ba040c429804d009f02ac546404d800a0234546804b949200cc55680050006033c4e38aa51402004c4458b4d1a262a040d3825711c221b42828ae8806b29740028103006901260018045014e002c08b80c908822dbc37c9005067d00d60028aad151a1ecc001846b073602cc0748053076900ce00589a68053177c3b34027917e02dc0144005800a0172011c0a511c10016002886a802b2144072400595324de40738005073d004668885e500060e6c7ff86a51a162d7c04887570956194449c854500460802002d1770eca0014008801500060104053801983620304347841b25a50056556802b00ad004600a8a5c800b202c0018765000a004400c80430cd6010406e83c3077e4b340728331029900660088853000a000c435886f0f1e0f1c8328163259a0392008c0050006004400c83b48043029c088844509e100660028003002211ac1cd802110d621bc3c7801900ee1eb406f8121004e002c6cf803300060e6c43580770f5a037c05589a3018a2912019c9d101d2270a00cc1b30032035a013c19b005a15c42bd906f025d006645e80d08023029c74c92cd022d00161cf8005123e1d9400880158bbe000c1cd803310de17cc1f183e11f2621ac2b5802711ae25944888151094a0052008c01114b900161cf8011000a00645378a5d24be1774001839b10d621bca55833501be09bc5af8c21009a3c545534019803200143b280031016010c028803500562ab2002c765003200440058003073601244d38a5d10a6012c2ef8f93006621bc4358ef70ece017c1f094ab0ad6009c46b9427082e25944888b65000a201a025c853003201244358a010016269c00194ab00d628cc2148a8d110605f4553880f0dc901263b28011101601244298a5d0bbe21bc435826f042600cc7c98ef72016017c2b5904d05f63dec1798a008093000c00c805110a600d60278aac80330e7c00180450016004400c8a5d08d600cc04780f5117e044c7f88034806700cc4354019873e006443540458886093c09c40198022297423580190067177c001839b10de17cc137801f8ad602f200cc0030f1e007c429846b040a002c1cd80212956269c500823d117e0734553817316ba316443787a9215223c402580df11be0064206401f814e021c16c9044802321ac019943f0022001c5534011954e0044a1f8765003e010e53780b91559007ea1f800301ee00443c7801f10a628cc5008aad218245f4546401f800603dc00580a700fa0b7c0a0819f028a05744298f7d09b2153425b820303ea13fc7f8801f029635dc1174011a87e2a9c00180f7038d002e005805c801b1f7c030400b90d6002c022800d02ae00443c987a90f5621bc036804514b90036022804300ce1eac4ef800b001a50ec52e8a6f24be1abc2ee80651341010e0228043000605542af804900221e4c3d58a5d0016055c036886e8023004405f81f08093010c02c8048808b01140218049002207241d080670f262a94086917c80cf0044553404580861e3c00580110006019c09e8085029204a4078873100b612e426d92d901b641bc52e92cf0bed010e0088042801721ac05f8003001a0044024800b0f1e214c022806f03e21ea43c9886f04de29742ef806c808b18ac48f86b30cca22fc06e8129013e15f4077816301a6091430f87310962036a005c86b109e) (ReplayFast.packedGroup 5 0x56008800d000a002c001801b004621440ad808300f2041c7ac802f013e092402b828704460052011c07901b9006e008800d000e213c48f800b10a200660ed807b1e123c3c80588d71222006400d8dc7001a247c0058c3b0161006e006891f0016051c787807b20163c2446b89110032238400289f914d6008c0be85b30da9006600580030736267c07589a2802300140148019001a247c235801b00223c3c001803100160e6c43587ab10de037c05e812b025a26744fb80c7109e33a2014c0050006033c00684470272006c5628109014e247c01488a90cce1274098800902360414079917c80530094001800d021203e448f8a6f170a2a32012c84f0019006e001800d088e04e408480a7000a002c003884f114e006c3228135017603cc65b8177113600f416b843d015e1bbc01287d52521006e00688a7000e000c22381390212247c002800b002e04c40ac8cdb0faa002408d81430552095408280f2802f029c24e843d05ba05dc05d80831b2d003602e8017001a001400580b50033002c00180cf0062367a00bc00d000a005c1a080050016000c1068147010a057c06a83c709ca2dea00bc0030682002c05380cf019a367c220885316de3a64024900515b605da009c0130056297a009c0a503a100460278a60800330e4000400d80222ab41da800d0022004c0028003073648ac20d942708d6005c019801914ba21bc435802903aa037a00cc0050006004c008800d2456509c067841b002e3c9c546917d0cf200b403f83a100d1005e001800b014e033c09c80c1158a005c331864501e622fa00bc125251500365568011076a1d940088013000a1c3400b801928761aac354800d003628dc530900b005721bc43580891ded003600b801300220064a1d86a90d561a54002800d00373c3c519900b1ade509c8ab8af8801b000c8c88a91001a220a00cc01700060e6c235801914ba21bc435826f03da013a00cc0050006033c23580170026045407640178022004c002800b00060064a1d868f154e006c00b841b146621c45b28d6f134e28040118ad88037153c3de8de720de19842a38a7e8033004c00880190bde0014001839b08d6033c022803b03fe2c6c07e813b10d621bc3c7826f154e3c3c06f81a3024212e416a802f14fe153c330401994ba000c002800b011a19ac031907103850046009885300222ab42f7803114de28cc553900b19ae35fc65d8d6f1e122be2008caad0026214c0088a6f14ba4e541dd903d0cc6490a008caad0022297200bc0dd077e0ef408792e68023001442980170eca004c0058a33134e29bc5538011197635bc784866324862a34660813e802f))) (q (q (ReplayFast.packedGroup 4 0x3401880190012000c0678a5d02320254235839b10de21ac137878f03f2006c00f8ef68037000c053801b003b04d405d8a7f013e2e0a00dc003014e002c322801b178e033200dc0090e66016c0509104803300240028003019e046404a80a70e66011408681ff0f66307407e81f9005e049c010800f007e030424081ee801b0014004800d0022006406c85fd012900660068011000a0024399800b000600d408c8a331a9e2b1c546801500c63b4461d81be802b020c0394011800a0024399800b0006041c056808302b6026404a8edb0231003600280090e66000c23580cf012a04645638d4f151a047402680530065002602e80090022003448f80050016005461c80a902b50056428800c80130064001800d002a2144008800b123e0014011815b0036020c042802508b6007400483df22f90076041801d020a046c7a44025802a00440148003001a2144012800500160064011801b0066247c519900b010a056c04183bd077e06d407c8a6f0bca047c6888aa7100a1a8c7848af715b20a24015942d005e13940b0878f19862a92015cd1d00390066006801510a200440058029004a006448f40298006001401a8c390037000c002800d10a2002c1cc8057123e056c0728083012e006c5e3820f00a9006e48f83bd077e095402a80390235) (ReplayFast.packedGroup 3 0x3e0018005006a2972006c05d000a00240078095010a003452e80d910de21ac1e3878f01761f1c5d3400f80320034002870d0012202c00d8119146600740078aad10de0f8c009400f80121ccc0058003021a1ecc60e81f91efa1cac17080dd005e025c0f7800f024e00fc1df84550731007600c80090036003408c80050046000c0048a5d02320014437886b078e1e3c0fc801d00121ccc005800300b619142fd8bc71ce1008e00180090e6604343d9804100a2009c60e81f91efa048c830802f05c2032c0808d451ddd00862fa805b003f30e40ad401b801a001404280090e66297443783c701761f1c3974019800a)) (q (ReplayFast.packedGroup 2 0x254003811900060014399800b014e0424223884f114e04e40088645017604d40798177196e0b5c0618ccf015d00460058003158e336c00b400f801a247c0028085001e004452e85df10de0f1c0094011801203640028003019e00442fe400f801a247c00785df000a000c067800b10a20082009cb110175) (ReplayFast.packedGroup 1 0x7f900ba000c00680090016003c04a800710a20044000800f00120044005800d012a21440028733002a007a008c00d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  intro h44 h51 h58 h61 h64 h110 h115 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2853 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z949 u67 67) u115 115),(R (R Z4071 u51 51) u115 115),(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1518,Z2158⟩,⟨⟨Z463,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z463,Z463⟩,⟨(R u70 Z1100 70),Z4135,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1618,(R u110 Z2374 110)⟩,⟨⟨Z599,Z3420,Z599,Z599⟩,Z1275,Z1777,(R u57 Z2493 57)⟩,⟨⟨(R Z761 u8 8),Z3818,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1414,Z1958,Z2736⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2891,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z994,Z4087,Z994,Z994⟩,Z1537,Z2250⟩,⟨⟨(R Z496 u3 3),Z3293,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1144 71),Z4151,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1639,Z2392⟩,⟨⟨Z633,Z3495,Z633,Z633⟩,(R Z1321 u122 122),Z1834,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z795 1),Z4023,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1434,(R u71 Z1999 71),Z2762⟩⟩,⟨⟨⟨Z368,(R u57 Z2926 57),Z368,Z368⟩,⟨Z1032,Z4103,Z1032,Z1032⟩,Z1561,Z2269⟩,⟨⟨Z528,Z3312,Z528,Z528⟩,⟨Z1178,Z4167,Z1178,Z1178⟩,Z1699,Z2416⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3602,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1375,Z1869,Z2664⟩,⟨⟨Z856,Z4039,Z856,Z856⟩,(R Z1478 u125 125),(R Z2035 u8 8),Z2787⟩⟩,⟨⟨⟨Z428,(R u123 Z3088 123),Z428,Z428⟩,⟨(R u6 Z1065 6),Z4119,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1582,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z565,Z3372,Z565,Z565⟩,(R Z1210 u72 72),Z1731,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z723 71),Z3665,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1391,(R u6 Z1909 6),(R Z2697 u115 115)⟩,⟨⟨(R Z892 u66 66),Z4055,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1496,(R u57 Z2072 57),Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2858 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z972 u148 148),Z4075,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1523,Z2183⟩,⟨⟨(R Z472 u66 66),(R (R (R Z3237 u59 59) u61 61) u191 191),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1110,Z4139,Z1110,Z1110⟩,Z1622,(R u110 Z2379 110)⟩,⟨⟨Z609,Z3427,Z609,Z609⟩,Z1286,(R (R Z1797 u67 67) u115 115),(R u57 Z2506 57)⟩,⟨⟨Z771,Z3825,Z771,Z771⟩,Z1418,(R u7 Z1968 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2898,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4091,Z999,Z999⟩,Z1541,Z2255⟩,⟨⟨Z504,Z3300,Z504,Z504⟩,⟨(R u71 Z1152 71),(R (R Z4155 u51 51) u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1650 1),Z2396⟩,⟨⟨(R u6 Z644 6),Z3517,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1345 u59 59) u155 155),Z1839,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z804 1),Z4027,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1445,(R u71 Z2004 71),Z2767⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u123 (R u121 Z3026 121) 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,(R (R Z4107 u51 51) u115 115),Z1039,Z1039⟩,Z1565,Z2274⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3317,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R Z1187 u8 8),Z1707,Z2421⟩,⟨⟨(R u7 Z691 7),Z3613,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1379,Z1881,Z2684⟩,⟨⟨(R Z866 u2 2),Z4043,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1482,Z2043,Z2792⟩⟩,⟨⟨⟨Z437,Z3158,Z437,Z437⟩,⟨(R u6 Z1073 6),Z4123,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1586,(R u110 Z2359 110)⟩,⟨⟨Z570,Z3378,Z570,Z570⟩,(R u57 Z1220 57),(R Z1742 u66 66),(R u110 Z2464 110)⟩,⟨⟨(R u71 Z730 71),Z3690,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1395,(R u6 Z1921 6),Z2703⟩,⟨⟨Z898,Z4059,Z898,Z898⟩,Z1502,(R u57 Z2080 57),Z2815⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z2880 u64 64) u184 184),Z141,Z141⟩,⟨(R Z977 u148 148),Z4079,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1529,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z478,Z3246,Z478,Z478⟩,⟨(R u7 Z1120 7),Z4143,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1628,Z2383⟩,⟨⟨Z618,Z3446,Z618,Z618⟩,(R (R Z1294 u58 58) u154 154),Z1806,Z2548⟩,⟨⟨Z778,Z4015,Z778,Z778⟩,Z1422,(R u7 Z1976 7),Z2754⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2903,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4095,Z1003,Z1003⟩,Z1546,Z2261⟩,⟨⟨Z512,Z3304,Z512,Z512⟩,⟨Z1158,Z4159,Z1158,Z1158⟩,(R u65 Z1670 65),Z2404⟩,⟨⟨(R u70 Z661 70),Z3545,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u123 Z1355 123),Z1847,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z821 65),Z4031,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1453 u61 61) u157 157),Z2016,Z2776⟩⟩,⟨⟨⟨(R Z391 u137 137),(R u123 (R u121 Z3038 121) 123),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1048,Z4111,Z1048,Z1048⟩,Z1570,(R (R (R Z2297 u46 46) u61 61) u173 173)⟩,⟨⟨Z555,Z3321,Z555,Z555⟩,Z1193,(R Z1718 u2 2),Z2430⟩,⟨⟨(R u7 Z701 7),Z3639,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1383,Z1889,Z2688⟩,⟨⟨Z875,Z4047,Z875,Z875⟩,Z1486,Z2051,Z2797⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R Z1079 u150 150),Z4127,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1601,(R u110 Z2363 110)⟩,⟨⟨Z576,Z3385,Z576,Z576⟩,(R u57 Z1229 57),Z1746,Z2471⟩,⟨⟨Z745,Z3753,Z745,Z745⟩,Z1404,(R u110 (R u70 Z1940 70) 110),Z2713⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4063,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1509,Z2126,(R Z2832 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z2885 u64 64) u184 184),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z986,Z4083,Z986,Z986⟩,Z1533,(R u123 Z2213 123)⟩,⟨⟨Z487,Z3257,Z487,Z487⟩,⟨(R u7 Z1129 7),(R (R Z4147 u51 51) u115 115),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1635,Z2387⟩,⟨⟨(R Z627 u69 69),Z3473,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z1824 u44 44) u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z787 u72 72),Z4019,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1426,(R u71 Z1991 71),Z2758⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2908,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z4099,Z1019,Z1019⟩,Z1552,Z2265⟩,⟨⟨(R Z524 u67 67),Z3308,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨Z1170,Z4163,Z1170,Z1170⟩,Z1693,Z2412⟩,⟨⟨(R u70 Z670 70),Z3559,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u123 Z1366 123),Z1851,Z2660⟩,⟨⟨Z845,Z4035,Z845,Z845⟩,Z1462,Z2025,Z2783⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R u123 Z3083 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1056 u69 69),Z4115,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1575,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z559,Z3328,Z559,Z559⟩,Z1200,Z1724,Z2435⟩,⟨⟨(R u71 Z714 71),Z3645,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1387,(R Z1900 u69 69),Z2692⟩,⟨⟨Z882,Z4051,Z882,Z882⟩,Z1491,(R Z2061 u72 72),Z2803⟩⟩,⟨⟨⟨Z453,(R u110 Z3204 110),Z453,Z453⟩,⟨(R u70 Z1093 70),Z4131,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1613 u64 64) u160 160),(R u110 Z2368 110)⟩,⟨⟨Z580,Z3412,Z580,Z580⟩,(R u57 Z1235 57),(R (R Z1769 u3 3) u51 51),(R u110 Z2475 110)⟩,⟨⟨Z752,Z3767,Z752,Z752⟩,Z1408,(R u70 Z1947 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z929,Z4067,Z929,Z929⟩,Z1513,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2854 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z950 u67 67) u115 115),Z4072,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1519,(R u110 Z2161 110)⟩,⟨⟨Z466,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z466,Z466⟩,⟨(R u70 Z1102 70),Z4136,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1619,(R u110 Z2376 110)⟩,⟨⟨(R Z601 u5 5),Z3422,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1277,Z1783,(R u57 Z2496 57)⟩,⟨⟨(R Z763 u8 8),Z3820,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1415,(R u7 Z1962 7),Z2742⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2892,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z4088,Z995,Z995⟩,Z1538,Z2251⟩,⟨⟨(R Z500 u3 3),Z3294,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1146 71),Z4152,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨(R u6 Z635 6),Z3500,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1322,Z1835,Z2579⟩,⟨⟨(R u1 Z798 1),Z4024,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1436,(R u71 Z2000 71),Z2764⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z2927 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4104,Z1034,Z1034⟩,Z1562,Z2270⟩,⟨⟨Z532,Z3313,Z532,Z532⟩,Z1181,Z1701,Z2418⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3603,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1376,(R Z1874 u5 5),Z2665⟩,⟨⟨Z858,Z4040,Z858,Z858⟩,(R (R Z1479 u89 89) u125 125),Z2038,Z2788⟩⟩,⟨⟨⟨Z431,Z3096,Z431,Z431⟩,⟨(R u6 Z1067 6),Z4120,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1583,(R u110 Z2356 110)⟩,⟨⟨Z566,Z3373,Z566,Z566⟩,(R Z1212 u72 72),Z1733,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z726 71),Z3668,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1392,(R u6 Z1912 6),(R Z2698 u115 115)⟩,⟨⟨(R Z894 u66 66),Z4056,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1497,(R u57 Z2074 57),Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z973 u148 148),Z4076,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1525,Z2188⟩,⟨⟨(R Z473 u66 66),(R u123 Z3242 123),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1113 7),Z4140,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1623,(R u110 Z2380 110)⟩,⟨⟨Z612,Z3441,Z612,Z612⟩,(R (R Z1291 u58 58) u154 154),(R (R Z1798 u67 67) u115 115),(R Z2511 u51 51)⟩,⟨⟨Z772,Z3854,Z772,Z772⟩,Z1419,(R u7 Z1971 7),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2900,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4092,Z1000,Z1000⟩,Z1543,Z2256⟩,⟨⟨Z506,Z3301,Z506,Z506⟩,⟨(R u71 Z1153 71),(R (R Z4156 u51 51) u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1653 1),Z2398⟩,⟨⟨(R u6 Z647 6),Z3519,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1346 u59 59) u155 155),Z1841,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z806 1),Z4028,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1449 u157 157),Z2005,Z2768⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u123 (R u121 Z3028 121) 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z4108,Z1041,Z1041⟩,Z1566,Z2275⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3318,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1189 u8 8),Z1710,Z2422⟩,⟨⟨(R u7 Z694 7),Z3632,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1380,Z1883,Z2685⟩,⟨⟨(R Z868 u2 2),Z4044,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1483,Z2045,Z2793⟩⟩,⟨⟨⟨Z440,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),Z440,Z440⟩,⟨(R u6 Z1074 6),Z4124,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1587,(R u110 Z2360 110)⟩,⟨⟨Z572,Z3380,Z572,Z572⟩,(R u57 Z1223 57),(R Z1743 u66 66),(R u110 Z2465 110)⟩,⟨⟨(R u71 Z732 71),Z3691,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1396,(R u6 Z1924 6),Z2704⟩,⟨⟨Z900,Z4060,Z900,Z900⟩,Z1505,(R u57 Z2081 57),Z2820⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z2881 u64 64) u184 184),Z161,Z161⟩,⟨Z978,Z4080,Z978,Z978⟩,Z1530,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨Z480,(R u123 Z3254 123),Z480,Z480⟩,⟨(R u7 Z1124 7),Z4144,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1629,Z2384⟩,⟨⟨Z619,Z3469,Z619,Z619⟩,(R (R Z1295 u58 58) u154 154),Z1812,Z2551⟩,⟨⟨Z781,Z4016,Z781,Z781⟩,Z1423,(R u7 Z1977 7),Z2755⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2904,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,(R (R Z4096 u51 51) u115 115),Z1004,Z1004⟩,Z1547,Z2262⟩,⟨⟨Z513,Z3305,Z513,Z513⟩,⟨Z1163,Z4160,Z1163,Z1163⟩,(R u65 Z1673 65),Z2409⟩,⟨⟨(R u70 Z664 70),Z3546,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u123 Z1357 123),Z1848,Z2647⟩,⟨⟨(R u65 Z824 65),Z4032,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1454 u61 61) u157 157),Z2019,Z2780⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u123 (R u121 Z3041 121) 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z4112,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1571,(R (R (R Z2299 u46 46) u61 61) u173 173)⟩,⟨⟨Z556,Z3323,Z556,Z556⟩,Z1194,Z1720,Z2431⟩,⟨⟨(R u7 Z703 7),Z3641,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1384,Z1890,Z2689⟩,⟨⟨Z876,Z4048,Z876,Z876⟩,Z1487,Z2054,Z2800⟩⟩,⟨⟨⟨Z448,(R u110 Z3198 110),Z448,Z448⟩,⟨(R u70 Z1086 70),Z4128,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1609 u64 64) u160 160),(R u110 Z2365 110)⟩,⟨⟨Z577,Z3386,Z577,Z577⟩,(R u57 Z1231 57),Z1748,(R u110 Z2472 110)⟩,⟨⟨Z746,Z3754,Z746,Z746⟩,Z1405,(R u70 Z1941 70),Z2719⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4064,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1510,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2834⟩⟩⟩,⟨⟨⟨⟨Z187,Z2886,Z187,Z187⟩,⟨Z990,(R (R Z4084 u51 51) u115 115),Z990,Z990⟩,Z1534,(R u123 Z2215 123)⟩,⟨⟨Z490,(R Z3261 u125 125),Z490,Z490⟩,⟨(R u7 Z1130 7),Z4148,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1636,Z2388⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z1825 u44 44) u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R Z789 u72 72),Z4020,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1428,(R u71 Z1993 71),Z2759⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2909,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4100,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1553,Z2266⟩,⟨⟨(R Z525 u67 67),Z3309,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1172,Z4164,Z1172,Z1172⟩,Z1695,Z2413⟩,⟨⟨(R u70 Z673 70),Z3582,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u123 Z1367 123),Z1852,Z2661⟩,⟨⟨Z847,Z4036,Z847,Z847⟩,Z1468,Z2028,Z2784⟩⟩,⟨⟨⟨Z421,(R u123 Z3085 123),Z421,Z421⟩,⟨Z1057,Z4116,Z1057,Z1057⟩,Z1576,(R u110 Z2304 110)⟩,⟨⟨Z560,Z3351,Z560,Z560⟩,Z1202,Z1725,Z2444⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1388,(R Z1901 u69 69),Z2693⟩,⟨⟨Z884,Z4052,Z884,Z884⟩,Z1492,(R Z2063 u72 72),Z2804⟩⟩,⟨⟨⟨Z457,(R (R Z3206 u122 122) u125 125),Z457,Z457⟩,⟨(R u70 Z1095 70),Z4132,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1614,(R u110 Z2369 110)⟩,⟨⟨Z590,Z3413,Z590,Z590⟩,Z1237,(R (R Z1772 u3 3) u51 51),(R u110 Z2476 110)⟩,⟨⟨Z755,Z3769,Z755,Z755⟩,Z1409,(R u110 (R u70 Z1949 70) 110),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z935,Z4068,Z935,Z935⟩,Z1514,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2855 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4073,Z951,Z951⟩,Z1520,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R Z468 u66 66),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1103 70),Z4137,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1620,(R u110 Z2377 110)⟩,⟨⟨(R Z602 u5 5),Z3424,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1280,(R (R Z1795 u67 67) u115 115),(R u57 Z2497 57)⟩,⟨⟨Z768,Z3823,Z768,Z768⟩,Z1416,(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2896,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z997,Z4089,Z997,Z997⟩,Z1539,Z2253⟩,⟨⟨Z501,Z3298,Z501,Z501⟩,⟨(R u71 Z1148 71),(R (R Z4153 u51 51) u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1647 1),Z2394⟩,⟨⟨(R u6 Z638 6),Z3501,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1334,Z1837,Z2583⟩,⟨⟨(R u1 Z800 1),Z4025,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1440,(R u71 Z2002 71),Z2765⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z2928 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4105,Z1035,Z1035⟩,Z1563,Z2271⟩,⟨⟨Z538,Z3315,Z538,Z538⟩,(R Z1184 u8 8),Z1704,Z2419⟩,⟨⟨Z686,Z3606,Z686,Z686⟩,Z1377,(R Z1875 u5 5),Z2666⟩,⟨⟨Z860,Z4041,Z860,Z860⟩,(R (R Z1480 u89 89) u125 125),Z2040,Z2790⟩⟩,⟨⟨⟨Z433,Z3098,Z433,Z433⟩,⟨(R u6 Z1069 6),Z4121,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1584,(R u110 Z2357 110)⟩,⟨⟨Z567,Z3375,Z567,Z567⟩,(R Z1213 u72 72),Z1736,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z727 71),Z3670,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1393,(R u6 Z1915 6),Z2700⟩,⟨⟨(R Z895 u66 66),(R (R Z4057 u51 51) u115 115),(R Z895 u66 66),(R Z895 u66 66)⟩,Z1499,(R u57 Z2076 57),Z2810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z975 u148 148),Z4077,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1526,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z474,(R u123 Z3243 123),Z474,Z474⟩,⟨(R u7 Z1116 7),(R (R Z4141 u51 51) u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1624,(R u110 Z2381 110)⟩,⟨⟨Z613,Z3443,Z613,Z613⟩,(R (R Z1292 u58 58) u154 154),Z1799,Z2541⟩,⟨⟨Z775,Z3866,Z775,Z775⟩,Z1420,(R u7 Z1973 7),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2901,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z4093,Z1001,Z1001⟩,Z1544,Z2258⟩,⟨⟨Z507,Z3302,Z507,Z507⟩,⟨(R u71 Z1155 71),(R (R Z4157 u51 51) u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u1 Z1656 1),Z2399⟩,⟨⟨(R u6 Z650 6),Z3522,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1347 u59 59) u155 155),Z1843,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z808 1),Z4029,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1450 u61 61) u157 157),Z2011,Z2770⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u123 (R u121 Z3029 121) 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z4109,Z1043,Z1043⟩,Z1567,Z2276⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3319,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1190,(R Z1715 u2 2),Z2424⟩,⟨⟨(R u7 Z695 7),Z3633,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1381,Z1884,Z2686⟩,⟨⟨Z872,Z4045,Z872,Z872⟩,Z1484,Z2048,Z2794⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1076 6),Z4125,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1590,(R u110 Z2361 110)⟩,⟨⟨Z574,Z3382,Z574,Z574⟩,(R u57 Z1225 57),(R Z1744 u66 66),Z2466⟩,⟨⟨Z735,Z3696,Z735,Z735⟩,Z1402,(R u70 Z1935 70),Z2706⟩,⟨⟨Z903,Z4061,Z903,Z903⟩,Z1506,(R u57 Z2083 57),Z2821⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z2883 u64 64) u184 184),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z981,Z4081,Z981,Z981⟩,Z1531,(R u123 Z2204 123)⟩,⟨⟨Z481,(R u123 Z3255 123),Z481,Z481⟩,⟨(R u7 Z1126 7),Z4145,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1633,Z2385⟩,⟨⟨Z622,Z3470,Z622,Z622⟩,Z1306,(R (R Z1820 u44 44) u164 164),Z2557⟩,⟨⟨Z784,Z4017,Z784,Z784⟩,Z1424,(R u7 Z1978 7),Z2756⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2906,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1008,Z4097,Z1008,Z1008⟩,Z1549,Z2263⟩,⟨⟨(R Z521 u67 67),Z3306,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1165,Z4161,Z1165,Z1165⟩,(R u65 Z1679 65),Z2410⟩,⟨⟨(R u70 Z667 70),Z3547,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u123 Z1358 123),Z1849,Z2658⟩,⟨⟨(R u65 Z830 65),Z4033,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1456,Z2022,Z2781⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u123 (R Z3050 u115 115) 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z4113,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1572,(R (R (R Z2300 u46 46) u61 61) u173 173)⟩,⟨⟨Z557,Z3325,Z557,Z557⟩,Z1196,Z1721,Z2432⟩,⟨⟨(R u7 Z704 7),Z3642,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1385,Z1892,Z2690⟩,⟨⟨Z878,Z4049,Z878,Z878⟩,Z1488,(R Z2059 u72 72),Z2801⟩⟩,⟨⟨⟨Z450,Z3199,Z450,Z450⟩,⟨(R u70 Z1089 70),Z4129,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1610 u64 64) u160 160),(R u110 Z2366 110)⟩,⟨⟨Z578,Z3388,Z578,Z578⟩,(R u57 Z1232 57),Z1751,(R u110 Z2473 110)⟩,⟨⟨Z749,Z3756,Z749,Z749⟩,Z1406,(R u70 Z1944 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z925,Z4065,Z925,Z925⟩,Z1511,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2889,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z992,Z4085,Z992,Z992⟩,Z1535,(R u123 Z2216 123)⟩,⟨⟨Z493,Z3291,Z493,Z493⟩,⟨(R u71 Z1139 71),Z4149,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1637,Z2389⟩,⟨⟨(R Z630 u69 69),Z3489,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1319 u89 89) u122 122),Z1828,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z791 u72 72),Z4021,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1430,(R u71 Z1994 71),Z2760⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2910,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4101,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1555,Z2267⟩,⟨⟨(R Z526 u67 67),Z3310,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1174,Z4165,Z1174,Z1174⟩,Z1696,Z2414⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3586,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u123 Z1368 123),Z1860,Z2662⟩,⟨⟨Z849,Z4037,Z849,Z849⟩,(R (R Z1476 u89 89) u125 125),(R Z2033 u8 8),Z2785⟩⟩,⟨⟨⟨Z424,(R u123 Z3086 123),Z424,Z424⟩,⟨(R u6 Z1060 6),(R (R Z4117 u51 51) u115 115),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1578,(R u110 Z2306 110)⟩,⟨⟨Z561,Z3352,Z561,Z561⟩,Z1204,Z1727,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z720 71),Z3661,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1389,(R Z1902 u69 69),(R Z2694 u115 115)⟩,⟨⟨Z886,Z4053,Z886,Z886⟩,Z1493,(R u57 Z2067 57),Z2805⟩⟩,⟨⟨⟨Z459,Z3211,Z459,Z459⟩,⟨(R u70 Z1097 70),Z4133,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1615,(R u110 Z2371 110)⟩,⟨⟨Z593,Z3415,Z593,Z593⟩,Z1269,Z1773,Z2479⟩,⟨⟨Z758,Z3774,Z758,Z758⟩,Z1412,(R u70 Z1950 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4069,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1516,(R u110 Z2154 110),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2857 u115 115),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z965,Z4074,Z965,Z965⟩,Z1522,Z2170⟩,⟨⟨(R Z469 u66 66),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1105,Z4138,Z1105,Z1105⟩,Z1621,(R u110 Z2378 110)⟩,⟨⟨(R Z604 u5 5),Z3425,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1283,(R (R Z1796 u67 67) u115 115),(R u57 Z2505 57)⟩,⟨⟨Z769,Z3824,Z769,Z769⟩,Z1417,(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2897,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z998,Z4090,Z998,Z998⟩,Z1540,Z2254⟩,⟨⟨Z503,Z3299,Z503,Z503⟩,⟨(R u71 Z1150 71),(R (R Z4154 u51 51) u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1649 1),Z2395⟩,⟨⟨(R u6 Z641 6),Z3505,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1344 u59 59) u155 155),Z1838,Z2586⟩,⟨⟨(R u1 Z802 1),(R (R Z4026 u51 51) u115 115),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1442,(R u71 Z2003 71),Z2766⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4106,Z1037,Z1037⟩,Z1564,Z2272⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3316,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1186 u8 8),Z1705,Z2420⟩,⟨⟨(R u7 Z688 7),Z3610,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1378,Z1879,Z2667⟩,⟨⟨Z863,(R (R Z4042 u51 51) u115 115),Z863,Z863⟩,Z1481,Z2042,Z2791⟩⟩,⟨⟨⟨Z434,(R Z3104 u122 122),Z434,Z434⟩,⟨(R u6 Z1071 6),Z4122,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1585,(R u110 Z2358 110)⟩,⟨⟨Z569,Z3376,Z569,Z569⟩,(R Z1214 u72 72),(R Z1741 u66 66),(R u110 Z2463 110)⟩,⟨⟨(R u71 Z729 71),Z3689,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1394,(R u6 Z1918 6),Z2701⟩,⟨⟨(R Z896 u66 66),Z4058,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1500,(R u57 Z2078 57),Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2862,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z976 u148 148),Z4078,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1528,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z477,(R u123 Z3244 123),Z477,Z477⟩,⟨(R u7 Z1118 7),Z4142,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1627,Z2382⟩,⟨⟨Z616,Z3445,Z616,Z616⟩,(R (R Z1293 u58 58) u154 154),Z1800,Z2547⟩,⟨⟨Z777,Z3868,Z777,Z777⟩,Z1421,(R u7 Z1974 7),Z2753⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2902,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1002,Z4094,Z1002,Z1002⟩,Z1545,Z2260⟩,⟨⟨Z510,Z3303,Z510,Z510⟩,⟨(R u71 Z1156 71),Z4158,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1659 1),Z2401⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3524,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1354,Z1846,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z814 u145 145),Z4030,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1451 u61 61) u157 157),Z2013,Z2771⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u123 (R u121 Z3037 121) 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1045,Z4110,Z1045,Z1045⟩,Z1569,Z2289⟩,⟨⟨Z554,Z3320,Z554,Z554⟩,Z1191,(R Z1716 u2 2),Z2429⟩,⟨⟨(R u7 Z697 7),Z3635,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1382,Z1886,Z2687⟩,⟨⟨Z873,Z4046,Z873,Z873⟩,Z1485,Z2049,Z2796⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1077 6),(R (R Z4126 u51 51) u115 115),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1595,(R u110 Z2362 110)⟩,⟨⟨Z575,Z3384,Z575,Z575⟩,(R u57 Z1226 57),(R Z1745 u66 66),Z2470⟩,⟨⟨Z739,Z3752,Z739,Z739⟩,Z1403,(R u70 Z1938 70),Z2712⟩,⟨⟨Z909,Z4062,Z909,Z909⟩,Z1508,Z2117,(R Z2829 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z2884 u64 64) u184 184),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z985,Z4082,Z985,Z985⟩,Z1532,(R u123 Z2206 123)⟩,⟨⟨Z484,(R u123 Z3256 123),Z484,Z484⟩,⟨(R u7 Z1127 7),Z4146,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1634,Z2386⟩,⟨⟨Z625,Z3472,Z625,Z625⟩,Z1309,(R (R Z1823 u44 44) u164 164),Z2560⟩,⟨⟨(R Z786 u72 72),Z4018,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1425,(R u71 Z1988 71),Z2757⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2907,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1013,Z4098,Z1013,Z1013⟩,Z1550,Z2264⟩,⟨⟨(R Z522 u67 67),Z3307,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1168,Z4162,Z1168,Z1168⟩,(R (R Z1687 u105 105) u113 113),Z2411⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3550,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1365,Z1850,Z2659⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4034,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1457,Z2023,Z2782⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3052,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z4114,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1573,(R (R (R Z2301 u46 46) u61 61) u173 173)⟩,⟨⟨Z558,Z3327,Z558,Z558⟩,Z1198,Z1722,Z2433⟩,⟨⟨(R u7 Z706 7),Z3644,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1386,Z1895,Z2691⟩,⟨⟨Z880,Z4050,Z880,Z880⟩,Z1490,(R Z2060 u72 72),Z2802⟩⟩,⟨⟨⟨Z451,(R u110 Z3200 110),Z451,Z451⟩,⟨(R u70 Z1091 70),Z4130,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1612 u64 64) u160 160),(R u110 Z2367 110)⟩,⟨⟨Z579,Z3390,Z579,Z579⟩,(R u57 Z1234 57),Z1757,(R u110 Z2474 110)⟩,⟨⟨Z751,Z3757,Z751,Z751⟩,Z1407,(R u110 (R u70 Z1946 70) 110),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z926,Z4066,Z926,Z926⟩,Z1512,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2890,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z993,Z4086,Z993,Z993⟩,Z1536,(R Z2218 u105 105)⟩,⟨⟨(R Z495 u3 3),Z3292,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1142 71),Z4150,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1638,Z2390⟩,⟨⟨(R Z631 u69 69),Z3491,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1320 u89 89) u122 122),Z1829,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z792,Z4022,Z792,Z792⟩,Z1431,(R u71 Z1997 71),Z2761⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2911,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1031,Z4102,Z1031,Z1031⟩,Z1558,Z2268⟩,⟨⟨Z527,Z3311,Z527,Z527⟩,⟨Z1176,Z4166,Z1176,Z1176⟩,Z1698,Z2415⟩,⟨⟨(R u70 Z676 70),Z3598,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1369 u89 89),Z1866,Z2663⟩,⟨⟨Z854,Z4038,Z854,Z854⟩,(R (R Z1477 u89 89) u125 125),(R Z2034 u8 8),Z2786⟩⟩,⟨⟨⟨Z425,(R u123 Z3087 123),Z425,Z425⟩,⟨(R u6 Z1063 6),Z4118,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1581,(R u110 Z2311 110)⟩,⟨⟨Z564,Z3353,Z564,Z564⟩,Z1207,Z1730,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z721 71),Z3663,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1390,Z1905,(R Z2695 u115 115)⟩,⟨⟨Z889,Z4054,Z889,Z889⟩,Z1494,(R u57 Z2070 57),Z2806⟩⟩,⟨⟨⟨Z460,Z3231,Z460,Z460⟩,⟨(R u70 Z1099 70),(R (R Z4134 u51 51) u115 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1616,(R u110 Z2372 110)⟩,⟨⟨Z596,Z3417,Z596,Z596⟩,Z1272,Z1774,Z2486⟩,⟨⟨(R Z760 u8 8),Z3817,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1413,(R u110 (R u70 Z1951 70) 110),Z2729⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4070,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1517,(R u110 Z2156 110),Z2847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
