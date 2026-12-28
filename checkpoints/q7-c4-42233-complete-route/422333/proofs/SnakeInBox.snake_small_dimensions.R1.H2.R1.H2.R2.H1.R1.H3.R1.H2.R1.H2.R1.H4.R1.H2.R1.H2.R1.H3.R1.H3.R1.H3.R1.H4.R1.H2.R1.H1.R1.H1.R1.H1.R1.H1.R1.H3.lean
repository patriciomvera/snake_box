import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1876667 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138554169589866) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 103916399583387) (lf 140202833862871) (lf 3244301)) (node (lf 117110136283283) (lf 7822338331541218279556) (lf 131407277777123) (lf 3416479)) (node (lf 8191210140627843104918) (lf 15906611405) (lf 130307900350669) (lf 14362001425)) (node (lf 15906218149) (lf 136903762043081) (lf 1859763) (lf 117660227125306))) (node (node (lf 1613957) (lf 103916399665325) (lf 1843297) (lf 3522875)) (node (lf 963857191877664902) (lf 7896134315035445444742) (lf 62129454227497) (lf 12483338298)) (node (lf 12013854883) (lf 62128917192781) (lf 62129856929871) (lf 131951596797976)) (node (lf 1450033) (lf 121510733373595) (lf 208915598770268) (lf 136352864600136))) (node (node (lf 9961593105864873607174) (lf 140200551866543) (lf 9445746397716005191888) (lf 3473749)) (node (lf 120409073885339) (lf 8560262142083443769540) (lf 1117024664621449416) (lf 17046741118)) (node (lf 127005338427555) (lf 119311307415701) (lf 131407411994831) (lf 16643981352)) (node (lf 103915996995749) (lf 105180088500219139439820828) (lf 141304358887647) (lf 126458199326806))) (node (node (lf 1812111379) (lf 1613893) (lf 1603340847951945796) (lf 3359083)) (node (lf 14832378013) (lf 129206509461699) (lf 1071986469458493610) (lf 15033491552)) (node (lf 129205167055019) (lf 48934106603593) (lf 13577312605488242360368) (lf 139650057355316)) (node (lf 8120623129) (lf 9298167940976811278492) (lf 1157564759124410592) (lf 136354475212896)))) (node (node (node (node (lf 1335443) (lf 139654083887216) (lf 1335443) (lf 1335443)) (lf 102816351084699) (lf 122610245099727) (lf 3211535)) (node (lf 117110136348821) (lf 8412670172896167501956) (lf 1071984270166999206) (lf 3539325)) (node (lf 6509830169) (lf 14966989007) (lf 139104396091597) (lf 10200875032)) (node (lf 3288719403) (lf 136903762026697) (lf 1040487) (lf 128655343566906))) (node (node (lf 1237127) (lf 139100906021021) (lf 12986944728738600517664) (lf 3227973)) (node (lf 7969714099905612644488) (lf 1646665) (lf 128108608659657) (lf 14362001413)) (node (lf 1351717) (lf 8265082710607389065360) (lf 62129856897071) (lf 12080021544)) (node (lf 7583703085) (lf 999920078253801626) (lf 1711436585126035516) (lf 119860995244116))) (node (node (lf 1433759) (lf 139650796044446) (lf 9445746397715736690848) (lf 3391835)) (node (lf 120409073868947) (lf 8560262142083443769480) (lf 1630363545496281130) (lf 327687)) (node (lf 1400875) (lf 118761551593620) (lf 140203773452495) (lf 102266661453876)) (node (lf 103366241173652) (lf 123709890977949) (lf 140754603065566) (lf 138552827412566))) (node (node (lf 10403111059) (lf 55531042086981) (lf 13134568226422339960868) (lf 3375473)) (node (lf 8117414157133615939732) (lf 1053955576194228418) (lf 62129722712165) (lf 15704580202)) (node (lf 1053944579064422562) (lf 66526963769431) (lf 132507192074417) (lf 14362001462)) (node (lf 3557105689) (lf 53332690034767) (lf 3162371) (lf 128658162139236)))) (node (node (node (lf 1089541) (lf 846779546229620890) (lf 140202699612319) (lf 3195157)) (node (lf 1237015) (lf 118210990497987) (lf 1908841) (lf 3441023)) (node (lf 1008894837821505680) (lf 16040714443) (lf 9298240007368016167116) (lf 109961363914776)) (node (lf 16040468655) (lf 136904298930329) (lf 843831) (lf 116561655005256))) (node (node (lf 79790579942186610048679940) (lf 1135011022429913260) (lf 141302345490653) (lf 3490121)) (node (lf 972865490711117960) (lf 99135754527527676485861384) (lf 136905372803301) (lf 15301640197)) (node (lf 55528894308389) (lf 1744981) (lf 132507192090855) (lf 14227767336)) (node (lf 131953275011216) (lf 53332555817045) (lf 139104127525053) (lf 128657088397396))) (node (node (lf 139273) (lf 5033730115) (lf 15369789635) (lf 3440993)) (node (lf 6241624093) (lf 12175256455500821782594) (lf 131407546245291) (lf 1105974)) (node (lf 10994520702001000833058) (lf 122610110881991) (lf 8855513644349823500462) (lf 119858847760436)) (node (lf 450613) (lf 139103053766861) (lf 141304359002361) (lf 126458467762266))) (node (node (lf 1220629) (lf 125907571876035) (lf 130307766132901) (lf 3482023)) (node (lf 12819112095) (lf 13758980293) (lf 59930565189709) (lf 17046757502)) (node (lf 4094042157) (lf 53332287332377) (lf 141303419314385) (lf 15435874358)) (node (lf 8120508441) (lf 53332690001951) (lf 3227907) (lf 139653278580836)))) (node (node (node (lf 565253) (lf 68723570860085) (lf 8265145767599913156766) (lf 3490077)) (node (lf 118208171548823) (lf 118211393151171) (lf 62129454243913) (lf 10201636888)) (node (lf 11476967587) (lf 8781650092566125297862) (lf 9298240007367613317292) (lf 123155503644696)) (node (lf 12819226791) (lf 1558297154291458122) (lf 17181909224) (lf 125357748158536))) (node (node (lf 1417373) (lf 1564735) (lf 141302345490593) (lf 3178833)) (node (lf 50031738707987) (lf 128107668906183) (lf 1117024664621465828) (lf 15704563818)) (node (lf 810742502000967812) (lf 1531274456545656852) (lf 132507192058031) (lf 15301640232)) (node (lf 12550824099) (lf 53332555767885) (lf 139104060407996) (lf 139652204838996))) (node (node (lf 1319057) (lf 13624729795) (lf 15504007331) (lf 3391845)) (node (lf 12684861595) (lf 120410282221763) (lf 131407411962027) (lf 14228185172)) (node (lf 129204227498147) (lf 999917878962077846) (lf 1974385) (lf 128654940913716)) (node (lf 450585) (lf 123709890928797) (lf 141304358969569) (lf 125359358771296))) (node (node (lf 99516071190675) (lf 117111747322053) (lf 1044961022799544484) (lf 3187075)) (node (lf 14966579355) (lf 14832771277) (lf 132507057873125) (lf 12080783412)) (node (lf 11879686309) (lf 119311441764553) (lf 9445818464107210014896) (lf 16912449590)) (node (lf 105016045559979) (lf 123710025195727) (lf 3383707) (lf 138553901154406))))) (node (node (node (node (node (lf 1204359) (lf 139653681234026) (lf 1204359) (lf 1204359)) (lf 105015911276715) (lf 123710025162911) (lf 3260685)) (node (lf 99516339658901) (lf 8412634141899923931268) (lf 128108608643271) (lf 3441021)) (node (lf 1318945) (lf 5436465227) (lf 130307900350637) (lf 15033171985)) (node (lf 15906349229) (lf 136903762043033) (lf 1851570) (lf 123157785346106))) (node (node (lf 73735) (lf 103916399665309) (lf 53332690018385) (lf 3350935)) (node (lf 963857191810515078) (lf 8486430125394151096454) (lf 57731139051561) (lf 13422362629)) (node (lf 15235080355) (lf 62128917192777) (lf 62129856929839) (lf 136349643374616)) (node (lf 62125695688749) (lf 122610245001371) (lf 208915598770236) (lf 138551887888456))) (node (node (lf 1302663) (lf 140200551866527) (lf 8302034753247350751392) (lf 3490133)) (node (lf 102815008776339) (lf 7969930299079227113608) (lf 1925227) (lf 1105937)) (node (lf 95668720124038) (lf 121510330671253) (lf 131407411994799) (lf 16912449576)) (node (lf 103915996995733) (lf 123709890978005) (lf 141304358887615) (lf 128657222615126))) (node (node (lf 10134659219) (lf 55531042021443) (lf 1603340847951945764) (lf 3391851)) (node (lf 12684861589) (lf 129207314800843) (lf 1062978719843958954) (lf 15301927012)) (node (lf 129205167022243) (lf 66526426882133) (lf 13577312604388730732592) (lf 12482723894)) (node (lf 434217) (lf 9298167940976408625308) (lf 1157564759124345056) (lf 138553498501216)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 855787295844221098) (lf 140202699612375) (lf 3244303)) (node (lf 6641530511650192507012) (lf 1630279) (lf 1044962122311188646) (lf 3359103)) (node (lf 88521357631641) (lf 16040730831) (lf 139104396091565) (lf 98966247473176)) (node (lf 7449485359) (lf 119311307448473) (lf 1040471) (lf 131953878499386))) (node (node (lf 1368199) (lf 139100905971885) (lf 12986944728738332016672) (lf 3342661)) (node (lf 972865490711134356) (lf 99135754527527676485877828) (lf 136905372803303) (lf 14362386518)) (node (lf 55528088969251) (lf 8855378520966094717072) (lf 69826572574799) (lf 442408)) (node (lf 7583703081) (lf 120960977551514) (lf 1711436585126035516) (lf 123159530176596))) (node (node (lf 1695903) (lf 1144019321196232862) (lf 9445746396616225063072) (lf 3277149)) (node (lf 837756402579759250) (lf 1663051) (lf 1630362445917274154) (lf 1105960)) (node (lf 58827026571307) (lf 120960574849172) (lf 140203773452463) (lf 109963242962996)) (node (lf 99517749035156) (lf 121510733455565) (lf 140754603065534) (lf 139652339056726))) (node (node (lf 12013723795) (lf 97926681079912863791333380) (lf 128108474425541) (lf 3408241)) (node (lf 1302559) (lf 5436448843) (lf 68727060930667) (lf 16107233392)) (node (lf 3288703019) (lf 53332287348761) (lf 141303419347177) (lf 14630469686)) (node (lf 335897) (lf 69825498701915) (lf 3187075) (lf 131956697071716)))) (node (node (node (lf 73733) (lf 855786745484361882) (lf 140202699579599) (lf 3227925)) (node (lf 84022336846697872777953286) (lf 127007083520195) (lf 62129454243941) (lf 1105925)) (node (lf 1008894837687255184) (lf 14966972615) (lf 9298240007368016167084) (lf 116558433779736)) (node (lf 11745452199) (lf 136903761928345) (lf 712759) (lf 117661166649416))) (node (node (lf 684626317392527492) (lf 1135011022429913244) (lf 123710025179345) (lf 3162443)) (node (lf 1269787) (lf 119310502125765) (lf 132506789388489) (lf 15301910628)) (node (lf 99517413499043) (lf 1531274456747122756) (lf 140203907735787) (lf 14362001448)) (node (lf 12550840499) (lf 68725987057755) (lf 140754468831452) (lf 131955623329876))) (node (node (lf 270353) (lf 13356277955) (lf 15369789603) (lf 3473761)) (node (lf 85837127663781805736280084) (lf 12175328513094859710530) (lf 130307900334251) (lf 12483354682)) (node (lf 102816082665643) (lf 122060287959238) (lf 9372026984762365821102) (lf 123157382692916)) (node (lf 3691421737) (lf 139103053766813) (lf 141304359002353) (lf 128657491050586))) (node (node (lf 46731190509587) (lf 117111747289283) (lf 128108474179749) (lf 3506545)) (node (lf 14966595743) (lf 14832738507) (lf 68727060930661) (lf 10201735192)) (node (lf 11611234469) (lf 48933972287513) (lf 141303419314353) (lf 15704342582)) (node (lf 1414164371881812010) (lf 69825364451407) (lf 3449251) (lf 128658296356966)))) (node (node (node (lf 1122437) (lf 68723570860077) (lf 9371954918371161194654) (lf 3195179)) (node (lf 118208171532435) (lf 127007486173379) (lf 62129454243881) (lf 1089576)) (node (lf 12013838499) (lf 1712209) (lf 1957999) (lf 125354526933016)) (node (lf 16040452263) (lf 1558297154291458074) (lf 17181909208) (lf 126457259802696))) (node (node (lf 1679517) (lf 4228341815) (lf 141302345474265) (lf 3375445)) (node (lf 120407194837147) (lf 128107132035269) (lf 1080992019110461640) (lf 16107217008)) (node (lf 1026915284114751620) (lf 12544200349672429617172) (lf 140203907735759) (lf 15435874344)) (node (lf 12550824083) (lf 68725987057749) (lf 2089087) (lf 119861129461846))) (node (node (lf 1450129) (lf 15235342531) (lf 15772442819) (lf 3424613)) (node (lf 14832345243) (lf 129206375243971) (lf 129207851638955) (lf 14362001415)) (node (lf 129205167038635) (lf 122060220711062) (lf 62129856913489) (lf 131953475846196)) (node (lf 991287) (lf 139103053717709) (lf 141304224751857) (lf 126458870415456))) (node (node (lf 117108257235091) (lf 125907840344261) (lf 1062975421309026468) (lf 3219847)) (node (lf 12819095703) (lf 15906513101) (lf 132507057873101) (lf 442385)) (node (lf 12685025453) (lf 136903762043093) (lf 8892402629997261095088) (lf 17046683702)) (node (lf 105016045559963) (lf 140202833862875) (lf 3227913) (lf 139653412798566))))) (node (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 105015911276699) (lf 140202833862863) (lf 3326221)) (node (lf 117108525703317) (lf 8412670170696942895236) (lf 131407277777095) (lf 3473789)) (node (lf 6509830175) (lf 7449731147) (lf 139104127639757) (lf 15033573472)) (node (lf 8707709976289488486564) (lf 136904298930389) (lf 991335) (lf 125356808634426))) (node (node (lf 188423) (lf 139100906021045) (lf 53332689952801) (lf 3547567)) (node (lf 1253401) (lf 8486466154191170060422) (lf 62129453998121) (lf 13422862408)) (node (lf 15235113123) (lf 101553310987325458780586000) (lf 69826572574823) (lf 138548666662936)) (node (lf 7583703087) (lf 122060556427466) (lf 208915598639164) (lf 139651399532616))) (node (node (lf 1433735) (lf 105015844126878) (lf 9445746397716005191840) (lf 3424599)) (node (lf 120407194820755) (lf 8560226109437932765320) (lf 61030211084363) (lf 1187975)) (node (lf 126455045701766) (lf 120960776315076) (lf 140203773485263) (lf 17046683688)) (node (lf 99517816152213) (lf 123709890977997) (lf 141304358756543) (lf 131955757547606))) (node (node (lf 10403094675) (lf 46734412161093) (lf 1603338648727093284) (lf 3457387)) (node (lf 14832345237) (lf 129207314768067) (lf 1071985919098699946) (lf 15435874311)) (node (lf 837765199746654370) (lf 48934106603545) (lf 132507192107241) (lf 13422362678)) (node (lf 434201) (lf 1826911) (lf 1157564758855909600) (lf 139653010145376)))) (node (node (node (node (lf 1597603) (lf 139654620758136) (lf 1597603) (lf 1597603)) (lf 855787295844221082) (lf 122610245099679) (lf 3260687)) (node (lf 7822122132367603810436) (lf 47834058006599) (lf 1071984270166769830) (lf 3383707)) (node (lf 123705863938201) (lf 13893198023) (lf 139104127590605) (lf 10200989720)) (node (lf 11879702695) (lf 136903762026649) (lf 1040439) (lf 138550948364346))) (node (node (lf 1630343) (lf 139100905971869) (lf 12986944727638820388896) (lf 3408201)) (node (lf 972861642219094152) (lf 99135754527523827993837576) (lf 132506789404873) (lf 14630821978)) (node (lf 55528357404707) (lf 8855446076609906966672) (lf 69826572574767) (lf 12482723880)) (node (lf 97318457409680) (lf 122060489179290) (lf 141304224653533) (lf 125358553464916))) (node (node (lf 1695919) (lf 139650795946142) (lf 15504023779) (lf 3375457)) (node (lf 981871590655615122) (lf 58829979623499) (lf 131407546245347) (lf 12080701492)) (node (lf 58827831877675) (lf 990910679573102740) (lf 9372026984762366017742) (lf 116560312827956)) (node (lf 846776247694688404) (lf 139103053766869) (lf 140754602934462) (lf 123159932829786))) (node (node (lf 12013756563) (lf 112713432342723) (lf 130307497681093) (lf 3441009)) (node (lf 10805829787) (lf 5167996997) (lf 62129722712109) (lf 16644104312)) (node (lf 3020251173) (lf 53332287332425) (lf 132507057856721) (lf 15033172022)) (node (lf 991273) (lf 53332690034719) (lf 3195139) (lf 136354743648356)))) (node (node (node (lf 172037) (lf 1548349) (lf 140202699579551) (lf 3277077)) (node (lf 87421443301523) (lf 118211393167559) (lf 57731273498697) (lf 1089553)) (node (lf 2885984291) (lf 16040714439) (lf 8855504637150434525356) (lf 117657945423896)) (node (lf 12819226795) (lf 8265118743802991411352) (lf 141303956185305) (lf 119860189937736))) (node (node (lf 900799099506311300) (lf 1135011022429847708) (lf 141302345490649) (lf 3195211)) (node (lf 50031738724379) (lf 128106595147973) (lf 136904835899593) (lf 15435874309)) (node (lf 125906229436579) (lf 1531274456747122708) (lf 140203907735783) (lf 14630469672)) (node (lf 12148170915) (lf 53332555816989) (lf 140754468831420) (lf 136353669906516))) (node (node (lf 663569) (lf 13624713411) (lf 15772475619) (lf 3490145)) (node (lf 10805813403) (lf 120410416455883) (lf 130307900137643) (lf 13422362631)) (node (lf 129204361732267) (lf 122060287959190) (lf 9372026984762097385646) (lf 125356405981236)) (node (lf 3691421721) (lf 123709890928845) (lf 141304359002337) (lf 138553095848026))) (node (node (lf 46732801155093) (lf 125907840311491) (lf 1062977070778040516) (lf 3252619)) (node (lf 10671579287) (lf 15906480331) (lf 68727060930637) (lf 327697)) (node (lf 12684992683) (lf 53332287234073) (lf 132506789224625) (lf 16107044918)) (node (lf 1414164371881811994) (lf 69825364451359) (lf 3482023) (lf 131956831289446)))) (node (node (node (lf 1220741) (lf 68723570860061) (lf 9371954918371161129118) (lf 3359035)) (node (lf 711652314142883974) (lf 127008023044291) (lf 57731273269289) (lf 12080685108)) (node (lf 15235063971) (lf 62128917192783) (lf 62129856929895) (lf 126454038577176)) (node (lf 16040583343) (lf 122610379350219) (lf 16712007896) (lf 128656283091016))) (node (node (lf 1679533) (lf 8523341883) (lf 141302345474209) (lf 3391829)) (node (lf 102814874558611) (lf 128107668906181) (lf 1117020816129425608) (lf 16644087928)) (node (lf 1026919682161262724) (lf 121510599237829) (lf 140203907735727) (lf 15704342568)) (node (lf 837768498751226002) (lf 53332555767837) (lf 8523735135) (lf 123159664394326))) (node (node (lf 1712273) (lf 15235375299) (lf 15772442787) (lf 3457381)) (node (lf 10805813397) (lf 129207314784459) (lf 1071986469458690250) (lf 14362402902)) (node (lf 102816082649251) (lf 1777753) (lf 13577312605488510992464) (lf 136351522422836)) (node (lf 3691323417) (lf 139103053717661) (lf 141304224751841) (lf 128657893703776))) (node (node (lf 99516339626131) (lf 125908377215173) (lf 1062977070777794724) (lf 3375485)) (node (lf 14966579351) (lf 14832738501) (lf 132507057873069) (lf 1187894)) (node (lf 15906250925) (lf 119311441764505) (lf 9445818464107209818288) (lf 109963645616186)) (node (lf 103916399648939) (lf 123710025195679) (lf 3178765) (lf 131957099724906))))) (node (node (node (node (node (lf 1597575) (lf 138554572243056) (lf 1597575) (lf 1597575)) (lf 105015911211163) (lf 140202833862815) (lf 3162383)) (node (lf 117110136316053) (lf 8412670172895966150788) (lf 1071984270166999238) (lf 3506557)) (node (lf 6509830173) (lf 14027448523) (lf 139104127639725) (lf 15435874321)) (node (lf 1433647) (lf 123709622493337) (lf 991319) (lf 126456320278586))) (node (node (lf 1122439) (lf 139100906021037) (lf 12986944728738600517712) (lf 3178821)) (node (lf 720660063086346376) (lf 8486466157489772093574) (lf 136904835916005) (lf 14228168788)) (node (lf 8338730055520019054755) (lf 132506252353743) (lf 62129856897103) (lf 139648178307096)) (node (lf 62125695672361) (lf 122060556427418) (lf 1711436585126035516) (lf 117661971955796))) (node (node (lf 1695879) (lf 139650796044462) (lf 9445746397716005126304) (lf 3359067)) (node (lf 120409073901723) (lf 8560262138234951729288) (lf 1630363545496281162) (lf 10201653272)) (node (lf 126455515504774) (lf 120960776315028) (lf 140203773485231) (lf 12080037940)) (node (lf 103366241173668) (lf 139103322218715) (lf 140203773386943) (lf 136353804124246))) (node (node (lf 12013707411) (lf 55531042054213) (lf 1603340847750348836) (lf 3285391)) (node (lf 14832607389) (lf 981897982156300482) (lf 1941613) (lf 15436144742)) (node (lf 1053937981860438178) (lf 53332287348809) (lf 141303419363561) (lf 14227767350)) (node (lf 991285) (lf 53332690034775) (lf 1157563659344281824) (lf 126459138850916)))) (node (node (node (node (lf 873787397950718084) (lf 139654889193596) (lf 873787397950718084) (lf 873787397950718084)) (lf 855787295844155546) (lf 140202699612367) (lf 3178773)) (node (lf 7822230220957683957892) (lf 56630687899719) (lf 1071983720075411622) (lf 3408255)) (node (lf 725166411895472272) (lf 14966972619) (lf 139104127590573) (lf 102264782405656)) (node (lf 12819243183) (lf 136904298930377) (lf 843863) (lf 139650460008506))) (node (node (lf 40134926082057) (lf 851282596235411612) (lf 123710025212113) (lf 3424585)) (node (lf 972865490711134344) (lf 99135754527527676485877768) (lf 136904835915977) (lf 15033475168)) (node (lf 55528357437477) (lf 8855446076609772716176) (lf 69826438324327) (lf 13422362664)) (node (lf 131953275027600) (lf 1810525) (lf 141304224522429) (lf 126458065109076))) (node (node (lf 927837191354318982) (lf 1144019321196232862) (lf 15772459235) (lf 3408225)) (node (lf 2214830101) (lf 58829979607107) (lf 131407546245323) (lf 442375)) (node (lf 58827831861283) (lf 12617996333166656798742) (lf 9372026984762366017710) (lf 117659824472116)) (node (lf 103366241058964) (lf 121510733455517) (lf 140203706269886) (lf 125358956118106))) (node (node (lf 801725406134829203) (lf 117111478853827) (lf 130307766132933) (lf 3457393)) (node (lf 10805829783) (lf 14027432139) (lf 68726792478821) (lf 16912539772)) (node (lf 3288703013) (lf 66526963769429) (lf 141303419347153) (lf 15301640246)) (node (lf 991257) (lf 69825498701911) (lf 3219847) (lf 138553766936676)))) (node (node (node (lf 303109) (lf 8389107771) (lf 9371954918371161194702) (lf 3277079)) (node (lf 118207768879251) (lf 127008023060679) (lf 57731273498665) (lf 1187973)) (node (lf 11208532131) (lf 16040845519) (lf 9298240007368015970476) (lf 119856968712216)) (node (lf 16040452267) (lf 1794139) (lf 140754200363224) (lf 123158724870216))) (node (node (lf 9887797121271134814212) (lf 1135011022027194524) (lf 141302345490641) (lf 3244363)) (node (lf 50031738740763) (lf 119311039013063) (lf 136905372803273) (lf 15436128358)) (node (lf 125906229502117) (lf 1531272257522401300) (lf 132507192058063) (lf 15033172008)) (node (lf 12148170899) (lf 68725718605909) (lf 140754468700348) (lf 138552693194836))) (node (node (lf 1187977) (lf 15235326147) (lf 15504007363) (lf 3514795)) (node (lf 10537361557) (lf 129206509478091) (lf 131407411962059) (lf 13422878792)) (node (lf 102815948431523) (lf 118761685827734) (lf 9372022478413690945710) (lf 126455917625396)) (node (lf 450601) (lf 139103322218709) (lf 141304358969585) (lf 139652607492186))) (node (node (lf 83417800140907063963435012) (lf 125908377182403) (lf 1062977070778040484) (lf 3449251)) (node (lf 12819095707) (lf 14027432133) (lf 68727060930605) (lf 1187880)) (node (lf 15906218155) (lf 123709622509781) (lf 9445818464107210014928) (lf 16643981366)) (node (lf 105016045559987) (lf 123710025195735) (lf 3514795) (lf 136354877866086)))) (node (node (node (lf 1351813) (lf 8389107765) (lf 9371954918370892693662) (lf 3391803)) (node (lf 963853893275631750) (lf 127008023109831) (lf 62129454227529) (lf 1089590)) (node (lf 11476983971) (lf 62127843418185) (lf 69826572574827) (lf 128653061865496)) (node (lf 8781505959783715651750) (lf 122610379350171) (lf 2072701) (lf 131954818023496))) (node (node (lf 918828892453732484) (lf 69823216705591) (lf 141302345441441) (lf 3424597)) (node (lf 120407060603027) (lf 128106595131529) (lf 1117024664621465800) (lf 16912523388)) (node (lf 1026919682631049348) (lf 121510599237781) (lf 140203773485287) (lf 16107044904)) (node (lf 1482805) (lf 68725718556749) (lf 1720444884026638398) (lf 125358687682646))) (node (node (lf 1204243) (lf 1017924579749298371) (lf 8634112179769926238370) (lf 3506533)) (node (lf 12684894365) (lf 120410416439491) (lf 1071986469458690218) (lf 14630838362)) (node (lf 129204361715875) (lf 53332287348821) (lf 13577312605488510992432) (lf 138550545711156)) (node (lf 8120623145) (lf 8265136760400524181660) (lf 141303956250849) (lf 131956428636256))) (node (node (lf 117108525670547) (lf 125908377247941) (lf 1892455) (lf 3391869)) (node (lf 14966841503) (lf 15906480325) (lf 139104127639781) (lf 13422362641)) (node (lf 12684992677) (lf 136904298930391) (lf 9445818464106941382832) (lf 116560715481146)) (node (lf 103916399648923) (lf 123710025162959) (lf 3195149) (lf 136355146301546))))))
set_option maxRecDepth 524288 in
private def p1876667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58c105494b89d61ec2483c1bb120d25261488352928f102c2e7494585c2097a4a1c55f0b46182633f866a8a27084c10580d90c111446288803d0a25250625088d0847f08fc0fa493f927e16342c987ca927f1da42c5877a927b1d8c2c9878092771fec2c587c0927300ec01c851492670f342db892f874e0e940c180d9107e00fa124c0fb01fe214a123c2490092091a494c3dd07b600fa493c03b007a08ba492c3230a3a1264275855c923f0d7c19948658396071c071808c90a3085c3c4483990a2008423c483785f60ca20e0c1c10da2075c36541c1906e1bdc2eb88650382063c29e85d70dee172420088371252249c48f857d09ce1244492892f107224e435b87570fb61e6c43c822d0b6e22dc1d789330f5d24e62eb86f7125220dc49281c10a7a063c2e48401124e20e448f857d09ce12442c887470d3e1d943b68879045a16dc45b83af0ece24ce133814f86da053a481c1d70e5920e625886798ede075c39c41c18dee20dc0e0804e88fb1c4c0f587308383175c20a85c901f6214c37b8837107224bc494867906aa0d6c1ae83830516223c151825b0b06240c46281c108fa166424889370b660ebc49949378e3607ac39c4933926624d42c8872a926b07ac0eb870c92671ebc3cd871d0e76099c017833310c60ab2498c7e70b221dba497c8370dee175c29a890510fe12ac2e5841506a21234441c02b110524b629e82410b9520de209883692570db44674929870221da23ec4b108f924962eb89250b31249e2bc857f0a120ca2492c4ab03c6248e39585910e7524861bd8346923f15b419482f90b652476376804e923703ec1ad49038aca166233cc90306b5197606c83aa8c0f19e4303461784aa0ba2306c01d00420d2a049c04101261834333861688cb0ccc32e8464923317442e4491789de168248ac1ab0ac5222627982670cef168444483328c7f19dc31f49138a7e1722488c65d08c1196e33b865a921f047422f462f8cee18ba486c0810391242e26d8212921301b4065490780d20832482c5d30a6a1722481c2a30016003412d8901837a160a339c3670ce523fe253848891fb087c2d248fb8ce219ba155c323055523e60db858291ef13a4231460b8c16010247ac4ab0b31195632b865491e713ac2d048c78016032446348f185ca208c10483ac91df08642d2468b8d161a3433448ed8aaa1372475c1b3041923a604380b091cf10a42d288e58cfe193a2fbc5f70ca9238e04081cc91c323542c144d989b2084a46fc3830b3523761c0859c91b70dc446cc1090851235e1b686738646109a2fbc8bf0bee19ca46ac0090016117a469c5d10b3523460d5855e919f099c19948cd8bae1662465c3c70b6d232617483a4918f0ba41d648c58ba616d2461c5d30b65230617483aa8b530eec19a88890b511bde37b81d70df917ce2f9865a917f0c8c2b148bd89de168a278c4f104d2118245dc5db0b3117b633d85ec8bdf17bc02045fd8bfa00da03ac075066917ae1338460866f0cdc23045e98bd617a245cc267029f118432e8332829b05340a7839b073202d405c82cf059a208211ec23d0b7d18ce33c8632846709541788286846308cc01c8230916f16dc2da83dd10f122d6035809c916714e4458c141091122be41f82e6913b0a7c44e48ad85fa0a02455c2fd050d228e45188ab0e5e12843cc48ab894a127c39c48a98a7215fa451c8a30fd5229e2268478914b1f2c1bd87b891471e7c251873e914322843cd84a30e75228624a84970e5d209e1e98826913f0df41ab489d8a6e121a44dc4e708e922660bf803e8d63124425a86b0911714cc42246458cee1912358c88b0d61225e22785828677006400a833a912b08640fa48938b02137a448c0c9075918f631e86810c9d223e12982a286770eec19d488d8192084a445c019002e119243cc50910f122262f9863e910f104c442c5490b910a5e14b848690cb172c43285cc910706640274881876610a243fc4ab0b2d21f61fb835490f718b432cc6810cb121e6285803e90ef12dc2cb4875844a0832439c27f007d21c610b85a490df102417183ac90db143c01f486b8a6a172a33fc6810cfd21a61bd859c90cf0b941d64865882a14f402746438bee190a19bc3370cbb1974338864090c718b4430c6810c79217e346868a8c3b102c1ad45f98bf21872318c5f70c61217627f85b490b70de41ab485985fa00fa42bc5d910ab0e442cd483f85e620fa429c37b06a905460c4815090a311e423b82ff0501211e18a8846909f152c18a804e909b058c272484b89d21322424c4ef098d19863468660908f067402748458bae1722421c51d0fb5210617a83aa907f0bd42d9483d83fe0e9a41dc153041d20e61218241009d20de29d85d30b9120d603883349067090c20a85ce906303241d3482f905a1db22fac5f50cb920b60eb873690571d4c0e8876c905304e423d482787a200fa412c2290a0d182626f84e503060bd401f45ff8ba217322f7c609006e17bc2ff45e98bd20002411c45b05ca138a410c001006e17a433c85fc8a0f141c282803e903f0b8c40ec40f0749206e10f85a290330a5c1a9481784ce1e5a40ac2df04bd204e30480408be717cc341481184ae095426e436f810e0d220f6c1db03da1caa1b4c1db03ce1d1a1b1c81106c61e9c1b487aa86c70dbc1b187bc90231ed43e3835f0fc1) (ReplayFast.packedGroup 6 0x27b623b847b096a04fa4f5c27d069125c602a89708d5b0e4c3564819870220624f4c6ef0755278e4f183a4876b11ec34e84e2816b0ed405a49e788ba160a05ac0b50735279601782ac93c703e41d549e181ae019400e429789520a5a3d4c4ff0b711be637c8003000e001432b464b87761ea21e0c3c10be2192a4efc0050c492776002868093b709dc1a249d9939e267a4ebc5b70b6a143c41349d58fbe147c3ee49d3889e11da4e8c11f02c927261c989c8939f078c4e049cd84ce11a24e5c7eb0a3e1fa24e4c4b50b2d271e1c98986938b079438449c388ba056426f49c183a21caa4dfc007000600aa4dec44f0a0611ea499c02f056124be2db892f0b65197628385b48c1b0f342db85b303061834499865d09fe143401f80d901c60eac1a589bb861e185a32ec3cd0b6e16cc0c1860d12661974071803f107e0eac03286ee8cbb060c1e6860d068e0d2c1c482ff050600fc12a865c937314c424349b786460dd4213407586e201d24dac3230a3e15724d9c7070dca17ba4d8c31b084d26be23c8475030204e2457c4ff115e24a42d949ad8ffa0c8c3ce48af8a1e113c2da817f02ea11ec26f84e304ee0c4445749ab894e12c44ce83230fe926a631e8332934f1cf40e98772934b050c00681171071268e4d187ab06c21e5a4d1c35f06ce1e424d0c74503c61d824cfc72903ae1d1a4cec4a7096a1e6a4cdc4a70b31266618a82a0932f11342538486932b06ac45f499384ee097a4c8c44d08e9263e39c81e30ea926363af898b83c61d0a4c4c38d0b35261e2578596930b0154029842a93071cd40eb876a93031cc40f1874c829b1814330814d099125fe257859892fb1f0c29f87c092f70da43a081e30eb905560aa84e092f30d24129835692ef104c20a800692eb0c2418982c892e722cc12d83568a27058c289497186420c742f7496f8d0207c60ed869483c3078439581f10e1907860f081df0e1125863b984ef0edd23860cb819b024d22e60a0848e916b013418784e50d420592459c02d00520d5a456c721122a1c22455c7dd07661f4a447c58d108716243b846ed8dda200c27787f08de3147426346ef81f2032a376c4610fe11bae27784608dd3118431a46c78d8e1ff427787ea8dcf0c5c2aa86e38092107a370c45d083706d42c144178836012c20b46df808e010c20f46dd88b6160a36cc0fd01451b5e22b84868da7210c3ee46d1836a160c08e81c680af07240e781b5027500ce02b80328d9b24d4365c72b03b21c22363c4eb09e61fa2362c6c307c20d12361c34901ca0d12360c25504e61aea35bc009036e1ada35fc03b01951af6016802b091d1aee26e86a10a311a7608c869c8d73124c39d46b781021ace0e581c902fe04ea357c3890d5b12bc2ce46ab85ca097a353c3890d4b12d42ce46a189ba05dc272469d82e604e22d4c35f0b51003e35d800e8d331aac36946978d4e1b4234ac69f0d991a4e35f86ca8d1b1abc36346818d7a1b1233dc6c10d8519d635c86928ccf1a9434646578d3a1a02324c6990cf5191e35b86748c6b1acc33346258d36195a311c6a10c91013e3568646806b1a5c31a40278d2a189200dc01b004d004600886228067006c01a4023803600ca009c0510046004a003c007009d0016002804e8007000c027400f8dd6003a369c6dd001d1b4636c800e8d9b1b4400746cb8dde003a363c6e1001d1b16376800e8d871bc400746938dd2003a346c6d7001d1a06366800e8cf71b1c00746758dce003a333c6e3001d195e365800e8c931b4c00746478dbe003a31ac6c5001d1896361800e808b011400740438086003a016c02d001d00ae015800e804f009c00746238d26003a023c047001d00a6014800e806f188c01b45f18cce17c2000c6750001184e33a86128bf719d42fd46218cf618d230dc67b0c35184633d86108c3f1a0432446198d02187a302c68d0c8d180e312862081a7195c30c80d2806f181401b46018c0200da2f8c603006d00062f88000909b11744264495892a22e243ac06d11c1213e2278960908f06cc43a483788b222ca192c02d109d09ae00c826a806301541924013802600c203bc01500ed0cbe25a88dc80bb017441b432d805a223a010c02111590cae01088aa865300a445a42a1805a0a82152c02d05490a9e01682a6854700b4151428580420a1201ac027006906c602e832e835f017419441ad80ba0cb2045c05d0655007600e808a811b0074046408f803a023a02dc05b035905ae02d81ae821f016c0d8405980b2043a019c0270065044e02c811282a305ac0a84281805a211a04ec0290139028601480a0813f00a404f41478056051a0a1c02b0285028e01480a2827f0084140401f803e04fa088c059022105160158144850f0084143428380420a0a144c021051104ee00f813a827b007c09e4139803e04e24aac01d12a9185e178861684670084119496d81ce0f8c4b5c03d046d25a617183a492cf0b8c271496585c611542a084dc8ce30b8c18c46658ce219924b1c4d50755198e340866292c3140426e82f108e9257e07c820c89f713ec27e803e8c0f056c10540418c0e01024aec17702cd256e20085cc92b313ac2d147a987661ea2337c66f0ce2194a2f6c5ed0001224e449820a8c5319d4314495789d21ec24aac06501ae023a4a9c121023e082a4a8c3b30b41253e0b9820a929b)) (q (ReplayFast.packedGroup 6 0x2af62e88598936b12944da4abb8432168a55cc12102852ade08b8142956b129c2ce4ab3823204ea558c2250b712abe0068142955b099c1dd8a8a9557002c00e4aa989de22f423182150252071a553c25905451b0613b86c08bdf155426f43bf877e099419941a5834a17ba552c08d0391226e2d0826111352a8e10b85a295430b941d24a9f84b60a8a54ec0c904212a6e2778462951713cc54584608cef13ac33b4a99883a0d5254bc3bb11e52a5612b82868bd7127c2f54a9381920eaa548c925077619ac33f88f2951f0c8c133855d14321182546c3bb06da1252545c5f50d0a1682544c25705052a1e12b851492a7254c0a14a8580d6160a541c0af0162018c0514a81810e0d1a53fc2250366082a53ec4e9098d27f640889fc94f7058c2714a718396071c0718a7094eb06cc0e382238442088c01f4a73836a114c0e581c708ee11e407182ff14e3060c01f4a31837206ec34a45eb89d217aa514c37b0689289618080e7007d288e0d98a26941f16dc2d982290b09275e0f8822d0b6d1bf637e80050006001c34a446988a2114c34a40198032005c23449bf81020224066497394620e9a379c6f3000a001c0018648925f041c1de84289253038c00e45b18dee16c242cc2bd004117be0d485ee8d371a6c42c48b78d36288a459c69b144922be34d8a0e90db1a6c43648998d3628a232ec69b0cb921e634d889890e71a6c43948658d3624ba42dc69b13ad20a634d89be904f1a6c45745138d36144a022c69b00891b7e34d86de80871a6c02140298d3600a2023c69b008d00ae34d802a904b1a6c459402d8d3600b235ec69b0d79188e34d89728b631a6c49444fb8d3613ea2c3c69b10c9161634d88788ac31a6c41345078d3620a201fc69b007d07c634d850683cf1a6c41241c38c4e09aa027c0e701b6083a01ac69b005600b42c085b10916191c01a804f07121614340404f8d3600ac01685810b62122c323804f038616dc0f886810ba2162433d41c38d36013c0f385610a2a0d2c01680350052038c0e1801d113e0e342c386988b6300d42b0804f03ce25bc1c4838d0b2a14542db834b01c616c228ac2ff050500d634d85610c6a013c0f384e7006a22cc1a383450d320bfc141885b10f2141c00785150b6e188c2c3c5870d01188e34d88b30d3216040218029003617442ee81110cf61a3431280af10420fbc34586230039216e0278347010a19240f586248ac31a6c02781e70b0200ac01681f10d02158434c885b116e0d1242dc69b009e07c434085610d32079c01a886d0b0200ac016885b069622de237848b07ad216e2c083410112038c2db8595135d14560c18515127209e41a2834b071616c60e1801c809f25bc34d81e70b5a00a4016804f0cce216c34c8389130e0f5e2c78646809f1a6c0f380351252143c31a85ad0b6222dc00783d70d1a0f3402783af09ce127c539869907ce1a6c1b383230b0200ac01684270ca623ec2c78a710ab929ce2b0896e83cf079c4b74a6b871602a20f3c56103ce1a622b0c69b14e5079e34d8a7507ba010c1eb83db0222011c0f381ad079a00a4016801b0ac2199c53583890c4a02a453cc1eb0c91158634d8a75079a013c1eb868d07ce0ebc0f3800f0b0200ac01683230ce6194c47d858f0c8e122c24784910a3615840d5862494eb1a6c0f38029005a16cc4b785d10bba19ec53a835b14ef162c34c4a758d36010c02385e5083e29ce1bd88b283cf079c2d985db12dd29be06c80ca83cf079c34d83db006a24a451282270379079e34d8a6f0cae00d445b85db03cd29c6323851b091d29be34d8035125208ac34a88b70bb6076c340416982d20612536c4f308c529ae07283df06860cfc1614a6982e60592410c69b1041299e06d80cc94cb03940e44a6388aa123a410c51b0a4a1af4323412f843e16aa095c12f02562082530c38f130d290e22a85431485297e29f85ca94bb0a8c1ad4a5b87760cca52cc3a5062e137252bc545081e173a2b3c5cf0ace173252ac1ab043e250a529c3b70b4929461db83348bf706ac1918560802717ec0094a4f833a0932526c1610482084a525c0ef014529260a1848e948f0fec2e64a4587ce19ca521c16109bd079e0f386808d3f03fc07c820e8d371a6c0eb869e948302c40568099022128fe2238595088528f605880ad01de044251dc63d085128e60268244946f12bc1504a3589e6003a519c11101da28ac1d34a31861e0eaa517c0f70489188e0d98622945b029c515c0f302210dde1bb83469453140c280803e944f021c0e44a25845608b401f48598b6a16cc115822d10b122662da85b308ee039c44c4a238c1a0f342db85b3044e08a417f803e944303041d54a1f841a05d4109495d91d608440ca895c943b128428f84611437250450cc6590cd51a2e11e868b1281285e07980588e0b1c1400280030d1926e622a89b8942b0dec1a94a1381ea0272508c45708b219d2439c3470692039c4394a0f800a001c0144a0d86ae0c4c19642b180aa014415886fe941713cc2ae4a098cfa18141cc4a078c061a22502c2b504a60a0a501c3c3068d23de250813111ed21b6286886c940313a42304297889a0a5a0d3c1a70ac527fe12a89fd85e20a0a4fdc9e1069527e6472842c8bf717ec30049f786f20d124fac37d068d27ce1e6834693e30e4c35249ef86461cba37dc1d70df5) (q (ReplayFast.packedGroup 6 0x163c3c34b5996b22eee026804b04892ee605680af01ba023a3fbc1ed0fee1f1a5dbc80b0e86077c3bc4bb5857a2ece15a83528fef07b42c787f697232e443d64bb18e861de40ee8724975f1d145cec77b03ba1c9a3e5cb9d12761f2a5d6c5890fed2eae0268ba980b617842be4ba7901216243fa4ba588b2160a5d1c73b174307ac38e4b9f8f92163c3fc4b5996b217b249dc58912752e5e025824c8fc320143ff87b5172e1f825cec58f12752e6e0a38126973305ac0c24b9187761f625acc1b916b2114c2c14b59881e2e440dc800912e6081c0fd80c1074a160c16a8311023a2d642e4436b8b86166a1b2cb9906ca1c4c1b587aa86cb0d7c1b2871897331ef43d383710e292e5e1dd8676972b2ab42c985910f812ab6556876897232e4416a8b93969216e25c8c3a903f616e2492c7650eea1dcc3b889250ed920862298ac0878307b43bb85930f8d0c7e41085250a3e2844323417183662782068c55f0aba168c2d0831f01a205c41e04621844618825c7c0f500d2028a5c6c7f9076e1f425c5c03301612db60028b6c8a1708ac28585b4971325cc30b83aa970f0f3442d85b309fe21b406c80e312e60eac30b834a970b14fc2e74b838b0606d40db802c970316040e5410781360d6a009c1070212004a1bec08706f91306247848d089a13025bfc19902852df611982c496f7116422b8694943723dc2748a1a96f3086455d8b77940e07d25bac3b100e9186e1bc861a886b10d4218834496e70a740164b7195aa122a5b7c18f0af928ee51d833496db000c003867a96d70c5c07f819d00092da61728b1a96cf06ac4a14b65800e000c002869896c718242af4b61807e09fc1a24b5f870e2c7c1a34b5d806602ba21fc0ad014e0354088843f0b912c4e1fe8b1296b71ce40ef876e96b30134025803f019a0b8c2b5816b0a2206122b5c5730ad606125abc9211452038c17f803e96ab0e9c1d280c105ba00fa5a9c5990b360e4c25d4607844e181a50bc44b142e11024d4c3b104ce26a45804b518a02129c4cb8489162a047c27245098b6e16cc28488b2933312244cc848a82bf057c0024b4f891e122425482a0969b152c2e54b4b842203dc0664b4984522d1e113803e968b089c2d84a2582ae082a37bc6f7144929c637b8a7094eb1bdc53a4a0f8dee283a539c6f714e51a6e37b869a916f1bdc45b48b38dee22ca436c6f710d9226637b88988cbb1bdc32e48798dee21e2439c6f710e5219637b886490b71bdc42d460d8dee1832413c6f7104d144e37b8512800b1bdc00240038dee000a003c6f7000d25de37b897689f71bdc27d45858dee16122b0c6f70ac10c9637b832485031bdc140403f8dee00fa0f8c6f703e1079e37b81e694cf084410580f714cd2d0e37b88290006001c002802d09190f2e37b83cf079600fa1bec37d06912d0604380e1068d2cfe37b88b30b6a06040e649dd8dee001c4ee491d8dee103c208891c967b0bfc180834a8893111422482f90115088e37b8222967705fc59cc0e704692cde0c18181039d2cd61dd891680471bdc257802296671bdc0f884de93bf1bdc00389de966318242ae4b2f86222cb61d6861d074a2cae06d8af096530d54593c06301392c96120820b032e173a4afc0ff12bd2c8e2c0848b0dae2c860cd8142963f1bdc1ea83d9007d2c761e583aa9637138c26e819702c92c6626e84e108ba06540b24b178dee0f441e988b30cb9275e37b89d70b652c56186825905cd2c4e37b82dd007e0f2405d83a6962306ec0dc8656961f152c2e74af181ea2bc2586c0ff10952c2e1db85a0909703dc1d346218182084230dc29506a517b6025804d0499109629d85c885a3026c021421d81f601ba0c4c3611111025604a804282db022c220402385820b141c9802282a30e04543411586fe0d4a069c58d0e8d01ce1dd89170d0a199442588490cfa181447d86830cb61a1c2778a8b09e2118c2ae855f04c604540b6831d031225c4409861b0c4217b40a882d1017201cc05a821d084a034a584c9410e512c1e17282a0892b0d8424a4b0585e60ba2581c1d70e512c061af83e7084d2bfe3968afd83a61d8a57dc0fb04892be61d683a501b6032a57bc6f700452bd601c83e295e71e2c279878495e301a40654ad78dee173456b85c895df1d1c385c1d90e150aae24f826706da0aaa457c6f7000622ba4d3c9a70eb12a3e547875695db1d6c575c1e50e412ba63aa8ae783ca1c6a325c64b0f560edc3e64ae582ba082a183c2ef075a0e9406d82f907c50bbe18382ef03592b8e11983ad074a036c17e83e295c3038c11b4adf8a8a172256ec1d70e852b6e0ce855095b31bdc002800700061a4a56bc0fb05012b560cd882895a7079438648298dee20a2568c64b0b412a9e5538756955b163c3b84aa783c61cea547c1e50e3928762748a1c94db124c536454f8dee035c01f454d8a9a01342a749b3893e2a3a095c49f1559005e00b812a8d83095c36046b58d6a26ca45ac317116922e622c88b894f7117453d4a638a7e298a4c9c451132527460c989d0950f0c34553446d88da2a1a534c11914d1284e0348a12942311545084acf8dee001400180070c8d2b363a381e30e552b2e444876495931bdc0018007000a1af2441c6f7110520a60028828958f0eec48f4ac5801204d42c34ac38286122a560c1b90b052afe1f583b3084d) (ReplayFast.packedGroup 6 0x27f63f6880b151620120f0c1db05fa08cc1958a95001612cc0f083ad048e003400585c50b6a277645989008fc306640ce848f1759078613081db05fa08cc5ea832b05120af415f8247001612cc1d680ff0b8a171c205840f07f6001c1f1818f01460394070857d0152166c0f087e08983196433f85a1140112ce06d824b81ee032a0edc4b30982092c0ed846b179a27f413b8b0d17c629e4601804713ba12c4253855514712f8e53c85c709be080c2c14a79874e081444b49fd8982076c2358bcd13fa29e407f824c94f327f426081db08d611cc55083a505ba2fe44f684a9175927f60ed846b049613044fe85c71473137c101889693fb092c12184c103b611ac5e6847309662a8441883a5008e1a5416e89ed18011afe11181cc83b7076c5868a390499076e5f18b0d0496076c51c8c03098212cc2e3840f0dfa204435f89ff057a18940e989fc9473092c260824114862f1a4b4c1d10ea922d63ba81d10eb5076e12584c109662a8441883a5005200b44ff82bd06b21a640ed858b0cf5076e25984c1049620c45508045008e2c341d3802d00520af41ac820516aa00e400d83a50dfa160c26b85c903b61a042ec862502222a0c53c481f896e12bc2aa46bf89c2081c1d5424b8d7e2c34260846b179a092c40f8b0d09821afc2358bcd096609dc4b488b5000600b4441840b147125a65e6824b12d200a4015802d074a0b8c30e8a3994c61a64425c58f159d207e26086bf08d62f34259884b01fe22d4003881f096a03fc4eec00303da2772425c4c10d7e11ac5e684b31542207c25a884b12de25a64b48002903f2fe451c813e8d7f1afc586824f0966130458686bf103e001c0018883005a298c56788af0c3a2c662c78b6493fb1be45408a788d8f0e941d389ff0f0e1b1a35fc4b309821afc586819d02aa20444fe82dd008a0af41a38787074e091c040818f032a17142d9813d17ed1afe1198bc102aa1afc1d288b5062e2a5401e8b188d7f08cc35f4a39807a2c6a0aac19d02aa2c62260c4c1147211ac5c48c07840a160a602c83117ba0e92601c003061e2a4a600c1db13b9238e0db88e293cb1e7439e87f30f86279438f4bff86b60d4c1c18a129787073c3c383aa901b07b45e1880c97fb06c418c4bfb8aa62b225fcc2f104aa04fa51cca39048d2fde040807f0462061401f49e5851e27925fac1cf0379240e481876297e71e9c2c787ae947328e4260846b17e6103c30b84b30b060eac03687870dde03640de8473039d2fce025861717812fc63ad87570e961d4c3ac8a910e991d7640785890ff11c8e1b4872303ca1d725f5c583074e0e940368bdc89832f8c26084b3171203245ee81fb0b720814586826117e22fac1264bf18922090440e800715b219d431a84ef08c217d4342881b0df2289c37981eb13bd2f7630b8255008d13065f18b0d09822e242d9878713e60af44ff8bdd07492fb62c684610edd24ce5408347164e02045b9835690f721ec49944c18982091a4c5c2b50f03094c15044c197c612cc5c480f70f0e28e420785c70b8a0fec2058883035e13040038003019600ec14186c7857a0d1a260c0f70f0e08e41308491031e15f4260825304ae123c5cf86c70fce163c3df46c78d8e11842fa868515461e02260c0b3008a01b42608347071a1acc577898b17da2bfa260c97b11f20d1c43a8483057a13025f6c6c716f106be15d82f7035d28e65c480f7074a28e430b4be397c608cc5e08bed04992fbe1b687bc97db08cc5e08b59103a1bf4457861d0b262d925f1cbe3046612cc1d580c9040a2fae02282570b052fa624784ba97c72f8c1198bc1049e08cc40e86bf8756001c00186bf050d2f9e3f887b90f4a203c404812b0fc92f9620481ed17ca20325d6c1ed17591e1e032878697c708cc1d583a517c6091a5f2c58b0f8d2f8e0248bd7057a2f862e2840b0b360f023f0c3630fc2202a5eec5c5048d28063f788011402201a5ecc6c70b451bb6376880e97af0a14144800b0d7d2f5615d82f7051108d601d803d04692d6615a8253050912ce2598b59161a001412081b9177f2e945e34b6b8cb61182575c21f0ea912ce5ac84b3161a00140ca819d1106003411c849116d6114c239827d09be049c5eb8617036a2e241d28bbf016603642dc8bd911722f54258838d06f62bac5cf4bdb8b1e1f22575c99f15d62a3c5ed8bdd17bf075c39e4bdd8a3a13ac5bc8a550e592f6e3b187730e56085c0d5851d09d6250a5eac00517aa091a5ecc35105412f560ce800d08160a8445c87f696d72dac259804917aa0af45ebc00917121e1c1a34bd58092003400482830076032c5c44bcf8d8e2f3c3f74bc383da16343bb4b6b88ba2f32259cb59001a2f0c5b5845308e62f445ea8005018e03fc1d4861705ba058c09f84df095212cc2aa4bd5837206645e9c15d024d2f46120824300092dae5e18b59001a08cc14282b5074a03fc5b58005048222e45e34bcf900213a44034bcb8ece2f260eb8730978700340048bc308d60a1c119803b13d20e925e1cb5917862f2425a8bcb0c2e2f3400280ff179a212c0024bcd833a065426f4bcb874a091c20583c097930034143823300762efa5e3c88f0ff616443bd4bad975a20325e2c72d03d61c3a5e1c00d027e00ec1788bbf977e2f0607f80f707512efe00480cb07552ef6099803e8f0f035c06547818f02)))) (q (q (ReplayFast.packedGroup 6 0x2142099c15502660da412a825703c209f40ed84a70ad107de0fb85250a3e1fca0fbc7f50a5e1ff20edc15506d2078413e825704a609542b5826f03b610bc126819d03322fa20edc15502660da412b81db0ad60f2c0f0827d04a6095429d824d031e160c09e81f68a77090429d85e1108a0c2c003456b82aa0da40f0827d04ae095409981db05fa0a242578569978e10be2f0856a86d304cc0aa81db05fa06bc1b4856908d611cc25389ed079610bc5d9456986d2076c17e8133035e0554502828705060f0c1e7834307960afc15d84af02b615a45d9845d0ae20e7450a87ca8ae313840ce881f062e224402345698482090c3388111000622bc4ef8a6b03d61bca1b4c1db05fa04cc0d7815506d211ac23989ed079609f4217824d0266076c17e836908d611cc4f68bf7079510be120816b0bcd0da60ed82fd026606bc0aa83af04c21244143828306860f341e584af179e1c8c5e38369131a0b2c1e4812f06d50f2634186850cb6199423087e90fd61bc43f34369848205ac1b4813d121e160a09ec1b302790da60fb858308be055c5e88185081e07ec1d641af896212dc141413382aa076c17e813304aa094c0f0827d0ae211cc13881af0ac20f1c113885b0f42001c1b481b10bca17842e1831886d304cc0aa81e104fa15c423981db035e158411387a1118a09320d7c1330ae209dc138847302aa078413e825503b60bf41d78261035e10bc1e4803f0ad215d41b083c9007e0da412687a1832a063c0c2436984460da21b0c7b50ffe1e8440287c710160d8433b457587ee0eb410381fb030a063c1264569848217841d6820703f62e62217c3e301820eb42f0880c835f15c423981550266078413e825304aa076c17e81af079200fc21783ad040e07ec0c285750ad106be2b881db05fa0554099825504a6078413e8277035e090429d800706120c9c3f0c3ad01b60f8a2b8c155026607840ed83af04c212442b887e1079a27f20f0c25704aa138c5e68811040e0eb407f81e08fc30554099827d17aa15c412b825304aa1f844068241000e0c642a484b897cb11842fa86590d0a19ac2af8807122e1ff23f0c7e10bc3090420780068ae304cc12b825502aa076c5f283cb1816076c5f283cd02aa04cc12a8253078609bc13e8571035f17840d7824c8ae3090429d80070ae20c2444284bc9817056c2714c098e82075c3bb4be582aa04cc12a825717ca15ae60383ac8ad315ac0c28a790ad20c640034be582aa04cc12a825317aa14ec12b87e181fe2f943f080068a7709041218007081e14ec18c4bf788e611ac0aa818f0bcf07dc2c1427d81fe179a10cc583037606e4412413383b60bf40aa821906860f2c13e897b0366088c35f81730266084406380c9008a09320d7c04d035e29e209ec1b902791c8e0d98223039109f60aa81db02b20864121872304fa00cc1e183cf02220d0c17e847317ed30063af81d58ef20754392472383b608641e18155079e090c08883cb0686056417e8283057e2fdc391817f036607225fbc6bf0e4519c620785450ce11c8e058872297c7102c1a946bf83661afa10cc1db06560084254821917592ece5e6815b09be138c171855496df03ec4574add8ee613ac3ba421983b60cac01084a904322e5242cc51d14a907de10181f7030908662058adc83e706cc2c14159867a21620aac247043205542358bcd08e6076c17e83af16de12cc0ac84b113da0f341e58aff047208c40b581f303092dbe1ce85c709b92bfe5f0824482b30f0410c815508d62f340ed858309662b7419e83cb06aa03ec0358159005112ce00582e509652b760108859176510be1fc8431085e29e400342198432091a503c3c9007d259e07f84091106001c0ce848e843305544b38277001a002c10c81db08e611ac17e83fb0b8a160c0de869b07c6039407381ce92cf091c0ed8967067a055413e83c3043203fc235840b0b8a171c207898b110606bc247859b0b8a12fc07f8a790489259e10c81db02aa11cc23582fd004227b42548967048d270e0da81b71049259e20587f691df273c3a5436b8eb623cc3ac42198432095456e81da849f039407381cc8433076c0aa846b043211cc1e583cd079e179c122804d032a063c30b8185075a08c447c80ca84330554239846b03b6008442c82b509520862125c1270089086617e89ed06a61fda0f0c317000d05560f081db04320e740aa80ff0489086610c824682b30564002845d12cd08660ed81e104962dbc1378343057e0af412783c106d60f2c1e683cf07860ebc11c89c317c603ec07b804300de1adc2c084df03e7052451c899f15fe08644778a0703e52f8e088824501622f340aa8045014216041d0806e97c323e4370804296df08cc1958add801612ca256c8710f09092e17e828913fe0a0c1e783ad0016092a127c1db05fa2814127840b0959093e0f081db15ba03fc1ce8155049d2b760ed82fd140a12b625682bd06a512b617e828913fe0f3c19e84ac93fb07b44fe4a79833a2dba0f0c1e1048d12b61ac8af1075907860ed81e1067a2f842564a3995ba1de2500cbcf0b421a0c32d84610cf124760f6891c895b076c256800b04aa12ca256c5e703b60bf414184ad048913065e784c0896712cc1d645e7809603dc30b83ac895b076c0f083cd079e0f0c0268049033a185c1d680cb0b9221d425784ad0bcd) (q (ReplayFast.packedGroup 6 0x1afa0aec123019606cc0b2815d057a0d0414181cb0b0600f42a6415d83be032c091815d02ca2ac40d9826109220d1c540808103de12bc2558ba5001e189433386350d261a3432484f306460dd443d86e883df048c1a38a810196059409981ef13fe0a0c2178b1d08be10241518a1306ad117e065812302660d1c0f787cb045b2ecc5ca41ef811205940d98279044600fc105858302ae056c22f41df8196048c0ae8165036604cc13083851406291c04081df0956160c5d28625142218d40078a1d0cf5077e091815d070a280c04080890266291c53580cb02ca077c14182f7142e177c25d41df836609e4111803f144a0aea0aec0cb0246057415e834103de27fc54981df097907be239827f0d7d0576091834701022a040658133045a05740f7422d82ca12f41a3808101122a040d98279044600fc105815703dd0596239827f14e9048e06581b302460bf4195822308e6071a091c0cb0366048c15e8afd0509048e065813302ca2a4c5588261092208b41428b59024612dc25784b90dc60aec5f185568dc729ec37182150b832f3c26084610bea1964342866b0b821d0c3fc8807100214744a046e38366082c08c81c68b8322f42d58575905e0eec3d844c1979e1f9c3f787eb0e721fa45c8851d0356130460445578d2e18d400786930d1a1a64279835f1222296a25cca4716da1f2a091c0cb02660594549812303bf25bc0aec1b31749048e11680cb15622f540998165152606cc13084910b8212e44b78a7b0246155c1d289e3081200140ae820b042a15d40ef8bb70d8f1bac2f988bc8aaf2a4c143896f007a29ec5588557074a107c18b8baa8aaf012c02485571751048e11681330196059454984b912de29ec40e87b5024607ca2e0c0cb026605945b687f683bf077c3ff457596b61fb225cc22d097115ce06383fd07510da628f877484672f4c002422d819606cc57e416583660bc4119822308e6082c47586bf0192153c0ad815717b9032e4ec80cb0aea0da42dc822d11660bc45f585830ae215cc5c040cb8aea1c8c06581650b8227622b5c58d17da1de43a3856b0ec5170625789ff0b820a0a2f3c04d0dc5170601d82fd17d608d40e483410ae20d1a15dc045008e010c2e0416583c22f1a065c9d90e4615d414284af096e0af4143803b16b208cc19581e101960e941d5816510ea1bba065c7230aea0a1425784b7057a0a1c01e803b04662f5419581e1026608d406582bb0a9b047409d40cb865608cc143803d007608d408782bb0276046408b800909c61b1c065854d07f2067c2e045758bce2fbc1e685b904fe15d22f3c723096207842f3891f02b2305a60cc9cf15dd305e1e18c12923f247c4ec4a4b8ae22e2430b804b0f0d247e39184a7096211ac0f0891f11da292a5efcbdf0ee5292e2398b8913c615c457e88c5039d23b635b824b11d9247e235891f0c2e0c3c5258afc9827178c2cd4c0d8e8a075c3bd4afd88d6160a48fc8f90dc226022f3c72308e611ac4f684b517f20084239803b046a276415dcbeb038d078639181330bce078425384af13fe0a0c142803b05fa2fac2b88583068e120415d45e78e46174430685b30b6a0bf4195856102fe11ac4f642bb8b2a172a0f0cc0d02661c8c48f81e1057626343918133123e30340f082bb04c22bf445a8491133e19e427985e683c312dc0d785d70ace27fc01d8b1d0b961044207853d03c10aee25d8a3904c2124415d83af1825305639d81d70ee1304e6088a8b0cf115ce08e86b285770aec15a82bd03b60d1c33886e10102189402280430ae5304639f81d70ee930362358583181a276257ec72d15fa1d22607c73303ae1da2606c8f9036a260631281d70d29247e099872304c212445f7832b050e0a141198b59057a12dc5f18a4713023034232c4650f5a1edc54587b288cb20ac48f87ef0e861f243af813108c9247e5f486830c7e247c3df8a8b0f8911961af84649303291c606898110560eec4c64c0d846a00ec5f5857103913026335855e97df1c8c25a846b00422fe423989ed00762fac2c149a393461e4c5f787a697ef201c1dd87de97d70eac4f18908948f17645234be98b4a085c47e874897672f8c4a3831505452e662d285a110a213ac438878a96db0fdc1d241df8e7a077c3b94abb8e7a07ac38f4a6b870e2a0252cc8010fba296c3d84a4b836a2faa4c2c0690051243e3c6878307761dfa125c2e314b1057e0af824a918b03644844891939e195a405c2e307f20e92125c4df15aa092c2aa4805874e0eac20786168f8f1c340eb87088f6b104409985668f43163c3d34703930a1c0a391c1ed18111bc60d587388ddb2b2445c86bc8dcf018c01446c787fa032a35bc4dd032e138a340c58d0edd1706567858916d905961958287046600ec01e83ab13c62bc4377800906ae1b9c20f84e1009a0592221cb8508aa259452f84110b82298c26f81931591032e1d4844301da032a2f3c4610ad717cc55d41db83b62e242b583468bcb0c4430b45e183b62e241a384110f0d15d645989d88ae7075c37e4571874a15ac1d541ef8c9207bc340456b81f21e1a2b4ca2b016114ee05886b7149602b2297c7f11006203c37685f3122d12b62c68778885f27fc14182fd07490da61e6832a83c3000c06541db874a1b1c02586168247117c0928005024614f42e58573033d055625685a5122e) (ReplayFast.packedGroup 6 0x10bc1f180e701ca104420781af073a09842358473094e12d457e89ed0016003400386b717ea12444d18b9f0066038407283af009e065c36c85cb0b2a02a425c8bf30cee0342217c93f081e262c0998723148e06bc00883e505fa0ebc1308491067a0f3c1a1856b097a12bc221828300662f3c0058a2b0db202a449b84610cbe17d432a86850b4210ba25ec1af127e15ac00883cb02660e7c25e81e104de12ea25eca1f036604f40dd84bb04de12f4588456b80220f2c0998723073e129c57e8277019604f40dd88908ad32e8c2c489a08aab06bc609442f8fc61e8c3e48673100d06be391801105fa04cc25884b7035e0a24019800b067a0f3c1a183c30aaa10bc20689790ad202722aac5d70d3110be39184ab0f950f5e397839783ae1d9215dc1970326123a0edc2271075055e32a8672827b06e40ab821280230044005825504ae068409e83a483ab154c52441a18b720eac4f1858303fe29ba09ec3d70022095412b81230e46002c099813d0342103c208840b000e07540ed84af1729076e40286ef00760a242f08595169a12ea0eac411100a002c5378255001a11cc57e8bc30379068609e83d70022095412b81230e4606840ea85ef0f1e076a136cbcf0576201a0edc049085d07560d08049009a0034130827704de075420f837b0092124425d8933179e15ac4d041d584ee0e140ed41a1927e10242068006830b0c5c2a9415387f20ff4003413d8d8e004412a83ab0182278c1eb825702461c8c0998a2b072e103c20580070aaa1ba45e782570016098424881d5057a0afc13684af007e13042e0815308c20854105865f0cb206cc09e86430cd62e3c047818501522a3c0d0836501a2157c28e8a5883ab2f3c24884bb00662d342ca8583150606cc57781d510361a0c32d846115cd1ba62538b94872f1b1c0088255075603041eb825702461c8c37485550bde095c1cb878f895e2f1a1cbc26109222f9c5e7858303661a04230858d0bea1d1c1cb87788dd309544f18007081224fa36fc76d07761d9a15dc8010f461edc3f782bb0fc51b1e0998723148e195e1fb893e8aab095c129827704de09cc01f81530976160c0ff813d030a06440c6848e87af1c8c32b801104aa155439184b70962002c1eb8289007627a21ebc13300221c8c25583d706f616543e58699881e10442e5853d000d0f5e391801104aa095c0918555095612c413084910bc2223c1eb46578bb616ca2aac723002209544f18555081e0a1400346498bbe166a217cbd707550f5e3c7880f042e218a1e4c4e90577147c4d9424b8b7209cc5a342338446082a100c173038d057e2c687728247278c12586b7000d03463e285930ee9004621780cb02460984248815f01a2085400883a5074e30143ff883d05960bc430b8201174a089c0bf81af009a08cc5e7898d07922f62119c46b17350046068815f085e032c4dd8a93075607fc00885b30ba216542ee8bbf0dbd004606580d102be26ec1d581ff042a10bc0918011174a08cc2058b94850b175c4964233819610bc068815f13760eac0ff8123042a00445d2826109222bf4431875d0b121fcc36387e6802326ec5498261092219d432b86930022102c34c8285001e0aec5ec84eb0be61ba2008c9bb04660042068c15f085e032c09181330b72034460287ff03722892068c26113762a4c4f180d1081e102c1eb81b915ca00121ebc4910cea195c3498699050a003c27582bb0dd217d41cbc68510350aee33a800f09d61244253864710b21892142c4ab07ad03462aa80110372082c013c1250b0500464dd8a9304c212441cb86750022009c349800f0cf6147c27585ef05761ba425782850bea1964333862506621a1433589b501a117be2538bc68aab12ac5e3423389562a4c15d415f885e032c09986490bde20c41d283a716aa20f4063820102fe057c2e784d70b05057e17881af05c6032c2aa845d0466057a2aac2f1035e0b8c0228555103e137a36fc8250dbd17be09980cb129a253c32485ef0f6a102c47088918c8e163c34c45ef8266032c4a685ef1526244440fc455057517be40f813301962534217830f121627fc25785ef0b05207e09980cb129a10bc23584a7049617bc44b4649885e032c0918133123e25bc4488831074a0e9c5aa865700520114021801b008e00b4060815b11260d6c2aa8a470b9a28cc2ca8a8303ca19222aac555103e129c4ff48918266032c48f812311da238444849e58412138a476c1330196247c21788ed13ca2a4c1d582bb08aa138c104858293cb0e8c4ff820d095e06ec15d48ed92de04cc065891f085e048c23584a7049623b41d1820d041e06ec0b080430dd525be09980cb123e253e21784b1019612dc4ff8a930246011c02289e30dd5253653d83a302b9242e2c083a31215247e0dc894c8bdf06ec0fe80450bdd24461d5820109c505760dc815c91c310440dd80c9149a300a431c7f110061b1c40747ff874a0e9c17880c1007d1fb606382128f6b259409984430a7e0ad44a382a08dd71be40e886fc8dc70c4c18b848e8aaf06e4119c45904660504002454d837207ba25ec045008e010c31281d30df912e64d189e510c6296222fc8e10aa10a1625384af050910be091897a83df0114023804317f5077e5fb87b282cb087c4ac415d82c6084a091c0cb026606cc091815d05fa0d0c1e58223129e))) (q (ReplayFast.packedGroup 6 0x15842844145828a30520e9c9c503a607a4386494b929627720a2c14513b126d6001863493170e9c1d28a8717fd256e3e287b30fd612543cf4917900e1494407419f860214620a2c19f028a1c8c25a898b1729106e229841a8f431e842e6487d8d021fc236cc1f70a3a200a1e1c3c3070a0d120cfc19f1471135e06d8908833f2f1c3918145096a256c26b86d9033e291c2ec87a18b922eec56d46d98e46258c2ca86d8833f1c8c25a895b0922067a26bcbc70e46051425a822d089e135c43e8a470bb217242a38545054e1a5457f44d7828a113c5e38723096a2e544b185c10b060e0c5c18be106521872123c1d70e65067e0cf82470b1e1f0a123c51d09d6091c3be856b0e5d091e27587a1152226d43c1419f8b1e1f120bdc1b5158905e639f877503ba1c820a2cb950e46256c25d838105720d4c3c7894d052a0a442c1814508ba245c36841458dce1aca087c2670f49026e25d872307020d4c14882950f1e0ae45da86e10b06253404d81450dce135c26d8247033e043c0bc817b039927a659885a093bb15ac39849c38b1230324dac7370da615aa448c003112126b63e287bd0f261e9c2798a8c8a77021c1c6853a93170dec4b14979822e00aa4b1c96306a917ce2f9846092b7256c5e3496f8016027243ec37f10fa258e1a98a871299256e39185d70ace2e5236cc5c90db217324a7c50d07a216ca36cc6d915b525361d28b2b075919a633086689293085c551823b16ed24e63c588d10e5924ce18882e88bab0f1c2ea8864925b24e42dc443b82fe036401f409b857210ec04d88ae887710ec01482b8923f1db43b3874700ea1c3248bc23505d1244618a831104be011a2a8c04b0092154236cc315165d1706550815905ca2a842e086d88d430b8c350490b8b42169410b8af291db000c0028a350c69238618083a49187090c35f80428ba70bcc1d645338ba614cc2e440518e0e014437f4891800a001c31a45678816159c448416b873e05aa099c1590265159e42c82b90972159c29e8b6e8acb17242b288c29123102c42c84b90ace14f444882de91ab2a8c3c24891881603ec07b8891075905560aa890f172215d42778aa291230ae41b048638482144c022412388b60b9409148598816172241ec24317a2001c0018696812f025c014483b879a16dc2d9822511660bfc17a85710695207e0f883d303cf079c2db481b82b61192402c0c9008d1ffe0428a028c4303044b186208fef2c5c4eb47e1966e0f2a3dac0dd01be07223c7c94913851c3e38788710e491c160ca820c8e03001c38246e991aa0e760dd858280ab15841ce839f044e056c60585810421014e02a80530859014602a80510e020a3c15746d9801a116c5b446c786d62d521e0c69707761a3210ec1bb0782087400146218366188401f451388ba06e428946bf83760f02355c3cb16a910ee22d82e508751a6600189de8d2b116c355462582e62aca2ffc6590cfe2aa22f7c0ed01ab035402c442f8cc619fc48b842f10911796040834a8bc31ff43ee89ad0ab917061d680db113115ae10b8b668aab020c0e742b986b60ae41aa44c191f21a52116c46f045912fe1e583a6897b0ba454944b9881e1092239c1d70c4911ae113856088cb06ec54e4443956204dc2b0413383660324099883088770a4412f442f875e0b2c1d243c1819220c450f820d075a0f2c1b580e705e60f8a1b5c3c5140d0d86543835a85bf001c4578a5c857b04dc35f416b943e0f2a0b4c2df000d056601e8af4804300841ad4133875a0bcc11180cb91d608440ca816680af04dc53a402188a2114c014401180220bf41168021094e015c0d783cd09560ebc09982610922032c5c285cf0a362f3c5008743100e1fbc0d58be4819708b4010801105fa06bc19e83c3079a12ac609402180ae004417e80cb079a00841448bb5078100864068057026608b42e680cb002216bc1e68561170a173c2f285490ace2c3c23984a9004205ac006828702d1032e0998057101a159c00883af0196124413089fc819704cc1168057101a2e142e785e50a9212142b38b0f00220ebc13084a902b2032c596827703da0d820acc28702b20d4c1e04287800e031c1d6422d80ae04cc1b582bd0bfe015c116801105fa0a1c1448bb50f950af6116828700220bf414482bd140a10bc5d6436b845a0a1c02b813306d610ec5238ae2887708b400882fd050e0dac502805715c604543e5436b845a0a1c00882fd140a015c0998ae3175a0dac3fb4287845a015c00882fd02662f1c14384b5148e17345fc85d10fc10ad63d583230f210a1e5e38287057a0ad4217cbe30fed0dae4ad843b17c50d662c8876c850f12fc02b81330962159c5d6422d8e46015c00882fd045a281450a8b9484af0744492422d978e04cc3918011067a12d413b822c84671afc0d9817304650786016802906b104f61d6813d143e06ec5ee41af894e12bc14440578e46015c205878f035e015c205872300220bf42f78288835f00441e6833d0e46015c20583f70aa9015e391801105fa24fc02b85610ba216d411381e10016003412b89dc80af24fc208840f02661c8c52381af00220e7c1ce82fd075e0984248842f07c600e407280e708862a541448287095e001c35b836b00ae11921b5c4c1179e11842fa8685041a06cc2e0898d043e0daa221c01105fa04cc391893f148e) (q (ReplayFast.packedGroup 6 0x2d2213ac4750b7209d45a44a1394260eb2412c181003d207e0c182368c8f060c3234473837606e42398a308247207c2354055837206ec41282e500aa07c42d68a2080ab048c02a88f0949727e46054a35850a175c25c89dd16c9126e3f387390fde1fa424d81ab0a3a250a2d4c7d90b521fba519c7eb0fce1f643f7879915221fa2515c609128128962c986fc84771bf4001823a92b7189409d817f08c918860d982250c42206c303804500860932310c56115621414310484192b61eba323c519033e2102234c45308a211a42c88646943b00ec01c8516942f1ee42c68766940f06cc44b4a018366088c53a81c9026e020c01f4443889e13fc22189fd88f6004423b49f98742083a4efca1f02cd277620889d3848617324e2c9f9025d26f62e8885b129e2d22235c5b308d616d22b4c5690376032452649b5818e057446149ad84822f4412180071369230e0248411118626a617282868ad3151c0b0856908b6267e17284e4903b103c52b82e30a8a20741d68159033e081c270483d848220f24b3c159033d258e0dd895f143e2b84037495d8092031c1d383ad05e625b40ac83e30422039410e895d05d200340b3495d85ca058c021495b8b121ee249dc38f0b35226e1dd88610cfe226c563493593e21b3243bc5910ed1180e25b86028af3177c43b405d8afe01742bc48c58006001c46249338bae14f42e5491f8a3a01aa484c1d70e5d23b60018007000a199a462c0050d2d218e28e87b0904f0d7c4d4454d8376153236cc29d0db1149e2ac8526893b0cbc24e4813970e209a3ffc53f0bb217241fd8455080a172c07f8883091e2b240ca84e5179a0bd458a443f8f0e10fa310c621007d0876064821c8e9311645a8454d8b021532065c1b301951cb64f88b8a8e1b00f459f470b8366257237bc00711d908ce01e823286870d0c52546d988ae259a352c00d164517061d88b00870f0e1c3ff45698a8e218a293c47f0db112ce2598aa0893b060c5ab449987ee1d221f8c3cd06890efe0ff88c486c316ec49d432f83061bda15cc4ff13a50a3e1f88257820a10a2047c5271025004e04786cd037a004a11ac7e70f5e1f6c3fa87f300d61e6a009c0130f9505461aa815106b508be607835f105d06f61c1859c81b30f1c15c88cb0b66060c06c822e80d713a44d940138026023c55e4013811e004c035837f0b3905162e485cd097214f41b0411b8236127424c873e82371e7c24d872e80d7023c009859d07062e8c2c4808f002616741c18baf00d6004c0a2808f0b3a0e0c2cc85d7046a113c49985c10b060ca45c1861c80d7004c047859d070615a4009808f0b3a0e0c6008013028a023c2cc85d70b3a0e0c197898b075e01ac5f4868511f6095c577406b811e113c2e085831072046c0de806d00d621bc151861c83eb04d453941a985fa11d2009c08f00261b341c8859c81ab111c06a83a880a307443854013947230543e58903179607d40a2872d105e004c22786a48027268c0478c0f077621c434186850d0e18fc31788fb0caa0cec52d826108ea139c1eb8c11051e0c8c24c83bf055e24542b1842d00a206a40094395872a1672352cc11105e2f7c54883d68d1311d45fc86718d6e29a427141f583ea1f2a301c3930b3913062f1859883eb05140fa89f1178907d60a281f50d49106e5dd85ce83eb05143968bcb072607d420d8307046a113c2e089330b062e0c26081b70ce2011411dc1d713bd08d620d808f04761a2411a8581036e242401d803901b6145c30183a48d130e9c1d6815905e60f8c59c851701ca07242c081b70c072f7423a423b809615442e780f704fa0e9c1d6815905e6145c174845108e9079637981e50df107d60fa823b03ca2bba11dc23b0e1907d6301821703ea02cc48f46038c061a245f483bb0dbe076438c491f874e0ebc5f486830c7e2bbc0e8891e9267113c2e08be091c317642cc474986fe0d5408a85d915ad05165ca874906fe0512466c0ef00b120d62ef85988e931d24047859d17621fe41c18bda8e9319e4417808f0b3a1d2441a838307262f2c1dd88cd0fea1f040c4879a919b163c4d64835974611f41dd808f0b3a0d743a4859112161a0c31f88cf172a23743b247a18ea6079438c4749978e1cb604788cc86c30e0416f80f701f60d841d6443b83b21db211ac08d0392072c11a843a81af05fc01f408d80ca035c04645d583b21dc2258c1d90ef1125641a81c8828b023c2ce409b893a1ce2047c723028a023c30683cd0b2a0d1c1d3834501ae00440f88a4a811f0514391809b011e1744432408f8e46023c258809b028a174442d822d0ac205fc4de87a0811f051404d85d5011d07a63ab874d0eaa1d3c24a874a83a7256c3fa408f83d21c8c04784bb0e5a267c1c981d28e5b051439188d3013515963c2872d0e92286c3c4453396121d52047c1e9028a1c8c04d89190ba217340ce84b7038214cc019856507a20f4c1228afb01e203dc470808f0b36029c1ca48e1801624cc1d641e9828a1c8c04d85d103d21fdc3d0450b87a2158445981810b69036606c83a681370514391809b096a1f2c4b1859513b2216c4a788b28a1324d439b409b8136276215cc5dd078e232c2d988b305ea238204dc723028a07a425d809b0f960ae41c0894d06a6096418682e900760f4457883a681371c8c0a281e901361f2a0f4c5db0a16) (ReplayFast.packedGroup 6 0x116453b867a823f161435f8013095609c400681b9106e00140638a1f041a084c08c811f09160a8411b80e7074d08de11b86030b0d09c62c286bf002612ac14f8315062209c412c8287075a14e4060848907c6063418082f90af50c56015802d09150c461d283a7018e079412c802c853f1afc221853109f61af4060886684e316140ac80130956122c243853915aa059c06381f3036325b410741698536205209ec01308ae116422683a08267004c22683148043004c49f813d0d7e0084025829f06a60d6c1c1809c8043004c49f813d0d7e0a240108ae30ae6259c0998ac102b207bc5b9825f05e60f8c02782bb02cd04ce35f81331486001c0028028827b004c49f857300420f445a4813d053e0d4c1ad8381120e0a240b4413d87a204f422a88c7051104f62b083d104e2160c46381b90a9a06c45b9813d062115ce41883a703620a2622b8459005106c62c181b916e62ffa0b4c0130ae6013402583d10512160c0dc81bb0a9a244414d8169036115ce4b2827112cd11a64e6879c874308b457183070741110e35f81331486001c002802d0885066e24584870336154a221cb710dd90f164d182a10dda150c00288c511da1c0456c8891001e0eec44443a1805a008a18ac01308aa116422b8831074a3014116802d05de008a188c56104e2097c1d081db03a90c2e28f87b0857327543f2427b8912050408f87ed168509d641883a5180a00b400d82ef058909c61e88b490ac20f4c0f8815b149508b622c8457142219ec007868d0d2e18d41e4866684531d9c3b6876513661dba0f4c1f111e107962458ad5090d0086009844d094e00844108583037600a45b986a48043004c25380210981074e4cd801280af00345508c048043004c253844d0042014409f804d00ae0e9209fc311061a121a02bc3d11692254a028c489062a122a010c013094e113401080510886015a028c4a7089a01442b0814504e203562a6858280a30e9c060886d08ea01442dc4057824613fc15c80570b5e1a744fc84e280af13fc3d4847500a309ec5a440218026129c0108013094e11341e885610b06051409f87810d4900862268831074e0304436847708ea09d43c089790915004e5e380210bb224ec0108bc707f6004c2ec8a470486090424c80510972212c51a405180422f1c1fd801300b2015c2ec85c90a36291c1218499045201440f2854506220c2c5e780d5173e0ebc1e281d314ea04a404d81e90cb6118c49841e98cda1a0c46888f30e790796121824116322b3a028c3fb0b92090c0f2854506220c2c5e780d5075e07a40288ad280af08b45e3802107f6004c5238243048217642e4885704760c44185805701a908b60108bc707f6004c52385d90b9208b41c881e506220eb4064820508d2160a0f2c24304820792116c3fb148e17642e48597045a15cc1888821075a032423489108ae7090c12086ea8acf00f41e28b548a671c140e881388937096c23281b9008911ae299875a88d31144229804685f706ec446409b9142026c3cc42df872217ba04dc09b0fcd0b2631281c6846b00344d74057878a015c1b54229872212ec2cb41fb8bba048a0e6c14508ea0bd401f415187221b320a2c479030211d209cc8430ef504ce08e80c70d7e0574021411d8092012c4d440598bba0f1c465846b04522d2417d883f088e11042b9839100b100865ca8bc70816004c010838117c60d5414a829115ae17442eb88c3115e09042b489470d7e146c01481b910422c945e78215023a04cc3fa873b0ff21fcc4a0842f0cd504ce2c887790eea1cac36f8a2b0b5504765e7849b0fd500865ca8bc7081600842eb8567028a165a010cb95178e102c00980210272230c11a881d0dd20b2416f81b3037a160c04e81330c3a05440148315075a04744a381fb011a073216fcb95178e102c0098139046a008440e8a3105be11a2164c021172a2f1c2058013027208d440e846914621ba4461885917c60b2416f8a8705321b441d681fb176521661c18595013a216418a861c85bf29ec16f81d10ead0b7e16f81d117e10b7e3f188070f46247c4004235972a2f1c20580130272230c01082df048215a44a38a310a36164411a48c3809620cc12189b50aa121be025895c88d328cc3d641398816174448c81230b9a277456d828106222a32010cb95178e102c00989bd1042262c0ac8a0f004221bc46182de80432e545e3840b002626f44c58159141e145c0b3813908d200844b6846490df225c52b820510dd0b262058be305920d5414c8096941f26f420582410ad21afc28b846902711c163ab85890ec1141e01d80390a3104e64108583036604e423b822d0a0d145e1808516805300b4014835a84b71c14108413384ba096c546402188a611445ca8133005a00822c2c5db08d6283c1e98584951b2ffc1d649e78372279a509ca130f220dc43884a1386da0dd438942c986a60d545438a12858f0b2416382f703592a0e25d81bc8fbf1f643ef87970bd61f7253dc1d10e99046e08d87f50e7612943cd4133972a04cc4c54a738fbe1f8c3ee81650ea529ae0b3820e94d30eb458283a694bb20043af880714361d0a518ca310ecd06c61d2831907a206c252dc7f50e7613a44a04a5983a22c0a526c7470ee61dd450d872a94631dcc3b787710eda1dd448f876494431dbc3b984e90ee906860d085b905b2))))) (q (q (q (ReplayFast.packedGroup 6 0x44202cc013095e129c010811f003e0164099845709022844144800f0d2e011c31a86671232268c1338ad9078219da099c021023e004c00f80590266001c3808ac9118a2244476800f0a3614fc03586748267007c0098549008e05a448c8ae2823f004c00f8059001203244188003075a152417182d5123204ca02cc241161d00ae08f8021003e004c02c845708aa1134508800f0d1a00b4015801b0d2e01140238891091a146c035866704ea0cac16282f90359016618a805905022c3c00340598a920a6c2434021803e004c3ff85d907f6291c2e4888500b2090428d8bd1107a2b6400380030cea003c2758021094e12bc34c89ad11da250450c85ea8043238400fc013003e008422b845908aa04f406380ff02f904f60c8813d002612ac010845508b2160400f81db0192067402685390bce06842468883032d07be0f4896d0979076e22c845716f6163433d4191827a0da4009413d802604f42578021089a064411680c908aa11642c0819d04b6076c1128be704da16343b3876d0eea1d94095876e83b709c44d0418d907e2a4a09ec01f027a0634189841f03430d442ce418d8026008422a845908ae160400f818d009a011c064819d849a0c9a09ec0130042115422c8457003e0fdc1fc813d054206360c68883033a12320c6c18d16861234022819783260bea0c6c185032e0bec022417d8092010c0dd8326824718941084021803e004c01084ab0b0a0154091800d037220dc00283fd018e03fc4af815d03e625b40f488c08247004c00f8021095601540918531137210cc14082df1685048e0098021095607cc2c2801f024601241fe80c707520c540be825913c605644b681670d3d05f6009801f0042048c02484ab1585048e25580550502048c18a800300520bea091c4ab00aa002c00383d10a7206342ef817d0afd01561898317090d0086009829f078a008400f84330026160c1ce801f07a606840fd8123083e165402a41a18026007c1ce858307a607bc5fd83bf083e2dcc36c82bb0342076c107856105b22d220d0c013073a0e7c1d181a104be06be17f81ae877f17741e388cb16920efc16cc2d907550f4e18a83d103ca17741e3825911960efc1d543c580260a7c00981f30042007c1e28491094e064421783e307a6031c1d4804305ca278c4b384dd0022121434a43d38006001c1e9442f8322004c1e284af094e10bc5f34433881a24fa217c013094e07cc138c58d02be09c434043e39486150c0b084e507460b94323849a87a71be45648ad90d32003c28d86f714a90f4620f8b7303c90f160c884c0875303f407f8962864f277c109431f84a626ba16fc54302c2139417d82e50059064632b801e831b06440c6848882fb10cc21b859681ab1fc42f587a48053064c0cb84888043007c009804d0dc62ae42c1401f8026007c1b4801300421154226801f00b22f3c22c845701aa00a450880450086003c349867b0c6a154c18f8b43085e124433588d10d31035600f80590026008422c845700960134023824d0d7d008600f80130042035425585df0a6e0c9c09f857f0aee05f41b5844708820b7c1d443a194ba1fba185c30b0f65035608f80130042007c1d08059078a129c288801102d203521e2c013004201340a1805087430b8c2a086a106d60e92010c01f002600841b4c4ab10690c460ad84fd09bd008608f8020846f2a6c2344021803e00840098029127e2dcc08a41d593961fc209ec38f0b390086010811f83722e9400940218026047c2538491003e01642b386c703e6008409e88311036000c1978a42827b04f428d85430df22b6400386990dee2954007413d8d7a0b9435d411f803e016400985670d8e008414086bf08860c5428182e5000e150c35d4021823a0e74021401f8026007c2c2802108b2115409e80c9106200a41d68159009a0b5408f413d851208da014c0c9005220c2010c013003e12ac010813d106e2e5c009801f095604f40dc858500420754140421d92da0e9a0f4c03b12d504f6009801f095604f429b813f090e0eb414d8804827b007c2c28021002612ac14080c703aa0eb40dd804304b21a92099c159023f0f8c0b380e708c9007e01085ed0026047c00f8455027a04cc06480298ba6231a00fc11f002607a42538029043a06e4006801303e607542ab801f007a0564464421d802607a42538029023e06e400981f303aa00142ab8825148507a608f84c083ab07cc4ae40298042301c0098021062200a40ce83ad074e0bcc174825903d20752014c013095e129c08f8021043a031c064820700522a844b38822843b004c25784a7023e00841d683a705e60b944b383e3179a039410e8043005300a41e24311823e008400982810622066c063801303e621bc1d682590a990c46063831085030794441828109110c4600981f3074e0eb44b682f305ca0f8c18a80e50376096c10e411f80260c44257811f089a1154099822d07a2231a188c013023e113422a845908ae04cc1e8832b035a231c00d802d058a08b208fc02100260a7c08f419d833a154a138c3691499047e1ce8583040a0e9c1d683d3023e07bc12c81d5033a07a60cc848e823f080c0f48b330086293a010c013004212ac2c286bf023e0a2444e8271053f06e45d2411f8042161435f8013095608dc08f8537090e0a6c5608046850f16a43df423788ae) (q (ReplayFast.packedGroup 6 0x205c3ec4007918a1c04003800511da224433a806b001d009600a821d0e46004c0108b0f0a96065442289190b920114012845507a22f3427284a70b2a259c17a851906aa0e9c01c8af0804b1c8c00a8045043a004c40c80490a9600845878199004a172448c8845047201341748a690c3a0d540598787051616541c182810b02113422c86b318022bb40aa86830cfa18bc2fc805d112a2bba022c0150092087439180130a9600845878199004a013402283d1146e298a022c04d043a1c8c009854b002a2c3c0cc80490042009400d8919108a2f3c11c82e914d202cc3c38045095e0a042c0845900da24f208fc80712921dd2036c6ad17622de44a486b30e8d017e02f8782808b01243c3804d0a962c3c0cc801b123221140cb88a3008a00cc036843f0d6604c40bc405f8fc61db43ee87d909de252202ec77f0f061e14155877c805b1df42f5878480570bbc5be40258016115c247825915f1006e2268b4e802b08741f2840b081e104400a88c5050e2d9441480030e02001400d802d06be0094009802b14c6003c33a80931122017c56c83c111e6062433b868711da098432a84af00b9024e253844d03c9017e01285d1002a0a1c208840f00060014414802d043a004c53186750056003c01088c50e021bf412281d90b961bcc28d89c711da074c035889080bb26c41624025923a0056205828d045e102c607814507ca102c00a85690e46047c499828d127a304410e8013030e20bc1dd88710d061a1c31f86450caa2b1c381828f0ce6109c214826107ae0c6c18e8023021212bc145805d069e017c2c980250125051600a8723043a004c08f8a5f0ba228e208fc21d002611542a38411081e102c0cc81950502298c27284af160d005e13184a1002e2a6a02ec54b0752047a00ac40f043a005429e8723002624cc2eb84ab0332063c43f848d00ba0adc454401588160344391821d0026051400a88a30d5a1b2c2508936802b1c8c0a2840b002a03420a2c21d0026152c207840b094e11344cb8145091205044d7878105662ad200acbdf043a1c8c009840b002a064c4d140158e460874009840b051a0f9400a81338d5a1b3200ac0150f7a1efc3c981910e65041650c88be802b19e427480150eca1db439585eb064604ca00ac90909d217ac133865f0cb20cdc32186310caa19ac00a8593119e0ac4367876d07720ef408282aa83230c8c0c8428d843a2f2a0c9c6ad06c9051610e80130a960084208840f0816129c22683f1132e0a041718781169a064c23a81450ba2160c50e851717d50416191828d117e041421543f1889a12a40f2829317050246048834e87c70ad43d943d38fbe1eaa1e8c049009a2e1422a8280861b0c341d643c789e61d6a186c30d04b229a21e2c55101ee173a1dfc44d0b050ea6458845708b201121d1c9fb074d0e76436803f0b7205fc23b4105820a069210ec21d0e450e5e43a8a6f125a1bba0e6c6690ab904fe226813f0c2e11d450e81cc872b201c468874286df2e64258870e86d32f3c33f866306562f64428884911a90cae403880114fa1fba18ac7530eb622fc3a542fb879a0d2a174c94d05d229a401d8af085c7103c208819c85bf01242e780f714d20eb4006845704b2292216cc55d11a227ba16ac54908350aee2eb88f4853706ac45f8396851314d44224287881e1044003427b8fea046c48a873a84eb196c53642718006001c00d426d871a167211bc4a1151508b62498a8a843b1b340f789d883f701ec1a441ef871a2a0404387e1071a0dbc008859c83b7147460a41b98a8e08ea0d8c9ff09c227fc23684e4835f09142e380f7075a29a4005800d04ba24020d6c8b707e106861e6883b0b6e22dc494834a805712ac015419d8542079206cc5dd01b1064e09f825903c9052600981af002104f62738475179d01662a184e48043004c00f80210822090c4ee8b85148e174414f80c704861044024832703660e9c10e815914d5008600f8013004212ac2eb8285097200ae29a8b428043007c00980210056102c2078059094e12bc4d181970326002c0dd80c90006256c12d82410ad22d3410a82fb0ba205240f781cb00e201e423e8bcf0279065e00680050542152c45c4193803e00ac20580a3002601642578033094e12442078021032609042b48045169a115c2e8859503e62ee4068813198022aec23e8bcf032e2bac09885f50d0a2cd4539419792b21a0c32d8ae9026317ac11b872f02621d2a0c9c0070e0220a4462889111da1a64007802d0646298c33a819189d217ac099ca191229016600f802b081e102c01080130266016400581bb0192000c12d854b048215a45a6821505f617440a481930052123422682a10d5a11f45e780c903760d94050806f00e204f61438191027a2ec20c8c7c302d3164c3b9413d917a1a0c342863f0cca132c1658a93075e0cd2099c459037200145e8854b04f5016600f802b081e004c02c844d062a07940f9831e80b3007c015840f0042004c02c813d0ba204cc1208b4c827b008400f802b08160164051840f002604cc2a58241008a1b5c22b8259005207cc0198169027a0e520b4c1b1075504f60608955145904ce0038701118a2d0c44888ed001e0c5428d806b1421016600f802b081e102c0098059023f152c02282930dad01665128b6480570084009811f00560a7c02c41118f6a) (ReplayFast.packedGroup 6 0x71c511802101060a0408c81730bba174449f81b3039201e40418a2300420e0c1438047008610740f042878366160c311845b013203340654281836608945a58a7e849f25d416340db836608942da85b710ba21b428780db049e04d4065427d8ee617ac3b7427188e2155212fc8df0f8109162798950847b04241ba842c8473255c3d6422f89fe113c1da422b844a0722114c4310b3508761a482fd1241069e27681a683f7099c2518371064621ec2f541df86f6017c0438a4083b32c842454175865e039c22d847b05fa095401f817509c5074e13b834b065e11ea0e6c3ef07ce1dec001876a835f0e3402f81ef06fa2a0417e83e083530e14501419780720f820c9c23911d506463de87c907661eea0c7c76b03b21c5a0c3c2bb095624fc0c0c1bd0d9905e64b0877882bf0edc29741598e2a23643de4145842e169a09fca1f15c2083209dc76d07d61daa098c15f0b1a1dd43b1851f047902761ab835301fa027208fc0f1164d045e1d78a28821f0dec506885281e3012c07e832d14290276593809d068e002c1ed828281d70e340fd40d98c961f543f183b10f6d0346509879706e61c62062ca27010e16bc4598279069902be07e80728127160412f40738832000c20f406d8016028a035c03300bf02241c68b41016101760d981c914ea02240c0803e80371134253805100350016090858100a212242a184cf13c60012029c44f113211ec09b813516360bcc01f404580062032012c7b9021e1fc2001c02500062384391402580061c8c10e83fb00260a2424c80d1043a000c391801300420fec2ec8a47002a28bc0228025043a000c39180130ffe00841fd80d9051217642e4851b0922129c5e783ad074e0b2c1d78369173219ac342855f0cca1bc453e856b0e7900b603987b2804b1c8c00183fb0bb2172428d821d00260a2401087ff01b21dfc3c4878b09d6014c0128723043a004c010800307f60a242ec85c90a361dfc3ff87890f1613ac02987850b2e0e3c016877d0cb2127c335893880a71e2c24884a7095e24e450c802c808b000c39183fb043a008406c84990f9200ae2c98778804b04fc1d6401789d613c400b8460804719fc5cc40158a961722003c35d130e268a001c21d002a009439180130042000c5c2853f08aa12cc003899715f6008c5c1835507063062011c723000e087400984a7000614fc4cb8021002a2e1425980230542115424480250286045c45382b30b39001e3918015043a004c001853f0b9211545c28289000e00840128a2f15f600ac1d38355008a1654244402b843a1c8c0108025002a004c0018b850a7e001c1448a2f08aa00ac2578489074e01160ac896713a2137a015c21d0e46005400980030a7e17240108b8509661154012802315f6091415080f114c6121c2ca8a49157200cc0578009022e161c60c4003802a1c8c10e80130512001c0108003094e113409f8583074a0eb426b821d0e46004c0038003094e04fc2268015074a0eb40ac8517017606a401f4023843a008416a80128007001c10e872300260054001802300ba14d45e7851b10320084029821d0e46004c00a80030046017429a8007179e206428d806d004200ac035804501660c3430e835301320d740ec87250e221c6c444872080471c8c10e8013004625fc10e87230042001c00180150046173400985c90a6a2f3c28d805f075e077c5e082cb06d2024c33588a301d5017e10e87230042000c00a80230b9a03dc1d3800702b22ce41d682cb009629a400680130b9214d45e7851b004a06bc09d81908047008c0038723043a00840098015018a0ebc1d380b300be1ab423e83bb1761031639185d7002a0874003830715c60514011800300960084009813114d202cc0628043174a06d428d8bcf023e0e842b28949159904c628d84af0bae0a4c22b825f05820b2c1c9836f0d0a1994195813103b21c7c424871a823f1ab40bc40eb872a23441dd8736808b011402f407392961eda011c1450a36001c39185d7179e000c10e8021002a008c029c3af121e0e9c4f180b30596017c02280928047087439185d7000e2f3c0a2851b00da268c00180eb0042004c23f80150056008c0c7804501660eb416583690c9e014c2c986a90db625f43e287bf0f261f2424f807280db08a43ba4045979e047c5e78045129201b4400402b8f6e1ecc3d683e300561e420a2c7230006005402ec04b043a0b7c009400380061c8c10e8021004a0912015c49f13d1008e3c587850f1a22243be40038e4608740108013004a00542e685cf0bae146c2a4832500ba000c00282710055001e10e8723002600542e889190b9a14fc00380f7030e05140114187894e113442d894f074e0cbc43c4023802a1c8c2e885cd000e03dc0c3821d0026246429f851b110a2414010802510ca09f40d783ad075e158428582cb05de08ac2da84e7004606460498599039e124403889a3066a18ec320866111f6131c2f0418f8f7a06262c9876c81271ec43d987ad07c61e4424f81cd14f9001e0c3821d0e46004c00a89190a7e146c2e88885120a00840128003000a09c40498007005712bc0158af8830f087439180150ba2004c48c84850b3105560638a68828b03ec07b830d0c3901ae3c187890f161e14035877c82631dcc3b78a7d0ee901b63d1806b0fdd01760018006808b2884114400f8f56))) (q (ReplayFast.packedGroup 6 0x6a400984a7000a160a00dc50306d622641d583a710162c4c26783f70476006c00983871831006e00681410035011602280211132030428183cb07560b9406bc473112d022e222844b080a022a056c085079e0d1a051c087071a00cc02f88e9015a03bc0758177014614ec0db827f144e035c0e5417782ee237a075c0ad071a23a407780eb06fa028a0c2c9ff0d82145426e417b8b6e0f7432e417787062a040ef843d11d105ce404858d0ee9053e1d882670946053a0b3c087147904663b681cd0ed103560da82de803b1b3400e80d38bba215200ec6cd003a004c00f80d3094e06f2069c003003a1b340e080d317be304408c80d5142d046645186590cd621f4274811902631f943a289950f49035606a81198b1a1dbc3b387750eda0f243b240d3803a1ab400940b38b1a1d9202bc7b9100620243f287270f4a1fc40fd8744806b0a7436b401d803a0f34514801f800624fa00ec01d0c1a0f340018343171227cc4908595071200d400f87ca806b00741a189f307120f345c481c113fe278c1d28397079a00741a189f3071227fc1d2860d0bba24844f1807307ca2e241c68595016609840e0805508da2a242dc8215124e2e040948abb00062ebc098868f0c3224dc01a878b047e1dd201ac6910cb613a4233401f879a09dc13f844d13320e742c18121017e00d200ec01f134e070400e801f116900760b985dd003e0f340e0800301a60dec1c6805705f60e8c4f085e712e6107c5868177003a24a408c8039041e20840b34177879a00240c64119803a24a4496405782e6034c1c4859506f6015c2ee83cd0382000c5c480c10192031c08c89ff074a179c039818506260d8414f86d71301034e1e683451712030408c801f00ae147c0bb872901a61d520bbc9c10a3e286c340405782e6177400f83cd00061d843f28057068a2e2406080c902321fc43a2810514361e94293826f0ff60a7c4c04057800605cc2ee83cd066207041bd838d0b2a22942c787fb053e015a08cc27f10da2e4a02bc18d1302115c2c1811904a62f7402b89e302f504664c0845700060bec0bb82590231063600180c9037620c44b985e7083e2c341934173800605cc01081ad0b6e0e345a4818d034100562e68885002a090c11d4105894a06ac274810511ed051e108825b02cd01f60cc814680eb284c03a833300fa1c6a17fc41308490bd64728a5285df201c39287e3044a1e8a174c2e90fb906e62a281b885831d6c160875485d30ba43d842e38e3a1f443fa87af0fb61e6c17183b10c7a0892174c71f0fa62dd43ac42e38e3a1f443ed8b750ead0b7e0db8b7303b1070616f81c1117612ac5ca42df8d9a22ec25585db11be1f2a04ec35306ae027407e8b2706910b56399858f0e7501be0378980858f172c07f85c8858b06ac2ac874b094a0c52069ca1b01a50b063a585eb0e9905b6224803b01c205b215dc73d09de1ce203ec07d0e2507660ec8486856f17dc112422f948a19bc1494175845e05d2159c5d1139109c6138889885630a745c1424f849e0d4a155c5dd0b31036e0da81b71301014e06d84ff13ae217434d80e700a508d62028234852712942fd417f87222ad20bac44f09fe21742d980e7007e05fc0ba89ec845f14142d9883f05fa08ba11ac40704750146028848b13321e0411a428f94121682146c38106a90a1e0d982108503137c27282f505cd093617e8348815b0e3404380ac8457221c115823d8486090411d422b910e17345a6841504750896191823c83cb0e140f2834713b601fe03f898084030ecc504895083cb2c7c5b0408981120f641a3419b8e4e147c38f41938476050c371417b80aa07920bbc4871222066a0b8c76b07621db2091c0ff123502ee05d83aa823315c40b883aa820f1054209823a81970c8c1d989e8811b08ec2028ade80d30e142cd406390c61eca02ecbbb0b960c5c2e6404785fe0d12021c225036601744868119008e01a423f805d0ba2010c0d9822504020234031825b0b0624fc126804b12be041c1aa8381153d01f6133871080d3007c02385db0ba2177402181b3044a160c0348123089a225c38e87fb0f5e1f6c3e881f702120dc41d883eb0852193c326861f10be0e6c2df80b3032501a60bd81b300ba160c00f8009008e17442ee8043044a01a41008071011a01f41088177019607c422a8ab10e3a1fec3d787db0fa20ebc084837107d628ea0bbc03d02ee0f7c5584201836608aa034c11900ba007c02385d10bba06cc11288e306f60924312824d042201340348a9882f7011c2e8893e824701740d982251219007e02e800b0012011c2e8801f02e620c454985e50c4226ea08cc05d0366089442380650391017602181b3044a017408c81c7039202340914119836608940e481191562143c27f822500ba010c046817b0195017608c8ab1044a0804286805c840308040d98225059108060238119156217442ee81b3044a29fc10880f7039201744df82f505fe0e9451485e7049907861a2834705fe153a08cc0470ba2010c0d9822502e6299c08c82010b6104665328aa4808f08942db8119008e000c0b9c3cd003d046611285b50b6e0c040d9800914ca197401f870b00ca1c32023c2250b6a16dc18081b314ce05dc532803e808706cc1128a23038e0724010808300f20a040b9803f008616d418085b6808706cc11281c900f2) (q (ReplayFast.packedGroup 6 0xbe0078011005e174402ec8df0d9900be257805d005e304202ec06d0f2500be00880830a36003c2e882c7123201cc02e800f0022020c25384af005e062403587730e561dbc082874680d7003c00884a7095e164c017405d80860172017c033010600743c987c30e661eec3df87bd0ed213a40a787a7005e077438a402f81061ef43df87330a7604143a740119012069c2578745002224fc0128b9c8023200c40481a7094e075427484af0f4a1d14007801d0fae124415c814f0f7224fc3d284e90e8a0044082876080230dec3d283230e8a00cc0bb8727013a00bc1ba828b055e18bc3368130801f003c0da80110a3e3042008c06b094e003c00181d5179e14440dd84911002200c00887dd031a0c2c058871f004a162c3e140b18042240c3ce82670006200c39e802f06e6162c3e183f7022a0a2c15681990c590046007800300d6129c0ea880103761e742888011179e108405883af0aea0d141c68aba81631ff400188030b421a1c32a80b1033616f44db40b18ffa04ac3d881ef134d003e608806b094e003c0418491037602c428f8c0c8163020c0ea8bcf0ffa200439e81e30eb202c40ce85a302fa240c10a81b3144e07ac0cd40b18d06196c230808310061e7413387b10b1602243e1400f80d6129c5e781bb0922003c3fe88010fd21e7439e87d30fba02c4122400f80d6129c5e781bb09223044007882b019e1d0c39a872912a21a1447d81d10181033e06780eb11de0ecc3e781050ea1033e0d580cf01d71fbc3d181050ebd033e477809f813e23ca007c06b094e06ec0198491019e1f8c39b87d908761c6402f80d9001e08da067c033019e1d0c39a872f0e720ecc09582450e621a1c02f8655044a1c22067cbcf0066033c3ea87ef0f46053c3db805f1761033e06781eb0e361c5c3888245064618240a040cf8066017c568868511f60a6a02fc38d00be059a035c1bb092207dc0db8c11039a073c01981a70006020c369832303a61fcc39d87d109d6148429183b303560adc07580cf00d61c720e9c51d17bd01ae1c6806b02cd069e29387fa819f1f441d984eb0f5e2b441b686830d0a1a1c33b863f11f619541328a51034e235c21683ed019e1ad20e7c1bb097507363cd851d0f3906ee6088bdf095e076a0dbc7f9100e147440041b5800630320d4c9170ff10526253899081ab276422a858301b60354172829d0292024a09bc1a9026e21cc1a481c904ee036a0d4c1cb0352073a0d6c473077d06a62c081d301b505fe2e485cb0482041a044c9d906fe02242cd40ef964e25bc141834881130dfc0128089022a0d5c2018431164e0dda044c37f0b3a0dfc0128089086a0d241bf8b29009603bc15884ba81130094502825307aa0bdc06d808907fe03bc2c1408986fe022442988cd147d00961bf89d90b3606f40128a8106fa021c21e843107aa1cb45028a14804b020c012817f178d057e0418bc6804b27640de849106fe166c2ee80830352008454181ad036e06d43dc802502be1f5a0dbc4ad101d06d654189d90352304433c8bcb004206d41db858d0ed506d627985a10d06196c2c6876504fa06b622a81f28353020c60681bd06fe166c2ee8903092230442c6876f0eca1de43b3819d09e6099c2f941a181c6083a047c529011d06762798aa282a305442cd41998cfe2a8a0bac3b710e1014e029817480a3269402841178cb219fc23085a104c2045a0cac2fd151102a62eb828505fe02a20c6c011078505e6441848c81eb1034204823a8017167c07a800b0e8503d615d800b83ae05e2004c00b01ea0022005c98501ea002a0bec7b116161f4a0b6c44d1135054e37080808283129448a412f81b6160a086c10f069101a62ee806881f319c44fe40ef89062a7a06fc5d10b9503360f582250e6d032607c83c4800f001c1b140c3811a05f2040c081130102f605e8980811b030c4c0407b80f6260203cc07913010196064898080c701944c0400b80160332004c009019900b63d7877f00c600b2033c3b104ad01663ea87e307ce1f22022c3e70646291421583b30119006e5e384ff000a011400d806709f2139c02c80d9131a20ac60884b50922037a075c4b50eae26ac097860904f5037e06f868511f6296406040d1942603443d5405980b2167206fc12f12a21d42060c72b132a1d9205fc97706a5016602c83830d9902a608389d30475016602c801b008a019c00284ff09f2139c52c80a880b30e4c02c40a99822046c41580d90ef202a44a8868511f60b540f182c4816306ac04f40a98e6a1d443ca81ab025e027e30488be811b1f8c084872480371a9c44c806718320e340428033016222640338c19071a0214070801a81172a1404f406d8b261d9202cc0671831011602c80450bb2001444c850109f2113c02e86cd021a0e444e4803302da022c2008235080e171c072819509ca02a403682e68107215c36640678d9a27c40198b951132020c1c181bd0162037c13840598bb201141218241011901162ec85cd0b96151c11a401b869a11bc2ce400580062f1c39184a7000613fc27c84c10e46140c1b58045113213fc22780050012002c05f83a7101607941fb83fd0026129c47c819d0b0629840338439046203a2002c50306d6113c002898115420b940a981e50026129c0148058800b1404002801b036a04d453840058a060dac280844f0a9e) (ReplayFast.packedGroup 6 0x3e45fc81488223037408940d39472034c36640978366114c09a8bd1031a117c2e7407d85ce1382006c003106606cc0888097001a11740b18513109a0a0426f807d05ae141c5de8126812f025c22d81f282bb175c43540f181e2033422d845d00f503c60ae818501e206e20aec08300060574514803d05e6067c26e86b70a8a041c11d809910a5012602485ce831f11440f940f9800a03e20a1c44f094e14fc1e8899711fe213c58a84dd0e92050a0c6c44f003611da08cc18d181a04641f78c0e831b0464001898307ce303a08cc82d023105ae14c894482a3177c0a8410f9452043c490415d86f628a436183e0823f146c2e4404d812611ca024c04d009201ca087c11f021d03c6078810e80d70e3403540c5871207045a9810501890556209861a823b00f40cb408181020d1a07ac0f509421ae207ac73f092e1fd2063c61302c9030e227867108f5009e04280e8803f01240638027001a030c00f81b3064e03fc1d6825d0b05007e02480c7018625ec00f80f5061a2852061c027023a0b9422d89e30796056c60581830d3d02ee00585a0804f1c8c0638027097e000c239818d143d009e013847301fe03f40b580bb13c5009e23980c70096055407f8213004e030a05dc0c7041a287c16e815d017600fa0c6c249127d062603283aa82fb0b2426f417b8b16091a099c0a30d9904562c4873a811f04cc08a808e82f304cc08a81a4829b04cc08a814c82ef04cc4b84001826600020b6c1330bd105a609981150c15010608a81330081059e08a85f0806f045401b4165822a18020abc1150bf9053e4e7872880b715f453c805a828b13941878280815700241ab409780f2025c055410581b60e2c082414181b604160438104826f0ffc201823a82671b240eb86ce82632c5435d412b82561de2097c47904a620e2095cacb0edd045637d86f4821309bc1a2410584de0d22077c31f0d4903ae55782a081c70e3460c40d9863a0fa4213409f86f20df44fb83490d862bdc040803f0522027a068c25104d5033e0678b4502f5033e0f385b28177039c07180bb05ca01ba060c07b069100c601885e300ba24fa018c133084224d41548c0d002621040688ba7006216243ae873b0fce06ac25084f316c6033a018c8410a3e06a42958525171a1cec3e887e7094213cc067828f0d0a23ec48a82eb006218e45458633018103466088935108230340098421055228e44e18b8d0e761f4438386e50fce12841fa83f309e6033c34288fb11a2245429680410c7200c41348236819f16242798b8d0b41030613182d2813b027412240b188e6160a04fc2f90585027613a868280eb09dc06b406d868e0d1404281f1049501ae043813680cf115410c405986f628541ab80fd01dd014e03d8346808b204c029402f86b21f6a00bc6ad01450046008808300d5003e0088083005e203c00782aa80231b3400886ad002d00ae3c987c90f4e22243df4017801e3044008805700d62af4001802b0f861e4c3de87c9032213ac19180170e2a089402c8652802f005c3de402b801e3044008805700d62af4001802b008a1f8c00bc26d002d0116417806d182200440358003001e015c55e802b008a0ecc522864f0b2619fc56e8950808b019c00b402b80d6003c55e802b00d6000c0c7800f182201ac55e806d008a14241d988f302d1011600186870caa063c28483670089019e3e984eb0f9a1e5419180a30e6a1d440a086090161016647d81410e65005e06c89a3002e01643d887d310021f0c4448a45013a1fa202cc0d900b21cc439987350e862a5c4728a4480b30c8c0d584a500ce1f243ea8059148a193c329861f11f60e64262814080cf13ac04f40178f3a1b5437f87910f261cbc3ca87a30a46148433b83e709d62a5c14786830cfa1a1c16782cd0cb618fc3028655066a0e6c2e0892f00ce01842ad8041002e070a035c02f1819015e008802f001e146c0de805700d62eba02bc00f037a2ec4008800f0a3600d402b899b156a0dfc2f181ad120621a400180d9037a0a5c6088b990d0e195403a84eb0d0a23ec06083d70e321c24191814080eb1e743ee82250e3d015e0078869037a16642ce837f0702015c00185d101b22f3c03a865f0bea195434280ea80eb003c008886901a206f42cc859d06fe0e0402b80030ba22f3c06c8105182201d4067835d07a604243d887e90f3a04ac400410981b2160408487b70e261eb43c8849f0bfe193c1124109820a11642c0833500e21aca067cbcf019e0b041744075979e036408281bf019e01d202bc00f0b3a0e0402b40d1801e16741c18c190022003c28d8035025d015e1c1837f001e21a4017805680eb0f4c03a80d0820b218431f864f0d0603ae2d082ee81a303443db8713056a04244e240cf81b2197c2fa86430d0a16843ea87e30ebe1c945ba87b6819b0dec49081950691030625884eb028a1a1c32a80cd07ad01ae03585d11232037c163888706a205e2035c5d10b2d0046608802f001e069c0088abd036d004600887f3019e30443f984eb005e069c00187d101060304369800f037a09b42ce87c115a20e4c1f3868702ae01aa067cc110a3a2e8a060c6d311560ecc28e87d0816323f40b288aa813b05b4327400f801e00be2dd858d02e6147c3b9400f805e2e54007801183a63042007c02f001e00442e8873b11be2e82035c1cd0f3d)))) (q (q (ReplayFast.packedGroup 6 0x1fdc3a3400f8ece00043bc85d1178e1d9c00087790ba21dec00681c10eea034c3b686ad0eca0c8c1b6800f02e204ec213863d024d003e3b380010ef2174400e80d5127d00363b380010ef2003c2e8877b178e129c0de800c801f166c4cd83831559001600287af00021fe42e88b52800f151c08340058fea020c3ed80030fa200143d7800107621fe42e88045001e175438e82b30e761e6c117825e800b2e8c0358aa680030014003800101063034366802502f600362c58768800f0544000400580020e3c2bc859f0662000404180308003000400a8c108003008c0028019001a00041f2801513b2001c198801b0976060200dc01b089e281c059858301b600a41ad83530706165419481230b9900a65438253018500665ef8015002200344178007000a000c4c184eb152e1a1447d89250b221e6c08d80ca801b24d441783bb001a1694341863f13b2008c1c0800107ca1e3c00a800700320cd4038867907761694341865b09e603d40e5812908c500661dd85a50d0a23ec211867909e603d448a8922801b276400083e500460e043c7882f000a000c4c18015000e167c10a821712062c9400c8029048a13cc07a86830d0a18fc47d802b06e2108c505800d115900ae1dd84948053001400389d9002a008c00083e5042e240c1c0878f042a2c9433c8019870227c40c784b515ee093c14a823b012e0b4414640018d9a2764000882f0046005400380050006260c2cf801900520914279868511f600344a08922801b0e0c28d800d00ad00a633c801993b2008c0de8383000206cc002882f0006260c4f88a01031e00cc01d8a3d00f204d40e38215029226742c88764800320bc01189d9037e001400189830776240c014836d06e2000427984f709ea1f1c0de81750d0619f432d863f0c0a00ac1cc839b016a02e40b381650c2a18a403b80d106710006014882f06e21f1c00280031306240c41783bb06622b4433e8605073602dc05c80b50d0a23ec341863f0cb60804014837106da008c4ec81bf037a12440158035006e006400081790ac500de1dd803505da0c8419c89e90ac601dc0c5861302d100d6181830513d100ae35886a28033276401181bd09220014001882f06622b4434286650d0618fc0df8007077600ac19c80770c1e1854308804102ce068c10d8943006a023c3cd4001805220bc002800313060804181832112060eec1988ad10cfa18141cd80b7017202d4341865b06e20064000815702ee18cc545825105a6148c0a64001800a000c417833115a21a0c32d80190c7e008c00a89d9037e0eec10d80370c1e01dc19c825108c605bc09689430002015c31b84c305a500de00c8a8b08c60944096816c8053240c4178023002a27640df80050006260c1dd83310d9a02940de80290922235c21380d9064200dc56882010d061a1433e865b0c7e1994302833b066a0ccc1cd80b504a202e405b80770056183c30a816d02ce04b42314037905e0eec213832111ae276400281bf0006260c27984f7006a1a8c0ba8061125e031a01ac9f10cf100ae128826b0c4e18ac3198041006e0b4c291814b09ee1322014c6510c9e18fc33f861f066616845cc890b0732098427382cb0185005600a8023800e2e5200ac0050bae0172003c6cd0d5a001c002801502ba304200ac82f0ab2001c002800313060eec01184a7002a14fc22a8b8501f20f9434186870c7e195409388d71211008e00280070006008c29f8455170a121c2448055005600d40838029028900ae02480ea8047001c01181bd000a0cc4024802b089a265c47f8ab7025d008e002882f0ab2001c1dd83310a92152c11d8073020603b40de8119134600ac4738429089a0854327805111d6008a039c1bd000a152c2a48033105e15641dd83310b3e04644d1802b089a01440fa81d905161e04097813d0b0616840e28683014e303c3228090805720bc1dd802a800f1ab4003402b8662268c2cf802a800f03fc00280070bae30442e285c3105e0eec08f80110242122422688a301761824039412196fe04845d2411f88aa0f442448b7f15722e9207fc005000e175c60885c30006260c41783bb094e005422a80f90d0618fc09381d707ae24ac39c40f98776294c2d0890b01f2085427381b302f901ce16c84f30f320a4c39c4015894e004405d860900e5001e4178005138e001c1448c11023e00541dd81430d0a1a1c47d8655122601cc2cb838307ae046446b40738922129c0b1400791ea20bc60889c7000a0eec198859f00e608ac4cd8007005704ac2c9802a80e703fc5dd88df00e5058e00582d88287000c5cc8143121505261dd82f511ad03e64a885a511fa0f1c57540b3889e006c344818c80c31a0c33e86870c7e181432a83350736236c497806100ed00164178c0d06620eec07c80b30292260c002858d0eca058c0b9801115ba0c8c4f484a50e55058e19881491306061c009400580261134010800482932f1c41780f902c602cc22684a7105e30341f580f9077616343b2836d0666098423a84e712a21a1c32a814882c730341f583bb10c2193c2c6888f0eca052646b8148824f1d94495876e816703e41eb8679105e0eec07c80b31306049c341863f125502ce60683bb0d0202cc495863f0d062f1c60682450b1a05260c38774824f0cc40098021030e242a07ccbc7095e237449f4005800a) (q (ReplayFast.packedGroup 6 0x26418b841c801f001c4f380090056003c01f8037002a006400ec47309b202c200cc007001e00fc01b837b0dba116c13982db036601340b586b715560a4411d809910a603cc5ae401580c61b7422d82db13c9003e00389e706f600ac0ad800f068a248401a858108e60954605400f80560dec003800f044e056c01e8015143e16042398c0b104609641f0822906a50056015837b000e003c11089e7001207fc36e8067011a06e4299400f82b6082c107858108e6302c41182590155001e1bd80090056133401184d1099e12742c181f30162083c007803f03e213ec44c8007002a01341a48291053a27840788532802b0dec137825301120d4c1cf811c800f0dec1a2826f04a602241a980071825003e01c804f03c1002601585130012056c0b0801f130600542c081b308e6003c1bd801909ce008c01f86c304de09dc129835706a6016407e808513ea16c409b8261147200740c98683131e026c5b540238602011a00cc4dd10220b6c361803e801f002400a8473036616040ad800f09ba204416d803f01c61b0a007c009002a08240fe84730b0200ac289801f02c2003c11d802504a6008c03480df003207c420b834b00620374045810080470054239802504a600240b0800f047608240d985810056144c00f815b00460d2c1a2838507120e34153808b15560444080803b082e05742e580270a31008e00a8473004a094c0048161001e08ec10481b30b0200ac289801f02b62c7c1808023007e0e241c680e1054e022c080841702ba172c0cf80278b2a03ba012c00902c2003c11d84d509ce005410481fd08e606cc2c0802b0a26007c0ad8993012609bc139803f004a28e40c2802701ca2c7c19e80e11716022c2cd81010bae105a013c0410216009a020c983011601042cd8649068e175c06e8417020101061ae8385068204640748103003a1a1c32a888110550096015802480630e34036400f8056003400783130b9e1634606400f8012135400a8473036616040158513003e264c049826f04e600c42cf8185001e01042eb85ca808330344c184e7082e0c6400e831b0ade15b434385970caa0d7455f882a806328e406981c101be105c5fe402581be24fa011c3450d8a0c0417984dc802b00ac289800902b61b742c1889700620834011804101020d1400a8a8903d200ac289858308aa008c36e80250012056c0208015021e0a941a386e700fe225c1a28a8905ee00c426d801f02c201a406f841702260c64080823a8083160c22a837b1729008e0158031041a085428986dd001205840ad83af01ce16c458f803f14720bf4020823b009201bc01b8349012a02bc08c835d0b9e303401185a480930024015815b0b6200c436e8048808300ac289800902b616c4018820d01ce00fc36e804b008201260a9813e808301040374031801200ac289858308aa1b740ad80bd00c600fc01b8b94803f05840ad801f0d560f2c11d830f12e6062410486dc801300ac2898009006216044cf847280631b740328212801300ac2898031001200d636e8063042500260048031005616040d9847309ca09541a2838d155627840d04009806200ac0278049007e00d40c181f109f62264105820f07c216040d9800913c2020c098889f00a500d6289889309be088c5a4858108b6018c09f4031806a00c4024c30105e61382018c02b006a013c0184035868e0d2c1c48075036100c601f803101622ccc18886c106960d241c283e0806300ac01f82330b021154227860700920f840418532805700ac102820701ee1b744f3806500c602f444b8035009200c402a81f107b617b403e40318056081c4f382050dba018c44b80f7006a012405e8065006217b404183e105ae2cf42704049868e0d2c1c481b0806300ac102858308aa08f45e3402b93ce00ac02886dd08b6080c018837b049200d4272825504b20b845148a15047a08a420e403180a21b74101845b0062139402480348063014401882e1047a014e60689cf0b161d3a028c0310056260c23980d70162115402884db0422016c51c805303d2020c12182e7061e222c02b405b819e16bc02e40518162115406b8473006200ac4c180530106090c120823b00aa28e402885d700af015c1d783b3004a1e8202bc05700f61b3202bca3900de015c60880a1071a030413089cf0eae08b43aa405782aa0332028c05300aa28e412182410476014405880d708e600c4006817f0b920c2402b821102b6134c02e83af00c201bc050838d0182165c130805b09223044545896880c30cfc2cd405d804a306202bc05300aa090c0288473006207e4270881f065e01fc01280a100dd01562e880ce80a702c422a8bc680a300d41248049848624fa020c03701420e341268024806f0dec10e403183661b744f381f302a601bc07d8031006a00dc0fc81c8806f0a1c2708b3d044500d60dc8a4e8063136c143822305e60bc41a5402b800600a6606858d001900961c6805280471a1c32a858b02b100764a885a3043e1d4a00dc37913d5006606785ad1126056c2d8401582120d141a3827900fe00fa007c3850c9100363668acd001e00341c6808703de01ac3b5876f002e028c3b884b7028203143ba81cb0ef204e40948083013a1db2007c26d001b00343b7800f0b360e4c1c187650ece00043bc81c10eea034c3b683230ed2209c4c1801d139e) (ReplayFast.packedGroup 4 0x362c9800c8017001c4174009838228e40008015038200cc00389d9035e1b32003c019000e008c099814e800f020c60686af00460452001c017172a000c00b80a9178d000e007801f0012005c0068007000616443f34007802e00ba001c007002e002400d80f50016045c33580250006260c2cf801f06f6004400689510d06196c230826114520d2408e89cf004e055411e846b000606cc2c1809f024a0082013c0f5001617842c88a5a803f005c0af40198032034a00dc017001a006c00f8a388037006c4698025802e2f1a00dc37f07020e0c00d4021842603244df401f800216443d7401b8042005c006801b00861644171401b9472000423e4009801e002400b80010f5e16440064009803601ac004401b86f6006c13b83490d8611440f98aaa8037208400d847306f6001c00f86e7068e009401c80e7028d009600f86e7006e00fc15e89d8803f0dec00b885306ae0c4c35382a280370dec00b882100c6261400d810c802f003452c801f002e1b32007c00f1471008e0eb800c800f001c00fc00f003b28e400cc001002b2f24006400f80862762003c00f0162001c22a8b94801f1b740d9800994b20032003c0090056279c003800f002a02f400e401586f61b0c01c803b08b609bc13b825504a6016435b835706a602b40428b5f017e))) (q (ReplayFast.packedGroup 3 0x5451c4003801a004c4c186cd000a0e4c2ce849113e22d4c00380111822002c0018903005a1eb411c87310ba230341f5868a800b003409986cd000a06f42cc8bf3000228e42e887ca800b04cc003800d000612440028a39000200b2002c00d02661b34002800f11be17445e340058d9a00340028bc6801f163c43b40078d9a001c007801700be26242e880330033021c1c6826d000e017c0018105057e289c0e58b3b0699005e007801d0ba2011400681c116a5003e606888f001b003400786cd11be00562e88028801b00340118732801f003c0198a390002001c366805f1795003e25788dd1472000400686af0f4d) (q (ReplayFast.packedGroup 1 0xe3bb800193b2003436680030382180c51c813300021ebc2c780090f4d000e366800d000a27c400180c50031000e366800d000a27c45a980030002) (ReplayFast.packedGroup 0 0x3da000c0eb80010e81))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1876667 : (runProg 6 (evenMask 217) (s1876667,get4 s1876667 0) p1876667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h28 h32 h58 h59 h64 h84 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1876667 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1462,Z2414,Z3375⟩,⟨Z457,Z1741,Z2621,Z3875⟩,⟨Z735,(R u70 Z1951 70),Z2785,Z3995⟩,⟨(R u70 Z1102 70),Z2257,(R u121 Z2943 121),Z4080⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1512,Z2435,Z3596⟩,⟨(R Z525 u91 91),Z1794,Z2660,Z3912⟩,⟨(R u65 Z832 65),Z2025,Z2809,Z4028⟩,⟨Z1163,Z2311,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4110⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1575,Z2482,Z3712⟩,⟨Z616,Z1846,(R Z2699 u84 84),Z3938⟩,⟨Z937,Z2158,Z2844,(R Z4045 u84 84)⟩,⟨Z1300,Z2351,Z3245,Z4126⟩⟩,⟨⟨(R u1 Z373 1),Z1693,(R (R Z2562 u49 49) u58 58),Z3801⟩,⟨(R u70 Z674 70),Z1890,(R Z2750 u125 125),Z3964⟩,⟨Z1045,Z2225,(R Z2884 u64 64),Z4062⟩,⟨(R u28 Z1385 28),Z2379,(R Z3313 u96 96),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4164,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1471,Z2419,Z3384⟩,⟨Z466,Z1745,(R Z2642 u123 123),Z3879⟩,⟨(R u32 Z758 32),(R u71 Z1993 71),Z2793,(R Z4015 u84 84)⟩,⟨(R u7 Z1113 7),Z2263,(R u59 (R u57 Z3010 57) 59),Z4085⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1517,(R Z2458 u64 64),Z3635⟩,⟨Z575,Z1799,Z2676,Z3919⟩,⟨Z845,Z2059,Z2813,(R Z4032 u84 84)⟩,⟨(R u32 Z1178 32),(R Z2326 u125 125),(R (R Z3183 u58 58) u61 61),Z4114⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1583 u91 91) u96 96),Z2486,Z3735⟩,⟨Z625,Z1850,(R (R Z2722 u49 49) u61 61),(R Z3945 u84 84)⟩,⟨Z1004,(R (R Z2167 u105 105) u122 122),Z2849,Z4049⟩,⟨(R (R Z1318 u92 92) u122 122),Z2359,(R (R Z3258 u123 123) u125 125),Z4130⟩⟩,⟨⟨(R u65 Z405 65),Z1710,(R Z2567 u58 58),Z3826⟩,⟨Z682,(R Z1901 u69 69),Z2754,Z3970⟩,⟨(R Z1056 u69 69),Z2229,Z2892,(R Z4067 u91 91)⟩,⟨(R u28 Z1389 28),Z2384,Z3317,Z4148⟩⟩⟩,⟨⟨⟨Z35,(R Z1479 u125 125),Z2424,Z3413⟩,⟨Z474,Z1774,Z2647,Z3883⟩,⟨(R Z789 u96 96),(R u71 Z2000 71),Z2800,Z4020⟩,⟨(R u71 Z1146 71),Z2268,(R u59 (R u57 Z3014 57) 59),Z4102⟩⟩,⟨⟨Z162,(R Z1529 u96 96),Z2464,Z3658⟩,⟨(R Z579 u92 92),Z1825,Z2684,Z3925⟩,⟨Z860,Z2117,Z2833,(R Z4037 u84 84)⟩,⟨(R (R Z1215 u84 84) u96 96),Z2330,Z3204,Z4118⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u1 Z1647 1),(R u121 Z2522 121),Z3760⟩,⟨(R u6 Z653 6),(R Z1874 u5 5),Z2730,(R Z3950 u91 91)⟩,⟨(R Z1025 u5 5),Z2201,Z2855,Z4054⟩,⟨(R u32 (R u28 Z1376 28) 32),Z2363,Z3291,Z4134⟩⟩,⟨⟨Z421,Z1722,Z2580,Z3830⟩,⟨(R u71 Z720 71),(R u70 Z1938 70),Z2759,Z3978⟩,⟨(R u6 Z1071 6),Z2236,Z2902,(R Z4071 u91 91)⟩,⟨(R u28 Z1395 28),Z2389,Z3321,Z4152⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1488,Z2430,Z3456⟩,⟨Z507,Z1783,Z2653,Z3904⟩,⟨(R u65 Z824 65),Z2005,Z2805,Z4024⟩,⟨(R u71 Z1153 71),(R (R Z2297 u41 41) u61 61),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4106⟩⟩,⟨⟨(R u70 Z277 70),Z1534,Z2471,Z3689⟩,⟨Z599,Z1833,(R Z2695 u84 84),Z3930⟩,⟨(R Z892 u84 84),(R (R Z2142 u41 41) u58 58),Z2839,(R Z4041 u84 84)⟩,⟨(R u121 Z1260 121),Z2340,(R (R Z3209 u122 122) u125 125),Z4122⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u65 Z1679 65),(R u121 Z2529 121),Z3776⟩,⟨(R u70 Z667 70),Z1883,Z2739,Z3958⟩,⟨Z1037,(R Z2221 u123 123),Z2859,Z4058⟩,⟨(R u32 (R u28 Z1381 28) 32),Z2368,Z3296,Z4140⟩⟩,⟨⟨Z450,Z1730,(R Z2591 u122 122),Z3866⟩,⟨(R u71 Z727 71),(R u70 Z1946 70),Z2780,Z3984⟩,⟨(R u70 Z1095 70),Z2251,Z2907,(R Z4075 u91 91)⟩,⟨Z1456,Z2410,Z3341,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1465,Z2415,Z3376⟩,⟨Z459,Z1742,Z2623,Z3876⟩,⟨Z739,(R u7 Z1962 7),Z2786,Z3999⟩,⟨(R u70 Z1103 70),Z2259,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4082⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1513,Z2440,Z3613⟩,⟨(R Z526 u91 91),Z1795,Z2663,Z3915⟩,⟨(R u65 Z834 65),Z2028,Z2810,Z4029⟩,⟨Z1167,Z2317,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4111⟩⟩,⟨⟨(R u71 Z308 71),Z1576,Z2483,Z3713⟩,⟨Z618,Z1847,Z2700,Z3941⟩,⟨(R (R Z945 u84 84) u91 91),Z2161,Z2845,(R Z4046 u84 84)⟩,⟨Z1301,Z2356,Z3246,Z4127⟩⟩,⟨⟨(R u65 Z396 65),Z1701,(R (R Z2563 u49 49) u58 58),Z3803⟩,⟨(R u70 Z676 70),Z1892,(R Z2751 u125 125),Z3966⟩,⟨Z1048,Z2226,(R Z2885 u64 64),(R Z4063 u91 91)⟩,⟨(R u32 (R u28 Z1386 28) 32),Z2381,(R Z3314 u96 96),Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1476 u125 125),Z2420,Z3385⟩,⟨Z468,Z1746,(R Z2644 u123 123),Z3880⟩,⟨Z766,(R u71 Z1994 71),Z2794,Z4016⟩,⟨(R u7 Z1120 7),Z2264,(R u59 (R u57 Z3011 57) 59),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1525,(R Z2460 u64 64),Z3641⟩,⟨(R Z576 u92 92),Z1820,Z2678,Z3920⟩,⟨Z849,Z2060,Z2814,(R (R Z4033 u84 84) u91 91)⟩,⟨(R u32 Z1181 32),(R (R Z2327 u105 105) u125 125),(R (R Z3184 u58 58) u64 64),Z4115⟩⟩,⟨⟨(R u71 Z312 71),(R Z1584 u96 96),Z2487,Z3746⟩,⟨(R Z627 u69 69),Z1852,(R (R Z2725 u49 49) u61 61),(R Z3946 u84 84)⟩,⟨Z1008,(R (R Z2168 u105 105) u122 122),Z2850,Z4051⟩,⟨(R (R Z1319 u92 92) u122 122),Z2360,(R (R Z3259 u123 123) u125 125),Z4131⟩⟩,⟨⟨(R u65 Z408 65),Z1716,Z2570,Z3827⟩,⟨Z686,(R u6 Z1909 6),Z2755,Z3972⟩,⟨(R u6 Z1060 6),Z2230,Z2896,(R Z4068 u91 91)⟩,⟨(R u32 (R u28 Z1392 28) 32),Z2385,Z3318,Z4149⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1480 u125 125),Z2425,Z3415⟩,⟨Z495,Z1775,Z2648,Z3896⟩,⟨(R Z791 u96 96),(R u71 Z2002 71),Z2801,Z4021⟩,⟨(R u71 Z1148 71),Z2269,(R u59 (R u57 Z3015 57) 59),Z4103⟩⟩,⟨⟨(R Z188 u84 84),(R Z1530 u96 96),Z2466,Z3661⟩,⟨Z580,Z1827,Z2685,Z3926⟩,⟨Z876,(R (R Z2138 u41 41) u58 58),Z2834,(R Z4038 u84 84)⟩,⟨(R u121 Z1249 121),Z2332,(R (R Z3205 u122 122) u125 125),Z4119⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u65 Z1670 65),(R u121 Z2523 121),Z3761⟩,⟨Z656,(R Z1875 u5 5),Z2733,Z3952⟩,⟨Z1032,(R (R Z2217 u105 105) u123 123),Z2856,Z4055⟩,⟨(R u28 Z1377 28),Z2365,Z3292,Z4135⟩⟩,⟨⟨Z428,Z1724,Z2583,Z3831⟩,⟨(R u71 Z721 71),(R u70 Z1940 70),Z2764,Z3980⟩,⟨(R u70 Z1089 70),Z2238,Z2903,(R Z4072 u91 91)⟩,⟨(R (R Z1450 u25 25) u61 61),Z2396,Z3333,Z4153⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1490,Z2431,Z3519⟩,⟨Z513,Z1784,Z2654,(R Z3906 u84 84)⟩,⟨(R u65 Z826 65),Z2011,Z2806,Z4025⟩,⟨(R u71 Z1155 71),(R (R Z2299 u41 41) u61 61),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4107⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1535 32),Z2473,Z3707⟩,⟨Z610,Z1837,(R Z2696 u84 84),Z3932⟩,⟨(R Z894 u84 84),(R Z2143 u58 58),Z2840,(R Z4042 u84 84)⟩,⟨(R u121 Z1261 121),Z2341,Z3211,Z4123⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u65 Z1682 65),(R u121 Z2531 121),Z3778⟩,⟨(R u70 Z668 70),Z1884,Z2745,Z3959⟩,⟨Z1039,(R (R Z2222 u105 105) u123 123),Z2865,Z4059⟩,⟨(R u32 (R u28 Z1382 28) 32),Z2372,Z3301,Z4141⟩⟩,⟨⟨Z451,Z1731,(R Z2592 u122 122),Z3868⟩,⟨(R u71 Z729 71),(R u70 Z1947 70),Z2782,(R Z3985 u91 91)⟩,⟨(R u70 Z1097 70),Z2252,Z2908,(R Z4076 u91 91)⟩,⟨Z1457,Z2411,Z3353,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1466,Z2416,Z3380⟩,⟨Z460,Z1743,Z2626,Z3877⟩,⟨(R u32 Z749 32),(R u7 Z1974 7),Z2787,Z4000⟩,⟨Z1105,Z2261,(R u59 (R u57 Z3001 57) 59),Z4083⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1514,Z2444,Z3620⟩,⟨Z527,Z1796,Z2666,Z3916⟩,⟨(R u65 Z837 65),Z2033,Z2811,Z4030⟩,⟨(R u32 Z1172 32),(R (R Z2323 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4112⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1581 u91 91) u96 96),Z2484,Z3719⟩,⟨Z619,Z1848,Z2703,Z3942⟩,⟨(R (R Z948 u84 84) u91 91),(R (R Z2164 u105 105) u122 122),Z2846,(R Z4047 u84 84)⟩,⟨Z1303,Z2357,Z3247,Z4128⟩⟩,⟨⟨(R u65 Z399 65),Z1704,(R (R Z2565 u49 49) u58 58),Z3806⟩,⟨(R u70 Z677 70),Z1895,(R Z2752 u125 125),Z3967⟩,⟨(R Z1051 u69 69),Z2227,Z2886,(R Z4065 u91 91)⟩,⟨(R u32 (R u28 Z1387 28) 32),Z2382,(R Z3315 u96 96),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4166,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1477 u125 125),Z2421,Z3386⟩,⟨Z469,Z1751,(R Z2645 u123 123),Z3881⟩,⟨Z778,(R u71 Z1997 71),Z2796,(R Z4017 u91 91)⟩,⟨(R u71 Z1142 71),Z2265,(R u59 (R u57 Z3012 57) 59),Z4088⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1526,(R Z2461 u64 64),Z3653⟩,⟨(R Z577 u92 92),Z1823,Z2679,Z3922⟩,⟨Z852,Z2061,Z2815,(R Z4034 u84 84)⟩,⟨(R (R Z1210 u84 84) u96 96),(R (R Z2328 u105 105) u125 125),Z3198,Z4116⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1585 u91 91) u96 96),(R u121 Z2516 121),Z3758⟩,⟨(R Z628 u69 69),Z1860,Z2727,Z3948⟩,⟨Z1013,(R Z2169 u122 122),Z2853,Z4052⟩,⟨(R Z1320 u122 122),Z2361,(R (R Z3260 u123 123) u125 125),Z4132⟩⟩,⟨⟨(R u65 Z411 65),Z1720,Z2573,Z3828⟩,⟨(R u71 Z714 71),(R u6 Z1912 6),Z2757,Z3974⟩,⟨(R u6 Z1063 6),Z2234,Z2897,(R Z4069 u91 91)⟩,⟨(R u32 (R u28 Z1393 28) 32),Z2386,Z3319,Z4150⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1481,Z2427,Z3417⟩,⟨Z501,Z1777,Z2650,Z3901⟩,⟨(R u1 Z798 1),(R u71 Z2003 71),Z2802,Z4022⟩,⟨(R u71 Z1150 71),Z2271,Z3095,Z4104⟩⟩,⟨⟨(R Z190 u84 84),(R Z1531 u96 96),Z2467,Z3663⟩,⟨Z590,Z1828,Z2687,Z3927⟩,⟨Z880,(R (R Z2140 u41 41) u58 58),Z2837,(R Z4039 u84 84)⟩,⟨(R u121 Z1251 121),Z2333,(R (R Z3206 u122 122) u125 125),Z4120⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u65 Z1673 65),(R u121 Z2525 121),Z3762⟩,⟨(R u70 Z661 70),Z1880,Z2736,Z3955⟩,⟨Z1034,(R (R Z2219 u105 105) u123 123),Z2857,Z4056⟩,⟨(R u28 Z1378 28),Z2366,Z3293,Z4138⟩⟩,⟨⟨Z437,Z1725,(R Z2588 u122 122),Z3854⟩,⟨(R u71 Z723 71),(R u70 Z1941 70),Z2767,(R Z3981 u84 84)⟩,⟨(R u70 Z1091 70),Z2241,Z2904,(R Z4073 u91 91)⟩,⟨(R (R Z1451 u25 25) u61 61),Z2398,Z3335,Z4154⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1491,Z2432,Z3589⟩,⟨(R Z521 u91 91),Z1786,Z2657,Z3908⟩,⟨(R u65 Z828 65),Z2019,Z2807,Z4026⟩,⟨(R u71 Z1156 71),Z2304,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4108⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1538 32),Z2477,Z3708⟩,⟨Z612,Z1839,(R Z2697 u84 84),Z3934⟩,⟨(R Z895 u84 84),Z2154,Z2841,(R Z4043 u84 84)⟩,⟨(R Z1263 u91 91),Z2342,(R u59 Z3228 59),Z4124⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u65 Z1685 65),(R u121 Z2532 121),Z3780⟩,⟨(R u70 Z670 70),Z1886,(R Z2747 u125 125),Z3960⟩,⟨Z1041,Z2223,(R Z2880 u64 64),Z4060⟩,⟨(R u28 Z1383 28),Z2374,Z3302,Z4142⟩⟩,⟨⟨Z453,Z1733,(R Z2593 u122 122),Z3873⟩,⟨(R u71 Z730 71),(R u70 Z1949 70),Z2783,(R Z3986 u91 91)⟩,⟨(R u70 Z1099 70),Z2253,Z2909,Z4078⟩,⟨Z1459,Z2412,Z3372,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4163,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1468,Z2418,Z3382⟩,⟨Z463,Z1744,(R Z2641 u123 123),Z3878⟩,⟨(R u32 Z755 32),(R u71 Z1988 71),Z2788,Z4003⟩,⟨Z1110,Z2262,(R u59 (R u57 Z3002 57) 59),Z4084⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1516,(R Z2456 u64 64),Z3632⟩,⟨(R Z574 u92 92),Z1797,Z2675,Z3918⟩,⟨Z840,Z2045,Z2812,Z4031⟩,⟨Z1176,(R (R Z2325 u105 105) u125 125),(R (R Z3182 u61 61) u64 64),Z4113⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1582 u91 91) u96 96),Z2485,Z3733⟩,⟨Z622,Z1849,(R (R Z2721 u49 49) u61 61),Z3944⟩,⟨(R (R Z949 u84 84) u91 91),(R (R Z2166 u105 105) u122 122),Z2847,(R Z4048 u91 91)⟩,⟨(R (R Z1317 u92 92) u122 122),Z2358,Z3257,Z4129⟩⟩,⟨⟨(R u65 Z402 65),Z1707,(R (R Z2566 u49 49) u58 58),Z3823⟩,⟨(R u70 Z679 70),(R Z1900 u69 69),Z2753,Z3968⟩,⟨(R Z1053 u69 69),Z2228,Z2890,(R Z4066 u91 91)⟩,⟨(R u32 (R u28 Z1388 28) 32),Z2383,(R Z3316 u96 96),Z4147⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4167,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1478 u125 125),Z2422,Z3412⟩,⟨Z472,Z1754,(R Z2646 u123 123),Z3882⟩,⟨(R Z786 u96 96),(R u71 Z1999 71),Z2797,Z4018⟩,⟨(R u71 Z1144 71),Z2266,(R u59 (R u57 Z3013 57) 59),Z4089⟩⟩,⟨⟨Z161,(R Z1528 u96 96),Z2463,Z3654⟩,⟨(R Z578 u92 92),Z1824,Z2681,Z3924⟩,⟨Z858,Z2063,Z2817,(R Z4036 u84 84)⟩,⟨(R (R Z1214 u84 84) u96 96),Z2329,Z3200,Z4117⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1586 u91 91),(R u121 Z2519 121),Z3759⟩,⟨(R u6 Z644 6),Z1869,Z2729,(R Z3949 u91 91)⟩,⟨Z1022,(R Z2192 u41 41),Z2854,Z4053⟩,⟨(R (R Z1321 u92 92) u122 122),Z2362,(R (R Z3263 u123 123) u125 125),Z4133⟩⟩,⟨⟨(R Z417 u105 105),Z1721,Z2579,Z3829⟩,⟨(R u71 Z717 71),(R u70 Z1935 70),Z2758,Z3976⟩,⟨(R u6 Z1069 6),Z2235,Z2899,(R Z4070 u91 91)⟩,⟨(R u32 (R u28 Z1394 28) 32),Z2388,Z3320,Z4151⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z1485 32),Z2429,Z3427⟩,⟨Z504,Z1780,Z2651,Z3902⟩,⟨(R u65 Z821 65),(R u71 Z2004 71),Z2803,Z4023⟩,⟨(R u71 Z1152 71),Z2276,(R (R Z3099 u122 122) u123 123),Z4105⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1533 u96 96),Z2469,Z3665⟩,⟨Z596,Z1830,Z2690,Z3928⟩,⟨Z889,(R (R Z2141 u41 41) u58 58),Z2838,(R Z4040 u84 84)⟩,⟨(R u121 Z1252 121),Z2335,(R (R Z3207 u122 122) u125 125),Z4121⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u65 Z1676 65),(R u121 Z2528 121),Z3763⟩,⟨(R u70 Z664 70),Z1881,Z2738,Z3956⟩,⟨Z1035,(R (R Z2220 u105 105) u123 123),Z2858,Z4057⟩,⟨(R u32 (R u28 Z1380 28) 32),Z2367,Z3295,Z4139⟩⟩,⟨⟨Z442,Z1727,(R Z2589 u122 122),Z3861⟩,⟨(R u71 Z726 71),(R u70 Z1944 70),Z2768,(R Z3982 u84 84)⟩,⟨(R u70 Z1093 70),Z2250,Z2906,(R Z4074 u91 91)⟩,⟨Z1455,Z2409,Z3337,Z4155⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1494 32),Z2433,Z3591⟩,⟨(R Z524 u91 91),Z1789,Z2659,(R Z3910 u91 91)⟩,⟨(R u65 Z830 65),Z2023,Z2808,Z4027⟩,⟨Z1158,Z2306,Z3158,Z4109⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1547,Z2480,Z3710⟩,⟨Z613,Z1841,(R Z2698 u84 84),Z3936⟩,⟨(R Z897 u84 84),Z2156,Z2843,(R Z4044 u84 84)⟩,⟨Z1269,Z2346,(R (R Z3235 u61 61) u64 64),Z4125⟩⟩,⟨⟨Z368,(R Z1687 u105 105),Z2537,Z3782⟩,⟨(R u70 Z673 70),Z1889,(R Z2748 u125 125),Z3962⟩,⟨Z1043,Z2224,(R Z2881 u64 64),Z4061⟩,⟨(R u28 Z1384 28),Z2377,Z3307,Z4143⟩⟩,⟨⟨Z454,Z1736,Z2594,Z3874⟩,⟨(R u71 Z732 71),(R u70 Z1950 70),Z2784,Z3991⟩,⟨(R u70 Z1100 70),Z2255,Z2910,Z4079⟩,⟨Z1460,Z2413,Z3373,Z4159⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1876667 ok1876667)
