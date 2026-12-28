import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1825502 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473719) (lf 286739) (lf 286739)) (lf 32438613270563) (lf 46734412128323) (lf 61029808365607)) (node (node (lf 47830836387863) (lf 3359079) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 5436465223) (lf 130307900350669)) (node (node (lf 10537361557) (lf 1376296) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 14430036119) (lf 811059)) (node (node (lf 29140078370853) (lf 2064508) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 6376087631) (lf 3547567))) (node (node (node (lf 1679517) (lf 3522881) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 56630687883331) (lf 62129454243941)) (node (node (lf 819742003801809042) (lf 3408241) (lf 819742003801809042) (lf 819742003801809042)) (lf 3959840787) (lf 14966972615) (lf 7584211051)) (node (node (lf 4228112407) (lf 119858847760436) (lf 4228112407) (lf 4228112407)) (lf 7084382990303170461848) (lf 50033349713947) (lf 2072763)) (node (node (lf 1368103) (lf 123159932829786) (lf 1368103) (lf 1368103)) (lf 106115691372703) (lf 53332690051105) (lf 3490067))) (node (node (node (lf 5570224147) (lf 3211601) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 12175256455500821782594) (lf 61030211084363)) (node (node (lf 10268876937) (lf 3391869) (lf 10268876937) (lf 10268876937)) (lf 101167217803412) (lf 131956429430988) (lf 1080995317913796814)) (node (node (lf 53330676293663) (lf 128655075131446) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311931) (lf 68725718605901) (lf 1153060608667254972)) (node (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421857) (lf 17248821457) (lf 3244315))) (node (node (node (lf 46732801187861) (lf 3490139) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 7315529805) (lf 59930565189709)) (node (node (lf 120407194820755) (lf 102264782405656) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 102762974726246480931749908) (lf 132507192074417)) (node (node (lf 1335331) (lf 117660629778496) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 139103053717709) (lf 17248821441)) (node (lf 89464347826477860678565896) (lf 9445602264933327044768) (lf 107598678076773038304280612) (lf 3244331)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 1459221259950268482) (lf 13208337187768711561254)) (node (node (lf 47832447049751) (lf 3309929) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607913) (lf 7449731147) (lf 132507057823917)) (node (node (lf 12684861589) (lf 123156577386536) (lf 12684861589) (lf 12684861589)) (lf 12953526455) (lf 14430150809) (lf 8389566549)) (node (node (lf 10773132750418941878306) (lf 125358553464916) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 4362592311) (lf 105784551419033653416149022) (lf 3178765))) (node (node (node (lf 647199) (lf 3227973) (lf 647199) (lf 647199)) (lf 11879686315) (lf 127007486173379) (lf 1621357445551800420)) (node (node (lf 963870386419851410) (lf 3506545) (lf 963870386419851410) (lf 963870386419851410)) (lf 93089501971846011145191444) (lf 1712209) (lf 7584210991)) (node (node (lf 10805829787) (lf 128654940913716) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 12765570287405265141786) (lf 138554170359994)) (node (node (lf 56628003282983) (lf 131956025983066) (lf 56628003282983) (lf 56628003282983)) (lf 864796144299262110) (lf 1585320401457348640) (lf 3277077))) (node (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 120410282221763) (lf 61030076801099)) (node (node (lf 50029725442067) (lf 3506557) (lf 50029725442067) (lf 50029725442067)) (lf 34638307680279) (lf 5704933395) (lf 1974385)) (node (node (lf 53330676293657) (lf 1523770) (lf 53330676293657) (lf 53330676293657)) (lf 68723570860077) (lf 68725987057741) (lf 25636356158)) (node (node (lf 1035923583082487970) (lf 138554572243056) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 141300197744825) (lf 7181475939) (lf 3178785))) (node (node (node (lf 99516339626131) (lf 3342687) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 14027432139) (lf 68727060930661)) (node (node (lf 2214830107) (lf 117657945423896) (lf 2214830107) (lf 2214830107)) (lf 31339772813353) (lf 14295802005) (lf 141303419314385)) (node (node (lf 2886000675) (lf 126456722931776) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 9298167940976811344028) (lf 3187075)) (node (lf 101716705222823) (lf 5033730115) (lf 107598678076773038304034852) (lf 3522861)))) (node (node (node (node (lf 17717067785) (lf 3522875) (lf 17717067785) (lf 17717067785)) (lf 1053937981860438178) (lf 125908377247941) (lf 128108608413863)) (node (node (lf 87421443301523) (lf 3457387) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 100949364644900102929465414) (lf 139104127590573)) (node (node (lf 1302559) (lf 131952670539816) (lf 1302559) (lf 1302559)) (lf 106115288703129) (lf 1745049) (lf 7852433461)) (node (node (lf 99517413499043) (lf 138552693194836) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148511) (lf 122610245099727) (lf 3293453))) (node (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (lf 12685025453) (lf 126457663250626) (lf 16175145191)) (node (node (lf 31338296188951) (lf 3473779) (lf 31338296188951) (lf 31338296188951)) (lf 93091568025196665124454420) (lf 1513271052884099148) (lf 7449927759)) (node (node (lf 10671579287) (lf 105565330604086) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051482) (lf 1810525) (lf 1711436585663037500)) (node (node (lf 10847144907794660253730) (lf 128657893703776) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 35738222010401) (lf 15101321425) (lf 3227927))) (node (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 981897982156300482) (lf 13355929156955920744490)) (node (node (lf 10404224882845128286226) (lf 3408255) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437260579666835849238) (lf 6107586627) (lf 62129856913489)) (node (node (lf 106113677910169) (lf 123157785346106) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 105180088500219139439820828) (lf 17249050865)) (node (lf 26940786663461) (lf 106115557105825) (lf 6913024067) (lf 3211559))) (node (node (node (lf 117110136316053) (lf 3490145) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 14027432133) (lf 68727060930605)) (node (node (lf 2214830101) (lf 126454038577176) (lf 2214830101) (lf 2214830101)) (lf 31339772715033) (lf 47834326425623) (lf 8892402629997261095088)) (node (node (lf 11476967587) (lf 1736788) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 53332690034767) (lf 3260675)) (node (lf 8560118009301034123428) (lf 5570617411) (lf 130307497435301) (lf 3391797)))) (node (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (lf 3288703019) (lf 1026937276964839618) (lf 127558852591782)) (node (node (lf 100615985488019) (lf 3342701) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 6375612447) (lf 105565196386356) (lf 6375612447) (lf 6375612447)) (lf 12416622745) (lf 52233044189211) (lf 1908921)) (node (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (lf 4228309023) (lf 1008928926440472734) (lf 3244303))) (node (node (node (lf 1812111379) (lf 3260747) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 58829040083011) (lf 15638241449)) (node (node (lf 10330428900450345598984) (lf 3449251) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101716973625493) (lf 132506252353741) (lf 132507192090831)) (node (node (lf 14966841503) (lf 119858981978166) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 53332555816989) (lf 17249050861)) (node (node (lf 127004935774371) (lf 128658162139236) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238511067168) (lf 141302345490593) (lf 3424537))) (node (node (node (lf 46732801122323) (lf 3539287) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 5167996997) (lf 62129722712165)) (node (node (lf 120407194837147) (lf 3539327) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 12544308438262509879364) (lf 13577312605488242360368)) (node (node (lf 123708011454617) (lf 131953878499386) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 121510733455565) (lf 141304224686273)) (node (lf 89464347826477860678582308) (lf 7121298999747529801888) (lf 106993846205060452603936802) (lf 3424553))) (node (node (node (lf 954862087519273109) (lf 3391845) (lf 954862087519273109) (lf 954862087519273109)) (lf 11215908654132681343016) (lf 15906611405) (lf 132507057873125)) (node (node (lf 6241361941) (lf 98967321215016) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 1540282755446259734) (lf 958563)) (node (node (lf 29139809902627) (lf 1867876) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 53332690001951) (lf 3416479)) (node (lf 8560118009301034107016) (lf 13624713411) (lf 129757741613220) (lf 3522869))))) (node (node (node (node (node (lf 548883) (lf 3506487) (lf 548883) (lf 548883)) (lf 58827831877675) (lf 55531042021443) (lf 13208364209916567371846)) (node (node (lf 47832447000599) (lf 3408231) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766697) (lf 6376005711) (lf 130307900350637)) (node (node (lf 12684861595) (lf 116559507521576) (lf 12684861595) (lf 12684861595)) (lf 12416639157) (lf 122060220711062) (lf 679987)) (node (node (lf 55528357437477) (lf 117661971955796) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 6376087583) (lf 3383707))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 56630687948871) (lf 57731273498665)) (node (node (lf 963857191877664914) (lf 3441009) (lf 963857191877664914) (lf 963857191877664914)) (lf 1482805) (lf 16040714439) (lf 7584211047)) (node (node (lf 6375596055) (lf 123157382692916) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 12765570287955625001034) (lf 1925339)) (node (node (lf 30239321546787) (lf 125358956118106) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 53332689952801) (lf 3178773))) (node (node (node (lf 3422773267) (lf 3342673) (lf 3422773267) (lf 3422773267)) (lf 4228259887) (lf 12175328513094859710530) (lf 61030211084331)) (node (node (lf 12416393365) (lf 3416479) (lf 12416393365) (lf 12416393365)) (lf 103366241058964) (lf 5839167571) (lf 1080995317913796782)) (node (node (lf 35736342732825) (lf 131953610063926) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504365) (lf 53332555767885) (lf 7449862207)) (node (node (lf 127005875298467) (lf 138553901154406) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744829) (lf 15101206689) (lf 3277083))) (node (node (node (lf 10182836931263069331474) (lf 3277149) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040452263) (lf 6241755205) (lf 59930565189677)) (node (node (lf 837756402579759250) (lf 105563317338136) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 12544308438262509764628) (lf 141303419363505)) (node (node (lf 2617548835) (lf 119859653066816) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 139103053717661) (lf 141303419248833)) (node (lf 97318121824421) (lf 9445602263833815416992) (lf 107598382910851810972958756) (lf 3260715)))) (node (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 117111747289283) (lf 13208364209366475784230)) (node (node (lf 10256632915856673923090) (lf 3359083) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 864788446912544936) (lf 6375989319) (lf 139104396091597)) (node (node (lf 14832345237) (lf 125355600674856) (lf 14832345237) (lf 14832345237)) (lf 12416639145) (lf 1843415) (lf 8389566517)) (node (node (lf 10773348923201055662114) (lf 126458065109076) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 4362592303) (lf 123710025195735) (lf 3195149))) (node (node (node (lf 148439304618014) (lf 3342661) (lf 148439304618014) (lf 148439304618014)) (lf 11611234469) (lf 127008023044291) (lf 132506789404901)) (node (node (lf 1253401) (lf 3359091) (lf 1253401) (lf 1253401)) (lf 93091568025198314593337380) (lf 62128917192783) (lf 7449960551)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 34638576115755) (lf 14967087323) (lf 2072701)) (node (node (lf 56628540153895) (lf 138553095848026) (lf 56628540153895) (lf 56628540153895)) (lf 860289795624386718) (lf 12986944728738600452128) (lf 3326229))) (node (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 129207314784459) (lf 61030076801067)) (node (node (lf 50031738724379) (lf 3539325) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579666835947558) (lf 6107619411) (lf 62129856946281)) (node (node (lf 10625612834976808796184) (lf 116560715481146) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570860061) (lf 68725987057693) (lf 210014103650366)) (node (lf 1035927981128999074) (lf 106115691323553) (lf 6778806339) (lf 3211553))) (node (node (node (lf 117108525670547) (lf 3375457) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 13758980293) (lf 62129722662989)) (node (node (lf 1946378261) (lf 119856968712216) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 121510330671253) (lf 132506789224625)) (node (node (lf 3422871587) (lf 128655746220096) (lf 3422871587) (lf 3422871587)) (lf 139101174472885) (lf 9298167940976408625308) (lf 3195139)) (node (lf 128105521160359) (lf 5570601027) (lf 130307766132933) (lf 3211569)))) (node (node (node (node (lf 1245321) (lf 3277117) (lf 1245321) (lf 1245321)) (lf 1053944579064430763) (lf 116561924366530) (lf 131407143297191)) (node (node (lf 100615582834835) (lf 3506539) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 14027448523) (lf 9298240007368016167116)) (node (node (lf 2214846491) (lf 138549740404776) (lf 2214846491) (lf 2214846491)) (lf 12953526453) (lf 1843353) (lf 2105577)) (node (node (lf 125906229436579) (lf 119861129461846) (lf 125906229436579) (lf 125906229436579)) (lf 4228341815) (lf 122610245099679) (lf 3326221))) (node (node (node (lf 13825851550) (lf 3162443) (lf 13825851550) (lf 13825851550)) (lf 15906250925) (lf 126458200121538) (lf 15638257833)) (node (node (lf 18143619751945) (lf 3506547) (lf 18143619751945) (lf 18143619751945)) (lf 93091568025198314593222676) (lf 123709085573325) (lf 7449927727)) (node (node (lf 12819095707) (lf 1490998) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 53332555817045) (lf 1711436585662906428)) (node (node (lf 10847144912193109418018) (lf 131956428636256) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 11806208975238779568176) (lf 17248821471) (lf 3277079))) (node (node (node (lf 29138736029715) (lf 3424599) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 1053955576194228418) (lf 13355938164155175485482)) (node (node (lf 10404368998033204142098) (lf 3441023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579116744491030) (lf 6107586579) (lf 13577312605488510992464)) (node (node (lf 123708011454623) (lf 125356808634426) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 105181121531399715726917660) (lf 17249050849)) (node (lf 22542605918217) (lf 141300197728433) (lf 6913024035) (lf 3227943))) (node (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 15906513101) (lf 68726792429645)) (node (node (lf 4093911069) (lf 128653061865496) (lf 4093911069) (lf 4093911069)) (lf 35737953542185) (lf 1540282755446358086) (lf 9445818464107209818288)) (node (node (lf 11476983971) (lf 1753174) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 6510338139) (lf 3293443)) (node (lf 8560081976655523119240) (lf 6644359235) (lf 129757943210180) (lf 3424565)))) (node (node (node (node (lf 630829) (lf 3375425) (lf 630829) (lf 630829)) (lf 3020251173) (lf 125358554316997) (lf 1071984270166769830)) (node (node (lf 118208171532435) (lf 3285391) (lf 118208171532435) (lf 118208171532435)) (lf 3691405347) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 2080595991) (lf 1474612) (lf 2080595991) (lf 2080595991)) (lf 12953526441) (lf 51133398278171) (lf 17181769912)) (node (node (lf 810742502202319010) (lf 128657222615126) (lf 810742502202319010) (lf 810742502202319010)) (lf 96111964126363120197550110) (lf 1004422578034032798) (lf 3260687))) (node (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486564) (lf 58829979623499) (lf 16175145129)) (node (node (lf 10268893333) (lf 3187075) (lf 10268893333) (lf 10268893333)) (lf 103915996881045) (lf 123159329751244) (lf 132507192090799)) (node (node (lf 8191210140627843104918) (lf 123157516910646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 51133398294605) (lf 17249050813)) (node (node (lf 100617059377319) (lf 131956697071716) (lf 100617059377319) (lf 100617059377319)) (lf 11806208974138999439392) (lf 15101305041) (lf 3490073))) (node (node (node (lf 29139004497941) (lf 3359067) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 7315497035) (lf 68727060930667)) (node (node (lf 102814874558611) (lf 92369177608216) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 12544200348022960848916) (lf 13577312604388730732592)) (node (node (lf 1008894837821505688) (lf 138550948364346) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 95507501207548606221221916) (lf 121510733455517) (lf 141304224555201)) (node (lf 89464347790445215167578120) (lf 9445602264933595545776) (lf 1876069) (lf 3457321))) (node (node (node (lf 1237015) (lf 3424613) (lf 1237015) (lf 1237015)) (lf 11216124835161333678124) (lf 8707854109071898132676) (lf 132507057873101)) (node (node (lf 6241624093) (lf 100066832859176) (lf 6241624093) (lf 6241624093)) (lf 11511056563710617518104) (lf 12617996332616565440534) (lf 958547)) (node (node (lf 55528088969251) (lf 1884262) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401632412) (lf 6510338127) (lf 3449251)) (node (lf 1400875) (lf 13624729795) (lf 1892455) (lf 3359031))))) (node (node (node (node (node (lf 141841429446674) (lf 3522871) (lf 141841429446674) (lf 141841429446674)) (lf 58827831894059) (lf 55531042086981) (lf 13208364209916567371814)) (node (node (lf 47830836371475) (lf 3424615) (lf 47830836371475) (lf 47830836371475)) (lf 132503030833321) (lf 7449747535) (lf 139104396091621)) (node (node (lf 10805813397) (lf 117659019165736) (lf 10805813397) (lf 10805813397)) (lf 106115288719529) (lf 15101255893) (lf 1666395640378834994)) (node (node (lf 55528894308389) (lf 119860995244116) (lf 55528894308389) (lf 55528894308389)) (lf 4362592315) (lf 6376054863) (lf 3178761))) (node (node (node (lf 13691617436) (lf 3178821) (lf 13691617436) (lf 13691617436)) (lf 7315365933) (lf 1468220762757849154) (lf 62129454243881)) (node (node (lf 963870386017198226) (lf 3457393) (lf 963870386017198226) (lf 963870386017198226)) (lf 33538661834789) (lf 16040845519) (lf 62129856897103)) (node (node (lf 6375858207) (lf 125356405981236) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 12765570287955625000986) (lf 1925307)) (node (node (lf 56627600613411) (lf 126458467762266) (lf 56627600613411) (lf 56627600613411)) (lf 864796144299327662) (lf 53332555735073) (lf 3195157))) (node (node (node (lf 5570256915) (lf 3375445) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 113813212455107) (lf 59930565173291)) (node (node (lf 6789122479188201341064) (lf 3441021) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 6107603027) (lf 1080995317913600174)) (node (node (lf 53328528777241) (lf 138550679928886) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 68725987057749) (lf 25636487262)) (node (node (lf 127005875364007) (lf 131957099724906) (lf 127005875364007) (lf 127005875364007)) (lf 106115691389105) (lf 9445746397716005126304) (lf 3490077))) (node (node (node (lf 10182981046451145187346) (lf 3342685) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040583343) (lf 7315497029) (lf 68726792478797)) (node (node (lf 981871590655615122) (lf 1245208) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 14832804037) (lf 132507191877809)) (node (node (lf 2885984291) (lf 123158187999296) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 9298167940976811344076) (lf 1157563658807279808)) (node (lf 101716168335525) (lf 1597507) (lf 107598678058756990325784612) (lf 3309867)))) (node (node (node (node (lf 13020446866) (lf 3440955) (lf 13020446866) (lf 13020446866)) (lf 102815948431523) (lf 125907840311491) (lf 131407277777095)) (node (node (lf 10256777031044749778962) (lf 3391851) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1080961229026328744) (lf 7449731143) (lf 139104396091565)) (node (node (lf 14832607389) (lf 126455112319016) (lf 14832607389) (lf 14832607389)) (lf 12416639129) (lf 1761433) (lf 7852564565)) (node (node (lf 99517145063587) (lf 128657088397396) (lf 99517145063587) (lf 99517145063587)) (lf 4362592287) (lf 123710025195727) (lf 3244301))) (node (node (node (lf 1433759) (lf 3162439) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 127008023109831) (lf 15638257893)) (node (node (lf 18143619768341) (lf 3391859) (lf 18143619768341) (lf 18143619768341)) (lf 93091568025198314593337364) (lf 62128917192781) (lf 7449960527)) (node (node (lf 12819112095) (lf 138550545711156) (lf 12819112095) (lf 12819112095)) (lf 34638576115739) (lf 14967070875) (lf 68726792364093)) (node (node (lf 56628540137507) (lf 125359358771296) (lf 56628540137507) (lf 56628540137507)) (lf 1581121) (lf 1585320401457250336) (lf 3162391))) (node (node (node (lf 10403111059) (lf 3539285) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 120410416439491) (lf 13355938164705535475786)) (node (node (lf 50031738740763) (lf 3359103) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835947542) (lf 5839151171) (lf 62129856946257)) (node (node (lf 88521357631641) (lf 117660227125306) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977645) (lf 68725718556749) (lf 210014103650366)) (node (lf 1035927981531652258) (lf 141300197744817) (lf 6778806307) (lf 3277089))) (node (node (node (lf 117110136283283) (lf 3408225) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 14832738507) (lf 62129722662957)) (node (node (lf 4093878299) (lf 123155503644696) (lf 4093878299) (lf 4093878299)) (lf 35737953558569) (lf 120960574849172) (lf 9445818464107210014928)) (node (node (lf 6644129827) (lf 131954281152576) (lf 6644129827) (lf 6644129827)) (lf 139101174472877) (lf 1826911) (lf 3219847)) (node (lf 101716705222821) (lf 6644342851) (lf 130307766132901) (lf 3309873)))) (node (node (node (node (lf 1376393) (lf 3309885) (lf 1376393) (lf 1376393)) (lf 1053944578930204834) (lf 125358017388738) (lf 130857454854342)) (node (node (lf 100615985504407) (lf 3539307) (lf 100615985504407) (lf 100615985504407)) (lf 3557187619) (lf 14027448519) (lf 9298240007368016167084)) (node (node (lf 2214846487) (lf 100067638165556) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 123159665344664) (lf 17248886969)) (node (node (lf 99517413531813) (lf 123159664394326) (lf 99517413531813) (lf 99517413531813)) (lf 4228341807) (lf 1008928926708973774) (lf 3162383))) (node (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (lf 12684992677) (lf 126458200178887) (lf 16175145189)) (node (node (lf 10330428900450345598996) (lf 3539315) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916265447589) (lf 132505178595533) (lf 110620845065368920025317422)) (node (node (lf 12819095703) (lf 116560447045686) (lf 12819095703) (lf 12819095703)) (lf 11584834533905444192282) (lf 53332555817037) (lf 1711436585126035516)) (node (node (lf 96218610196643) (lf 138553498501216) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238779568160) (lf 15101321377) (lf 3375385))) (node (node (node (lf 46730922074131) (lf 3473751) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 87421711769747) (lf 3473791) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091751) (lf 1744981) (lf 13577312605488510992432)) (node (node (lf 106113677893785) (lf 126456320278586) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 123709890977997) (lf 17249050817)) (node (lf 57727112224777) (lf 106115288670369) (lf 7181459523) (lf 3309863))) (node (node (node (lf 810733705035423890) (lf 3195235) (lf 810733705035423890) (lf 810733705035423890)) (lf 62126769446957) (lf 14832738501) (lf 68726792429613)) (node (node (lf 6241394717) (lf 131951596797976) (lf 6241394717) (lf 6241394717)) (lf 35737953542169) (lf 1540282755446358038) (lf 9445818464106941382832)) (node (node (lf 93469629776035) (lf 1785946) (lf 93469629776035) (lf 93469629776035)) (lf 7084401006900703232156) (lf 53332690001999) (lf 3326211)) (node (lf 8560118005452542083208) (lf 6644392003) (lf 129757943210148) (lf 3473717)))) (node (node (node (node (lf 147339658756124) (lf 3408193) (lf 147339658756124) (lf 147339658756124)) (lf 7315234859) (lf 1630279) (lf 130857387475110)) (node (node (lf 118209782145171) (lf 3309935) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 14966972619) (lf 1957999)) (node (node (lf 4228112411) (lf 116560312827956) (lf 4228112411) (lf 4228112411)) (lf 12953526425) (lf 51133398212635) (lf 2072811)) (node (node (lf 1026915284316102818) (lf 131955757547606) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691405495) (lf 1843297) (lf 3293455))) (node (node (node (lf 5570207763) (lf 3457359) (lf 5570207763) (lf 5570207763)) (lf 1433647) (lf 58829979639883) (lf 1080992019110461608)) (node (node (lf 10805780631) (lf 3219847) (lf 10805780631) (lf 10805780631)) (lf 103366442524836) (lf 131955422773452) (lf 132507192058063)) (node (node (lf 1318945) (lf 125356540198966) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 68725718605909) (lf 16980484285)) (node (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421881) (lf 17248821469) (lf 3162395))) (node (node (node (lf 46731190542357) (lf 3391835) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 5436448837) (lf 62129722712109)) (node (node (lf 120407060603027) (lf 98966247473176) (lf 120407060603027) (lf 120407060603027)) (lf 104465954168982) (lf 12544308438262509879316) (lf 141303419363565)) (node (node (lf 1008911880453079196) (lf 1572928) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187765) (lf 139103322218701) (lf 17248952545)) (node (lf 89464347826474012186542088) (lf 9445602264933595545760) (lf 59930162520133) (lf 3162411))) (node (node (node (lf 47830433718291) (lf 3457381) (lf 47830433718291) (lf 47830433718291)) (lf 97318524526761) (lf 1695823) (lf 132507057873069)) (node (node (lf 85837127663781805736280084) (lf 102265856147496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719541) (lf 14967038151) (lf 958515)) (node (node (lf 29140078338083) (lf 1917034) (lf 29140078338083) (lf 29140078338083)) (lf 9298010295745849426076) (lf 6510338079) (lf 3482023)) (node (lf 32438747504683) (lf 111063963566275) (lf 61029942616163) (lf 3408183))))) (node (node (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 1459212463857246274) (lf 108202919607636519910162470)) (node (node (lf 47832446984211) (lf 3457383) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 5302214727) (lf 132507057823949)) (node (node (lf 12684894365) (lf 119858042454056) (lf 12684894365) (lf 12684894365)) (lf 106115288719513) (lf 1761493) (lf 8389566565)) (node (node (lf 55528894341157) (lf 123159530176596) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 6376054815) (lf 3227913))) (node (node (node (lf 385055) (lf 3195205) (lf 385055) (lf 385055)) (lf 90673421238059478307651620) (lf 1468229558850871362) (lf 62129454227497)) (node (node (lf 963870386419859607) (lf 3482023) (lf 963870386419859607) (lf 963870386419859607)) (lf 33538661834773) (lf 8781650092566125297862) (lf 7584211023)) (node (node (lf 86441664369572614550798358) (lf 126455917625396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399003) (lf 12765570287955624935450) (lf 1794235)) (node (node (lf 30239724216359) (lf 128657491050586) (lf 30239724216359) (lf 30239724216359)) (lf 864796144299327646) (lf 1585320401457348688) (lf 3227925))) (node (node (node (lf 82814444134824463330082835) (lf 3391829) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3154468903) (lf 120410416455883) (lf 59930564976683)) (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 5704933443) (lf 1076488969238724782)) (node (node (lf 53330676293661) (lf 105565599039546) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 53332555767837) (lf 25636487230)) (node (node (lf 819750800968704162) (lf 138554169589866) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691389089) (lf 6913040483) (lf 3522847))) (node (node (node (lf 99516071190675) (lf 3318163) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 7315628109) (lf 68726792478765)) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 14832803989) (lf 132507057856689)) (node (node (lf 6644080675) (lf 125357211287616) (lf 6644080675) (lf 6644080675)) (lf 106115557138605) (lf 8265136760400524181660) (lf 3162371)) (node (lf 128104447402149) (lf 4765294659) (lf 107598678076771388835266596) (lf 3457325)))) (node (node (node (node (lf 17716936713) (lf 3506491) (lf 17716936713) (lf 17716936713)) (lf 837765199746654370) (lf 125908377182403) (lf 131407277777063)) (node (node (lf 10256777044239291965458) (lf 3441003) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1080969475564880044) (lf 7449862223) (lf 139104127590605)) (node (node (lf 8117414157133615939732) (lf 128654135607336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 1843413) (lf 7852564533)) (node (node (lf 125905424130211) (lf 131955623329876) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148527) (lf 123710025195679) (lf 3260685))) (node (node (node (lf 1695903) (lf 3227975) (lf 1695903) (lf 1695903)) (lf 11879686309) (lf 117661570228418) (lf 128108608659625)) (node (node (lf 18143619768329) (lf 3424627) (lf 18143619768329) (lf 18143619768329)) (lf 93091568007182266614972436) (lf 1513262256791076940) (lf 7449960495)) (node (node (lf 14966595743) (lf 102266795671606) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051498) (lf 999920078253801626) (lf 1711436585663037532)) (node (node (lf 56628540203047) (lf 126458870415456) (lf 56628540203047) (lf 56628540203047)) (lf 35738356260897) (lf 1585320401323032608) (lf 3211543))) (node (node (node (lf 84672462880915) (lf 3359063) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 129206509461699) (lf 13355938164705535475754)) (node (node (lf 50031738707987) (lf 3383707) (lf 50031738707987) (lf 50031738707987)) (lf 11437233557518980268054) (lf 5839151123) (lf 62129856946225)) (node (node (lf 123705863954589) (lf 119859250413626) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 68725718556701) (lf 210014103650366)) (node (lf 1384489) (lf 106115557171377) (lf 7181492323) (lf 3309861))) (node (node (node (lf 99516339658901) (lf 3440993) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 15906480331) (lf 68727060930637)) (node (node (lf 6241361947) (lf 125354526933016) (lf 6241361947) (lf 6241361947)) (lf 35737953558553) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 11208532131) (lf 138551351017536) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 53332690034775) (lf 3227907)) (node (lf 128104984289445) (lf 5033746499) (lf 128108474179749) (lf 3375413)))) (node (node (node (node (lf 368669) (lf 3277119) (lf 368669) (lf 368669)) (lf 1053944579064422562) (lf 125358554259650) (lf 130857454854310)) (node (node (lf 118209782161559) (lf 3309933) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 4228128799) (lf 102266661453876) (lf 4228128799) (lf 4228128799)) (lf 12416622761) (lf 1794139) (lf 2105529)) (node (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 4228341791) (lf 1008928926708973726) (lf 3211535))) (node (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 1663051) (lf 132506789388457)) (node (node (lf 10330428896601853558792) (lf 3252619) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916265447573) (lf 132506252353743) (lf 132507192090855)) (node (node (lf 14966579351) (lf 117659958689846) (lf 14966579351) (lf 14966579351)) (lf 12819341499) (lf 68725987057755) (lf 14020088509751603462204)) (node (node (lf 100616656707747) (lf 126459138850916) (lf 100616656707747) (lf 100616656707747)) (lf 11806208975238779502624) (lf 123710025113761) (lf 3408153))) (node (node (node (lf 46731190509587) (lf 3490135) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 5436448843) (lf 1941613)) (node (node (lf 102815008792731) (lf 3506559) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 51132995624981) (lf 13577312605488510795824)) (node (node (lf 123708011454621) (lf 128655343566906) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 123709890977949) (lf 141304224686305)) (node (lf 89462576903014139050622984) (lf 141300197630113) (lf 7181459491) (lf 3408169))) (node (node (node (lf 954848893111279762) (lf 3375461) (lf 954848893111279762) (lf 954848893111279762)) (lf 62126769446953) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 4093878293) (lf 138548666662936) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 1540278906820018198) (lf 9445818463007429755056)) (node (node (lf 1351717) (lf 1835104) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 6510338135) (lf 3350935)) (node (lf 8560118009301034123400) (lf 13356277955) (lf 127558718357668) (lf 3506485)))) (node (node (node (node (lf 1417373) (lf 3440961) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 47834057990211) (lf 1908841)) (node (node (lf 118209782210711) (lf 3375473) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 16040714443) (lf 62129856929895)) (node (node (lf 6375596059) (lf 117659824472116) (lf 6375596059) (lf 6375596059)) (lf 12416524441) (lf 52232909905995) (lf 2072795)) (node (node (lf 1026919682631049378) (lf 138552827412566) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691372719) (lf 53332690051153) (lf 3326223))) (node (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 58829979607107) (lf 1925227)) (node (node (lf 10805780629) (lf 3375485) (lf 10805780629) (lf 10805780629)) (lf 103366442524820) (lf 131956429430990) (lf 132507192058031)) (node (node (lf 53328528793625) (lf 126456051843126) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 51133398294557) (lf 141304224653501)) (node (node (lf 127005875314855) (lf 128658296356966) (lf 127005875314855) (lf 127005875314855)) (lf 106115691421873) (lf 15101304993) (lf 3195163))) (node (node (node (lf 46732801155093) (lf 3440987) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 6241787981) (lf 68726792478821)) (node (node (lf 102815008776339) (lf 100065759117336) (lf 102815008776339) (lf 102815008776339)) (lf 101167352037526) (lf 12544308434414017740820) (lf 132507192107217)) (node (node (lf 1008911880453062808) (lf 116561118134336) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115557187757) (lf 139103322218653) (lf 17248952513)) (node (lf 89464347826477860678582280) (lf 9445602264933595480224) (lf 107598678076773038304280644) (lf 3195179))) (node (node (node (lf 30238650343447) (lf 3506533) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 5436465227) (lf 139104127639781)) (node (node (lf 10805813403) (lf 105564391079976) (lf 10805813403) (lf 10805813403)) (lf 101717107974313) (lf 14967038103) (lf 811091)) (node (node (lf 55528894275619) (lf 1966192) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 6376087639) (lf 3514795)) (node (lf 58827026571307) (lf 1613893) (lf 61029942616135) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p1825502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dce1d0809505b92dc64ab834112d52dbe23984ba96db0bb414c8b6b87020b2a5b4c63b15e122b6456870496cf0a4c148892e96cb1c44387898895ff171c2e489be95a32b4457f884e8f2b22ec3ca4b6387f2114a40bc603102e177a5b0c70515fe13ca5afc02b01161e6c44d87b296bb0a4c1554b5b852227c25acc65f0e5d1b6e13b86da96af1cbc53a84d8909322e4424487b917221ea3dcc8b90f712d5633485e916521cba5a9c8c50ffe0b325a8c06d057d20164118804969f002421580a10a0521562798603110e21525a6cb050e892d2e34e874696930dfc16d4b478c5a185a5a2c3510e161cca452c8a7114928c60cb862f0bed212e4258a3105592d0e1c28746967f196459f4b4181060bbc427838916020b3259fc5c90bc127de16689f705951e663cc802a967b18ac2f94b3b8d3a1bca59cca6b0b5121c64398870966f196c397460d881e17cc30683fc965b05244278b2d0b512cd632b85f496670cec3994b31868e1cca597c07b009d2cb6542886a96571a8c3a24b29942622fa593c8cb0ff20aaa466c8cd164b233c44f4b23951e1cca590ca8f0e892c7e460886c963b1a7c2e7860296370a441554b1980da0b0a58bc70f030a283a58ac69d0e892c4e0e886d4962305242d44b0f80be0aba586c1ab0c0929060d587050c0a29044564b0b87122a2c584c2cb160f234c3ffc8b90ffd2c164698b0391722212580c85710e6200a57fc851118622b24f6c9ed15dd2bf63888ac4909f020c27a4783908a020c3c1884f09e92bd657a82ac95f702b41da4af984ee1b5257bc4c309b12bd654287ee95e71a843a24af1862e1c6a577c4c309b92bb60e1861c95d7070c30c4ae9870a28fa573c8d910430ed43c0c78110412b96355860295c715dc3a249cf939e21ea570c30305792b7e355860495bb0b2c0e883b295b713343b34ad987020b3256bc65f0e612b562e48661080a177a569c6310ea21c6a3fdc7fb119e1ed2568c2990e091dae45e876a93cb27940154acf85220b32566c6530c9e116c2204acb82820e1c1dc4ac980b60ab252ac05f14a92b1e19e83b48f131e2400e4ac589861da602f84dc8ecf1da43b34ac391921dfc26e489d80be0ab235ac02b0d6a1e74433889c9583080c10385250a46032c067843f0876278255fc3850e9520ce02f818505ee0aba20cc8bb10650de61fc846b08310dde1bc801f06ed2af60b782d705812aee39988bf0f0623344ec4a39837e07da1b7c36f14712ae623984710be5070635f81c10c2d2ade18282da953710b454d4ab581b214ba559c47508252ac62158aad0c2a140c35f86bd155f027c0194aad801610ac555c6151553186435f81c6954f25dc552c50b12e52a8e4bf89010c4e25e2550c6bf0de92a7e4bd862312012a761b582be93ff1afc4ff4a9b8d7a185254cc6570be52a5e1c98a6e952b0c6438d4a9383420b7a548c72f151f28b445f4a8d8aee2a2e1c487489513287c2794a879172214a4f6c9ed09e52a16467884e93d727ac3a24817942621da1cdc02b07361e6c44d881695071eb445d87c894c7120c531486986ba0af23cfc8690eef00ac3bb879e95030d1c1984847908e230c436443187ee10c253fc6b10e8929f634380248fb322e43ec4a7b945a21da53cca770e6529863458a6094ef273c3f94a75939e21222f4c6a30b8e180a2f1c5e30df217a2539c39d05b929c60df861694df15dc3a44a6d89461bd2535ca2d10d529a6130803293d727ac4664a678fe22072532c5ad14c712143a247f191861fc243cc8c310f1298634680248f7721cc3dd460b8d56182a52fc7fb119e206a3dec8bb0f79138e3a4848f0e8d136e26d86fb09c5297601580d30f2e1efe45e87be94b713cc246874494b30dac17e83dc94af10440124a558986137a529c30305b91f6e1a087328efb1df43ed4a518e0a1fbc46788aa949f1a440124a4d8c66292e18d871a949305c410848c1918623023bcc77911821cca523ca2d0fdd2916189871a948727743f74a418ef2220a51fc5730e9128f617e82dc9477164c28147f98f021fe251cc36d004928de17f82de8eff1dfc4254a35855e28ce4258a3190e61fda517c8c3108d28b646788cc945714dc39947d3916e1f4a514c75505670c2438d42a985521bf41594a27865e20263c18808944b108c279848f0c05288e2798a218e9e287e42988b911a528761898a1b8ebe1c6a417c8b7105d286618182de942f1f0c3f1c89b0fc5285614983470555284e4678880942311d40124a0f8b8e1782506c36700491dee14888cd11a61e0c3bd87ef10361ffc15683b5015a0b32505c23f0411282641988bb1049281e2fb85f508ee1a240124a058bee17d423b841293f3128c4fc4a038b9219643274a01837218cc30c49ff8d7a00ca4fec5c90cbe19324fdc8bf1117233c44549f984ca00ca4eac70b13a927de044808713e920064008887914e221a4fac1ad035e274e4e9800493e7014426e487d8efa21f24f8c083059927be0d582ca93db213c4f5c783108927a63f782ac93bf00140c389de93cf11bc01249e58f2e1db600e876d0f15278e34f86048ecf1d9c00249e1800a277e00e876711761e224eec8cf0ff5276e3ca88bb107d27661c9874693af19a44eac3510e61113622683fc93a700ac3b588bd0f2d27463cb802a939f1dec46249cd837e18624e5c18d0581) (ReplayFast.packedGroup 6 0x21b446884f50b521d2408a8395070a308c6054a8385262ffc54189891206260c4c88c0912be26142658c25107a30a62e4871d131930964c284cb10a2234427a88cf00f6306449a4a8385262ffc541890b135a265c4d18533099630945178823107a136457785250a460fb402f8059019a116461484f3185b121c615c409104a20b43b385d3084d30a63e38a8511ae21ac3a48395070a302a613c39516bd1ec63d88798984b132c29987d710a221b446884f50b521d24467807b027a04541ca8385127a259c605830907c20bdc057871b05c209a430f81a103bd2a0e4ba8a831201308e05585149843233c60ec83d11a12a0e5ff8973150625da60cc30905b92a0e26282930a663064428886d09e613d42d385a90902045460e82e905e60bdc541852510be212460f87a09507045406580cf02962a0c0454c1d890206142628c1d0b96173460f8845109a20443fc85250a462d7406580cf08ae303a60fc5cd0b96171c5778059182930760c284c505261e843e2870510be1dfc3fc85250a462bbc4338b5d0196115c02f83431837052c3ba87cc983314cc2628293145e1fc4411883d09b22bbc43385250a46171c2e585cd0b921014030805f00b2033460b84f3150a21ac2d385a908fe20e60a5844310721f3260bc487182b109c00288309827150c20284d8982323b460588ea981f0d0c4f04c0d8f92052a605c4c50a66169c2d48a630f1e1f340a580e901e2149426e884910bd30261c28867148e1d22603c7bf13a130164e88c03906a110a600c4cb09e9219e19e886697ff2ff44d0857f13292ff62b9857713252fee14c82ca97f30e041a083b297ef12b425589e497eb01cc1b482be97e7020c27c4bf19282197c49e4bef9266233c4a44bed825e056a5f5c25f04c605d224ec4a1093a0ff25f4c8e1119e237a5f3c1490b552b7e2e78ade97cb26c429b89a697b72e1c5ed4be3870a0e4c4984b878e92233c5c34be1919e250c579894097bf2bfc5eec65f0bbd2f6e4a38a8b125d2f662e485de917722ec4e2865f1375233e1c987488b2f00b42cc45958b2e00bc2ca48c3826e028a45ec8bd11f60bbc46d48bd85f20bb446f48bb8cb619a44dc48b9935a14dc4d148b7927a229c48a48b591d6020c49c48b3932614dc4ca485790ae1cbc3988347124614dc4904875800e21d2458cb310e5e19a449248af868e19a44538a770e6122b601080e289e313c4167485d82e22172455c8dd061a2452453c1851429226e49e830d11dd21d6036887385820afc11a819c90af215c397486785260bcc0c282aa90c30e0417683b290bb08ac0cd485b85320e0417681ab0596297c1d9485792a214dc4a748198306283a2f4c6210bd1007640c801c800b206400247ab90321eaa015c86700551dce43387728f1f226c3c7477591361dd23b8c89b0ee120e644d88388edf22dc3b747b1916e1ec23d3c8b70f4d1e1e45b87868bb322f42ec4835917a20d23efc8bd0fbd1e9645e87a48fbb22ec3ee47ad91761eb23d0c8b90f4120f646188ac9047230c42e480b9186202a3cec8cf0f392046467885a844f208c11341279046049a3f4c823102103f643980fc808f21cc02347e790e621823e3c87310ad124645384908f27229c3c94705916a1c123e2c8b30e091e8645787048f3b22ac382479b91621c122ecc8750bb1124641e8490844f1fa411347938fce089a093c7c7024d03f63e280fc808f1e84023402b8f3a00aa3c7c79b005500763c9801c8f1b1e3400e47758f1e0072002c77500091dce3b980048ee31dc4002476f8ede00125aac62116a91dee175877a902f171c40b49d78e0e275a5e1c70b17852f2e3858bca95af1c1c56b460b8b9e182a5c8c62117212f5e31c8a4a97ab0c1c5b94b318e162cc258bc623162d2b563868ad4942b1c2c50a4a0b862621a210cc21914152d8e2358b6297a7052417a83b497a323343a34bcf82ae0f8a5e4c4a5092e1bd224cc6ef09321bda448c8a711211fce45c87f2911b230c446479781fe0f723c5cbcb0d5a00ac3cb88bd0f162f24333866500392f3602980b48cfb19ec33e80248f2b1e540154bcb8a960d643994bc98e621cbc1ac83570a920072127c251049e0b2a5e3c399178b15f43a44bc380b60d6415640f981f20ab23c8c01d10ce1e425e0c57f099613ca5dfc65b0e612ef629b89849777170c37b44738dde11cc37a4bb984d207e25dbc12f07c12ed6460885097672bcc414ca8f166d1dae3b58004880f0074203878d116e20a25d8c703109d209e45e882690a722e442984f4975f185c4c54bad8d3a107430a4bab919a1b525d4c5370e5d2e9e04188e6974b287c4274ba388de1a5a5d0c6ab0e89276e25889db00552e7e32d898c973b09a40d081f697370d741ee4b99825203fc0ad4b97802607e2592c6390e3522065928880972b132c4c24b938daa1cc453ec8c111411a563448a7c8d271a4c0118694905b22ec4164b918b8e1a8c3024b8f837e0b6a5c6c62715f12e2e14c839306612e264ec8747170f0e1449843a783860b8a1d2c3a7005a0e925c2c8c510de152c39980f30b512e0e1cc85870e91221644288b911a61d1a5c0c0b5029225da5bfc42f092a128c3784b7d86721c9412f82108ac3158c2b0802496f715742af802496f315d42d6848109e50dd6010802306e92dde09c83a896eb0b0415e810900ed)) (q (ReplayFast.packedGroup 6 0xd41578991135626d4496899f0a660a4c3d58749119e0e144a2896f18160aca3d5c4c311a6235c4248a87185e1e8229dc8710b4d0abe4b985db17fe313c38e82af125224744918921098614cc29d88d311a2235c4248a87104621c426e84d909e613d429185250b5200dc1f3843b019602b420480630f5620aa29dc749119e0e1448a82b312310abe149871d17fe0abc2658c2d130e26c460389af0e360b9456e88d310921fcc3ff8a870f4213cc27a85d50bae107430c81a118ae23b402f807d15de0ab43b3853f0a760d0c3c44c5785ca0c3418e893b182f2f8c5fd4add8e92233c1c2893b05662592157c293130a241c4d384c30e360b9456e88eb00be305c46988490fe6137c1578c5587fe05dc2fb4c178e92305c1c2896295bb0b941498323061a0c7449c896317b62f8c19e88d311b21fcc3ff878115ba2d72616c2930e3a2ffc2658c2d180e25f2616cbff064630b43e388d70e36145418e830d17b530b626585db09e610746168c410c321c6c1318515061a071c629c00b02de2812616c293131614cc6168749119e0e1449f82b312d1313e48d8c4f12e9314650f8744989f25dc605c4cb052618d42ed8c451816313c2794c0b90a21f1c51788d70e921d141c286a31816263c02f853309b9313e265897112fe14cc3518745185b234c46b88490f4221c46164c0b8f8e2a1446b886b0e921d141cb83950d46302c4c74035822a00d44c04c4d94de2f4c625c78111b100d648d803512ed312613b82f307653116316897a806b2ffc01a897298870ba44f74035806a25d261fc2ad06622f4c1da80e90072044c5d2c0d300ca1e9c3e0477187260b3201ac29309aa132c01a8ba511fe0e1419e8a6f11a6234446c87f3150e1e84405878109e613d4197833117a60fcc0b680cd0196033c3b387710f461ecc032808b05ce0ab25d2c71d121e301c486862d0e36144418488db11f62e944674c078b9e1aac41e8aeb91a21d1201ac4cb0526135401a838505e60cf453788d311a223643f98a870f42202c3c08b5d055a13cc27a833117a605e401b83f3019630e201acc071866173c2ea85d7188618b438d8511006a1a1461f85f3081e1044272874106de08d4190819b02de2bac30b8c15894610ba01ac63f099600d427987c711ae2bcc5f0830912d900d631684cb083a310430c869d04c61d1436288d308fa127c5438c0909ea305401a808700fa00340e188de9887301c2e7897a980f132c14984d516c220f43ce87c5083a214443688d10fde1f9c27a87490e8a301c34e81771882310c61f8c450d46311e38e89c4988b1c744df4c4395e61aac61f89c0988318b430a4c3f8d0a30ee31a85f49813103c1fe411592f20c8c6048114986f0e5c1ca89e498132ffc6048972986326741848c0f133130266048974982f233c3a28af312721aac4d48309134a303e318871a9813132c4bb8c0906fe30c449689130526061453788d30fe62a1c3d084f50b96173460b85390a6a303c28888f6986330c448d466383060cfc13882030cc530c61bf84cb052630c461b81850b9a172c1bf84cb14de234c60b87f3150e14e429a84f5181e30ea61ec51111c530ee2e48511187530262658c0911f224b461e8c3f14de234c46b88d9150e1e84438878109ea0a6403d891505ba0b9418488ab123202040a485ad16f20ed41dc833f04d61e542d4845f01f61e2261fc393070a245448c83090e3a1c6c4948c3f11a62a1c27a807b05b930fe3a28af30d5624ac3188926987b172438e89289833033c4f04c0989960a4c6048913186e1f1441e87c711a213d43a488cf00f60e1447d8c1911fd30de2e48c358e3a243a604c293099630dc6048a6f11a61e8460bc5cd0b96171c26588d311a22a1c41184f30a4a148c0678c1698130a4c2658c09186320f44688748981314d429c81850996172c2e68c0914de234c28887f3150e23dc27a8c0f85ee01f46078b5c981317242658a6f1812234c54384f500f630d42e48c190a2230ec4278c3098771c744794c37830a0a4c26584d5186e1e743e2883d16c221ac3f787c70fce234443384f5180f04841ca8745091a1e3c3ca87a90f9a30ec29285a90196301a61dc2930a7214d43c4834305622d7401b82f700c930de61b8980987301943b387a2986f17246194c358e3a25aa619c71d12f930c638e8940980f0c9c0a582f716b9045608a837f180d30be43884f3185b30a42d3485b84ee216a615c409000a20aa614c3f30902137426c805908ba30aa603cc0712913096149883c980f2ffc6038989130a260c48e89910e92132c14988d318521e82603cbff12e625d42618c07135a249429982930e92234c4688849150e1e8441184d915de13cc1f9852308b201646164c078986301c47c89230e9214cc46988d111ae2124543882310e2136457784f309ea148c2d48405080603c401b8c24980f1d2414984c311a623444248a870f42208c27989770a66148c2438c1e950720444458ac10c9d045608a89488f27301c06846638cc61e4a196c30d0e3504565ff8a83123a23e449189251242247c29984c5022a28bc41184d90a4a148c2028403019a032c0678c2509e61f1c46b87490e8a0e54196848913a220f42e6876a984b21e42438c25107a0a7c3b78c17106e1e3431184430cc62062612c5c70b9a305a08ac91d1246247c262853310a2) (ReplayFast.packedGroup 6 0xe541cb837f068e32940c0821f0a0e30c427c807b015e075c0d082e2994b0a4c3c487910f1a1ef43f6889704f619dc0c28507186213e4279807d015e133406981d70ede05a41994c31986225825e6c723131901161ca83970f1e27443e180448ccf11a425d4601872a0e4c1cb82930af615dc2d0878f13a21f0c3d9876d043a0ccc0698cbd179917f628b8ce90fea1df43f788c5166215241a387311796234c4068385072a0e5c66e866719b21d14022cb310a920d1c3988bcb072a0e5c149876d0f16060410e8675043e0ccc06980450002000c3ce85d90bfa18040ec4667872a0e5c2bd857713a21db43338723194933b6473850d130533a64628ce899d71ab410546298d5609ec0efc6290366077a674c8d3101a2cc42a48bcb072a0e5c149834716ba325467081790eda1e4419989d10fca15ec105878b0e89339e5ae8c9502f22782671c4cf007e13d2670c293192a0ab43ba80390f86034a66cc8d310de1f2c66c89d099bb234c43787c30f7a1e3c3e4857b19b3298c0a585ac9853045c2d4484d852600d41a38c2919b22424426802719ba0bdc476850d132a130c2c38ce10e913376149834719ba1d2446988d10fe62a1c460880b055a2cc4198805f09ae046c47684f50a1a265266ec293068e047c2c38331132a20343f982ad00be1434476484d9212145c1498347109a337417282f711da14344ca84c319c61d1c46988d10f4223044058731065e1914672c7231361338e35486b31366303c4d74cdd85260d1c6718cdd0e8d338e14983470d521acc12589b3135e0cbc318880d0fd21fcc4658b5d114e1cc40bb8b3513592136484851705260d1c66f82f711da14344ca84c3109a338646988d10f4223044058b310e620cbc2a6854f0c8a05b410e87910fca082a426ccdf05e62594174893b068e1d1c271878f00561e543e187e50c962cc4398854d0a9e1e2433a89ad109a0aca325c293118a22fc3f987a110120cc4197816d0c96082c00b818101a601641584cdf85260d1c66d84e319bb234c46887f31182202c6448c9516620cc42a68cd50f7a1e2266dc293068e1e3c3ca87c319b62cc4398854d0a9e1e24513cc95043a289c3f74cdb8526231445f87f3101233541984cd98a8a2cc445f8a2d0e9215ec2be8747068e0a4c404832f04960cc446287f31092145c669878f13a21f0c0698061056213740b28cbe99af01841584cd585263224156805901a5334e264805909b930a601a8c2912ed3346443879a94b7161452d4a898b0a2a2453f4c299202333c17b854516620d1c47288bf145a23244388ca9118a2a1c3f9884907260a4c61481850562016466885770986309c27a4c2999a215dc26185a709e630a43ce4cd18a1a25ca667c5451662232443888bf145a23143f98849072a0e5c149834716ba322464a82ad02f2016466744858b521d142d3813d090a0f741f0879504621f241be80e70295333e2008ca98af632a2200c79508022742666c5c91251332e49586a3124d332649486a11255331e24c84ba88031e24200876a998b17342e5876a998715dc6474cc193661a844d84cbf898e13243b54cbd807e023a65dcc410856281265cc1a3196f1e544e887990ede1e246088400996b05cc1074c27872e309a659c39f006532c6043876694cf0cf45334caf995a140c2c88032995b10b40194cab87da20f2200c4c7080213623d8c08d007e0cc2046c2cd049e1ec40464ca994c6169a653c01d10561022652c99b0a1a23ca651cc990e9132863518968942f034c50b820a98db259c63686350d4625b264fc96b0d4225b264ec5c91335326e18e830911bd32661c2895c992f068456f4c95868606045ae4c918f821f0c3f1820b19221dba649c6350e35324626385d50f41299e02f8bd314ce0ab2647c4c309e9323619e81410769322e04188da99130a4c1a280610559321e15680eb06613216327845b0ca5320e3df87df04160ccc01c80d2990318ac2fa4c7f8cd612b43694c65830a171c58b86b318c931f60a585aa98f706142f14035806a31e638f8980987f23643c088d11016234c3f98293070a0cf461f4a5d849629725d2c039174931de6178330806b00d448d4c7183562c2a61ac6b70c2900d601a8976985f1fa446c4add95ba1d14426c62d0c6a26bc35189b2806b30bc01a884d186930462a385430ed921366088991135615cc63b8749109a31c263bc533098a234c424876918e3143447b4c1198e2318c6084c7587da1022608c9750e8a1d241c28395072e0a4c4b884c50a6621342868c110e3a21bc43688f30f42208c639c6490a45213629984c505260bdc02f8769108a213440887f90a4a0c9c1564a3580be28d43b44c7192ea234c4248971098a14cc3b48c6a98df0bdc4724c6d92ce18b44b44c6b8a1a2392633c4c512e130d648989070ae6240c29984c518ce30d2634c05f11b5319e1498c07121a319c46988d10f42202c4118c610bae2b0429285230196033c066843b087a1dbc3c6879906860e541974c6795e61d244678911070a23ec31882b311fd134e269876e98cb17944e884650ed9318e2b9897498c31754268883c98bf052c2d74c5d835206944e94c5b8bee17cc11b819a98b32ae425d4c5784ee0eca627c09705b930be2838034985b06ac56f4c0b819a274a157c95d061224ca08ac4190f1100d65ff81150bb6))) (q (q (ReplayFast.packedGroup 6 0xe4c4f84ac98196149227dc065000600dc21384fa94cb2fdc63e45ad8b5a117c2d44a5d87e613ca513c293067a2f4c198880b103903e614980f88a13238c284896091130a4c1568331065e016408f8a5c81f30d1407c486388ce1db241cc9d10fbe082a403c293068a2b223ddc29314cd1eb65fb8c5e8ee30d24398821d065d12161cb839513a100d601a891a85f70a643b840b1870a023e1a0803d82920ed201ac03d006a023c2428909120e14dc2b987c116620e5c1c98395070a231445f88c910922a1c4088a2d10e20bec481851111b6141c2d489050162300217dc5730e8a13143b4852309121e5440382fa890b023c01e803505ee12143dd89a111da14443d689870e9214f443147bb8f8223ac41c87ad0cca1eea431ca8f1661121604782f7007a0a4c01a8397072a12144d088ed0a221eb44c3853d098a2cc446288bf0f42204451685230a4a1d1424480cf13a2331456e89ac890b023c17b82f305ca00f401a81d7090920e628888ea890b0e541cb837f06461cac3328b31118a22fc4648811145a21c443185730e8a20e4242895e907315cc4248397052613143d085230a4a122432483f5019613642d485a708ba20e2431c96311d612143d6c50d17fd19962a28bbc811f00f41498035068e023c48489070a6e15cc3e08b31072e0e5446288bf11921fcc5438811145a21c45ae82ad0e8a1994481851111b6141c2d48905015a3002332c4c500b21e8429181670cc9023e4bb803d006a023c3e085fd0f5a14444758491109b1d2446888c10871023e04787f911961fb659887cb8a6e25d2047c7ad070a0e541cb8293068e2d7464a82ad02f2023c29b8573166222fc4648811145a21c43e585a500a61f223e5cb31119221c445f8a2d195216a43ca80f11819023e26a8ce90a22023c47547c98ae632a42d389d10eda1dac22b84d10a451eb614983470f5a1f044c28545166222fc4048a2d065e1d1c3a484e3049615f466d47c18a6e15cc3ddcb310f5f2a3c3a447ad87260e146678985126a257c29b85731662231445f87f3145a229c3a28989056618b431a898b0d46263a0a5c14b0f2a1f22332c48907ea274a08dc11b007e034a323c11d19c100f601e89768c0315443ba8862807b213401a803d0c022402314c02704151806149834712e2180417b86070e92234c46887f3150e202c198832f1182145c149834716622f2c3988549043a0fc613d878d0eea1e9c3e183f08c0f15dc13d46018a2e0a4c1a385fd0872231445f87f3101228b415683310e9200e42be80d30f821e9c2488064887317f4149834716621cc42a48439091a1d2446988d111ae1fcc405887116ba0cc419781790eda1e4467088410fca009c01481130416196c300448d891a17f614983470bf9180625885ac87e3338c03280d30562046c0bc84f909ea0fc43b745fd9796231445f87f31012321a2d2cbcb14ee2f0a248c57b0afa0a4c1a3848d118a22fc3f98809145a0ab4198832f0e8e014c52e448d8af615f4149834716621cc42a484390eda1e444e88897091a1d1c46988d10fe6202c6708330891b0a4c1a386af04961aa41978677101a1fcc45344398526289a01ec03d1201075646488710b51022e3d787cb13a2052c21c404189f213cc020808a807b213401a803d03aa0bdc0ebc51111c9075601e82f705ca239c28689830aee0e144af8393072a0e5c1bf8293068e1cac19181d5118a22fc46487f3150e28b44388745090a15242a581d703020ac40ef80650f461eb43ca808b091a13e20efc037099e13d20ebc76d03be27420eac577070a257c1c98935072a0e5c1a38b3117961cc42a481d50eda1ebc3e58cd913a2052c54381d711ae21c421cc5ad16f21204267808b09f1075e3a2878b1799075633a86711312263c0e9c635056501160c082b0807b145c022803d011f0d1c14987f3055a014c5e18b5d02f2229c64a87d9072a0e5c04788c7117e23244488809145a21c405c874503a633843c483330fba33ac3ca41d38e8a0e141ca8393072e0a4c1a38549195216a42d3802b13a202cc5fb87d50fda22243148c8281730e541cb8293068e15ec3a1879913a21dbc3b68c83087219942ea864c811f0d1c14987f3055a014c5e188a7192a2d741c2839507260e5c59887310a9233843c4879119ce1e5444b857b011e0ccc3f488d90e8a1e2c3538676811f1fcc5e185490f121e542bd87dd0eea1ecc0bc8b030f7202bc10587a10f16196c32384cd07e21d1404788d50922169405c81d303aa181c4b88507186224da01ec7f3068e0a4c156851703ae2324438803d0a9603c42d4857719da09ee283851111d100f60eb88c910e222fc51688090fe632541c2839507260e5c01e81df8af632a45318549183616b201ec3470fe62d740bc88a705260ab464a87d90f1e00ac3cc89d10f521f343ea87ed11121e1c3b68c8300ca052c2a4803d0b5e1e845fb85cf04f6003c0ef41d7868e1fcc5ae817905260ab464a8385072a0e5c5988bcb0e62152467087890eda1dd43ee87cb0f52052c032803d0f2a1e842bd80af0666203c3f4887111b22992057c6450415011628b880d10de23144698ce90fea1fbc3fb877d0f7617f45988549068e1cc45e585170c021d1454283470e622cc42a48bcb072a0e4c1cb85170f1601145318a7f091a1a9c2d68bcd015e1c8c4a040af870a) (ReplayFast.packedGroup 6 0x33843f28628801f0e14007895c802f0bdc44e400f8ebe003c2bb8017003633b42b9857703660a4c1a38b31118a1fcc45f8809109215ec1ca8397090a1e643df80e900b20184069833303b6080465f876f0f420fb426c41db96620e5c030857b072a1e3c3e688c910e20e143d641b398be23d2074c2b102f232fc26e401b8a8a33b200cca770559005e14982f70b4a15cc1a380171662231446388bf0fe622444048a15055a32541f8401785260bdc2d287430af615242a2859f0dae263a007c393068e142464d85fd001e14dc45f8a2d0e8a0a4c46288c910e220444048385072a0e5c00b84c515921e8429187b30c8e0fd4324801b1806121200bc7450fe60e141ca8397131e2bcc35380e8801f17f44648871117e28b43a28809118a2a1c3f987d9070a0e541c98397068e0a4c00c801700360604022860709f6016432384850eee1e640a587bf10861e1c3e985ab01a6003c25883330d4609cc36882010366076a27dc39507260e5c1bf84fa8c0f0e541c9839706fe151427dc935131e239c35386a3090a1ddc3d28831189e01944c184cf09f500662fe88c910e222fc516874505260d1c46287f30c0e25c43e4801900c20ac40bc81850fba191c24247dd9092209c65f87a118ea13823e4c745070a0e541cb87b38c8e29944bf46078a96181a323c6a712fd181e2a48545186e1a9c4c745fd966215144b84509872a0e5c1a3829305ee169428488c5117e23243f98809102228b44388a15055a32543a2817900be014c4c78af30d4e121461b8c830a821f22284c29305ee16941ca834716621cc42a485450a6e263c32d8671186e1e4435387e50e8a234c46887f3101610e650a86470f65010651383470526135402086070ae615f42bb87dd092214242fe8439118a22fc3f98809055a2e94198450985e61422248c29305ee16942b984908fbb0e1428389608c0f13543038c990f821d245de8c3c8c0f0bdc64c87c1109902e626684f28083289c01a80410172181a3e5c7231335123613986710da902e62be85730ebe0d1c14982f70b4a25fc05c848d118a22fc3f98809055a285464a8331065e014c0bc80d30f861f8c51687470d521a8410540b985ee0a4c2d283470f962cc446288c7117e1fcc4488809055a285464a805302f215cc05c47cb8e860a4c17b85a50af615242cf86d7890a30dc60d82730ce21fd445286d687e3014c0bc80b88083289c02083f111a223043f643f18fba1d143538749072a0e5c5798a27008200d41f883ad068e215c46288bf11921fcc40488710f9603a624287df0b5203a40a5485786462cc45e588570a9222ce3388c368fbb00d43af897e87e31d7c1a3829305ee16944bf83f111a623443f98a8711820ab459880530a92141c4598ce7099a29743d043f18e921d1457986a7072a0e5c14982f70b4a311c3f98c9517ee321c29b808b96622c7c2d34041806a1d7c1d68a270fba010446988d111ae1fcc54388c1101621c460883470e6219c459885491796145c26a829301160fc4198408b868e1cc43388b310a922f2c13d839507260e5c3b6808a9823144447a4041808209ea074c017052603c407482b10f670ccc0bc820a8083233c3af897f0e921d1435386a318222a1c34e8395072e144438988f10f1e1ecc30a841d008130463a286a70e920e541cb8347118a2cc45e58c108fbb145c01a875f144e0d1c14982f70b4a323446988d10fe623044058a15055a325459884390e6205e40298549072e0e542838ce10f120ccc3ee80af041620f432d899d099a339a646ca27006a1d7c28b874512fe1a9c5798749188e1fcc643c2f7142a05e464a834705260ab41ca83970b4a12145fb8c1b1906152429d880e988f0e541cb829305ee16941a388c51662304639887950a9219c43c447bb85ea1eea513c901006a289c60889809863130c2794c1185261d543a88c11186225741c2833d05e609dc1d9881f103a206c3f9880b145a0ab45ae8c9506621d243a384e301d605e408f85730d521a8464189d098630a4c4c789a912da321c2b984c50a660e1419e88d11016208c1978ac1188d304628b8c31194a234c46888d910161e046468cbd12b929964e8878f18221f345324c8d8fe60a4c4c7896d070a0cf41798c8d07660ab45ae8331065e3254135803902f2324466a4ca58a2e0a4c6528ca30afa25741c2833d05e609dc3a383b30d521a8440f881d0fe6202c64a82ad16ba0cc4197803901d605e450b4ca592da23d41c28a6f18bf14344ce4c3185ee329462f82f7193229bc3a3869d0d4630c43f9895d067a1eec4338b5d1306262c4c481770c5a32ea618c81f186132964c7896d070a1eea513cc79144e2602630c81110d5306e17b8807192a1db2513c4d5006a1d543a88a27194a234c46888d90fe61e046308c1b197b0e14624c33d189131864058293135225b41c2833d05e60ed41d982ad16ba0cc41978c95028e09ac01c817900ca1e8c3ee876718c2082a652cca5070a1d242838bfe994b306c01a4c8793522ba44b64c7d870a1d22513c0350eaa289c62fc8d90f0230c6600895c944f0bdc3a8875518620a4c3a4874709c615cc2be896313520cf46008a270d52207c3c787f30f86201c156805301a501161498343008930c61c28c1b8eaa2572606c6790be52b2629c8ac898030e145e1c33d17a52ef61798c3e95bb)) (q (ReplayFast.packedGroup 6 0xfa42204ba58af230a2409c77510260d6a3e6c6270f99290634f85cf14812d561dc80f30765117e22e845f15ed2d4e5a983b501ea03c45774b5381f603dc57742e183760e7c1704b4987120b2a59fc8c10e5e28bc41e85dd09b12cf62e585cd0ecd2cd60fa81f904aa0a3a0ecc27703b12c4e3518b9295eb1c4c2e2486184ee2182532c7110986017c57a884e94bb05245628847908e16a2304c60901023172527c40508062782519c79d117d1cde33a83530e6d289e34186810049278e03882be93bf008400f86989167108421189d286e70dc41b98024915f0b3444ec8050e09212e261805f1096137a440c69d0ddd214e1a0885a8413091c0b48208907f065c2fa482787120a445a989d48feb2e3443c88a08f9b1c3c2e487cd104d1fae0cb859f8d061a0415e82c10212009227dc17f13bd12be3a381a1169109e638383570cea1cc2121c5cd052a20f20b1c6690e0e171c31086a302c61d1c3a28125048609e4301881716aa220c581846310f223044518a0f0e621b4c07d82210f12298c3ca42798d46058c3a382430e8a18842e386690e0e09e445188a110f6230450785df0e5e1cc423180fb04421fd2212c30305b509e635181630e8a122c3a38243024a18842e386690e0e1b4c3ca8777107e20c413c85df10fa231c397845f0b3e12ba13cc48b07ce11742128577095d058e35186210b8e19a438388d311a2235443d8b031182229450785df172213ec39787310daa08840b18463048203ec3b687910fd61f3c13c89d503111fd63b687f484871a8c3108669049a090c5c888810da920e61568a3309b9028609880a08feb122c09289d08fc70b3412682ce8f5b06fc18581f48efb014c14b82ac83a71d7c0e946cf97ea2832365c5cf13c5190e2f685ef08f516062c08a7e8c031adc30b45d988222cf21efc57f132d0e5e14383de8403131429240f98082240202cc1650436082a020c7ad09221674020897f00b2144c287850b18de0a4c1a3897101f20e5c46288bf0fe62024516801706621d1c474811f0afe08021cbc34705262cc41cb853d0a9a153c3f7801711d2161c42943ed81de18021cbcb310a7a190a08dc177166901664bf80410b3a144c2878c6f12e203e402c87f911960fb202cc395072e0d1c1498c89142a0ab464a817900b222741f68a75080103e62c28aa681d31c8c4b54045901a234c2ec4041868e0a4c289850f0a1625fc020874911a623443f98a871182202c59887310bfa0cbc198866f0cb603bc3ba87c3008a0bdc47388e90a7a046a022c34701de1e443f28a1502f2082c0138ce10a7a25c2020cc6f07260a4c1a38671115e010446288bf0fe628b43a286a301d2005c02288e881d326244af893513161d843f1404192e22cc429e834716621cc42fe865b01f219bc1ca889d00821a9c0748c2f0e8903e61ca8397052603e407787f50fde1df44048a2d06661d1435386cf0d9620e40bc816903b1214e1a3829319be338463b87c88c870d1c1498809145a0cc43e484e3023e336a2ecc32f0c861d1a08dc11b191d011602084c307261d1457986a30d4e01141f68059118a309c42943ed966217f444e4045890a0d1c1498045056205e40c2889d1662231442487a109c20fb42ec489d8a9e153461b4857917e204429147e98fd2232a3d6c7ad120121363bf87c490870bd444e48338986240a3d6c4910f5a26042ce8aa70afe1fb638f89748f3f189c41345898f3e16223e0c9d912651eb624887ad0f822574338c2f30ce11f06149896d070a0cf4179874911a61fcc15685130a1e1f023d6c49112fe260414987ad15461c743f688d310f61fcc289850f108626e447988331319210e4bc8827830a2cfa3f6caf312f91eb63b0871d0fda234c38e8293104e210c287850b13061eb44cd8999098a301a421c8d3104e1c74149850f12fa25ec60384c312e1209e2ce8aa705261d84316871b0a261ffc1d682e5055e2b7447247ed97c21f743f1c62d05651f763a28af30d4626fa3e9ca7b15e51f3643e879a8f930e5435487468d1f1a3c52747c191ea017c4c747b38b921e723d6c71f13251e1e2e7883c8daf007442146d18cb2177a338c3850ce2312c3a44671867a315a325c6030dfe13ca323c2f9016118a62fe86070f121524337872e8c0f152c1a587328bfb0d242d2c6710e6114265438849191e02b457744fb972219a45898a0e8923003c48d443985f205241dc43f583562fea0d2c5d3034a18121f8c3f908d6105201ec3850079092e25684650da502be0b680ae83b71fcc15640e98f221f941a38293087101061a387ef0ff228b4465874516621cc4353854d0a9e22ca01ac66f0da5003e0078976803723043fe400f9202289c1a38293006a010400787c100361d7c0748545166222fc4048a2d06621d242718747023e0802074c0e90f82257c1798c3f14de33b2074c347052603a417b87c112be124461f874880371f041a381db0afa15ec00d8545166222fc516874704030a4c45f8809065e092c19888c50fe600ac3c789d10fca1f0c32584c9197e034c0bc8cd68037006c0ed857719d9076e1a3874911a2230459887310a8a19944c7865b179906ce20985f880371f0400d84910e9103a62a2801700c329dc598401b85ee0a4c2d2834711a623443f988c11016005c50a8c9516621cc4198832f131e05e42a4865b0f22) (ReplayFast.packedGroup 6 0x2b5604d80e1009d1f7e0e28616843720f4468874e81fb2c845ac40578a8a2d644638891140627f445f8811114a231443d88c90cbe17246698ad50bc21b4c36a840302ca086c255823f17ee27443ef8835197e1dac10c8441019e015c564834b0b4603f26cfc761124536762c680329b37349c6ccca8f18f9350e3558d428d6b28b440887490e8a148c12884890d69365e0e2830905b52f762e48bdc9b2b245c14c89149b270b9c56c4d918986363e519872e9b1b254c0c288fc916f22dc47d4d8b85ce0bcc47d4d8992b219a44a94d87809a038a6c2c919122a237448b8d8385de0e040474d238c4225fa674c92b19d2249a332c665130e14f44d04cd184d207c258eccd11639211e0a488470ed106ee0dd82da93ef130c5b087050846108440289f69487290c4f84d17826a27e2683c263006532f604a8032948318945204041839e0102007c2a3001d2f7e1778d2296b71c4465e4a65852229923cfc63f17bd1b0e1758b5a8d831c3c3cf45698d8200c436145658aca00842b44c1f8df2307a67ac70119e92cfe3868b3e99a71c1c68b4a5d8e22297207cc2a301f128d63888a3490971c44425482785ce209a532c2eb14c91eee38887ba97bf1c1c5ef4cb58b92341a587c711161d2b1617a8ac486af1c2c1ab418185e6060239bc7070e6d176634385d884871c3c12147698e221da200bc711002d2b962e78ae496b31c1c5ac4c898d561d1a62fc70918bd219e3888cd2860b1c4464442e18e1e219a10ec30505c102be10e80ae841f096c65a417182e2083a050c04d01410e0e02683829b032644661899e9aff0e4c5fd4d7d8676014415f4d7b800e064c5ba4d798ae616a258dc2e7163535de02884da9aeb18dc41f4d738ae614dc2d34d7182de18626b7c57715e535b627c8d6b943e29ba6b4cb751a3a001c6804d678012038a6b2c6351439358e1a38c269ac3017c17582ac9abf0d044304315862a0b026aec70b068e1cc26adc38919e113c6278884e9ab305c40ce4d5785220b3a6aac00b085d1b6635386d89aa72c143a64d5196461d1a6a7c5450e5d2c7e58f872e976b15dc261854509e62ed439743bb843e08941dd4d4d8b8e181265ec2f51979352e2b987449a9314cc2d44d478e0e197c2e48ad70bc20cec0bb82bc9a8b05bc0ce466d8cda1e226a1c3890b8e188c0d588850c0935064698a87191d2f463508bd1171934fe13587949a7b14dc5488d3b8ae62a2a69cca871a6f234c5464d35800e038a090c749024213d2699c70906aa0f9e2a7873284df09bc1f34d318c5a1c6a697c07b14a534b6177870900be0d441488a431a4534ae040858709e9296e5428a2d14b534a638488d311a2212446084d90e5e0ffc54c4d2786821cc2692c3530765120e241848f0da5348e1c489f0939b18bc4e64d2184ee0eea68fca2d0e913476160804916e9346e09f85a883d70b8c0f582dc9a33197c2f046d78dae12c268bc66910fa177a5abc65b0e122d5a68ac8a111822cda43ec87d118e1cba689c29919a1344641e87fd13e1343e2658c1d193529261ce82fd003e3434080810506720f64392825314920af2686c2fd057d342e1a0892e9a1318ec185871a9a0f196432644f18e0613c2682c92f185a255a681c8d90f020eca680c2df190e0b7267fc10b1566002403b4cf985820af40848cf899fb0d8c1b2802499f70b0415e85f50bee042423b8cf984720092325c72f0e6619bc1a587888c13284c542864b09e613e435886ff099a133c304464b94262a143254cf78fce235a3e1c265075600bc36244d388f2043401244d189a2134a07fc52f0e4e04a407f80e28f1f208c386852304021d24244811d007203ac128878f0f3227443e1876f198a034414f883c8f2714a4291811d01de1e4a122c75f050e0f6a08bc74709c6045c12289d096d725bc4ad8b6b128933d663a829b0edd33ce00e88990ced33c614882e7059533be2568543103133b60a385470b5133ae09a80a299d31a7c4944ce787ea0b2c16681ab010623c21fac99907ea25321f3c27513c902e61f380b8880f230441e872f17960fac2a48545080d338e2bf874499c311ac2284cdf84620a3a66ec10301c5083e115820e878f0dac1e38105057d283e15f82c3062e067240cc5770b4d13ee202840309f5122e27b848b09e905ee507881902f5060e0c1817b82f6278205ac083016901860308a14870704c40514127819a0e0c093405b86b2016c1544cdb8b0a29fa66cc25507c1333e2658cce99af0e840514cd584d20eca549c07b1525333e2bf84f4997b151456287030ed132ee03d837f05b932961c689e4993715fc3a44c91899615bc27a4c8d8a8a2bda3d6c7550e35046631987ac822f045c08c8748990f09840e44c838e1609dc1a88b92849b230440e4241849a09041d94c77960213da63ac29d099220f2637c7090a7a1cca62fc4c50a7a13721a6c1a713c906061a681810555315e2a28b30988f20744608b4483a31fcc3ff878105560b2c0e88c3c987f14f42bf87af168930f61a883b2870f0a44173838701120b32563c2e707022b1a614c6a10e8d2b161a8870b00be151415687f3118a2d123c1c4c50e222b142bf8782984f1c2c00c87309823071c30e4c038d5a1e522d2c399059a048c3a4435786ae169203fc39900fe0b325e6c54d0e5d290e52182ac877b0b041de82c2977b)))) (q (q (q (ReplayFast.packedGroup 6 0x12947418e271cfe1d2431988d311a2067443d88c118f6398419d82bd1b51389e4de89c70b92389a741c3091c3e0dfc30f875f0c7618c4379819d077e0af4740c4911c8e256a710c04b1c411c5614c84c31481025e04b87149cff2bfc70f874911a6234443d88c10da222ec7224e7995fe389c71681631c5d39b6456852e8da326f44e386d11391398645d87308e2b187c1ff871f1c3e39e413082650c3a2bfc016837906fe22b4297856d1cc239b44bc40978e3e387c130826504ae00b40188e7d06f206dc1bf863b0de6106c456875f0eba1c540118e7b0a5e0e9416f819d0ada166415e80970e921244469894b128e256c4a8891711c221245ad48ad882e106c00488ac9cfb11c420d4e7b8042008c1bd4e7987ee105a0dbc727036d396e4b38351124906de0db8e71006609745348e5b0bde05d273ac4fd085d39c609c81330a5e1c8c5b14e5b8e4639c40db8b63005a002c00383ff082a0084071852f1cea396a73bc50f0b3139d60bb856d0e3e0dfc30f874911a6390c4c04e739896191a738c1b716c600b4005800706fe0ffc30f84150042396c07181770a5e1c7c2b686311cde39ae45d8e6b137939be73085e38bc625e268cc7071a3139b62ef88bb1cd7271c32c89c89cd3242c4db89b9127a3224733cb05185939963a487471c5a1a8c7174e638ec61bca730cd1f10ed387e70f89bd0e1a264272fc7811bcd396e72d8e5d827204cc2974e5b806629a412e81749c43040407141b7805e1c9c01883ab075238840db85ef0822393c38f8aec9cb318e41094aed8c72143c109c98112361c2c72a41b7805e1c9c01883ab07523884005800707fe187c20a8021004611ac23880e30a5e1c8c38f856d0b2216342528aed042639644c0863d1c7606dc0c681749cb30dfc1ff861f078a18ec3af86f30a220efc05184e905be0afc0d08e47138e2d344e14e479bb6124448b8d8d1c812a061498a8098f722ec6ae88fd18f6254a710c00b1c4217bc72384470365395e2e786049ca7263c261899c9ca326342e7898a9c93374c4844e479c4217bc3938031005e002c1ff83ab0752391c0d98309004639242b685910b1a1c8c109817503421c7c31c86350c3e260472982bd1ca21c2472ac4911291394e4c0837f06760e446f980511c561d2446988d110922304728870909be2efc261899a9ca326345a6898a9c9f087c726c2fd0579392e4a684c312953926017800b000e14bc07180210825391e2f7803100161c8c0e1841302ea008c1094e458bbe1cbc711ce23131139067208e4395fe21ec4bc87070bc9390646987489c7f21ec4bc8aff1bb60f262f2879f1252061448743c587920f143794e3d93721aac4db4de5862e379271dcaff117625fc3ee88d310f638e66ed8e378bbe25e271ac317057938ce4cf8577136938c671781631c4b38944cb4e2f935e15dc4cc4e2d933a15dc4d94e2b93822d344e24e2981062392713c9c9133e271c4de8991136a196438685df14f635ba57fcaff1372173c4db4e258aee26b2711c5451359388600584169c3f1c1c38489889c3b0a441654e1b93aa1cbc4af854512c9386623884129c2f270c29e89a487230084011837c871f0e3c1c889d0963b173c58e4e15873e0f82278c8510ffa13c2506c025043e28326d0c18d1b41384e02f89149c23026c281418f831e28126d2cda50771306631786168197032c60c4e0f8cb6320a3fac6c10cb21fd2706c3471aba1fa63f483309c1714cc3b44e0988560032703c09d0a0532ce1d08cb29c0b1afc0194e038dea1bb4119828a9c031a543784dff85fe2e3a431c27717251e1617f886280231e140084dfd821601da6fdc1f703ea08bc1474df996ea01dc00f819c9bef08bc1464df5892a10ba6f9c193058137c616082bf10e6190c10f4def833233e42fc4ded84aa0a32601c6af18050c1e1838a72941b01bc15f4863837e0b7a10fc369141903d61a8881f118a234c61e83b513aa2d1410f811701ea218a6f5c22d042537a60e282da969b1aac5a68ade9bcf09dc21c4de5831a0af26f1c03d189634ea6f0c2e10e1e171c5284ddf8c2e305430c432991a6234444687a10652193a1b0c6ab13310d7e1b0835f0049377621d89e483470bb414d81a31691376e383870b12491ae635c86bb0065204e11288128ab7156c2ac80249a33172468c4dd9846a067a029c70b00a60ab2576c4a1094a2bb20c0c76b0eda0a540c04dd7832e20fc2fb847719f137561c4896c9ba724ec0d589ae9ba31c2c07c4dcf821a0dea6e6c0b11b9709346934dc98a8a2d626a7c7091a9d345e16f86191a2e185a6e3c389072625bc505895a9b8b098c0e34dc3800e2864181804910e5354e3518d531721370618182be9b7f234c437857715c615143848bc719b61acc2d38b850e661cbc4e8845f044a1db26dec49b07f611426ddc6330c2d36e604e82e297d7063c5f54db78012028a6c3c1311b0d36d631586169b6714f43974db1827236726d7c28707c536b637786ed050e12e45bd836f0e811b5e2a285770986234c46888d710922a1c460887115ee2bbc279872f0e66206420280f7084619d436b4b1f8dea1bbc2548657163e169a333c24d0fb5124e249866685a70e4c14c82d29b572c843974da98922245a6d3c72f151e2a2a2dbc5b702ae19f43794da582822fda6d1cb43151e349a6d0c1b903e9) (ReplayFast.packedGroup 6 0x2d0c75589509e1f04a42e24ca1994225b2786c2ff05790cce4cc884f11e109264cd884f11e5082e19983310492082a785c94d1e0a2cc2784c351128d1e5e08187969e0f253449b896107020fd2781cf0312953c164ca854513053c0e1a3891c9e033c0449a41af835e021c4594f018702257a77fc545135d3bf618782c09df7254c4ec893c9df33bdc3518943119e256277bc955119e24fa77ac99f132224b452a88f69de72564598892a9de303840064eef8cd23572776c19505793bae49e8163128529ee0b1896c8c1f29ec3074ee9893e2d8a6cec58f1b393b9e4a38389125d3b96617832e9dc701240064ee192c22b8c4b2406b80d6003276fce21058536565b38d949dbb15dc5a64edb933626c47688a6e9db30e4c49a4bdd92b60e4c4a2460f8c1e0e4c5ee4ed792b6270c4e389450d5627625eecbdd12a5183e307893c97bb2f744ab460f92822fc45ec45e592a6255c30785c90bc93b564a9838512cd3b4e4ad838512dd3b464ab838512d53b3e003819c9d9b0e044b34ecb9d3e1ccc5ac8b709d93361449140978e4e025a763cec70d461a844df4ec793821aac4e24ec586260afa761c63508293b064cd85771361327664e89969d7f267c49689450d8623da75ec9410cb6250a04bc723012d3ab62728ab29d572b8c4a64e418aae0092367cebb1c821cba1dec9910986267a04bc6cf0bde025c23a83ff1d560024207871f1d5a18b431c83bd14823a5a1dec53106fe3ad41de83a506060c046b482c106761434028836186c23ade4b8870913010d861b0873313010d8646288bf109228b475b84e109861d1c1b0899a9d6f3adc4c64ebb96623ae64958b3712510c0616182bd060201da1dec3bd043e01dc18882bc9d6f32244c54eb5821604341614eab812e13947554eb393023ac6385891a875700bc1d54eaf929a020c4704ead8c6a1b3a755cab3012d3aa61a0895e9d4f15dc6d54ea5868e0d0448c4ea3809e003274fc9530fb6259a58cc21f057d1b3e04b84e50d9d0eae01883aa90b7256c4a2896f1386272442d89128d9f025c218c4750835025e391809684bb33f416140978e4e025a0dbcb051911025e38f825d012e17bc0db8431081e10440068aed043e2c62260c2fd0d9e0af2218c25d012e17bc30f84c10c6a18b431c84311d3e12ec2c58db09d4312441e2895a9d3f15b41bf83ff06260af419d83bd00a231ec2c5897113023a76384874911a6234442488c109be1cc4743ce5309863a1a63dc74911a6234458188c118f638e44998e0d0e1226344c58c2d120538e64e38945138630b44894e0d8e6615144c68bbf131d10c671c83ab006210c45b1852f1c420ef40508db18e2a290652089910e2224b2520c70b0e12247238aca410e2a247a520cb6701f2255c725892f12aa23f452089588e2b24ac48b89151252247447c8715124d36a61498e0c8143140c28680a09a0b255468288fc898309741cf8e39012e17bc0db862d0c72072474c84c11b5236c472c4da9861228646b480bb058113063168639039218d42b483090bde14bc71082c1098239642898da8898314bc019850b1a02361c28080210982129a74dc95b01f224b274cc46b07f2104a748c9550d46256273bcd870a5d0fd649b83f5120931ee4d989af136224ec1bc89088a5b087c161425d8e3e31ec71c83a9006206dc12b825d012e17bc748840f0822003474c852d009e13fc73b4e9980da01ac1bb823b00493a4663d856d074a025c2f7837f0c6a18e47488e949d2f246c07c89489d2b1d2446c878112fe25744a4891b18922402749c94d1ba2247a748c303057a0cec4c089710e121d24747c8d111821cc4746c97f1d17196c4be4e878cb6266a741c7bb11ed3a06034804e9ce3347416f4c7b9c721c7c63d4e47960a2b92720c9570cb6256271cc02f16c6397263dc3a5012e06dc1d4803104c22d8c2978c7b009a1c6416f4d8d85260cf41984c7b875200c45b1852f1c4217bc00680ff01c6103408182c30c6a396425e8af489770f144ad8991125a1c4424843c5923637444a440978e4e1c7c04b8e711d160f1425d83ab18f6143c73884bb1d0e0eaa25dc50f097615b41bf83ff0c3e13a41848d8d0c66260471d82c102ee39026c6ce6b0e92234c43d85e302ee0b043078c87892222ee6ed8e8c8c1f363448b44bb8a1e39c41bf83ff0c3e12ec57f8507061213a431e898107e222ec2978e651d06234c0f3887b058238e225dc39f1ce20fc42978e830066184430784a708e213021e2c3c50a1e025a1e2ce8b1ce20f141d5803104ca095c25d875f0de50f1674580971ce206dc1bf83ff0c3e321c2b684e90a0e16642528497078a18ec318875f0de60efc15f8e471d023a364de870f1259321e738863b0c620fc46438e830a5d3a2e04b8e71075231ec744c50f1d0f00c428385989ce739cc63e4e71805e39c263dc09706fe00c4016826504c2095c5b1852f18f63a1c2878b630a5e38841ff861f0a0e1444389871917320f8c08180e30012105421783910c3a0b044c081771cca390c4694e879d060e92742c3f7085d3a0e28385110e3236a616f804d014531ee04b825704ca00c428784bb0e261bca25dc471097530463198c1086f306ac36540978e4e1c7c04b81331159025e04b83790a5e04e41d483ab036e0c242b68e1f1cfa0dfc1ff861f083600cc01185910b1a)) (q (ReplayFast.packedGroup 6 0xcec39888c510f621247908af317b226ea737c5910b2600ca72cc00b0c7218b40e48e39084a39626f8cd9d0ada0fdc005800907fe187c207840b0a0e37c4737863313023d4c4be88d310f61e7c4bc4e6f9e7218f460885111186294c7374df18a0e187c7b280251be218cc71881951dc137c679c863d1be23042750c8bb1d413d9679c861f1be23044718863d061e2fd279cc4a50d893b0e15f8e6e9c8b15144bb41bb861606ea71fc93b0a8a24d271cc3f7001630441ff861f1ea6234c468887b1606230471c8e3f1cd6387c57f8e449c7f187c79c8c449c6f21ec71b4e3d9d161b521e4c71f079137c618485110a0e230c16e487f833a0af21e4c3f107f21c8c3938f650c7618c431a856d0016002404b83ff0c3e0f246f8841b0042008c73d819d1e6621fa6f8c09707e2002400583f90e463d9439383c90c6218ec31a856d07fe187c2888507118638ec529887f930238fc4698f1e879318c431d863507fe1d7c43f8e7d08361c641e482dd05b63c4c27f81c9006216621e4c719004606740108e1f15fe15b430f8b05079237c47998b7500a20cec2868bed1cd225c44e782c913352fb64ab89cf12a50f26010856d07220f241ee850d17d921fe38c84e910e63b0a1e4ce1f15fe38fc46288d30e8a38f44b883c910fe1dfc79086ab1b9226ba7b2c71f07e21c8c04b872700160024318858b0c7618d41ff861f0a1e106c01187190a2606744618b7505ba2c146ca8e1f15fe25e41e4887714261e744be8971098624144cc8c2d126d0b2626184df108a28b4542879d0e92323c164893297a7087c76f82c3057a0364188807696e3271c4b589b111e624a45b88ed117a53b7e66e8ede9d9b3b344a94f1f9e3e1d127b1c91d030a240a7b0c25504753d7e3a48f5915e637527aec967151624f27adc497094a1bca7acc96b151625021f8c72707e11b4657f8ec70e8a234c468887b118239843684f579282266c53288f29eab197c4be4e499c922d327a9cec70e893d464a0838912d52eae57986a11755083610681749bab37544a14f4f92d20e2449f4f4d86a22efa7a5c7190a262dd2061c2c301860af278ec9770a8a26324e7c79f139e2b5a6a1c999120a25844cd8d43126d3c6e4c5890312be26346a1893497331c244b84417926a1c244a243f18e3e06cc04b84171e962e643188633082a008401183f107221c4c28887191dfa0f6c1ee828d005a056a77ec7231cdf22ec3fac4911e363c744a988fd122e251c35087f487e30fc420a802108ea008c318863307fe187c27487130e320b0443a8f4f02ee351421287231cd63bf42b68e6f17c2178c5ee4efd8a5e03fc07183e1005a0a322f1c8d311a221ec46085e302ee0af419d87311df71c1c4bc4e439e26028a5cccf4b082e06cc04b8b990c76390c7614edd8e4622ec71d849105b625444aa8957129a068476e4ec39176395269bc8bb160a124471f8951128e24bc69b894c8b2f00c42cb4e439d86008c31d83ff0c3e3bf418984e9057e0b0419d81771a8a109439189811c86234c4628efb15ae25f277dce3d1df53bf673d84e90e320afa71dcf4d1d563b6c5ed86ab1c5d2e667a584170366025c1ff861f1732141c3918e31930225fc7188e3a97330fc420a802108ea18f418b8f4f09d21c4c2888efd03de0f845f68b990a5d3d3e73d84e9057d3d3658288d311b221ec58187811a0a3c943cf8e689e97143c20b45e597c23c6c469887b0bca2f6407c89249e93058c4bf44178366105a734c93d072639a27a3cd451cf60af20d9c71f03653d164a48ec71712234c46c87811e722704486896910c224fa79ccf3912fd3d0e5948b369e833744495892711f2237448a81ab0d463cee17883931612276274ec9811d8e3aac46988d10ffe2c0c4608f071a0a3ca44998be30dfa3a72576c8f9161a24520d9cf3b15da06ca707c8fd12aa256448b894712ae1a8c7074f3d8626087c15e4f3b8bde06cc274871905813a764f888e49d2b13a416041b38c7218d42f7809703662acc74c802100461c8c74e83911d2a3cec25d850b0c5a18e431a8db09e7718e431a830905b637b41ed87611cb13a5652086390c5a18d474a87150a1612ea74ac635148218e4316861f0e320b6c16e81a11b0e14bc2b68e951e362d3478b4e9d88e2008c0108e99156618e431686350bde0ffc30f8f3d06260af4160833b1e761c4c7a18077009614bc2b68e9d0a163d0274ece9d0a293d0e03380bf07c20a34129825502ea003274ec0511e1e3884297856d130225244b88f3f1d393d0663d89491e7f0e4c4994f3b86263cec6b44f3d9cf61c6415e4f3b86260b0405d8a529e732c0c4998f3792fa0de44804f359dfe262a782cf05133d3bfe77f89c29e670b0c15e831900ed36666cc87da9e631f6c5478b429e5f1a8c5a14b6d83562db2796c7331d4a245c5a289469e573a9478489169e531ccc3978b710cb625643ed896c9e4f31f465087449daf2d0c48c4b059c722c1476b4f2592ae271c4d8896b121e191c4794f23989e35a264ccc9912913c864e3899b136232344c64f1f8e923b443558f169dc3087c18782bc97c32f8477089569e3b256407c892a9e37255c07c8928809b01340064f1992b625442a2894a9e2f25541c289689e2704dc7894f158712251a789c1310a5d3c3e2c78f0f0a5d3c4677c87449dc32bcc4ac4eab9dc2) (ReplayFast.packedGroup 6 0xb040c8855a9dbf3c744e34ea192de26d44a2899f1d4223da760cec113353b764b889731236130c5ec4ed785320cc2761cecb1e32388c78e865f1a4e257c6e489649d8325ac4d888f312823a860a480b49d133a94398434b803e0d2a43cc981165221e2737c5a91cdd39fe4cf8f0512c21f6c4a64e7d90f2260273cc995133e253404789609cdf25943ed895095cf2b9c6444e598986395e6128aea880f223465a42a591821cc415284069c8f058c4d94553803a21942a94e45939225bc797895a9c83041408382be9c77238447187db11ed38e64c78163132131764ce8163133d2f66149879c8d77130c2e3887b150e2c0c3d08bd9144a34ac56f82a1080631722dbc2810d7616da71bc4c3126938c6346836d0e81356600380769a9b25ec5d0897c9a4b2534149891e994b2544149892298eb25cc2bb897681f725f4355874501f6391a225c4b908951626494834712ad047e08f858894ff25543ed896890f325243ed895c90830be401e44b1908212c23cfc65f0b8e30b44418879118231d43cf811516b2100c2a7817a8d630e2c11045ab8d62108c30144b193a212c40a085aa89031204301467b94fe30dc3a4444b8cf6036422546b38af615f44e8876d0a960d5439941a983521acc6a6444b8cf6112c5dec55508f50f9e1388d2486b30d641f345df84563562110cd331949045620286730bbd03ee3a288d1111a2304469887b01fa34643cf8ad713fa118c11080fb090e04545de4d4790f223046a34c658d623192715c1851a31139635588c5117e2c0c51684af1cad0ca6468832909c9383e65982dc9bdf008c6f74df180da13b26d8ced7122d365e4ac89d9128534de44888d4990b153c2a68788864b23044468325177d218e1a0886298f7024c006459f8bda167a608c06f058915ae2e88602869701cc2b54349868e0a4c197432586920d2c1928c85186d025e2f580969807300c3c44bed868e2aea4fac7490e8a37543518f4e8907173c34f8b371b56363c46288c7117e131c2648b03114a28b456f84830e8e0e644fa4bd392ba275448d4b2994762602548c3fd001928ee7228970941b0a4448d4797945a347c7178c891d811c5629885e595221d1a2b5c55b09d906d60da803289cb23045df441b862228321b0c5551c8106ee3558854836703d44e340d981b211d404b84e50c1d04361898872812f1e5c06c847508361c7c31c80d908ea1e5c2f287270366002c00485ef012e0ffc51d8723021a15ac0dd83610e2a087c79947158c7236c21b0c76106120b6c2df8cd9039104362ab810c8377187c2988bd3004a06ec799833b084a0c0c0d082c100a20d8438a8ed30e12257c1c2894a8e2b3b1c7698f171da23ca45948e5683770ddc520871503761c6416d41bb837607225e9cb0517a63adc7944bd39d8e231445f8b03145a25745a18d049477142c2b5810d8e32042c08682c51c1d0e5e2ab85bf0b7a0e5c01249cf920a26644cd89370356395a456c903035624d23face5712f91e5e27280d88da3197c4b3460f8c5a106a2f2c6350835178e48889c1128606ac71544bd93921c1c4dd43f192361c444b8430191a60b263ff81eb929224044bd893316da25720ddc25b1ec1036604b83f10012002c1fc83f70e461c7c0dd852f0e4e0b2418084bd01b20ffc30f88ad005e00b478986c51476178c31981eb0bca39e471245e38c7a3a845298c1081b30fe4004861f0bde18b431c840d1c1e3b7c5e980d91e263ccc529833b1e8912f6393852f01fe2bd42858471097a39f401780310bde18b431c8edf0392290438a82e305b60c34721430185920fe400587270a5e00241fb83ff0c3e103c283840b0a1e0c043198e31062e0e4406c8025032a3a521c8c0e31c42337400f8a0e860318f4180802f005a3c4c3628c1105ba294c1848efc860314bc0718e2119ba1c4c38c87971d850b261fc800b0e4e14bc00480ff07ee0ffc30f86350c7618c418088ad083639f401680d91e26008c0e48a3b033a0b8c1e482c91cf63ccc69b42c98c3e18d431d86310ebe0e4418982c11e66014419d8e1f15fe2c145f68e6912e2273c4cd89b10aee0b221c8c3910e320f721e4c75d1e1d0c06318863b0c6a0fe400587270a5e002407f83ff0c3e141c205850f06020f240168f1303920b8c2888e3a879318c431d86350a5e187c0718e2119ba007c50785110e323b72180c75f0e321e5c1ee83e1046200920ddc727079215b41f887230016002404b8301006200b43688df10b3231ec1ff861f0836178c31981bb0bcb260470f8e7f0c1e3d4a2f1c0230042387c30f863d033a178c73d8f330fe9178e4c08e6b1b2e179418985e317c131ee30f85ef0c5a18e42068e0f1e7a31ec1818f2298f72c145f088d3160634145f18c7b06822572707c639097537c636883010ada002c0048df11c3e39ac1ff861f0836383c3198e2711a63d4a713caff1c6d383e011863d033a008430f8e0f1cf63ccc2f287191bd1383e30f8d971e9617926f8c6d1001217bc20686390c3e18b46f88f4b1302290448d80f91c1d37c679e8981078b18e41e246d1860200b474445e5917639ac2f243018ada0ffc30f8d9d1e7237c47378e591c3e0c043198ec71ea625fc368894912fa39fc4688325111a280c4bc43018c3e396400580091c72387c1ff8e271cd6106c750802100460c0c0ce83010bc6))) (q (q (ReplayFast.packedGroup 6 0x25244bd8f8b1f1e0c0c75282c71c3e25c476e8967113624941498ed503b53b767c58f8f06060c3470f897105ca3b7448d4f8f929225ec4bc8e1f1f1625cc2e3897109863e3c18c831f1b2a3d127c7c8e505ca2f8c7a588af8986171c41e87fd13e224ca130c75d0a26004c2ce826112f625e42e38971154e2394499890109860a641c9808305e222ba5ddc28903ee07e40b78dd9033e0f8c11b8bba84c30a240fb81f902de073413182610dea170c1f04f8d870a076a76ecea50b8e0a4c76e4f8b81c6025c7c04f8985ce0bac4714edd91ca017c1568edd0fdd3e063ae871a9a431dc41f6c3ed0661216e4e4896f136a256c19e8d2111ee0c7c186885a9a430cf414982e502921eec02f8381055a25143f8830b103a3484489485390a6262a72cc95f1e023e0449a4ac592aa262c4d78969124e2b144784e47936a26b472389ae81c7038c4bd4a1b933e38cc72c40e39436038a71cce3913113e1e1728f350a1a3e0a77ecefd1295364e07a87ff1b25076e17a805f03b603d27c2c299107a1ff45ef4a1b943625da717cf351c5d3dfe2618c7d1d3b30944684e7196523dfa50dc97b14361c8c4c08e1f1ce225744a485451ece3cc250bc04b057e0b0473d8a1683fb07f43cc4a1b9d3a286c18d879e9437025c50d404b8096040403b49f38e0627cc15f48b3916613ca562c29315893df648f892d1efa24627bfcf7f12953a0e4b78ed31d053e0e4aa89c3135e25a478b88f114fe09340474efd93223c0448188e712be3bf452f86469f030bbc0474f7f9322260c4af8f7d8aee3662717c955138638bc6cc89688f3f321c3cf89529ee712444aa4e9d812e2872733ca9f12f1025e38f8096813b02746804df192ee252448d8c9911ca1eec4ae4d2f989630025cfc94912e631d472c486392a624945b2800e8f3f3954387870d1239025e04b897a8c870dfc69743c585d20bdc46f4245973e218a04bc981048a025c1e28f728ab31a8c4e444c18ec20f6a192c95b132203fe4da88f712de24b476987ba81c726ec4c04097864a156404b850f069618e412284c11be21c643898def004a1e7c29780ff01c60dec01782bd097e190a3cfc46f0bf2064c224800c81ff03fc29780e3005a04cc14683e08983187c26085590c72091419280970a1e1c8c298855b1bde0b9418983190a0e3a722acc3250c3e1c8c28785070a2e25e42ac898089830c94181879f012e18e41a58def0ab600942838df10a2213041bd82bd0326340400684491c8513061818def0ab614446f885070696009473381930bf211bc2604e678606340468980a28f3f09143cf4d9780da0032689c02d0742325e0e484248f3f1c8c30f89810f3e25e2429c85312950c964c083250e463dcc31c82450c3e325c241c50b1d8e344c4b8894912fa28ec49987090cb60a642414d13938a24444a18e671b2d325e192850b048a1c8c181861f12fe25c44be8a3b0e1213962728b36864b26043918f730c72091430f8325173225cc4be85cf1a250c96763897f12e225244b9897d0e12130c2e7865b06521d1c66d837f064a10944418c969ef735ec6804f799d8e25fc4be865b12ee25c44b98ae3151e353a365ca1914a606841bf81b70d953dde77188729eeb08bc11882c29ee726044bc82451e91218e481886312bd214e4c78903126a214c4af49bb9e9225e23cfc3030f3d20a64dd89b9135a388c4cb88291add1e7e0b1879f1389212e17b884a848b1c8c1224f718f8e1f127b7c16f00193db64ae8a3b18ea366236bc6351c3e1b244bb897112e631d449986d7119d20ce4198904902f22fc51684af9db61aac755424592f6260430f8635048a12bc4bc85170a0e156663a80fa8983144426085590a5e390c071813314a51e7e6a3888311a22b7c64481a106fe1092257c97b048a12bc4c086351c3e3b0c45f8a2d12fa326464444af930218d44bc861f0c6a18ec1228e1f01fa12bc1d6890112fa25dc4a4865f1a9e1e7c24888c512660abc43d850d1ad205dc68c44af929626344c489031eca12441898d47110623446168adf095e24d207ec97d12f228ec7b38c7501f90916287897b0c6a09144c08e1f12fa25744a4881712f139c670f899112be252c4c689891eca1aea40bcf670d77197c6d14245954a143c4bd84ef0c7618d430f8e1f048a3dac7b689810a2611f41bf863515fe18ec30f8f67120225f44b8894912f2239432f84c30d7639c444788d305420a7c4fe864f0e9e08142c3879911661dbc1f48816848b25ec70f8f6b13020c2457f890112fa25c44a48979098639c414982dd05b6246c2898d1d1a8a0d9c1224e718cbe0c243ce878710ee220c68c8b1715be05dc48d81a10a2639c276cced912953db64b98cb312f63dae57f8e1f1a2724044be8971129224cc2618d1318593da6355899a9ecf1aac4be4f658d5626327b0c9491e970a644994f458e0a20140f54d918a8a36423f4c2990682349c1c087e89e7b257c48c8b0f11c53cbe24f84529e4727044b6894316da2442790c9bf12d625045b6890e9e3b266c4f888f29e2726c40a488f2942f08d40818024847f0e044f8411387660ed411f8113142d2a46251849f15213c3e785891e9d3f2cdc4df4d899d3e1cbc3998d890cd20d044b64b19861e2c62200c20708013bf64a588ad17f624d2770c299107937264c189951b92267a0c8c4ed10e6) (ReplayFast.packedGroup 6 0x3c343dbc3d303f1199e38d875f0a1a004c333848389061df64bf86251201199e110819703f207d413f81cc8917122c4c04553928a2db4489448b812e038c00883f50e46143400985530e12122c4a889af12ca26c43558f311b4614c432b8a171f2516164d7888112762db4484448b9292025c07180110a1a004c1fa87230aa61514384858512d23c5c4788f8314fe0d040a482f9119624343c0848a8b0b025c07180110a1a004c1fa87230aa615143848dd70b0a25ac3338f248b0b151438485848c1722042c28f2114be3c922c2c6ab1e6225722a9c94b1316261c4af88e7131a3d941a083851686052457388d905f21e04481848b876e065c5dc43f59302004407180970e3601fc3af87230a1a13bc4b88aa701ff25242a28a4112361b3c1a38293118a21243f988e500be0ac462a84da80ff0044286851700fe1c8c07480ff12b503a65208ac501d225446c988ec81d3151479688c5118e22fc46488cb1092224451688710f0232a478f8b710afa173c3558db101d2251c5ad88e081d328b43a38bd9072a131c4e88835197e081c566407f802214344c8894b1316261c4af891d11ce3a940a482f50e460e14573898c8023025c074801100fe0d163b08a4480ff26044b9809701c601fc4b883f5068a25da1fac7231d8d0d1626185451a522b8a1a1c4cf15b508860c98cfa8413287c54b407f812e03a450e8011923603a404b80e300220acc3b081d3148225ec4b8872300fd02de14984c3166234a44628e6519b621243d0848510ce17442e9876a80ff3b1c4be85cf173d004652080e901c6145c6ca82090b3a144c008895b1322267c496894511ee0bac0418bdd05f616143fe8343068a28bc57e8ef508c6154a008c5130ec2365439180111306253449b891f11d20e4c1a3805f05d60ab43f789dd17ae0fd2008c5131b2a08844aa894b1c96245c497895711c21e1c02f82eb01061edc3fe8851016e01fc3f18d5709161e540d580108443144c6ca82210c16249c49f88f1068e0e4c2c2460b8a2608846ca891b0986144c3b083470c16237c4a085cf0e0a1fe400b8bd711f5182e1a38513072623942c2c05f05d6290a1a9c6ab0f0e23443a342219b2a262c48e89351db226347b288e7068e1b0c17587fd0ffe1fc4405878711a61df450a8349099a1d3c0b282050b0a161c4e942099302038c2ed82090e463654520822106a62552110ca410c1608844cc460b94822fb44c58f350c1626ba5f6ca4117da261c48e898f131a3d945718347151e2efa5f6c4c314823b1c5f688d111821e1c76f8eba97db2b8c5ccc9d912752a7e38d831d0a2908266ca8a4101c6176c391820912aa262c79a89af1332182e493893f0aee1eac54b44af930e247449a8ed911ce2a5c58386c284133654520820906a725444a68e4b12ae15dc60342219e0a24dc48f8f6917d9082607180e9148212443af8bd681d3260425780e3012e088454f80e9060628942898a170b7a14bc74c87231bde2e8c2f940e981c612bc1108a9f173203a44aa894b129a392c4978723128e0e244ac86a30e8e23444608d33111a234c5818f2912ae153432d8bbf0f0e173c3278353053a0a6c3c887890fca1d9c10484210c1503a607184af04422a7c5cc8ce912d2257c4b089311942130c14c89d911a21e1c0744ce9812e038c2578221153e2e643918f951f3233a47298e870d46368a674cf991d8e2d0c6d188d30cae3af414c883f1f1d2a7e04b875d0a2625241c5c95d173228941c58881832e0c5c67d438b917a0b241abc3850682207c46288d30766349c3a382690cae2202110c4af01c6025c5208a9f0a263b7467488e112aa252c4a3891712b20bd41a88ed1118a234c07a8b4506ae336c1c5854d04413b4602f88490fe6295462a82a899d325742578a9f0e463a945208f9519d23b447438ec71b453b461498f991d8e2d0c46988d10a261fcc3c3884311e533a64958ce91da224a27ccc9bf13823b1c7684f959316263c4c68f651da3196c6d14a9f948212bc04b875d153e0cb438d82e50e463b747688955131625a449388af11e13b764c1894d12c2247c45788e89da325744a48a4112e2130c7528edd12360a4c42187ef0fe61e742e78ed103653b7646e8293070a3b7254fc0971b2a3e5454f8955131625a4493893f1d4a0e040ed8f978a2623c27cacd951306253449b8961123e3a941c081db0a2623a2457c385115d3e367c482ef11b92a7e3ae871b05ca144c391895d1b2a2a7c4a589171e0324bc69688e0953f3a9454f8f01122a3e3446f4f018702130c76e823f0ffa1fc43c3884312513b7646e88f31dba03d254fc91d126a3c044738083153d12be4c0897b1292038c391897112ee1c242a284af12c23da479844af812e130c2a28d29095d39c65208e71130d3e4e2978e990be53e4619685149f1f1ffc3d085cf1e413e2e0c98a049e930c7c38d4edd8b9e1e826c9cca51d4a25947c68922811f3c0449a895f11ce0bbc4c3898312be24d4473808f1837297c11f40e381c6260254fc29905ce364a071c97901c625ea512c3030e35038e0718f48915f0d0414981da847f0a64177823e871f058c72940e381c6387c7c582e512e23b74184831306360c7428589791b2a25ec4a489730b8e2a7c261879d107a239443b87ef10a2220c4578115116e28941c789011836246a76ec0e30a16)) (q (ReplayFast.packedGroup 6 0x15b438484c3015a25dc00a8545018a1ccc0288ac2815b1c2426180ad12762b4447640ad8e12151439988c5117e23244248a87145a21c45778c8f0b5202b45f440b7816e1be422f871f1c5d117e4a480b70e3e004437c856d12e22ccc22f8f6d12dd174e3918f791301117e2e78ce51302174c2e885c70df20d042a28733118a23244248a8710e22e7c5778c8f0b4e00dc22f8c2a966732fc4cf40b7816e252258ac8ff06f224c205bc08b016e25c252ac8ef0a9e24f23fcc70d12f1153e4278b01047d0e3e51788c1107a2ccc4f941d58292075205bc0110e3e165c5bb856d016e0e3c529807b0a9e267c4da8ed31ad636022a7ca5300f61c2465f84c309ea2144263c8c110f10e3e2b689810e1232fc2638299126238fc6cc40b7924624b452085451ef9022e008808b071e25242b680b712f61c7c37c85c70b9e25c42a787f9095d291e3b08bd68ff31d845eb80f88a9f144c4bc81d30e461fe205bc71f0e021be42c6858f0b3a15b428b80b70cf600cc4b489c3047a3c5c6cc8d9b0e9215342a788d11182202c3b883490f221f94057467b8b9e168e391897c871f25ec4a4871f071d131e26185a2871f004404589810546163c2c6856d098e25c45208a47071e295433d89970c723a4a52ac7610a2603e418d85b5002600cc13f83e114d207da33dc4c3182625fa1c7c293071e19ea523c3470546131c4b88a410526144c52a8b15052623a44cb81d3126e233c5238c54962b130c41e88d10e46353252ac9730526130c33dc79d107a22fc4688b3106b209e42a6867a93ef0c6c5dd44c785462904149859d0a2e02dc4fb8961133e36641c2833d0a9a153c63e88d311a21fcc3d088c11016132426384d70ee20cbc158878d02ca1dba4fbc4c30526168e41e88d1194513ee4b385b911dd02de1518a410526257c4c8833d1b320e146cd8c7d08ce2344460880b1a41022e008808b12f6173c38f80b70e46255a05bc6f90b8e13ec2d1856d016e26744cf86a316423c2a05bc4fb0df2171c2d182a3092225c44bc8639130202dc4bb48178d4625fa05bc545016d168e15189790c6a168c24847f9938e0d1c7ab45a38ebe0c6c1448bc90b3204e45db44fb9292173c38f89710e46205c4e38c57136112be2e389788117022c4bd415191a231f2045c0110ada0a8c646808b02a22674351874511a22304787871f133d05464a489710e3e12ba045c9490546054404544af98ca26020a8c31d0e3e29043af8491051218ec5e4859902720542045c2a30e3e29043af856d095e27dc27d8995133e3c14785808b092222fc25482890c7628b458a86f489f7074c14982a3148215b426185a311da26d44d6805f184a0d1c382879d10a21fe44228c8f0562295457e807d0a9e13ea2d1c5a3130127de1518a4113ee267c49b8f0b14cb2a3c46749f793ee23b44da893b068e29924fbc2930b4623dc5ee894505d627da2d1c4c30b4512be520875f130612bc6848490991b25240088c8d12e215b44b9871109863a747934ce985ea237a670c31f164930e61738b1b055a05fc61c4cdb8d3e2632646c949002225c43888c8d0ada0a8c2488cdb198e1c444b78f7f133d336e38f8e8313690b8619e82930b720b8446d4cc78ea218ec7a44c8d92921c8c6464cbf8e563c146cc8960995f1bbc5b786f4991b1c2c39588171cfe319439582a31ce1319626185a312ed2d86266842116c131563888d60985f23445a1415182a20f82609c6a31cad1e3e262878e91131c4444446238c46304a0edc35103b505ee311817a8f171abc3c543298cb60ca2325c5fd0c952f4632c8bd0976b1c245da409d800e02721bcc62506f129563888a5494930d945244889891e2222152c70b0549304e3878c648f571c443d541db8e12076a50dc7111435015e384805697db1c4476848af8e1622ba5ddc76317752ee63848d908fc70bf43f149f38dfa27ca544c70b1c3515562118a88872f15541cb48b18dfa33d2020c2a30081210e6ed88b08b731c4442145b78b7216da0d4c62303510456383811486b31c2c1ac4ba78e1a304a5d1c4d51d0d2e7e3848c8c96e31c246d94b6d8ec636b2029c29700a52d6e1498d62960b07146574ae7898a382a56dc3ad1f191d663ac8e30959b0bf454e4ac5894239d2459c4eb19fd0fe61fc8ce089a708e426945a385261c442a28a331661092e1258408828305042d188b28af315e40a085a8841700e41054a7f94663cb2533c7bb11c9297e46c8781148725dc4ae891b180223924eec385168630bc6c6485b8e223092199c333127d214e4c1895f11ce08fc49a460b817634022c2ccc70ded004638f801087eb24d448a893b14ce237a03fcba713050046008850b07ea01fc18d831306ad120e4008c2c86af290472a407f87ea1c5c03f40e3960e0bea058c7db049a02c203fc3f500fe0c5c18180e30e460d5c4e1877d16090d5e03f801101c61c8c1fa83170606214c241858481c7260404b80e300fe0fd418180110e46252418b831905ca0d5c4c585858e123e1a1abc60b130e25942c287090ffe0d5a305cefd0a8a1c2430546679482264442d892c89cb2b14074894b130e257c473898d1d4a0e140a48ae687eb0fd44c0448b8be62e8c1fe43f592f6004439184ef154e004407180970e36122c3af83f50a1a004c33387e30efa25fc4b887090a8a13944be47e3832e) (q (ReplayFast.packedGroup 6 0x304c148858d83562c222b4c625190513061488c1c839b258449888e302c7130c42741598d462c22045c0ad02c61c9c04581cd123635940ac8948879712dc2c686f5050e0f2c1b085c4889718ec4fb851300250d9e3a48a8f0e610cce5f88f5107121b42133c237033d085604188e28397002c62d4163815a1c9c0458011039a16342c7891b0896072c0ac871f12a625544ac816312b5072e056808b039a246c18980110ada1c7c28980131af630ac3be89710e463b1c6ce89810396085413484c106fe1d3c4698a871606273c261897d1266213c1998c2d11b50856763897f0fba23544528e3c839725c43848ec70ad21df40e5833b06ce0854421826904ce0dfc747874e90871c24763897f1d162e4a3cfc2bf004a178e08283e28aa703fc4f385f286af38dc49b421d852231520dacec70e8d03fe2fb82370be503ee14882e7003103a64218ef2815b1c8c39380110ada03a428b80ff0e3e2e7c0da80ad0f3e287430f8981161e03ec79a8edf0a8a392207dc21d01f626fc77b8a8f16b103ee07d821d9cd2254a056c0e901fe02b43af850d0e4e00442c9859106122eea0dac0e901fe2e7c38f87271aca0d5a07fc0ff0e3e220207fc7270e4602b400885930b2215b4074871f043a178c5f0831b0c72234c28687f3002630ac4b880ff02ee07d40da80fc81ff36542a9891b126603fc4a888ed068e315210ec0e90e3e02b439380110b26164410e84bb09fe2fa210ec4ff043a00ca67ac05f056133661758b08977700cc140839f17752cce5818b0c8bc71df47a988d31606178a587c98b1666263251bc4790d2d154e4968945052224b44a288f709cb0bac58740e98e4e00442b684e501d20c045ed44c78a8a38ec0a48e6e8237256c2a9896e81d3139408d80e90e3e02b439380110ada18ec2868317002604bc70f84c717b5139608d80e90e3e02b439380110b2616442b684e50e4628dc78f8e1f098d28de1818635044213fc68044e589fe28da074c0ad0e4e145c38f87230a1a0c9407484e512be239c17a891c997f3c6c4c4477986761de2646c6f70dda09641454c659c3e1ccc3988edf0cbe388a610cc211e9e1d22610cba11eb12c964a28b4512292a2637181f68ccf3c8c4ac411b98421c9c08d80110ada0c043334a41859a0bec78a474d92a2261c4b288ed12460cf42dc46679df22e1c773874c82371c7c39380110ada3084632801302362202263c4c711a1046e3b2863918562c9452082e50cce27d446988d111b21fcc46087811e5a3b2478c8a1502362a22632c76519c2220262ec95f11ce0bbc49a4c2b8c720c5c0974c2198561c7c39380110ada02b428684ff0e46220461083031ef530ae38f876515ca22025f4cbe9143130867a988d90f02290c4a44a37946e2fa65348a528bc724cc5f485e295cb0c2c59241b7836e2b92609c2e705da23e2567c2e7159d1df63be897a97d33cdc4bd4bc9871225725ddc3e107b6041c0ad4b0996121d1a00cc0190e652ede4268768973f1d7c31d8a4a966722b45a64ac398b21bda53dc421185529764248afc9043065c71a44b18eda12c2359c389178e2a2c4e886b30eda232c0a38355104127b66a388d09383197c6d349bb8746026452949b7898627b2048c0670122013a440c9810ff726ec4bd47cb8042007c34b46d7803e0664503438f8e120e3a33dc639110102e643387ab017219ea2bcc5770a8a2d1452e88c5117e23244248a87145a21c44338cc3151615e45af456b884215aa33dc295185516de31a8c0c828b05142d440ad8e4e02b20d7c2e70ffe2a1c1c38cf1059a06bc2794141828216a22dac983130e257c4c88935151a09865478b4482b300442c7858d08961c7c18987610ada387c13080330b6a262c4cc89b7138624fc4e084c30cd23bdc46988d1150e2304427873111e20cec0ac83e304ae0f722dac71f0b6a31744cb45b58b6a38e470f84c3095e04da2daceeb128909864bd80110b1e1634130844b86261d8465982db0b6a3364019426192e61c7c70f83130ec200442c6858f00660984140861f0c763dac2db844b0c87087c1f1438b943e233a0e6c9491236073438f838a8ba718e40f5438b802215b41c58f2711a223044b8897f130225743848341177e168a24bc639107d0e2e3ae86350a260e2c4c041cd839a25a424b871f1385125e4c589b70e1a00442b68d9b0cbe1c8c4df41cd92361c7c008856d1c3e07344b0899f132e366c22fc65f0f9507360e6872315fd073670f80110ada07344c08f2711a2230422f8a7b12cd117e1a087231cc107364b880110ada145c3ae81cd144a187c391897901f626020e6ce1f098624cc09bc299184104be0cb822101fb07e40fa8255039902de0a482ef047e1fec05a40ad811600442b680b7015a1be437f87010e3e246c07e89af1316266477f89c3025e28bc4608b3f173e353c4db83ff0cae17cc31a87231d3e2702097c85111a2330c77b86430e9103f604580b70cf602b64bd891b0e3e174c4a4871f015a074c39180fd130102b600880ad0b32129424b89710ebe1c7c2b68d65025e26544cf8937132e233c36b88d10dda230432b8d4e825f1c7c4c089710e12130c4bb893305321f143ce87a10efe22fc6df40ad92e21d7c38f8313002215b409c8137025e294c1ee83e10676359470f80ad133e3c1449b8a650e6502b64c082890022) (ReplayFast.packedGroup 6 0x24c44a2841711be02c4497460d86ca0ce227ec6f10dde1d7462c409b8c622a6c33d86d7143a00b404d828b0c1a142c06a8c591c01057e318800d143a185c30c869d0d7e32b404d8a190a16035434a85f302be0ffc55840d581aa3a020afc6310be62a6c286867b0dae287462c8c8d0ea2026c283871709fa104c010815f0276037c50b4ab1813614341bf83a50a0e04cc3908727009e142c3328ab1130e26d44d084c51af334a43a34ab180a21d1c46988d7109221c426d895f130a239c0a48d788c1b026c30981c71dba384204ac6b70c6217cc77486bf0d7a20fc36b83f7081a00cc30c8015004a071c1818e41012a1834558809f1dbb04e45294095812a3b720a6c095029a3b7603780c48c1b183428a4a1181320384529804f1cba01a45084c6d96d21b7441f4c279dba246a5adcb5b1e12309a54cc8c510be24641638bdb0e8a233c29b84cb0a4a148c0638f9b0e121c1c4af896718da3e7419d8cfd0e6a104454c4f9d858e2f6c3a4837f0e8a1a7441083390e4a3d7c6108db504be22c27cdc72f0e66116c07688129cb72a2c1c48e5b11a53e6649d857312713e3e7c7893a9f2736547c94f9597123b9c3a34f93959e29047c7c91511be24c4600892e959f248c4b2893b07122b3a776ceed00493e3638782ac9787312c5e1466d81063242335c66b0cd93e1e0cc80249f071d4420f85850e821c6c11781ed079e0a2a7bfc00b0a7305bc6ef41458a7205127bec989134614cc4d646658cca26ac4da853313213dee49289a3135a13142998846967b2cf42ea86768487090c14a86770bae20f27bcc6330e352d7e3198e9e957b02ec2128abd10e520763838d2688a72be44668b8887db24dc4a687e912c1050e24d8452822f0d041c283ed103a23441d983b5022e050c3b643ed86820e14460880b0e621cd437e870907d920c63bb88310986323c2798b5f0006109a7b6c1f703ea0a0c0cf47d59ed61f5426e4f6b898a130c4c94ac3837a09fc0fb47d58cca14cc4d547d1971e06fc68b457586262fd220fc1b10062096462c86ec83631264561402b83621f443ea876b005613342ba841f09e53b967728b86988f2f6c5478f2c83a30d4413b8c47076503d61a8870b07122d1407a81d111953d9e17a838917be1ffc07a4f59925e357448a4f49929e15cc4a84f358b2213f46744c859262259c471829919093c8e7c482ca848b09144c74f21833217d278dc62f107d3c5e470821d122d2f3632b8f1717e119be3378bcc9e2f064c2fa4ea59d4a245a519c5c914653c563198af09dff257c4b2896b128e259c2e48efe848b09144c84ef7918a21e2642c96112d627c42e4889c98ef260c4a5893500fe31dc4294b539182202c7618ef68c9718ac30a45fd8bfa321432548b182e6071a39bcb53118228bc2618ba70e6e100c3ba878d0f5222c416689f1010e018a6d2cb551b4908ae115821084eb09d432e86d49e1f06fc60c4f0b82922392780c1b9094502d605a88e69dff25bc49882991772258277ec951136a24ec4d88965135a197c3f4437d8c5a2802083c3db07c20d7c10f8239020e0df2766c94b011f023c4c849fb91b6153c47d46c1936226b449186c112111b0e3618924816f02dc4b3446393f627f205ac14905de02d222ec46308ba169a5b0c9c70b9226f2361c93d1d9a1b0a129c92912562efc496417184a605c22e8c5d116c13be600a80c49def3bdc4964b6389362d8c2f987cb0aa517ae2f580d89def256c6c6896e828f051c1da4ef587f61852779c97912021b0448d4dfb837e37ea775c2f311b503ee1a880fa99a7189c66944f1918a230454384f117e5306e60d8d829da7365446288cb0fe61e047698ec89dbb2d6c4a440b7935a23bc49e8953016e265a769c3510555006638580189da310bc5004ea7940a316c0cd802308253a7e0df830b1a2e2e3a74ec41710a61c244b7899f047e23da74cc91712963c044a34e8f89360fec5004e8b8c6606fc1858dbb0c3227e45c7460f8022183c06c4df99bf221ca743c7091b353a0e4a68e4b125e213c47041cd839a257a73ac5b30e3539c632b85f31cd538de71b892482bb39040ae4e5f92ba240472f88e49cdf1d7c1594e6991ca017c48d4e5b8ffe2b3a729c1c100652c8e59187449c9325bc1c48944894b24dc1ab84f28943128425286148c1f11dc3074e3d8e6619a472d4e3b84b2095430b425f84b6097c30b46c3932e24f436188ee9c7323144248e38985b30b44c74e3992e62bf44724e37931233fc27d4e319a3225f2717c6a112f9386e21786149bdf259449d8cf1124536fe6b1872e964b24c44a28e3f164929a65008a6913f2185a6d9c2650d8934de3268d370e8d36c65da89729b5b260c4c3895f151a24d269cce33136a267c4b789451a7213ca6c9c42f0c3136461fd800c889b10a42264d81885e33a26b7c755149935ae4d8899b138e3b7c7534d63917e28b46b0c97312ee25fc6b7897c9a4308744764c1d95b6307267fc925052224f22dac5b5123933a630c861504c61b1262ac633037a1862616c6a1131930761c48b08977725f4350897e972719644be4b0f9312265c7128c3094031864683861493ef10bc500800c8937127c24d86148947185c251861893cf2b6c674458b9ece25ea008c0ad0116162c39380109087189457c46f5889211ea368c9c312de251449689130ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c470f83c985a2252205ac363016a09c41e484179262342c4a243c99c3e252408282d111ee267c1a5c4c31f090b461a0810484e3035c49940b592be264449a894b0682035a054c6310eba2bc42858a1d015202d46b886310eba28945788a1d0a162aac054c42f1bea00c405440b58c621d745788a25016a2aaa03fc935130601fc4c28ccf143e1d1a082c9610986321206ec34b1ed6260a06bc0d711a23e5206bc8c110162e2c16840b58c6230d43ae871b05ca143c5788a250a16144c0278a1d000e029430a86190d3a1af468381a102e602d406b8e1f01ba163c39383a5020a0b0c19d8e7b02860734063827106c72f8c773427184e20d8c49889451b4624ba1b1c10f0ffa23044058ed705a3254c4ad8ad712ad09c60a6810f0ffe234c7ca41cd8b1e14bc2df813a829b2fc44a2410f97f63abc1684105809601dc082813a81bb013c318875d0a1e28742898af10e36001c06b8e1f0a162894172872901ba014402580770c1a0dfc087874711a621243ff81cd029907fe4d189ab0cbe269a0e6cf6b09ba26045e6853d05a2070645a8992821f387c4ba810f0e9e234c42487ff029a053e62f8980829b24d403f82d0821f15fc4cf8983020714f42f240dd858609741b180dc81af035c161837106e6037625c8c8c81af0adc06ac07702161d0205ac69d0c621d7438d82e50a1e2894285804f143a1b7c05a872114c2157c0a785c50ada25245f1874f11a61ffc60b8932816b195c00389df1e660cec11c837b0e4e387c4c08731117e28b404cc7470e8a02542bf8972812b24e41c48962809f18c4027800b032602542878a04812b02643258631009e0884181800b0326320406a86850cf2029c088869d0d0e050c50380e70cae0c641728eb50bee19ec50e8977012a02d427482c304ba1ca419d8f950a2e234446c88c1111a1e0479280dd0e6a1cc42a486f90c9a193c1f78487088220ec00e81ff0eed02d606b80510096040c05a856d0a5e2ff205ac74511a623443dc8a87118207346a78935016a260a081c9451b8e38cc7508d1f0f69035e161825d06763b347ca88d111b223043c08d4f01b903562838a04812b18c450e80990c96013c0c98c810d0a19e430c817303421a7405386870016050c32b85f707fe088418c830305ca281c33d8977012a064c75a84e9058609747ca87290676234c46888d9156a2a1c46087810ada037439886fb09e623a44b0803d1299026604c8631009e064c33d81c10016287450285071bea10bc054c6bd1c05026602786310e2e088204ac0950e4e097406b866517fe0144306837f0e92234c46b88490f722a1c43884db094a073405a8116812b3b3404c8be3012a2fec74e8931128a373446f40958ffa1ffc46088d31a9e38cc5ed404f8c62013c087875d04e202a41818e9f012a31046da842b07ee10a40e28515002a17cc019814d0d290256087875d009e1b7404a40a9809e0354215804f01aa0fdc05440d58c62192c63681028153043c3ae8631009e09c428a8009143a28c42f986950dba01bc6da81c7005a02a406a434b9ed62e52138c10f009e18c436b85d9081e00942f980730e2e089e27684d3057d043e0278631143a2894578871b152a2ab4081841d07ee10a42fb85f305721a54087850f09da0d2c62c853102ba380c34e8bff0e8a234c46b8a8710e2045c27984f9099622d208bc8e9132a2c444b0410f809e18c45788a2502061c6c1fb85f70be61a543428657056a0ae42db842907f610745568a950dae287428a81170c2e1afc36f8033029e09c434e8227021d09c62ab83c8821f1ca449c89ab130a258c06b870907121c5408742278d3a145c39480d716fa043c1bf8531044e15fc2658a22844f267c4c18f6b1af1045e027863115e228940818a95155a14542ce871b07ee17dc2f986950d0a195c15a82b902ee16dc20e82e5143a06840e3815d0b76170c08780c7022e1c9c4b989750afe132c2798851150e208c469852502be2a2c49a853d1289057e4b7853d12bd045e394851706fa057c08b809b101a234c7ca8bdb0e8625245fd8b8b10061f1c11384f70106238c1a088f6844f1bec261895f0fd2264208bc9351262250447d8945082e237c497854d06821cc408b88cb04e2080c113415f82be24d44988945082e237c497835715620d045f188c511962124543878115de2bec27b415f813623144698f9517b61d0c4a48bfb10061f1c0af88e3156223da1bec99f13061c241f6415f810613dc37d84c30e5e264204dc7ff182e2522027c6310cf6026c0278a25020637d4217815d038e128a0aece3b1541040e554864a81bb23dc489896f1082256a06ac31902ba3be204cc94d12962ed44ad404f813618c4006867b009e00bc01680dd01aa02640e38d9281bb013c016802f0ea2026c318800d0cf61b5c34a80250be611ac2178c350c32071c4dd8a110e51013e04d86310cf61b5c50e80a701ba013c34a85f31d0a2dfc018828a81bb185c2518e04814f192c35e837c809f18c4006806900421d4404d867b0c26040c1818319038e029c018825f009e036c06e84510e5219e432a410380d200843a8867b0c621b5c50e82bf19fa040c6e7842f158a00c424d852f05161ca433c8b7e813718c40068a9b02be026c50080331a0e38ec27e869500d2142c65787170a020afc081804e95630d0439a46f19276) (ReplayFast.packedGroup 6 0x736046831715a618c400d804f143a0e942888e1f0cca1c9c78c83c9082a0ef469c8e33083a073220ac631011a0e94288804f0036388c18b8ad30cca1c9c78c83c90532387c50e8415016a1c8c76f8a331d851056046831715a618c41d28511003619943938a1d009e387c2a28dad11a223041f6c7231d850f2671f8944874b023418b8ad30036013c3188a1d12ee0e94498893d126e251438385770a6e24e4393892f1b361c8c0a643a58c62287400d808d062e2b4c4bb83a507920fb41f3896f0a6e1c9c4b143ed91ee14dc39388ea8793267c29b872713250ade71982b715150e9600d808d12ee18c45b4831715a6013c50e801307760f2447488ef11ee23842bb87070a6e366c475865f07490f261e4894d07cf15dc15b8a8c87930bbc1e48997133e1c1c29b8dcd08be264a1e4ca8d160e08fa1ddc8e312c2251c2bb8083152e234c3ff8a8705a62fcc0d0841d1512186a1d2c72311e50ade46987ff150e0e9215ac8e311c20d0415b40e38e0e266c32f83ec811b18c450e801b0a62023415a898112ee14dc28385110776238c49888ff12c2258c17880830aee1c9c5ed80e3128d0eee29b85070a220eec49b88fb11be24e42bb8e730e4e24ba1ddc5070a2225cc1daca8d0aee234c3ff8a8711ca0e965d88bde86ab002c6ef42b78e0e1d241b388d90cbe1e0479242b5809e18c450e8ad30ea204441b882b70e7a0dcc646847109d904463a887410d1a2984345807309da283c0058414811b14c400d804f0c62287415a808d0246143438f8ad30ea21c8438e8f7d05ca2a6c088874106760b441a6c95f126a239c4a58de3130904461b1865714c22dbc073815d1c061a74168895f126a240c4a58985131a00cc4ec82990a6a172408888d51a6e2c24331843d06990b462998974856b0234138c4ef154d08e604681230e3e18c428684ef143a257455388e5034725d40a485730b5221ac5168d3b1265048e318808d0a1a006c50e80a90246199411c8631143a257400d8665009e387c28681a311be23bc47585731a7a366432f88e104d71c9447941a38a1a22f400d8665009e387c058814903463e6449785a910da230439787250299068e0a4826b03462612135c389029209ac69d897484d7234446b88d9118221c43c08d330e5e16a42d783b908c20eec2b9857b0afa1e2469f8906847323dc4b78945135605240d1c573167234ea091c0a90c62287400d804f1c3e0234286872704721c8c77b89810ffe21241b18e1f04e2048c7618953125e251c47e88e1117a068c0a488bf119628b43c08bc709c610e41da83e704d60d543598cb709922e9a091ce1f0ffe13bc4ae8363117a0d043ed86f101622aec45f829905f628b44048d990246138c3d8427192be239c62e80b1129508e600d8b28839b30d45b081368227151472c88e68153006c4bb408d803625dc4b98631143a0234393801b17fe1c84054895d1266006c332804f1c3e03741518a8d0712234c46888d910921ffc3c0811311ce23bc47b88bd15ee1cdc26e411391ae21c446888c111a62a1c424801b0cca013c06e86310632005427a84f30b5201ec20e813d186a03140288975029e2644087c98916b2263206bca8711a62a62054c01b1845023600d804f0c62287404680a8811f259449d854f12a102361b186fb06ae20cc06e8e4b0e3e0ef405a808d01560bc404784c30a8a02c44b040b5932a130c4c3408d877a037428b8e4b06ae1c0c37d808d12be260c6d6898906820bb4267857711a6234446c8d9b1b323b943ff880b0f02197c33a854b0346044c198408d877a392c38186fb098613242a289611cfe3cc46cc82ed118a15ec2be87ff011902a600d804f0c622874052831915a625cc4bb8e1f06c615dc53788d311a22a1c46084f3083a30d44998ec316c204dc4ad40a58036145203fc57714de287c618401b8c6228743ae85130a162894578871b0a1e0b94054800b1556107400d87210e3e0d8c06e8c7712ea01fc4b9409b8b92213203fcaab083a15fc04d8a8711a61d3c34e8617034201fa04dc57f186101fe42c8805021e24ca00dc6310a161d745128af10152002c555841d0e360b942878513009e287400d86b70c2e06840e38e3b0dde195c391872501ba31dc4c0807f126224dc49c892f0afe3a1a03fc0dd06c6260463b809b021e252446288030f8e01fc4cb881d12c101fe27b8b711169006e02786310eba143c70f80a900161c6c1728af1144a142c2898a1d00fe1c9c1b18933014a392c1de80d7016a26344c4885300362b5a05ace4b06c602d426181050d3a265c35d899a81af0b4475440a58c621d742878a1d144a2bc4054800b1556107403f87270a26142c63b804f13020d8c1d28e1f08520fec00480a50e360b9405a869d0d7e00cc0e680c70792035a05ac3630c2e06840e3809b129238ec46282d10dde195c398407f809e1d7431885130a162894578850f0152002c05a8009143a24cc03f869d0c2e071c71d84730dde1a644ef82391e6501fe4c08e1f00fd02d605486310eba2894578800b155610a420e85130a160024052871b05ca143c0278a1d056a0ae40ce8f75046e1bbc37b869d0d7e1adc2d885bb0b8600cc3a080b50e4e260470f893300ff01fc138897880ff257c1c4807e84e325d429e897312ba25f42bf89c0816b0e941b1813b018e02d437f8b6118ee)) (q (ReplayFast.packedGroup 6 0xc0c0528727015103ce19d8b2281531c94499897912ea02a4078cd3b12b902a646888c116b225f2052c091062e0c0c395812305ca006c3188a1d014a25dc054803d009e18c450e87231d9502a61b188bf119628b43c08a6f04f60d8c39585071cf102963958091062e0c0c0918319007a006c0278631143a141c099409195a626043188a1d12ba02a44a480a50a1a23940278ad30122387c318803d0fb6232c3c08341070a006c4bb850d002605243238d83076e09a44998a391201029600d8c75014902a6052872718c602a2052c04f15a6024470f8631007a006c50e80a501e2261c4af89911306143447381490b5221b446087db021e1c944a540f1814a2a9c3188a1d009e006c01e8ad3012202944c08e1f01e228bc424886d118a16a42d3872f08c203cc73f850d098e2572079c631143a013c00d803d15a6024405289811c3e21244628733044a21144088a2d0e4e03cc286872503fe044c2628523087a2d6432089670d621d2a089cf1312d503ce42488c5132e3724392899a81e302944b98631143a013c00d803d15a602444c0850d1c3e03c4393895d11ca25d40a48c5f0b5201444368779057d03c670f895d11ca075443c40a595a626043188a1d009e006c01e809115a6387c0528977015613bc2fd80f3118a22fc4648849150e28b44388ca915c629bc128837f01e236b45298b8f157903c65d285a915de03c44188389029503ce3188a1d009e00f40488ad31c3e39f4318803d009e2b4c0488e1f0e660cec15f80510e4a043c57789b7108a1074516822c814b13bc0528091803625dc08986310a0e2b4c01e801b009e28740488bff1c6615dc4cb8961126e09ec38382ef01621c9c4a640918226141c288863115a600f400d8a1d039a024404ac20f11ed02463188a1d003600f4569871b0a22141c08981cd0026024402782a3056a16a42d3809511a6234454388c101ae1ccc39780f308c20adc0c88930856f1f6c0a488e111de2d643928f1283230eec191881281af1bec38384f511de020c49e409585462f6c53780d70e4e025206bc0d71a76064215ac03d009e18c450e886d10d623045168bdb1eba29bc5ac87251ea107364b08937022e29ac54541138226024600d89770a0e25cc3188a1d12ba18c41518a1d009e006c01e8ad30a22141c04881cd17fe0ad478585a8856b21bc43587b9150e28b43a4837f084a294c0e1807b10e6333c02883b8839b25dc5ff8975039a258449b811714d634ea0e6cbff0996035c0e68a8709e6107411688d710e216a40a483b511bd08b63a2869d0c29073643788d30b522a340c8c14911bd035e265896f11c624c406b884e82672ffc5ed88d311a2235c3ff8a87118221c408b813312ea16a426584f3083a30d40c8896f12ce1c1c765419186c62ffc0a48981056a23ba099c965127623b411f8950812314443188ad3007a006c0278a1d012204cc34e86bd0d7e1adc0c8800b039a00ca107c96f056e25120e6c8750a0e21cc02884e70e4e08b41b180b70e8e234446c88c10f0226045ac8f248323141c43a800d1bbe070c7bf82c10e4e260415e805106c602dc19d87071aa104ce43a85070266185c30a8f6f158a10bc15e802f05821c9c66e84e70a5d04ce283800b0c2a185c1fb84290266166443a819109ce1c9c1c8852e826721d4283802d038e08b427381908123141c31880911dea126c70d4091809e14443188ad30036287435b869d086e1c9c1d2403d8036013c3188a1d0a6200f41818ad301221444283813310ea073410787270e4608b421b84150d3a0e9628383a4882b185c30a81c31b210e9675588d111b222343c08f25130227f44d6896711de242c3238952845b390c72e8a52841f00f4181804f012204cc43a81cd0c62141c2888ad3003628745ff82cb074a345c1d181c3001a21cc0398729186a1adc33e83fb0caa177c107822d05790e96181842514a6070c03d887300a20e943da8a2d150a1d145d684f8874b0ee41f6853711ee244c1d2896e87db259448483a511d90ee64758963120e0e9617c8b80859726544cf85371325073601e8303009e024409988750c62141c28880a317d20b7c35e81c3001a10a430a4133807a044e3188e9e812300f41818ad30c62006c0278a1d02263a7c33287270606073405d82df14a602440e2813307510736286830305823dfc43940918cca1c9c181853105be294c0e281c316ee0ea429780910e4610dc00683fb0c2a1a744c08edf1c3e388c2318ec28227006c01e830315a619943938631009e28743e881cd022613fc2c98b0505bd0736318801b0a6200f41818ad30cca1c9c50e8a170fa2013c29787230936073416f81c31bf200240a180231e8d0736181804f0c62047c72981c3026a109208fc873009237e2089c3030b2e2ddc2128a5303863ddc00488c2807b006c0278631143a023418b8ad3039a14342838e1f0cca0f243938f19007a044c53283ec8227388c33287271e32145c70f84ef0a6215b450b852f0e4610dc76f8ec30b92197c46388cb11221e044fe86510226123c102811f1df900f600d808d062e2b4c31881cd0a0e0f2433287271e320a6450e83630a1a004c47b89b512de264417781490a86151c1d28747178e1a746dd81a105961ffc01e8723138d0e964b788d311b21ffc3c08b6b173a0ee201ec81f11a600f43a3833f1805) (ReplayFast.packedGroup 6 0x2b621d2c7210df60bbc1d2441f8c722bc21bac97f06ea107a2aec36b14c21b9c2f182be883f1fe44b843759d6e123c1f84243883e1d4431a871b0d0a17cc2fa87210e820dd47c184130d4a0fdc0f28242883f1d4431a871b0d0a17cc15986b3149619040d88aad079e2acc3a0428b883e08bc145452d900227ba188c36b0aba2dec0cc852d0bf20af418888b2891f123c3428d650ea218d436b86bd0362107c145465d8df21974101864e8d7b1d5c5bd8c8d0e8212e41b946bb80d20032348c6911e411ace31886850bea1d441598a1d173e2db428586bf08e6072a352c6310d0a17d428987510a16006c56983210396070c0cd8235045e1d042dd86f68d3f316c0998ea708523a1234dc1a103951a3637383e28d171d545eb468787ee04ca33ec6791875198e31c8013025d19461ee828d87c6095c14645298dfa1bec19885290fce203a1fcc42f1bea29b20b8c6ed0dde12dc1fc81710ca9072e25186191bbe3a140e546418c5a2a7a317c8570e5d120631086a509021b4a30dc8f51286267404184708c27248448c8915123e24742bf853d1b4d183645a8963104e24e22f4c299113a2fea2d7c747151e3a22260c53712ed0ea645f8a2d0e9d08662608a8a82d700bc01883a88087171c2018405160613145c886a30bd21e843a2816b11a2208c44682010a46010c243876f0fc220dc22186591756280c560821883cf18cc31c81e70e3a143c008851315fe25e427780dd12e225d4499870d0b5d079e31986390a1e0b1c008859d03ce25e21c5c4f51d8e28820f3c6330c761c4c277872112ee25fc4bd89751266144c2bf86a303ce32646a981dd034201ec50c41e7862e0dac56682bd03de079c1ed838b143116be4728721129216662bf8ad0829f21bc43688491182053c6be8c6e8b271a8c671458f91de3dec4b3455f8ed223922abcae7123515362b98daa89cb0a44272454b909225dc3ea89708a8f17cc32b83030442065c2a18d01144a028c006850b0a0e140400883fd0e7210dc4bb89751302151c4b8454996e229d462f45478ae6131438484f88a870c0c680802d026a325a1cfc50d0e32141c6bd862d00221c4c04e8d691a26340400681990bde14041fe8445073e10946f683e0888b39040ad439f873a32cc1cf844f088a37dc39483730f3d13e629b88571751138e3918dbd0ca90c3e2fa85f30332295a11bc6a111e5067611b819c80db1c9427c87230c6629143b084e300da0c3c3408e1f004619946f286330cae283c74f80510a8626144c8894b130e24d4397857314c9150e70f866512ea131426e8845109228b4462872f12b626d44a28573119d0c3e27c84e3061e0af43f582370d3513e6271806d0cae0da451387230c6629141e18dff06ba0cec3b084f909fe25d229dc573130d13fe2b9897689fb26b42b989a289f32fbc70f88d111821cc44c044c79c1218545488ce88757131c1d583db04fe078c27bc61709461b121d5c12d075629a2263c3e307ba078c3e186168717012466b406d89c601b2038c755148901b603684c700e20aec0c6c013061e18cc3db8a4480db0c3c15f82bd00da06340068633061e0af40c682bf00da278c27b8477146211bc32b83fd083a382427c86930a1e3a7c392872317fe0e2c4cb899f129a265449b899d1326299415b438b89fa23b449d895107162fca27ec4fd099613cc54388c511a61d245ee80d7175113f645a8939129e0e4c6b640d78e0e035c49e820912a513e6187809089ef0c3c5fa821f1dd9138e319830f0f59131e18782bf1632134c23b84ec894b037417741db96ca03741b18b67127a24d449888df125e076c17a805f067a2514156871d0fde1ecc7ab429d85360a743b7843f0f25123e3428d7488e705bc0e344719936287c66741139e1e044c0df89cd13f204d416f4465861618e43e844638e8a09443a444618c6218cc07c445f86220dac1ee41bb8afe06ea20bc931082e0d8c6818f9488a3243c18589408883336c4c74439932e259c52a8952882b2c0c79b43bb89ea25ca1dbc53312e10ed65958998874b0c4c4ae42ef929225cc472854f12650ade383866917510ad65c98978854f06ac70e42738d3e210a121c62f0c3108e629984c5146908b60d587471612234c3808b3283c30a4c6f041dd999e15fc62841d5862e024204ac095133d073648d895d0b3a23946f8872712ea13142998573108d02ce78a80b312f1060e02e84dc81671b2455185330e1a131428688e5120215cc11685a90b4e05140a484ad0956257418980b3126604fc1bf874911a6234442488c109ba01440e6413f8626109451e81c3023d02ce0a4895d027a15cc05988d1119e1d244a4837f173502ce178813f0ae614cc38684c5145e136426e840300aa02cc0c181d511a61f640f081dd04e609b465c422d8ae614cc38684c510de21b44358849145a1364107c4dd03ff100c0eac78f0e89073656682bf13020cec637403d812200f418182388323372c5fc41339882048e6e286188227273421581bf0c5e128c7878db9001a0e9c5f58aae821f0a64087890518e22662087c299168227ec63888f081ef230451784c518de1cbc26c822501ee11943c48775003a1ea441588990226018c153810f167a20f2089c00300762cfc204410f945e1364232886704861d9a054c53b11ad029600d89770c622874027803d0122))) (q (q (ReplayFast.packedGroup 6 0x26244c6894b0ae6172410d85e90d3a3d940d08bae847325d4472806712920e4c11c89ad124a26e47be84fd15ce2edc4228a2d102231cc3a742399202246c0c2823912ed026e38d82e514963424472836307ea026c171834d098a26844b187bb129d0d364af898712960cf41a642e39242131448e409b891e019c04d89211246245c24c8573026d026e6ca806705c625944b5895f12c6026c57342e39b2a019c170833d082a174c2e487ef145a0b8a20ac0670f421e7440f87ef18021d32170c951129e255c2b985c90431076e342871f01ba1d44033871b05ca1c7439081b105c2292c6848d9506c6105426f84a503b6260c4a68c9d00be0cf43ce89e883b7037403385990afe2d040ed4599934e24e4348894e894b1c8438f88e911d615fc25242e191ca06c438f80dd0ea21c6c38e897d00ce1c844a482e1075a1662348cadd01061ff4401883d0f8e172466789a28b3325e44b98975055e17242cc42e183621c8438f80dd0d0a252438e897d00ce25e448d897112ba172417046858e3e03743a8851500ce1c6c172871d0e4206c4181801b16d224cc189836315fe137c472894905323e1441e87fd1e0d19064a08957121e0a34479460b9be225c2170c2e1052629422f7c9ad14de265a2f6c9ad12a6226c60089668ba7126471b85c912d623cc2dc898c87eb019c6ca893107ea24ba2c7c6c30e1e247c48c823f11b915be4978f171295137e642894689333334492449795fe019c2c5821a891f13f42c7898888bf2bfc0338f4487bf0e4c4a442e3928225ac4d88d3b134d0a2e4cc857f1349090e1ef89a28363090c0d886350d0a17d411785f30ea2123c38d81ed03360a2c00583cf1d5a1d02121c1b10c6a1a142fa822f0be61d442878b7b0e82123c38d81ed079e066c646800b1c3106c634286350ea21c7437b86ef0d3a090c01686bf04ca098c38f85f30bea2ae41ff81770e42123c38d82e50362142c28785130b76019c06e8e190e82002419d836f01460b8c1b18d95082a0aac3f787f7145a20243ce877f1ca2136426f874f00be238c47588e10a32363220ac8dd1232248448b891f122a15fc2a742438d0a1d4431a84990dde1bdc38e848f0d8e06c428785bb0485103613182550ddd0a2e0d8828b0be908a616e8a5902561112049c3d9081a007c11483390e4e2f54183809301c910366f682da86db2dec1b68dae87e31d041df8f5a87db0a0470a43bb884a33ac50c43b992b226a44ce857f18f9048e0918614874b15bc596437585e21632188c36b0eb61d02033c9710e1a019c4bc42d180f61b2a054c0a918f90b162bb891e851b020c178884f16020bea033c06707e108ce18b81971e3607e41198310821f1c6c285876480cf3adc033828d0a1a043a146c06706ea1b24286801300e20a3418182c5032e3c341b88310858b0b14008828d144a0c0c0338071036e14344b8850b0e421c7467d809d1a02151c03d83ff0e760afc02882d111a621243dc84db07da14cc1dc42d186ea1b241688cc107490b461ba89750ae61f72162c28d144a0c0c033807112e2142c390871d0e3e1cec39c82bf0be601441ff82c505a20dfc52985010c2a1a741d28d4b12e90e964b28b4312a10b461ba86c905a233043a342d1947e25d2162c8d31092136c1688976851b019c038850d00261c841ba86c9058a1a44188871f05190c460cb8b34851b1c74285828c858b1c7c033850b0e421c7418b828d92ee0d8c1ba86c912ea15cc7af8e5f11b106de0058f8a821f043c6bd831306060b12087c62d0c72043c181871d06260a32087c0670a16043c31c862d0c3e019c390871d058a0dac3aa8a9d057a17b406a804906ea1b2476386fd036e23b449d89511212374c79d41b780220dd43648933036e2f84469841512f506de2b685730a06253c4d289a7083a0e4c0db42c58e3a18b431c828d8e420dd43648363060206d2087c0670c5a004431c872106ea1b2404e8d011ad200342f7871d073e14041fe843712ee25c44ba86fb0a6615cc78f8cf70a45035615d80d4818714cc037c5a91e162572033c3a501860c0c0878221051a01bc033868f001a1a442f9840d00490a361818a250e760afa087c0c3021e0a3418187210df618b431c801117fe0c446f98d0100f60b12188c721021e030c146862d00222ffc30f83750d921be438e8f1f1d8e234c05d8b0314320684302897a858b1c7478f88d3150e0eea146c30306d61d541598acd17ae0af431681930c161452061c3750d920e9418c82c506d61d540388639057e030c05f8199051a117a162c72106c6043c1ba86c90622399446987ff0ba6043c1ba86c90e420d8c73288d30ffe0e9418c81eb032e338409780c1058a1cfc24b4311874a0c6408787210c5a2a54110831102661074320871f17fd190637d8bdb11a62a1c2f1c4f312e50e960878514871721c408b4311832e3c6c347873f1821070647e88ff120e15bc4fd410f92e619ec38e872106ea1b2437d81c10c5a1fb42bf8311074a144c6bd810f1a0201ec64c838a821f144c0e083110fda15fc316867b0e421bec499894912ba22f408743a583820c443f6857f0c5a19ec39086fb05ca0c0c18c89331292043c4ae43118ea60c4c1b582bd0bda0c443a041c18ea61c7438f872106ea1bf42898a25148a1c6c1b182e5074a15fc4b1894f134e070449c8c29160e) (ReplayFast.packedGroup 6 0x3de20f5c0670b3a39520f0c5fb123223e466583890459074614882c70bf6019c6c583890da22c241a888ad0356354429e8906839b0a440e0c2f301e906ee72289c2836314f40e841a38346238c77588dc8347068c17b82f511fd068e48c82f911f1063e2dc88e4817726c405d898c82a725dc0e689708223141c4b8850b12ee1a2c286867b0399035631c818e818b2b6c7c48918817723cc4d38ae71251027647889a5135e382c493409b9e721b140178b4e811b10f46ee4015811a18c44bd871f018a141c2878bff011a18c4390871d03622bfc288801503c218ec30f8979120230cc4b988e5123625242c5870f17b2215417b8293043621dc3f78423192a201c58b8661186d005604e801506121d4438f808d0c7606c4566811106d615743a08ae106da0c346a28a191b8602ec06a4015802a026c0a0c50712e1026e390809d002a078438f808d0c6218ec30f81b112f625c4288809b060621d4287871d07762ffc4be81a11699027604e80150a2225c204ec08d0c6225ec499809d018a044404686310e3a1c8431d861f03d62404241897c822306c408840c5802a25c204ec721011a18c44bd801512e224cc046863b1202141c0d185c71b2a07840d5897312362394041870f05d222741674015813a00540f081ba813b023431880150282135403381e10c76187c0d887510e420c4c38e836b0aba2bfc3a082bf0a62014426e884514261e747a58d04802b050426a871f011a18ec0d8830902a60c3400a809d06d62b3415e8e41017e3b3c03b409d8e3a0234318809d0b16031204ec153011a18c40d8871d0e42050418481e10e3e187c286809c818b00540a9808d0c6206c438e8aff0e42050418484d503c2187c28a80bd05be06841f0401582a6023431881b10e3a2bfc39081410ea20c240f0871f0c3e0fb41e8801506de0dac062850d03822ffc25a83bf0342162c1f0c97b1292246c302885b11050efe16d82df077e2cec1f040c58e3e05040a9808d036200541b587210e3a0c2431881e10c3e027604e81a105b60dfc1f8409d92f62bfc2c58605110628bc24740158ea202340a0830907a20fb40a984d50e3e18c431d874107ba0f8c1d086eb0dc200cc00a810b0ace11b40628515013a01da062c15302820c2438f808d0c6218ec28680bb0b2a3404253800b086500560a083090ea20f741bf808d02a61c7439084d503c21c7c31d80150c6206c456683f10a1a03145ff807b092e162c1fa43f195fe1354033858b08710f4639e868c82a70504184808d0ea2054c530873d0dce2f3a0a9c75102820c241b6850b0a261c7c04686310c761d041b784b902a60fb457a83c107420fc42cd43c185ba0b6c22f88c282a70f441e081531cc60b7416d80a304c6117e00381c886db16fc1b644398872117c3e2877f091f10544bb445f98c6329221cc4d500ce086c3a78ca511a6212420ac8e50aae25d21f0c4d500ce01ec05e83e106fe086c1fac74f1a8234920e0cb73006506ee49981c11235050638f895d12ea050447281bb12ee13fc29981490b521c844358949145a2ba20ddc08d0c7624040a088e50e3e25d4318897b036225e40f0861f0b3a1c844a48c990e3a25f42c58aa70b8e1354033857f0376086c3a7842308420a8414f88d30ede2a1c5818d2b03521e620a0c513011a1c7c4ba8631036218ec26a81e112ee13fc299872112ba25dc4bd89790b8e2404033894918fa143446988d712e62a1c58187a110e202a40d482a1053e05020f0c71f03c20b8a1c5c53b13090d364d284c513150c6648384c512050c36011801f0ace1d6206acacd0aba03545ba42398a0e25ca088c31306d60afc273811083c3141c38f823912e5070604686310e420f7c0e0863b0522240417489ef12f507060d1870f011a1ff4318829103621c7457f883c834706c44bc409b92f2246c4a4890112ba07844bd408d83621d4438f87210e3a1c6c172809b0a0e143c2888bff011a292c6848b6905c236541b1808f034624544a089390e1e172468741a397fe023c1b182e117b6365446988d90ffe1e047c98f1d1d5e22d42e4858f1a1d023e1b1894d132a23a448f8961126e2f0c545408d8e3e1d4404d85070a1e2ffc288871b0e3a1c840d881a306060c4c1708975011e258449b8d43151602341c588d6811f132c0e0808f11d9070626581c112660c344a388e11a76287c336430d89960a3447242e1932e10e426589a283471c7c3a8809b0a0e143c5ff85110e361c840d881a306120c64170890b12a6265c49e88ef061a268a18cc8f91242247c48a891711ba0c36265828c85c306c4390871d0ea2026c28385110e3e143c5ff871b03460c24186870f05c10c3637f8c9d0b921902170c7510136141c288871f0a1e1c6c0d183090e4224cc4a4897317fe23945688239899625d20d1c7510136144428785070e361c840d881a306420b1c0ed89251daa17b462585ee83b71c3c48d41a38e42395204dc7510e361c74390871f0362019c04d851306320c74286830d198e218c06e8491122e24bc170894681371d4438d871d0e421c7c0d881db0a16026c1818b69062600f465f803d12ea08e40d188de847308e44a441a3926224ec29981a28473131414c845e81371d440ed850b0e361c74390871f0362026c11c82e398ce25d211cc06705ca182c1848d95126625d411c8ed9130e)) (q (ReplayFast.packedGroup 6 0x25140a68915126201dc59089d48143141c28780a1016a0a4460e88e312ca25840418ae3160e355a05ac3891231028658482910137246446e891f07ce248a03bc93b0aee24da024c36307523cb2010c0110c6601dc0248a71004101260de8dba8043038c00886330066128400886330042026c39380e30066144c02481d50e3e0d8c03b80671536128c30a849b0142068420e80b481430d8c0338efd0142234407085ee81c7008428980110042143403b809b0c661c9c033871f00920754071856d17b623444608ec3164a2d844ad83bd026d038e017836300ce185c30a81a1083a10bc1fd80e3016b031c29785310b6a02d446988d10ffe23046f7807f1cfd02d66ca836300ce3b6c2f78bdb0b9238cc7618a7f0cbe23141ab80b51dfe1ffc67882c481c70d8c0338efd014221444688b0f01c32f6c53780e31c6502860338b5280ef026c01080110e4e1c7c34e80a10a26075403b850d00ce3e5446888c11d86054a050c09b00420c7c008871f1ef2144c3b240498e4e1c7c2868048813700842868021173e144c008871f0e4e01240108077863e01da024c98100ce20a473580490b9227147178d6a80ef18cc3e8404980ce3d84499897112e62ee42618cc112a226cc4d8832913b100860248b9f0e4e0044010807716be0d8c033871f00260284134809b05ca142c1928ec311961e047648c3d12b9028600980a10e4e0084008807716be365431980670e3e07dc0f982e502ee142c1928ec3118a3b4c3f98f3c81431c9c008802100ee2d7c1b18d9500ce1c7c050409b8e4e0044010807716be0d8c6ca863300ce1c7c04d81f50143068428583251d86231446587ff0f023e3c7918ec88137012400881e31b761b8c6074079823201e451c40778042004431987270e3e004c03b830b037e046451c835500f308bc0cf40779b2a01dc4af89911306239c04d891c80ef019c03b8919122e237424c891f0696245203bc3631b2a019c03b807912be260c473809b9ece24d203ccd9500f2279c472805f01362fc45ad409b86a2017c2dc8d2d16b61fcc4cd8045129901e64988f89020901de47b806716c2256c1de899f12de3e144a2404980921c7c73580210e4e019c4c08077014201e404d88f48143019c4af894b185a0e142d7409b846e23846d188e280f3017c4ae82f5184d01de48c8cc91b46245a024c049002218cc18d807701c2026c0508b970636001c01080110c66067c00f807900262b0c56a803281c31d84526409b8636008400886330e4e1c7c3e8809a8143012400886330b2210b470380a080ef09fc03b876107ae0f340248021002218cc393871f16be026c79a80a119d200cc28080e10275028638f8933130239ac008872700ce10b424d861501421a74297853107be179204dc067031a026c5b0895b11ee0dec4a2409b8286162203bca4d002101263938011037208c46dd81a10042365438f8049138e23dc4e4894517ba24b43508cd880931c9c0248011013614540dc86330e3e39ac010810906c2019c1b185af00ed0426010871f1cd61a4c00886330092042404d8515001606e41188dbb0e4e06f46ce821703d2004c0338cc9047607e4134836106c6327c4ea89e7049a30f21b0c761149508ee6648d950c6605dc6ec823b193e1d841d5423b93aa0d444f38b2683d31c9c033871f063607940f4837706c608ec1b0852f018e0df474c85af1b523322118c0110092026c28a81b90e4e00846ca871f1cd618cc033869d046206f471d801303ee07cc172831b02ee0d8c7ca88d311a21fcc3ff88c11e7a3afc73089d51d4908c6008863302121c9c6ce86c5005e11342188e6c837300443198e8b14e200bc01686c48137002c3198e0906de315430c81bf0135050e6ca81430319054e5b0899112b6286c49641439cd6019c41485c91e06050c1a389231772247a0a1c06711c2245c78c8e4b176d012600680490a160044319800d1e0227da03bce991299012600886331e0206e430b86c504b2008400981f70636054a010c0110c660754024823100423cd428a40218092008438f801103aa18cc57882310eca0c5c39383910a5e37f41b6800b0fa20afc58c833b08ea131c0c640218022075431981430212008403b836c87230124025839106db0db400643918096012411880110c660c5c0ea87270e3e002c3e882bf07220cec017818d1c1233a2118c317002218cc57881d50e4e1c7c2d985bd0ec2004c6d0800d0212285c29741098892050a024c317002218cc57881d50e4e1c7c00480490b6616f43b0850b142e14bc24d8d808093004411880070212283c02487850e4e24cc4a4801103aa0eea1bdce3306f50eee38f89811cd625dc1dd88d11182353c4b843bb87260eec4bf41098e3e00440ea863315e21d940848e6b062e1c9c033833b05760f4c1e18dff002626040fb87310342231445f87ff101224cc4a48b8b05a6031c597418d9cd60efc0c68e2c877f019c5f088d311a22a1c4608e831cc22d8447b894506f70ef4568899e831b019c7198731117e28b40c6857719822e644a8418d80ce24dc4cd894d1e0a1a8455d41098462004438f83170e4e38d41608109031a0dea118c317002218cc0ca8e3504622e5a1ddcc2912f90416082894686db0c5c4e5414386da3bd40a1436f885618521b6c49f0d8a3cbc0168e8e861b00544bf422d863e) (q (ReplayFast.packedGroup 6 0x3d44fa41078e8a3c9c74840f591a223045e940e78cfe039c034850f0e4a084a073c0670cfe01a433c80e70e4a3a6a073c06701ea19fc39180690d0219e432b80e7125624844938ccb11f2247429e8b710bca189446388bf06fe229451688430daa1d1448c82690ae60c246cf810681cf25c433c877d00ce03d433f8723144e195c0738143029614f45b888c7117e2294516897b1ba225fc092872511f9049635182c719061b541368f970b0237442f28745024a0e6a0a5c51311d5050e32b87230277017c2a4897481cf019c332872f118a2124073805f18be25d2073c0670cca1cbc472866501ce25fc4648871117e28b42868e6517fe25dc3a28251076a04ec6548579174a052a07ac0f50cfe1c8c03486790cae05540ca850f0206050c4bd410380ce248466581031239050e40b850f0e8e234c46887ff1182050c28983c5054e24ca0aac0f50cfe01a433c8155032b24b44e18945122615640d841558cf21df407a806902aa1be4385892719962214576415581ea1c8c0348657092205543a488d311a21ffc4608195124626bc49d89090522310a0cacba912e9055639187251e9103d633f80690cf2057c07a8725097504ee46488710b5225da07ac6790cfe1c8c034815f01ea142c3928ed90276065204ec09d131503d633c877d02be019c1bf80f500d21a0c51386810cfe195c4bf8155063a07440f981eb020e0f74134833b0a263dcc5898e9a83d7019c3b0849103d625420f9c31d06be1c4c32841d182be19fc39180690cf2144c286866517fe037439280671db23a6c6948f10827736547a0813b1d26245c497894f0a7a1e0a0afc6790a1e01a4391867f0cae260448d897f0e1625dc4bd89750d46041207ac67f0cae19e439180690efa03d40af8e49016a07cc6ea415f8da2057c6508969123223fc49881b185220ba42c6415f92fe057c48a88fb127e1a8c641415f9826057c0f0892682bf1c2c4ea8351117e0d9c51687470a0e063207ac77d12fe07dc368815f01ea24e448a88fb126a362c0d840f582be304c0e88ccb0d460a44486819f01e907460af8c1300ce17940cf81d103c1057e0338ca112c6057c2f241f7816a39240f9cf4f03e6257205ac0b5122907ce35183890ad223ea0f6c93f121a25a4430895483d32be44ae41e392ee25d4472893312ba14dc1d241bd926606ee71484f4837322f447188ff05e224c20d9c97712e623944ae8b2d126505d60c9817482a71c5c2e241439226240c5b889068237019c4e1893f12d2262c70b828b1b4d01a63928a2700d215d403487230cfe19e408d83030b3e143c3b2871a82370d8c08d8765083e141c0a9411b823614144ae897b06c60b2446987470d460ee208dc3170a26198a034c67f0e461a0c51386810cf2195c33d811b0b3e33e438d85f10286087c20d8761057e01440348547032a1994033872f117e28b44628b0310923c441c58f990efa137462f86ff06320d344d486a3161906564ad89c3122623dc5ee8945053215641ba4143930219ec08d871b0eca1df4289810f0442019c0a185471a0201a403d82bf06761cc44628a8712ea24046678999133a2c4c667827712c1050e3be806706c625c40ca853d0366385a08dc06705ca0c4c1818363023606540cf81430a7a26a448386250365050e4568142836726a4483894f12c61a8c229419f9c2e262a0cac72f0bca23144658ca10ffe1e0433386a312aa24fc6af890c831b1a8c145410987c604241ee411b9386046c58381ba82b3186c4d44153860239920a6c2210d760afa0a1c94b131e3b6449a898b0532056209dc8dd1ba22382084c2571bed041629b854c81c718b41968ce10c5a144454a80e18d3e314c0e540d794f20aaa05bc00b085604ca050c36907b1026e3938096812b012431e40798a1e008203ac65f15fe2b8c46988d1123621ec71388c104f20a9468c40498e3e220400fc0210e3e18cc28885070a1e004c00f81d515e20c5c6d08e6b0d261d94561804900ea07e403c833b06ba260404a87071ac61cc204ac9ad132e389449e895301ae0e4c1b3407996a2065400682bf0ab601cc2748025089a12fc37a407587a613dc0f182bc809328e41e68dfe803f008428880130a0e18cc00f831b009206fc01085070c661444009801f063601240d08b9f123601d449982eb11c901d6283850f1266239403a8d57010625ca03ac7ff11a63582024c3551ed9007e01085110026143c28386330e3e026c1aa807901421c5c00f8075003e004c0f982850ab6025445d80e30cae0384199855b018a009430b8ddf0c321a744ff83fb07ee1d1c55a84ed11a62344393856d00a21ee44608049016e3b043968ad681c7004c0f982691176185c34e872706c6031420b85af1d5e245c413894681c3185c6ef86e508161bd203ac1ed04ce067c0118584803f0d5400980e103e6067c00f80951176377c30c800907ee01d427685311cd636fa070c0e11c760a3a070c27d09ed02863198f7901c21d9203cc633061601e204dc0210a2206840df850f0a0e24cc04d871f0a0e143c04a80c5014224cc45d80e312d6238c4b289610aee020c2788d570f161ffc4698b8281c7143c283871f01c61ff43ff88c111a622ec1a8873115160e240d9865f1c49038e1488b48818b031446f891505ea24c2070c1f703ea0d54142819e81431c7c28785070142) (ReplayFast.packedGroup 6 0xf240088113015f2734787828507ee305202cc2f3075a0a8c0d185131211009e4608b4510160e1454080ef13aa119c1a4870b05261dc43f88347072200e43c8878d0f121f3c3f287a70f7a25fc4eb805916ba0bd4032832909ae034c01380af107901660b2818b168a03bc1c2897f01b6312402c881b004e1aa451680d30a322afa1c8c70b055a0ac4179816512fe1e444eb8390874f18ec18d82890a222e5a1d2c51b10790e861f58caa873f12ac2b885a687231f3c0c5437d9bd232f416e437b9b122a3c5ed4163848623bc49e8163132d0456339887d02290dde334872f117e28b446288490e8a1d2423186a7023a274441a837708b2100c221437799a6138401c8cc486eb32cc09f4371951e2dc21b7c8f512da250c11f899c82b337540ac435791fe24c44b48ca106ad02e646b887111a62a1c4248af719de02e2146c91111ea250c146899c859331bc1008c5e82b701446e0407d810201f44e9412d8eaa0c4c1b583db07c604b41e3815a84b30b2451c82591bf50db60188e8486d3099c0e183f71d4d0d9e6188851145e2bda138c9970e1e247a133c5f702de316a114cd2f15d108762bb88190b521b3428488c51a9d07466a48970824f020409340b7845204241d08444815b18b405b404b868e0872002c09f0a1a004413382710096001446288c7117e23244248891145a21c474681d08097027c0018507000a2324438850b015a09c4395850d12fe0d9c3168f35015a18b4393828516c603fc3e58a37009614bc62d8d87074e397469a404b815a18b4181804b021d0d9e551897911ca08dc4b8897d0d42015a142c62d0be50746393894907fe25fc033897d12e2239411b86a109b2136c37f84c900ba193c65487c904061002002c5070e4e2524285872b00ce1434399872f0676195c3918f291d7639ac0258dc103a222cc2f9400392ea09c404f85070a161434395856500ce25fc27f890105c625c44728003000a21bc436884911822b9c62f8733123608060288366800b0b1c2d4800502920aba001c97105c625fc5ab8002800b16a40a4895d0b4e12ac25684a907fe08044248ae718be246c02880551b820b0419d821f02ee31bc45f8a2d1022148c21b847b0cae2bcc1f4820110f60a1422186270bc220ec2e680048403217c4628b37056e0a12001c06712fe13fc171897111ca13644228a2f109228b4408886d118a2e1410085230b4e08dc399872f024a11fc36682250f121d2c3de8419186e110c00180d0850b15cc2918d7308ba0fa423f840901432824221409f8a0e142c51d404b8612012c017809f1c1d012e18480ad088a012c6598de90065012e18487270062164421685031a3a37dc0508285093e14bc0258d8706d23702050c3090e4e04fc050862d16c639da1b3c33b1b810d863508cb482130dac08482bc84170194000820a86af0a642c642738ac20dc42b08199058615840cc85630d1e13ac2fc41e1924e23e4495862503c1093614b829513a506d60da893111f624fc4a08ebd1a2a09ca0dac1b51e9e0e247a88f43162906d676381b50bca234c32d87ff160625ac4df890f05da09321aac72f069b1c94098434b80ce11820f0c919124e245460981e0832324144ce827703210cce32d8272865314f43ed43259dc224ca18cc901060b0f1446e82f112290c0678a81b702450be645d8e96859318cc53842a795f2233467142a58a6e132c27c86491b1d01d64bc897d126639bc31885070a1e187c4bd83090d561c1c4bb897315c627b403a40f78a7a03da147c38d17890a1616c861c81bf037c19c427f802a2602048c303012108ae5838a968243161c09041319eaa25e2026c763043e0f741ed8157050e0092003c35d14920bf41ce8a7305b6001c19c825b02e608ac4344007809a04c4003404d809a04c4004427d8b060e343a4426d86a231ba133c30b022504d618182db143204d46db42578606070c16d8a1904a304d4051424d8c4a27bc3808b0c848b165c5bb83c0847715cc29984c50c42164c46988490086136211bc57d1a3503de51780f718bd08c603d8c90842f189c13b8acb16aa36943ca866b0db5084e513830e83ef11dc34b41f38e1e30e20f5c305111102ce26a80b283b3019c2a541d18a160e7a0d8c4d50fa906563958ec281af1c2c06b415f8b8e12020aac5771ad9052e38485fc8277019c70640fb8e1603ea06ac00b01a901b60ea806c824b1c2433740e58e2233d201ec1d50079036e3858f4c801b036c00640df81be0032004c00901c9001e00380e48147001c051411b80ce262c4a584410489040e48082f903b103d647388eb18de23da073c8f511c6236c62488e080d31c8c51386810cfe19e432b806901ce057c0a581251302144c31c80f515ca1d844b888e502aa0374081892112c60d444ea82f517da2312081c53d0afe1524694805f19961d1207ac06712e2040c3b0897f0c26046c07a89610d4623a449b838906a21dec3a34103820604ec0aac99311d2152402f891e82770dfc06e806701ea0c6c0ab83dd06760d7c39888c50fe62a1c2b781bd072615fc49c4103820604ec472414b8cfe260433f872302be142c03486790cae199428680670e5e2314424897100ce23944ba8c5f00be332c0828922824b26044bf8bff12ee25d409288bf145a050e595897a824b3ac45d440f581ea15fc306892081eb))))) (q (q (q (ReplayFast.packedGroup 6 0x13c680807b00ce1bec2bb84f5150e234c63e894900e70d940ff40258c3e019c283877d0e16246c2878765144a009403385f30bea103c0c98ddf02460db423940258c3e1c2c48d807300ce144430f870b1236143c3b28a250372104420785f1004901ce033850f0eca1c6c51285110a0e1bec2fb80ff057213b4298855b17fe06ca012c0670dfa2394480897f1266257413b8389069209740398d97042600945dd82f704190d264ae806712922fe440f85070ffe08fc4b943279a762c1c5a4431b85fe30aa16bc2d71d450c160cb83171d2a28c217fc63705fe375a139cf871c9d06660cc80ef80ce09cc07742f783422c22175c06704e60baa17aca9b13fe1f7c01942eb81de1d02042c43b0df61974560851d010903be347806700e603ba16fc205040e01f2042c6fd0f1230dc19a8205040e1e5404287668333019c13984ed00e60c3c2fc819903260aec0128d970e8211ec60486e90b82125425f40ef81de0b162f884ec85871c8c5dd40ef80e603ba158c1310e5d0a265ff89f511a62a1c06e897300ce1e8446b887112fe25c44bb84f312ea14cc1cf891b11a6212460f87aa8447088c4b94147869e051a0edc1db12f109fe13f897e84f70e240418d2d08e2248213cc1ab0e8a234c5438b030c0a1bfc0de897284a30f9c46e422391ca0f9c4ae40f38d3a03ca0ffc6350d2a0c3a08ac5550afe14f467187491742118c13e8777107604544db8c3106ce07fc42841158b8e15fc29e85ff08420454221862f0a4619d43f388c90d61082e47c88ff001e30ba0e6c91f120a25844cf81cd126d0706492893d19fe259c48581c1137907ee16f825105b5067e50c84250a2609420c5c53d098a19a4317872f117e28b44088af306ee14920b8c50d0606141c6b440698eba01a42db867d0e4a05c20b2c525064e1d2209dc9830a66265208cc2c5124501de4ec80770e89044e71e872e813302643938f94820317dc1fb8a0481eb0adc4bc40ef84e613b42088373058503961b58e4c80132b846e0842514a605bc0e485431dc6096c19c87270202002206dc30319f503663af8c0e811719e460686b70e4619542358dbd1869016631c8dd6808b1d9478a40178dda1bbc30b8615096e38ec6aa81c6801f003c2878016803b0a8c18288fb05d6236a007c977008a23046ae865700b218d400781770be9003e022805911821c2c1a387330a62357432b8017003a1fc414982b100a213b4208895d0c6a1d7c2c28289001d0166460870b068e1ccc2988d5d08ce195c5e58a2b008a1b2400b801d10161fc414981310c7e01644b389a30ebe33cc111877105620e4c028893d09da0364159405991823574098863f0e160d1c3998467179628ac0228017003a09e402c89630f221dd43af87e50f52022c0bb8185074e241a045c4d510161fc41a3870b05262d74158820b05d60bdc49c8d09120d01664608d5d0e4604c2022c97712fe0d1c38588c114562efc013c5a312e9005e3f888c1068e1c2c013801100b2005c022808b18ae036c4d98bbf19c9036e3af89ad03a634c449d831d1a41022e01388c10bb6005c1a3872b0115011600b8059004e23041a3872b130e01142ed808b8e463192022c8c10e160d1c6ae865700221fc44c4862d0bea05dc5ae82e51a621d7c391813a802f0164013801105461d8400b80451312293431682b30a160382022c01700b21fc446082a30bb63bbc4c785130896239c05782f71205005e02c80270022230400b8eef0fe2022c3b08044802f016401380110fe2022c3b08d31068e0a4c28988ef0096039400b8013127a05dc08c890a81170d1c385829305ca0c6c18e8309142a0ab4057817700be036c4774027804e016600e895c804f23043958059004e1fc4289808b05ca0c6c1848a1502ee02bc4bc80db8c5a17dc502800b0d0d02be1a3870b05260ab450a82a3114e31a47b1408b9182009c3b08d3112f23bbc022cc0f12fd009e00e87f111820d1c1498027008a26144d1896301161d8428988eb0096005c49c8ae5120d022e39580598cca2cc2022c97111820d1c637402792f6230438582930b8e20f4598809f01b9007640588c10e160a4c4ea8385168a195c1a48a8103f6009c00e85db0262011402c808b131600442e383a51309022e46089d5003a176c09887230a0e143c1d682a317fe31f446c87810a22290a02cc72b0c621adc61a86550e460fec271849b08d21bb43ae86650a0e10ba022c7f111820d1c14984d518ae16e4637872311820d1c39589a10a2603d200ec0270d9223045a2880b070a2a0407789d508ce195c38582930ee21fc41a3872b008a2854156879102ee225c33b863f0262320400e84d509ae00441a9819e803b23044ea80270d921c2c149880b070a1dc45a28467150203bc3f880450f22225c33b8a15069219143e781650316073c00e886511822d144058385150203bc4ea84670e160a4c007883d0b3a146c2a84045804e23044ea8657168a0eb415182f300b201144818511034501164608b4513aa195c013805905ea0b9c364880b070a2a04077846706921c2c1498771068e1cac02285130116144449a408b8a1a14444c48665015e022a022c79111ce225c3c4827b0cee081c022864506861e8202cc2f505ce0b941d687f111820d1c395829309aa315c02c80db11be13ec476875d15c9036e2898665135a) (ReplayFast.packedGroup 6 0x19c00a8bbb1292144c2bf81e70c820a342e48659107a1e6c10d88d111223b640c188e483df143c4a489710a26239438f8975098a019c2ed80150e3a2eec3a9897f123625f415a82930b9207bc3e6890083df1314526897b0f0e1e6c4688891030507a6512830083071934327843d087e10ec1028207040607a43ce884503de1db429f818283df12144e88583043507a6150832b0ed61d3c2c189d083c7222c3ce864d0c9e0a7c21f843b040627820edc88b0f3a147c1b041c990a22a1c51788d3041e2bda0d3c27d08c627420cdc7230041066635481a7161104e653189da825f1c943938bbb06a504b611582fa81ff096c458409b82de0722017c7270626026c11081ff0a2215d4187812d1b2e139c27480ff0aa6122c29783831c4200bc0168e0f086a071c27b412d86263b1416084d30589026e316809a814b013c77d80a482471cac12882ea821b07a448040df8606006c28785131ad103561478c4b15950306100873280db0c4c3af87550c72065c28680130fc607e40978283146220fc03681f6814f03540cb80fd0026030418a408b8c6a013c640885d01161ca4053850701cd029e0278c8110ba066c11a822f014e0e8c06f40a78c6a029c17a8b7e81fb065c31c831703ea07e412a823319be2b8407e40e78a7217d2045c62b0115033e5648c610289023610282030119025631a81e280ef2604023c93311ca25cc4bb8c1b12b900961b6843700ce0cc40738303004a2d7c023862d0a22095c4398d97026a184427483fc808f0cc40128b5f01ce0244181836d00ce144451282570a1e011c3b28bf5012a033c086830f09a601da067c06709ce01dc1a4409584ae2d7c0488303086e019c7628e4d09d2365c1fe8135085207147078cb3006637dc09583d8808f0cc40738a2500ce143c1b680250a22095c0488303086e1bec38e871f0e762eec5ff82bf0e8a13a46cb88d307fa2a1c20e85e2804b0cc4073830306da10dc0338025144a143c04a80150e3a1c7c39080710e762eec4a482bf12fe13a40cc8979008e257204ac33101ce009451280670a1e1444181836d0692088404a867b0a8634043b28db71dc62fd413982bf061e11e403b40958662039c012836d00ce143c1a485111cde0bfc4b9897702462572012c12d004a18d41a4402586e60cc4073830306da009403380cf0a221c8c3938097012a25f42cb852b0cf617ac1e084ed02722ddc659897f093a365c05186cb12f5033e067897f0d4625ea067c36d06e6019c2888bff0e8a25d44bd88d316060cc4073830306da009437c86050342109450c813503f60dfc7718dc106760cdc0678948825b019c28780670a220db438f8bff0e42252400a871d17760cc407380250df202dc79388d3160625ec30281a1143201ec1b240b7802a0c0c0728755025a07bc05b40e786620db4012825d1d66005438e871f0e422eec0ed822906e62ffc48d80e712e625f44ba897b06122d3454981dc81cf1c3c4a48f2711b21e044bb895d12f218e4073422983b63acc3908949002a1c7c12e833106da019c2878a2917fe297c79341db9d661c844a4871f04ba0cc41b988e512ee25d448d81db045218b4514895c8663097419880670723143c4bb43798ffe2f7c4ae43738a1e019a198c93306e615dc2ce836d0df623944278a8711a60cc400a871d1ac10cc62ce833113010dce1b6897286630db41988223844625da198c7071d660cc44bb836d12e61bec2bb837311a60dde54381bc86e72b8c54b83671775077e1c981de86db141c03343678e4a25221b2c9730b160d4e0ee8974869f365c2a18db684a31c2c1288918866335944bc4247869e259a067c0250dfa1be446988d11606202c3028603065e0cc424383ef048e05a40678c0a83bf14b41bc40859506227a023cb93004a2ffc7a988d312f225dc46a88a518fe2344446882310162a1c46b86fd0df61be44ba897d0daa10fc21e8ac904ea193c3c4826f12e6081c3b380cd010a077c02342a78d460a9a1a7c70f12310d2677d898085d726d43858922857300c40168ed084b3242c38788f8829b265c4b0890517a2266a077c0cb0a4901de033821f082217dc15d84ec804b0964012861f086e019c03b80ef033210442078373061e0bac38b814c80ef0ae44a48067004a143c12c80770d16144428380150e3a1c7c5dd8bff14be1d1217bca5f18f90ae6390802484a3094448f42af91da265449d8083159d01de03380250c3e143c00a825905720eb4514871d0f5a141c5dd82e50efa072c0d08721129201dc46987ff1afe0aba15cc067004a143c00a825d12ee246c38e8bbb0e3e25742838bff0e8a23643c0872101cf25241c28c0101cd0976288806684b3076c01280670a0e187c03880670a1e00544bc85111a462a8c009831711ca25dc4ae897312f60f9c12c8932804b260477d80250cf63aca109c69d1e1d08365f3845708fe12c20ffc51100262f5c18287e3185500964c0870b0c3e10dc033850f0a0e00940f189770efa246c0ff89730626088452280670df615dc57188d3150e13cc27a841d00f630240998d97147a0f0c68641ff80ce0c4c5dd8bf50425078e50e891a8367078c4b94025930200944ae80670e16143c28385111236187c37d804f12e625dc2bb8123037a2a1c4698bdb0e4a3082091c04f00ce0c0c11085431a0236dc6cb82bf0606)) (q (ReplayFast.packedGroup 6 0x1463a84d500661cac2a2804b00da0be4393897501ea03742fd82c70e1225fc08989730e8a118c46288bf1192296c543887102420874418409389aa00cc002872b01261d947c84093806613544bb80050096151463a806d06120b6c0e187090a2a12444a4830706fa31ec05e8429012603cc30a406d8e560c2c0df8f790eca2adc31981bf094632ca025c005006625dc39585450e12012c46988d11092230439787330676370402884dd03621c8c5d1404b800a1354395804b00660c0c63a89770a2a1d243a2837f0d3a2eec529842506fa070c3918c7b12ea16542278429094e12a40a78d728097001463a804b00af050c4bf404b89aa004401989770e56151438488d311a2076446080c0800b00cc39584d50096001402b888115ca01b405340578022000a002c03316be000c019850d09aa2d7c4bb85450e121c8c5dd800505622a8c464897f10e225e4472897d046e015a025c9770e12012c04e88c51092143420a87271ca90276025803312ee151400187090e4e1c8c367404b806625dc26a850d16be00444ba857312f625fc48d88e50d4627ac573403389aa25dc04e89750e4e252400885450e1200cc01e8491173e311c7968f2b17c631d446288bf1196354428687f310121e0406281eb1b0900ce26a804b12ee02744ba87230e4e2524008862d0a8a1c243958bbb006639c479f85e4806702ec63a8977013a25d43918bbb0e121c9c4a4854507fe00cc75d850d118a22fc4248a2d09b6276470988de806725dc05d8c750ada1354025809d12ea1c8c5dd80110c5a1cac5b18727129219ec0db80ad0266104c559842d08aa14bc7788033047a1f042be857b0a8a1c2446888c10e5e1ccc303822513c902ee26a804b12ee02744ba872317761c24008862d0e4e2524395854517c22c8c46988d106760d1c42488c11d721cbc7948e7106260afc1ff8d76813b0274469884911a2131402589770a8a1c2426c85450e1223043978573098a208c291845b0e66089429280ed0bb60fa4653409d92ee15cc2628517009613542a2870901e2063c26c83ff03be16dc6108d6500820c7404e8ba10175077e7a987251e21063e4bb804b01e213142ed85450e12063c32b828507fe13620c7c57308c61d143a484c50a8a1c245d484f9117e12244088525023a1e544e888250f7e24cc467817309c20fa422c840882e700e407580d081e315cc26285450e1221144248811118a1cbc39980e9844a1494076852308b61d243a28463023a12244f2404b81e2012c4ba80e9126625dc2b984c5075a1514384817311a6234446088230e5e1ccc291852508b603b4112897912f61e442e388150f4204dc148835a82e725dc2b988cf12921d14092c7250b1503a64bb804b12ea15cc26280f10a8a1c242fd80e90d92049446288bf145a2044291818f026224cc5e388cf020a1d2423186b5091219243cc829d0f4104963af86310e5e0ac432b8b9f0d6e1804376840d0926071c0b9865481d303a42b980f50e8a118c0ef897f0a8a1c24399872f044a1a9c15b8125127a24945e38bcb13c9077e2b980f508c61d143a487090a8a03a42fd84c5118a22fc424881112fe1494353811d126625e448d87990cd20a442af882f1b1e14342e584271b6103a62b984d50a8a1c2401e80e901ea063e3a489330e4a0f7a07ac8d1118203d44bf40e997762c84158404b89aa0044393894901d2012c01e872317761f02025c7271292246c074893312ee315c46287f3119e012c6358c7481d325e426a8727129203c44bb85450e122344460872f0cd2063c0748b9f0921063e008803d12fd03c64bb854503be03c44ba8727031e0d8c4658a6f0f021c9c4a4893312ba25cc6c18c6a81e3077c078893283bf151446888c1031e04444ba418f8e12135439980110e4e3cac01e8d8882231514384857312ba36644a485450e12234407cc8c106a903de2d4814901ed01063af8c92803b260400e80e5008209fc2878949070a1d4c2ce806712361c7438f897d12ea0b8c07c897b0b9e32244688325144a2a9c30f82d108e103e63a9871d0e3e0b8c4ba897d12920e14289859d1e2a24045e889790c5a142c5128aa70afe0bba020c0e5003a26040208949067a0a4c1d685130ea60054287806702221c745dd8b4301f2234c57287f30ffe063c42941838c7203e2088c0671292005408880f880830074072898104fe143c4bc8949002a1c745dd871f12ea010457f806705262d0c4ee88d311a21e8444684c50a420d844c640418e3e25d40338293070a0eb42898753002a2a946878c9b01f201042e488d31ef223cc1bc845081cb1c844c0407d8a1623a200ec9810e42142c4c0871f003a143c06e401d930225244ae80e5030601f46ca89790e3e25d400a871d1776144c52381e7003a15fc49983930e9e234c38f89750afe144c1bb401d923e266c4ce8937120a266400e81de83cf291c316850f01c101f64c0894912ba03940c1871f0e3a144c3a980150566143c4bc8a4712e6019c30f8975177615fc4b8897f12360a4c4be8c4511ca24042e78b1d0f0e174410d842310a2220c1ca8c8f034a01f20c1c97906261d4c00a8a47021216fc0ab868f0621039638f89750e3a25240f7850f068a142c06e80e51e96060a072c50b068a0c4c2ed85130ea60054072897303ce18f408482570b7e0674188418392e6) (ReplayFast.packedGroup 6 0x5c002800b0036135400889750a260084469803304863d72019c4c50e1225ec4ae811512e500864ba853d098a1c244248a8709ba13640b188e50bba19d402a805d0f4224cc14d8a4e802f14f4262870916e21524462887b10922a1c26c816311ca100c202805500ba24040bd897a8017246c00589750a7a00140318051002e231442488e515fa2a9200bc9750a7a1c241588b3106cd002e00b800b000a1d74684806300a21c2426a80110e4e18c4607894900ae0b943918f2b02623a2446287f31236135414980af09f5005e028872b002e008439382f880430144031897512fe39a44bc86690a91005e00580510e562d7c440400b800a144c00280210ec20144395800b002e293444040178016001401083ad00a2246c6e889490e4e142c019400b80420144002844b0632002c4ba853d00a20014010844b002e231445f87f30ffe00e448d89790e0228b426286c90b9224cc2e389010b4a061435a84e50afe01f201cc709098a1e845068932802f014401080050896002c4ba853d098a1d8438482b116e231bc32b82250072005c48d870906b225e449982910f421e743cd870511a621dc44388050b4a2404733897b0c462c3201cc005001625d45b8865700a214f438482b10042112c3b08017095e25ea00bc6310d6e142c00b400b80a21354002802108961d8439580110e4e303c4a4850b05ca1c8c04980390d3a002a049c1311b2a1c246ae8f590932237448f83930986344201cc8c5117e1fcc51689d9116d002e3b086310a161c8c60786150c2e005c4ef803900160fec0e3802d02ba359c2d885bb0a5d00e62858761158a10bc6fa83f907960f3c1ea839702a50086002802100c6142c01c806d8e4625d2031c51300090086002851300a213540028093007225d400887270042252448d83211ba20d2c7c04051800a142c028405f8a7a1314384885f118a234c031405180be01444ba853d098a0014384851312e615fc0de8851150e230441188d318de018e074872e80bf246c002806d012618d402887090306252402f851311c9017e16389750a7a131438480ab00be018c1848a7300f613744228a85013b333c4b9406d8126001402b851300a225d448d806d12b9018e4ba853d098a018c03688e312c215fc57e804b108901b629e8e3904d9018e4ba800f12ba23441c288af193623a2028c4d5000a0044393862d129201440318f2b00da144c04981cb0386099c75383ff07ee310434e820b1236003c14988d11686238c42589608127142c002406d800a135400880510a1618b407040638c5a142c0f380578ec20aca028c005148e135439389490022015c3ae85130a16342460780630d3a01445c440638c5a306462081e50201015e26a8727000a291c79589490e4600445dd805711a211947ca40578e121cac460800f04a5014646988d10ffe003c48c891f11ba08fc48a40398a2e00e448c891f11ba09ec48a4039807223a447188df071230fa01cc53d00be00e413680fb118a297449b403992c21e0c498403392ea14f4384897f006623143978669132e24f43c188ee80671fcc5438163006615fc4748905126e061427240338e1214f4334872f117e13140c5804b120a1e0c46d40098c6618b45dd82b114fa187c3168131021900160028033058e25dc26a85450e1200241d68e6f03a62e7c318801112ea13142b980390922252402588bf06a900e64bb84d5000a00cc0048e6f0c6200444ba8573098a2e7c3af81d306121cac2a28709029e16a409e83ed0072026c212837f0e92234c468884911820e3c26c872f0bba25e201cc4d5000a00cc7378631002225d45cf83090e562b8416081710676014463781d91189002600286c9006625dc2a2870912ba015c4ba85731b3225240368009054615cc2a2870900c61d24231827d012621b42d48ca9075e1e6463787a70071024e2a2870901f1018e2a2870911a2235c43880f68013024426285450c6a34a415185450e1215cc6cc89490e92118c13e837f00120cec63788c9007221c43d18ca90f29002641080088073131446288bf11922124408887109ba14945888ced0072018a036c91b00da25dc2a2870912ba015c4ba85731b3225241a88125164501b64bb85450e12257402b89750ae636644a484c5000a1b242fd806d012604443a4846304fa0dfc04e8b45117e1c9440886b50262148c324843f087a09346c7409d80da17ec01989770a8a1c2402b89750ae6131400286c9124a0274588886d10d623045ac86b4813b15cc26282c711ba22ac62782dd123e01ec0e48cc2812715cc088874480db0014318803312ee151402b89750ae6131474f806d0d3a34a43a2406d800a18c401984d50c960da46da4057800a00cc4bb85450e1213540088727007a25242488f310426066a025ca2d10221d243a284630a46149408e8489073500164bb85450e12001463a804b00da1fec2ed8057012625fa02bc00518ea01b402b409392e602e448d406d8096001401987090e5601b4049809d0c5a072c16a82d90e361d945398e54813b024c1bf89770a8a00cc0028c75009601b4395870905f20e743b2897f013a0cb408988bf119228b44388a6f022d024e0198005009601b439580930c5a0be43938975013a0c24539807b015a2eec05dc1dd12e502b604980330e56012c036862d0e4a0be204ec9770c5a))) (q (q (ReplayFast.packedGroup 6 0x23144648a8710e2333c08b404b8e5625d43b28a250a0e25fc26080788067018c392830901b229cc5dd850700f602ea000c06300020c2406c800794e601ec3928bbb000d00666ed8ba9118a25fc43d8ef312f9001e4ba850701750006392897500fa0d340038ddb0126232443888bf102228b446287f310f6018c2888b5f03461354163832300ba31d43a28001124626b4484896511da26544d88351030a014c2658c9b0d5a172435780330bce016c0d387930a820fa40c04001902228b40d1853700022584265804a800314dc6ed800116222372000c5370066006448589971372132c00040198a6e06140bf890f11b6051400c409397521cc4491835112c901762838062800f01f439580630606024400387650a0e017463a87251776024c03d8a5306fe1d2c468897d1a8e25e2049c0bb12e901f6287806280f3246c4b9870b12fa15fc5d940698fa638aa032c8bf0e65000e001898080c71c8402f400197662d141a882f3117e2c8c51688110d5a000429285230066069c064843f02f21daa030c23b12f5006e00d8c9a80bf005c4c0405d8c3e1c6c1858aa2807709bc36a402d807600b201ac4ad0069015e0c98175057a21a46f54055804a223432940078e4a001a028c2fd19660f64222812b1c1d013619c825f042100e61108d97044d00de16c8d1680672d1453b803280330d446cd8b230d5a0062019c35101ae01841548703052a14942918b2301d6122400c4001834e1e943df8b45119221c445f8811118a1fcc3a4838d08c60d44385801900020a5406882ad0556149c032817d041900665a288bf10221d241c6846306a2069c3cc87bf09a214940b98019052e0342018c50f002d008600781508037287c5e04017800a25c2005c57f0b8e284c54288110c1206a42d58d2b0a46108460240058016001426a801b0626144c3b0850b002e34c4008897501ba008446288bf150e28b44b9857f199e326c65d81bc80431354005801b062600143b080171a6200444ba850b18de25cc19d84d50016001400d850b06261d8400b8d31002203744ba85130afe017c4248a8718be056c0de401792f2001400d850b0ec2005c384802112ea1fec526897f12e624042bf818a8043006c00b8723177613543938949001600143b08011149a0d14307861f0a260c4c00b87090e5604c4349802110f638c40bb82bd0676087c39888bf145a1f041ba844709662ef2010c4d50e4e252400580050ec20044526851311a62764499813f06fe1d1a00dc0050a1625cc00b897f00160084181801b06fe0b7403d803112ea1c9c64c4031999e00c4428401b803625e400d84d50cd200dc4ba87270336006c00b8aa3004225243918032806f0dc464d403380160c0c00b870917761d1c6d188d11a8e25aa010c0050a260082016c03705990086010897512e624cc5e48e2908e1008601080050036005c384872712920d8c3918131177601e40a68da30372130c26f4021802e25fa00dc01712fe00142858973000a006c005851309aa005c05381b90e12130c01089750e4e1c8c4a4836317762e2449988d311a20a643ff88c10f42290478e814b0bae17546584021800a006c005802d0a2618b426a8017014e06dc09981b90041006e002851300160c0c00d872b09aa005c002859d006618b473a810f0b7a01344ba80dd00722a9a026c62d06061c9c3918a1716c614ba01cc00b060618b429e80310afe34a442887491976333a019c01712fe257426a801112ea14f4384803311822cdc19489490e4a25f2019c00b09aa005c053877d0fae220c468897b0d461d1c5a1837f129210940d0803315be09aa019c00b09aa0c0c6b48177002e1df40814031801628bc46082c88037002c26a8017014e0014289801b0c5a00444ba802d060635ec28585431a0236dc03d8ee31b820cec63788c5150e0272016c95d002e25fc26a801112ea14f40058017014e1c240da872512920ca41a08f3111961a8c3c081ec80370014005851309aa005c384871b144a142c172801b03d200844ba87270e4625241b18bbb0132234c46887ff11820dbc49982991e3a196c69388e313e22582010c4d5001606dc00b80a70e12131429e8d2901321a745dd8b47038e00c43928e8512920d8c1428c9b0cae25840c889368037005c26a801112ea056406e853d1a5227d40c68098802f002c26a80050eba006c0088975098a14f400b8d650c6a142c5128d2901321a740348c210afe3da4145401789aa002c002801b002225d429e84c50eba144c5b4802d00662914189850b0072005c32b81310042217c46288d318de0cec02682bf00aa21fa026c023050e0134028837f1696398a02ac33b0eba1c946ac894902ae042c0b283e30ada1bac57a40398eba144c5b4801b0072037a019c02d000a002c3ae851316d2006c26a850b0066037c1818039813628640cf811e80670014005801b0a16135400889750eba144c019402d801600143ae8b690036399c26a801112ea14f4384802d00721a7435c826304ca0ac421288c5117e2c0c5168ce30a16273a01cc02d006213540058005003600444ba875d0a262da401c83130a160a0402886f30cae005c06f8e0f01460672028c5c30972190a01cc0050a1600b4018800500161d742898b6909aa00e41818be90146047a01cc00500161d7428984d5003600444ba803396d2) (ReplayFast.packedGroup 6 0x12b429a881880d30a645c5832f02da1dbc0fe80ca809f005438e8001007a25d45dd8ce303ba234c03d8a8714a62f040b5841d1b661c4c30a403d808e01042bb84ef007a013c38f897f00ce00c4000894913021d9400280e312be26243348d9a809f011c27780310a29011e049804700d213bc391803100022524024871f1cd62eec4c08eab11a2235455188c1114a04344b684bd1a4d011e03480010a2213bc0188949009e18b438f89810eca28940234069800214442778031129201a4035871d00ed01ae034897500021444020857700622524181809116be1c744c087650a6e34c400f87071b322572034c51112ea13bc035806916be0c0c048825710e6365c1f288e512f22a8c5dd8041000225244ae897d12fe05242658659021a228c45088a9150e22344388c9116f20b7c501406980d625d4020857709de00044a4893305c201a40ea88e5177601e2034c06b00d101e6265866d0a9e21444b5896d111a0252034c001008215dc27782e1012624cc4ba84cb008215dc2778bbb0132213c124807911c601a44bf406b92ea132c0208577009e2eec035893303760266020857718a101ae0278bbb0c5a01ac529807b03b901ae000837f02d6006c20e8ce880d300044a482990d9219645dd8b8d114622840358068812b132c2e48cb5004a2b42049c015011702944c0407d8c5a377c09a81ca80e721cc1a78d0080d7009420340639cd220e202ec8e5000225241c28de68033005400c403795d2257200fc967135a242c47784fd1ce50036000894912660a6467382fb19163c1a000c05d12e600dc480800d12f61c844c0800512e214444728001126606ac00f82e900820a44006872501060b3c3ff88d30b162b8a020c03112ed00de0318031003e0a8c020805d0e4225745cf8036803f007c018c0310039007e00f806b12361d7c5cf801513020174006872514160d741898d65143a05dc7628aff0262177c30f89790e0e178443b879706fe0f7419c812900e5007e020895d0e421c9448d8a0b00fa065c00f407d8e4a0174006898118ea00145dd8001126625c4288890112f61df413c4073817e111202dc01500bd01060728001075a24cc00b851100ba143c111401f809225d43928bbb130204c4006809b1c8d00664c08005028100360008063003e022c0068657003218b4142840f0a0e039c0e582b9038d0066006872502620392006c72500fa1c844c08727001a2eec04e8974801b018c2838063001a18b400f808b003225d400a898100fa072c0d0851118ea000449981230082024a00cc975002a260400680630bb218b403e808b003e000406c835f0a0e2ffc17281cb01fe099c20782b9038e058404a800112660a4438589770a6e2ea40258105117e1ebc3fe886d11a2093c408837f073232a419c8799018e1344292400d80e6016c0458019002a22ec4c0800d0e5e231403e80a3075a02644bb40a38ffe022c45d801f00c61c940008933123607042838291055e01a40e640998e4a022c00c801511762604006872f119221c445f8a2d0c621b2400089330ae604145e384630d3a02643af8d73163e12a414386ed0d32115409c4099800224cc0458019002a22ec4c081050ae6003400f80630e4a246c4b5850705220a940e6405b8a22018a006c51700fa006400a89811172022c29b8923000224cc148872517ca172445d80630a0e2ffc165800d000d0066039872500fa022c00f800112661c844c088bb00322a8c4d889b3124624244d686c10522016a045c07d0e4226040318725011615d418980d917761c9c4ba8099013b25dc04dc57300962baa04cc657026218b4187408b80e6145c031872113021444283800112e6132c0d9407991b619b4482401f8e4a018c03c8305003e25d439089810a1e141c63a81d5177604c4288800112661d14468804b132a23b4041812e80f3018c035850f1ade2e7c28380378e4e1c944c08c7517761d1446888c112ea00dc4cd891f133a0b2c3858b36806f000401b893280d7017403540738e4e25d2035c0630a1e01aa034ca8700d1010646287ff0002031449987af00820a4405a406b80c614440008223126501a6265866d0f421724479405b80d217240ed8876809b25d44998053151623643c088d30ffe1fcc1c48067009a248c1578def05222c6c1738289063e06840bb83b30c663342026c1cf12ea04ec49980dd00a62a2c4698a870ffe13d4043808911b21e043f980670a6624741488b1b05ce08646ad804d02ce0904015405392be14cc4b2404d8bf60a22020cb49059e08544b0403783ba003604181d6800f132c7b884f480031c9c072800d0612018c0008041000d0036006800180fa000403187250a0e00da025c8c11046012a01bc13112ea31d401b88d11182208c4bb804b8a6e2ea437d80250a4500de63a8d4c801b1c94395807d0002018c006876515ca25ec019c97d12ea1df401985731ea62354452890112ba0ccc4bf4033936625944d889af1212196c15385071329003603e897712ea15cc29b800100660bfc006403380c6141c03186350a2200040198303044234041a78073057d00ce00089750ae614dc006c91b12ba09846a6400180fa1cac4ba8063000218b42888e9f0e4a00cc025809100ba31d40e581c304ce103c04586570d121a54035800d12ee0b5c751853700f600dc026833b0e6a)) (q (ReplayFast.packedGroup 6 0x25fc440805912361a8c00788d115c5001e2888933000e2404472808305e200040968948800f00044a482990aee000c5cf88e512fe020c00389750e3e26041c9874902aa234c46887ff150e230440582d309ea1bec26784cd0c52181c3de882d068606b40b48427066a00a40694007800225241048c90800725740048933001a00044a4833d008200643878003103e23144698ac715d231f42d0873318f225d2001c01312e6003400c800912660b9c387800112920cf43f98b5d02fe0e043ff80031b2a3e340168b490082007c0e780130aee005c54b88d111b21e040a38007003613540f984cd0b963092003c00912660034173800112920e040208007067a2a5c46c8781076609a43f980190e1e2d740c387ff070e000c6ca8b49048225fc0a38bf70aee06840bb801f002600c418f81f10a2218cc0548011009900664bc8009126600044a48019119e0084469401980260062010c009126600341738003000236543ff8b4903421fcc0108949067a0e0400f80130062233c04788d9004a1e0466a4021801224cc020800d05ce00044a4833d0702007c0e780031b2a15dc54b812d11a6234446c8089010e2c2c405800f0f020904197898102d21c7c4ba84cb150e008200dca9711b21e04173833d0482234c543812d010e02241c0801b09860082012c6390002252418f851103e2019c0bb8b5c803f004c0018001001236544998007008225241b1801f004a09c412c824712fe15dc54b82ed04ee066433888d511b2035449288a50f02189c4308b55067e2fdc36c8216804b00044a4800900260d8c499800700060104012891912c223fc54b82e911a60d5c3ff862d0d3635fa012c0010026000c0048d951266001c0188c13004a04640f08b0b0c5a1a6a012c01f000e1c2c4c0871f12ea25fc0008949067a000c00489331826007c01286fb00260d8c6ca80410ae62ba41938e5b0ce214a446988d111b200fc48280cd150e202c3c0832f048205a4010c1af0055004e4ae8003123600044a480410012141c1b1850d14ce25c2004c0090a1a0024010800700250086004850d16be008400289810e3e25d4001891b008214cc2628003034600044a4895d05261354033833d00c500860a08009801225c4010897b12e60024010801112ea0104003897f0002252400680670aee14cc793823b01710086004806716be007e00180310002395200dc95f1306239c19e8017870a3132006c00312350026288897312ba01042bb80030062000417b8948800f005402d8031000626042838c75123600044a4802112b9000e00180151302003400b400380060104006801112ea0edc001800d0022019c0048bbb000e25fc020803100022524286897101ba007c5ff874512ba25ec1c280a90bb6234c468897d095a25cc424878700fe2bdc14f82a114f5003628880078006001c00680138a0e00da006c007000600c40008949002a141c4c0809f00ce0044002895f07163662003c00d00260024001800112920064003801513020c6c09883491b362572003c0090006000400680191e3e235445288d3160601045dd895d003625d4019897b12fe25e44b98881056a348c0af80068067003418b80130c72088407e401b862e01640244019806231d2003caff039e0a8c00089490aee132c42a830d084223944be89790292033c0038025196a224c44a888d10e2049c45085ad0075001e2658007053e0a843b981e30f9e21dc44f85e104ea0622003c4cb000e1e84040888f003500360018009007a003400c8031000231d40228f1e801b00f44c080050012000c000877d0236141c0238031007a1d94001800113020014004877d023600341818033144a091404b4047800625ea01ec009002a2eec0208001129225745a188d912fe1e0402e8900806f00444ba8041006200044a480370ae614cc02988e7070a05240e88a6b0e9100de020801112ea15cc0008107007a235a006c03118ea0032004c71d0012000c01b841f16d22202004c0310eca00644ae8001129226041a08003006231d43b28009002600dc18d804711a223040208349145601b2023c0011946252201bc00112920024020872312ea00dc022c981008200044a488d90f022404472864712b900360008363037200345838bda807b21c4037401f92ea019c020897f12e625c40308978801300c4286872317fe1c740188001129226042888665000a019c6cc895e8007000c00480150e3a2eea004c0090006143438f8507008225d42b9874511ae21c406189708037193c046864c8013006c4b94003803625cc045803d0c6618b400f8349130200140018507013e263c3918008803f00f43168633011600044c080310a1a007c02283490a0e1c8c0ca40458002252445f8a2d05862e2200fc001129201040188975003e14dc2b9870706f500f60458031008e011401e4047811600c43b28a24807b14340dc8981000a010400089490a0e027c033895f0162239a00dc04700be13bc02380310a2a2574277801b01c608b400a897f008e00f406e897500821c745518577000225245dd89710a660ad44be890112f22be42e480848037011c277801512fe00f406e897500ce01042bb80011292013c4998363170e04dc00d847111a6234446b83f3083a021c04487ff101621c40e887130c3206846bf871d19d211f44ae83b100d2) (q (ReplayFast.packedGroup 4 0x18cc05981090a2a02fc15f40098006001c4b88005130201c430f836b062600744bb801512fe1c7c4ba84ff0a660b8c03386a30e8a234c46888d511ae212441188a510e213644f98523073e010c1d084590496301c050400784720e440018007061215dc2ce84ef0002252400480150e3e1c742888c3314522eec4ba88e50c3e02dc265891b0526002c4bd85cf10aa108c2108d6103ba301c46882df00a9002e000894912360a4c001871f12ea132c00a897f0eaa35bc69889010f9a25e2004c00700122d7c00485111302000c003830901b225fc2bb859d09de00044a48dd11236002c4bc8aa30cd2003442888d114de35841bf872314a608c44ba400d8096351c013400b80060c245fa80d90c5a01f413980db061e07142088df7044e11bc01c82bb181210a402840098a22002448084ef12f62604001800706120b1c2ce80011292239400689790692399c44080750c7e321c039872303f605bc4ba8e4f15c2132c29b84550676002c032400d9302000c00381d312fe00243be890109de25ec184859d000225243518dd115c6246c46988d111aa2c0c41188a517ea15ac0d28035091a09cc0118411001a25d42ad872309da00bc4be87f50b2e1b2c0d08057069d00362bb80011292132c29b80ee801325ec4c08003000e0c240008949173e) (ReplayFast.packedGroup 2 0xc0008949000e019c4b880051302007400a871f12fe25d417184ff0012246c005897b0d46124472b868b095d002e00089490012001c4b88005003a260400180671ade1242004c003000e25c400289810e3e25d400a897f003a25dc3aa831300e20dac004897b188a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825502 : (runProg 6 (evenMask 217) (s1825502,get4 s1825502 0) p1825502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h36 h59 h60 h63 h64 h100 h108 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825502 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1009,Z1698,Z2607⟩,⟨⟨Z481,Z3784,Z481,Z481⟩,Z1198,(R u7 Z1965 7),Z2785⟩,⟨⟨(R u70 Z664 70),(R (R Z4036 u36 36) u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,(R u108 Z2205 108),(R u57 Z2927 57)⟩,⟨⟨Z856,(R (R Z4111 u36 36) u100 100),Z856,Z856⟩,Z1535,(R u63 Z2396 63),Z3339⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3619,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),Z1760,Z2648⟩,⟨⟨(R Z521 u67 67),Z3827,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1235 57),(R u71 Z2002 71),(R u63 Z2808 63)⟩,⟨⟨(R u7 Z703 7),Z4054,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1422,Z2294,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z898,Z4132,Z898,Z898⟩,Z1566,Z2439,Z3408⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3690,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R Z1874 u5 5),Z2703⟩,⟨⟨(R u108 Z568 108),Z3874,(R u108 Z568 108),(R u108 Z568 108)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2063 u72 72) u100 100),(R Z2853 u127 127)⟩,⟨⟨Z749,Z4072,Z749,Z749⟩,Z1485,Z2337,(R Z3210 u122 122)⟩,⟨⟨Z937,Z4154,Z937,Z937⟩,Z1616,(R u108 Z2478 108),Z3445⟩⟩,⟨⟨⟨Z440,Z3739,Z440,Z440⟩,(R u71 Z1153 71),(R u6 Z1921 6),Z2759⟩,⟨⟨Z619,Z4018,Z619,Z619⟩,(R Z1373 u123 123),Z2142,Z2892⟩,⟨⟨Z792,Z4092,Z792,Z792⟩,Z1510,Z2372,(R u124 Z3309 124)⟩,⟨Z977,Z1638,Z2563,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1025 u5 5),(R (R Z1716 u2 2) u36 36),(R Z2618 u59 59)⟩,⟨⟨Z493,Z3799,Z493,Z493⟩,Z1207,(R u7 Z1974 7),Z2792⟩,⟨⟨(R u70 Z676 70),Z4040,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u124 Z1408 124),(R u108 Z2253 108),(R u57 Z2952 57)⟩,⟨⟨(R Z866 u2 2),Z4116,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u63 Z1541 63),Z2404,Z3372⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3635,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),Z1784,(R (R Z2668 u36 36) u60 60)⟩,⟨⟨(R Z526 u67 67),Z3831,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1290,Z2011,(R u63 Z2815 63)⟩,⟨⟨(R u71 Z714 71),Z4058,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,(R Z2302 u61 61),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z905,Z4136,Z905,Z905⟩,(R Z1584 u127 127),(R (R Z2458 u44 44) u64 64),Z3417⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3710,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),Z1883,Z2712⟩,⟨⟨Z587,Z3878,Z587,Z587⟩,Z1334,(R u57 Z2074 57),Z2859⟩,⟨⟨Z758,(R (R Z4078 u36 36) u100 100),Z758,Z758⟩,Z1490,Z2343,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z947 u67 67),Z4163,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1620,(R u57 Z2493 57),Z3469⟩⟩,⟨⟨⟨Z453,Z3757,Z453,Z453⟩,Z1163,(R u70 Z1935 70),Z2764⟩,⟨⟨(R u6 Z635 6),Z4022,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1377,(R u108 Z2158 108),Z2902⟩,⟨⟨(R u1 Z804 1),Z4096,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1519,Z2378,Z3318⟩,⟨Z982,(R u1 Z1647 1),Z2567,Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3596,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R Z1053 u69 69),Z1736,Z2630⟩,⟨⟨Z501,Z3806,Z501,Z501⟩,(R u57 Z1220 57),Z1979,Z2797⟩,⟨⟨Z686,Z4044,Z686,Z686⟩,Z1413,(R u124 (R u108 Z2265 108) 124),(R u57 Z2956 57)⟩,⟨⟨Z876,Z4121,Z876,Z876⟩,Z1546,Z2419,Z3378⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3651,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1097 70),(R (R Z1795 u67 67) u100 100),(R u124 Z2678 124)⟩,⟨⟨Z533,Z3839,Z533,Z533⟩,Z1294,(R (R Z2034 u8 8) u36 36),(R u63 Z2823 63)⟩,⟨⟨(R u71 Z723 71),Z4064,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u61 61),Z2329,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z921 u3 3),Z4142,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1599,(R u108 Z2466 108),Z3425⟩⟩,⟨⟨⟨Z421,Z3718,Z421,Z421⟩,(R u7 Z1130 7),(R Z1900 u69 69),(R Z2725 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3882,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1347 u59 59),(R u57 Z2081 57),Z2865⟩,⟨⟨Z771,Z4082,Z771,Z771⟩,Z1494,Z2351,(R u124 Z3301 124)⟩,⟨Z952,Z1627,(R u57 Z2502 57),Z3500⟩⟩,⟨⟨⟨Z463,Z3762,Z463,Z463⟩,Z1174,(R u70 Z1944 70),Z2768⟩,⟨⟨(R u6 Z644 6),Z4026,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1383,Z2185,Z2908⟩,⟨⟨(R u65 Z824 65),(R (R Z4102 u36 36) u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2384,Z3323⟩,⟨Z999,(R u1 Z1655 1),Z2586,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3613,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1060 6),(R Z1744 u66 66),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z512,Z3817,Z512,Z512⟩,(R u57 Z1229 57),(R u71 Z1994 71),Z2804⟩,⟨⟨(R u7 Z695 7),Z4050,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u124 Z1417 124),Z2280,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z889,Z4126,Z889,Z889⟩,(R u63 Z1553 63),(R Z2433 u127 127),Z3385⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3666,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1103 70),Z1858,(R u124 Z2688 124)⟩,⟨⟨(R Z552 u44 44),Z3861,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1309,Z2051,Z2835⟩,⟨⟨(R u71 Z732 71),Z4068,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1475 u89 89),Z2333,(R u125 Z3186 125)⟩,⟨⟨Z928,Z4148,Z928,Z928⟩,(R Z1612 u64 64),Z2471,Z3434⟩⟩,⟨⟨⟨Z431,Z3724,Z431,Z431⟩,(R u71 Z1146 71),(R u6 Z1912 6),Z2754⟩,⟨⟨Z610,Z3886,Z610,Z610⟩,Z1365,(R Z2138 u44 44),(R Z2884 u64 64)⟩,⟨⟨Z784,Z4086,Z784,Z784⟩,Z1500,Z2360,Z3305⟩,⟨Z973,Z1634,Z2511,Z3510⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3776,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1184 u8 8),(R u70 Z1951 70),Z2780⟩,⟨⟨(R u6 Z651 6),Z4032,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,(R (R Z2195 u44 44) u59 59),(R u57 Z2916 57)⟩,⟨⟨Z847,(R (R Z4106 u36 36) u100 100),Z847,Z847⟩,Z1530,Z2389,Z3331⟩,⟨Z1003,(R u65 Z1673 65),(R (R Z2592 u113 113) u122 122),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3578,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1013,Z1701,(R Z2615 u59 59)⟩,⟨⟨Z484,Z3786,Z484,Z484⟩,Z1200,(R u7 Z1967 7),Z2786⟩,⟨⟨(R u70 Z667 70),Z4037,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1405 124),(R (R Z2222 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z858,Z4113,Z858,Z858⟩,Z1537,(R u63 Z2398 63),Z3341⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),Z1763,Z2651⟩,⟨⟨(R Z522 u67 67),Z3828,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1269,(R u71 Z2003 71),(R u63 Z2811 63)⟩,⟨⟨(R u7 Z704 7),Z4055,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R Z2297 u61 61),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z900,Z4133,Z900,Z900⟩,Z1572,Z2444,Z3412⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3696,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1118 7),(R Z1875 u5 5),Z2704⟩,⟨⟨(R u108 Z569 108),Z3875,(R u108 Z569 108),(R u108 Z569 108)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2067 57),(R Z2854 u127 127)⟩,⟨⟨Z751,Z4073,Z751,Z751⟩,Z1486,Z2340,(R u63 Z3231 63)⟩,⟨⟨Z939,Z4156,Z939,Z939⟩,Z1617,(R u108 Z2479 108),Z3446⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3746,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1155 71),(R u6 Z1923 6),Z2760⟩,⟨⟨(R Z627 u69 69),Z4019,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R Z2143 u44 44),Z2894⟩,⟨⟨(R u1 Z795 1),Z4093,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2374,Z3310⟩,⟨Z978,Z1639,Z2564,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1027 u5 5),Z1724,(R Z2620 u59 59)⟩,⟨⟨(R Z495 u3 3),Z3801,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1210 u72 72),(R u7 Z1976 7),Z2793⟩,⟨⟨(R u70 Z677 70),Z4041,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u124 Z1410 124),(R u124 (R u108 Z2255 108) 124),(R u57 Z2953 57)⟩,⟨⟨(R Z868 u2 2),Z4117,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u63 Z1543 63),Z2409,Z3373⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3641,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1089 70),Z1786,Z2674⟩,⟨⟨Z527,Z3833,Z527,Z527⟩,Z1291,Z2019,(R u63 Z2817 63)⟩,⟨⟨(R u71 Z717 71),Z4059,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1439,(R u125 Z2305 125),Z3158⟩,⟨⟨Z907,Z4138,Z907,Z907⟩,(R Z1586 u127 127),(R Z2459 u64 64),Z3420⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3713,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),Z1886,Z2713⟩,⟨⟨Z590,Z3879,Z590,Z590⟩,(R Z1344 u59 59),(R u57 Z2076 57),Z2860⟩,⟨⟨(R Z760 u8 8),Z4079,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1491,Z2345,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R Z948 u67 67),Z1621,(R u57 Z2496 57),Z3470⟩⟩,⟨⟨⟨Z454,Z3758,Z454,Z454⟩,Z1168,(R u70 Z1938 70),Z2765⟩,⟨⟨(R u6 Z638 6),Z4023,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,Z2161,Z2904⟩,⟨⟨(R u1 Z806 1),Z4097,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1520,Z2381,Z3319⟩,⟨Z986,(R u1 Z1649 1),Z2579,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3602,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1054 u69 69),(R (R Z1741 u66 66) u100 100),Z2639⟩,⟨⟨Z503,Z3808,Z503,Z503⟩,(R u57 Z1223 57),(R u71 Z1988 71),Z2800⟩,⟨⟨(R u7 Z688 7),Z4046,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u124 Z1414 124),(R u124 (R u108 Z2268 108) 124),(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z880,Z4123,Z880,Z880⟩,(R u63 Z1547 63),Z2421,Z3380⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3661,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1099 70),(R (R Z1796 u67 67) u100 100),(R u124 Z2682 124)⟩,⟨⟨Z538,Z3840,Z538,Z538⟩,Z1295,Z2039,(R u63 Z2824 63)⟩,⟨⟨(R u71 Z726 71),(R (R Z4065 u36 36) u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),Z2330,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z924 u3 3),Z4143,(R Z924 u3 3),(R Z924 u3 3)⟩,(R Z1609 u64 64),(R u108 Z2467 108),Z3427⟩⟩,⟨⟨⟨Z424,Z3719,Z424,Z424⟩,(R u71 Z1139 71),(R Z1901 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3883,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1348 u59 59),(R u57 Z2083 57),(R Z2880 u64 64)⟩,⟨⟨Z775,Z4083,Z775,Z775⟩,Z1496,Z2353,(R u124 Z3302 124)⟩,⟨Z954,Z1628,(R u57 Z2503 57),Z3501⟩⟩,⟨⟨⟨Z466,Z3763,Z466,Z466⟩,Z1176,(R u70 Z1947 70),Z2770⟩,⟨⟨(R u6 Z647 6),Z4027,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1386,(R (R Z2191 u44 44) u59 59),Z2909⟩,⟨⟨(R u65 Z830 65),(R (R Z4103 u36 36) u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,(R u63 Z2385 63),Z3325⟩,⟨Z1000,(R u1 Z1656 1),(R (R Z2588 u113 113) u122 122),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3614,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1063 6),(R (R Z1745 u66 66) u100 100),(R Z2645 u123 123)⟩,⟨⟨Z513,Z3823,Z513,Z513⟩,(R u57 Z1231 57),(R u71 Z1997 71),Z2805⟩,⟨⟨(R u7 Z697 7),(R (R Z4051 u36 36) u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u124 Z1419 124),Z2283,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R Z892 u66 66),Z4127,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1555,(R Z2434 u127 127),Z3386⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3670,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1105,Z1860,(R u124 Z2691 124)⟩,⟨⟨(R u108 Z557 108),Z3866,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1312,(R (R Z2059 u72 72) u100 100),Z2836⟩,⟨⟨Z735,Z4069,Z735,Z735⟩,Z1481,Z2334,(R u125 Z3188 125)⟩,⟨⟨Z929,Z4149,Z929,Z929⟩,(R Z1613 u64 64),(R u108 Z2472 108),Z3437⟩⟩,⟨⟨⟨Z433,Z3733,Z433,Z433⟩,(R u71 Z1148 71),(R u6 Z1915 6),Z2755⟩,⟨⟨Z612,Z4015,Z612,Z612⟩,(R (R Z1370 u89 89) u123 123),(R Z2139 u44 44),(R Z2885 u64 64)⟩,⟨⟨(R Z787 u72 72),Z4088,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1502,Z2362,Z3306⟩,⟨Z974,Z1635,Z2541,Z3512⟩⟩,⟨⟨⟨Z474,Z3778,Z474,Z474⟩,(R Z1187 u8 8),Z1952,Z2782⟩,⟨⟨(R u6 Z653 6),Z4033,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1400 u60 60),(R Z2196 u59 59),(R u57 Z2917 57)⟩,⟨⟨Z849,(R (R Z4107 u36 36) u100 100),Z849,Z849⟩,Z1531,(R u63 Z2390 63),Z3333⟩,⟨Z1004,(R u65 Z1679 65),Z2594,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3579,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1019,Z1710,(R Z2616 u59 59)⟩,⟨⟨Z487,Z3787,Z487,Z487⟩,Z1202,(R u7 Z1968 7),Z2790⟩,⟨⟨(R u70 Z670 70),Z4038,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1406,(R u108 Z2250 108),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨⟨Z860,Z4114,Z860,Z860⟩,(R u63 Z1538 63),(R u63 Z2399 63),Z3351⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3632,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1077 6),(R (R Z1768 u3 3) u36 36),Z2654⟩,⟨⟨(R Z524 u67 67),Z3829,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1274,(R u71 Z2004 71),Z2812⟩,⟨⟨(R u7 Z706 7),Z4056,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,(R Z2299 u61 61),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z902,Z4134,Z902,Z902⟩,(R Z1582 u127 127),Z2450,Z3413⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3707,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1120 7),Z1879,Z2707⟩,⟨⟨Z574,Z3876,Z574,Z574⟩,(R Z1321 u122 122),(R u57 Z2070 57),(R Z2856 u127 127)⟩,⟨⟨Z752,Z4075,Z752,Z752⟩,Z1487,Z2341,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z942,Z4158,Z942,Z942⟩,Z1618,Z2485,Z3456⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3749,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1156 71),(R u6 Z1924 6),Z2761⟩,⟨⟨(R Z628 u69 69),(R (R Z4020 u36 36) u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u108 Z2154 108),Z2895⟩,⟨⟨(R u1 Z798 1),Z4094,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2376,(R Z3314 u127 127)⟩,⟨Z979,Z1640,Z2565,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3593,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1035,Z1725,Z2626⟩,⟨⟨(R Z496 u3 3),Z3803,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1212 u72 72),(R u7 Z1977 7),Z2794⟩,⟨⟨(R u70 Z679 70),Z4042,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u124 Z1411 124),(R u124 (R u108 Z2259 108) 124),(R u57 Z2954 57)⟩,⟨⟨Z873,Z4118,Z873,Z873⟩,(R u63 Z1544 63),Z2410,Z3375⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3642,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),Z1789,(R u124 Z2675 124)⟩,⟨⟨Z528,Z3835,Z528,Z528⟩,Z1292,Z2025,(R u63 Z2820 63)⟩,⟨⟨(R u71 Z720 71),Z4061,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1440,(R u125 Z2318 125),Z3178⟩,⟨⟨Z913,Z4140,Z913,Z913⟩,Z1587,(R (R Z2460 u44 44) u64 64),Z3422⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3715,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),Z1889,(R Z2721 u61 61)⟩,⟨⟨Z596,Z3880,Z596,Z596⟩,(R Z1345 u59 59),(R u57 Z2078 57),Z2862⟩,⟨⟨Z766,Z4080,Z766,Z766⟩,Z1492,Z2346,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R Z950 u67 67),Z1622,(R u57 Z2497 57),Z3472⟩⟩,⟨⟨⟨Z457,Z3759,Z457,Z457⟩,Z1170,(R u70 Z1940 70),Z2766⟩,⟨⟨(R u6 Z641 6),Z4024,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1380,(R (R Z2168 u105 105) u122 122),Z2906⟩,⟨⟨(R u1 Z811 1),Z4098,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1522,Z2382,Z3320⟩,⟨Z988,(R u1 Z1650 1),Z2580,Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3603,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1055 u69 69),(R (R Z1742 u66 66) u100 100),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z506,Z3809,Z506,Z506⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2801⟩,⟨⟨(R u7 Z691 7),Z4048,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,(R u108 (R Z2271 u100 100) 108),(R u124 Z3096 124)⟩,⟨⟨Z882,Z4124,Z882,Z882⟩,(R u63 Z1549 63),(R Z2429 u127 127),Z3382⟩⟩,⟨⟨⟨Z368,Z3663,Z368,Z368⟩,(R u70 Z1100 70),(R (R Z1797 u67 67) u100 100),(R u124 Z2684 124)⟩,⟨⟨(R Z550 u44 44),Z3841,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1306,Z2040,Z2829⟩,⟨⟨(R u71 Z729 71),Z4066,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1454 u61 61),Z2331,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z925,Z4145,Z925,Z925⟩,(R Z1610 u64 64),(R u108 Z2468 108),Z3432⟩⟩,⟨⟨⟨Z425,Z3721,Z425,Z425⟩,(R u71 Z1142 71),Z1905,(R Z2749 u113 113)⟩,⟨⟨Z607,Z3884,Z607,Z607⟩,Z1353,Z2117,(R Z2881 u64 64)⟩,⟨⟨Z777,Z4084,Z777,Z777⟩,Z1497,Z2357,(R u124 Z3303 124)⟩,⟨Z967,Z1630,(R u57 Z2505 57),Z3505⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3767,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1178,(R u70 Z1949 70),Z2771⟩,⟨⟨(R u6 Z648 6),Z4028,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1387,(R (R Z2193 u44 44) u59 59),Z2910⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4104 u36 36) u100 100),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1528,Z2387,Z3327⟩,⟨Z1001,(R u1 Z1659 1),(R (R Z2589 u113 113) u122 122),Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3615,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1067 6),Z1746,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z516,Z3824,Z516,Z516⟩,(R u57 Z1232 57),(R u71 Z1999 71),Z2806⟩,⟨⟨(R u7 Z700 7),Z4052,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u124 Z1420 124),Z2285,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R Z894 u66 66),Z4128,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1561,Z2435,Z3388⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3684,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1110,Z1866,(R Z2696 u100 100)⟩,⟨⟨(R u108 Z560 108),Z3868,(R u108 Z560 108),(R u108 Z560 108)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2060 u72 72) u100 100),Z2838⟩,⟨⟨Z739,Z4070,Z739,Z739⟩,Z1482,Z2335,(R u125 Z3193 125)⟩,⟨⟨Z931,Z4151,Z931,Z931⟩,Z1614,(R u108 Z2473 108),Z3441⟩⟩,⟨⟨⟨Z434,Z3735,Z434,Z434⟩,(R u71 Z1150 71),(R u6 Z1918 6),Z2757⟩,⟨⟨Z613,Z4016,Z613,Z613⟩,(R (R Z1371 u89 89) u123 123),(R Z2140 u44 44),Z2887⟩,⟨⟨(R Z789 u72 72),(R (R Z4090 u36 36) u100 100),(R Z789 u72 72),(R Z789 u72 72)⟩,Z1508,Z2369,(R u124 Z3307 124)⟩,⟨Z975,Z1636,Z2547,Z3517⟩⟩,⟨⟨⟨Z478,Z3780,Z478,Z478⟩,Z1190,Z1958,Z2783⟩,⟨⟨Z656,Z4034,Z656,Z656⟩,Z1402,(R u108 Z2201 108),(R u57 Z2918 57)⟩,⟨⟨Z850,(R (R Z4108 u36 36) u100 100),Z850,Z850⟩,Z1532,(R u63 Z2392 63),Z3335⟩,⟨Z1006,(R (R Z1687 u105 105) u113 113),Z2595,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R (R Z1715 u2 2) u36 36),Z2617⟩,⟨⟨Z490,Z3789,Z490,Z490⟩,Z1204,(R u7 Z1971 7),Z2791⟩,⟨⟨(R u70 Z673 70),Z4039,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1407,(R u124 (R u108 Z2252 108) 124),(R u57 Z2951 57)⟩,⟨⟨Z863,Z4115,Z863,Z863⟩,Z1540,(R u63 Z2401 63),Z3353⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3633,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1079,(R (R Z1769 u3 3) u36 36),Z2660⟩,⟨⟨(R Z525 u67 67),Z3830,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1275,Z2005,(R u63 Z2814 63)⟩,⟨⟨Z709,Z4057,Z709,Z709⟩,Z1431,(R Z2300 u61 61),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z903,Z4135,Z903,Z903⟩,(R Z1583 u127 127),(R (R Z2456 u44 44) u64 64),Z3415⟩⟩,⟨⟨⟨Z391,Z3708,Z391,Z391⟩,(R u7 Z1122 7),Z1880,Z2710⟩,⟨⟨Z580,Z3877,Z580,Z580⟩,Z1322,(R u57 Z2072 57),(R Z2858 u127 127)⟩,⟨⟨Z755,Z4077,Z755,Z755⟩,Z1488,Z2342,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z945 u67 67),Z4160,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1619,(R u57 Z2490 57),Z3467⟩⟩,⟨⟨⟨Z450,Z3756,Z450,Z450⟩,Z1158,(R u6 Z1925 6),Z2762⟩,⟨⟨Z633,Z4021,Z633,Z633⟩,Z1376,(R u108 Z2156 108),Z2898⟩,⟨⟨(R u1 Z802 1),Z4095,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1518,Z2377,Z3317⟩,⟨Z981,(R u1 Z1644 1),Z2566,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3595,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R Z1051 u69 69),Z1727,Z2627⟩,⟨⟨(R Z500 u3 3),Z3805,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1213 u72 72),(R u7 Z1978 7),Z2796⟩,⟨⟨Z682,Z4043,Z682,Z682⟩,Z1412,(R u124 (R u108 Z2261 108) 124),(R u57 Z2955 57)⟩,⟨⟨Z875,Z4119,Z875,Z875⟩,Z1545,Z2412,Z3376⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3645,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1095 70),(R (R Z1794 u67 67) u100 100),Z2677⟩,⟨⟨Z532,Z3837,Z532,Z532⟩,Z1293,(R (R Z2033 u8 8) u36 36),(R u63 Z2821 63)⟩,⟨⟨(R u71 Z721 71),Z4063,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1450 u61 61),(R Z2324 u105 105),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z916,Z4141,Z916,Z916⟩,Z1590,(R (R Z2461 u44 44) u64 64),Z3424⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3716,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1129 7),Z1890,(R Z2722 u61 61)⟩,⟨⟨Z599,Z3881,Z599,Z599⟩,(R Z1346 u59 59),(R u57 Z2080 57),Z2863⟩,⟨⟨Z769,Z4081,Z769,Z769⟩,Z1493,Z2348,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z951,Z1624,(R u57 Z2499 57),Z3495⟩⟩,⟨⟨⟨Z459,Z3760,Z459,Z459⟩,Z1172,(R u70 Z1941 70),Z2767⟩,⟨⟨(R u6 Z642 6),Z4025,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1381,Z2170,Z2907⟩,⟨⟨(R u65 Z821 65),Z4100,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,Z2383,Z3321⟩,⟨Z990,(R u1 Z1653 1),Z2583,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3610,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1056 u69 69),(R (R Z1743 u66 66) u100 100),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z510,Z3816,Z510,Z510⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2803⟩,⟨⟨(R u7 Z694 7),Z4049,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u124 Z1416 124),Z2276,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z886,Z4125,Z886,Z886⟩,(R u63 Z1550 63),(R Z2431 u127 127),Z3384⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3665,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1102 70),Z1852,Z2686⟩,⟨⟨(R Z551 u44 44),Z3854,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1307,Z2045,Z2833⟩,⟨⟨(R u71 Z730 71),Z4067,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u125 Z1458 125),Z2332,(R Z3184 u64 64)⟩,⟨⟨Z926,Z4147,Z926,Z926⟩,(R Z1611 u64 64),Z2470,Z3433⟩⟩,⟨⟨⟨Z428,Z3722,Z428,Z428⟩,(R u71 Z1144 71),(R u6 Z1909 6),Z2753⟩,⟨⟨Z609,Z3885,Z609,Z609⟩,Z1356,Z2124,(R Z2883 u64 64)⟩,⟨⟨Z781,Z4085,Z781,Z781⟩,Z1499,Z2359,Z3304⟩,⟨Z972,Z1633,(R u57 Z2506 57),Z3509⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3775,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1181,(R u70 Z1950 70),Z2776⟩,⟨⟨(R u6 Z650 6),Z4030,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R (R Z2194 u44 44) u59 59),Z2911⟩,⟨⟨Z845,(R (R Z4105 u36 36) u100 100),Z845,Z845⟩,Z1529,(R u63 Z2388 63),Z3328⟩,⟨Z1002,(R u65 Z1670 65),(R (R Z2591 u113 113) u122 122),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3616,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),Z1757,Z2647⟩,⟨⟨Z519,Z3826,Z519,Z519⟩,(R u57 Z1234 57),(R u71 Z2000 71),Z2807⟩,⟨⟨(R u7 Z701 7),Z4053,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u124 Z1421 124),Z2287,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R Z896 u66 66),Z4130,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1565,Z2437,Z3390⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1113 7),Z1869,Z2700⟩,⟨⟨(R u108 Z566 108),Z3873,(R u108 Z566 108),(R u108 Z566 108)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2062 u72 72) u100 100),Z2839⟩,⟨⟨Z746,Z4071,Z746,Z746⟩,Z1483,Z2336,Z3199⟩,⟨⟨Z933,Z4153,Z933,Z933⟩,Z1615,(R u108 Z2474 108),Z3443⟩⟩,⟨⟨⟨Z437,Z3737,Z437,Z437⟩,(R u71 Z1152 71),(R u6 Z1920 6),Z2758⟩,⟨⟨Z618,Z4017,Z618,Z618⟩,(R (R Z1372 u89 89) u123 123),(R Z2141 u44 44),Z2888⟩,⟨⟨(R Z791 u72 72),Z4091,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1509,Z2371,(R u124 Z3308 124)⟩,⟨Z976,Z1637,Z2562,Z3519⟩⟩,⟨⟨⟨Z480,Z3782,Z480,Z480⟩,Z1194,(R u7 Z1962 7),Z2784⟩,⟨⟨(R u70 Z661 70),Z4035,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1403,(R u108 Z2203 108),(R u57 Z2926 57)⟩,⟨⟨Z854,(R (R Z4109 u36 36) u100 100),Z854,Z854⟩,Z1534,(R u63 Z2394 63),Z3337⟩,⟨Z1008,Z1693,Z2600,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825502 ok1825502)
