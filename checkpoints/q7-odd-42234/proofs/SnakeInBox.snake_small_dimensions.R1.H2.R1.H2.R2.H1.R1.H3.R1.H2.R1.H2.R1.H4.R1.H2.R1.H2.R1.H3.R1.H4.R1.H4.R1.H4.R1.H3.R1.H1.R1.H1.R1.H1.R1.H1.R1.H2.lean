import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131407411994799) (lf 286739) (lf 286739)) (node (lf 31339370061863) (lf 3440993) (lf 31339370061863) (lf 31339370061863)) (lf 9445602264933595545776) (lf 12765561280206010400794)) (node (node (lf 117110136283283) (lf 140754468700348) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 3539327) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 123710025195727)) (node (node (lf 120407194820755) (lf 3244303) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 109963645616186) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 128108474179749)) (node (node (lf 106113677893785) (lf 3506491) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472891) (lf 128657893703776) (lf 139101174472891) (lf 139101174472891)) (lf 1531274456545771588) (lf 136905372803273))) (node (node (node (lf 13423149193) (lf 132507191877809) (lf 13423149193) (lf 13423149193)) (node (lf 128105521160359) (lf 3424615) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 53332555767885)) (node (node (lf 118207768879251) (lf 141304359002361) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 138548666662936) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 53332690051105)) (node (node (lf 10805813403) (lf 3424537) (lf 10805813403) (lf 10805813403)) (node (lf 101716973658265) (lf 123158187999296) (lf 101716973658265) (lf 101716973658265)) (lf 14027448519) (lf 13208364209366475784230)) (node (node (lf 87650737709102135901454371) (lf 3227973) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1564735) (lf 131957099724906) (lf 1564735) (lf 1564735)) (lf 52232641470487) (lf 13355938164155175485482))) (node (node (node (lf 13825851550) (lf 206716307046456) (lf 13825851550) (lf 13825851550)) (node (lf 58827831861283) (lf 3457393) (lf 58827831861283) (lf 58827831861283)) (lf 117111747289283) (lf 123709890928845)) (node (node (lf 10330428896601853558792) (lf 141303956119745) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132504104607919) (lf 138549740404776) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443753096) (lf 141302345474265)) (node (node (lf 2080595991) (lf 3178789) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115739) (lf 136352864600136) (lf 34638576115739) (lf 34638576115739)) (lf 62128917192777) (lf 62129454243913)) (node (node (lf 99517145063587) (lf 3260747) (lf 99517145063587) (lf 99517145063587)) (lf 1144019871287689374) (lf 119311441764553) (lf 8389435469))) (node (node (node (lf 1220629) (lf 2072795) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 3539321) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 69825498701915)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 139650057355316) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173263995074) (lf 6778806339)) (node (node (lf 8191210140627843104918) (lf 3260715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504349) (lf 126458199326806) (lf 33539064504349) (lf 33539064504349)) (lf 1080987069898670280) (lf 132506789404901)) (node (node (lf 56627600613411) (lf 3424599) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744829) (lf 123709622395033) (lf 69826438324303)))) (node (node (node (node (lf 1335443) (lf 9372026984762366017710) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 3539297) (lf 57727649128485) (lf 57727649128485)) (lf 9445602263833815416992) (lf 14832853147)) (node (node (lf 117110136348821) (lf 210015244632126) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 102264782405656) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 123710025162911)) (node (node (lf 1286173) (lf 3490067) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 123157785346106) (lf 66524816023605) (lf 66524816023605)) (lf 1695823) (lf 127558718357668)) (node (node (lf 864779649745649816) (lf 3309887) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557138605) (lf 139653010145376) (lf 106115557138605) (lf 106115557138605)) (lf 1531274456545656852) (lf 9150666052579048063176))) (node (node (node (lf 147339658756124) (lf 1153054011731804368) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716168319113) (lf 3391851) (lf 101716168319113) (lf 101716168319113)) (lf 55530236715075) (lf 68725987057693)) (node (node (lf 117658348617879) (lf 141304358969537) (lf 117658348617879) (lf 117658348617879)) (node (lf 62125695688745) (lf 102265856147496) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 12986944728738600452128)) (node (node (lf 10805813397) (lf 3162395) (lf 10805813397) (lf 10805813397)) (node (lf 136902151184553) (lf 131954281152576) (lf 136902151184553) (lf 136902151184553)) (lf 16040714443) (lf 131407143297191)) (node (node (lf 93469629776035) (lf 3211591) (lf 93469629776035) (lf 93469629776035)) (node (lf 69823350956079) (lf 136355548954736) (lf 69823350956079) (lf 69823350956079)) (lf 1540278906820018198) (lf 7584178253))) (node (node (node (lf 3422724115) (lf 141303956185305) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 3391859) (lf 102815948431523) (lf 102815948431523)) (lf 125907840344261) (lf 139103322218653)) (node (node (lf 84122774184073) (lf 9482770506747171569856) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607913) (lf 105565196386356) (lf 132504104607913) (lf 132504104607913)) (lf 58829979639883) (lf 141302345474209)) (node (node (lf 6375596055) (lf 3211559) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455803985946) (lf 119860995244116) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 114912858317001) (lf 57731273269289)) (node (node (lf 125906229436579) (lf 3211601) (lf 125906229436579) (lf 125906229436579)) (lf 35738356260897) (lf 136904298930391) (lf 1957999))) (node (node (node (lf 29139004497941) (lf 2089147) (lf 29139004497941) (lf 29139004497941)) (node (lf 499757) (lf 3391869) (lf 499757) (lf 499757)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782356) (lf 1736788) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5167996997) (lf 6913024035)) (node (node (lf 53328528793625) (lf 3309873) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221977645) (lf 138552827412566) (lf 35738221977645) (lf 35738221977645)) (lf 5704933443) (lf 136905372803303)) (node (node (lf 1324114368627269666) (lf 3391835) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691323553) (lf 8265118743802991411352) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1122313) (lf 7584211049) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582308) (lf 3260771) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6644342851) (lf 53332555817037)) (node (node (lf 954862087519273109) (lf 1720444884026638398) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702695) (lf 117657945423896) (lf 11879702695) (lf 11879702695)) (lf 57729796874309) (lf 122610245099679)) (node (node (lf 6241361947) (lf 3277077) (lf 6241361947) (lf 6241361947)) (node (lf 35737953443865) (lf 131953878499386) (lf 35737953443865) (lf 35737953443865)) (lf 7449747535) (lf 61029942616163)) (node (node (lf 1335331) (lf 3440961) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 136354743648356) (lf 139101174472861) (lf 139101174472861)) (lf 121510330671253) (lf 1925227))) (node (node (node (lf 13691617436) (lf 9445818464106941382832) (lf 13691617436) (lf 13691617436)) (node (lf 8560081976655523119240) (lf 3244397) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 105181121531399715726917660)) (node (node (lf 13745439023113) (lf 141304224751857) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446953) (lf 117659019165736) (lf 62126769446953) (lf 62126769446953)) (lf 114912455598217) (lf 141302345490653)) (node (node (lf 14832345237) (lf 3490077) (lf 14832345237) (lf 14832345237)) (node (lf 1116998273120764072) (lf 116561655005256) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 8781650092566125297862) (lf 127558852591782)) (node (node (lf 55528894275619) (lf 3408201) (lf 55528894275619) (lf 55528894275619)) (node (lf 11732417495893935505438) (lf 139654620758136) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 119311441649815) (lf 7181475885))) (node (node (node (lf 5570224147) (lf 140754200363224) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 3539315) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026932878649893058) (lf 8265136760400524181660)) (node (node (lf 119307280507017) (lf 3187075) (lf 119307280507017) (lf 119307280507017)) (node (lf 1080969475564863656) (lf 119858847760436) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 12175328519692063703115) (lf 9445746397716005191888)) (node (node (lf 12819112095) (lf 3408169) (lf 12819112095) (lf 12819112095)) (node (lf 12819325083) (lf 128657088397396) (lf 12819325083) (lf 12819325083)) (lf 132506252353743) (lf 66527500738633)) (node (node (lf 125906229502117) (lf 3375445) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779568176) (lf 136903762043033) (lf 69826572574823))) (node (node (node (lf 10182836931263069331474) (lf 1144052859522465978) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879686309) (lf 3506557) (lf 11879686309) (lf 11879686309)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 10404224882845128286226) (lf 3178765) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 1867876) (lf 103916265447589) (lf 103916265447589)) (lf 6241787981) (lf 1876069)) (node (node (lf 53330676293661) (lf 3473717) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311901) (lf 126458467762266) (lf 68723839311901) (lf 68723839311901)) (lf 5839151123) (lf 136904835915945)) (node (node (lf 127005338427555) (lf 3195229) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728441) (lf 9150593986187708924056) (lf 132507192090831)))) (node (node (node (node (lf 145140367032329) (lf 7583965233) (lf 145140367032329) (lf 145140367032329)) (node (lf 97318121824421) (lf 3457381) (lf 97318121824421) (lf 97318121824421)) (lf 6644392003) (lf 68725718605909)) (node (node (lf 47830836387863) (lf 141304358887647) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 126454038577176) (lf 12819226795) (lf 12819226795)) (lf 12101532530700077023240) (lf 9371954918371161129118)) (node (node (lf 4093878293) (lf 3211543) (lf 4093878293) (lf 4093878293)) (node (lf 11511308769138242289688) (lf 109964048269376) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 7449731143) (lf 13208364209916567371846)) (node (node (lf 2886000675) (lf 3547567) (lf 2886000675) (lf 2886000675)) (node (lf 9298023808194401697964) (lf 131956831289446) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 120960574849172) (lf 7181459531))) (node (node (node (lf 148439304618014) (lf 679987) (lf 148439304618014) (lf 148439304618014)) (node (lf 1400875) (lf 3309935) (lf 1400875) (lf 1400875)) (lf 11953940565911115702338) (lf 123709890977949)) (node (node (lf 31337759301641) (lf 141304224686273) (lf 31337759301641) (lf 31337759301641)) (node (lf 11216124835161333661736) (lf 126455112319016) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 7969930299079227113608) (lf 141302345490641)) (node (node (lf 2214846491) (lf 3277089) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 125357748158536) (lf 1531963) (lf 1531963)) (lf 62128917192783) (lf 66527500755045)) (node (node (lf 55528894341157) (lf 3539273) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 118761685827734) (lf 7584129101))) (node (node (node (lf 10134659219) (lf 1153058409375531192) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 3424633) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 9298167940976408625308)) (node (node (lf 119307280490633) (lf 3260675) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959840803) (lf 128654940913716) (lf 3959840803) (lf 3959840803)) (lf 129207314768067) (lf 9445746397715736690848)) (node (node (lf 14966579355) (lf 3522857) (lf 14966579355) (lf 14966579355)) (node (lf 35738222026797) (lf 139652204838996) (lf 35738222026797) (lf 35738222026797)) (lf 132506252353737) (lf 66528037642281)) (node (node (lf 1026919682631049378) (lf 3490133) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 11806208974138999439392) (lf 136903762026697) (lf 69826572574767))) (node (node (node (lf 99516071190675) (lf 17249050845) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 3408255) (lf 1433647) (lf 1433647)) (lf 127007486189767) (lf 69825364418639)) (node (node (lf 120407194837147) (lf 3293453) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442524836) (lf 2031736) (lf 103366442524836) (lf 103366442524836)) (lf 761933) (lf 6778806309)) (node (node (lf 10625756967207516225564) (lf 3277113) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714830349899919622172) (lf 138553095848026) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1744981) (lf 132506789388457)) (node (node (lf 126455515504802) (lf 3318163) (lf 126455515504802) (lf 126455515504802)) (lf 106115288670369) (lf 52232909905947) (lf 132507192058031))))) (node (node (node (node (node (lf 548883) (lf 140203773452495) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 3473761) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595545760) (lf 12765570287405265141786)) (node (node (lf 99516339658901) (lf 2089087) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 92369177608216) (lf 3154468903) (lf 3154468903)) (lf 963883583378350274) (lf 123710025195679)) (node (node (lf 120409073901723) (lf 3260687) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (lf 14832771277) (lf 15571132612)) (node (node (lf 123705863938201) (lf 3522875) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399665325) (lf 131956428636256) (lf 103916399665325) (lf 103916399665325)) (lf 1531274456545771540) (lf 136905372803241))) (node (node (node (lf 368669) (lf 141303419314385) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 3457383) (lf 101716705222821) (lf 101716705222821)) (lf 111063963566275) (lf 68725987057749)) (node (node (lf 118208171548823) (lf 141304359002305) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 139648178307096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 53332555735073)) (node (node (lf 10537361557) (lf 3473689) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280873) (lf 125357211287616) (lf 136901614280873) (lf 136901614280873)) (lf 14966989007) (lf 131407277777095)) (node (node (lf 11208532131) (lf 3260741) (lf 11208532131) (lf 11208532131)) (node (lf 35738356244527) (lf 136355146301546) (lf 35738356244527) (lf 35738356244527)) (lf 52232641372183) (lf 130857655943338))) (node (node (node (lf 1204243) (lf 25233924152) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 3482023) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 139103322218709)) (node (node (lf 10330428900450345598984) (lf 141303419248833) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766697) (lf 139649252048936) (lf 106114751766697) (lf 106114751766697)) (lf 50032947060803) (lf 123709890961569)) (node (node (lf 4228112411) (lf 3195173) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 138551887888456) (lf 34638576050203) (lf 34638576050203)) (lf 12396644407632502292552) (lf 62129454243881)) (node (node (lf 125905424130211) (lf 3342667) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196232862) (lf 136903762043093) (lf 8389435437))) (node (node (node (lf 29138736029715) (lf 2072763) (lf 29138736029715) (lf 29138736029715)) (node (lf 401453) (lf 3187075) (lf 401453) (lf 401453)) (lf 56630151028807) (lf 53332690034719)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286613) (lf 1523770) (lf 33538930286613) (lf 33538930286613)) (lf 1053962173398212802) (lf 6778806307)) (node (node (lf 1318945) (lf 3309867) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 128657222615126) (lf 68723570860085) (lf 68723570860085)) (lf 1080987069898653896) (lf 136904835916005)) (node (node (lf 56628003282983) (lf 3473751) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389105) (lf 136904298930329) (lf 69826438324271)))) (node (node (node (node (lf 1597587) (lf 9372026984762365821102) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 3162467) (lf 31338833158153) (lf 31338833158153)) (lf 4765294659) (lf 999920078253801626)) (node (node (lf 810733705035423890) (lf 210015244501054) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468967) (lf 105563317338136) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 140202833862863)) (node (node (lf 2214830107) (lf 3178773) (lf 2214830107) (lf 2214830107)) (node (lf 31339638497305) (lf 125356808634426) (lf 31339638497305) (lf 31339638497305)) (lf 5436465227) (lf 15369535652)) (node (node (lf 1008894837821505688) (lf 3350935) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557138589) (lf 126459138850916) (lf 106115557138589) (lf 106115557138589)) (lf 121510599237829) (lf 8855486620552901755048))) (node (node (node (lf 1417373) (lf 1153054011731804336) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 3441003) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 68725718556749)) (node (node (lf 117658348609682) (lf 141304358904033) (lf 117658348609682) (lf 117658348609682)) (node (lf 35737416605737) (lf 105564391079976) (lf 35737416605737) (lf 35737416605737)) (lf 128107668906183) (lf 1585320401457250336)) (node (node (lf 12684894365) (lf 3195163) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184537) (lf 136352327729216) (lf 136902151184537) (lf 136902151184537)) (lf 14966972615) (lf 130857454854342)) (node (node (lf 1351717) (lf 3227975) (lf 1351717) (lf 1351717)) (node (lf 69823350956063) (lf 138554572243056) (lf 69823350956063) (lf 69823350956063)) (lf 1540282755446259734) (lf 7584178221))) (node (node (node (lf 5570207763) (lf 141303956185273) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 3424627) (lf 129204227498147) (lf 129204227498147)) (lf 125908377215173) (lf 139103053717709)) (node (node (lf 101715094462613) (lf 9482770506746634698944) (lf 101715094462613) (lf 101715094462613)) (node (lf 864788446912544936) (lf 109963242962996) (lf 864788446912544936) (lf 864788446912544936)) (lf 58829979607107) (lf 141302345441489)) (node (node (lf 6375858207) (lf 3227943) (lf 6375858207) (lf 6375858207)) (node (lf 11584825526706189451290) (lf 123159530176596) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709085573325) (lf 66528037642341)) (node (node (lf 99517413531813) (lf 3342673) (lf 99517413531813) (lf 99517413531813)) (lf 35738356228129) (lf 123709622509721) (lf 62129856929895))) (node (node (node (lf 46731190542357) (lf 1925339) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 3416479) (lf 11879686315) (lf 11879686315)) (lf 12027664488512367419458) (lf 69825498701903)) (node (node (lf 50031738724379) (lf 3178761) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363446580124630417428) (lf 1753174) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755211) (lf 7181459523)) (node (node (lf 53330676293663) (lf 3375413) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977629) (lf 139652339056726) (lf 35738221977629) (lf 35738221977629)) (lf 5704933395) (lf 132506789404873)) (node (node (lf 96218610196643) (lf 3440987) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744801) (lf 9150593986187843240088) (lf 110621361578709332567638062)))) (node (node (node (node (lf 40134926082057) (lf 7584211025) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 3375461) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033746499) (lf 68725987057755)) (node (node (lf 1237015) (lf 17249067247) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 12101532530700077023300) (lf 140202699579599)) (node (node (lf 2214830101) (lf 3293461) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023593) (lf 136351925076026) (lf 66524816023593) (lf 66524816023593)) (lf 5302214727) (lf 61029942616135)) (node (node (lf 2617548835) (lf 3473729) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 138553766936676) (lf 139100905971885) (lf 139100905971885)) (lf 120960776315076) (lf 7449960547))) (node (node (node (lf 385055) (lf 1153054011328954544) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 3309933) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 123709890978005)) (node (node (lf 31337759301653) (lf 141304224751841) (lf 31337759301653) (lf 31337759301653)) (node (lf 11215908654132681343016) (lf 119858042454056) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 128107668906181) (lf 123710025212065)) (node (node (lf 14832607389) (lf 3178785) (lf 14832607389) (lf 14832607389)) (node (lf 1116998273120764056) (lf 117661166649416) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1712209) (lf 130857387475110)) (node (node (lf 29140078370853) (lf 3424585) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691405487) (lf 139654889193596) (lf 106115691405487) (lf 106115691405487)) (lf 122609976533143) (lf 8389484621))) (node (node (node (lf 3422773267) (lf 140754200363192) (lf 3422773267) (lf 3422773267)) (node (lf 1053944579064430763) (lf 3252619) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1026937276696404162) (lf 9298167940976811344028)) (node (node (lf 119309428007063) (lf 3195139) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 8302034753247350751392)) (node (node (lf 14966595743) (lf 3424553) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844155546) (lf 131955623329876) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085556937) (lf 66527500738601)) (node (node (lf 810742502202319010) (lf 3391829) (lf 810742502202319010) (lf 810742502202319010)) (lf 11806208975238779568160) (lf 123709622493385) (lf 62129856897103))) (node (node (node (lf 10182981046451145187346) (lf 2072701) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685025453) (lf 3539325) (lf 12685025453) (lf 12685025453)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 10404368998033204142098) (lf 3195149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 1884262) (lf 103916265447573) (lf 103916265447573)) (lf 663629) (lf 7047258211)) (node (node (lf 53330676293657) (lf 3506485) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810925) (lf 128657491050586) (lf 68723570810925) (lf 68723570810925)) (lf 6107586627) (lf 128108608430249)) (node (node (lf 95668787273890) (lf 3277149) (lf 95668787273890) (lf 95668787273890)) (lf 106115557105825) (lf 1794139) (lf 132507192090799)))) (node (node (node (node (lf 110512261243017) (lf 13577312605488242360368) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 3539301) (lf 101716168335525) (lf 101716168335525)) (lf 97322144410151951708749891) (lf 51133398294557)) (node (node (lf 1252017190694215698) (lf 17114718399) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16040452267) (lf 128653061865496) (lf 16040452267) (lf 16040452267)) (lf 12101532530700077006856) (lf 9371954918370892693662)) (node (node (lf 6241361941) (lf 3277079) (lf 6241361941) (lf 6241361941)) (node (lf 106115288703145) (lf 116561118134336) (lf 106115288703145) (lf 106115288703145)) (lf 7449862223) (lf 13208364209916567371814)) (node (node (lf 3422871587) (lf 3457347) (lf 3422871587) (lf 3422871587)) (node (lf 9298023808194401697948) (lf 136354877866086) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 990910679573102740) (lf 7181459499))) (node (node (node (lf 1433759) (lf 203416228479026) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 3342703) (lf 58827831877675) (lf 58827831877675)) (lf 112713432342723) (lf 121510733455565)) (node (node (lf 18143619751945) (lf 141304224555201) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 128654135607336) (lf 106114751783085) (lf 106114751783085)) (lf 8560226109437932765320) (lf 123710025113761)) (node (node (lf 2214846487) (lf 3293473) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399019) (lf 126457259802696) (lf 34638710399019) (lf 34638710399019)) (lf 53331750395977) (lf 57731273498697)) (node (node (lf 10773348923201055662114) (lf 3162443) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200686117023) (lf 999917878962077846) (lf 7584129069))) (node (node (node (lf 10403094675) (lf 1153058409375531192) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 3449251) (lf 3288703019) (lf 3288703019)) (lf 43435608825923) (lf 1826911)) (node (node (lf 119309428007061) (lf 3326211) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840787) (lf 131953475846196) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 9445746396616225063072)) (node (node (lf 12819095703) (lf 3162411) (lf 12819095703) (lf 12819095703)) (node (lf 35738222026781) (lf 119861129461846) (lf 35738222026781) (lf 35738222026781)) (lf 1008921229322191048) (lf 62129453998121)) (node (node (lf 1026919682631073957) (lf 3539285) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691421881) (lf 119311307448473) (lf 69826438324327))) (node (node (node (lf 117108257235091) (lf 17249050813) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 3441023) (lf 3288719403) (lf 3288719403)) (lf 127008023060679) (lf 69825364418591)) (node (node (lf 102814874558611) (lf 3326221) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442524820) (lf 2064508) (lf 103366442524820) (lf 103366442524820)) (lf 14027432139) (lf 55531981545509)) (node (node (lf 106113677910169) (lf 3359035) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187765) (lf 139652607492186) (lf 106115557187765) (lf 106115557187765)) (lf 51132995624981) (lf 136904835899593)) (node (node (lf 1384489) (lf 3342687) (lf 1384489) (lf 1384489)) (lf 141300197695665) (lf 12765570287955625001034) (lf 140203907735759))))) (node (node (node (node (node (lf 548899) (lf 140203773452463) (lf 548899) (lf 548899)) (node (lf 31339370061861) (lf 3490145) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933595480224) (lf 14967087323)) (node (node (lf 117108525703317) (lf 69826438225983) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 98966247473176) (lf 4228243499) (lf 4228243499)) (lf 1035941177416278210) (lf 123710025162959)) (node (node (lf 837756402579759250) (lf 3293455) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542185) (lf 117660227125306) (lf 35737953542185) (lf 35737953542185)) (lf 14832738501) (lf 15571132580)) (node (node (lf 123708011454621) (lf 3277117) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665309) (lf 136354475212896) (lf 103916399665309) (lf 103916399665309)) (lf 1531270608053633044) (lf 132506789159081))) (node (node (node (lf 630813) (lf 141303419314353) (lf 630813) (lf 630813)) (node (lf 97318121808009) (lf 3506535) (lf 97318121808009) (lf 97318121808009)) (lf 1613893) (lf 53332555767837)) (node (node (lf 118208171532435) (lf 141304358969585) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 1585320401457348688)) (node (node (lf 12684861595) (lf 3490073) (lf 12684861595) (lf 12684861595)) (node (lf 136901614280857) (lf 126456722931776) (lf 136901614280857) (lf 136901614280857)) (lf 16040730831) (lf 131407277777063)) (node (node (lf 11476967587) (lf 3342661) (lf 11476967587) (lf 11476967587)) (node (lf 35738356244511) (lf 138554169589866) (lf 35738356244511) (lf 35738356244511)) (lf 1540282755446358086) (lf 7584178277))) (node (node (node (lf 1543675923) (lf 206716307046456) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 3506545) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 123709890928797)) (node (node (lf 10330428900450345582600) (lf 9482770506747171700960) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030833321) (lf 1474612) (lf 132503030833321) (lf 132503030833321)) (lf 58829979623499) (lf 141302345474257)) (node (node (lf 6375596059) (lf 3227941) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051498) (lf 139651399532616) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12396716465226540220488) (lf 66527500755017)) (node (node (lf 99517413499043) (lf 3457359) (lf 99517413499043) (lf 99517413499043)) (lf 1581121) (lf 119311441764505) (lf 13429788193594113032236))) (node (node (node (lf 46730922074131) (lf 2089195) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 3219847) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 53332690001999)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 1572928) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 7181492323)) (node (node (lf 35736342749213) (lf 3178801) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570860077) (lf 131955757547606) (lf 68723570860077) (lf 68723570860077)) (lf 5839167571) (lf 128108608659657)) (node (node (lf 56628003266595) (lf 3490135) (lf 56628003266595) (lf 56628003266595)) (lf 106115691389089) (lf 136903761928345) (lf 69826438291535)))) (node (node (node (node (lf 1597603) (lf 9372022478413690945710) (lf 1597603) (lf 1597603)) (node (lf 57728185999397) (lf 3195235) (lf 57728185999397) (lf 57728185999397)) (lf 5033730115) (lf 1810525)) (node (node (lf 954848893111279762) (lf 1720444884026638398) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449600047) (lf 109961363914776) (lf 7449600047) (lf 7449600047)) (lf 57729259987013) (lf 140202833862815)) (node (node (lf 1946378261) (lf 3195157) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119913) (lf 126456320278586) (lf 66524279119913) (lf 66524279119913)) (lf 5436465223) (lf 127558718357668)) (node (node (lf 1008911880453079196) (lf 3375425) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139101174472885) (lf 128658162139236) (lf 139101174472885) (lf 139101174472885)) (lf 121510599237781) (lf 9150634525732254580904))) (node (node (node (lf 1679517) (lf 1085498367650955440) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 3457387) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 68725718556701)) (node (node (lf 1253401) (lf 141304358904001) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 109962437656616) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013061) (lf 1585320401323032608)) (node (node (lf 14832378013) (lf 3244315) (lf 14832378013) (lf 14832378013)) (node (lf 136901614182553) (lf 138551351017536) (lf 136901614182553) (lf 136901614182553)) (lf 16040714439) (lf 130857454854310)) (node (node (lf 29139809902627) (lf 3342663) (lf 29139809902627) (lf 29139809902627)) (node (lf 69823216705583) (lf 139654083887216) (lf 69823216705583) (lf 69823216705583)) (lf 12617996332616565440534) (lf 8389484645))) (node (node (node (lf 1812127763) (lf 141303956054201) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 3473779) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 139103053717661)) (node (node (lf 119307280507029) (lf 9482770504547611443392) (lf 119307280507029) (lf 119307280507029)) (node (lf 1080961229026328744) (lf 116560312827956) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 12175256455500821782594) (lf 123709622460577)) (node (node (lf 10805829787) (lf 3309863) (lf 10805829787) (lf 10805829787)) (node (lf 11584834533905444192282) (lf 125358553464916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 123709085573321) (lf 62129454227529)) (node (node (lf 125905692598437) (lf 3162451) (lf 125905692598437) (lf 125905692598437)) (lf 35738222010401) (lf 136903762043081) (lf 69826572574827))) (node (node (node (lf 46732801155093) (lf 1925307) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 3441021) (lf 11611234469) (lf 11611234469)) (lf 12027736546106405347394) (lf 69825498701855)) (node (node (lf 50031738740763) (lf 3211529) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464594523139899412) (lf 1785946) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 630859) (lf 7181459491)) (node (node (lf 35736342732825) (lf 3391797) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311925) (lf 123159932829786) (lf 68723839311925) (lf 68723839311925)) (lf 6107619411) (lf 132506789404841)) (node (node (lf 127004935774371) (lf 3490139) (lf 127004935774371) (lf 127004935774371)) (lf 106115557171377) (lf 9150562459341049888920) (lf 110621361578709332299202606)))) (node (node (node (node (lf 145138219417609) (lf 7584210993) (lf 145138219417609) (lf 145138219417609)) (node (lf 89464347826477860678582280) (lf 3391845) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570617411) (lf 53332555816989)) (node (node (lf 17044108140563) (lf 17249067231) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (lf 12101424440460528091144) (lf 140202699579551)) (node (node (lf 4093911069) (lf 3326229) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023577) (lf 138550948364346) (lf 66524816023577) (lf 66524816023577)) (lf 7449731147) (lf 61029808365639)) (node (node (lf 2885984291) (lf 3506497) (lf 2885984291) (lf 2885984291)) (node (lf 139100905971869) (lf 139653278580836) (lf 139100905971869) (lf 139100905971869)) (lf 120960776315028) (lf 7449960523))) (node (node (node (lf 647199) (lf 811091) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 3342701) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953868503918762827842) (lf 123709890977997)) (node (node (lf 18143619768329) (lf 141304224751809) (lf 18143619768329) (lf 18143619768329)) (node (lf 11216124826914795126824) (lf 123156577386536) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128107668971721) (lf 123710025179345)) (node (node (lf 8117414157133615939732) (lf 3211553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116994424494424216) (lf 119860189937736) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 53331750412361) (lf 1908841)) (node (node (lf 55528357437477) (lf 3457353) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 122060287959238) (lf 8389484589))) (node (node (node (lf 5570256915) (lf 140754200232120) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 3375481) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1026937276964839618) (lf 9298167940976811278492)) (node (node (lf 101715631349909) (lf 3219847) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 9445746397716005191840)) (node (node (lf 10671579287) (lf 3457321) (lf 10671579287) (lf 10671579287)) (node (lf 1548349) (lf 136353669906516) (lf 1548349) (lf 1548349)) (lf 132505178579145) (lf 57731139051561)) (node (node (lf 1026915284316102818) (lf 3424597) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 11806208975238779502624) (lf 136904298930389) (lf 62129856897071))) (node (node (node (lf 10182981059645553156114) (lf 8389369917) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12684992677) (lf 3359103) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 69825364451407)) (node (node (lf 87421711769747) (lf 3244301) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973625493) (lf 1917034) (lf 101716973625493) (lf 101716973625493)) (lf 6241755205) (lf 57731139264549)) (node (node (lf 10625612834976808796184) (lf 3522869) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 131956025983066) (lf 68723570810909) (lf 68723570810909)) (lf 6107586579) (lf 136905372803301)) (node (node (lf 126455112851618) (lf 3342685) (lf 126455112851618) (lf 126455112851618)) (lf 141300197728433) (lf 52233044189211) (lf 140203907735783)))) (node (node (node (node (lf 11275534473) (lf 141303419363561) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222823) (lf 3359079) (lf 101716705222823) (lf 101716705222823)) (lf 13356277955) (lf 68725718605901)) (node (node (lf 1252047977422446610) (lf 17114587327) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819226791) (lf 131951596797976) (lf 12819226791) (lf 12819226791)) (lf 114912455614661) (lf 9371950412022486253726)) (node (node (lf 6241624093) (lf 3375385) (lf 6241624093) (lf 6241624093)) (node (lf 106115288703129) (lf 117660629778496) (lf 106115288703129) (lf 106115288703129)) (lf 100949364644900102929465414) (lf 13208337187768711561254)) (node (node (lf 6644097059) (lf 3178821) (lf 6644097059) (lf 6644097059)) (node (lf 9298023808194401632412) (lf 138553901154406) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1761367) (lf 61030076801099))) (node (node (node (lf 1695903) (lf 2039929) (lf 1695903) (lf 1695903)) (node (lf 32438747488291) (lf 3375473) (lf 32438747488291) (lf 32438747488291)) (lf 117111478853827) (lf 139103053766869)) (node (node (lf 10330320810210796666888) (lf 141303956250849) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751783081) (lf 131952670539816) (lf 106114751783081) (lf 106114751783081)) (lf 8560262138234951729288) (lf 141302345490593)) (node (node (lf 4228128799) (lf 3359011) (lf 4228128799) (lf 4228128799)) (node (lf 34638710399003) (lf 128656283091016) (lf 34638710399003) (lf 34638710399003)) (lf 62127843418185) (lf 57731273498665)) (node (node (lf 10773348927599370608674) (lf 3195211) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 864796144299262110) (lf 122060220711062) (lf 8389533773))) (node (node (node (lf 10403111059) (lf 2089213) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 3473785) (lf 3020251173) (lf 3020251173)) (lf 47833655337027) (lf 53332690034775)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 6913040483)) (node (node (lf 14966579351) (lf 3195179) (lf 14966579351) (lf 14966579351)) (node (lf 68723839311931) (lf 123159664394326) (lf 68723839311931) (lf 68723839311931)) (lf 1080978823360118984) (lf 66527500509225)) (node (node (lf 1368103) (lf 3359063) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 136903762026649) (lf 61030076833871))) (node (node (node (lf 99516339626131) (lf 16980353213) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 3473791) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 105784551419033653416149022)) (node (node (lf 120407060603027) (lf 3162383) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167217803412) (lf 2080894) (lf 101167217803412) (lf 101167217803412)) (lf 13758980293) (lf 6778560549)) (node (node (lf 123705863954585) (lf 3391803) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187757) (lf 125359358771296) (lf 106115557187757) (lf 106115557187757)) (lf 46734814781461) (lf 136904835899561)) (node (node (lf 26940786663461) (lf 3375457) (lf 26940786663461) (lf 26940786663461)) (lf 141300197630113) (lf 12765570287955625000986) (lf 140203907735727))))) (node (node (node (node (node (lf 141841429446674) (lf 9372026984762366017742) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786647049) (lf 3514795) (lf 26940786647049) (lf 26940786647049)) (lf 9445602264933327044768) (lf 14832853195)) (node (node (lf 117110136316053) (lf 210015244632158) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 1245208) (lf 7449468971) (lf 7449468971)) (lf 1035945575865442498) (lf 140202833862871)) (node (node (lf 981886983952629915) (lf 3326223) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953542169) (lf 119859250413626) (lf 35737953542169) (lf 35737953542169)) (lf 990906280989769924) (lf 127558718357668)) (node (node (lf 123708011454617) (lf 3277119) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021045) (lf 138553498501216) (lf 139100906021045) (lf 139100906021045)) (lf 12544200348022960848916) (lf 136904835670185))) (node (node (node (lf 630829) (lf 132506789224625) (lf 630829) (lf 630829)) (node (lf 128104984289445) (lf 3309929) (lf 128104984289445) (lf 128104984289445)) (lf 46734143692867) (lf 68725987057741)) (node (node (lf 86871620378770) (lf 141304358969569) (lf 86871620378770) (lf 86871620378770)) (node (lf 35737416622121) (lf 1376296) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035271) (lf 1585320401457348640)) (node (node (lf 14832345243) (lf 3522841) (lf 14832345243) (lf 14832345243)) (node (lf 106115288604825) (lf 128655746220096) (lf 106115288604825) (lf 106115288604825)) (lf 13893198023) (lf 128108608413863)) (node (node (lf 11476983971) (lf 3162439) (lf 11476983971) (lf 11476983971)) (node (lf 69823350956091) (lf 139653681234026) (lf 69823350956091) (lf 69823350956091)) (lf 1540282755446358038) (lf 8389533803))) (node (node (node (lf 1812111379) (lf 206716307046456) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 3359091) (lf 129204361732267) (lf 129204361732267)) (lf 117111747322053) (lf 139103322218701)) (node (node (lf 88520954929301) (lf 9482770506747171700928) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607917) (lf 102266661453876) (lf 132504104607917) (lf 132504104607917)) (lf 50033081278531) (lf 123709890896033)) (node (node (lf 4228112407) (lf 3309861) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455804051482) (lf 117661971955796) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12396716473473078771788) (lf 66527500754985)) (node (node (lf 125905692565667) (lf 3178833) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260921) (lf 123709622509769) (lf 13429734147099646853164))) (node (node (node (lf 46732801122323) (lf 2089179) (lf 46732801122323) (lf 46732801122323)) (node (lf 368677) (lf 3375485) (lf 368677) (lf 368677)) (lf 56630687883331) (lf 69825498701911)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782372) (lf 1638472) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448843) (lf 6913024067)) (node (node (lf 35736342749209) (lf 3211569) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860061) (lf 136353804124246) (lf 68723570860061) (lf 68723570860061)) (lf 6107603027) (lf 128108608659625)) (node (node (lf 1324083581899038754) (lf 3359067) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 141300197744825) (lf 9150593986187843240136) (lf 69826438291503)))) (node (node (node (node (lf 13020446866) (lf 1974385) (lf 13020446866) (lf 13020446866)) (node (lf 89462576903014139050622984) (lf 3228003) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5570601027) (lf 53332555817045)) (node (node (lf 954862087519248530) (lf 1720444884026638398) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 116558433779736) (lf 11879702699) (lf 11879702699)) (lf 57729796874311) (lf 122610245099727)) (node (node (lf 4093878299) (lf 3227925) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119897) (lf 128655343566906) (lf 66524279119897) (lf 66524279119897)) (lf 6376005711) (lf 1892455)) (node (node (lf 1008911880453062808) (lf 3408193) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139101174472877) (lf 131956697071716) (lf 139101174472877) (lf 139101174472877)) (lf 119311307415701) (lf 9150666052579047833768))) (node (node (node (lf 1679533) (lf 1153054011731607728) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 3195245) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 105180088500219139439820828)) (node (node (lf 18143619768341) (lf 141304358772929) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 116559507521576) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035269) (lf 123710025212113)) (node (node (lf 12684861589) (lf 3277083) (lf 12684861589) (lf 12684861589)) (node (lf 864792845361676440) (lf 139650862661696) (lf 864792845361676440) (lf 864792845361676440)) (lf 16040845519) (lf 1071984270166769830)) (node (node (lf 55528088969251) (lf 3375433) (lf 55528088969251) (lf 55528088969251)) (node (lf 69823216705567) (lf 138555109113976) (lf 69823216705567) (lf 69823216705567)) (lf 122610110881991) (lf 7181475917))) (node (node (node (lf 3422740499) (lf 136904835801273) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 3506547) (lf 837765199746654370) (lf 837765199746654370)) (lf 954875284611965122) (lf 9298167940976811344076)) (node (node (lf 119307817394327) (lf 3162371) (lf 119307817394327) (lf 119307817394327)) (node (lf 1080969475564880044) (lf 117659824472116) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 12175328513094859710530) (lf 141302345441441)) (node (node (lf 10805829783) (lf 3375401) (lf 10805829783) (lf 10805829783)) (node (lf 12819341499) (lf 126458065109076) (lf 12819341499) (lf 12819341499)) (lf 132505178595529) (lf 62129454227497)) (node (node (lf 125906229469349) (lf 3277139) (lf 125906229469349) (lf 125906229469349)) (lf 35738221944865) (lf 119311441666201) (lf 62129856929839))) (node (node (node (lf 46732801187861) (lf 1794235) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 3473789) (lf 12684992683) (lf 12684992683)) (lf 12027736550504854511682) (lf 52232909938767)) (node (node (lf 50031738707987) (lf 3227913) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 1835104) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 106993846205060452603936802)) (node (node (lf 53328528777241) (lf 3424565) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311917) (lf 125358956118106) (lf 68723839311917) (lf 68723839311917)) (lf 5839151171) (lf 136904835915977)) (node (node (lf 127005338443943) (lf 3178845) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171361) (lf 9150593986187843141784) (lf 132507192090855)))) (node (node (node (node (lf 145140366901257) (lf 7584161873) (lf 145140366901257) (lf 145140366901257)) (node (lf 89464347826477860678565896) (lf 3424613) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644359235) (lf 51133398294605)) (node (node (lf 47830433718291) (lf 17249067199) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 125354526933016) (lf 11745452199) (lf 11745452199)) (lf 12101532526851584983048) (lf 8265145767599913156766)) (node (node (lf 6241394717) (lf 3162391) (lf 6241394717) (lf 6241394717)) (node (lf 66524279021593) (lf 139650460008506) (lf 66524279021593) (lf 66524279021593)) (lf 6375989319) (lf 61029808365607)) (node (node (lf 6644080675) (lf 3522881) (lf 6644080675) (lf 6644080675)) (node (lf 7084401006900703232156) (lf 128658296356966) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 118761551593620) (lf 7449960491))) (node (node (node (lf 647215) (lf 811059) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 3285391) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953940561512800755778) (lf 139103322218715)) (node (node (lf 31338296188951) (lf 141304224686305) (lf 31338296188951) (lf 31338296188951)) (node (lf 11216124835161333678124) (lf 125355600674856) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 8560262142083443769540) (lf 141302345490649)) (node (node (lf 1302559) (lf 3244321) (lf 1302559) (lf 1302559)) (node (lf 1116998273120665752) (lf 123158724870216) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 62127843434569) (lf 62129454243941)) (node (node (lf 55528894308389) (lf 3490121) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 122060287959190) (lf 8389533797))) (node (node (node (lf 82814444134824463330082835) (lf 136904768684216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 3408249) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026937276964864197) (lf 9298154428528259072156)) (node (node (lf 119307817394325) (lf 3227907) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (lf 129206375243971) (lf 9445746397716005126304)) (node (node (lf 12819095707) (lf 3506473) (lf 12819095707) (lf 12819095707)) (node (lf 35738222026805) (lf 138552693194836) (lf 35738222026805) (lf 35738222026805)) (lf 132506252353741) (lf 66528037642313)) (node (node (lf 1026919682362613922) (lf 3473749) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 11806208975238511067168) (lf 123709622493337) (lf 69826572574799))) (node (node (node (lf 86321931657363) (lf 208915598639164) (lf 86321931657363) (lf 86321931657363)) (node (lf 846773498580123812) (lf 3383707) (lf 846773498580123812) (lf 846773498580123812)) (lf 118211393167559) (lf 69825364451359)) (node (node (lf 102815008792731) (lf 3260685) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 1966192) (lf 103915996881045) (lf 103915996881045)) (lf 630853) (lf 6778806341)) (node (node (lf 10625756950164884652056) (lf 3227961) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95507501207548606221221916) (lf 136354072559706) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 102157552558725185994768402) (lf 132506789388489)) (node (node (lf 126455515512999) (lf 3277151) (lf 126455515512999) (lf 126455515512999)) (lf 141300197728417) (lf 51133398278171) (lf 132507192058063)))) (node (node (node (node (lf 13423018121) (lf 141303419363537) (lf 13423018121) (lf 13423018121)) (node (lf 101716168335497) (lf 3408231) (lf 101716168335497) (lf 101716168335497)) (lf 13624713411) (lf 68725718605853)) (node (node (lf 87421443301523) (lf 1153061708313116862) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 136349643374616) (lf 16040452263) (lf 16040452263)) (lf 119310502125765) (lf 1843297)) (node (node (lf 85837127663781805736280084) (lf 3408153) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136902151184565) (lf 119859653066816) (lf 136902151184565) (lf 136902151184565)) (lf 14027448523) (lf 13208364209916567142438)) (node (node (lf 6644129827) (lf 3195205) (lf 6644129827) (lf 6644129827)) (node (lf 9298010295745849426076) (lf 139653412798566) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 52232641470535) (lf 61030076801067))) (node (node (node (lf 1695919) (lf 25233924200) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 3441009) (lf 58827831894059) (lf 58827831894059)) (lf 125907571876035) (lf 121510733455517)) (node (node (lf 10330428900450345598996) (lf 141303956250817) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030849705) (lf 136350717116456) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769480) (lf 123709890961617)) (node (node (lf 6375612447) (lf 3457315) (lf 6375612447) (lf 6375612447)) (node (lf 33539064487963) (lf 131954818023496) (lf 33539064487963) (lf 33539064487963)) (lf 62128917192781) (lf 66528037642343)) (node (node (lf 95119098552483) (lf 3244363) (lf 95119098552483) (lf 95119098552483)) (lf 1144019871287689390) (lf 123709622509781) (lf 8389533741))) (node (node (node (lf 84672462880915) (lf 2072811) (lf 84672462880915) (lf 84672462880915)) (node (lf 368683) (lf 3506553) (lf 368683) (lf 368683)) (lf 56629748359235) (lf 53332690034767)) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834773) (lf 138550545711156) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 7181475939)) (node (node (lf 14966841503) (lf 3244331) (lf 14966841503) (lf 14966841503)) (node (lf 33539064504365) (lf 125358687682646) (lf 33539064504365) (lf 33539064504365)) (lf 1080987069898670284) (lf 108807751488355205487820872)) (node (node (lf 25841275035683) (lf 3408215) (lf 25841275035683) (lf 25841275035683)) (lf 106115691421857) (lf 136904298930377) (lf 61030076833839))) (node (node (node (lf 117108525670547) (lf 141304224522429) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 3506559) (lf 4228259887) (lf 4228259887)) (lf 127008023044291) (lf 123710025195735)) (node (node (lf 102815008776339) (lf 3211535) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366241058964) (lf 105565599039546) (lf 103366241058964) (lf 103366241058964)) (lf 14832738507) (lf 13134550210374361710628)) (node (node (lf 123708011454623) (lf 3440955) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187741) (lf 126458870415456) (lf 106115557187741) (lf 106115557187741)) (lf 51132995510293) (lf 128108474212521)) (node (node (lf 31338833174565) (lf 3408225) (lf 31338833174565) (lf 31338833174565)) (lf 7121298999747529801888) (lf 12765570287955624935450) (lf 131407411994831))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x372632d86d69b8f0db41848ca69b8b32844214dc38aca3706036858291a30c3c42148cf91a2233a6dfc4650b4936f641f806d14be31dc2c14dbb86da21da6dcc06d05d136de01c87e9120a27e451c423b847609042fe85fb01d603bc6dac4cb098a2f7a6d9c3a7111936c603681b706160baa4ddca6313750e6e20f84fd08a90e661cd802b073136be17582ed06060d542044dad8aae20ca63cc39118f136ae28087029b531fe40f8872c9b4f1d6c3a18b4108f62e6a613c481184d369607c860a9b4714142274da1801a11fc6cfc72b1b3b1cc43fc81f29b37366c59b85c91665366e2e685df16b9366628284549b2f1fe44184d95968a1d545ca4d938616364600980c49b1f2dac2e18b589b1b0b4c6c5cae310d22bf26c4cd8916761d5455c4d898e761cf45564d87829e056c2024d858ff6153c4184d83864e061c0724d818bc21b626bfc38d05f535f623c872a9af71fd43954d419a8225b26bcc5c50b7135de3fa88289aeb1a143684c078ff2301a6b9c76b0e5935c616484009adf0c244214d6d97fe20fa6b5c1c30e0935a646f89ff0d4d359e52b883e9acb07046b1c1eb0465358653d8d5f999e20fa6aeca431369309e3fb872a94eb29d43ab8c269ab71db44164d598cba1a9a6abc1c90e093556321844b0b35354e6338a569aa32764472c84111ca297a6a7c2750061353619288549a970c944294d4998b2299a6a3c5d110ad35163e88c809a8723a453a8cfe9a8329ac4a84d3f8cce33fc69ecc370b4934ee52d89e09a732fc42d24d3794ee277269accef0d4934ce15882169a6300e41d88903146e261a697c6e50e7e34b623287189a571e5c1a44c87839e321a694c91714c624ca672c50f19c9349e18d8cbc99170c6c6454d258c862202691c37b05f1348618d82c907fd241e4fd88dd807223744834d1f86c60d1a68ec5410d55346e50e8a77135d33c667885889a33274c53589fe9a2f20e42c24d15883a1212689c7e5110d2566473895892a7296c4a94d1197a621da687c59705ea1c32686cc731831342e335888e9a1300c4226870a97a72f4c4b74d0797a62752682c7d10dba1c62681c6dd0e39340636e87d10e6e1c6a67fc667111533f6296883099f711ec3954cf9910e33de62c89fc99eb338448f4cf3853a0102678c9d50d5a33be4708a0099db1da44284ceb99c2263a674c66b19cf1aac672c511110d338e18f885499c329ac4b64cdf8e8a211266ec67f0b6d336e2ac8785106533664d88a1594d6285266bca5f124b281c4924cd5979e1f4462e4cd38f022142390c7db0e4133462238592999f238452c4ccd92ca24a653189289997296452d899099931e1c6314cc79116146c4444cc5807203cc47f892b94ca24aa65fccbf12d5330e2d28519110d33063eb8886997f23a453a888a997b0b24203495585e21c12471c95507a2238c4c94cbb839e1dfc3824cb9889a00c265bc5650b0932d61ae88769967238c4aa4cb1907625ac53b8a46995f1fd44154cad8882164a655c77119530ca44294ca79946210a652c845194721dc650ca5714d329ac5344c9f91be29a443b4c9d8b92326e46088509933170c42b4c978b862152600cc0114e9325618f8852992719844454c918b7e1a1c2db4c299852084a647c6910b7932360e7870499170b242044c898f921cb24bac8e712e9321e3bc8704990b17246104c838ffa010263ecc7d13a532064748a75111131fe4b68c7d91be31ee52b884298f30e3c0184c7791ca276263ac8b510a931ce2c28a199432290c4eb4c718b0a31be1758c6d93b231ae503897298d326c4633ca6b13a5319662c89ae98c70c8c42b4c6197f625c262fc44b0e1931764448c5b94aa316653b8a7498af1c6462acc1b14a9314e309887698a3118c38c4c4f8dba1bfa626c9b514862972625c5d510a131264448c4794ea23a4622ca551085252e529894a98870d144bdc8e912f5310623d8c2a985330a44aa4c3f8eee112c2604957936e255a61ec76310a126de47289b6987717644284c3988d2169428d8718986f278452d8a7a986b0c7c45f8852986724044d5ca53135530c6372883a985f119424b4c2d8ada19bc23485a4985717042dc4c2991c629744224c2791d229544224c25915e171c34386d8984721145fecbfd12d9308645e8850983f24bc4b0ca3712c13076169836305cd306e53b8a1c983310c437f4c178bc6215260ac44d0b1e304e17f8c118716303e1c48030981b170c2db4c0b9376298c4ce4c058a5a3012604c1ed0ee21cc2603c7f700813016150804098071f2c5bf4c0194ee253a5ffca1517fb29ac52b4a239486288a5fdc8e314312fe6218858097e32fc44ee4bf791a6001a5fac8df13a6160a5f9c0670b052fc647489d097df23a44ee85a497db23fc5f5c02917d323544794be7853e01025f2c7a517012f8e4688067119f233c0034be180ce01bc5efc0070052233c53188f097bb23f453189c697b711ec2da4bd9800e00e44698a6511fd2f5e47f803897ab1edc5c14bd391c229b25e8ca4714ee29525e7c73f10812f360d5870a979711143854bc98e9621025e3c44b0e052f16043859697872bcc5e0c73f107d2ee65dc8bb6977f0c245724bb99772073c5decae517770c4c5534bb986060be45dbcae506122b125dacbb517222e6c39b8ba8976b2ed45c5873f171d2ed639c874b1731) (q (ReplayFast.packedGroup 6 0x24f6526883a8ddf2834377493194161bba484ca110ddd241650786ee8aef273c2bb4903939a15da28ec9c50a39106e4cd841a834324fc0d048fb927a068208fc931023d015e48480568073241401c48f7920600e2014c8fb005123d647a802891b723dc014400791b6001a46cc8d9000d235e46b800698c31d546304f6790862e12697c7cb1a5d1c8637287209e370cb478d4f658efa32a26d3c7591b4d3d8e3bd8e1c9dfb0c6c77e4ea989fa3aa2768ced31da13d863be88569ebf05cc18383d29ebb006c0724c318dae1b440c385ec949329ac5248c309eb714bc29188309eb320ac29288329eaf1f244154cf79bd233dc3554a2d948628b2778cef116a53d562e385b49ea7333c4214f518036039a7a7c1dd08b21cc27a6cc471bd13d2e52a8c591be93d26173896f94b625ba7a3c1cd0e0928a65358a289e8b04842014f439e6a1f8447fc03911fe23ce53288f30f6a1ecc0144f418ada2d1a79fc5570dad3cf603180be91fb23f401c4f3b88ca238279cc5330d553cde24c849b081610e279ac6291e670dd443b4f318cda222a797c06906ea0ba2796c11b05d123e601489f911f13cae338856d0b493ca607f800e9e4f184c5a44f258d9a20ca791c703084a124a790c2a5046d3c7e16487851055234e469800697d30acc0148be912cd268652989a09e3b27244cfca65133d3c6e3c385e510b5278652d89e10b4d3c663c388529e2f016c091808e9e2b006c06e4f13893e1c0a788c7c91e1f11643954f0d835607741174f0b8f5a2d42784c4490e191c1e0e187069e0f154c3694f058aaa20ca781c7db110d2f762a28bdd00713c063308e329dff10fc3814efd839e348a77dc7a516a13be6212853309713bde3c188529deb1df44294ef3859220aa778c7a716a13bbe3c38e1c9ddb1e1c42b4edf96a63b7c5ab4eeb8ada2d22774c8c30ab220c2773c55510593b960188ee388921c0a770c03911fa25924d3ca63134d3b7e3db8b4c9dbb222476dc3a715c90f060ad815f18190efe1e0803b077d3a3e5368a010c523a3c43b4ed98cf6222a326c4830a4214b441646498c9a192c018422b8c8e19240184229845608a426046658cca1aac28685a49daf00b401783969dab0bf417c812f01193b4e433886f162d3b465bd8869160d3b3e587835d164d3b363c18df29d97292441d4ec989161a92763c77515e13b164298ec386462b12760c43115cd31a62c08c69092d336666c84969d7f0afc3fe88309d7b2c0c5808b071d77159c5fc4eb98b9a334a75bc69500813ad613983969d670a4c4174eb185a62b8a757c5c30b293ab61dc80409d571b7436f8b9691fb298c47e4ea9883e13726b4c83b1ad216926e7c0390136240c51b891a93bb373c4ee4ea785a60b9a50cc58114321bfa752c0af1be13a8e45288509d431fbc4164e9f9a0e16024eaca5b13a93a762d18498942f296c50b492194b62482746ce8d14f93a6e45488549d3322fc6764e97917e338a74ac8390b053a4e36e873d1c4926ce52d89b29d2317045ed4e8f822a1a9a746ca230e313a2e0e7870a9d13073c1164e87801611fc05385bc9d0b15040b986ac9d071194740c5a50e3239fe51189e29cfb316c4434e7b9cda222a73cc1ed0e5939de65a8e75994221024daca43136a125a739c7c9111139c63b1872c9cdf15b46df4e6d98b62102735c4251cc939a653e881b1483290c5204e678eae399641f8e639aa61602730c4651cbf386472185a49cbb1ddc5e34e5b916e1b62635c1cf0ece1c224ecc9d918d60ba272cc3a71111395e52b88449cab1f442328e539a7a221a480c9010071394623285a898af315c41f4e4f994220fa726c7610e05392e3bb88329c9333dc3534a05940e281269ac5411a6a2782723c7630e0939161b188769c8734dc4fe4e41910e38fe3e4882e9c7b20dc38d4e3b810e039a71ccd4910ed38de6a488869c6b1f4439f8e339ac2221a718c6a71c5f21dc716ca6913fd25b63e588e18dca1c6246fc9ff1402237c470896d13660bac24d8e2780c2389a715c4590182024c2dc4e2981020bfa1e4c3c90d4d0cc61988087066d389e21285969c4b06dc37f4e238ba23532619cc33007138863ab8e1914b220fa70fc47b0ede173425f4e1d8b9a215a70dc06d05d538662a086a49c2f29ec510ca5b144131860db82e718c2306270aca7f18ee1602709c06d18fb31f42c14e11862a210a707c45917dd35a64ef8a6b1491274e6b489d29c1b15942328bf1886216945f8858099df0c540b988430d4e29666778a589c170d5443b4d399a7237c2704c1b705dd313e0db8c4e9c0f0ac410a48e993ba23a44fe86a69c0b05cc3534e03862e37fa700cd3714a937fe3ae884491cb23944f24dfd8c1a1b5a6fdc5650b0137e62a08df78cba1a926fac7cd110d35b63a88d6d183137ce19188529be315942c14def82d21aaa5e8c83b17a221126f6c3a71925265e54083d311cf239c4cb4deb8fb61c626f4c667110d379e39c883e9bcb1cd441f4de38fb61c6a6f0c753107d377e214845d092d37762b788ce9bb722dc4404dd9917222026ebc60d084a16626eac5690ad62f7a6e9c7691162214a5fbc7c91059234e53288d291ab23542168bf69ba305c45f6cbed007113363d084ed0999287650e8dcf91d2295441f4dcd80d20ba265bc06d196d372e18482d306ae0b9a478c8f10051) (ReplayFast.packedGroup 6 0x400618688429fef3fcc7c786df1faa3fdc7ffc85f16e53fde36f8ff71ffb217c55d4d4390860e9c6a18a549ff7295c52a8a5f19c2279469b8c59140a16942d38fe111153fde36f8ff9061a210c62d8ff69ff3217c5d14ff7997e06dc36f88350af2217c4458ba3061a210c52b8a5514be33844f28d37140a16947facfe10b4d3fce1698ab516da2e142b6830d1086217c52b8b810dbe279a7d0cf8f15d63e8457648d980e623644884ff18ed2214a7d0cfa115dd3fbe1aa88809f433e845624fe38dbe3f7642f8ad89f6703bc5ef4fa1954e0b4c2b68fe31f423f745d98cff14f63ecc4cd4fdd85a615b47ee8fee9f671b7c37186e10ada29ec53c8d3b13ca3eca7d0c2d30ada3e847f7c9e714f2222c57e4fa18c2218540db856d0dc21b8c7ee8bb319fe32fc53d8b2d1fd625bc69d8aa10b4e0c2c04b8fa11d4d3fb642f8b269fd7177475e4fe990be2a6a7f1c1b705a615b42bc8fe3127e27144f38d6913fa25ac4e689cf14f228342d38fe115f93f9e48788f49fc3051c1d688870a3223dc47e891112723f942fe86a701d63f827f2c2d30c2a1844478835f05da3a9c022830b00e53f8e7ee8afa9fc30cf40ba830b1d4d3f7e02686029fbb1b7c7edc85f15e93f663b788509faf0eb44438519186611b27eac85f174d3f4e5af865d16dd3f4618682d30aca183c4218a5714aa297c63389e71a6e3f3e50285a51f9b3f043524fcb95662ddc0db830d10863ebc52b4fc9886e001c4d24fc1882e14342c1858100ce122c2778fc09f8b0b4c4f34fc390be2d427d9c5fd0bf603bc46b89bf1f86169275ec32b10a9142e75e885d16ae2c545bc8b8715be2da45608b930cba142a7d8c7a517553af67c78fb116122c0c58b8b0b158e2c1c582860f0ace3f1463389e51d7a16046f885fd0bf61224216806f00ce3ecc4e68d3714fe27f444588870d4e04f428a828d1f333e640784fb38b4a169c7d9814113ce03c416a8fc791ae24b27e2cb0316122c1c2b3860f13be27fc53c85a50b4e1a94353888b110e143409d828d11ba23dc4d689cb125e3f1c2fe89eb13aa3af42c08fc5091210cc3e885449f8f04ec026810b01e13f165818b070ace2c243078ebd0b021224216846c9f633ec45624fb38dba1b8c7d94fb19f622ba27e1c51309da133a7d8cfb115e13f0621b899d134e233c374846c9f7f0eb41d38f9a9f7b16942d3851309161a944fe8c5911163eee1d68dce9f632bb47d88aa69f73279c53c4fb19f1e2bac2858aee9a53217c5c0450b8ace0b4c307850b13be27fc2d285a70d4a1a9c286813b1f720c141858d290bfa27ac4ea8fb1133534a609d80eb01de05d4694809a9f7314340db85671f721b843718fb113a2276c4cc89750bfa17ec75380eb01de139c7d04fb18dc61b8436e85811be210c40338fb09f7306dc2b382d31336271441d89eb18ee25d42fe85fb1be2283475380eb09ce01b41af8fb782ea3ed646d89388a17183c2b382d318ce33844f289e70b0237c450685fd0bf61b7437086e30dbe10c4219806f00da019c0768fb30b4a34dc4fe86a50d4e142c4e0c175099e270449c4fb38a263ec6236800713593ebe1698c6719c2279c1758ea70dc21b8c037806706be233c4788fad8c423eae21985809f53295c7c94fa7969219745a34fa58c1e37c27d1ca951f362a4a7d0c35f17bd3e7e46780ed1f3b24cc0ba4f9b8ace183c35286a719ca23dc49c81750216044c2fe858313aa27aa65fc3a7197e28327ccc92b17ad3e5e7cb831306122a927cbcaab061a2b227caca7b199e3e4e4218f91954e0c345624a0d86ae28327c7cf8f1f222db43388b5c9f2319843338b5a9f1f2e245b5865d16f53e362cb841d0b713e2e5c2861316ed3ade3498eb69f13148c29584be9f0f0d741e84f858a7e14e45f64f83895a12cc4164f8181120e2c17d4f7f954e0c5c5434f7d95ea3dee3d68af09ef30c5c00982169eef2e243098b7a9eeb0a6c14f81a89ee707c43994f718ed61caa7b7c7a71539378e3728de29edb2e043098b729ed72b8c7b4cedb11153b2e57b8df515e934165d387ad1729298e5318ba10f5a2e3a601caa317122b0c5a285410026126253bcc03170129ae3a78759172129965538311150d298e3d387b71719296e3db8b9094a72bc45218ac494a32d6c3098b5c949f165c0988592949b021c0704a37801228da525c02d020927c60d289f0948f1d644204a43836e307251bc081145f0bf417d827503a928462ec8a0f8ede215a506c2d3060a06dc1734a0b8bb2281e3bd885693f305cc18883d893e309b40e9498b8e6e3412014c98b0051001e4c58006922b262c48a403993f200e249dc9f91275244e4fc8912921328dc48448f7946e23da46dca3711b5236651b88d8938328dc4e049a3946e268a482ca531209235e52988d692ef294c4bb494594a62512487ca53121d23be52988ee8ddf299437749ed94ca28ba4f4ca6513e126f653289bc92bb29944ae494394ca250a486ca65121924c653189309207298c481495b94c6256a48bca63122d266e52d899a93cf29ac76549e594d627a24beca6b12f924fe53b893e91f729dc47d499994ee279a4c1c9991305249e4cc8926823f281c08f4057940e015a4e7ca0713d9273650389e48a3b290c28e441b9486106a0d0ca43034120ee528883a938b293c41d499b949620ea49fca471075))) (q (q (ReplayFast.packedGroup 6 0x237a7e7c5c310a21d8c5cf8775175a1cd42c98fcf089a25c44408a4110be31e45d38b2f0f960ac440d503b85a6170c42887630eea0d0453d8a7f12de28147e7860d15de1dec3ba86a515ce150457b50139742150459e4fdd899e26ec4784fd18ec61dd480f854117313f3e2e1885506063abc7e6c0610a173fbc1744341910e404c6fa87db1731001e1a080070a162bea7dfc56514f629fc4ea8d3b1f9e266a285c6f11f1e142c7df8bb117122b0c5b58b5916f63f445704fbf8a163e3c7e68b4716ce2ac45ad8acf16ba159c307830d1086295c52a8a5f18ce279462c8a050b0617f4445806d01da3efa7e6cac51f1e142c7ee885f15da2bbc16986f1207615b453d8a7f13aa34ec667899b140a169481f8843061a3f34557503b8ada221c3e48ae90c1e3b2c41487030a66109435290399a3216025f7cbef14a9402650286a49fbb40e45698add15a240247ee50398e6a0b4c81d856d20722e1441f8a5714aa279c69b8c590b4a221c38a885f16fe2e043b08df5170540ee39a8b4916ee159441f8a5714aa279c69b8c590b4a221c38a885f16e22dcc3b08df516e940e616987350de215b4820888b20760ebc1d683a70e1e236442f9039207a2e8a820c56d14f629fc4ea8d3b199e266c50285a5107e40fe5aa8fcd8c1e3f3281dc56d05a61cd44458887075e0eb41d3885f207e1d84820860f20761d943e69042a077183c5d4903b107d410e5d18b3d1c422e82820cb511bea2d4a81fc56d173640e481ec83f0c1e40ee52f8dbd140a3e6a285cafd0a162baa818c7990bf533e63e88cf91c31142e7c7850b20622b1281ccb49169e2d442b688d8a0632bb48188aeea06f10940d58708a0630b4c42f8f8f0ada40c446c8af4a06315b47c7903715e63f642f2903113be319c543903515d140de19c9031139a29fc42888530bd20cac7b550318ada169422c8af31f524096398829f1f7b07cc72fc1a30e09142e3ba877b0a162b345698ad1204a2b6c56585650c1e397a285c77b0ec61dd42858b49166a2dd45b885651ca9142e3bd87630eea15b42858b8316fe395459b450b8ada0b4c3bd87750de2142c7de90310b493ef64ef89cd18ce29fc4458887074e1f447de8b53206b01b4819c60f0b0540c62b6846516622cfc30787d1110e29ec53f89d5133628147e64fbd939a34dc53f89fd1116221c1d783ad0fa23e6c5a9450b8ada1d8c3ba8b4f203e2e643078e19140227fc4ea8d3b13ca160c2c085fd0bf601b403380ed1f79001e1a0850b000e2bea817ccff1ebe40b64738a80800f001c57e502b9d4e40a60d58704a04f14d45f64007800e2b12812c7630ef62b5c2328acaa0471b947414007800e2bba810c2b1060a0f4280fc7630ef62cea80ec32b10b5001e7c78aeb000e2bb280dc2e9068e3d7c1e9810b008e04e480ac0f300e6243c4964007800e2a9a46cc6e50fb6279c53c8886800f15b41698579000e0e9c182835719fe29ec53c8a8112de34ec4cd897d11ce3a9c17485a50b4e0d1c7af81ad008a105c07588d8800f3f6c003876310a2214c2ee8703089a162c4408c79065d3f862968482800f3f843728b25000e2e643ba8703089a214463c858b1101001e372856d0af237d453d8a7914fe25bc69d89e5140a16942d384592036001c59d85d908964052003c6e50dda1bac2b68006a0371b9437686eb0ada1dec59d800788c2001c3cc80ef0c0540663e48828a02f112c3bd8702a02b216c25e832b0039402e42f8b3c9fc315b416985791ad2279c49f89c508b2277c4ff8a7912d6273c2d3888b110e3f843e481ab1f52402c6a19013a01e1f44808c85f1741403e42f8b96a01737d43ed8d4317313ea63b1872a9a871dd4382450b8af20d043788f8f1a862de45c38adf175e2da45608bb30ada0b4c186884314ae295467089e513ce31642854d439f522b845528ad315ba2b44567900b15923e5c6a1500b90be2b648058adb0eb240363e68f00a017217c56c90090e0a1c0c225844d159631e43ae88811e0219243e482711055402639a8f010f9a1f6c56d876115ad3ea67d48afc800f001c46789ad121611b470c86150c223f947f9c1b311e13ea65758aa71f1e3ea47f98a7b199e3f8a803c7650e053fee3d588f09fef11142114ff39fe6279467086f115f22bb444583ad075e221c41a85790a16217c5c086eb0dda1e743f08603120203bc46b450b861a222c1d383ad075e221c41a884314aa297c69b8a050b4a169c20b87150a323f8448081ad0a1624127d4c2d31fee2afc559856d13ce3ea27fbc2d31fe6279c7fac56d15d93fce52b8fe3a0022be27efc5210ab50d061a08af09f430aa440d450b91ae1e747ef43418672142c2bc8f8f1f420d045bc8b8715be2ebc5b48ac1176615b480081b7197e3fea1a0cf8f06822d9c5b58ab1159e0c3480081b705a6295c52a8ce118b2217c173888b110e401c5b143419f1e3fcc5708aa515a62b7456887530ada3f8c41f8f0114ae29544f289e71a6e316416c82db0b4a169c4458519028e0eb41a089010c06104c46b4ff39f1e0b4c7f98ff71fea2dec5598b77036e0c348008a5714aa217c6708c5916e60b9c4458887200f1f843d787b106c240161d79003875a2fb27fac2d30ada24fc52a8ff5176240045614ff5954e15e40db82d30ada279c53c888b074e27144e789cd127e25ac4fe8ff51ad1) (ReplayFast.packedGroup 6 0x2e627d7ca7b13aa416c7d78303061621542e885cd151e2a3482ec5670c1e2fe27d7c1b705a6417453c8fc3106a3eba82eca7913ce159c7e1505b94f20b4c36f89e720b3159c57450578ec233ec61390531051412e0368a8284072bbc1018ac4a07f40ac4f38f8d8aea235a713c3a7062639ea101c2030aed240e42f8b8c8aef3f6c57d4203954e2bf4101800715f60b4c2bb89030cb619845b78b770dbe06dc2e18c970b6a215439a845906060d0450f8deb16e233b43d28b74920715dc4818735192e2e44535873d0eaa389c5a04c978b862142481c57715e21e944818a79110e1f6c64b85c11c4e3f6475c8b989c4f2ea47138b9a992f32fc44387db0fc2222c1d683af036e1b7c3c88c9712e225ac5fd89990dfe1ebc3d88795084a2be42e185930c1a2bb42ff80eb17d9325e64b88870f920b4c175806115f2170c75785970c961924228841d1f1a16d40ae86990a463b2c676882f058e2c92481c57715e2240c64bc303192e2be2481c1b70dbe0b4c1a085c315f115de16985790b3a0c342bb866116de1b7c0db87531082295c50a8ce113ce1bfc17382eb00961ebc3d8840f06c2240c47845778aee40fc39a87530e8e41645c5503f8b820c34169884114ae295462c88871bea1f6c81f86df036e0d0281fcb8f1716389e3b590588aef15dc3a9875d167115de18682d30af216744208a5714aa28546708c591116221c1d783ad0fc2389c5b78b350dbe06dc47b893f0dfe0bac02584290aed389e186884114ae33844f28af1061a0b4c0db82e70f2a0d5419e88810c1a17fa601c01302e6030a1a0ca1519c21bfc71382ea84072bbc1a08203040f198457642038682196c101800717622b0c5d98b7b15c2217c186865f0cc62e9c1038e91173e1d1c42087cf94ae068452e420785a62b0c1868b450eba210c52b8a5d19c229046ae81a1173e40ac1038bad0ec2300a103cac3168a1d7437885790b3a150410387cf11fa23744ce89ad08de124c3d48438a0571bac2b989e6855b05d435642078eba0b4c186881b055a0aa43d488fd133a23c479b8361040e0b9a0d0ca2305a61b944f385750ae6403438d87df1202235c12081ad034140360f181e117b10d061a08afc9ffb0d5c1744f238b8a164a601d0570e0a2cbc0d58dca8683080c0038341170e2ad45c28ad310be0c345c08c0316fe1d1c3ed8e7d9cfa2102601cc031e4629ec66788411e971d745e38b369e47222c4438df5074e1f245c18b2119f6415a601c7350ec221047a58b828683080c0038afb158a300c791834114f629e453f8a21199e25f45028ffd157e2ddc1698ff911b22f1c5a085730aea1b943ed82d30e92378c38c81e303c2118c46b8fcf119e24041d7834706c20d7c478900b8c223f927fec83f0e8e1d145e38aac86831c3c445888706820e9c3e487db105220ac8258fec9e47300c7918a7b199e1cd47f9c83f15f13f9629d86a49e471cd4387888b110e344c1a083a1075e0eb41d387c90fb61ddc57c900b107e295c52e8a5f19c232cc6ae8925140a3fb47fe830d0e6a0b4c7918fcd0c1a192443e86a7058e058c2024f238de215e42e2885f1fd22dcc009890111fa2f5c4d0903f0a6614ec4178fe5054a1a9c10b816f1fe5300e6018f23074e222c53d896f199e35bc1ab8abf060a40aa7c9cdcb04120f42791cc031e4629ec53f8ccf140a40347c990599d22310467d852f02ba1a627c9cf9316822cac82b8ba90a821a9430690430e05415e613870320a611344198c7920a30b1c3248880a01b2e6c8008ab89e47300c4438af90f92414467d872b08b212048298829201a404480587570a8220fc52e8d5d1e4541562128702a0a736ac2ad5051910e1f245928341105220ac825c2c70c9236ac8244c038e6a300c1d38357111629ec5408ccf11ce412c3b0883f209f2afc8108ba8a09b0ac41e8504b97362ae418688409807300c7ed504998f222027e6cfcd0b29300e601873515e61d843b2900d14f629fc6678a05107e2d045958ba90a821a9430690478b26410e440844d18f140363c88eca980716742e285c10e6a15e460190430ec240345bb8b751e9620fa806d047157e403455e50478de215e48238a7b14fe26cc6678a05107e2a7c5a08ba900261504352903f0c2a18444d287ab0051411e16986f10af2222c4438af91bea0ebc1d687e1061a20fc59f8a9d17ae23f452b8a5d14be004c4cf8ce11aba2494502903f0a763f94353816f17d641161af81b305cd3f9648686150d462fac06181b31fc9410e39a86f117362dc455c8a990f1e2cec186883f1e02004c52e8a5514be1f243f187e11966357462c8a0511160ebc5eb8039133e253481f8533105e0a94820c217042a064c0f4503f8d4a184479b4c038e6a1bc42bc900f0ec2404442f8ba316e62aec59e9013153620fc7808e21002629743eb86111aba126424d8f37081611bc4d3899c8407001c1018afa93f30ac44fc42038b8621443bd87630eea1cd442a82030cb616d422c903d17122b0c5d68b9f168a217c2a08ba70dca1f2c38c8a25183626dc51e8c0310360cac1588b2ea07b2bb481dc66115dd080e1018ac49f9f15d42b980ed17b1237e543832b15c9080e16985c310aa0c0c428877b0ec61dd439a903b17122b0c5d68b9f168a15047e7860d0d4a217c5008a03174e288452086e50f961c6c40d81fd0406)) (q (ReplayFast.packedGroup 6 0x290c0d5870516f9440e47c8963048544061698a6d14ce25bc4cd897b068e0d140cf879f0486008c0d980f300ce0bb287fc2d306c643f46638a7b14f225bc534897d20fe411472283470c5643d449488f0a1fb0b4c1b188f711fa24bc87e8e450c5618b44788c43a08a097c621896aa1fb0b4c5368a6712de25ec87a8346a1f72ad41698363170a0c347b38a5714aa25f462c834511121e5c4358b80a1f3188c7228a6718b2222c335866d11120d8c169897b068a0a1c1a38a6d12de27542f98bf311ee2f5c49780f300de0bb42c18195217943de03782eca1eb0b4c83f82e900ce03ca879c06f21b70bb42c181ad21792fce2b58bf29f83001c86d8fc115dd43c6511893c998719e466150ef8a321692876c8fd21d71efc47850e98cf234f46894fc1954e3b6c86a830b0c4639141b18a8714ce31645388a05213629b469d896f13aa0b4c7e081b705da019c871866721cf15947dd85a69f83438c33385650d4a16947e0893ea1cb2a1c76d90e39d7a2baa86dcaa7075a0ebc2f990db170a4386186884321bf0c34169836314ae29545348ce112fa391482b8ea720fe0ba427c81ad00ce15ec47888f511ae24fc494895b0dd603cc86ec2430695436e86a90d9861a2be286bc6a7110e1a940b185110806101c47e827312660e7c0848174a1ab188c7228a71140a299c62c8a6d12de27541d683af05a60d8c753907f208a0ba40d680670856426e335909a885723f42158bd6a1a71b7c56c50d195b21f3456d50cf80d60312866c76b19f510ae478842b11a5432e4de8bd691ab432449f86ff05b22352864c6e30dc2234a863c667210543163ed8b80a18737c427a8584a1832e0c3e68b80a17f419c6e090bd8ad215ac46950bb809a0272855c973124a31dc4b88d5d17f601b400984312156364c351849aa173069c1274fbb875e3eea842c357210942de2f2908aa16b15945b550b393b237c2858c5cf08f616e2857c4310b0942b64778016a15710c43aa8581106a3062854c28105160842853c28717d9429620889e6a14715ac0338c7c885715a42158580a143333c4bf509f92ea298484ec84315f1426e67286a4a133122c355509796c63af454d50958b9a3f62849cc591ed542463e88b24983f03cc60f8242a11f2c8c82d87750fa22ca2846cb270f9a2ca2845c77b10a142262f28fd892c324b449789610486235c843c5690dd6266a842c06d1ebe33ac17450838aca169a840c35702d60f4a83fc2d306c201bc174507d82a6101283dc2e9021a0d1a83cc01304291e8627687a0a0ef24ac4ae82430696011c07950758026126a839cdf50fb62eac5ce90718ec21c12837c1750d51308e0db875318463a9a003c00720db218457d501b9502239c53c897d14f625bc16983a706ae406a835c10d20d30a1c6625015808e4052801c203068d001e0038ac49f9719dc33a902b0dda234c7e58bd69fd3159c4218a5714aa319c4f28c590b0217f42fd888b110e03b4274851520053f2e1d68fa38fc622225e6c6171f55083e3f7872a800f001c577420393062a02003c00715f907f62128bcc800f0b4c1018007154e07f41868fa30cc219b43358b4916f23f2c5b7884314ae297452a8a5f18ce33845148cb318b228147f48bd7120223f44998965041e279c82b90671b8216042c1841100de019c5f588d709de065c3568dcb02e9419e312862117d5415e186904585a64112107c8ef16920c3416988350ad215ac46b81ad1b960bac753806f00da15ec1af817517d61ab4299853b09ce14fc59a801716ea0adc3bb820f10be20a40cc8b730f921e827d1caa7061a2ba44218a5514be316450288871f463f2c5b78b790f92217c5b98df50fb62dd482b8b709f970c344218a5719c2285441e82d3036e1d4c7e5906585d615f641a857d0dfd3e8e44583a7075a0ebc6378f9a83fb2bec0fe82071f45418e2088436a0c3174442888550ec61dd41958b7116ea3ffe3e88edc9fd30eb444487e31ffd37560d681b31ba93e8e5768af9110e222c1d383ad075e0b4c57485670c1e31bc82f85d11f46217c50089ff1536266c4f2879d0bf531be307856705a60c2c0368dc113a2276c4cc89750bfa0cf4174461180da31bc6e041fd94f2279453d82d303fa2d545bb85670c1e19844cd85fb0f323fe20feca7b05a607f4330866d0cd62d243088b6f20c23fa47ff506192de24844ea82d310a2214c2e885cd06062a4c59a806d05d60ba46c981ad03660d843508dc10b123ebc21788f09fd329ec5108a790e6a1d8c3bd8b71166a1b946f58de313ce117c2b5900c8c230b4c30841fd83fa2bb27d7c5690ad6233a308c6110dbe3ffa75ec5d11d7918460db8a7b142e29e44f386110b9a2cd43aa8c188c2325bc50b885110aa1cd418186ff0afa0baa0feca7b13aa3ebc0fe86111f86159c3078dc120be17447f4505f91be21527cfc32b150d184654088e714f227944be8a7b12de0b4c1d38357060a3d7c1a38ea705d20d141e880eb01de06b40d982a70486258c4af891311f201cc30885670bf6266c20c88d683fb07f453d89d514f20b4c8158a7f140a279457485670c1e266c2fe8dc10d4e1bb407580ef1f3d416e5918763164907f654088e714f227944be8a7b144225bc16983a706ae0c147af834507a23a9c10482b103fa378c82d85d1151e159c307823aa0b7214457887630eea) (ReplayFast.packedGroup 6 0x139e330909b0d4a2f5c5f588d309ce15cc2fd5119825a039a63fcb771b8a31fc7a99118a2830b4c1b1914122862d243118e4514ce25ec62c83451112222c66382870cda43f28a1c6130cc239146a4888aa2834354574513fa1aa2d245aa81418c2644f2026c141009a03ca89ecdc51c89005e00b8afca277051c09e80c2a2731b7439e86fea26f050c8865105808e012c1a589e7050a425a00bc01715dd350616983631a822e146218a6d14ce25bc4bd8c5905d20d1c444888b198e04340239105028a3312621c2d306c6391427c8c431f82044408d834705d244ce4b7897e9a830b4c1b189ef1a82299c4bd8c59068e05144454d4185a60d8c72284f918863d4c7e0897f02220d1a67ac2d31c8a13e46a08fc1022e046c7978cf501893f0631788db13e535060d9904504c6350410b49ef9b8a0d8c61182d31c8a3d4c4bf8909023631fc174490989f20b4c1b1862f13de27d44f989290052411412f87b512d625d41a58a6101e62104000800300aa1d1c484893e802f3f04003801722662a9a853c2d314ae2954670897d18b23a9c1a2888904ce429a899c2d306c62ba48998303061a0c2c89a888b14f629e44b78d3b12fa0d1c1a28a690be60b4c1b18e451e6a189c12f8af910aa44b6896909ca26b199c57c909d10a944ce83d9130a25f44bc83dc2d306c641ea898c5f305a60d8c8988a6d14ce25bc4bd8c5905d20d1c44580470cda03cc496890f225201ca898c5f3225f0b4c1b18e450c4e310c893888b14f629e453f892112de25f45028ea705d20d1c1a28beb11e2236c0d68047221a27244ad8911006600d40a0813900e6090c3d386ab0186004c2a2512d91e2236c47a89291222444403980f305da05040d685ab0b4e105446b507b9e6a29b4533896f12f641ea895cf3517a63cba894c66b0cda0b4c1b1912714da299c4b7897b18b20ba41a383451112018c83451278cd619b416983631c8a189c6218beb11f22f5c5199127111229ec53c896f12fa44341a3512785a60d8c3f182870fb20d143e3897f12de290a621c2d318853f9e7f38072a24b2d54186912390864486169836314ae29545348ce112fa31647228f35068e222c313866d2219005e00b8aa6a23f29c450286a69fcb189c7f25107923224d45eb8175220d289e2d585a500a2026a38bc3a7075a0ebc1698363144e210c52b8a5514be29a4670897d18b224947228f351d4e0ba4313826700c61c5c5f588db11e223e44438bd7125e256c5198f430fae03cc3e3834b0362090a513c3631086295c52a8a5f14d2338462c8a051c8a3cd4753862704ce442200bcfc1000e005c5138ae906163b6c7f58a86a23b0bb403980450ae2169a884cbeb092a2f5a883c6ab0cca14342b8809b0b5543961638832a1771f6c5cd4a27800e3f0486c80168ebf06cc17647118a6a1aaa00bc45b0be61c4400b836305a625bc1748f2f1d4e06b4521904512a620f41d683af2176299c538897b18b2281484f88870ebe4434478834b12b6447447e475f910e0e9c1d683af05a60d8c313909b0d4e1a9401c8bd701763e1429d894d12d2289c3af9076a13f0eb41d782d306c619ac84f50bb86c60b4c4b782e900c63cbc0308a43208a3a9c1d683af1c8a189c88688f111f2445447e8a330cd642ec1a589831502221c7a187d70f8d42ee4b78f2f0c4e23c44ad860d035a425c4cd856f19cf2ba47578aea802f25bc1b182d305d220f42f98ce714e2281400b862902261a9c33390e4a13b170c2ee8a90802f339c5388a0514ce31644bd896f208a0e9c1d683af002e1256335909b19ca189c7db86aa802f0d8c4b78ea7035a290c16982e9208a254c47b803912022f5c4888939129a25a451388ef17d641dc03981750c4e012c356899b1f0a14ec37282b7002e1252673c36312de3a9c0d682d305d241141d383ad075e391479a8627221a23c45f588db12b624d4488817500e6012c47e899b0cd6425c1a58981130628145408ce6a12f1e6c12147118be625fc5368a7b213a25cc49287111c8a189c1b18f350be61c5c44383ad075e3d0c79ec86b15e91c5e1d683af05a619ac33386a111ee2f5c497891b17d6097c1a580f321763cf2388c5f3213a25c4659896b14da39143138f3514f625fc1d383ad075e442484b9107110e391431383631e6a0eb41d782d317d63d0c0d9825f0f86098c1a580f300aa0004001893f0dde1c4438b8210a12f0e9c1d683af0cd6199c5eb8beb0f6a21ac84b8b26a13b29b488c445b88b629b4667909ca23b1f84121509f97ae2fac3d990768ebf1f6c15b84958ebe07a410a445b9c8a3cd43068627213e25bc4d98d3b199e0b4c82288db12220d8c174806117d6290c1d683af10862d545c88bd70cd616542cc842508962d0429a911d00c6004c88a845b092944765aa8073153e012c02285c50b4e2d9a88dc973124a030284fc5f3213e446653d897f1c8a189c79a83ad075e0b4c1b18ea7208a44340d68beb11f20d2c5eb89630cd6090c7a18886a22f112c2c951159d4e4114889c1ad17bd44462b8804d0b4d443e2228592a21b0b4c82282e911b6011c49780f2a20f29ec5008935220e2f5a885cc7f20ad442653d8a01125e24a447b89330cd6441e67281750d553f067e08afca1f304f43534fc1800e3f0487c8aeea20b0b4c1b187d90fce0a1c5c18b7f068a1da44bf896f1d4e)))) (q (q (ReplayFast.packedGroup 6 0xb4c45a88b112c208ec60f83a706ae0c1415883d11322263c4c6896f12fa31641748ea7208a0d1c4458889198e04340d681450cc21f64637c7cd20ee2f5a60fc2d316362c7c33085670c1e307c53d8a79133627942fd87991fd9307e307866105a6222c4438df5075e0eb463787d71f362f5a11dc2d316a62dd45948f670cc2159c30783a706ae29e44be89e5068a08ec80849618be6307c53d8a79150225f4473896121f62b92507c5e5141d420620b846c92c325bc1698b5316520e9c1ab830521020f441748ea7068e0d1482282a7008e06b44b090f4983f17cc1698af71ed219b457283a706ae0c14158888907a21f643e68991131e25bc4be904505d23a9c1a38345008e04340d68c1ea14f1504355918f02e911be83a8499084e11ba80dc5cd17b5081e836820715f531fe1858dcd208a2faa103c5790282001c45a88b118fe081c53d8a79150225bc473901b214e43ee1d3902186ae4082853c8b515c9406e4be82d316ea2ca41d38357060a0f4c1e882e91d4e0d1c1a2904502e20a9c02381ad00e6242c4ad88cf2056090a103d01b074e081c445501b800e050445a8339163e3e563308f6a9ecf2dd46f68b289e970e9c4454c7f800e050445a8c7f1502239c8c98ae49a8305a45f64c7f861622c445a8edb05a6222c4448cc70cc219b458f8b7506ae464c8bd87d9132223dc4b7892f1b9a0ba403180f293df406c572475f85a60d7c3af47178bb2445a22dc5c31d5e164c8c0808b083a182c016886b0a4e13720a0caf91f2a050455a830d0e2e17cc22d8b4b1ece43ec1d783ad21bd1c5e7a5912088b715e418685f31a820ebc4f741419f22311c7ca845b0e2e050455947178be61c5c4458cc70cda210c83d836314ae29a47228627214d116e7ca912318fe116c8a19124a247188c89e50d59942391222dd13f21aa116a63fcf9522d619848988c7f224544c62bc845b20f615e422d9130a2d715e4445845b028231fa312c62500de37c27cad16b1f2a2be28cbcbeb11e22f5c46787d7098e14728cac7a517453ed635386a5027605d429f8fb4a3270e9c8c8c3571ebd3e4e1ab8f92989f164c88b8425189e2e4280dc3052035463e2a08e19022e1aaa8c6c30d1ea545ae8b58aeea31725d43ae8a61108146262fe84eb0c0545ae57c916b15f5461e009849682b3056402f507380c20bac0d581b720e62e4a8b5d16b154d41be7c2906ea30b05d48c1c8f7127113c635584f10d4d45fe3ae8013229545ce04b88d30ade279c8b8c4170b4945ae8b8888b000e45fc8b9830d0eb2210452b8a5f19c2281482b916aa2ff001c8bf830d11a2295c6708dcd14be2814885888711161f5c1d683af1f0a453c8b186a4a303048c02d808aa2d7221c3eb888b074e0eb41d7916aa2ff45cc445517d91160e9c1d683af05a60d847968f9d05d145ae8b588f71e5a24e48b3517b85a60d5c7af834712fa263a8bccae511722bda8bbc66122eb2184576517395ee22e476d4f2d85a63cb28b8c66120da2bb28b7c76519f541a616982e9068e0d14033814520d145b61d683af18ce453c7dd842b120223dc5f58005135627dc33e85650b52279c2c086e9085e11b28b5c88b075a0ebc44387d711ee24e41d382d322ce3e741b082e89f3726f42b38f9b140227fc4ea899b13ca16042fd841109d2133a8b4d16317ad3cb61b08f2ca2cf05d47c286aaa2cb453c8b1c4f917d545865eb915f92ba090a8aec2430699456e0d682ea9b9b0b4c1b08dcca2b30b4c8425157924228028aac1dd14ba288c38f5153861a210c5fe907ea2170c3488542ad9f0a0ab28a8c36504be0d127d0c7d91f41453e1d783ad17ad453629a84610931452e6728519093145161d3879ca2830c5c4214007800e2b1289ac88b075a0ebc43b86a521360d942798beca1af0d141a482db01e5418627d855a8f3b0d7420cc17307a5001e0038afc802f130c2fd4007954e005c00384190f3a2bba4e0ca691c891e768a18aec88332bbc830830b060a0c341818017000e106489a8aed0c2639145388a0514ce31641d683af074221cc19c90d71db510661d683af07420ce44398f271c8a29b45338a71133231645028aed0cc2221c20c90d71635106633089d5075e0b4c2b3899b0bf617f428a879d083203ac2c086a70d4a13bc4e04f278c463c9a830caa720c22bba890cb6d170a45045368a67199e3164420888911161cd43a3875d0f9244847c7514186c60b4c7228843224f295c52a897d18b20d1c2fa888aa2432cdc67d8b7e9e972db41b18b8518462df4890912712ea298442087351e95449e1b18b8518462df45b691211d4e06ac8938a6d199e210439a875d18be2cda893c3631d4e06b40d582d305d241145c28c2316fa2db41d683af1c8a13e430f8beb11f22f5c4b18a330cea449c882911520561f1c3ac87d71cf9449e52b88410e6a1c12882c97d220944865a586191c8a29b46678f66a0c3005c003914520f6450c890884316ee41844b5897518b229cc893888aa0c3450c83d91410af2290c5b79061152644a44458a7914d244ba830d1432296299c62c8cff20c22d6a8a5d1430af244ba8a2d14512ea29cc8a4ce45228f184c5765145874e0eb41d782d306c63a9c82282e9035a2bb430986611c8a299c538899918b228148a28e4514e228145338c591f3b426c35388fd02263e728a2d12b00c6) (q (ReplayFast.packedGroup 6 0x1aac3148d40a33f28047478fe511e13a9669d89d51d4a420a8cec281051608528cdc8fd120225944a590412333098c15b518f842a084c13082b6a3070eb41d788dd200a28ec3da87e89cd339a4444517d8f722faa8bdc31102e60f5a8b8c6e903c21c6a8b5c41f09fa11428b3c7bb17d5447688e8ac4a2bf0e9c20c51598eca2f1a8a5c7b71729452637587c6a28711742d2513788ca124a0fec2eb03fa1622898c425225f159c2c04a278dd6235a48bc917119e1174513512d889644a2895c0610b3144a62e08592a24717142ca51218c7a165288ec00715f944068c18176a12f067c84b50e792de0ba2003c00715dd41ee1698363055a18ac31690050ebe019c87350638bca281a4f7c8f912c60d8c16989eea02b25ac4ba8c5914e6221c72287d71f0b18ac3168f8493031b9c806420b8f6e2df2103ccc7111206b40a2828702832f5c3e6915e800f2a9c103836302820b4c00389810416450c57486231c8a299c4bd8c59068e222c6638889028a29427ceca6718b22224528c2d314ce25ec1a28287068e29b44b7803911ee2f5c4b1892f220215ac85e80f3035a43da273cbd31c89082e1058eda855b0c2c6dc420b917e082c273849515d22bdc16983631c8a29b44b789d50cd6453c86d87bf1c8a0ebc037866b075a23dc49c8a71140a0e9c15646a997a60ba2273c2d3061644ac330836309ce39145368a6712de25ec60e82e9208a2942273c2d3061644ac33586270c463e145a9420b89ce447480a8a71140a299c62c8a6d12de0e9c1d683af04161d7c7ce84958c462ba2105d01514e228145338c59110e0b4c1b18a6d12de25ec4d989d520f61aa424a802500de0bb4106820b035a06dc89090632136453a831c9d5133e42f44cd90630b0d44868a58583217a453a24ac3a7075a0ebc24a906fa30a1a9a354c887074e0eb41d78b531bea1f5c8a788f712ba24e4837913f10261aa283dc62920f5447680a8a71140a299c62c8a6d12de41141b182d312de0ba48be8887074e0eb41d78f9d20f7189c31190050fae2d4a80ac3a7075a0ebc7228f350c4e188c5a987bf200a236c3eb8939110e29fc502916689cf0eb41d7836305a60c2c895901514da299c538896f12f6266462c8a05183a0ba48228887035a01b40318b531bea1f5c8a7900520ee1874273501585a60c2c89583ad06c6391431386230c262d4c3d387bf200a23e43eb8963110e29ec53c896f12fa27be60e913722612606103836305a615e44c089ef0cc219b476d911d224241ec8978a6d14ce25bc4bd82e9202a0d1a890c30515c94476169830b2256198489449ef8af23b6c8a189ef11153a363f284631d1a344a888c44b0b2d441e2b785a49303050410380071302198484e8aeca2071ef463f509d917e4272853c001008e1d7c121509f840a206a84ecaf70f4e3cf27e8c7b7152d3e6e39a88569ecf1ef48024a51835a427a22dcc0d1d5e016422d4981840e3d9c4c08a7914d245224c0ca51110e1f443eb888b075a0ebc6fa8141040e3d9c00389811f3e0f141b18f9b14da299c538896f12f628147e8914f12ba1a9c89f91849fa33e6c5388a05075a0ebc309912111ee2cd449c90a69f37391479a86271f0b1efc8024a51800e050445f8af6930322fc1b182d3061644ac7e8898114f629e44b78d3b14d20ba4722806100c618343138eaf14a244542b791711335260644588871bea1f5c1d683af05a60c2c8958f9b12de41147c289810c2640467228e2d0d493f46169830b22560d8c5ba8613228639141d783ad14da299c538896f1332316450282e9183a411403181ad09cd3d9e0a08007117e0f141039011223a29ec53c8a7d14fe25bc69d8a2114d225f45208a0515ee3e7c1b187b70f7e1e9c72286270c1a3cd42f9857905a63d9c8978347068a44b42ca806105da08340ff8205035a3f443e8871f0e36206c37385390a8223d44d588d7222211aa7e8c60d0b2a018417681ad10ae42747e8881aa13b1f648814f6786c61efc722860d0c4e3cd416983af075a441c84e85951f0a018417482ed041a081440d87d71ecd441e1d683af17d6441a88ec88b075a0ebc44388bf078a2bdc6fa87d7223a42747b38a6d14ce29c44b7897b140a0eb41d78363229e257489186290d4e44fe01182d30226042c1769131869606b41215123a30a1a9c30686270b2a01843af8bea9fa33f445784f679c8a3cd47b3511d878a3e7c45f8af71116221c3eb87d1224634ec4b787c9075a0ebc88e85dd10922a6447b891b0e561164513511da242215c88e86291e6a29c45028e19226144761b182d3229e243488e5131a03e44963db8b38a23b15e489281b72239449642b8af10ec62bca891c8870fae222c1d683af140229b479a8813230a1aaa890ca1115e540462f98141000e22fc2bc820706c60b4c185912b202229ec53c896f14d225f460e82e9208a391489781ad00c2018c3068627075e0eb4757910d11e20d2c4ad90970486279c3d38b650ade4452808c141040e001c45f85f3202143d62e190eb8ec6215a808c88711162bdc6fa87d7130225bc7cd4981861630740d6904506c60b4c17483ad075e44ac8a78f8518fe41dc313900913013e6e1d683af05a60c2c8958a6d1c8a3d9e47e862721d508ee1839158840f2a9c0a08007040e08ec57d4c1f8656283a4b0c5650b4911be009846e8477) (ReplayFast.packedGroup 6 0x2bd2713c8871bea1f445cb4d559182177c845419d833a2a9a5f1c6890c631a14020419d833a18c47fc82d31c4d081e10391ba8c6306746aa8af715f644745f1863115f124f65fd893ca2cb2f5c3d48c7e8c6345948e4863122fb1e945784631861a1d645238a5d2392295462c91bf1aba295c6708c67239618c48be8889075e2ba482b830d0d3e41fc8e08ce50a2e124c2188af0a2fb0c345238a5719c2472c52a8c59237e415c633869f0a36411c33b91c7061a291c52b8ce120ae2d346118bd706c245f28e6c06d1b2518c61698ce1142a2ce43188b30a3970c341698643120606dc175806110be16542df8b62a3930c345238a5518b246fc52b8ce120ae319c8e287cd11120ebc8e48ae722ea19d41868a4714aa31648df8a5719c2415c633869f238e2ba28e4c64305a621847498b5b0f5219d480283611b9a0ba454880610bae16528e2d1c50d3e217c8238b3d16a219d433b91c7a0fe47028e2c85f1d262d8a8dfc3ad232b1f644444e938b7e3a4a8b2c861061a291c52a8c590ce2196c82387cd111219e452b8ce120ae297c4928a5d1aba1d641e2869f166a1ea4802853d22a62a4c5a481870bae190c36a504790be21845b94be397c62be2807c9b712e53f5e09486da9d27190c8234da794aa31647654be3861a291c52a8c5910be3b2a0cec2d3223a3f5c32d8e93033a2ebc5f18da71722217c8ca4da796ce171c8db885f10c22d545d18b770b6a159c22c8da708f62e6c372893d144637aa5f1c67110c22dda470c6df127d067657d830d148e295c67082d3142a1d6488e819d17c623845788631836e1ee4175857d0c62279a4c0c38f0455238688e865b05a61d641868a4714ae297452a8c5919c2415c5f1907f144623842b391650b8e279c33b867514be217c2db85b50126116423d8477100e015c7e5900f0fa2260438f40578ace0b4c03380ef00ad45964f3867513ca217c5b187cd1f9622240779165200a131430048e1a37e171c42f886116e61f342da845908f623845b851bf90c22d6a5f1c30d148e297452b8ce10eb20b4c5f181b705d601848de885f1df546f62e9916d8c8616525f1cbe305a6338432d8b4d16be3a448de8903171619d433b81a097c7196c8df86750cee46dc5a3885f0b8e2d442da847b03422d3a0cec30d05a6291c52b8ce109121a7c33891c50aca279c0ce81b70f7218c637086e317c506761868a4714ae0b4c2b289e719c241fc3388c670c620c345238a5719c2415c52a8c591a6e45b40ce89a38f9a22220cec6710cf219ec1868a4714ae338482b8a5518b234dc52e8cb312fa319c3ac916d11121f640ce46318aca01b46e18585082213d421b8631134627ca8e2c30d148e295c67082d3237e46e48dec5d30c8621848de8b6ea37f46dc8dcc861169146de2e991b69d27196c5d48bab061a46fc5b285c71d26295c420874717b62e62749c2d3142a3a4c8dc8b52a387085c109827d056d46e62e3885f174221842da8b7508f6159c5248b989d27190c8dc91291d222e3c2128e93173146fe338886116e93f5e57b8afb223a3f5c57c51b58052272a87bc2d306c243da5f1c2d3208a41fc1758be311e13f5e24482d3061a1d645238a5714aa28546708d3718b2222c4438df50f921f443eb91bf15d23f5c8078af1036e0bac2be806711aa453a807d1b522de403a7ebc88b075e15944f385a5082e3f5a8dfc2d30ba6190c8079159120646f60db82eb235f01842ca50ad94ae40026aac2d3223a35548d78ff91c4f389c8df90ad16560e9c8de50ad948e29844738edb2159470647b8bd713ee19f42b38beb085e185c2c04141828a05028dfcff905a62ea45948b3f074e0d5c3ae884114ae2954670897d18b241146e582e9068e0d146638889035a0514023810d050e00e447b8bd711a6258c4978243205603ca713cff90672389c8278b2b148e46c68498a54a09f0e9c8dd902d1115389e5d48b29167e1d747134e9d99ca145c24c453d9b9a004c822867b0cf2413c44487d911ee2f5c49c8c7f02f214f474e80c2a09f401429e84f720e9355688e91b1235e231c6aa8ff9861a0c145954d559aaa3b6c82787cd1ff2298447390ada3762b92827c88914f62a0466788e7148e413a7fcca471ff1067648090ad033946f68278357040f26444c7898d12de25f462c90451d4e0d1c1038344a3770d5c82651b98b8e46de3219116a36b217c5b1515d963e3e4e5068b6e9aab0b4c34f8ba916520c341d383571aaa3e4c4208a5714aa2984670897d18b2239c1748347068a331c44483d30226051414391009f272ea459483a71f2535565d4830d16520d5c6118b8f05a645744208a5719c20ba4156806116a6174c6aa515d97523e4e8008ba9061a295c5308ce111ce3e4a861c199048506765eb895d1256415c18682d30aca41fc834893f17d6430c16982e500ce084c079819d22b945b6338867919c2319c169907f22ca2fcc8b651b38b8e2f6a8d8d1b1111629ec540896f199e239c8d988bb209e0c34420830d0eb23e4a827cb2b06ae413a7c9cba91f262ca28d8c3a7236229ec66791b311762cac7cb8a47165146ce5d78bab061a291a8d8c3a7235e2cb45948df51fd946be45d8afaa35b1c6441a85a4a3571da442b51a986224512734c7d9055239a28d3c7bf234646963de88f0a34718a48d0c36710ed35062a08e191fca))) (q (q (ReplayFast.packedGroup 6 0x186446b80730ae6131c4cd84170dce14740f488171032085405885a919cd08f61b18e450f7e1e9c0cc87bd075a41ec80a87d713de080c4434199875a0ebc1698f2d022225c44b58cb312f631641a588870fae20544089161035a0664108409b833a4474523809a809b3e742b2836305a639143df862d0c561edc3d388db11ea2fac4978bd7237e29ec53c8d3b133625f41a28347047a03cc02680030b52119448250f380de40125e9cbd30ebd437633b867506c60b4c72287bf0bea187430f834717d6260c5eb8a81237d400e1b182d321fe443480191be94b70d8c169897b18b20d1c8df8cc7028a43f2523ca5b148e2be284fd00521ee083484f4f67a29e0b4c8799004804b24ac169802509de161c033907701e6067c1a54e698f4e2e8a523c36305a60c345238a5714aa29a4670897d18b239143df82e7237e3cb43de87a7035a39a41a39127028a4432734cf2d05a60d8c47889ef12b617d486e4a5b86c60b4c34f8ba9061a308c800910b14ae29545348ce112fa31647228f2d09f223e451987c7098616b61a287971111130e52b8a691c8a0d8c27c8ce1061a3cb44be8c23075e0eb4802867521be242204dc19d06c60b4c88e869f1cd22bdc2d684c3111629ec53c895312de34ec6678a6912fa39143df8345068e1ef43d3811117d623c448c892914b60c2c54f85cb0bae2d9c5aa809b1d27013484144c38b5a130c1858a9f0bc2172c2eb8b4116ce2d544f0c5650dde29ec53c8d3b14d21694230875e8ddf40542b288871bea1f443eb86ef0ebe019c5368fbb13c1130e2d68e930986174c2df85d716822d9c54f875b00263d9c3eb853708c2221c63284989ecf3d9c8a744c386c60b4c5aa84c3055a2d9c2e58a9e9ecf175c7b345ad861a291c7498a5518b2222c2d68886a1b30eb41d7830d221640048a990df0c323fa2734c19d06c60b4c88e869f15ee45744458a7b14f2254c4b78ccf14d225f472287bf068a0d1c3de87a721b2296e08882d306c630741748a47035606b452d8beb11e2236c4e4895b12221c141218735006600dc1548e69050644342a182150c32004c6c9515da1b20eb41b182d31d260ba4822806122ba29ec53c8ccf14d225f45238e450c1a3cb43de87a713de18642ca8b54a2bb3a4c44385ad15f13d9e8818a9e8b5b1f5c8228a4714ae29a47228f2d1ecd026e69d856d01da03bc4cd809b033e16b420b88ce8ebf3e1472246efa29e0d8c169875f05da06b40db907b1c8a29b44ea899b0b0e1044377507b8c5a18ac8024fff8c3a187c80244c39ffe15b42618a7b14f2333c5348a471c8a18645aa44c3910e1f5c60e81ad208a0b4c1b182e90f6e453c83d8a4716aa41fc0338619200a234c72284c314ce26642fd507b910e1f5c8a7895d0fa237d41d683af05a60d8c1748a5714ba29a44f38e450dde105c796861d102644148cb4fff875a41147ff8a7b14f2333c534897d148e39145aa862d0c561e9c4f74fff910e1f5c6fa83ad075e30740d6904505a60d8c174914f1ffe277c52b8a4716aa41fc83d90771c8a260c5394fff85a60d8c1748a6912fa391479690769d2725ac4ba8c5914e6298444588871bea39143df8a470fae2e8c3de90050c3e21ac5bb4d9381de03ac0394d458ada0c343ae884114ae29545348d3718b239142d28887023618742328461230506760ce8aa6990331dc4e24c6f830e1b52103c3071b7106760ce82d3223a364c7498c6f17562cb41d38357060a081a637c2d315ee32042f185d50b9221846378b1d168e2a441ab83051f9a33ac1564c8195ee22cc4309165190233844c78fcd1a8a2c8c3d28fec9f9b0e9c8dd4d45916630f44309165190225ac62c8fff164932064598d4519022b945068af0990319dc33a904511660b4c61e8fcd1902159c57283a706ae46ec7538991131e26340d6899b12fa31641a291bf11121e7c8b04c8196362d3c1d391bb0fa232044c64fcd85a622cc7e64d45963e45741d391bb187a26346a28b7098df0b4c33d86790ce22c7c1d38357060a46ec4c8898f131a25bc4be8c591d4e0ba48228347237e22240d6810d18dd3a4e7498afa90b323040c3832b0daa1b6442c8503094e14842ae51d59d5e165c32091d38942474620e8450a39f2f5c8a78e68a38f18cc2ca4e939d262bda88dc7a516c542be5a88b3d0aca01b48574e939d26172488d8aea9d273a4c8454907920e19f2749c8c11d26459618188549d273a4c53c8a7d2236217c6aa8af515ce2bac8ba875b193a19d433b876303422bca88dc67122e93a4e42f8d550cb623048df91750cea19dc3388af515ce2bac74985b710aa2ba40498f9f002601b488d91649b27364c8e351cb80261594036830b05a62754490896f1336161406082eb1b9a41142178411012e444a8e3d1c715ed472636a86db0a4615728e3cae5209f0c148274fcd8c863f326c9c19d223a2bdc6c98afa98e310c46384d939b26422a6d8cb8d153636c45a851c1a2fa2bd281fcc6d0b09364e42f8ecb10c229ec5108a7d14f2217c8e08d9312fa0b4c57a87cd0f562bcc3a188d90dca378c8b88ae715da3a3481f81e30f52068447a8fcf075e0d841a34d938ec6327457588c10ec6214c18188510baa178c42f91c1078a1a7c57a8ae70f5225bc69d8921150e2ba40368dcd18fe420c6c98935013205e28e0cd5521172bc47fcc85f0f4a) (ReplayFast.packedGroup 6 0x1f1212ec017154d081603688d1033f2ff4174419d832a097412141418fae1184729409b8e962ada026c74b107d00de0cb81ba806b1d5c41f40258aca169c7008842802f067488e869f0136005c57b8025006a178c2ea85c90bbe0b4c1b1803706162a3c5488a8d0a3a19ec338804c806f0b4c1b180370a3a05045368a6712de25ec62c82ad068e222454881450ce229420a0c36305a639142d686190c5618b44b582ad152219ec8014037840a05042d040358f6e00d41818305061600dc1b182d3050629b4533897b18b20d141a391bf1112331c0a287cd14a22f5c2b3895d1336067c3df8242850700d41828303061600dc1b182d30d3e39143df90dd0c5618b43d388db00522fac478892f139610ac33d86790aca2f5c3ec82a9237e29ec53c8a7d1442266c4be8a41068a0d1c40b828301e6000c498874310361c7c23285428857131c57240378d3e050453c88890f6e2a1c01b8ae882830d8c1698a6912fa39143df90dd068e1ef40888fc0806f122c8478856806b10ac1b182d3006a050421585ad131a25ac7e680368b5b391430c8a5a806f10ac722862d0f6e18ac1b1861905a60ab460e81ab2006051433d834713062a0444484c71646423c3824035806a00dc33a90fe8b43263c7e6453da0523072215c36305a61a7c215853d028329b4533896f12f6316460e9045068a0d1c8df8889035a050229ed0dd188510ae33a8cc71a92310a012caf7002e0d8c169869f004a178c2ea85c90bbe10ac1858a8f0a3a1d7c8a78a6d13aa25bc7c287bf21b61ef4879442b85a60d8c1d382050a3a2f4c1d683af06c60b4c83f8c1d05d241140d6806720f61d7c683842a8a3b19e428b850f1b362a443ad8013055a403c24c4205951e2d1c59886710eb6004c67a8a6d14ce24844b789b318b214f2012c01715ee08141b1851d14da25bc533897b14e216b418583ad150e1ef43df87a70b42009433a914f200a2574037913f01d6047a012c69f0b5a14745368a6f1482299c4bd87bf0f7a25bc18588850dde19e4012909e8ddf131c76d45a18cb61682012c3af075a23744fd890105a60d8c4b78f85229e275433e856513361bbc27780250b0e421c376806711ad1bbe1b18f850f7e3d9a012c027004916b61d6851d14da299c4b7897b20fe41143de87a7200a19d44f7451d9c8a18643d3823d9e7a2bb2102caf7002e08f41858303110a196c1b182d3150e2ba47cd85ad14da29bc533896f1482316428e867115da471c319806105da081440d85331db6230436845ad8cb639142d0c60d1db62304637423d802e221457b836305a61edc574823d14da299c4b78c5905d201848e38aed0cea19c48a791030a3b3b74263ca871182438a11ec3a715d20eb432d836305a61a7c72287bf0c1a1ef43d3820d02123cb408d8117022225ac4b9897b124a0d2c11e8679229e25741218191033e24fc2d085950b2602fc543807b09162c8c222800e891723047f5423d95d63abc60685b500b2022c42c8eda841b3f0433a9004833325fc53d85ac802f0d8c16980170bc617542e485df041a06644458a7b14f225bc69d8a6912fa39143df8345068e1ef43d3811111b624bc11e830b151e2a4430c8e92847b0b4c1b1811111f2258c47a8c1d05d206b402382430066443446b86190bee2d1c8a18b30833306641858a8f15222784546419985a60d8c0cc8a6d14ce25bc62c8ae9055a1bbc548419986c61e9c3de87bf1c8a1edc0cc848b1c8a186411e448b951e2cc447a90050eb6004c4d087d70a6e221c6328f36841b0d8c1698a9d16a62d9459f830b055a01b42b291cb002625c44b58973127e29ec6598d3718ee222c44385a50b0a0ebc1d683a70e2a1464246919a802f0d8c169869f15ee413c00b888b14f629e453e89d512de2884534897d148239143df8345068e1ef43db87a70222236c47c8beb11e2083449789631392131c30c851d102e090c7d780330fb20a0c4cd80f30006019c49887430e3e473c2a1848b0b09205e4b781ad033e0bb42bd899a8a3b00d401b90a701e5131e827811111e22884169869f098e3f043a187d122e21472106c96f05a60d8c1748c1d035a06ac08889530d3e236c47c8beb1222258c4e48243006600dc3ec82a90506443430c8d93041a1cd440d82150026150a106c70510a22304591401795ee08345338c59110e1f4400b904f0f6e131a106c01706060eb4827836305a639143df87bd0f6e1e9c106861f1ffe23e447887d712c6221c7cd84c714f629e4510897d22e2090c1a5851d81de17dc46786e7133508361b187b70f4e1ef43df8e45002e0eb41d7820d0c5a41ec80a88db11f224bc4b187d7110e29f45208a7912fa29ec5108303209e0b4c7cd84c722e2090c1a580f300ce0bb40ff82050e3e143440d420da09e0c0c169869f1f82046c0888f9b098e1f444438a7b14f225bc510897d05da45c41a5820d22c1131e1858303098e417a106c20503fe0834181904f0fae221c53d8a7d1442290440d850d0e3e4594263c8571182416a00bc3ad075e0d8c16984c714da299c4b7897b1332316460e82e9208a221c6fa81ad0fae2f5c4ae8243069604340238beb20ee234c30e8fcf002d131e1b187a70f7a391430687bf075a0b4c0cc900511b623d447c87d71222252c4b1888714f629e453e895312de34ec4be8c1d05d227bc0d68061220a)) (q (ReplayFast.packedGroup 6 0x30642b3893c8c6f22f43ba885307da36b22bec1a10afa0e9c3e28edb117a31e42ab86db07de21520d0c3a705a606841a185e30b92177c31b8a8b163a2c64185806d0aca1e8459181b718e11e8645e877511021afc11588330e2b09c43824637874222f438a4343917a33b41698af310c2217c5768af50ace1b943ed88d9127e266c33a896b13d628ac8a79165208a41fc5f58617098a1e841a186008afb175457441a1917a349457440bf84ba447405f857d15f6068457c41fd889a39320d0c8b706aa0e9c1d782d3061a40048858c2314ae29546708d3705ce0ba40d681a122a601b403381fd16462a5c1c78c790bc2172c0c3822b09ca155c59c8b5f0dae23c432d891683fb0c3416983552002295c67082e90342019c03682e70356295469b83a720e207f45928a8b0bc2172c58c8b1d0aca11948748fbb0b5107f618682d306aa400452b8ce122a60b9c52a81ab20e20d5442f8c7909ca0b4c17480671baa445449f86eb0dce2e5a0d0c355061a0b4c8008a5719c20b9c0d68a5518b234dc61181a1169a16fc2eb886116be2a5c5b781fd0856221a0d0c3a706aa0c34169900114ae338417381ab14aa316452e83af20e2218442f86370e0a1c2c39a81a10bae113463c8a8a83432d3c5a48b510fb606843e7c675110d1f16321864718f22c6a31bd0711aba2184382870b0e6a1ddc21286371fda2c9458f8b190342004c23184968c6f0e441c7885f10c20b4c1aa8ce105d2018c6e68c791a1213945a48b51205644522becafb15f21f141d3910b22a60c34169900114ae295462c83a11bb618343618637214615f458f85671fd2217c4f38fcb164d15f645b857c8f8b22dc1d387c51a4a2c6a3e2c8b707421c566ed86c30afb10141afc2c7045507f65a68b6f0b7e19c45af40bf84ba447405f8af903fa2bec169830d06aa081461183a706be22dc5918a97071e31e40c3822b0aeb155c36d435f90fa0b4c1868355074e218442f835f163e2c9c2b3857486bf22dc1af88410e6a31e42ab8dad07e61b6a1afc8b714aa316463c85570da21b6c32d83f31c8107f618681fd18462bec57888b705a60c3410283a70742217c44087c50ace0d7c5938575a15a33844f382e70dca06ac8388b2486bf22dc440860d0f9e1cd44208a5719c20b9c0d5833b9cd61c2a0fecafb101e0eb41d3835f03fa0c3416981b70ea6210452b8a5d14aa28546708cb305d6019c2be88d513ce25244b386e30dba1c520fec8b7067a0d7c1b0857503fa240c4308b6f1102159c33a860d200a1314300918d13d507f618690ad116e2204306885f067a0d7c1b083a707420b4c6338ce113ca07f43e285670cea18043f4833b164d1fa63388675116e0d7c1b083ad075e0e843e78777238a13145f647cf916e220411582c7080a1b1c41947c58c6e22dc58f8a930456061c3afc2c7080907f66708c6700da07f22bac30d200222dc19e83a70742295c4f288810c1a18dc2ba85a18ace17f22bac5a1163d02fe05f8af889d7016404540bf874e097488e830d017e196c2758b57163622dc3af8c23169a15d443e8c790aae1b423afcb5706aa0d841af8575169a218442f8b4916a219d42ffc7af200915d645b83a716360c341d783a110be21845a88b49110219d411582c7080a1b1c41987350ec221043e78b4e89d7196c1d382d30aea13ac57d830d116e190c36885590aae165463c80611632462c174457586aa13aa05fc25d223a02fc2ba8ae88b5b14bc40645a1916e220411582c7080a1b1c41788330f921cd473e4575861a0974169911d09d62bec45b86431ea6165453d8061025e221c17487c912ea29844208735105620a4139851d8aae00c2275c28315f5131e163882e8917156461f442b8ada169c2d291730a32453a05fd18d017d0cee2629004850722dc69240bfa0020d5405f8a7b110e27ac19e835f06c20c341698a5719c20a0c19d914f200a24348c485750ae601cc8ad88d2867714542ff860d1bb62bea141ca5719c20d545748a7b110e0c34169848b0506131c6ed90728507411c57d40bfa00229ec44389eb06760cf41af8361075a0ebc40782d314ae295452f8ce11a6e249405f82830856453c80288dd1476462441a85750ae6234c0d688fb201a1fa426284f90bfd10ae53d888713d60cf41d383af0fc2145430185ff0aea15cc306842b00c216547e18b5688570d8418682d30d3e0bac0d688d30b590a0e2b685a50c0617f428c84eb200902fe4438361074e0eb41d7869f08561684141914f11ee27b448d893902f21474443835f061a0ebc40782d314ae338417581b714be249405f809d00a2279c3c987c48507168428e82828e2b07a4377c2b704210a0e40787e10fca295c18683a7075e0b4c34f86ef0506279a377c69f0ddd0a0e52b8ce105a60bac0db81ad06be1c54001890505051bbe52b8ce105a60bac0db8a5f124a0d7c1b0871500a202fc0bc86ef12691c5652b8ce105a60bac0db8a5f124a0d7c1b085ad0ddf27b43e245ad923224d404e8179017d10ae1af8361061a0e9c1d683af05a61a7c215914f11ee24e40bc85ad00c2131c2d045ad94be249452a8d3714ae338417580bf035a45ca215ca551a6e221c40787e10a3216ac2d280970ade10ac2d0d1b916ad10ae52b8ce1061a10ac175851d80c2131e2ca848b8c8618cc5bc442b835a06dc46b82839462) (ReplayFast.packedGroup 6 0x40fe45e8ceca06b0ac42a0881aa02b0da4173826184c20f42807c6231c89400e2e28596a003188c6dd4fed8eda1cb27f4c94503753f8e28b87189f9f0db41e84fcd8366444a7e5c8431997332c1e94fc38cf211842d24fbb829e02aa7cec77110ad3e6e1b6806d0c460ba44b78a6d1b753e163c1832e9ecf2154428877d065d35d60368d749eaf22fc3c0885a9a8b06dc3aa8d449ea707cc3994f3d8fc223f274ec04701e1261670085a886f30de446d89849ae322e46b84e9385fa0f6c17f49398ace24e2334c66921f10dde46d898506ed24e603689389cff24fc52a4e6b875e3cc2685c7d71a15398608e81191be1050633c81409ca71fbc86646f798ce279c37b85809c83061c2034e3782e60f4c4c88ccf1c21376e2e48dc59182338a6d8c013086226444d9849a831b028c0c64d9b8dc21b8c4674d75836e42ac1754d45886230641758835207d27664ec85889a4b0cb442a4d238f861b843718bde9a371b5c42486d299eb11944b64ce781ce038c0a7818c98e315947304c6d82e6274c6e143bd807e0ef2632c71d18c302648064c4f80de310e219842d17bd30fe3728e809847199c7b54c0f8b7e16525e9c32514b7021c17d4a519cfe1c72523cd1b093128ee233846917b128c61c98395006128ae2b3903493f7159403689ef93b216124f0c559097d260e20e848692ff0a947ab495d906e0b9a0a9c1530311252e37182d5133524f637182d513cd240e5f5890292730d8c30c82e918da160a48dc31d1a45245e4548ebc9213055405349038a2e23ee0a58bd691ab15bc22e85a890b3018c16b82e8898716542cb81331971122e7c08c0e88571dfc00d84bc86871c04283420d8ea621020d0c447225102fe05f825d101e44740d0834309162be41b1869f11f6400488584c321b210ac106448b867221cc1cc88c315f21bc41d683af101e4004245891b041b400452b8ce1061a29a47228f2d05a60d8c174897d22160ebc34f8859041a172c2eb8b47166224242618d44841b21648008a5714d239141b184f919c20c3479682d305d225f488583af0d3e2a3c54685bf041a24246a28a9090b317842e98a8e89170d8c80082d314aa3164885830d0d3e081446a85590eee20a43e484c3110d0d0e05f836312062bc457c80bf03420d0c48b830d067221cc245839886870c3405f81a106862ba442c8a6d199e24e242cc30d10b225d453089399bfe2b9a42cce4506c6183418688588687097419c887307320d0c536896f183a06ac574877718bd24c633a8d129237295c5348e450c32437a481c8fb15f106860d0890315f1245e573830d06c60eb41d782d31bfe295c885915314d233844be8e4505d21864315857b13ce44344f7879b0695240e18680bf075a0ebc87086192279122e6e28343a23a097446185591c8a183436d8187003a122a0d0c0bf06c60974407911d03420d0c21589170bae2d541868902922f2a7c54b88fb861a308a215c363074e0eb4169869f0616240c2e985bf122e290c82282e917222ce45af900100261d7452b84c314d2351467a4343874e1a7c1a18b2b1636175c2e988d515150d0e3788363075e0e8440782d30d3e230c1a18ae911f62be42eb85d30b7e40048858a8d1522295c2618a6919c225f472282e91e5a351448443438de20ebc169869f0616246c5aa90012216130c52b8a55068629a4670897d1a6e31642e38e451b9a30744438b47121206b4215491b8d3e174c46a8af8920b1fbc39648d586160eb41d790012216295c52e8a5514d233846ae8c591c8a373460e84f9035641c446a80130eba24144438e9d2002295c5348e4509f2442c8024905a2fe2fb246acb3b200a083468941a183423b6a245c8c30ab21ddc2608449105220cc3e482c70062061436d86d90c1a196c71b8e448343097488e88c3017e0d8c1d081a109162bc447d8c2315f1122e88e825d017e0d8c1d383ad101e0c2c481848b122e290c46a8b910c1a4354482491786160d8c169897112d625d4659897b14e6298472284f9120a2d045c88013036e1eb43aa87c30426085c8cc896512ce256c5f5811121860d2a482c363184637fc59c48d586c60c2c481885985a62162245c48b11aa18345368e4492072d546118b4c91ab0c2c4b78ccf1486210c5c8448b8ab20c2c46186d10cb6122c4b8896b12ea2fec62c8a61110e1f2441487350ed621046278b9a89170c2c52941a184ba447446180bf07420684574848b15ce23ec57c8dff14ae29a46708e450c1a235247dc303061a100c0c38a9e91ab0b4c1b18859a35e0ba2245c7770ab2230c245801d030e20cc36d8817858e1fa63228641006106860d0897514c23f8a3e2c5511ae918de2dc852b1a29068688e825d118602b418580bf06c60e84169869f183a411417481ab00c206841a185950c8a190401882c7066a10022bec52d1a290d0e1858b5516621d74009884314ae297452a84c314d2357462c88871c8a33d48bf8ffe83431ddc38240bf84ba447405f8afb074e0b4c0d083550afa0d0c2f185c90bbe18dc5458b1d163201b4156856512e631dc2c2842508622c8c3d0c7750e0518de2ef85c90bc60d5434f886118f2217c31b87a112d625cc63b87c5152e2a4c54d856711c11f162bc830b15e21f1449f86df215e2d8a3e2c8350aca31846cd47a18af20ab46d88a9715262a3436f81b70eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x418628f9060a5ab027c00752d382fe0102968c17f0da94b3e88e8ac6a59b09ac1654ea59d4a1a9a965c1ed04654b262e485b4a58f279c53c8890a58b1edc56f52c38a5633ca960c68100814afe6a48f4aa57b31644cc888b110e17ec14685151b6d4aee3d68ad4a5732c2c0db8aa894a7294c55352b7860a2a9a95acb110f6e2c2a959c05d020923b656d88ed15ad4ac67938b4b0c322db2957c5030cb14ab628f84fb0abd4aae05185b6a55343c44b652a782e6274c6e052a599622832951c487254312f425f850108a94a7e3db8b64a53b4a4c578529b803608da7d8c01b046935d65728f9b150d308e7d88b92817f0b7405f401783f6005a404c30b1ae9201e1e28c22840b0c3c102425d91060972003c2dd000d194e403803f1011193e327802d0ca502fe0fd80be802f220c00b4d758eaa35d212ec2dd04b9001e4418006a0471f2c8114a1d8e8a287249cc2d312713e6e1838f9a9ef31d747bc4deb8dca37aa67ac74119e9475e3fc91d6a53316fc8b6509784be425a85cc2972171093e0d2824e921301744845297884a12da94ac4bd0a421302949c7b715ed3ec67d88ba49afb35f402052918c463292947cb571766431c5b4528d83a61c2a945c92713b54a2603082faa50f188c82a8dfaa50b1984353528389064a060f987309ba3333c01a416b82d6374293fc6610c261a9293ecc671bf549ee17382ef05ae01ca93cc06305d549de0d187309beb199c6fa52758012022a939c66b198149c63ba8c34a4df19ac689526d810e0c8417e526b839e0c6c17c52699d5e01646064c8983ba3222933c8bf203949964548feaa4c7021c17f52618012023a92fc3210bb6021c7a84d738fea35ca92ec7e711120a24925525b8f86467a92cc00b0115495e71c8888a4ab1d54009831102e60ac42a086ab1402254c4d982170dfa41d2929c5dd235549462198e64a49f098c13483d8a49b13e427986ac8e2319ac388524b8dba1c6a857c307215d492611b823503460762923c11707a549162eb8e3aa48715b43388dbea483187c30e8beaa47f222c91ec1470b4d20464e88c6718b2295c4438811107d48ee2b28e64a4730dc491bc62d10ed48d6315842f0b0148ce3b188528def1bdc21b523180da0bba917c0990cf6169a877c51b21dd330e69b8c59198548b60e482fea4571d6c699c013062234ca914ca7b13aa489e82a8580a44b341c82252238f9a3962811c741204548863dc8bdea2cf459c5eb521f85fa016476a4d17861e08140368d16a067159c819521d82d21a9a697c26307a12ffe41f8bff0dfd287650e8d2ea437295c52a89e518b248662fd8795110d46d68da8544a42f288c53e8de8a42b15947415213a0f60f4a908ce171111483e2b68fb92155483617a870483bf0aa40ef8214a2b70b548ad520b98b23302904c0e501ce01640555207810e1652902c6ff106e0baa4c1c4bf130613020f3c039129a079a901cae524030d7457151ff85622bd457e87cb074e22248feca8111ce0f428fdc1311b46002c04651f985f247de1c18385006147d633388870b4a146423651f382be01028cac27f232947c63b88c6298cb21dc3de836711e115be60d8d37235a16942d587e5106a15bc2b88c64a35b306c69b91aca3df0c8c192801ca3db007425d51eb85420f0c01e880aa3d31edc5784f8d8b86164a2b9c5731f190486305886f029a048408251e7852220b28f2c76b08f6171c39585b50ff22f8a8f1c9e50bf6168444585150286011c086828d11ee24045eb892f11ae432407882d913cd4786330883f14ae295452f8f011cca279462c8a05086610c42d0888b21361a940a1828d17b93e6630185fb028604447cc51df8ace2f428eeca1712de257437f51db8ab2174c36851d988b2119457585bf0b69475e3b691cf83de1cb28e5c8bf058e10027f2cfe50d4a1a9c29a811517d9471e57a91c58f4e2bda8ddc4750e6146e64548caaa35f3a44620815d014d466e45c82c9106546663198c0e9f971a847e551979112331c847828117ad46362ac88c30db5462e27b9189805228d43e351078df2257285fc15b014d14fe29f862122a523b63e58ad8881712cc6d141b98816441a00cc06d02e644fc0dc80c5217e23b400c51838ce2221a8bfc4fd09b538de18a8e36a2e70494082424f84da093a8b2c4311cc9457642e915ca2c30e341f2812905f5457643183c2825b04b40c54e8986363a2247dc50f11f5454e33386a4836b078c854871a835f06d40d78bdea28715942c281b7227e10b417582ef05ae398446b826911e944fe0d882d505d544f63c08368a24f177c7ec51139aa61612886c56518e701b4639510b8f06216a882c7831841139e2738c1c9a8b19c46fa4c738eaa10c46398d44a20722cc1b4c5df10a106e61b481b905dd43fe23290fd8ada43e632e85a4a1ef02643399082a1e719dc445406986ea01a417750e38cf2344a870c17f080d437e30c8e64a1ab15b486a4d45836e351441b8c18a1bb1f6c44450db88521b8437f50d98a6612ea86ac6710b4d430e2a88828a15f188c7cd88391b8142b61d58beca15719c444550a78ada19742d350a38c4637ea84fc8b510a5423e09e813f1115421e0369044a0f729a44c7507782fe1b4a82fc28920bd41ce0cd819305cd417e13e83d0a0b7109c5ef504f8c3221da823c8b119d941162b386190b05) (q (ReplayFast.packedGroup 6 0x2e72a0acba317221eb45d750bb9d565054a0e8bff21762e8aa0ecb8d0fb62e2aa0dcf97108d50663118580a7fb2ec45d98b5927fa2e22a0bc83f173550564448a7b142e333c37f883f172134166828bb2a8270b2c464882ea6070f1c981541194c65012997c323265d50165a194051755503e5d98b690cce2e1a9fbd3f716bd50365bf866716c1502e5d68b650cce2e0aa04c46516c5501e8169330a80b2ecc5b48ba5170e2e7497a8cf49edf3dbc54d54039732119459f4eab9d562e343728b8aa80350045b553ff911629ec6679337907e39a67348ba894ef29dc5d58bb3175e2da45d28b87107e316c6fa4a77a66e4ffc734883f14ae29546338c592802222467f8a76a8032e248518b58a7ff2d4c5d48b8327fb188c73253fb96ce199c5c253f99ac2222a9fbc66716f94fd63118b7ca7e70be417f832101194fc636f8bfea7df2d7c88d8b64a7db2eac5d78b6916862e7450e8ba4a7d7471c57d53e995be4f9e96f8adaa7cb1c9c0d453e394c6308a9f0cadb25c74b8c56c53df97222ea43db8baea7bb12b49edc501089d4f663488040a7af055402e80aaa7ab2e7430c8b709af71da46bd53d3805a00bc1cf53d181ce3d8401053cf91864b829e6c1cf06360c020b4c30f19bd05260b486a70292030a9e5c1e327931f7c38d46ef83c21bba2bac8c30ae94f1e28085050db54f16164876d04694f0e6fd85810ace2d6a9e0c43b09764efe27d8422879300c460883c8a77b070496553bb978e2b9a9dcc505182136062ac8d80a76f0b6c49f53b5a3d22bea9d9c1ed26f54ec639587330ece07ca9d7c0a50b794eb63b38d6aa757073c3b38704a753171490353a78b8a400c04385950a0a192451893a583960c029d1c5b50b6e12049d0c0a300814e7e3d28af6a007021c801539d95ee4e6e3db8afaa7331d9c3964fb381d63eca9cbc7a715e94136189904ca6bb11ec9ae5395853a07ca9c9c39b09754e463d68af4a71f3df457d4e9f88623a7a9c6cb0f0f4e2c429c5c92901e14e262228702a70f165c527808aa70b2d5c785cf0b16994e0e15e822ca62b200c98a4fed8fea3fb29c0cb65264e2d7a9bfc47f001d4df61b683d2a6f71d9c398537988fe1cca90fcff70e02487a35bd37917590aae35b86b5105d098613082ab042d433e0b690cea6f32e9c3d28b94a6ef1fe402053758aae28c444053739966357410a8499054a14cc4185371837a4dbe4a288f4a6db1fd4456889ea6d71204020409d808a02729b4c6131c614d9e3ac8ab8a6cb04c404653638f6e2e72167c235046609c41675361806211342c94cd7805a04a42ae86d281830c5c009884719ae0302614c317002630a29afc27105994d763b9872ea6b74cdc5b453598a42120a326c2cb0c994d5e2eb87e90b294d560e482fca6a7328465a5337a66e2d8a9a8c803100a01029a7c02101c94d360e8870aa69711dc2dd46cf8042038c06e86cf0bcd4d2615f882c987f2e345c78b6f169a2e2c5af8b950ace1f4461f4f3d8fc63cf24c2c76d23350f362b28985107d0f2604182fa878f199c311934910ee0f1c4218a5514be316450283c919fd0f1e33383c7079a392467f53498c46199c5368a6714e2333c62c8a05108633fc1e586a6a68f18643004825904a09da9a2c5670c1e31f28b1c08500613f3e1b6899114da29ec7e783d31b76098c8cb811722c54d0e6a58d4d0bca1e2a9a0c3d119d60b9a75cc8bf1d714cfe2e185b4a67b2a1c99dc31515c9054e36d81530da14ce62ec87811d4540e63078431207237da99bc7a716c92f7e1378252869b0d341a482d905b60d9c1b28bdea66b1dbc84f533394d2314a998c2b122f54cbe0e082f89963283436e8cb09fc31cb47f08730a65b07243855241956202fc5674fff94ae29545348c59237e49047ff87d70f9d3ffe1d787bf1ffe23f4632524194aa31648df8a5714d21efc4458cc70cee23f45eb924118c909361268040979f1b945e7482390461b52995c7a716c54ca61bf837d00614c9e3db8b68a64b1eb45b4433185f20cc417f53238f5a2d8a697c2691a5d098613282608fe70c0c17e8f908fe31fc43f98040a6434c8455b874717154c8639c875315714c7e5c9875315814c765c2860f16ed4c6e1348376a633159498bce7f10854c5623c872e9ae71fd46b9872b08f233ca989c63f0c7600c2988c2fd0382003a987c12b14b52f3e73f8bce8917021c245530d90ba21845bd530b84ea0762984c6d50db2140c2ae5307988e42aa245ca5b05fa122c982c27502660e72981c83f14be281452a8c5914ae29a433385650c4637a479a86a71b7a426c445908f051a4612980c76f097612dc2f2801ca5ff16d42de85cf014d4bf62db92fb80b2029a29ac4630a6a126297cc29f03e54bde005800908aa00bc0ec52f5944629f43e88de8a2170ca445f910aa5e7149c21084daa3c31ce4780860f0ace1f448f052b382aa4aca978c0c7031304a40c452ef8ec21cb2976c7650e594b169628adaa5d71f6c56c52e98f0a3ec2962d2c515a94b9e4618ef2a5cb0d7482752e38f4a2b52970c1870db14b7e3d38ad89d3b18042fd81451d392f4636f8bd09d5b0eec75652dd858e1022824c82b10520b1c2ab822b20914b6e052800ea5b3188c3338e0d0aca29ec53c8a7f13aa34ec5348a051bf637c42d2887722a610cc08c84690f8646d296bc32d1ea1) (ReplayFast.packedGroup 6 0x15947dcc6e51f72437298ccb59162e2e9c5978b6b173e2b845d882d306121b9498c54a58b925276a2a942928c74f9ca17c25d271950a688e8b169b5f2e9c617c7a7175930ae59390dd1649032643780c89497232441787888193218406493e294374ae456342ab9856182a064d49b10ce292c7b983a1084a1cd406488c3078600fc150829d0526527441782ab0cb619fc25786bb294230bc3c1859500c2371442a8d0506062beca178a7b11225074a148a1b12ea4bac7588daf05d20d8c95c52eba5d62b5a617cf7310ce0f0ca4e865b0e6a0e84a134c2ba8b21652064d49b10ce292c7b981db078600fc150829d05265274a4a83e3105e22fc064858f185d032632d8f73078600fc34d829d054252942ca80c9094210f4615878d80b2003a064ceab05260a7401f83a1084a1cd468a878d0b724bec064822d0356518aa52c76d0b2a1ccc20e800f01025172a51c081001d52863b594a0a8ff51fc7a54f73807a3dcaa4ec03f1d52182ca4e93e2a9431ccca4fc41d09055276525803b28b216542598293053a0a8401f88670af20e8421287350be6526c617869f0baa16fca3788c30a021b34228800b083a04143998109024a1e346459415107e295c52e8a5514d2288c62c8d05285a42ec133941f0f5a1f045878ad91f823912617c4b30742109439a9495105e0f8c42483e105f651743b69415107e297452a8d5d18b234144458889217606ac1168011003e1714a0687db167a30bc5b1549b90ce0efaa4ccba50fb62e72a4bc32105f5525625785010ab5075e0eb8276a9271dc47a94a4b90de292a5dfcbbf15f150d65878b0b0f4a2c42525ca4b2926055ca1a54939496219c1cd860b02be0f0aa48ca7b199e508aa46c3e72919516602d9458a91f39a45d7545d9a0a4474a2e8ac6a8670174484945901cd292e5259432a91b0f9436d54898f6e502aa3cc86110ce3412525ca4b0542219c149947b105e22fc1df4a4ba8662184a41829d05421ccc149803b28f60e8439a941528f2292ca3794890cb64fe4a45c86715f95226433839b0e6a182c22987851da5292e39a842510ce2184a0a839b14961e14229860b0cb64fe46824a4ba82a3e5c682884114ae295450a8ce118b22224a0e9429162a2b7c5968a0d1581114e22984570016292aa3cc867291651e41df547b895e140422b54798cb652144339483053a0a8439988610742109439a941529120c6c17c81ab28f251ec41f54899d56109439a9488a917219c1df948529060a74150873310c200ec1cd860b29161e1418d845305f6002ca2c548b8e6a1094a0a94851d560a84a44c78d095e0f8c17c8af1290f06ac5ff548585260a8460883e10a0220ba1cec02d005e0e72a41c4a1083a114a0edc86f03b551de0e28276a86f29ec667942483b750dc7b98041053233cc0ed8701035151b63ba93eaa8d72bf44458c5b28e9519e2d78482a8bf2d0c5d28b9d16d228745d54f7382be055ca3b860a83b721ac4338299053a00eca3394370012109439a8ea903b63dcc259945f035206aca35878110c251cc32d8eab074251b2a35d46700760a7414c8f73096606a400494371d52517c0ed8867084a51aaa40c78527c551ae39a83a10356196c7559463a1760e84a358b94a8bf517c3054f7383b650dc754886700760034004842508a200b4082860b1ee6518aa3fd02d23513dce0d5865b1d560e8439a8afd111639ee53d8a170dfe2bc20edc2a103b612847b941dba86e3aa443382a10076519c0068009084a1144016802f0a02518c082860b10c2196c7b984830cfe076c3b493e283b721849f181ab05260a841d087350eda20bc0ed88c907c2508473d9478a8cf21bca33547da67a2102a3dceab14ae295450a8c590dfe50744475479972a2e9c9f88bb0a8cf50dca33870128c651de4358ea8a8eb4474a128b12a8d3222c444940b0fa25032a33d43728ce1284006842508aa0e6ca32802d28c60024082860b10d6219ca34546d911629ec50b946ca8e72ecca38d471172951a632d8041054206ac1d0873510c23dcc75594690f022bdc57886ff142631647138bb30f5a2e9aa34c0411ee606ac39a9468a8e31edc5d654699d5650545ff9468a8df230c417546ba8d61bfaa36c6ff171a2e4c3d38b8ea8d721845098c5911163412a34d0bb1729519e0068453089e1c0427e9463a8c651960af81570c15518e0208cf3053206a2a30c03d007e0f0aa2fd4590b2951760038b1516161eb4587545ba8aa447495a545982460412a2bc7350eea1df488e8b01162e2c145868b0f16122c4423292f51bd5116e22d933ea8ab447458a4ed39da644745894ed3907e3b4c88e8a55161a2c3c62c90dca8a70b4c68f54518ed64f8aa27cad7159e2b6467a8acaa89b1b441f586d2a6574cac5b4544ba22620faa24c6e50e35511e5888b2915b62e0c11d8a9ca88b2ba42b28aeaa8872d4c2b28b64a8832d443728b4ea87f1e9c5c0543d8f4e15945b14a7794ee4474a1dcb050aca2c0aa1cc4b3094216d2769d11d1da550de437803f007a50d643383c2a86721849f153f5a7ea2d32a18c65b284f509c682542f942e2884a1694299d5650a2a16cb8d16be2e2c59c942b88ca37aaa14c6ff0f5a2b640db8abaa84f4fe4a0a54259f222102a11c83f28290f8e1f383e3105d39ee73d9414a8430c7452d4e7b9efe39eaa0fcba521ba))) (q (q (ReplayFast.packedGroup 6 0x2c545ab8baf15be2a841698204a91b29b45338ccf18b220fc4448bb0a90f2d5c91d8b68a8eb1964a439457826204cc17f440b83ae1c04064840b0c66112c2c8858b10ce5234a3a8763077e518474984850b6a515aa48c77d293951d631e86330b16112c1d0873528ea523ca3084850b6a52a4a5f54758c7a18cc2c8870107421cd43b383bf1d264474a3a8b0f162a2c44a5a8b16a91b219c064840b0b22075c22586330e020e843bc87610eea521c74983bea90f44745878b0d16262aa458b8ac716021f6c186888918b637faa35c7a7161d513ea278adaa8b72e945a18b69173a33d45d553cd98224f32205c1d70e0203246d1840b095e1dfc3bb886710c2516aa32cb0328763992a2dc505077e516c098865907ca51441f3cc1105f10f961f283e70db1516e1df8e9328a34ffc57e543196062d6412e8acca5c322bc970542786ba2c6a0ebc86b03ad507e95a8b14a7df20fc9ef50bba23a2b8a7a9c36306ba2b22769c05f001d3ace7cb8a651655292e6708a528f132c2c65a8b2283af075c1f1c60501910f8660882fa87b70a8475941d790ce032476993130c7a1644319850507c6075c21e878728ba0efc18f8c11146e0c040e2800e83af0f8c1f080c90a0a474c769858b10ce16d431e93130c66114400681d7282247aca4941d784ae1e0c1df82c7117e215467183db03ad0f8e0648ed30c7a4f8c7698789095e219c06485050c7a18cc1f085910ed61e141df945d18220f0c01e880d07c60bea3c4c867019214148e98ed30b1616d4212863d0c660f849898451001a1e24a4a803d07851e2612b87350742509c68283bf0f12502c9f786670417082c5c347898e6a34141d082c714961e243b68f5294971f24a48888887c3032428291d31da6219c31e93130c66109401f82a1053a0a64149949507c210f43998789077e4f8c45f84c68f130e8439a8d050f12292c85d84c7035651aa1f0c0c91da618cc01f94950a0a162c43393130c7a1094228941f0f021e1c1df83e119c6516a1f0c3bf05260a641f083e704ee516c0e28a37001d507e14c82a1077e507ca288eaaa83f1cd49f184c7282a2bc41f0948710493b4e4308ed2a34b22d475e4ed38192141422b83a10e6a219c8d28ed32861469621280c90a0a520c22b84b31da616d4306873521a33df470b4ed38f024f8a70bcb5716d248ec5d740c990d6032253bd1f705fd23b647e91a4819321bc06441db9c2e4372069d40117650326430949b28ca032438081db10ce29dc222844b089a034c3ba8763078600fc0078ea90aba121471488ed1da61a6c2ea88c1291a2152769ceaf0b8601642dc48ed8ec60aac99f85d528ad034e43383a10e6a507c069865b1da5034e0648701293629dc22681db088a219ca32941f0786003c714844b007e1574754829305320a741d087350be6182c07480fd21a200c43b3827701a623b41ef83e10dae5012a5fcba7168a2eb45cf8a1d16d552d63e694bea83f032453b844d08961114433949b28ca1c040ed83a10e6a1de43b083c3007e003c24294b50cb638a457c941f15f938a66088e28a96b51941e1803f1d520e84155860b0b1e03a402e8e930b7a347aa35c3e104ed50f659e8abb172e2d8ca5a8a9a8333437458682d306c6066253bc86729360324380873514ee1dd43b1877d0ef651aca1b865b0742109418f82f906aa3a4c03094b70cfe2ba457d87cb111629ec4ea8585287a510aa5bd44d111629e4534948595de2bec43b86231de151aea3283c3007e3aa430594591d2650dea2693ff958a09745714a7790ce526c06483a114ee196c9ff94370e6a3b4aa2fca7b199e20fca47544d9b5e2ecaa1bc65b0e6a1de43b0946b0cfe2bf4a53941fa86e222a9ffc1db0192526c4338a7728ca0f0c01f870127fe507ca2f84b3095e1124a268c110d36523417c545f85260a74380878f06363a2417c801f1822110c00780791d25513638084b3094210fc00785b900b23a4aa0fc86728ca0f0c01f82a12936032438083a1084a1cd43bb8779290a0be4181831d07c6525433f94b6a7ff196c1d087350ec23b4e7698bb3175e369e6d3883e9da74ffc6d74a77a8ca0f0c01f8ea905260a7438083a10e6a17cc30580e928b23a4ca61941f14ee034e3808ed30efe34542de85b51212034c068822c9da71cd43c784a11da5507e754860b01d21cd43bb87791a2a3b4c68fd4b3284a295c52a897d18b22bf444492eb1d622b8c68f941e9da716f42da89090b963b4a53bca770efe52cc476945e94ef0e8421287350f1e29dc25984af2899530e39a85f30ec21d943b393370c1603a4868d4bd1cd2530c41f8a5712fa4344a298ed1161e1f3458850d1a1a22b8299bc4fd083e113a476d33714ae52fc4be88ed28a63b44a63cb0d0fa22c42a62d2b30c15530ea5f883f29832c4c5d8825d15b952fe52a8c59111236baa5ecb151766097456f54bb960a097456747cb974e2d145d68b6b173e11942b286e50f963a02a5cc07d00bd52de32d94b31082297452a8d5d18b2222c5a28ac315462dac5cf94b588ca461aa59cbb117462d045b38b9b21ba119470b8deaa9632c9ca57c7a7165152b658e8b19164a33d45945465807a3aa4a325319a632529c4208a5714aa333c4be8c59111230ac97594ab1f9e2c52a55c2d306ae0d1aa54cd6128d1529e5aa8b1317462d9c5cd8add05a6) (ReplayFast.packedGroup 6 0x50f4a42caf30fb62bbca1b8e7c97bf1a0c461817f1772537436a88271822175c19a8406820300eca7380d30ef21d84433886b007a3aa43678777090a323c39a870128be2034080860b0d065254a0988c9105e09cc19890ba820300ec0fb80e90202003c0d48bdf0662347ca31cafd1db62b8a50ecb13143a52caa2fc03d1d521b3c2428c8f00761094227802f04a607dc0d4800f0202182c32d868319ba510e57c9409907e295462c93fda17e221a734cb151612188c5814cdda16a4ff25dcc8c3252128761d38b2a8f1f2c341d38b2481a721ac01e8ea90d9e219ca7380c901a6112c3c78767090a323c50e46cf82ba1b3a3c7c86b007a3aa406494e710ce034c225844d0e021e3c5dc8e690d22182c6d2810102aa00c400785bd19ba1c9c46294dd04de06a2734c44b089a1c0421287351cd25024a47883f14aa3164a728ecaa86f199c5755409962e2eb45d88b8915862d1488e883f0a823044a108a5d1546357483a4e69807a112c226855d28123054a1b4bb9a9ce0324433886b01a6112c3c7803d1d5211342ae8735118e4a445dc86910c16369408081550062003c2de85b70e4e163ca7590ba97732ee4a0593fb1cd220fa9fdd3fb176139a652a8c592a2e51325dcd44d28be3daa069c03d1d52034c3b3877f090a39a434885bd0d9f055430540d3807a3aa401d8701084a1cd4069878f089e00bc280825317721b3ca2694430cb6369ca4754438e6a182ca47883f14ae29a4462803b005e0b340a6948508091b3e3c787350d065024948860b0202055400781a90e4e16f42f6948f0d9e510c9cb8afaa16b42d45ac46cfa89a1b3c9f2d46329791b3e18e86cf00c254425dcc03b005e094c39a88c7073a4a445dc86910c1604040aa800f27ca16f25dcd44d291e20fc5dc8a5529823164a059517a8461f3465152918d06545c30540d3807a3aa401d8701084a1cd425984af0eca11240fb8afb01a65024462929129ba196c348948f107e295c52a8c6718b25004a74d4f5110d53763058da502020534018800f080a09ac0d44e259bd22bba069c4250e6a231c57c8e2529d2034a651d4dd1cb2328c5844e299c52003aa8dc25d1589546672c8ae2aa2f053436b55159612199c5825091a1222ca21cfc273073d544e0cf8ac4aa23512c574550f9cfa2e7c5b58b4508ca46b2a60c84714aa3164a60550da6ae0cdaa60cf6b15f94a461aa873508961dfc2248c1128624474a6094bd15522c24563830d25215026341907681a720fc52b8c6701a620fc52b8c672812295462c950d28d20c4c1d38aa8aa1b211c52b8a5518ce3164a349409074e2c545848b03078e2c12a04cb1b165a2c848518b1c943b287457c5013972e2cf480994090925542e1a2814301e5098e131881a84870d2c1a3828504854fb61b68afe9cd34fb47348a1d95ce2bdc5798af5143a2baa89bcae715de2bac2a091369e8b04947a2550995ce36fc579513795ce44dc57955078c462bbaa82c0fd001d540e5ae8623168d52161aa9484aa03512c08d8e649cff39fc41f419f833e2102a7fc337145d53f657894fba73e2bd2a7cc62316fd53de1878a86a9eb2bcc3e88af6a9e74ed457b4cb796d22d5c56f8cb7154153c60df81a8a9df040400754ed83960be25eacbd516f953ae0e281a904de0bfa960c683258153a63489438a9cf21aca0e4e258d063892a72caeb0cce2bbaa71c17f231953861b1834aa9bf1e342dc54dd965e2c746f48b20a9b701fc01854d985820102a6bd4a30b295356a2c82fe80ff01fc00754d39d622b12a11cb631702532467f541d90c24e3a850c7f9058251ba7ddcbbf15893acea0a8eab107e29546678c591116221ca0e8bff04ce52643d68b0f16c62e5c5c090e31d1e401251bc0e7146e3eec0714e25896612bc3684a4b866e0bec7598a4b14ae508a525ca1529a63b6c52590a1174a2b0456f86df1c49534e5858b0f14361b7c37f4cdd8b7e3372a68cb0b074e2c8aa67cab9161a02fc56b54cd962a0e9c59654cb8fb63962a64cb0f074e2c9aa61c1b715bd42865858b9116462b54a5590a1107d52fe3c488770f5a3b3a8c8cb15170e2cb456f91911541032643780c8a96b52d43e887cd172d52d65cc87db174152a618f82faa94b1dd43c08450a90f0a641498276a8eb2aec59e907515354f9e5b18667170147ae0ad8040a17f2bd43ed8af2819321ac0644ca39bd22c12205cca3107d0f8e31c803081930f8c06441d796ae15945b440d1a8ae1962064c1d70e020324282860d07421094205800b083a10fc222886710c242fc06887630efa51d48f594bd286236bca5d8dfb13a2275462c8c1b14da513c9f38199161d47aea5285b481a3218443387010a0a18341d084250e6a51d48f5878f290e16d42de815b077e518405383c319e6034419382930459521ea598e4f28ca521c9f3ce4527cd47ae30684250e6a1d9ca4e85bd02b647aca308cf30e655276a60944d28ca52ec12e923b159927665898add06c62762a3ad457293a0efa85fc40b0192002c430886703ae111421f841d0e02141430683a1084a1cd43bc87610eea51d431c83bf293a52a42da85bd0b9642faa54d4b31c9e519457d8e45158952767498c112937023418e82f897372d545898ba316ce2e6c56e85651bf61b941698c8093b32d545898abf153e2b74036830b05a62762a46d48d10ee)) (q (ReplayFast.packedGroup 6 0x324082803d00761b3c64788250eda23dca3c839928f61b5c40e81f329410e66411800d084a163c2eb8a1d29fe0e6250ec735149523de41184250e6a2ee46ff85330a0251ec60885d7282a20fc52e8d5d28ea530c55b8b3920ea2a5a411c8230da5209639a886110ce550a082c60b01d22184433886f0242109439a917328b204142298dff233200ac9ab94792a8a1db45254797aa9a107c35d800b083a510c064954d0016003420f86bb10d621bc380843f088a110c3b0877910ce218430580e902421cd42f98a1d007603e412b803115fa2be447b882506aa20fc52b8a5512fa31645718edb06923b743cb8af4904b09dc4128cdc91ef1cd457e869f078a37fc6088d1f284a297452a8a2318b223dc57a4a1d81d21cd48b9945915fa37fc17f8a1d28363e5c52e9319144654a4a6495170f1e3cec9208b04a88716f42da86cf0b96029a6ffc8c3080a337641386d68d77218435d886b10ce196c39a948f1b4e513235dd54d10de219c435953b0cb6032421287350e0210fc22284430ec21de435d944329091aee32d867f0d76337452a883f13ed337662c8d372a3a2d145b58b9f216a36fa35dccdd0d06010433f865b00160b04a5386bb030a061c0468c131bfe555457c54a78d060f1433f869f0cb617ccaaf8c111bfe556c58994a72a422afaaadcdff107e297452a8a2318b234dc44588f72ab5557e461868129b21012a8ed51d110d557656681b7155d556e59e8b51172e2d8c2b28dbeaab31eb45ab55578a4614bc4175555a8de1f247195391a7222beaa91d4b5110d337632d868f0d02548c66e54c3a7e21eb4a615553849206a2a61d4c3158130c64618c30a98353045a95551aa122baaaa7c06128955536437953caa970deca1055499646551e3d68b26aa8b1cd4aa1cf7d2a553b5642785e31da9036e17f80db05f154ae5d78bb3173a2da45d28b43107e1b94a9555418c462d42a9fd2091da954f6430953ca81b54fc65194231ed61f6ca06553f95f62a044738f7b235151e64359478aa7b51b4a9dc86b271d54e6a39953795f6546c95a553590d64f8aa36c86128d9500e553902115c944dea5a8edd14f62bcc809c9b314422bbc8098deb226e500c5b25137936644da3e5c7cb16b154ce4359490aa630c7c1f3546d81a621aca3654c5a98a16daa97c5e31b8954b63be9450aa3f2e2c55c8b25141a2b5a105c20b1705543ea5e8b4eaa0f540c5b454f995f6539ea838ae8a9832eac3118b82a97b53e45ce54b385fe0be4192808c81a7218443380d30a0a539c38087352a221ddc3bc8da30b2252cc57c52bfa57e32d2a59c6332966304c85d54b38c1a52cc88e883f162a295c5349412a967183417f82fd06aa0c0c4208a5714d221dc57d5495996a352472c5353a6a620faa1ecb1b24762c72a09c8771ea62b1c6dd8afea7db3d4c9f68ac6a81321dc76787a7162232d459440d390c2034a8d8c83f14aa3164848cedd15c51fce7a59091110d0aae72c8ac881a7219ca7387010e6a21ac06995110eee1d843bc87f315f210948d882ab21762bcc21291b115fa2bd43ed844d27523dfc41f8e7d14ba295432d8a2318b22b8c6f58edd182a304c22c92fb0b7546c657e91b125672be441f8a5523b331645798af50fb6517a8d8caf915fa4764a938f9115e646c457a51d995fa3dfc41f8a5d1aba50f457991b1907e295452e8a231bd61f6ca878ae70cb647623f9d4e72a221de43b0877701a621ac43387010e6a46c457c9495266e113c01687f30a0200bca04865b0c164acc2de84850a5a00fca098ae329824472a4ac425266e113c01687f3290b2ec4a4a94288fe719fc3059459256616f422c8afd15f21fcc4228a5d14462bcc6f58af4a363539ca888777266e219c3b0877901a621ac38084250e6a2bf457c91b12a4620fc32d8a570c16319ca2c951f0fe652128d8c73510d6539ca8887610ef2219c3bb8af9089e140499b80d3019252f49e994b315fa2be45718f9123623b6c30580e9263152f639a886729ce54443bb877915fa113c28080d3019252f44618c310cb61a0402082c128de1f2473e83031c823dfaa5ec44f266e1c0439a839d2979533e5bf8b0929962c828d4cb0f174a2e045938abb23522a6aa4acbb316b22e24311883f14ae319c5348589292a21da4fbca1d1761261e413840691ef533c33ec7db0dca37ac6f188870512145c0a588f713ee261c33e83b11a5a2ab405f8acaaa571f6c62a8d2caa532c041d38b18aa4f175c9035523aa46505c41f8ba316822d545b387db2a4b1b9490a552394ae29546338c59110e547c3ed8b9d16c22d3c8518b7eaa3f2e945b18b8121462d42a59c8c31862196c3408dff2a3e2c4c55f94b32a4302fc56e551f91860104160946f08021f241818e7caa3b222ca8bd517299137fe58b8bb1174e2e7c5618b45216a2b84169830d1492295c6ff55178fb61e3aa88c86b27d553962958484a9bb20fc6269074855719fc2df82ab1d52149c2da54c1a66e182ca2c92b30b6e0bf418e85f0a97b0be4181884114aa31647b5865b29aa182aa4ac35500c20bfa8d8c65b236220faa2fcaef286e221a5efc1890da907de588825d15b5040614b827681a721ac43394e70e0203242128735007a00ec75486cf01a61ddc3b08779090a323ca2f844d03ee04045ef8afd15f220fc52e8d5d15c6447460894211efe) (ReplayFast.packedGroup 6 0x51da26cc4d90cf93d7e03d800e9e8b44745854ed586ce4012060c86b018109fe854888904fe0a241084ecf8a8a1ab2759c66b0cda2f5c5f5862906e221da727c1e30fce492a6c0ca6111ce295c5348371248e21da1bac375246d167e91c90ac882b145c2cf841508d51aee4618199830e3602082c5590b8e1b42060c861271e030457e40c988e6003a060caf90d761ddc3bc886f10d6032439a80c110c221bc43587350be606645ce8ba5162a2b7c56094550fb60c3434f81049c2f0c4c18a8a829c172c343ed8b0e97fb2ff46e542ab85562b1a6f2caf7154e41345724dd18c5a18ac4784d1f8dce1c6266ecdd114f52e6e46e89cb1735323e1b182d306893176186831715092e6e24b849909de151a0b6c16d17d92c4e3199526818320fc52b8a5d14aa288c62c8ae3154e2bcc57a87db1bd6378c86e8ae71e76118c22f83af15d6403416d8a490ad6012c0288ae90182400c54341059082297452a8a2318b239640824199a84a29546678c5915c62b1457a8199017e2a9a55bc7d115e528bea5a8888943b2d0c5988623166d27de3fe82c1054527666dd8ae48ebf1fec41746c1876a0ecc02046bd999e379233ec47308451966306840a87930c741e443e38c6a0f8a303c5cb279d18161d98d1e88af074453b43e591fa259415b43998fb63a02099d0dd15e9041633e90dc81a715441f240d1820a141406480d10ec61da435e863d2a690346433886101920e64082886b10de181ca9e938f0016141430684250e6a1c043b08767088a0344a4e948f28ae2874608949b1825034620e85b50b7a1d8422287670e021414a2693e501a2515c2e5865881a311143b387650e02107428291fb243e304c19b40c990c2034c082850501920344302953481a31cd421280c901a621ac082860d0a0a0e6422b943921a1032643088670192041428280d30c0a21bca36843f083a002c380839901a221ac36081332a5a3044a5946c18c72515ca4841338c1a2bf457d9409296a29b45338a2118b2546488640d1a59216d432c884f026204cc18095328193218443593eb10ce21ac069886f28da10fc3808399020a032439a8779084a183436089f7001a1414068863900621d7c1aa8c11145e29b4667883f17351d7e16388c3080a09dc36382570536131a360c505001610742da8ab70c1a109406886390d821afc2e5875f0062131c1aa8c110f9252344ec8adf17662c5405f8ac093b321dc72789d881a3141406890ba8ebf18e436186c10ebe00c255bcb13156e2ebc5d98b9d174a53345f2c83f0fb63172589ca6d14ce333c62c883f282e2ec45898ba329962caa55bc60d2826382ca2b82ff01b60232517c8771c2d287650e8e1693ef385c4fb8a1da8ca4d4ca1e481d8d8e10123e5cad91b762c9a069c86701a60414319863d0732141440e87cb23a64cfc435886f2a7a10f4a08481d81a60414319863d0b22162c1cc85050eea1e0ca5291d3001a4cfc435886f103a51e4a2e8a2f064a503240ece972175034e43381050b160e6428280d30f96474c2da40d3820a18cc31e84250e6a1f2c435886f1a0a034c21e94152a5620fc52e8a23285a1f043d693e71d651f2e222954c8d7b1d8c3b784568c0b1dd43c0845689671e945a6445394aa316476586b688832df45f28b8287331814082c0c92a9a002c20f810510d6218435e860b10de219c22084530f964f8c20e841f0016109439a8701087e1d8c2219491289a194c1cc84b300761b3c6479405202644dca35940a8f97219c437860b0242346c25785010aba51ec01e87010efa0e64a2844539ebe110620f8867001a21bc305800b0242107421287750f021e0c220845308ae51ec07c86cf005e323c0ea87cb103a0e74a5990ba903b1dd43c087830ed22bf445f8a1d063e0bf4030881c904b1eb45c0481d95f62bc441287ad16c62e04333881c943b4f4c201884f156d1f2e45e929088831da43c18775083e219c006886f0c16002c090841d267e11043e58a1d28f2503485d85dd240d28763c18775117e3fac66e91810b2a213c7a28403080e09cc01847cb8baa208a35ec86710de287432d954d10d604147af86bd27c61c0422194912a62513457d8ae31db652dc767835d295d1af69f18f5f2332002c380843f088600fc2ae877d004219fc32d87350ec61f2c01d952314f62a0451088e728b6472c88692411daa2b8c76d835d2566212c35e953ea5671b6c6a6816314ca0f4a920d45b285e513a8e5c67f0cb654c43b187350f96548c53d8a210efa52eca2781f7286209742b28b011caa2c328ccc65b258245cc7af90130d1e4f628b9c52f10154436a568b26a03f55045c05013883a0034a49944d2a4629ec53f8a0527c61cd45778425087e404c5cc901f169e52f470c4f5f888a4f8a6ffcb3d15762d8c56c8b51221a2a6a68fc2c108093376608831f23962ee60ea82f8956f338ca2e4a4b863e42ea50ec86110d6041447bc775271d2096aac8b50903b15942c289d11a6e5422082c1050d772184a8844b398220e6417f82f901f20c740464105aa9a1aec082886b096650723cbcba5164e2e0454d8ad91d9e53247af44b3883e219c435886f0c16107400587350e021d843bc90bb07321b3c64792b315f90e668b994d4820b5534005841f0d76048441184b30d765534005841f024221843cb860b01d20034435886f083a)))) (q (q (q (ReplayFast.packedGroup 6 0x21ac47b82ab10a622fc8e3478f9aae073c11b8233057a07e2155cafb15de2b8c47b953b055a215c2e88f63003e0aac433886b132e188c7128b25173e1e3c54c952d221a0d740b9831114e62ae4473897e9c4b23dca9d82ad10ae17447b1801f0556219c43589970c46522c516caf50fb65254572499796062d3c5a58b1b151e2d645a8948d06ba0e9c72c8173132e2a0418888e7155e25fe1ea81cf1e410aae57d88f710a642741554797a87e2e0a155c2ad11ee215c2e885f315d2219c435897f055652bc58a42aba1ce0aac584955515290aae4bf8623282629b45378a6714e229cc4ea8a2d18b22814473909b2a3a1e5c33686e50fb60aac7128aff215e2a22712cc5911124c641d6856917ae26f485e8241099925fe5978ae117662c5c5c48f9b15450ab647b897f055a3894752c8c11929389657d8aeb2abe23dca9d953f15d23894a7a8b089c4b2bcc4bf953f15d2557c57b8ea5015a0f143e88e2514f629e453f8d3b14d22814ab18aee9bbb15c46ee55638f7e188c33391a31f693a965798af70fa2389453d8a7f140a2a1c57794e70cce3a92aafc8f712fe0ab418f946b15f954fe47b897f186a0ab246cc5050e050ab64bf953b11b20ab457d483b9eca546a156c86b15d62b8c5798ae929a62b142b288f7203a23041b18a8715ea1b9441d8975055a3d9455348d995f654ec47b88d910ce54fc5818b09160a53d458b553f95d654ec46c886711ee54fc5748aef29eb1594311922929ea37a2a9fcb8916b22b843118e4514da275482a9400a5af179496b48d990d62bcca6988672a7e2c24582943b162e2c3c33388d8aa7f54ec4bf8867290b447445f8f6492ff25fc57d50b38bc6559a4bfcae315ca23dca9d955f2a7e219c4bf8c8d15fa2bcc859830314ca178c42b50b386ba3b6c57b8aa70fa20ac48fe8e5892ff219c47b88bd216621acab28ae315ca323457e8aeb15d215945798a6512fe558c57a8ae7106e2a9c3ed8749290925fe1d3835d132229ec1e8897f111155962f1832510b554fe572956510ce5144aaf88f72a7e178ca9e5565aabe23dc4339564aacf0cb442d5565917a21442f18ae52a7f534c5718f5315d22bf4562953f150d42ce45e83688ccb09c441942af86ae0b4c2b2817300da0c1c11d820721660e941d1896b12e6338469b8a05131e19941ec8bd7055e419aaafd55f15f5558e4cd86e515e955861968852aabf54ec47b886715d2557c5848e69162e2c14333943b24523daaaafc86715d22bbc3118ae5196a299c62c8aeb100e2bf2aadccb515c955668498a66aaab49047a98b2115a654fc5c4552b8c4654aa816d193205a33faaa6c32520c555161969062a03b23042f1901caa87116429984b6aa8321949c74c73861631ca792c2c9046a08dc0d1930b1e4a1022a9fc3a7024551ae4548852a1cf2c345a78b7f164a2b5c7cd8a9882470c1c03690e71f9d016e02d82fb05fa0e74a35405b80b6048c046553d865a215aa9ac86b164d54ce4358f7c9f370b4c7cd55319a0e42baa96cb0d173a2e7c5bf8b250f1e2a64886907b0f3954ae33392be9c1b2bf45738aeb1c1a2bc2a90c5031065546678b80dca88f511c5a948f790c223daa8bcae1168a2b0c4048aa2aa0f0e9c11d54d5a23a2c32a65cc810b01530e3be825ca97b0c2c54350f1a1e234b2a5dc29d03f152de5d587d1176552ce5c787d1172952be5c38aa1165a2b7ca66823aa90b521457554ad8c6617542c94a47948e1c6247bcafb10d623dc8e3451f8a3e13ec2ae54a788622d12a52c27104e60bfa47bc86b11ed28de04383250bba28da4c3c8bd0f021e0c010832b030e178c07286d92412056c4c34a13836e24fc5098c189a1b10c417d82f900c206ac68654a18346003a69fc4651a7d52760b980c49c1b199c706549b8c6617540688592a927002c053549196d61f6c5b1548f967a1f6c5a2548d96a21f6c5ac54859442521247bc8f7018152166968ae6a8f709c413a84049aa335446f854798aae3042a3bc52909b951d65c08173153551b68be8af6a8d709d40928030a8cb2ba45628dc1150d5176594835715b50ef601e83bca8b70d5c0cf545982a2056c07254558f1221dc95a87b706ba2ca21f0c31b07c1513e16183fea89b1ff41dc889ea887188c5a7543d861a290aa1ccb0d160a2c04a1d8dbea03f52fc9fa87ad203d50c60c286d6a85f0c9c2034ccd81e6333415a50d19d5a227a4fbc3b913ed28765a18a1d21a1506e353941aa85b2da4a839425963a32d4582541da1a22d0aa0dcb21196a2c22a0bc079001d030643380c09f6b3ed48414997932e4372a0ac297034e07e2a08c0a1001d040608081f8a773400c9ec93b928415036299881aa70707ac9c1536398b253a25c5cb9926c62e2a095c12902560beaa02ca89151632d455053e7809601ca9f2c56b00e14f662ed9206a76f3ebc9db88cea6a70b5c46b507d82be41f298cc2d3127d4b061c7888087674ca41d98404a0cb2854670906513cd4ace004808ca5230c6c0e5822ca4970b84a25524786ae0c241e8524196120b4c5695237958e3d2c56451a18c5a468290fc2c90636230c6088400a39707049f9519982fe1b1c3f8946ea26f0c9c0c38408a21b2c3465a8b24a1a32c0465a8b188b3f0ea42cf4def80522fac4e58deea15b1f9423487189bdf2f5c2a28deea09b151435250138496) (ReplayFast.packedGroup 6 0x592e3d987b511e95926555831715153d4e7a98ac6a85f05eca1756478ee237cab22c7610e5537460798195069531963df8dd118c9590e0d381f297fb2ff4421564182e22faab1fd0af034607e2b1ec0f3069558ee5bf8de716f958e60e7870cac6f09b41285635839e0c8417c56118eae1d645564a6b8862512a04dc09b175258445c7409b94d6026c55f56338e9a2ea4afccb8f0ea22cfa3a6d5f90e9a2d02b13ca6915c62becb138ae4abf31d2cafc56319bce2bc2b17c705039a00c29c9d2ad272558b636f8d68ac571d8c29456298ee2473a057c62314ae295452f8ccf18ce34dc5028e8f1be2258484186a50d4e14340575627a9ce32d2057c13b015e4612b12c6232825588e5bf8745166d12a6254882cac432bdc39f8af29ff71ea47fd55e78ee6579ab0fd49f0e055826b048b3b0eae2e62b0ec2c71055035620280d50801586e0968404ac334c844205617858a09dab0ac76b0181584eafd8af8ac231d4c55e47078efe1c1ab07d4f715893d761938f5c89eb13d427786a4a93b11d421143f187e20fdc904428f95de2a1ca4e8ae4849f0a3c1274ddd9bba279ab06c8fd234d091e12387a2ac17414c4164c6f8bae31bab04c73f0e8a2cfab03c2c5039608dab02d5ff15e5580e2998bf6ac030b1c51655ff8e721d1459c55ad982256b21cfc403073e101aafec1c70e0957ee99e8842abf31d5c59c55f7999e57d6af9883e8e9b1d345c855f395ce1d4457855ef85860ffc10d8276a04f57bc578453b8a76409aaf8c2c5105957be3a88753155957b62ad882cabd707bc9cc55e988ea12daaf3c1ef0e5d57960b883d2abc722947f8558980822f9cac4407b80f6165a5e2c5dd064a2f140688856abc3176466455df9c861aaaaeec5dd1a49547ea8f8b0c990317646404c3b8ef630ea8e7c801239d576e2418528abb31c1438181d3005e113aaebc8b310a157561928a0eaba7200c23e872aaba30b2c4165583ab06214aae7cda9008138e671c8886ab9b2baca2285a4ab9714ac297872aab93178cad555c7852a0a44396429b852e0a6c396546996b251a45b555c58e5220b2602c52919e6301439655c380820b04ae0c7f9105556fe45a8caaab7b2d645a28ae115862a8c6398b94ab771cc4395829f101556e63b881ef0e6143068608b88a7ef2d345af8b9527ee2582294c73117ce1caa293c5290a4e1caaadbc72d0a5a1cc27d8c787065a3ec2a47d48f167542ce45e8783216556d606386d29bff37fc5c64f25917a1e0c79290b3003d36266c48af0ab670a4441542bb85760ecaa88c32b2a2156c62f18d250f1621427e8cfd1153956be84783d2ab5b074417f55ab865a3d82ad4c06d05d95236a468b4e9def0ca445f8ef6a83707e411a54058c4650140b9941aab4f1e0cac952bb8c464aea64fc355193d56964198829052a0b2aad1c6a702e62a1aad0c83918e554c63119530a5771f2c3d692bb1645567e3118ae52a632a1c56295311b754aee6dd92bb0f95567601489a5086d566e25f84bd0a02157aaccc3251a8d565e3118afaab2b2c245a58b21152a2b4c1ab8206ab270cb46a355918efa0c8cab1507ba0f62c02525cb1716b22e2457082d31495563e098809083b7076c6f5558d839a1c32ac5c41d0e05562614a8234ab0f1734640c78710a11aa635488768e4332046e04415882a1c82a59cb95296637a2ac2c8512b070cac2f4558193aa370aabfc8a51d9934e62b28d38aafb01e404f805eaaf753a457e557983a21c12abbd1f723f20bec0e88083006155d638580d10e093f2616a8fc8aae72b9ca268af6aae336ac2af4d1f88ce347aab7c66715f955b64ea946482df05bc353401993aa24844b78018aa7b17943c3953c855720f443782aaaad7304420455698bbe281aab3c77d19194a1e6339286aac7073c6ab9561846e08cc14881f8aabf0be40e883c8aaab12b4381553f94f634ec8634ff995e23fe457b4f1986463c62a96c173223d545e194878710b554460c385e3241153d63c19566a9c311945734f2586523c9488554af8656214a7abc32b0bca3d5aa34cdc315453bd61968ef4a8cf22c43c19560a89b1e042f28ea2a87f0b0c0e690aea867112401842ab85562be29e8c06f0b05478e2b391e282470db40914f438fc63d0a632c7bf18c94f2e4419468a74f1a7c003534786424e9a98cc567268d00661838018a0d3146c8344f2591863c92651c883194540e62b29038a5531b94954520b8cf2482a05fc883017d43a623490e8930f261c80e52c182aa50ca66bc13119ad497683193d08dd31ce492e401785ba005a0f2c6e903c9393e39e8e4ea5371b949e54df78c1e37da824c8c3209135ce3b58d72900f0ce4403529185864a428fdc2d329c1456e186915aa2ff22e49605145915a5132873c63d0b2543662959466a17b16448fd441f883e45fa857c327253507963ea81e50e351f4e3e98bd6911f0ea43f3888ea13b199c7815085808e090a155c861055541eea948b3716322b2c11d8a8c84070e9c72c820329553e6e22c90d89e431a9c543817315c938965518ae104762cba525d517172928b64198f590ab525fe174931912d50ab6a698ae315ca2ba45628aef210a2a1a155c2ad0556172447b8851117a5442155c2ab12fe219c1948a4a932f32d483d914492ff2bec435886715c62bcc5778afd15d2188c51642ab95f6)) (q (ReplayFast.packedGroup 6 0xfa43bf948089431a4c2da43e7864e020c0c8c1811ea1033604f80a301420174193801b03220f9c23984b9277e017419380cd1ea2060496b40cd864e020c06380cc87cf003c0e09383008211dc25c854907cd064604f80a30142033c193801b0322031c0c084a100824b5c21d800f03824e0a250c03f2622003421d81f907c34a440184191813e4ee41f4877f290610943c380cf014603043c2873500ba0c9c00d8f5100c2020c066843b0f1a06440e093830082359476f93df07c223141058403107e0deca25941f1abe295441a85670ad229b45bc8b75276e469a1f0c6851ac5027e02e809f010e165c9ec850507c1027e06783e90f0e03043c2877f0e6a017404983270036027c9048163030e031c6bf839b84160e6c5a38b5516922774853439b84160e6c5bb8b67263a197447490a6873720fc52a8d3727de5994993883f14be281452a8d3714ae319c1e690a708b22de495890a31df21ab204fc3e90f0e1dfc3c28735019e01740498327003600f404f815b02f63d4404180cd005e0e6c22c84a1094e121c21086cf0c9e08ac76f93df079a4e02327c8f70c9e0e3443c84028d9f056c28380cc8737056c066806107361e3421d93bf09710e6e0ad80cd02ba1e1c3bf87850e6a024c0068d211ac60e6c25c8533255a140c367820b1c8620fc52b8a5518ce34dc8e58b47214e2d228e5d25f2cbe160a721cb5516ee2d9c6bed0a71c8637da1cdcd21001a024c1cd8d990d9e472c1aa8d7ca4bf159c2b28b5a9ac7154c25c8d990da534860e08455871a4fca1f4c0cf00ba0c9c00d83e9007a028c0bd878f24be115400692a288ab0fa402e832702f63d443c6801b019e020c22a84bd084200f405189832ac2072c01885030d9e056c17b85531a42116492f878f012633246b1914b90ba359643293e29ac72ed48a58c3f9f1e308e42f8c3e87d3033c02e8093064e006c6118f512cb2598c0c381811992358c02084771f1214b429080ab098200246bf956103f2072c11a803105920ff41f48447113e452a6b1c05d2cb2033c193801b057a42bc11a81c1273e02840644c23819e0174193801b010e01e404180c718461e3422a84bd08e602aa611c00d0382355c6b18041015611dc95044558f1a10ec608803105865972067c05d064e006c3b99667019e010423c9659097e01e42928cfb0155033e3b9832700364ef402e809f02b605ec0078f5108ea020c25f84bd0a020336608944f00610176193801b1aca1dcc9de805d007a4f34b308c1080bb006c1938d650ee6599c61180cd019e173c2ed85e10bca010423c805d1822115498a830088ab30443b99667008211e48dd80ab001635fc22a84090976153c462405d9aca1dcc00d805d251d599e0f782bd0469598604f9653001d4f360668d650ee60c9c00d93bd019e0c04b2d8041013e056c00783ff08ea4c5610c8730a51f11e47c1c549097501760668d652376308c3b9832700364ef406785cf0bb617842f2843b0a0a003cb2a805d1afe0bec1cd877306aa0dec947823503de0f0c20388c5180e3e0a947c09305920af46be80412b96182a8ddd1bb2799308e6b287730b9e176c06685e10bca024c193886718460c048578355071a30441648d7d237711246354d7dacc24a3c5c98bab009a2eba611c5cf1aca1dcc193801b277a176c2f081cf262a0d541c68c23057a08648dd4c2390ce1dcc049823503de35f41dd815d26da2194611928fa51e29b469d93ef0f6e59965ba8b83214e2d929f7cb6f16fa429c5af4d7da6a235f298ac0cd064e0bea8ddd3150082027c8dd800e9acb0c9c0668d6505f53e6e5ce8b93175e2d5c5b48b8716f2379c307865d1f3535966b2886700360c9cb3180cf0b9e176c2f085e501260d541c6966527de0b244568d8525d2349c1dd8cf2a7df2ed49f7566590ce1cd43c293efa7de598652b8a5514d234dc9478b69170e429c5bc528fa56221da6b2c01b064e0334b3185cf0bb617842f280931aca59841808355071a4a3ab31c77f0f1d4a3e5da8edf04164f7c41f8a5714aa29a469b928f0c4621dab30c327012617942f080cd0bb6173c6b281cf1afe452a6b2c0cf064e006c164878525d242bc0d1965d1aca3042a05c3271afd35960e785cf0bb603342f085e501260c9c00d8d7f22961e142aa8d652cc1452e5da93811dbe082c9ef8565107e295469b85a7251e431c8a5940aacc307040e784bb084a35fcb3082c9105a08d414f81f8acc32ed49c08edf04164f7c9f1923b10d6597e958860f16f15976a0d965b807e00ec15e823519e60ffab2cc32700363d4425f84bd0302140496bcc11274a00c26b2c32700364b5c050847708e6028c0078d6500814b5e193801b25ae08d485781a3273f07e401f803b2cb14b5e22c80932cba0ff496b965a987f2e8c9cf8c3eacbb024c6f9965b85920c9c6bf8c8d176a4f7c9c083cd1dbe50841f9925eacb3121c00580aaacaf4ac457d47ff8ffe4f8ab2ac09f02f63c52b29c475278145ee15383a322f549e618782d724f13e6e52b8a5514be319c69b8a051bf643f435284251f355946292852f0db1593eae3882ca94f0c7c7c0530f81120c942ee930f01cd0a56b268703007e0a54a538828ac9b1c0c7ac8833294f12b482951dba74216da6a4cf6b1a92504a6d3c8b723b52e8e5d38da7174544065ac94a71729042e09c810b2201) (ReplayFast.packedGroup 6 0x33c030832700ba027c2f285e10bb6173c00d96631e2a058c1f8812103562ed41058b9d17262ebc5ab8b871f3620fc36e886714be2ffca078a050afe1a9a105c01b064e033c0309663013e17945da85e100ba3c540b185db0b9e0f9c4338edf27be4e04105883f0c46295452f8c59140a2e2ca5994890d4d0f9e00d8327019e0184b31809f0bca2ed42f0805d0bb6173c78a816304164f7c41f8a5f140a0f9a1f8c7350f0a030410593df107e297c50283e716ae2da45bc860f1ab10f9e95886a71fa62bb432e929e873710ec02084711f050a7617d80cf00c2048410c805d064e3c5400d966307ee040414f882b29e5048602e83271e2a0c041f990ae819f32ec02e801b064e033c0b180dd00f2027c2ed85e50b9e17840908459053a2ed476f93df2702082c2b2883f14ae319cacb8582853b0fa419382c90f0a4ba406490af001a5282090c0cf02c6027c2ed85e50b9e178400d812110ce0fc414e82c9176a082c7cd839b1e4e2d545bb83e716cd0fc639a878504160e6c5aa8b7716ce4c741f3c65d1a710e6e41f8a5714aa319c69b91cb168e43f45a4429d853a0402090c5cf0bb617842f283270736077409082c925d104865da8edf27be4e041058565107e295c52a8c671a6e160c3508960819f027c2e785db0bc21794193801b019e116425584a52cc6048416492e903ba0e6c4568ebf02010e6e1cd8b6716c20f9c5af439b87362d545d78b8527f6188c69c439b87362d345a783e78e72379c62a8d02873715941cd83e72c7615941f383f113be319c2c1950f0c461ce45c943f1a7ee25846f38667173d0f9e52b8a5518ce34dc2c193f70e72543a1cdc83f14ae297452a8c67144634dc2c193f71a06543a090c121176a219c76f93df2702082c41f856514ae29546338d370b062584311940e819f0fa41f380cf007e027c2e785db0bc21794193801b2cc60e6a1f4c05d064e020c0c08f1487cf0c9c00d9663003600ec04f85cf0bb617842f2839b873604041cd82a5059204845da88671dbe4f7c9c0820b107e15945c58a5714ba512c6338a41084a160c25d94c10c4614cca5b881a82030c9c00d963f0469033e04f85cf0bb617842f283270036033c03c80412cc64b5c15e810107371e1406081208203010411a8be7052e3b9c9c987a327d5033e04f85e5019e04040608041053b017400d832701ba0af4b2d82f7215d040604f85cf0bb617842f281010efe1e14090410180360c9c080809f0b9e176c2f085e501921e3c09040c9864e006cb0380c90061033e00d83270202027c2e785db0bc2179406b966325ae033c0908785019104861058bb5053a20fc52b83e918ce472c7d340cf8bc2173c06685db0bca006c06080c92726003c21d81210a0612ea064c01b0aaa12ec21d800e813f0174193801b01c6360c1f38f5d00c2021c03c816302f6027c06783f10202032422a84d307360aac06084a089a70fc402e8f5d02f6006c19387732cce01021cdc39b0943260c25e959b0a02581c018439b8efe1e143c3839a88ab017400d832701c601e40678f5d02f60fc408080c9013e058c043806107ce360c00784750842115426987870941134e02e8f5d00360c9c071807907ce027c06783f102f60404064800f08ea260cab0878f039600c42aa94f288ab0aac0608121255e260a064c0c90b750fc6067805d26961154067801b064e01740718079010e3d741f383f1055603042d182c30062152426984c10a0a04822d1c45500ba006c19380e3010e0aac060807907ce08d485781a3001e072c23893c1006111561f3801b0ee611e425f854900620ff60e582c3215d0fc601f805d1eba05ec193801b08aa1e1c78d83f107fa4cbca0d4455813e01747ae816300360c9c0718079010e01846c184a108aa32341cd4455864e006c164854f046a42bc25f81a308e2003a1cdc20b176a0a7422a839a89431cd43bf87850736082c14e8455907e295c52a83e918ce34dc8e58b471692168c87e429d96aa2ddc5b3931d239619744e940cf813e017400d832701c6021c03080cf1f1214ac29187350efe1e143b98787018212e4212829c87d3295c52f8c67140a472c35392b116ad0a769ef8edf2896159c5bc8b6f0f6e2dd2067c05d1eba05ec00d832701c601e46c180cd0202032400d805d1eba05ec6c180ce820307049c18040819f16e4066c69710ce1a6a04fc01b064e01740718079010e0f9c690800f071a3d740bd809f08e2010415e8861019a4ba414e8d70819b017400d832701c601e404383e71a42003c7ae817b08e2010415e847308ea11646c180cd077233cc7c78e891f62033a066c05d1eba006c19380e300f2021c1f38d21001e05ec2388041057a11cc23a8459071a360c06a88a3116a3e3c06681cf019f2ed461140cd80360c9c02e80e300f2021c1f38454813f006c193805d01c601e404383e71a42003c1c68d83013e00c40e59291058642bc3b98100813f10ec25e84b90f0a4ab4211405d80ba027c9dc80a101460f9c0668d21001e11cc97f805d019e0fa43c380c1013e4ee41f380cd01423484007847310ba0e34051801b0942010434c82bd117644da250c03f0a4607e425c9291087600c2066c0cd0c9e027c05180a100ba0f9c193801b09421b3c15e829d045a4a440e08031001e10ec26b867c8d9f21b41e144a18772010423b84a08c9f))) (q (q (ReplayFast.packedGroup 6 0x1da445e8df3190a21442ef8d9f0d2f120c9ac869691d31da445e8df311d2367a4e9c20f271d1a86350925f168d260e3e4909091ef29e484848e98ed2083c45e885310a217546f9956500b630d4004808d271d21365b78b790f5a2dca424d0450b0a207e5a184311725023604682ff072628c42ab95a4811b0bcc04681311101016e02d87ff839241c234bc7f71051016e3b4805b0d2e562c7d446978d2e016a350d25f1dd5056621f847518d60562326ca9116ba381458e40fd965a186458d405b8ed2559c02d80fd10a2056435085d90bbe1932350d3590906063c0f995b68c9b1da4ab380fd02b221446a5805b1e2617a20c7d5c71b2d05666ce964481fb22f445288b100b61da400795672af230d407e803d0076063c01680f502b255f40ad815d03e61cb439887ef28ee120c12887030d9e127c43891ab1b4a0c0c306878e831f03f401d803d00b61da4ab3957900621c0c224928281fb016c3b495672af230d432686a101fa00c43818449031e527a394c03f05951a8639695b726ed1936b2287f72c5503f63b4800f00fa00b445288b100b6559c394864d064a07cc054803f0536017c07d80fd09b61e8c438464d80fa559c3b49579186a0bec092805f0c9a5534054464d8906063e01f864c80b71da4613805b031e14a40208be708f6571c350478f95de2b9457e8afb150e265c57146cf870a0d4a350c82d105622f4829418faace00ec0f9405b8ed2003c61a872d0e621f243fa87f908f64dac05280ff0e06016c21286a082b303d4a5c40ff8d1217242db405b8ed21c0c23d8c272b32559cabc8c3520a65694458805b02b246aa02dc0a50b8621342d7844f005a063c0b080ff00b51a8605295992ace0e841df83c102be055c431886f0b6e017c2e496570d422e245a58b6d0ace48a444446a180c20ce43508b4517662cbc7688b5915862a8c009817314ca411494580c48d43222453d8a7f13aa28142c48b1b16922a3c0b992848d2f1da438187f9191a1074940467d90a222f45774159a0e2309c0e482f5001e0564294804108f61fe4ae3960a82b302940ac85b68c6f1e0c631457f8d0e1b42250c5491a2a00f497d445b90ee13b4087931a843f087c32d84a12826183422d903c894319f4539421f8b86087c03085950c1a352210fd4d3043e26444b78ac515ca3ff4571421f9ed629ec4b7821f299a464210fd4d3158a0ba41b6836315fd022e2bf88790d9e18dcac9857f1142170c42b88b30d42087c63188b509423e3475784ab083a1144016808b24d2196c431885f0d6e1a5c76544ab8b7216d40ae84aa8d9f18dc367844d088a1e3c7578705039a070ca6d478f9e8e1922269c4d325f51b3e31b8f8d2b1a1922350c6372b26170c631857f116622d445084a110be218c57e869ba96a424434bca810cfb239c327caef158a2a1c572919315c513762e184dc8c6f12843be8ff881a3034487345a3a9da00c22a4c5c30a9115fe2e18c81192e2154aee877d0ee20c8c26ec05909ba152631b8c0c89bb170c25584d3807a057468a933e89574bec05385950016192c22844a18f0622c464b40598b2e4e1c02c800b181a53942dc421fa35e31047488059014a448434c8f890a5e087c9ae407b8bba01ea238c36d06ae2ecc4318b1688db1754aeb446391620a54516888110a609c411183ed0595115600681a31fc10ff6381884911010fc622f846317b10fa645f8cd282df18540b743e7969a2dbc3078b7c87372b545b78b7d0ace183c95342a78ea2477a14ecd9b229109b649e82d50f8e1bb44f3420b8ee2214a0eccbd3010e21fc51884470b3505b621081218a4e137206dc3d107a60a9c0b640d791ba26b42b290830b4a373c001846c819f50fca1940c99e1200c204fc475087e12ea03cc01b064e599c02e82c9278a42bc020817b00f200ac1368275039a57bc204945902b6176c06e808f25ee027c39484a52be1027e25d881f1ee101e600d805d05920c9c9e290af03da01e401881d9013e528421f9006813f0c9c03b965480f300bc2aa81d90892571425d405d864e006c02e83e9019e1dccb3393bd01ae00c404f82c9278a42bc06d804102f6037403c80c908ea528206dc5550fee20b204fc09f0bb6036c06b805d019e006c19387732cce178409080792caa01048dd8f1508f24e4c1058235053a0dec85c839b0f464f8a1cdc01b019e1dcc1939667024201e4b2a80412376036c3ff429d864e048403c82fa84170fcc17d4121819e0c9c00d8773277a003c1f480d70062006c06787732ca5036e1f480d70062033c193801b0ee64ef404f81210416502c03c800f08ea10ec25d40d7819e1dcc1fe40cf813e173c2f085e5019e048414e877f064e35fc0608735071a0c9c06b80db057a0ffc1dc8f8f0735036e06b838d064e036c06083e71f1e1cd41cdc85f28da2e8a06dc0d7071a0c9c06d822722ba0ffa14ec0cf02420e341f4809f0b9e176c2f085e5064e006c14e82c3057a00c4a05807901ae3484007820b08760e6c25d84592c720f9c5da8861187d0f9e45183bb08050a7606783271afe42bc0e08327003608d4067838d013e035cb2d81f884170e342f084ad094a4ab417d8423282d04861c683e9013e176c2f0878510c237648cd85030ca1033e04f85e50b9e176c2f0805d064e006c06780612cc63c540b183f102420b2414e92e88243) (ReplayFast.packedGroup 6 0x16c046867d2356578c6e98d9503ae19a43268b2f16d656642e68aa3220205cc3538a0113fe27545348581196a159c40fcb1710de2dea326c769186a016c046867d2356578c6e98d9503ae19a416e864d13a2319c4ea8c5913fe29b474786a70d4a21dc2798269103e50b4acc9405226a0dda40fc769186a016c046867d2356578c6e981d70cd22754536887704d227444cc8c5910de207cacc886d109a28742b385fb09921eb43ca8b230b3e223250ed475164d207e5af932510da2d8a326c769186a016c046867d2356578c6e98d9503ae19a440f8b5f143a21bc9e191cb0862018459982fb2baa0d54717864c943b2c7495f8b04903f1da461a805b011a19f48d595e31ba636540eb86692b32173450e8589103e01845c98a78943b28744378c9f08622c8c54b8bf116dd327e58c8a8d166a2fc60b990450d4e01844ff8b93993e0bea50ecb9308622c64546952d14392e4e5918a972a5a1e2240fc5810ace3dac34bc86f15d919a65c38b2d17662da4acc85cd1542207c0b986a7140227f44ea8c590b023d2c2b38b1510de2de20ebc05b1ba636543b495e30cfa30d42ce8b932baa19a45968b571766075c40f8dfb13a2316469b89991e96258458a845910de083c5bc9219174919a65c995d50b3a016c6e98d950ed2578c33e808d186a19a466986968cd3023433e8d9517262bbc056870f17e229b45338a7113aa34ec62c8a05213637a467f828d15d219a44b090a31d92035a5f8c769186a016c33e8d951ba62e4caea8d21297e083c22c8bf1283a1e2495f8b1b12c210c46cbd27d13bd2fc62ce8b0b16022c0ca1d8bf09a431da433e805b1b2a21dc1aa82fb00c221b47858df11a72274422c8c591a412e4e0468aef0ed230d4572805b0cfa578c6e98d950b3a51145c98a869b2b023457791ab0b86578c6ca956f15d536566e995e315f62bf43b48c350cfa494c790805b0ed230d44fe8c591ed6358e57887ad1ab321b457a4d21910e1f243954b5b9eee2eca424cb5d16d2184c5ad467d87ce0c8c6e9808d00b62bbc57d86132a762bb21f3c60d011a0f9c424867d15f62bbc43391468cfb18341f3884915f6356433e861315da18341f38d590cfa358c8d583250ed230d4046884900b621ac4378af128c6341499186671a41358e30683e71ab219f430991ab064a1da461a884900b636847578f8d0102022400791af1b5245ac2288c27005e1404ae782cb105a1fbc426886f0d22531233ec7690cf9357e4378ae29ab31da461a808d0c1a0f9c42485c300b62bec57786131ab23e3c43594371a0935662ee8aed10de21aca318af115fa34864458a810f5a239c8d44bb5883a367a424c769186a374c458851107260bcc51895a50a021662288c8b111010f9e306808d00b61da461a8bb51a421444424959910c2374c82388b110c60f9c18185cd11020d541c995a50a662ba43078b7b15262c7c5838ab3166a457c3aa8db09a43219c42e965698ab144442490470b9a374c181805b10c621843b49599011a30d45728aef150e2ba4130caed0ace05cca3182610cc21a9c500892793aa14ee2c08ec115e109865618b171b2a2d1488080130b02275c4ed8c671966357449388e713fe41d4867917b04c2052429d48498ed21444acc801d011a016c61a8bb51092595c57d8c55165e2d645518b7b02e6159c6348cb5162e334e4368d0498d32d645368a7113aa28142c086ad220214cc70f4c55811a595c02d87692b3230d462a8a8b16462aac58d8b1f0ace31a4107954698d3116423d8b1900261d542188c6898ab1da4acc8a870ed25664532808d2cae016c4cb8ae313a721b49c748498ed230d404685112b3221bc4248ae514ca1e3a424cbb5092a2bea288c08d15de2bac3b48c3500b6274c437808d1f1e218c62a8ae50d42334c5748af115f62a1c57695d510922b9c67f8de9086240e414683ab0a22428c47e89d524b5334e3b4805b17662d6455195d52202428c68289d11c1e083a424ca7f140a29ec69d89d5011a595c02d86a10ed20c94aea80210b4e1694353809308b2058c10780dd00c22134424938498ab274c437805b10c60234b2b8769186a1a847c78bb515ca2e4e57581730d4e27f462c89ff14d228044ea8af115d22bf457d8cc31f5a1f0c2cf8cfe93a702343b48c35288a274caea8b9310c22bbc5438ae315ca3e3c5758ae9187f05cc57e8aed100e183c7244b938ed230d4046944513a657545748bb517262a8c5448a8b152254ac5504bb5811a2bba5c9d46317262bf467f962714f12e4e5b4950316d62c745828a65132d274e046805b0ed230d45c983251ba6274c5c48bb316b2188c34b49d3976a2bbca31866719fe29ec69d89d30b492ed65b48b5f2a062d1c5998e9f28592e4e046805b0ed230d42f490470cfa46ac1818b9316d2540c5488b6b163a265c5824b939726274e22c89d297272ba4a318afb0c461a5c3338cff186e258234bd101165e2c5ca008d07196902363b48c35117a55946f9885110a6175434b800b172602345da4bd38ce225825dac769117a37cc34b800d17a61fbc5da4c23a16a219c3504bd380b64e3a5dac72d03e62e8eae3882a97271a5c3b488bd1be60034429885100b60bc417a81d5294a20ac41987ef0d7e22049c74b8b95e2277636f8af491d32b949008afa8d2f1da445e88510bbe321434b88e924ee)) (q (ReplayFast.packedGroup 6 0x227a7f3cc471ed53b062f0801b1d813f6e2428d1500164e1a7ebcfd702a535de0d181f29aab1dac6bb4d3d810e34b62eb916c99eb42ac61b90d4997b19c469e90aa943b4c4c9ec448ba40e400c282848a92a706c4000913f05ce04647f34921965e219c58f48df8ea220fa3a0c887051a222a22fc7690ee209721adc32719790bce3be946a81031dfc5e3404390c62b8c4598afd15e602044308af115da217c36e8ecd15ea2a9c39e835b0f02010c57485d50c8645b442a82f30a21010e573808115e22bcc39e8afd0fb61b744598567086206bc57585c9008640221adc851190a177c2ea8aeb288a53841cc4081916602043ba95790e0a214c11582f1110102064308aed15fa2bcc57b80810fa2217c6aa831f1bb62bd45738a1d15d61b943a08ae9035f19c490a408195fa2bcc57b87d11166218c8488a7b1442020442f8af518962ba48818ae719ea06bc57540819166218c5718afd15e62bdc3e890911502239c53d8a2128c61cd43bd877d15ce500c1ad8ac50e3234b422c8aeb0b9206bc7118ae922da16d42dc80810d12029a0d7c8b310c6122457985c910a21cd43ba885d035e0d6e3728fda835f2bdc2e48ae30af20aac576856715e62bf402187d10e32287c5118a7d212237147e28ac480872bf445988550606214439a8ae715e6010c57887750efa2bdc55387d110c62b8c0d78ac5063e388c5728a871dba29ec4a98a211a6645c47ed879123fe0d6c1ac87a926e106be459886315c621443be877504b9010e5798ae708be11642bc82ab15da2bf4459885510a2159c3788ff910c61e0c42f8ae3154e2bd43ed88df1166215442f8af510a21e0c553886315fa0c0c39a831f1c462b94a318a87002616d42dc865b0d12029c448804314f6285c4908c190f5e433c0d750099bd6287c5128fc5136e2b1424b8e2300262a1a46fcac518e632c446f43998ce20e627fecafd23062baa7a7c75b196635747038f4f092d3f8657e8ae511d2518c8fe90908c9b19c46a2864c98771dec505844b187647bc26086c50e2d3f4e45388508e6f2bdc578873715e53ec640a83d89f5b1724aeb4f93963e3e4c5594fa7a41e2b3a7cdc31f18e93e262188a8c9f07228457e4f779f12566a793c60f1c32346475d437985d60b9c08c826906f13c8627a85809e37004c5cd4f0b906e0b5416b88d7201a24043f3871a93c3174c4f04f09836215cc4f34f078ada19c47cc85a50826133a77cc3091f9d09ae13582309dd7426c8374ee78c1e159c3084ed182d201b48894ec18ab21e1425f4ebf8456220274fc8bb11013a2616487851dd1336e16488c319b532c61698cb09c8715b43388e549c5f109c46b964a9c1f17641f44db19b6221520ebc32303ad373e23292f5131536c642b8783119536a628085050dad36963208f069b3f11ec395873123660a7c5f14d9d999e57ea6cdcb590c462eca412c82b104a20a26cad5c72b81362e2d9815d0a513156ae5852902ba16e251fd1e3110d22361aa904e8cfb19f462a418d8b860c949878087111a038c07388b5031926ce2a0874f24aa41d44dc89b311ce28fc99888852069342e1d38d0b1cd646fc8b34d219f52341697c87308f3342c486680a3180d1bde46085df2a2d0a765348c670ace413c2c08269023213dc47888db005224444d28a350f321bdc03882df1a0a0a744f346f78006012437b479998ce159c2c084f713ca10c421387c71a0a01c4024804713ce1e6498c4d0598ce160427b8bf304da233a669c6670cba327e57e8c6990ce2bb20b8c171021e0f625fbd00914fd2fc6309860f15f62f160458ae897272bcc57e87d10cc2221a5bcc7d10e82274c33388351ca9287646085d510a9274e90b8d2c911b17749878bc52006481c28286548f3b3ea423f916f0ec6391c0d1821b2bb10f560468aef07aa1e7432d8afd03ae0c8c0468769186a229475187f5113e35ec43483bd180a00ec41484a5105620962ad802f05951e763ce81d7064a0f54551805b152e1eb44328a9a8f3b1da461a8ae507aa19f40b986a713fe29a465a8d8a8cd321a4571464d9ab23daa1eac05b10e6274c0eb8325060602343b48c3507aa2bbc334864d15c519a633e805b0ed230d443594be8c9b29cc4738a871106518c3ce8ae487ab075c3b48c35064a0c0c33e808d15de0f545458a931512198495f43d587aa198458f8997160d0f56aac887311d221da0ebc67d011a016c3b48c352356578c6e98d9503ae193457788251f1e19a4acc85cd003e2ba4446866115262c7c1ea8b06911b2cbc5bd8aa3162e159c0b98c691969209602d95e31ba621ac6828dd315f621ac3b48c3500b655243268ae30ed2016c046867d235636540eb8aef0cd619b441295990b9a2ba42f98cb5074e0d745368a6713aa31644bd83d5152e2a3421885810b12396441c856b109b0d1c835834487ab1da433e8cb514e6239c5388a0514ce31641ae83a7011a2bbc0b986ad07aa14cc1528bf71cb12096575808d2bc6075cab78aee8c9b075c6e995e3011a016c437886d0c9a20945c34669976619845bc464d9a0a198442641d780b6374c6ca87690cfa023461a81d70c9a2d2c58d8b57168e566454781730d4e27fc5348cb51e1621b4581464d83ae016c6e987692356578c33e808d186a19a43268b211712209495f8b08904b023402d8b7d10da2092326c769186a) (ReplayFast.packedGroup 6 0x2dbc5b68b3515662a4c4048b48893f20e42b38b4d093e27ea1cdc39b29a6127a1cdc39b266a27ec2568b6d166a2acc5688a930d7e20224fdcacd16362d2c5578b03151e28346759192895b12b455a8b37152a31cc56944ad895a4d2c330860f0eaa10c42c08a1918ce06dc4ff901b15090ab642983031952518c156447195a2159c5664123971622c4429830310c6218442e82230d4230fc0918ae116d618445518b59220256f44fd8ca908e22cba091cc3f1162088c5098ca9158a218c4308122942730fc43086a1171622c4429830310be218c1118dff26c22a145478a9715062a3435f86df0eaa284a9b0c223171621843508c3f15ce2bc45628aa718e62ba29aec72d0e56077422c85a526e6278a61fcb8b116221442f4885d011a010a5c5c8b110a2214c431886110ba173489e8f8f17160c7c5748ae515de2a1c5718c3f15d52e2e458913d10a2173442f886310c2088c3508b8b29a6271463b8aed150e2b145778a2b15d14d3e01e803b1019292e11185c910ba292a9a5d07b16614cd65b886df000e2c3a997caa905a62a92950caa90eaa2c028d3cabb155a50ac55850d38c9e2bf2706caf315de2bac573846519a635a25b8d0d315a925ce5798e0d15dd0e6e8d3839b16991afe1698b0318e62a22308cb1705a62b82256caab154a2aa45419507155d127e5628af1154e2bbc7cf8ae710122ba2231cb610ce22dc2111c7751162214425684630eea1c1413881ab0e061094458886110be218c95088530606088c0e98295001a0cac1f694d3110218342c58da30b9a127c35086bf15d2532c3088ad90dca2b5a35fca8f15362a6437294ca895b118c3ba870504e21c0c45885d504562204950885304460fb40e995a5001a4f72231c7751162217c419882b0f92118c3fc87fd10c21c0c3828dab084a06ac43192a110a62144181964d190a17542f186bf0d4222041aa8c7928c6534c56282e712d625cc62c897b127e31dc57e94410b021614448806d15162a4c54485f52955118e45887751eb220ac419885f0e0621749508851101a12b4b2685d50d7e118a993c29f2b650a56b2682950e09406e5698e05159114be2e6876f08f6406c29791baa64b173484a876f08f6232c44c88570b764d44051832ea647061c46184089dc71ddc771531d85820ee42035319905a0fd44144a59806a296468e52dda5ba08aa98ac7c924ad4c460c3918d269d4b761c792dca5ff061c45c831d071a102416392f984564a4297bc1870bc21b6a7c4cf89151d4bd63388f4aa5af2cfc59e952913453416682872a97ef37b4330860f17ed4abe10d8704a54754fc6fa4ed788b23b5a638c65d18e1446604191189eef3ddc2da4e1f8b9a1dec70f847b22de1494acd4ed78f923ea26e9c77d1be533f618f9334893f1dd4838900719da449c256849f2c9a20a4398822704e21c940e944639ba622c43ba885310a21c0c382886311023b5c231844f19fa107410d937a9ba722c43ba885310a21c0c6e98ca924fa59346d083ed1b46220214ac29504e20b2a950cc8724e222c43ba88512af24a7cb26829505954a7e45b822b26ea569203ec07d001d4a461c68e9ea51736acad25049893a4f6a6e9c7690e0a22c477b9049190a449c3fc8d77250133f6851808d065e374a345c68b19f911f63818853065e422469095d908fa527a81ac75b20694a1619285e321d534ce45a8f6491c71d6c18882b106ba0e9c4718d32859b100c204829305994a0e3bd8ee499fb1a34020441f89064d6467e40758a5605740204045818603140228074849f20a44158551083e093c3d15281ab6e587c3984725801a0024a5087250e0949f63b19583187948c61b69230a4ef1774192808701c526fe24095cb267d144e08a918488670cac63a40538dba10b42198a210ace34043e8898b1336221c0cd8a7913ca16842fd80530a26235c4df87a5099d06be3b887830efa217c2ea82ab0e6a2b9c42e8eab15d22bf45768af3296a06ba934c8b329e5449659f912516853bbe777801ea4bf285c4ea899b18320b842c3525b8fa2460a1cdca9707362c8a929c56715d9486656d8a8515a62b247428acaa42f17548d98595221e01fa82dc66d2c1904ae095818a80cb159c8228581246a01ac032905aa42b1f9c1d68888a403230ca18470790d64bcc3d142cf859e00ecac4426b88961c1a0dfc1bf04d653c28ffc475087a12da83bc68920ed47be59f8b45166a2d0c7ff8b00a3c711fc8e5c5b50d0a46ea124c02f049247dc1a951bb8b72362c2da51b38fd24d828d7c6890b6e053c3694cb98e0a1c0c0e88cb8a357022432285948a53572c29451a9966e19845a251a7972a2df43308b6ea32307b40d44227844e4c523a6c74d107d45ee1138408a2cf1cb4adb880aa2bf2bb43078aeea2932bc40268af68be316f42db847b0be13e0645a8c94997b15b465e474d8e9a57e22d1c31b1f0230442d150b58fde00bc41684fb10da42d43d151478aae20a2889c7ef21cf1db477950d5a6520ed420250b5a1722412858c769295d428e2f1903ea0df2d5430c8b7691c322ec63c84028d2b11e47b841238d42220ca318eb115e22ba45728a8715c6048c183806d06ae2bec174885f12d6238457a46938d261a5423d95e7008141ae2c98595088e022401850478ba6445a050cc270b6a16dc05080a32b9e4dfa804c8ab0d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0208ec115023a1a9a0c6c8c11d7902ae2b686e5073101ee043832500424c3c03d80ab146e113452d8d4f05f902ae0c68e2280f749dc19285dd1c76053c03d9003015507d60d181f49717219c4538b750c262e0a5b7cc4f05dd11f661e8ef50ec642dc2ee8d4b08fa397c940485b8bca1dbc42d4b358ede14ba0c6c3250ba2481c0c686c91c752c1e68882e695a33f3c1b68f4894a31dbc84a8cfb1fa622849924a4b811627ea50cc08719cd284e5bf90c5171128362e1863693f7170c64b88570652232a4c3ca87158a0c1c572497395de334c575452f8a5e33ea096c4090802054409648b19346508a3aac47f0e551afe6e78aea8d3704bc13a82f7072d082e196820a8c23183c57645118eea3a8a26ed2b1244a36ea256d4bd154d12ae01e817f0d124c22238cb75153a2b6c49c8b1087fb22f413043e7a09e2ba21f2c98f21f50b3e867861b17ea247a130c8511f0a2152111d65715a22b3490c8adf1ea638b482741db96363704545405f8efa3eb457788630116010c02f82ab1a661df4ac980e9178a076c57b8ae515da2a1c5628ae717e228ac109cd191d09076e02f80e91a661df4ac98fad10be010c34d809081d31df4ac9959106463bba052c6611e0502467c1958680bf218c699877d2b263eb4045859d0086017c7d495b9181214bc42f93ab15ca076ca6985b50122003c9d7935110c2518c109944718ce3384aca822307ca2ba2048ce87007a2174add405f8086022c3be8fad2b2611ec38281ab039e017c2408e71003e0b3c1818ae929a602445438e1b1589024642e8ce10425017e23d808b0efa11fc38281cf275a003cac98fad0b3a010c0f7821b26d6082c84f8f61014a2284430886310f621e4a3194d3288e2b941fe8213089e319c670897d005a5654048822304c2017c1f280e929562b321f2c26120f615045fb8aec84c32c1c5818a8914562b1a111cd8f1c4a2c5a109c98f21a5076e75b917283ab2cb458d96251641048e2328a511b7d010e0ea83e702461e0c11187810042010c0ed8a3704261da4431847110c22bac42e83e50ce22bb20eac04303aa2ba44588fea83b71444021c1230ed22bcc130886308e2218409187810ed21cd411183e710ba217c75584ab28c62b9c0218afd15ea40f43ed8e8303b62bac22c85c3093d12ae45884ac87cf0754574426190c6048c3b48af303aa2ba41f386dd29a611c443081230f021da411184dd15ce2bb457584651ad221743388afc83ab11c409187810f06088c0ea8261055b15e415642618956098409187810f06008445891a5030e0caca8885e3130e4b740ae931089570754091876904c211c44308781044622c4431885f29a63aac4e28c7709563af45768aef0c1e0f9c30894ca8957048c42e886310be1da41118eab08e20754a6989e713be21843c08f8f2aa1075642e81230ed209842bc88610f021e0c11188b1063e0e3444082fb0c1a0be467186bf095607540049365234a25ca35fc6c325b918462bc84311f122cd45158aca84c32174091878115ce45d430881230ed2010c572886310c215e435f81230f021e0c1118a6504c11afe30883e710c611c443081230f021da439a88b11c462b944fd8f8f15fa1afc3aa49fb916225462f18d4c8eab2dfc5ae86dd08ca0e6469446bf8af2183c75d89d118b234dc6f694388c23048c3b48af315ca088c578812308e21e0c5538ac510c632c4571447190c2494c2388ae8895700bc015865122fd11c6430847109561184288c5dd0246088c4588e2310aa084c32d8c0d0b6a032c2ca85970c96474a255c1230f021da4111873510c611c44308ff515d6217c42e94630b86127c22c8af315fa076c57a449f8b6a16e4255815d25f6165a238c861116211c47fa849f159e12b618f8ce3071a0bec2c68510893f22c47f581230f021da411185c31d2e1372238c8b11fd6218409187810ed2088c16e84dd08c33fd457543e784462bc2109c22315e22174091878310c6084c57143e595c22e5458b8b2f158632c45cf42ad95e22b145538ae9150e31cc573421395ca2b145538cbf15f9048e11188b110ba2184431885f10a2048c2e1821319523b3457894d328c60e6c5758af515da1b7c907421390c2217445888510246170c2ea8f8f0bba1764429886304260c7c5768aeb15de2bf42b6946315ca2a1c5738ae302e6201c69f8a7f15e628141f386a68427088c5628af110be277445888510246170c430885d0baa3e3c42982ad0736218ca6983c50bb20c0c42f880f154e3e7c57a8aeb15ce2b8c57681b70eaa004c2b684711c1a35a44a889df0426118410b922f075a1ec41f24471942a338437f82eb084a01842cc86490c965802109c95114f2084c64488908737217457e42ad9162214409185dd0baa17642e188530606088c42f886310c22174156930d15c22e545b58ba7162e18445978ac30ada1b7c95242ad9f1e0e6c1568f4487374474582856d160d0ab688e9335158e2bfc95c8b0515522c245448b01254205cc00982ad2a3a221c3e4935c855b29ec53f8a171a76281437f90990b49048e458885110a6218c42e81230bc60c94a3390ba824722c442888530606218c430885d04462e2c09185c9055a3b3418f8ae904c32bb45438ae515de183c13042ad9162214409185c91716214c42f886310c2217411182ad14960e6c41c8471093e) (q (ReplayFast.packedGroup 6 0x2174aa0466f90ca3df2259c85d0d6a19bc43284b3011a4f8a35ac66f096621a435a85df0b92229c9198763063e38341de961e8967178c543866f138a578c1818769008612cc4348ae3110617242ea8c230bbe178c453886715d22b9c5628ec518e62bc24e2d14b096719bc43288690d6a17242ea85df0bc6229c919885d138a0ef41978a1f15f612cc57b4a1f8ec61fd47f68fa90436527c38449c58ec60ee46558fbc8cdf1724575886915c6220c2e485d51846177c2f188a726c227144d889df143e2174a84886715d22b9c5768a8715e61194339866f0b52025c6e98aa70e92004c24b8427201a1c7437293649ba707ec6e9877d1eca261c76249c58b9221a457188830baa308c2ef85e315d22b9c5438af3138a4d964328af4938b219c57689c51c5d4d86578935d008621949c8535d95ee4d463db91c121e3217c57d508790c62bea35ac8690d69213ea5e8ac4896721cc57188670606213c762886703f63e7c2598c719f7a00fc01d8c7089672bb425987ad15aa24e454b4fbd9f7a4a027cfcb7316a22a6c56c8abb061624e235ace2f0d6a3b1e432939680cb18640324e2f90ba2bea706d6471c1931c6b0f962a8d6b1ad457b49c58c3231c235ac86515ea271457988a70fea494c44f87690d6a063a4e2d3510b9217542ef85e3114e1a7c4e24c7198ce292416c87b500c92716372804315c6220c611886718e238bc4e28303109e3b1657d8a8715da2ba455389391d8938bea69957f154d271638789c5139a542432d889f0f92214c39a878321e22ab2638c04310ce38bc0218afb15ce2a1c5768ae90e9218646388c67278610c476388529c5f1b9457188831846219c1818e2f063e534c49f89d115d22bec5628f9f210e2bb2717cafb15ca2b9c5438aed15d21d240098c710c320b3c6338a4927860b6c16c8e2ea6a31724575534b84ba2b22638c013143e31c299ac56d0ce602642d34a1986422862798c3ab1e61484e3148ca48a5b14b4406428b8e3a0a2c38c51b5875656ba767d21310ed1bde01685570a0a054a374c8391b7d0cfe2e18e9682771bdc792411d8dd249bc08e866d1ea623f431489c71d9d047674791b50d55013e32e861314ae295452f8a691a6e281443b826913ca15b42d3811d0d4e279c2fe813b009e23c419f938aa64b1ed478190dd120637aa799c61f1e654ac62a8875e904305fc46188210aae4352346c68d2561432e86584cea623159c987c43121bd4c364218c5b23051d7e456875ea61320ac7ac880ca5ef0caca3550b1917e42c296cc04315f54ae63208eae853b186414e50c39186301c86195c2a5630eec9b645298b7216d40518528a54b140c2ad52a18bc2463291fc67b247d49de4618c11080610040c282c70061494e345889ea4a31fd43b09071115a48c697793271aed48962df84810b693f8e28284509a27344c3f28fe2a43b423c0bc4ca1907e32841ba521998b642aa90bc6770756222a8d2c18711860d6a8c9c36d209d439687287e889bb01b426e4e718b9a425423d88c11eee00741948f9c8f3b1e74738503f8baa40fa8c8ce852132280a8b9c65b1d2145b6212849a9937175464d5127abaa01ea87dc705197207440e48cbe849752b43f48871038a092c0d450cf8baa37147c691ab02a614043594fd98bb23f62862c1a303a542ee3b19054a1330c440098cb31e9e40dc9154e499182449a660c6791981340e23d867f0b691fce3308e490fe531c694d8b9a98c3183c6384c218eea30825cdc4650ada26c44ef85a9185a02645cd40519a7628842d285ab1a06014463046378f86199c53d919f1db223f210fc5c30086569c31b8ef70f06261c642821e88671794219507f8bba215a5efc55d007a148c5ef47f38cc21fca741c1b11d0624f283dc777105141a627c92508a37146c14088fca0cb1734664801d0ede11ec6cf8f769e3b10dc78e8544a0b736b463c907111020734115501b8c5a3fd60358c7c97e318ac27b8bf09f1348e43d988f10b3e3e1679e88889f071f9c7a24f538f821ba45f64ed987563b627a4c7d91e8b0ea44444ef5a11e05d2777c66d211e1a9a75ec66d24393a1e08c8588853b319c14e90449d0720d441c90649cc72bc43a58af69b830214381844d088a37040184e5f8386464271dc43f293938b645792f69c4b05fc36b4e2388f638366ab8d049bff45b43218085221e46cc6e0d5fd1ebd369e0478ed29b1f175c2ca910f1ebd1ace2ae85210d0a16d215dc6410fd21ac435982ba82471b7409140db8622036a6b4d07f20d10b3e03582ce9a9f1edc96c4159801a05623a6c83d0e99352e41e80be976b00345da467d80862be207dc307246103d63218da6814f075c33e400f81f6003a047c0f5001d01de03b800e8017002c04740098012029a69fca8f1526413c5504d29956618645574d1181fa2c7a683ca490e8e395a675c5670c2e10bc7324ce78efa2f1a3f9c8870fe6531a671c0612089076e68381da890f00342434cbf8c8a485a532ca6515c932c60e481a8995319c45754c89a1562baa63bd3d5169d0a4e20482930805136621f84d8989f2f0471a8a5714aa30fe3358a6918b246fc82d4c0981263d725fbcd5700fa0bea5f7c56517de210a5fac56519852fc62b28e6310852f4621f95e8978b061c2f086d2946f1d4c5e84399a7664ec2149c29326bd02be52a80af18b2) (ReplayFast.packedGroup 6 0xb4c4be83a722a236ec27c9453022233846d988f914661f1c60e8c8f0f36251c0ca81bb03f600a44fa8e9d94d236ec4be83a728a6044427c82d3000e279c34f85f70c5d36ce95b8a691b7626346d9830706061e0c543907f15d136ce18388730af24adc54390b329f126365348dbb12fa0e9ca29811109f2323c169915119c20d8c74e804711f223d4478894712c6243c4948af70f6e2634753830700e64b942bd80f30066425c4f3498d832a06ec6dd8111074e0b7419c81fb03ee1e9c810819d131a00cc3ec8c5901e617d46d94e9d85d20bb4182819515ee23e43db8e9ca5071b74908c5f713cd125e6ae8496806f1be401b50a58896174c2cb44978eba125a207c40f2149483630f8ca4a3bb0b04461818707b6101a881c02f0056195a74ac5910b16130a16fc2df1d29197e3b680c08a7314e432f86a491ab176c46a40099d2231040ae8008a0e729a41ba4fe18eca03027e4c6e31f7f0b6449f4e9d928e06ea74cc8db11ea24bc46b840d1d392d6e5ad88771765045608a81190189300672c8c012455387e3d993249a5309d4097803085a3179416848019002221a458ce4f0fce0ea490844338a7e53ca0c5c18b0bbe37120c5c53f29e60c7c45a843303160e347f682f9025600ec9af461196ea19845c1453f85464fac1b4853f0ef6355c382870303a2112421f8c111d3200c21b4c61105460da457d480199522bb21b4c369238d194e5b9861916a10da63bd82a30ca6007457e88b106d2387c435880112ab21b4571480195d2595c7c786a124523da21b4c77b1aae1dec151886d15c6194c00e85df1ba622c4ab4836915fa21ac690847508f611e44aa920d05fe34a40e88031011e0104400829b0e0d34a600e8dd305fe07440188ed30152053c01d813503e6183436292ed09821f24212909114f629e44ea8a692ab634a26e9c55308921302694d3c316ad22c6436865305462b8c1558afd14ca2bec5728af711622ae469487d1292922c61588ab71fc1194eaa686118546374a29fc86d28a10a8e43182a2877f109480342d19bf61094352954312c106e653f8a0514f634ec4ea8dfb0a7e06e45f98fc91f7d0a8e1518ae3223a1dec88142a390c21dec382877b1dfe218c3bd957910be072412a9283072a553403e94a905a2440c1df946315fa0a8c57b88b115de29fc5028ae915ca184483942a3803a1dec2e68f771c3e11dc0fa8653054601046d3d2db1b4d41ce7c795a296df06dc182836d1b762c1c53687c305ae0b544b78b6f23b909f613e87c10f8623d447c8969056e0db442c907311ad4dce165802f0e0d4dc614e89dea67f021c26140cb9f1a3abc06585489d3301f4a544809ab422022061c1730622030a19fc5c31d320cfc02c46c98b864cfc2dc815d0d9144e62ab9370973711944b88ce114460a2c5cd4cd98e92336489c53718c82054a9b0c8c122394d0645e913ca59b23047b252c986463d828b0c099012e2f620c5c8b5063e0e34200840902a245840c54a45936e291285dd0bb0b01365e6cb8960a51b4a3495cc85d27d526de18880130eb605cc2a08925136e281406290751d0a375e0308dd692af1d6c395872d08b207744ab528da2da2bf2934c8a92b0a51aa703caf7281229c450287a7164e2cf45c08e851535255e24c89571c0d49764508850a4b30c7ca35522fa1f603fa8b6d16d15ed30de76c8c37245d47ae1d5816726f947563df8d40a3a3204c8a9516d8f9a2bd2867c76329f942161ab9340a06b17546e2496d95ee2bd44b68af2a01b45b43814c0b9816133a4aec37304ce25727f6c38d149b0a4c17c492189121d3246ac31d14991f3e90b88fd1e7a1f3a261c2fd03a2130c17d445d8cba199c490441180e6000484240b188ba104446a80b1092d3b163eb86751cf92ede9038bb69ab30a6c966882c981b19241c9864903a20bfc32481d10b221c2a3c5caa715ce40d457246b1805e4a3215dcd951049092e88e8d5e848f29ec667947c837f07b40df40ff831a1724125824701fe1ac43208645181a4cfc27591d10b2d03fe1258247116606347c68c0f0f161074228802d24ea1e342a480ff26d60aecb1493e28577092c12388b3096651cc45982bb2a6d1e2e0c68c0f0b924b242dc84a18d124bea123c18d0b92091c96485b90d12356497d92b887df496493a94de848f325c12385c923a9091e2e48855192e092c0c684b3048e42f48e984a1005a4f1c280877102a60fbc44084dbaa720aee43693e2848f172442a8c97049606342598059295a164c527877109021c8c23f86410fd2190c93a832f09b61e342558c0d00820aec1238870849706342e484b324d2325c42a90cf064619043f486430f1635648e9847f0e4e165ca5182f52aa6092a6acc5c9259216e434486c9a5f6524c2288596831b17246118d4d064a56640c692072006021c36486b10c8249748e9933e831b308c2e48d4d1166063457b84b31d8a4a141558d5915fa2adc57d909114f229a457488e9209e2bb26acc5c91a9a22cc6ac4ec5984617249348d4c9847308c7628fed116656c48068863158a117c571500d89662bf27f6cc2329e53b166118fad29e5383663994509ba751446acc86d27d5308e57b85c92b56308c4318afb18e71e9c6ac4c238966514250fc61f11e912ce4328af50d6a12cc61089c5a38a38ba3e9c7d50fa5229e15091ea8d6b))) (q (q (ReplayFast.packedGroup 6 0x21dc670886710762dec3298f2d09f2307413388f912c625f43d3819707470d8c169834723f60a140ce419794d202c4670886710762dec3298c1d04ce0d8c43b8f2d05a613e42bc869f1f8217dc4f381971f660d8c6708a6910ce20ec0588b7b0ca6307413388771e5a25f416984f911b6244447c896305d215e43d3841110b2105c4a380370eb2210c53088e714ba357465987b717d6252403086e7081e461c3fe82b120420f641d180bb20811ff659190a51631105e53480b119c2219c41d8b7b0ca63074133836310ee3cb427c88f9128e00dc20b91148ca70d8c43b860d10e60c241878d111516175c5db457f8842279a24bc60d181e41ba058c9c115f2219441d84970d1633841b182d314d2053c2bf8a2705d2018460e88af10ce25f45d08b7314c621dc3df84f90c1a3cb432987fd11ea429442c8a53181e2cf44f38b630eae210c0cb8a5d14aa235c6ae8d370161125e670836305a629a441d814f0afe289c1748061183a219c4be827910ca2e845b98a6310ee1efc82784f91e5a194c46d88f911ea4294488896314a62cf40ce841113ce0d2c0cb842110863ecc0098a5d082e103c24b4a27915e0b741818f9110ee289c34583b9057a101c0c394f6944f1834457886729ee2bb463783e68ffb18343298c6f153515fe0a791c484db29a41b188770c3e290a0a7c83b10ce3384534836305a6203c43b84f9029e4d943c887b51efa2dec3fe8c1d05d23cb4b258029146a2c7c13682d30afe2d242bd8067144e279a136c7b509f209b42bf857b16912c7e41d814f26ca1e447be8b7b163e1ff645582dd06063e441648779256220ac3fe80410776438258fca690af21ed41b1887709f21a7c6708c1d1e5a3f04521d64b0aff13e44be836305a615fc52989e68d0f4c74345414f96f61a1c0a78a6906c621dc27c880f12fa338416983091b96279c1748f2d12ba441c0cb88f523121bac3cd834b008e235a343c14f14d20d8c43b84f910ce0b4c58f89e70afe2194593457f8dda1ed4521414f94d20d8c43b860d107622ac433897d10e60b4c5bb8d11163e15b42fb8b1d068e1a1c2df8c91074215fc36a90090aa2053c6414b7794d20d8c43b84f910761a7c43389c112fa33841698b7720de0c246e582e91e5a099c2bd8b8a96ef29a41b188770c1a20ec455857916ee1a1c2df8c910daa053c9788c0e96ef20ec34f886713822ddc534836310ee13e44be8ce10612372c796826717173f0452988f496ef2ddc2b68b6696f7270457c4b5b8ef23bca521c97d20561e6c5214a538bee15cc0ca91fa907720ec6344a439f660d2a4facce106c60b4c1848dcb220e3c224e0c53d0a4e19ba210c26726de00da09dc9c1027629a41b1842116f6413c5ac4421938229a443984b30841149e29389c190ce14f609d8afc8a4f2bb41b1813b0a4e14f4259883b9382184c577453d94d2319c4398b7b16b617542e485e316b21864a34452799c2149c42b83030a79149e09d8a6906c61dd457e948b10ee12cc2938b8b0f4e21947b645278276522c4398afd096629a41b185270eea21dcb2b857909f225f467082d305ba21547b3830315ee02b41748f2d0f4e1efc47c88db12c62444208452799c20d8c169813b15fa3a6c18182e900c212cc4338a6910e621dc30685952cad08e61948f608277149c09d88c1047227d416e883a847327d494e413b93ea04ec29385d50472338459487b71646290c1818f6104b9290e16e8c1d03561c143be934a93eb08e45728527027622f42ea8ce105ba442c7f584ad14a626362ea8c208a4f2bbc293898d0eea40a4293898d14d20d8c43b860d027633841698ea705da01841818a0b05ba16642ca844d0bba261c3ba88bf145a0b24003498d94d20d8c6298849aa662bb2327c03301e5149e577836314d2314c148d1c703ab21ac576413b94d204ec574900f15dd04ee0ea829105562304327813b169a39246558763193a31c209dc64f03aa0a441558ce105ba1bc43db8b530ed2407409d8a8f0a4e0c2c557464f83aa0a4415588490f6e338432788c110a61da457b484983aa0a441558ce10c9e23049198af08c9f0d8c169830306520cac60e82e90a4e06ac0368e47152d0756148823914d221cc16e833903aa2c6c1558ce106c60b4c3278b290f4e54d2327c8bd1fe2428c1818db91515149e1b182d305d2307416e8a432096557227dc32b182d0a461488aec8843595c722429195d229a41b1904e847325f453482d3074e36ec6479453047226344fa86f11efa31dc1488421169e0aac36e9211169110864fa86f11efa21ac5348dbb12fa0e9c6478239131a27d43788f7d0522514c1e284210de2338416982dd06723e4c941951e8843263419c8783043e108445e8c4a884326343c18a691b76220c4398f8f109227d45348dbb12fa0e9ca29811109f2323c169915119c20d8c2108303183a441c47881951bb910867a58a8111ce0f1416e833920fe193a148c3c510e60ce43b487ef120a083c3d1886b08421c1c293802f216a13ec1488829059622f410e9657043e28442414c77878a3384534836305a615e48078207209e21ac6708a6906c621cc7c98b6d216634fa4fac98d101e29a46dd897d074e514c08884f905a64544670836310e636cc60e82e911f206ac51987c70f223df483889f50af215ec1558fb918ed27d6534898d101e) (ReplayFast.packedGroup 6 0x279c2fb8faf006607ec74e405584ce1be43cd87c6809700dc02a804b00c625f4534836310ee099c27c80f3017e323c0ca819703f606dc8c4879b00c629a41b1887709f2099c47880b105a60b7413689e7223a3ebc207419794d20d8c43b84f900c6099c47a82d30842065c01989e6817f018c534836310ee13e4133804b00aa03cc46d89791222270405683c519c20b4c05f842106320ba44f3857b27cd03ce4e08037175225f4670836310e60b4c16e8339021218a40888f2d170a0d1c18188c3030e0e841cf4055878a25f46708a6906c60b4c43b830b00aa18a40888f2d068e0e8424b405594d20d8c43b84f900c6099c4be82d311b624bc102800703f61084000c9e706ea00cc0008195068a0d2c1d780f28067018c534826706c621dc27c88f912c623d44a288db125e25f416981bb0f5a090c02a80f30066050c20b420580c629a41b1887709f2099c478830b009625f416982dd0d3e230c0c3825f08420e8c4f38f9106b60e846479453032a17dc7d78fc08097018c01b89c112fa3384534836305a6012c5d48a9d002e21dc1ba830f040a3cbc42c826709f2236c47a8fc10ca624bc4a288d10f5a06ec52a819518b20d2c73580f2809715fc5bd800703f6012c1ba8a6906c621cc43b96570af2001c0fd84f900c6099c4be8ce105a62a4c5b6830f1e5e216446888db11ea194c52a892f128a1eb4208404b8afe270400380630356197c382804a882331640dd8e6b1ba1012e2f98b7b14d20d8c2bf887700c6319c7be879100964fd437e84110c46345c54a441199c20d8c547830f10b2194a025ca690afe3df43c885f316f6001c0fd836310ee13e4031826712fa3384169857929ee0ba479688db11f21084488896313ce1044025865394d20d8c43b84f900c6099c01b897d19c20b4c1878f2f11b623e47e09189125e258c46881b1048629540798c591cd5193e2328a468aff270457c869f19c229a41b1887704be53dc1d6cf2d07470b4c0318a6906c621dc27c842113ce099c34f8ce105d215ec1ba8fc084bf018c534826706c621dc27c803712fa3384169943d1a960c34a2982e91e5a46241d6857b04bd0dd60318a6904ce0d8c43b84f9032e287a176c0dd01c21784010425f8bee3f02031cce105a60d8c1768ea7006e25f4534887709f2046c03186f106ea097c46d9189125e24445bd830f13ce1e6c1a2834b0286011c1d180f2875b27044be82d313ce02fc3cd8c8e84bf3384169836305da29a443b811b1d4e02c44e0897d04be45441a58143008e15fc30c95a901e624b44bb864f17620e9c1d6464f99c20b4c1b18a6910ee25f48a8857f0c460e841858ea71b96125e16e84971f2115fe67082d306c60bb44be8a6904be0d2c023915102860e8443b811b06163a9c16e8b7b1b960c3c7c88073121624a40798c53092f2bbc57291a529ed0eb605f831886eb3384169836305da29a443b811b1d4e27044be857b00960dd412f91510696050c2fb80f3125a243c1d64375809615ec08d84f911b624441d6406399c20b4c1b182ed14d221dc08d8ea71382018c2bd804b06ea0eb6039830f15f10dd6534836310ee13e4058897d05a6242c488892911b61f0c12f9151172a0d2c1d785f701e5018e67082d306c60bb45348877023613e475389c113ce0dd418780631a462e421bac2d31efa1e44670836305da0dd457843a3a09e01ca1baca6906c621dc08d84f912fa0b4c3e1893d11b623e4497891112c6104412186190afd0c2e57b8037816227044be8ce114d20d8c16988770f4e1efc27c87b706ea15e41d685f30c3e00dc75382ed00c22fac46d88f91222258c208830f01660c2c5d88b911f162afc040849716822d9c2b68141229e33d201bc3ad12fa29a41b180b1101e1e9c3df887709f2187c47c8963074617dc4a382d313ce00dc00b8afc875b0dd42bc8a6906c602c443b84f90f7e338416e8b7b075a07ec186911d1e5a103e34f8fc0875b2dec3278a690f6e0d8c43b87bf0f4e25f43fe437594d2270437380b1101e2d54632895b12520dd45d8840f06c621dc4be8ce105a6005c32982ed0af6019c2bf89e7075a0d1a373c40f14d202c440787b70f7e0d8c3d3887712fa193c3738b59002e1ff6329811123f60e8c0ca8fe912bd194e53487b706c621dc27c87bf0f4e25f416988db11f21084497894712c6279c0dd83a300aa194a373c64f14d21edc1b1887709f21efc3d3897d19c20b4c1ba8c6511f224a44ad8947074615fc174830d03760004329c1952a1515fe534837506c621dc4be82d30af6019c4f380f3028615fa327ca6906c602c443b84f90f7e1e9c4be8ce105a63a9c176830f0236236c47c892f1222258c208857b00ce279c2bf8afd075b0eb41d790972c7915fe64794530c9e425a207ca6906c62704058880f10ee13e43df87a712fa338416985f3209e187c8378b5911b623e447a891112c6005c0cb8ea705da0c3c208419794d20d8c43b861f09f225f41698a530afd02c64be8ce114d20d8c43982d310ce20ec0a780b110ee13e45bd8653183a0ba4796826711b623e44978963032e344420787a70746011c37383e701e51b9e01983a5082f0674647440f96ea413c5a9419799c229a4433883b029e02c45bd865306c621dc79684f9183a099c0148a3511ea1a7c2bc8fc1032e2ca413689f50f8d065e53483630162)) (q (ReplayFast.packedGroup 6 0x316452f8a05213629a443b883d2c2a29745118c67199e0bec030811d18f906661c680c1063a21845768d7f28420184574934515de178415940c1878a066457780c10bb6173c574842315d625cc21d8aed10ce2bf41f180af20d903065ba819900ba0c741e282012842030421d8aed07c6295c52e8a5514be333c5118c59140a1364430883d15de219c57e961514d2319c57480ad15f653e443b909b05f601842c1811d8b12511421284f70e0609a4407848915e23df47298af31c9e0474847851289b3219c18e883d10c22314526443b96ea0664577942115d20c74307856709b22bdc3ac883f14ae319c2c184ff08751366a10880f15d2159c0cc8aef0c1e0c7405683e314ae319c14e858308772bec0308d7e81830804a108ae9063a0f140608afb1afe018421d917910c22204576860d0ace160c6a983e288770c745ba80c115f635fc030819915de0804a108ae90eb220fc52b8c67087640cc576443ba0da03060bd816303322bbc100942115d20c74056883d29ce0f8c52b8a5f18ce2814353865b12e610ec57b84ff15da13645ed80c089ff4a2482244d98f4e2bd418e87b715e2111e6ab84d888771a9c356850f0a6629a46338489107a203c14e8aed10ce585457e866d10ee49341348545138e272447e8beb04f20464020858908ee4a5a1f1c3e316e908060cc8aef06aa30441c6838915f6108c9dc8087088e287410089730b362bb40b1860d223e314a211cb75071a2bec0cc835529f221dc5368ccf07c720fc6f0873504871d645788a2715ed08061c68afb07120d540cc8aef2772235450e8aeb01262bb452990a68333061c2f08b6d033250846d28c1083332db45ba819911862bdc3ac85e105662bec3438afd063a061c57486bd04022bb41218c1107922bac41f86790cf6295c52e8a6914820f8c5e285331f4223f46328d5e87c70f8c3db8b1f15e10f260c385e10486304415983c929e5090e2a986350da5080635e8ae90332230c2f082b315f61a1c57e86190cea19c433b8aeb29e62db45ba819911862bdc3ac85e105662bec3438afd0d3e12241e4835518220dec43b84e508922b8c5368a6f14ce14945108a4118b225ec57992150fa2237401c8bd722e21efc4e5896317d6150c075881b0f4e080471e8242879317840c3831d05f20bec0e881c9282e0f2421d84730aa6108c27f86d28d7b2dd4574819911862bdc3ac85e105662bec3438afd015a122406b8b490d7a2bb25a4cb6d0332230c57b85e105662bec3438afd063a20f46818af329e603043e88d57171618345e2855316912e2e71c8355238e136617d84d9282d1af635e8af696db2dd40cc88c315ee1d642f082b315f61a1c57e80ad0912196c5b98ae901ae19fc57686bd8c321edc57886bd06aa304471c84490fa2149457946bd863a0be417d81d103920f24a0b844908e6108c26b91c681af2ba45759445107e38d452a8c591a6e2fd43a0923f01ad06662f082b315f61a1c57e831d030e02b40cc865b16e62ba45b68af70ab2463435e840908060b1c1d083e311162bb414e8a788d7b18341aa8e3910ee1f2453686bd26312dce043942107124d5a5b6cb750eb2203c0cc868715fa0c742f082b315f6061c02e8b7318220dec2a98ae30db618d45b68aec96e70a4c1668403290e057c02085230d02440c36d41998bc2061c02e831d0db206642a98c1114991a1e5ba85e105662bec0c3805d063a219c457868715ee1d645bd92e10daa154c608942116e52dee457831d030e1a2c1dc840306aa30442a986591c591a1e45781870d0e06625bbc29d1acd2dd602e8aa696e7440c1664b6d9ffe20fa5a4cc112abd2c7e0e882f8952715649e791dd17c50ace0c3805d063a22ec1598fec94c7061c9504a53a666277a521c1d11d2a1c2a51ac07f011e04d2519d05114591cc6164876d20b51c963928730944f3b8c50fd579079114a63b9847b0b9e14a242dc32b10b527d63b78c1f1ce127ce2ac907a92f3190c94849778b8244424afc355082124be62f81cd0c910b8e1718876849f22f43d08d4310da093a496c61310ee17ec2fe826909da043c8c445258eca11ec67d84b70a4a46ea488c5fd11b70cf444548d78ed6063a238cbab15b612b423848598b4a34e44ef861718ce33848a1483b82f64b547ae4801acae1a84a3247fd95c6517c53c89c115f51e6e11a823703da4c2a37cc9732b991b9e400886f2121197e75b93a28ca718ac7d545f798f20a0a2bfc5c10896293a2bdc6410ae913f62eb8dfe884330342cc844d14620bfa20bcc07269201021d6c2c9075910460e782f8881f000463d43ad864e4ba21d1c6191bf50e7e3a8884486eb0f6c1e143638c1a38fc92b434b8ef236b218cc77f2c710c2e043926d03964d5a159d2dd231909b621e859284bf303444042058e06065e3f7886b0f4613f4979820e8223465415940f38e8a20fa05fc0011acd02c618e932280c70b0c018405580621fa4668404b9166214a01bc7030e0a11340e181cd197e00c2019c5c71a0500060588afd000200cc5348363009621dc67082dd274e3e5c003825f0759000653483631382012c43b8ce103f600045df8f2c800329a41b1887709f2018c133897d05a6236c210892f000100ce53489c100960d8c43b84f900c6099c01b897d05a62cac1d38c8f28a6065408888f911b623c451989f300aa) (ReplayFast.packedGroup 6 0x4b34361c76318e106be45980431b8a3a946ed831f0d8606bc5af46c3863e37144598043259a1b0a0d7c1af0d873fb436192909723217c02194fa9717530c57e4b7b9166178c25980431a4a254457e886327fd2dd657d85df2bae1dec5b9c0431ff127d64fa88cb212913664ef8d3b18ce29ec6fd84d90b052db653c89e514f6275430d8583021a17f2364d2170e822f5a19fc5c3117e0cfc3648850969333945ee4435886a1bfa5a0c5d91dd9231646290ea96271d8c01b462b8c563ef2559ca0113fa34ec62c8f2b1dae460a549d49b193510a633b8890806700cc15543e987d208e42144297852e590a53bc8a509661da43fa95e3184e1cb46ca882b043a20922d7c8a50fea33b444f85af1af5294e0188c1102620bea526cef7223928fe1dd942e946702140c84a278f0a15542604191864e064250cc01b0642446450c415588f2153c25f414d829a05540724a1d846609c411a49cf932e19ac33686270c522fb24d9c7d717ad258e21889b2929f219494644d39f1a134c757492f865a41fa48dc5c31f1a293c32a48db82e610c42a08e8519e227f40358c590f72342a46ac9ff23a1231687d832e913b150441ed5df1b7d204e01f803b0199037e0be92d501bd030e72e80c2840b1d8410246cb8d961b3414946318c624bf2394ce8b089a168a2fbc02d089a1ac493a8598862331e474f40c5a19a3a44620876b0fee362a061c8b903fa1d8463c85f7146502760b983110186027406244e98ed6156441442f386520bca129c40d09d2302c12944d389a61522393c52b25f91c8e0af92c28d9314148e986c88e2b1774192933e83b357842ec804303b24d0a37bc78b15ed1af63bf892e8d37021c324887f0c591a1e01f87fb2ba118b619093a48c231844577462b807e00ecaed461195e22b9457b8a87154e25cc92a8ae68c130cbc64c459f91021924163812c8b370e34440864b0b45150e23f8ff68a4b021c19081cf05f9144ead28a2d0e52156a275c5b719ae13aa27fca8715ce2b946018aa68987073462f42298896140c1148c5e89271c544164439839e47c41918c6b0b1e0bf2210c089269a00c21e0c1cf0efe317a1a8c69b0e150d3e91b8ae0853305cc18a8ccb108d094e2748438824b1ed43d988f0820f3e4457c402b890211fc01594a30a4a4cb2015c48108fe00ac1298c050ec61d9c08394110b62130c2cb8337089a1c04609410788fe00ac1298ed306a204942cc81270c12041a092c02b090211fc22681250a25094e96d81571da500ae24081c926aa0a6417f84211d260c0c01d815b02be0f041a7839d0b6e144c2df85c528ae16647b9802b1cbe0cda015c42528ae00ac23d84590742094c43293ab20e21c1457e8735092613fc54f4493908247bc52e8a551aba316424988891116204c3084525a946163c14c815b02be16da14cc04119e60a6465845138062074423f82fd05fe29dc2108c1304de4eac65c95750ec61c9c39194eb0e0e21c444e83370b8a143ea0885b689ff2cac55f831108f62d04240847f074200ac04484230b2a2e142d88173024a072417f835507a626544db9071175104967698125011e0bfc3808c0488bb072448d411d94020472214d0170a7d0dae1b595e484fb2ac45598ab9157a390c55642179642117458e412395ee2bc439b86dd0fa2496c53d8a211336252c3dd8d1f05ae4882034c67108ca1b7455381b7095a2a1c0098b9b19b2048c2b780690852253c13e821688b743a4338861911163c0c3a0921711ba270c22d8d3912c2365c4ef84d9885a28fa22dc6710c32119c3e084cf0bf61f0c4e78a710b3d111e2f091ec87c70f8c2c9443b8fd2174c83544238fd2303a1f1c6f708a10f2696c8af6859b2fbc57542b38b9e2a4a121c747173108060af92aa8333505c17d411d8e823a3c77540d7955e1d645a940c18182017418e83c5154e066457d82011082295462c8d37023a035c65283552842090c4338afd059a196c33f8e7d11161d045759445056643bc91f8d30859b090c4338afd023a066457d831d0402030406b8ca506aa5084574884114ae319c02e8aa705ba0f1435d8af707921ef457582b31cc24c6a159cca506ce2ba4420826906aa295469b8c5914ba32cc57594451aa22fd45f8923f00c240145f5830111122f5c0d590a884872bb4121811d03322bec10080c101ae32941aa942115d2159c4208a5518b2295c4f28a6905ba0f1432d8b7b0bf617f457e88db08b5090e576811d0bc2066457d831d0402030406b8ca506aa5084574884114ae061c633805d05ba0f14121910305664f3c9708af715fa1ef47ff931b02324112159c5590d8a0b32121c11d0bc2061c0cc8afb01820c741008841231a1b545e28af7115e154c3db8afd15e23ffcabb8ae281af04740cc8afb01ae2bb430c8b7315d1035e08e85e1030e18348c680c103322bec100884114ba290402e8aa710ce2c4c57e8ae90c5a18ac06b867f0791035e2f08187231a2bdc056848915d6035c33c867b0cb62f142998fa121d904760cc811d0c1a4f64a7c411d83322bec0608201194a0d5408e420180ba2a9c39a875304850476577831d03322bec02e8aa701820f1441e942115d253e44218a5714be319c502811d15ee1e9c27f8af515da13640b186a70f6e25cc5788fe1088d04765778ae91086295c056880f053a2bb44338afd14aa)))) (q (q (q (ReplayFast.packedGroup 6 0x16041e4c77520a9080e5778afd0cc2159c0d7862304060f242c084250f4255ea1e4caef035e080c2b386232175081e023810d01e1080e57e86610ace188c4e889d5133229b443b81db84d217f408785fb09da222c4438741028614545f641af835e2bbc57e862304062bb42b3866103b62b9c5788af3059e1b7439d89d113aa3a3c74687c10f8631644cc8beb11161d042fe814317ad076e0ed81af040e4a72167cae71d762bc2103c8bf0ed23df477b87ef120a20a4993906103e6069c3d142038af20aac10180a72539080e0ed8af1252621bc5268ae283b706bc5738af115de188c57e81af040e2bb41018a71140a299c4bd8a6d13aa21bca318ae303b610c484d90911cd616042c488390ad62b941ae884c840f076c57e86230ace19845788ae71d76274463389d5133227fc53685fd0d4e21dc09c82690e823f920edc62314f229a410181db15d9080e2bc8877055621bc9f680a728a9076e3118afd14f229a47be879110ee09a453f8a0513ca29ec4ea85670cc217ec2fe84ed021e076c75d8b19257e080a0edcb391c3246220d7caef15fa188c2bc81db05562bb433083c9082206bc1038f69257e2c745928d4f1645081e57184111ac506be20881af059e1e0461a820688230f2457781af03b60b3c3c0880f15fa15e41558aed0cc2159c3118411078a0fa461a88bf290a117c53d8a7916da275453493c30b06413c27b931b08db01b414e445f8cc2221c3e495551051104657781af03b60b3c4078afd0af20aac57686610822188c53c8a7f140a2b943538173053910461eb8f6a87932bbc0d781db059e1e0457e857905562bb433086230b9a0f241f484112b3235241eb862314f229a422dc9d9158910461e48f63060621cc2e683e915de2bf42bc81db05562bb43308623150e2b943c78e0513fa31641ebc86d27f90f2657781af03b60f241eb8aef035e076c1e482cf0b9a3a5c53288730c46358c3c743d795de06bc1678eb92b3d0f2616787811eae56645798af10c462b145538ae50e7a2dba168c36d15c90b3e2bc88730865076e0ed929d03b606bc2bc80a7040f4474101cd6315c5076e0ed876f035e2bbc57e85790c4614fc1f480a71d7225cca428ae310de1a8491488870f923c4c39541db8ede06bc5778afd0af2188c0ed853f014e080c4b98aeb1a921594943886f2452277c57688871e222f4a101c76f08f645bc3928d2083b71dbc439820308f6076c4fa42038ede2bbc4b9929d15fa15e431180a715d62bc46a4856510de2bb426c8bd308b2076e1078f7c835f06bc439820329e6076c5778afd0af20b444378aed0cc20f2416e878710e60b2445f8f5710561f244438a7b13aa2002101c3c92a7a080a0edcaef05a221bc57683c9035e188c2e681db14f629e44ea8a69145636ec103910b15c9081ea9e8fd083b7076c5778afd05a221bc5768661079253a42e6910b2b4e0b3a0edc57905a221bc576856707920b740d78aef0c4621cc29489f51ca6081c77b81db25750b461e48aef15fa21cc2bc8ae3027629e416883d70cc22bb459a82aa87af173457e83d722163daa1ebcafd13ea53a2168caef0792403c53689d50af204ec4ff89df05ba1e1c3118973288a51941688aea879306bc2bc83c905564a740538ac4879306bc1e48ef725390f263c38873158a37cc4658aef15fa2bb40d787870af2029c63185cd15ca2bcc2b38af115d6353c22d41af95de2bf42bc86232a8a06bc77b820307920f5c5768661150e2b140b9832312be38c21ebc2ab00b62b121e4cef715c90b3e572820785ba54c2101c2dd2b3e2bba0d7d54510e62bbc0d788cb1e32567a0d7c78715de2bf42bc862307d20ca42e68973035e0aac350922929d106be24481df15ee06bc56241df882231ac2248c10835f1bc43118aeb03724a1c46a8de882cf29ec4ea8a21021745c43df806480972bec02188b316ea2dec0d783c5210e012c1e4810b0c8617542c9859502833f5c2808bde82172b9c56284b31166217c4308aed00864a3457e83c5021621542e486a10dce29ec69d8aeb238219c49199508821712cc42f886115da010c9468afd15c60e9c5bd830306462bd45748a87154e159c3ad82b10f4a004c1678e5914fa2a043d587a91482239c47c8beb10360f5c4a38c01196614dc0b381bd03be2f5a025d087035e2bec5ba804308be2bdc2598afd10c22b8c1ab82d3074e2dec34f804308da247c3508b8b10be012c94683031cb2080c53d8a79150225bc4be88e715d2081c1a283d3151a2a6c548823f0282042a48fc4b315fa2b8c021805f04b911b62598afd0086530c236445f835e421c571835705a612cc57e83a715f62dd445980430792117c43080ff0c861754576885f10aa1654181806115e20ba44b58c592156446a22fcaf115c612cc57e804310be4a344308aed08be3aac1698e5914f6266c2b38efa88bf12cc4308aed15fa0b4c1d3845f13ba483a22fc4b315fa446c22f8fac835f2bec4318afb16ea2b945c88bb715e222cc2e4885506520c0c5c881af29a63eb439a8b7b10c22bb442f80430ec62efc82c8ae915ee2bd45628a8715ce2a9c5798a4900da004c954891f1c552efe5bd864309a52ede57d886115da2edc2b68aea976f2bec5ba8ae517222bc4259886115da010c42f8afd17362bac3388af717632bd4573902315e52eae69d95089737) (ReplayFast.packedGroup 6 0x1edc59f8b65086238548c1426190e62fe4892424f84c2093c8f44261811a2bda127c08d15ee03ec01982610ec6559c38281ab014e4a142598afd272e21b41278ae284c32b940468af7014e12cc2bc82ab15da18640468afd238e21b45718ab72929093e5738a87154e238c572408d81f615e405384b315fa02341558aed0ace18641308c2124e21dd42e492290dce1f2412793fd0ce2524423142618af203ec053808d05562bb430c8567117a254476684b315fa0b4464a831f1d2e3df413089eb14da29ec8278355055a0bec1798bb8855b00bc1639277055a0e84739946e85e70d5445e84b315fa21b49598ae3030a04c448884090cb6209c68d42d181f6029c046857905562bb47be826114da21b4901904e855b1b342ab956a852b21b47b5426195da18642b38033124d086e02085510d0a181a0c6cc071746010207dc0a7031a230427d821b01f6063401980a71e4a098457685670559098607d9532831b029c0c6821b117a0a5413085c90866075214ac0a7043622f456280fb006615e42f190a329ea0aac6c48af315e22bb436e85670c320b4443b8ae714da10c492f421b81f64a720c6cf7d01f7029c10d85c918422bdc9cb80330436029c2e48c21031a0a5496689870efa03ec576861910da1c1457181ab09ce2b1214ac0a7043617242598afd1842082c9ff41db8c32159c05384b315fa27ac53d81da843703ec57686190ace00cc05384b315fa086c3618aeb0ce254244ef8d3b14d2279453d81db209d086e05392cd2b9210ca0a1c14313a103ee05380330af20aac07d886f15c61d8c2598afd0d863214a8d413b8ec632745cd40fb814e4b342bc886f15c60aac2598afd01f622f47f8813b0f92117c76e413b8ec64abc9cc40fb90de029c9668ae310d612cc57e928d11ee15e4439813b27d100ce4398579014e12cc57e85df05e6281c610853f07d20a5407d8aed055621bc0198ae304361b9c22fca7902762b1210dc7c92732086caba40fb90e6029c2ef84b305e60fa46108579052a2bdc30c80fb28261e9c43687ca81f7029c25985df05e630842bc853f2a7a21cc1f482950ef618645628a6d12de27542b38ae5150e01b407d90370b0d10ce5628a870c322b948c98a6d2b022baa179c0a726824a7214accc90865082e43691c6814f029c23e41af82c60382053c0a710ca3df43ba81af24e2029c28888a52afe0a520d7cac508be029c10582f3035e245c256886715da21a45718939150d082e053820b08e111f611180a688e3117c0d780a715de35d42e8851104473b1c57b420b90d23ac20d7c45f15d606bc1058af2835f11f45778223015a25cc053886715da11c405395730de202b4053886715da2bbc26785670c4606bc63389e520e616043df87bd0bf61034ace41af8ace188c4ef89ff035e160c4ea8e8f0f7e3ed20d7c62313fe277c0378fb506e606ba267c36d035d11f611180ad0416029c4338aed15de2b5c2388acb289a2bdc43292de88e343fc630937084472b1454380a710ce2bb411184ad127219a2111c0a710ce2bb45438aef1456188c4ea8a6d1b762b941798af1014e219c5768a8715de188c2b3820b15e6220c36e8d8d0e41082e22f80a710ca082c02d91c68417088c1058579014e22a493e886715da2bbc3118ac508e227545368e450cd111c62b38623077f0efc2c0420b8de211c4105822312e6029c4338aed15de2b141978ae506da578c0d78af688e3082c2bc80a710ce2bb422f82f327562b9456284dd150d088e053886504463df215dd0950b9a11ec2da88990d25088e15d87710a5e0aec05382f3041629dc9d58869014e219c577857910e6088ca698d748577117c3b182ba88bf19bc0534411890211fc86c90d08577029c43382bb115221a457188650af2082c92c8f9f10e648cc3ce87f50f4e11c215dc0a70416007415d8a7715de188c43288691c0d0aee3b790950b9a11ec4528f768417029c10595d50ede17947518411057614a452842bb814e082c15d84119152216a15dc20b211225cc57780a704161dbc2f28ea315ee2194aea862310e621a4449872b282611649958a6d1a762582105c2bb014e15e42088af7114a1fd43b485af041649a444f95cb10262092208c0a7082221942e8865f099e2014428872d0eaa22540f8850e8823029c434886515de203c4338aed0ace188c43984cf25ee50247be932b14da11f469d88931e1e43e215dc0a7112e029c2bc90890576245c432927d1ef90aee57780a72112082c15d8af710d2219c57685670c4610445368d3b10ce21cc432889b08be133e3b18f7c88bf2bb4428872b0ba2116487c932a857721a43fa876921620ef415d441190ca5022101c459260106be2b38623209e29b45338a7113aa266450285810bf614e427a8e19081a10dc4ce89bb0f4e133a0a1cc591332222c44387410bf617f40a185151a61043e3f78f7c814f15e4577810f15da21bc57182ab15fa188c0d780a7223a3bdc6a4941327da3b6c4b98a6d14ce495cad3896f12f6261c6b48ac4835f0a44087c1af15de188c2b38203021e1d8c914410f95de188c57e820314f229a4330856713ca17ec276887704d217f40878a7f140a29ec51081af0de2104422f840d0052269421b8e191d9249fc5cc892d092237aa22fc20314f627545778567283110461018a7b13aa159c0d78aef0c46)) (q (ReplayFast.packedGroup 6 0x4e3c57b88a5117a0c92085c0530bba042c42b40d197260344576416780a61774428816715ce1e0485b8af715e21edc57d886300a617740b38ae7216e2bc46a68ac52bba2a9c0db8feb15ca21443c08af705622154181885d08e1059e1258aef00a63fac2ee95dd10a2059c57d804310c22bdc57684630ec6422a231c04315ee122442f928d0f1628f462c885d1725059e244824b15de014c2ee8d4d158a57745538feb15ca2144231877515ee1e9c57a84d902ce255226cc77515ca2bf4a458aed0c2636ec5378a4109b9118e7be846308fb219457e446380a617746a695dd1efa092c4418325a23a2552125c0530bba35345628feb15ca214402580370ed22bdc0ffc76323d1014e125832515e2014c42a85e50ba22b9c0b8cae900662bec0218af700962bbc2a08aeb207245d2029c32515e22ba40198afb00862bdc0258aef116a22845728afd08c62bcc1558737065a1f4436e8aed22be40f45738567172654f453d8a7914fa2a045538a171442014c4f28a4111ce0ac43d286ff1a02262c2fe85fb0f72206c3dd81ff0a1a104c0b88fdc88c72ba40198afb11422bf4192824b00862bdc0258aef141e2b9c2a0846315da457c81e86a51a320b3a231cae9006641b2192c24b15d200cc57d906315ce0c944508afd065a1d8c6a38aeb10c200cc0258aef15f6010c57b8aed22be2acc6fc432d95fa2ba40198afb00862bdc0258aef15e60aac8af832ba07a33e2192c24b20c62b9c574803315f6010c025885510a648cc42f85d10e6a2bcc57a928d12e65494575424b95d200cc57d885d06060c945628afd065a2a9c574803315f6010c025832b049640f42318ae705462bc40db8af715ca0ac42388ae900662bec02182a315e221b4a7d447195ca2b14571946329a64212125cae900660cb4025832508fa2b12085c32d154e0cac5728325158a177442884d915f6042c125886715fa22f457b87b715e2059c6af410b89b22bec2ee832d02162bdc3db8af109ce3f4c238832d154e0c94562832b15ca136457d810b15ee1edc57885dd06da2bb427380371fa62bf40b38ae309f6443c611862a89f717747e9860d10ee1c0c533844b18b2308c43684eda51a3ff2273c32d064a2b141958ae509b22bec0858af70f6e2bc4576836d0bba214457788cb0c2621dc5378a41202e137657b894f0f1513665b985dd10a221e4267cdc10b29092e433832d064a092a231c8730096118c256c86122bd118e244804315ee21cc0258aef1c32280c520846288fb219c4378afd000e2b8a238cbc70a7d118e42f928d0ded042e0218afb00662ba42318aa70bba2bb4933907f10a23a8c5728303064a22f457e8ac515de40f4309845b14da299c4b78c591332042c23881b715e111c60d58d4282170db458384e705de20e416a85fd0bf638e408685150215118e3c1892e88bf2bc40198ae926724a4a228caf3178258c46438af6886728045368a7b1d1e1a9443b913509e64c6a1fec92b040d0fa6838876103a24a7a1f2c56714910f863b090710fea48c21eece172c910f66001959c87af20543e983d1027a0f621ddc5510aae230c90f8c11191605440c28cf307c10eae18b9078806f00dc025430587720eec02083dd0ebd0bce1db92530ff601040bf88210dae1fa432082c721a90b4626286170bf50ab652f8a0514aa3164777427d8aea0c42130c2c9226d093e0c386430bae15ec8bf91630b29042e6dd8a671332222c1d5874106da1b24480892b0ae617f410386a905ae03c2065cafd014e21cc16e80331b620c0c574824f0216196c4b985b500b2134c20e850508a240f43be80cb13f5042e0198ae506da2ba40858a7b14f225bc69d8a691b761834269859500c20ba45798ae70dd22baa085c10b15c60f5c57e424f814e093c4b9810b15c6405c6b1424f90e6029c3c3885111962bf410f886d178e3df2085cafd0672270453c8f6a81972bf4437821e814f2b9401bcaf3049e00dc08593411b1202342ea88bd10aa12cc57e82dd07fa0984576827d014e183406540a786da36ec5738af1154e06dc053427d811a042c2ea826115da22f442a8303049e00dc9a08d8909662bf41b68af1154e2b9c57584610dba1f0c45881b70ce23a343e080a71b76187c47888fd01f60eac53d8ad1142e252c16b90db119d09862ea88bd29362142127c08d0baa4414085d29d006f0234085877d006d076e5368a7b1b7603ec30f812482cf149c1f2410b896602344c68afd04ba082c57140fba42e24c447e40a7860a1b745368a67142e25bc5108c5921b60b9c68992171e1502365748033811a03ec01980a709662bf42bc824f063e54bc4608ddb1d4a1cd41308f6524660aac13e8aed0d42059c53689d51a76288408586712a11042e5b28b6116662a443e8810a82cf15e407d824f063e029c460826124660aac57684b315fa3d94a978ddb011a00cc13e8ea50e6a413c1aa826905f207441498185006213940ed8b6516c22ccc54887a70fa2059c4988b6311123b544aa41db8af203ec053824f1bb60c7c460826124660aac3508aed096600cc57e86711756076a130caf1014e03ec1278ea50e6a00cc6ed952f063e02342bc84b315fa54cc57686a10c320ab4946879105a229b44ea826085a3186482783550f6e2a7459f8b650862343433885810dba13644e890f725790ab630c85790d42) (ReplayFast.packedGroup 6 0x640218c0715f600cc57480371efa0f5402dd03f10ca0c9201bc04315f600cc574903f0ed2006402d915903fa3ea49778fdf09264314838401980a62a1c01b807b15de00644b98aeb00be2bdc02181d71dee2bec5628ae506da05cc718861315da219c43780d080bf014c543807b15de0064575803700be2becadf809915ce032c64095e111422b1443180d195fa2b9457194632059032e03d8aef00a62a1c01b805f15f656fc572801915d625cc57480cb158a591c43188a115c62bf44038a7f140a12b470240cb95d200dc02f8afb2b7e2b9400c8aeb00f625cc5778053150e31b48af886f055e2b8a04cc053006e017c57d95bf003201ec4b98a8715de150457281730d5627f462c880f10c2217c576928d10ba3ff2048c95515e9017e8f4803315d200dc3b893bb00662ba401b8439158a203c03d8aef00322bac4b9822315fa017c70c8ab301222bb202fc8730c262bb402f886f0ff902464fe8c591bd2017e435928c803300dc00c8afd10ca0aec8dc8a7727d600dc00c8afd10ca46e415d8a7715ee2bd402f917c803301ec577803700a62a1c00c8af70086075c77b8afb158a2b94019836d02e62ba410f886f15da40f49b4408b9ca63df200cc88300f600dc3b8880f14962ba40198afb003256fc5724019910601ec01b8771101e292c574803315f6017c5788aef00a62a1c00c8ac510c641945718ae7095a236a00cc07b15de014c5438173078a00dc3b8880f14962ba40198afb00be2bc4036801915ce15042188cf122be21bc57194630475006616e83c515d200cc57d805f15e201ec577803703f6014c54384890b9a11ec00c85b51322280432d90d31c0a21bc8af407b809600dc0198ae9207e2bdc8f48037009600cc5898ae8806f024401b8aef00961754882887329e608e496480a7158900de0488af30d3e00dc04583291dee01ec5a08af712e62bac573809915f6218423081668133184c5bc8c9e811700dc306809100a6022c04c8c812bc2176438b8ac501a22bec22f80ca81a32b14306871715d62bcc02188a115fa218457684610c2a048a04cc053150e022c34f897315ca05cc5798ae70132010c57b854102161aac43389fd26c62bf204cc08b15d62bcc573846500a6007c543869f12e62b9401b8afb0c26189c3148aed10ce2bf45bc8af70f060344191956315e21b7439d8e8d13a61f9c31b8d3b0b561f0c04c8bec81a32bec4338afd00a62a1c5728ac506da40bc4379462811700dc306869f0122014c045822909a500de34f809100a6034457d821303b2170c1148ae701d22b1401b80ca81d303440ec8afb01d20242114c0910b862bec0298b410f0e578456280cb10ce117c88b844b0452246a0ecc053150e084c572817303b2034457d869f012225cc57586a7140227fc69d8a692a12578422d421383b21a7c04883291dee01ec5a08af712e62bac5738d352a11076634f809115e607641948ef716822bdc573807b12e6118467c948a80f70ca404885c300f632620ecc0d115f61a7c048805303b225cc2e1821301963b0c6d8421381a22bec048869f03b225cc2e1821315ce00dc074c0e9141a4a7201bcae501a22bec0298a87158a116c01b8a711d4628147428af684272b9441c809100a6092a0ecc1d904262baa125cb412bc20c0c56280cb06da117c35480612221084e04885c300a62a1c572817301a22bec34f8e3106da2b1419180e9141a35946d841d980a62a1c572817301a22bec2ce84611c6221bc47440d18122022c068886108c103460298a870122022c575869f12e6010c57b8af302ce2b9406881732bc2227457341678122022c575804315ee0ca442f8b41176103465628053150e02440458aeb0d3e25cc0218af715e62b944c381730d4e28044fe896f1a763164a8485a70b4a32042ec846908ce228457e8b93111e2bb4673916122422bc4030913e8123014c5438ae9055600cc5768afb0096159c577915f01a22b940ec8ae702ce2b149538661012225ca0b3cae905562bb4019804b22be0344572816715de014c543817315f6010c6f9886311421fcc57e41d995d20aac57680330096457c0688ae502ce2bec0218af715de159c0298a87065a3a144508a011be655b20b3c03315f6010c57b804b15de014c543877d0f0e2b9c10982ce81a32ba4019804b15de2bec02183291a66427c8a580d0806f1e1c573878315ee1df45788af300a62a1c572803715de1edc0b9854115f60344433810b01162ba4036843122be33c2085caef12e62bac230883c81a31e1c573878315ee1df45788af315fa0cb46e7808b15d501ee3c1877d065231d4a79405380a617740b3810b109601ec56280d115ca31d445f81d90efa53ca0ecc05300f62b140688ae502ce22fc9328afd04ba2b8c43681670216212c029807b158a034457288bf0bba31d49f5407b8216014c38a824b224e01ec3c081d929e5092e029871515e2059c08585dd0f062bdc903869b273503461e281670216212c02985dd01a21df43c18b411f3a2bc457b8ae715e600dc57787b715f6228404586bf15f903461e281670216212c02985dd0496282c3ba90eb15ee2bcc01b8aef07ae228457e87d10f1628f462c80d087af2bdc57792b7078a2bec465836d10ce2bb43098dbb14de29cc52088e70dee1efc7d883d70f7a5902125c2dd02ce2bc45b98afb0f6e))) (q (q (ReplayFast.packedGroup 6 0xcaa02cc033006e014c80b80590a92024c2698c9906060c7cabc8ae50c1a014c00c803300b6405c57e8a870fd24c4c577903d02e613fc8ab86a680b332642e18d0f00b1016e019805b202e2b9a02dc04b15f612cc577886715da184c37880330af200dc5798019154e014c54380130e92016c3ba88a5192e2bac230897308ca43fc4ef89e313ca35742fd914d230e094c3a484650dca1e54740405b84462bea025c033202e21740218af7006e2bcc57e87d100322a9c3a1887300962bbc0198053150e2b9c009854100b6017c26988350c9e2baa02fc8730096014c573804315ee2bf4019803715e6016c2698aeb12e6395202dc87300962bbc0218af715fa00dc0198af30c1a18f41954033806e0064574803315f6010c02d805f0a7e0cb4573405f95d200cc717405b95d200cc57d804329fa2ba401990f0806f00645538053150e0234572809915ce03a457b80370ec62bc402d8ae90066012c0688aee80b700dc3b1809901d2023402d80ff019500de074809900b6042c01b8ae900be48bc577405f80b600dc57485c301322b9c00c8aa701d22bdc0468ae500a62a1c34f89b700f6017c4ca94fd15f64cc4436925d28c500de0748af700322a9c0298a8701322b9c009808d15ca016c2ce8037026e00cc57d804b10c62bbc57181231246264c501809d13f23a1448c835920cd048e04c8ae701d22bdc019804b15de15040298a87011a2b9400c8aa70eb6004c6598d5d213248ac24d86fd15e1042e0748af700322a9c0298a8701322b9c009808d14ca2b9402d8ac5065e326442b8ae90b9201b4577828f1012248c84c8af081d3023402d801900a6010c3b48afb00660f543048ae88133023402d801900a61dbc70e832f0132010c1ea8afa8133014c04680190ede016c70e9065065d023602d8053011a1dbc75c8e70811b00dc02d809915de00645538053150e2b9c009808d116a22a445f8afb15fa2bdc019875b0a822ba42e180e9158a042c24d8499084a11642cb8a4f07dd042e4d88d5d0a7a0762046c05b0216010c3b48afb192e0232085c05b006e00ec01e810b15e21d8c9198c97192a1e74574803315f6217c42e880a8217016c57b810b01d22ba401987a50aed042e01b805b01322bbc5738019154e014c5438ac510122ba457b87b702cd026664e85c9118239243b484aa80b7016c025803315d240fc57b810b1c9204ec8f4405b8032014c4b9805b101e0264433846102462b9403d8afb1142050c5748fd900be18420a1caed15de00645538053150e457c70289ff1412218c4f288e715c617f4998833d13f1048e04c886708c22bb402d8053150e2bbc4b98019154e219457a812315d200cc8af8afb10c62b8c0a18cfd158a213ca3294d313a23b9c4cc81b3035a17ec2fe82d109963eca0a1c05b0132048c4548ae724fa05c45784123901e21949f5887302cd026602d880f01322bec09181d702ce017a091c80f12e600640298ae9288a048c1e2886115da457c0a18f9b031617a20a1cafd0032014c88e814328c9048e577886315ca2bf400c8aa700a6048c54341d781322bec845805a8247518ca038f6a8133016c8f4803315d2016c407807b0ec60264a538cb88133006402d87a7064a2bd202dc0370076006457b80430ed22bec0198ae900b645647de405b95ee010c57d801907aa00cc574805b1ef900de01b8af700a602640918ae900662bec02588b510c22bbc576915f0ace075c84a885d15ce2bf42a0903d0d4a3c9c5008af113aa1d8c64a946483af048c574803300962bec04c805303ae2b1467e85e91f35075e575812315d200cc025897300a62a1c5778afb10c2457c576803715ee006455394bd1b86275c4ed8c6717f625d44ff8e191bee2b9c29981d715e2217415141d780da159c3a781b7240a216421282028247026401b8019024628447ec831f116a22a480b84da8247026401b8af702ce47a401b809915ce048c0b38ac515ee0064553875b00a62a1c009876302762bbc2a081d70b86325c4df91bb1152116457e84991362357400081d994062b8c93f869683af00dc57b8ae70246026409d8aef0a82014c543876302ce0064553884f0eb6004c4b9928103ba1c0c21284450936576c4dc8d5d0a12256450187bf042a0aa46a0416795ee2bec45a885f15ea1e945788763187a1c0c2c590428247026401b812315f63e0442f90ce824700dc57b809901d22bac81a897315de15040298a8700322a9c3ad801302461d8c6ab92591a0a2bf422c8499135e357462c920b14061d048ea4123806e4a72074c31f0b8643d463a93b4813300dc00c80530132012c0198ae90baa03a408580ff0ec62312085c0e915ce012c57b81ff00a62a1c57584b300962bf400c8aa715ca042c576864d14fa42648f4410b80a60064025803315d22a9c543801310e612cc57282b114ca52b4212886f1e9e23a4a31899307a103a6025803315d2175457b8053003228441978c3b23d1032e03d8ff915f5026604c803700f6032c57d40d18f4a258c23e8af4819700dc7fc4099806e01ec57d8aef15ca2bdc0298019154e2a1c3b1886100be2ba48af919115ce21741b4405f80f62bec42f928d15ee45645728053150e2bbc00c8aa700be2b9a03dcaef0032014c5328ae515ee2a9c543803315d24a743b18bc715ce004c2a089570f92017e522878a806f) (ReplayFast.packedGroup 6 0x1834283410d80ba042e2ed8a1927b103fe1718df081d70b2499140e982320dda068c35705a626444c7896f12fa0ba41a294ab050e0514023810d1989032e1ab82d3061229ec53c8a8112de333c4be88e71b960ba4420834529560f4c80a83d10412044c13d8139008e333205ec84314aa330c5f88bec81730c9c03b80dc816f2d5c5aa8dc7163502ce14d8250814f070c3b392ca813b297c50282ad213634c204cc3b11a622624388893b1de9025e66782ad023901ee16490b50b4501a600c8af910ca01a42ed85d30b822a1c03d8a5511a22b1404b8afb22823df41e08aa6812f2a1c00c8af911a22b14afd88431146166c7bf407b95ea4ae47178aef15d6006457c886715da26644b98461150e184c67785fb15ca13144568051107e45044688735154e2b141648caf08a101a64338aed10ca2bd4441801915f22b9c025869f0bae16fc5438aeb08c2014c4078069013225ec69b933510ba01ec49f809d012e4e3a04ecd3721de306c01c8a390fda1d14232809d0e39025e3e488ab04f21f7c345925315e621a40fe87612c8a534cabc87e9006202242cc8445293e4d6490083bc80f72bec00c8af915d6219c23090ef0f922b9c41b86df0dda1bac372879f15e22bcc3b092ef10d21cac0ee8ae308b216a404b9161119e0a344a08345191e23a41b28ac500f632340de8c29154d027649f819b03ce380c6268f1a81332a1c573801915f2295404e8af302d22b1442e8afb1c062a9c6438f7a80d3014c02585bf15d6175c573886515ea006457c806913c634dc511809d011a2bca034c04b00a622ac43385bf08c22bac2eb8a8715ce219457a8aed00322be499a80a7017201a404c8c1b12f626640468af30fea21a45718e2f01d6187c1b386010bfa132c264865b113e0e841a3834d05b60b6411f8bd8813322ac433846115d62a1c5738aed00322be452a809d15e654243a28e51011a196c512885d15f6026430f8845228a0bcc05b80b315c603ac1b3811e817321743d98afa814f21743da8afa80d3219c576804b0bae2a1c00c8af90b7e2bac029880f08c21a7c5738029139601a452a89af013a2bcc3a284651ca230b42a384990172211204eca5511562a1c573801915f21fd47018aa70eda3bcc04cc0192c2501a642e805310ca012c2df85d700d102363a28f3a80d3006457c8afb183622ac5758ae715ea21a457180692bf6295c7be814f158a321c55383e10eba3cec579406990d22b8c00c8af915d62b9c03d883f00d2295c0a78ac480f722ac573801915f21cd43a2875d15e62a9c3fa868d0592475c395841f2ba60102034cc1b15ea3cec5798f7d27564942029c8652571012e4328af5138a006402585ef15de2b9c432885d15f6014c456806915e61fd420896451ef901a64328aef10ba2bec02988ad10ce2bb4309801915f22bd43a2883f14ae29a443b8f7d00d21de4164964c80d3006457c8745107e297c502892514ba288c6ae8a87154e3dfc009929b0a6a045402fc14911fd014e4338aed0c26006457c8ae52bf6295c5348cb50cd1012e4328af50b8a25cc433846115d62bbc029804a80b7098c5f5405395ce219c5768a5f140a402c02940598f5a38ba029c86715da38bc028ca5713ca184c818804e80972b9c00c8af900962a9c3ae883e8097006457c8ae711be2bc42928ac51ade00d441f8ae515ee1d144568af30fea439a021c6131c4100de6e38ac480673fcc00cc01915fa00cc57d804b0cdd006600c8afb0067010c57b804b211500660258f7d10d6014401b8af3009621cca7988bd227a014c543803300b6016430684d315d600645538af115ca22c43e18aed08c2187430f90e9186e2fb202dc051006e2bcc025887329e622f489e8ae700661a7c7be8af10f6e0064553873d00a640d4562886b15da016c575846100d1016e19f84d280b3014401b8af3009621cca7988bd0066175442a83031efa2bc44418019154e014c5438ae50f8621b45719463257e52544748cb51d9e1f94539813f11ce1f0406d4051809600cc01b8af310e653cc7be8af100322a9c0298a8715de01445738e0f15ca29943e188b112aa273ca3f405195de012c019803715e621cca798f7d15e200645538053150e12240288aeb09a60cfc3068ae514ca265c4aa405180261cf436e846519a6274c2b78e8d0fce27f448e89af0f86377c8c38051084a29ec8cf8cff11fa3af484781470c1a44ac05e404b806600dc5798019154e014c543805b15fa405c573874900b22bac232804b15de25cc5bc8af70ade26bc1e491868097017c56280370066012c02d901715ce01645758afd15f62bcc4c680a715262bdc7218aec80bf014c00c80370066016c80b8ae7150e01645758af308ca2a9c3a4801315fa017c57b8775131a30d4577897315ca29940b9856f13fa24744d786a7051e375c8c3405f806e00cc02d901715ce01645758afd15e6390c5bc8aed15de526c87d4059806e016c57e804b15e60064553805300b21dd457b87d100f621b402f8ae514ca42444749463056247f202fc033006e016402f877515ee014c02d901709a618345738afd15e60c7c81a8a4315de4c4c195407b80b21dd402593ea80bf012c57d80590eea2bdc00c805b1c19016601b803300a6006402d901709a618342e18ae715fa2bcc4288c9900b20cbc9b08c9b117e2b8c5778af710de)) (q (ReplayFast.packedGroup 6 0x167434380cd0a461a3c21c8ae70ac600d42818a5f140a37dc634849915fa3c5c33381af14b11a3e066852315d214cc34f92ad15ee1a1c083960f0036038c5008ccf178220fc3a58af10d1e2bca071cae9060637dc6348afd0cce454c355860d02c6546424c40cd95d214cc34f92ad15ee1a1c083960f09260c0c2ce855f0ac20104066802f0a06006c15e869115e249243a584b5107e038c52f8f17140a37dc24c46918d3e041c2b0855f0efe36aa347c533020e583c00d84930606029c3438683200d1a1e2ce869f012625cc8418d3b140237dc352917529f11a0e00d843f0172033a340c69f2ae119fe2b691830e8248fc8fa90ef186519a62e09129200611ec748801d0972140c291855e8ccb14e482342bfa94646ac6588245236500360069291057e0c422d4c5a91e52173232fcfbf276d14fe29e853f0061195e46186d708be0fcc725435f918615643bb8ee310660d7c1884171918605c232ac761218519462a8856f0dad193e19a84028c9b1564725463f8ef2230c164817f1b5a435231ecc110aae181a31dc0f9093118e62128e4c8c6f230c130877905922d6c00f9309053e08c231acd770e5d141680184450b8a400c90385050ba2515c09381c903bd18ce17d82ff039e0cda120d3ab0ec241c426987f50e0607249ca81f32c8a0904ae3882d093a414a314c761176a1c0a30acc59127e1e4c44342bf88861ac205cc181017107be3b387f903de0afc397882d095a1c0a0d2c7791ad503de83887612bfa0694ae7803101ee0d4a308cd050c1600ec79482bb06a5182e603832326d511563b0870320e24564305949f08aa3412305c03f0fee35dc39646098ece3d1a300c661086515ce45c83810a56261444087f7254914de2c38537008114ae45c90e688d715cc47a43a58b821652120c803048259121a4c8ab24a5096eb088abd0eba2cfa120c52b0a424db49d587612af21a1a0f2ca5714d2502430c8ef082cb11ac4d489ad11a6079446e413f8c1e0cba076c3a501da0d241a383d107a6096c120883905b6059409f8db50c0517f6372905f279117ce37287dd18a117c694780408bdf22b43fa90e724a117b6b0791a5020d17ae96a80408773041c45783b9057a17a61818e412c1d01462b687b300a1179e5dd83288bcb0b4c4bf45e38ea229aa15cc1830a7e1b4a088c1110571177e16a89528a5f0cac29740af8cce02ba2eec30b02190e66af583988bb31a1491245d58be61a722e8c5f30ca917362f988708b9317cc34c45c38be6195a2d7c5f30ca113862f984e089bf17cc26f44e38be6138a2d4d4ef15d9169ea828aec8b4b18ec576459b8c7e2bb207cc0f915d9040e0818aec8b1718f457644d589aa2bb22c3c69115d915c63418aec8adf1a0457645498cfe2bb229fc63915d914f631a8aec8a7318cc57645378d1e2bb229ac00d08fe34121b1c50306c514bea7c878e828342f40a045278ace2db2288c78500f514361b28ed4805b00b489c4307860e47aa284c6b30ac5122e2e2848a8143171405041598ed6056227fcde5065101562e9805489f71de4b1744ef89de3c72168c56705a10eae3ae83aa862f0c5c6c844b78eba537224bc309092d111e22384b689e322ec96e40cf8efe033a03cc77300f1139e2ed8a3282ab1dac0aa44dd8eca2f4226dc7f70d2913663bf943e813f1d9404f44d38fea4bba265c64b0341131673183288987588c20844b3a63e0ef2256c41d2091107e7c8841e894310fc21544998c162bb202dc54102ea24d449b88ef002a14d424d918509ea1f5402d4323905a20a416083c083bf504419140198032077a05bc019016d124e00c8fba820f0064083409b8032026a238c01929fd118e00c85f088c30064b19445f803230c222dc01927bd0cc600c8330887300642f3433780320cda20fc019157d104600c8b8487af006459543d5803223321e7c0190bd50cce00c8332866b006419a43c980322ea21e0c01911910ef600c8bae876300642f7437780322d9a1b4c0190bd90d6600c8b54869b006456e434b80322a7a196c467065a347a19fd4a329ae3f8c2cb433d95e2379c579432f8ea24592179c2f327510cb614587ea8657006499e8af88653006457c432580da4d12191c0771da50c7e2c0858300d6310a179d0030a0a08ec936934723ee4c12171c019118e0502167c38d04bd04b6096888085770694b1b42afa2f60a4a155d1591ef90aa603f8da685472c6c3078b20851f116465e428794aa3164a318c9315f908e61848dc7108618a43138a55199e1ed462c8fcf17d63cc41d48238833728ec16b819a84db3a3c27888f084a70e9c8cb83cf12562fac12d90d684a30e9c6238fcb1e95092e41a86fb289508fe23b80408477021ca4b4239845219ac5eb422994ae29545348c591e86221a10fc2891a61084e3e18f5284131094a254203828e052c84141ff8b7e46ca0f3c7451e6d077e17f82fb039e54320eec77f098507662ac88ab1aa9075e13694d6836720ac35c882c835b41c433295a4833715c44f3418b91863cfc188417185920d2a0b3c74725361b9468990dd1e06052c6984063917631e44708401030a018a0a7c2c9063610020a4c31b03bd05167488c410942303a0a1c84314be249408a9212827732b4a6b413985ee1652091c1870bae15ec6089420823f46fc47e8c64823b1b746898f528227) (ReplayFast.packedGroup 6 0x6c1818af1098a013452a8a5f18b228146fa86a70d562bd429980b915e61dccb33804108f2217c25f85db29f102e619487d11c6501de03c807729e601e47fc4077817201dc194960f020e006c24983030efe033cb2d80e30b9e3d7494a93a081c70ca403c8af700522bf4579960f001603364b98e34817301dc194960f020e124c3b9809309b23b92049c3292c1e002c083852912e62bac03c8af709262bc40268a551a6e024c22c86f90b56176c60440938652583c08385290ee601e4005801b0606024c2ed9209007a566a049c0290652583c00581070a5201e457b8aef15fa2bc40268a551a6e1314575877300360c0c5749445019a024c8634077865201e457b960f00162bbc0148afd020e006c249830309ce2ba403b8af1098a013452a8d3701721dcc2948aeb288a1be406690c708b2024e25d8093084a553c78a40b980520ca4b07800b15de01e457b8af1009a295462c94f3172645d203bc3292c1e124c083807915ee00a457e801b06061dfcb2d807715e6040439f87d117820a9452e8a41103614cc05c8aeb0b9e3d7425f80a3047d02e6194960f00162bbc249810709ce2ba403c8af7158a00a457e8bc114aa316439f909d260615da03bc3292c1e124c08384e715d201e457b800b15de00a457e801b060614a40538aeb019a027c03b80b901c6024c951823c80f30ca4b07800b020e2b1424983030386397426c81f90f0a0eb400d82c9046e068c5778b5b105a22e4299854f0aaa2beca7c8079006252ec0c083ff025e0dfc7a88ae30b9e25cc80841c38926041c194960f03f20c0c3c283ad00360b2411b81a3158a2bc4924930b038507e61d6878505920a7c08087f700f1070e0e187852be2153c03c8af306521ce457d883f1efa07b652b886d03d7000457141c3875a006c1648785046e068c40783c522f235c42048f1f297603fe0bd8c0680530ca4b078107092600a41648785075a22b451f8d8517ce3bca014c3292c1e002c5778c6910ba2bec24980ff030205ec57b81070036122456283030f6e2bc426c877f0102033c0188ae909ca00a439f8af3035f599c2f840298ace184c3db87bf194220fc732802914ae0f644d28c6713ca000421b8583000a3a6207fc85d18d2002c0718af7020e2bec07f808123d103fe5778c6915f6184c0308af7158a2ba42b3858313aa29b472280918f4e0242071c00b15de2b1408383031ea23c542ed85cf01262ba457589730c1e429c07189df15f6319c53480fe80170ca4005854d035e0abc083801b092617846c18187060607ac0e180a300820af424641c383d60ca40d7810709260c0c157800b0aa6018c2f0801b030e039c6c181ed29e61dfc250823303861e320f6c107003617841818493030e48245758329035e2bdc00585531b06024c0738459094e28741198031010a2ba41e684c50e7e070c5798475107507ae083849306060ca40d782af0016154c031854d003617846c1818703d6010405181ed096a121c0fc41ed820e006c24985e11b060ca4005854d0606061c0d782af0aa6018c0f580410146039c03082090ee607b425e883b084a10f421f8ae9288a1314a254209820e006c24985e11b060ca4005854d0606061c0d782af0aa6018c0f5804101462bdc073806115e607e4a79873f04d610ac5749445041107ae00d803b03d64824a7984b92821002eb0781af055e041c00d84930bc2360c0c38303094a002c01d82bd03d648242039411117653cc25cc4730941002e00d85e11b06061c005815d17c64822005c5e10036061c073800b178a1b6409888bb096a07e4a79826b24c112d62f08187003614a40f6847510764822252c5e10036061c073848d0586123ca79877f1ba612fc11984c10062070c20e8076891f22ec11586da891b08d4203877f117653ca157c5e10606041c00d8493030e039c6c1815b2412123424784bf0972002c3bf868517c653cc67982bd11764f1c157448f820e124c18185530a9a010415e8cf3055f08d4116877f1a5253cc45d82ae8017178400d8bc5097e12e409885910efe002c6cc448d820e006c2f083030926061c6c1815b241211cc23b85b32822010467982bd270608d40e184a729e622ec36c41afac1e041c24985ed0d763b0439183ac81c70ca4b078ae9020e0c0c2b280e3035e1cd441f8a5714aa297c6338d37140a160c84189610d4e01840498ec902c63c5457341af81c60ca4b078ae9020e124c18181af0a66033435282c9140234ec6678961107e123457383ad0a9e1554857807918f2068ca5d8d70835f038c21283292c1e2ba408384930606466c57b8e2115ce006c25d845912c234e469d89cd00c2280452f86a7107e2f040b184c515e63c5423c9667014e027c2f540e38652583c5748107092648ec6fd8d970e6a274463384591a6e27fc84186a5012614cc2478ae7003612ec8cd83292c1e041c00d849306062bdc262873f0d06029c57940cd95d2041cb07869f092614cc95680cd007a05ec2af85610a06006c071865b02ba3d7425284b5035e280453d8df718d22bf40ea95bb2a4506beb07869f092603340bd8107007a158400d8533255a157c28180e302ba3d7425a8af7199e20fc3a5868115e1038e574960f0b3a038c04993d71afa1262071cae90606037407180611e2e280424c89d51f49033634f92ad0a662ba457b960f0606))))) (q (q (q (ReplayFast.packedGroup 6 0x2bcc079807780ee295a03cc3550d3e0ca44438e3914f629e4a738ccf000203cc5718af303fa4ca2031c3550d3e0ca457d8ac50cb625cc330806315e603cc52b8a69000221dc571860d29ce4ca42268f2280c71de48eb8041014605842db85bd020603e42e2847f27a600c4227958c80b70ca40198afb020e00440148af709260b24562960f06062bbc24b88c3264605c41d0932915c6000453c88890f922d6a019c883020e00440148af70ef2124c164800b06522b14b0783c5060645e48cd8f5900662bbc24b8187019a4c8a019c69f20a500a6194800b15ce00a40198aef00b62bf401a8a5518b2268c57a8c9303a9016e194800b15ce2b140198aef006a297c5028a5714d215041878493078a31a442e8afb0c26010c79a87bf0d5a198c3de8fb680670ca4b078493030e002c5738757158a0c0c0198afd0772217457d883f0d1622bc52b8a5d14d200045208ae3076e100c2039253054a038c3e4940c806700a40058ae706521d5c562805b15f6018c4d18af503da00ca031c32900163374573405b865200a40058ae70eae217c57a8d61134500a60058ae706521d5c407810709260c0c1d080910052217442f806315fa45d457a802f0c8e1f3403c883f18b63ff2014c0110122002c57383290eae2b14187810703f6124c1e28aef006a150452e8a5514be29046ae8c59140a00a47108d1d022e04f40ba805b126e2bcc4778767002a4032014caef078a00a41cd40918652002c5738757012220fa088d1b3010a108a080c37d06fe46ca048cafb158a295c000809081c70d541fa8dfd10ed02fe2e591e280b322ec89b82c31d7d00a6336866b110a206c13191951dc20442008c02915f600447fc4029a53a0046578801115fa219402c8af48023124c1e28329158a0c3cb0783030022041c164932315de002c5738af111be00a46ec8afb017e036652a8c590cc2184c04b40bf95e20ca40058ae70022124c46f8a57158a00a46ec8afb00ef000434b8ae280532bc4194800b15ce583c18180110926041c164932315de237c52f8a0514aa316452e8a2314ae29a4562860d0052058c0bd87110d4e1ab4336853300ee35c457d87c31e6a3df47a987f11ab62bca03bc493020e0b241d083eb1c7e2222014caf10652002c573960f06060044249810705924c8c57788df14be281452a8c5914ba288c52b8a69158a0c3c1e283ff08120e8445c8afb19fe331c156888900021f043e18f3515d644243e48ae31ea609e41da8af326d61db4395401180162b9c1948af10ea22b14b07810709260d54008809315ee1db457986dd00ee2bbc24b8187017e2bf40668afb0cb20ca446181870052196c41186d718de172c2a894450d82534c73f402980520ca2066c8c318f20e044c0855728c20f6c8f9818a817f124c7568551060901de579807707360ca40058ae711be295462c8af310be2bd4052917481274d445784079892622ec194960f030e002c08385cb091e12ac36a854b0082196c15e85e900530e849fc401195e24d74578802915e61b740058ae706521d44b078493078a041c181880f059201e48bc919b18f20e3c29985010a0620ac92487c90022291c2328aeb1e462ba4218849b136226bc50a8c1b18323c3438d4079820e124c164800b15ce0ca43a88ac515f601dc577849711863d6436080bf15c501de57d835506522b146f38a5714d2000443b8ae3009b184c34b402995e20ca4b078107092600a4026818702f60fdc5778079180e439a026c02915e20ca4b07810709260134577807700f20d6c1d0800b15ce0ca446f8a5518b2041c24982c910561f243fa888915f901e60058ae7065200443a8960f09262bdc01a854114ba35749cd849b18f210942188ae90c9601e203bc00b15ce0ca400887512c1e237c52b8a5d1aba01dc57b8541093610942188ae9273621fc03cc59901b2164a03bc49307ea2b1445c8afb00021eb45718af5216a4ca2026caf10652041c249804d057a01e42f685e900ee2bda03cc03b007e301203bc49311764e6a026caf10926013445d88c327390136014801100162b9c1948af10ea22b14b07810709260c0c06785ed05923d641d086c100822b8c346815f15fa013436b8c6f0a66155c5748c7908622bec24d8001136101361aa860d09e22bec98a882a8053041c24983030f360b24067400b8652583c08384930606006c026807715e61dcc005809307e61e6a005c3292c1e002c083807715e614a44b98aeb0ee601341aa807915ee2bbc0148afd09122b141878493078a1bc426c915915d202e457d94f9102238e471881b90c4a1f643eb908f230902e61c88ee480ef0134194807915ee583c0058aef00522bf4249873f0fa201dc5788bc11e02295462c945f2c1e041c00d84930606173c06680b9025e0642066c0a302f651640a6858702c101de577848906521bc436e94f318f20e04a69807715d2132c06640778fa21cfc5e08c571cfe38d452e85690aca15ac28b866d14460592026c07900520ca4b078107009a14a457b849300ee05ec0c08af315fa1f4405c80cf9ff253ca05cc73f2c1e173c083801b09260c0c3bf80cf08564a5422c8041057a08d48aa8bc0809b124c194960f00ee06040bd810700360c0c02684d90efe033c01881af01c50136194960f001625cc575849300ee05ec0b1807915ee2bbc0148afd020e) (q (ReplayFast.packedGroup 6 0x22040978d2902a60fbc83885511fb508b62df86430b2622dc1f1841d093d0886a3180090016210c52a8c5915fa07be644917483130ca442f864322ea53f40f785bf0b26002494c8061003e0ccc005886329a6518c572823f235e062497d86d30b72196c5f186851fb608bca3e8a5518b20884116834e845f1cd412d95892bd508b6a2d8b16844316fc5178ecb0bb2196c27541ef801207b600588430323295462c84ec80132174004405597120e9c584400980120e1ca318a310c96015419493a903da0644123917483db34f402a41c5aa2a54720dfcbad074e2c420a0cbad21562d9202ac85d10be00241c3946314620d54194819100aa0504265884314aa298462c88e715de06fc5978e37154506fe7b58cff042e1064548414180aa00241c394631462192c0f78355065206448ba82c3037e08bc0a041bf908e07b452a8c5919260a645974141968a1d445ca405580120e1ca318a3106aa0ca40c88055028222dc8ba8557005a2b942df95fb14aa298462c88e707a20a9441781af8f923ff202ac395072601520a0c0091462192c0d792990b7e164c43d8140835f0024518864b03de0e1c194819122ea1184116400990be21740d783290322002404385db237a08ec931825f035606fc2c58649038a165c212843d0442091ca088c4115de2bf49908eab1cf6324a123cafd188e08d2110c86328c506fe00493d9035d00260d78009237a097c0df8009035e0e941104209a306221c3308b5c828b2bcc39c8b94801300242c8858b035e051412f80890442132c01883290322091c062886310f2095c104961884af03140e58785058a585c984882b1eea1704a51825708e600fc01d92fb0b9216ea123c1af04be0ca40c88afd048e1cdca5a816515dd091e2e0847b0cd21dcc08341a784f2533c5c04009811205140d782212252132c01885c103ae07140048331048e1e141629617034e091411884b1094620b42d685b4848f0f5444041458442218c1418329035e46dc32186b7028a518c39b8247145d097e12f8e5d07a9088619495fb0442295462c886328c60a7c8ba414d829a2bf2110c1af236e0882116c84714aa316411986b684430a0c194886322ea1adc1198a7b199e45220d7c85f035d06fe1168648835f21741108c0d0c92162c3218329032206fc04381af204e218c5778287108106fe1108c0d0c9206fc116c2ff038a0af20dfc19106520884321858b181a0c1415786490b1a218c116801f093e11fca5181c506621db40df430588c22bf44238a5518b23b2c3308440857b0af417f42c3845e2e2215ec1cb08e10abe0c883290442190c2c588631086295462c9463053f08d457e422190be217411042798cc25472135cb0921823962131cf4b211a221a11fc5010a1108ce1198b27163a3514594423384662d8c5b29223160908ce33890ab1e9653246a28b1084432bf411082332a4e45d41948191047e097c31988b7011232e439a8236847f08841199175065206441418461046f211c52a8c5915d619c47654235992642ac5ae4221a75208cc14194fd0b7e164c94c80890506443c8d98cb9089a074419882f90a1208848d782bf0c6108ce194819110c645d457e822f95de518c6238c92845b210c104ca5518b22bf40fcd4631926284c84841ef94620e1c22683510b3104ee09d803083db2a5455181b98cc24fe20d7c3930c5906461cd832b03464d1c69e8303035e17740c881c306060cac0d781a31a7a4d1c1eb841106ee2b8c4038c5b0371070e441946312e6070cafa8a5515d62bbc5718c59100d070e5918b190ea24fe20dcc32b034617740c895f5065106be1c38a5a8347179c5de83d683230cac57285250bcd05ee0c385d70af505d60a5923c82cb198473e4163807a1c9a0abc70b217a0bfa0a6cc9322e904f63b2847b1a09041e62a85b4820714f429f8c11058e466420440e3845a08bc3c2801e819b05ec1648833145a0d6c281815f02ae126205fc4810e5501660c38059019a469204cc8b907be51841e18881254a0f6a048c5db0b25018e2e5806280f3172c5f180bf0a1d01de3ec89b280c72f8c8ed405b83f23c7a019c6430bae164c014c44d0621004644396030d49002e24981070652583c008802915ee0b243bc800b15fa22b451f88ad05923bcc7ac8c828017041c008802915ee1de424982c90016016c34f80630f9220b40198af300ee414a019c05b0016124c0318ae7065200cc57d8ac5061e0f1407987db01b208f203bc107002200a457b877909260b2403187c900f1018e0058ae70652016c0198afb020e00440148af70ef2124c1648ac52c1e0c0c03b80630742222453d8a79199e00040798ae315e61b041da8c0700f320b4290839880ef002c573832900b61a7c0198883020e00440148af70ef2124c164960f02c605ec03b888914f629fc6678a0501e62bcc6038079184e20b44b98f3880ef0ca4b07849302f6058c0058ae700b61a7c0198afb110600a457b8011158a0c3c1e2810700ee010413c807915e603cc52b8a5514be29a40008c59140a3cd404c866d110d01e60208779180e07bc19181fd0ab501de02d869f020e00440148af70ef2124c164807715e61fdc613882d15d625cc2998cf680ef002c573832900b600cc57d8ac50e8a03cc780807680c71a7c1948afb0ef20b2456283ff00f225cc3308063184e) (ReplayFast.packedGroup 6 0xfc41d78428833b159c30d93d0832b15bc40641918a8e11ba03ac32910be2bf4016807522ea218ca318003032a06445748af515e6159c37290dd14f6333c4cd884129a61d1c6438aa683371f244f9948e832b01d40c4c86328c62bc457a8af30e722f9203ac86328c601d40168afd032a0644838818903562b944218a5719c22b146e58ae2832b45d400181950016534c8f28af115d22bd457386df054d06568ba800323ca2bc45748af515c62b9c2b386df0ea235b419785e327f220fc0d585f500c2295c52a82ff12fa31641aa8d2b2121063e6338a15001647945738af115d22bd456284310dbe1d442b385850dfe0b848ef4075805a01d40c8818f15f906460058c870345063e43194631086295462c81ee8313321c1f4417d831e210a03acafd031200b48ba886328c601d40be9321034621040c7d21915d505f6016818910c6518c8ba817d111229ec667884306562bac1478ec082fb1e142ac88b7203101d62ac88b70ed6136c0c7804103220c0c19581a30bc2006c0be8ec101ca01d472d41918ab222dc3b588290f9231220c4d17510c6518c57e818915e657fc0c8418995fa062439a819199524fe20c4cafd03121f2444495f714f506263958459197a2baa0a9c5c70eca054a0b2d30d16c900b67fc802d02ca002c65d81a282cb0ca442f886315fa311c8b690908297052c10f415388f6472a0a6c177249d04a62168bd881df15c4020402d90be00b2048c567179900b657a802d15f9011e30d8ff4805b0ca4431802d15ee011c39a825b0eae2c6496b8a7b199e210c1848c8d1595011e4318af70f9a46c2016c863005a0ca43a686b714aa31644d187a529a100b6230886300060f245d68b29167e2c445a98b8f124210c452a8c590f5e39643d887e322ea159c3e7950111e1005e0018ae880131d5c573400784b64eacb04400386522174001802d00122cbc4318b210926210c52a8c591f2a45d2001c003002e397443181530006005c0238009005a45d40038b45162e50a45cf877901e6295c67090291b95001e0048493188a00240168003000e198484940078926490458484c306ae001c420877914ae338481482e6810b2d8c7378b3c80e70b549a94055a4862d7200bc047001200b4249800315fa005c42f8863010252d4039825d03ee2c34584873f00a901ce2498adb15ae2b1c1d38cd4808f002401684930006456400b90710356054c431917517fa124c58b8b090cc23f9a00bc009005a124c00186f10af22bf442f8863010a0e9c04882d306ae005c077814d14f629e4540896f199e25f44738dcb05d2405470894ab068a0dac0ca81bb008e251c489807281df09ac5c18a75166d0246004802d09262b4c623814c810b2c245878b1116021f343ab805582ca45d2001c85d15fa0ca44318091001200b4249800322ea015409480ef16462bfc88e8f6b14f6333c42088d10e720212077c009005a0244431800322ea015409484930af2062453d8a79150225bc667897d11ce2104708819105a60e9c1ab8dcb2956491c1748345032a03bc13d8d931216256c467902b033906465858a89041a1ce4554852916190626004802d0122218c001917500aa3daa094c493188e0d3a02ac4930cb61984748924116422df45848ad300aa2dfc39c86dd1082295c4be89e70bf252aa042ca8b0a522c92001c009005a124c43180910912210c52b8a5518b234dc8ba8085046a0824a688055051a000c57f8b1d05a60ebc87e856d21de279c48086dd13564202001c28d110a27947a59217160a43f42b690ef127a000c094867e8007000c2098f9882531b740cd409195fa0ca48ba8863001200b42498fe7092619849208b2116fa2c24569805501220d5c4208a5714aa29844be8c5911ce0d1c92383d301de17e48cb90c91f8903d66ce8a7a81232df43a88b3680ab01545904085959e19c41a7402d90ba190c004802d0bae021409488b710c603d42ac86db030605f41418091072e3ad41378275087a34b4aab882f1ebe2f9c0d4412990be0ca401686430252448c0428061032104a61948afd10be04a20a9c009158904a6004800b10c645d46238232810b0ca4004812910c6534c016800b0c86054c891806105060d540428ae1168a067c39a875109fa2e52042c129005a054c00486432246021456241538252218ca31800929a600b4005815315c22cbc58b83571086295c67082e900c234b20a9c00910c6534c2eb800b0c86054c14183551a5a133c03087352a25054e004886329a645d442f85d70c86054c2ca808590c60024a6988b700160184042828306aa3ad40cf82e90e6a25ac4158c591305054e5b88fa682530ca442f802d0c8604a489180610012002c43194d302a62b845978b45175a2c5c3ab945a82a700b42eb864310c6518c00481291e46448c030800b02a6133c22687351cda175c7b58a2f0cb617642ae95b50b6d054ea69800b08c24f84a1a8841033e29541ab945d18b2268c593412990be00b42eb864329fa2bf4004800b099e1cd411b9174805b190c01685d3031222dc2ac81530db604a42ca4189865200b432181892532018442f8191801244b400586b727c2218ca699463286a064453d896f199e0ba41ab945d17922c8a0c8cecb22e628ba0c4c85f22ea0644afd402d8312218c0168221065100b645b864300124a642df802d045a))) (q (q (ReplayFast.packedGroup 6 0x31c0248afc8363000c1aa8c7905ce13940d8846a818f000c16488b9064e016c00185c5018e08048ba886310ba22e4a3085c9013216d42048d1510fa3c8a063c003117210042038c7910fa3c8c8918501018e20bc2be8d7880930ca4117917510be0244062885d0466002cb02884514aa3164024418f90ba2bf40488003045e22e40c7805b0652031442f90bf22ea58147808aee831f0244062822f10ba063c42f823380060b243c288b91e0a31e478f930911024d3c150961a833b1ce4579418fa2ea0314117867d01222ba4b02800b108a295c6338af104762b4c82e8aca81230314001822f19b6063c04886430b7e4a642c9849f02c634520c7c003030e0c9c2e584f104f90246062822f0006336c42f83292c0a3aac8ba800b108a295c57485670122279a066c003059222e4984919b0542155c63c881d06210316001822f117221740c780cd018a439c3e4876d0006002c43194d322ea0b2445c832904662b845ca8b450ea2211452b8985145a5484280888106aa0672119caf115de08fc57340cd831e08bc3b68003059222e4066852908f63c1463c813f180e20c4af3854f008104fe6c3907d08c50336574818f0652000c11782c90eda002c119885d117204fc8cd85730a564184a6987c9180e0334a1783a115fa2bc42b382470dbe279c9638a57073e46a2123cb81167a08fe3a88f00827f45d4005813f16fa2a5c1928ad4827f159c11d8ad3027e2b2a11dc00b15de0c94543418f845e000c0c78643130a155c188418f95e20ca4117800319b608cc0c79174846f1b04202418f95ce002c1cf818f14ad08ce00188b9222508be0148328845b2ba418f8a86843f2ba42b381f9954e2bd46838af280532174014419d99c244ac1744181863a060404180e682cb11142d3402995fa059410f80290006030442f819d04b620fc52a8c5903f105968ba8029033a3dfc4218a5518b2217c0b2419d9ff2067410fc22d10be002c4218a5518b2087a116c02915dd087e8bb8eca813b183c04e41f99d9645dc577419fa8be53a444293ca82cb40ec765414798ba107a083c6df1fde1792014cafd1ff2217c0a3917510c600a45748567020e05940ce800b29a62bdc57a8bcf15e50676001838d24d505965718af717862bd457b856714ba29545118c591c4e2a9c32d875915e625b40cf84591eaa2b9a0a3c14715f9054e14483aa828f45d4431885f0052051c16e800b15ee210c52b8a5518ce31645748ecb033a19d433b8ae3237e23f47fd8af4828f45d40148af7158a41647fc810710be054c8ba886300524eac12d883f14aa31645748ecb0cea051c5718af515ce1eac4d18ceb2009051e12d80032a024be4212934c820f2bdc0018ff922ea217c0838a7b199e20fc4218735001655e497c402596ca19c45a98165260e2fbc012828d0a32051c6db41ed8ace3d02083c1f91d9619c45b140298c86000c0f685bf0b2600a432181ed0b7e164c94c8061000622ec431885f043e002ca698af7020e1cdc4228a5725c6338428541078b7e041c005822d0cb61a2497d8c4108c2114c4224107830e1b6c9e38509093a12bc083422d8bb216fc74884ea84434a44001421f92f2000a0f6d1750006217c45d8ff903ee07b20fcc7cd1ff900ce019800283ef0b3c00141a38ada28da00acc67002a2fcc7e341898e8a2cc2048c86329a501d65f082eb0dea092a001c85d000500b630786610ace295c52a8a5f055a319c4f28c59257a281401685810bf61d04498840d219501c63f792ee8007217c0018328805b188479040158ace319c0c44003a2ea00b400a80750006218c57e94630de2203c57481a303f229e453f89e5140a2bd42b38aef0cc2183c048807127f1068e726842515de02462b38c930c1e3852024caef0cc24ff200bcb21163a4274592401586522bf4572801722ea0054016880f00ea000c0248b7d169a2e343078843107e159c0d18a7b14f229fc4ea89e5140a1604038c5fb0d4a1034264849109dd012657a8017000600b400a917515d238442b3880f0dbe07dc307884311be0c240d18a7b14f229fc29389d5133627945028583012217ec35280490992151403889151395068e3078567110e222c90b8f4b0fc20f2c36486a7125628044ff89d5031327942c182070b41005e8ba8015005a203c03a800314ae295452f8c6713ca31645028741002e2c6c5908b2716460a8c168905d0d4a0ab45a44017a2ea01d400a8a5518b2221c52b89e518ce000c90b8f4b002e2df45a68b8d0c1e159c3f082210b05005e52a8c5922ea01d490b8015005a203c001801716a22e042b3860f23c24af200bca5518b21d044438a5713ca00b440787cf0fc2271c00b82d103ee05ae52f8a0514ae319c307905d209900560c48ae515e208b400a8863212229ec66788432bf6068c29495f4802b08b40fb866d0cd6221457a8003005a2ba43e48f3d11d605ac18a831303460cac00a876d0f321cacafa8ae708b229743a88431136905ae3f18bd71e7a000c574802d101e210c52b8a5f14c2319c50288e7138e1ebc3d8906711e2087c0b5854507a610c4743422d80ea25ca110c5a107fa1b2210fc16b20ce1ab20fbc07515dd07be21784270cbe23c20d4c1b70ace1b7c4228a3714ae0b5416b8a1518ce1ec437f819d1885067e3ed8a5714ba29545248a2318b20b6416d929b1bd6) (ReplayFast.packedGroup 6 0x3342ac90e480b7061402d404f809e210a063c013018d04ae62c80751e7a460a083c5590ed63562066c76b0ba6298ca71801d180e0554a6c8ee8818f297c4928a5518b22fac47a8935121e487402240759a6e31642b690ab230648fc7e1828d1b6d0166001805900ea116a04cc46d14ad01d600180591dbe002c578809900b200cc26280748133000c02c92c480eb210c52b8c6719c21f0c04c883700e903167db86ac813302644214075906a1b8c370865300e902e66f58de321ba0a2451d409d92ba462204cca571d061f0c65087c111e23ebc73f82d71886492c5ff40598652016457440798fde1db48e78e7900f10166019804900b202b4005880f03aa0256421829d14ad016602c832880b70dfc11b405995d22b140248033150e01b4005884314ae319c82281d480933df4019c00315f500a677c8afe801b1fbc46184e8800708bc001800d071a0164014835f252208ac16381d10162055a006c00300b20034321831100b200a400680330c8601242fb400d845e0ca443194d3001600340248029000601641af805722ea217c10f40578c52368c726400d80b2000c02b81870052218ca69800b06be45d442f8049001a0c442ba85cb03da07e43b0862a80af000c02c88bb0052218ca69800b06be45d442f885d00920cd405c88810622025404e80571606159c02d40578006016445d802900920cd405c888106aa218ca69800b22ea217c02b8abb154a2abc541856700da026205cc00300b222ec431885d130208ac27882c702fe1b1c1ba840080af000c02c88bb0052218ca69800b06be45d442f885d0de21a7c1e288810622025404e8ac515ea2ba42b38d0715322cec3ae8056813b016400180290622155c45d88810ec242844198be307e6062a04cc5e513de1b9404e40958aae0da432b857502fe0fccaab85d480530ca402c8095005202e4578800300b2025401492ff00923dfc553886315c6016404a80290006217c97f917501321834115825920b2083452a8fc915ea083452b8c67146e0b6c116409980b2088404ac32915e2012404a800300b200a4127814722ea217c45d864310c62b1404c8c0f0b7e01842c994d3084a031455d8aa91506031c0838e5719c21ec46e681b11101031e39a93211b3e409a062c85f0ea606dc175897117f6277437f4099958a012404a800300b200a41278147003a45d442e885f10c602645588ac315764cbc2b686710dbe279c52b962d108a116439a89e1204d0266024800300b200a41278147036e1d4c00180591176190c431885f01322c3c36f820d14ae285467086ff084a1664440806106aa382204cc05905a606dc0018643117622041aa809905cd025642f8329012a45d2061c6c1008205fc201409999c2295c106409580922a9c5788af500161d4c56281a915d1015e169806d0ace36f4422861b0c2e295c52f8c6719c240ac492858520ae0bac63f8fcd126a015c1ec809502f2473202cc85f00b2026400180c303ee22e411740c3a2ea0ca404c800300b20e34024802910ba218c062942106062bf45778661154e2bd45788ae3150e08343a98a5f019a06e450287b102de17fa04cc32910ba012404c8aa6813b18e455c409995fa026402c8003005222e41c688810c1a217c8ba804915de2bd45748661013a1cd43a3875d2af21c1446c8af315ce07245298d05027a0c0c22c82cc813b159c7808e650fb610947268af2813300a442f9175101e01245538afd15de2bd45788ae90cc21d4c307883f1e021ebc15687e11e7a271c0b5405986520124014805910be000c431809d10ba030c5779175259e026457e405b961e2aa46838b0c80b3218ca69917510be2174005804915e2016c02c92cf018e2dac56181a31fa9016e04e885d10c62bc402492cf0016218ca69805b22ea217c42e8afd018f534c005804900060f144398661274e2bd44218aa91436295c52f875327e2338450280c680b7000c014886310be203c02483c516fa2ad45698b81161208343a9805a813b02748ba40cd8cd61f8473e409d90ba2bf4577885d009244740058003078a2ba4330884314aa31643a0809d1925031e27a8378818b000c1c688b92842167a04cd3a71552382c58687471e01016e36f81b714ae2974670834119661ec475385c10b8a1ebc1b08b37152a23e40098969238501665be8ab517022d745699241061a068a024c22f0092016442e80c480b3000c11780490ef2466c6b588b910be0b247ac8b5b22ea031c02d8f0500b231e426f885d110208cc35e85af2b1e301c71d81271b0e3b4a02dc85d0131012642e804880b3000c45c805a80932bf4431822f0256000c66d888300b2007c0968049019a2baa096c00311720e34645814f077605fc1ed915c80b30164001412b90c60124575822f11060264066c00b065245d457894d310be15b457a86df262d026600188b9071a0c6c645814f10c6054404c8003059222e43c28f0500b631e409640b980060e3414140918f92439a024c003045e22e4164885d012201243bc885f23360314063805b017208ca063c00311723d6482940b9845e21740488049018a1de4001919b11720b247ac8b5b0186301c3049053017204fa062c00311721de442f8b5b0e620332048c85d000622e41c6831b029e322c431815111020be40e5822b0256017404c4049845e21740628091031e)) (q (ReplayFast.packedGroup 6 0x188c43b826918ce1bc479a814b15e6295c6338a690c4621dc16f83c503ba0f9457a41b582ce2a0a0d3c84314ae29a4311887704d2295462c8a5f140a426c1568c6714ba288c659911d15525354563874702ce3cd48c484f7249a16042c4883500da0b940da9184805b00b4194417794560a72016c02d15f9052e4078791231213dc2c085670d2d00b6577880f000a005c0a5802d0de2016401980a59086297c5028a5518b2295c5348c67000a1bc44078623055a21dc84d8269014a2b5c56492391f063e2447e9189121613dc92685810b1205cc9f240a594ae29a4311887714aa316452f8a0521360ab46338a290672400416f8b2510da1f2c61586e50fb602940e24059908629844738a5518b2295c6708a69159a08245a78b1b016e3cd4937836d04723e0c798862711fa4624485924f04ce05cc93d402d82ee07ec016884314ae29545348c5901ea069c02c8200805b07ec3c8884314ae29a407a8201005a0166b128058840308240008b0283bf319c30c8dc30539052e0a58aef000a1de442180330592004434b41dd94ae29a4311887714aa316452f8a0521360ab46338a2905be2bcc57a86e50fb643740e2ca49038a34c42b489bb050a13320a5c14b02ef2b4c100840f1611052e1e2801703ba052c566821115ae2b1c56c88430c46295c52a8ccf08661ed43d98a6918b219ac8d1900521b9052e1e281df160608d40bb8b0d161e210c15686e514ae297452a822918ce29a45118c590cd6071443b90dd0296269c47e82df0e8a0a2420a89e683bb005c56281dd03bf103c01941dd8f22203c5818843005a075200bc0170651071679a8124802f2bf45778017223a2b8c002884310da39740198a5518b24ff457a8ae715e6295c53487b314aa316452e8a230dca1f6c86e87450e322b14a248f350f6a0a24481405f8c26017a026c84114ba29545118c5902cd00a657a8167154d005e14180291086295c534801715c22b4c56780f51e9a21b497540179086295c5348283002e07e45c48b2f000236ec0268b16802f00cc014884314aa316452b8a69050600040e28aef10da005c11c8af4838b4fb458481c518a6075200bc017164d00a60148ac481eb2b245698211158e4fb41289412805300cc57e8005050608ac014828715de0774226844510da1de46b58a2d058a00c434b800f0cc2077c07a93fc844b198434b41dd8ef2112c2e0912d0afe077462f8031144e0894a904283958a0a0c01942878ef21c0a141c00515fa210c13e82c90ef21a5c0088aee84ff166c2d2803084fb210c0f5c1eb14ad052e86e8f030296378a13dc3532302303a002c005065109e63b681568007000c305426f800616a2135c0030c210986001850484bf000c2e6425d8006174212cc0030b85095e001935a84a7000c17140b7800602da127c003091503f600180fc8497000c47442478006366a11fc00329f108ee001852e846f000ca4c4235800639a2119c003196d08be001839c845b000c5d2422b80060f02110c0030779087e0018b2c8423000c56f420d80062a82104c00316ad081e0018b9c8403000c5c341f980062eca0fbc003168507a60018b688373000c560417780062c52011ca691b7613e400089e519c229545308ccf18b234dc4738ef921c63b647c18bd711fa26f44f489ed12661f1c011924f04ce18bc0bb92791e0d06de48485b6802319840084005800a2bc20d8c9e718720cb403940058d6a2bf40028049006607544aa81a98e72210452a8c5914ba288c0c781a386ce48320c7c7c30e721b7468987c11ea640148794005800a2bca0bdc8c304c205ec994418b91861fc4414882b0aa253620bac84114aa316407d88f102df0dc49064151ac3a00c20a3c83905b648fc51d88dd17ae3cac4e188d309a2106a002c0330cde0012049c8d70d1a35cc1a4400581260012014d4631086295c667800100510346a8a8f6a819716fc0b7405980062cb458a94cd05a60d5c0658e591e96331c0689247236a0f4c140851b12ca0ad40118027202a44cc1294005800a2124019400595e2000c0028bb308fa3df2002c843000600cc0028a5514be28140a38af70eda01641e08f7d0fde20a4299927f15dd016602c81510b7e3df40b7c76d23c61fbc10791cf1cf24dac5f192db0b6d05ae573807515d5054662c8f7d19520a520a3c033000a2bdc164876d028e1c3c0a8808b02af3df475087ef216a3f7c395415194aa31641048235110a00443d6812d16b9004652f8a0514aa31643098010828f04ac57b413f96ca04b669b8c590ada19c48c18cc3247e1d046db412b8eda3df43f792e6819b29542b6867124364af2002c00515e1026e69b8c590ada04ac0ba90aa800b001457e404fa42e1f3c79e8f44800b2b1402c8579009e00cc0028753154d00163e087c30e1e210452b8a55199e29a467089e5000231647998beb11e224a4002836d1f9e485c1d48bd70cea39f428a8aa7036e382417382071072180a002c7c30f82210452b8a691e6623d44d088f912d2253452a8c5914ba32cc6708a15000a2aaa027cac50e1e01642bc83c5009e00cc55387c31082295c5348f330f8223e44b488f51342253452a8c5914ba32cc6708a150009013e00184b301361d4c81386f31efa1f0472980cd1562013c55a4005836e09fc15b821103d200142ef86e31ef210d2066c8c30ed6) (ReplayFast.packedGroup 6 0x1b600285bf15ca0db457387790e8a3294306910f0b2a164c6b5807f089a13ea02dc005101e02b404280110c82191427d404d958a001407880151cba00cc4218a5714d22ba48c98ae4802f3c6c00981e3233a1c7a00acafd014a03c40008005002a2b5c00b8acf02da2b2c110819a802f084456b83c506720004002821f15961d144208a5714d201341da80d501ee005a026c21115ae0014000821f15961d144208a5714d20f1419c805b019a005e5668a850ace413c675901b2635005605280f100020054026806d02ee001431f801680db03c400a804d02ee01b40554101969e077c5b040d3901e021604a8ae880db03c400a804d02ee0294000800500da005e1e28339101e210c52b8a5d14aa29a45118c591a6e3ccc436801716c22cec5cb80738136049200bc01702ce2d8c338808480db230c0b8886d05924ca40398645030a0ecc036407382e200c40e6863680db0b243bc81711186010427d85511eb64802026c015078a029407880010d3e001437880d3026e18fc1da868901aa03dc026820d040e07dc0dc820902d201b43a2856714ae297c6de8ed119c2249430d842722b601cc8e6404d800a18fc0bf88c3078a0ce4378880f1086295c52e8a691aba3ccc0b08b4f009a1e4409381011bf90586633846d2089049e5988aaf151e1d146528373231213dc279907482030ed40bf88c30aae4ca432740f78d1205fc46185cb0146181c36a81610aae049c12c40d58d1205fc46185bf0af61b5440b90d481a7034c019407382f206ec039893681a7005405280f100b602aa066c8c30b96061c10d82c10c0a0ecc1aa8dad0aea1cd43068ca48157203c04c8ae880b7000446180050b7e040402d80ab0fd206b416387351082295462c80d3034e1b1ca3787c911120e8406640d39186061c9918605080a01045f180d2815716fc08088c30f8a165402086c105820354066405b8b7e230c3bc817b059206b43e2910f0b2a016c24283ee802b000446180a5067203c400285590eee397407b82070412087c0f486710156062c66d89f3026e06e43e48747108a295c52e8a5518ce288c8d691711a3e116400a84470c1a109453182328157001410f81e90ce239741048567040e08dc1168cdb03721d1c68388450156297452a846908ce288c62c8d371e16080c448421f83d6087a07bc001000a029407880f70443000400288c313e621b49a740f79cba203c10f819b169e03dc5b0419b843e1ddc0c5848911860f1419c8cdb1086297452a8a2318b2066c8c18b6302ce2ac210fc777118603d410f8225003a0acc110932907da5482112c0f50b8e39743bb8559118612fc6e9847704b20104160805a8443230c35d81870c0a2f8a10fc0f50b8e3974461817105923a2412c81852ca2016a0f5c17f118615640f541bb99be297c4928a5719c201b47688e1b05d210bc1328beb11f224d44a38179239a06ea07bc0f7108507ae34485c70db10296052832883bb0d641108939069506b62df87e9058e062c419882b1eb24c240d686c717ce0a8400f840728f608c419a41ad8fd21c0cafe938910663d64a0886af1a2a16ea0d3c335081106964208ca514ba29541b38a2318b2485470f4177840e07a40fb816d8e8a23949214105961a2c1458092431c0203ca07ccb17154624e45ac40f58b8e156446186d117c60b0432640f186521a5c05240cd866a1002052c0a51589008e0118a56802f005c8d3404d955e2d443a3804c814b09f4019406f9cfa222490a83af120d019e4618549020a1934163853e80b31d1c00bc745155900460d28d8e80030ca457780a5002e203c000801100b219840668211043e082442193450c1e295c52a8a5f055a01bc03389e518b228142d08ded213603c449586c8819b19843878613108605dc6e38a5719de0a7456640118002029400881f915c22cbc3098dc6802300cc002801722b207f400080a504561d84387880f019a309c2ad81ad0c2619840088d48819b184c42182ad14ae07145348dbb019a2b3a008c76103fa13ec613886d23ae137c02085431ad60aa2000c03315fa001400b8001029602945628af504722b92000c0a50002004402cc05903f1004605280010066210c52b869714d2504c07a86230401000600881f915c2210c52b8001103d00460198017014a004434b884314aa316452b8a6901ea00040684011800a07f427d859b0ec2309c8eb8537008203e424c81d51d5205b43848227002103de0ef8a56813318642b38843013231f2052caef00660f1400b870f101e029407b81779086295c0e28c6716b205dc57040f78d2e069a052c0a5000a005c3b081fd22b2052c0d3932908aa4e248388c270d82414c07b826a838b184c52f8a0514aa31646678661110e1d04156909b1b6e08a421941a7814a210c0f592ce829708144f89070814b0b2400b8afd0023210c002876100221a5c016c84303d62b1200bc329002e052c01681f9171201661238ae11b8e2cba016caef101e00143788017005a052c02c911d00660294571405980b22d2a0a5c02d002e0014378880f078a069c5cf8b5903f22e241238ae1158650a442187471942295c52e8ca518ce32cc511826905be052c5d387b314924a6c0928beb1f5e37544b386ee834f2bbc0198017005a44745748843199e0f1400286f1101e188c0d381c5044a10ca0e2ca5714d2)))) (q (q (q (ReplayFast.packedGroup 6 0x9e571884100ce03c40008067004e210452e8d5d14ae29a42ce8ae3013a1bc44078c87012a1a7c07b801d15d2468430c904f0ace0d9407c80fb1cca2ddc27b918917d6069490d89a913922cec55c8675032103ee46187770b8e156432689f3097e0b0429640f9901e1bc43c8918b1cc903de40780f3815a01be5bb8ae880cf0a444208a5515c61674079869f18b22974511809d00ce2bcc573823d0fb617cc03740f395e62b8c0ea884114aa316490a8a5714d22bbc8d180f281eb00046088b1f006103ce735926f17ae23cc57a402790822b8c04e8027012a026c42080f19ffe2bda04dc0010b7e46ac8d9802f0712074446182c7179609dca0a8c13057e10845f187050b221f149698822812b333c1e28aef008b024404a4027813a035404d8045004e2bca022c5bf0a9214e488785950b6a058c2424027813a026c06a857915c60f14378804501d22a1c5738027189e2bba013c027170503a63948000808b000406a809b0af20f14378880f190e2a1c5738aef004f02444208a5518b2485452f892514ba35746598a5714d2468c735926f17ae23f44868943133e25945538013231e01140f080e9004e0d9479b86a3194903a604881bd23850356000831d0b8a4cfa04dc001089625dc04d842081a70e9c6c040b993ce316469b8fc90e721b7451190ad05b648fc8349215017204a40a340cd8002174c0eb40c38002230c7be831b05920eec0818e25016d02ee048904f01d2411205bcf7d0fe220ba057d3f50f1102ae5bf9443221902760198afd1092027457140a78002072c0e087e90275029600082c902460c6c2df921f029e349c2ab8641027205fc3e2946f17ce038a050c19d15e1027657981a915e101463e18050813716940d0405180a22bba04cceb311fa09b204ac6130c01024616e800080ff3d2403f4001865200040194077875e43ca016c84314be249452b8a690eb21efc009802d022a21dc08b811b062d005669b8c5916ca2a740a0856d0ce24cd46618014805b295462c8cc100261ef40168beb14aa316452e8cb300ee2f5c444919502a500b64218a5f124a19ec048400b9ffe2b8a000c00b0002082c0164091a2764fe2042c7bf24e623b203fcec511d9019633d83af1115018e57480af15d50006005800080ab015459b405f831e016e1b3861f10ed014653491a31cd60472026c613169500f63bb85c112ee112c89681310982155412e401788ca005a01cc74515cd00de634855901ea3b8c612818504b10006194803300022b14434827c8047004c02f40058cba0142000cafd0652001419c8001004603c40198ae90022186401b832903da00e4421867114aa316469b8cc3247e42ac00ac7411a61004605680d2800b000401180150e1e03c44078011009a0014a6981ed108600e452a86710c2a04b2008c0f100020ca4056880f1086295c0088095006500e60f6837703d22b3c5488b470c32384a008c201159900160fc80f915c100060118005002a115401c8005002a45640fe80230e1e03c4000880f09f60424322801115fa0ca4afd8a5518b200cc573816b024a013c04d8b1c80730ca400280f1002a008c01c805b1086295462c81af007600f48ac8761271241c4241863480b70ca4011884314aa31640008015118603c40488ffc8073005400086550009008e1948005000200540788023007201fc562404d869a077457140398ec2309c0fe91590b7e478c01c803b0d12018c2db801f0666056c96d80a7029641c415d81c70fd2108c018825f025e09ea01cc761184e301c0208c052b9e475c0a5825f00721d8414d95c723ae1cb49939071105a074c13a86c504f500e63b08c270082571c60381b30141008e194800101e20054002803903d6008c1e286f1101e01341088acb159a18642b3884318fa329c52b8a550232319c14e8581246a4c6c13481ef00ca1bb48c4404d800a00e434481eb02fe00ec01188c30ec2309c02686c10c7e03dc6d0814b09c60cd406183552652155c6d48113194e07dc10481b9041a159c3ae8dbc809b001440780230066103c4218085160500e64618761184e0632011c8c30ec2309c0c685bf11861d840bf86890daa16dc3f4870502b651ea00ac32901e2000434f80050de2203c00a805b009a027405280390132210c6e38a570c3204040118b58814b2b8456b8acb02da2b3a04ec17703f100e6378880f014a2e7c5978b6b168a0db42b6874508ca03cc6528a5714ba2954530861d0c3e33845118d3711ce30b46df8673013a24045eb803911fa2fac51c812512ba06c204ec36d0bfa027414540a5901e02940558b611676210c6e38a550c3e01cc09640ab814a15e434f86f1101e008e1b688431b8e295c52e8a5514c2333c055861d0c3e33846ae8c5911ce24c47c180fb03b626744e388f10046151c133924f16660bbc05d81e68157295c52a8a6114d231644738f331b76485c7c180fb0c3a24cc0a688f0814b2c9458e816d1631026604c8b1a810b058452b407f815600ca036c4f706de462202dcafd158a2bcc02d804d002a0294078803300b2210452a8c59199e21b45728f8303b62bd202dcaf3009a0054078800100661a7c00286f1101e016c036884314ae297452a8a6119c2357462c88e7126205845478b1b166202dc183836d1f061d1430e88fd02ea26744e3924f04ce151c17780bb1e6d) (ReplayFast.packedGroup 6 0x2c247ff8b82807f00040068843199e0f14002870f0292026c01f87731b3d0346a3880f115c50336006929c817b003495a409f800a00348ac929c807f00fc012c0251759026e57e804517a9024e7ff8b52807f4ad43db8fff17290036002809b03b2001405e800d0136033412f8001001a001401f884314aa316405e801d013603342ac876b1efa2bf4771808f013e355c7b580310a7e169c32d8121093100fe002809b001a02f4066876b007e3df4047d579000100fe000809b0bc200143cc800d017a033404985590ed63df47718e4d20e213740188425039203440f6803f0c1a210c52b8c6714d2160443b9427160500fe0008183282e1b4c01f82cb105a301c96a808f01c20bc409a403f807e00ec2ea40d1857215c42b78c072c9e0102066c5590ed61fbc750820f020e571c9b940bd800200149d580bd1ef9006e00085590ed61784190801b1d824ef40aa8475082e505c06f40bd81260034002880f0e1e1e44729847d1086295c52a8a6903aa316409680bd2849024e002809b001a024c15580010ab21dac750843b04e609c41984093800a026c8ac8f7d000215643b585d323fe1fbc73c8092817b03f430c8b5916064bd45a340bb8a7e15c431d4093819a528c3f494a51d41003604d8559000a230c00687f5012500360008005013603048f285591086295462c800d0292007404f80010ed655e4771803118222fdc0c288c313e6430c83887c903920bd404781351ffa14fa006c005013600347be409b8002001404d886504823df205ac2ab0009026e002876b016a026c05e884314ae29546338c5901763934212940112e63daa05dc84314ae29a452a8c590176298447394630456001480f87ef105611f41528f6b1f0e085a05ec09b016a00143cc823a813700148ac8f7d016a026c4218a5518b2518c23e8aef19fe2baa05dc0d1162d026e04d8004816b0f1405a80bb1086018e57e806315dd02ee00080050ed611ec7298f7d22de052481240b5800200148ac809b0182210c52f8a5518b234dc5718aeb150e281452e8cb314ae29a41e2880f09121c3c57e8aef15e225cc3e1945f0f82468c3a08def17d61f8467485191292259c57a85ab056e144405a8aa70ea6410204dd159011501a600080870bb64442033c61900a7159c913402796222c0c3de80ba800b0014029802680734e240cc40058066019c002803915e500160138005017a39746348037806e210a033c005004e21946348067108a295c52e8a6112fa279451188e715e62b8c57a8ae715ca17cc73b835d0bfa1ed430e861f01da2fb2033c005017a39740138c69108a00de52b8a6904960f9a002c001017a321c0338004802f0304000400595e6000405e8c87004e21944078c6900d2001434f803701362bd44228a5d14aa32cc6ae8a231a6e2b9c2f98a87154e005c575409b806e009c0028069017a2194634809b108a295c52a8c6715c62a1c5748af515ce18642b385810b061b94213806b0cbe049201bc001004e001403480bd190e21946348e5d006e07b44228a5714ba29546338a231a6e2a1c57a86e515d630e499a8ae9154e18646f8929b00d623fa002c02710ca03e40698aef108a009c6348af5000a2baa07cc00100d2009c05e8c87078a219463480f9150e2bbc000884514be24945028a5d1446295c53480bd190e009c4328c6923462bd45738aa7004717cc94d802281f302444228a5714d22c3c5848a8916022aa43d98c530026050c98d40d3817a009c00087772af23b8c0188c8710ca31a43818705087e07240fa84e100fa09546d389f700823adc3fd84770a9e14c2034c001063a02b405e802701a601a499f40d3804e203c0378c68817b19bc0134017a66a005a03bc001063a093a013c03315fa2bcc05e802700ee2b8a013c02715c901de42183a714ae295453080d314d231644738cb5126201dc90a8d2f22d102f657e8af3004e518c0ea8c4518b204ca04ecc870001009e019802715f902560008187063a172c072402795c6025407d8026811b112407c402795c6009c04a80bd013a02344218a5714aa29a462c8aeb15d201945fa811f15ed023633281d52c1252d44208a5d14462bac5738af3011a2bd207cc319000102f604a80271086295462c819e812b009c571809d0de2203c05e809501f207b44218a5714aa319c5348c5900ee3ff457486192342413c2c0836509ee46243f080f681f3000404e884314aa31647fe87c901f206141c580890c8a48b42cc8445023a28d40c5825e81f3000446180f9089a30440a88031023a0b1c809825e81f30004996870b03a21fa401885990aae528c28384d704bd02f605e80f9000102f604e802715c6210452b8a5514d231640818aeb022e2ba48d08bf503aa15945f8806515ea044c3da87e30179045e00088c30a72075408b811b265a07242268d09182a30441638277048a049c2a880410ae24b42093c8c3098e0654368411b822e045408d811d8002113422287011c51046e00085390e16166421094a30aae13541a14117800214e40c2838b011204d42cc922d02c9045665c80008227222480287b515e9040e013884114aa3164a2f8af30fb608f207dc0f11085025604a8842804f009c07d96208203090c55e40fb8002009c07cc09d190e019a07bc36511e246242868f8480cf2a9c3a38af280b3016459d875d1571)) (q (ReplayFast.packedGroup 6 0x3600083c5000a00dc0068f7f15fa03040298001101e00dc00680510de200147bf80c100b220fc52b8a6915de297c5028afd015a0f145718a5518b239ac8d18af3242a49bc8c2924d060601540ea802680ab000404382fd03a209fc00080d105f60e2c08a40518002001457e8f7f0182016441f8a5518b22bcc52e8a2314ae2b8c0288af080a7016441f8a551a6e00ec02a8b7e8077333c022402794ae295462c8a69234639ac01d86670cd6540c013403b94aa316404b88870c46523201bc001078a00140068f7f015a030402c883f15fa2bbc06c8001001a00147bf80c100b220fc52b8a6900ee2b8c8d188490de2295462c80ad078a203c735800b0cd6075424a80270f662bd2013c0f710ed00360008ae3190e00042288afd14ae297452a8a2318b22bbc53491a31cd62bcc578926f0425002e52a8c59047e025a003c7771dfd001601980050446001a002c005000e00dc00093ab048222ac1f04007800200dc00293ab001a009c0038a6111ce002c01d4027800200dc01380050ec2355c005884314aa3164a318afd000239349d5876111121f2468292ef095a479c0f9403f84564a2c28940278002009c0058037001a00149d5825b10822984473803ba8c6027a013c005006e032c00081d5004e002c01b800d000a36bc9c693ab04b6210452b8a5514d23164a04887500761e5c128908d1db900ee0008005006e009c0ea800b001a4eac12d884114ae29a4a04860d10ea4e346d78a5518b2098c96b8a6111ce549c01f8f6f04ae019433c803b0f4e00b455d403b817a2e845948abd0f6a06fc06d40278002001401b800d0ec2023c03881fd006202242cd8599088a1ffc2d38ed302421264ae58d8b02ba576a005c0530446002a003c001000e2102012c1870a92172c01286d30a3e1262005c0010016014c1e28037001a00149d5825b1082295c6338a690176024c8278269004e00040068037000a4eac12d884115ee3ffc57e400b80a6088c0008091006e026c0698005001a014c9d5825b108a02ec34f8579078a1c3c00580bd1b5e4e347ff8b3f17422af454e87b50346031a005c00101a60334226800b0fd242f4ad6400b80021134212879114ba32cc52a80d301ba303c609803b001606ac5618b45154612dc40c8f7881bb00042268c11088a02242c794a30062072480982f907f60fe48e440cd80024cb4381870b269a1fa42cc85932946108417a82f709ae0332069c001063a175c99f40d1800216642ca87011829033636583428137026c0298222817b1ef43d98ba08137000405d800d00a600dc00293ab04b6210402983c5013502ee029829080af2cc43ae8aae80a70004002800d006e1d8405e8d57019a01c4029825f0175014e0008005006e1d8405e8d57019a203c1e2870f1086295c6338057009a014c05a40578002003405e8005006e1d846ab80cd108601c41e28056817b0004002800d006e07f46088761011e00c4044922d019a02f205dc7610e064cdc05d40cd81521d8445680cd09a5015e031800380021d8438193371aae02a46138d050a6a015c829800304de161c24c40bb8ec21c0c04788c30caa15c40bf80bb1b5200c2066cd9503e502f605e80cb80e2097a05ec00103fa30443b0808f0062022491693ab0236166c2cc82fb0b2a111418e85a707623b4c2d88d0480e31d840478205217201c201bc0371ef9010600088c3063a02c40c382c1058e1944201804102b615c406e845f0106147201bc037253900fe00085bf2752303c1298592806f00fc424803710ca11f4a31817c80f72c045819311161500de03d803f006e212203dc005007e219440788490f220034387946300f6409c4208a5514c231644738ae515fa424466392171b6e0a0412583d080f7000443287ef0eda032c4828e790eaa08ac41594a3043a086417e403fa53a00fc0028865101e21243c8800d0e1e01ec0f68095204e211452b8a5518ce02f4096807516664c3c5af40bd96b244041d18b6a80eb2cc45ac8075168d02563f7876d05924b9c85a882d1fbe083a03dc00d000a01ec813803f10ca203c42487911082295457e80050e1e04b4575407b80021db403d403f9092001401f800d012a409c57486190ace210452b8c670a7502d65ac81c51695013630c804c812b1fbc3b682c9184e4b9c85a95ec807f0014006803f204e39d4424800510ca003401f80b5204e203c1e2887706aa025405e8afc812b00043f788c30b7e02543f482c7098e404c357833f08fe16d205ec841000a1c3c0e28aee816b003400288490c1a184c5778095800200fc3f785bf0bb2303c2c9916b0f460a5c482873326f2474ca51850120ee093201fc76d0592032c6138ea1216a156a012c001063a172c0c392c101290036002800d004a03348ac803f18d221940f2884281534eac000403f801a0094a31803f10862984473809f849613fa01fc001000a4eac066403b827e2eb2012c00d044600340028025007e210c52b8c670076024c2b38619077e3df2049cb5901262c0a01dc001004a005c00680051efa1d940a490070e0a112421f81d1039200c403e85a71da604f4054803b1aee459a01fc0b5004b0034002870f0f22075404f8843007e03440f68025017a401c212800b15862d643ac90de817b003442180bd1ffe51c2068c001001a001406887651c45026e6678afd008a) (ReplayFast.packedGroup 6 0x2b440780171c9a0164002800b030e230c3028403076a086c03b8afc801720fc52b8ccf0015002606780330002000c0048869101e0c74aa5837b015a005c01090270036061c46180b10c0a100c57483b504362ddc020400980660004001837b063a03ac434954b00ba02b4004801b907e295c667880f078a0014005cb77006e2d62004c03b2c09001634b8003800a006c195801b000a2ef40198001004a002c65d8525039e2ba457b80090002000c6348619000a0c0c205883f06aa295c1808c6719c500960008c870015006e002801b1efe00cc000800b0036000c6348005060600940608ae915ce159c30c8035115e061c0138af704b6399c205842506aa0a4c38540278002006c0128ae90182000c00580ad004d00d6000801b004a2ba40608ae7000631a430c8ae3001602b41e28aef004e2bdc12d8035008615042058ceb14be198c3df8367140a0312013cc69101e17bc02c8b76804b00040058003000a0c0c034933f01a6012a00dc001000631a400d803315d2159c30c800b039e02a46438af315ee1cfc19d401b81d2002e019866f000700140058bbd0002009c000800b15fa000c57b80cf15e632ec3e88ae719ba4242005c0050036002c7bf400d8e7e4d9a005c001001a00e400d8003000a0c0c0568ae315fa00cc060825b15ee002c5748ae7006a295c52a805114d231640128aeb17ea0122012c0010042172c01281810a7a03d2028c0f10065002e0198afd078a2bbc41f8a5714aa30fc005404980ca047a01cc01b000a3dfc01980050606006c0018017004200e457e825b107e295c52a8a6918b22b8c5778e6b15ee468c8df8084807300040c392448037000400d802780064eac067401b83f60f140018027001a006cb04803315fa2bcc574883f14ae297452a8a6914823164a748ae32342485457b87d10f7e1ef44448beb17d223ec40d4027800603a4067401b800249ac0468c10801b033c001c001000a00340018bbd27560014001800d15fa009c01c8bbd065600cc02f801b267657cc0298848807300040028bbd065600cc03c93ab1ef9009e000800500062bf45de800d0456009c01c93ab038500e60008027000a2ef4019832b2756043c000876d0eaa39e4a0b8039045e525a01cc76d105202fc2ad4027800200145de803306564cec4078529021a32ec4b98f6b14f229a480f81d5003f0a7457440038002003400283030006007c7bf80c1004e048c0c380390ec2023c6ab80490fee301c028855711b2393422f844302ba505c17640518002061c93b8031114e020c17640498ec2230c8a380010ec2287a01cc0010006001400f8f7f0182009c09181871186008457e8033015a0c0c813805300a9009e000801f000a3dfc060802115fa00cc006830300060f1457780270872060401c883f0e6a409c0478d57006239346d58443282e066407380ff263100e60318032804f00040028303004e1d846ab81fd182200e200fc00d003e00cc054812a803f0034054801f006600ee04a8f7c803f000400680a90006001418180c10066007c1e780490fde00ec164876d09523dc201dc00105921db485a93c52c0e42e438381970979007e00080a90a223df2001c001000a0c0c00f8f7f15fa030401080330006230c0c385cb00a1000e0008005003e3dfc060800d00760354038825f000500ee0008005003e2bbc0198f7f01822bf4013c3c5204e20fc01d8848803f0004006876d0592009c02d88c323ca007c1dd883280b700cc00680a905921db40ab8033001a02a40454027801a001418180270066000405482c900ba09e2029c00d0e1e203c03d883f14ae2954534805b053a2d1c598807300e900de14e8045169500360008005001a2ef457e803700a6024c643833d15c62bcc5758af1288a2ba452b8a5d14aa1b7405c409380020cac1858bbc80a70004002803315fa518c5de897327f21cd40498c8d00a5024e000800506562ef4292810b038500de0008005177a321c0028037177a0cac019805f2676203c19e8ae914ae0a74424405f8616000201bc033006e017c0008005190e2ef202fc24b15e62bc411f8739081500de002832b006e2ef2029c05314da299c69d8c59028a328c02f8b7f169e2d841e38b2480bf1ce438993f680a702ac39c80ae806f0bcc000400d806600044078005001a00dc029805f1efe2bf405680c10246016403bc83f14aa34dc5bb8b4f168e490c598405f8002014c01b800d118600141818f7f15fa03040c3802100b201560209323080e0d5460883a106c6155c6e493f88083000409182c1058e015429f804128f2117a02ac56f01dd014e0008037001a321c0298afd15e62bc466d8739020a20fc52b8a5d14aa29a45118c5900bd014e0008c87001a015400082c91186336c00f83bb00a6030a02ac001190e0b2401b800d1186001418180c1024603ac608853d0aae117c029c571016d00de000800d1186001418180371efe2bf406085cb030e0084028c0e50146086c1608409080e0d5460883a106c615d201bc001001a00141818c87006e2bf40288cdb2c0a01ec41f8a5714ba29545348a2318b2016c579818f15e1014600080270592230c2df91ab014e0294071946119e605fc2bd85a2804f00048d280eb004e057c1e18c110aae477201bc001190e003400283030a92009c66d801f0185009e000863d01d5))) (q (q (ReplayFast.packedGroup 5 0x1dc5744015803a005c0348015174e00ac6174015802e00748ac800301520f1400280690012210452a83390056011400c80150f4e002454d802d16c50066001801f0012176402885bf0d8200bc00c84df006a150c02a955303e2014c5f181b6808b001442083c5199e011403487968057000c054800f88aa007c3b0808f03fa00c401c805f0152341429a80b30056003c02540438012000c3b0809d03fa023c19b8041006200e4013402d957600b459e403fa09e011c02140299082295462c8028803b007403491c6807b1864827806d225d00a60b787bf00c9007600e802900d22bf44208a5518b2295c5348ae524722bd40388af314aa316452e8a231c3d008e827835519c6000200ec01d00d22bac57e884114aa316400193fd0ce21a5a00ec0690052210452f8a05124a297451180170012000c574809d000a007419b803f00a200f4037802280a316fc02881fe807f00bc00c803e80df2b945778af30012210452f8a6111ce281452a8c5914ae29a46678a871f0649bc0b98f31249e01ba011cb9f15462b0c5d38b89165e2d140b7802280ef210452b8a6918ce000c19c86190ace413c5bb912f203601d627b8042805301a457e8af30006005c01d83c51082295462c8a5d14460ce4014407394aa316452e8a230012000c19c8aa3153206d454d40478ace011a038c3a91f4501be926809880d321b400140098066000c639800915ed018eb048063001b00340804065a42e01fa000c6330001018e65d8000805700ac000405fa45a000202ecbf70001016e03e800080ab528c000405384920002028d1ab0001012e367800080930564000404381224c6a020d1f7000100fe8fc800080773bf400040398112000201bc091037900d617f8000804f0bec000402587060002010c3850001007e1bd8000803307440004011839e0002004c00910d2000a004c03315fa00440018017013a002440780ad004201640128019177a210c52b801f0d2d009600b809d0022008439a808f0049008600180170012203c05680050042009c037801980021d84abc808703fa47dc00c40278002005c01087612af2004404e8025801200fa010c0050006005c04e8009101e00845de884114aa3164079802510da32a49fe40258002172c04390030222113422b4021800200140018017013a00244078bbd10822954079826110da476200dcaaf0e8e2d3a008c0010006002400b869719762ef40348010802f00cc005cd630005002600188690066000418e800306f6002417d80612c6a552c00580050182096c41f8a5718ce4114574400b8002002418e80032aee0dec17d845d282e110cb1a954b078a) (ReplayFast.packedGroup 4 0x96c0fe801d0082009c0078336801b44bc08c8074800f0004054800a8003000c4348033002e004c0318015002e004c000805900261cd40048003011e3b8c003804100620cdc02e4001802a003400b8009000a004400c85670c320cacafd8c7d14ae0184534888d000100660098189169d004600b80130e6a35ac00b801100261cd400c870d087e112401a805b09f5006600987350006009401080c8802b00340098017000600ec002801b0c32159c0348015078a0ce44218c7d14ae01cc0358c6714d244bc03a8876801b005c00980192c1202040064019802e004c04e8018803b00e408a40199cba016200bc0a10027000c4348012801f000c01d886d001d004e0198013002e0054004832a802b000c004803b1efd004e0348005002600546d78029003d00560098015000a01a44208017003a295462c8a5714d2319c378880f005605bc00c8b590c3218e48974019803200f45a8402b80ee2c6a009c015000a01a40048841002e007452e8cb30de2456402180a9296205bc0148aa315862eb45a282b124561ef43df8013042a064c47a8945006d00a60b7884114aa31640148ba10033013c0924015800a01a41e280150032007e01587a7003d00ae03b8b52803f210452b8a690012000c19c8ba115362d443de803e803300541e28005101e)) (q (ReplayFast.packedGroup 3 0x29a40028619209e003482240018002003c00380d70025000600a8001002200240038f7f0016210c52b8c6714d2008c00240158002004400480071efe203c0018339078a210c52b8c6714d2001430c8567053a41142c0904f00d601d2008c00f000e015c00940018006000443480108003004c39a800b0002023c7718031000601040038009066e012402e401180261cd40058001011e3b8c0188109078a001400891e5001e07b400480071efe000c19c884314ae319c5348ae90c32160403a904e802300240038f7f101e003c000800b0e1e01344218a57016a39346339130801f002c003800100261cd4004800322b2) (ReplayFast.packedGroup 1 0x3290066004c39a8009000e002c000800307ba210c52b8c6700ce0012001c009000e3dfc1e2800100060ce44218a5718ce)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h64 h91 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2845,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,Z3760,Z956,Z956⟩,Z1635,(R Z2301 u61 61)⟩,⟨⟨Z457,(R (R Z3210 u118 118) u122 122),Z457,Z457⟩,⟨(R u7 Z1120 7),Z3886,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2410⟩,⟨⟨Z619,Z3385,Z619,Z619⟩,⟨(R Z1321 u122 122),Z4078,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),Z2583⟩,⟨⟨Z777,Z3595,Z777,Z777⟩,⟨Z1511,Z4142,Z1511,Z1511⟩,(R (R Z2138 u44 44) u58 58),Z2690⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2895,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z986,Z3787,Z986,Z986⟩,(R u65 Z1679 65),Z2340⟩,⟨⟨Z504,Z3291,Z504,Z504⟩,⟨(R u71 Z1156 71),Z4030,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2439⟩,⟨⟨(R u70 Z661 70),Z3434,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1415,Z4094,Z1415,Z1415⟩,(R u71 Z1991 71),(R Z2620 u59 59)⟩,⟨⟨Z814,Z3635,Z814,Z814⟩,⟨Z1534,Z4158,Z1534,Z1534⟩,Z2183,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1022,Z3829,Z1022,Z1022⟩,Z1724,Z2366⟩,⟨⟨(R Z551 u44 44),Z3309,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1198,Z4046,Z1198,Z1198⟩,Z1851,Z2473⟩,⟨⟨(R u7 Z697 7),Z3488,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1440,Z4110,Z1440,Z1440⟩,Z2028,Z2653⟩,⟨⟨Z873,Z3666,Z873,Z873⟩,(R Z1583 u91 91),Z2251,(R u54 Z2770 54)⟩⟩,⟨⟨⟨Z421,(R u125 (R u121 Z3137 121) 125),Z421,Z421⟩,⟨(R u6 Z1069 6),Z3864,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,Z2385⟩,⟨⟨Z576,Z3333,Z576,Z576⟩,⟨Z1277,Z4062,Z1277,Z1277⟩,(R Z1903 u69 69),(R u57 Z2496 57)⟩,⟨⟨Z735,Z3522,Z735,Z735⟩,⟨Z1487,Z4126,Z1487,Z1487⟩,(R Z2062 u72 72),Z2674⟩,⟨⟨Z902,Z3719,Z902,Z902⟩,Z1617,Z2267,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z3764,Z964,Z964⟩,Z1639,(R u125 Z2312 125)⟩,⟨⟨Z466,(R (R (R Z3233 u59 59) u61 61) u64 64),Z466,Z466⟩,⟨(R u7 Z1127 7),Z4018,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2415⟩,⟨⟨Z633,Z3408,Z633,Z633⟩,⟨Z1388,Z4082,Z1388,Z1388⟩,Z1958,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z786 u72 72),Z3611,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1518,Z4146,Z1518,Z1518⟩,(R (R Z2143 u44 44) u58 58),Z2694⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z2906 u118 118),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z991,Z3803,Z991,Z991⟩,Z1696,Z2345⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3297,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1170,Z4034,Z1170,Z1170⟩,Z1832,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z670 70),Z3441,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1419,Z4098,Z1419,Z1419⟩,(R u71 Z2000 71),Z2639⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3644,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1543,Z4162,Z1543,Z1543⟩,(R (R Z2194 u44 44) u59 59),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3095,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z3835,Z1035,Z1035⟩,Z1731,Z2371⟩,⟨⟨Z555,Z3313,Z555,Z555⟩,⟨Z1207,Z4050,Z1207,Z1207⟩,Z1866,Z2477⟩,⟨⟨(R u7 Z704 7),Z3500,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1452 u61 61),Z4114,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2038,Z2657⟩,⟨⟨Z880,Z3690,Z880,Z880⟩,Z1590,Z2255,Z2806⟩⟩,⟨⟨⟨Z433,(R u125 (R u121 Z3144 121) 125),Z433,Z433⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3874,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1763,Z2389⟩,⟨⟨Z580,Z3341,Z580,Z580⟩,⟨(R Z1292 u58 58),(R (R Z4066 u27 27) u91 91),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1912 6),(R u57 Z2503 57)⟩,⟨⟨Z746,Z3550,Z746,Z746⟩,⟨Z1492,Z4130,Z1492,Z1492⟩,(R u57 Z2072 57),Z2678⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3735,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1621,Z2271,Z2829⟩⟩⟩,⟨⟨⟨⟨Z141,(R u54 Z2860 54),Z141,Z141⟩,⟨Z973,Z3771,Z973,Z973⟩,(R u1 Z1650 1),Z2331⟩,⟨⟨(R Z473 u66 66),(R (R Z3237 u59 59) u61 61),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1142 71),Z4022,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1811,Z2421⟩,⟨⟨(R u6 Z642 6),Z3417,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1392,Z4086,Z1392,Z1392⟩,(R u7 Z1968 7),Z2595⟩,⟨⟨Z792,Z3616,Z792,Z792⟩,⟨Z1523,Z4150,Z1523,Z1523⟩,Z2161,Z2700⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2910,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1000,Z3813,Z1000,Z1000⟩,Z1707,Z2353⟩,⟨⟨Z529,Z3301,Z529,Z529⟩,⟨Z1181,Z4038,Z1181,Z1181⟩,Z1838,Z2464⟩,⟨⟨(R u70 Z677 70),Z3456,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1423 u91 91),Z4102,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2005,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z854,Z3653,Z854,Z854⟩,⟨(R Z1555 u27 27),Z4166,(R Z1555 u27 27),(R Z1555 u27 27)⟩,Z2205,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z3099 u122 122) u123 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),Z3841,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1742 u66 66),Z2377⟩,⟨⟨Z562,Z3318,Z562,Z562⟩,⟨(R Z1215 u72 72),Z4054,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R Z1876 u5 5),Z2482⟩,⟨⟨(R u71 Z720 71),Z3509,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u125 Z1470 125),Z4118,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2045,Z2661⟩,⟨⟨Z889,Z3707,Z889,Z889⟩,(R Z1609 u64 64),Z2259,Z2811⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u125 Z3155 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1095 70),Z3878,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1773,Z2394⟩,⟨⟨(R Z601 u5 5),Z3372,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1306,(R (R Z4070 u27 27) u91 91),Z1306,Z1306⟩,(R u6 Z1920 6),Z2541⟩,⟨⟨Z755,Z3568,Z755,Z755⟩,⟨Z1497,Z4134,Z1497,Z1497⟩,(R u57 Z2080 57),Z2682⟩,⟨⟨Z937,Z3743,Z937,Z937⟩,Z1626,Z2275,Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u54 Z2875 54),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z978,Z3780,Z978,Z978⟩,(R u1 Z1659 1),Z2335⟩,⟨⟨Z481,Z3245,Z481,Z481⟩,⟨(R u71 Z1150 71),Z4026,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1824 u44 44),Z2432⟩,⟨⟨(R u6 Z650 6),Z3424,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1400 u27 27),Z4090,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u7 Z1977 7),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z804 1),Z3620,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1529,Z4154,Z1529,Z1529⟩,(R (R Z2168 u105 105) u122 122),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z2928 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1004,Z3824,Z1004,Z1004⟩,(R Z1718 u2 2),Z2359⟩,⟨⟨Z535,Z3305,Z535,Z535⟩,⟨(R Z1189 u8 8),Z4042,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1847,Z2469⟩,⟨⟨(R u7 Z688 7),Z3472,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1428,Z4106,Z1428,Z1428⟩,Z2019,Z2649⟩,⟨⟨Z863,Z3660,Z863,Z863⟩,Z1569,(R (R Z2220 u105 105) u123 123),(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3103 u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z3860,Z1057,Z1057⟩,Z1746,Z2381⟩,⟨⟨Z568,Z3323,Z568,Z568⟩,⟨(R u57 Z1234 57),Z4058,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1895,Z2486⟩,⟨⟨(R u71 Z727 71),Z3515,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1483,Z4122,Z1483,Z1483⟩,Z2054,Z2665⟩,⟨⟨(R Z896 u66 66),Z3713,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1613 u64 64),Z2263,Z2815⟩⟩,⟨⟨⟨Z450,(R u125 Z3187 125),Z450,Z450⟩,⟨Z1110,Z3882,Z1110,Z1110⟩,Z1778,Z2399⟩,⟨⟨Z610,Z3378,Z610,Z610⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z4074 u27 27) u91 91),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2548 54)⟩,⟨⟨(R Z763 u8 8),Z3585,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1505,Z4138,Z1505,Z1505⟩,Z2117,Z2686⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3756,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1630,Z2289,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2849,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z957,Z3761,Z957,Z957⟩,Z1636,(R Z2302 u61 61)⟩,⟨⟨Z459,Z3211,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4015,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1794 u67 67),Z2412⟩,⟨⟨Z622,Z3386,Z622,Z622⟩,⟨Z1375,Z4079,Z1375,Z1375⟩,(R u70 Z1946 70),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z778,Z3596,Z778,Z778⟩,⟨Z1512,Z4143,Z1512,Z1512⟩,(R (R Z2140 u44 44) u58 58),Z2691⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2902,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,Z3789,Z988,Z988⟩,(R (R Z1687 u105 105) u113 113),Z2341⟩,⟨⟨Z507,Z3294,Z507,Z507⟩,⟨Z1158,Z4031,Z1158,Z1158⟩,Z1829,Z2450⟩,⟨⟨(R u70 Z664 70),Z3436,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1416,Z4095,Z1416,Z1416⟩,(R u71 Z1993 71),Z2626⟩,⟨⟨(R u65 Z821 65),Z3637,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1536,Z4159,Z1536,Z1536⟩,Z2188,(R (R Z2749 u113 113) u118 118)⟩⟩,⟨⟨⟨Z368,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z368,Z368⟩,⟨(R Z1027 u5 5),Z3830,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,Z2367⟩,⟨⟨(R Z552 u44 44),Z3310,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1200,Z4047,Z1200,Z1200⟩,Z1857,Z2474⟩,⟨⟨(R u7 Z700 7),Z3489,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1442,Z4111,Z1442,Z1442⟩,(R Z2033 u8 8),Z2654⟩,⟨⟨Z875,Z3670,Z875,Z875⟩,(R Z1586 u91 91),Z2252,(R u54 Z2771 54)⟩⟩,⟨⟨⟨Z424,(R u125 (R u121 Z3138 121) 125),Z424,Z424⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3866,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1752,Z2386⟩,⟨⟨Z577,Z3335,Z577,Z577⟩,⟨Z1281,(R (R Z4063 u27 27) u91 91),Z1281,Z1281⟩,(R Z1904 u69 69),(R u57 Z2497 57)⟩,⟨⟨Z739,Z3524,Z739,Z739⟩,⟨Z1488,Z4127,Z1488,Z1488⟩,(R Z2063 u72 72),Z2675⟩,⟨⟨Z905,Z3721,Z905,Z905⟩,Z1618,Z2268,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2856,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z965,Z3765,Z965,Z965⟩,(R u1 Z1644 1),(R Z2324 u105 105)⟩,⟨⟨(R Z468 u66 66),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1129 7),Z4019,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2416⟩,⟨⟨(R u6 Z635 6),Z3412,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1389,Z4083,Z1389,Z1389⟩,(R u7 Z1962 7),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R Z787 u72 72),Z3613,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1519,Z4147,Z1519,Z1519⟩,Z2154,Z2696⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2907 u118 118),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3805,Z992,Z992⟩,Z1698,Z2346⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3298,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1174,Z4035,Z1174,Z1174⟩,Z1833,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3443,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1420,Z4099,Z1420,Z1420⟩,(R u71 Z2002 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z845,Z3645,Z845,Z845⟩,⟨Z1544,Z4163,Z1544,Z1544⟩,(R (R Z2195 u44 44) u59 59),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3096,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3837,Z1037,Z1037⟩,Z1733,Z2372⟩,⟨⟨Z556,Z3314,Z556,Z556⟩,⟨(R Z1210 u72 72),Z4051,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1869,Z2478⟩,⟨⟨(R u7 Z706 7),Z3501,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1453 u61 61),Z4115,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2039,Z2658⟩,⟨⟨Z882,Z3696,Z882,Z882⟩,Z1593,Z2256,Z2807⟩⟩,⟨⟨⟨Z434,(R u125 (R u121 Z3148 121) 125),Z434,Z434⟩,⟨(R u70 Z1086 70),Z3875,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1768 u3 3),Z2390⟩,⟨⟨Z590,Z3351,Z590,Z590⟩,⟨(R Z1293 u58 58),(R (R Z4067 u27 27) u91 91),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1914 6),(R u57 Z2505 57)⟩,⟨⟨Z749,Z3563,Z749,Z749⟩,⟨Z1493,Z4131,Z1493,Z1493⟩,(R u57 Z2074 57),Z2679⟩,⟨⟨Z925,Z3737,Z925,Z925⟩,Z1623,Z2272,Z2830⟩⟩⟩,⟨⟨⟨⟨Z161,(R u54 Z2862 54),Z161,Z161⟩,⟨Z975,Z3775,Z975,Z975⟩,(R u1 Z1653 1),Z2332⟩,⟨⟨Z474,(R u125 Z3239 125),Z474,Z474⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1820 u44 44),Z2425⟩,⟨⟨(R u6 Z644 6),Z3418,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1393,Z4087,Z1393,Z1393⟩,(R u7 Z1971 7),Z2600⟩,⟨⟨(R u1 Z795 1),Z3617,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1525,Z4151,Z1525,Z1525⟩,(R (R Z2164 u105 105) u122 122),(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2911 u118 118),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3816,Z1001,Z1001⟩,Z1710,Z2356⟩,⟨⟨Z530,Z3302,Z530,Z530⟩,⟨(R Z1184 u8 8),Z4039,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1839,Z2465⟩,⟨⟨(R u70 Z679 70),Z3469,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1424 u91 91),Z4103,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2011,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z856,Z3654,Z856,Z856⟩,⟨Z1562,Z4167,Z1562,Z1562⟩,Z2214,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z3100 u122 122) u123 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1054 u69 69),Z3854,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1743 u66 66),Z2378⟩,⟨⟨Z563,Z3319,Z563,Z563⟩,⟨(R u57 Z1223 57),Z4055,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2483⟩,⟨⟨(R u71 Z721 71),Z3510,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1475 u89 89),Z4119,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2048,Z2662⟩,⟨⟨(R Z892 u66 66),Z3708,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1610 u64 64),Z2260,Z2812⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3158,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1097 70),Z3879,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1774,Z2395⟩,⟨⟨(R Z602 u5 5),Z3373,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,(R (R Z4071 u27 27) u91 91),Z1307,Z1307⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2542 54)⟩,⟨⟨Z758,Z3569,Z758,Z758⟩,⟨Z1499,Z4135,Z1499,Z1499⟩,(R u57 Z2081 57),Z2683⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3746,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1627,Z2276,Z2836⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z2884 u64 64),Z187,Z187⟩,⟨Z979,Z3783,Z979,Z979⟩,Z1661,Z2336⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u125 Z3252 125),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1152 71),Z4027,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1825 u44 44),Z2433⟩,⟨⟨(R u6 Z651 6),Z3427,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1412,Z4091,Z1412,Z1412⟩,(R u7 Z1978 7),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z806 1),Z3627,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1530,Z4155,Z1530,Z1530⟩,(R Z2169 u122 122),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3825,Z1013,Z1013⟩,Z1720,Z2360⟩,⟨⟨Z538,Z3306,Z538,Z538⟩,⟨Z1191,Z4043,Z1191,Z1191⟩,Z1848,Z2470⟩,⟨⟨(R u7 Z691 7),Z3473,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1430,Z4107,Z1430,Z1430⟩,Z2022,Z2650⟩,⟨⟨(R Z868 u2 2),Z3661,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1570,(R Z2221 u123 123),(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3104 u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z3861,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1747,Z2382⟩,⟨⟨Z569,Z3327,Z569,Z569⟩,⟨(R u57 Z1235 57),Z4059,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),Z2487⟩,⟨⟨(R u71 Z729 71),Z3517,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1484,Z4123,Z1484,Z1484⟩,(R Z2059 u72 72),Z2666⟩,⟨⟨(R Z897 u66 66),Z3715,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1614,Z2264,Z2817⟩⟩,⟨⟨⟨Z451,(R u125 Z3188 125),Z451,Z451⟩,⟨(R u7 Z1113 7),Z3883,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1780,Z2401⟩,⟨⟨Z612,Z3380,Z612,Z612⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z4075 u27 27) u91 91),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2551⟩,⟨⟨Z771,Z3589,Z771,Z771⟩,⟨Z1508,Z4139,Z1508,Z1508⟩,Z2124,Z2687⟩,⟨⟨Z951,Z3757,Z951,Z951⟩,Z1631,(R Z2297 u61 61),Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2850,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z962,Z3762,Z962,Z962⟩,Z1637,(R u125 Z2305 125)⟩,⟨⟨Z460,Z3231,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4016,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1795 u67 67),Z2413⟩,⟨⟨(R Z627 u69 69),Z3388,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1386,Z4080,Z1386,Z1386⟩,(R u70 Z1949 70),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z781,Z3602,Z781,Z781⟩,⟨Z1513,Z4144,Z1513,Z1513⟩,(R (R Z2141 u44 44) u58 58),Z2692⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2903,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z989,Z3791,Z989,Z989⟩,Z1693,Z2342⟩,⟨⟨Z513,Z3295,Z513,Z513⟩,⟨Z1163,Z4032,Z1163,Z1163⟩,Z1830,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3437,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1417,Z4096,Z1417,Z1417⟩,(R u71 Z1994 71),Z2627⟩,⟨⟨(R u65 Z824 65),Z3641,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1537,Z4160,Z1537,Z1537⟩,(R (R Z2191 u44 44) u59 59),(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1031,Z3831,Z1031,Z1031⟩,Z1727,Z2368⟩,⟨⟨(R Z553 u44 44),Z3311,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1202,(R (R Z4048 u27 27) u91 91),Z1202,Z1202⟩,Z1860,Z2475⟩,⟨⟨(R u7 Z701 7),Z3491,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1450 u61 61),Z4112,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2034 u8 8),Z2655⟩,⟨⟨Z876,Z3684,Z876,Z876⟩,Z1587,Z2253,(R u54 Z2775 54)⟩⟩,⟨⟨⟨Z425,(R u125 (R u121 Z3142 121) 125),Z425,Z425⟩,⟨(R u6 Z1074 6),Z3868,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,Z2387⟩,⟨⟨Z578,Z3337,Z578,Z578⟩,⟨Z1286,(R (R Z4064 u27 27) u91 91),Z1286,Z1286⟩,Z1905,(R u57 Z2499 57)⟩,⟨⟨Z742,Z3545,Z742,Z742⟩,⟨Z1490,Z4128,Z1490,Z1490⟩,(R u57 Z2067 57),Z2676⟩,⟨⟨Z911,Z3722,Z911,Z911⟩,Z1619,Z2269,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,Z3767,Z966,Z966⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨(R Z469 u66 66),(R (R Z3235 u61 61) u64 64),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1130 7),Z4020,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1802,Z2418⟩,⟨⟨(R u6 Z638 6),Z3413,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1390,Z4084,Z1390,Z1390⟩,(R u7 Z1965 7),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R Z789 u72 72),Z3614,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1520,Z4148,Z1520,Z1520⟩,Z2156,Z2697⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2908 u118 118),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3806,Z998,Z998⟩,Z1701,Z2348⟩,⟨⟨Z527,Z3299,Z527,Z527⟩,⟨Z1176,Z4036,Z1176,Z1176⟩,Z1836,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3445,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1421,Z4100,Z1421,Z1421⟩,(R u71 Z2003 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z847,Z3651,Z847,Z847⟩,⟨Z1549,Z4164,Z1549,Z1549⟩,(R Z2196 u59 59),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3097,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3839,Z1043,Z1043⟩,Z1736,Z2374⟩,⟨⟨Z557,Z3315,Z557,Z557⟩,⟨(R Z1212 u72 72),Z4052,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R Z1874 u5 5),Z2479⟩,⟨⟨(R u71 Z714 71),Z3505,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1454 u61 61),Z4116,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2042,Z2659⟩,⟨⟨Z884,Z3697,Z884,Z884⟩,Z1599,Z2257,Z2808⟩⟩,⟨⟨⟨Z437,(R u125 (R u121 Z3149 121) 125),Z437,Z437⟩,⟨(R u70 Z1089 70),Z3876,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1769 u3 3),Z2392⟩,⟨⟨Z596,Z3352,Z596,Z596⟩,⟨(R Z1294 u58 58),(R (R Z4068 u27 27) u91 91),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u54 (R u6 Z1915 6) 54),(R u57 Z2506 57)⟩,⟨⟨Z751,Z3564,Z751,Z751⟩,⟨Z1494,Z4132,Z1494,Z1494⟩,(R u57 Z2076 57),Z2680⟩,⟨⟨Z928,Z3739,Z928,Z928⟩,Z1624,Z2273,Z2831⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u54 Z2863 54),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z976,Z3776,Z976,Z976⟩,(R u1 Z1655 1),Z2333⟩,⟨⟨Z475,(R u125 Z3240 125),Z475,Z475⟩,⟨(R u71 Z1146 71),Z4024,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1821 u44 44),Z2427⟩,⟨⟨(R u6 Z647 6),Z3420,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1394,Z4088,Z1394,Z1394⟩,(R u7 Z1974 7),Z2606⟩,⟨⟨(R u1 Z798 1),Z3618,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1526,Z4152,Z1526,Z1526⟩,(R (R Z2166 u105 105) u122 122),(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2926 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z3817,Z1002,Z1002⟩,(R Z1715 u2 2),Z2357⟩,⟨⟨Z532,Z3303,Z532,Z532⟩,⟨(R Z1186 u8 8),Z4040,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1842,Z2466⟩,⟨⟨Z682,Z3470,Z682,Z682⟩,⟨(R Z1425 u91 91),Z4104,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2016,Z2647⟩,⟨⟨Z858,Z3656,Z858,Z858⟩,Z1563,(R (R Z2217 u105 105) u123 123),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z3101 u122 122) u123 123),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),Z3858,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1744 u66 66),Z2379⟩,⟨⟨Z565,Z3320,Z565,Z565⟩,⟨(R u57 Z1225 57),Z4056,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,Z2484⟩,⟨⟨(R u71 Z723 71),Z3512,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1481,Z4120,Z1481,Z1481⟩,Z2049,Z2663⟩,⟨⟨(R Z894 u66 66),Z3710,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1611 u64 64),Z2261,Z2813⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u54 Z3178 54),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1100 70),Z3880,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,Z2396⟩,⟨⟨Z607,Z3375,Z607,Z607⟩,⟨Z1309,(R (R Z4072 u27 27) u91 91),Z1309,Z1309⟩,(R u6 Z1923 6),Z2545⟩,⟨⟨(R Z760 u8 8),Z3570,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1500,Z4136,Z1500,Z1500⟩,(R u57 Z2083 57),Z2684⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3749,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1628,Z2280,Z2837⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2890,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z982,Z3784,Z982,Z982⟩,(R u65 Z1670 65),Z2337⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u125 Z3253 125),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1153 71),Z4028,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1826,Z2434⟩,⟨⟨(R u6 Z653 6),Z3432,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1413,Z4092,Z1413,Z1413⟩,Z1979,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z808 1),Z3632,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1531,Z4156,Z1531,Z1531⟩,Z2170,Z2712⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3052,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1015,Z3826,Z1015,Z1015⟩,Z1721,Z2361⟩,⟨⟨(R Z549 u44 44),Z3307,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1194,Z4044,Z1194,Z1194⟩,Z1849,Z2471⟩,⟨⟨(R u7 Z694 7),Z3477,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1431,Z4108,Z1431,Z1431⟩,Z2023,Z2651⟩,⟨⟨(R Z870 u2 2),Z3663,(R Z870 u2 2),(R Z870 u2 2)⟩,(R Z1581 u91 91),(R (R Z2222 u105 105) u123 123),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u125 (R u121 Z3132 121) 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z3862,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1748,Z2383⟩,⟨⟨Z574,Z3328,Z574,Z574⟩,⟨Z1269,Z4060,Z1269,Z1269⟩,(R Z1901 u69 69),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z730 71),Z3519,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1485,Z4124,Z1485,Z1485⟩,(R Z2060 u72 72),Z2667⟩,⟨⟨Z898,Z3716,Z898,Z898⟩,Z1615,Z2265,Z2818⟩⟩,⟨⟨⟨Z453,(R u125 Z3194 125),Z453,Z453⟩,⟨(R u7 Z1116 7),Z3884,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2404⟩,⟨⟨Z613,Z3382,Z613,Z613⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z4076 u27 27) u91 91),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1938 70),(R u54 Z2560 54)⟩,⟨⟨Z772,Z3591,Z772,Z772⟩,⟨Z1509,Z4140,Z1509,Z1509⟩,Z2126,Z2688⟩,⟨⟨Z952,Z3758,Z952,Z952⟩,Z1633,(R Z2299 u61 61),Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2853,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z963,Z3763,Z963,Z963⟩,Z1638,(R u125 Z2310 125)⟩,⟨⟨Z463,(R (R (R Z3232 u59 59) u61 61) u64 64),Z463,Z463⟩,⟨(R u7 Z1126 7),(R (R Z4017 u27 27) u91 91),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1798 u67 67),Z2414⟩,⟨⟨(R Z630 u69 69),Z3390,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1387,Z4081,Z1387,Z1387⟩,(R Z1952 u118 118),(R (R Z2590 u113 113) u118 118)⟩,⟨⟨Z784,Z3610,Z784,Z784⟩,⟨Z1514,Z4145,Z1514,Z1514⟩,(R Z2142 u58 58),Z2693⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2904,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z990,Z3799,Z990,Z990⟩,Z1695,Z2343⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3296,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1168,(R (R Z4033 u27 27) u91 91),Z1168,Z1168⟩,Z1831,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z668 70),Z3439,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1418,Z4097,Z1418,Z1418⟩,(R u71 Z1997 71),Z2630⟩,⟨⟨(R u65 Z830 65),Z3642,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1538,Z4161,Z1538,Z1538⟩,(R (R Z2193 u44 44) u59 59),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z3833,Z1034,Z1034⟩,Z1730,Z2369⟩,⟨⟨Z554,Z3312,Z554,Z554⟩,⟨Z1204,Z4049,Z1204,Z1204⟩,Z1863,Z2476⟩,⟨⟨(R u7 Z703 7),Z3495,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1451 u61 61),Z4113,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2035 u8 8),Z2656⟩,⟨⟨Z878,Z3689,Z878,Z878⟩,Z1588,Z2254,(R u54 Z2776 54)⟩⟩,⟨⟨⟨Z431,(R u125 (R u121 Z3143 121) 125),Z431,Z431⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3873,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1760,Z2388⟩,⟨⟨Z579,Z3339,Z579,Z579⟩,⟨(R Z1291 u58 58),(R (R Z4065 u27 27) u91 91),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1909 6),(R u57 Z2502 57)⟩,⟨⟨Z745,Z3546,Z745,Z745⟩,⟨Z1491,Z4129,Z1491,Z1491⟩,(R u57 Z2070 57),Z2677⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3733,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1620,Z2270,Z2824⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2859,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z972,Z3769,Z972,Z972⟩,(R u1 Z1649 1),Z2330⟩,⟨⟨(R Z472 u66 66),(R (R Z3236 u59 59) u64 64),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1139 71),Z4021,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1805,Z2419⟩,⟨⟨(R u6 Z641 6),Z3415,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1391,Z4085,Z1391,Z1391⟩,(R u7 Z1967 7),Z2594⟩,⟨⟨(R Z791 u72 72),Z3615,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1522,Z4149,Z1522,Z1522⟩,Z2158,Z2698⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2909 u118 118),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3811,Z999,Z999⟩,Z1704,Z2351⟩,⟨⟨Z528,Z3300,Z528,Z528⟩,⟨Z1178,Z4037,Z1178,Z1178⟩,Z1837,Z2463⟩,⟨⟨(R u70 Z676 70),Z3446,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1422 u91 91),Z4101,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z2004 71),(R Z2643 u113 113)⟩,⟨⟨Z849,Z3652,Z849,Z849⟩,⟨Z1550,Z4165,Z1550,Z1550⟩,Z2201,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3098,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z3840,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1741 u66 66),Z2376⟩,⟨⟨Z560,Z3317,Z560,Z560⟩,⟨(R Z1213 u72 72),Z4053,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1875 u5 5),Z2480⟩,⟨⟨(R u71 Z717 71),Z3508,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u125 Z1458 125),Z4117,(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2043,Z2660⟩,⟨⟨Z886,Z3703,Z886,Z886⟩,Z1601,Z2258,Z2810⟩⟩,⟨⟨⟨Z440,(R u125 (R u121 Z3150 121) 125),Z440,Z440⟩,⟨(R u70 Z1091 70),Z3877,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1772 u3 3),Z2393⟩,⟨⟨Z599,Z3353,Z599,Z599⟩,⟨(R Z1295 u58 58),(R (R Z4069 u27 27) u91 91),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),Z2511⟩,⟨⟨Z752,Z3566,Z752,Z752⟩,⟨Z1496,Z4133,Z1496,Z1496⟩,(R u57 Z2078 57),Z2681⟩,⟨⟨Z931,Z3742,Z931,Z931⟩,Z1625,Z2274,Z2833⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u54 Z2871 54),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z977,Z3778,Z977,Z977⟩,(R u1 Z1656 1),Z2334⟩,⟨⟨Z478,(R u125 Z3241 125),Z478,Z478⟩,⟨(R u71 Z1148 71),Z4025,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1823 u44 44),Z2430⟩,⟨⟨(R u6 Z648 6),Z3422,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1395,Z4089,Z1395,Z1395⟩,(R u7 Z1976 7),Z2607⟩,⟨⟨(R u1 Z802 1),Z3619,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1528,Z4153,Z1528,Z1528⟩,(R (R Z2167 u105 105) u122 122),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z2927 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3823,Z1003,Z1003⟩,(R Z1716 u2 2),Z2358⟩,⟨⟨Z533,Z3304,Z533,Z533⟩,⟨(R Z1187 u8 8),Z4041,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1846,Z2467⟩,⟨⟨Z686,Z3471,Z686,Z686⟩,⟨(R Z1426 u91 91),Z4105,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2017,Z2648⟩,⟨⟨Z860,Z3658,Z860,Z860⟩,Z1564,(R (R Z2219 u105 105) u123 123),(R u54 Z2764 54)⟩⟩,⟨⟨⟨Z391,(R (R Z3102 u122 122) u123 123),Z391,Z391⟩,⟨(R Z1056 u69 69),Z3859,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1745 u66 66),Z2380⟩,⟨⟨Z566,Z3321,Z566,Z566⟩,⟨(R u57 Z1226 57),Z4057,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1884,Z2485⟩,⟨⟨(R u71 Z726 71),Z3514,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1482,Z4121,Z1482,Z1482⟩,Z2051,Z2664⟩,⟨⟨(R Z895 u66 66),Z3712,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1612 u64 64),Z2262,Z2814⟩⟩,⟨⟨⟨Z448,(R (R (R Z3181 u58 58) u61 61) u64 64),Z448,Z448⟩,⟨(R Z1105 u118 118),Z3881,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1777,Z2398⟩,⟨⟨Z609,Z3376,Z609,Z609⟩,⟨Z1312,(R (R Z4073 u27 27) u91 91),Z1312,Z1312⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2547 54)⟩,⟨⟨(R Z761 u8 8),Z3583,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1502,Z4137,Z1502,Z1502⟩,Z2086,Z2685⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3754,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1629,Z2283,Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2893,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z985,Z3786,Z985,Z985⟩,(R u65 Z1673 65),Z2339⟩,⟨⟨Z501,(R Z3262 u123 123),Z501,Z501⟩,⟨(R u71 Z1155 71),Z4029,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1827,Z2435⟩,⟨⟨Z656,Z3433,Z656,Z656⟩,⟨Z1414,Z4093,Z1414,Z1414⟩,(R u71 Z1988 71),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z811 1),Z3633,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1532,Z4157,Z1532,Z1532⟩,Z2181,Z2713⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3828,Z1019,Z1019⟩,Z1722,Z2362⟩,⟨⟨(R Z550 u44 44),Z3308,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1196,Z4045,Z1196,Z1196⟩,Z1850,Z2472⟩,⟨⟨(R u7 Z695 7),Z3483,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1434,Z4109,Z1434,Z1434⟩,Z2025,Z2652⟩,⟨⟨Z872,Z3665,Z872,Z872⟩,(R Z1582 u91 91),Z2250,(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R u125 (R u121 Z3136 121) 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3863,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1749,Z2384⟩,⟨⟨Z575,Z3331,Z575,Z575⟩,⟨Z1275,Z4061,Z1275,Z1275⟩,(R Z1902 u69 69),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z732 71),Z3521,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1486,Z4125,Z1486,Z1486⟩,(R Z2061 u72 72),Z2668⟩,⟨⟨Z899,Z3718,Z899,Z899⟩,Z1616,Z2266,Z2819⟩⟩,⟨⟨⟨Z454,Z3200,Z454,Z454⟩,⟨(R u7 Z1118 7),Z3885,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1786,Z2409⟩,⟨⟨Z618,Z3384,Z618,Z618⟩,⟨(R (R Z1320 u89 89) u122 122),Z4077,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1940 70),(R Z2565 u58 58)⟩,⟨⟨Z775,Z3593,Z775,Z775⟩,⟨Z1510,Z4141,Z1510,Z1510⟩,Z2135,Z2689⟩,⟨⟨Z953,Z3759,Z953,Z953⟩,Z1634,(R Z2300 u61 61),Z2844⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
