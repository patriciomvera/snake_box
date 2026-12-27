import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2455914 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (lf 11879686315) (lf 15906480331) (lf 16712016101)) (node (node (lf 100615985504407) (lf 102264782405656) (lf 100615985504407) (lf 100615985504407)) (lf 11437233557518980268054) (lf 14832804037) (lf 131407411994799)) (node (node (lf 12684861589) (lf 139650460008506) (lf 12684861589) (lf 12684861589)) (lf 1135011022429913260) (lf 105181121531399715726917660) (lf 2089087)) (node (node (lf 56628540203047) (lf 139654620758136) (lf 56628540203047) (lf 56628540203047)) (lf 12027736546106405347394) (lf 9445746397716005191840) (lf 3326231))) (node (node (node (lf 1417373) (lf 3408225) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 7449731143) (lf 13355929156955920744490)) (node (node (lf 101715094462613) (lf 1376296) (lf 101715094462613) (lf 101715094462613)) (lf 31339638497305) (lf 123709622509781) (lf 17248919729)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 140200551833759) (lf 1826911) (lf 2105473)) (node (lf 1035927981531652258) (lf 44535120453701) (lf 59930162520101) (lf 3408169))) (node (node (node (lf 5570256915) (lf 3457387) (lf 5570256915) (lf 5570256915)) (lf 11879702697) (lf 1513254010252525640) (lf 68726792429613)) (node (node (lf 50031738740763) (lf 116560312827956) (lf 50031738740763) (lf 50031738740763)) (lf 833265998702641304) (lf 136903761928345) (lf 2040021)) (node (node (lf 2885984291) (lf 125358687682646) (lf 2885984291) (lf 2885984291)) (lf 13624729795) (lf 123710025162959) (lf 3195139)) (node (lf 128105521160357) (lf 8560262142083443769540) (lf 13208364209916567371846) (lf 3424567))) (node (node (node (lf 117108525670547) (lf 3375485) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608782372) (lf 5839151171) (lf 69826438324303)) (node (node (lf 1286173) (lf 125356540198966) (lf 1286173) (lf 1286173)) (lf 104466155389082) (lf 122060556427418) (lf 17249018089)) (node (node (lf 10773348923201055662114) (lf 136354475212896) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 125908377182403) (lf 1843297) (lf 3195149)) (node (lf 129204361715875) (lf 129206509461699) (lf 66527500755017) (lf 3342661)))) (node (node (node (node (lf 1597587) (lf 3408215) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 14832738501) (lf 16712016073)) (node (node (lf 118209782145171) (lf 117657945423896) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168998) (lf 990910679573102740) (lf 140203773452463)) (node (node (lf 2214846491) (lf 1785946) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 123709890977949) (lf 1720445434923434046)) (node (lf 100616656707747) (lf 118211393167559) (lf 6913040483) (lf 3522841))) (node (node (node (lf 385055) (lf 3375461) (lf 385055) (lf 385055)) (lf 16040468655) (lf 14966989007) (lf 130857723322570)) (node (node (lf 101715094462601) (lf 119858042454056) (lf 101715094462601) (lf 101715094462601)) (lf 11511025036863824265240) (lf 136904298930391) (lf 1153052362330144976)) (node (node (lf 8191210140627843104918) (lf 139651399532616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019321196232862) (lf 53332690001951) (lf 70926889590881)) (node (lf 89464347826477860678582280) (lf 12101532530700077006856) (lf 13134568226422340206628) (lf 3260715))) (node (node (node (lf 84672462880915) (lf 3309935) (lf 84672462880915) (lf 84672462880915)) (lf 3959857203) (lf 14027448521) (lf 15906726093)) (node (node (lf 87421711769747) (lf 126455917625396) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 9150593986187708924056) (lf 2072757)) (node (node (lf 11208532131) (lf 138552827412566) (lf 11208532131) (lf 11208532131)) (lf 55530236715075) (lf 140202833862815) (lf 3293443)) (node (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 13208364209366475784230) (lf 3227961))) (node (node (node (lf 954862087519248530) (lf 3473789) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685090997) (lf 1744981) (lf 13503516619794991923246)) (node (node (lf 2214830101) (lf 138550679928886) (lf 2214830101) (lf 2214830101)) (lf 68723570860085) (lf 53332555817045) (lf 16711884985)) (node (node (lf 99517413531813) (lf 128658162139236) (lf 99517413531813) (lf 99517413531813)) (lf 954875284611965122) (lf 12987084341976450695200) (lf 3326221)) (node (lf 1053937981860438178) (lf 1053955576194228418) (lf 66527500738601) (lf 3375433)))) (node (node (node (node (lf 145138219417609) (lf 3359067) (lf 145138219417609) (lf 145138219417609)) (lf 15906218149) (lf 1695823) (lf 9150634525732254580904)) (node (node (lf 963870386419859607) (lf 126454038577176) (lf 963870386419859607) (lf 963870386419859607)) (lf 104465886920854) (lf 1540278906820018198) (lf 16040960209)) (node (node (lf 4228112407) (lf 1917034) (lf 4228112407) (lf 4228112407)) (lf 69823216672799) (lf 139103053766861) (lf 141304358756543)) (node (lf 127005875314855) (lf 127007486173379) (lf 7181492323) (lf 3277083))) (node (node (node (lf 1695903) (lf 3506533) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 16040714443) (lf 130857655943338)) (node (node (lf 6789122479188201341064) (lf 128654135607336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297269) (lf 136903762043033) (lf 1153052362061512880)) (node (node (lf 88521357631641) (lf 125358553464916) (lf 88521357631641) (lf 88521357631641)) (lf 5033730115) (lf 69825364451415) (lf 141304358969569)) (node (lf 128104447402149) (lf 110514274869385) (lf 15638241477) (lf 3375413))) (node (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (lf 3959840803) (lf 15101206733) (lf 15906676909)) (node (node (lf 120407060603027) (lf 139650057355316) (lf 120407060603027) (lf 120407060603027)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 1135043460841767092)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 55531042054213) (lf 140202699612367) (lf 3449251)) (node (lf 10994736874783114616866) (lf 12175256455500821782594) (lf 1071984270166769830) (lf 3522875))) (node (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 1531274456545771540) (lf 16040943791)) (node (node (lf 6241624093) (lf 116560715481146) (lf 6241624093) (lf 6241624093)) (lf 68723570810909) (lf 68725718605853) (lf 70926889492573)) (node (node (lf 1026919682362613922) (lf 128658296356966) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1026937276964864197) (lf 141302345490653) (lf 3260687)) (node (lf 1417261) (lf 7315497035) (lf 128108608659657) (lf 3162443)))) (node (node (node (node (lf 13423018121) (lf 3277149) (lf 13423018121) (lf 13423018121)) (lf 7449485359) (lf 7449747535) (lf 61030076801099)) (node (node (lf 84626873552489231146975240) (lf 139648178307096) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279136309) (lf 122060287959190) (lf 17248936113)) (node (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (lf 140200551866551) (lf 139103322218701) (lf 140754602934462)) (node (lf 127005875364007) (lf 1035941177416278210) (lf 7181459491) (lf 3227941))) (node (node (node (lf 3422724115) (lf 3424615) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 8781650092566125297862) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 100067638165556) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 119311307448473) (lf 679987)) (node (node (lf 88521290514584) (lf 138552693194836) (lf 88521290514584) (lf 88521290514584)) (lf 6644392003) (lf 123710025195735) (lf 17249018081)) (node (lf 128105521160359) (lf 128107668906181) (lf 1062977070777794724) (lf 3506485))) (node (node (node (lf 86321931657363) (lf 3252619) (lf 86321931657363) (lf 86321931657363)) (lf 31339638579221) (lf 6107603027) (lf 1957999)) (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 121510733373595) (lf 70376865202232)) (node (node (lf 29140078370853) (lf 139652607492186) (lf 29140078370853) (lf 29140078370853)) (lf 117111478853827) (lf 8265145767599913156766) (lf 3383707)) (node (lf 102815948431523) (lf 120410282221763) (lf 1908841) (lf 3350935))) (node (node (node (lf 10256632915856673923090) (lf 3506559) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 34638307680279) (lf 121510599237829) (lf 17114718415)) (node (node (lf 14832345243) (lf 126456320278586) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 68725987057693) (lf 1711436585126035516)) (node (node (lf 56627600613411) (lf 136355146301546) (lf 56627600613411) (lf 56627600613411)) (lf 56630151028807) (lf 141302345490593) (lf 3195157)) (node (lf 7315267629) (lf 7315628109) (lf 15638257833) (lf 3342673))))) (node (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (lf 11611234469) (lf 14027432133) (lf 15638241481)) (node (node (lf 118208171548823) (lf 1245208) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579116744491030) (lf 121510330671253) (lf 140203773485263)) (node (node (lf 14832345237) (lf 1638472) (lf 14832345237) (lf 14832345237)) (lf 1135011022429913244) (lf 123709890978005) (lf 70927023726687)) (node (node (lf 10846928735012546469922) (lf 139654889193596) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 113812943986883) (lf 9445746397716005126304) (lf 3375385))) (node (node (node (lf 1679517) (lf 3440993) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 7449862223) (lf 131407546245323)) (node (node (lf 119307280507029) (lf 109962437656616) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119913) (lf 119311441764553) (lf 17248886993)) (node (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (lf 860289795624386718) (lf 53332690034775) (lf 70927023841401)) (node (lf 1384489) (lf 12101532530700077023300) (lf 59930430971941) (lf 3457321))) (node (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 1513262256791076940) (lf 13429720636300764741676)) (node (node (lf 50031738707987) (lf 117659824472116) (lf 50031738707987) (lf 50031738707987)) (lf 1116994424628740264) (lf 9150593986187843240136) (lf 2039989)) (node (node (lf 6644080675) (lf 126458199326806) (lf 6644080675) (lf 6644080675)) (lf 111063963566275) (lf 140202833862871) (lf 3219847)) (node (lf 101716705222793) (lf 8560226109437932765320) (lf 13208364209916567371814) (lf 3473719))) (node (node (node (lf 99516339658901) (lf 3391869) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782356) (lf 5839151123) (lf 69826438324271)) (node (node (lf 1946378261) (lf 126456051843126) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 120960977551514) (lf 17249018073)) (node (node (lf 99517145063587) (lf 138553498501216) (lf 99517145063587) (lf 99517145063587)) (lf 117111747322053) (lf 70925010313297) (lf 3244301)) (node (lf 129205167055019) (lf 129207314800843) (lf 66527500754985) (lf 3162439)))) (node (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (lf 12685025453) (lf 15906480325) (lf 16712016041)) (node (node (lf 118209782210711) (lf 119856968712216) (lf 118209782210711) (lf 118209782210711)) (lf 104465954168982) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 2080595991) (lf 1835104) (lf 2080595991) (lf 2080595991)) (lf 69823216705591) (lf 121510733455565) (lf 1720445434923302974)) (node (lf 127004935774371) (lf 127007486189767) (lf 7181475939) (lf 3162395))) (node (node (node (lf 647199) (lf 3391845) (lf 647199) (lf 647199)) (lf 11745452199) (lf 16040730831) (lf 130857723322538)) (node (node (lf 119309428007063) (lf 123156577386536) (lf 119309428007063) (lf 119309428007063)) (lf 11511308765289750265880) (lf 123709622509721) (lf 1153052362330144944)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 1144019320927797406) (lf 69825498701903) (lf 17249067261)) (node (lf 97318121824421) (lf 114912455614661) (lf 13134550210374361710628) (lf 3309867))) (node (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 15101206735) (lf 15906726061)) (node (node (lf 102815008792731) (lf 128654940913716) (lf 102815008792731) (lf 102815008792731)) (lf 33539064487963) (lf 1794139) (lf 1876181)) (node (node (lf 11476967587) (lf 139652339056726) (lf 11476967587) (lf 11476967587)) (lf 46734412128323) (lf 122610245099727) (lf 3326211)) (node (lf 8560118009301034123400) (lf 1663051) (lf 128108608413863) (lf 3359035))) (node (node (node (lf 954862087519273109) (lf 3506557) (lf 954862087519273109) (lf 954862087519273109)) (lf 103915996881045) (lf 51132995624981) (lf 16040943847)) (node (node (lf 4093911069) (lf 139650191573046) (lf 4093911069) (lf 4093911069)) (lf 68723570860077) (lf 68725987057755) (lf 141303956054201)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 1026932878649893058) (lf 106390194929471084095471648) (lf 3162383)) (node (lf 1053944579064430763) (lf 1053962173398221003) (lf 57731139051561) (lf 3408201)))) (node (node (node (node (lf 145140367032329) (lf 3391835) (lf 145140367032329) (lf 145140367032329)) (lf 15906349229) (lf 5436465227) (lf 1925227)) (node (node (lf 963870386419851410) (lf 128653061865496) (lf 963870386419851410) (lf 963870386419851410)) (lf 1515577) (lf 1540282755446259734) (lf 17248936169)) (node (node (lf 6375596055) (lf 2031736) (lf 6375596055) (lf 6375596055)) (lf 11732412989545260630046) (lf 139103053766813) (lf 140203773386943)) (node (lf 100617059360931) (lf 127008023044291) (lf 6913024067) (lf 3178785))) (node (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 14966972615) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 136350717116456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107875993) (lf 123709622493385) (lf 1153051262549885104)) (node (node (lf 123705863954589) (lf 126458065109076) (lf 123705863954589) (lf 123705863954589)) (lf 6644342851) (lf 52232909938719) (lf 17249067233)) (node (lf 101716705222823) (lf 128107668906183) (lf 128108474179749) (lf 3391797))) (node (node (node (lf 46732801187861) (lf 3473779) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 15101206729) (lf 16980484301)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 12765561280206010400794) (lf 2039929)) (node (node (lf 29139809902627) (lf 128657491050586) (lf 29139809902627) (lf 29139809902627)) (lf 55531042086981) (lf 140202699612319) (lf 3482023)) (node (lf 96218878664867) (lf 12175328513094859710530) (lf 127558852591782) (lf 3178813))) (node (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (lf 31339772796951) (lf 1531270608053633044) (lf 17114718439)) (node (node (lf 10805813403) (lf 117660227125306) (lf 10805813403) (lf 10805813403)) (lf 11658617006051033448476) (lf 68725987057749) (lf 1711438235534458972)) (node (node (lf 1026919682631049378) (lf 136354877866086) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1630279) (lf 123710025179345) (lf 3293455)) (node (lf 3020251173) (lf 5436448837) (lf 128108608659625) (lf 3260747)))) (node (node (node (node (lf 13423149193) (lf 3342685) (lf 13423149193) (lf 13423149193)) (lf 4228243499) (lf 5302214727) (lf 61030076801067)) (node (node (lf 10330428896601853558792) (lf 98967321215016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772715033) (lf 118761685827734) (lf 17248919785)) (node (node (lf 14966595743) (lf 117661166649416) (lf 14966595743) (lf 14966595743)) (lf 140200551866543) (lf 139103322218653) (lf 1153061708313116862)) (node (lf 819750800968704162) (lf 1035945575865450695) (lf 1876069) (lf 3211559))) (node (node (node (lf 5570207763) (lf 3457383) (lf 5570207763) (lf 5570207763)) (lf 167129056133164) (lf 1712209) (lf 68726792478797)) (node (node (lf 7969822190145161560200) (lf 102266661453876) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 136904298930377) (lf 203416228479026)) (node (node (lf 123156108132508) (lf 139652204838996) (lf 123156108132508) (lf 123156108132508)) (lf 97322144410151951708749891) (lf 123710025195727) (lf 1157564759124410592)) (node (lf 128104447402121) (lf 128106595131529) (lf 1892455) (lf 3522869))) (node (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834789) (lf 5704933443) (lf 69826438324327)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 122610245001371) (lf 8590925880)) (node (node (lf 55528357437477) (lf 125359358771296) (lf 55528357437477) (lf 55528357437477)) (lf 125907571876035) (lf 9371954918371161129118) (lf 3178761)) (node (lf 129204227498147) (lf 129206375243971) (lf 66527500755045) (lf 3547567))) (node (node (node (lf 87421443301523) (lf 92369177608216) (lf 87421443301523) (lf 87421443301523)) (lf 30239992635415) (lf 14832836821) (lf 17114718383)) (node (node (lf 10805813397) (lf 128655343566906) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 68725718556749) (lf 17249050845)) (node (node (lf 56628003282983) (lf 138554169589866) (lf 56628003282983) (lf 56628003282983)) (lf 56630687899719) (lf 141302345474209) (lf 3227925)) (node (lf 4094009381) (lf 14027432139) (lf 136904835915977) (lf 3375445))))) (node (node (node (node (node (lf 141841429446674) (lf 3539285) (lf 141841429446674) (lf 141841429446674)) (lf 12684992683) (lf 14832771277) (lf 15638241449)) (node (node (lf 118209782161559) (lf 109961363914776) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091735) (lf 14832803989) (lf 140203773485231)) (node (node (lf 14832607389) (lf 1736788) (lf 14832607389) (lf 14832607389)) (lf 1135011022429847708) (lf 123709890977997) (lf 69826438225983)) (node (lf 10847144912193109418018) (lf 118210990497987) (lf 9445746397715736690848) (lf 3424537))) (node (node (node (lf 1679533) (lf 3490145) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 14027448523) (lf 130307900137643)) (node (node (lf 88520954929289) (lf 116559507521576) (lf 88520954929289) (lf 88520954929289)) (lf 66524279119897) (lf 119311441764505) (lf 17248886961)) (node (node (lf 14966579351) (lf 136352864600136) (lf 14966579351) (lf 14966579351)) (lf 1144019321196298414) (lf 69825498701915) (lf 70927023841377)) (node (lf 89464347826477860678582308) (lf 12101532526851584983048) (lf 57731139018789) (lf 3522857))) (node (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (lf 97318457409704) (lf 114912858317001) (lf 15906726117)) (node (node (lf 10404224882845128286226) (lf 123157382692916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116994424628740248) (lf 9150562459341049888920) (lf 2072805)) (node (node (lf 2886000675) (lf 128657222615126) (lf 2886000675) (lf 2886000675)) (lf 1613893) (lf 123710025162911) (lf 3227907)) (node (lf 8560118009301034123428) (lf 8560262138234951729288) (lf 13208337187768711561254) (lf 3522871))) (node (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 11363446580124630417428) (lf 6107586627) (lf 69826438291535)) (node (node (lf 4093878299) (lf 128655075131446) (lf 4093878299) (lf 4093878299)) (lf 33539064504365) (lf 122060489179290) (lf 17249018041)) (node (node (lf 125905424130211) (lf 139653010145376) (lf 125905424130211) (lf 125905424130211)) (lf 125907840344261) (lf 53332555735073) (lf 3260685)) (node (lf 129205167022243) (lf 129207314768067) (lf 57731273269289) (lf 3227975)))) (node (node (node (node (lf 13020446866) (lf 3473751) (lf 13020446866) (lf 13020446866)) (lf 15906250925) (lf 15906611405) (lf 15638012073)) (node (node (lf 819742003801809042) (lf 123155503644696) (lf 819742003801809042) (lf 819742003801809042)) (lf 101167352037526) (lf 1540282755446358086) (lf 16040960233)) (node (node (lf 4228112411) (lf 1867876) (lf 4228112411) (lf 4228112411)) (lf 69823216705583) (lf 139103053766869) (lf 14093889002892771967038)) (node (lf 100617059377319) (lf 127008023060679) (lf 6778806339) (lf 3195163))) (node (node (node (lf 148439304618014) (lf 3424613) (lf 148439304618014) (lf 148439304618014)) (lf 12819226795) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 101715094446217) (lf 125355600674856) (lf 101715094446217) (lf 101715094446217)) (lf 101717107974313) (lf 136903762043081) (lf 1071986469257216176)) (node (node (lf 1297054836638056472) (lf 119860995244116) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1597507) (lf 69825498701855) (lf 141304359002337)) (node (lf 101716168335525) (lf 119310502125765) (lf 13134568224772871192612) (lf 3178801))) (node (node (node (lf 29138736029715) (lf 3359091) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 123709085556937) (lf 16980484325)) (node (node (lf 120407194837147) (lf 136351522422836) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051498) (lf 51133398278171) (lf 1876149)) (node (node (lf 11476983971) (lf 123159932829786) (lf 11476983971) (lf 11476983971)) (lf 55531042021443) (lf 140202699612375) (lf 3350935)) (node (lf 8560118009301034107016) (lf 58829979623499) (lf 130857454854342) (lf 3391803))) (node (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (lf 12685058197) (lf 46734814781461) (lf 17114718443)) (node (node (lf 4093878293) (lf 1523770) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 68725718605909) (lf 1153058409375531192)) (node (node (lf 810742502202319010) (lf 138553766936676) (lf 810742502202319010) (lf 810742502202319010)) (lf 1026937276696404162) (lf 12987084341976450596896) (lf 3211535)) (node (lf 1053944578930204834) (lf 5436448843) (lf 66527500509225) (lf 3457353)))) (node (node (node (node (lf 110512261243017) (lf 3440987) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486564) (lf 5436465223) (lf 59930565173323)) (node (node (lf 1253401) (lf 136349643374616) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 122609976533143) (lf 16040927441)) (node (node (lf 10805829787) (lf 2064508) (lf 10805829787) (lf 10805829787)) (lf 105015911309487) (lf 123709890928845) (lf 140754603065566)) (node (lf 127005338427555) (lf 127008023109831) (lf 6913024035) (lf 3211553))) (node (node (node (lf 13825851550) (lf 3359079) (lf 13825851550) (lf 13825851550)) (lf 16040583343) (lf 16040714439) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 138549740404776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297257) (lf 136904298930389) (lf 811091)) (node (node (lf 123705863954585) (lf 128657088397396) (lf 123705863954585) (lf 123705863954585)) (lf 5033746499) (lf 69825364418639) (lf 17249050873)) (node (lf 97318121824393) (lf 128107132035269) (lf 15906676933) (lf 3424565))) (node (node (node (lf 10182836931263069331474) (lf 3506547) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1482805) (lf 1008921229322191048) (lf 16980484269)) (node (node (lf 102815008776339) (lf 1490998) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 122610379350219) (lf 70926621024313)) (node (node (lf 55528088969251) (lf 136354072559706) (lf 55528088969251) (lf 55528088969251)) (lf 11953940561512800755778) (lf 140202699579599) (lf 3514795)) (node (lf 102816082665643) (lf 120410416455883) (lf 1071984270166769830) (lf 3277117))) (node (node (node (lf 47832446984211) (lf 3441023) (lf 47832446984211) (lf 47832446984211)) (lf 34638441930775) (lf 12544200348022960848916) (lf 16040911055)) (node (node (lf 10537361557) (lf 123157785346106) (lf 10537361557) (lf 10537361557)) (lf 11658900734477227884572) (lf 53332555767837) (lf 1711438235534458940)) (node (node (lf 1026919682631073957) (lf 138553901154406) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 56629748359235) (lf 141302345490649) (lf 3326223)) (node (lf 7315234859) (lf 6241755205) (lf 16712016103) (lf 3178833)))) (node (node (node (node (lf 368669) (lf 3318163) (lf 368669) (lf 368669)) (lf 7449468971) (lf 7449731147) (lf 13355938164705535475786)) (node (node (lf 10330428900450345598984) (lf 100066832859176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136297) (lf 999917878962077846) (lf 15906709713)) (node (node (lf 10671579287) (lf 123158724870216) (lf 10671579287) (lf 10671579287)) (lf 140200551866527) (lf 9298154428528259072156) (lf 1153061708313116862)) (node (lf 1035923583082487970) (lf 1035945575865442498) (lf 59930430972003) (lf 3227943))) (node (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (lf 97318524526761) (lf 53331750412361) (lf 68726792478765)) (node (node (lf 1269787) (lf 1474612) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 123709622395033) (lf 2072825)) (node (node (lf 123156108132504) (lf 119861129461846) (lf 123156108132504) (lf 123156108132504)) (lf 13356277955) (lf 140202833862875) (lf 3162371)) (node (lf 101716705222821) (lf 128107668971721) (lf 57731273482311) (lf 3359031))) (node (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 33538661834773) (lf 5704933395) (lf 61030076833871)) (node (node (lf 837756402579759250) (lf 119858981978166) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 122060556427466) (lf 8121024568)) (node (node (lf 55528894308389) (lf 126458870415456) (lf 55528894308389) (lf 55528894308389)) (lf 117111747289283) (lf 9371954918370892693662) (lf 3227913)) (node (lf 129205167038635) (lf 129207314784459) (lf 57731273498697) (lf 3490115))) (node (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579666835947558) (lf 14564368581) (lf 140203773485287)) (node (node (lf 12684894365) (lf 136351925076026) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 68725718556701) (lf 16980353213)) (node (node (lf 56628540153895) (lf 139653681234026) (lf 56628540153895) (lf 56628540153895)) (lf 56630687883331) (lf 9445746397716005191888) (lf 3277077)) (node (lf 7315234853) (lf 13758980293) (lf 136904835915945) (lf 3391829))))) (node (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 15906513101) (lf 128108474212521)) (node (node (lf 118208171532435) (lf 116558433779736) (lf 118208171532435) (lf 118208171532435)) (lf 105015642742935) (lf 14295802005) (lf 140203773452495)) (node (node (lf 8117414157133615939732) (lf 1753174) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022027194524) (lf 139103322218715) (lf 1720445434923434078)) (node (lf 96218610196643) (lf 127007083520195) (lf 9445746396616225063072) (lf 3490073))) (node (node (node (lf 13691617436) (lf 3514795) (lf 13691617436) (lf 13691617436)) (lf 12819243183) (lf 14027448519) (lf 131407411765419)) (node (node (lf 101715631349911) (lf 117659019165736) (lf 101715631349911) (lf 101715631349911)) (lf 66524279021593) (lf 123709622509769) (lf 17248690353)) (node (node (lf 14966841503) (lf 138551887888456) (lf 14966841503) (lf 14966841503)) (lf 1144019321196298398) (lf 69825498701911) (lf 70927023808609)) (node (lf 89464347826474012186542088) (lf 12101532530700077023240) (lf 13134568226422340206660) (lf 3162411))) (node (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 123709085573321) (lf 16980484331)) (node (node (lf 10404368998033204142098) (lf 125356405981236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116994424494424216) (lf 9150593986187843141784) (lf 2072789)) (node (node (lf 6644129827) (lf 136353804124246) (lf 6644129827) (lf 6644129827)) (lf 46734143692867) (lf 140202833862863) (lf 3260675)) (node (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 13208364209916567142438) (lf 3211577))) (node (node (node (lf 810733705035423890) (lf 3441021) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363464594523139899412) (lf 6107586579) (lf 69826438291503)) (node (node (lf 6241361947) (lf 136351656640566) (lf 6241361947) (lf 6241361947)) (lf 33539064504349) (lf 1810525) (lf 16712016089)) (node (node (lf 99517413499043) (lf 126459138850916) (lf 99517413499043) (lf 99517413499043)) (lf 125908377215173) (lf 12987084341976450695248) (lf 3293453)) (node (lf 837765199746654370) (lf 981897982156300482) (lf 66527500738633) (lf 3342663)))) (node (node (node (node (lf 40134926082057) (lf 3490135) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 8707854109071898132676) (lf 136904835670185)) (node (node (lf 963857191877664914) (lf 125354526933016) (lf 963857191877664914) (lf 963857191877664914)) (lf 855785096552431766) (lf 1540282755446358038) (lf 17248936173)) (node (node (lf 6375596059) (lf 1884262) (lf 6375596059) (lf 6375596059)) (lf 69823216705567) (lf 121510733455517) (lf 1720444884026638398)) (node (lf 127005338443943) (lf 118211393151171) (lf 6778806307) (lf 3244315))) (node (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 14966972619) (lf 129758144315562)) (node (node (lf 101715631349897) (lf 126455112319016) (lf 101715631349897) (lf 101715631349897)) (lf 101717107974297) (lf 119311441666201) (lf 1153052362329948336)) (node (node (lf 1297089471455674396) (lf 123159530176596) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 4765294659) (lf 52232909938767) (lf 17249067257)) (node (lf 92919941079177) (lf 128106595147973) (lf 13134568226422339960868) (lf 3211569))) (node (node (node (lf 46732801122323) (lf 3391859) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 14027432137) (lf 15906676941)) (node (node (lf 102814874558611) (lf 138550545711156) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 1745077)) (node (node (lf 93469629776035) (lf 125358956118106) (lf 93469629776035) (lf 93469629776035)) (lf 55530505183301) (lf 122610245099679) (lf 3416479)) (node (lf 1400875) (lf 58829979607107) (lf 130857454854310) (lf 3440955))) (node (node (node (lf 30238247673875) (lf 3359103) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163456660) (lf 1531274456545771588) (lf 16040943823)) (node (node (lf 6241361941) (lf 109963645616186) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 51133398294557) (lf 2072701)) (node (node (lf 1026915284316102818) (lf 139653278580836) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1026937276964839618) (lf 123710025212113) (lf 3244303)) (node (lf 1053944579064422562) (lf 5167996997) (lf 15638257893) (lf 3490121)))) (node (node (node (node (lf 11275534473) (lf 3490139) (lf 11275534473) (lf 11275534473)) (lf 1433647) (lf 6376005711) (lf 59930565173291)) (node (node (lf 18143619768341) (lf 138548666662936) (lf 18143619768341) (lf 18143619768341)) (lf 31339772813337) (lf 122060287959238) (lf 17248936145)) (node (node (lf 10805829783) (lf 2080894) (lf 10805829783) (lf 10805829783)) (lf 105015911309471) (lf 123709890928797) (lf 140754603065534)) (node (lf 127005875298467) (lf 963883583378350274) (lf 7181459523) (lf 3277089))) (node (node (node (lf 1812111379) (lf 3408231) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 16040845519) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 139649252048936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297241) (lf 123709622493337) (lf 811059)) (node (node (lf 123705863938201) (lf 136353669906516) (lf 123705863938201) (lf 123705863938201)) (lf 6644359235) (lf 69825364418591) (lf 17249050849)) (node (lf 101716168335497) (lf 114912455598217) (lf 15369543845) (lf 3473717))) (node (node (node (lf 10182981046451145187346) (lf 3539315) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 31339638579237) (lf 5839167571) (lf 9298226494919463764140)) (node (node (lf 120407194820755) (lf 109963377180726) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 122610379350171) (lf 8590925928)) (node (node (lf 55528894275619) (lf 138553095848026) (lf 55528894275619) (lf 55528894275619)) (lf 112713432342723) (lf 140202699579551) (lf 3547567)) (node (lf 129204361732267) (lf 129206509478091) (lf 130857387475110) (lf 3277119))) (node (node (node (lf 47832447049751) (lf 3473791) (lf 47832447049751) (lf 47832447049751)) (lf 31339772698647) (lf 1531274456545656852) (lf 16040911023)) (node (node (lf 12684861595) (lf 125356808634426) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 68725987057741) (lf 1711438235534327868)) (node (node (lf 1368103) (lf 139653412798566) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 123710025113761) (lf 3178773)) (node (lf 4094042157) (lf 7315497029) (lf 15638257865) (lf 3211601)))) (node (node (node (node (lf 147339658756124) (lf 3375457) (lf 147339658756124) (lf 147339658756124)) (lf 7449468967) (lf 6375989319) (lf 13355938164705535475754)) (node (node (lf 10330428900450345582600) (lf 102265856147496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279136281) (lf 122060220711062) (lf 17248919761)) (node (node (lf 12819095707) (lf 125357748158536) (lf 12819095707) (lf 12819095707)) (lf 140200551833775) (lf 9298167940976408625308) (lf 140203706269886)) (node (lf 1035927981531660455) (lf 1646665) (lf 59930162520133) (lf 3375401))) (node (node (node (lf 3422773267) (lf 3391851) (lf 3422773267) (lf 3422773267)) (lf 11879702701) (lf 53331750395977) (lf 68726792429645)) (node (node (lf 50031738724379) (lf 109963242962996) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 136904298930329) (lf 2040037)) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 13624713411) (lf 123710025195679) (lf 3187075)) (node (lf 97318121808009) (lf 119311039013001) (lf 61029942616135) (lf 3408183))) (node (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (lf 29140480991253) (lf 6107619411) (lf 61030076833839)) (node (node (lf 981871590655615122) (lf 123157516910646) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366643761306) (lf 999920078253801626) (lf 70376865202232)) (node (node (lf 55528894341157) (lf 128657893703776) (lf 55528894341157) (lf 55528894341157)) (lf 125907840311491) (lf 9371950412022486253726) (lf 3178765)) (node (lf 102816082649251) (lf 120410416439491) (lf 57731273498665) (lf 3178821))) (node (node (node (lf 118207768879251) (lf 100065759117336) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835947542) (lf 14564368533) (lf 131407411994831)) (node (node (lf 14832378013) (lf 138550948364346) (lf 14832378013) (lf 14832378013)) (lf 851282596235411612) (lf 105180088500219139439820828) (lf 1153060608667254972)) (node (node (lf 56628540137507) (lf 138555109113976) (lf 56628540137507) (lf 56628540137507)) (lf 56630687948871) (lf 8302034753247350751392) (lf 3277079)) (node (lf 7315365933) (lf 14832738507) (lf 128108608430249) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p2455914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196c3834b2185321b6258fc54d0e3d2c7620c88c09637117c4964b1987060d6c1e249a985c20b6407b89a88c9f194432747e390ba1f8a58bc191051126664cc88d4864f065c1484325864e00bc1924aeb90ce208c27c8aeb0ded146e1cb8427086a1ab228cc5190a36009a58ac023004a0bfa589c5db0db12c462038454909316244244b0f909e1aea586c67b16170c6c38b4b09848219ec35849b388b226ca583c15d06a22bd2582c3210e312c0e124824711a5273e1a889cf0b4e26dc4294b018642155c38c4afd82ba2bf455e4aff8b12162c4b8476b90ba1daa57ec9eb04c12bee19f83e895f317043eb85a6955f1aec557848c8eff00b403c8771108e1dfa57bc24904c12bd6237882f0b552bce43386f895e318d437947ff90b61ffa577c67d0e2920b642d882c8f0b216c3c24ae995d221da55dc5890bbe2aea576c4a3132d2bae0758568956f164432d8ab68f8b1f6c3e24ae983021702550c009008e2a82573c6590c552b9639589f495c71c9c36b4ae186f612342e08adf830220324f6cab50e0d200e40189ed04c52b762f386dc82ff09fc0bf827c8edf1dbc0164adb86f6124256cc6590d5d2096413882495af002406d8aa095ab01b42494ad385d21bda568c3190e2d2b3e2ec86d6959b176436e4acb8bb21b62564ca510ded2b1e5288706958b15a437b8ac390c62082560c5910b812afe1848716957b05744e84abb82ba16aa55cc05104c92ade0be85c28e9f05f435d85c30e9e213a3e0c85b0f812ad643a883990b620e2559c15d04c227ac4e94ab1810a02e2557c80910ca213a556c45706f60d44246899f08dd292e5258aa6900f01cc24747598ff601cc3ac8807091d2aae22b846e9553196438a4aa788ae11c2552c1970bad2a8e0cb85d295430fa42724a9f87d2138a54ec65b0b812a6e29387068ea31d444164a998bb61b5a54bc65b0b850d3e1a785a6952b18d437c4a938c6a1bd2548c58b0c6e0d4c2d3474190be1d024d3c9a700592a3e039849094230144508475f8ebe007a546c2930db92a2e14c86da9513115c543c05108e12a162f383510b4d1cfe2f386d68e7b1cfc39e4a8386f61232540c2930db529fe028826290930d442d3882f08dd19a601686690ee6207442443cd879e0f344d047f190ba1fc2181c33f07fa0dba180c30300420c0253ec191039529ee33b8a79832a173a52bc39514ad29de20680270a36195a53ac40906d129ce045803494e317342e98677033529be4ad84a9128129b6204836e94d719dc358409f8542003c04f4a6994ce24842f588ae94cf17742ef88a28a23144c2884a6588621094358471d8cf61c72531c4bd0b0929861c585cc94bf17dc2e74a5d85321b7252dc6b304521aa22f6c5ed0dad1fb642587ec94b3178436b4a578cea173252ac30b145d294e3798a5190de2182527c66d1381293651789e193c21232405c85b1015292e4cf848c949321c440347d793aa20a2189c02d06261dc442387d6948f0dec2e04419854a1b6a20bc41708311dd614f86da8e9b00b43a68774948b0ba41674a43947a1c1a41ac83510e21fa2520c6e5051528fe33287068f4b036c170464f8c9e009a3abc7570f4928f6437882894770e3424d4a218ca6288251cc7510f6928de3a887fe946b16242e24a338322173a518c31905b528be293870a945b1554515c6870e2928a61c685cc8fa708c401a441988321c1a17ac7d305e91ece43287b2944f178436e4a258a721262511c86f0e1120ae432882a94431954013479f8f7a1e7a3c3c8270f0d172632d85c88f1721743c54a1f824e0caa50ec4a90931286e38584230e1128662a18718942f00b4063876d0f1b217c3c64a158e521b6a509c48d08421c1a508c45708e51e8e3db81a70ea71d4c3d14a0f8d761ec4438884c941b152c1f184e4941719cc38b486390ca218a504c19105191d3e3a78836940f1c9c292870a940b148424c4a038942150c24c4a018bc61b724ffc54f093d27f62ed86dc93f70ad414649f987ca13924fbc50309c11eee3ab87ba93eb19cc38a49f388e61d563aa880293e311cc417c82f109620024f7c80313db209c3dc47fd90ca1ff24f5c9b70f6d21be438886e93d3153424f49e789d61bda3cec8590f39279616687cb8eb21f2a4eec38d13b91fbe3aa87ee93c70dfc24684230b812786405885b10e91f9642c87e493bf164435d49dd8946126a4edc7910f53211c3d449d984920ba413049d78e461b624eac8711069274e1a885aa93a316242d449cf88b21aea4e6c4351385272e3448435006927260f28630938f19ac31849c58b1618d430e483d90e220f24e1c235006927063978714937f075416e49bd8cf220ee395871482ff01dc03a817e8303212c41d417f82fe06044c8c991000926ee18e85570e3d26e606d84e0936f1d4c41749b580e609fa4d9c35108dd26c60be827c933f267c40349af881a18a24d6c66d0e2d267e3ac87fa82bf00140af899e8a23144401349ab86360b824d4c62b0c62084c2008026934f1db43a1c01f0e861d8239ec73d000926961f2862e9347014c4d0c005133f007c39e885d0ebd1ef643887bc933b0f8c4cdc55109b926661858708932f0e3424b49958706264e1ef8342932300b43a0885f0ed9263e3b6802c8ea31d44433498d867e18a24c5c085093526260c885d2930f23544c2c2991179) (q (ReplayFast.packedGroup 6 0x1d2c3cd87af131e210c3c88a3f018e08ec321800102ba16740c281a49803092417282630e9600dc3c880c697ff1b6c5fdc93717eb1b2c4b5461b8c36245a3c3c4f315a6219c3b686db10a2260435f896e8c37226c3c38bfb121505663b6885117dd0076124886710c21db43b987cb059e0b340a3861b03a200740ac80c7009e099a27dc24905d21d943b5879117ea2b4c37a84fb09fa1d7c4f2c2e503ea27943d84bf58492219c430876d0f962fd41674bfd97ee241a5fdc4f315a62184437870b0a5614b438482e904921f2c166821d059e219c3b687ff09962f1c3b2898f0f22031c029826708e2050422d4bf980a6099a5fbc4b1176d2fd61248bd304c6013c0634bf384ce11c40a9845a978f117402784708f0f226c3c38bc712152fc60c0876897df1afc4ad4bed8c121bb2509c53514252f7e210848c93c314d44f08a3e978f22842798ad310d62094430886f10ce1db4186830f04920ba41a582930542220c3dc815d04ce013c3ff882d082e263c5ef89030982159437687730bb22f1a3dcc6bf12191e1e4508787172a25823c3cbe5069713cc569886b104a218443788670eda1ffc186830f04920ba457b8bd305ca098c0a9804f0696105e295841686971dac1a5898e8e8317dc514434b8ebe0d2c3a045658b1e16343a0445b88b611743a0409f8f721e1c3aa87b70fda26dc028800f06a22f7c04f856507512fae0a681e6940b1efc439827f0e1601b45024be988ae252a5f3c771105216a25f2c2a3122528ee2578a3a97c70e5401a4be1817a13825efc3510bd611bc35a89d28433086410f81a48697116c1a5846e882f105c2b34bdd8d8a24325edc6db12252f662c5894488ef0d4423b4bd783b618aa5eac457091d2f4e12482e700a6098a5e8c26301c60b3a5e7c00f075116be0ae85ae942f087450b4bc5885e2bea44dcbc51136233c35e88cd17421b144634bcd871a17dc5e5c66b0b992f165e58bc485cb09241724bcb972a22825e4c265178f1ad423685aa978b245435e891297871ffc2374bc188b6117439e4bbf80a221ea233c4670e892ef61518bbb8bd21b625dcc4a5176f021424c417982f605e44c8443f887e159a326c64d0d511f8e042828a85cb0b940ac82608fbf1f8c3ef4bb58fe21d7a5d9c30b04fd2ec64398706975f10d41cb4bad861e0c344d347f38186268219bc337082a11c4237804f07420fcc3f94bab8492204a5d4c5890b1e00123f9c3550fbe1f8c39e859507011e5e09683d30fe61e5a002c41b070200143f34ba78d7a25225c0c98117021b5a5d2cb9d12252e8e3c9812c974317a436b4b9f88be123a5cec6db1737228415188bc97331b6c5cbcb97053a0a8c45c4b9791360a6444e4b9585461b6a5c9cb93172a2534298893e972b1494293893c972725944a5852312b12e46127827c971f075c3164b8d92c213ac4aa4b8b8aaa155c01a4b89885210cc1e34b8783ca26a25c2c8e50c6a23825c1c96509d625625c0c96f0bd222da5bfc22f0466053a5bec1950bad2dee5a8862896f300cc2178631108e079a5bbc5f70b990246092809096eb10cc1ce4a978b222a5a5b8cb7111d92dce18588d496e32a6c46a4b6b96d62dbe4be863512dd2db609080dc96d725f457e896e96d32bfc587c6350b4d2bf62c585a695370c2c3854871805e1572432c6930d3618a242fc125011d2176092809290b7238442888b890b3222c03988dc909b142c426485781120a2a42ac2010c55214e01180dc82db052c0b6485182ba2762426c4d50a1e009c423c629040e18c20b6c20302d9209e0ad89d0903b177c57e47d98e4a2a6a00fc7d9003d00163ec80048f031f643c0402d903a00b23a4c81d0e911d9642387648e97211c3a54747908e1d1a3f9c8470fe51d1642c87448f9321643e4479990b21e623bdc8590ef51d7642c875c8ef3217c3bc47a790ba1e9a3b9c85b0ee5204e4328b0e9023219440947cd90ca1f323b8c8710ee11f6e43888108fa31f6c3e847898fb61e2219dc8270675205e4138816901f209c40746bb90ae1aea3eec8550d751dce42886ba8ee3213435d476990a61aea19dc7dd067500b63b9802c8ecb1dc4016401f8ed2007a3b1c763003d1d2e3b2801e800b1d2c00247498e9200123a3c74700091d163a2800496cf162c4e74ab38bd62aca57cc58915f121262ee884896cb1b6c4b045c98b22172259ac2bf16692ca615f8b28957b177c55e4b2f84062cba57dc3fd15f52d8e254849696c3058c0b481e896bf041428f89df804a0c1a427c865109e277a5aec43708521ac25adc6ab08561aca5acc015078d2d2614b89b490971afc49848419096210241fc01501751ed63f883d08edb216c3da476190ca20fa330c6db126d18ee5a58661005a1db442f8761169218f431d801e96af075411b4b5582420b6a5a9c45f12552d46324864b004d1dae3b5802c963b2c744434b4f8a7a1c625a6c5210e312b061bd8ac0969713e417886f696931bd437982f105de13dc00f4b4786222d16296870a968703bc1314767803e20743b34b418a62117c2464b3f8d6a169a59ec1030afd2cee275892c880f1aac20386b0967314e424b47418e82001259bc1e305b12cd630784c10dd92cce39486d69663011407a8068965f052c0b94b2d802a02c2595c14d05b12ca600a84c101712c9e27586f2964b183c25686ec9647) (ReplayFast.packedGroup 6 0x4e231dc63b0b4d2ba627084e5020a0ffc013415f8b1e092c3b9415782ae057a561c2ef0c821bd253fc58f0496204a4f7c2e909da098c4f7847094731554343871e944704740464a1b83220ad40e44a178c0e279600a83c492b31b2c49b494f8cd6173a496c6bd1229226e22c84d083e705040f981d08287050c0b0486d94462182425c8610fb6133a3e8c7d110d9210e3aa87dc90470ebc19e836a8f27263c2b287708cc727bc239463b936e1da22b5c01f0ff10b9e12482e717f113fe2538996821f043c45e44f989f20bb437b445b90462bac21f875e843b0bac37a415395020a2a0a3c33f07fa0daa087c01d122d03a63ae8762805b1e4c1d1401d803a242a015c1470c750076450802b05d213fc124866301d215ac48284f315a621843e5886f059e1c2c50d8709021e092443087cb059a087416788670eda00b43b2898f0f561e4400e845d08b6031c0a98bf8882f28e456940e985d20924187830d120a2dcc2798ad310ce218443587ff0eda21bc41288431106105c0968bf301d214842938bfc90870a8453f48199472098a3fbc66506f22ba451f47af88c212323cbcad31586159a3c9ca490fd11cd605b80b901f604ea015c4ff00561cd448a478788ae12323c2c4ad132d198e36084fe8cc310b41f4461b89ba048427146198332175a2d1c193051115b607a804500cd14b62f186d889f7092427d44ff8826228227dc2e7168513de0e7862a88272e5448943d385262f6a0acc2eb0dea07d4166412d861e0c344c740c1849e2eca015c02b117901860308106813b0fec22a402b913600ac0ac88b7018224ec27f88b7018224ec5c18ad310ce1db4428809c81832e0c569886b104a21843ed88670ffe25644b282490f0e116414a82a305421dcc4758981113213dc26784d1017e030c06083390ad2159c09684130f2613ec2cc873c82b322840ac802b11360a5415182a10a5a0f4c4a688df12c2223436084f7125e1c2c276856c87a715ac46e895511161b0427b82e507a515b65288ad28a5b056415082a3052a00ac124889b061e0c34296894d11be258444686c109ee24bc276845915a6219c43087730fb621bc26784d10e0e1074061898f0aca2fba296c159054200ac44d852d0d822f940ac452d85ca2b4c433886110d61f6c43788251212149438389050a4a1ffc187824908b21dcc26784d1083a186419c80bf09f711bc2b4856707e61e5a27bc52117ee2e4a172c4f316750566015824911360ba40ac88ab115213ac292856b15a60c3c186886710c21db43ed886f15ee098c38386db11660b9436088a485cb11640278773099e050c27b41598056226c172894d16ca0564360892e82b313b4569815910cd0b96015889b05ca1b0427d40e9882e15a43b580e9174513ee17284fb09d62b4c433876d10a21b6c5fa44fb92aa2eec365894e85cb092417482e50ad624b42798ad310c21f2c43782cd0e121c2c50d821d0a5a13ea2b5c4eb0a4a0f4e569834b94a21c2a172c34b05ca24b42758ad31096219a172c30d061e092417484f315a6219c430886b0eda1f6c437882517a60b94131885100a215b429284590e0e133c3b9841d0c320ce42b58bb507a515ae1f6856b025a1dac3c9456d8d7e253a1a5c34b0cc113de20e8339132100ae30d802b116e24ec27b84ff854613fa27bc61b005624ec45b84f709ff1b044c044f792762eec04ec6cb12dd00ae30d802b115624bc04e82a309ed0276497809d09ef1b044b0418589fe1d2c40c409d925e2eec365895a8057186c124889b05d2061401588a5013a15b4385887510e61db443187cd15a62d2c37a82cf059a13dc0fa87630ef61e645ff82a50dae07d4331805704ce05042d14663800200dc13385a38b4605822b6cbff172e0a945f0887a813b1b6c5ff402b84920ba4482802b052a0a8c150809d0e1621d4439876d0f9a0b3c166886304920ba45698b4b0dea13dc0fa86c10ec61dec365896b02ba099c01b8056813b1b0447387af112900ae015824905d2285a015c4cb04920ba4015886710c21db43e5886f04c60b3c38580370a5a031c3c7877b1086015a015c4cb04920ba456986f509ee2794331870b10ea21cc43c87850eda1f344128263059e1d0c3a5803718021fdc3be802b0216042402b856d013a003c2204a179696219c430876d0f962f42425c76d10a2212a421c52b0a5a0924174866310ce21843b687cb10de098c16782cd0e12013450b46638a5614b412482e915a61bd427b89e50e861d9c4c788430cc61c2443a88730eda1f3460082ce8cc709241748663043a0b3432187cf0eda21424f2c24913c906160c288a097ff1b04459443f89ee10fa5f0c5210a4e2ee445341858c3616740c247b78cb625ca0c2c89b0c362f940c247af8a42149c5dc8946830b16740c2479b8d82212a31dc61703a116763608904830b06142ce8866830b06142cec76d10a22ffa0c2c4cb0b3a1edc3a987b110ea1f3c17486f515a613dc2738b4b061a0c3c36d89370f361c1c31d8979030a19045fa418590ea1c1c32c87cf0c660c34185830f099609243a587910c56073c16880c7030a01043b8479b861a0c3c12482e90a4214ac4c7874303ea2f84168459d90ea1f3c56984f716960c34187824905d22bdc1728c0102a61d0c3b382d1131e1eac29581d10c761c1a01ec463007a123a0c2c7430ece))) (q (ReplayFast.packedGroup 6 0x342e0c581c89a13021c06b804899df0d446774d078e4a2b1e5638af09a0b049c2e785cd08661f4a681c30705b1340610782d899ff0dec32d8af899fb14ec01a466990de1f6c3858707099e088420e866899f719dc01a4cf98d1200d267bc35108ae162454186f110112c3e2c58b0e99eb0f941cb4cf386a2115c2c4837b0bba1bc4404883715061c0c2e046f190561ff42d386f108dd33c61a8837b19df177457c4ced88ae2122675c60909760f02674c6c31179339e1278cde99cb22ec12788b899c70ffc1f44ce18a46159a66fcbff0de5337647b815d113d216e42d889c99b7048c1914cd989ca137407c80dc99af0f041a0839c99ab008428f4cd3808e0372668c71919661c52667c8831212241422c8a8685cb0b9449784ed1299333618184e509ba03e4204851e82ff0d340bf4ccb831a0a2207dc13b027a03ec00a80b69353078c4d44cc982020c1a663c2b505c205340ce47c588ae2abc35d837f06fa1f140bf4cc1863e3302662c55519871a0c38a4cc18d0a1c5a65fc389092d32f633c80349977151c2a4867b006932e61e283c708060dba65ac731196a286265bc227039532d6254854309321c5424b8cb382462732658c321063e00d2657c015039532b6119803498d718d43368944866f1ad419b4ae18bba2b82634c5dd18d5027e150809e93df11644f7401d84aa00725b4c61316d12b862c48c68813f17ac04f49ef849227ba00ec70100392b662f08ae0904f092456c43358bbe209a002c33500092ea619c8ba896f310dc5bc4a9d8b222a724d3c677134d31fe33e85d6805707d40154beb84562faa4d0c42d18fd052e0a589a09447011c5114cab878a109c1e44ca994c200d2625c0471895329e47486bd11cd329602e804899470c2c5c84ca195f6137264fc3190511327604282af05191e8e00787a31571326e00480dc99331c943794c9785d2304264ac051052e098a295c52b147d324e17486f498d716246354c91829605ba647c1e50c552cfe3fe882b167d32360c482889917183c1e44b3f967e11ba52fc00b072d1e7e3398a5e834f0a043cf81a69693091c5a44c8995921c22643c4f30de53216047876497272f845c983c6990716242e14c81829205ba63fc341073131f622f8531150531ee3858111091d13f627e86f698f3133c37983cb0c6618a25efc3a906a9108e2118bde942729244378a1298ef28dc60f4c7587ca13724c4c5f3131131ce1e584dc98e3036c16f456b8c6a16a2220c56b088131be22b8ae098db036c2714c6b89e631a61a885a7136e21a43794c67817602e40218092931f0f1c5c983c88ecb0a34613828a8acb079431742f985ee0be401344678a4e1c9c383848d08420e02232c40d020a009a071c46508cd031640884cf11361c2c20e810d006e038c11087650ede263c3c887450aca0314128881298cb114c259857c934f17e421ec18f0b9d0d3e31f834e81d710fc2b38569087a03ac4d34c63922a31863918916981b007c422864297fb2ff427047af848e3032033c10100cd0cbe19787ae98bf14c43834c5d88020fa262dc4b9016531661fe83e698af03dc06e4c5583de08524d0c20303cd07e6293856682af0d4c1a6815682f316240ad81f9043205e20fcc9d1104e26820bcc179131e06940fc8742843305ec10c85c282b7056c4d0c1551341314e22b866380a2198a20bc41713b1167e340859e98a319f438b4c4f8e561c5a626c66b0c51312e08e808e93e317e451946638bd60d444f886629893117c291848c988f153c24c4c4581160a4260dc19d0466306a620c47b09c11ade22f8c408cc7057433186b713a5310e32d870886930d242c685aa8d4f1a9c0e64c418a62123a3adc75b002130fe298870a987b1cac38c4c3b88be148c2474c3988ae2b7e1bd8ade986f13cc5554c3587c619bc3144a1b8bfa286a619c0850956126a618c4370c5130be34185510e3d30b638f86930e3130ae04284ab144930a618c871e984f08c40ce4c25833a0a42611c4e70af9308627686f6983f116427684708bab063c2ea4c1d8bf2173a60dc22b0c5530660f18630982f08d419549ab83c626aa60ac5470a6b1ccc38a43778a6a0ddc2464c13860e0b6a401c05110062a223acc459151214c43ac409f80a2027a331c15d0bd6198a608c8190de90c460cd85d684ff0c4413f81130e1501c6188807104fd16963ee86bb0eaa1eec23982650b4a1b72607c5250e16134418480bd05b530362c48aae97470d445d14af38ee62bca545c72915150f4620e833186620f4256cc45915b11f5603b848e85e71d2c3ea82f29817154c26e4c0986f62a3a5a2c5e90db92b6602889ee8fdb0c3c5a247c381e203b45534753895e12622cfc1e30c550ea643186f30ffa204c2cf846e8473151c4de41a98b1205f45c887bf0f8620ac3a987ed0302169c0d483a90b8618cc11c843b15b1301e2c6858f0e79027e0ae809f04c9198e1a889d304ca1ad43314c058fba203c5474c0380a630061a9834d13412ffe3b88860933f115c403899f150d2ff621784e297f302c45fac11b02752fce01180210cad2b7e2488adf0b892fbe41a83a697c318241e44bd186fa0dfc4c84bbb88b213a45434bb381a6138a5d1c45700a2200c2394b9588a60f1a5c9c33d07392e0e229858696cb204c3df4b4b85c208141834b4385b608141704b3b8236) (q (ReplayFast.packedGroup 6 0x67c6eb803100660ca207ac0f501b937d608788fe9bc72ef44c08de3130537ae462872511a127b64c1897b13da25d26ebcdd70aa213741ea84311bd61b3c36087150e4217646f9c60d1bdd37c636b897e9bdf1b7c4894ded849229126f5c00b0b620daa6ebc5b11bad37a62c885c29bcf23cc22b88f09bc71ca44b24dc79b8e24c26ebc19f00620c0c003800b06de008c571c0dd09c5067e2d88ae30d82067a4ebcaff13ad35c64b4894112ce247c1bd8a9c93af16ac5b488cb02ba22c20cfcae30d8e275c21785d9033e14ec5998bbd0a420c243858875105a1b1c2ec83450aca2ccc5de8bfd8dae2c3e4bc896b161e25fa5decbbd1bae25fa5dec7230e4e258a4ebcae317fa0b4c363819f01a60b5c0058309068a176426e83d507c610941b58027077217dc3068de70afa1c846b8815102ce2bfc5de8de51736275c4b6897b1bc625d25dec981116e25bc5de88d09bcf1b1c1a286cf16660c246f38c6398c2318a6f3c6df1bcb25e44b5897312fe310c51e8b689bc716ac51e8c429bb32e5c36c47b795fe376436b87b712f114b64b4865b12cd067e5fe80d3006600c400585d90632154433c899b133a0f54216842506d60ee41dd85f70c1a125c57f819f0a5a370e399857c8a5b001c18c809300160dac16b8309068a04ec3678487117a053c38a8c5b02a21c846e18ddd105616ac4b588ad172e14b2571c00b15c63786304860106d92b8e2d88ae28dbf2e6c36f4ae380160d142ec836f06060db401284030bee18345714dd98e1221d441685ab1a8f1b5c4b54ae38aca00cc18484e309ba0b5c290853b0aa210dc6a3814f02ea1b245998dd912fe2b8c4b14b3392ca260459989829a8f0c240bb82450d5e1c846ed8ddd1a8e27b44b44d479a8e196c6efc6d712f1377636b89729bb71b5c4c04dd99baa1c8c6ebc72512c137563858875105a1b5c4bc8b6912d5374e1228dd18e761aba088c96d12ea22d447488cf048e04426e7c9831292149c4b14dc99b92250257fcaff12d216444b34dcd9296259461b893a9b97251c29389609b93149c4ad4dc789e6256a6e2c30309b9370e3df86d711ce22545a489469b831bcc4828dbf89e6242a6dec6c71b7716c41b74db988060da26dbc02707ba2dea6dac2f91a5136ce091811d05c136c6118832a9b5f047402380929b5b25d4276895087470dec22b83a30fde1f726d5c761106d197e0bd865f0b8536a6042849e9b4f2ff457d84e298c331844894da5955611bc22c893c9a17058c6854a6388a6298a6d1c2530ee11fce33e871e8be717cc2e740bf817e1fca6bfc38d1afd31160cc8291188a12545be4da1810a12ac24e8a190e2a0c844e64c4f8cf6313a6cfc4a3197d36760c682909b370c8401a4d998566366267ccd8d0aae33e26a9c6871aa536661908d9781020a3a60ec673183936461f2862893df014447689ef122934d61c9800c99f336342aa8034988b311469a8cf91b220032622c3211889365618a83170069364e67d85d69b230e4c2eb4d8f844e1aba4e1c437024e270a6c6c089093d33ee33a8cfa9b171ac4354820d048936263cc87629b0f0ab458b4d85855a332a6c1c863164d36062e78199195135fe2ff85d09afb109c1cb4cf98d0e33e26bdc26f016203f409d4d398a7e34e26bcc2410d5929762ed8a5c9aef115c5574d758cb6164456c4d73961a32f438b44d389da134a6b8c0271adf1a9434d82149adb138426e80d307ba009a6b5c2b7056a005a14fc883053e235259dc587167615f24f6c65b13da2a5a5d7c5cf175e174a0f0c1e1006935a62eb85cf0be20e5a6b3c6890e2d359635185809ac717c465442fd85fa0bec0134d618632327c38f82910566217a337c66f0ce200d26afc6290c5e08bc6aec66f0069356e6ad88ad0bc6259a6adc5db0bd222ba6acc96d0bd222d2179c1ff05e5355e6ab896d0d7a25aa6abc6c50d7e25fa6aac2d905b6077406980269aa70e2c2e84d518ce61e7c2e6838b0fa52ac61598ab09a9f143c28580269a9b0a2405382908ad7162c2b54d4b841e05ca6a4c2b30fc532ce2a88c878aa600d2570c63515c12d5638b8cad05211ef608283048eaf13cc5784517804e14441ec84dc88431c9464342f5851a174c65985ce850310c4130c4e513d2137410cc0f919a507de0938b5482230a540be85df0b1205742d58829106627543de87570f76320c2e2827d050208640d2826104ca108408881f701da1dac17a402d805a124228ac5150a2e009a6a3c70d156a320a6a2c50b09c5350e3178629045e079a6a0c22d03cd318e631897e9a7f05f42f285c49a7b10b41a083e69a77002c1f081e89a730f740138509019a138269bc5fd0b9d34d604482909a671a2438f4cd3823a334a698c5810d3e15fa697c5ef0b9d34b627686f29a57179c1a883a29a53034c16f4caf8c1a32ba693c127023e1382526c45714991e9e3d3875e9a4b261436d4d238cf21c52546ca8d0511348611f86ae9a3f2e5c36e4d1d8a82151401a4087810e003268dc03514f6003243cc12300911106319843b0d5107e62798527155a115c43a887310f21ffc4058863104a2aac553848d0de61bdc0fc835301da0dfc320844097272e4c68cc1c3002d345e354809d884a027203dc07b00191b9e37386e10af9345609281270515344e10082449a2317d46824d0f8dd2072a686c4ad1341) (ReplayFast.packedGroup 6 0x18341b546fb824e1bea5eccbd912813886710832b0246049c24e4e21862e388424b4e4b8a9a390c4e687149c932454723c9131c8b1ca44854e438a9a125a720c0f51c7f16c45364e3d824600d20cfc5b1033d1f4671b87d115a538ae00483e51c5538ee284802696f324d45bc893a9c5b24dc47e8979128e25cc466845715561644124884296f3310c499419f833e03d471684d51c52049c2408a6d00162de401a4e2d81ea12047164e39809200323e8c7d1059938de17488bc9b8b2e6c489419f81ea12040cf4d8f846a363a389c9150e4a242a37ecde31c251bee018811f15f613920cfc0f5068a0c0c1b48dd514da00240cf8dc509ca176437e8127065208d411386fb0d5d1bf6093851109ce1c4c2a68551006a32c43e9822d044e175c57f86fd0d9208540a886bd0f6e1b7449b896b128e38d622b8af49c6320c43aa8e2f8dae24dc55589469b8b03d4204837114da375418183090bb2371471781271c6200d43048bbc9c6318246e8c227046a00cc0938dd10aba15c43574dd1844e08d429c8dd09c5f03d4716c30314da0024715c19f09c93716004819f09ca049c38887130aa237120cfc0f9023e037207ac5b11c62349c7168e351c5637e407a819f1c5e0d640064e2f828e38ba71ace2d01ea067c63a89b9001938ce336862a9c6338b407a83031c5f18bc16b84e29c5b38ac69383291c5603d4693899d006938ae6fd80f49c5308d431440f58b6203d2707c9b91c5213726fcc035085e31b26bac49f092e12c45114cfd88ae35d255acab515392ff605982850175130e019832281eb03d4261819f1b4e036c71484dd05a61b1c06982d71a4e0c241a285d917fa33f41958227001a0d7401382151bf2182c7074df98bb2318c6fc85f91c1f1b3c0b84cfd8636383a5fec315063233f4360852106120d145fe4e29867e0032261c0f50d8e130a66eccdd117533fe4b5897912fe24944a389730c6a33fa713c96f1306252c4948b6f12ee388e1bd8af89c43152c01a4bfd9bc62ccc3858875105a2ff270fc38f001938161d78e1e898703d436084c29943196c48744c381ea349c2618329046a089c65080331c4214e411883451c4617641848c631bca1b3c702860d1c4b240c52c890e9c4717dc70f85d69c4315d435786c10e7532860198ca09c3f0cf41cb4e1d808e023a70dc6d7122538065b489789baf25ec32d89748987369c08f84c30aa21c4c388853d0aea37166c780348aeb0ed42018454898703d46d3819f09ba2bec1fe8431067e00cc1b5800d03de034401386cf0e2a1a9430681710602085207ac30301ea371470086e101ea0c0c6e284dd1c021c4439085210d9215d46eb819f0d261a9439b832b1c3600d4271854b05ae0b4c0698b31027622f426183570c1a009c0b8821489870da42ec84c31c3a2bfc70f86d71bba24dc4bc8925128e196c6374e1f930225dc52c89289c3b17642fc85d700360a1c05986df126e25ac49288b3128e22545f28c529c370c0c70b4e019c021bfa70cc8730e15385e2718e1581b600326e2c5751b8a0c0c6eb8dd50c12182c1b88035004a137421b86e11bef09143574dc59c2a0c0c6eb83090bb237145de80348aeb03d41818dd7033e0c2411a831b045a089c18a84e309ba036c16980d3001a15d436486ff0d7a1edc39085d9161f1b6448947b7930e244a2bacdd5068a15d41ab8027042a054430485f70f6d15d629085d90d5e1c84370873b0a7215d42bc8b0f1bee17e46fc4df78526006c6338ae312252c3e6fb86d9161d03d61818dd701ea0ca470ac3031bae383e4cd8034977b148429d8b33177a1c2c43988630dae24dc4b5897912fe1d5c4b040f581ea1af40178303033e138c07a84dd1c1e0c9442983b9044e08d40198dd506d201142ec86af0c1a1c8439b855d09360a14669802101ee05bc1378e13821e384636b88fc9c1f00bc3888c9b8dfe1b2458a80f719360dba07ac30309c6383c26e4045808a03d2707c02f10a60eec1dc8227046208d46ea83450d5e17dc30485d906121c443908de5064a1cec29c85790db20a4c1468047011e03d405d4e0d92de24ec494898312ee2dbc63489649c172dac4c14e058dbe3792429c36d06e200244294dd5876a100c1b84d258e421aba4e1c4030d5d137e011802506090da61d7833d06d9067e0cf8d27006a270c26f8dfb06d1137e2d98e0a86d30da436089c306d21b1c0cf8afb09ba349c01a831506360c2426f86cf0bb224541a28c631bca14846ea8d2511d52b8e6318e0289bf17dc4e1819f06d2349c01a8e0b00160dac01284de9387067c6938035045a1f4c4e185b3029d270e6fd8369005e08c411689c3029e001c6d380dd00421b3c70249c3805e002c003836b004603746d344df8bf21b3c0ba4369833e002c57189c30b66382c01a80d9024e137c57d83dd0c060da2705c2311c13077c0a74e07863637fe18e803493872b8c0cf800b068a0dbc181836d004a0ebc26e8127138600d45be8609024e00d418d81df0fa637fc364814f1c0b18340ba4e03853e1b62700c2d309c537fe2b283090bb237f66318df895c716c45714dfb846a08b43154ae380160dbc181802315c537e636b8de59bca26023dbcaff0a42176435787210f6e16ac414886f0e16245a3dbc7b712dd37de414886f0e161b644c04ae395c6375e093811f09bd2b8e0038ae2833f)))) (q (q (ReplayFast.packedGroup 6 0x2584721c65b03f21f62701c0351c122dfc11286ae86d300d40c98e0884db16c407a81b91bc217641a286c918da3a1c1b6800d0aca2bfc1dd836913363994721803503be0b647248d7b02a209b26bdcd470b561b5c718893712fe13cc4b0426d9c92351c17180351c12064c049826d04d235ec7018df11bbe219c5494e039c92380c4bc4e878d9216c46ea8dc31d0b17646318e1a9c13382401a4dc38a7a370a741c66d1b6d37862d8830290e300cc43841b983721b046f04e8183320a226f0cde1037139fe5c08da715f600c40224e7d8d820db220bc15d082d39ee72d89489c4f389c4ba4b4f8e622d3a0dcc5b1037139e637b8e779c6e23b273ac081006939ce29c84dc818301cc06040a1851202841484e719bba1b5c4bc8925126e251c32d859118dd328665089109cdf0a4c1374e6d808e0032735c8ff11ea13cc4784dcb9b9626025f4cbe9127539a60f0814e98630f8c6184e67920a24544858c37120d201e27084e30aa22bea10dc943100e22420e8c2d1059e086c0e84e658aa603d46164e63806a03446f24e6191ae2a0c4714e5f83260a4272ec24f155d396e49f84f31255396601a8e5796fa0032729ce031225394622b88068087010c0064e2789e6257270ec629045e18ba708c22b0bad37960eb80269abf1edc36c4d4d8276316a0ebc68503ae18aa6a2c0d70019349601a818d05120a441598e1c9a3f1c7c2bc84dc947b115c31d457988622bea286c60d147906e62bc850d03721b1c1818ce58c36357a5cbc2e905a1290e0f0862a8af335740dc85791c9a1834011802507fa39042718b6d000e350a2bcca43037217645cb83b50af2186c18186cf090e30943498ce50a7e1bf2672cc630bb239547094c258c360f740178c4d09c2049429f8049184a374a626c0cd01ae309401345798cde18a431583e307ba0c0c0f086cf090e0c0401a800d0446075c35780270e7603442708579020d2e0626e8b8109c52e5e0a38c4d0c21290e6ae8b970372290c1dc83b51c22183433685d91c9218a418186cf1bb2244a64dc90d1142214445e4c2597ae00325cbc0f50372290c1dc83b51c2226743368c2d0e2e154c432862b0606136c367848706022e5c6db81d700692e5e010810717d6353409e4a43837219b40a3862889bf2c0c67241ef851200340c98034837307bc28684df0d8e0c0c271812103721cdc64d41b983de143426f8a4307721b1c1b7830309c6008c2fb81b915fe18341d7852101ea17645cb8e53184a1b2468f88cd11fa22cc4738973128e24dc581829506161f12612ccd309352e5e28686c70606138c1b7802316da001c0908cd3093615740198c24970304840224a4383de28f6363836c89bf1374363830283df06e42ec81ef1a8a28f42fb860d18c60d145c0852109be25ac4bc897f12e62da432d8a4289bf137c36c86cf1735137e700853f0a762bec1b784e3004a008c5b68045000e05bc26f86d9052609bc5cd4b8198c62e0251ec1b903de351429c853b0a7e380407a83450bb20dac1b680230806394451e85f9172e318c6f24b979c4e00d432c82411a4a376a51ec5210bb2394c6318b9711fa25ac4bc897f11ce18d454d8a3d15f92e5e36c86cf172d394e4c088b711d60a7436e4e518a762bec29f8e510c22138c6698d9d006939462718cd3006a06641484d4583de06e407a85d91a8a0ee41d783b50c1a3944536836f0606138c011802519a6048424d855d006610dc6e94d459bc60d142ec814706d60db459980231a8a334c0908e530bf233fc2a580351b3a379636b8de499ff1b5c67f4e0b92de25f44c18e0b0ea22bc272ac3b9076a15f20f7ce551c0213742708e4115f60ff4212830307721834018803318ca15fc36780f30602009c06e800702e207bc6b74cdd91ee23ec66e858b0b5539567208ccd0c1a06e4729c5d91ca31b3c37e4e41828e0dac20484dc9bcb23f4473830b1bc938860ae88ce837303d40dc8c2d189e32ca286c50d14d906e60dc83b9076a37f4708c53d0e6615f4700c50314d937f62ec81ba9bbf20b46e8cb691bbd302e6278034962714f40ddce491c3506e607a8dfd068a17640a3836b06da18440118025080610246a284691336302c26e804501ba334c29e8007006a07b433d8241046e1abc0dc81bb031a1c8439586cf17ea02c47088b13105a1b5c7008bfa9627219c3db8b131ba22442589c8fd11ee2c4c47c4e1192da25d44bf829f162537f62ec85f70bf219cc0a3836b06da1c5c38f8023004a351423487210e561a942a9855101ba001c01a81ed046e06643678df11b8a37f43b68dd911fa2fec4598851119937f643389111c22374671b8a931219067e4868af1122103d62d880f50902067c07a84091b1f18241b84d5d881212041b7419f8b62067a5dec31b0aa200d20cfc19f090203d2289c8e10532231a0cfce41067e067c07a8bbd0a22144c642c1dd0c5d144e5de819f01ea144c283840906e218342fb83bb07723754720833d067e1bec72885d91aba3884195800b00120c5c09d86c900d22ff41638c849abb363c3908e1a977b03d420483710bee067c720833f067a37547288309068a17645de84e505ae26946fe4bbd833e390419f833d1baa394407a8127177a37ec6ae898c977b049c18485d9177a374401a4e5186360c7401a85511c9f19e421c4e4181ea12047204e4d8c0a) (q (ReplayFast.packedGroup 6 0x138c42987210bb21cac39b860d1c250cb61b582148363328438341a7828e0cf419f80f509c6186c0698ce5034e16c43638dd5042a1c8437f82fb004e0d5c1af843f036217e419641b1887e176457f81b10c2110fe4898411922e1c9c48541b18e42148429d8539006a09043578659036225cc492893718de251a0d8c1b106c324444818905120e33f4487435f8aa2302a1aec8c102ba2292196c7371aa908562ec8e1a836324a44bb894b17d22b620d3c36b028e0cfc27180d319ca069c2a6853d0c36154401a85b1067a03d41a285d90cf62fd40d885d702ee08ac0cc82151a8e0b6417189110dae25fc49b894712c22a4c11eca37186d08562fb85f900361764234835d05b20be4161848708fa02ec72b41b18b620d142ec8aff036235ec0a8821506ae37c46a386d712f225cc492893706c2258210ac02703aa08fc10a82f90da106c62d8867b068a17641ac835d0c22009c11e8d1f036107c61128214834f051c19f8ce50c36138c07a85d9034e1a4c352835f0bf207c416a873b0a7600d411b819916fe244a0f8c35f0bf217dc2f786a50d26034c19e800b01ea17640f882d90ae6009470881e883e3309400581710a420cb41a284cb004e07c410a81cf03aa00d4208853b0dae23344bf897912d6249445989610c6a162c2d78829106220b441e882508b6188421f87b486bf1a9434980d30a4203d41a285d906be0b8c16a85b11c2e2fec2b282f906ae0d7439d8e050a7200d448882370b6605dc73289ec8acb17641a282e30d4a1a4c07a8e170e761b7c2b2853b006a201e0c6823686bf03d42ec8ddb05b2073c1af8aff068a1764567897f12f225cc4b58b690c6a196c414883d0c3d16ce4b3891f128233f449845738d9e0dc2201c45715050d8631a8c68836307540d8821486bf17642d9835b06c20d7c7028027006a07546b741a7828e0cfc67284e301a6186c19e80f5100e17e40d3857305f20bdc2018d55933619dc35782250bad2dfe36c8ae391aa270e14e88a0933700d412289c28ae70b642b983fd84460ff22b9c00b133607a20d3c8070bf2051c19f84e30c3616c406980f516fe277c4038147067e186c2ec84e301a616c42fb85f901ea2dfc6aa80350cee0b5400d802706e2082c23486af046e15d42b98177033214e46d782c3090e02dc57181a711cd35564e1820b1aa92dfe00581711aaa266c11f83fd0429266e6de8034900f051c19f84e30c3633942d880d301ea266c4038357004e0be416c81d50402270c01a480781ea0d142ec86111abe201c01a499b828e0cfc271861b19ca16c406980f5068a17645bf83570c1a009c4cd800b02e236f401a81d5047e08526dec9c304020b625bfc147067e138c30d8ce50b620d142ec8d1f16fd357e70289c306ba090c0134b7f8b62184406980f516fe35560138c2586ba1b425bfc243138600d4590c1d505b1270e21484370d5d201e12083fd1a3e0b622b2cd5f1c2d0ff60ea822f1386009a1dac551006a0db63978b0c828f051c30086091cf90dae631853d1c91051e0dc814716420dac72683fd100d0dae59080f50372051c1b685650b620dac30883b516fd15962b284db1d0d2dfe40383fd05fa2dfc286800c96ff201c26d82e103ba078c3138027020200346128df89643051c0dc80f519ca0ff46aa480789c60b54317450d8aa6036c4d58df886db051c0dc8d6d03ba138406c84dd07c603d416c89b9041e00345c38b7f006909b6336871e828f06e413685b11c1e14343908807178a186c0a386ff05f61b1c1b68dd50c1a05d47018033086e37da0a3c50d028e318a403c50d0e42051c2d88e4109ba39541fe8dbd1bc514362d888070a1a2c8267fc187046d2c8613685d91bdd201e0dc8807178a186c1b581471c1e16c407a83450bb22c843068ddf05b2077c01a854b0a7633fc5994ddf8b620dac1a285d91a3f0b8c36b8e1697f725bc4be8e6513052c862d8826d0372201c5e284e301a6186c1b58e0f15fe03d41a285d90c222c8416c8b2b02da076470480270a9614ec1b18d7b1a8e38846ef86d710ce25e44b08757126d2c861a2899b85c6243436f89791cca25fa403c5b104da17646f98e408383062414481c1029d051e70785b1037203d440380d9028e347c59085510e422c3401a41478c1a051c4cd80350cf6077c0c38241046d2c860dc880701b2383c2d8836b04da03d42ec8d1f0aa2302c40380d305920d14659867b03be0b641718307004a08fc1b7823708d2064c0888b211cca37645fd4d1f81ea347a70bc97912fe39944b54e0f8372383c5e28e169c0b14842a5853b1ba739c4599436b8b6217dc1b686c70b6206e42fb8e41028e186c13685f918da3814006836b004a05d4744853b0cea00cc2018dd2964325e44658b2111c9395e72b86d711cd395e36b81a7928e2334459892517f62254123815d052a003c03981a69c0b17dc0a38c6d133619cc2a68e051cae32ca745c433086e175a744ce09032a00d20d8c1b1046d388671088b49d0f0794170426d8d9e09b271fc90d1bc318d4488426d9c7e09b41dc85b106d909b6361826c9bbb13cc49a426d8b620db42fb85b103721b2407a8de118da0d142ec8e87001a15941368de31bba137430d854b006a077c16c82e3121a244448a8e6596d21d445494ddd8d9231b400685651bc62ccc6a386d71bba24dc4bf894712f2) (ReplayFast.packedGroup 6 0x85421f80fd0a7e14ec29c8e850d9214846b281b9042a1764486890f006a081417d8360840b1b2445e87210bb2191c17e86710dfe37ec315820517d62a3452e40fd842a03f421f41c188ae236207ece850d9235940dc82150e422434487858901fa195430881c105aa1bfc17f80f715d10b5634e8d5f1441070636488bd1372340c510851709c21bfc00682d505a6070452eca5d11a919562ec82fb8c1a2e6c36e40fd8d9222f448789050e42176401086550dfe0bec27084dd11da334c12480fd1222196c6bd89031342127c483845717e22b026bdc453077a15f408a84bd027103f632a86ff05f600842708cd3040a31d407e8c350c560e6434a8671093e160c2be8035026a13125c7cb510ce22e3a5e4c82b0f662f244094d65842a318c283843e976b1cfc49042fd8c8e1cdc5da82fd0dfd339647a824911892ad648d852712390d3e36488c88663248c32d870706622ad210ec82b10c60d3c10e4bb3970e3394006864b16a20f946a78bb289f3140c29c84a11ac9087610e84f8976b11445da421d8c8208726b2ce731342125a6afc8230b0603cc2704d5595861d7a6a3cc35006a19c45214d4387ca211a43cc99b10f200d2690c0d309c9347e6da80269a07034c2704cfd806a03645a18bfa99cb2e1c6c8800c99bb036c4cd8a0d05c2153c0f180349923353c6b64c838c920f7422783630a16103a5d6c05d001913e627c8bac976b192407a8bb482f705ec3338c8293db27b446a4bb58c920f74282840e81fb191c283873708a61bfc1de857d01fa12f42708115027113f617884fc8407080c6484ac78d9225d2198c70710e61d844318875105a2b1c2b58b69152627141fa81fb01e2106c5da833099ab12f4639c11501e604e2629c50318c930c60ae856a93531d844318af113522712615c089070a0032612c451004d302e29f84e095cf01f400647f9893e0ecc24c47cf81f213921d2c74d0ff20e921f9c7cf10ea0b3438481cf15cd0e9e174824905990e961d283a707e6110a5fdcd4f09c12dfe1f48c6c966f034c1834b3386860032589ce490dad2c3e48c84f312392b662a88d2283731b140dc4abb85c208dc51bc0d900690ee606d83b9137127b66158882937f138426e80d307b2009a4d4c4e718e5266e06d89b916860b6c2728d4f104604141ff851e932b03644c6cb4315d20b6a1dec583077a1602465c995001923064118d6c90a737ec59b48238a0a38ea3d6cdfb0df91c764d0849e8dfb19c44d4423b8ed61eb411d469387be00d21ddc02519a90ee627283ff05f2083e16d82df045a07a20f8c20f060d06e663185d90c0a1b346f7416f89ca036c0ec81d5001a0e3c0a3c03501b2139207ac147090216c40a3840901ea17dc1b840f583721af40b780f5185a214c2d88147081205bc0dc850706e20ee441184e7068a176430686c9092e10fc71886df12e622cc4b58abb119906e6429814708120eec42985b1028e10241b7800906e20ee46ea830302de333427285091d0a06e406e81150e6616120dcc0f5028e102442985b102de33344118e850606139406c81f10e661c7401a419d837206722bacb73122d15c64538943128a236c0be8de88adf162452341f18cf21c6c351843882df051c204816f03e20eee3008d8e83e31b040b741b9845607c20b7c14702de141c2b7843f077615bc07a814709ae05bc28881b90f6a15c428388530a4210241a285d90b620dc42fb860d0dae260436486928ae30bec4df41b98ade051c0b785070a22214c1dd84d70812139c07a843f037115be0a3816f0a0e14442a885530e5615d401a867b1a4106e61a285d90b620dc42fb8b430dae1b24716416f828e1024429856f0a3e041408180210372002c26b80f50bb215c42a68de30b620dc4306816f05b61bf47378b0e9163196c5634571828e1024429856f077606e429084e70bb22c4c1a285d91bc637c42b883711a8e38c42fb8dd08ae3378c2ec835b0bde374a2b7c53d028e102428480270ade15c439383bb09ce0d142ec823f0d5e19642d88c630a7a14846f88e0b0e0e21cc431819e877706e40058009028e135420480f5068a17644c689a51862387432c87270f6a00d42a981250236214c4588d430042147c6a180210bb219ac36286c906e201a421f83b907761834059819d0522394a458c5530a42139c0ee85111bc62ccc38388750ffe38ba429c481028d06e60a380f5037210246dd81a789ae2d0c6a74147828e0cfc0d384dc87fb2bfc1fe47b58a96153c01a47278a7614fc01a4713924e24e445a896d12c6027c44b46e184560a222d9cddd12bd0ff641688390b4e35c21b5c92311622514465893518a6224a0d3c147067e0dac0d386090c0200242d983fc8d2706c40878875105a33721fec37100462db4271436b834e1af41b543b58e26245a1b5c1a70c0218242d98371004a051c19f861b076a138c069836b01ea1a4c2a580350dc21b0c1fe8d028d27182c2ae80330dc2266a2d9c6c1034d0dae0d386bd028e069c1b5833f0a7e182430086c110a6138a2b9c90d120a241c4878cf7120515964868905120e243c22dccf312050dae0a3853f0a7600d40d38739067e138c06983fd01ea180430486c106e200943618d02834f051c19f81a709b90d7e6b2857e865b0b1c14541a7828e0cfc00481a7065a138c30d8c570dfe1b1c2d886c90c36))) (q (q (ReplayFast.packedGroup 6 0x293c30588f712b61c9408781458d8601da07ec0770d820a0c07e80770c0218242ec814512ce25744bb8971126624844ba87250c6a0d4414dc757043b1d4457e414580ee0a0c07e860b076a05143618df4828b01dc30080fd0c120ed4706890515fe182c2ec821d121a240c0a289108353003c185829b035105161a886350cb62da46778829106226dc1b9837906ea275441e87ef10d2125c54b89c50c3e10842588145115623d41f6888c843b087427c89231252247448f8b0f077a2ad468344f995fe13e44b7894102fe372463744f986a213e4280894512be16cc2938aac8a0318d432d83fd1c46219c73d8c99127d13e66e6882f16d5087657f892f125623c448c89311276055429387d90e4a1fdc439821d0a010a0e03b86c1121e01dc30080fd0c12176426586f10ac22bfc48284f91292260c4bd892712da115c1bd8dd706a22be42e086370c7220dc3fe8283155513e6481890d120a2444483835116d220a44ea837b153a245a221c35113ad0fb65e784f907da1fd42214283850611ca378c4a9144a1a5624b89a1043118464a5865b128915c61248ce88ac726a4439450195fe291c41b8181105621dc3848b7906a22daa1dec9230cb624a20bfc52d12dd055649a865b127503f603b86c1077a01dc39787150ff2182c30086090bb234a432c80fd1cf605fa07ec15515fe03f435c820511f623c447f88ef11ee39ac31a8848877b01dc36080770e5e1c543fc87191a52180432c872f15fe182c30485d91ae6139c0bf815501fa23b4102c905049e23a447088d7170a0d44711415595fe23e44b8815512e905fe32c891b129224ac4a0857118d60d4459f883681fb03f422b890481fb1da40c08a47120501de03b82150e422ec407e407780ee03f4102860302fd081603b82050d8a1842102c07701fa18140bfc20512d605fc616427b937a00d2102c0fd042a09ec03b85d90d921edc36e407781fa085403b827b040a176446a89c30db909ee3908d28840b081407e82150e4239242818d270e2a19ec34a8da2840b01dc3028aff0c1a03f410a87210ff217641de820511e623e447f8de7150a23bc47b882906f634a44ea8a490ee2234c51a827b15b50ef63028aff0c1a1c843fc85d9126a25c44bd8945124625a422b837b06a234a437888e5101220dc56d8a3504ee1b72102c60515fe183407e82150e421fe42ec84cb040a25b44a489751a5224e44748dbd124e0d4422b824f10521fec1d185ab08de11cc31d8a9103fa158c141c0ef0a01081607e82150e4234a4102415592ce24cc4a1892102aa238a102c2150c0a2bfc30680fd0e421fe42ec890d120e2354481890502ab18d41a8824f147901de10a872112f2081403b86cb0c220ef47244077840a22cc07e82150e421fe44a389730b2225fc47e85d9126e115c6ef896b00ee196433c8db511ce093c3a740778c6a1644546871b11ce0c24127817d109e1da43df8837136e0a0c32f8a3513a201dc03a815517a1377e07e82150e421fe44a3897311fa180c492837b15b236d4473824f17e234fa102c0fd042a1c843fc894712e616444bf88fd0bb21834302892512d618d46ef8937040a39226efc37b08ae0d44677863b0cb2093c54688e68433137410c84e49573241445e8ab91105377621883e880b7016c00644c38062130a6edc31f0e3d276e4ed80c69173236445c8a8710fd375621a84311665374e41184dc9a73208c69c84dc954304dc2bf4281886a0a02521c047154213941ff84e0908f290c731800c89670f8c42343bd8a0627dc72a83bd022a12ca6e8c119024602e24d7c3dd135d36f647f8939129223a422b824f0ee112ce28189f7096601142444dbb9272252454488ce9b6b36d46cd8c2c9b6b0c7c6164dab863a266c0064da389c2160c6c8c115006935ce34a867b0b0604641914bb387fe1392554ccb30636313a4d5c4d716851f3e38c831b063a0fd23b0c7ad16a2034c4d5450d996619ec18d8bb3034e1432078c82b10c61d84078451787c618843e7899c85ef0f8c28b41d985ee0762346c6471bf505fe07e872b14ba239c18487f90d8e17643f8868d09ce1b243db89730b12251c49b845711fa093c409883710121efc71689e302fd1fc63958bb08c432d4461a4205955208122b5c67b0e2d0fd656c803487a3093c40942a38546214219ac3191ae507ee31c833481e32bc45b48a930c6a15ac1fa82e301e207ec16c875f039e1fc430f83d10c41363e6c7891e8b6716cc4bd4d8f92ce24c420189409af724cc495856f1231349e01880330cf20c8c38d468d95b21c54616868d0cf61bfc3648b1509ba349c34983e88ff3153440d8ad9185a19ec3fc80349a532b646944a8591ee23ec47788f10c6a2a126b2c67b1abf0c7c38b4d298e2a30b433d8d9a8ff31534091811f0ff21392681c19f1b8e16cc482875712151fe63fc871c978338dc37a4bb18cda1c5255bc9d911792a3638b8a5d95b232c240dc54d0e291a7603f800c8cab115c30ecbab1761018e25e82b900c604dc41f4517908e3242280c01f1036140227ccbc11b461cf207ec0fd122d07660ec81671add03f607e891286c3091c2c4815d052a2adc5e4883685ff34a406982fd845a0b6a17dc2490ee10b563fd8a88840b2494281896b12e6162426e84f90796251c30e8dab158106e60258aa681fb03f43638e8481fb) (ReplayFast.packedGroup 6 0x155c45d48c58cfa1cc438a853d0a8e1c5c09388bb8fa6175c01a822d0c6237ec2008d3c82f3177c0bc487981b621e23e8c2490fa11e8e15087a291570dfc4f0489f8d12311228bc5510a2d05ee2ef817a913b120c73f465f8b22197a446c4e919c109862a68260910317dc6a848778492325a41ec021171d200e1248b968ff338ac63a47f7824e2ef23fac5431b411fbe2298cea8f9709543db47a9806634ea19fc33f18b1119610984648ea309242798bff15a51d3e2938b228e2700dc0e846f18e3e0a2c33d86791ce91a5657f88128d171264686849e8437086c4714667895a126461584968c0318044ae46558d662d6c22a41a98d7a1afc0d443f38e2a1c6456c867b07e518de25f8636857b12fc15e86ec8c6f0afc37645a789861c7a094c0ff0251081639c8453040a1bb2280c4570b12195215dc73909761bb415d8500835306a449643a386e610ec1e041ef9286232445788910e0a24820d4c66703de1ce403b81a9095212643788453040b0aec2c2857d01fe045c09c41a983de199c482807703520ac415a82b7040a23dc6f388bb113e220433188ef0976169c2804205921a199c0d482b1056e07bc482829300ee081467485a70a0218da102c667035207bc25d82b1056e24141498637117906a6476890f121a07bc3338205120e1624482873900ee115c0d482bd09be204c41b82bb0746240a15dc73908a6298c2be80af17c20f1c19e8e0083531624149873900ee0aec28081a90d29140639c84530b0a15f407f8823027200c40178b930d661ac4325868a85771ce45a789c10cf61b0c67483231c6e137c08c85810b0a139c22988030d2908160f78667120a01dc4838739097612fc34a8589052608140d4c50116e61c4c26f824f0576235c44e8a67035108161498739169e293c4e083090cb21c4c26f82bb14ce0812389c4570b12204c3df8837136a0e8c46b46678cce23b2382c4570cc70a8433146e58d86137a34ac87f049e1a52333c66703dd14065f4892912962264475837b0a01199e03b87390dda12a425d8ce9121a243c1248589120a241c33389028d2b162444288890ccf115c32acbf1074518de1248e37120e220c5d189028b4f1ce452e8b4e88bb0a5c44143f3895a00d408f81230e3a13920f7c1ef138219ec32c8a4f15fe1cbc56c87190d8624b401a811f02460c8427284e109be0f2c27383ff1bba0d044f483f311da24344888e3715290fce43388690ee621041f98457128227144a243f39262271449a41f9930625246e7865483df243c485891503f207bc22e83f3120a13cc31b43f385620af41f984e1095a288c24c41f983de243c48583b50b4e0de415a81f88b4f0ac40fc446d89e624120f7c90b121e245423686c3076a117403b890509e6169c24c849719d2138426e8cd3068210b401180e103de0fa22d3c4f3095a12c44868713117911b648789150d860ed448284f30d2911064818ae112210e8e22b85890ed226dc1a885dd0ade0e8c2d3865908811176487890b0e0a1c8427380770e9e1b0c37186e519d20dd424b8499197e0e1410c83ff07d2147c07081ef91da043c4868905122e16240f7891516e616241248613099639e43e8886710c2073c3b9886f0f9611743f68999148a031c32c86670f2218ac3d4863303e611b20f7c4990112022c00681ef06521f4c6a38241038a18cc0a8891508db092473c8e3719be219c416876d0b5a11b4133474f8e0a1c8427389050d861a5634a88ec83f323b448281f9122d1a564868589117a092434a47058d861c1448780770dda139c4858637899623b44828293076a043c15a890d0b1218dc48b4705921e33a436184e70e0a12b4258890d0e270ed448289151cf2219c3ff87099206220c02884768e0b33a436184e711da0ed41248905121a162434ac9151cf2219c3b9863988ae241a31bc3b5122a2dcc26f8e791c6e219c430876d0ee621bc3e5845d18861fb438482cd059e22f455b866703e62f4c4ed41f9876a245448688d5120e07e452a461f8b120d4427c460192b624bc4b288c51156257c46f85df06c117962f288ac813f00246ee84e480ef01dc35e809e89f3210c237445b91a224a445b8be9160d10865f88a4687e7138426e89a11ae90a0e6dd8896828b2fbc2e040fd849e235204fc90f00ee1b0403b860101fa293c141896f0b12240430489290c1622dc2ec893b013e1bc45f486c309f2234204fc0770c0203f4527828312de1824494893b06a216244c189010c1622dc2ec896509e60514468824905d2057404f8ab31c6a226414a894b17ee23aa141c0770d8201dc300828312da1624304892711fe182c2ec8939084224e403b860112da182449388ff0c1617640a288cf07e6092422b8713129212c41ba44218de2252422b86c307e7233c710824908410a0e03b86c100ee180430482830de20fcc486890508b6241a1f9c0770c02243403b860901fa0a0c378814511da18244818905120e38dc2ec845706f60d442c48ce904922eac6bb863b0ee620dc319856f0e0a0fca280c24f180906a61a888830352235227cc24902ba10863b8882913a50fb60a4800c850701dc07e8a4f0c161824141858907da1c94455891d125e23d4679893f0d860dd46f58ce509620ba455982a111190fb603b80fd149e182c3618379821e23b21bac69509310a0e03b860101fa)) (q (ReplayFast.packedGroup 6 0x3944441452d94d2179448f41ef8a5a196c0f7436b86d625a25b0c949127225d44c189271bae31ba2f2c5e512cd2d663858a510de92d3e481890503622c8443a4b3f98960b821b0c90f114222f4488836111a9116e22d893a964b244437c863512192c864168839088635c222dc45b12dd27464e884bf0af91c164a4893912da249c46788b50e0a225a583c905121e241c4818cf1121915962b28c8895f30914100820b05b100b646a890708ae00b448789030a02243254bc21102e526fe41189be94cf2a1459041f1805e00cc1178cad05c20b640e380d303e129561038a8505bd00b6123887d117e2324463807306f60d442ee802c93b7089c35849d18b0631cc27041c18382236a345c24719290fce1f980d913363a1c00643f3805e00c44e8434b81b20c5c5a1882318150406080834b0a9a06a435e86c307fe1cbc1f98e4b0e310ffe01883fe8ccf01441334441846618c21b4c0f1106d0d2e1b481a90a421b0c35e834b0881180668189148a972dc448b434b8d7a0ed4361836906960de2236c085056e11b21a5c6bd076a1afc08083690352153c2a58521056a00d40c682890cce0c2401a83b5122e24541a58dfa8b9309040c681ca88db299c3f14441876a245c48a890b16e221cc431846d1cf10da6080868b0d7a33a436186bf076a0da42208521122e172448a8a970c0117262a7854b0a422c94482890f122a242c2798a5511aa2284486800d048e057414a85890bbe158c5e4887288830da435e83b50d7e1b0c0808441095a1a2c4ed8497122a18041b98917120a2c1c4338839121e2354450891102fa17221b4c6bd076a1afc3618441020212b43458b3f06d21484333caf9122d0da635f86c30d7a12b43338cbf07fe36541b48b2f1a0205d259fca950f6a276a17ec2fd05bd2c961f287b50ce2306252accdd006a0c240f1870b14aa31c254ac3150df929ce35986a904520912088c93912da249c1a881108d17245c35f8101088229cc35e868b076a2a542908af992162a5c48a4a958d7a12b43618a95197e125c24c82bf07fe0e1403f8035001a09040c38cae952f241427988b1921e2434458891094e7040422084ad0d861af41da89db0a42152c2a78915006a1bf43d683090695276e4ed8cbf152d1a2e25682b515f21a2c55a8cbf14e5110636184408b671bdc37a85b30c6a371a591cd7509c921e612081ca88831afc35e83b510f2241448789150882242a583c9110eae243243cc6bd02022c1c2a5854f120a243c48a887912150d2e319834a90f3240c486887900692c1e4ed8b0696231c244864b0f82e60682345caf9056a27ec24f868b0516062427283170fa6036c70f4b0793ae2a5e1ff80348faf25b4493897b0bba274c3eb8a9695f30ad455a87b48883243427984409567125c24c89a115652b862728ce309c12a5624c8cbf14862a5255bc2b516492ad618a8cca9567288c2724a9d892e268426e4a95893232fc1ff808c951b0b64542c213060d299e3e9828c9033206437b4a5d90862a1a101cb6104050406361810094b70c646464a4b88ae292a52ac2e31591083e17c802701a6083a516cad91c0e28b401a4a47968607a2522c553063a1c6251ec2470ee5040635f8100945b154c38c49e1863a0364743802f0aa636ac4e8c3e5028d1f660fb8b4319920122310c28b198e0a422b1c70b0e0e0c2432c8b868203241c35e89d10ac6040448b842f0a420ed436988f10fb2188461a80d30c66138c5af82db061224541a5c34b1b811f6648a83b5121e24343ec89048ac7241c35e89d102021b4c47889d7122e245448786bd076a27842b149d787c634843104871927625945f4898311d62dbc279824719bd04064e886bd0da623c4516855d10e207dc0908125024e2d7c1708b4309c60c1c01181010092275a516c6bd13a21b4c47883ff122e00d44ed8915120e0ed42b1890f076a278648687d99216390c4884563926624bc4988155126a158c3ec49db8f5a192c5a88d6d16be0bfa43ccc690c661eb21ffc02f01b2138427283ff16be0eec28f82df020621e44ebc9d707d2002c0f449d787ca079400649d18da623c44d4c36d0e5e2b64643872f06da25766ff871891e323c448941a1839a072411281a091e323c4674495b906e34fa48ec31f0ad523c631c89128d1b1a346274639923a243c47686bd0c71207625d8b828c7323c431c853b0a7e1484482890712b61ee44ae8915097e1c8412482e911a600d44818609128a2cd4376863311420a4c40e495d922a1c8422b824905d2234c3b887b11206220c25d805104c60a4c5f6495b88ae092412a89150fba1dc4407886108062f0401a86331206251639c860908a6296a47cc24111f118e631c891d923a243a19bc6b504aa13cc73c879710ce1ffc40583370919247635f88fa92031ac458886aa91f7162448646398c72243a2b5c72f0ad523de3228dfa8c7323c449688ed0dde23dc1da8639120923de12a82490a421cbc482890708ae1dc440987fb1012100c47b8883120618242608b350dda0a4c35f84570ee21ec464d48f79b7e2a2231cc63911ed23e630586aa91ef1d4448548f588c20df455744f5897a114c5ac405380a613d423848f18352244a062c459018923be00a8d4c8fa309543e848d38bba33da44fc31f113d15be2ee856e89a7116426948bb8cfa206c6288a2d0e2a) (ReplayFast.packedGroup 6 0xef41a5800b14f600d429f80d9024e07dc74386c316be0cc454f434b805a05542fa83bd0d7a1b0c1b5866b040a36dc069834b0a7e0dc21a5c1ef069600d21b5c02d02aa0e6c017836a873717d436183bd0d7a07bc1cd800d006a070c3d2439b8bea0ef40f78009006a0e6c33b81c3062a1ce435f8a8d0d550ef621984370b990e6e2ae8d3502210dc60938371001a0f9430d8b5f05b50dc609281270fb10dae06c812706d3291c170434b8d02078c31887a507ca003218ac229044a173a0e1c22b045e173a0aac155005a070c2fa87390cea112c08086b10d5208346e9416782ce347a0eac39516c5070e0aa802d0bea0c540e1800b14f600d406c8ae0838705540168315032e00344df834b03aa051c57d83410fde070a0eac5f5005e07540f782d883870d2c01685f502aa0c540cb81c309ce07c42e681110ba619dc06c86bf05b633a418b819b16d6241c482890d1222235422b87090b160d861238842869700b42fa8155062a065c0e184e7001a26fc35e873905c6082c23286ab0d6619dc2298035028e1afc06c834119d226342e9831703362dac48a8b2510ce1ffc5888904862b19ac460820583ba192c31541f19a6a2d8a0cbc0db040a26e20aac02d0bea055418a8a7b03e200c4078819706550cc601189de862b00b42fa81f10cea04042e684e5072238520f8c6bd02aa00b42fa81f085ff23444be896f0b1621c215dc431085a2a92102cbb315ad07c60f786c307fd07be08887d3139a173a0aac02d0bea07bc52b815483df1af44cd802d0bea055401880330cea03c465485cd072200340c5814d16560b8406985f515f2146c3618a8482ab00b42fa815514f606a64ca803482ab1af44cd802d0bea055400681c303520d040a384e50cee034c2e7851f044a103420286ac8387137427080d902220d040064155933605545a8800d01a627e20d4c6bd077600b42fa85d30b9a19dc65681e901b21b0c5af82dc82ff0e444c9416f820213720aac3f30b3e00d20a2c931128225bc6e487868223174c65685cc820310c421685cc81e3173c21a85d2805b0404016853d135206a2016c1010da633a401686390a7206a2016c101005a14e425484990d7e03c4304820481e300b4080853916c612a435f86c3153a2684284882309ca05bc06c80f115662dac59b836081e30404016853916c6268427280d909522a74411816f0a12139c1b986bf0d861af45fb81390e722cdc2c28aff0876112c01a834b062a14b416c82e301e224142968aff164a219c41688390222110c49083bd0b81044657f896702fe1702078c92712ea260c6eb88b5112e003c0a2402d8d7e1b0c35e81010e720aec29d853f01e200b425d860908a61bb44c789db02220b04057881d1356208a088c60913b629a40e1402d81e2040415d852105921afc36186bd005a1c9c2968111122e15cc5a786fd0f5a0c243198b5116b20b8c17f402d81e2040415d853f0a761ce435f86c30d7a182c5b58019006a0904016815513b636c460b8451038e23e4108865682ab090430586bf0d861af40f8840717e623e2016c6fd13b610ec016890481e3040415d853b0e7203c425d860908a61bb46b5898e81e3040415d853b0a7e0d2c29086bf0d7a132c393852d152a0c5457f8b6102aa25dc49d894b125225bc4be840311a603c440441558d7a1afc2968aff16c21b0c2b981ef12661e6c49a815506d235ea0f7c52d06e20cc459088750e0e0e6c14982b703de0daa1cdc28b051201b40bb85c286630cc4490437195fe250448f896702fe31ba1a5cab500690aee35f86c30202159415d834b06e20d862968917121a0d8448243718696040435f82bb0d7a159439c86c319d21b4c3058b6b00320dc422d85010a12208c4868243073619643558211150a081c0e382df01b236c2280cb6b0c161ce427080d918e60cac6d885810482343a22dcb6b0c161ce435f86c30d7a263406c80d318e6101c01a844b13a2161441186e9048607341088b5a880f09040f886ab080e299c32b43719aae329c493894912ea24e412385008697040435f82bb0aca2bfc39c86c313f614b41a5844b06e2184427385a308b5184622580330e72137437384311b15168e4868ca107350ef61de89208737378458343718d7e1b0c35e86d30e0a0dc425f8c2286e3355c4938949127238841a88e348577182415d434b8d7a1afc080834b006a0c544cd898d0e720e6c2d189d718e6312c37485850b020a4422884d903260dc459945a393f61afc296856502020d2c01a831515fe0adc2d18765051201b40bb861112ee252c5f48adf1251184635f86bd0d861b4c3eb8903120a170e2968aff14ca110c41489d5121e28d42e1837b0c2129964a08c3912cd1f5e57f8d5712ea24e471087d693f704041a587390d7e182c55a8b6b057600d42258a6501b631cc625858313f61414411818906e2090c6ea86b094cb13842728823048629924ebc98d18960a2a2b2c6bf0d7a04044eb88c103ba192c64289a50f5a0c0c1ce87ef0ac92dae39c860b0c6d15964eb803501b20fcc69c84e10612077432584e7122a0b7c315891705c619642b24ab5856a2ad25b4c42d07812cde3378b510c592aee55d82d905c2082c59b41c38c12070c01a86b10d6608bc546cbf31519276e60b89db065529a630481c3006a19c4358465b840e31c22f2c90711aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c0ce832d10be11fa0cec19d040d0cb615980150b91067625c8bf510ba1214050c8ef058602d2033c6c102de065410a80670142100c48940a18d8e0c0433d854d02de1b0418f87170142217c0b8c47f0659028625c8489170201940508765032600340c683c102e20f6434f819d004d100e36082150a9a05bc2018206900f071459782368fef09040108bf30d5a0efc58781870395100e25c848917021d9440341958f3e17dc0ca840280cf1b04489816f00ce12242a684b910be0c6c3fb82e104560a4410347f78a9a05bc03384890972217c18d85530aa21b043fb8d2506591fde0b78067091212e410340678fee15b403382fc8fef0c6c36380650fee2d2c17e47f782de136c35187f6900f0f1400a86de8fef1b04489854d0636154c2a881bb1a4a1b7e6ad86de8d471a8c3cf819500191f6612088068faf00544c746a58aa615443528034875f154c2a8867d1cb232cc00683af14f11eb601883e319b11a96342884c88ff0c7c6ce43b388fe1a9402480910c3206641d9479b885a0d0457040cd91961e6c01380cd00691e6e1ec800c8ecb0d045ba46e792f6162c4b646a5801a39640ca83b38766173a351c3870685103e00b83c28623017425c848882df1b04489840f062205bc3908bb08d2731d426e84e107ba03345a88c4c8d0319b41028c908cb7164c47a462d844618aa2e5c6cd0a15140e31682010d5912de157828a8623103c2e5850309ba27dc1888721096d172e36083110d8e392225bc4b708a2112c1f487150cf61a4c08f8718896f1ccc4fb85031b86160c25b8c728ae71b04489420b863215ca0b4c24302d207320cbc5e11205027e06d8197013e139421286ad0402082c638457398522d0c33d8679146d142e2ed85e1123d110e38f831f0375105e33d831b0e3d103e363853d0d823924188c6c1122605be365816f05ef243454c8bb48423090c0e682110d590a7601a81df1c0e0b620ddc9870db505be365816f037622ec28b87330a9a1fc414e87210cfa1b0417b84e70a1e353c2858b5108aa18ac10086ad0d9e17642fc8dc50dae25ac4bf88b311fa105c46642f78a2e1fcc3fc867d09ba138418883dd023e1a6c423429d8cfa15341ff82f7137600d20ddc16f0a9a19cc58f81bb005e131c2fc829c837705bc2078673088606ec252c54d00660e542d38d8d057506ee58f87d30a9a06ec2eb444382de19cc40d8721163e153436083110bf2110a207c16f0ce615341ff8681137600d41ca849f092e12945118c4083b7035c57041bb87261acc23d849882df06ec0b785030a7a27dc4ce8c750fe6047c1cb87d318fd05be0dd867d02de103c3f987150ff2145c1cb8c7f0b9a1f4c11885f90d36047c190862b17f6076c0cd440f837619f40b786c10aa2154c659884d134e103c288c67d0a220f941cb8c7f0fa608ac628869b0c5514462658865045a3142103c29f0db506ee33986c103761c54390820708871b3c5d2443d8e3e169c0f742078376081c263816f087a110a263c0310ced10f638f843d063e064401a842d0ba1110e0dd871f040e05bc272811f146610f60e18322872319cc38f431189ba0404270811f03dd081e2ec81bb0ce617e438a8721040d0a76018811f06422b84272800b06820c42103c6c10d9e37ba0ddc6cb0d8e19cc360853d0aa615441c880350386392421e8d4f0a1608fc22a81bb12021ab43888207046e066414e892512d617ac459429d8e0a1b6c456829d11c110f62a985510ce60e4401a86c10a7a070c0b7840f8ae6006c00485110b9a173c5c084e3067a066424480dd1b5e1b3c16184c701e602c21f6c863033e24521c8c6c10a7a1b1c6fe421381ea369c5f980dc83871a2421e416f82de19f43b08cb305ee37fc3f9416f8ce6070c1ff816f185a0c7438a86c115ca084c27387210bde1a042fc85d90d9e1b7c32d417f82fe00d2109c4dd09c226e406982d305ae1a4c01a842d07aa364c01383ed1add070e2a88553038600d40d3c31b034d070e2a985510886070c01a86c7001a036c63682fd07d21b3c19841c382de19cc3fb8cb314161a9434d86a30386136c1a08e1105c1070e07a834309c6103c2e580d316ae009a0b7c6c103860ffc340867315ca1c5438f8721063a00d41c8816f0d9600d42738d4f0426173c36788bd03161f2c36d865b924a25e44b5897f11661c242c58af10bd61b9c4334213801a036c2728425085a17440cd82430d5a084c32d468187fe30a418c868719f9070e2a885530a7a19cc34080350e561c4436781c3062a0b8416c80d3150a0cc4393c4550d591c264bc896b0c6a25fa382c5e70bd2228a37ec18f0be51b9e41685a91bb2057446646b384320fa4570802319a515ce2a885530ae51a0658580348cef1c7c08f8ae109ca0d042e645a78d0e169a31cc67313810aee66c86930576003230dcc4b052118462a885530e22332c01a45e589860c8c3e98cb68b87154451545a3877a0404272459f8d0210f22b9c397022115960c882b50a370bd458b451182020d0408845018bca2412265c6810c61116e0aa845b0aa60c744ca4371863a0dc222dc1550e5e0db41fa4443801600d41cb868916f9101e18d8d6688071a2400683870b990ffe18d8d3287231a1c1c885cc87e70cc45af8b7e873714445af4371805e0da21b5ca7b00690d2e564870682ab055401685f50d7a) (q (ReplayFast.packedGroup 6 0x148404886c900c2241433d80a1120e1e1c40480a790c61802052c67b0636036c3d282db04460be422786ad08ca1004636406181221b240218061014a25ac45685ed123d029648280a5124a22cc2f58961124a25fc3848351053625e2052c7050dad02861b98b76813f0024021831b01b6313c1f982fc81232e94030c5f9038501760c78d36808f17fc2ea404382de010c29e873318a5010e02186c70d823922021c6cf0122353c021866d0a1e2d445eb8d4300c2011c360816f0d02027c00689130e3e04641908cdb040e12e402e819c813f010c360816f042a0184048866d1a9e143c5a8803508920f8c28140918086267403080470cda0196349803480c31b3c2b98047008619b42214049805e00cc0f787f2808f1b3c0218cb3008e353c26a883c808f1b0402180471982064a023c6c7008e0c040b7806506b2154c2a88043190619b42438091009204f40308107001a136c0f0863080931b04489804302de320c04880210cda019c03284870e221b1c023830106ce1b0410a809f000e0344030804902e6029405381cd1739027e0b7835906ce154c2a8866d075e00340f08cff01ea08da032c0430d4a32cc0b7804319060194048cb511bc901962a9804300ca04f40b786c7008e0c0436086cb00c206540f6406181a20182032c16f097212240328b5103ae3a0a033c6a10c59011e28680438d821b1c72486cf02de011c1ac836700861b0404f889d014219cc2bc867b0cf2139410c8d91006a0f6403386fb001a03cc0488189052103ce00a8c5a814305bc02383670d82010c10a80a10122376c38f86fb01e50286023814708f2143c04f889d02de0d641b380430d82085438f86fb0276028418f8bfd006a0ec41db801508720f6426c8d5305760a1c65240a189861acc0504147808e05bc1b386c10086085426e8afb028e244c53080d6828f05bc021804709ba2bec2248033006210b41b386c1042a12e41e3801519520f6204fc0470086027c2bc867b0cf2051a04fc16f008e0d8c3608043042a30a4105850f1a9e120c0d3817118521b1c0b78213063600d46cf8daf0126295404f42139852266c58f80928417010c614816f008e0d9c360821509ba2bec21681010892084c25c83c7002a08dc48940478d96011a033c1db0069011e03380430d82011c38f867303db035c489404780ce024402386c102de085419080f3806a244c5ce80cd01af243c0f68a99118d03360c88d5281231b0410940678d9605bc25c804700861b0410a80671772024401a83210e3e1c6433986970fae0f62048c44907920f0400a838b07b1019e0b784b900ce011c02186c1042a0334339867907b200d4048801507921a5c38c8cd10232121462d40cd82de03cc02380430d82085406684c707b2024406b811f03a71e6c27240d780861c7a066c3230e3d019e07986c70602011c02186c102de085426e84e100ce15b424484a31896074c1058679006a035c08f871905220a2c3478699058e06240d68c550199082e0e9804309c205bc360821501e6137403386cb0e3e0c8445e8881121e244c0f6ca990832223a0e9c16f00861384360821501e613741098067897212240338065008a334c08f84990e321c7c34b867319ad03ce360804303a6353c10580f30425074e023804309ba138406c81d3086200d20e9c6c1008603cc614821281e7010c0b786c1042a011c25c80f31a9e082c0c941a7863a1c7a0c9c1bb122503ce26e84e101b200d4033c44916d1011e360804302de00cc017867b008e143c0338ddb01e600245218ae1008a05c610980a1827612e405040f38d961b040b782150cf6011c017804300ce336428780dd0f3617346ed83d90426024625c89e480cf010c20b4047808619ec01780330d8205bc10a86c709ba1384365871f044e0c7c18d8881008a122425c82c507b21fdc2f280dd077e002462e86ac80871b3c02384810085011e2a8855300ce00d40b780431b4e03440798047178a2e04360867b17ea11f40488171042502461b38c5b016a23bc1d8829305861864489807d9ab61b62021c6cb0d9e15442a98067006a010c6a7823f0012069c26b84e70d821b1c33d854d0a4205bc23d8485009201f4048831f032608545ba83c50782005c21d818d100e0a4c36d8961119a23f43cb897e832706643cf407d80ce010c26b8485009201b423d85510aa600d400486c709ce1b0433d854d0a4205bc03e8193042a2dd41e2801507b1064e5bb89a706e60fb440484931732251a021c55100ce154c01a80f302de0c4433d8009000e15343608193063e05c4625804309c612241f483b3004a113c10a8b7503da0f0c3ec801682e30c7c0b841938d82244c033816f0622081a079c0090d8e036c636831b05b60cc41f440678d9e32cc0b7806706b21b042a6867b001a03cc2878d4f090608fc0e980f5032508de6ad8dd883272fd414e821281eb0c7c0c9823681e7019c0b78359001a1b042a680f310be03d4109c207122503d618f8e5e81e7019c6d3816f06b2003433d83670d821b1c2a9854d01ea22741098b6d14f203cc14e832d07b31b7c489429d897221740cec0b518b6005416140f582de12e433d85530aa2153436386c106360a7406981df150a0c1c5fa8abb01ea08fc0c981870d5a0b0c1db8c6680cf32cc365816f00ce135436082150a9a143c2a989130d46) (ReplayFast.packedGroup 6 0x2b646b2803481a3154c58240618d7a010c03086c901a22b9447889870d8a051e48789fd12190346364804300c214842a88553006a034462788f106121b144c3890709be2bfc482890f0f8a2352068c0490aa2154c01a867b0a42137c02187211ace08c46978905120e244c488890d08ae261c09e86dd06e617642e8406180921c8455487ce8093010c024806101a227d401640dd86820e5a06dc5fd0ac9035e515803481a31cbc024408d920e24444da858b16c901de40784908093244c0b7804900c2051c0a9808d05022c7c06d81c5029201dc06b80d113d2098467c8085050e10941ef800d034e03740a781eb0402059e32886ac81bb16dc0b2840e81a30184140814900ee00c40248043071210b41c7842719b213742728219077629d4068864f0d5a16e412281bd03560a3206bc08d00c205bc0a38281163e036c0a981c5029201dc0218031009233340b389e904c233e4042828507aa10940d383c3002e037427083bb0f7a147c32b810301ad037600b804518ae03745f980d78d5a06fc13780d682cf0a0458f81490062010c1c4842d034e336426e84e50432001c1dd87bd008a0344368813b193a0abc13780b1035e309a0a4c0310949036e030816f028e074c046c14700c20234055c679185102360c3808c814717bc2e6408d828e05bc046868307c6283461789c901a6036c16b800d16a22692046c16f00c2052424b89e90086054c666814700620124368899303ae001c04680ab0146059c1ea84dd080a393a0b3c2f904de080c0b341498292051c0b7838905ed0526021816f02a6018466681470062012451c83950d0e170c0bf89e9092e075c0038d93029202342e686d10156028c0ec826f05a62ba20ebc04900c2010c00689b9077607a41dc839b18e1074e14084c3163d054e03089bd028f01240308035028e054c190826c834f010c264837482a7074c0a38061009205bc01a81a713c209b43fc812313d20e640a9820683a7051c030804902de00d40d380430fe619f40918119023e1d044f4849909ca138426483dd0a3e040c6848d35039a006c54080b0839b062c60e41a780c21fc40a3415381061d4a0a3c16f00c2012401a8147011605c40a94147828e01840b78049006a0e440b8c123023e074c4f4416f922601840b881a702de07163418c2f07c612cc3188d41000e1eb20cec0c702820b420b7c061009205c40ce818700c201240b8816f033b366c136416f82de010c0ce81a702e2012403087f30cfa00d438a83090ff2336c08c8905120e115c0e28bcb0b9e0e5c0bb81bb1216245446a890d11da13cc12787750752220c3df827d0526270c0c5805b1659071633e85f70bf21a6c1cb862b18fe06a60a6819a834f05c428b81a7063a012401a41a780c209b40b8419d82e201843f84195818e0b420b8c913120e06740d4819502e2069c4878a990d9a24320d3c457121e36fc73c88611222164404f419d833a24520cac1a7159e19cc0e281950d9a2e720e2c67300c21c7c19086d7146622040e1c705121906a60d3804900c230a418c86790351069e0a3804900c2069c2d386730e3e0c8c36b85d90ced069e483819d02e21b5c0c380490ce6018438f831d006a069c48880490ce6018438f831d0bb200d448588d5121a1dd43ab85e90bce220c43388a1120600543ff838b08920f0c1a28c36834f1764030804311d225b46ac87750bce225c49380150716112466683c2833b06740248061187a26f46cd419d833a01240308043034e23c43958a4504f5069e36d86c9130d06760308ae4833326240c881951b32272a0cac1910be5064e04084b681e3062c078404980c2010c024802d0d122702024c049122505c602189048093018433d8ddb0092051e0c3816e80930124483867b028e2c7a024c0610086122c0248171082e23c20b8c06102e219ec6ed81878db61b344c34171809205be487816b95322432048c5290fa90126021816b091600bc01980611a660ffc344831f046202446b4804902de258449b88fd12f225ac4bf88e70e12115c2c584f319cd01266998231005e00cc024879f0a2105be36b85d9087905ae030867b1075051e019802f159e07ba048c0090122175a09ec58b155d02461a08cd880c332cc030809101e615aa083c5fd0b3d03ce021802d0d0a154c2a8854d046208b40f78c7f0c6217ec67a40918086153403087610a42024447880f3042a04f4485890711da245448784571532041c45e83370ea104f6021854d00c21d84478813d063e24cc36b85e10bc62464452832d1b0a2c7209ec90b11aa24544878a8b117a041e36b8a990db6178c2e58293027903ce34680608123244c03089a70d0a1b5c36d85d91386173c0cc88d480c3010c33d8061005a34442b5406180c21534021809111e203cc10a81070db61b5c149890f1532178c09ec90d114209040b581cd038a00540c68206820f010c030854d012223c433d8b9d0db60a4c4c386111abd02962798e78813f23b417d88bc8123244c18d80f30a9a018410a867b0aa6027c05286cd0db61b5c1498d5b048202441038093002a32bc0b481cd0456061c10782d9004609ac5fc40f592662a6449840f3922603cc03086cd05ed03ce2a68061008603cc71288f081e7244c04fc551013e153433d8b9d0db6261c048c18d1ac1018603089a70d9a2e92030c0430a9a))) (q (ReplayFast.packedGroup 6 0xafc0a7c081141103c623f8a28813f00b404f828101e21e146bf854f19f503c6016809f01b617f4078824103b603c400c81ab037a09040218155048607ac140814e81e3006414086c3005a027c06d85fd0396071c0b9800b01e20dac2a7804302aa1ba4359849882e700b40b98a97004a0fcc2548539144a07c40ea8a4287e70a4c021815504f6137c35e83b5122e2454681865511aa218c3758a04850300b404f80db0bfa062c0c781da835700b404f80db0bfa09040d581c90316076e016804302aa1af40ed8a571a6a00d44ff83f30b9a1ed410c84a90cb20f2c1da890d122a340c4348841138a24420d5c04302aa00b404f80db04f617f435e81ab1a6e196434c86ed09520ed448b891510da340a04fc6c3005a17f40218155013e006414082b50322286c53e8431041205ca140c8bd04f6241446a845d0501027e016804302aa1af404f83b50976036c20b827b05260a04482409f8d7a1b0c26a802d0bfa010c0aa809f09761ce422986ed01b6135c32c8cfb041e14fc48a88730afa218c2738e7889af173c0d986b0813f243448a8d0310c224442c58905120e115c04f44d58086245a0edc1db006a2f8c1de84d483b7153c0ed44d582022c8a0edc0090062076a0fcc6e7127223fc0fc88ce85030a0447644c987261732079c719145603cc6ff44c78a861c52262ca8708de0d1c44744b7910612ce45e82a1114112962aa8d228947241454388828927241444188bd13de2422246c45d1179029648a890512160ed4052448384921f7211cc2391b36120a244c96712422324457866311210eee1dd88c2872322f4450890711da09241c844878472120c6b28d9a890b220c45e86631209120e62784431879023604688ec8903220c450866312050e3e26f8233871e243a112c233044a1aaa23fc4ad0bf60e343c28437886e0fca16ec86310221bdc26882e3017a0b7223ec4650e2d0d1e1a3888688f733146608b01006911e609381a680bf017c00643ab875636e2221c5470885119621b81a68887152401a44418866049401a407780ee1f7221ec1910bf2146a21cc2b31b2d10c60058bae822f046408b82908803212c379435780620d5a1f3c62b0c6210041f3425f905a1ffc3b989d304be11d2215c2df05b2047c1954427920e22f446a899f110510864248a6e883f091c52e42139662084a20bc72117d9103e63b8d2c880b079416f440389d6212c59343f787260fd624b854107e7126c0f0849682230ef408843ed880234f431185cc87d319ac32486ad07f618a21efc4ed1b490f6632484510d510f560c885f9129d0f162c1858108a613121e0c38b16ed0efe2c585891126231444843bb9112229c48d892b0cc625021dcc8f3049e236a1dbc2af0fc50b9625e801505c90ece22c8cde8763245c1d7c0431211033618f8321019a00d207dc015176e0214558811b01f50ea638382210e150e6e22f8420873300d42a38cc2872f219c610439184aa2434482815d08ae283c55c438f91f61dca1bac4c306cf1c5c21b871886af00cc195434786a2221219bc01519150c462f48c30860328fc332841f0b8d0b96229860d078d0b5e27684f8858b12ec3048b94820b041428e407f810601fc68d41e1892a049408841d9895a0e342fd8497077a0444092849a818b0314383413994761d040418cfa81db21d4387401f8afa161407f81388007218c3fe845918421bcc23781ff01da0fdc3af874b003e1df43f08845058a000c02a825d03b207844094003800600e45ef42c58ffa116423783f710220d441a3864303b2015401c80371026185426941d98ffa11bc1fb8bc703b21cf215dc33d14e10a9e2938a4c853b14c43c3429b97d2010c125428586120b6413d4261872e35f401982608503241c22b808c843b17ac1a8821c8497092c0b8892a84f715d4476426d90b224f2135cc1f08e6249c1a8896c84c319d46c5424b82e22c6a11fc91509da241211bc31514d5089e2a28a1c842b150c2be42139686332416d420f933223b2105c2e512ae258c274893884072edc146828b0a8a15043e941ed85322b720f0cc070b2e190a0ecca7f0496190c2cc881283af2fac22041d3824a069a0e2c74d0fce115c5ea848d0efe000c1c041bf86b60f0a0b1c357006a0e0c0b141a78ab2010c2ae417188b2115c49e4163888a0f0a0a9c16303120722068cb1703220bd2030c42b086e1612024cb7114a239e2021c043009214f403086390059023646a890d1106093c046406181a20184024853d1761052632588550d550346489806115b201840a480490a7a034450c817100690346488890702a6012429e81a70292018406880430e2a1c64482865908ae06fc184890f006a23b446a85910232093c40987bf106e074c36a829f158207120e9c9b50dba220c2f081c594c6240a0dfc719006a243c08c86db053e298c0cbc1970dad03460688034834f012429e806113e9061e14f89fc82ff0c6438c416f91420a9c4414153829201845164149809214f4030867b0e2903ce344871480c31ccc024c04300921c840308149005a314433e871501e632ca0a4c14900c201243908cb3176105260248e490d1a0186024872100c2153438a8719046a05c41fa406180921c840218061005a170c0a480350aa618e20a4c7211ace1a2468889c080c30184724804880c30184024872101a2) (q (ReplayFast.packedGroup 6 0xadc15e86bd002200b469e81050a3a008407c8a7302ea2fcc07683850a8a38e401a89db1d0e075c73440ed8a42092c2af802f03ee362c48b865901d90db6012840d14e503b613d838f01d9005e22987390c1212ec00b82c507920cf422886bf0d820dba1a7c033005e069c1ff4327819a361a18fc78710121ff4555431b8e2e0bee682871485af2424275891480cb17f4083866b14ae1ed403242d58cd618aa02fc05f1c710ac6291852707610a5e02b80010e2509b629785330edd08d61bd89028453391436b40978a4630ec04b856883e31c5438b831b171503ce39680f283b7110c4ae401989e21d8a008c6bf0d860064339801919761c0465a86c1053624b43988719003208d400887310cf2293c01a8aff1c7e0464190831d0b02137c73b84e715e5055617182e905b223b2046c2351c790066361873109b6243404680190d8233a465a892d0e2e1c54290844302aa05ee2c4890e82ab010c47682e90e020a6c3b9881510ce241448484ed099e1be41e586331c5238fa00cc73109b6137c00c857111d9035e38a8d5f0885023604687311a221c52046c7310e2d01ce18f832680331cc418c815502fe1c5c50c82b70a92110c2a3822f05610046361801100321cc4039831f0642110c06b40738022231417d8019097612fc25a84a909be1afc674817b00e6223c1df808c80e70a5c039417b8e020a6c02186d311b2235c46e88e511c2329c1a8858b05ad023638084a9096a0a6c25d84bf0086222c443888f068e13e427686bd112d01ce184870105360232008c2fb11da1c0425484b5053612ec25f85610022246c495888912861b0c461805100e61afc53740738b120d444f9848280230064008831f06420b52008c6bf121a12a417d88ed00320c2438084b5053612ec25f80430ac21af40ed858900221ff4039817b11b22374474835107bd05ee2b084a9096a12fc25d801906120bec47681db00221624380829b049e0db4203869480e70f4446b40118d7a1c0414d80430f7e1fac404883700e6148452782290022221446b8b4919d10046039858906f61774248821f13c609b4089876f074a1d7400888d903e223a2008c37b049e05ec547801083b71af447687010536010c49089331122238c0ed8351049e13e41a78aff1012101e527852100e50d3e49987fd1b4a28441a781da86db202417d88ed0e0212a425a829b07a10bee00c831d06360b5601a87310886348a00cc36d00310ac659f8b5483e313b40f84241849e2d9a114c9231126302447241f186a218d46d2882f15f9006620381f1097612d402186bd0a5200644bd897112a6248c49a84ed0d7e25a471f8cec803314a448784070b221cc425484b5097e12ec29b8019034612a425a84bf0d861afc11440198d7a23b420384bb097e006438084a9096a0a6c39880430562090430585c90601090635e88b5114a21ec1208ce905f60b52158c2930562124a29bc5910e020a6c37285bb0fba203c5a68072880f07c438084a9096a0a6c25d80430ac2246c49e892b0a52250c29b84ed0d7e101a1b6c73106da0c0229bc4a9174d14a639884219ace0c02203ce3f084103ce07984070885146e28b8a02800713b4001421f8b8a087c2e0451799a2125a252c72f06da080e252820288a3008c2288409167514465d680b68a1f1454632450d848e283c34545038e66136e58684d988861c5226bc4ed149512de360845a893b17e40c885d0891f19d41e0448d94da15f223fcacf0d590de602186c308b601141bc4479856611e2088c49b092e020c088407f87260e5403f4479810a282222ec53718f510de71f89148863110c38d40df81be047400340df9cda047406f42f585ea0a2220bc94f02922faa1f9ca29071a10dc4cb42bb871a0aea1d0caa708de2f1c6014399885e11e21c8c38d16710d861b08a8886d718345844327864232f2053c6c1056e029c25880850fc600b424d8bb70866049c2ad40038ffa000c60f426586a2284207dc2b3095e03ea126c24d009e0992180c4430e310bfe57285f914160dd404f42bb894e0fd2140c4ab176d09fe1d0846e845312dc1c84073891601ca06ac00b0575019e1148066819f19f4314400d819e0032064c0c90019022606a800c80d30224006405980b20032004c00900d1037e00480de800f001c06f408f800e023a049c0070125090e19087d2848322a427688a4847b08fc484423b871212bc24e421b921211644824219922a241c11e8b2684072e2c4ae4073843639842478a8300e622120fcccc106420e620f8c7310e321c5c342844283d714c448341db9b5a24ca0eac70b09ce294a0e3c457142506ae01a867f19510696123861e82fb0214101417b8b22213c4ad41738bbe05f43d087bf106e21cc0d2827f02f60c0411d4155993e0c6439887190e2e15242a38cac814f0adc2588bb71316055442b80a682ab12c44c58395176e049c23640a79a6a1254193409f824e07ba02ec48d11a9011601685fd02e60174519804302aa00b42fe809f035600d402286c30d7a010c52b80a6808b17f415f84bf0c6e14ec08085a309ba0864022857b016906ae04f8b6b0086027c0de81550d7a1b0c02180a7876a0bfc13d890b014e21cc517890682e7027c016804302aa1af432c8b6b0d8633ec0b981ab037b12c40418c4683570ed417f820f10e6218c68181f882e7) (ReplayFast.packedGroup 6 0x1f2c1848141110624143f18907009a1b2c486401990c60db40468c6119260ba437b83f9005607f43e682490e96050c3c8881300ae0c3c00c80290002067202bc86305d21bdc01587cd074e37b40a084cd005101061b68912805300ac4318c9303fa0ba437b83f90ece1eac3b187990e961e443e6824902c22a4c0e88041018e00a408681f2809b07f43e68863152616840e888130f56118c2308748807713ec124802b10c60ba437b8c9307f2050c40981fd0ac21ecc131846b0032061201bc723025900660158863192607f417486f707f2038c00c402b811a0db463087b304920ba41338af70f9a218c64986f707f203bc015859b007601343a58c0d0f221df402b82a51026185c16682d1021a00dc0ca80c680af218c17486f719260fe43d9824904ce00ac2cd80ef009a303401d808d06da1f344c0813311ce204c1858056826709241b682e90f66099c0158133112a01444ac4133812a09c443182e90dee324c1fc87b30492099c077804d0e861f1c57b82ab025b0db420940578c2e0e9a026c7b304920ba413388630dee03bc6498af7011a0db43e681f502b20b44086803700ae13b433380c70f1e1f24096898106160132096c7b304920ba413388630dee03bc3e68c9303ea0b4401b8159021a015c27680c70f1a199c31e803b15ee023412a8299173604cc44184690dde085448b823d122227b41ea812d120e22ac487421589e611a418486ef12ca257c1ea812d1c4e35244558e5a82670a6446a405780561b2c482404d88260aaa01dc02b0f660924174826710c61bdc0778c9315ee0db43e6846b0076015c0fa815905a2043426680c70f1e1dec0264057807611ac07783f90e961df4026c057054a2562015c7b304920ba413388630dee03bc57b836d005611ac01d804d00ae0a94489404d90c60ba437b8c9307f202343e682490eee1df43c5874b158607d40ac896f05a20c3c26680c680571ecc12482e904ce218c37b80ef19260fe457b836d102600ac152804d12d6301c6aa402b8492204c4318c931c7e184c3d982e904ce1bdc07783f915ee02341b687cd04aa04cc4b5896f181a144c0fa815917360f541688967006e16542c987470e921e443be87ab0056065661080568267218c17486f701de324c1fc87cd04922b0c53f874b0ece1e443be87ab052e0744276886309fa0ba437b8c930f9a0924235804f1026031c086813280570c34187802b032904ce1d38ded06aa00aa071c86305d21bdc2788c9307f21f3412480e3026507ce0f983a68267050c409409f8a86128428d408d871e010c43182e9011a18cc37c84e7013e04cc1de87330602128434882148267218c174808d0c661be402186ef0479027e124808d1026027c48785910b122444322890c813f02341ba838f0f6604cc2a38443013e0e3c3998a0a813f269c04f85ef11420a8c4864133871e0924046886305d218cc37c81330a690dd6124836d071e218c17486330df204cc399804306020e141ba85490e290e164b9838512f2204c322858912d50dd61c7873306ea151c5154375871e1ccc1b68035134e22cc18d836d0f6617bc4b58be510a10c0639984c68267139c399866d0ce619e433d8691088600d42c181330c9e1a52046c3750cf219cc1d1838f00860924180808d121e0ec44278a0307790c061ba838f0cf61ccc18043bd9212117c4834385870a25521d8c90f0436213a18ac6a90d56173c2e6844b08a60c5452f819a86eb0e8c1c7873304920b2426380d700862424483845f109e204c487858b1416243438a8375024e1f4c69743a3871e0ba412489110e6619b43e6862b039e2afc1664385928e0e144b940e3899a038c0a08802871f010c1b6886305d21bbc1c78955129a1ca416b86f6871f0db43778e4910c60ba44f3890a870b117c427414383fa36240a1436d8d820296052891706da1afc3e6886305d21bbc008820b0df22b4c3198e3f0e4219b438b830909ee0e9a1b7c05111050db605284d486bb0ef404f40a58d8202921aac029018d0cce279872515a50b1633584170c550296162802d0e021ecc43187fd05d21bbc12482550592029448287b90bea1ce413286ed0526098c428805111422dac4414265897612a425f8903120e099444142c590c60ba4377821b047a242448286f9058a1ee2173c2e90492098c4ec825510a22efc1ae42c58c6a18fc32087cd0f660ba41248bab14fe16342d080bf03a20b9c3d341438b42050a012c0250042147215ec333099e1e1c1f78ba908360d543ef838084970acc625400980d60024573828a83d7163c128877083af3a0473a828a82fb130407640a9920e02a428041758e0e07ac48440f9889a0d941e440ed95560d142b383a30f0d035647682e9103102be15b817c815b020c11340a98a622422030cd9505b1005e304873908a602b400b8025081629ca00bc0ad0d82005c25d86090e721bb42298061103a15f40578135026e2e241628035067a2514327836e80c302b436084bb0c121ce43768017056e0af422986bd00221afc6ae80d5067a00b41628105015202bc24d858501da00cc0308d8a815b1b0400b84bb0c121ce437684530d7a1fbc5f080af0b0e161421986bf06da02b411b8d8b006a19ac29f851d00422fcc53940ad8c121ce422984bb0dda005c5f080af0b0e0db435f87ef0b0a10cc05480ad0d82)))) (q (q (ReplayFast.packedGroup 6 0x33a402786090dda0a4c15b8492809f0014476838f1012092435f81110086242422c890b09e611a46c7804f0ff605ec3b840a7814e1afc00280431212116448584f308d233a406186e3095a11ec2628aff0ff61dc4124809311d9030e00280c3018a125c3978cd0818b001448e8b8a818712642aa8557196229045aa40a7800a0adc2588085176e1f8c14685550485024e397819d02fd001600282711216245c392846909e61afc674809311da116c48484590a4a243406d85f501861fec40f84a31366029c481890709820312061c86f0fb61c2c061870681b7245c23488ed08b62424292845919d21afc138890f121a036c3fd881f094626cc0538903120e130430480c5818a03b206dc52510de1f6c38583a90a561344086831281870ea426784d1021a1074189409399d2001448589170e4a13cc23480a5066621cc43080930fb633a412486bf0d86245c08787ed0ee2036c1048aff1212184c29284cf09a219a41d48339018614ac2ca899081271b0c2348459021e0824484408d917e014444240058d7e242c48b872508d20014046890908b623b401686c303c20de2046c08d122e1c9427984590a4a243448189b30ff61ff43ff87db1042219c268856919321bdc08481ff075203aa046c9170e4a13cc439886301260234484409388d21bdc22d86c31ced023627989170e4a21cc431819f0c261bdc64c81ff1022116429284cf09a20fc40728c0d09e621d43ff804f9366240a002c6bf12160234002891708d200b448486c3121e24342c4872508b222f40248c2110ce1dcc12388d48093162417788d51142091c14a815d102605ca002c6bf03b217ec1cf890b022216ec48b872508d213cc3618907121a012422b845b1212031414e8373179638fc0cf8403117a103c433804f02be0012046c90b122e1c94377846909e6183c35f8ce904aa05f422d890908b20234094824b09820afc00a8057134e067c0de8861006a21bc3ed81151ba2303c5a183690426024c1834129811a242c48b846902fa116c484852519d2095435f860f0e4a13cc12584c1057e0054458845908d204a4005856303ca32e4439839d06ae0b72094c1a11a962a5c5978128811b11a40be845b1212116467486bf0382023443a890f11aa24342c48a3c811b0704485891708d205f422d89090a4a33a435f87250362158c48b87250a4a06c4383865904aa183c486890f0b12098c15f8015011a0682131c45909e6220c20f88d4838312b430783f282fb33a448589170e4a11a447680a510e605f42a5852512120764016417d921633a448b833310ce1ffc23480a510e6208440482550c1e1c9427981111536070445c817d11b5092e12a890b09e6044421340c59012202c3fe8875155611c41a680c4842b022416d420f8c660b52104c0db005907f602b8044803b007401641a9845606a20fcc72f0bea00aa0fac459109107ce57186da83c3015c08741db81ee037a0e8c04f1345072e03b883704ee28d2049c015107e02dc0988092837b0e2c22483c6822b045408e80b8836f005415981b7004e32ac1ac81bd03122b9c28841bd839208240e541b786c611141e441b59712074c0d3811b017106ae2fb86730106362a0cec319123a0cd409281210c41065638b83990c510616019802f034d060e3b7879d030501ee09a807b016505d63a08aed13ba17dc33a81e082c3194c37f41598fca1dba0a1c3190c3628c205ac0b5016606dc161414192c2251c6e5852300862552099c97f171a2064466412d9cee2452094c8530855044648582b1120d041e5b5801681e319b466081f9086103a636186c91c91039e3e182f281ab1adc13a8c3e8197033414440c999f63602063c5ff071a12bc08840878e2e1c546fd8b8a810717dc11b407594922f5403a886f038e1c2c1d482790f2501ae0f281dd0112032c1ed802680cb0a4414582b31835015e2fe8bcb0d7a015c36080db0d8633a448b85fd06e6020c02e8065129e05dc03584b7122a021c4418907120a242411e8758810f236c43f88d911ba014429884d680d723b448a836d0f7e328c46a406581060e4c1ca8107006a036c36086bd00ae17f4335894f0316021c113806b08b6153c0328d45064a26bc094851e80d71af40438227076a19ac07886c300ba1b04674820b122a031c24c86e300d603245bd8b511a2d01ae71c806b0046115435486331b82219c3ff8cce818f1b043618ce90d7a34140908e390096084c58180d481070dcc02b81070bfa0afc063866b0b9e062c5b580e709922f8c25881bd01061264090811b1c7202e402c81b516f60fa469e40e78d7a1b0435f8917122a241c482890d1206242c1a8852709e60c7a071c17508b6083a063c3870cd6005415f84c10bfa041c0d58dd1166a1b0436186bd0d7e173c0c5807b165202dc098821316f62d44181862b066e052c35340578bfa19f402b408d965e2a5c31540578e5e0c6a009c0e9002501363998503161a19e40ed400d801a009a020c28904960a4201dc191183900de5c58464805719cc18d40298cd6191c31586ab0292088c122401d894e0e4200cc08d122e02341b6886318c200740d1802909fa006200ec04110c60ba41b6808d18c21bdc3d982551736007401b803a8053010443182e906da023463086f7192600ac3e687b30492068c00c80e709f60b3c4018293054a) (q (ReplayFast.packedGroup 6 0x137c08f8387003e012c01281ad017212f4724831d008604b436d8132804b0c7426f85b9117a0c6c319812d0e42304448a401f831638e200ec35d15ca0c74021805d0925006e35a801790c6204463c401381b6191c33681950e2900465728673141612742198cb0801f129c1c685f715460fdc034849a801706dc1968034800b167437784690026003c35f8e3f12062434488858b06a2004445086c3002e17ac45e8831136e1d544348005005a006a002c00500161afc00886c3117a243400789110026240c71f88a1002e20c43aa8265136e21a441987bb0bd60d442c587210dde11a42fa86ed05262144476845b0037242410d823d139e11d412e86f88023001400989030d7e24341a8800f1222162c71f86ef08d201143618b6b043608f445e8b1110021ffc4db88670b5a1be412d84f8801f1afc361801b000a004448b800b002611a400e802d0a5a242422c800f097e33a4481890d1142243c679858902ba241c4e988290ee2091c05788d4801f33a40028011122e004c00d86ef003a11a4016890908b212242b0801f123e223c4568051001e0a8413588270ff620144768a490f1231f404d83bb14de01b424d8499044e26842a0866f183200d200fc903110611a4016890908b2198c450401d803a006c005872100260014008891708d219ac2fa894f0b9a33a43768373029212fc254801f138e2fac22d890902e213b41dd853114960c7c046805106a2223a00fc10101b9007600d800500161c840098469117a240c48688a10bea253c0ae85eb02ee007415b848511061ae43d1401d8bea19ac2e683d9129e0b0425f8149004e04dc0d4862b138e0fb41a0882304c214e4698401b80ae1b0c0098469005a242422c84ed00360ad446a88bd120624340d2890e80370014008891700161c84009860b1206243448786ed19e612a4483400b8d86004c377800500221afc674801d097e007c39c804f003617d43768293056e009418a85cf0b9a002c3198177046208ac130815506821bd4318886717e61db43e08a8505b20a1447684df04fa216a012c0050022013c00e8739097e006c2fa86ed056e11a435f8ce9122e196433580e31c7e21cc43180a51a5a23b422d89088017173c2e6819b0016098200dc469000a004c35f801d003e006c0278739097e33a43778011122e00b448484ed00920adc376805300de00943378033089601c45a881370176040c2c340718c56344c357402580a6157c01a8025026e19c45a88dfb0dc218aa037c52d1c7e067c481886710720ff41a88d70804b02ec1af8585004a040c6124053826a020405c404f800a004c00f801d19d21afc2348011122e013c016890900a60214024405388d2013c0168909000a00740568013003e12fc67486bf0022245c24c854108da012627684590a5a243c481890d0b120d44024825f072d013e002801d015a1ce4009801f003612fc67484690dde17d452b8cfb0dda0fd40f780350b9e0a4c03f8237044a12642bb86330166012c109887711d9007e0028b6b003b1afc48684690d7e007c00e8909009e103c23486bf003a2424276801300a6219c3ff84771205014e35f8e3f00ae11a400e890909da116467480130dee014c1a8890280a7240c48785dd0b122bd412d861e809f0dbc674401f99d21ee400f87b919d2004c234845b11da0924174805310ce20b43b6804f110a21ec1a385eb02ba16bc4e9834904ce190431f858f03a1013e029804f10cd014e234845b11da00b467486bf000a324c3198e3f0e7217d4162404f99d211a422d88ed0f721db425982e6803f242422c80130901005e1a885eb15f9004e35f80050976004448b8469003e23b408387390c121bb467480a51012005c15a8013015200760fe802c802711a4002801d0025007e3778469000a013c22d84bb020e114c39c86c300a615f42c2801f004a31cc07f81191825014e25d81070e72182437680530d86116c008855f03ee046c19881051039014e2298031003e2d7468c8b88809f11a422d80139212001439c81d90022013c25d86090dda0a4c674810708d21b0c2768459073e245c2b080170346243c46a890d1106091c2c480510a1a1dc440982ef05e21fec3d887830f7e11d455c807106a6055c3a1801300de1e540978098809f1ce455b8016800b1b0c35f8ce900a6024c02780050086242422c890b09e6030c062809081b72c3410140c5894a2c0a061c72f0086242457f8a4f0cda14845c581f1010e1c5c1168e770c6618c437c83cb1095024600280431212116448584f30ee6219c25288ed05d21be439786331c7e19b40434053920e024435f804f01260444002890b09e633a4029890f155a2432029c90f0e5e010c484845912062cd4450890d11aa0a54029409199d20244234804f02220014021890912162eec3fd8a490a010246027809302220014021890908b211a443f889110fa091c35f888f0b12204c404850080a7091c32d85890f5e057440987690d761dc427c837f0f42202441b89b70f761fec1a98091049a014c0bc40a7913e2e2a027c04f012707e4002404f800a1cbc04986e9009d024e00280a70086242422c890b09e6024c18c88ed0d861afc6748e77049208cc43380c281270014053809281871cbc37c86331c7e293c336819481271c6468a847c809f0014049872f0d86029c02184690dde) (ReplayFast.packedGroup 6 0x243c02e8111120e117c367890500ce18cc31f80cf0796133c40a88170ffe21ac07386f680cf241c48a8d83043220241a88c490142240a032c9c90132323a02ecbcd00b31cfc4814045800a392454c40238026242a00dc045000a00340098023121e010c48582d711da392448a890d0cda24242ec85e90bce17344a788a112060dcc0c88bcd11aa0444483845f1892397400d8808808b00140098b128047245448685db0451004e33687330e2e01340098733004619b4261890f00862bbc09384430fa608b463f84cb06820f9a009c0050026244a019c5db1219004e0098e0711da19b439984c7120e19b400680230e660c240098e070066131c021890908be114c2dd88d5049e24342c488130f7e02b425e803f15c626c4450403f8c1a1f5a01bc60d002a12f44c74033898e001401989130a161b72019c8d50086242404d850b11da24344818907049e16241bd845f1026072a017c005053e244a009c66d1829003600687330cda004c47b84d88027003439989ac801b001433686450c5200bc021809b006600dc0098c8f001a392401f86cd008a1c7c16d842f03a60cc469e80a300ca06ea022c0051c920c640dd403f8cda191401b80130066026c31480051c920f2c02189090e021b2c366829b041600fc290842f034e07dc26782e3102a205c3ff886b0dee0a0a01fc0051c9230a410340378d9600dc01781cf0cda010c36686c511da1c7c38a820b061222f439087d1122900de0028033013619b43228629005e010c2178185067e052c2dc86c50bb22c4a019c09b0cda1914314802f010e1c8401f8037013a00cc033847e806719b4322802f0c5200cc01b80431716052c38f8045067e00d42dc81230bde1c72022c66d0e3e19140178629006610b46d484c2806726ec64781e3006a2e2c019403f8cda1914043872b0d9a027a01bc603008612bc01b83fb084a34f419f8a170b721b340b64037895e1ab41118201048a00541e383c907120cfa019c3e1085a1a7424f402f8c8a38ca011c73301e1008601180210e422b440bf802f006d00860028023000e0c640218069007e0084019805d0456327c022891280430c6402180210126327c15782691462050c08e8b8b015600d201fc023009a0c64021891500fa008402c8679006a022c01f4059800a010c18c8023000e245403e80210126327c1498e3f00d201344848c29024a2e2c02c808f0db6219c159896b12e622cc466882d157901f60028319008600cc02e822b07a6327a034c04d0632010c3398c29024a029c0c281a70042024c74540599c7e0242022c293055a01f2017c02f00660c640218ad116aa08bc02e4037824a110c01b402186d200840224023800a0134724831905160a4c36d809a800f001418c800705160a4c0268e4917b5001e18c8043000e016416c4007800a001c18c8043004200cc117822b044630a464f802305b6140c0c280690d9a12540428331058e0fac302834306b616d4393402380860c640038021045e30a411180331cda037c01183eb009a061424a834306b616d42d8872680430da40f4802101bd001e18c8043000e077c05740079b66001a057c04d015e30a4059808b197902ce48a80af02fe1c8401fc0430632024c64f8293027e01b436d8005008624244bc8947171a05044b0845f173e202440588111b061344267863d0c2a204c575803f079902be00280430632024c64f8293024a2e2c2328ad10e422f6a003c2d9000e0b8202bc0570c55002e00a860d0566010c22984bd0886014c2c2857d079203fc204800b0a3902b600281871225012600285d91226178c450832d002a0c2425e84af097200d402488ed0632104448b84491216044448389050bb202b41b985bf07861c341a288750ffe1b1473340ad854e245a024c0050d9a22f42ec832d097a242c48982c9065201243628a15122902a600284af120e12e44828457097a242c08889130bb20acc068890f0d9a22f401880a9061232c418b8917082223b415385bf0b7a1872054c2b30515002600a86cb065a1b3405480af031202b439a80b9016e04c400440ad810202b2057c01503920a3c21c8165015b00d458c8ae681530cb400a8dd1006a1cd42248cab050e0f1c19e81c902ca2b9a024c00505261f2c5cd80a9121e176c486804312161b1448a82d7009102a62ec8199032224342f380cb1205012600287cb008624242ec890b17360a4c2ed85e1121a240c07d8015065a241c088804905c639dc18c8a3114b61bc4090828b034e110421481bf15cd012622f85e112061b5414986f7158a219c095880b189230ec2de806d009202e4052c4b91209027e0028e49013622f420c88828137244c002c0051259026631983cb0801024e0a6805916550246593890a811b0edc65880850aaa08ea009c72b002501fe33f839515961732003c0f7000d01c63958a0a80df1dac3ad83a480d70acc21e406188a61ccc0d5405d80c201660ed82e080af18a4006c1e303ba01ac01a83d70f520032027c0191c31002e25c860d001501263ff877304b22a9a022c1db05b100b6399809e804b30f44de8cb0803f25dc0218950803b19cc36686fd1ac6046409185f10b9a0e1c2f9818b0d96007435f8015003e0d941d583ad016a374402c81b302ce009a00fc5f30be2173437e8d6302460464365831d003a1b1435f87b7002a))) (q (q (ReplayFast.packedGroup 6 0xcc3648005121a02ac32387370cd61b742ec85e70d52114c48140338d8a00cc055c90d121e1b242ed80050db900ce05a803304f6245c2fb84530e6e1b1c48888ed120a243448388d5049e162c22b86c91026001445e87bf1722030405c81771106027c2e784bd0156161c08d8cfa806702d42fb84530e6e1b1c36488bd000a123c11b8035006602e449d896f053623ac4be858b048e16945a28051116e226425e801505ca04d41e483871aba161a05cc911120a243448388d508b2162c29882470fba2abc5a2880f06e622841728500815715f42c18cd5015502de49a858b126100ce04f8032816b1b24481800515ba2432023c38d008e347427f40b393fa243a058c08f00ae02b2057c28b051a0c84640813b035e02c2053cc5f0e0e149449f40a58bb625ba050ca07187e24fa04ec5170931016602c890c80f3023c317407789da0eca039c0a5006101be3148205011e009a02bc0a70cde015a036c0150c0e111c25e883f17122cf2034c45f18be0ea422e846708460562029c71900e6035a024c09d0142009a019c0a7014a02aa012c3410cc1006e71f801b0d9225b200dce3f0036176c563401b81d21b5a00cc7330861005e20a845f07021f9c3c08079007a1342008c4ed08b2005a005c5f705e9000645e8009000a2e6c1528883000201a44834001801200145cd8011121e22f41528883015e0a4c24580011206183400a82e5097a114c1e4898f086a0e0c5ba805304220d1400589170046006c00c8025009214545504025920a08fc18f4019897a005400c83c88037220c22984bd002a18341e485310033006401386d706ca00ca00cc137014215fa000c009000a2e6c008890f117a0a9444180af003626142f08a59016a00041d7800d004a0134488891511da16441248019073601dc55788370cba044c0594001801222f41528883000a00444878b9b015e296405a85e1122e008c0008b41101a1b1c05b8904800300240028985117a006c1528011121e2e6c44180af14b2008c48b80b50e4217842b08293013e1b1c48280b7101a2a0c56d83770a42044c381806d0002085c03781350b0610ec5ee856f106a34aa037c09f006a112c2c1813714421bfc055828b05a60ca2000c06f0efe1fa400089d50306171a05bc023122e26dc0c086c5121a16242b789d30e06095c55740b588ae117c48283af0d8e008a059c5c5043e060c000877e815f0dcc61982e5046a241a02ec05d1b81022e012808a80af323c02b40ad89c62422055c4e1121102a60698908814f036448440a58a7e2422051c539121102862848908813f141c484409d8a0a242204cc3e31211024e1f28908811f0f74484408b8e660bfa044c6ef0b65021e02e8d02809312e40db401d8092007203fc5f7037901f62ff8326809f0ab40a940498bfe0332021c60d06590096395848680230a4c0028b9b117a0a94441814f000a2e6c67d89f0801300145cd88bd0012243c0088191054a220c4f884790ce633ec0888917087201f4027891480231c84022801100c9002645e80050012240c0248721008a01946b28043121200340128b8b12221484483859106f6117c03e8aaf08ca092456888ec809300240cb403189ba2422004cb9b0c1a2e6c00288bd054a220c03f818d031200240408035050e2b9c018872106ce0192018c383002a11241e1835b02d500262dd8009117a2e6c00282a5110603ec4838015052600c439a84b9120a115c04382a511060a4c01880150e6a2a6436b890d00920a2a043cb9b117a0a944418015000a1c8402280650daa003433c80250d8a112457f8ad10866243435483c311da18cc1a282490c7500265cd800500fe063445e8035001201f4022400980fe2e6c002818d006a2e6c00288bd054a220c1498a990dae24340548008809f0c2418b804f11d901fe45e82a511060a4c0028b9b051a0cb400a81c902a203ec2dd806d010200d4224807f101220ac043890d0bb6162454c85a90e42019431986790d51021e00a816515ce0e0c0df407f8222241c5ea80a500fd0216272890880fb2e6c0028293054a220c040807d1412243a03ec005054a220c0408031052601f4658828a80fb0194362816a80a7183403e805300ca00240b5407f802a183401f83c700620dcc56a873480a71834196801500a6114c27a8737006a10d421986a90c9a08442be864714ed01f6306832d002a08e407d81b5004901a61408d1d031a01a2005c60d065a1ccc0054069810a0acc1464005800a1eda033c00507890196002843e80bb00147234045800a3922011c00518c5006e0028be48027001439d400d800a004c00689128027191c39580130cda20ec0438194801b0014009800d121a392400d8a99121d006e00280450026392400d866d004614840888c290fe61f2c03f8e068047001402180131c92003448689090046117c02e890680470014336801b040a019c02282550086008c16b80131c922454006890d1212019402c817507822ddc1a78e07006a0e1c38f8089024a08546648e3880cf00140098e49001a243439f89031532243c5e68111000a003448680131c921cfc4818bcd000a008c48280430436011416b80131c922454006890d0cda242448380670c66190406783cb099e20543ff815f07410116002804300460b5c0098e49122a0034486801b059219b448488bd008a) (ReplayFast.packedGroup 6 0x2643548085015a18cc29081d48043000400b82e305f2113c00b80570c92023c05886a9010a139c32c85210695006601180f4802f0004366807500ba003400c8017121a00bc0b783af1c7e00ac01089030076241405981f5121d0086000805d002e0064486802f02de01f448785db00a2006e02286d6802f00043668019002e01d4571805d075e0a4c00680b50056241400d87330fea241c01381c311da2284488890d1206162c10e8020804f006400b802b00362b8c02e87330fea241c1d7890508b2003405a8075052601844878d5b15fe228448888ed121a0084433886110d620b43ff88390ee61f6c0f5825300810086276845900ce1be417182eb004e094c128802118022f0c40a402780022f9c3b881510ff606e4137402185d6094c12882cb079a134a00dc017008a011c00c801700ba2b8c14986d70bb2356c064848f0642075a00bc01b002e019403a805d075e00344888e3f005601c4476401780020e7c00d807500ba0ebc00680531c7e1b3c048801d10ce218443587ff10161f6c41280210b76031c088800909a2005c3b880b717b211bc01e82bc802f01741d78009003201d400e811109a201141dc8b9f04e6042c46f801711b1008602e83af00ea38fc022890515fe01dc07e88ec8037000400d805100b9006e00d804500ba00ec17b401b8002017403e8045006e000400a8019052618340b4804f00ba01f400680430d9e01141d780870dae219c3ff8063183e012c00d8001013e009c13780af0102058c573401b8002008402e808d075e1b3c004801d001a021c43387ff00fa011400d86d700c62bfc66f8c1f007209c40d180950032038402a87790f8e0aa2031c9330bb624c202ec0010d9a0064045808300460174571802f00b2016e00085f900c6016c5a8807a80bb000404589170046020c02e86cd00b10176000801915c617e403a802f0526031c36786cd002a044405d8d0b02d22dc40f3887310c60174107808680bf017c000408b80021b3400c8293010610f401188a117422432041c00100e61b34014407f8bb616fc0a2407380461b5a00cc0010d9a006403286dc80e3240c486890504822352033c4f10115019648185e71219011e0e186d6803b13b405f4019800202742fb806d08a601cc00686730e66018400e8083008e01c4358807d00ca110c00c820d0a1e0c8c08c8a7700cd01ee0008453097a1b3415c801502d20f24205809680b7000422985f7097a0ae400a82e51a1601fc1c380a900b601ea054ccfb1af200d2005c00103220ab40054091808a0242029c00105721ccc229860d097a0b9400a836b07920cf40b484430a1e1232028c73300a2014a046c08d0001027601f8146805300a448640418cbe0102045c2ed0df100fe3668000806f02a454c808a805b02944bb402b8d9e0002010c2550001001e59386f309da24ba000c09b0002026c036800701721ccc33980210bde0bec210401d8ce61ccc0308453003a020c218400780ea00b405c88bd001a0ebc010802b001200dc48780c1000e24440598905120e2354441859106c100de04e80b900da013403684bd08a600dc01680b90e66030c01f85471a4d00de016806d0042030c01b809c8187243c50088a0813b243c5138902805b01d405c806d0e66036c45e83af013a00b4060c90511da209c441402d805a02e204ec0b900da1ccc2a184ab013902fe275892e80db011436d40378c06114c25e803705ca0054159843501f20844013813700d902ee0c78878806f114c01b40b980e6026a007c00f122100ae36580218056026a002c0050041001e0028006816b001421b40b3800a08fa055c0051c4d01160028044804700140114013800a004a054c00512e9027e0028304812f001432b408b800a25b2015c90d01662434002802b0db60034011402b800a1b6c02280730db61c8404585f90055022e03a8073117a013448888ed114221444f5831080eb001448a4073800a008c36d407188a617dc354405781522d4402b40658e6619cc00685f7097a114c04186b10d52110c1068a770af9009622b886f168e01d2004c45916a50016362809b0d9200940028009028d001600286c9004a00240388ae5159a0d72012c09b00ca1b240124065800a03cc3648001011601840e186dc80a3151c2218cb11b09005e274846f08e2148c6248c3b111a025c197827f002d00a62ed890e801f242c483874f121d001604d80050d92019400486da800b026c36286c9004a001400786c90e6e0f540148b9b159901060fd85db152211642c580410b5611cc23780ef0b16056c1e6837d067501061a68c010e8a02fc277826d1135003e48b86c5001d00ce4a085db1285003e364800f004b2434487800113f9003e0028025001e1b24486800101690096002802500821b1c36489051222243445e88ed0002241c22c858b049214c45a285a5027a2b74450805106e602ac48140258e6e0104364809f006600945cd88a1168a2432012c09f0bf206444f885d319f6009403940418d9200044868041001e02d2020c6c900021b1c0208b45114101064f88041062e33ea020c7370bf227c40c889a719f6174c14884390082045c2208b430a32019a002c005013502d656e890280672c540b040058d9200143628033028d02ae172888280671b243628033117a243446a81ed120617dc15d40338d8a)) (q (ReplayFast.packedGroup 4 0x19cc008834f0056007414d80070036003c36d88610bb22b8c08887db039a134405e8371195100460048139001f019400d40098052006a001c03f000600240e180728013000c01181f30002005c36b85d91ab6032418b8192800701d401180590006008c36b805b0051000e009800f0046000c48b839f0dae009c22c890d0bb600a4063890b0a4a002471f8d83080624444048873079e01a448340098cd6149436d8011101221cc48380d511a9000e000800f0d9e0e7c011809504e201ac07d80190dae000c019880910e600b400480a1014e14c422e8423044201fc0e2400f80ea008c02c8001001e1b3c15c80150c1a016c25e845305ca05a41e4833d00920c0c00f8b750061007e0518030801f003c009c06500e5003e48b8001001e183415c801502d21b3c009801700460b240398027003e00a406380bb1a1607a421582e30112219c4308111101621bc483890b121a1c2c1d48457004a071c22e8312803f000400b8057003e005c02b802300420b7c17e82db143e0cac04281230c4e024c312805f00dd009e00086cf1209007e0f2840505f2192403c400f80021b3c30680fb0016010c00c8073005e003c052801e801f004c0118027001e067a017cdc70bb602aa007c02310c221bc0074027802e015c01082db06120c5c01a866f0892) (ReplayFast.packedGroup 2 0x9b00ea000c0008017000a01340b7806c800b000c00089170e4605bc36d4003807e000400b8003009a00340228005040d000e001806500460004003800b040d001e01f8029000701cc00b804d0035000600086cd0006005c0268075008a005c001800d000a0ebc3808e3f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455914 : (runProg 6 (evenMask 217) (s2455914,get4 s2455914 0) p2455914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h56 h58 h59 h61 h96 h122 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u120 := (R (R (R Z4098 u32 32) u56 56) u96 96)
  have good : Claims4 f s2455914 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1086 70),(R u70 Z1941 70),(R u120 Z2684 120)⟩,⟨⟨Z506,Z4018,Z506,Z506⟩,(R Z1346 u59 59),(R u122 Z2160 122),Z2845⟩,⟨⟨(R u70 Z676 70),Z4089,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1529 u96 96),Z2353,Z3211⟩,⟨⟨Z916,Z4166,Z916,Z916⟩,(R Z1769 u3 3),Z2484,Z3430⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3759,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),(R u7 Z1977 7),(R Z2725 u61 61)⟩,⟨⟨Z556,(R (R Z4035 u32 32) u96 96),Z556,Z556⟩,Z1389,Z2250,(R u120 Z2900 120)⟩,⟨⟨(R u71 Z727 71),Z4107,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1579,Z2382,Z3264⟩,⟨(R Z950 u67 67),Z1800,Z2548,Z3509⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3806,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u120 Z1196 120),(R (R Z2034 u8 8) u56 56),Z2771⟩,⟨⟨Z596,Z4052,Z596,Z596⟩,(R Z1422 u96 96),Z2269,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u1 Z798 1),Z4125,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1679 65),Z2413,Z3319⟩,⟨Z992,Z1846,(R Z2615 u59 59),Z3575⟩⟩,⟨⟨⟨Z454,Z3873,Z454,Z454⟩,(R Z1291 u58 58),(R u57 Z2078 57),Z2820⟩,⟨⟨Z633,Z4070,Z633,Z633⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R u122 Z3089 122)⟩,⟨⟨(R Z868 u2 2),Z4144,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1727,Z2435,Z3373⟩,⟨Z1043,Z1890,Z2655,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3718,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1095 70),(R u70 Z1949 70),(R u120 Z2690 120)⟩,⟨⟨Z516,Z4022,Z516,Z516⟩,(R (R Z1370 u89 89) u123 123),(R Z2165 u105 105),Z2850⟩,⟨⟨(R u7 Z688 7),(R (R Z4093 u32 32) u96 96),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,Z2359,(R (R Z3233 u59 59) u61 61)⟩,⟨Z926,Z1777,(R u57 Z2490 57),Z3439⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3775,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1146 71),(R u71 Z1993 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z561,Z4039,Z561,Z561⟩,(R Z1396 u32 32),Z2255,(R u120 Z2906 120)⟩,⟨⟨Z735,Z4112,Z735,Z735⟩,(R Z1584 u96 96),Z2389,Z3276⟩,⟨Z976,(R Z1825 u44 44),(R Z2563 u58 58),Z3522⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3824,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1223 57),(R u120 Z2043 120),(R u120 Z2782 120)⟩,⟨⟨Z607,Z4057,Z607,Z607⟩,Z1428,Z2275,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u65 Z821 65),Z4130,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1696,Z2418,Z3325⟩,⟨Z1001,Z1851,(R Z2620 u59 59),Z3583⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3877,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u122 Z1308 122),Z2117,(R Z2829 u56 56)⟩,⟨⟨(R u6 Z644 6),Z4075,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1488,Z2330,(R u122 Z3094 122)⟩,⟨⟨Z882,Z4148,Z882,Z882⟩,(R Z1741 u66 66),(R Z2458 u44 44),Z3380⟩,⟨(R Z1053 u69 69),(R Z1901 u69 69),Z2662,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3733,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1102 70),Z1958,Z2697⟩,⟨⟨(R Z525 u67 67),Z4026,(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2194 u44 44) u59 59),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z703 7),(R (R Z4097 u32 32) u96 96),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1553,Z2363,Z3247⟩,⟨Z933,Z1784,(R u57 Z2499 57),Z3446⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3782,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R u71 Z2000 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z574,Z4043,Z574,Z574⟩,Z1405,Z2259,(R u120 Z2910 120)⟩,⟨⟨Z766,Z4116,Z766,Z766⟩,(R u1 Z1647 1),Z2394,Z3296⟩,⟨Z981,Z1829,(R u122 Z2581 122),Z3563⟩⟩,⟨⟨⟨Z437,Z3837,Z437,Z437⟩,(R u57 Z1234 57),(R u120 Z2051 120),(R u120 Z2792 120)⟩,⟨⟨Z613,Z4062,Z613,Z613⟩,(R Z1453 u61 61),(R Z2299 u61 61),(R u122 Z2998 122)⟩,⟨⟨Z845,Z4134,Z845,Z845⟩,Z1707,Z2422,Z3333⟩,⟨(R Z1027 u5 5),(R Z1874 u5 5),(R Z2643 u113 113),Z3596⟩⟩,⟨⟨⟨Z480,Z3881,Z480,Z480⟩,Z1322,(R (R Z2140 u44 44) u58 58),(R u120 Z2836 120)⟩,⟨⟨(R u6 Z653 6),Z4079,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1500,Z2339,Z3172⟩,⟨⟨(R Z895 u66 66),Z4153,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1745 u66 66),Z2464,Z3386⟩,⟨Z1057,(R u6 Z1915 6),Z2676,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3746,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1120 7),(R u7 Z1968 7),Z2712⟩,⟨⟨Z548,Z4031,Z548,Z548⟩,Z1379,(R (R Z2219 u105 105) u123 123),(R u120 Z2894 120)⟩,⟨⟨(R u71 Z720 71),Z4102,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1573,Z2369,(R (R Z3260 u123 123) u125 125)⟩,⟨Z942,(R Z1795 u67 67),(R u57 Z2506 57),Z3491⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3787,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1163,Z2005,Z2760⟩,⟨⟨Z578,Z4048,Z578,Z578⟩,Z1415,Z2264,(R u57 Z2928 57)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4121,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u1 Z1659 1),Z2409,(R u120 Z3307 120)⟩,⟨Z986,Z1839,(R Z2590 u113 113),Z3569⟩⟩,⟨⟨⟨Z448,Z3854,Z448,Z448⟩,Z1272,(R u57 Z2070 57),Z2806⟩,⟨⟨Z622,Z4066,Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),Z2311,(R (R (R Z3074 u58 58) u59 59) u188 188)⟩,⟨⟨Z856,Z4139,Z856,Z856⟩,Z1721,Z2430,Z3341⟩,⟨Z1035,Z1883,Z2647,Z3613⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3885,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1334,Z2154,(R u120 Z2840 120)⟩,⟨⟨(R u70 Z668 70),Z4084,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,Z2345,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z902,Z4159,Z902,Z902⟩,Z1752,Z2471,Z3413⟩,⟨(R u6 Z1073 6),(R u6 Z1925 6),(R u120 Z2680 120),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R u120 Z2685 120)⟩,⟨⟨Z507,(R (R Z4019 u32 32) u96 96),Z507,Z507⟩,(R Z1348 u59 59),Z2161,Z2846⟩,⟨⟨(R u70 Z677 70),(R (R Z4090 u32 32) u96 96),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1530 u96 96),Z2356,Z3219⟩,⟨⟨(R Z919 u3 3),Z4167,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1773,Z2485,Z3432⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3760,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),(R u7 Z1978 7),Z2729⟩,⟨⟨Z557,Z4036,Z557,Z557⟩,Z1390,Z2251,(R u120 Z2902 120)⟩,⟨⟨(R u71 Z729 71),Z4108,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1581 u96 96),Z2383,Z3265⟩,⟨Z951,(R Z1820 u44 44),Z2554,Z3512⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3816,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1202 120),(R (R Z2035 u8 8) u56 56),(R Z2776 u56 56)⟩,⟨⟨Z599,Z4053,Z599,Z599⟩,(R Z1423 u96 96),Z2270,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u1 Z802 1),Z4126,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1687 u105 105) u113 113),Z2414,Z3320⟩,⟨Z994,Z1848,(R Z2616 u59 59),Z3577⟩⟩,⟨⟨⟨Z459,Z3874,Z459,Z459⟩,(R Z1292 u58 58),(R u57 Z2080 57),Z2821⟩,⟨⟨(R u6 Z638 6),Z4071,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,(R (R Z2327 u105 105) u125 125),(R u122 Z3090 122)⟩,⟨⟨Z873,Z4145,Z873,Z873⟩,Z1730,Z2449,Z3375⟩,⟨Z1045,Z1892,Z2656,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1097 70),(R u70 Z1950 70),(R u120 Z2691 120)⟩,⟨⟨Z519,Z4023,Z519,Z519⟩,(R (R Z1371 u89 89) u123 123),Z2170,Z2858⟩,⟨⟨(R u7 Z697 7),(R (R Z4094 u32 32) u96 96),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1547,Z2360,(R (R Z3234 u59 59) u61 61)⟩,⟨Z928,Z1778,(R u57 Z2493 57),Z3441⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3776,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1148 71),(R u71 Z1994 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z563,Z4040,Z563,Z563⟩,(R Z1400 u32 32),Z2256,(R u120 Z2907 120)⟩,⟨⟨Z739,Z4113,Z739,Z739⟩,(R Z1585 u96 96),Z2390,(R u120 Z3292 120)⟩,⟨Z978,Z1826,(R Z2565 u58 58),Z3524⟩⟩,⟨⟨⟨Z421,Z3830,Z421,Z421⟩,(R u57 Z1225 57),(R u120 Z2045 120),(R u120 Z2783 120)⟩,⟨⟨Z609,Z4058,Z609,Z609⟩,Z1434,Z2276,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u65 Z824 65),Z4131,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1698,Z2419,Z3327⟩,⟨Z1002,Z1852,Z2630,Z3589⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3878,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1312,Z2124,(R u120 Z2833 120)⟩,⟨⟨(R u6 Z647 6),Z4076,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1490,Z2332,Z3097⟩,⟨⟨Z886,Z4150,Z886,Z886⟩,(R Z1742 u66 66),Z2459,Z3382⟩,⟨(R Z1054 u69 69),(R Z1902 u69 69),Z2663,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3735,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1103 70),(R u7 Z1962 7),Z2700⟩,⟨⟨(R Z526 u67 67),Z4027,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1375,(R (R Z2195 u44 44) u59 59),(R u120 Z2890 120)⟩,⟨⟨(R u7 Z704 7),(R (R Z4099 u32 32) u96 96),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1555 u32 32),Z2365,Z3257⟩,⟨Z935,Z1786,(R u57 Z2502 57),Z3469⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3783,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u71 Z2002 71),Z2753⟩,⟨⟨Z575,Z4045,Z575,Z575⟩,Z1409,Z2260,(R u120 Z2911 120)⟩,⟨⟨Z769,Z4117,Z769,Z769⟩,(R u1 Z1650 1),Z2395,(R u120 Z3298 120)⟩,⟨Z982,Z1833,Z2583,Z3564⟩⟩,⟨⟨⟨Z440,Z3839,Z440,Z440⟩,(R u57 Z1235 57),(R u120 Z2054 120),(R u120 Z2793 120)⟩,⟨⟨Z616,Z4063,Z616,Z616⟩,Z1457,(R Z2301 u61 61),Z3052⟩,⟨⟨Z847,Z4135,Z847,Z847⟩,Z1710,Z2424,Z3335⟩,⟨Z1031,(R Z1875 u5 5),(R (R Z2644 u113 113) u123 123),Z3598⟩⟩,⟨⟨⟨Z484,Z3882,Z484,Z484⟩,Z1325,(R (R Z2141 u44 44) u58 58),(R u120 Z2837 120)⟩,⟨⟨(R u70 Z661 70),Z4080,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1502 u32 32),Z2341,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R Z896 u66 66),Z4155,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1746,Z2466,Z3388⟩,⟨(R u6 Z1063 6),(R u6 Z1918 6),Z2677,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3749,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),(R u7 Z1971 7),Z2713⟩,⟨⟨(R Z551 u44 44),Z4032,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1383,(R (R Z2220 u105 105) u123 123),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z721 71),Z4103,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1575,Z2371,(R Z3261 u125 125)⟩,⟨(R Z945 u67 67),(R Z1797 u67 67),Z2541,Z3500⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3789,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z2011,Z2761⟩,⟨⟨Z579,Z4049,Z579,Z579⟩,Z1416,Z2266,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4122,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1661,Z2410,(R Z3313 u96 96)⟩,⟨Z987,Z1841,Z2594,Z3570⟩⟩,⟨⟨⟨Z450,Z3861,Z450,Z450⟩,Z1274,(R u57 Z2072 57),Z2817⟩,⟨⟨Z625,Z4067,Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),Z2317,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z858,Z4140,Z858,Z858⟩,Z1722,Z2432,Z3351⟩,⟨Z1037,Z1884,Z2649,Z3620⟩⟩,⟨⟨⟨Z501,Z4015,Z501,Z501⟩,Z1336,(R u122 Z2155 122),(R u120 Z2841 120)⟩,⟨⟨(R u70 Z670 70),Z4085,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,Z2346,(R u122 Z3196 122)⟩,⟨⟨Z905,Z4160,Z905,Z905⟩,Z1754,Z2477,Z3415⟩,⟨(R u6 Z1074 6),(R u70 Z1935 70),Z2681,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3715,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1091 70),(R u70 Z1946 70),(R u120 Z2686 120)⟩,⟨⟨Z510,Z4020,Z510,Z510⟩,Z1354,(R u122 Z2162 122),Z2847⟩,⟨⟨(R u70 Z679 70),(R (R Z4091 u32 32) u96 96),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1531 u96 96),Z2357,Z3231⟩,⟨(R Z924 u3 3),Z1774,Z2486,Z3434⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3762,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),(R u71 Z1988 71),Z2736⟩,⟨⟨Z558,Z4037,Z558,Z558⟩,Z1391,Z2253,(R u120 Z2903 120)⟩,⟨⟨(R u71 Z730 71),Z4110,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1582 u96 96),Z2385,Z3267⟩,⟨Z973,(R Z1823 u44 44),Z2557,Z3515⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3817,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1210 u72 72) u96 96),Z2038,(R u120 Z2780 120)⟩,⟨⟨(R Z601 u5 5),Z4055,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1424 u96 96),Z2273,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u1 Z804 1),Z4127,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1693,Z2415,Z3321⟩,⟨Z999,Z1849,(R Z2618 u59 59),Z3579⟩⟩,⟨⟨⟨Z460,Z3875,Z460,Z460⟩,(R Z1293 u58 58),(R u57 Z2081 57),Z2823⟩,⟨⟨(R u6 Z641 6),Z4072,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1486,(R (R Z2328 u105 105) u125 125),(R u122 Z3091 122)⟩,⟨⟨Z875,Z4146,Z875,Z875⟩,Z1731,Z2450,Z3376⟩,⟨Z1048,Z1895,Z2657,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3721,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1099 70),(R u70 Z1951 70),(R u120 Z2692 120)⟩,⟨⟨(R Z521 u67 67),Z4024,(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2191 u44 44) u59 59),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z700 7),(R (R Z4095 u32 32) u96 96),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1549,Z2361,(R Z3236 u59 59)⟩,⟨Z929,Z1780,(R u57 Z2496 57),Z3443⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3778,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1150 71),(R u71 Z1997 71),(R Z2750 u125 125)⟩,⟨⟨Z567,Z4041,Z567,Z567⟩,Z1403,Z2257,(R u120 Z2908 120)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4114,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1640,Z2392,Z3293⟩,⟨Z979,Z1827,(R Z2566 u58 58),Z3545⟩⟩,⟨⟨⟨Z424,Z3833,Z424,Z424⟩,(R u57 Z1226 57),Z2048,(R u120 Z2790 120)⟩,⟨⟨Z610,Z4060,Z610,Z610⟩,(R Z1450 u61 61),Z2283,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u65 Z830 65),Z4132,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1701,Z2420,Z3328⟩,⟨Z1003,Z1860,(R (R Z2641 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨Z474,Z3879,Z474,Z474⟩,(R u122 Z1314 122),Z2126,(R u120 Z2834 120)⟩,⟨⟨(R u6 Z650 6),(R (R Z4077 u32 32) u96 96),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,Z2335,(R Z3103 u123 123)⟩,⟨⟨(R Z892 u66 66),Z4151,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1743 u66 66),(R Z2460 u44 44),Z3384⟩,⟨(R Z1055 u69 69),(R u6 Z1909 6),Z2667,Z3656⟩⟩⟩,⟨⟨⟨⟨Z187,Z3737,Z187,Z187⟩,Z1105,(R u7 Z1965 7),Z2706⟩,⟨⟨Z527,Z4029,Z527,Z527⟩,Z1377,Z2214,(R u120 Z2891 120)⟩,⟨⟨(R u71 Z714 71),(R (R Z4100 u32 32) u96 96),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1571,Z2366,(R (R Z3258 u123 123) u125 125)⟩,⟨Z937,Z1789,(R u57 Z2503 57),Z3470⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3784,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z2758⟩,⟨⟨Z576,Z4046,Z576,Z576⟩,Z1410,Z2261,(R u57 Z2926 57)⟩,⟨⟨Z772,Z4118,Z772,Z772⟩,(R u1 Z1653 1),Z2399,(R u120 Z3301 120)⟩,⟨Z983,Z1837,(R u122 Z2584 122),Z3566⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3840,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1269,(R Z2059 u72 72),(R u120 Z2794 120)⟩,⟨⟨Z618,(R (R Z4064 u32 32) u96 96),Z618,Z618⟩,Z1462,Z2304,Z3070⟩,⟨⟨Z849,Z4137,Z849,Z849⟩,(R Z1716 u2 2),Z2425,Z3337⟩,⟨Z1032,Z1880,(R Z2645 u123 123),Z3602⟩⟩,⟨⟨⟨Z490,Z3883,Z490,Z490⟩,Z1328,(R Z2142 u58 58),(R u120 Z2838 120)⟩,⟨⟨(R u70 Z664 70),Z4082,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1505 u32 32),Z2342,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R Z897 u66 66),Z4156,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1749,Z2467,Z3390⟩,⟨(R u6 Z1067 6),(R u6 Z1923 6),(R u120 Z2678 120),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3756,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1126 7),(R u7 Z1974 7),(R Z2721 u61 61)⟩,⟨⟨(R Z552 u44 44),Z4033,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1384,(R Z2221 u123 123),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z723 71),Z4105,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1576,Z2380,(R Z3262 u123 123)⟩,⟨(R Z947 u67 67),(R Z1798 u67 67),Z2542,Z3501⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3801,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1190,Z2016,Z2762⟩,⟨⟨Z580,(R (R Z4050 u32 32) u96 96),Z580,Z580⟩,Z1417,Z2267,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4123,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u65 Z1670 65),Z2411,Z3317⟩,⟨Z988,Z1842,Z2597,Z3572⟩⟩,⟨⟨⟨Z451,Z3866,Z451,Z451⟩,Z1275,(R u57 Z2074 57),Z2818⟩,⟨⟨(R Z627 u69 69),Z4068,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z860,Z4141,Z860,Z860⟩,Z1724,Z2433,Z3353⟩,⟨Z1039,Z1886,Z2650,Z3629⟩⟩,⟨⟨⟨Z503,Z4016,Z503,Z503⟩,(R Z1344 u59 59),(R u122 Z2157 122),Z2843⟩,⟨⟨(R u70 Z673 70),Z4087,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,Z2348,(R u122 Z3203 122)⟩,⟨⟨Z907,Z4161,Z907,Z907⟩,Z1760,Z2482,Z3417⟩,⟨(R u6 Z1076 6),(R u70 Z1938 70),Z2682,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1093 70),(R u70 Z1947 70),Z2689⟩,⟨⟨Z513,Z4021,Z513,Z513⟩,Z1365,(R u122 Z2163 122),Z2849⟩,⟨⟨Z682,(R (R Z4092 u32 32) u96 96),Z682,Z682⟩,(R Z1533 u96 96),Z2358,(R (R Z3232 u59 59) u61 61)⟩,⟨Z925,Z1775,Z2487,Z3437⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3763,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1144 71),(R u71 Z1991 71),Z2742⟩,⟨⟨Z559,Z4038,Z559,Z559⟩,Z1395,Z2254,(R u120 Z2905 120)⟩,⟨⟨(R u71 Z732 71),Z4111,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1583 u96 96),Z2388,Z3270⟩,⟨Z975,(R Z1824 u44 44),(R Z2562 u58 58),Z3517⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3823,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1220 57),Z2042,(R u120 Z2781 120)⟩,⟨⟨(R Z602 u5 5),Z4056,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1427 u96 96),Z2274,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u1 Z811 1),Z4129,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1695,Z2416,Z3323⟩,⟨Z1000,Z1850,(R Z2619 u59 59),Z3582⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3876,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1294 u58 58),(R u57 Z2083 57),Z2824⟩,⟨⟨(R u6 Z642 6),Z4074,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1487,Z2329,(R u122 Z3092 122)⟩,⟨⟨Z876,Z4147,Z876,Z876⟩,Z1733,(R Z2456 u44 44),Z3378⟩,⟨(R Z1051 u69 69),(R Z1900 u69 69),Z2661,Z3651⟩⟩⟩,⟨⟨⟨⟨Z161,Z3722,Z161,Z161⟩,(R u70 Z1100 70),Z1952,Z2693⟩,⟨⟨(R Z522 u67 67),Z4025,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1373 u123 123),(R (R Z2193 u44 44) u59 59),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z701 7),(R (R Z4096 u32 32) u96 96),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1550,Z2362,(R (R Z3237 u59 59) u61 61)⟩,⟨Z931,Z1783,(R u57 Z2497 57),Z3445⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3780,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R u71 Z1999 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z570,Z4042,Z570,Z570⟩,Z1404,Z2258,(R u120 Z2909 120)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4115,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R u1 Z1644 1),Z2393,(R u120 Z3295 120)⟩,⟨Z980,Z1828,(R Z2567 u58 58),Z3546⟩⟩,⟨⟨⟨Z431,Z3835,Z431,Z431⟩,(R u57 Z1229 57),(R u120 Z2049 120),(R u120 Z2791 120)⟩,⟨⟨Z612,Z4061,Z612,Z612⟩,(R Z1451 u61 61),(R Z2297 u61 61),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4133,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1705,Z2421,Z3331⟩,⟨Z1004,Z1869,(R (R Z2642 u113 113) u123 123),Z3593⟩⟩,⟨⟨⟨Z477,Z3880,Z477,Z477⟩,(R Z1316 u89 89),(R (R Z2138 u44 44) u58 58),(R u120 Z2835 120)⟩,⟨⟨(R u6 Z651 6),Z4078,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,Z2336,Z3158⟩,⟨⟨(R Z894 u66 66),Z4152,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1744 u66 66),Z2463,Z3385⟩,⟨(R Z1056 u69 69),(R u6 Z1912 6),(R u120 Z2674 120),Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3739,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1110,(R u7 Z1967 7),Z2707⟩,⟨⟨Z528,Z4030,Z528,Z528⟩,Z1378,(R (R Z2217 u105 105) u123 123),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z717 71),(R (R Z4101 u32 32) u96 96),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1572,Z2368,(R (R Z3259 u123 123) u125 125)⟩,⟨Z939,(R Z1794 u67 67),(R u57 Z2505 57),Z3472⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3786,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1158,(R u71 Z2004 71),Z2759⟩,⟨⟨Z577,Z4047,Z577,Z577⟩,Z1411,Z2262,(R u57 Z2927 57)⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,(R u1 Z1656 1),Z2401,(R u120 Z3304 120)⟩,⟨Z985,Z1838,(R u122 Z2587 122),Z3568⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3841,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1271,(R u57 Z2067 57),Z2804⟩,⟨⟨Z619,Z4065,Z619,Z619⟩,Z1468,Z2306,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z854,Z4138,Z854,Z854⟩,Z1720,Z2427,Z3339⟩,⟨Z1034,Z1881,(R (R Z2646 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨Z493,Z3884,Z493,Z493⟩,Z1330,(R (R Z2143 u44 44) u58 58),(R u120 Z2839 120)⟩,⟨⟨(R u70 Z667 70),Z4083,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,Z2343,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z898,Z4157,Z898,Z898⟩,Z1751,Z2470,Z3412⟩,⟨(R u6 Z1071 6),(R u6 Z1924 6),(R u120 Z2679 120),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3758,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1129 7),(R u7 Z1976 7),(R Z2722 u61 61)⟩,⟨⟨(R Z553 u44 44),Z4034,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1385,(R (R Z2222 u105 105) u123 123),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z726 71),Z4106,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1578,Z2381,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z949 u67 67),Z1799,Z2547,Z3508⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3803,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u120 Z1193 120),Z2022,Z2770⟩,⟨⟨Z590,Z4051,Z590,Z590⟩,Z1421,Z2268,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z792,Z4124,Z792,Z792⟩,(R u65 Z1673 65),Z2412,Z3318⟩,⟨Z989,Z1843,Z2600,Z3574⟩⟩,⟨⟨⟨Z453,Z3868,Z453,Z453⟩,Z1277,(R u57 Z2076 57),Z2819⟩,⟨⟨(R Z628 u69 69),Z4069,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R Z2324 u105 105),(R (R (R Z3078 u44 44) u58 58) u188 188)⟩,⟨⟨Z863,Z4142,Z863,Z863⟩,Z1725,Z2434,Z3372⟩,⟨Z1041,Z1889,Z2651,Z3632⟩⟩,⟨⟨⟨Z504,Z4017,Z504,Z504⟩,(R Z1345 u59 59),(R u122 Z2159 122),Z2844⟩,⟨⟨(R u70 Z674 70),Z4088,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1528 u96 96),Z2351,(R Z3208 u125 125)⟩,⟨⟨Z913,Z4165,Z913,Z913⟩,Z1763,Z2483,Z3427⟩,⟨(R u6 Z1077 6),(R u70 Z1940 70),Z2683,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455914 ok2455914)
