import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1866941 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4094074909) (lf 62129454227529) (lf 139650460008506)) (node (lf 47830433718291) (lf 119311039013063) (lf 140204578824415) (lf 47830433718291)) (node (lf 11208532131) (lf 1540282755513507910) (lf 3424597) (lf 11208532131)) (node (lf 12550856883) (lf 139103322218709) (lf 12215001142) (lf 12550856883))) (node (node (lf 1122439) (lf 69823216705591) (lf 139104396091565) (lf 131955623329876)) (node (lf 7969822186296669536392) (lf 13758980293) (lf 1024097) (lf 7969822186296669536392)) (node (lf 127004935774371) (lf 48934106603593) (lf 3342691) (lf 127004935774371)) (node (lf 846777897163456660) (lf 123710025195735) (lf 10201366552) (lf 846777897163456660))) (node (node (lf 1433735) (lf 614467) (lf 132507192107217) (lf 139652607492186)) (node (lf 10537361557) (lf 14966972619) (lf 3211535) (lf 10537361557)) (node (lf 102816082665643) (lf 136904298930329) (lf 14228168788) (lf 102816082665643)) (node (lf 3825655849) (lf 8265145767599913156766) (lf 131952670539816) (lf 3825655849))) (node (node (lf 12013707411) (lf 954875284611965060) (lf 136904768684216) (lf 138553901154406)) (node (lf 12819095703) (lf 14698602707) (lf 3424567) (lf 12819095703)) (node (lf 12819243183) (lf 9224371956382669815962) (lf 12214919222) (lf 12819243183)) (node (lf 1414164371881812010) (lf 843877) (lf 109963377180726) (lf 1414164371881812010)))) (node (node (node (lf 1335443) (lf 139100906021045) (lf 136905372803303) (lf 123158724870216)) (node (lf 100615985488019) (lf 8560226109437932765320) (lf 140204511707326) (lf 100615985488019)) (node (lf 801734203301724323) (lf 119311441748167) (lf 3408215) (lf 801734203301724323)) (node (lf 12550824083) (lf 139103053717661) (lf 819217) (lf 12550824083))) (node (node (lf 40134926082057) (lf 105015911309471) (lf 138554371571884) (lf 119861129461846)) (node (lf 50031738724379) (lf 14832771277) (lf 3227907) (lf 50031738724379)) (node (lf 127005875298467) (lf 53332287332425) (lf 3187075) (lf 127005875298467)) (node (lf 1396146674501730326) (lf 123710025162959) (lf 16644243480) (lf 1396146674501730326))) (node (node (lf 1695919) (lf 14161600707) (lf 1085498367919587504) (lf 131956428636256)) (node (lf 12684894365) (lf 16040845519) (lf 3522841) (lf 12684894365)) (node (lf 102266259734699) (lf 1794139) (lf 1089636) (lf 102266259734699)) (node (lf 3825639449) (lf 53332555735073) (lf 102266661453876) (lf 3825639449))) (node (node (lf 12013756563) (lf 127007486189767) (lf 17114816731) (lf 16912449642)) (node (lf 1318945) (lf 14698569875) (lf 3359035) (lf 1318945)) (node (lf 16040452267) (lf 68725718605909) (lf 15033171975) (lf 16040452267)) (node (lf 105015911276699) (lf 843811) (lf 12214632502) (lf 105015911276699)))) (node (node (node (lf 73733) (lf 139100905971869) (lf 136904835915945) (lf 138551887888456)) (node (lf 7896026202252887867526) (lf 120410416455883) (lf 8523849841) (lf 7896026202252887867526)) (node (lf 55528894308389) (lf 118211661586583) (lf 3539287) (lf 55528894308389)) (node (lf 1387141674337476628) (lf 9298167940976408625308) (lf 92369177608216) (lf 1387141674337476628))) (node (node (lf 7379454313395251101828) (lf 140200551833775) (lf 132507192058031) (lf 14362165334)) (node (lf 120409073885339) (lf 15906611405) (lf 3547567) (lf 120409073885339)) (node (lf 101716705222823) (lf 136903762043093) (lf 3359103) (lf 101716705222823)) (node (lf 105015777091735) (lf 140202833862815) (lf 100066832859176) (lf 105015777091735))) (node (node (lf 663569) (lf 46734412161093) (lf 2056403) (lf 15435874404)) (node (lf 14832607389) (lf 132506252353743) (lf 3375413) (lf 14832607389)) (node (lf 15906250925) (lf 122610379350171) (lf 16107217008) (lf 15906250925)) (node (lf 136901614297257) (lf 123709890961617) (lf 123157382692916) (lf 136901614297257))) (node (node (lf 46732801122323) (lf 7896134315035445444742) (lf 1711436585126035516) (lf 139654083887216)) (node (lf 123705863954589) (lf 1531272257522401300) (lf 3440961) (lf 123705863954589)) (node (lf 3288719401) (lf 123709890977997) (lf 15436144742) (lf 3288719401)) (node (lf 9224227824150619963546) (lf 131407277777063) (lf 138550679928886) (lf 9224227824150619963546)))) (node (node (node (lf 1351813) (lf 4228341815) (lf 136904835670185) (lf 123159530176596)) (node (lf 84628054252200188107210760) (lf 119860593524939) (lf 1040497) (lf 84628054252200188107210760)) (node (lf 56628540153895) (lf 999917878962077846) (lf 3342685) (lf 56628540153895)) (node (lf 846777897163571364) (lf 69825498701911) (lf 116558433779736) (lf 846777897163571364))) (node (node (lf 1679533) (lf 1144019321196298398) (lf 140203773452463) (lf 139652339056726)) (node (lf 837756402579759250) (lf 14027448519) (lf 3178765) (lf 837756402579759250)) (node (lf 58827831877675) (lf 136904298930389) (lf 11275378728) (lf 58827831877675)) (node (lf 1515577) (lf 140202699612319) (lf 117659019165736) (lf 1515577))) (node (node (lf 1712273) (lf 117111747289283) (lf 136904835801273) (lf 16912449636)) (node (lf 14966595743) (lf 14430150867) (lf 3506485) (lf 14966595743)) (node (lf 4228243495) (lf 8191345281055680184474) (lf 17046741118) (lf 4228243495)) (node (lf 136901614182553) (lf 1013431976714764448) (lf 16644472884) (lf 136901614182553))) (node (node (lf 6641530511650192507012) (lf 99135754527523827993837576) (lf 1139548160517701820) (lf 6641530511650192507012)) (node (lf 1008894837687255184) (lf 972894631594852500) (lf 3457353) (lf 1008894837687255184)) (node (lf 12282405043) (lf 139103053766869) (lf 16912539772) (lf 12282405043)) (node (lf 4094124085) (lf 1071984270166769830) (lf 119859250413626) (lf 4094124085))))) (node (node (node (node (lf 1204359) (lf 8389107765) (lf 62129454227497) (lf 116561655005256)) (node (lf 30238650343447) (lf 128107132035269) (lf 140204578824383) (lf 30238650343447)) (node (lf 11476967587) (lf 1540282755513507862) (lf 3490133) (lf 11476967587)) (node (lf 12282388643) (lf 139103322218701) (lf 14227767313) (lf 12282388643))) (node (node (lf 1237127) (lf 69823216672815) (lf 138554573168844) (lf 16644735060)) (node (lf 7969822190145161576584) (lf 14832738507) (lf 925793) (lf 7969822190145161576584)) (node (lf 127005338443943) (lf 48934106603545) (lf 3482023) (lf 127005338443943)) (node (lf 1499191) (lf 123710025195727) (lf 126454038577176) (lf 1499191))) (node (node (lf 1695879) (lf 13356277955) (lf 132507192107185) (lf 15033204832)) (node (lf 12684861595) (lf 16040714443) (lf 3490067) (lf 12684861595)) (node (lf 102815948431523) (lf 136903761928345) (lf 15033171973) (lf 102815948431523)) (node (lf 3825655833) (lf 9371954918371161194654) (lf 138549740404776) (lf 3825655833))) (node (node (lf 14161191059) (lf 1630279) (lf 17114833147) (lf 139653412798566)) (node (lf 14966579351) (lf 14430134467) (lf 3473719) (lf 14966579351)) (node (lf 16040468655) (lf 1810525) (lf 13422878792) (lf 16040468655)) (node (lf 1414164371881811994) (lf 876645) (lf 116560447045686) (lf 1414164371881811994)))) (node (node (node (lf 1597587) (lf 139100906021037) (lf 132506789404873) (lf 13422592072)) (node (lf 118209782210711) (lf 58829979623499) (lf 140204511576254) (lf 118209782210711)) (node (lf 1351717) (lf 122610110881991) (lf 3424599) (lf 1351717)) (node (lf 6863008549520194945170) (lf 9298167940976811344076) (lf 1187940) (lf 6863008549520194945170))) (node (node (lf 79791760605864921497911300) (lf 140200551866551) (lf 1957999) (lf 123159664394326)) (node (lf 50031738740763) (lf 15906513101) (lf 3326211) (lf 50031738740763)) (node (lf 127005875364007) (lf 53332287332377) (lf 3219847) (lf 127005875364007)) (node (lf 11437260579666835849238) (lf 140202833862871) (lf 138548666662936) (lf 11437260579666835849238))) (node (node (lf 927837191354318982) (lf 14161633475) (lf 1085498367919390896) (lf 16644833376)) (node (lf 14832378013) (lf 1712209) (lf 3162395) (lf 14832378013)) (node (lf 12684992683) (lf 1558297154291458122) (lf 15436128358) (lf 12684992683)) (node (lf 31339638497305) (lf 106389051217826615441096736) (lf 116560312827956) (lf 31339638497305))) (node (node (lf 14161240211) (lf 127007486173379) (lf 17114816699) (lf 17046683754)) (node (lf 2214830105) (lf 8043744303020015894674) (lf 3391803) (lf 2214830105)) (node (lf 12819226791) (lf 68725718605901) (lf 15033491552) (lf 12819226791)) (node (lf 7010609527555859234970) (lf 876611) (lf 126456051843126) (lf 7010609527555859234970)))) (node (node (node (lf 565253) (lf 851282596235411612) (lf 128108608430249) (lf 139651399532616)) (node (lf 7896026205551422750854) (lf 120410282221763) (lf 8523849825) (lf 7896026205551422750854)) (node (lf 774711505958748292) (lf 999917878962176198) (lf 3359067) (lf 774711505958748292)) (node (lf 1387139475112755220) (lf 1826911) (lf 98966247473176) (lf 1387139475112755220))) (node (node (lf 9887797121271134814212) (lf 140200551833759) (lf 140203907735759) (lf 131955757547606)) (node (lf 120407194820755) (lf 5436465227) (lf 3383707) (lf 120407194820755)) (node (lf 101716168335497) (lf 136904298930391) (lf 3383707) (lf 101716168335497)) (node (lf 101717107859607) (lf 122610245099727) (lf 102265856147496) (lf 101717107859607))) (node (node (lf 1187977) (lf 55531042054213) (lf 2056371) (lf 868452)) (node (lf 10805829787) (lf 132506252353741) (lf 3391797) (lf 10805829787)) (node (lf 12684992677) (lf 122610245066907) (lf 2031749) (lf 12684992677)) (node (lf 136901614297241) (lf 123709890961569) (lf 12080414772) (lf 136901614297241))) (node (node (lf 29139004497941) (lf 8486430125394151096454) (lf 139105000063196) (lf 16913465468)) (node (lf 123705863954585) (lf 121510599237829) (lf 3547567) (lf 123705863954585)) (node (lf 132503030849709) (lf 139103322218715) (lf 1106026) (lf 132503030849709)) (node (lf 9224218816401005428890) (lf 131407143297191) (lf 139650191573046) (lf 9224218816401005428890)))) (node (node (node (lf 1613957) (lf 8523341883) (lf 1080992019110232232) (lf 14227898452)) (node (lf 84628054252200188107194376) (lf 5436448843) (lf 1040481) (lf 84628054252200188107194376)) (node (lf 56628540137507) (lf 999917328870719638) (lf 3408225) (lf 56628540137507)) (node (lf 846777897163571348) (lf 69825364451415) (lf 117657945423896) (lf 846777897163571348))) (node (node (lf 918828892453732484) (lf 1144019321196232862) (lf 1080995317645164718) (lf 123159932829786)) (node (lf 981871590655615122) (lf 14966989007) (lf 3244301) (lf 981871590655615122)) (node (lf 58827831861283) (lf 136903762026697) (lf 12080685108) (lf 58827831861283)) (node (lf 3825655861) (lf 140202699579599) (lf 119858042454056) (lf 3825655861))) (node (node (lf 1234000593027235859) (lf 918844288368394372) (lf 16712007896) (lf 17046683748)) (node (lf 10671579287) (lf 14698586323) (lf 3522869) (lf 10671579287)) (node (lf 7449468967) (lf 9224371956933029675162) (lf 10201653272) (lf 7449468967)) (node (lf 833265998702641304) (lf 1013431976714698912) (lf 138550545711156) (lf 833265998702641304))) (node (node (lf 7822122132367603810436) (lf 99135754527527676485861384) (lf 139104060407996) (lf 7822122132367603810436)) (node (lf 2885984291) (lf 990909030104334484) (lf 3244369) (lf 2885984291)) (node (lf 12550840499) (lf 121510733455517) (lf 17046757502) (lf 12550840499)) (node (lf 33539064504349) (lf 127558852591782) (lf 12483067962) (lf 33539064504349))))) (node (node (node (node (lf 1335431) (lf 103916399665325) (lf 57731139051561) (lf 117661166649416)) (node (lf 47832447000599) (lf 128107668906181) (lf 140203773386943) (lf 47832447000599)) (node (lf 11476983971) (lf 1540279456911376406) (lf 3539285) (lf 11476983971)) (node (lf 12282388627) (lf 139103322218653) (lf 15033171985) (lf 12282388627))) (node (node (lf 1368199) (lf 69823216672799) (lf 138554573168812) (lf 138552693194836)) (node (lf 7969822190145161560200) (lf 15906480331) (lf 3162371) (lf 7969822190145161560200)) (node (lf 127005875314855) (lf 53332287348761) (lf 3252619) (lf 127005875314855)) (node (lf 1396149973103861798) (lf 140202833862875) (lf 10201415704) (lf 1396149973103861798))) (node (node (lf 1433759) (lf 13624713411) (lf 132507192074449) (lf 126458870415456)) (node (lf 14832345243) (lf 14966972615) (lf 3375385) (lf 14832345243)) (node (lf 102816082649251) (lf 9150593986187843240136) (lf 15033475168) (lf 102816082649251)) (node (lf 31339772715033) (lf 9371954918370892693662) (lf 139649252048936) (lf 31339772715033))) (node (node (lf 10403111059) (lf 56630687899719) (lf 16980599003) (lf 16107044970)) (node (lf 14966841503) (lf 14430134419) (lf 3506487) (lf 14966841503)) (node (lf 11745452199) (lf 53332555817045) (lf 14227767303) (lf 11745452199)) (node (lf 105016045559963) (lf 876647) (lf 119858981978166) (lf 105016045559963)))) (node (node (node (lf 1597603) (lf 139100906021021) (lf 132506789404841) (lf 13422641224)) (node (lf 6715326495144419672198) (lf 58829979639883) (lf 140203706269886) (lf 6715326495144419672198)) (node (lf 29139809902627) (lf 122609976631495) (lf 3473751) (lf 29139809902627)) (node (lf 1482805) (lf 8265136760400524181660) (lf 1187946) (lf 1482805))) (node (node (lf 6198790635083801870468) (lf 140200551866543) (lf 140203907735783) (lf 14362116182)) (node (lf 50031738707987) (lf 14832738501) (lf 3416479) (lf 50031738707987)) (node (lf 6715398561535624495238) (lf 48933972287513) (lf 3391869) (lf 6715398561535624495238)) (node (lf 101717107957927) (lf 123710025162911) (lf 139648178307096) (lf 101717107957927))) (node (node (lf 139273) (lf 945866985711370435) (lf 1085498367650955440) (lf 138553498501216)) (node (lf 12684861589) (lf 101553901283135817486237712) (lf 3211553) (lf 12684861589)) (node (lf 15906218155) (lf 12765570287955624935450) (lf 868357) (lf 15906218155)) (node (lf 3825541145) (lf 123710025179345) (lf 117659824472116) (lf 3825541145))) (node (node (lf 1220629) (lf 127008023044291) (lf 16846119099) (lf 16644964464)) (node (lf 6509830169) (lf 1531274456747122756) (lf 3440955) (lf 6509830169)) (node (lf 16040452263) (lf 105181121531399715726917660) (lf 819207) (lf 16040452263)) (node (lf 9224227824150620029098) (lf 13060772241828668260386) (lf 12214681654) (lf 9224227824150620029098)))) (node (node (node (lf 1122437) (lf 1135011022429847708) (lf 136905372803273) (lf 117661971955796)) (node (lf 1253401) (lf 120410416439491) (lf 1040509) (lf 1253401)) (node (lf 810742502202318980) (lf 999917878962176150) (lf 3391835) (lf 810742502202318980)) (node (lf 103916265447573) (lf 53332690034775) (lf 100065759117336) (lf 103916265447573))) (node (node (lf 1417373) (lf 860289795624386718) (lf 140203907735727) (lf 16644751446)) (node (lf 120409073901723) (lf 7449731147) (lf 3178761) (lf 120409073901723)) (node (lf 128105521160357) (lf 136903762043081) (lf 3441023) (lf 128105521160357)) (node (lf 828762948696850582) (lf 140202699612375) (lf 109962437656616) (lf 828762948696850582))) (node (node (lf 1319057) (lf 97926681079912863791333380) (lf 1728691) (lf 16107044964)) (node (lf 10805829783) (lf 8265082710607389065360) (lf 3424565) (lf 10805829783)) (node (lf 15906218149) (lf 122610245001371) (lf 16912449541) (lf 15906218149)) (node (lf 136901614280873) (lf 1013431976714764496) (lf 12080463924) (lf 136901614280873))) (node (node (lf 46732801155093) (lf 1646665) (lf 139105000063164) (lf 17047683198)) (node (lf 725166411895472272) (lf 990910679573217476) (lf 3342661) (lf 725166411895472272)) (node (lf 132503030849705) (lf 123709890977949) (lf 16107233392) (lf 132503030849705)) (node (lf 9224227823600260169882) (lf 130857454854342) (lf 109963645616186) (lf 9224227823600260169882)))) (node (node (node (lf 73735) (lf 4228309023) (lf 68726792478797) (lf 126458065109076)) (node (lf 101715631349911) (lf 6241755205) (lf 8389533793) (lf 101715631349911)) (node (lf 56628540203047) (lf 1777753) (lf 3440993) (lf 56628540203047)) (node (lf 828761849185206420) (lf 69825364451407) (lf 119856968712216) (lf 828761849185206420))) (node (node (lf 9961593105864873607174) (lf 1144019320927797406) (lf 1144046262788145326) (lf 14630551642)) (node (lf 6241361947) (lf 16040730831) (lf 3326221) (lf 6241361947)) (node (lf 10994736874783114616866) (lf 136903762026649) (lf 12214902838) (lf 10994736874783114616866)) (node (lf 31339772813353) (lf 140202699579551) (lf 11275108392) (lf 31339772813353))) (node (node (lf 10134659219) (lf 954873085387358340) (lf 16712007864) (lf 15435907174)) (node (lf 12819095707) (lf 14295916739) (lf 3359031) (lf 12819095707)) (node (lf 7449600047) (lf 9224371956933029609626) (lf 11275395112) (lf 7449600047)) (node (lf 1116994424628740264) (lf 1013431976446263456) (lf 139650057355316) (lf 1116994424628740264))) (node (node (lf 1237015) (lf 119310502125765) (lf 2089087) (lf 1237015)) (node (lf 319523) (lf 990910679573102740) (lf 3375445) (lf 319523)) (node (lf 12148170915) (lf 139103053766861) (lf 10201735192) (lf 12148170915)) (node (lf 68723570860085) (lf 1071984270166769830) (lf 12483117114) (lf 68723570860085))))) (node (node (node (node (lf 1597575) (lf 103916399665309) (lf 62129453998121) (lf 119860189937736)) (node (lf 47832447049751) (lf 8560262142083443769540) (lf 140204511707358) (lf 47832447049751)) (node (lf 12013854883) (lf 122610110882003) (lf 3359063) (lf 12013854883)) (node (lf 12550824099) (lf 139103053717709) (lf 15033573472) (lf 12550824099))) (node (node (lf 1630343) (lf 105015911309487) (lf 131957301805228) (lf 139652204838996)) (node (lf 1269787) (lf 14027432133) (lf 3195139) (lf 1269787)) (node (lf 127005338427555) (lf 48934106505241) (lf 3449251) (lf 127005338427555)) (node (lf 1396149973103861782) (lf 123710025195679) (lf 131951596797976) (lf 1396149973103861782))) (node (node (lf 1695903) (lf 13624729795) (lf 1085498367919587536) (lf 15033253984)) (node (lf 10805813397) (lf 16040714439) (lf 3490073) (lf 10805813397)) (node (lf 95669055742114) (lf 8265118743802991411352) (lf 819205) (lf 95669055742114)) (node (lf 3825639465) (lf 1843297) (lf 100067638165556) (lf 3825639465))) (node (node (lf 14161207443) (lf 127007083520195) (lf 16980598971) (lf 2031722)) (node (lf 8191210140627843104918) (lf 14698569923) (lf 3522871) (lf 8191210140627843104918)) (node (lf 12819226795) (lf 51133398294605) (lf 14228185172) (lf 12819226795)) (node (lf 103916399648923) (lf 843843) (lf 123157516910646) (lf 103916399648923)))) (node (node (node (lf 873787397950718084) (lf 139100905971885) (lf 136904835915977) (lf 131954818023496)) (node (lf 7895918115861830975622) (lf 58829979607107) (lf 1148555359906676926) (lf 7895918115861830975622)) (node (lf 29140078370853) (lf 122609976631447) (lf 3490135) (lf 29140078370853)) (node (lf 1387141674337476644) (lf 9298167940976811344028) (lf 16912449553) (lf 1387141674337476644))) (node (node (lf 7379382255801213173892) (lf 140200551866527) (lf 132507192058063) (lf 126458199326806)) (node (lf 10404224882845128286226) (lf 15906480325) (lf 3514795) (lf 10404224882845128286226)) (node (lf 1384489) (lf 53332287234073) (lf 3416479) (lf 1384489)) (node (lf 105015777091751) (lf 140202833862863) (lf 98967321215016) (lf 105015777091751))) (node (node (lf 270353) (lf 46734143692867) (lf 1085497268139327664) (lf 139653010145376)) (node (lf 14832345237) (lf 132505178595529) (lf 3244331) (lf 14832345237)) (node (lf 12685025453) (lf 1558297154291458074) (lf 1089642) (lf 12685025453)) (node (lf 136901614297269) (lf 123710025179297) (lf 119858847760436) (lf 136901614297269))) (node (node (lf 29138736029715) (lf 127008023109831) (lf 1144052860663316666) (lf 138554572243056)) (node (lf 87046200935750735069642768) (lf 1531274456747122708) (lf 3350935) (lf 87046200935750735069642768)) (node (lf 16040583343) (lf 123709890978005) (lf 1106020) (lf 16040583343)) (node (lf 9224227824150620029082) (lf 131407277777095) (lf 16644489270) (lf 9224227824150620029082)))) (node (node (node (lf 1220741) (lf 1564735) (lf 136905372803241) (lf 119860995244116)) (node (lf 84628054252200188107210772) (lf 113263389532354) (lf 8523751521) (lf 84628054252200188107210772)) (node (lf 1368103) (lf 972895731106496662) (lf 3440987) (lf 1368103)) (node (lf 101716973625493) (lf 69825498701915) (lf 109961363914776) (lf 101716973625493))) (node (node (lf 1679517) (lf 1144019321196298414) (lf 140203773452495) (lf 138552827412566)) (node (lf 120409073868947) (lf 14027448523) (lf 3227913) (lf 120409073868947)) (node (lf 8560081976655523119240) (lf 136903762043033) (lf 10201636888) (lf 8560081976655523119240)) (node (lf 855784546461073558) (lf 140202699612367) (lf 116559507521576) (lf 855784546461073558))) (node (node (lf 1450129) (lf 117111478853827) (lf 16778936498) (lf 2031716)) (node (lf 12819112095) (lf 8855378520966094717072) (lf 3473717) (lf 12819112095)) (node (lf 15906349229) (lf 9224371956933029675210) (lf 16912523388) (lf 15906349229)) (node (lf 136901614280857) (lf 8302034753247350751392) (lf 131953475846196) (lf 136901614280857))) (node (node (lf 46732801187861) (lf 99135754491495030974873608) (lf 139104999932092) (lf 139654889193596)) (node (lf 1008894837821505680) (lf 990910679573217428) (lf 3375433) (lf 1008894837821505680)) (node (lf 797232803100295312) (lf 121510733455565) (lf 2031751) (lf 797232803100295312)) (node (lf 1548349) (lf 130857454854310) (lf 116560715481146) (lf 1548349)))) (node (node (node (lf 319495) (lf 8523341879) (lf 139104396091597) (lf 14227947604)) (node (lf 119309428007063) (lf 14027432139) (lf 1024113) (lf 119309428007063)) (node (lf 96218610196643) (lf 53332287348821) (lf 3514795) (lf 96218610196643)) (node (lf 846776247694688404) (lf 69825364451359) (lf 123155503644696) (lf 846776247694688404))) (node (node (lf 1302663) (lf 11806195463340117327904) (lf 1974385) (lf 14630600794)) (node (lf 10805813403) (lf 13893198023) (lf 3162383) (lf 10805813403)) (node (lf 96218878664867) (lf 136904298930377) (lf 13422862408) (lf 96218878664867)) (node (lf 31339772813337) (lf 9371954918371161194702) (lf 11275157544) (lf 31339772813337))) (node (node (lf 10403094675) (lf 954875284410613892) (lf 16711876792) (lf 131956831289446)) (node (lf 14966579355) (lf 14295916691) (lf 3408183) (lf 14966579355)) (node (lf 11879702695) (lf 9224362949183415074970) (lf 12080701492) (lf 11879702695)) (node (lf 1531963) (lf 1013430876934635680) (lf 102266795671606) (lf 1531963))) (node (node (lf 30238247673875) (lf 128106595147973) (lf 1720444884026638398) (lf 30238247673875)) (node (lf 352291) (lf 1761367) (lf 3391829) (lf 352291)) (node (lf 12148170899) (lf 139103053766813) (lf 12080783412) (lf 12148170899)) (node (lf 4094074925) (lf 130857387475110) (lf 138550948364346) (lf 4094074925))))))
set_option maxRecDepth 524288 in
private def p1866941 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x155e32c83e30cd1154e0e9845c8aa30f84317454b87c219122a2c687049a0abc15684728a830f8c323453f87c618fa28ac1f90a2914f629e853f0c760e6c315453f872e0e64314453d8c9e18e41ca86408a77049c1ff45398cba195a29bc40b07e90c5e0138023062d14ce06f80b88a5f19ac1f1865a8787130c1f1802e877f0f0c02383be81c7038c047405381c6024a00ac0530029149601b80b88a43009c01283fe8a3f17a40e985a082a706740cd8153022514560e38111031d09ce236827284cb0c84132400f8aa2003a289c5410a49143e29e852089e7155c28f44ef8a8a1452275c5530a2513262ac850e8987153c27944bd8a7e13ba25dc53b09d5013629b84c88097152c261402f8a9212f2010c5390975005600a8020805b0054016401d802a00ba008c04d003a0042003c00700950016002804a8007000c025400f8aea003a292c567001d14862b0800e8a3f15e400745158ad6003a289c577001d143e2bd800e89e715cc00744ef8ac6003a275c55f001d13262ad800e898715c400744bd8ade003a25dc55d001d0106020800e807f00fc0074027804e003a012c025001d010e021800e8047008c007403389de00ca000c4ef0001046e292811a896f149425b44ab8a5e1452254c52f09d5100e299851287db13cc264405b8a3e016a16bc51f0a1d0b5629083ec80b7130c02d4033897a00ca166c4bb006500062558000823712a4000401f803e046a035c06900d509ce17486ee80e70724039425583061c8a077c0270d19013e02780ee8027004c12a405188c60472015c05105990046008802a84e3114c342405980b21c5200dc01b08050976013827082ef009c139403180360972010c021006103d602c82d480f3016416b4017802e01e203dc01700f5015e02b817680ab015407a402d804200b207cc05501f100be010802e825b009c344408d80460232047c023011d02460118090822b009409640938046024a00cc019022903de02a80f684bf006c12f425b8036096a130c01b04c1044e00c81128e0f0a8438346cd80361b32395c2c905761132293c449057a113a26ac1bf0d0112fe29384d4807b12fc01e4729829a051a0aec3ab0915056e0ae815b03490c061cd8300894f129c0004727820e04140f64725810a1662212c61b07c6187a211c42300721092035c06b08ad1c8e09481b68e4300dc01a842684730b6c1bc84770d960d5c0ab80c30d0e00ea11bc239008a08da38fc085064e0c121c4c389070e00ea38ec383070a00ea38dc0370072084a38cc0e504751c5e0ce8199019a01ea38ac2ab05a907060e0821903490ff620b86dc87771c2c1dd828b08c610b437c8693081212241de830b07fa1ac601286b08e2710d4388c22d09110eee23183bb023905d60ba843508991ab619a86ac8e1f08cc245470d88121c2e32e87008e130b6419882f68e0710b432e870284970d6c1ae824b052d19761f083e30cb914a6061835e897f14a425f4707848a0a5a382c017019a1aba381c42d0e0319441f2c3e50ca51bfe00b801b05f508ae11581b68a03149c28046fd8302115a273c4f309cd1bee03480b88df310b437a46f7801600340c584568deb118c243469b85b20c4a281c5030d360642379c08503861b9410f86e7034d1bc6004800d05d51bbe00580b70da91bb616d84568dd705ec0f746e980ea064a270c52709c11b9e287851f09c909961328253060212e417646e5810a0c0a370c6e103211b8e12982ec8dc3141c26846df85d202e236ec1d508b91b6e09483fe8db304a41fd46d788ca0dcc23b46d5852e0d82369c46308e514ae235848889bb021410c81a6898b102422e40eb89ba14cc262407381d601cc04b44a78a56129a368c07303211b3e03a82f08b1b0e4c1ed458b80ea0bba147c07503210a2e2c683e30b1504ee09c813b069e0d2c05480ad051e0a2c25246cd848a0a8412f46cb85b60d6a362c47708ea0e2435746c38862049c1fb45b584de1b0a214c2b100760e1421444078c860ccc3164403855a097a200c6c5080216d4201860a8803101c20085bc8d9310c422646c58d8a1952363c1cb0052026a362c60f080a17021bec37f06f90b3e21982cf0899148e20583f689f3148c27c46c3885e0fd2360c1d708b915362a383e30a99142e293850a8a0f14cc28346bf85b61af623684568d7702dc0fa46af883e1aba35cc2650601049609283f68d6f0b1c22646b587761ace21b84868d6305ac02544d38a5e134a357c4210075131e28f84c68d5b105422d44cb8a52132a355c21f03490c5622883148a5b14bc29646a9839e117a353c33108b51a9619a845a8d470eac18a44db83a21172258c4b109b512be25785028d430bc434fc1930d3b140c34dc51f09b113fe29784fe8d330ccc22d45318a6614c2274c3b5063512ce25984e88d2f0c0423f850b0a4e14d234ac26307f505e60bc81cf03691a4e204845a8d230d0422f468785461a1a347c2d906620c52344c2c70d111a3621c82c700951a2e090841107f51a260b7804a8d0f0a94239468588aa079c1ad4141828207c208ec433090d046e08d811d098313040004683816e0d6a340c085034d12e625c8506895b12b42698190897312cc27e437d86fa00ea252c0010066129429484b88cff14cc26e467d84a6182233dc2950499130601e84a70a56130233cc12507f5) (ReplayFast.packedGroup 6 0x262264c2e505c613223cec44d088e054402b4113806a044a3cdc2b904b9028600a83450141012e17382e900951a6e198869a8f33118c0ae479788ee11cc3cac41f04211e4e31883e30c5915ae1fb856b07f51e4621c84888e2f0834105803a8287050c0f6428b85161c5a2bec28b0af91036145840c879f0a2c1e7421185160842066c28b019908e61458238800b0a2c00240038516000a003c28b000d0e2614583888e3b0a2c38e470585161c12362c28b0d8910a614584288d5f0a2c357437d85160df2077c28b01dd0076145801c825b0a2c096403b851600ea05dc1f303da037405d426984d20fe23c7c28b0396000c0038005004e0fe2291c42d0a460fd413486b086ef0a2c1bd837700751e3623184650c811d8e145821108ea05540cf44a58516001c25243d987b20f741548078850f0a2c3b141a182ae05540d0402d8516103c1448287068600b2010c28b000e00823c5c2c305c20d8427483570f13031406d47878c961274336478587f60fd40b681148d470ccc351478386ee0d7a3c0c41107ed1dd6005808e891f10e424740db81b61dd23bfc07907a90c4e19983128efb03941fb83f5058a1ac23bdc2a3052d1de601a83908eef011421d477580ca02e2399c28b00061cca3a8c6cd06c20d5c06282ad072115de03a81c90ea103ae0b7843a812f06ec18f808500ea03b434080eb012d0bf617e868089e70a2c0028007000613ca1c7c16d03970a2c2bb41938396064a1c5c38b006e0e3a0c9c40503251b860df86e0843b071c10e41238862048a389c46b0e251dce1458003000e001429046b185161ac22bbc0050aed1dc610181bb031d0c26184845a820304041fd476f8de2115a3b6c075037e06423b5c107022913a617084e88a4710b4291425184a20bb211ec23d020a07d23b4c2e708ad1d9e17480b708da0d6a052c0b703e5028e05b835e81270294051805d0125136e20b84da8ecb002c03d4763840a081c01d450f830e062428747178562034401d458186ae0d6423680d3017e02e22bec40d08ce0e1438e86af041611d2206c46708ee11cc10686ae8247103409183f6858316040028003000e143a071c2db05821b2a033c06701c501362be8005000e000c0264587837606920cec19d00c61c5a1e7c3cf0b0d08461e782108e670f3c39940cd879e03322bbc3cf0aed01061e78040807f0f3c01f4023879e008a021c3cf008500961e78024862f0f3c18b4027879e009a290c3cf0a410e261e783888e3b0f3c38e4717879e1c5a362c3cf0d8910a61e784288d5f0f3c357437d879e0df201dc3cf00751d861f0802e8ebf0abc12d475d818602e205dc0c50175066e0cd819f03aa044a3adc085012d1d6620a833f08b51d5e19f85608eab01d4350475388820f6a181c39b06051d4607680968e9f119c22b474d85c2119422b474b8672117a3a4c463091516361ca83028aeb0fcc18d43058dce0c12271c02909be138c27284ff09f2131c16b82ed0aea02641818363059603a42c6465786461b92177c36905dd08760ff8656821f10341fb40878376087404381a6821b043c0864579840215e22c5c41703b5140e03a83230a06162a0c9c07503251d1e08a83fe844b089404181a68e8b0b6c17d424180fe09023a1c451090d06a603a81a88e830e94245473f875e014213dc3f507f610c408a4193822209ec0c9473d866e1cee0ec845e8dc30c8c03a86e10dc91ce619186f28dd7103c3754737881e0972394c69d05d91bae1f0804a8a9f0c7c37284b90ae115261f184c285830b041af43cf8a920f8c2a740f981f201541e780d70915084610782110075161e11c837908ee11cc105820d055e00ea256c32300ea140c17843df8646162a17ec4ad09bd052e0f7814b03e9036637581f302ce1ca2066c38108e611dc0ab80cd00760aac1ea83df01b20152066c0c9019a0bf2277c587000a000c277401f8cfe069c0d283e700fe020c00f41a983fa0da43334159834e05640d4473580de0642399c005000e008a398c2530cb11cbe1f185a08d43044435046e382221b8a396c39b0c590a3e0e4828e85fb0e0417e83df07b20aec153845b050601e2391c5a10e2b0f8c2d246ff8bd21bbe1f185ec8dc7072c03a86a184a61a82368c66507c61952363c071015a016a34fc2450542096a00bc01705f51a361f085a089ef141c27b46898cbe0f8432a457f848609fc12d44c189820d5a26bc2e9030a115a110c2210d01130606f835e8977060c22b44af82560ffa00bc0c100be005a0fdc1fb0da10ad62bf8003000e001425d4241856a09042604021800a0082252c00509d5043608684a48793152c321427b89b2131c25784d709f201d4195802904a61b8c36383c904f51a1610c85f28ccf140c1774657821e063a2bdc3430ac115e603b81908aef001c00180248aeb00a413d45338cce0f8c32b452985821c1a11cc46506f211dc239815705b61bfc11c8529019a00ec343835f00be14ca294c15705b60de437f846505ee0bec19d82af04b600ec122852887d30f9c1f484c08ae701d434f85718656162a2aec5410c85145e2ae85d289db0f8c335413b89da145c09d81e08adf03441c6456b858e09722b3c1d308bd158e05684a48ac3103c22d44f58bf60f8c2fe40138026000427a455f87c618c22aec3e30ba9156e1f185be8a7f14fc31e455988c6)) (q (ReplayFast.packedGroup 6 0x172c08885b68147127400740318d7e00c423680a303da09c422b41ed806211b435f80a30a520d7c0f38456828717b431886e10b49028e35f803108da012c05181b50542061c0a140a388da14a426080a3030e1c9c0f68145000a0b1416487b4814714a405183c2854311b41ab835b054202c401d46cf816a07d2366c2c505920ffa35fc53305b61ee2020c041008600fc22541e988aa001408f81e88d7b02d41d3835883d31f340024031806211940f484728d07102424b4277805209da018c53300621c2c03cc4090f8d01a603c8047057601a2018c53308d21c2c207869f04b600c401b82ad05b61a0c22b42a7854e1f42342c19f0332075c03d468388aa0d7c26086fa838311a43a0411982320702339c49b0c8d19c634286008cdb0e9c1ac80d307b5188606186fa8a431dcc29d852080bb017401145fd8c4a176c36785aa830b06143d7457f843e177a29cc21b0bf5149634f825b055a0d5a1bdc21b0bf907a61bc801a8307000c05c404b809611b40c182e706f6090c122800d0a661a0c003870b08da1bf432e8457059207a2275c7b704c107a60f48360882b105412d4493886e1c2a1bdc0e506f5124633984a10c9512160bd849087670ecc24d84990c910ece32784a30ce10dd61ba803a874303941d986b1000e05bc1ff42f3819e03440cf425f82de121a11dc64b094619b2035c62109461862025c5330f6e14cc12f804b055a15fc1d082f300d61c3411d8237008e117c21e81af03a20ffc20d43e9892a126c326425f80960ab42bf86828307012c15687c504b501ae03580e5090a0ed41db825f09d501ae23483a105b6012c035800b048a0fa2035c3a105b611a41bd804b00d6124c11a845703060614021449386f61c1c00183e989260d821bdc04701ba1c1c1b0406b80960e84234837b05b60124022870706c201ac05c43a180961b341f4801b00160b9c24983a108ca0d8429280e50d0608ea1d0c04b055a1b341f4801b04c21edc29c86ed07411a0e0b7816b0f6914e6005849305ce11a41b0852581ca12141db84eb8d621ed2249c0c501ba02e2248c287033d06d62368683036a0d5a051c46d05d2028a225c43d0ee50e86248867285ef07e40f14065809208d2025c04b00ca11b43d881e90d7d0a0e00383c2836b1c1c122804280cb01942328472832f1044385406985b60d643df82f680cb01a40cb823b02de05ac03281b5092e0e84024827f8f6a097e13f80e2836b1c340cb8069047605bc0b080650092097c1d0816b0a72102c0da425f8506112a0cbc047032d0196034804b05b60124022816b0e0e0d5c1ac84530f7e019417b41b581c60ffa032c7bf046e019429940e384860972032c709067a11640da8065011d01a602582db01c611a43d880dd04be0edc24286b10a4a01a412187b4854f127c250864880d301040348456850b127c2eb428385060a9c07a425f809611a43d880dd0f7e0b6c1ab82a1048a0a1412d404b84be012c236847280971f3c12f86cd0f860fa4071849309d6012c3dc800705921c2c32ec4110e8d012e249846d03021da4018840f0cba0ba43b0804a8cbb060435e44eb88da1b34341835705ce00c4375802e8927197436687c3092611b427544938926129600184a489d71a0c1ab82e709d5197623686cd0f861c64292c00700060f0a12fc0e30f9e149436687c307d208ec366871904be197238cc3b706ae19d617382e9008519763de8359000e000c3588485005e0ffc32e45258f9e19d423480dd0475097e00380030a4a097a33ac7cf08d21b3438c835889270e8c2498674892319d4248866c8f7f017c3df47d18cde128c32647cf82d605bc1f487b587fe1c2a24bc7b50cee19bc24b864c8f930a0c1538260842b00dc01c821487d309fc121803081c7038c1f487c88f8f1f1c33b84990cdd1f1e3e3852e82cf080c2e940e381c6065c0b38004832f039406e870706b1059e385816f02ce09fc29d416781c61c1c0b780450f920b6c006800904b600dc01c816701720d6429d825d06160bdc29984110032065c22f47cd828a04223e5c22d045e00123e4c00d00621f163e2870a8f8f12443c347c5881e14ca0b3c1670f87039406e835986b211441ae4167800a1ac43e1816708a604223e1c009000a1ac405c816706be115408441e5846608c400240e383ca038c3e0c047009208ea3dfc0c10171038e3df82db03ca011c0048469076e0d5c0718291017203043e08285850a0bda3e0c00d04b51efe0f28049008e1b34004800d04be00dc05c823b0f7b11a41db835c83cb07943ddc70d0a65124e24986728ddb102c38544938926192a0f2c46d030e1bb40f2800d0f7300c43dbc40f0e151ed63da8671092619223dac491093a193a3c3c4950ce107960f283e985b611b4111c18708ad079623681e5074611cc11141e5801a00c412f8285054e07941f4431f8f0e0c7c2cc83250c310c7e18f83230b3d1e1e31586150656166a0f2c46d03ca0a4438b847883cb11b41ae81e508f10fa61ea82238f0e19ca00fc01f04460fa2341c2e90d051ece107842108e91ec616d80e30e0e0d7a2b1c0a90ac51ebe0c1803e8f5b0d942b847ab88c61ea621a84888cf308c411980068827104c133867884d3104c13447a7875e1bd2134c43704d1043e216810e8f4b09b401347a385460a623d0c2c901ca05bc002479f81d2) (q (ReplayFast.packedGroup 6 0xb1416483f5082200cc3e3874f0dfa1daa019c049008e11b422a867506a604a411e4027804e1c2c0198147081210bc16882c3089a111c0a881b507b60f541ac834101a505ce31685e909aa168205ac26f062502c637d861a8067009c236870b028e10240198009001a061c3618005016a11e4170845d08b60cfc1a082ad06de09741fd86d9020a07cc0fa80d703b60f6c1b882868067009c38581470812184c052802501620d6c0b98415048e00ca0b9c40902e60a8c36440338e16051c2048613004e02941ad8273041611b42aa83c706920fd41d183fb086202d422b81810ed6116c15583d3006602440738217092a07fa151c3d108b509ce3d28312828f009c10587c6806719dc2f8821f0065029623680b704e61d9a025c04b0722051c06880a484e70a8c139461385ce0ba4012460387461ac409683f68bfb0b9c020459785d206243a7402787660cac1f44025804a009c1fd435b88da0d5c1ad80b50746091c013458f84d619ea2aac17b08ad0c6e00380050635144e31386130bba17142d685770cb5049e23683f7024e0414367878e897b11b41ff8521020a1b3a1d1c3fb071e0fd21b7c41104ba1a2c1b742c385860afc1fa437b87ee0b1c1fd436f84ba00941fd42fd8dc21b8a0ebc1d70d210aae20b86ea840311b41bd41ff8c4e18e42f985dd0b5a080c17e40338c6e18942aa86770b1e17c42ed85ab05561354191820103fe137c27f836f006617f2155c21f05550dee0c486ba856b0dec329402187460e9c010404d8c4a196430885db0b8615dc2d54021809a008429484bd0a2615dc15a40b1836a02c2156c2d307a20ab2155c6370c4a176c17e85aa841b0d0439d841b08b5082e23683730dae082c106871705561a1c1ed83d50d7a0d0402a431b804e008c18d437f837e1ba2197c44f088e058c02b432b841610341bf86ae86530ca4301832b0b2d0ca6194832f0b3104662f481190b7913ae31384eb0c9d11e61b0877b06b50b060dd81a6832f11b40cb847905261c5a12bc46d0da508ae24f86588397072c00387330582095c115414b8296051a369c3b9045e122a105c46d08e6082c23a402f845a1f2c1178007005d193623487b306fa193436947258b4217a4373c6e50dce137238cc2310f511c2614785ac8df70a3c2d04059889a016422445138006001c28944bd8006001c00284bc8dc707242ca4513800a144a36fc6fb0c7119b60fc828f0a2a1642310c4170dbd183e005800d031502c623680b0874309b41d045d788320d0c33644e38646138a066c3390199170601c876281b305ec06c417982de05e220ac46d082915de19686e28a470cac2bb440b801a1e121e7c40b0a450dd623283ce823b11a408e406988ce01a2187c2db0f05086e0ef821a85170de41ba40a588da02920f3c1e70c41019e187806682af055c14545a7846613ba125c6150b3213742f1415588ca0dcc0aa86d708e6055c38d824b0425064e32a85d70b4e183c0c985c089d713ac32d4707889e149c07a46fb893618aa1ccc3990e711bb6392861480670a7401942fd80ea06fc17e46eb868219b2230c34108c11b860dd81c30b251b7e0ec845c88c3075c23046d5839e117226ec1c309b9030602f80c100f519b60ec846086bb1c6c0ab84268497030c064824b06ba0adc1ed44eb8bba184c2e281930b590a9632d81a18936190a0ccc627093618620aac46506e61b5c2398211054a0aac33684ea80c305540d0806103311b2e23287b306fa1e5a326c79508ed0186030807a805f000c01743e587c20f921b7c64d0b550bd616d836f06720bd2362c2530c2505e6119838f0e6605e2294c0030a51159e1a085668d7f05dc070800b011918c61ab878906c10a5631886810b49019602380648173011c005829501720d822b8c5e70bc6171c2b885948d0711a4163878a89d700dc15884ea8c9b189431b83df0bb5160606b823485470a8c1b04529800a001c017451980160a5a287c047009210cc11a848c89df060c00386d486db08c42444033806614641b644eb86ae1b7c1ae449788ca0de436284730d5e1c1406187b10e890dde00384ee86eb0b6c17a402180060082069c0d3017e0152156c047074e092a00bc2ad06ee005a0fec1fd03c10ab61bb86ca823b0edc08e420b84160df2113c229044e0012052c189014902c6173835b06ae02c4149803a84af060428741b586e20dd2025c0390ef100c601882ad0e1614cc204824506f20dbc12b81b50096122c385853300620ab4122836f06f21a0a20ac2e7000e02d41b043d7808e098606a83d88437086c3384259808e1dda0dac031055a14cc0da84ea848b103c13041b580620dbc1bc8533055a012c0da82a70a5210520dac03106de0de41f44141855a098203cc16902ca0ffa034c20b028100c6018800b05ce0914299819700f20d5c3868069036a095e2348496836b16043e483da80d31c3412282e706ae11a400681b50016160412b8259092e0ce403483d6898319342ed419788ca11e41af84c108ae079c3ae40798062012c03c83b70772001c23486be80f31eec29987b7032e01e420d464d8c2218942e186590c9a064c2d546bf8f221c2a2dbc3e306f718342df86310baa187c2d2837b0ea914a623483b70772122421a800687d30fa433b84a10c9d0dee19083230b2d0a8629c83e306f509c610c85fa83db) (ReplayFast.packedGroup 6 0x7761cd81dc8397067c2428205039506560ca819f041e08440e5c2d3065d06560ca807b019e11ea078c42d0856102422e81b908b60ce419f831d0dba1b5434c8461088207c42be86af070a03c41ed8393039617cc31c85ad0dce18020e5c4f5043611fc29a84e103961bfa0f8c52f03ba125430885ab0b8617c4312821f0cb21014042825309c606aa0f5c42f0f39079e24a85f083bb125431b41cb843606920e3c1470d91070e10381ea8383179c1cb85e4830b126c2f341738ba2179c10f82c082d3105c3534145810a0c942c6411d85e201d431085ac81ef080c0fc86770afa1802077c3290c120cb42cf40dd85860a5a051c3c100060f12029c2b10719010e3e4824d053e0adc14c4017857a0b241ee401588ea11cc1c18210801f072410183690a05001e31386c50cb5000e2348003074a1c2c0da86d1093e000c29983a5002e00940aa8556800b097c0ae4003802e11a400182e1076a121c245816f01ba03dc341811d004a08ea001c469001e0054385814500a6000c1dc81b5054d000e0018007000a0ddc02180a309e5014e3c88439054e014c24340158922003e234801501de05a4385814503ce010c0018007000a003a0b4c01501de11a411d811d0e321292077c46907721c3a00ac0150e1603bc04b410f85020fe204bc55d09461b4200ac23b002a1be4385401584761934385823b076e0ee4252843508d21e440b58217002e0ffc1e7810f04ba07741738015012d059620886dc805b061420982670059057e179868481c318542fb85e30dda0c1412540dd85c211a407080dd02be13a207bc003063502fe13885e8812f192c04b86228127000c04940b782420dea04bc6350bde176404b85a88143186433e86428127001c00280b680a710243be4015802a0ed400b834507720edc234809301ee02fc0638037019602841af851900a5058e1f1860a814b11dc1ae84728017002c05284ee82bf057c1b040b38166174a0afc2bf048e11e206dc0ed03861d6a05cc267049902ce2f4827102e502960598478802f14cc00b833b0063158438540178e160b6c2348017076a1a3c34d826f04da00c4318829708f200dc06d40318e160ed434d826d04de0cc416d84690446029418b40178e1603bc0af80b902d2005c38582db08d200c40e081650a4a002c0068457081607540c5415f8e16057c34980b90d3e1c2c16d8469006207040b1852502a210520e0c0b900621c2c1db83b903e100c601883750845057e38580b902d211640a2825703e102e638580b901df102421680ee817302e417a81c081df0514234848709120ee430140b98e1611a405c811d081210b412b81c681730bd407780b90e1611a416d822302d211640a28257014a057a077c2f502d202e41dc83b708d21c2c22c81c701de0e8a0e3c7110f1d05a638584c502d1060e21c848682d305a43a581c082d31c2c0c183b7077205a4389804282d3060c3a583b9076e1c2c23481690096000a0b4c46905b61c2c111804b07720edc0b4800f801e0dda0dac42d090d060e385846902c60b6c0a2825709161f2c052828281c7104422e40b985160a9a00bc1c70e160b6c23480170d3e06d405c83b70772038c0e58037061e079c0c141cb84b605a421c84ae81731a7c2348525017219e42454017839e074c23482db0e1612ec17a81cb028a079c00b83b902d2000c1bb8043001d005e234870b03ce051416d8017091600e401a85a68397068c3858469028a095c0f381ca83e3038c1d141c788d20b6c37e81c6801f128c00741e784621e420e3c74b08ba1c2c20481c184720a9a0dac2db08d21bf20cbc1c70b21005e16d801682d30edc1dc800682cb090c292414588d20edc35940438812010a093c25d074502e61b08357018a02e2012c03304ae0092021c42d0f1d0096019846d0e16010c1da83b7004a103c0a2812705d2062422b4145801a001412e84390a75049e01980430e160edc236804b0505034e05885d2804b00cc02183b70e16049c0128003045a034a093c187000a1f2c21c8126809708b43c840258066010c1db870b004a10e4116852a804b001c0124043806611b4385816300861acc0024043828a012c385846d0066058c0218282816f15242944043806611b438584370cea010c2c786f50ea1012e385846d0066058c00482e9016e1d9c0018361086e0a4437a804a82c708b4247415f804a0544301848f000d054621b826b07e90516019846d0e160e940e086b300f308b43e580070006130c1f1802e807f011401f8189029500ce013870b00661024195804100f21b0c0a2800480f31c2c013803300f20cac0a2c3a707d101e620480410c0601e4012800301a7034c100407988120104005800702a201a6218814702521132020c2c505920fd2019c02708da1c2c01987c70b2e0104006818708ae1d341a98145008a039421e81270e6e12f2020c70b0f8e165c2fe87c70066009c02083a707650106385846d004e165c3a7815f0082112c0b283c50f4a0e8403c816900d207c41be81630e2d05a6385859706a20d540cb824d055e09120b2c46d06e61b5c38b81e702c70a4c1af415f804a05441d18373048e1b5c0f3835e828b00140a281f50c0605bc207825d0a7505461e287a50745052e0a581f4828f058c0af83f682530f3422d40d382ca05a41fb4033804e11b438580490d9a)))) (q (q (ReplayFast.packedGroup 6 0x84438b814f089e112429383d108561c1c1a1833b05020184385843107f6002c03f84570c261a2c36c81da80ff06b4083818a8017045c00184d705d2002c0d583930a5e11fc29a84e1034a061201cc0d100720e0c1c382a9065e00441fe821280e717742c985cf0b9217342e3839b0dcd01be35183ab0e860fbc18c403787b200dc065877e802b00ac00a406188e615bc23a403f82fa05fc1e1402b875e00aa01ec4630eae1e6419983ab000a01e435a810308c6057419983ab0466117c37a81b1025a0c62015c3b10125009612e879b0d6d007e06b80d5036d006e17282e307850056231801506821bd42458179057a1c8407c83db02ae0e0c0304011804a0e2c0198363003e006c26d80a1007a00442f3862b024207642eb803e802300f40128363071600cc00f801b0142105c26d843f025e01bc18f80730bca171c2ca857100ea0bf4076845b09fa141427f834708060fb428d827501360f2c008802b0bd901ce1b18025071600cc18f81df0dc201cc31485cd0b361eb403a80ed09fa141420183ed0962116c291809b0af20d1c03f808304ea004425a84cb015e0d3a039c025071600cc370831f087e0d8c03985930b9e02140a280ed0a121444285845b09560fb428e834701320f2c13a80110baa00ae25b84fb06960a6c146802a80e70d8c2a7872280df188400d403d804a0d8c1c58033003e006c050841709b604bc0ef85cb0c2e178c3108615037618642c18565063e166437686e501da1424288850b08b612ac1f684e70a3a0d1c06d809900e6021c0ac83cb04ea01bc00884b5099600f405782b3069902861dd8199082e116c18e845d03720eec39e819d09b603042b485430b0a18ec2f3859f0c9e087c05084fd0a6219fc201847f02e61aac112834b01fa056c120403f8c12038c32182650c89006e00d83c909461a2200dc0250716119c20880e308b6076408583470766006c295848b0f2210dc05180df007e061c3b7403f8716119c01f814b04ce11542a2838d0e2e1c8423a401b845e08b404982690d660b1415d81510266006c14441218ba218ac2cf83df0972195a085c0250716119c1d980798d6a01ac117807880d71ad42458791077a024a00fc0250716007c30c8617072e0e543138615077601aa00fc393004a0e2c233801f0dea122c0b7822f01df124c049401f872600941c5803308ce14f400f86410c9e177439e85ad0f5a007628284b107da193c0ce85ad003a148c03e83b309b617cc1bf876d021607dc23a819d082e117432d83e10cc616d4077813102420164264857481df04dc22183f6803f00941c5853d01de0674019846706c6067c1cb839f073a15a42a185850ba206840e0821f0376028427e85050cfe126425882c10b0e192408b8621082e167c00e837f0eda01fc08581f7003e04dc23a864508861e02050c0a105d903be0ce831d0e7603ba0d0c02503a2038c2a58138833f126c31d419d88321a920cdc455033904e632d8643072e18f2030c72100c2109a07fc075065a06f435040bd86821a4a009c431085e024a000c29d03c6078405e80ff0026000408d86b9059a04e416a40cf819e1684191862c832b050c1f185a50e721e4a0a1c5e90bc6177c0fc83e3028501ee23e86df033211f429e807b0e461ce42f3418d8b3616e430286150aee18b20bdc1cf019d040608083d482bf0634199845b029b117c20881da820716041ec40d98466024a058c18d03f2063c058866d03d9033e31687250bf502ee03284890592122a02fc5a30cc618bc30e85eb07321912019c20908ce11dc02f80bb00060de4019405f8412119c23a8477056205ec00480350076036402f85c0806b00d4067819a81770824233847508ee0ac40bd80bb029a0e2401d815f019e040c0cd400587560012040c3650ae5016e056808100de1cd402d84d882d7021426e86e709ca0e4c263879f07b103d602c80f50f39014e3908052822b17cc31c86270b5a180419186e6820b0f541ee81018196015207ac0f50072015a078c67307c60682070c24304f5037601380c78aba030624d852e80f71c8c03d80a78936180203dc31f0a7a1e4c036c6e7093617ca013c40908c21a6436a86dd08b6117418e833f067206e4013800d04f6098c03d806d0afa1b2c0d580e10a7e1e4c297827b04c60e6c180850b0a6a11fc21583f7022e045405382cb038d029e286851109f2139c0d285e90b6217842ca840504a609da036c4090daa1b74013800d00f601b4297407b881210b41fb811502d6071c094848c80db102434c86d508b60ce436e8027001a09ec131833f063a118424a86110b56170c2f886250c6e19640f880290e3e101427b8278804f102422d833f0dba1a6403680270202102436a86dd0d32116c19f827b00db09743cd804903d5009e20486dd0daa09ec204845d0372116c19c86dd0daa1a64230800902fa02441fa83fb085610b4217838f022e0414078819500da0e9c013823700f6067c0fb821501ba031c05380c1035719c410d857e818303040f385f28183069426f84a903c6030430040c7874e0d641e980e6818312542ff407b818201ec06380e680db102422d833908c21b7422e800902fa065434c86d503720cfc18e82eb08ae11bc0e5806d018201ec0e182170a5e14fc0ee847f0a6a140427081ab05de0bc40f8c7310c2106ae2f186ed0355) (q (ReplayFast.packedGroup 6 0xfa200bc699002e0ea41d680930666006c22a8451003a105c08f804108be04d408481e9027e1c74052401d8e1a106c00b83a9075a019c18682e505c6006c29087a104aa00e200bc333002e007434c803b002e0ccc17282e3082e008418c83d70119010600687c680771a641998017029900e6199801d83b6117a00bc333001a006c3858699002e00e4113826f0039005e204801b06660954188808b0db6008c00b82bd020100e620483330f8200de011803581ae0f62016c02d032e164a016c1c9039a16ba011c3d9006e0152010c1770572011c082401d863206c422f401988b6162c22f400d8e161144035801b08a21ad40f2801903b6117c183801903b6117c199845100f206d403f82e100320b6422883c7084a064c00e80a500a6003200ec3c7093a130200cc01b08220c24345401180020332006c4750e360182005c5c70b62178c2ca85770bc1001e00885e480031c34005845b00020ce423180c68003002c22d846300020d04152802d08c614ba000c00b08c600ec005845b00020ccc006846708c6001c0788058802318f430385bb0b9e167407f8616800f116c18e80f10bba18040fc803480030034005845d0372116c2318347002200042ee86390b5a189c00380f709590006008800b08ca116c18e845d0372119c231800109b601cc00e879300320e6c3798142803318fc2f280190bf1007623384650b3216842cd859d07360652000c011001a11740dc82b500021cba00cc221010a139416b83e3060618f2009c18d0b99000622e81b9001a004415a81630016119c22e81b908b60c7400684650022004c00c85470ada16242e9861b0c5a14e431e803900ea07e40588667095a016c000401988ba06e4008800d0b6d004e2e485f70bf616cc3aa85f48023003422d8347004e1c2a006c00b08b60c7422e846708ca118c19a87590a7a00340e780dd02f6017c2ae868d014e01b42a8400d80161d6422e81b908ce1194231800d00821e342ee865b0c9e16b42e280130c4d00363ac845b066a136c028400b80221d64078801d001a1e5c22e800b08b600441a181db084214bc38c805700321c2a009c11101010046009845b08ba00740068797081a00840118341066e074c008852e8047076c02c83470a261cfc011871901b1016619983bb09d5008622d80210666020a010c47d08b600841a08041805a0a92010c04108ba06e4006847703ee1e5c00e801308b60c7420681db056a068c01083e30a8e15b42c485d30c7a186c2fd862d0072147c305805b016212b4281800189a2093c259850700010086009845b00420d1a020c00d081a0a82010c013003a00343cb840d02aa1c2c03480208027116c19c80f1003a00343cb845d0016116c19e81db06720cec21080410cb61c6402b80130e0603d2020c70b07c619ac38c842d0df2010407a402d8936150200ec00d08ee103426d801d0356116c22e81b90c421e5c0fb802d06660ce403d84d10cfe016437780b2805b003423b840d09b600740d5845d0372188422d879703ee00b419a833b0a5e061402c84d100f5016633f8059016500b600586af001a11dc20684db003a06ac11b845b063a11740dc86210f2e032406181f7005a0d1c01a81850e1616d4091809300f6134433f81a7034a01f408b80e706160fea03dc51701a60f8c2d2828f0c3d00d62ee8627000e1c2434e811c805b002c357800d08ee103426d801d046e18843cb80c901861c1424b8169006a0efc16e82df07860244073870b016e049a00ec00d081a136c00586af08ee0324016801c806b0bec37b875e805b00b43a98486805b00ac094817480471eac0158748803b0eec008c0bb00450036005842108520e240068443003a0eec24486f5004a058405180570022136c05d401d801610841c4837d08520074016801109b61884028401d88b60cdc01a800b08420e241be842906c60074016807b014100b6006800b0842015c0a3870a803b1ab41b185dd0c9e189c32085ad0a261eb4050839300390036005842107120df4214836308ba116c18e8035001a188400881d1005a014419a80a1072601ec2ee8627000e007408e407b8272067c1cb854080a314f403d8114805b002c21084290776004c011c0230e06009624480e50de9008e04980a3086a121a009c72b00a10036385800b0842055c35780c508ba003404d8553006a116c065838906fa10a404383470026006638c842d0df20b3c04980e50911004e1a380190a7a0efc1528025013e099c140827d089a1b2400983f30292039c01681090112008a04fc5370026039c0d983fa804b0c7410b81af013e10ac34a802509d9027e087844c810f10841c484290776021a04dc18103de08a40d7801307ed021e19a84eb0107126c03fc2ff00fd003601a845d00161abc06580c508420e241be8429001a076a03fc64707c6101a02cc3e30529003622d831d08ba0cdc2bd809f001a115403f822303121e141e1826304d60164215842d002614f41df80e7042e14bc012c6970f250036012800d08ae09243c24025804a115c378878480ff183c012856b07ea05b43b5403588b61174005842107120df421481570d5e107c0e7803307fa1b0401d83bb01760d1c01a829908aa05f40bf83c30e16038405c403b81ba1c2a01ac76f006900e6396863c801711cc23a80d108ba116c01c81b90076) (ReplayFast.packedGroup 5 0x151c2b68589000e0f1c22d80190d26105c04a86510b7a046426f84e10a5a134c25483e709e21dc410e81fd05ee03ec2b180a9015602b41b584a7023611c426684cf083a013c09e8171047d005600a80030c7a00b4010865908c600142e985470ada162400384f5017e02ec0fc8653014a0d8c09d839309161bd40b780eb046a1d5c01a402d80b2138425f85010042196423180050ba617a40dd85470ada162400384f503f206440c7802d0e7616f408c86510eae00e432980a50c1618b41b183810c3601c403b83eb06420944086402d800a0044069401580361c02002c0050cb20054010c49f0ca9005600386930e01004e029870a800b001c35481d708c60044019861b000a1e6400a848a800b075c008861b0066118c00386a9002605bc00286f5002b0e4c06740138066001c3548463017600040eb802b0dea00dc3ab843a800f000c1e3831d06660ce41a0833f00aa085c385800702ca00fc2318013002a013430584070bd216842de8029010a07140d384e5098e0b5c04c871f0dca03a413183930f0a060c359802d08b2008200ac03f0e16001c0138055067208c40e78014809b0ccc19c8055042e1c2c0038165084a009c19f805f0087157c20086ff010a0f8c30685bf04a607142718680807f1c2c00380270016155a010c65d09060082016c455007e010c1ed81410f460932010c45702a6066c01081130ec9004e0be876e8017127c36840078e16016427a8055067e0d0419c8333063a001c11882330056024c21b86f500a200b4001804d056a002c1f1861b0c7a06a42e9400b8b3a015c2cc400780b21c2c27a8055042e0ccc19c833f0682000c02d80e3000e017c0058013038a06fc2d740138026021415a868109be139428b83e307d613fc269854d0c3616242b685bd07be07ec1bf86c706ce043202dc05900aa0ccc19c834100be1e4c0dc805b09e9017e1a0872280b71bfc10b868109be145c26981f900f5016600d870a80af0f8c2e981a90b41015602a849f0e16156402940558da21c2c216803d091a10241e681c6809711ac389804a80a71e44025c02b0915008e1068022803711ac00d804b005501462088124808311ac389802b090d00f6015848c8023118c008403b88c6122201cc0010079008603183c280130024047400b801617a200dc48b0d66060c1178092801b0f9400683370e76157400d80010da2007434c8001007a106a00ec4990a5d006e2ae800d0042007400d847d0f8d006e01c801b093e19da01cc49f0cc1008605e870a803b197c3378787003702f419b845108b60eac348806f0d6a005e04e83d8801b006c00b800d0765006e00b800d0002))) (q (ReplayFast.packedGroup 4 0x1400386a900061bbc0018009000e00140eb86a908be0754009870b004e13d410c8017002a166c31b80110086109200ac00503ae002427a80070d52004c001870b004e003c1c98014802f001c00480050d52004c0eb80030e16009c007839309ea005424f8632802b1c5437383e3064e1832009c0070061003e2468065006d0016002870a801311ac2958487045a00aa002c0070d260024009800f000a19a2009c4630f4e00941b68092801f0f8c001400980121bbc001400980060024003845b0822156a004c1a300060024007855f0eae001c349845f08b60f1c03783ab001a02d400b815e801f001c2e6869307561bd414285da8013145c00d84f50006002423180010eae02941b1838107c6183430f825306421ca428a40098006001c349855707c6001624f86648007001c00a8003046208cc0158093000a1bd432c8567093e19541688104800b00540018231046603ba001c00300920ebc01e848b0866118c115865480070054009803d000604ac3854003802612341d5862d000a174c00a80030c7a00ec32c81a3000e122422f851f001e186c2b3845b08a6114401e8045036e1dd4004805d04fe0be2009c01308c6196424f87030ca9005600a801900960104219802e803302fc27a8005002a000432c81670ba617a40dd80030c7a) (q (ReplayFast.packedGroup 3 0x74001c0090e16009c00580030e1610e4015800903ae004c0038437004e00dc2458463003613d422f81d503721aa400286110b8618dc2f885ab00520c9c0b540098e16001c004845f08b6000c2408453002610b421c843707e210441ec8093003e03cc0ed40098026000c003870b085a10e421b80530056024c0238034800b00143db8698800b001c0018699000a0eac0048439086e01bc13080928013001c0018699000a117c1d583c7083607540068313058e09640114005875610d4219844501260f7406b80d5062a0572001c007001200140eb86a90026000c1d5848d090e1d0c189800f0a1e0c5401386be8007) (ReplayFast.packedGroup 1 0x5330006155c0028001012d000e0038003092a14ba003c4a10ab900162ab80010da2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866941 : (runProg 5 (evenMask 217) (s1866941,get4 s1866941 0) p1866941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h32 h49 h60 h64 h114 h117 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u49 Z2916 49) 57)
  have u59 := (R u57 (R u49 Z2920 49) 57)
  have u61 := (R u57 (R u49 Z2923 49) 57)
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866941 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1493 32),Z2659,Z4089⟩,⟨Z478,Z1830,Z3251,Z478⟩,⟨(R u65 Z821 65),(R (R Z2191 u41 41) u59 59),Z3710,(R u65 Z821 65)⟩,⟨(R u121 Z1255 121),Z2367,Z3986,(R u121 Z1255 121)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1547,Z2794,Z4119⟩,⟨Z577,(R u70 Z1938 70),(R u64 (R u32 Z3280 32) 64),Z577⟩,⟨Z928,Z2225,Z3774,Z928⟩,⟨(R Z1321 u122 122),Z2409,(R Z4025 u114 114),(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 Z309 71),(R u49 (R u1 Z1659 1) 49),Z2888,Z4139⟩,⟨(R u70 Z664 70),(R u71 Z1999 71),Z3384,(R u70 Z664 70)⟩,⟨Z1032,Z2268,Z3918,Z1032⟩,⟨(R u32 Z1380 32),Z2430,Z4044,(R u32 Z1380 32)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1745 u114 114),(R (R Z3102 u122 122) u123 123),Z4156⟩,⟨(R u71 Z729 71),(R u121 Z2102 121),Z3575,(R u71 Z729 71)⟩,⟨(R u71 Z1144 71),Z2328,Z3950,(R u71 Z1144 71)⟩,⟨(R (R Z1450 u25 25) u61 61),(R u57 (R u49 Z2490 49) 57),Z4065,(R (R Z1450 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1514,Z2678,Z4105⟩,⟨Z512,Z1848,(R (R Z3259 u123 123) u128 128),Z512⟩,⟨(R Z840 u113 113),Z2198,Z3718,(R Z840 u113 113)⟩,⟨(R u121 Z1261 121),Z2374,(R Z4001 u114 114),(R u121 Z1261 121)⟩⟩,⟨⟨Z161,Z1572,(R (R Z2804 u114 114) u117 117),Z4123⟩,⟨Z590,(R u70 Z1946 70),Z3321,Z590⟩,⟨Z939,Z2234,Z3866,Z939⟩,⟨(R (R Z1346 u25 25) u59 59),Z2413,(R Z4029 u60 60),(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z313 71),(R u65 Z1681 65),(R Z2907 u128 128),Z4143⟩,⟨(R u70 Z673 70),(R u71 Z2004 71),Z3439,(R u70 Z673 70)⟩,⟨(R (R Z1054 u69 69) u117 117),Z2276,(R Z3926 u114 114),(R (R Z1054 u69 69) u117 117)⟩,⟨(R u32 Z1387 32),Z2450,Z4049,(R u32 Z1387 32)⟩⟩,⟨⟨(R u65 Z411 65),Z1778,(R u121 Z3143 121),(R Z4160 u117 117)⟩,⟨Z739,(R u121 Z2109 121),Z3589,Z739⟩,⟨(R u71 Z1152 71),Z2335,Z3963,(R u71 Z1152 71)⟩,⟨Z1466,(R u57 (R u49 Z2503 49) 57),(R Z4070 u114 114),Z1466⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1526,Z2682,Z4111⟩,⟨Z524,Z1880,(R u64 Z3266 64),Z524⟩,⟨Z860,Z2211,Z3724,Z860⟩,⟨(R (R Z1292 u25 25) u58 58),Z2381,Z4015,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨Z190,Z1578,Z2839,(R Z4127 u117 117)⟩,⟨Z616,(R u70 Z1951 70),Z3339,Z616⟩,⟨Z982,Z2252,Z3880,Z982⟩,⟨Z1354,Z2418,Z4033,Z1354⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1704,(R u121 Z2940 121),(R Z4147 u114 114)⟩,⟨(R u70 Z679 70),Z2045,Z3563,(R u70 Z679 70)⟩,⟨(R u70 Z1099 70),Z2306,Z3932,(R u70 Z1099 70)⟩,⟨Z1410,Z2472,Z4055,Z1410⟩⟩,⟨⟨Z431,Z1794,(R (R Z3183 u58 58) u61 61),Z4164⟩,⟨Z769,(R (R Z2141 u41 41) u58 58),Z3616,Z769⟩,⟨(R u32 Z1168 32),Z2357,Z3968,(R u32 Z1168 32)⟩,⟨Z1478,Z2627,Z4075,Z1478⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1535 32),Z2693,Z4115⟩,⟨Z552,(R (R Z1902 u69 69) u117 117),(R u64 (R u32 Z3273 32) 64),Z552⟩,⟨Z907,(R Z2221 u123 123),Z3749,Z907⟩,⟨(R Z1317 u122 122),Z2388,Z4021,(R Z1317 u122 122)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1583 u96 96),Z2850,Z4131⟩,⟨(R Z627 u69 69),(R u71 Z1991 71),Z3372,(R Z627 u69 69)⟩,⟨Z1013,Z2261,Z3906,Z1013⟩,⟨Z1375,Z2424,Z4038,Z1375⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1724,Z3098,(R Z4151 u114 114)⟩,⟨(R u71 Z721 71),(R u121 Z2093 121),Z3569,(R u71 Z721 71)⟩,⟨(R u7 Z1127 7),Z2324,Z3938,(R u7 Z1127 7)⟩,⟨Z1421,(R Z2484 u128 128),(R Z4060 u60 60),Z1421⟩⟩,⟨⟨Z468,Z1823,(R Z3209 u122 122),Z468⟩,⟨(R Z791 u96 96),(R Z2167 u122 122),Z3656,(R Z791 u96 96)⟩,⟨(R u121 Z1246 121),Z2361,Z3976,(R u121 Z1246 121)⟩,⟨(R u32 Z1482 32),(R Z2643 u113 113),Z4081,(R u32 Z1482 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1494 32),Z2660,Z4102⟩,⟨Z480,Z1837,Z3252,Z480⟩,⟨(R u65 Z824 65),(R (R Z2193 u41 41) u59 59),Z3713,(R u65 Z824 65)⟩,⟨(R u121 Z1257 121),Z2369,Z3993,(R u121 Z1257 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1552,(R (R Z2800 u114 114) u117 117),(R Z4120 u60 60)⟩,⟨Z578,(R u70 Z1940 70),(R u64 (R u32 Z3284 32) 64),Z578⟩,⟨Z931,Z2227,Z3830,Z931⟩,⟨Z1322,Z2410,Z4026,Z1322⟩⟩,⟨⟨(R u71 Z310 71),(R u65 Z1670 65),Z2889,(R Z4140 u114 114)⟩,⟨(R u70 Z667 70),(R u71 Z2000 71),Z3408,(R u70 Z667 70)⟩,⟨Z1035,Z2269,Z3923,Z1035⟩,⟨(R u32 Z1381 32),Z2431,Z4046,(R u32 Z1381 32)⟩⟩,⟨⟨(R u65 Z403 65),Z1746,(R u121 Z3132 121),Z4157⟩,⟨(R u71 Z730 71),(R u121 Z2104 121),Z3577,(R u71 Z730 71)⟩,⟨(R u71 Z1146 71),Z2329,Z3956,(R u71 Z1146 71)⟩,⟨(R (R Z1451 u25 25) u61 61),(R u57 (R u49 Z2493 49) 57),Z4066,(R (R Z1451 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1516,Z2679,(R Z4106 u114 114)⟩,⟨Z519,Z1860,(R (R Z3260 u123 123) u128 128),Z519⟩,⟨Z845,Z2201,Z3719,Z845⟩,⟨Z1263,Z2376,(R Z4002 u114 114),Z1263⟩⟩,⟨⟨Z164,Z1573,Z2806,Z4124⟩,⟨Z596,(R u70 Z1947 70),Z3327,Z596⟩,⟨Z942,Z2236,Z3868,Z942⟩,⟨(R Z1347 u59 59),Z2414,Z4030,(R Z1347 u59 59)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u65 Z1684 65),(R Z2909 u128 128),(R Z4144 u60 60)⟩,⟨(R u70 Z674 70),Z2011,Z3441,(R u70 Z674 70)⟩,⟨(R u70 Z1091 70),(R (R Z2297 u41 41) u61 61),Z3928,(R u70 Z1091 70)⟩,⟨Z1389,Z2457,Z4052,Z1389⟩⟩,⟨⟨(R u65 Z412 65),Z1784,(R u121 Z3144 121),(R Z4161 u117 117)⟩,⟨(R u32 Z751 32),Z2112,Z3591,(R u32 Z751 32)⟩,⟨(R u71 Z1153 71),Z2337,Z3964,(R u71 Z1153 71)⟩,⟨Z1475,(R u57 (R u49 Z2505 49) 57),Z4071,Z1475⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1528 u96 96),Z2683,Z4112⟩,⟨Z526,Z1883,(R u64 Z3267 64),Z526⟩,⟨(R Z894 u114 114),(R Z2217 u123 123),Z3733,(R Z894 u114 114)⟩,⟨(R (R Z1293 u25 25) u58 58),Z2382,Z4016,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1579,Z2840,Z4128⟩,⟨Z619,(R u7 Z1962 7),Z3341,Z619⟩,⟨Z985,Z2255,Z3881,Z985⟩,⟨Z1356,Z2419,Z4034,Z1356⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1707,(R u121 Z2941 121),(R (R Z4148 u114 114) u117 117)⟩,⟨(R u71 Z714 71),Z2051,Z3564,(R u71 Z714 71)⟩,⟨(R u70 Z1100 70),Z2315,(R Z3934 u60 60),(R u70 Z1100 70)⟩,⟨Z1411,Z2474,(R Z4056 u114 114),Z1411⟩⟩,⟨⟨Z433,Z1795,(R (R Z3205 u122 122) u128 128),(R Z4165 u60 60)⟩,⟨Z772,Z2154,Z3620,Z772⟩,⟨Z1193,Z2358,(R Z3970 u117 117),Z1193⟩,⟨Z1479,Z2639,Z4076,Z1479⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1538 32),(R Z2696 u114 114),(R Z4116 u114 114)⟩,⟨Z553,(R u6 Z1909 6),(R u64 (R u32 Z3274 32) 64),Z553⟩,⟨Z913,(R Z2222 u123 123),Z3759,Z913⟩,⟨(R Z1318 u122 122),Z2394,Z4022,(R Z1318 u122 122)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1584 u96 96),(R Z2855 u117 117),Z4132⟩,⟨(R Z628 u69 69),(R u71 Z1993 71),Z3375,(R Z628 u69 69)⟩,⟨Z1022,Z2263,Z3908,Z1022⟩,⟨(R u32 Z1376 32),Z2425,Z4039,(R u32 Z1376 32)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z1742 u114 114),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4152 u114 114)⟩,⟨(R u71 Z723 71),(R u121 Z2096 121),Z3570,(R u71 Z723 71)⟩,⟨(R u7 Z1129 7),Z2325,Z3944,(R u7 Z1129 7)⟩,⟨(R Z1422 u96 96),(R Z2485 u128 128),Z4061,(R Z1422 u96 96)⟩⟩,⟨⟨Z469,Z1825,(R (R Z3210 u122 122) u128 128),Z469⟩,⟨(R u1 Z798 1),(R Z2168 u122 122),Z3691,(R u1 Z798 1)⟩,⟨(R u121 Z1249 121),Z2362,Z3978,(R u121 Z1249 121)⟩,⟨Z1487,(R (R Z2644 u113 113) u123 123),(R Z4083 u114 114),Z1487⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1512,Z2663,Z4103⟩,⟨Z484,Z1839,Z3257,Z484⟩,⟨(R u65 Z830 65),(R (R Z2194 u41 41) u59 59),Z3715,(R u65 Z830 65)⟩,⟨(R u121 Z1258 121),Z2371,Z3999,(R u121 Z1258 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1553,(R (R Z2801 u114 114) u117 117),Z4121⟩,⟨Z579,(R u70 Z1941 70),Z3317,Z579⟩,⟨Z933,Z2230,Z3854,Z933⟩,⟨(R (R Z1344 u25 25) u59 59),Z2411,(R Z4027 u117 117),(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z311 71),(R u65 Z1673 65),Z2891,Z4141⟩,⟨(R u70 Z668 70),(R u71 Z2002 71),Z3432,(R u70 Z668 70)⟩,⟨Z1041,Z2270,Z3924,Z1041⟩,⟨Z1383,Z2433,Z4047,Z1383⟩⟩,⟨⟨(R u65 Z405 65),Z1754,(R u121 Z3137 121),(R Z4158 u117 117)⟩,⟨(R u71 Z732 71),(R u121 Z2106 121),Z3578,(R u71 Z732 71)⟩,⟨(R u71 Z1148 71),Z2330,Z3957,(R u71 Z1148 71)⟩,⟨Z1457,(R u57 (R u49 Z2499 49) 57),Z4068,Z1457⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1517,Z2680,(R Z4108 u117 117)⟩,⟨Z521,Z1866,(R (R Z3262 u123 123) u128 128),Z521⟩,⟨Z847,Z2207,Z3721,Z847⟩,⟨Z1269,Z2377,(R Z4006 u117 117),Z1269⟩⟩,⟨⟨Z188,Z1575,Z2837,(R Z4125 u114 114)⟩,⟨Z599,(R u70 Z1949 70),Z3331,Z599⟩,⟨Z945,Z2238,Z3874,Z945⟩,⟨Z1350,Z2415,Z4031,Z1350⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1687 u113 113),(R Z2910 u128 128),Z4145⟩,⟨(R u70 Z676 70),Z2034,Z3470,(R u70 Z676 70)⟩,⟨(R u70 Z1093 70),(R Z2298 u41 41),(R Z3929 u117 117),(R u70 Z1093 70)⟩,⟨(R u32 Z1392 32),Z2466,Z4053,(R u32 Z1392 32)⟩⟩,⟨⟨Z421,Z1786,(R u121 Z3150 121),(R Z4162 u60 60)⟩,⟨(R u32 Z758 32),(R (R Z2138 u41 41) u58 58),Z3593,(R u32 Z758 32)⟩,⟨(R u71 Z1155 71),Z2353,(R Z3965 u114 114),(R u71 Z1155 71)⟩,⟨Z1476,(R u49 Z2511 49),(R Z4072 u117 117),Z1476⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1531 u96 96),Z2690,Z4113⟩,⟨Z527,Z1889,(R u64 (R u32 Z3268 32) 64),Z527⟩,⟨(R Z897 u114 114),(R Z2219 u123 123),Z3735,(R Z897 u114 114)⟩,⟨Z1307,Z2383,Z4017,Z1307⟩⟩,⟨⟨(R u70 Z277 70),(R Z1581 u96 96),Z2841,(R Z4129 u60 60)⟩,⟨Z622,(R u7 Z1974 7),Z3351,Z622⟩,⟨Z992,Z2257,Z3883,Z992⟩,⟨(R Z1372 u123 123),Z2420,Z4036,(R Z1372 u123 123)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1716,(R u121 Z2944 121),(R Z4149 u114 114)⟩,⟨(R u71 Z717 71),Z2059,Z3566,(R u71 Z717 71)⟩,⟨(R u70 Z1102 70),Z2317,Z3935,(R u70 Z1102 70)⟩,⟨Z1416,(R Z2482 u128 128),(R Z4058 u117 117),Z1416⟩⟩,⟨⟨Z437,Z1799,(R (R Z3206 u122 122) u128 128),(R Z4166 u60 60)⟩,⟨(R Z786 u96 96),(R Z2164 u122 122),Z3641,(R Z786 u96 96)⟩,⟨Z1196,Z2359,Z3972,Z1196⟩,⟨Z1480,(R (R Z2641 u113 113) u123 123),Z4078,Z1480⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1540 32),Z2761,Z4117⟩,⟨Z559,(R u6 Z1923 6),(R u64 Z3278 64),Z559⟩,⟨Z916,Z2223,Z3760,Z916⟩,⟨(R Z1319 u122 122),Z2396,Z4023,(R Z1319 u122 122)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1585 u96 96),(R Z2856 u117 117),(R Z4133 u114 114)⟩,⟨(R u6 Z642 6),(R u71 Z1994 71),Z3380,(R u6 Z642 6)⟩,⟨(R Z1027 u5 5),Z2265,Z3910,(R Z1027 u5 5)⟩,⟨Z1377,Z2427,(R Z4041 u114 114),Z1377⟩⟩,⟨⟨(R u65 Z396 65),(R Z1743 u114 114),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4153 u117 117)⟩,⟨(R u71 Z726 71),(R u121 Z2098 121),Z3572,(R u71 Z726 71)⟩,⟨(R u7 Z1130 7),Z2326,Z3946,(R u7 Z1130 7)⟩,⟨(R Z1423 u96 96),(R Z2486 u128 128),Z4062,(R Z1423 u96 96)⟩⟩,⟨⟨Z474,Z1827,Z3211,Z474⟩,⟨(R u49 (R u1 Z808 1) 49),(R Z2169 u122 122),Z3707,(R u49 (R u1 Z808 1) 49)⟩,⟨(R u121 Z1251 121),Z2363,Z3980,(R u121 Z1251 121)⟩,⟨Z1488,(R Z2645 u123 123),(R Z4085 u117 117),Z1488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1513,Z2666,Z4104⟩,⟨Z493,Z1846,(R (R Z3258 u123 123) u128 128),Z493⟩,⟨(R u65 Z832 65),Z2197,Z3716,(R u65 Z832 65)⟩,⟨(R u121 Z1260 121),Z2372,Z4000,(R u121 Z1260 121)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1571,(R (R Z2802 u114 114) u117 117),Z4122⟩,⟨Z580,(R u70 Z1944 70),Z3319,Z580⟩,⟨Z937,Z2232,Z3861,Z937⟩,⟨(R (R Z1345 u25 25) u59 59),Z2412,Z4028,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z312 71),(R u65 Z1679 65),(R Z2906 u128 128),(R Z4142 u117 117)⟩,⟨(R u70 Z670 70),(R u71 Z2003 71),Z3437,(R u70 Z670 70)⟩,⟨(R (R Z1053 u69 69) u117 117),Z2271,(R Z3925 u114 114),(R (R Z1053 u69 69) u117 117)⟩,⟨(R u32 Z1386 32),Z2435,Z4048,(R u32 Z1386 32)⟩⟩,⟨⟨(R u65 Z409 65),Z1775,(R u121 Z3138 121),(R (R Z4159 u60 60) u117 117)⟩,⟨Z735,(R u121 Z2107 121),Z3579,Z735⟩,⟨(R u71 Z1150 71),Z2334,Z3958,(R u71 Z1150 71)⟩,⟨Z1460,(R u57 (R u49 Z2502 49) 57),Z4069,Z1460⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1525,Z2681,Z4109⟩,⟨Z522,Z1869,(R Z3263 u123 123),Z522⟩,⟨Z856,Z2209,Z3722,Z856⟩,⟨(R (R Z1291 u25 25) u58 58),Z2378,Z4011,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨Z189,Z1576,Z2838,Z4126⟩,⟨(R Z601 u5 5),(R u70 Z1950 70),Z3337,(R Z601 u5 5)⟩,⟨Z951,Z2241,Z3875,Z951⟩,⟨Z1353,Z2416,Z4032,Z1353⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1695,(R Z2911 u128 128),Z4146⟩,⟨(R u70 Z677 70),Z2043,Z3521,(R u70 Z677 70)⟩,⟨(R u70 Z1097 70),(R (R Z2299 u41 41) u61 61),(R Z3930 u117 117),(R u70 Z1097 70)⟩,⟨Z1405,Z2468,Z4054,Z1405⟩⟩,⟨⟨Z424,Z1789,(R Z3155 u117 117),Z4163⟩,⟨Z761,(R (R Z2140 u41 41) u58 58),Z3613,Z761⟩,⟨(R u71 Z1156 71),Z2356,(R Z3966 u114 114),(R u71 Z1156 71)⟩,⟨Z1477,Z2626,(R Z4074 u60 60),Z1477⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1534,Z2691,Z4114⟩,⟨Z550,(R (R Z1901 u69 69) u117 117),(R u64 Z3272 64),Z550⟩,⟨Z898,(R Z2220 u123 123),Z3737,Z898⟩,⟨Z1309,Z2385,Z4020,Z1309⟩⟩,⟨⟨(R u70 Z278 70),(R Z1582 u96 96),Z2849,Z4130⟩,⟨Z625,(R u71 Z1988 71),Z3353,Z625⟩,⟨Z1000,Z2259,Z3904,Z1000⟩,⟨(R Z1374 u123 123),Z2422,Z4037,(R Z1374 u123 123)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1721,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R (R Z4150 u60 60) u114 114)⟩,⟨(R u71 Z720 71),Z2060,Z3568,(R u71 Z720 71)⟩,⟨(R u70 Z1103 70),Z2323,Z3936,(R u70 Z1103 70)⟩,⟨Z1417,Z2483,Z4059,Z1417⟩⟩,⟨⟨Z440,Z1822,(R (R Z3207 u122 122) u128 128),Z4167⟩,⟨(R Z789 u96 96),(R Z2166 u122 122),Z3652,(R Z789 u96 96)⟩,⟨(R Z1210 u96 96),Z2360,(R Z3974 u60 60),(R Z1210 u96 96)⟩,⟨Z1481,(R (R Z2642 u113 113) u123 123),Z4079,Z1481⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1541 32),Z2793,(R Z4118 u117 117)⟩,⟨Z563,(R u70 Z1935 70),(R u64 (R u32 Z3279 32) 64),Z563⟩,⟨Z925,Z2224,Z3763,Z925⟩,⟨(R Z1320 u122 122),Z2398,Z4024,(R Z1320 u122 122)⟩⟩,⟨⟨(R u71 Z308 71),(R u32 Z1608 32),Z2859,(R Z4135 u117 117)⟩,⟨(R u70 Z661 70),(R u71 Z1997 71),Z3382,(R u70 Z661 70)⟩,⟨Z1031,Z2266,Z3916,Z1031⟩,⟨Z1378,Z2429,(R Z4043 u117 117),Z1378⟩⟩,⟨⟨(R u65 Z399 65),(R Z1744 u114 114),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4154⟩,⟨(R u71 Z727 71),(R u121 Z2100 121),Z3574,(R u71 Z727 71)⟩,⟨(R u71 Z1142 71),Z2327,Z3948,(R u71 Z1142 71)⟩,⟨Z1428,(R Z2487 u128 128),Z4063,Z1428⟩⟩,⟨⟨Z477,Z1828,(R (R Z3237 u59 59) u61 61),Z477⟩,⟨(R u49 (R u1 Z811 1) 49),Z2170,Z3708,(R u49 (R u1 Z811 1) 49)⟩,⟨(R u121 Z1252 121),Z2365,Z3984,(R u121 Z1252 121)⟩,⟨(R u32 Z1492 32),(R (R Z2646 u113 113) u123 123),Z4088,(R u32 Z1492 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1866941 ok1866941)
