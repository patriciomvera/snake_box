import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2195203 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754200232120) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 14227767301) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084410014100092207262) (lf 123709890977997)) (node (node (lf 1695919) (lf 141303956119745) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 14228267092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15503777987) (lf 53332287299617)) (node (node (lf 31338296188951) (lf 3195179) (lf 31338296188951) (lf 31338296188951)) (node (lf 1396146674501730326) (lf 131953610063926) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7449862223) (lf 62129454243881)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 9224227824150620029098) (lf 136355548954736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1777753) (lf 8523735119))) (node (node (node (lf 172037) (lf 141304224768189) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 16912449541) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421881) (lf 8265136760400524181660)) (node (node (lf 14161191059) (lf 3514795) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 100065759117336) (lf 4228243495) (lf 4228243495)) (lf 15637995657) (lf 9445746397716005191840)) (node (node (lf 6789122479188201341064) (lf 3473719) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136309) (lf 117660629778496) (lf 66524279136309) (lf 66524279136309)) (lf 12396644407632502292496) (lf 16175145189)) (node (node (lf 53328528777241) (lf 3285391) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311901) (lf 136904298930391) (lf 62129856913457))) (node (node (node (lf 1122313) (lf 210015244501054) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 12885426183) (lf 101716705222821) (lf 101716705222821)) (lf 9445602263833815416992) (lf 69825364451415)) (node (node (lf 702645114753925252) (lf 3326223) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 62126769446959) (lf 105564391079976) (lf 62126769446959) (lf 62126769446959)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 102814874558611) (lf 3473729) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279021593) (lf 138552693194836) (lf 66524279021593) (lf 66524279021593)) (lf 14698569875) (lf 1941613)) (node (node (lf 1335331) (lf 3187075) (lf 1335331) (lf 1335331)) (lf 35738356244511) (lf 1794139) (lf 141303419314353))) (node (node (node (lf 1679533) (lf 141304359002353) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 16643981319) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 87421443301523) (lf 3522845) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855301943827497287824) (lf 14630469684) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832738507) (lf 131407277777123)) (node (node (lf 10537361557) (lf 3408215) (lf 10537361557) (lf 10537361557)) (node (lf 34638710399019) (lf 139652607492186) (lf 34638710399019) (lf 34638710399019)) (lf 990910679573102740) (lf 139104127590573)) (node (node (lf 55528894308389) (lf 139269) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405495) (lf 9224371956933029675210) (lf 991285)))) (node (node (node (node (lf 1204357) (lf 17114833147) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 14630469637) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588483047582) (lf 139103053766869)) (node (node (lf 401425) (lf 3162371) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 15033171985) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 12986944728738332016672)) (node (node (lf 84628054252196339615170568) (lf 3391789) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015777091751) (lf 105565599039546) (lf 105015777091751) (lf 105015777091751)) (lf 14966989007) (lf 66527500738601)) (node (node (lf 10671579287) (lf 3359079) (lf 10671579287) (lf 10671579287)) (node (lf 9224227823600260169882) (lf 139654620758136) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66526963769431) (lf 140203907735783))) (node (node (node (lf 1220741) (lf 141304224653533) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 1105937) (lf 57727649128487) (lf 57727649128487)) (lf 106115691389089) (lf 9298167940976408625308)) (node (node (lf 12013756563) (lf 3227913) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 117657945423896) (lf 11879702695) (lf 11879702695)) (lf 15637979273) (lf 15504023779)) (node (node (lf 7969822190145161576584) (lf 3391803) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772715033) (lf 126456722931776) (lf 31339772715033) (lf 31339772715033)) (lf 15101206733) (lf 16712081641)) (node (node (lf 87046200935750735069642768) (lf 3457393) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187757) (lf 136903762043033) (lf 13577312605488510992464))) (node (node (node (lf 6198790635083801870468) (lf 141304358985967) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 14362001415) (lf 101716705222793) (lf 101716705222793)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 123156577386536) (lf 62126769446953) (lf 62126769446953)) (lf 981897982156300482) (lf 1062977070778040516)) (node (node (lf 120409073901723) (lf 3260743) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107875993) (lf 125358687682646) (lf 101717107875993) (lf 101717107875993)) (lf 12544200349672429617172) (lf 7584194605)) (node (node (lf 12013838499) (lf 3416479) (lf 12013838499) (lf 12013838499)) (lf 69823350956087) (lf 1558297154291458122) (lf 9445818464107209818288))) (node (node (node (lf 647185) (lf 141304358969569) (lf 647185) (lf 647185)) (node (lf 102266259734699) (lf 17046683655) (lf 102266259734699) (lf 102266259734699)) (lf 15369674949) (lf 140202699579551)) (node (node (lf 118208171548823) (lf 3277089) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388627) (lf 16107044916) (lf 12282388627) (lf 12282388627)) (lf 15906513101) (lf 127008828350631)) (node (node (lf 12684894365) (lf 3539287) (lf 12684894365) (lf 12684894365)) (node (lf 1414164371881812010) (lf 136354475212896) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 1540282755513507862) (lf 1135039063399170220)) (node (node (lf 774711505958748292) (lf 10200743941) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115691372719) (lf 9224362949183415074970) (lf 827477)))) (node (node (node (node (lf 1335431) (lf 17114816699) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 15301640197) (lf 127005875314855) (lf 127005875314855)) (lf 35738356162593) (lf 123709890928845)) (node (node (lf 1450129) (lf 3227907) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 15435874321) (lf 15906218149) (lf 15906218149)) (lf 8486466157489704943750) (lf 123710025179345)) (node (node (lf 101715094462613) (lf 3309873) (lf 101715094462613) (lf 101715094462613)) (node (lf 855785096552530070) (lf 123157785346106) (lf 855785096552530070) (lf 855785096552530070)) (lf 16040714443) (lf 15638257893)) (node (node (lf 14966579351) (lf 3506535) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 53332287332377) (lf 140203907735727))) (node (node (node (lf 73735) (lf 1153060609606910172) (lf 73735) (lf 73735)) (node (lf 89464347790445215167578120) (lf 11274616839) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115557171361) (lf 69825498701915)) (node (node (lf 29138736029715) (lf 3260685) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 126454038577176) (lf 12819226795) (lf 12819226795)) (lf 1044949476048404616) (lf 15504007331)) (node (node (lf 50029859676187) (lf 3178813) (lf 50029859676187) (lf 50029859676187)) (node (lf 35737953542169) (lf 139650862661696) (lf 35737953542169) (lf 35737953542169)) (lf 14430150867) (lf 7449976875)) (node (node (lf 123708011454623) (lf 3252619) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021021) (lf 16711885013) (lf 13577312605488242360368))) (node (node (node (lf 237573) (lf 140204578824415) (lf 237573) (lf 237573)) (node (lf 8560118009301034123400) (lf 15033171975) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235342531) (lf 140202833862875)) (node (node (lf 30238650343447) (lf 3424537) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783085) (lf 136350717116456) (lf 106114751783085) (lf 106114751783085)) (lf 5436448843) (lf 1062977070777794724)) (node (node (lf 981886983818403986) (lf 3440975) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136902151184537) (lf 138552827412566) (lf 136902151184537) (lf 136902151184537)) (lf 117112149942421) (lf 62129722662957)) (node (node (lf 15235080355) (lf 3441023) (lf 15235080355) (lf 15235080355)) (lf 34638576148511) (lf 122610379350227) (lf 2056371))) (node (node (node (lf 1302673) (lf 141304224751857) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 11274616849) (lf 3288703019) (lf 3288703019)) (lf 47834057990211) (lf 9371954918371161129118)) (node (node (lf 118209782210711) (lf 3260711) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074917) (lf 102266795671606) (lf 4094074917) (lf 4094074917)) (lf 8707854109071898132676) (lf 1044962122311188646)) (node (node (lf 14832607389) (lf 3490139) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559979) (lf 131956697071716) (lf 105016045559979) (lf 105016045559979)) (lf 122610110881991) (lf 69826572574823)) (node (node (lf 30239321546787) (lf 425989) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117023) (lf 53332555817037) (lf 8121032793)))) (node (node (node (node (lf 1597603) (lf 8389369917) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 16107044869) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238779568176) (lf 139103322218653)) (node (node (lf 1234000593027235859) (lf 3350935) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288719399) (lf 16912449553) (lf 3288719399) (lf 3288719399)) (lf 13356277897) (lf 141302345474257)) (node (node (lf 88520954912905) (lf 3506485) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 16712016103)) (node (node (lf 35736342749209) (lf 3441003) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 14564384981) (lf 1144046262788341934))) (node (node (node (lf 1122439) (lf 1153060608667254972) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 12214255623) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 53332690001951)) (node (node (lf 46732801155093) (lf 3211535) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 139648178307096) (lf 16040583343) (lf 16040583343)) (lf 1663051) (lf 130307766132963)) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279119897) (lf 125358553464916) (lf 66524279119897) (lf 66524279119897)) (lf 14698602707) (lf 199018987487274)) (node (node (lf 7084274890716363292816) (lf 3449251) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1135012671898615964) (lf 15101272217) (lf 132507192074417))) (node (node (node (lf 1417349) (lf 1153061709118423230) (lf 1417349) (lf 1417349)) (node (lf 3959791659) (lf 15435874311) (lf 3959791659) (lf 3959791659)) (lf 1613893) (lf 140202833862863)) (node (node (lf 47832446984211) (lf 3162395) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833321) (lf 12482723892) (lf 132503030833321) (lf 132503030833321)) (lf 7315529805) (lf 1612349146718330918)) (node (node (lf 6241361947) (lf 3211601) (lf 6241361947) (lf 6241361947)) (node (lf 1116998273120780440) (lf 126458467762266) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 990910679573217476) (lf 132507057823917)) (node (node (lf 29139809902627) (lf 57349) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672815) (lf 121510733439179) (lf 137454121795762))) (node (node (node (lf 1433735) (lf 141304224686273) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 12215001142) (lf 7315267629) (lf 7315267629)) (lf 12027664488512300269574) (lf 53332690018385)) (node (node (lf 7896026205551489900678) (lf 3424553) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772698647) (lf 119858981978166) (lf 31339772698647) (lf 31339772698647)) (lf 6376005711) (lf 62129454243941)) (node (node (lf 2080595991) (lf 3375457) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 131956831289446) (lf 105015911276715) (lf 105015911276715)) (lf 999917878962176150) (lf 69826572574767)) (node (node (lf 56628540153895) (lf 12482723845) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 68725987057749) (lf 141303956054201))))) (node (node (node (node (node (lf 286725) (lf 136904768684216) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 14228168788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751548590) (lf 139103322218715)) (node (node (lf 927837191354318982) (lf 9482770506746634698944) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 14362001425) (lf 11611234469) (lf 11611234469)) (lf 14430101703) (lf 12986944728738600517712)) (node (node (lf 48930482233367) (lf 3260715) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091763) (lf 136351656640566) (lf 105015777091763) (lf 105015777091763)) (lf 100949364644900102929465414) (lf 66527500754985)) (node (node (lf 10805829783) (lf 3539297) (lf 10805829783) (lf 10805829783)) (node (lf 9224227824150620029082) (lf 138554572243056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 53332287348821) (lf 8523735087))) (node (node (node (lf 303109) (lf 139105067180253) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 16912523388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421857) (lf 9298167940976811344028)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 102264782405656) (lf 7449468967) (lf 7449468967)) (lf 14564335813) (lf 9445746397716005126304)) (node (node (lf 7969714099905612644488) (lf 3506487) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558569) (lf 119859653066816) (lf 35737953558569) (lf 35737953558569)) (lf 12396716465226540220432) (lf 16712016101)) (node (node (lf 53330676293661) (lf 3375473) (lf 53330676293661) (lf 53330676293661)) (lf 95509714830349899919622172) (lf 123709622509721) (lf 62129722695761))) (node (node (node (lf 9739988966106397196292) (lf 1720444884026638398) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104984289445) (lf 12886007872) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 52232909938719)) (node (node (lf 954846693886673028) (lf 3424531) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737416605737) (lf 116559507521576) (lf 35737416605737) (lf 35737416605737)) (lf 120410416455883) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3506497) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719529) (lf 139652204838996) (lf 106115288719529) (lf 106115288719529)) (lf 8043744303020015894674) (lf 7584194661)) (node (node (lf 2886000675) (lf 3219847) (lf 2886000675) (lf 2886000675)) (lf 69823350956091) (lf 52233044189259) (lf 9445818464107210014928))) (node (node (node (lf 918828892453732484) (lf 141304359002337) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 16644104312) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 140202699612367)) (node (node (lf 100615582834835) (lf 3408159) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855301943827363070096) (lf 15033172020) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906480331) (lf 131407277777095)) (node (node (lf 12684861595) (lf 3424599) (lf 12684861595) (lf 12684861595)) (node (lf 34638710399003) (lf 125359358771296) (lf 34638710399003) (lf 34638710399003)) (lf 1761367) (lf 1135039063399366860)) (node (node (lf 125905424130211) (lf 1187845) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 8191345281055680184474) (lf 1024101)))) (node (node (node (node (lf 1335429) (lf 16980599003) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 14630821978) (lf 127004935774371) (lf 127004935774371)) (lf 9371806279240076607646) (lf 121510733455517)) (node (node (lf 663569) (lf 3187075) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 15033573472) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 12986944727638820388896)) (node (node (lf 84628054252200188107210760) (lf 3522861) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 105015642841239) (lf 116560715481146) (lf 105015642841239) (lf 105015642841239)) (lf 16040730831) (lf 66528037642281)) (node (node (lf 12819095707) (lf 3408231) (lf 12819095707) (lf 12819095707)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (lf 53332287348761) (lf 132507192058063))) (node (node (node (lf 1351813) (lf 141304224653501) (lf 1351813) (lf 1351813)) (node (lf 57727112241161) (lf 1187975) (lf 57727112241161) (lf 57727112241161)) (lf 141300197744825) (lf 1826911)) (node (node (lf 14161240211) (lf 3178765) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 15638143185) (lf 15369789635)) (node (node (lf 7969822190145161560200) (lf 3440955) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279136297) (lf 131954281152576) (lf 66524279136297) (lf 66524279136297)) (lf 16174948557) (lf 136905372803241)) (node (node (lf 87046201075363972919820304) (lf 3482023) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187741) (lf 15101272277) (lf 13577312605488510992432))) (node (node (node (lf 237585) (lf 141304358887647) (lf 237585) (lf 237585)) (node (lf 128105521225897) (lf 14362402902) (lf 128105521225897) (lf 128105521225897)) (lf 15235326147) (lf 69825364418591)) (node (node (lf 17044108140563) (lf 3277079) (lf 17044108140563) (lf 17044108140563)) (node (lf 91880723694654925561987088) (lf 125355600674856) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 113263389532354) (lf 1062977070778040484)) (node (node (lf 120409073868947) (lf 3342663) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297257) (lf 126458199326806) (lf 136901614297257) (lf 136901614297257)) (lf 119311307530389) (lf 8389501029)) (node (node (lf 15235063971) (lf 3359103) (lf 15235063971) (lf 15235063971)) (lf 69823350956079) (lf 1558297154291458074) (lf 9445818463007429755056))) (node (node (node (lf 385055) (lf 141304358969537) (lf 385055) (lf 385055)) (node (lf 102266125508770) (lf 17046757502) (lf 102266125508770) (lf 102266125508770)) (lf 125908377247941) (lf 9371954918371161194702)) (node (node (lf 118209782161559) (lf 3162407) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824099) (lf 16643981364) (lf 12550824099) (lf 12550824099)) (lf 14832738501) (lf 131407143297191)) (node (node (lf 14832378013) (lf 3359067) (lf 14832378013) (lf 14832378013)) (node (lf 1414164371881811994) (lf 138553498501216) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1540279456911376406) (lf 1957999)) (node (node (lf 1026913085091496068) (lf 10201636888) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 106115691372703) (lf 9224371956382669815962) (lf 827445)))) (node (node (node (node (lf 1597575) (lf 16846119099) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 15301910628) (lf 100617059360931) (lf 100617059360931)) (lf 35738222010417) (lf 139103322218709)) (node (node (lf 1712273) (lf 3252619) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 16107044881) (lf 15906349229) (lf 15906349229)) (lf 14027382981) (lf 141302345490649)) (node (node (lf 119307280507029) (lf 3375413) (lf 119307280507029) (lf 119307280507029)) (node (lf 828762948696850582) (lf 125356808634426) (lf 828762948696850582) (lf 828762948696850582)) (lf 14966972615) (lf 128108608659625)) (node (node (lf 14966841503) (lf 3539303) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 66526426865689) (lf 140203773452495))) (node (node (node (lf 188423) (lf 1153060609606910140) (lf 188423) (lf 188423)) (node (lf 89464347826474012186542088) (lf 11275395112) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728441) (lf 53332690034719)) (node (node (lf 29139004465171) (lf 3293453) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 131951596797976) (lf 16040452267) (lf 16040452267)) (lf 1044953874094915720) (lf 1035953273856082082)) (node (node (lf 50031738724379) (lf 3277117) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023605) (lf 117661971955796) (lf 66524816023605) (lf 66524816023605)) (lf 14698586323) (lf 7315480619)) (node (node (lf 106113677893785) (lf 3375481) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 14564368537) (lf 13577312604388730732592))) (node (node (node (lf 368645) (lf 140203773386943) (lf 368645) (lf 368645)) (node (lf 8560118009301034107016) (lf 15033491552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161633475) (lf 123710025195679)) (node (node (lf 47830836387863) (lf 3473689) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 138549740404776) (lf 106114751783081) (lf 106114751783081)) (lf 6241755211) (lf 1892455)) (node (node (lf 981886983952621714) (lf 3457359) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136901614182553) (lf 139652339056726) (lf 136901614182553) (lf 136901614182553)) (lf 121510599237829) (lf 110016824881924623227781164)) (node (node (lf 15235113123) (lf 3473791) (lf 15235113123) (lf 15235113123)) (lf 69823216705591) (lf 122610379350219) (lf 1859795))) (node (node (node (lf 1433745) (lf 141304224751841) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 426001) (lf 7315234859) (lf 7315234859)) (lf 56630151012419) (lf 9371954918370892693662)) (node (node (lf 6715326495144419672198) (lf 3309863) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464596172608667668) (lf 105565330604086) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 3539291) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105016045559963) (lf 136354743648356) (lf 105016045559963) (lf 105016045559963)) (lf 122609976631447) (lf 62129856897103)) (node (node (lf 56627600613411) (lf 1089588) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 68725987057755) (lf 1693419987324829752)))) (node (node (node (node (lf 873787397950718084) (lf 1711436585126035516) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 16107217008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208975238779568160) (lf 139103053717709)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 17046683665) (lf 4228259887) (lf 4228259887)) (lf 15638077639) (lf 141302345441489)) (node (node (lf 101715631349909) (lf 3359031) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953558581) (lf 138550948364346) (lf 35737953558581) (lf 35737953558581)) (lf 1712209) (lf 136904835915945)) (node (node (lf 53328528793625) (lf 3457387) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977629) (lf 136903762043093) (lf 1080995317645164718))) (node (node (node (lf 1237127) (lf 2089087) (lf 1237127) (lf 1237127)) (node (lf 92919941079177) (lf 12214919222) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545760) (lf 69825498701903)) (node (node (lf 117108257235091) (lf 3244303) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 11274715176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6107537483) (lf 128108474425541)) (node (node (lf 10404368998033204142098) (lf 3375425) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953443865) (lf 126458065109076) (lf 35737953443865) (lf 35737953443865)) (lf 14430134467) (lf 1630363545496010794)) (node (node (lf 8264866511433774596240) (lf 3473785) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 136904298930329) (lf 141303419363537))) (node (node (node (lf 1679493) (lf 1153061708313116862) (lf 1679493) (lf 1679493)) (node (lf 3959808043) (lf 15436144742) (lf 3959808043) (lf 3959808043)) (lf 13758931139) (lf 140202833862815)) (node (node (lf 47832447049751) (lf 3195163) (lf 47832447049751) (lf 47832447049751)) (node (lf 7084346957107568115856) (lf 12885426228) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315628109) (lf 1612345848116068390)) (node (node (lf 4093911069) (lf 3391829) (lf 4093911069) (lf 4093911069)) (node (lf 1116994424628641944) (lf 131956025983066) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 990910679573217428) (lf 139104396091597)) (node (node (lf 55528088969251) (lf 1105925) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672799) (lf 121510733439131) (lf 1024121))) (node (node (node (lf 1695879) (lf 141304224555201) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 12482723857) (lf 4094009381) (lf 4094009381)) (lf 12027736546106338197510) (lf 53332555800657)) (node (node (lf 7896026205551422750854) (lf 3457321) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 123157516910646) (lf 34638307581975) (lf 34638307581975)) (lf 7449747535) (lf 66527500755045)) (node (node (lf 4228112411) (lf 3408225) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 136354877866086) (lf 105015911276699) (lf 105015911276699)) (lf 972895731106496662) (lf 8523735143)) (node (node (lf 56628003266595) (lf 12483338298) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 53332555767837) (lf 136904835801273))))) (node (node (node (node (node (lf 548869) (lf 1153058409375531192) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 14362001413) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751548574) (lf 123709890977949)) (node (node (lf 139273) (lf 9482770504547611443392) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 14630469649) (lf 12684992683) (lf 12684992683)) (lf 15503843527) (lf 12986944728738600517664)) (node (node (lf 48932092846103) (lf 3326251) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107957927) (lf 138550679928886) (lf 101717107957927) (lf 101717107957927)) (lf 14027448523) (lf 66528037642341)) (node (node (lf 12819112095) (lf 3391845) (lf 12819112095) (lf 12819112095)) (node (lf 9224227824150619963546) (lf 139654083887216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 66526426882133) (lf 69826438291535))) (node (node (node (lf 565253) (lf 139105067180221) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 17046683653) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 9298167940976811278492)) (node (node (lf 12013723795) (lf 3383707) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 105563317338136) (lf 7449600047) (lf 7449600047)) (lf 15638077637) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576596) (lf 3522871) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953558553) (lf 123158187999296) (lf 35737953558553) (lf 35737953558553)) (lf 14027448525) (lf 136904835899561)) (node (node (lf 53330676293657) (lf 3408241) (lf 53330676293657) (lf 53330676293657)) (lf 95509714816837451367415836) (lf 16711885015) (lf 62129722499121))) (node (node (node (lf 9740061023700435124228) (lf 1720444884026638398) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716168319113) (lf 14227767303) (lf 101716168319113) (lf 101716168319113)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 954848892909928580) (lf 3162391) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 62125695672361) (lf 117659019165736) (lf 62125695672361) (lf 62125695672361)) (lf 120410282221763) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 3522881) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719513) (lf 119861129461846) (lf 106115288719513) (lf 106115288719513)) (lf 1744981) (lf 8389533805)) (node (node (lf 11208532131) (lf 3375485) (lf 11208532131) (lf 11208532131)) (lf 35738356211759) (lf 51133398212635) (lf 9445818464107210014896))) (node (node (node (lf 253969) (lf 141304359002305) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 16912449543) (lf 102816082649251) (lf 102816082649251)) (lf 14295867589) (lf 140202699612319)) (node (node (lf 118207768879251) (lf 3522847) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550856883) (lf 15301640244) (lf 12550856883) (lf 12550856883)) (lf 14027432133) (lf 131407277777063)) (node (node (lf 14832345243) (lf 3473751) (lf 14832345243) (lf 14832345243)) (node (lf 33539064422427) (lf 126458870415456) (lf 33539064422427) (lf 33539064422427)) (lf 48934106488855) (lf 1135039063399366828)) (node (node (lf 125905692565667) (lf 1089553) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 9224371956933029675162) (lf 1024085)))) (node (node (node (node (lf 1597573) (lf 16980598971) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 15033171973) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 139103053766861)) (node (node (lf 1187977) (lf 3195139) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 15301640209) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 123710025212121)) (node (node (lf 84628054252200188107194376) (lf 3178801) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015642742935) (lf 117660227125306) (lf 105015642742935) (lf 105015642742935)) (lf 13893198023) (lf 132506789404901)) (node (node (lf 14966579355) (lf 3424615) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 66526426882073) (lf 132507192058031))) (node (node (node (lf 1613957) (lf 141304224522429) (lf 1613957) (lf 1613957)) (node (lf 89462576903014139050622984) (lf 10200743943) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691323553) (lf 53332690034775)) (node (node (lf 7748434236364146507923) (lf 3195149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (lf 1044953874766020804) (lf 15369789603)) (node (node (lf 1269787) (lf 3506491) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 136352327729216) (lf 66524279136281) (lf 66524279136281)) (lf 16175079633) (lf 16175145129)) (node (node (lf 106113677910169) (lf 3506545) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 136904298930389) (lf 111225344864161882050265136))) (node (node (node (lf 368657) (lf 141304358887615) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 14630469639) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 123710025195735)) (node (node (lf 30238247673875) (lf 3375385) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494582086001678942224) (lf 126455112319016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119860593516738) (lf 1044961022799544484)) (node (node (lf 837756402579759250) (lf 3342667) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614297241) (lf 131955757547606) (lf 136901614297241) (lf 136901614297241)) (lf 121510330785989) (lf 8389501005)) (node (node (lf 11476983971) (lf 3383707) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 1558296054712582170) (lf 2056419))) (node (node (node (lf 647215) (lf 141304358904001) (lf 647215) (lf 647215)) (node (lf 102266259726498) (lf 10200743953) (lf 102266259726498) (lf 102266259726498)) (lf 8412670172895966150788) (lf 8265145767599913156766)) (node (node (lf 118208171532435) (lf 3211559) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 16912449588) (lf 12550824083) (lf 12550824083)) (lf 15906480325) (lf 1071984270166999238)) (node (node (lf 12684861589) (lf 3391835) (lf 12684861589) (lf 12684861589)) (node (lf 1414163272302936090) (lf 139653010145376) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 12617996333166656798742) (lf 7584211047)) (node (node (lf 1026915284316102788) (lf 11274616837) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200686117047) (lf 1810525) (lf 696373)))) (node (node (node (node (lf 1335443) (lf 1144052860663316666) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 15435874309) (lf 127005338427555) (lf 127005338427555)) (lf 35738222010401) (lf 123709890928797)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 16643981329) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564253893) (lf 123710025179297)) (node (node (lf 119307817394327) (lf 3391797) (lf 119307817394327) (lf 119307817394327)) (node (lf 855785096552431766) (lf 126456320278586) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714439) (lf 136905372803303)) (node (node (lf 8191210140627843104918) (lf 3359083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 66526963769369) (lf 140203773452463))) (node (node (node (lf 319495) (lf 1153060609606779068) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582280) (lf 425991) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728433) (lf 53332690001999)) (node (node (lf 29139004497941) (lf 3326221) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 136349643374616) (lf 12819226791) (lf 12819226791)) (lf 1044953874766020744) (lf 1876069)) (node (node (lf 50031738740763) (lf 3309885) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638497305) (lf 119860995244116) (lf 31339638497305) (lf 31339638497305)) (lf 14295916739) (lf 7449698347)) (node (node (lf 123705863938201) (lf 3408249) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472861) (lf 136903762026649) (lf 141303419363565))) (node (node (node (lf 9887797121271134814212) (lf 1153061709118554334) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 15301640199) (lf 1400875) (lf 1400875)) (lf 15235375299) (lf 140202833862871)) (node (node (lf 47832447000599) (lf 3490073) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607919) (lf 139649252048936) (lf 132504104607919) (lf 132504104607919)) (lf 7315497035) (lf 61029808136231)) (node (node (lf 1286173) (lf 3490127) (lf 1286173) (lf 1286173)) (node (lf 864792845495894168) (lf 123159932829786) (lf 864792845495894168) (lf 864792845495894168)) (lf 121510599237781) (lf 139104396091621)) (node (node (lf 8338730055520019054755) (lf 3506559) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705583) (lf 138003676373211) (lf 1859763))) (node (node (node (lf 1695889) (lf 141304224751809) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 1187892) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 9371950412022486253726)) (node (node (lf 7895918115861830975622) (lf 3375401) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (lf 5436465227) (lf 1071983720075411622)) (node (node (lf 1302559) (lf 3178845) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 138553766936676) (lf 103916399648923) (lf 103916399648923)) (lf 122609976533143) (lf 62129856897071)) (node (node (lf 30239724216359) (lf 12214255621) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 53332555816989) (lf 141303956185305)))) (node (node (node (node (lf 1089541) (lf 141304224768237) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 16643981317) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806208975238511067168) (lf 139103053717661)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 92369177608216) (lf 7449485359) (lf 7449485359)) (lf 15638143175) (lf 9445746397716005191888)) (node (node (lf 101715094446217) (lf 3408183) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813353) (lf 139650460008506) (lf 31339772813353) (lf 31339772813353)) (lf 62128917192783) (lf 15638257833)) (node (node (lf 53330676293663) (lf 3539307) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 119311441764505) (lf 1144046262788145326))) (node (node (node (lf 1368199) (lf 210015244632158) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 12482723847) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595480224) (lf 69825498701855)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 100066832859176) (lf 1450033) (lf 1450033)) (lf 6107553867) (lf 128108474425509)) (node (node (lf 102815008792731) (lf 3408193) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524816023593) (lf 131955623329876) (lf 66524816023593) (lf 66524816023593)) (lf 14430134419) (lf 1630363545496010794)) (node (node (lf 8265006124671624773776) (lf 3506553) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244535) (lf 16711884953) (lf 141303419347177))) (node (node (node (lf 1417373) (lf 1148555359906676926) (lf 1417373) (lf 1417373)) (node (lf 3959775267) (lf 16107044871) (lf 3959775267) (lf 3959775267)) (lf 14295802051) (lf 122610245099727)) (node (node (lf 84022336846697872777953286) (lf 3244315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855234388183685070992) (lf 14227767348) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432139) (lf 13208364209916567142438)) (node (node (lf 85837127663781805736280084) (lf 3424597) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1116998273120665752) (lf 136354072559706) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 972894631594852500) (lf 139104396091565)) (node (node (lf 29140078370853) (lf 1089543) (lf 29140078370853) (lf 29140078370853)) (lf 96114251527134608588390430) (lf 121510733373595) (lf 991333))) (node (node (node (lf 1433759) (lf 141303956250849) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 12885426193) (lf 7315234853) (lf 7315234853)) (lf 13893165251) (lf 53332555800609)) (node (node (lf 1253401) (lf 3522857) (lf 1253401) (lf 1253401)) (node (lf 1396149973103861798) (lf 125356540198966) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5302214727) (lf 57731273498665)) (node (node (lf 4228112407) (lf 3440993) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 138553901154406) (lf 105015911211163) (lf 105015911211163)) (lf 999917878962077846) (lf 7449927759)) (node (node (lf 56628540137507) (lf 12885426181) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 105181121517887267174711324) (lf 140754200363224))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1153058409375531192) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 14362386518) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 121510733455565)) (node (node (lf 270353) (lf 9482761497348356702400) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 14630920282) (lf 15906218155) (lf 15906218155)) (lf 15503909063) (lf 12986944728738600452128)) (node (node (lf 84628054252200188107210772) (lf 3375405) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107957911) (lf 139650191573046) (lf 101717107957911) (lf 101717107957911)) (lf 14027448519) (lf 62129454227497)) (node (node (lf 14966595743) (lf 3424613) (lf 14966595743) (lf 14966595743)) (node (lf 9224218816401005428890) (lf 138555109113976) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 48934106603545) (lf 69826438291503))) (node (node (node (lf 1122437) (lf 139105067049149) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 17046741118) (lf 26940786663433) (lf 26940786663433)) (lf 106115691389105) (lf 9298154428528259072156)) (node (node (lf 14161207443) (lf 3178761) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 116558433779736) (lf 11879702699) (lf 11879702699)) (lf 15638143173) (lf 9445746396616225063072)) (node (node (lf 7969822186296669536392) (lf 3359035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023607) (lf 125357211287616) (lf 66524816023607) (lf 66524816023607)) (lf 15101206735) (lf 15638241449)) (node (node (lf 87045020344130017658339344) (lf 3441009) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 95509714830349899516968988) (lf 14564384921) (lf 62129454063665))) (node (node (node (lf 11342651529) (lf 1720444884026638398) (lf 11342651529) (lf 11342651529)) (node (lf 128105521160357) (lf 14228185172) (lf 128105521160357) (lf 128105521160357)) (lf 13356277955) (lf 69825364451359)) (node (node (lf 954848893111279748) (lf 3211543) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 62126769446957) (lf 119858042454056) (lf 62126769446957) (lf 62126769446957)) (lf 120410416439491) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184567) (lf 123159664394326) (lf 136902151184567) (lf 136902151184567)) (lf 6241820693) (lf 7584194637)) (node (node (lf 11476967587) (lf 3391869) (lf 11476967587) (lf 11476967587)) (lf 35738356211743) (lf 52232909840411) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 141304358969585) (lf 385041) (lf 385041)) (node (lf 95669055742114) (lf 16912539772) (lf 95669055742114) (lf 95669055742114)) (lf 15369609413) (lf 140202699579599)) (node (node (lf 100615985504407) (lf 3178785) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 15435874356) (lf 12282388643) (lf 12282388643)) (lf 14832771277) (lf 131407143526599)) (node (node (lf 10805813397) (lf 3490135) (lf 10805813397) (lf 10805813397)) (node (lf 34638576050203) (lf 131956428636256) (lf 34638576050203) (lf 34638576050203)) (lf 1540282755513507910) (lf 1080994217999302828)) (node (node (lf 125905692598437) (lf 1187973) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 9224371956933029609626) (lf 1024053)))) (node (node (node (node (lf 1204359) (lf 17114816731) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 15033475168) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260913) (lf 139103053766813)) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 15302008932) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 141302345490653)) (node (node (lf 84122774184073) (lf 3211569) (lf 84122774184073) (lf 84122774184073)) (node (lf 855785096552530086) (lf 119859250413626) (lf 855785096552530086) (lf 855785096552530086)) (lf 14966972619) (lf 136904835916005)) (node (node (lf 12819095703) (lf 3457383) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 66526963769429) (lf 140203907735759))) (node (node (node (lf 1105927) (lf 139104127525053) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 10201653272) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744801) (lf 53332690034767)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 125354526933016) (lf 11745452199) (lf 11745452199)) (lf 972891882010476680) (lf 15504007363)) (node (node (lf 32437673631771) (lf 3522875) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953542185) (lf 138551351017536) (lf 35737953542185) (lf 35737953542185)) (lf 8855446076609906966672) (lf 16712016041)) (node (node (lf 123705863954585) (lf 3539313) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021037) (lf 123709622493337) (lf 13577312605488510795824))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 14630838362) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161600707) (lf 123710025195727)) (node (node (lf 47830433718291) (lf 3408153) (lf 47830433718291) (lf 47830433718291)) (node (lf 91882494649641645491191824) (lf 131952670539816) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1679437) (lf 1062975421309026468)) (node (node (lf 981871590655615122) (lf 3359055) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184553) (lf 136353804124246) (lf 136902151184553) (lf 136902151184553)) (lf 121510330785941) (lf 62129722662989)) (node (node (lf 12013854883) (lf 3408255) (lf 12013854883) (lf 12013854883)) (lf 34638576148527) (lf 1558297154224209946) (lf 2056403))) (node (node (node (lf 9961593105864873607174) (lf 141304358772929) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 10201735192) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 9371954918371161194654)) (node (node (lf 118209782145171) (lf 3227943) (lf 118209782145171) (lf 118209782145171)) (node (lf 837769598262853778) (lf 17046683700) (lf 837769598262853778) (lf 837769598262853778)) (lf 15906611405) (lf 1071984270166999206)) (node (node (lf 14832345237) (lf 3440987) (lf 14832345237) (lf 14832345237)) (node (lf 1414164371814563866) (lf 126459138850916) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1540282755446259734) (lf 8523751535)) (node (node (lf 1368103) (lf 11275378728) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 53332555817045) (lf 2039929)))) (node (node (node (node (lf 1597587) (lf 2072701) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 15436128358) (lf 127005875298467) (lf 127005875298467)) (lf 35738221944865) (lf 139103322218701)) (node (node (lf 1812127763) (lf 3326211) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 16644186232) (lf 1433647) (lf 1433647)) (lf 15637995717) (lf 141302345490641)) (node (node (lf 101715094462601) (lf 3424565) (lf 101715094462601) (lf 101715094462601)) (node (lf 855784546461073558) (lf 131953878499386) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040845519) (lf 16175145191)) (node (node (lf 1318945) (lf 3391851) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 123709622509781) (lf 1144046262788341966))) (node (node (node (lf 581639) (lf 1139548160517701820) (lf 581639) (lf 581639)) (node (lf 89464347826477860678565896) (lf 1105972) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7121298999747529801888) (lf 69825498701911)) (node (node (lf 46731190542357) (lf 3162383) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 138548666662936) (lf 16040452263) (lf 16040452263)) (lf 1044953874766004360) (lf 13134568226422339960868)) (node (node (lf 50031738707987) (lf 3309887) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279119913) (lf 123159530176596) (lf 66524279119913) (lf 66524279119913)) (lf 14295916691) (lf 199018987487306)) (node (node (lf 123708011454617) (lf 3424633) (lf 123708011454617) (lf 123708011454617)) (lf 864795044787617948) (lf 16711950553) (lf 132507192107217))) (node (node (node (lf 1286277) (lf 1153061709118554302) (lf 1286277) (lf 1286277)) (node (lf 32438613270563) (lf 15301927012) (lf 32438613270563) (lf 32438613270563)) (lf 8338874188302428700867) (lf 123710025162911)) (node (node (lf 47830836371475) (lf 3522841) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751766697) (lf 12214255668) (lf 106114751766697) (lf 106114751766697)) (lf 6241787981) (lf 1612349146718330950)) (node (node (lf 2214830107) (lf 3178833) (lf 2214830107) (lf 2214830107)) (node (lf 1116998273120780456) (lf 125358956118106) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 121510330671253) (lf 132507057823949)) (node (node (lf 1351717) (lf 3539327) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 122610379350171) (lf 1728691))) (node (node (node (lf 1302663) (lf 141304224686305) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 12214255633) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 1843297)) (node (node (lf 7896026202252887867526) (lf 3408169) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930775) (lf 117659958689846) (lf 34638441930775) (lf 34638441930775)) (lf 5436465223) (lf 1908841)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (node (lf 103916399583387) (lf 139653278580836) (lf 103916399583387) (lf 103916399583387)) (lf 999917878962176198) (lf 69826572574799)) (node (node (lf 56628003282983) (lf 12214902838) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 68725718605909) (lf 141303956185273)))) (node (node (node (node (lf 73733) (lf 141304224768221) (lf 73733) (lf 73733)) (node (lf 8486322021408760414342) (lf 16644087928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11806208974138999439392) (lf 9298167940976811344076)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 10200973336) (lf 3154468903) (lf 3154468903)) (lf 14564253833) (lf 8302034753247350751392)) (node (node (lf 119309428007061) (lf 3424567) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 116561118134336) (lf 31339772813337) (lf 31339772813337)) (lf 62128917192781) (lf 136905372803301)) (node (node (lf 35736342732825) (lf 3342701) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 15101272279) (lf 1974385))) (node (node (node (lf 1630343) (lf 210015244632126) (lf 1630343) (lf 1630343)) (node (lf 101716168335497) (lf 12483354682) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933327044768) (lf 52232909938767)) (node (node (lf 117108525703317) (lf 3293455) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688745) (lf 102265856147496) (lf 62125695688745) (lf 62125695688745)) (lf 6107521091) (lf 130307497681093)) (node (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023577) (lf 136353669906516) (lf 66524816023577) (lf 66524816023577)) (lf 14698569923) (lf 199018987208746)) (node (node (lf 8265006124671624741008) (lf 3539321) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244527) (lf 9150593986187843240088) (lf 141303419347153))) (node (node (node (lf 1679517) (lf 141304359002361) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 16107233392) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15369543875) (lf 140202699612375)) (node (node (lf 84023517546408279781031942) (lf 3277083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827497320592) (lf 14362001460) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13758980293) (lf 1612349146650951718)) (node (node (lf 10805813403) (lf 3359063) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 138553095848026) (lf 1531963) (lf 1531963)) (lf 990909030104334484) (lf 139104127590605)) (node (node (lf 55528357437477) (lf 1106053) (lf 55528357437477) (lf 55528357437477)) (lf 96114251522628260181950494) (lf 122610245066907) (lf 991317))) (node (node (node (lf 1695903) (lf 141303956250817) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 14227767313) (lf 7315365933) (lf 7315365933)) (lf 14430036163) (lf 53332555735073)) (node (node (lf 18143619768341) (lf 3162411) (lf 18143619768341) (lf 18143619768341)) (node (lf 1396149973103861782) (lf 126456051843126) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 6375989319) (lf 66528037642343)) (node (node (lf 86441664369572614550798358) (lf 3490145) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7010609527555859234970) (lf 139653412798566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 999917328870719638) (lf 7449927727)) (node (node (lf 56628540203047) (lf 12885991488) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 123709890978005) (lf 140754200363192))))))
set_option maxRecDepth 524288 in
private def p2195203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff42d68c0e80db27d411486f703de065c4f189db0e161c0c3848a19142a284435486f10dde1204242876b0f121e3420b8083144a27e40368205054223ac18b83eb13fa0694506883f0a5a272c452893b08320e4c3ef8a21140221dc30988f18b561a9a475c9db003a0ba4173801a840b278400189d900de081445d89b111dd01b63818a150e1628644fa86f703de1c2450886a90dde1e2451286f1090a105c4fc89e313b61e340418563032e04b402889e1000600044ec806d0c92081447588ed1116223c47388db0276170461383bb078606540d586770cd5104616786f706ca07bc0808179019201444f0800113b228142088a1d183227d406f88c71192232c4f8888f1126225446d88bb11e204e46198913114a249c610806f05420da41cb838d144227f461bc875185b0d1c3ff4c2193ea07bc2088a1d0dee000c4ec806d09e6081461a870113fa28640d285a517f2283260cc1ef0822287406481f917fd30463fe8c078b36303c4f844118e06304450a42cf86ca08940f78101032e05e4064805113c2008c00f800113b20b3c06a89f5181a2874208823711ea23dc452889b139624545fa89f902720b9420b88db062e13cc44783bb07ee22e4512806f054620fa5fac9f113c6008c01082f307160e341cb87eb13fa28845088347186a21d418987ff010211043e8871f10661d8416e441183de27d4610829913e201444f0800113b2104403788b9111e236c09c8c0718320da44528926882313cc20b841113f1105e1728c2d062d10462798c3513fa105c2088c19139a2fd261ac9e313b60d1c18a83eb07d2020a616c9e313b60fd41f980828c7f219441842cf86ca040c080817901920144011801f00022764502863f13ea037c46288c71192222c447889311b622ec09c813b059e28744f88c33122a226c47b8c2d046d30ce011802105e61fb43f3838d140228844fe859b186321d4617c347100130b60f789f113c2276414c806f180e30644528bf518430eec2088315068e27f2603c2bd032e0e2c20b839713fa28841a3887508812fd615e8197124e272c1b4838b082e27f41a38bf50881253e500862f890e3012167ca0513c2008c00f89d9180e07dc03782cf046e23ec44f89bb0fe50b3e48688e70fe626cc4db88a5113a249c4a7897d059e104461042cf80a601444f081ab059e18bc3b9851d0d0617142f78503140230ae2378c049843105c1b44c07940a07bc6034c098e1e1ff25fac86b10fe289450c8777107d18fe06481ef18110d9614f8bf50c7e0d9437b87010e06286450e89f10fda1f9c5008a210b6221c43fe49038b621ff21b2c17912060d940808c20980311dc2b385010dad18fe5fa8179053e240c1b281ef0206040402889e100460084001800113b22854600820511da23bc478888f1126225446d88bb119604ec03780df0c7e308437b89f105e6244c452895f182930a64fe81a51419309e37b870b0e12286450886a90dde1bc43b5878908de28942b38847184b258c611c9b913a130860118021003e08dc47b8c1f9136245460b4c0183de032406a8c0098231bdc3848a110d52302e24386f0980f28542438bf7180a301c50e4bf582f20a7c481836501fa276c4f1801d044a0124081810100a200041148bf50276302c6088a05183222944af8c0d143a27c43f687eb0fce28045088a2108d216c439184b30ffa11bc43985670c5a283260ec77b107d306e31f84770acd306601180211226305e17989f0982b159c23786f10d52304e3f58a1098230a7c06489e100460084001800113b2158c06f88c91196224c44a88bb11e201bc102877d13e20bcc48988a51312304423786d698233014607c7ed140130363f089f0981707bc06480d5181307e4600ca05142a300450e8487180a301e3ef8a00980b14c42cc857a98071c443784c01940a2ffe5fb8a1497eb08a414f89e113b2236c44788b9118e23b40378bf513e12ff60d282c9141a28642d08bfb8e2a2fe643e87fc97eb07bc08080c9004600841798913114a26245fa80d503f2281450a87e1143a2fde24387190b4a1bc43e9857a97eb000c00089d901be081423b877d0dad240e02980510006000409c825f11be26844814bf3939a26225f8c8690b7620025eec4e117b92fbe298859b0af12f9628a8be497db1e5428a808297d71d0c39c4be984161c6c3784be7939a26525f2c2b901052f8e143806297c308bc5efc989139a23d25eec4e310612f6e3eb83750bc92f66130838497af0fec1fc808297ab1ab43ec4bd38f1e218442a4bd181b603645e54bcf85fa1b645e6c921131f26ac4c74bcb83fa07fc5d3cba7000d2f261fd866910b92f1e0b88382978b052c2f24bc381aa0bfa5e0c1f905f92efe3068062977b0bac176801a977722e45dcc055115b223c4564bb78eda1b62444c889000d2ed60038055111227044554bb3939a246a5d8c85f10ad2ebe3ea8b9e975b0f4c41f4bab890e15da23ec47d1753131c22b4ba780de22344e188b8974b22e40374ba38a7614f400d4ba181d615ea5cfc2110de12e7657386ff15d12e6e1998af2973316045c78b9788d215625cacb9315e60ccc56b4b9386420c9c56d4b9197222dcc5bd86f917012e465c88b6f0dfe2dc25c8c6fb0e0a2de25c7cb8f17222ccc2c48b369723163c2c28b46971f2cfc5a7858316d12e363ee87df1671) (ReplayFast.packedGroup 6 0x234444e893f119e226c4ad88cd114a272c09680250042325460b8a251932287464e85a10b3628345008549083617b42f7838b1412202c41a4c1791a2227449f88cf1136256c01280211012305c50e8c9d0b42166c5068a010a9217b42f78a090a72197c2f24c179012278c00e841b07161f743ef8833106a28446378a00932b235445089bd11a222744be893f119e226c48a88cd114a272c4ca891b02f2328c63c8a21119e226c48a80230042329c60b4c9390220e0a63ccc791926289464bc3c905f9324e09689e313b6008c0108809192e215c42c83bd0cd2199c4fc808305660e141c58c1698f3324c51283c9107e107414e8c78994705e417d8ca3144232ae468889d127e32a620d8ca7873a27c2652c781107d328e46a88a1137a234444e897d127e233445289cb132a01444f0800113b2325464b8a251932287464e85a1141a1074420883f053214043188ca180de04ec45c8c9f9386236a64ec8d3113e23ec3fe8c9b993630f661e89ec9827304c4f84c9b8dee008c00f81f9046e285416487151431326620e883f0fe60af43b586f70f421f7450c8a110eaa1f1264bc9e313b6202442b88590ed618ac32a86690cce197c506808314121e4450c841d0d121a143d285c50e6d325620e829918f22894649c85f191f303450e4c7980a2278400089d9108220fc280806f1172223c46d813b0c6228344398877143a28643d087f28007000c06a8c79191d324617283ad0705323e4fe89f5181a2874607834710ea2004642c9f10fda16c4500423d847a3212646c77b1079322e3ed8a20991322944e58840990f0d2c642c22d13d9320e1728310990308cc4f64c7f913e250263ec9bb18f7263c36c4c79834a28346068a1d13e21fac3f387ed142228845008c7790e616b463a4c718ab21f3c4184c3b901a0e0a24dc89f11f5000e5028003181a287424d89fd18ee289463889f907a627d41a389f10fce1fb461d4c7193c600744f887eb0fce1fb45088a21140221d440683ad18e131de43589f10fd61fb45088a010b3631d639187fc98e7278c00e880910ca31c641a883318df186c30e8c6d8ec2018a62dc47f0af5312e38d8c29869e1ffa5fec87f107a1ddc50c449b940a065c06481a5141a271c24d8a24938f05e4028800113b20f0c1e4813901be236c4e188c691cf1e2442b48958c3620c2080c50d099500164e489c680072814001810102f2014400089d9181a28740028a15112a27b447382fd13ea037c463888f11b604e45fe89fd068e27c43f587ed18b53086354870f0dd92ff6011801f17fa08b447b894993e2226c48a8c3291cf22544f68023003e246c48f88a5113a23d44e8822d04660af45fe86f713fa239c512883f0ed61e844f88a190fd61f9c43f87c514221d5451048e7912a27b4011801f045a2ff44fe82330dee21ac60848cb91021ff244ac71b184111e63f28a00835721cc5fa4005981a28745028003020205e40648051000227643698c2913ea037c62588c5118e23244658a251116223c449889511ce236c45d8949027204ec0d589ed08f200145064787859e244a23cc023003e16844f88c330fce2454510889b10e623dc3fe86f7046506ae50286d31896289402889e118da06ac002c631000a1e1442389cb114a244c61989f0800b278400289d900de1e1c42389d1113a263423c86de98db0d2c0d28a0d0b42200c61ec9f10e4a304a614c023003e0bf448d88a511ea30f44f68c29046531a62cd880298cf0d2c6334c4b989631a2635c59b100131a60cb89db093628340d289fd068e21ac1f68311062a10fc17382a90439126e2d088690caa1a942be849b0ff9319e108871b062623ac2468bae98cb21f441f8c638ee22862630cba30cae15e2625c34b032e312c50681a513fa21ac1f68315087e08f43ff4c5f8caa3176243857c98b72804508859b18b31c3c4014c578c562102614c6f70e0228642d287fd10fa21fc6144c558a6215ea629c6f70e0228644338c518b4a1ff2627c72f184d313640585e4989716844348c498e5e1ff2623c631108131163158578987f14c42cb86550af123be11988f500db229448d82fc800703240bc8101020601b461f80d513ea27b40f78c0d143a0d2c189831513e20b941dd89f911de31140018a14988b23ac38d892789022eba477c397071a28844fe887504031cbc3ff400380a227840118021000600044ec82f312262294493895f06d20a7c10088ed11de223c44988db117604ec60d806e988719a43c8808298830ecc0314c3f940a01b44f68c0d143a30f63978c2098772804510859b187321d44004c21984227f41a78c278b4a200a610c1a5141a16843fe8c1990e6303e4f88bf58fce28825f1c4690c261562208c7710fe620fc1b2c9b3059f27344e542298fba2842036c1ef020604040bc80c9044a0d9416786f70452104406a89f500da287460c84f303de27c409689e300a227840118021003a00044ec8bf513f204e417288db06260c5c447834707760fdc45c89fd144a01bc0d282a3141a20fc4e588a512260bcc1c5839d144221cc4068835070e20cc30c84ef17c52fd64f8819717ea244c4528927184227f40d2838d141a303c1b44c2193e20d1c18a83bb0ffe0da443a8397144130664f88197186a105c4fe89f9034a0e345fa8a0d122a226c49e8419181f27c41e18a2510d2)) (q (ReplayFast.packedGroup 6 0xcd419889ed13fa319c50a8201110221d4435887f141a28845128a190c6217cc3b88685180f20f44e3c2cf12f124c60118021003e043417983d9119d0bde0648053143a08a41dd89f1000201440bc89d905ea037c463888f11b604e41b188c9112622ec50289e313b627840118021003e160408282f3122a226c47b82f710020d2c1a389ed13fa0efc4e3806f144a13cc2c98a1518a608cc11b81ef05920c5c50c87d110ae310c42c42f7800201440bc89d900a60bd406f88c7111e236c11480c9143a27c409d85c1140a0bdc4fe89c709f728944ca8bf48453287402881790002276402982f501be231c44788db027604e4464889311762814001822909f60c644988c071001308e15a8082929322744be493189f627844ec88eb110221d4435887f141a28845128a190c6217cc3428979114a272c42187770ef201ba475c9fd11b30cc44f844fb8042007c0868949119d08a650e805102f200044ec805305ea037c463888f11b604ec2e08139140a000c0648581020a08a41a3880105ef0d1c440886b09262804602847f17de144c475867107d60c42114ca1d140a08a44fe42a38e2a1ff2114c9f118660e3448b8c89083501b61ec893c80a728140018179019227d411489fd00da0bdc17d82a300a6323a1d1c4fb1079014e010801f00a60434469889f11f6304c6084053804600844f88c1711ee226c48a82f30fce0d8c0298051000204e446c888b12620e8a60bc5810ffa304e011801f0dee1cbc64049538ffa1c8c60942a38546323a1ecc9c912290a8e096805113c2008400f800113b2220443a886b10fe28345108a2514320f641e989f90272236c44788b900de18ec3bb851d17fa272c4e988a5113e23344bc8953021a1a1c24985ed0be628045048531180a204c23785e90972140a036c0c9054601b464789858b4a3272402c80518f22872402c58103de32645fb8805142a0d3c64a45938b02317c2c08c1680db0a8c001859300da0c64194832d13da080450e4773939226122c9c2a30192160408288ef143a164c5008773187e28925dec75d00c523be011801f10021ff41a786f711de27b217ccbb311e90a8e00181790192008400f8c2305f22ef408688cd114a272c6548a0d196201444f0800113b2210441f863b0c620a8c6504ca990f622046544bbd892628042c08bbd191730142438a1503f227b464c834f1005308e0018c23191532c6512886510d632a651087db143923564c088d4991701b418f89f080db008400f810d00da2332611c0c9020a308c512886b187e2872611c49314021dce29885810ee5124e2c9859109252ef650e8595141a21ec64548a1984620fa3b9ccb10af1124e5068881143908a64fa8a05000605e409680c913c6276c02889e1003a00044ec88a10452124c1dd89c7078a0ef451289f90272204446d888f117201bc279877310ae216432a8669141a020c2c882b314020e24602847f17791dce61f8a1d132a219c4348a21143228342c8851d140230145f7846f090e18ac32f8a1514121dcc2f986870dbe2fcc4bc449393ea2814654849298bf28042c88c5f141931fe3fe87290e3232bc50c8a150ee220fa249c32509262894631cc3f143a1604011801f0ffa1bdc394872f143227b411982c911f631fc20e4493881a318c2498a1c98c716041928c62996b1ca43fe4c63995e210441f862b0afa121c3fe8a150e52318a654c9f5195228124a7c591129d32ce3bd86de99530c9463c8a1d196628846538ca8996726544398a25141a16445008bef196318ac4208caf93a2227448f82fc995b11942ac4ca985fa106c637c91b0caf273449d4229940a22844fa800301920bec32b822918de2874651c581193b1ff464cc1ef17ee3272637c40d0927124c6454bff913a26da114ca05025a08a45108bff144a31bc50e8c99140a04b41148a2113ea0c946544c6f825a08a46454c1f938223625ffc581109e30fc2bc8a1d0a6221a45008591141908a64fa8325081a276c00e8995144a08a450e8873141a16445008c0517de11fc31581931082101420489cb101a2ef415888a5070e24ec1c5841a845316042c985951402283429882288caf16041928c6f183e289432b8a2117fe14c423c4c9b936e32264dc893e97ff32a42bc893b0c56322232bc1ef0b020c942068493143a1ff432b88a51396326c50c883f0ee22ffa64dc7150e56325450a465791ea326a249c58101fa278c2c985951402283429886130ab2156c2988c050af2124c32b86a702ce06e260fc3250046008461f8a1d183e16044f189db1012215c42c87fd0a2e19a40418795193b28543978c9583f227b2637c325025a31bc5128c79143a32545108ca9193324ec45289cb108218ac5f78478992b31bc512832513b600744398a0d0b2228046028bef08fe18ac42089cb114a24ec4f8841b071a0e2c4fc880d177a0e0a63cc5810b2616545008a0d0a62322c114c6130ab211a41144c6f864a008c0108995183f2884653841b183e24f261fc5930b2a280461f8a0c932b218c42f8a0d0b2a2872450c9f5064a000c010801f021a2334452891b132a0eec45082fc982f14c45ebc4870af522861dd88d1113a24fc46688a5139605e44508a210776278c4ed805113c200044ec841b083a0e4c14c89f90272236c44788b900de13cc5eb8ca51449228646a88a1137a) (q (ReplayFast.packedGroup 6 0x21c442f887310ea28645128a0d13fa037c50286e90c6e008c00f834d06a61fdc4fa89ed0b260f2416489cb13a2229444e88f51276268c4b1823d045a107450a81ef0d52305437784690d021dac36487410f5d037e4fe800113d216d406f86e98e46200a06fc0c917de18ac00089e9069a0d4c4fa89ed0926272c45288f5047a037a2c9c63709270f244204479984a159a20bc9b912c5103e2de8806874727344af43638b7a200217bc5bd100508f6011801f0e020b2411b40018002323a102c4f90745037e3178a14800701bc44c88c08003000446c89f1066222e44fe40018006032400080d501a6037c642895281bf037c60c8a0c81bf27d406f87f9047a081400f8021021a234444e893f119a22944e582f7062227c41728931071a27e217bc3bb0836317c512885f07ee28841c989f881bf037c11ec1a5040b27f443a8c0e82071dbc41e40df803e008408688d3113e23ec46688a5139627d406f89fd10d621fc1a38a251432200c447863713f2210441e8bfd07aa1dc41028c1281bf007c010810d11a6227c47d88d1113a25f446688a5139627d401189f112620e741c68a2113f221c442f82e51432289431b88410d1220f41dd83cb081e14743b88311040a321a000ca050002169418c88030e5e27b419a89f0800328142d28953140a169450280c9000227f443a8a2108f221fc50c886b144a2fbc298857b0a2611bc315848711d62852000ca05000603240128021003e0004512886910be283451081a5021a233c468889b113a256c4be80df17de28042fc854881bf18ac32f86850be62822000c10302fa0eec50280030192276c4f0801d000227641e183c9079627e44fa80df05ca0c44464831713e20d2c44981ef13da22ec1b1806f114a13cc17b89cb09f6285420b8217141a2e8c0d2857b12621ba41ce87d9101a2882081ca05019208f44fe887510d6288451285a508f22fbc602862b0a2621044e589d1114a227447a891f0b26040c4fa423d940a16940018021003e08f4512886910be283451081a51956043211eca050006032411e8a010926283443987e51441124e0128021003e069408688cd119e229444d89cb12b615242f78a090a72315c2bc423d940a000c0648bef0c5614c4010801f1082272c45288cd021a069450688730d1e28842ac84690479000e61f800285f7052c1c442298eae018a001c00304522872082c8a311f9000e50281050b0203240118021000627f424989f1185e27d440282fb182e23d447b88a51136262448a8c1105e60e2c3f387ed0fd628845008a110a621c3c38f8c730af6285450c8a2508de1dc436f48058b0203240828493100a23ba249c581110221ac43f8493141a289450c8a01129e30142418bef142a11bc31588eb8ee220f44e589d1114a227447a898d0b2627d464586dd18261c04401834f13d9164e1a38c35100607bc609410399160bf2001c003020513ee3c2883c882f278c4ed801d0432085c4ca41ab937223e2081c58112a5000e2c989f5140a04140818003019200044ec81ab02fa037c4f888c9112622ec27d83bb13e216044f089d907960f0c03789f909e60b9420b831103de0d2c4f68363114a272c17b88eb10792656630808291d71e143bb8a151432253c43e8a0c85ef18ac32282f70af10d8e0118021003e23d4489822d081e0bca0d5c99513e22fd44f68363142a253c0d5436393e20d8c4758a0c97eb16045dec34b130b1cbc4014593940a160406489e313b62ef44c283bb05f60ef41e489f9144a20442c9885910ae285432a86690cce283404185910f22280450c8c0508de1ff45fa8c3c930b041408180c9130a28946518c62930b041406489850b0231fa5deca05000603245de83c913292fd6011801f18a60b241188bdf0db52ef65de8995944a26546074bbd93e223ac0d5c1ab141923ae2c08591140214c45f7862b1082273c44d896d0fce1fac5108a1108d215642f686090b9628221b1cc6510fa272c50c88a5059224ec20e42f78a722822001c003191d014e23486c880a31d6c5de40038006014c61f80d513ea032402889f105ee27f41a3888f13f222e41b187ff12620cd461e48b990ea2fd217bc3bb025a0cc4498838b06c60e744fc8a2105ca30ea028c05301aa27d40018c3f02f20324028831905ee289445c805110d623aa17bc0c902f2000c02980d513ea30fc02882f711b1236e3b886d691b30c6445cc9f1066a08044f642f780a20c6417b89fd110221d45068a210c6e21044e588a512f21a142fc8a010b62200c391823c85ef236402842bd8ee21be436c423d8fc62842028c0230042007c08688cd11a2234c452889d113e272c49f88fb188627c4498838b00a2289417b89fd068e0fb421c8315057a07bc11e87fe80a3007c010810d119a22944e58050911f0f84641405180a2278400089d9108220fc32486410276236c44788b90f0601ba17bc12d0716319c17b89f898cf0b941fb8c929887310c4fe888110d628345128c5f8c6e2102621c41b083a310c512885f194e2882621c05113c200044ec8841107e1924320829d194130fe2c0858d0b1628745068c1912a530ce3338c0d8f262152029cc0d00a5231e24386ec85ef0e344f8422998f22812029c05102f200044ec805305ea037c463888f11b604ec09c8a050006032450e822906c627c417b89310632) (ReplayFast.packedGroup 6 0x34ce26f8d32941b00b45064dbb8e4a200a6dcc58d193136de1728d6a9b6b0694198841a9b6705c43148db180c20ee260ac76f1829362e1dd883e9adf272c41f42019ade362c1a782009b2720346c94daf8de207bc60b4dad863e2f0a6d5c78918a926ae28a879c933726ac4cd4da9808e04aa48bc9b9122d265e4e489969b4f057c21d4da5831a0e0a45bc8b700dd368e14382669b43195442c4d9f8a361a2231ec63d108136760e38380916701544bb88b29b3719042b34d998be62cd26cbc0d5063e0c044db856c911b223400348ad8ef62d0a165c2cb00aa22b4487429b85360a6417e4d95871201f41334d93875a20ca6c8c72f081d363e14182669b17362c6b74d8d839e07341c04d8b95ba21d46be4c5798ae272c3d54d89808e16f40944d878bda1a126c2c0d5154d360e31b81029b03309464c4d7f841e14443ce4d7d8fce2d026bdc4e30ed134761768d1c9af3197c42e4d778a721f626bac18102be06ea6b7cd6f167d35ce39287fe9ae334fc56e4cd18f5226266688988931b27443b886f9131935be3f08adc9adb119c364476580de22dc45342298eb208a23b1c76300c21d9265fc0ab197d35ae108830e931b26e44c686d89ad31c1c64a4d6787a60daa6b2cbad107e358e1e18af29ac3085c18b4d5f80be01743b34d5d8a66182441a8a091ab71784149816317ba018a6acc6a912bf12143784405831e064c5f74403880a01f42014657864a069464c841b0cae257a6abc64b108132163588c849aab0acc13346178c3a186c03142478c2e18640314245848e091425b4d53886610941874d5180be01841db4d4f8326101a6a6c8670ff9352e1f580e70621352619183bd05f9308e01e8c229a8f1e441fc88569a8b00a4016855c9a871c7c3684d4185160eda69fc7ed1a7b1fac59c4d3b8a62166c2ad4d3994c6020a69bc18f0afd114e2f285e708a6132a69ac4bd0976096c5dd48b7938222da699c449099534c62d88b5c9a5f00a40b680509a5b00a4016855e9a570fdc18b4d2990be33da693c2c90f6502362d8808c92bb26e44ae4d2585ca1f624c3c9b9130d348e4b3898113aa20f2468c9b911a1348643588009a3f20044018729110534062cc8d00924b251c4924d1d81460e0a68dc017014631fa68cc8610f1233da4b1c9d11372258c66085669a2f159c36b8d15931e2592689c2ef0fb134464d489409a1f2efc39c4d0d8df2236c65488409a1718c40814d09995220f2683c719100534165ff87f29a0727441164d018a622eaa67fc70f0ddd33f63b7883e811b1c8c0464cfb8d7a1f6267cc46f0acd33de404885499eb274c3d889a9935626a2046c4690126023425b4cf38e221b22678c5310aed33be1e1883e99db03541928c99079226dc17f4ceb802a00642a14ce985fe2f4417e4ce78e1a1b22672c7fb087d338e4e386849293069434289490fe5234e43288d292ff26044bf4ce184ce0e1266fc48108ad337600b814b18fd336e133838099b31d143d54cd78b62200266ac3a312f1334e309866c9397272c668c9cd1345333e1758266999b200c1a3888299970d340944cc98eda1b5a663c3bb0ed6215a662c7e114e9330e07588ba998311bc25a4cbf92b61f6265ec72918a132ee24387190b4a12d265cc591193932de0fc86d899630f2465784929957274448fc9b9123d210e42186d919532744653c9b91319328e38c87fc936f259c4c0892292b7005400b86b29137226c4ad4949929226da650c2c90469229606a81a50ad2257c45289790d092a063f68a80993b06943424c9981aa15a264ac2c90f55324e0e587d8991f15040a64c8b8c121782644c34b0625321e1c58836990b085c3784c839016180c41a4c818dee12c263fc4cb0bd5311e1e18c4698f32024430883298e72024430883098cb20244184c638d661f624a2c9d70836228e451894498c31dec36b4c578c6e20f262ac81110ad314e3bd86d8988718ac2f04c4181aa30fe1de82fe987b1c5443887fe9237246c4e688cc9877217c4184c358fd629d260cc3c9182f0bf4450c8a1123d30564e8883e833f067c05a8106911b270c4464c1383462eee5dd806e84eb09ec13a841e98230354180422d8ef608b2607c19d078e10725fec1a50d112fd61c6841a915707bc36c488b91560152444c88b11112efe12c825d0b9617240998137097e12ec5da4ba38786210a506c44909be11b2504c5330bc9225643c8a0513ea1d6c44a4a05906a20cc30e805093fb029407949f5876a31024f6c4e909ca1b224f1c78d042a1bba4f0c79f090e2e424cac99513b3185c3af8830932b31b441888330c3231024a7c85510b20fc45f2489f891e227a48ac4eb08d923ee477875f0ec223ea47ec6a90d991d76477875d0eb623ee46c806311f30ed441a48ef906220cc1d988d891d720244058b890c622d7246cc60f177d234e1f6880910b1232624286ec91831f4c2ae48bb8b3a315244dc89b12f61a1245cc485113f1e2c376489d842e0c4a44cc62d0d09224e1e98c5e900b0a3c0314681808e049a116c3c9107d037e50e80df045a0c64000836313d108b606f8a1d045a27c43f587e714222884392887513da0cbc4fe422d8632000417b89e881bf28744f880df0fda1fac500822d142108f63918806845b00044f485b518e9037e50e89f1000227a43f687eb0fce28045088a210b6a)))) (q (q (ReplayFast.packedGroup 6 0x1b42729c5bd194539462d284b69c9f1c7c3ff4e4d871a067420d4e4b8026003c01e4e498e72135439f4e4788d2157a722c6a90e1a1b2a721c74f0a3e1ea2720cd330abd38f61da89f517ba13b42f48e3d0abd356e40588351062356c2f24e3f8a1e34ca6aece3506d534b64058609106a20c414985331a5a357471d816d00c62f742f48e3d813a371271dc5330c1216c42ad4e39906638de14781e89c6b23944eb4e338b522002718c5a5100138be2d28c749c5b1c3c47e4e2b8c5603245f74e298b361ff2548ca9114b22eea713c5310b3a389607585789c4707dc0f98ba69c431b34364829103d1387e3aa87c29c3b0b2420c4e1b81d60c4270cc2c91415385e0fc8c529c2b20f40818e138ef62de2708c97f0d05383e495896f1c1b2efc1b44e0b82e21882704cc5f1b6a381e45189d69c0b0b2419784189c070d444034e0187a60bfa6ffc53508c6115a1ebc6a900a50f561eb83d5177537f63ea83109bf716d46fcc34d100137de09b8bb49beb16d46f64df393ea20ca1b1c34d06c537c65b18b490c5a2d5a543ca870026003c008894693bf0b244ef4def924a0bf26f6c3511001343e4838be71a1d37ae64f813882ef05dc04b81570271252e1a687fe88f70b9c10e41a7834e225c4744007806e13f423d8007129531ee0fc8c7a9bd32b843168ade993f327c5d243339bd20cf41998aba9bd32b0419b8ada9bcf379c195833715ad379e55d83211579378e6f18de516aa19045a34de58c6218dc5a24de396da2d4c3168b6091d723ac5b44de18a12144c25a4ddf9b9e11442bd4ddd95821c1c5954ddb8a3e14745dd4dd9831a053a6ebc1870375375610a86f49ba7016c02b86251a59374603b807b0cd9373e01f803b0af537360d286869b97144c1714dc39ac6370a6e4c3c307a62bca6b1c8411b82358a6e3c76d0e6d37160c6814c9b872c242498af08e971d143a58b709b830f4c420466f80fa19ca335c66f00fe19aa6dfc07b00ee19ca66ec19101e9294e23284ae9497294c5254bed832203ea535c6af0dd9054e05f855b02e614dc0a94a6796c617cc5ab4a639556035457c4a5394a62d1c2c68aac94bf296c312855894b715740b7855894af03bc1884a538b1216545544a4f934216244e44a4b96d22d3c2c58ab4948f2b8c56f858915d5290e177803b007a0c5251fc05f029928ee01f803d0de927960e389e4946f2a7c1a68ad694671be45664a2f95fa0d345574a2b8b62341a514c3bd06461062511c5b10dd1282e0d2833b083d279614181e893bf0ef419181f905fa2776637841893b70c8c0fc82350086162c64c499590f62652208c6ff082127364098cdc8ebb202c3ae48db8df2236a00dca1b0035272650389c89387280c4e149c193fe27024dcc9f7137126c651189b09343283c4d04981943e26024bbca2712ed25c64f9897092db27ac4b6496b942e25aa4b3ca1312cd25564f7895492a327ec4a849479416251a49cc3e117d9020e4f38082925f279c49c492993ca24ba01cc027007100be4ee802e803b00744944049804e0122021c085008501160428044808700c4021404580620112041c9df0105004e009808280230044041400f801e020a00dca5f00352726525801a9387291c00d49c19486006a4dcca3b003526c6533801a9343294c00d498194c6006a4bbca6b003525c651b801a92db28bc00d496b94b6006a4b3ca5700352556519801a92a328fc00d4947949e006a49cca2b003524be514801a80f301e400d407780ee006a01fc03f003500f601e801a807300e400d402f805e006a494c9db003501ee03d801a807700ec00d405592720152003c939000d241649c890480df25dc03748b1934222c244bc9a1112d22464d88890915326c445449019386240247fc9c111fd23164e088c4813326e404c48bf939222fa485c9c912d924264e48928920f27344b54281928e0a020bfc94702fd05764a3815c91cb251c49748d7928e235a281c9810a05238e4c0897091c326044b3450392aa140a461c9510a050a064858280917f242414048bd920e0a020bfc8e502fd22d6471817e82bb23840ae409991860262037c8bf00dd22c645e806e80ab22d402a48af915e015244bc8b100a9001e44b8006912322440034bd180662f425e5c035179536f640487d8997f02a465f4d1b8a82346a66ec54119b9253e01f894e8ebb21e43ae4b998fde2e620cfc331033d364e40688349b230d4c6c84d598e2235626c4c725185135861738d609a970d4c6c44c91868a352a4f1c6b113c52fb64068c9097d300fc5f642cd81120b320d3c087034d06a604381a881bb00cc06e4203806a080a23dc03708f51486045852097a720245e94bdb8d622fa2021c01f0085148e0458522808b007c0224bc98fa22f6a4fec723184d245643a8d928a5f00b448a4491807627f2171c03f09210b764088bc88127024c29740c180520302061c0290185031601480c48123024416e42db81220b6a170c09105c106e604882e2811f023c0dc41bf811e06fa024c039009106ee04781ba97cb00fc5f240f3807603ca07ac03b01e903e601d80f881ef00ec07b4221807a088210dc03d043503ee01d80fa818f00a406342df81220b7a0f6c02b03d906f604781bc843f00f410f4223807a088a10ec03d043911b6016846c83d700ac0f541e9805607a26bac08f1ae9) (ReplayFast.packedGroup 6 0x9c1a8812083631f3c404880f0362374c004800b001a3d620d8c80f00ae0024408815110a2212440487cf0a2a0fc402d81b1032a279c07b8f8f0c4e16bc6a249e7901e2024428884900ae016c4f386270b3e1a824f3c7cf0b2e351235cc07d1ebd14564fb851501021e4415983ef0f2a284c7cc800d0012002c7ae89e700b200b4014805b1efe2f3c3e988591f361da435c8fa112e21f843f68a1f138638a42af8d2d19a53e6e016802b0da23e566408723143d3206006800b00123e0a5e7c00d0012002c4b58f7f0ed63d74016800d0016002401587d90d9a25c437b87e1143e36244aa81f91f3e1b643f68993138624942988df50602281c06a896c94271e4402c802d00b600ac3e688090ed21b3c7ca8a128a2b27dc02c802d00b600ac041878f0a2e145428587931f322f3c3e688091f352f3e006800b001232047bf8bcf12e13206016802719012f3e0068009001625ac42c876b001a002c00483bb179e27bc6c48f88979f07e47cf8bce9f430f9c1d683809f3f0c744f94f9d8fce27ca7bfc00d00160024432886b1efd3e6e3b486ce9f33284c3f589f29f2f27bc1a7872f049d3e56006800b001220243f189b09c9b0f04726415b883a056c20c4f9390c633da643c741190d3e4643288329eff3dfc4c04f8f8b721a827c6c65110b13e2e3f389b09f131f844c04f8790f620d27aec009001a002c7ae8f8593023e0e3f089709f030c844f94f7f8fb626c27bec7df13013dee4dc83c305ca25427a7c65917a53d367a68f4f03793de60f780c917ed094e02c80270056093c12982a905bd3dde1a988009eeb0b241174f7390ae19a433383ef01053dc643e8f6f8e523daa7b6c8811ed716dc3fe4f69859228a27b3c58719d93d963878f638fd6284a7b0c02d004e016c764c4b31d9212da7aec009001600344b887fb0fae3d723fdc7ed14050c163ea83050ff61bc27afc07f0f353d762d88d449eb70f9c43588589eb326c43f28a029eaf1fb44b84f558a1e17a27a9c0d505fe248c4708c989ea316944e44f4f830a21627a6c18703793bde2cb8ef69e9715ac7a4cd150db53d1e39484b6889f113c28382e29e8b11d423b8ba6900b20cc41886cb02e220127a1c3af0762185c0318f4189da20c279fcd2d0c1220d441883af076213b40314f3d87760e0a79dc7eb0fda2ddc2348b429e7314b425a4f37888e0b8a79ac7e717153cce1c1828507113cc614f81c304bd3cbe164870b0f613cb617f8f25078e22da785c613106220d41498f0b00c613a434e86a708623cae0c3808e9e1705a40b68f0a9e5320441fb838095172a2c008800f13413c9e0c480f29e4b0bfc15083009e471c9c790c04709653c7e2328edc9e3b0044009803a9e3700a4016856099cf11ac6734f198c8a20f278bc52d0d4d3c5604d80c09e271f3c43b88349e2322046fa4f0f91ae25a2786c881185d3c2e43986130ac21a9c25287fc9e130a4c1db4f078a6617fc2ad4f058c3220d2779c32f1de53c0e4408c758b6e31d2780c031006a29540f082329dff022c04487b098db1d7c6364efd9cc607845464efb805200b450186130ac13be63098ef78a62156a77ac80b11f53bce1e18eef1c0e2102778c337065e2cb2777c38d1c393bb62d585ff0a662e5a74ec33b1d393bae19d81a508393ba60f986d8858b0b14773c7490f553b963bd8ae69dc73ab42af4e9787863a5a1ebc71107ad23062d8872308d223043664ee1825a17aa76fc4691dbb14c42cc85589db714cc7234ed98a6618242ad48b18a6618245cb41a9916206a276bc5bd0dd13b5639186ca9da714c42998de282032fbc69d809b0201376e0458dda9da31c644634e0d939e24244858e0c9a0f16f46834ccb81d616a46654bab8b4a2eaa767c90712f13b361e18e05871a381267cccf90de13b2e1e188409d93141c0494ec79c7e17a26e2cdc50bd13b162d88b968203166c2998d3b0ab23ab406084470bc6017c08048e991d21782761c5411d830ba43ec4ebf88de330a75bc5f51d6d3af61e18ebb871a36d275cc5130ce13ade09985ca9d431aa47504eb58ef62df2759cead0bd123a60c685e8916322c44744eb19a6617a226bc68909ae1a12757c2190de93ab60b0809d01813aae1b58ea9921224f2753c161013a0534752c44909be01fc2654ea38ede2d6a750c711118d3a7e3b78b3c9d3b0f0c74c4e9b8b662e5a384c6f70e121c0c57283d715cd3a661c98e97834a106a53aca75001e004c00889709b3317e46cc4e958a621572749c01112a93a4600889809d1b2c0c7468ab49d1f148c34448bb8b3a03ac18888bb062a0b9c1748559088e00f2746c62b0c6e389c5a74e8b868e288a744c781116d007e010801f00020422743c4690da12ed6234855c83b307645da4e85812e15a2741c4630ab13a0629c85a91c493986324847909f518ee31d8e609c7b202c3048831106a14cc71e8d5a9cff2ba43b88ae69cfb202c41a88330ec2236273dc6a90d9539e60d28a9e9cef18dc2b44e758ede2d9a739c5a50af1311648e89cf05fe21040648c449ce3065c2204e6f8b7a31d2736cb31077a2c1a735c5a91bf12f5e2d38bd69cd31dec5bd4e67842e123c7254e658ede2e02731c085011208da730c2050d0523be40588ee9cbf16946514e5d8ee22ca272dc76f16e139663b78b2a9caf202c30788f89c670d447194e558e46)) (q (ReplayFast.packedGroup 6 0x3bac1c58e0d1066217c4bb4df380121f4443a8df29e373e143eb8ec500af015c4b34dd18b36373a00ec7d1003a37444184e4f82c60532706c3c91ef50076004892f0fa200745028dd190e23e1200ec00900f618244a3892f0c2e17b478d89a10fa222544e087d700ee00ec01f802f125200741c583af12a237444bb86710c620f0c2bf89c91c1a317a6e8c0090c1224bc30b83af05de25c44168f1b007600fc60280091ba200ac18187e10fd6260472789669e371f4477dc6131ddf21dc418416f82de18842ab8555095d38b67be89c29b2b059c21e4d4582d606ea640c7dd12cd31963ef89c297db192c1e68844976718dc3414bb190c63192513c4670961041e06a8106943f16dc6514a1b90c2215a507c18901e9281e3208102940721cc7b549ff8c5a159a4fdc0d30c8615a24fbc2c303be08ba324c297043913ee32484fa8307060c21f49f38c8215a2129c1a5020d06c638c84b0822b16b44348800801300247cc40578fd625c2016c641108100ae404886110b1009e3168568801b21d43ff400b8a22132a004c02d0056320450f81b10012286c3aa8d4280130034004800b1902287c08a896b036200b4015879f0eda3e543688741004e1ffc43a89ff04a6015c4aa4027805600b47ca86d10e820034004800b1902287c08a896b0eda009c1a5834712aa27fc02bc70105921eac0058009001a320450f8971065e045402b83bb12d61db401389a3135e0b3c4518eef12a20fdc41f8a2693d70ad410e4115805a00ac716405780ae27fc3cf81b11902287c013802d001a002c004802b12d61db47ca86d10d9a1d043e6811513d60d2c12949eb83de0034004800b12d61db44aa821d05921c0415b87ab134e329c6298bb1144d04563cf800b001200344b880271eba0c3c18b8319069a0d2c064896d12aa0b2438087ab134e234408a87fd10e63d8208ac5810b6e16c45078a03034a02e408340578362009c6408a1f1eba015c0058009068e21d418783111ae620043ff870f043a01f4154843f022a03d42d081ba8f4b0b243d2486d90da0fb442b47a58eda1eaa150c2a105321062013c02713e509365d98bc0810726dc2b5405b8f4a107a02cc587193100a643882a2804f020c4ff89f70052009c006800b00120c6c02c89eb00b6289c1e48d451df60bfc0648123032e09344eb88a317da108c6ca8950849b27dc4fd8a07010627fc02d8a27049a164c5074efb93f6281c1268a0f00b6289c04189ff13ee3a5648f89d10b253656006800b001220347c54d4580b227ac006800b001216f47c44bed93ee093402c89eb010627fc18d80570052009c17f80c90246065c0de81850302365202dc05913d6003400580090fda270c2d98009001a002c3f689c31f1227ec126805913d6020c02b8029004e00246a2805b0f9e217c7a6812301f62fb40c788589b2b020c4ff89f706363d74006800b0012106c211838b1b2937662ce8e9493f701644f5800d001600243f689c30b3a27ea6cac38312a1334e3208cb097eb0e7420c4a1384ce0e1a4f7c31b078e036c17f41d983ba07623fdc80d106d093612687fa9267065c091442386360ef45fa424d80b227ac006800b001215144f78f8a84471c6c4014059801a002c0048f89001a002c0048f8b001200340058a13010627fc1118a0f13ee0c6c7ae805900ae003400580090ac6162c06a87ed1386334c4a3862d19da15a4513896910be202449282ff07760ef442c885712a2145c6ec8d950cd9088e1118009001600347c541ad90021ff439283548107003400580091902287c4b88f9d1362088c1268009001600347ce89b1075a20346408a1f10ea20d42f689710106289c4fb802d0052283c21181ad12da1fec2ae8531140e162c4994423941e002c004800d1ea216041d6880d10ea20d42f6800b001200344b88423126718dc4068f5d001a002c004831f01aa1fb44e18cd3128e15a44b08969124a0bfc485893280b7015c016802900b6157478d85330c49374e10d86f4840b081429043db87b6034417f4cd3805a00a45f8c609179f14cc2af4a178c622104499c5cb077604b41c14627912e24ca126c24d0c4d27be004800d0016270c2d78efa8c4f003400580091f090936004800b001a3e744d88083144e27dc4b8824d141e27bc18f8627142727243f689c30b3627ee2988d4493df0024005800d1f3a26c443a89eb0b7a06b2313c9fb07a618dc5e741ad8052009c00483511c6604ac09381ad01f5108e2de89ea849b002c004800d12e2088e3f6800d001600244e185ad1df5020e04181b1801200340058f8b12e1020e0d8880910ca215c50980090362285c5f689f701063e0450f800b001a25c418f89eb0c4e21947cf89ef18960c64013802b07de088c216824c810727dc0d88a13142e00245f6800d0016020c64089808107285c5038865101218ac02b805b10ae0eec1f783f10106198c32c8a0f179e27ac6fa86270c42108c41a4bcf8b163d4a50bc86510123dca509c1b1001a002c00489711f3a26c46948f8893cf10a4350484986a22fc228ac7cf10a906c64f989f7001a002c004851503623e241f8800d0016002443588590c56196c3348191030e283c503862712da162c64c8969124a0354013800d001600240158971063e0c040f78f97001600240068971005a00ac0fc8a171eca23f47b146278052) (q (ReplayFast.packedGroup 6 0x199469c506f8c562162836c8571c460c5a835c0710c2e1da2834cb8507922caa833c3c905fd419629e80f2a0c701c438c84b1095a16f40244e9380e2004c7494e3d80e20c4c3788e3d0ddd41860b2901aa0bf026c0794da58326369282ec7d50de229ac15b821a8c2301c4308861500c53f563f48b40857b1dc47ea82bca0b70f2442250598c6e33b207bc0f70329415e1de832719d1415603887551ada2012829c7e515b941460388469172e1b243668a5b09de0a44031504f869e20046dd88752079413636486d1096e1ab402381e8a09700641334c0b8e3a302a824c2ed05d625c2823c79510b9406e0c4901aa08b1d14574504183264102821c70d0ddd41060c58c4ca07f120c2bb503d95ca40ee3f18aeca0730cb456b503787fe0ff453a50358f1e21526d4c3531b5103860708076a0670f0c56d5031833a376a817c2550e7140b62d28adea0572ba4814c76f15dd409e2c1862d0d05409618d8c3ea0471fac589502186360cbc55e49df95b62b641c989dea03f17ac2f081650299407602e8628a037028c0a6501980e2216471e8854a02f2b6c56b8a9f15b23a6619283bd1d313bd6038800f1de9405659d90138fda2b9a808cae90eda2b9a6ccc6d70dfa1be456745f79b322cdc2fb8b54a01f1384265500d89ba17ac2f0816509ce18a226ec50509ba024a805ca0d0bd617840b284eb0c5140260cb8d4a84a702e419882528d0306f40df81670d01401e6a58047037a059c093500582da0ee27ddc34b0712073410e4f458322388a794c2b90f353c9e03880110026003c4d84ef9896612d4272846c9c7b063c5f24e23856e01d6038807494af0c947dd49498b2a25223ccc2e914ad1e5e038816100c5188e3cb80810f31187e30f805f0c45195e2c5865699cf00dc7a24a91806a388a50aca151521252619f89488eaf1d5c67348bb8a6222ea003c445000d377e3e98dde9bab1ac46ea4d479022351a6ffc5971df133161728f28986b1aac6ff4c2381463c9a54bc4b30a0e12da4b5c0710022003c009896a951f144c38c86ec950301c4008800f00262702464c8c91475283e0518a0e947701c40078013002228ea046c071184501d60088e3c80e707a4367407180ea01cc0388a75186a2a3c6628a97011a2a02801c3ad1b2535de4058d76a0030f240fc8f4c9fff0bac3ec4c13833a304a7fec9c717653fee29887d89ff31f8453a4ff793ca0e027fac2e507ee0c3a7f9c015018118fe404863e9fe30e4c7b44fef88fe12ba7f6c34d1dad3fae231855e9fd334ec04d8bee9fcf20443ec427b87923d3213bc27b04ee08ba7f2c7110ddd073e0e7821a9fc721ac6fa462786a626121d2c62707493f86104830e9fbf0f9c42b4fdd8e5235327edc865101220d23bbc7770f610be618082f904653f666fa80c09faf005c0604fd5995221127e9c27904fe107a7e8c4db09b21a2a7e7c1ed03a93f364068d249f9714e46924e778b0639da7e4c75111153f1e19186fd03f21b647e2c993124a325a7e1cd81108935be3b78d6f1ad13f0631884929e370b0478d447b862211ec18a4fbf87da2162325c0d30c9615a2280c5410296204c2f244f989f214043d44fbd8ede33ba7ddc3c917852e7e3898b9e80b7016c3444fb988a20b8a7dbc27908313ed643188348cff3cbc164867f083d3ece0a58386823f047c0634fb18abe02742f24faf8faa0d0c1884fad87160bca7d5c1a519c53ea6225846c9f4f052c2f44fa58fd629d27d1cd8d04353e860958129013603ea79bc4b51e6e12da7cfc72b1f3b0d2c3ff4f9b8e861cda7cccaf11c2e2c724f5c31313d60c42514c3bd14523aa675483689f2f0bac17689b89f2b05140b94f8f8fda2b5a7c4c5310b3615627c1c4ef02e2018a7c0cf7d101a186412380511eff0ebc4194deb8b9e17240bd81591bd53df6406883510620ec40284f7b8e8e12ec39b4f738a5a16ac34e4f6587e221627b1c86510123d863ca83ef10ad3d7e4358c4a94f329e4008800f002626e27aecd010c5e06440794f5991ca2672012c02500461ada7a9c6ef1ea61bb27aac481007d3d4e2408217007d3d462998f55141129be0538cdc92db29bc0088013001e25b27a6c31b05f93d0e0d185fb0d093cfe3eb830f0626063c07a444f896e113c2594f1d82da03024efcabb15ce2b5c5748adb13be2b6278dc2c7177500260048f3e9e1700247a14ef580123c72636c00918d9201600488049cfb00247854d5b8012356a733c0091cf922ee00488ba91df00244774e4b8012399a71ec0091c9538360048e3c80f3002403c4dbf801236fa03bc00900ed00ee004803a94870024521407b801201ea01ec0090079373e0048dce807f002401f4a3b801228ea6efc0091bbd185e00486168453002411442478012091a6f9c0091de928160048a0480a3002402848958012225247dc00911f52656004899493eb00244fa475d80121d7246cc00911b1018e0048062980705c40b2838480af1f54601401d80ae00743eb8f831d8a26026e8c6411079251e27184ca925f15642af816f8b66030200ec009003a24bc30b876100ad00767c2816f003a27220b7c0090fae374200ec0091e36187403b8613125e186c6f981bd1382268403d801d012618244a385ed00361f4401d803f007218b40b785b1096a1cbc4aa82c9024625b40d2858b06761a144c188a3083e) (ReplayFast.packedGroup 6 0x20403f8019002a11b4506805f094e0534880840b080e109c6178875222144b64059110884f07b4040807f141a005400c846d00be05348808407084e441488ec837084a20c2880c80f0cc6179a213c80b220107b640982eb03da14cc5ea84270e52204c88e81eca1ef1f6c87b5129a0f644e2889c77b16dd07b62138729084e1c840f650fb86661fca3c7c7df168507b6213881300321bdc2368a0d00c21c5c396912d0fa61e3c88981ed225218ac175837103aa07bc89e8b8d18a62dea3c7c6630f1e43ea89ecb890fba2dda885c7df1675324e5c487bd8fc22bba213c81305d6442c3de85331ea20dcc0a2837d002a324c32e84a709521cbc232855b084e018a89dc1f918a5324e40982eb22161ef42998f5106e605141be80150bc2130c28680632152129c254872f0ab6109e6498426a2732dd43f58aeca26b2e2c5a8863716d5441e8838b48a2672d9431b8b4a885b2e145a6863716cd109e040807f052a0b84213842d07c23e8406047bda2161c8c3de51259c0e426a887cb8518a62de27eac22103a91ef688587bd05d6204c00c83bb0dee11b4506806109ca125c38c872f224a18ac89687d3221e3f5441b81ed06e207540f79131226644d489bcc5316dd44d615e9014a2672de43bd8842a2632ddc897c7eb15dd44b6409912b8bd20dcc894c8372221445e5c58c5316f9442e88b84690f7a204c885864f222a4412885d10b2209449e3f28b3ea24b188c28c5123970e1f845765121969e18dc5b4511f8fc22ba288bc813222e44767a88373106e43ca88dc9d313521dbc3d551198d621f6288bc7bd1026444c3279101222b20dc41883ad1109444e8859100a20f18dc5b15101a21e44023dec6632216441c39186632216441c1f382eb1026444c7a8853306fa0dcc0a285e10fb2130c28881cb10aa1cbc3de51138cc6442c888d10f1fab3f545ba510f8fc61f9459c510da21a443c553858b166d443e2c18587155944365a38b330b222aa2885c8132212130c84751099026179c1b98836a20f43cc2349105a20a1f9c5c387df1681441657691038fb62baa87ecd3f21f9440687b8b86a1ff36b45a750fda1ea2baa87dc5e10a6611b427284970a3143ce87990f98fc243d287bc7dd16e943d63ee8ae4a1e72dcc3f18b86a1e32f2c17e50ef8fda270a876c7e312cd3c163908052978b2034176838887a315045e243cf879e0f445d2499590f63c144ca50eb83ee1dfc36c4977802225da758c5331ea23ac2720c6090a66399c4188c6d02c605b47a88e410bd143a631685890acd439e2d590d8a1cb2f9c466493790b62174404888687bb01bc49b83dc87bf24dc1ef5031a0621072871c6a90e261bba6fbc1331bed35d62438d74a1c3283425850df9a0218bc33486671de942463549090a1bb038c1ae50db85d20b9c00e50d98d521c448284da5831a0b941c48da5050a099a86bc7eb12cd435601e8316a1a718fc41a83b518d943461578316943720243c88a1aa19f11742ac503f8b3240fa866c20d062d432e1fe83ff002543262ae8a5b0181044e2af81130ab1431e34990c6924f1c7449350c78d1e1562862c6591f2541e63c99078a187123401f40f181e2333a5cfc6a9173d43061f0838292ef003c0098976a17f1234247800f007d2726009800f0022272285ec3911bb535e645380449937203c6bc42df8b2a1c2c64d909a849f0944127828905bd42ee031846b0ab142e635886af007542de14480909aeb1c743794ccf8f261e5477a4c9b99361fca603c3f710222172411cc070d0d0a36277882310ea0a3421e843902d60d440318287070a0e046ba818105da180c0a7428d89de208c146806302ca300c1c182a7199d42d61a7843908760b5c0b580629d131e0c74450b39a8e215c3c78ef4a163084418947bd8102018c3de82e10ec60a523dec7c10f7a0a52857cd3b1f1205b42768062a15b18c42c58ceca1570d341a58048a153166c6784fb58c2620247da4da19012218c6d050a78e5e16c41a58802a14b2d3c55a8b5d165a2c645818b69077a18b432b4f2b8d4e3cac34e4f3f9e7e082401e50a398da1b0c0b685609fbb16c47ee50a1901a1f6284fc28504d142760f186cc98a71dec6848c52a1370b2477550998fd62d2284bc7e715bd42563098bb0a1271e5442b43ab8a621f8456f43a987560ea403150918e2223222a6c7cf0fa61b3c235854d211f20dc846c3b1075e018a845c835106242261d88c6ca10f12ec5dd5085875e185a841c8611ef93e0643b8f80a1031f3c3e9879310ba144c37a507f87c20c3a7dbc27f1f6d41f60a7806303160ebc1318380a0f71f8c7c1c7e715c901c60388f829f0301c47c04f7d80e23df2004c07100113c2e0388f0a98db01c4636480580e2201273ec0711cf9356e0388d5a9ccf01c47334d2d80e234b2477c07111dd392e0388e4a9c1b01c4706401180e20042007c071001d004e03880128c2f01c430b422980e208a2123c071048d37ce0388df29a5f01c46974a0580e22812028c07100a12256038889491f701c447d499580e226524a7c071129d27d603889f48ebb01c43ae48d980e223625f4c07117d10126038804897cb01c45f2406380e2018a83cc4850de541de0388075001e004c008803f0de541d6038860b0c0e018a839c33f0b1a1fca838c6ab0d5a2602748c07100263a4269cc0710cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x457e40983d122c61782181c81301020ac415581ed1a663e9c2f4807906e605142308302a23b003c2878fa7902615047d34fcb90263f2a0afc81307a2458c2f0853f1c590486090815f101644726eacdd5170d3b067608f9996821fb45764ec18fce414a51fc57f0aee16a46114a3b962a3e6455f49e78f3a28ea4e0c42b13cd26865b38b6515f6448c56441218e960df435d813f0242100c203808103da34cc0af880b106e17a40b18ec10299116e1b58b1886070a54031415f86fa1c8c881401f803e27a2090c74b06fa1aec09f83bb101e28fc23185331d6204b4213845b109e198c3288e410fb202a40a68079138226c401c803b12a226840af840107260c0c1b59037024224244b6893d1b69116e407845a947f0df43918a3f06fa1aec3a586631a66203c4278831027e457c3ec85e901520bbc1fe8f270fb634e28afc53f0a8238b28a3c38d06d528fe09f880f147e451c29f854103da01dc20051478bca17840c58d3321ef02042004a3f901e0df436286bb027e0ffc22d87d70a7e150401e80390076458c18985e3084e05340af8ed5094e1c9c091835c88b71f642f285e10152458a1bec13f06fa14cc3a5914710263ac40a58373106e458c2f08a3f07c60f9c22d916b22d1116e32e845a947f0df42999147102604fc758814b22c617841b9883706f61d2c87b915f147e10228afc81307f2457c22d50f790260fcc1fb90f722d7193c22dc01308b543de29990f70fb2112c6df859b1b9d43de87b916988ba36fa87bc65d21ee3a428b1cd33089201ea8a3c37d0e9644a44058eb1084e129c76c4e9d8a663a742f15109960a2bb45a88b7d156e1dec6d68cab108d3a76213855a99031974009800f1b9d2e6e3f38ae8947f117403c47c19d3a3b2a3a5c07f0e95116e8768f26861b109c186437d827e283451f8813222244248a3884f06fa21cc41b837322c614fc2f4437d947e28348888813173604fc1be845b075a20da22dd109228e213c8a688850c9e32021beca3f141a44448849147109e204c09f87c110ee458c29f85e906fa0dcc0a2845b0e5a018c0f58294a2c7283425391630a7215046df5163902617a40a591619b9e36fa8a3c8131061374e38d8dd2a25b003c00d512ba1da26c2640c013001e3204748512383f22eda5cdca3f1026283409f81ed22552e4e5c98b0306362cb25c9cb93173528fe506914d027e451c8969111147e101c87e8875106128fe506914d22be28fc89185e2a2bf198c8aec5e122b714fc2a0807a947f004c0078a3f08d9451e8968a0d027e07b42f4911100fa43f438c8cbf1c9e20da891c84f1061109e04e912283db14fc2a08078827f07b43a58011084e04fc35686c522b504fe213813f10263ac41b988372251109e0f6813f0e96004423484269bab1f9c575474b8326062c8af4427884e0ac415a807d027e14cc0f6801508b21bdc6998dd5094e451c8b181d722c21cbc394855b22463ac440591530c560eec42089d113a6261c4d4915d16ea444c5b88acb22ae1d2c3d583e922cf0b24593515d8d6e1f8c8ae5161827e01f425380150a6645848b2c80b21e5458e299801522c2452e3e6914aa28f14cc8a385e29d3b381c74e4dd58572125c6ea51618ab6448c7584fcf8e9645745ba4427901e01f409f8533002a109c758413f83da04fc7e786ad0d8a456c00881490326457e69985e2a2b70bac15a81d584ca07528acc3f907f600427e7c13f05d607b400c846d141a01848ac81930022023413290fd0e5e44448ad8fcea2bb1d0c5c1515b90261f4c41b83730bd145668849110a2af2b2c5b78afd183a32a470b514f95ea2c7c59c8b3d16762b0c6e2c76f1f8d04fe00c8015027e1f343e986bb08da283402f8dc50bc104fe0f6914f0d8a1c8c699813ea2ab379c3f95133908220fc2168771226545463f68b3ea2871fb4585413fa28604fc0c98011011a0ac40ea87d70fa217a40b18837220904fe2f1813f0022023415881d50fae1f442f0514f83da00642368a0d229a017c00a814d0bc6453c89685e90a724544339515397161f8c5bb5151a22220dc418887b1aa1453e00a814d0bc6203c42788312221450e8a1914d8326062c2f1c5e30f9e179a8a1c011011a450c158914b8fa207528a1c015002202340a682b10bd21f5c0ea422187fe0ff400841ed83da0884253846900fe14cc00a91431ea2451e891855aa287202c89451279016440a891c1610299440e84f912282030404854509f8fce440a213c14d02c20c36253855a844307b4040807f0dee109c35686c50442130c286850f1daa129c25487110e4e1c841869127080d0c3689e830d176244125c7cacd162a2ca47028ae6861b203c00a83bb171e441441b863f08020b9c84f81d503de0c341849149228e2cf459f914321f54526093812902ce03128a3d13f228643ec8a2c7ed15d5450e4dd89bf131e228c5db914196ca2c545948ae71d762ac289fc7ed15d144f629c85768443109c36286ad1daa07b4213807f010208842038467224f4414134c80b13ea20da110c4270d8a1ab40f6808100fe00541dd86f7101e198c88085e1029a1f5c29c805d02c6057c41b8ed5094e12a424b84a50e221c9c390869f0a321dac13481d503de0884186830907da04a48938b8717062dac5698b2f156e0ccc16f5127971e449c87d89bb131e1b6480a442783da) (ReplayFast.packedGroup 6 0x3f5606284eb23de3f548db846c9fab47c4062907508ba3f528f9c43d0fee10da7eac0c50bae17540908fd4a3e347bc06285ff222147be3918e2c9fab32042248f3305da36fa5ecc3af17b138b67ea8e2d08be43f27eac45d1c5b03142eb85d50ba2048464091031d4a236430491d508920bb4716444985d6098c1c440c5818a005c29f844908963f541bac80b106e17a447487d906ea393a8f2c5170f3946de22f911085a30ea416880629fb336547ec4c1195ea3044553437986f22c4a7eac45f08ba44425e4c841020647a2168c26105a1129e58183c916590dde28485170f91031625380c51902204c8f291ef0bc217948af91b7179234cc1bb8719075e0a3c04091290d761c947ea51efa3ca129c0628c811026048471f8fa70bd205141ba91ef122a20c442f87f50fee21c443987d923aa458438c81d1061e0ebc03186f708ca1cbc8f94d4790ce351a8f7cf85094d47b65778c5315cd3f566928fd4a3cb129c6408813106e3e163919128894f47946408813225220dc6408813018a04848f28f85094e38fc2f4814522520ebc031846521f9129e1758813094e46de40985e10bca137c0a280629f0b3204062915f1c7e3e9c7c2511b82920e2261dd11b0205129e1318381075e44a20eac2eb0d62075410a801082570bac8f540c5a3de14cc23691ed0e5e1ca425484a700be283438c85410a721f5c640881302421bdc61d91f1122a20c43fb8873018a46dc8fa40c5818a06f409580f523eb0c448f9d131229e1fa48ab51f1a3de44a261dd1ed23de32044098c3b225147be39191eda3ca46928f5c07900f601dc4f351e9a0d22c028f3cb2907922bfa103c7d70fa6081a8f2cc811026119c8479102a2af2bf459383c922ad475635d87d8840f004410381d48bbf177c1c4519b8292194c2f141d583aa0042640d19b239247544058ea5106220dc3fa88751aa2320423651e396ee1fa45a1466f810219ba8f0c219061d477e8d089eaa3bb32ac7a64caf8fce2ba45738abb153e2b5c0fc877106520f4c6578baca3b72aec65b8ad6a3b31f9c5774ea78a66463c7538eb0a3af2aec56d8d4915ad3b568ea880f2336217c6968831106614bc46c828f0d763b52811d02315b147568e49128a3a72dbc8e8c7eb15cd32062998c80a39f1f8c5b751cd8fc62dc28e5cb29077a2bfa8e4c72323353e3640788691f1946b630491749a9307e46a4516fa2de46b456c51c59c0e33ba8cdd1c52335436e86d87d8a38f3b2c72e883ca38b11a48bb51c399de2b6a8e0c30f02220c5a8dfc0751dea0c52682cd0513a146c62a091b0a37b028c01d4e6d9cda2c728dbc191236d46ee1e48b08a37344845c451b78312178a0c0c6530bc6060435142d185a20a5272ece5d165546d67118314a367203c2f285e90cc634ca8d8c7d7062e01d48d5803c84f31ec413c87a8a35f2a9c5618e19163d46b61ce8b089b4f058c6d351ab8fae084c18b4d9582da36528d4d14315b1469e59583bd1601467e8cf8af4a2cf459c565519ba336469629990fca34707fc06c8ce6a343026c01d519f877a2c7a8cdd0f31d4a202c8cd90fc86730c8419c8aa0a33b46743b88b011b822c5a8cecb151b822bfa8cdc4a7190146663f18afca32f0b4c21c51878fce2b8a640cc811d62461c2ad519596e6464e3f58aeaa3232c241e48af09f8f3f1c53c50dd862e0c3c86e803aa31f17848c385e8a31b0f4c57a518b90163ac476c9187831a109a8c2c4a7094a1a728c0cb1307862c9a752c6090a5d384e007814c99031784752830c86f30ef45934121a30e117c090430b8ede384a090d18708ba0c2c40991870a7e3204225844906f20484397853f230a462c40991111a4a24541d78409231246043ec518b91b244428c2c53f102646142f5837b0fb1461e1bc8723024213ac8b6846c86f30de422f9186a3130ac4155829494270fcc1728a12a30f0de422e90fca30b0fe43318012a30701e42044c81832632028c0c2eb03d50de61bc8469024245ac1bc51718cbe44f21bcc12106161bdc29787110e4e1c841bc91710c0644128b8d1710a5d45fe0c78ef4a2e30eec8b8917502bf2e245688b7b1702057c581517187c2221488288d9075e399a1bcc1210a5e1c8439384a90d8a1aec253830b22fe0de43018ec086f30fdc1fc83e705c20fec1dd83790a8203ec1ab8ec1229223648b883af052a098c4c0437987f20f9c17088131d8223641d7829506f21f628bfc65f22fd277e4ef8aeca2ff129c24b913c91f721d447d517d968645e63f68aee8c0b1814031430b861611a48bc440b80fe102a8bdc2b910a945e618586c50d763b548bbd14522eb1f84215c7df15b910a6214842b0d4945ce407886511f545168a28b3ea2e31f7c59e8b3715862a9c58f82df867e0b7a8b7c39707262b6a185c121061645b63049128a2d71824879440b8102102a876c013001e3c9c00890eca2d30b9c174807a990301fc0c58d330bd50c2e09084eb141a125c2978fa9002e14fc253874b2222202c30185eb0326320487e830b0ce602042038c3108150c2e2bd87d9061612442018e3390ea38ca640c80b0a7e006400b86632196344a3a5c165031605321bec53919010c36299830d0bc90c0e41b83af0762119c031412186fa11a41be87230241057e891813f99523072090c13f06fa1b1409083030e96057c88e845f1c59)) (q (ReplayFast.packedGroup 6 0x313440791f71936406c9099234829b48cc65f8e4f029a48d66af8836a1ef01fc87b521f87fa24da64dd21f193548ce1ff8936a46301fc00b84c7029a17aa28ac60310c614546ad5121a2423f82917cf8f15e9346e0518d1b0bd613842f2426d8d9e09b414a522d830a063c094430d861a488a915c05f09de323a709c7211c25487690e8b7aa453203c1fd80770c031504300522789c217aa912d16d05fa2bd2911ca09084e2f3a136c6ad04d948766a48b02a1670b941fb90b320d94806008801312cd31962eb8c649c27057c407921d21e6480487e4c7f9c26004c63f522187fa215a90fc65f031e47da90ec15f10c243ca90dc1a5020d464e8c990f916e5464e3ee9192a433463c5e7521793a2247c52b4945928a307290ac55b1fc23ab475852138a7217948fb80a31c9d16565718595153d32a665488daa42316cc2ac520f8796376a906c63720b5482e29c8f3ea413146c3d84f3f8a7e150479f52078fc62d42697cd2f10610ac61588382991f178464785e6a40b09841c05203901648063048a051062014469781631d622f3a8ffc2550e7d47f6075846f0af52a2e0098a8aa387256c17687d89fc314cc2ac4fad85ce3f824accad91d962b6a0afc15f238646523c3c83d0f0e3eb2291c9590a45180617686008f0b1e1423b86d6a3f70f8c1f28dc88a472e94291819d0d0d47b6043808908393a4e0078e92a39314ac27846db806e00d436d4fb390263eca8e1c15f21f13eb64058609179e20dc0578faca24f21dc41c5121979e16cc7564fb181de11fc01f421f8ef62c520afd12719261c9c10f910302be2bac6f9887b16f62a5450e87210616048437b8ad10fda2cfc299860911623b742af85810b6644845a78ead156a38546298d1714123d444e881f303ee19cc20b817523f5057e10f815f16321c845c0830b165a0f0c67789d711462bac702872715a1087e393821e925f470c56c421f8e420c2c0af910302421bdc497874118da183c7d889cf132e45d4299855f043e463a7d8ce150c5645d4299855f02c22822497c92f13a22ffc8ba88b10b0216cc3f98d058fc2472455d492f9a0a385431591ad106e0ed41d991750a663ec44974fc5865a2a7a0afc72702bd087e25c873682bf440c10f8c6d07620514390830b0ec21d7c3a086f71f8a2dec0af82e5070e0e0c12a83bb0e7230748b5c99b13a5057e5bd8ad117022c0c0af91230776129c4c59049132e40ba7e2ce671f8a24e48b588849f8b45d43f08fc515ce2aec56b862b03f247b2682c33322ea1f8429986090ab22b6456d8ee50b02341467751fb8ad247e60678ce681c7038c01d44f989f213fc4d38ca718c147de2bf849d0af13b8e7e290751dc547d60588a90a3930cdc1a08a9e82431b0c09050c1875240d2838c841107a47a43b891e6a06b0b9486044a7894e2e227e2d07514113e5e33190348f1f0dec26385ea87a30ebc46c421f843e2e24390910323922e24304878e843f1c8488186f7043e1f5435586ad1f8a41c4393814b16f60f4488a88d9075e3ccc7338f9711090f465758ad10c0620c41e8887b0c56193c3298b2d1de2314c0078e1703de2c0c1f990dc9f8b1c84881916b235a445210fc7271f8a2dec88180c50d9e1c8431186f713ca47d488a88d9051e079473386bb110a087c4c051f595a227945758603106220dc43d83b1075e06e45968ef100c607a470b8529038a2c0c27884c31f6647be1fa83f300213f163939103018a1b3c3908fc503ca23648e4d11522d73bb48ba4fc58d9e07a414791ad106d087e4f281e9051e1aec29f847d043e0f941f180129c2f07e47e28e169f670bac1c482bb0292004235dc2ed1f65087e0f4828f051227941c086bb05ca052410f501d88de3322300c14b07a23ccc1c185eb20ea18040b884e10c5124be2999075125d087e10f82bb002511f623e807a9f2f0eec1f0815e9d231a8c25586a08d77279435d81e89b93003c7484c03980618a2302c2e51f2d1806300860498cb3ccc83a46c580c2407235dc28f0709177635586ad0075031609087190189176629f8013029217aa062c0c523ea182487e8711024345ac8db812108be47222a9cdc91cd90b465628b4b196e2bda090c723024203148fa88d9094a204c2a991ef0bba0b42252c8130fae176c79942d185a2117c8fa87211026154c09085eb02961294175885d00f601e43cd44a58d7636f2168c7230e42204c362916b0aa60314275812123ea23643078603075e399c44282d1092e129431185d908be204c4e68c648bb314642ec85dd23dd47d68b5910498cb31940a4844900ed3196748801118c945b656181f915e945ae062916d0e4645aa116cb2f16fa08b458251f1807e00ec2be51ef8bd6112479982ed22c545ae234916b018938b63f68ae28aa738b42a98fd49dab44fc59e4c8196fe2b545988b07163a448c5e68d488ba32b3c5bc8b0103f2443a2a9ced50cbe193406285d70baa1744090855320ea11746408f3308920bb48b051cda39a2e0a8eacb9b170541261d483849dab38b40628ed50c123f5639191b69f172d243f58ade9dab3b548f791109dab3f547c580c520ea04842eb85d52092117476a50499e661124176845d21ae41227c5c0c520ea04842eb85d50ba247542318c8108920bb47c590489fab03147ea860923de46de69f8add0fd22b92477c87511dd) (q (ReplayFast.packedGroup 6 0x402205bc2e11d8246dc05b8539189a395c73980a30bba35dc18389fc816f46a44a78d711d8221d443990211daa002c92d80b705c240dc82c9133139e275c4518c87228141661e1921e990f321c1a587ed15c62b6c79fd09b1575321e4cb890910161fb45718adb21362aec79f8c4d0bc204b425c836b190e371a81bc7ed153d4086005917c816f3b046b88873129e002c05b9021163902de3a5800b129e3b046b8887310ea154c05b913313a2247c7b384170fda151e5718a9f15ae035473b40b7a21a2d4c5a18a2514d22ae45988b6d170a2c1c0d28c41064a248c48f88d511c225fc49f81071932106c20e8547016e18e41c782c124b1395e29c8e56a04344345888b0d162e2a8c57886371f6336046c14f6796662c7c5538c4115e93616271876685c30b848db8fed236e0b846b88ec1105223642f6887310ea253c005880b029a3d9c29c8d8503ca3eae2d285791f6215da7b3d10d22fa0c2c7b39143221a45f47b387ed24b50bde1a682f69ecf2b7c5718a9f15b624bc31b8faa85c33b046b88875129e002c1708ee1a36e495c8be8eab9daa0c2c5c7d1a90aa635944e889d7123e228c5c78e4f0fda475a727cb1f15ba40849124df38b52200a170c00b1ae23b0441488d910e621d4405814d236e0b846c281e706aa27f26c2c5390d961aac2d285790aee120c93342e1a21a0b8492d874b22fa1fb45718a9f15b6416456b4d7180163b040a681811ae230b44a587ff0ffa0c648db8e67071616948be91a924b61fb47168ae7153e49ac56d45e7878625120c0c80b0c06320c4188293030235442f383b69ae3002c760880b029a46dc47d8e6707161ffc3fe83190b4a16f4170855324b61fb47168ae7153e2b6c9348aee91df21c44058e670eaa20c447788d8997f128c3e5494f9d8221c4405814d236e399c3aa883111b21ff4477c28b051e1f2c2518d4285c32c2c5888b0d16122c745518af1044318dc7b3400b9d82217c40588591a520b841ff8be5029a1ffc855834b1296234c1108e4f1e52142c28884b1129e399c49b800b071620bc4028ed50fa617ac09691a910be202c42c83bb11de1fb45718a9f15b62aec755909a929f34a4288880b2482183c91848ef9a52217c40588591e5214441dd8b37163e35c456e8aa71d76399c49b800b127a20bc4848805228e1f4c770442188422bd23a5d25115bd108659b8b33163e2b745538ebb18de36b2170cec1029a217c11087ff1016216469492011e521ae46f988ef069e0d444a784210a1614449158049106a12c465f874b1d4a14fc2f542219d8234a442f880b10b20ae47cb82e1206e432c1ff82210ebb003c87742e19d821d740a6885f1a52202c42c82b90802062c17087d320aa46da6adcd8516650b864058f971ab617ac170860d197e132c937c01908aa344a936ccab1c0149ae1e19269834a2512933c26d1a3634cc26585dd24c935ee3648d7b08ad499627186c8a4c721ac3ff4da98b7a36a2930c5bb24c13dae4348f6aa4c30d4c403525fa4a60c9454f525d820a26ba92dcb3716662c7c5a18add154e0f0c75e8e0718bd49666ed868aa4af0d4c76b42e18bca17ac27084cb24920b82701c8810b76380a620c32518814956237851b0959494e18d831f154944065b58f858fc62d8a72bc5a5184615e23fac3bb06d505360a68f851016395c2998d2d0c121fd42ad8ea70ab1002e405885f126e399c42c8d291ab620c429f8c6d00163ca40b19100a4a31fb4599524f96e21fac574524d8e862b9265fccbf2491492e5728abb1ad22b6a918c52f0a7e48c2924c0170a82002c2f552419016217c42c88311abe49022f3c16302d2114c2f385050d45395e7ea814c991f03bc4f541819906180c4058e5713ea2f742748181191d491e7038ebca48b1fac57152439a7e2b92920d14d191d48fe1648743187535be3a18d6ea47b1f9c57351cfa39e2df27c2cf85029948de18e8335154127764ee8f4ca4671fac5ba52238ec6031290ec00f12cd484e5c187711715480642c885521ee3ca28fbc5330bfe16b42ac512d802244b28d2c00f240146364358fbe9bf316ec6fc5113838a00f2830c1a50219384e8c68b0a99d33b945774c9ba2262dda63fc5330c12356a49bc75f0c1a20c2186c31d15d509b62f090610bd5053663f8dd5029a1c9c63f814d02be384c090826d101e1ae491b914484db31fc568830d1c2605340af9173165a393c58c81211702203c37b8937246609b49119144926f2dec581921d179a448a186cc7f0a6645120a6c15f1c26053435c830c8a2b24ac8a3414d82be053490990f2829b46940af8e1318fe2c6437b8b81165a43cc28a893716d22dcc3a18b7b0eda2a545308a1d101e47dc62685e1025a12e46e38999133a265c48f8ca711ca26943d487ab0a3a326c0a68b4f1606332423a836b082633a249bc3bb126d48ee3b081e50d9d31fe63f853322e948e658f921f8fda2b6a63fd10321f231fc6268121224245d28d6cc6d106e1b3c8b4c28f076d33ee02f84ca98ff46b488142e180321aac689426d91b21d84307860d22e6203c919921f19ee31fc170882d246209b48b48cfaa46f18249114e4f901e218c30185150d7248e42a08c8310b2393c91b8f28a473180c4318d5aa46f14442f1521390ca383487e430d901e47dc18690fca3ef440c30490fca0372d2c3b68b4c9937) (ReplayFast.packedGroup 6 0x159c23a84771cee033c3258a910db122ae20b8ae30c6e1c8c2c1856708de39dc0648ca71e4622ac2a34f2386a6011c2de8d4b1e4612d4340846700fe024a93ccfed160d49de7f2814b0c1e031c056527588ea1b5a6bccd790215499e4778ec093b7093c8db924115d223bc4ed52418fda093a8fcd1b70fde49ac15e4d7d8cca0fec42c424fa36e1fbc15e824f13a235f459b8d8324d62d0a127d1b7167635f43b6824e9cc3204c933424f923e1fbc15e91b7167635f43cf8add163e2cdc9358b430e4647e43808ac31b0627544eb897f114639842c0910d06a63fb40238af50636325c83381ef0192093c6a5807d0d01398631b8417123e291453f8a01241e159c7308aa708ea3fb491d8af4a41f0cc40d286890f4e107c20e839907360f3490751f9a36e1fbc15e8b3b24d62d0c59b8637194e105c48f8b1f15ba29fc500924115863ba49398fed154e443436c86d70c9615a40fb91f8a4e72b0c1978af522da325a938c2c9187549068db87ef057a2cec9358b43166e18dc6538417163e49c4553910d0db215a464c81ef01924902455c8ab191149c65a18ca7123e2cec56e8a7f14023fb457a87850dae11d491d526ba4be3b02934c7ab1a22107a933cd250696482a92fc85f24b3399c49b908ca4a30d4c3744d7d9afa2b72920cc8915e935f659e88ef1af917ee2fd81a183421a12644c2e5191148ee1e4831b214548c616087aaa45700dc01980351e950f46409883107a220ca90ec3f922b20fec009921ca44b16f43134fbb85ca0c447dd8316a3470c6c48f841713de3d3417f91a30acd412e409807d029217942f584e11b661b141c3904b099508f62db823ca40f481c5a45201a3322c128ebc323192d46c62db86e8a24346dc6d4cec11a9f21cc63a4d3fa2e6441215ec2bd05c30b845754765834a0c94620891b020d0af63b282bc971f21fc3948c2c8ecb3b0447d91b6857b0b8457382e115b20b846d48b8f15be002c3b291210c562ba415e8aef15c62b6c55d83c312b246dc4eb8fed1487228c84d8a9e857b44843b2800b15d219bc6a7834b1f5a18ac5778ae315b60f0c4ac858313a2275420b897f1a7e1cbc73b8567153e032423781a5062a0c4434481ef0faa0ba428d82bd1486490c22f84b104761b328a8c9d1082e39da5c7c2e1171e2b7a600cac11fc22bca5c7c2e1001636a489087650c562bbc5718adb1cfe2ba456b858319da2a7c69f8b8e8ecb448400589db15be18ac331866510be1d944f88a7315c62b6c5748583202230041b18abb153e1c041648d1708ee11d48db8e670716282c49f8417194e15a45db80d3019e2a423b2cadf15c6160c5398a3515b62ba453a8ad7052e1d9455d91431b222a7a8a1cc99136e3102600c72f1f3a0d2c401884f237e16f41068315061e0ba407a49db8fca2bb23b2c7010592352419189211246247c24d898f11c224fc60089db181e1d92890d1211d8144761fe911c9b530b8456e4d3d8df235a44c48cb685c30b848a842f7869e1cbc40342e19a7a450c17b82e10ca218ac760880b0c0621cc41888351b5227d427485b70d4e10c44004da990e6202c3018831106a0a4c1db816902da46c443987ed163e2d0c59e83c30ee2211c4e889d7123e228c7668ac31b523e747b351b190e6202c301883510620a4c1db81690b6e3c5a8d4c9b71b59462e3f38f2685c30b8469ec7ed16750b8617087ed1d8223ec69e47a5801e004c3d2511d90ce1e4442b42e1a2860bdc88e87ed05c134fe2de80470e5e37843398191030e352a210c85f1cdd0b863158b1f167a10845a183c3238e496c4e889d711460b8470285bd069a261456144218fce2d04405862b10be10847378d3ea2670d4c6b947a58022270a210c85f163e0e3459b910d154e10840d28f9d158646bc3808941128626a44bf86850bda20c43a087a49f3b1cbc7ce512191de46da88ec7ed0fce2d0469e88ef90e21c7c47787fca22b1ca42de8d4ca1e325fc6c34421a33e1082865c4e9012542ce6ed8688a0fb202c4ca4827904e41f2857c83b2265054600a81509cfb21cc73e4c8f802a323a095c2ed025536963048da486fb19841be482f832620ba146c28d1229415639090548c03204c3004fe18e02448a4ecc0711fc1265643d899513b227d2851c2ff01b603648784d7b8d5635ea83ed08d1a252f2641d8bc893bb0c6c4ee4151a0fa0542835c80d222939f62d68e7c9cc311dc7304c8f85d2323a82ec6092241385e1978e1682571f540954da5a31638d2417c07d1b490a36417828c9d4f0d1c7c74c65902242ca2eac5d518c911f68ad847c8bb3204c2ec45578aae3a9a82cc53f2361409e41790a284a71644129502180324172804c5ef204d002640580089f2f203c7cb4bd9901a2f627f2d11d0a013f8614990ae9e1714c481f4ee18d523f92739c4ef20d5395e4068f0a9c970864725455386be154a727c40d24bd3906356923a9c6b18247f04937901624da35dc8130d7523ee40588fa94df202c72047578d521d5a2b9c57314dd01c61498070990f2ee44458ba5190e22226bbc0870112107a31cc6391ae306743424c878eea07ee0fd86d885ef002c8a240b78c6e3232005c0b7029a0bdc0054c81878633bc71a9146929f2dfc640870115a90c1e3f68ade801735c47608875016e002c4a78ee085c3247c58f8add15ea393c81284230192)))) (q (q (ReplayFast.packedGroup 6 0x253e4388f9e8187499c06149478a7215dc2bc927f0906251a272ca9f0fce2ada1bec4b50966139404940c393f20df40618a3d129e2e1251ec0c306fa3aac4fcc37d0186002c31582050a72169439788ad1daa45f42fd89d113ae234448f8ca71146401c4fc9243147a0c6440149f981860df410288ad22fa002c330865d0c5627f418c89f8947b28f480988db08de15ec0648f23191f0bfc70091ba93f3401c2fd89d7114627544bf89d11daa27e451ece13163e2a9c56e8ebb161527e64fc8591206d27e648f88d1003e1fb451a8ad915b62a7c53a8ad713f23d0c0d2829707b60e3c85945fba33a17ea4fccad91d2e2a7a2fdcd63232221122f3c3531be50df6061800b0c5608147d485a506fa0a5c647917d200e179c18c86e9236d179e91c8ed50bf62cec5538add161606941c685e68bf70c2c8098e1513a627544eb89a912fe228c2fd83c30fda3cfc54f45fb93f228f455f8aa30e020b2464a909b034a16442fd87b11fa6403e1e68dda991f169429c80eb069a37cc64784a10af5401e7168b36991f03ac1a68c8f22913ea61028d738b4a2ef2630c34d1be531361a58d72928f308c0dcc5eb201e1792061cec11026081429c80c3238616940618813040a14e44a381b9189a18ac33080f30af611bc6304d998616346c4e889d3194e26a46cc8acd165131868be8d1b13a227544eb8ca712fe228c6308b3b1672236c59e4c618616318480988db227d31865b78a1114aa2c9c5b18b7115ca2abc36b8591241d313629c857924fe308c07985eb189a01fc80741b9928e030c31182050a720b947e68bbd03720df41f990070aea478c102837d0cba18ac02485391f9a31847d987f707a2432c25784ed1f51401e6ef81d1062d3ece259844b1df131861f9880312e21bdc0f78c61226d3a066298b2898c3314c8e841b98a723f341728813227a11446e781d103a6120c8f78fb307020a2c0dc437d8cba1984008837c827f04fc6304947818608144a38b431d0222b48a74e81a4f63a04075834d0cc2401a4a3c0c3040a251c93d920a959b2de4566913b8e8635a27d6c31b06462aea699c7eb15ad251e10288ad86a61cbc6f944fb906e13c484644c5a49a2ba2063c31b05fd030e40982050a72030c3ea86ab0d5a44ec6e78d33098a052c59d8b37163e2b745a188ad09f618ac32e8661107a1e944e889d7123e228c063894724e5031e409814b09f6197433087a515ba2a9c39280c70ffa2bd47d683c91f4e36d4265838b0ebe20da89dc5a50409271e0f386d0818f052c29c834b01de1e6405683f307ea031c3078fe4904f1a244e38c8c898b030c35686ab0faa204c10285391b9e052c27d865d0cc2003c4138947098a34ce40986ab0a721ab46e7814b09f61974330800f0faa039405689fd0e4639bc08e8fad1f4e34cc26e8e50928f052c409853924f603bc1f980ad070605b40634827840a204c06186ab0a721ab46e7814b09f61974330800f0c561f543928dbb0ffa0c641a583531f5a3e9c4a388269f5b236441682610d75209e0a58813106e0ec406380ad019245e468d882713a13c8e56b8af315f6094c5504827904e3e3a68dcfad191a479a413c91f20ce48e227dc5390aee15e468d850d0bd5030e10285a501850dd63808e168187030c10285391f9a0dd4262c3550dd10dd610280c3102614e47e690a105d60bb4413862b0cba0dd43078c6d0c1a024c6e7872308be3c8a1bac53921420bb41758dcf1f9a204c1ba874118da05142f48d33089a38842bd86f7019213145bf8b31170a2c1c56a84fb17893e564c48fe0898b0c2c262913b1f2a2de45748e17159d44ee594913b15813e5682d83c913a2274c48f89a905fe325418d8aba898b2bcc580927115790dd64098375106e131484648278a72373c2bb927f088e113471085e10c1a209c73387f71dad030e10285a5018506fe30788d918da079c36540c38e4a14e485082ed05d63f344098dbb0ffa373c1a980c324fe19840df80f30af6111c3648c6d105620a47ca527f8a7215dc2bc844d184617aa93ec293077149ee1728e8101d60d3470d865d23de27aa93bc08d062510e601d803d062506ee21f843902d206ea102c205236d49ae1f3886b24bf0a348014205840a490647d8ec0a4530d4476b521f8fc646926bec8131af9482e3f491f996de2dc45bb8acb0e02455a7d6c30b10893986332922897db017c02e87688bf317e44524bc59fc2262464a440f8e46103a4edc6cf018a1b2a102c2050e95151e12f8e48849f3fb48864205849e404c3f782bd236e081476084fb91de497c3b6830b17090816127921f0a8e27444d391b713b62b8c3f782bd040a2db492f84fa840b081427dc7e716d508165f687ef057a13ec5288a89107e0f2c45b895707922bec1dd88ef16ce2f145648701192a0b243d884d904092f1692b834b12e2083417283111f5a204c7308a0f0bba2f14826cf3304cd276e3f782bd236e49ac2a389d12482276a791d04d0d921b4425b828f0506390435586bb0071276e05b8aee92e30b9418748ab9fda2c122a3c417049e46dc3f782bd13b61e7c8fc924115c62bbc2c186371cee159c064846f0e4622ac3808abb1e46151c172834b1f3a32249058e610622220c10682090d560fd493b897091572b8c4f88a730f3e329c4558abb24f62a7c7f691daa4f7329c2c184170c6e) (q (ReplayFast.packedGroup 6 0xec32988b9894a081c4f387c705f63d52154c2ad05521bba348c6910d2e1ff23e3c2af05661bba346c68d0d1e1ff23c7c00b0076145c54746bb84ce1aea3c6cae50c032d2457e8dad155d176e293900a8077448401d44e198222cca230c881143d114e72d8b76836336cc22980f780be36c201dcf231026002c07b808103621f4c35786b100f6052c28085eb09c200ec22bc6c50c52099c0b886ba807703dc40981b10fa6002c35886af00f6052c2f5850d0a22137435485010a5e1384040807f0076423435d8da3122a102438c83e58de6084483141b183623b021f1c3511a0d098e3b7837a836306c417590a107c642242ed826287c700ec0d8800b01ee020403f8409042e4672131c2eb1026183446c908d037f098c1c341b181ee020401d800b037e0f840d885111f4614346e941b1807603dc8ad800b0362204c2f085eb0d8a05140a5806300f62ea4230848b08ad06fe01d80f71026456c040807f1a4a10220d8d15b102606fc850878f00f503de40980f707c61f4c0d88db70296489c4e643e380161c6401d83e301ee002c25283e511061ff42188e750dde12540e288fd222117665988e1d15a90f8e01d800b0bb20f941f189e68bb3002c38c80f70076002c2528e750bb214fc2a0911a8bb30524409800b209617ac226812a894b081c0468be50ddd03de0058719001603dc35486b10d5e36dc306852f094903de00587190076002c21886ef011a052407b443185721e7207bc00b007603dc1758813039a0e1c846860d233646da1bdc73722d620fa07bc1bf01ee14fc8f540f7837e03dc40990a11a4a0dec2f591eb089a35fc15c82b50de906fe2a082ed214103de409911b0a7e42841bd85eb089a39d201dc813001606fc38a860f0c0203dc29c803b113e40343e385d881ef06fc307860100161c5421888b901ed10c635786b10d5244aa07bc60f0c02002c38a88130f1a21fc3e382eb13c600440a48383185a1ffc1a8843101ed1f1e307860100161c5488d853f1b3a1b147ff8481040d1e36307800b0e2a204c2ec82eb13c600440a48f3307060ee402f817108a51766307860100161c54409911b0a7e3674601844d0bb217ac3c681450dde18a415484ef09ce1f1a88dc03d007e1bc26cec8130bc217940a48207089a00fa601c60f0d8a002c38a88130de21bb43c68e2304ce05246d98384837f204c00581bf1f5218040d8911b1b3a300c5d4915d233b1c644af515d803214bc6c6820b0752139c805c48520c52ea60d8800b22b647ac805848b1751300e04086c50e1e257c80986cb0d9207142758267180506c600587d30d5e1ac435481b09b3b446c0df8fa90c02002c7d488130d8a404c888870f0d961b2473a844709d604ac01f83a91b3936de00587d30d5e1ac46db871b08f9446e0df8ec1211321d4801500d85d6446201dc6af0d6200ea60cce4f183106fe0df91b69f971fac5bb41b1a016403401f8039036139d637886ed056e1e726dbc00b0d621abc3e988130a0217848af803f09ba418a6bfc79d1ba528f673a8b6c8c07204c3778215039a446c83b44a58126273401f8039096111f640985010bc2457c01f803909ba12c216ec63705b90c0e1a58db685bb11e490642078de2388c37641bf9026002c354870f037e14e47e58eab0fb20bb401d90c30de21bb451e8d7f204106fe005870f0d5206fc44186010ffe081c4af84851cde11f45ed821706a9081e005870f037e220c3ff8e6f040e0d54300870f0d520b747a9807d0f39081e0df800b0c021c3c35482070d8a404c36586c903c6117c8f542078c02002c38786a91026466c0a48603040e083c75585e10de2113403c41bf80161c3c3548813060601fc040895f1f461214848850b037e1294831850108ce11f48468d8c837f1aa40df820b22b93e8e288850d0dd91296409860d11b242342528d251f451a8e35190890d910c0e005870f0d520c0c46c82d5094a117c09590a08607204c8cd814518da0c0c364519b8bc6114c26f9264a32f14342565171808e0d4c8a45121840a3b02005d12100150bee40982faa1ab1f8c8fc4e978e02325263dcb7d17162e0c5828e9715a6484c490870118f5081e03e808103da078c10350598d561ab403c4f0d8d561ab403d4c8397da49f223ec47d08be01ea17dc2ed05f51a8e3668e2113ca0bac1c0469585161f2a301cf270fca1e9216ec8130c020b7407a90588bbb0d3c8cb43d191023c341f083470d2a10fc4b882a9237d0b7675582e51a4a1aac2ee90d485ab1b3414886c8840b204c439860319060f4480183b1211a13a45ee86a30d3a466c2dd808e8017081429c82d50cbe203c00585a522e215e4241847f2032217c43382dd1dea0fe4300803b1d56444216ec6b905b9412e03f904a85ab46dc92080c283770b541f481baa29f10cc158411f90260bb40a5800f015a0ac40b6811ea27b284452a8a8d1775404e2778768807700fc01d857ea0030d3c43f872b0ffd3ffe409807f00fa052403b85d904ce13848244fa990ea497a7cfc0eb069a49dc70d4f43880e46fa79fc7d5062d3c8e3078ec09d571ab47ff42b185620e1a74bcb7d15da2cbc56990011609358e2bc857701ca11fc2ee8fff1b9d28fe3e587c3055a0b6a307c87107a23df430780508187030c8db4a3d8a7228fc2f549f996fa2dac55b8b2f160a069419283c91289) (ReplayFast.packedGroup 6 0x335e1498d8498ff21947064c4b9cae20d2361c6c3018931264318c7e9823218490146bb87f21aec03c4c0385d6007208fc6af023d045608a85330b62436438c86030ff92a5e10786f2941b068c20d46bb85da1752307c14d1f410b4e1fe9092822b14cc40782d310be0454307865f1f56240c894460f822a0b4c43388690c1e16c4374872308d242ac54b86ba939b283c18b49c185ca17524c4c3fd10b9256e1978a9c928f14cc771490385ce2f52464c6630cca004a08ac11505a6217c299880f1192197c2cd89471ac644a2464c11505a6219c4348533101e183c2d8872308d2414435d86631e1a052c2f584dd232d1b862da925089bf262474b4427934a3a5a136c00f002600e20a6c1bd02ce05ac2ad41158a66203c370814d084e16d4401811517de42a4088826d089a40fc6ec84df0995214e3f58b26884f1b8440781150b36251a08ac60f0b621b840a682d310ce21a408a8533101e3b1423486bb20a2181c2ae807f21ee3c34213924910b91b86169886710be21a432f86630dc11b1629986c48dc344a439186ba8d8b463c2ad46bb8a6616c4762846920a2181c7dc80930959183e169860390be44a22efc5b51eed1006407840110a6062c2f581b9002e49ba169cfdd05a51776299855f231e030422a8cfa85a70b4c2da85dd0013002471a45dd9cde44a2169c533101e0b4c21f85b102421ff43b180c52191144678e8384887f14cc304883500123c742af42d3901e04541698ec3087e131e2d88c48887f0d5466b411590d6045421f880f0cc6303221fc80f10d604547b085df0ae2004c00780111e4e00fc21f8c21243d10fe0078011002610fc38c911a887f1b844814115822a10fc43582d392b604863918902822b15c44358533101e04543318f5b0a21045621f85df022a3f742b88fe310d6203c2ee84c707de0b4c42c88570092197c1568fb90b620df47ec8120898f004426345df90d649ac70644c790d6004c3598d890bbd04562ff85ad0ca23e344e08114887f15c44358533101e1f6421f801505d6131c00886630a232154288901e898f21ac2b8843f101e14cc3ec82eb1a5a00547ee8fe307de3e3442b82ad098e3654060443f901e14cc3ec886b087e02a430186631ea2215430392488c0714cc4358571087e203c3ec80a905da34b404f80171fba3f8c00781b907de194442b82ad098f240c090c533098e048491144c78abe15746a28ce4887f15c4299880f087e198c03d84c71eb6407a21fcfe3087e17762b8886b101e46341f683470cbe215c66e91b4887f180c1a785b11a410b4e1a7886b07de17741698859087e05a46eb4603901e14cc7ee85711fc621ac2ef80791fc611742d890c88bbf3a4c009896d12d61e6c53c801b1fc2215c0fc832913260eec6f7447b87da0d1c23d457190d6203c3328f64891708441a58e3d1ad506c643987fc830321cc0c040f996361f9c56c403d807e00f403c879d0de503de409803b01ee01fc33283fb029235f47ad8f8d10be03e417581b1070503e60a483fb0cca01f403f88131cc214fc2f281b10d8a338207bc03b001603dc38a88671a8e3e5c3c4907681ef002c38c803b01ee198c409800b0ae2122c00783f921260bec42f80f90f8d15c635882eb002245643ca86028a5f083c71044c387f2424a245c03b01ee198c005820508fb004c22bcf570f4908163ca8079090229aa07bc0f70076204c005847d08ae1c6410244578016204c01d847d002a15040a58501001e17ac3c984c31a52115a23ec3f9208d081600582050d6200ec008879311910f4659b91af1679081607b803b1026002c10287d30d5e1aa401f803900f611f429784b109ce024a102d11b023e12948238012823f1e4c24586ec81ef002c38c803b1f1a204c005865110d230341fc82051e4e4564009800f22361aa43f1921c8077204c005803b0bbe1abc35880f70292064c45c40f781ee183c00580f90bbd045e35487d3090e16947d9857b1006045c02440f98d52444207bc00b0bbe1ac435787d5102603dc07c83e1068e478421c814b13c503e6005871901ee002c2ef86b10d5e1f5401d881301f219744e6803f0ae242fc0a587fd229e200a07cc0f901ee002c2ef86b10d5e1f5401d88130ce619bc6df85130a2e052c7f286f313c6086c1a78c4b001a109436286ba81f3002c38c85df0076193c07b83d11102193400586b10d5e1f4c70189cd0ffe1ff407c811f007d03de005871901ed279e48f80c68f1f10244f143e597ba3e9a07bc00b007603dc1f285130f1d0f9600585df0d521ac435787d50076204c4e680810a12145c03d814b1fca278c29783e5081127364e6808d08621bca4e6c9cd20ee1bcc03c82af05f527368f282b305f601e207bc00b0076177c348868d0c9e1aa435886af0faa204c2db87fd10e62734373803f20ee052c7d382b101ee132a4e6c4b5095a00e45068fa68bbf3c8c2ef48b980fa01dc17689e28f1f121c33945df8076177c0c9800b0f1e01f403f879d05d627322efc00b0e3200ec409800b151e279c25287c711721f5c2ef48b98016204c806800b00762a3c45c4ba9965e0f24582427b95da09ec5974a8f8a26145c37649cd8e32180a3c7c00b0e3227343c7803b001639d4547807d0cde1f1c25282fb21852a3e00588130f1e00ec4f381490326120409589e3a09a0e224e6c00b0f1e))) (q (ReplayFast.packedGroup 6 0x203c42f8c0d10b23464136853f0a8201dc5ed873d0c1a3a94049906284db07b440784e310be216410783ff0ae2015c0058d29181a03dc15a8400841f1b9c02b84e3001607b4407885f181a346407b82b5001e01d4008826d042a1c6410786f10fa6407a373c05709c6002c0f68d29101e217c60688590dce2fa4371818b0ffa12542e9825111b2466a39ec831106a335c8a6473b9a22426a041cb3316162bd46ad80831ecd1c7648491468d771aa438686ec8d3f11642a44665a47a2df2331d1cb2281197e59b8b1f15ba3aec5534629981a18a442c4651967a00ac5e9862987fe1e92307c15b2061181e1638ee68c030e341df825b1d5238122eecddb0f61175e10890e28bab00dc019856b14910ad602b84e300161e540f6880f208e0ad47708d29222111263549042857b2c4457d83bd1649083e26e90e083db015c331866503da1e94464800f002200fc107800b042a1fa48d242158e1e1aa4103420f83da199433180570f4a1f7c69c41ed80ae203c0f6820f001621ac7b0420f83da197c02b820f042a0af42249104842b08540f6444990ca0fbc1d684491b25085602b8d3f1719083e02b81ed1ec64412102cddd164d07b627185d300ae002c3ca86650cc6203c38786a91842129437790930432083c10a885f1c4207b424c84950fb208142338c59014a02a404f83552366048c0b586288ba7015c8db452f90a62b6a286cd3315f9138e02b914500ae45d224ec71d152d11369228b62889323642eb8bd8884f084483c41b9837217aa1bcc5b31e410d66157838084270ff410982e7062d04565398efd14e1015e02b81151822440a1abcb7116c62abc565916714162c9a19cc37915c90c565c98b9515d50bee393909c85df0ff486642a7867240e454f426194de138a02bc0570ca204547768c4921e50836293850d0d3e04642574057822a015c234919500ae041e23490f880af015c08a880f020e0832128c7110d520b520dcc50d089a06e2125c6b903162172106c533242235120b7c3f92409041e304910280af0454128805716d21aec08386091ba9041e08a84690cc614cc4078bcf231e041c00b84cb062a3752083c80f0a6611a45e7918f097204545cb85b3156a02bc2c08b190cbe2d3c5c08d390cc635fc2ee83591e3a132c8b98a6f106e00642268b2d109e212c3a08d130eca1f645bd8b0304961db46e3820d132e109c568405b834a0c940834057822a094469c83f90d7611a4299880f00ae41d430385d70c02175413082ed209211241ab90c880af04541288aeb1a720fe45b48b810d7611a4299880f172e2f3c17d85810b6602bc7568255055e2ad42f484b900ae0bb404d852f05622dec1c5876d2206045432f8b4f0c5645cc5968331034a0c5c5818107119e23444cb893f12fa016c39e4057901e14cc5cb85b308d22f3c75685e90972045455a8d3907f20bec157826504aa02bc2c08aeb0cbe2d3c5b48b8102de35fc4c08f1d19f61134633805716062dec18f876d093a0a9c177449d901e45cc41b8b2d0e82069439d90e5020d09461288609022a440a224c5d320ea11a41fc905908920b5424e8c348c030fdc4e0435788d214cc2d9855d0176174c332865f022a0fe482c844920a230d439384a106ae183a297c6a91fcd094608a825122050d662998469179e2e5c2d98ead0bd205bc6bf85dd00ba2fb426580530d9e006439381e8854f11a417d82a704ca09845e78533172e16cc756816f1afe3c7403c8167218210dc6bd872706b50bbe08a888708d2203c1fc82fb0566215a128c80f0a661aec2348bcf172e16cc75685e90cbe2e643328663022a45cc537884f109609441ac83150996005c00c86ab0fb20bbc297911f1192092c10686ff0eda07bc1998c7d0fe514be3f08ae6862b1d7c63f424b8a6611a45e78b970b663ab42f487d5013e46b46bf8cdd00ba132c00c82ef04d60c5415d835d0496090436643598e2223f477081c50a5d094635d8a6f109e11a45e78533172e16cc75686650cc6203c75582511192003c60189e284a3447c40786bb14de213c23482fb054e0abc12a865f0a662f3c5cb85b31d5a17a4332884b1d5614bc300917309ba12e40578b99022a14446ca82ed01360c5c5ca83591b3a26d44dd89bd04a2265c4c788d5009212c437b8d631a8e1cfa6cecb951b3a1fca128c469179e02bc2998b970b662e641284d958a661aec32f8b99172e16cc4078469179e3ab42f484b90cca29bc4258eab0a5e213c17d82550a220a9c1579173015e045478e883718ce1d041ac8d951b3b1f845ce4d95972a1fcc4da89bb137a265c4c788d504a2358c39e8d47a0361db46a34d6395622a848918a9c84a326f446a8b950e4e09440208d630fc22b7c54f80d5021114463f08ae285f70bec288452f8e221aa4770852f212136160cd8dda8d7704548c944498bae41d440784490d7514462998559179e16cc756851089c71824418883509c60a4c3b34601889a372a1bccafd06f2180263fc80f18fe354441b4d139d5e344a6bfc05f08ca05ba6becb710eda2dba0b7c5330ab205bc5e74d6395f62a848308af29a8f2bfc90d8b2889c714cc23284e320ba17a26a2c5330bca3ab45e741e58d5a07943654d2d98da018c41b828f0d9533ee331880f028a05b42f482b11192132a672c2eb002209948ac838099c320c441a8d5f1e11) (q (ReplayFast.packedGroup 6 0x28262ba8191040d10de85b84368d4b012425b416b9e6e01fc6f0869d0d4a023e0b5808e93cf0d2c6dd477d897a1df439b49c7910216dc17b49c1950a015c54d49b58c6e18b4583805715f1253670889d48d871b0c8fb493780ba189248dc0ed155d24165c5863116bd236646c8ab691db2c9457d8aad18822c4246ccb2f11b22c1246dd2170b2523665c59135242e124a3ddc7bb0969233e299916322c201dc8af8e9c8f1717bc67145539cda154c8c846bb8aa60bf210ac6bb0f160852443c87d0b421ff23f8cf33200a0e0a331c80d0c26312a2fdc4930792279c4e840c19026282204dcb8b16d62adc5828aed165e2c6c0528ebc80b3166c263885f10e61cbc40185e70696026c02c40a592760b3c49f891f1b8638ac647405980b211a439784c71f12185c41489c680b3166c39785e7098e14c402c8f890aba432440f8015002e027c63140598e5e179c2cd88030696131c42f887310ea221c22e846500b230145f7846f090618ac0608671080a063408080a51e762bba080c80d211a1fc41c140c18b3614c471f8898814b17ec4e889d7194e228c06085530cc602945728d0d15d1030658b8b1311b62c52052c8d90bf6275c45185530cc6233c5938d0d165501662cd872f10060d2c2f380591db21824080819120bd0166064872f0bce166c401834b0632131c439887510be221c49b80590c3a34ec7f48f1d014a20342ec830b120a35948c8883e814b187491a405988ca24dc854846f08ba018c0528c230192217c43988750b3614c46e780c10ab620b440f81bf0bb20c2c476891f13a2016468d40a58a6200547f480a5103e318a02ccd6500b123b648d8c8f15fe2bf457986f911d924de064885f10e621d42cd85310c56064482f80f30ce2156c040882d103e102468e85d90bf624164e889d7123e228c4828c8f15ae2a845798ebd15e117665c28b3116da2bbc5838b1d1cda409463785d8920b2b8c592890515f5246e8f48b2b15d2031c58049058792031a479c0c51c6906fe17581be91db23b44e8891f194e1b5c8f38ae7018e2bfa476c83d19de016246ccab915622abc5598aa30aa63432467cebd0fd62d8a464ce071d75226676c860910163aca443c72b10e238a2076c0d50b16009a04dcf5d0c5e340404d80ed1db219c46f08517047e35d23a7c74f1f91213e2d681b090870844605480f8eaa3c122eccb31071a3aec2ec922515711fc61768c028fd311a42d88ec50ac21f4c05786cd0f4b075c179427587321cbc198841f04ea0b1c1798b8501722d0c2d887fd10e23cd23b2c87f196906862fa81a08bef17dc5af8b6b0bde2d02373c80d0dcd1cf640688730dcf20cc41883af048d1a5e6d6858b1236016a336c71b0ffd194e23285608c9b1c6c24546358322155a1f8c3f10949174e240845f096115c60318c6d1ad915965a08b5116be17bc44c45578cda015c33944e389de1882260cb81176e2dea0afc05702bd08e611c86f087232d6c5b3802716990cb63548cf2864320c427486a685c3142c28b86a48523098c36482ad09461f0a131ccbf0d91098619181f917c232da101c20311da23cc446806f0c6a11c42b34195909621340ca422d9f6a2ec40b68c6c83ab21dc7b940719016155a02cc6090c262c3c3188b108007000c8c980711606451402b8b89170218ac08189d1082e2e1c83e81d50b0216642d98059169d0756304880b00ae38d476c8da51d6241ac0b08c6c80e3447c8ba91030a66464c31580710fc22b5c0ea81030fe22e744e8841721b216642d98adf19322a7a0eacad70c56075470a89d117fe22c42c085b31f8a1fca0eac5330c562b5c08189d117fe075409787f283ab0c841968a9f0b664362097c58121b101c602b87bc80b3326455a40038c56015c038815f000604bc5c48b03170e2e045bd8d1b13a2105c6538fe115a20754326864f1dda2d3c59f8059156a16e40238f370d2e496417041d580ae22145379144825f000c0978b8300ae1f7c59e8eed110a29ba097c00300ae01c40978b8b160a2cbc5be822d07920c9c37f89d1027e104448f846f0b0244148338533019215942bd8b50825f04bc37f81d51dda442a0eac057110a29bc885412f8c5604bc32687df03aa0c2c68d89d113a6247c65389a91dfe3bb45008b1f15ea2cec59983c9064e49d43c290a283ab015c7768b42825f015c4428a6f22e9000e038862b00ae17045c890f9143a298454a8b8916062e042538b2d16e62dec3b687431a3604fc4218c3b04c6273c4e981ff058e13f42228909132e26a45f587a909a213044a6890500060154798812f0722359a038c071220506a60ad87b109ee06a2038c0710d5245dc40580570a6629bc30488850d26431c6d2846b1d621b0c0a28d2c80e343f403890f300ae36940ea869311090756304880b19c101c603890f30bfe204c29981d5189620d471a8bf1211a16bc5ee8eb283ab194c32785ff102614cc02b90c70d2638fc7588f071f4e1174232812b211a1e5c41b828705220e040ea918280e343cc02b88851026098202bc05709c6002c03888690ba616dc6044401802644b215ac3f710b106a616481f503521072136c79510a9083e3c8922080e3015c0388ec083db14e45d5407180ae138c00581ed101e217c42c8c0d041e062c136870f0d52399c49b919b00e22012136c20f0dce015c271800b03da) (ReplayFast.packedGroup 6 0x34da03bc07700f601e40094a7997122ad45ae8b0316322d3c3208d811b8129d63208b5e94a721ac6164a4fa12e2d424fcc809225127263f38b829387199c3348487093a004a4dcc76b1b5d023e047869c9363071410d49818b5e1c124bbc02d184a27ca4b6cb3100ae2c8a213c3fd07fe109c009496b8cd2199c0094967a0ea48624aac033006a0c0451c49518c2620d2152c83d054a2102494c5890d09243e39292628dcf1c9c0294619901a1b9c6368619076220d2403c881100d243641886c9116b13ac40248a18b4206c23aec3ff00251c763f58b568d871db459e4643a1ee215c28b88588c0b13b42ac44398b162292203cb35167a2bd46ad877108ad0d962d88e34842b182401d41a9838e363a091c59b090e1c6468080759bc20df201fc743167100f63b68e96807301840f4402f8e261aa4378401d98da1d841d88cda8037202444a401386ca003e0078a74802307e460b400f807e2a2c00788732315003e2038977042a2a0401f8a8b0022003c009801d00363bd403a80391d2600bc4dc84390ede00f467789510c0a362c18b403d93720d34197801b0592275c4518ecd12a2181418b83bb17ea26c44068e7d21dd00be10a8a8100723a4c1978011001e004c00e801b0592048c4e4840712ee00fc545803d125200bc1e4876f0e3a25b42dd87fd0dee190c5438641005a334c22b89d113a6275c06d84171352228c0d485668c87003c0088013003a00fc545840712ee006c3b7871d12da16ec3fe90ef0d86435a01cc64314f2101c4bb803f151600440078013003a006c01c8ef50ede1c744b683530bbe16ec8a4471d880e25dc10a8a810792048c4e488a11b59190e2038215069610e2203c03f151621a453a87eb080d066609a81990782190c069871d1169101e63a91a4842b085401f8a8b1102101c3fe445793e6190469144078022003c0098723121908560088013001e16c422b403f8022003c0098a7521ae29d433b801d0022004c007803f00721c8c1be85b121dd048e009800f0022048c22b401d80260044007801d02461d7200ec0130022003c00e8729007200fc2d884b308d2243200ec01d14f227240088013001e00fc01c88ff080e2a04545803d138608542de896d044225dc02b8a870bde11f210ac0110026003c4e1803f007223fc5458729080e2a0400e8a79007a3be425a82150a36002c6a68a8712ee17bc7fe8fc08ebb1ca40088013001e00fc01c88ff1dea01d45fb85a5001615f46a6867088fb18b4452440794ea1d74200c5b10ec900765c780110026003c01f803911fe11f47ee840112da2a0454581a5001e0044009847d0246272477a807514ea00f44bb890f0c6e1f9c4d8801d062e0eec2038c5f1efa43c44ea41238b36048a487ca7510e2462a3aec01100261d7247fc5b711fd10061a69115087100f60078011002616041b2847d007a100401f803914ea1ca4259846921ad10e60098011001e10e41728f42824714c46e7403d8f3e11f41b285810022004c007803f0072243c01e87f709660df40d8846921d900f61b2847d0026004400781212256243c1b2847d0b020044009800f007e00e477a8955101200f438b8fb50f7639f484689f502460eda01ec9550b020d9423e8ca312d6004c008800f0242259c2638e931dea00fc60289c9007a2a2c2ab858b1a5225b43b58df506c62a0453c8a750592078413049558b0211f41b28009194625ac48784c71d26004c008800f0242259c3fe8ef5007e30144e489770cea1dc44aa8a8b0b1625b46fa83631f8e2a024aac6131d2246142ac85610f9e046c73e490f80260044007836508fa288c486cfa512cd11f6008800f08f923fe3948f38824702fc0da81228f773ed4309829317611c5e2948a528e0b184c2ad403d8b020044009800f007e00e437b803d12d61c146e486fb0dfe23fa382c03d12d61bdc2c080110026003c01f80391dea1c1400d86f90e0246944aa837d096612d423489c322e225b42c389c90d2247c2382c6f70b020044009800f007e00e477a87051df230142c080110026003c01f80390dee1c1477c803d12d6259c37e8955096a14b454589c91626162c4b647058b020044009800f007e1bdc01c84b50a5a2a2c259803d1dea11a46a6800b138619c42c1857d139100f637b85810022004c007803f007201d4379870513021ff43dd86f70026003c008803f0ffa00e401e886906f91c16007807500223bd4009803f0b021bdc48689c900721c5c2c284b30036270c3828469234924366ef86f091ff10048d284b3096a11a429689c30b1e2a2a38bc0110026003c01f8039149e14b438b84b491b31d5463945478c821dc467a883c86cb3fe46e4427b8b562f8a0d6c365016d026e7cc912916d623642988b2f156e0694582832517160f2454c8a2115da026c0d6835f11061e7c38f880306aa08945c68b7d172a247c13d80c703fa07fc0648bef0c563ad44fc8c8d188a0e641cd89d7132e228c20e82cd121a243c47f854717712e565be8d0316092e3638a8b0520022cbc5768b8d0b3635345c5862f1a02032431585fa971b2c148008b2f06322adc5a88b8d0b0216b43fc8b6b11b2015c5af862d01da450c4b48b1b124a36ac1dd8bc2971b1c546a682a311b221f45b54b138b6a189a46cc6770b3f23645a843858b3e31721bfc3850fa20dfa54bc8831cbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x269c4d78ca71146332484d846f077621648db86670b4a1c8c1be4a03967a00f4717803e82f3202442f851f080e280c5858a270776002c59a8b37166618b459d80d11586101c59e87010d86280453f91b715ba093c1c686011c0a345c49f893d082e329c48485691dd20dac0bc809719cd289e404885f104f209c42c4a0387ee0ad4413cbf510ad1cf628b85568a3f21a42db85dc896b03445618407167a2c7c1648b3b0e021b0c0058b35168612d44d389d1007a33640818cef0e822d04318851e896b101c59e8b1f1686034456182c916761c040058b351402291465390eb096a17742c085b7166e18c40818c3b13aa275c3a4897f11461cf41b18aa68e7b18c40d288270342403c84d45dd9faa1ff228fcb370e7a2c2a25ac0d11586101c59e8b1f05922d0c59d8701194e3b04664846f0a3e101c8db8b3b01a22b0c59e87010d86002c59a8bd90dd21c8c08190ab13a612d44d492088a3f2cec0688ac3080e2cf43808ca721d6105c58f8b4305921b0c0058b35140229142c085b7166e18c40818c3b0b7a16944e989d50e922a9c59989a912fe068432585dc880f101c28f490f95862bd48b691d68a3f147c8db871f0ff9194632088468a3f16043cf80d100162cd459d85b70b7a16943948b3700922ccc3168441185a46dc76087550a3e2d0c4048c73223a194463c905502e21aac3108dcb0a56289a28fcb37154e2c7c0d28ec1236e1d5441d882724b6146c5858a3f101a3dfa220caa708822b0a068d1b701a231344f385b70a3e1df643a8ec08a3f2c7c59d851f0d862cf406889e70b0231341a5800b166a2cdc760885f17b22d0c08189d513ae25fc451877d18a607bc4fe8b3308ae197c0648c8916151df656e8a01148a483c7f68aa68a3f0344626840790e23b02068c0d120023b0406888711b2232f43aa8af50e4a002c59a8b1f080e16dc296823d0f9609240b54407954e2ccc4388b37221a18b4856914316862c2c1838c7281a348947608add167a101c58f890f0a3e2cdc57a831b16761b0c0058b35140229fc5228aa7221a06945cc885f17b245f432f905b0bf60f2458589cf13ae03444a2880d0c3e265c451838b07363dec20e88371e361d043be490f8e4a280a28fcec1080e2c7c56e8af500162cd428f8353081e22b4171885f17b203242fd8b428a3f3b042038b3715ea2b7458f831b167a002c59a8b3b140229fc5228aa7034a22945998b9910be2f648be8cb10bf60f2441381ff01a2251428e851f17b5229631690ad114a450c5a185ed161620245ca44079676002c1a788751e06243c627840f221a2d0c2038b32980718c44134bdb87320e6c5dd4b61a42e20fa5a9c3c9182e334c3b58ed11665138643487fc888345b457a832908772bd45538b3309c226dc07640918876110415580908cbf2b7458f83c319de275c4518ecd0cbe495c56145e78e36179a55cc65b0025298e1b585cf125b238c4964a2585da01da372c019002a444c37286ca9357005464289ab1ea51a5e38888fd04a21aa443a8d8911f61f640908e5f19d607a2340c873106114f62d285790a7714f429d80768ad7159c2b5862d14c517661a88a2287b30d4461c42758e5e45e45a185b110062bbc8bc8b43214e2c1c39785b10ffa21d4598831b10e22e1402c8b5314062db41a98ab901aa176413a8e351db2119422e80af1d5a1a5c1dd810084eb2db40d28b5301aa162c18d8a69144a2d846f180ed114a25844b484170bea0f6449288a312fa3c944f7827521650b8e2de80470e5e45246a580170d0201fc171837c975f2ebc8584bd990e6217c59b863116852e5642f908a8c3f03dc2f6861f101a2e54183887110be20b45ec8add15c62b8456d8aef0c622f6c4bd897912160b3c2e58493025a2b5c1728383077640ac4224bdba44a32e454f4bd98fda285c4568b3701ee2cd430f830710be2d0c4388b3d172a2c7c50b85ed17b62a9c1988b37034a18c45008a7f148a37342d2851f0a3a2ef457a83c91f8217ec4eb80d1114636d45ec841c97b703dc59a8b1f12f20b3c7e08d7315e9285e07b861f060e20b442f8b95101a17b46f19225221a45f45ed87ed163e2cdc59a8b33154e22940d28a1715e92f6e8868add153e2b8c5708adb15be08840d28ad7142f1a14172897b12f2242c1678a1688130e1c1c0818b0811226e3b88dd08a9302e40d2889b0a910c1e1838bdb1f3a3e3a5e9c8e1004d0c1e6c88b9917b62f4c5ca85ed221a38b4183903697eb145c35c8556860f0c1c5f1c7ed114a2b6a5f0cc3317ba0fec1fc801297bb30cc5ee4bdb97a62e545ed8b1e97bb2164849866900252f6e59b85ed1b223e745cc8aa7221a2bd44528b3297b30e6c78d4bd381ee2f4c59b8b350c5a2e645994bd381ee2e6471687ed1bd12e663978c50972b080471680f70c3e21d448a84ef075a42d41f3834f172a313c6f14b9584022e5407b861f10ea245427783ad216a0eec1f383e117322744420917c9733164420b87ed245e3264816904e972b080481b80f70c3e2e3e43a8d90817b02f403b4b8d8bfe0302589c4630d992a2e29b853500ee1f4c543c46905f52a0622e84ac941315ec50485768f3b184485d46f58e86459a121c6a90e222a3c1034025804a284211cc243047101e686186f500f202322a0cb89169e115c5ae453f8dde257c3ce407b8a8214fc03b40798326) (ReplayFast.packedGroup 6 0x1e7c43a887310be2b6c5718aef034a088431b8ad7048e002c73f8ae10f1620f2120cec1033e1fb41208abb0e4a09945718d9110be2bbc127826284cb21cc9304263833e1fb456f800b15c205ac3cf8e7f06a63b0433b858308ae03245c782e2849f067c3f68241157609261a98d06848f1aa4392848b173e0b94237847912b109060cf87ed04823fb456b4241833e1fb456f8ec1033e1fb439185bd08422bbc12086a907c6341c0d88adb06322b8c2c185930c6e2744658841703de33e2120c22502d6067c3f68ae70e02067c3f6800b15c22b9c17a816b0f3e39fc3208d0923b508f603a837d0aee15f403f9064847316943918cbb090e3a84285837c82d7067c3f68ae9236e3b040cf87df0fda2bac0b588711cdd05ae0cf87df0fda2bac477871f10e21d5465e82390482253c56b824f08ce091c11e852d02d609243e54247833e1fb454f8adf0b0e1f7c5758ae3048e37a44048c2922f233b456d424f90e232f438f87551a861b240f387cd0ffa400441888330b6e285c0b883b684831d540cf87df0fda2bac4388a9f047232f438f804902d609046a186c90f9a1ab471c416b8e3e21c4781852d0b6e05aa120c467033e1fb43ef8aeb10e232f456f858711de1c7c3aa8ae31bd2091c3e682410d95091e4188e0b1065090638f875510e21ff425187cb0ffe0c6455d823915ce32f456f86c10512415451f8809101a30b45778ad915ae0f4c64c89b7178108e638f86a91c8a0cb415184a3092a098c3e186f104720a2437281e8840f1ab40f4419fa2ea00a20bcc74904b21ce2095c88b11660f5445b893504b60e9c1b440d18c562522055c2c904c102863b587930dd61ce439b8f7b040e096c12c84bd02ea2eea01fc833106a1d8412340299d822cfc068803f167a1c5443880290142400461691b70d521d5436486cb052226c424a86f08143034401f8b3d167e30f401488710e2a46dc354875504c60a44365828904820b6a041c659157100fe01f8b43167e0344760885f1cbe00fc5a18ec110122cfc42f80d1236e1aa4050805702f2020c30c812b033e02ac15a8a8f105e155a0cfcceb1d5504ae76091b7007e2d0c59f885f0106186459b8b3301421ff42c08057166a05e458f9133189a2a9c4528af481072ccc59f80d1014200fc5a18ec110be1ffc18c8add0ffa16048db8057166a05e458f8a0114fe2914585838d02562b0c8998c4d154e2bd40418f67233e066406a914308de13fc48e8923123e30844cb88d5127e1dac0cf84191ef63c6a095c179163e2b741c68b33007e2d0c59f8ec110be02843fe8581101203448db86a900ae2cd43cf8a01148a089416486010256252c1698aa70c5206643158a8f0026196c1ff8191166e0f446b081a5127a250c710890b12fe119c75b8689100a376c3a0825903ba22fa095cb3f01a202ae3ff8e5306a902860688719167d00fe0bc8b1f01a22cfc3b783f113a626a4050870f0e362ce401f8d69158502868db8b3f01a202840bc8b1f0ede1aa405585e71816210c0f78c1915e902ae59f8ec101a202841f889d71146274448f8179163e1dbc56180ab15ea0f2419190671ef2305a055cc6115861aa44508b37163e20ec3cf8aa7235e426c1c583bb07862c2c4068fcd05ca0e0429d82651355028676083f113ae228c4e8891f02f22c7c59f91b715ba028443981b10c3216ec5858f671d9a313456140a181a246dc3548add16663b041f889d71146274420b891f02f22c7c59f876f10761e7c59b86370cbe2c2c07b840715860b2419780ab08de12042b3856f02561604127910d0192428457a8ceb0a860f2471080a1083a126449940ab95ba05e458f83f113a2247c20b91b7080e2b0c1978b3f0ede034432f8b0b01ee2cd4760880d166e1aa44eb88a310761e7c6108e750de2142c80581ef08be119c5a9812b211a2bd48508fed0a862a9c0558f3d2135101e5998b370c6e2cfc0689225154e443452b856715ea11bc5cf43f182f22c7c59f876f01a233bc0818b0b01ee2cd4320863116662cdc76088a10e1e46da0bccb3f01a205e45a1876f07e22ccc8db870f080e360c59b8881185a3b0447d8619166a384c3284407967e03441f189d1082e2cfc06891b70e1e0fc4599817916863b0443a88fb181230b459a858115ea356c4f943f19d822cfc06888751cbd05e659f80d110d646dc354870f1d8220240bc8bdd18660fc20bcc057166a2cfc43580d11ebe1c6450f8e530bba294c3ff8b37063246dc760843b0d5220240f786f1092a23f471081c90d2d034659f800b16762cd4068840702f212d459b86c3168617742d285bd0882294c1f68723144e44422eec86b0bb91b0e25a8b37167603445618407167a1c040058b350c62314c8b683470d8627f48db46c39676101c36180d115862cf425a8b370e02002c59a86310206274c4d482c518a645b4599877d0c62040c4e88ca70f0a49d44e789971ef627544bf8417140229fc5228c2f06c6160455384570342192c0678c868a3f0cd40858109033647d225acf03236d05e659f8407167a03445618b3b163e05e457a916d1fc20c8c4c98ca7124a269c48782fd1a922d0c1dd8b0b096a21a48db86191d8112d659e8b1f05922cec38086c319b22d0442f8a03144d05e67608b3f080e2c7c25a851f166e2cec0688ac3167a1c0442f880902f239ac55380491406)) (q (ReplayFast.packedGroup 6 0x5265c2859b169a10b475580770d563494580811181aa17ea087c6091016005417640fb8b6210fc405821510e61824844835f0a660c1402b85591db23ac40a2814b02923ab40de83e50a0203ec08781111a961fac8fc4111869a200c2548128821f015c1af880b042a21cc21f86090a661564758814b02923b647569089028a06f41f2850101f60c14088810f04c6089416487eb16de47e43808ccb1006441c06287411875098e76c8609101614cc2ac8eb11d5a04441af821510e610fc0a58149211205140de83e501f6200c397826281f71dbc572803b1576016407d45019016182429985591d620854439814b00ae403422e88ce887f202c304853300ae2bbc2d885591d6205141f28fca81f7352c5de80fa87cb11ac636908e85db14cc02b814b05da14047a8866f0ce641044f1421580ae085407b8009106a16d484683e5087d16861a9866c84db2164606826d07f6004a2a1c68919aa326227fc85f098d099e1c382b104cd138e1f886170ec23dfa051c2e507ee0ad442b85170d721e6c83682b3198a0e241d880a3029d12d638f8d4c89471b4c56d8abb15de39fc1e4801085c32b6c5748d6f15c9023e170850b011d12663eb87d30c99125623c8aa512b62a7a23cc479066a0cc4560447995b60cec55d445f8fda2d02220ce4f24a62b6a21dc0590039101e3188c8c87e3203484543d19732217c13a43cf897a421a1e5c5ad1cfa2002182c72906090e9e468810a86c30c44187836119b90df607a82b706c3005410e433998a62d2a196ca050c2634bc38242218aa62c345a38aa915be2c8457b88c90925083e55d8adf15ae2b641108a9e80573d3c015820f0eb902b60568076860b21c4171c7fd05a716c400e42919fba0072146c3390fd62b7c56d8c41153d00ae50d808300550a2642b819319ed099655d82638fd62b2a12fc7eb15f9095e45a883083bf169438c84871756145c50440f18b4a397c38c84871106212c401857d01e2333c074835483b720444358fde80771c1c3a18c95134a265c5f582551f3612e43ee89af1146268c16787eb10761ad45758ad91ade0eec1e48ad703b62b8401d881304ae14cc692844b2252040c7528c4283b71fac6b783cb079a28d453987070e8632544d387dd15d626944cb8beb1f36261c35a84bd174a24040ed923f0fc61adc3188aed003a116422686130c823e2456f41db83be076c12f425795ae0b94164883b0076204c8fb8381089a0e2c6c18a0b15be2a7c51b8e1a848f0f3489e41bb80fa06ea120c8651012234c648873d10ad06de0db85b90d4d08e6309912683db0efc1e0838f2179067e16481a50eda00f493489a5135e265c451873906c2426a00ec19f0fda1f7c00e8aea830320247c8416b8d0a3614341413ba1a2099a095c83509c620ca00ec01d236d03fe1b583691d0a04ec46e88df1122095c44b40a1929a3b2a00ec0a11d82217c717801c81430074760819f0fda03fc0508a9f1c662b6c0cf87ed15de04ac00e80ff01422a7c2d49251157624947f68ed715ae0c641e49067182e2f0406481ef17ee2b9a095c19f0fda40a40b540ff833e1fb40b5879f2056067c3f68aef01fe2b8c4eb8ec1107a18c4570803b11f624ba07fc9d713260074760816b0f3e067c3f688730c3222842d08ad90dee1c3c392880115ce39fc8ed8cef068e2b6a050c0ff033e1fb4577801d014218ac6d48ae30c622b840f6800a81ff0074760819f0fda164407f40a19146067c3f6801d1d8205ac3cf80a115c2002c354870f11422b8c1318abb13fa08e411f8c0a8143067c3f6801d1d8202842f780ff81fe2b8a050c8e5124a03f40cf87ed15de0074760816b0f3e028420688751b122aec024902b0206273c4ea890b132e25fc2e485cb097a04b40958ad920061864146893915c60eec56b868306522f0428d8cbb15cd04ae0b58f7b033e1fb44f88a73146a1f940bc8135026604aa050c01d1d82028407fc723114102860cf87ed15b62bbc0b5879f15c606943428979059e40ac41e401d833e1fb46d48ae3049e2b7c1208a9f0b0e3b0439180ff00ae217c57087ff0bde00744c1896901da3a9c64e8ada803b228c49280ff033e1fb46d48ae3049e1c8c760885f0ffe0c6402b8ae10bde060455d8adf04822a7c2c389f114e628d400e8961082e242c4be85c90b961a1425f84bd034a2b6c9358ea715b203545e18301079e04dc0f8888c803b067c3f68da915c603fc02b8ae10bde093c3918ec110be1ff43ff880903022aec56f8241153e161c4f88a73146a05ac3cf80ed0ad2159c56b80c908de294c56d82c9034a426c505868507760e2c4bd8a272126215c6b088351066265c35486f1060a388427586210e8200740aa80a115b103fe0cf87ed1b522b8c1278723048206040248abb15be2a7c2c38ec102d62bbc6c1824713a227544eb895d082e25fc451856708de098c57085ef20121a1428d80ff0d3e12c2131caef007623ec56c8adb05920f0c775424f95be37a431b805715dd088606a8329193226dc7004181833e1fb456f8241153e161c760816b0f3e08846268ad7049e186456c826315de40ac1e98fc30c5619040c08ae084c7093c3928f6a849f067c3f68adf04822a7c1108c4d15ae03542c3816b15c6091c577805715c237a46c485ef17c5091e8a88d828443067c3f68adf04822a7c2c38ec102d6) (q (ReplayFast.packedGroup 6 0x280623f8a8093e703148fb49e18a36208a155c2ab0025086610c8f3f1d5d26e6330865d0025256e655889287d70fa41f580128313256c0c4801492b746f40c4801691bf1a0c34284d91825201e71e830e8b47168c5d046478c8e0f3442047bf8e32333465142a3868e201a11ec5a51cbe121c440823d00920d3c11140f9803a16c44dc895b01f2237c0249023054611a41eb87bf1e8d27262d68bfa91bf03e4811870f15b22724588884f11bd27264ad89b9009203e4811867712cd26e607c9023136b1aa438785b1151641424d8c8730795259e38785b108d212cc25b8485040d232e2d688ca92b72b644ad88de92bb075c460495b81f2408c32cc9330b6a19620c7c18f01e9253e7258316929b16d47eb494b90be24ca49ac875126716c4651492f838a07a22ecc7190a72077a07cc01d2046176474580f8843f1c8c02940f9843e24bc43980f8921f1c7c5fc421f96122c442ec890f20463fb42d8812108d21c8c5518049096e12cc0d2851b0a0e081c7ee87bf163a087c02987d30d5a3ee476287cb0bda24763158822840f11a4865809300a61b4403082068bb32c544878abf123a2c5c3808af120462b644998b1d0ee20dd458485d9009216c409084690e4621d425b8a3b1636146c3a28cd08bb31764811493395b224bc42f88de923b247456c492f8242408a487cad9121e2c3402c88de921f429c4878ad906a62a8c1a78b09162a2bc48118725123a2c5c4978b110b5a138458e85530ee22d82497c8db163a015c587862d087217cc58d892790be048248ec30511bd243e51190229203406485448fb90d220241e543d98b7a0f62477c5b51005237e3f38b1a91bb2024431883111a7184c00e48cf8a8a0072015c809005523261e68d568e9f1c1c1648c0f02b6183c45b874f1a4d22fe35786b1234121be2cc9050836f21bc0db48b98b66414245ac8b5171220246ea48b5803a20ec37b87cf0f9a22e45a788b5237219042d58b5d20a2459245cc6f717021f3c3e6859920a22e444f08d01151e39d245acb810ede20ec37b87cf0f9a040c4e7919520a2014c2c085b3156a1d044cb8563116628745308b81152a37544058c6d16ba15040aa80d302f21ce469a873691672c644069102914b217c4048856913b053c3ec48998db6321a052c2f50149088641d82208147015c051428d86be0a3244bc14121b9054e32681528a87162c2a145498b221522446c305144d21c629989668d770bd435d424b831a092a421c5331131016e2c5805a828f051c45c480580f6457a326c5330c99075630981d4845b184c11640c380ae030a3e5c53b1f5514de29a8e8285d3249c0a0414f8a6a0ba20a0c2e7029d01de0a08076828f051c03b40ef81de01da05dc0bb00ed052e0a58076815302a403b409f813e01da174c53700ed027604e8076829f0ba403b40a7814e01da04ac09500ed005e00b814e802b00540a740f3802a03ca07ac01501e91e9619d8f74811f218c0478f928f372acc5528a9d1c0a2a8a3ccc5ef1ae11e2e31588548efb02fc30a84690ac11c162078ab28dd72ea45c5443f887e2b5a361cb4b0e022b1235bcb6b165e069455b469f90d630ba339d16f103511f62c5847c8287050c03b466f85d628922d4c8370da20e2c3d2442d8ac619dc31685a9085919b630e8c6c8cbf1d7c235861b09e1193605f860b0ab516a602b8b5a881f03c41a88ae90b52103c0a445a981e216a457440f1973603c216eca23003903c65748b830c9a21cc5b3885f170a03c40388b5b0c620b745a688ad159e2cac197865f1fda052232fcb8516f22c048f490710cb732ac5e041278a6203ac1a682e51742049c2508df285bb2e0c574856302922cac2de80f116f21c8c9288fed084206c45678b0123d22e1421681f923ba2102078c0f1169a193416e858117362e0c4398b670b062cf457487eb16e219661eb8469105231b4328c0bf0ac10b76574864d05ba16a643a89c885bb1fac5b8801d0e1e2cac2d48b8501e216d462c834d16020b745b381b113910b7662c8319169a0b740f78e95192d0b76354870f19fe1bc43b5846f05b904a61a68d06824f0c440948127245a02fc0de464d9cde493a2d4c5a91ca5179e2da88008b53217c8ea40f181e203922bac81117c1039638c8bd703be039485c40f180f216a42f38d0706320d443e98b010aea1c6472f88c709c2217c07845758fa62e148348719090e26e44634079869a03ac03c87d7113a14ea03cc34d0b5238945d0848f0aea064c03c87d51f3d15d63cc857480f316a45d0848f1c4a064c7cf8be505ce0ba403c4575a18615d46b0462983261292310c487022e321429d81de82231cbc627867706a60d3c1a58ab316562c0408886191da904465c28677085a04445a6461980b212322eec53320ea15642ad8eb108ca1e5a2ddc5b11a3d14063f18c9a895301c4894448d8b3638a4401834f110511062208aa115ae0cc4579443f95b60f2457743e595f626d457b43658b6a0d4c11141df83be231a176c34b0445098e4398a1e80e301c400e410f891a29aa07dc16d22d101c607d836500e238ea07dc3650c12422407d880b15b63ac40a283e510a503ee18280fb15d2043c0a4c7eb16e1043e30485331016043c2da85591db202fc1f2410f860a2ba4405821510e614cc02b8ab304c6166c087814884c71824299880b2429) (ReplayFast.packedGroup 6 0xc0c0888b4d01aa19042b48969124a0b0c74f884f147a236c72c800d063240ac7008dad162e0eec7d442c38ede44fa088c76f0cc62e0c41d885b114228f4161811120550b0e161830b10b61dac08b88c685871dbc3318b831076216c18588a1081e0b0a181c76f0cc62e0c382840f061620ec42d8581036228f42c8858b1d3e2d34161c61904330124091410f8ede198c5c180711d4620ec382830b10b61dac61b8e591192213c51e81a50c6240ac4b68b170586043c1dd83f307ea210400989d5131a25fc40186850612162c379848f1699043e161876f0cc62e0c382883b00e23a8c42d830b186e3964464884f147a40ac4b68b17101a18c40d2876b021e2d342c5868512fa25ec20b890b0431043e172810f0b3614c488c80ef028e253c2bd421985ca2d341c88d9b0192172c2378d61025a08644f142c38ede1c1441d8663170601c4751885b061630dc72c88c9109e28f4815896d162e0cc431881a50f021e0c5498a1914ba17b42fa85f1136e1914420895711160eec1cc8303159e0b0c0ee8a0b127e250c48b897f05e602bc69d8b4d0b163a3a4dbc83b0616216c3b78663170623244278a3d0e0a103c4c682ed009226dc2c589ca936f1dbc185898d05da103c02489d512fe274420b883b10b6198c5c188c9109e28f40388ea30c621c1461b8e59034a1a2428d89b71397048c5a649b78ede103c0248663170601c4751885b1982366a4c6c5b1119125b69238c46919320ec81587ed1d3d198e41d87e72055192e4648c250c95046e2d688731002184c406866312a2046c1e548fb8e0a2d6c5b388fb169923fe3828b5b16ce2d3457488fb960246a407648d395c22a7c56b886981da26dc5e1485b90b61c643918d7c90b71c643f5901090931db45bf436188521a7c1a383ed10d6169442b885b0fa20d8418880810c691fc65be876d17051ee69098b7c8f232bec5b68a3d1759191e3eb85588c8b191c45b8e891e3117361e785cd0b9204e43228c9e8f173ab43f842679022099a35ecadb0f122cb43e98a5b0d7a3954636878a8d7b1e2459686ab0d5a1f4c2ae80bb0ab22b6c35e880306aa079c30b878b8fce2cba3c4c7e115b51aee316863712d917e64c6889a894711a439185b1096e12cc283820688931c6446387d301c90e1623186ce80e701843af8072848720441c440e997ae169c07482430aed09b60f786ba825f215442b83f912d5023e0978aed1576023c575808d15ce1c0c56d8ad7003a43e41368aef10120e1465b8993131e24944dd8d4915b2138c431859521f50e16576880915762bac5738703153e2b6c3b5901110c21d5463990950bda2b8c3c5894884db02340478aeb15ae2b6c7d68abb1dca1e42097c08f213d02360479103025e17e40478aeb153e2b6c56b808d15be163406a8c4115b209b4577843f12ed09b6406838515c6218c136438595be03542c68adb1576093c013843911c217b44de90830f71023640b85f9011e2bac54f8ad715b62aec53989f1146a023457482c90e16128c1c28ae30b2a069416f90fb078e0f141de89bb137a26fc4d4897f1146282c2248789034218ac680842a8f130e946ed8fd11a4d1126385827f089232521c2c80910c6368432a8c331f260ae41c244a395b6023c575808d15762b5c7d68aef20561e42046c08f15d62b5c56d8fad1576023425144498ed61f747508ae4811b202468c878910c230cc4738669011a112487a412f95ae2a7c0478aeb0bf2212456f8925137e2aec3ee87df15ca2b74881853110a204bc87d48518e161c243aa8ae8909324944df892311c22aec2c68db90fb618ac3208aed15de34643dccae90e1643ea2fcc08f15d62a7c56b8adb15c2015c57785f911b62b8c3ee87df15ca3bb456e45f995c22b7c0478aeb15762b5c56d8fad00ae128e57787910ed63a8487c408f86aa2a7c56b8adb0946023a07bc0f701f1128e38c8a2b10061ffc56e85810b4a16dc56f8ae311b6093c57785f910be2bb2047c355153e2b5c56d884915ba002c570808f13fa2b7c8d88868811f2b9c1aa8ad715b62aec0478adf0b4a1ee2047cae715762b9437e884900162b8456e8ad703f2012454f8adb01aa161c7a5846f10a2234c04784a291a72b6c434cae30c5a17bc21c48518b0e0c1447f8aed15c618b42fc484995762b5c573835515b6288c2d887b995ca200c400872915d23714577885f20751e4654f883b087e2b6c56b801115ce20fc4e8891f0fbe2b748338bc3019218bc56f4527979a2f02270c83b09472b6c5738ad71f5a128a214c5b7011e1c8c270408f943621a4047808310a21e4421487b911a644a21cbc38b072e0e0407c4429909223ec894408f943616dc434808f10023dbc65189cb0852149c794408f9436287c2db88691ede328c89487b90b6e21a479486b921ee37e404747b9a2521ee400e4a1f90d2272a15cc2b922fd23ee47d801c943721a42db84e113f21ca48948809114a4314144801307de234e4698ce093f3204462a885507f2020a4e5c9f910b121b618291288f73184c404886912a223ec2db88010cc6046e846856102360c8238ad237153e0ca456b44c3888e3882136c26d0986020a23dcc950377272c6e841838e2a21fc1a381bb07da11ec43687d1061e0d8410e885b01ea1ee40c1486da31a21b428b8634942f03246154a0390263ac231ec3cd0c79)))) (q (q (ReplayFast.packedGroup 6 0x34b41958a8510e617b454d8a890c62208a195c85f04ad021619e8a951526021453e8a73065608c43e887d70faa08943f58ac3151a26bc38788a31aee0e3453d900d1a4a130c33743a7839207aa042ca73161e29cc19582310fa21f5c3ea83e314da1fa455f8a9300ea2c24387808503be2a0a042c089010a21ac43a888115362a64544874518ad02163878089010a021c0458c09090a30b42c087ad14ee269c06a83a68fd31fa455fc305121b2b5454c47e9844a0f8c0248a930e0e2a3423087b389460072242c7410e861d145468a990e1e2432195ca7306562a541978a7d090a21d4247c7e7153112161958a9506322c2c3ff432b866e29ca118c04d009e01940338069009608c489e832b0fba2a52195c04d009e01940338069009608c489e8b0103ae0cac19a870715260c143f18a98866b02240458e630356269c3f18a99060a2a4c03a87430f590cae18c8d0714da0cd4539423186562c0455f8230872f2a5419ec7e114e508c638886a903ae08c454a848f0de108c654987110d521c2c04480850de21bb40f7876b0462497477f432b803a2afc549848715061c4458086a90112022c23483d705aa1d04739832b152a01d44998a2b060e3b1418c87cf0a66053c3d78a85038e269c4d18a73122e0b3c3f48dd11536217c426839715310cae1eb8741157e2a4c2428b0103ae0224045870b065606ac4d387b2865702240428e6304620c64195833d03de29dc53e83eb061d2afe55f8a95060a2a643da87e514fd1ed63888933060e1ed41eb4abf96221aa44078abe96231f7c53f4b0194e62c04587c7e115292c26034806700ca013c025804d16112c2e0268069009e019c02580650e1e2c263f5913c960329cc3f58a8d0e1e23f4578c46900392b563f38a7295871e7c03a808901161ebc77f87410e861bdc73d8a8c957f1f6c54c4abd8be611f255ccda703112ace197841e8987130c8104aa780c618446564aa390e61ffa547c5ad121d2a065308a1d174d29ae05e855e8c532a3c3144a3f869e36ea38ac715157a0c7c54e4a3d863e49b46e04a3b80ae2932513c45d144b3f5c2ae4a1f83ce3a1a03dc07b10263b1c4024a1b8e1a057a50cc1a1019e2262317c5990ab903ce680862f032203ca4fec8e90aae17824e5c6c905aa1da24e1c71102bd1e663198798936f02ec2ae498d9016182441b495d851e05b403146eb81f620da0a1c80b028602f47588bf081ef2d045978ab70dd62c145a8883f01aa161c4e88457123e2d7c62080f6929f077c2438c850a75119e2948467096d00465608af31652397400841dd858a0e640ee89a7122e0bca49ac70113a2274c65389a921d60b145dd410f821e2bbc1828f3491931c6429881de8677069419d810a917f02ec2ad485b831600520ddc1bb0f610026004800a9093048400e46c387020fd41f980128cb720ec17a8ae715be2b8421f8abb0cb600b22edc8cf021e103c03a8fed0b7a1c8c36188491c0622fc59786eb1682288c234883f15da0d4c4eb8ad318f6228c1eb90d9060e23f42ed8ecd10b522fe39186c31092380c087840f00ea3fb42de801d144611a41a987e715ae2b6c21f84e1157620fc1eb90d9060e23f42ed89d719061f3c3eb843113ca228c1c08ff101f1216e07c8c830f9e1f5c2188ff6909309d459b46c38cee198e13a801c85a31b0c168427582421fc49148882821f44c44678b43021e31dc8ec8b8a821f233c5a1810f0cc609d43f8c1211446220c1a7868f8092128a331c8cf021e2d0c13a81210e460c0c4414275919e454c087cb43021e1a3c331827515a9198e5bf807507b22e143808b310cc60b248978b77144649e408e895d04c11bce391846918d204746ec4663844a198a347cb4304ea0124331caef09463f2a087cb430e32043a322c0d3019e2e9a087c93504ea043c1e8804915de1fac4b38b7688db03941aa410f95de1fac5bb8a2b0cb20d5203ac10f00ea10a48ec8111821e01d4214811104c62e2a213c42706960ba46b544538fce2b5a224c7e715c10c263f38aba80eb007403a811110b61dac83d830788923b8211fc9330039064e0a7801c80eb044442d876b00ea064c184801d1456429c855821b95da128c9194193821e01d45c5917d021e044413a8129009240ac25187eb08a5047e02b8071171501d63b5885b022201d432286630d1e34a44048391114a217c2d881930ffe155c0408513151e41e408f85090d62086c7af823f0c8612c41838f4108d91a3e331810f225e114a331c111021e216c3b586a918423b84242844922fa34a431488a48c8b1dac42d811122723b84247c01d089316c486c8469029e071447e43099a52229442f83fd03261ffc00983090a261bca1e8c34d11dd0c0e1a888ee80eb044442d807506060d1c1a8823c84330d446f9407582221dac03a87d31da101d610c81110ed601d44e18baa80eb112410c84290222216c02484870b4a01d45d542198432044442d876b152e0f4471488c70c5e340445f868f1ded0f46087917c84331124088810f10b61dac45083d1118e086408b444982221dac224439190be1ff2088c1110eda404408781111092216c1c887f110be1ff43f685b116750e463f390108607216c613411190b6043c5c2811123a90b0e064812d0159044642f87fd0b623b52087c85b10761dbc3828663170601c4751810f1602) (q (ReplayFast.packedGroup 6 0x3d2019c081081610da004c00905f100c637286f0801300241d18117149200cc01b803114d2015c52682330add00c60c98a5100120e8c08b8335149100260048a590e32045c5248031006623341298a41006a271c2db88cb1c0628c451a82a3148a28b491b80b90b0e042201ac2531482002452c803510d628d449982fe806b28d41298a41003a045c5248a5114d218dc0048a590e3200d401b8933080216c418188750f7e28b40278a3884a7045c524800914b200d401982531472064c5288a3506360c04491891f11c227441318583148a24cc256859314d1098e01980370ada009c31b82aa8327002452c87190325094e0048a590e32094c0c9c5b70362064a129ca51146a098c52288cd001229640198253025228b2131c8cd0012296438c8117149200c401990a707a228c45168a3504c629442c5833a84c7002452c826306790aae51d8a68822f002452c8e5f0556045c0388a4c822f0aac43a8a4110be29a4182840914a2002452c80330c62169438c8c27146a17ec51c82ed129e42ac091811687c71c641f187bf0479102643982ab94ca0aac3f18a548557002452c86a90e1e253c0048a591cbe002452c870f081229944508a510556293451c803310be21d45348a410c6217ec51a42ab8012296435485d880130be41558009149200d40188033003a38a463586f706321b6c4c98105124a0c0451c83470696290451a8a3119423c0438f8a5c85f30be453042ab946a0aac3f08a60855728d41558a69095b217c19e42ab832628d41558a31006a00c401b830510ea297452087710e020cbc36e8bdf19410cf63f38a6485570024524843b0325002619e8a690556002442f819388122992004c2ab067a29a40c9800914aa1be428542ff8fda2912004c009149a00cc01b82ab046615bc4b48925067a29a40c982ff095a28c4380850b94ba3f7452287ed146912b63ff8319189a2552155ca61095a064c37d8a550e0628c437f8a5d067a29a417f8563006a00dc43088090eaa20c42618a450b0a17544b2898f0dbe1dac67b8e1f10ae1f1414485090555130e74381e70c2d0cf60048a4d006a00cc01b8641067a15ba0c9c009149a00d40198037032629841198f490add08ce320862d021e10a452841938fbe2914915858d145a08cc2c082ff0d6a11a40c9833784464142004c00914c20cdc528858900ae29a401b80330c6e15b401a833c895b1f6c5324337801229843ef8a451dda08ca004c6d3001614cc19b85ad0bfe002453287e30959002600585ad10e60022256cb9714a910263f38a34866f015c5348035006e0cdc19ec965131e32ca19bc05714d2294419ac637006600dc2b742ff866a0bfc51a433585f21c8c53042ff8fd6295217cc7e1146908ce3ee8a5484471ab435589b683271f4c2b186d30b02295422786c90d9a064c0eb858114aa00d40188033006e078c51a8a310092088c53086e91fda0c6451c895512420be44c787011966103c6a6810e8447160401a8031006e16142c483370e06291452882330efa23d41148bf319922972045c7110d52121c46386f1095a23f40e2850b0a762822044c24f15c5021e37b86c91721021603e807f0d861022034cb5b060a2d72033ca7516a1019618f8c16809f162c6cb404d96d62d7c5978b05156e11f45a8404ba14e0072006c90d067a2a5400680711509003600e833d152a0214538800d09fe2a6a006c08b14da007419e8a95060a2a4c0438a8300ca019c02680690096013c0068a15010a29c432080890df216c48538a8d14ee28fc06a8a7d0bf629ca045c01d067a2a541828a93010a29c41a985b501162a6c04486f71005022e19e8a95003a16d40428a7110be3dda044c08715060194033804d00d2012c027800d142a02240458546810f0cf454a808514e22b5421d8a98801b2434539833d152a0bfc0428a710e3600342618a7f14fa021c198922514d9021e0428a71067a2a5417f82230b021c6c0068a7d15462a2428980870116164454183350d1225f44c18417114639dc2b391ed019211bc1e48baf14ed16460428a71067a313c54a42ff8a260214538833d152a0224043831906a60d3c1a58a7314da29f453b83c9083a24fc48f8a571e9a0bfc7bc8a828a270214538833d152a1c6c043808b153610a45448ad51532217c2d087ff14da0d2c00e8a771c522a0c19a854289870cf45158a9481d314ec24380e8891f16642348a8b14b5121654590d888f32a2c5cb43978a260faa19ac62d0c6e2702118c979059e02da0f0c14108ba191a0a6c2e520fd02160428396822b14c42da8e271996061c0a6408595aa2a64182807515aa2a641188a9b10be27040f08a8900ca019c02680690096013c0428a15060a2a4c38082251dfe269c4d681ab194e25fc19a8cb714ee0d8c536848514fe16c434f847902291216043808b0b2217bc3454335811604847178a7f20122a0a118c1e115120194033804d00d2012c0278085142a2b5454c830515261c043b88eff13460b3c1188a8d003a16c44588a85065718c470a42318fd629ca0f0ca730b6e2b5454c88731a9e200418c8085009a013c032806700d2012c89e8a15060a2a4c38081e106690216539833d152a0214182848e810b0cf454a8a7304621f443ea8225010e022c03a87eb010a2a340e4870f1c4207a4363806100ba2b5454c807104ae) (ReplayFast.packedGroup 6 0x1aa415286f710a21bc455d820b017a0fd2152c7ef21f61fcc5cf8314832f27c45738b9d0a161b643f98ad703de0c640c0c141062501163b590110d521bb437b871321f5006e134862d21f21f8400e89d1008a1e2400d8c6d0eaa18741da8ae902063f6c577401b897243e4134862d13a20074022878912fa24ac3f0801b07160eb44fa8ad908d6186c278863f0a362bbc5d9883d0b8a1cd41b6401ba1f209a431689d1003a01143c4897d12de1f8400d8ae907ae2b9c44d818115dd006e3f089f104d2007444a88790036203441c8aef15b217b430b88410c7612ec75b826f067901160228269032e17b420689d10c5a43e43f0801d054a0dbc639832715de423441e875719d10dbe0cb85ed04d2011415289d10c5a43e43f084b9003a2ba41eb8ae7173a226c577880920221f8400e83d715ce11a41c585ed081a25f468b846f06de0fd43938e8706f203ec54f84fb034a367a1b7c40d134e24fc55d83330cfd0a963f0840d13a2269c134862d0ac643e43a08c6d0eaa05b41d88ae9054a0c9a022c269032e17d426985ed13a2269c4be862d0ac619dc87c87e1003a0dbc3a08c6d0eaa2ba425e8a0715de0a9405f8a9f034a0114344436f881a1fbc00e8839106e1f344048f0511090c9e4ac8aee808b27444d3893f125618b42b187e1003a1d04636875513e22ba45038aef054a058405f8a9f067e011456b8c6715b21e1420981ed11c210744de836e854b0074234840d0fc21fbc2af83f50ac21f5c0a78abb0b6600f41ae808f15ce085c01a419792fa09a431690f90fc212e43428683034a134427a8197153d08ae235875f09e1065e4be862d0d06146c34281a312de172c0968639081a27444cc87e113e2065c1c5822b054a1d04636882b104a0ec456c8959031e0cd45778cc70e710a9600e8617081a27441528aef12b22034846846b09f50a9600e8617081a202423485b309f615840b683b684570e2c4f8826f075e094c56c82ab077e0cd20cbc7e112fa1a140cb89f10d06146c0d1863913a20074115826f0ec2094c15582a515de31e4574846907ae16cc7208ae7173a053c3ba89b71a2e11bc61a422b8c2e05cc636806308d613c20b9c0bf02e505ae4d989bd059e25fc15281a102d501160d2832701aa03b44b488e111ae24944de810b07aa0c0483988a7045601123c2c96f127e069475b841b083e0f04289441393f60cfc0d28513083a07b420f436f8f4e144c3f983c1026a104c1b540d784660cf41b7825b04ba0a8c06b82f88e9f0dac2f0c3690b8a063a284c9091216063c1b442698fc212e437d874f0f0a43e400e85330c12202c2f4812d0bc218ac474883104d211ac2788bf11c6a431c2848ead0b3a155a134c05715de0074304898d071609a48468adb12b22b641e18d5c8f0b1f84570474f8df61f8457084b9003a14cc40586090bd243e463681611db51bee3f7910289f31dc427c883d13a2273c65389970dae13f46e3407b829601ea37cc0751cc91a4e39384c307eb2a2c72341cb85ca072c00941b98a6626e40dc90a883970fd44f1415f8eea48c2032cb8915d62c0c55a830b07a60192060d25902be20ac575801d0d26286c1d68b2d24b220ac416908d03ae015c5c4846b0eae2fc43648b7b0d56072c3bd814b0176030455a862b06621e1a0afd259105a20ac4ed86a90d561ab40af814b00f61b42349c81300ae007488186f90a66182492c906b076242341d7879d08d61a4c2d789468df300744c691028ce32da45a791b90c5a015c5ae439d932e2fac5b98677101223ac5c4834316f60e743a08738873b0f5c00e4343a32a1e7c5b488b5191a27446538cc913ae228c20b8c5303de1dbc41d8b5d0fa219c45a786f915a21bec55a8a4b01da150458180c906260c5c18c834307762bac59681a507391bee39387cf0f9a22e400e46f9991a2744653876f0f3e22d45a792750f0a2d744e989a910763ba487582c50dca007464689cf121628743e785b3172e17b42e585c9097610dc45946e5969e287455a8a4b0b221502338c46f10761f3c3e6801d08d221bc2cc8c050e4e33c40c88ad10ce207e42848b03095e330c024439d928a0e7475e8b87101a2c62048c167017e0d6c048430d9bce2b441868b028dbf2c9c46d8b628dbb1f9c5af46db95da40f413a90528d8f0e6c50646bb85f208ca322cb71060a2dd2307cb6f164e2b2c1ba8ae48bb30e1c07c400d801a2a022eac00d1431069e00681a68013002400689348b9b003400485cc8b23002400686448b1b002400688de879f003400483ce8b0f0034004874e83db00240f6451f801a147a0b5c00902d503fe004800d01fd0766006800903b1080e004800d04051616004860e8b0700348d1456d801a2262165c00d0595151e006923a8a47002490745138012003478d450b801a002482b44ad8012003429143dd801a00241ee4437801200346fb440b8012003474443a5801a0e92204c009001a37aa1ffc009001a343a1eac00d00123cb219ec00d00120f5219dc0091bb50cd600680091c1d0bfe004889085f3002444442ab801200345d242a3801a002445b406f801200340374055801a0152131c00d115d094e0068bb8846700344454193801a2a420c7c009001a2efa08bc00d17a104260068bca8173236c54f404f964a1aec5904035862600d418740378626063c187403587fe))) (q (ReplayFast.packedGroup 6 0x172a0c0c1970302105400e86f7091a16c414d429d91b610e457785f300ae2b8214dc01d0dc21f9c54f8adb151e2b8c0d2879f13e2089440189e71a9a0c6456b843f021e236c56f829d123e419c0648bef0c56124c4ea89d712fe228c20e841b05360e7c1d088191b9a134427a825309590a7649f89d1083a106c31e883f194a0a741cf806f12220b32246c01d03021b840cb87e7153e105456d86f7091a10a42d6810f13ce2b5c21f84fd15be14c428486150c221a340f385791e2a2302284c5310b5a2e5a27ec01b14ae247c4e886f9107d123600e87e715b61bdc571848d15de015c57085f309e2007437b86e10b3631a42348edd091e091416b44f1803a1b8454f8adf08fa429c56b448d95c61b8454f8adb107612344418adf189a236c56b4415803a0d3c5114181803a16c40c0434195622d6455e8afe8303065c3f386f7003a200c1a084291196243c08784691dda2aec5748adb15c21c041648ae707ae022c18382510e822b7c3b581811ba215844e989a90f5e146c25b8413823a01221a0c19709720d021fecfc11956325a1a0c6f710061f9c00e846906822b9c3da83ab92ce09440248181023a15821a0c7e70dee2b8c55d801d08d2200c18c86d30e022ba43b28d4d15de09a401c8531089e196c8558ad684d31f9c6a68aef0eca2b6c55d801d08d214cc5cb90510aba296c83a87cd0faa1aac356809d045217ac05d8e870c562a7c4f2828f0f8217620cbc6f7003612e400e8b87032e2df489482690ffa0d045698701170611a47ee887d0eca2e2c5b58eb5075614cc5cb90510aba17b43e686ab0d5a02742f580bb0c56012435b89e1096d0eae00e846900362e1c3b28b2f0ffa21f45b58fdd17162bb45be8a2116be12fc25e840713a2247c01c8531089e2d440248547115500e600e8469172e414452d86ad0452189401c8e8686831bdc40187fd2252007437089e7147e2c14597809b08d22a2c2ae855914b641447568f151fe61f343ea824500c6079c7438c83050e0e1c58d83bd05ae10a477690c7171614f4033910885af1fc402b8624848b11a427784e7048a3a1a04dc7fd10fa026a134c01b05a62e1a0cbd12900362e1c0d381968137353404d41a7803a006c4da8b86832f00742d8801d0f6a316435486f7003a11a402982511c4206042b089cb17da13a47f9811d096d06063548e7300a505ae1fe875c822f04cc1e740d188d6118c031809502aa1aea00dc6fb04d21f8425c801d21f2006c2348ae30c2609ec2d587d30f9e0eac5458561101e265455d822d15d240ac56d885105922bbc6e881bb08f6273c28d8741121208ac0688836820f2424485899701ae1ce202fc01d08d613c434d801d08d6018402f879d0ac23fcc0a740d18fc2007400d8ae3212a2bbc134908d0a122b642e3838b13ea40cc1b5401ba1f212e433b801b0b12028600e83ab0b021f842348b970aba185c720859515be041c05d401ba1f209a43f087ef0972007400d83ab15be028423485991dbe43642ae861710522b9c72081070176027c8d080d115d221e439084c3011e0d744f540d18fc2007405d8a9f2342027c30b826f0bda27c437f80d10f122194577863102d6314c3f981ef06320c4c153410788fe30d2050c7e1003643e456f801d014231b430e8ede814309a487c87e1003a12ec4f88107107220cc2f686170f9a2034404826f15b22bbc31880a1081a045c0c081a7107a27444ea819717fe25fc55d87f30d0a0b5c18c8e70834f2bbc815870d1dc9065e4e889cf13aa2ffc485897f0fe63adc2e58685068204d40d3418180a6007208bc7e1003a1bdc38486cb03ce2aea050c6310fc22b644f887dd0fb62b6c4ac83c3014227444e789d517fe2424485899712fe3adc2e5818f0d0a08cc02a813506d2102c4cf84150e721fcc3d18752820f1f8400d90f915be00741d58117020e007208bc7e1003a045c4fa908d15b6060430b828f1c821b4436786f70d5618bc068c5ed0aaa468405d857901a22a7a0c0c01d1062157c3e680fb0d9d045e00e80458c363c7a00dc4b9003a43e4134862d0036105c2b3846f186a111427e856917fe329c3f08045032e2bbc20983d70fc227c40648ae7173a39fc3f986d9063207bc08b818115ad104e87c8045003a104c285889488271f8487c82690c5a006c20b8bff008a065c00e84130c721c842618abb10a243ea31cc01d106e142e3e68f0488271f84134862d21f212e400e84130a1211ac8e4450987161f8456d8aef13e209a48468ad9064e0f0c4e7890912161d3a209c38b15b62bbc4f8801d0bda186c8468ad9064e0f0c28489ce832f1f8400e82a5032e2ba41bccc7918e6185c147836f8e423a1a152c809003a219431f88330417186c4fa4197803a0f5c3f08adb0f3e159c23782a50039011625c801d21f209a4316801b082e159c2378c350ad2032422284fd17fe329c48f87e118da1d7c3aa836f13ea0ec456d8ad9008a082c0cb436f8fc243e43aa8ae9003a31b430e81550ec21d7c3a089f1097209a4316801b082e159c2378c35088a13f42b48bff0cee1fbc1b78aef2056281c4e789091216265c39c825508d2035c56c880d07e219bc1c08885070e0f843cb8ad70ac203542d98a9e81af12ec0bc818f0b8a035a1b7c7e1003a1874404883510ca2b6c10582a5973a43ec83984690e4e0de454f420b8c3a) (q (ReplayFast.packedGroup 6 0x2d3c0e08035103a20ac0aa87610e822bac50e84b9163221c45ae84bf097a12ec6e880ff139e21ec4cb873902f2096c37283cf036616cc0ba815281a3006c249807703e2078c56881c7038a07240eb818100be1d545c08c6d003a187403280cb16f600d440e882b02aa1d045758a1d0dee015c4328b5d165a1bbc37882c90ed621345f4838102ea2c641c68601079e05e412c8be71179032e00e8701150e2b4203bc18100be00d441581f118da007430e80650036124c3b086f7029e050c02b886310ca2d740658b1900ee099c633866f1606118c710855f044a02fc76f83d48197006c24980350302050c4328b2d00be20740f88c6d003a1874032875517022bac37b838d01961dac3d0876d16f61bbc0f780d116060ef44ee40d1803a053c2eb90db08c63882065c01b09262bac01a818102862194596838d03e2017c02b8b5d097612f400e814f103a31b430e80650eaa2e040aa8741143a1bdc06583bd07820efc5818513079e05e412c87d9133a0a040a081d71625032e00d849315d600d40c0814310ca2cb41c6805f0e82032c39c8f5906d1032e00d849303e2060402f814300ae2d7425d803510ca2cb400e8c6d01a22bac50e825904ba032c21b85148287007400d8493029e2e240a1849303e2060402f8755003a00d413d88848287006c0f8818100be1d5437c801d029e00d440e882b09262e04636861d0e822bac25c887b16d20e7c08189d1139e275448f899712fe1ce412a8143163201dc81a837f070e2c0c1dd842f23f619bc0b98c35156a122487f4077803a053c0b08feb00ed050e00d849303e2060402f87410e72007463680d1006a20743aa8b810c3a12e41af81790196134c25d84d116ba1a0c2c086c481a3187422184bf02862d72065c1f10302017c63681550036124c50e826304ba096c1af801d029e00d440e861d0ec212e406882ff10e2157c5ae80af017e0f3c21b809901962ad201ac1f1003a11a401a40ff965a2e0450e8b890df233bc64089cf086e265c0bc40358036124c0f88181003a017c636861d0eaa00d40b688b5106900d60f8805f030231b400e861d00ca1bdc366801b092629bc5ae84bb07e22c643af85610abe1f3c3eb814f0a6220d40f181c5071627d42d585b301fe42941ae80351711019600e87d30d561ab435f8a6a80bf124c0f881810dee006c00e805f03ca151c3e68a0500ca20c20f2c6f703ca1b2445a825683cb1bdc00e87cd106220cc032c617051e3a1a02fc49303e2060437b801b003a017c2a386a916f601945c0870109862b42032c01b0926019458c801d0302017c3098b690c122d7440f882d15d6225463c8b2d17120e342914065803a1bdc0f8818100be006c249881f105a014c00e86130dee185c0f2860916ba17b474386a916f61aac3ea801d029e2da436081e705062b441c38701013a2e042ae85990b6622542c08b4f0ce22ad459682c31939017e00d849315d607c40c086f70972007402f880d106e0e2c84683ad018211ac1158b2d16ba1b24368851b0fa61aac35681d70abe156405780bb0b021a6c55a8b6906620694179891912fe1a242e1868a80bf006c2498b1915d607c40c084b9003a14f441b85470fa61aa45bd805f16ba015c2f4918f171204b45e7877b08d632044fa8b2c80bf006c24981f10a8e1aa45bd86ab0d5a02543e9801d030214f441b8b19143a1bdc25c84bf097a15542af86d10ab202ec8d0895d01f60a3c2c08ab50456017c4328879084a07a428d8b6917123ebc6018b0300ca066c084455595e207c22a3c01d03e21bdc02940d184b2097406845238036124c58c8a1d0786311c31885228a7b006c2498b1915d628740c0801d1016202441088b516ba2e2443c8239165a2da447583c3071a311c291c9cf1212242c2f0845a892707c40c086f7003a124c2d8812115162e5c41484c28a17462490240b995ae02e456f45098aae004c8bd885889fb2ba48d388fa892700740c086f7109e0c140f884930d1d12b607c83c31d7a1e6a249c01d03021bdc42781f111de10e600e85b5060a11a4251811d083b15842ae86171c82053a102c6f3094507c60c088170dee006c25c801d232a0c1442784390c8a2d8c572848d159616c438083910ffa200c5b7810f10ea0c641029167092603f45178007169214c407240078792205c3228a110c6e164c2fd8cb113a2273c4eb80d901b607c40fa84171216228c0038ecd0d8e107420c8567073219f403885cd16ad124e182848d0dee00742d887fd10ea08141c8810f0872205c3228acb0e022dbc572884f16c628440248aaf1086048c5ab8df11f16162c72d8dd113aa275c4bf88a30a45123600e86f7087201647c58445803a213c2d88bbd244a131c1c88afd155e21d436f810e8873007437b884f060a1fac5748ae30e0e2aec2d88bbd244a01641c8904f15ae2a7c7c5810f11b62b6a1eac01b169e2ad406a8b2d064a2da43388a4b034a03b42a1896909ea235c49283d51af1106e30d875b08ca472207fc01b156a2cb41e18b4f143a2da43388a4b034a317c32589d1139e275420b890912fe159c1b58685088a17140ac80fe8743295c48f8c14873f2da4315863111d6322c5ae42cd859a1c1c51942cd959e1bf45bc4181830244a20cbcb63164e1b7c23e810f00ae2d5a0c0c1970302427a161c97d12f6105c48585690586) (ReplayFast.packedGroup 6 0x12e4069801d08d21dec5688b8103e2186c1158edf106214942948671110a081c62984ab03de07e43238d531605034e00d8b8915d64654881805f16ba001c5bd8a1d006a12e400e826d05021dec2348a8b0e4e099c12b86930ab209ec1cf8e87169e16042d98b69107a257425f84bd0976150455a89d113a62754115841b01a6329c4d4897f0a362e0413c85d4850328743a08c6d0eaa05541d883b506162e0458c8b2d097a12ec64081350a26171c61d42718b3a2ad2136c22500362e248ca910300be2d740038b7b143a00d425c801d151609ec1cf8257106e20d43a08c6d0eaa0c2c70a888502aa2e0425d8c531876273c2068299132e0b2c138873884af1c9c30e825684cf1c9c76f848f04af31b426142418ee211ea10fc6671e150306030893680bf440c00d91950972007429986090036391c29986090bd2463c0b080c118da2632003c01b00be001c388919484171f5c43283ed1f7e09042b98d6083e327d48468b2d16320f0c8e28e0483d71fac16480351cb606ea0d3c7eb15b505ce00e8833041620c2065c3f7139a319a02fc719000f001c02f8035003a44a40b981e51196032c0f587e716a2069c5978107003a16b45fd91d50852043c89486a9043e3bb4183874103ba1dac23d41eb800e017c00e817303ca16b45fd91d50852232c065810f22521aa401a8adf15b6087c7768307090a1d040ee876b08f6041a0f2d18716d507762248b5e82e7001c894805f003a1ed4003912902e619dc02f801d00ee069c3f38ae100ae09d203bc077003905ce33b80072252017c00e81dd02e601da065c00722521aa4065801c83bb001c02f801d22521aa40d387e70be6032c278841515b505ce00e87b52251041e1848ad280ef11a42d883ab1445001e02f801d109e01dc083800702e5073e57487eb0c8903fe0a9850d01fe03b43f58a9e83670074427817381c224cc09ecf8b089a143442f8875021e02e43f586df155d0386714805918d2034643a8354800f017c00380e5003a017c42783030b6a0e4408788ef06321ff41b28077089a041c00380351f1618dc07087d9027a00741b283a70b6a0e44087884f089a3e2c31b8305060623bc18c840f0a1a01d473a8bc913a2274c4eb891f1352228c240866f01f2034415487c703021d0426281730fd60e2c5938f691595060692587ab0fd6459a0b9c837052a185a070c10f003a0d942da850d060a1f5435886af017607ac0388bc90ab627444e785ed0c2e20b4414891f121605cc07c850b02a6172c096878f01c202b20b9ce01019202b409685cb02a71c745704143885a2d3209ec0810fb2073c4af410780be00741e8884f060a429c0248123003a017c03b83d1214e30dc182803509723e2c0838ae915b62aec2d883911086043c5708075249a11ea083c01d0fd616c461b88170c8a459c00e83d100923e2c427844d155e162c182803509720e44421810f1bc62d5c72d81bb107a146c4b1400780ee007402f884f060a1f4c0a78531000e0f4461b8499042e32147c585b10dde257c23783910ed6043c769883d13a2275c20b88a30ace15bc0648d61077647bc226858b0f362a7a003c01d00be16c403b800700bd03fe5ab891b15f9001e07f880306321ff443a801d109e0e440878531060a1b4c7c58355081e041c57e8b2715962b948b3800716c5041e182840f021e1fac56d843f1ade2aea07fc7fd10ea0e44087801d0a62213c1b28f8b088a1fac57180b981722b6a068c50d04da14fa03bc01d08d2017c354801d05aa1b3430b80771d8a1f5c0a781e31446196434b835480ef0074427830507a201dc24c868e80ef007435482d50c2e3b1202fc01b0972007488191950d52034403b805f19be436a02fc0770036465488186a901a21b243aa8b81003a0b5430b875f18da1b3402f8b2d15d61f5c0a785330a62078c10b81c716ba2d3c7708ad10ed63bc407f85610b660d7440340778036465488186a901a21b243aa8b81003a0b5430b875f18da1d04366805f165a2bac01a8b03172601dc3eb814f0a6614c40f181c5038e2d745a78ad10dde1dac07f85610b6616ac55a8b6901da32544d4896481ff055400e801b143a00d4057879712ba02fc1c38ab51632066430081dd079d01de881801b232a1aa406884b90fb2337c03b40d180362bc48ca405f80364654354801d00be032e298886e80ef007436482d50d9a31b430b81c914d5017e00d919515e201dc00d805f220646544ca801d112a1aa436482d50d9a2fc4636861716ba0ed42af8561097e12f441a814f10ca07040e285b31dc226ac3b582970dc901de00d805f220646544ca8671169e007444a8b810d52287425c80770d920b543a08c6d0ebe185c3cb8155017e0ed48608a4b106a2c64438886516ba2e2425f84bd0df2281c2a08107139d01de35484630aa2436a02fd1950d52440c00e8b0300ee11a44ca8671003a225436482d518da185c05f83b500be20d203bcb03220646544ca8671003a22543548af10d920b546368617076a158441a85b300bf21945b48b81169e2e2455a8a4b1f6100d600e81f108d2006c24981f10302017c3aa8b8118da007430e806500ee032c5bd8035103a20ac37b86cd03c607240e281c701a21a8c1c3813d12be1292068c01b03e2060402f8755092631b400e861d00ca1bdc36680d117121be45c080771dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x20b476281178fa6014a084c01d204e20ac3fe41058c2616b4439884f007e409c34040d38012025600e806580b20c146a784a3040a012202fc429111a217c18285091e520a22021c90117dd003619a8ca70382172c49691468013006c8819195001201ac596804311b22e04006898b132e017c5ae800716f6287400e876d00ca2da47da8863212a0e2c271874118da2c6439c815504ba04c2032c01b22064654004806b00ca2cb2035c8650165019600d801d2206010c8ca8edf169e001c5bd800911b22e043b6805f16ba12ec25e800d194e269c4c888e1143a00d4032874118da00f43d5815515a2144c54583f5172e02fc2c089fb1569019633b801b003a440c02191951dbe19c45a78469001a264c492899112fe262c484800915d6017c5ae84b9106e0e2c03285c50bea01ac0ba89ef033a2c0c04a8b190782116a04ac01d106e19dc84684fb07ee0b9428d85250d12004c2ab85811496262415b80d280d7010c88188370716006c0038b7b232a002446c8b810eda00d40068ca7134e181c02f8b5d097612f44c58909143a12e41e7851302be1ec4399851b06da13ec58c4065803a010c88188370716006c0038b7b232a002446c8b810eda00d40068ca7134e181c33b8edf0ce211a44c8897f1316242c02f8b5d143a12e42e58065163213ec28d87b10d0e0b040d1819d079d019609a813300ca0cd2021c00d194e269c4c988a3020a262c485800900362bac8ca910300be2d740038b7b143a00d400e85ed0c3a185c3098c6d04de2da41528b2d012a2e043b6825715a23bc416487b10212010c03586330b0a05ec2e541098c262da40d1839b083e0cbc12b8ad0808712ec25e801b165a00743098b690c2e09bc50e803504c6144c1e788a904ae2b4477881f7046a08bc02182f11c31025600d805f16ba12ec25f91030012465400e861d18da0a94596861704de17b4006898b121228744308a0509c60e2c08b8b1880cb0efc1e7400d8036440c02f8b5d000e2dec50e801d00ca2c6400680950c2e09bc0e040958036019458c805f16ba003409b81350b8a171c004883b15d64654881800716f6287401a84bf097a070412c839511b22e04260876d0e9205e408483ff133a268c47286070f560da414c83dc80cb006c8ca801d000e2dec004910309c621845c084b9006a33242378c350cde01942348095098207bc3b688650fb22a2c5688cb716063fd41fb835d0b66034e8e0856080cb025425c801d003646540038b7b0012440c2718861170200d4664846f186a19bc26081ef0eda2194431805f16ba1f4c35680d3044a019441b908d08d6157c8d080bb1dba0f546958b0280cb019463640958972007400d9195000e2dec004910309c621845c08035199211bc61a84c103de1db443280950d5a095c069cad1196e2c0c1fb8896812b440c00e801b232a138c414882d000e2dec0048861170200d43b6846904ae1b3c56889e5196e3314581400d8012006c57591952206017c5ae800716f62c64069886310ca21845968b81012a17b400d8035003a003466485cb08de18ac33885310b3215da04ac01b0012440c0698865165a218c58c8aeb232a017c5ae800716f6007404a800d0b963b7c338409580362c64004910301a621944308b8110c62da48ca800716f600d425c801d012a20dc3a08c6d00ca33242378c3500362cb45759195006a00742348241017a02fc17d8ab5092a067c56840958036017c5ae80092206218c5b485f509a621845c0886516322bac8ca800716f6287401a84b9003a20ac25f876d199208ac23783b7186a09bc147823308d23a1c7208727012a2b4477482f8845705b42fa801b165a287401a801d08d23b7c1fa82410ac22d3c56887490b6643ac55a8199079d034e00d8b1900122bac8ca910300be2d740038b7b01662cb400681fb0456172c2f688310e8231b43aa815502d205b45c080d316d2090600d8b2d006a007423483f50ac22b442d98ef1033e2ad2069c01b003a034c1fa8ad08457440c00d9195001202cc0fd8d51003a18ac11586130f76018c0b485ab0d4108ae315801b15d62c648819195001202cc596838d000e2dec01a801d16d219c4837853110aa0eec3b5845b0dae2424237893d0aee36d413841fb803a20cc33688348167007404cc2a518da187447c400d92e623944b784bd097e006c50e8035097200741c6914706da0eec1e083bd077e097412c873516060f3c00686d70db202cc04c846f03de032461a81f182820c5a0e0c4bb097e00d409a843702660f3c3bf81fa822f07041b4836d07820efc08b41c19216242412e818f086e1fd483740d380360074596838b0eda287401a82c901a6053c0e08131134a1eb428d88f082631db425d84bf1212265c0bc8739086e096c1b583c1079d034e13d801c8013006c0698ad117124654881805f16ba001c5bd8a1d006a007423484bf097a12ec3bd81f1026220dc76f874118da1d545a781551702190444d82410012314c596806b03e6265437285b30ca104c63bd84bb097a12fc00d8a1d006a12e400e85ed0c2e184c1378e4116d218c42038c5313a2273c0f98ca712161b5c2e5846f186a02540c982f9026208ca0f8c0d300362e2457591952206017c5ae8007006a007414081f1101e1c843568e371d0d07c600d8035000e017c5ae9103232a2bac5c4828116f6) (ReplayFast.packedGroup 6 0x63c19e80d70f5219ec4bb41dd8382060400287cf003600742cc81fb03ba43644e18b7b22061f3c404827b03d62e220fdc0050f9e1f3400e886f03b907ae475834283bb060400d91948383060400d9195003606045c080050f9a0074407910283472024881419f90163bb4879419d84b609641e74181800a00740bf8181101a2024087819b81f2057c1828075102e007429781cf004a33bc4e889d7123e228c0ce8265214e066a0cececd05c1066e286801d0b620164313828c82bf0c1440b801d0b6230c443a8c391946131c28681cf063209941e9815e83030074002912902ff16c43e787cd0e46414208fc62b0bc6378a07fc8751be900e652b8cab19dd00de2298b04801b0f4c099400985ce00da003c14101de27aa002c00501fe00340048007003a16c40bf8b05214e01240c081210dd211a43918347096e041428d85311f12240c2f686990f962dac35b87b3007218ac08f8eb510450606006912882ff0024002800d000e12e489487e7003a16c409086e908d21c8c56b89e7215612dc08285311f12296c34c84e70f6607941348624820b11a425984b70a0e3ee42279050800b03fc0068009000e007417a810502fe44a408387250b622a2c374846920a228fc762807514b615743ea86bd0bda09140318ead1e2a0b5c0f384291dda1a34743810f03ba2fbc3a08c83050e0f245278dd10c820e1c4e79109000a19ca0bfc105001a00240bf9001020d05fe17a80ff001a002400e817f22522a3c38f81e5030216c404d41818fce2b6c54f8adf049e0a720bfc00d2252002400e859b020a0bd407f800d0e3e026c14d8106820b0034004810502fe06043f38adb080200720c0c01d08022cba0bfc00d23aa00348948035001201d40c08cb7132624940fc80ff044a01240068007003a066c55b83290602032406a8b5117de18ac0bf9116833700240c080ff044a01243f38a9f0e8a00d403a8cb7132624941948bc103f20c040be8ca7134e1ea43d584f5057e0a8c4ab84f509a2089429086770f65060600680070cc905fe21487b2825f47348e78fcf17890416004800d01fe0bd4112840d003a44a41aa8a2281ff00340048007006a007407e85b522524944083810506a204bc25a840f01fe1f9c56d8a37059205d657390111f2a336207fc009003a16d401a8007001a44a409784b5081e015c9288105069a0d4407f8107165e2df45828075059209842348723040a04dc0eb86d10182404a097c0070012003401a9129003a16d49288105069a0d4408380fd021e04bc3f38b2f16fa385c582412f821e0c645738a37087e07e46748c1681ff00742148a8f01fe043a082c01d00120034511912881ff13843f38c7a81a7143427087eb0c1d009607c91810786069a006c0d300120c1440b800700e20424082885f025e22341dd802502f603fc3a08833106205d40e781531f161134262838b0bda03e43a187490c5a28445b7800d164d05ee00e85df081e179c6fd8265063214340afd1d30267149c7f040ff804a001c0048105025e034c084888d0776217c1828075102e00d400e81cf089a04cc3f58b2701fe2aba099c44d003a2b6c54f80ff898e099439d8180804b001c0048105025e017c27980d3021222341dd8071060a01d440b8035003a0a947f1926b07da1d0407c81cf02a63e2c226850d097e12ec31680ff12c225a43b9890b132e24940128eb702f21ce43c6823304b609743f582a3086e2a7c06d819b02fd04be004810510be034c0848305003a38a4021896b025e0f6415283ef13b2357c4528dd7055a47ca097c0d300120c14082885f015233842f680f900e2054c40b81cf003a010c315805900ea00d40af81330e862c9a054c01d10be010c334866712d601c4182812f07f20acc0ba89d91abe33941bf8381002e02a20bac01d10664214418415f8012205c18280d3039e007402c8265059201c40a984bb097a0424226810510be010c4b582970c5631ac03a8007006a03e467085ed0c2e09bc09984c50e861ccc1c68a1116de28a40068a2f0782282c89e893d12163ada099c181134e268c4c3802507fd04c61ff89a2820b002400e80d3021204142cd8059021e01c41828075102e001c01a81cf02a6113413284bd097618c470a89d113a6329c4d48131026630c42868cb723a504ce22682651c2a274c4d482c513ae228c0c084c50e862dbc5939137155e0d5c0fb909b0736091a098c817060a073c00e859b0a62016403a8e3303021d0c5b7915723fa1b5a084c305003a184c439811b12a21a041e582931abe3c441db41058012043c0388de300120c140038e1513ae228c4e989a913a2105c0698105003a16c40388075102e00d40e781531f16113408480fd0c4e09940c082c5098a1d0c508860f16de2c9c8ab913722ce28bc0fb8ecd03d60cbc0f780f902621612084c0d3089a00240388153102e0c140e78075000e00d400e80ff214e09940c082c5098a1d0c5088b6f164e44dc557835703ee426c1cd83cd079d041600e85b100e20c1440b83d91862073c7c5844d01fe309408140d38012001c00e80d3021207ec0998105105204de2348a231d8a1c8c22785611516104a082c00902120c1400e8105026620dc09b880304ae128c21c8048826f1c8c0044109821204ce00e85b1001104260048723021104c61dd897082130024084801d0ffa)) (q (ReplayFast.packedGroup 6 0x932159c9c5120e0ab600285c883ff07fc1e282fc854b1f9c084429da02a2ca41528ab1124e10a45b2805716b22df42f9829c854b108421486e10e46081408b429d88522d9402b8b7d0fca2cec14e85810b162d2c391853110063b14234905114b6030431286ad20260914151c1e91d0d0a762148b65034a1f9459d829d0d0a1a2c31582590a361c8c2cd853117de28045da90510d5a468214ecb7912f6265c03a87450537001439b42998c5a24a214bc55f015e16a2149c72108d216ac2968281096e079c024428398da02fc20e42818e4211a42d5852d0c2211e435242718f16156c2ae84eb0c4a05945e342318a6211a435e886e81e7288c09090ab01e5086e6128d9a842b16b42ff91f7102614cc50185371d56052a0fdc8810b6e37b20fac85b070d077e43388e682f3219c408817904c1076e5b28b6715921c0403a8745030d060e2d281828363076c435834704c2053444785171e89066e4068215075a07ea006cadf169a2bdc5628b4b0e2a0032084c00b0852043c2db81b10e46066c2db81b10e462034084418387c62a5a091c77903ea305a061c0490246340465d87190d21026e4ad8e0081170d3c2d8898480cf07441ac821c809b38945d0862b08de32a441e400ba252013439180671c5e169407b800b11060074298846920a2157486386ab0d5a46845f7400b809a019c2d280f7165e1c8c4438b6b01363fb455b8aed03062d040058459011617dc482854881171c8c29c80c30d52077a005c04d0306019c2d280f70e46221c04d8fed0d6e309c8558b6b1716022c728800b1d6a146c2fb89051045060e02680670b4a03dc391888701363fb435b8c2721562dac5c587b50a6211a40bf8b97120639442f68eb50f96146c48e409b80ce1c8c02685a501ee026c00e853108d20cda033c01d0306019c02685b10f6a28ac24280f70bb60d520c1c0670d521c8c0268183215600742d887b508d209d423389ca8307019c5158f9880cf019c0c1834705b9060e0338723030646c42db90ab01e61ff20c1c0671fda2adc5be8b51009a2e2c5b586b70b16060c2d8800b046215920c1c04d00ce1c8c68f90ab15da041422f406796fa01345c58b0500ce16f491292291dae2b4c63d8b2f063207e47b88b6b07fa2d7c061864d04520932033c04d00ce03dc2d88f9881ef1c8c7b687650cc5019e5828b51156e03540268b8b165e167c2db890f0f7203dc7768aed00ce17ea026c0570852086c89c8283052609c40c1828110ce21ac026801d022f3b5c2de842900ae11a40828137023a03042ae8e73022d0a4e2f685f7026f16c409b428384e244e40c1842900ae38bc61385a510d60074298846920a22e5c0ee8223048a0d52138d139030610a41388283184e0d2c8558aed0946117a141d1391fda086c0c1801d0b62429c024810484e33f747cc421b8436489400e828310ce10a4138913884370a0c10d801d051b121c43384292152437c091884b093a012210dc42900ae086c2fb8a2b0b620a0c435828d06aa1214894428d94560a0c43381830852109c85589672271086e2148057050621ac4338183009a109c00e804904350a0e4998f9885030b8c0c1c7230e523f3c38c8b7d0e5e2b4c5c18183160a3f84140898a83071c64394872f050621ac1a383631c620d841f6886b0852060c3e8882685071ca4597871916fa1c8c5c1872f15a63f3c01ec03d134a0a064cb80051b8d09e63ca8e2912d61b8c854427187ae11a451184a30b620944024811d20261582136c0b310b909a6408807d07f6278a0a1c14316cd098e0b1818884c3204415a42598fce0222127c3c3037f00141bd41b78c6e18b4087805700d1061e5b28b671592137c4d0418386c60d1c5298f9d03060c3c18886b906f90466412882b0c2605b41498063064213a427685590a6a053c7f9869d030e05b403181b702320edc38b89f917d2372a0a8c61b0c2e1824406908d02a206fa126c4691e0a091e3e9822284571fbc11542418fa6156a117d08d18cd08ae3f08a46825720cc6af812a83f70d1c44783e1157240d20f5c63d1c0e303a0a9c35311dd01a6034815283bb14c42cd8f8914b61892034c01d109201a4591888110ea21ac43f827483830b5436484b713da1da2034c06915c1068e855810480d32124034810f10be1b72079c01d0e4616c42348105096e1a647c4406995c21b7404a806916b22d1407992570e1e1aa4424887316aa2aac46d8af905d2122a079c06916b221244398305003a128c32c804880d321244398ae1060a1fbc03480f3158e0dd457c801d033f3fb434740f38fde067c57c89e71a6203ca0cfc84910e62d145aa88db24ae2aaa0c0c3252136093449d417987ee315428b911d18ca06440c68fba81e71fb459a40b3810201f42ab406b95d6219440487eb01662dca01ac80900d5000e3f0902b15de1f6c3f7846907ae094401a8e7315c2202c0018d44806b0014354846907ae1c44710874101e61cdc56f899b13a6374200dcff30abd00160c0801b000a22cc00d8181006a00140cf8b5d034605e20cfc181000a067c00e41798302006c1af8035000a1f3c00e85c1102a09ec8ca40d79d6e3b3c0d040358302440c0e08181000a006c5b481dd0ce22d3c50e8035101620344048b5d16322e2425e84bf09761dbc50389cf13a624244858997073a26a475b81790e66) (q (ReplayFast.packedGroup 6 0xb9408f880d060a20dc6af826883a3072c0058139021201a400e82e503de085c0e8820921423b4c29881dd03be002c182810f022238547409137221e0ce44e985f913522b320efc00b060a0b343228b6f0e022b2a0eec1cb003a0b9400581d1214214c410b811f026d05860b081651a75072e0ee81cb021e077c0348f850c6201a40878251139e140441e4251921617cc15641dd902e072c00e8275102e072c0ef801d0e3e11a451185b121560414728852b03b9077e00e803320f5072e3f181cb00a63e0a0e5c01d01e641ea0cdcdd113a626a43f3924a82f30fdc0ef817880ff066c59d407d80fe01f40e5421b90be0982016c21b0059066e38c8d730c4104e643a819a804701c40348563132e242c206830500ea205c08480050fd6113439b8df10e8e1cfc3a485cf0b9205641198c1f0272008c2c5867d155e48948b38ab3159504e6380848d04c9008e68b8477227a096c14f8139176e345474240218042008c1794017802e01c440b81090146378c18287ef045a38544e78997010a203417280f1047609a484681cd06e20c3c3fc834d04a2194a134c30500ea01c4172880d106e1d0481781f583ea0e02078c0190a6a22742258559129a157a042c071102e04240518de3060a1fbc11680171c2a274c4d489cf132e242c43a866b0c4601d4172880d0bda20b430e811f029e2274359845108aa02141c382b104aa072c28c851b0b622ef451383d101e21bdc3d88beb22cd0216034812d0b95005e051807105ca20340cd82690c2e187408f83af113a20cc3598287070e021400b4269860a37ec172880d1062312c6af826881472034182885f014509a62d889330ac209467f98fd704771acc44e423781f22c62116c10f171108a625f84bb0d75024e30b809284230b6414a420f8d06159c27b858c841716645da42078e1608da0e4c7410bda20da0e0c6ab07090656059898881332024432809883171f3440741859012219486941518b66024a08fc61d02a104760c682688127053c86782be81231c9c50f408d81760d72041c2e50d86098c1c4406980d22b82035c80d10c627e405188590f2a020a034c0690fc22d72029c033003900e63f2800a8067000c16584690e221aa401c90510b620944029811d1ce60fd4019871108d2000c08e88fd090201ac11d802e806702f42b8910280071c44354803920a216c402980030eaa440a00dcead12ba0e1a001c7110d5200e482885b3009216c4234825111fa014c035801b0ebe31b430b855f017a25740b381c91b7a000c108890313560d7440e82a907d210f2001c7110d5200e443790510b62014c00d8c6d08d2094430b855f0ebe16cc024806b0b02439c47e8033110a0fc4537800314f100ce1ad80bd039227940b3895d1d5a185c048881d070e00cc64984cb13fa047c10787e114f101ae01c90e708d21c4435480530ba6337c28290ca80371c44354803920a216cc234825100a638847398bed003500e623482510e221aa40298039023a02340498a8b08d2094438888fd125e3b843b586a90de211bc29885330f9e16042d885ab0b660c340c2818b16062d3c55a806b01aa15020c5c11d1516024c0c285b30007000c3f08035011d01ae5a78671156a159c06a8969124a2f0c1dd86a3163230fc0358b2c830b16c4881411d8e221aa408e805281271c443548053012604763aa87b52205024e3eb821100721c443548a8b08d2094447e892f1ab214c40a787cf0126012408e85b10b560d741f5831701ea01f4881820b1355047623487110d5210740e04093807211a412887110d52014c2d9808d9ce6158201cca8b08d2094438888fd125e3b846ac87d70d52014c2a5808d0072024c8e0816b0861024e3eb87110d52014c545846904a223f44978ee10a96023401c82110a9e35640a787cf00923fcc25b816d040e2fb44d88f8706b9023623482290f6e02fc35240398a962a2c23482510e2223f44978ee10ed6279429887d70f9e1aa4029811d05061d7c06880491d5a3b240498389132a08b404687e116062e245a78ab5163200e4596411d8a962a2c38884690d520704024811d1dae440a049c54b0a9e2a2c23482510e2223f44978ee11ab21f3c35480530c52129404984b700920a0c8814093830a062c15c89e513da1edc049895d0d420e1c0ca84031f0e440a108c7110d52201c23482510e2223f4108892e85971ab454342bf829e15642ad8465017a018a12fc03716061f8456b406f80de0f7a02fc64300bd00de286801d006e0afc165825f05ab288c2d880f706a9097e00e825f057e00dc02484290e4616c42348fdd020a394476484e71f110b2e00e82bf006e0124162c81702120c1425140d194560344499425f803a0b1412f82bf006e0124230893310ea128c90042c5858a04243f28af5057e00dc1aa8a2a858b143412f801d006e0afc024896684bf0c145829199060a2c143f287b515e900de917803715ae16c4242825e806f00dc57d8453021100de162922f006e2b5c2f6813704bd00de9178059006d0b1601b82c5011648ba162c2bf154248bc02c8af70b1619dc1f2830515e606943428979059e131c42f8d1b160d0afe56b82c5057e1fdc00e8a2304bd0afe15f801c858b2b5c737825e858708a412642bf806e14342da82bf08d20a0a15fc5b5003a014c234824682a71cac0a9424d8b66) (ReplayFast.packedGroup 6 0x273c48580711076378c03482ad0bda008c00b803b026e2dba011c00f006e01ec005810907920c1403a8023037d024e18280170076003c2708ae5010b095c09b4023860a103400b803b001e1d0401184c509c204dc39184c280471d040388069002e00ec007803707920c1485789d71146273c48589d1123e23fc41d8de3101a1fbc06389ef055a037c2f68837071604dc011407b80f600743f3907b0e82003c2068017208a2a3c571824d017101ee0078037079200ec3f38005107633a41bd4017802e21b403d40838fc6002a03dc083013a069c04e8085002e01ec04180930016113403880690076007400780370146043c31884e11b32285c2fd40a3802e024c005880d0151027600b807b0106024c005880d0076003c05491f88127020c03a807b002e00ec0078037102e1f8c5938b7115962dbc380812e810b020c03d803b002e003c21490d50211020e2d280170076021440b8071101a38cc1d6887521123ea448a81090256185c2028d5f0a620a1c0418a2703ea08ea042c0172251020e298800f0cde124462d407b802e01ec00e407d8fce002a03dc059225101763f3903c802f007400b80190d56118c02e86e10e46388202ec01708c614c42cd8a5b1449005e298801702fe3aaa00bc531002e4684105401780ba19bc2cd8531001e2fbc05680bd0176048451184690e4601940bf90c7002e015c2ee827505aa1d640484017972e03043128245002e0a8a02ec53100ba0274105405d82c214c47558813031200540c68bee80770074019805d00761d0483d800b02120c14038880d106e20cc03a80690bda217c226810f0c6220f4033c9cf00c3242c156405d8e3200ec029907b001620343a0801d211a186c418800f006e217c087830500ea01c4034810900ba24542268631107a275c45184c507160184025840f11de214c18c83c90dea1062030c53101ca038201dc01d006621b400e9129129644a4038806100ea00ec02e801d001e00dc0878de3107a274c4d480d10e320c0c207924b10a60f240df4061803a14c4030857501ca0a32030c03b03060074298805d001e0394068403b80ce1aa4007801d00ba1f4c0308a2b007611b2033c01d0066007446480618e320184034800f0852043c00e89c900ea04242d6805d1006232c1aa8f8b0336103a030c01d1392046c21488130a6617fc8fb8215201a201403d87630c9e1abc22380c51ce9017600e8033003e00741b2811b00b208fc019804b801e04f201dce5f0e3221fc10c823c802f13bc302400f802e42ac1a68347001e01c41728813003a14cc3ec85b10bba0174513803b0d5a1aa45da872302961e2c08283f3037100ee254800e803f41ec00540178096003c03882e51026007429987d900ae288c2d88a2b1006177439480610ec627cc2dd83e1029a0ea4033400f802e0fdc408801d05ca007c01d807d114a086c30b8517023a0ebc0b7800e80fb00ec00f8017036210a4060807d07ee0b946628c6702ca062409d403b803e005c4088179036210a400e82e5023e030401d807d18ce092c0b2801480fb05c41dc401f802e20441fb8429003a0b9403e889d003e020c077844b1f11020e0a78083237a283c2258112810720441218f3313c63554136401f802e204400e82e5113a053c00f83f7036210a4188834d0f1609c469d855f0ff2112c15a8857028e1cf203ec017003e20440bc83f705ca00ec03e8317042636347dd81630496005203ec017003e20440bc83f703620074172807d1fea0d343c580831a7603d2041c6b90322301a03ec811039a363413182428077005c40881790852002c0d883f7003a0b946b086b1042e40347fd8ff5210218d41a6808304c2032c0e387f719061b2c83d401f87ee10a4408801d10be229410d80a304f21e4c39e86351ac220ba00bc01d05ca072c005880d002e227404286af214e007c01d807d1d5a024c41b838707060a1c50940938396002c00e801705a60ebc049407d901a0074172889d0b62090201dc14f0b6a22fa00fc1cb0016007430e85ed021203c46f1830503460214088880d05ca005c44e86af027201a40878f8b1ba2273c48585cb025a01f40de801f069a038c05d85b50249007e0e5800b060a04e40d1801d022203c47c58109089a185c13785ed021e01a41af803b092a007a078c1cb0016203400e82e5002e227404286af029e04242cd80f080770d7c08781cb00160c1409c81a3003a021408890a700760424226880d05ca005c44e86af029e16042c58f8b01e303bc5f7857b105e3ae201dcaa5153a1c1401d8aae803f18c46e889d511c617242e5897f13a2234422b801f0d0a1a0c0ab817709a2307c11940858396002c08480170346203400e82e5113a053c09c85b10126017435980f1144e049c04241a38396002c406801d05ca005c44e86a900ca288c2d887230345005e0e5800b101a0074172811f002e2f542988033026d005e0e5800b101a005c80686b103a20c1438c89ab12be0fcc3e380832355005e00e90a7039604240878069089a18c40e5800b027214bc0e881cb0016043c1828e1503ba074c00b826483bb273c4cb81dc83a70b941d8837303120c5a00bc1cb001604e440683050212043c1728e15089a273c4eb8997114607741c583b1002e0e241dd82e11b6a0cbc70e8704802f007417281d3002e14c485041dd803a)))) (q (q (ReplayFast.packedGroup 6 0x28c02c88170a62166c02180a300a600b400780f9021e073c2978265004a1dc402e883f15ca275c0268a428087205c05180590b36014c007805700d2217c4048dfb0086338431589530bda018402981ce80c3014c03a800f01f2008c13280ad00c21fac593838d06ad0186030893c815b2b6c57284c5026244ea051c01d214e028a052c3c31c11028e0528dfb0146217c7f691288147028c0528dfb015a014c20783d10b6a008c08788831fda003c07c805300460f0c85789d31352273c48589d1194e001437b802d1f1609948e981b705923bcc3b887ab13e22b9472192751dd21d043a880c511e601a2062c4370b9d02b67f6852e814b028c02480a515b602a442940a58092028c05280a901390296052802d015a2a7c2c581a500a62ba455d80a315ce1c044f881b7092a012400780f900ae01a406b80a915ca031449f89430356105c653897f183627ec4ff856909ae11d4067856d032627da062c2c9005a008c00780f92136282c1dd8393111a002a056c02d014a06dc02480a3018a02b40548264818b014c016800f01f2043c8e38e07095902b605284950092028c029805700d202a406080ad029103063f58aae815b00b400780f9071a06dc0d2858b1c32066449880d7127e250c0d584170fce25fc8e98c1b13fe077c26b84750ad2033c0ec81930f49029602480a315be02a484c409d813a44a2051c09300a6008c09489330006220c04ec8171f16003c07c810f00a600b40db8265004a073c2978ef31082449454f40939266000c301405381260c1402991288127003c182800b005a0074148810f0126054c85380370882027405287e7202d027601687e70171024e39480230522043c00e8305001600b489487e7020e2b9c049862b0c6209647698bef00d2166c762886f041611a430582231e29024e56d810f005a003c07c83270f82274454f891f11de352451b404b805a008c12c804b1bc9021602b806880f71ce40ce873680bf003c07c893f127a247c4858c3f1c561722025c071001500ee1c987450be60acc40d402d804600b4025803b089a03f402487b2805b00b4011843b03c900b6016803b860a00ea016c023005a429c803402d805a008c5a3804b01fa003c15e88ed123e274402f90af021d017e011802d230e005c005402d804600b401d885f15c61fb42638b36805b008c0169187001500b60118b47021e003c07c8b2507861c6c02580fd060a2d9c0388cfd00d2274448f88ed06960bb42c08977005a03242378bae8097008c5569225003a008c564803b060a1c14592800f01f21fbc571804b16ca0174116885f0fd604845b1405d9d9a1dc48e2404b801e03e40118b2515c60e3455685b5159200ec1828705009600dc226870f07221e447038f68809716d41a68c59089900ee0058023230d00e60d2858b0c5a0e3470c8199127e25044a18417194e26a44bf92750c0e009c26b85d4804700747b885ad001e0424214810f004600e44f385530fce121473f9045037d008e0118039a0f60422011c1090852043c01987e701e6138200bc00f1012217c02f400f801e01ec005400f801e017400b830500e242249358fa900ea01a42f6810f1bc60eec0338846801f00e402e800f006e012c011801700762c8459487e7164a2b04005831d060a2cac6008133131e0eec4e9888d1b06043a01cc023010a48e402e80850c3e08048448038810b16c4011803b002e01ec0058083010a14ba041c34f187101ee3f3804a80bb0a94025c02315b6012c08487e50852043c00b803b001e00dc0fd8adf15ce2b742d688cb209e1bdc55d81f918a618ac32080691e0e3ab45c6404b80960c1400587e500ba100456e405d80462b6a025c02315b601d400b800f006e012c087805d00e201a456f8ae31ba20f644e88a9f082e03b202ec6db0097005c01d881110d60f9c4134023803a012c182800b0fc6008a025c0230d6a012c084811b00b9012e011808300461ad403d9225002e012c263407b80461ad403d80930fd61312049c03b00460b3403a8093001e005c01b8187013a2d340a18acf0e0a174465b858b01aa015c0348bd3132102760118093001e00dc69e86b504c9024e011803b23a101ee3f181088047103400b803b001e1fbc011822d00ae10a400e807b16de2d2c5b2829d096a0c142da8341001501ee00e87ef004608b47ee801d0fde008c116842900ae01a420680170076003c03a807b00160964049809d168e2d34128898b01460b4204ec40d0fde008c116805700d210a400e807b0016024c04e80a38e4a005c01d85b1026e288c2348a8b048a297a04ec7ef004608b402b8069081a10a400e807b0016024c01d800f006e076c2f9847d0e0a028c04e40a98b621c8c08240a385921c0400780370fde008c116801d00f6002c01d87e702e9027600b803b153a1c8c08b4093802e0964007803716922d8c5338b7104a2065c4c58aaf1fc216c43138aca80f710a44088057002e00ec0078037111a217c1dd84e311fe2b9418d8133098e2b2a011c01d002e00ec03d8109001e00dc1e4800b060a42bc4eb88a313a2329c48f807111fe20ec6f1806900ea203420687ef01263d3406380df0636008c5a58b49168e0b440ff81fd0d8e1b845548db507b60694066838b073208a419d837b0392208a011c00f006e01ec0058109002e00ec1e48305215e) (q (ReplayFast.packedGroup 6 0x2140518025006a2b6c5748105020e2aec33b8adf045643ec4dd89b313520e8c874846f095e146c084d0111e5d041e33b87271d9212dc27384790039041601284690855027657180250152163c04e4035801e00d404b40cd81ae16bc06c80cc81ab035484a40d38a1e034a035c3f700d503fe40684e281f3170433a40158b82005207bc5c1099103d62e084cc80d317a403440f38bca01a2078c14b00d103be0a2806881cb182403440e18c1a01a206fc66100d1036e32e806881b314cc03440d7901601a206ac1191f69034e2dc820c81a314d451340cd90ee0cb2065c5ab154d031e0a789b6800300042c8406b9f0201aa061c5b30ef9030635682fa817314c410540ad85d6047a015c861005502a62ca802481472e7401240778fc20ccc56d833f153e007487c800f0b6601da04ec24d15b9000e0018e68811b000c046409b80060c5204bc0032325025600186708127000c1cf408b8006324a043c003010d020e00184a680ff000c22d407d8006427a03cc003112d01d6001906a80e3000c778406580063a3202fc0031495016600188ea80af000c568405380062da2027c003143901360018b2c8097000c4424043800616fa01dc003160500de0018b80805f000c5c3402d80062d3a012c00315d5008e0018ab48043000c5bd401f80062dca00bc48308fe05ac0f8401180060d72007c0032205003600187891659002e2d9810480070074001800b001a16c4007801101ee44a2007c011021e003c07c806502bd003600880170016043c2d880110802003400880f7240d0036007801101f203fc61880830019002e008886b02423e2c2d8801110d60bdc09082650b62004434f803708023f8c43581211266348418c91d300ea14c43fe86f7196e07e44c9892506020324602847f092e296c2ae8ff3013e08ec404801e8007000c008800b002f00cc49988752251002e2d880110ac6002c1a78351009202a400b84290899005e00884010b62002c1a3800f006e0d441a7831901f2043c00b8caf0211005e00780f9021e0f4c5b38b6502662b22005c0110dd2200461c88812201000e00180110b6230c41a386e92251000e001801101fe002c914907a800700dc33b85630022003c07c87ef004201242d8800300e221d41628c3912660c6401183bb07a6005a011c069006e234c43480c0800701242b18003015244a2001c003225100860458010802f22341164011801e03e43f78023004a00dc0218011002e2b6c590804f009a2a9406a87ed163e131c51e822d10be01f200bc02100861fbc025822d002e00443a587e709fe002a010c025006e005c18d800f01f20e3402c89170042247c01687ef009608b41de8011036e36b417e802f009a2ac40fe872f0b0616041c884e4805f004412487ef009608b4008871b001e03e40128037077a005c18d8059123e0bf40f7805700d200b40db841700a6010c01184fd0076002c1c885810ad611bc01781b280b300b40298043001e03e401280230fde012c116805709fa01a401b801706360e341de8011125624fc4b783691d7639343638419058e0b043f3800b10be2024321805f0a1206dc144876b00b216844f4818f079e097419d85f1018a144c23888c280b31fbc025822d002e1f9c02c800a80bf010c554804da44a0042025c0170fd6012c01280370022010c0118b490dbe4894557404b809a010c025404d804a003c02680110086008c92b8220809b009401b802d002e0c6c00780f9071a0ef400882250086008c3f781b71126026c4e889cf13ae037c06d80d9196224243f388a305420da400581c324ae017c026858100ef095c23c404d882e013202fc89313ae228c18d838d0542274420b809b01b2036c1de910d0099005e0088025006e005c9128e4e802f010c56f8025006e003c07c83bd002200b43f78017045a015c91288d2802f00940218011005a489405c40118086003c012803700a600b407c8017021e154c008809d1f160994297840f036e224c19182c902463bcc4e989d703d627c457289a911461c1c7b4815b071e0cec3bb85868023003c00b810f004a154c011803700a6017c56d8ac1063a0044387807680bf005c087801d004a014c02f803309c1017e021802500a6008c00780f90fce002c038806909fa003c07c838d004a00dc7d68017000a043c0218553005a1fbc3188c4707fa17ec7798a6313a2273c4eb80df012e2b1409a84171212242c45183690b92108c15081c30cfa01362c18202802f0074049804d00a6003c01286d3002e002c3f389de802f00943698043002d01660218025002d010e00780f90086015c03485a5004a00dc016801d000a01e402c88ad0e5e002c89484e5088217cc118805f1d3101e600e80430b4a0094029802300f231a41c88355040a44a203cc043003a009401b8053001e03e438c8723225214bc42f83bd18d605ec1aa4043804a014c087804300f21c64391907b01a6073a03cc023004a043c021801d0a62014c7148c6911060d5404a840f01ca034a021c01d00a6008c3978618804b233c0518025008601fa026c053053a474a021c0250146010c0268ae700a6008c3f3800b00b2012425191d28087028c0298079008501867038ba28087429c0614025803a00940219128809b028c01183d1022a1284661404380a6028c2cd802313ce067a012c0a300ca) (ReplayFast.packedGroup 6 0x1662e48ecf0d0901563f6802880270074009807d005d010e35584630d91004e02180a9003e014c3a08013075a03fc3fd88790bda0394318803300ce3852009c0a9003e03ac02c8237102e010c0548053009e1d04009805501b2035c41b80c913e9004e3bd86d300b208dc40b80430152007c41d8053009e1d04011805501b2038406b8879106e188c1d989f5076a10942198435004a11ac2af8ead1e2a3fcc079826b0c5632344e8891f002600ec6fe86e700e5004e1e9831f182e2f0c0f7802d0576004a02ac055139e101a02ac631000a1dec4858997055a173c75b873f09b604d412d827304ba0d9c02a82530676031442382ab13aa11cc28140598152007c019802100a6039431885ed00ce3232021c0a9003e014c026807d005e0184011806d0042000c07b89cf1216010c3e7805901ae3a6c2f682ac8087014c02680f713ae228c4e789971216274448f802300860bd4032802f00ea17b415680e480eb00bc00f883b0e8201d2021c02f009a007c41d87410076010c11b8d4900ae095c03ac831049a012a021c83b010600ec017804d003e014c027874101fe009404d804b0d8e3edc5e0879f00aa015c2678e49211a09543fd80430c2d01b60548033003d01860128061009a014c0d2807d005e20ec054801f009e1d04198806d00ea08dc406807f1fa6024c6da83bb010601e41728033139e275c0018997013e015405a815d025a00148ff8388813f203426780df1c91024e03e802f00ea08dc054801f00da013402981a5009e039c074407f80ea08dc054801f00fa00bc3a0893b059e03c403cc83b00a60eec04180330042101c07280c1015901d6054801f00fa00bc0368037009a0cc402981a50e823af41e1838d014a24f449d8945005a242416780210a620da435487570e1a1cc4364889f108a118c265809280db01341988053034a20ec3cf804b01fe08dc1e1838d128a03aa030c07d005e013441d80530e8217b4012806d00961be403a8831046e01640308ebc80db0134054807d004a0cc426d8053034a00bc2a2801f009e1d043cf80e900f201541398fd300da24f449d80b11216265c16780050c7a1cfc3c18781081625d42fe8631188e10244204079809a009419885ed00a6069407e883b02aa05642fa80d901ae20dc03f908d08d61d5c2af80211d5a3f5c78a8ff3013e25141dd80830712278c15790cd00f101fe01282371d7a0f0c03f893c81ef307464683c900c903c660e80eb80660082074c39907360152073c741099e136426d84d50e9a00bc406908d106e039431886871d9e1722036c27d04fe3f4c03682f281c73f4c02a40ada11a1fea050c14f0a9a00640e281e30022028200ac809010a0fdc0718dbd029e153405681c5038e1fec18b82430762039c00a40e38d521aac35680e306220c5c1a4821d056e0652018c6a90e2203a475084870061037e12a908d0701036e3a487470465015602a899f0ea5004e06f80db0025038606b8833106203844fa40cf8fd6009203fc90900fd03262d98cac8183039406c80d7008a0b94029802d016e008469286b10d5e03c4059c9e3016603ca054c6b5012d029e01b8743003d028600480a7062502263a28036802f005c037c01d009300cc04b4017812e00fc00b404383ce0842020c04101860b0a020c29305021d641b7403f803a003c013c75506f1005e007801715c6009401a8adb15d2028c573880910c600fc013874118da05b400e8dff15be00146e3899917fe41cc0618a9e804f23745714017806a009433b807715b62ba40518ae713e202140508041008601bc55d82c9002e2b7c11580890fe626ec4d989bd137e26a424d83a312fe228c11a820721d2009c0fb86d51e5e325413e820f0b0a17d40be833a802f02840518025006a2b6c574804300de012455d8041010a01dc5738017194223dc24d81ab121626ec4d387f30212001433d86790b91005e0f781f915ae03ac00b857b0afa14ec109896a80df01040428105006a009433b807715b6011c3938a9f015206943f989b3137a0e8c46a897f0216043406480af00de02e456e85ef129218ac060857880df19dc0128adf011243a492a86888087028402080850146009401a8adb020a19dc03b8581093e01bc3f98047137a2a7c46a897f034a042c08680c9015e033c56f8043053217b41fa40cf806a2b6c01280850b322b742f789490c5615fc060c0c10a75028604280a3004a00d456d8ae9020a01dc57380a10b021fcc4dd89bd131e25fc0378727019e169c2cc8a9f15ba06942f7868b0a36407425840cf937a25fc4d983a30b0219dc0128adf011243a43ef846f15ba12c42d9851b17fa2a7a037c0a3004a00d456d8ae90cee01dc2c087f3137e228c4de897f13660e8c4dd849b15ce27c40428abb059201bc56f808921d2009c60d847501ee16cc54f81a505be282c4fd89490342033c34484d703da064c2f98277074903de215802480df00d456d8ae915760b24051802500ee16043f989bf114626f44bf89bb135202144f8883b0b4e1664084808f153e004456e851d05ea0b7c5058799077607b41c58ad900de20447fa8d8d0c91028604280a3004a00d4082867700ee041c087856302221fcc00e800f0142087c02284dd1fde03da088cae901462b9c4dd89a9131e042428d901d095d042655d8025006a2b6c0848ae8821f))) (q (ReplayFast.packedGroup 6 0x3c141b786930f9a1baa008c00b012e00ac3aa80d701ca036441b846900c20dba005c009012e00ac3aa809d15c62bbc4f8879f009201dc35a8817002218c41268a9f001633a441e89cf13aa275c4cb897f1146068426b800501c61cda008c009012e00ac3aa804915ce2b8c577807701ca03643fd838b1e0a093401487d5001600441dd89448057012400480970116012c07f80070fc201dc5718ae901462b9c2708ad915760f0c16f8411027e2a7c75f822a8053166440680e500523b74032855a805320342d980c90ab6423405f8046802303944068011211a0ec423280c90abe3ab47f980b280230394406804701de0e0a005ce7915b50026309800b001200ac7da806b0f762ec46a880630ece05b42d58469083900260058009005237fc2988613002200fc05f80508053002401480cd0b5e21dc30981d50a5a1a9c0da81af00a203e411c8081008100a6004801190ee184c2d580688013002429880288013002c30985ab03c200a43e987cf029e025c23485611c8200240618283235a018c2a68529038a197c8e080d323dd00262d58613012e11a42b08007006600a40a787cf001607840088ead1fe600240b681cd106e0e1c3a08039009a08b401b80250042015c02e8236807303643de805b139e265c033402984f6025a005c613001620247da8bb110c600e4014805102d216ac78b40398a62165c32a804e8053002c3098bb10f7616ac06a856108d211943b3400b8c2600ec2d7800b10ee3e040ea852d0d4e06d40d78051047200a401c8efb076e3504142828f08ba26041bb87c90176388c8a5400b8c2601bc005822d01061be400981be80171ef401d80970066002c3f084e08077184c2d5803b10ee01a62968f2b0d4e059c0b48f130ab500ee3098069009a00ec041822d006e01b4016806f9dbe025a036c3a1004501a604b80070fc2023a032cead00c9019e00287e120561cda032c0691c7e03ca023c835008e20da02dc05b1642281c595405b80b62d347de8b0c80b719047658a07162d01661278236809f15e480c8576808f014402540439c4e22ec1cb8cc2805316cc63840018fc200cc003804f0026008401b8023005a015c116876d0e02003c00c805f00a6025427c80b718a630ec4e881f303ee089c4688ca724ea000428f401984f61f3c4ca4007806611a454587270032002c007827b04ae017c1fa80af000e1b9c366874118da1d7c75681d712ba05540218029004200dc0128023005a02543b68047030a08b40178e14808f014c027804d008e021402c823718ce097c64c8f0f00b501661c6819905e601ec5f38912808f0134029804b045a03fc41a823712da035a014c043001e00cc00c800b151609ec02f8028808700cc00c800f04ae001c3738741151609ec0238077030a1f846748ae715de2b7c0218ae2808f00cc00c800b001e095c00386e70e822a2c13d8021006e0094011802d00a61db4198804d030a08b4021c0b7005f273c4cb829a800f003c12b83f50032002c16587cd0faa1aac05e91a118da20c441b8007005e00940118331063e013401d84251f5d00be18c82a700ee10941884007801e2a2c0198019001609ec02f800700531f8400b801f81462b9c5778adf15c606b43f940078f9a003c12b82cb07ea1aac05e8c6d151600cc00c800b04f61c9c2348037004a008c0168053012a0a5c48982cf0746040c1168085000e03b412f400b8e4e00cc023800a8033099c00740158fc20ab43188ae28027004c00f80a7011200bc4678029002a2a2c13d40158e82004c00a801f014e022401788cf005200dc02180330042184c41b9095132a013411686f900ae1c041648059005a09ec3eb814f01b2006401281bb00ba146c11b908d014211ac32f85af0ac2034c07a4059932a184c29885971bfe240c29b806480871f3c13d40418a2e14b43e487c305161cb416d403f90ee20e42cb8dff18e205b401f80cb0a5a125c34a403f9bfe05b42cb857b0b463c5201cc7cf1ddd007e00988cf0052010404b4015803a00ec00a80cf003d005600985ab0e8200cc02084690042022401b802f0eda184c13d8c710fa621ec01c804c80271d04054801f002608b4042806f004200fc0448037005e1d243b68809003a02640268469000e00ec01c86ab002a16cc123403988d200dc01086e70d9e021c02b81d7015500560298023002a17b430d825708fa015c016818101720eec1de82371d5a040200ac053034a013c41b8edf071600b404a847d0a86195c2fa83c7078a0cea003c46901322024003872701220b2c12b86930dce010c368883702a23ab43ea91a101f60bbc1fb81a90711001e23480991012015c0038095007216cc123841d004a1b3c05780bf00e2075c02c8141002a36f42a791ac80b302640268085003214dc0a785ed1b7a0b9411b838d05e60ab448389128073021401680950042015c3808099009a20243b680530046017c0d28d1708de11dc01c8019038230d40f4828f097220dc2f680588073008c016802100ae1c0404c804d0eda0214027814100ce02840128039046d019e0a08023005a008402b870101320134404876d010a013c48180650abe0094008861b007227ac11b8a0f045d01960a0808d23bd001e23485310b32240c52d80650022034400340658b32330c23f80c680c303ec2af403f802608b4054803f003d) (q (ReplayFast.packedGroup 4 0xc43c8755003a062c0b94001812e00040018025000a026402a4005812e00040298037045a1be40098005005a001c318802f0205001e00e80e51dbd0016000822d00261be40298037005e360a000c003006a1ef400e80050002025c06c80e51d35001600e911f000203f40058003000e0bd41a285110c6200143f089f1205600244e889cf082e242c4cb80150b9e019c2f685f5025a036c0218939118a08ac56f8ad908ae3a1409a80dc800f001c000809700161f8456b8abb2056002438589d1139e329c5ff8997196e45540338ae704561d040184001803a025c0058003001a03940038d0508d23b74000400d812e002c001800d000e3414019846900023b7419585ed139e242c00a4001845600cc000801e800f001c04b400d8a22002e04b801d0032000a004cd0b15c5000e00e80970016013400180270066008401b8013000e00f402b40038016025c019822d009a004c00180590016025c019802108d208b40048053004a013440680ff00961d544078721049a0dbc3e987d50046004419881a5005a025402f80b713a2275448b897f1b0e0a5a005c00b0fc2005a005c00d0fc2002a008c80d0172011413389e50035002e04b802b0eaa0124004807715de2b8c573809d00162b640088c4713a2273c5ff890b0fe6005438185ed1576) (ReplayFast.packedGroup 0 0x1e000c000809700320072000c001012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2195203 : (runProg 6 (evenMask 217) (s2195203,get4 s2195203 0) p2195203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h58 h64 h90 h100 h123
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2195203 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3101 u122 122) u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z919,Z3917,Z919,Z919⟩,Z1581,Z2357⟩,⟨⟨(R u71 Z313 71),Z3309,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1079,Z3994,Z1079,Z1079⟩,(R u100 Z1775 100),Z2453⟩,⟨⟨Z533,Z3519,Z533,Z533⟩,⟨(R (R Z1346 u25 25) u59 59),Z4073,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1978 7),Z2654⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1476,Z4162,Z1476,Z1476⟩,Z2223,(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3188,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z949,Z3935,Z949,Z949⟩,Z1614,Z2377⟩,⟨⟨(R u65 Z403 65),Z3337,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1127 7),Z4017,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1835 100),Z2484⟩,⟨⟨Z574,Z3577,Z574,Z574⟩,⟨Z1379,Z4092,Z1379,Z1379⟩,(R Z2033 u36 36),(R u100 Z2685 100)⟩,⟨⟨Z752,Z3823,Z752,Z752⟩,Z1497,Z2255,Z2866⟩⟩,⟨⟨⟨Z141,(R (R (R Z3234 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨Z988,Z3953,Z988,Z988⟩,Z1639,Z2394⟩,⟨⟨(R Z468 u90 90),Z3390,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨Z1172,Z4035,Z1172,Z1172⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨Z612,Z3617,Z612,Z612⟩,⟨Z1395,Z4121,Z1395,Z1395⟩,(R u121 Z2109 121),Z2753⟩,⟨⟨Z792,Z3866,Z792,Z792⟩,Z1537,Z2276,Z2903⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3292,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z3973,Z1032,Z1032⟩,Z1725,Z2421⟩,⟨⟨Z501,Z3458,Z501,Z501⟩,⟨Z1214,(R Z4054 u90 90),Z1214,Z1214⟩,(R u70 Z1940 70),Z2621⟩,⟨⟨(R u70 Z664 70),Z3718,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1430,Z4139,Z1430,Z1430⟩,(R Z2169 u122 122),Z2797⟩,⟨⟨Z860,Z3899,Z860,Z860⟩,Z1561,Z2323,(R u58 (R u57 Z2950 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3132 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z3921,Z926,Z926⟩,Z1585,Z2361⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3317,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z3999,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,(R Z2460 u64 64)⟩,⟨⟨Z551,Z3528,Z551,Z551⟩,⟨Z1353,Z4077,Z1353,Z1353⟩,(R u71 Z1993 71),Z2662⟩,⟨⟨(R u71 Z723 71),Z3784,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1480,Z4166,Z1480,Z1480⟩,Z2229,Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3198,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z958,Z3941,Z958,Z958⟩,Z1619,Z2381⟩,⟨⟨(R u65 Z411 65),Z3353,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z4022,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1841 100),(R u121 Z2516 121)⟩,⟨⟨Z578,Z3591,Z578,Z578⟩,⟨Z1383,Z4096,Z1383,Z1383⟩,(R u100 Z2048 100),(R u100 Z2690 100)⟩,⟨⟨Z761,Z3829,Z761,Z761⟩,Z1509,Z2259,(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z188,Z3239,Z188,Z188⟩,⟨Z994,Z3959,Z994,Z994⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨Z1181,Z4040,Z1181,Z1181⟩,(R Z1900 u69 69),(R Z2588 u122 122)⟩,⟨⟨Z622,Z3647,Z622,Z622⟩,⟨Z1409,Z4125,Z1409,Z1409⟩,(R Z2139 u41 41),(R u53 Z2757 53)⟩,⟨⟨(R u65 Z826 65),Z3875,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1541,(R (R Z2297 u41 41) u61 61),Z2909⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3296,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3977,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1733 100),Z2427⟩,⟨⟨Z507,Z3472,Z507,Z507⟩,⟨(R u121 Z1258 121),(R Z4059 u90 90),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1947 70),Z2636⟩,⟨⟨(R u70 Z673 70),Z3724,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4144,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R (R Z2193 u41 41) u59 59),(R Z2803 u117 117)⟩,⟨⟨(R Z892 u90 90),Z3903,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1565,Z2327,(R u58 (R u57 Z2954 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3144 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z3925,Z933,Z933⟩,Z1595,Z2366⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3321,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4003,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1798,Z2466⟩,⟨⟨Z556,Z3550,Z556,Z556⟩,⟨(R Z1371 u123 123),Z4082,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z2000 71),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z730 71),Z3791,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,Z2236,Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3205 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,Z3945,Z974,Z974⟩,Z1625,Z2385⟩,⟨⟨Z424,Z3376,Z424,Z424⟩,⟨(R u71 Z1150 71),Z4026,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1848 100),(R u121 Z2529 121)⟩,⟨⟨Z584,Z3598,Z584,Z584⟩,⟨Z1387,Z4101,Z1387,Z1387⟩,(R u121 Z2093 121),(R u53 Z2704 53)⟩,⟨⟨Z775,Z3854,Z775,Z775⟩,Z1517,(R u100 Z2263 100),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3251,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1002,Z3963,Z1002,Z1002⟩,(R u65 Z1682 65),Z2411⟩,⟨⟨Z480,Z3434,Z480,Z480⟩,⟨Z1191,Z4045,Z1191,Z1191⟩,(R u6 Z1909 6),(R Z2593 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3683,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1420,Z4130,Z1420,Z1420⟩,Z2152,Z2766⟩,⟨⟨(R u65 Z834 65),Z3883,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1546,Z2303,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3301,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z3981,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1757,Z2432⟩,⟨⟨Z519,Z3503,Z519,Z519⟩,⟨(R u58 Z1287 58),Z4063,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1952,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3739,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1456,Z4149,Z1456,Z1456⟩,Z2201,Z2811⟩,⟨⟨Z900,(R Z3907 u90 90),Z900,Z900⟩,Z1570,Z2331,(R u58 Z3066 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u58 Z3177 58),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z3931,Z942,Z942⟩,(R Z1609 u64 64),Z2371⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3328,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1116 7),Z4011,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1829 100),Z2475⟩,⟨⟨Z564,Z3569,Z564,Z564⟩,⟨Z1375,Z4087,Z1375,Z1375⟩,Z2005,(R u100 Z2681 100)⟩,⟨⟨Z745,Z3805,Z745,Z745⟩,Z1492,(R u100 Z2251 100),(R Z2854 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,Z3949,Z978,Z978⟩,Z1635,Z2389⟩,⟨⟨Z437,Z3384,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4031,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1852,Z2568⟩,⟨⟨(R Z601 u5 5),Z3613,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1391,Z4116,Z1391,Z1391⟩,(R u121 Z2102 121),(R (R u53 (R Z2722 u49 49) 53) u61 61)⟩,⟨⟨Z786,Z3861,Z786,Z786⟩,(R Z1533 u90 90),(R u100 Z2267 100),Z2892⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3260 u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u53 Z1013 53),Z3967,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1693,Z2416⟩,⟨⟨Z490,Z3441,Z490,Z490⟩,⟨Z1202,(R Z4049 u90 90),Z1202,Z1202⟩,(R u6 Z1921 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3690,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1424 u90 90),Z4134,(R Z1424 u90 90),(R Z1424 u90 90)⟩,(R Z2164 u122 122),Z2792⟩,⟨⟨Z847,Z3895,Z847,Z847⟩,Z1552,Z2307,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3305,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z3986,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1768 u36 36),Z2440⟩,⟨⟨Z525,Z3510,Z525,Z525⟩,⟨Z1330,Z4068,Z1330,Z1330⟩,(R u7 Z1967 7),Z2648⟩,⟨⟨(R u7 Z697 7),Z3758,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1465,Z4154,Z1465,Z1465⟩,(R Z2219 u123 123),Z2815⟩,⟨⟨Z907,Z3911,Z907,Z907⟩,Z1575,Z2341,Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3102 u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,Z3918,Z921,Z921⟩,Z1582,Z2358⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3314,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z3995,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1777 100),(R Z2456 u64 64)⟩,⟨⟨Z534,Z3522,Z534,Z534⟩,⟨Z1349,Z4074,Z1349,Z1349⟩,Z1979,Z2656⟩,⟨⟨(R u71 Z717 71),Z3764,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1477,Z4163,Z1477,Z1477⟩,Z2224,(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3192,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z3936,Z950,Z950⟩,Z1616,Z2378⟩,⟨⟨(R u65 Z405 65),Z3339,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4018,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1836 100),Z2485⟩,⟨⟨Z575,Z3578,Z575,Z575⟩,⟨Z1380,Z4093,Z1380,Z1380⟩,(R Z2034 u36 36),(R u100 Z2687 100)⟩,⟨⟨Z755,Z3826,Z755,Z755⟩,Z1505,Z2256,Z2871⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3235 u61 61) u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z990,Z3954,Z990,Z990⟩,Z1640,Z2395⟩,⟨⟨(R Z471 u90 90),Z3405,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨Z1174,Z4037,Z1174,Z1174⟩,Z1880,Z2579⟩,⟨⟨Z613,Z3618,Z613,Z613⟩,⟨Z1406,Z4122,Z1406,Z1406⟩,Z2112,(R u53 Z2754 53)⟩,⟨⟨(R u1 Z804 1),Z3868,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1538,Z2278,Z2906⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3293,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z3974,Z1035,Z1035⟩,Z1727,Z2422⟩,⟨⟨Z503,Z3462,Z503,Z503⟩,⟨Z1215,(R Z4055 u90 90),Z1215,Z1215⟩,(R u70 Z1941 70),Z2626⟩,⟨⟨(R u70 Z667 70),Z3719,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1431,Z4140,Z1431,Z1431⟩,Z2170,(R Z2800 u117 117)⟩,⟨⟨Z875,Z3900,Z875,Z875⟩,Z1562,Z2324,(R u58 (R u57 Z2951 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3137 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z3922,Z928,Z928⟩,Z1586,Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3318,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4000,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R Z2461 u64 64)⟩,⟨⟨Z552,Z3534,Z552,Z552⟩,⟨Z1360,Z4079,Z1360,Z1360⟩,(R u71 Z1994 71),Z2665⟩,⟨⟨(R u71 Z726 71),Z3786,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1481,Z4167,Z1481,Z1481⟩,Z2230,Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3199,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z961,Z3942,Z961,Z961⟩,Z1620,Z2382⟩,⟨⟨(R u65 Z412 65),Z3372,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1842 100),(R u121 Z2522 121)⟩,⟨⟨Z579,Z3593,Z579,Z579⟩,⟨Z1384,Z4098,Z1384,Z1384⟩,(R u100 Z2049 100),Z2691⟩,⟨⟨Z763,Z3830,Z763,Z763⟩,Z1510,(R u100 Z2260 100),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3245,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z995,Z3960,Z995,Z995⟩,(R u65 Z1676 65),Z2401⟩,⟨⟨Z475,Z3427,Z475,Z475⟩,⟨Z1184,Z4041,Z1184,Z1184⟩,(R (R Z1901 u69 69) u117 117),(R Z2589 u122 122)⟩,⟨⟨Z625,Z3651,Z625,Z625⟩,⟨Z1410,Z4126,Z1410,Z1410⟩,Z2147,(R u53 Z2758 53)⟩,⟨⟨(R u65 Z828 65),Z3880,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1543,(R (R Z2299 u41 41) u61 61),Z2911⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3297,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1055 u69 69) u117 117),Z3978,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1736,Z2429⟩,⟨⟨Z510,Z3498,Z510,Z510⟩,⟨(R u121 Z1260 121),(R Z4060 u90 90),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1949 70),Z2639⟩,⟨⟨(R u70 Z674 70),Z3733,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4145,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R (R Z2194 u41 41) u59 59),Z2806⟩,⟨⟨(R Z895 u90 90),Z3904,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1566,Z2328,(R u58 (R u57 Z2955 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z3150 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z3926,Z935,Z935⟩,Z1598,Z2367⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3322,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4007,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1826 100),Z2467⟩,⟨⟨Z557,Z3563,Z557,Z557⟩,⟨(R Z1372 u123 123),Z4083,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z2002 71),Z2677⟩,⟨⟨(R u71 Z732 71),Z3792,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2239,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3206 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z975,Z3946,Z975,Z975⟩,Z1626,Z2386⟩,⟨⟨Z427,Z3378,Z427,Z427⟩,⟨(R u71 Z1152 71),Z4028,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1849 100),(R Z2537 u117 117)⟩,⟨⟨Z590,Z3602,Z590,Z590⟩,⟨Z1388,Z4113,Z1388,Z1388⟩,(R u121 Z2096 121),(R u53 Z2710 53)⟩,⟨⟨Z777,Z3858,Z777,Z777⟩,Z1522,(R u100 Z2264 100),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3257,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1003,Z3964,Z1003,Z1003⟩,(R u65 Z1684 65),Z2412⟩,⟨⟨Z481,Z3436,Z481,Z481⟩,⟨Z1194,Z4046,Z1194,Z1194⟩,(R u6 Z1914 6),Z2594⟩,⟨⟨(R Z632 u69 69),Z3684,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1421,Z4131,Z1421,Z1421⟩,Z2154,Z2779⟩,⟨⟨(R u65 Z837 65),Z3884,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1547,Z2304,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3302,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),(R Z3983 u90 90),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1758,Z2433⟩,⟨⟨Z521,Z3505,Z521,Z521⟩,⟨(R Z1290 u25 25),Z4064,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1958,(R Z2645 u123 123)⟩,⟨⟨Z682,Z3741,Z682,Z682⟩,⟨Z1457,Z4150,Z1457,Z1457⟩,Z2209,Z2812⟩,⟨⟨Z902,(R Z3908 u90 90),Z902,Z902⟩,Z1571,Z2332,(R (R Z3077 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3182 u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z3932,Z945,Z945⟩,(R Z1610 u64 64),Z2372⟩,⟨⟨(R u65 Z396 65),Z3331,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1118 7),Z4013,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1831 100),Z2478⟩,⟨⟨Z565,Z3572,Z565,Z565⟩,⟨Z1376,Z4088,Z1376,Z1376⟩,Z2011,Z2682⟩,⟨⟨Z746,Z3806,Z746,Z746⟩,Z1493,Z2252,(R Z2855 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3211,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,Z3950,Z980,Z980⟩,Z1636,Z2390⟩,⟨⟨Z451,Z3385,Z451,Z451⟩,⟨Z1158,(R Z4032 u90 90),Z1158,Z1158⟩,(R u53 Z1860 53),Z2570⟩,⟨⟨(R Z602 u5 5),Z3614,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1392,Z4117,Z1392,Z1392⟩,(R u121 Z2104 121),(R u53 (R Z2723 u49 49) 53)⟩,⟨⟨Z787,Z3862,Z787,Z787⟩,Z1534,Z2268,Z2893⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3262 u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u53 Z1019 53),Z3968,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1720 100),Z2418⟩,⟨⟨Z493,Z3443,Z493,Z493⟩,⟨Z1210,(R Z4050 u90 90),Z1210,Z1210⟩,(R u6 Z1925 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3708,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1425 u90 90),Z4136,(R Z1425 u90 90),(R Z1425 u90 90)⟩,(R Z2166 u122 122),Z2793⟩,⟨⟨Z849,Z3896,Z849,Z849⟩,Z1553,Z2309,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3306,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z3987,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1769 u36 36),Z2446⟩,⟨⟨Z526,Z3512,Z526,Z526⟩,⟨Z1339,Z4069,Z1339,Z1339⟩,(R u7 Z1968 7),Z2649⟩,⟨⟨(R u7 Z700 7),Z3759,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1466,Z4155,Z1466,Z1466⟩,(R Z2220 u123 123),(R u53 Z2817 53)⟩,⟨⟨Z911,Z3912,Z911,Z911⟩,Z1576,Z2342,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3103 u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,Z3919,Z924,Z924⟩,Z1583,Z2359⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3315,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z3997,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1778 100),(R Z2458 u64 64)⟩,⟨⟨Z537,Z3525,Z537,Z537⟩,⟨Z1350,Z4075,Z1350,Z1350⟩,(R u71 Z1988 71),Z2658⟩,⟨⟨(R u71 Z720 71),Z3776,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1478,Z4164,Z1478,Z1478⟩,Z2226,Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3193,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z3937,Z951,Z951⟩,Z1617,Z2379⟩,⟨⟨(R u65 Z408 65),Z3341,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4019,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1837 100),Z2486⟩,⟨⟨Z576,Z3579,Z576,Z576⟩,⟨Z1381,Z4094,Z1381,Z1381⟩,(R u100 Z2038 100),Z2688⟩,⟨⟨Z758,Z3827,Z758,Z758⟩,Z1506,(R u100 Z2257 100),Z2875⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3236 u59 59) u64 64),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z991,Z3957,Z991,Z991⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨(R Z472 u90 90),Z3422,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1176,Z4038,Z1176,Z1176⟩,Z1883,Z2583⟩,⟨⟨Z616,Z3619,Z616,Z616⟩,⟨Z1407,Z4123,Z1407,Z1407⟩,Z2117,(R u53 Z2755 53)⟩,⟨⟨(R u65 Z821 65),Z3873,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1539,Z2285,Z2907⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3294,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z3975,Z1041,Z1041⟩,(R u100 Z1730 100),Z2424⟩,⟨⟨Z504,Z3467,Z504,Z504⟩,⟨(R u121 Z1255 121),(R Z4056 u90 90),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1944 70),Z2627⟩,⟨⟨(R u70 Z668 70),Z3721,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1436,Z4141,Z1436,Z1436⟩,Z2179,(R Z2801 u117 117)⟩,⟨⟨Z878,Z3901,Z878,Z878⟩,Z1563,Z2325,(R u58 (R u57 Z2952 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3138 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z3923,Z929,Z929⟩,Z1587,Z2363⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3319,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4001,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2462⟩,⟨⟨Z553,Z3545,Z553,Z553⟩,⟨Z1365,Z4080,Z1365,Z1365⟩,(R u71 Z1997 71),Z2674⟩,⟨⟨(R u71 Z727 71),Z3787,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2233,Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3200,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z972,Z3943,Z972,Z972⟩,Z1621,Z2383⟩,⟨⟨Z417,Z3373,Z417,Z417⟩,⟨(R u71 Z1146 71),Z4024,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1846 100),(R u121 Z2523 121)⟩,⟨⟨Z580,Z3595,Z580,Z580⟩,⟨Z1385,Z4099,Z1385,Z1385⟩,(R u100 Z2054 100),(R u100 Z2692 100)⟩,⟨⟨Z771,Z3831,Z771,Z771⟩,Z1511,Z2261,Z2882⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3246,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z3961,Z998,Z998⟩,(R u65 Z1679 65),Z2409⟩,⟨⟨Z477,Z3432,Z477,Z477⟩,⟨Z1186,Z4042,Z1186,Z1186⟩,(R (R Z1904 u69 69) u117 117),(R Z2591 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3670,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1411,Z4128,Z1411,Z1411⟩,Z2148,(R u53 Z2761 53)⟩,⟨⟨(R u65 Z830 65),Z3881,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,(R (R Z2301 u41 41) u61 61),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3299,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3979,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1744,Z2430⟩,⟨⟨Z513,Z3500,Z513,Z513⟩,⟨(R u121 Z1261 121),(R Z4061 u90 90),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1950 70),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3735,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4146,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R Z2195 u59 59),(R u53 Z2807 53)⟩,⟨⟨(R Z897 u90 90),Z3905,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1567,Z2329,(R u58 (R u57 Z2956 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3155 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z3927,Z937,Z937⟩,Z1599,Z2368⟩,⟨⟨Z368,Z3324,Z368,Z368⟩,⟨Z1105,Z4009,Z1105,Z1105⟩,(R u100 Z1827 100),Z2468⟩,⟨⟨Z560,Z3564,Z560,Z560⟩,⟨(R Z1373 u123 123),Z4084,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2003 71),Z2678⟩,⟨⟨Z735,Z3801,Z735,Z735⟩,Z1486,Z2242,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3207 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z3947 u90 90),Z976,Z976⟩,Z1628,Z2387⟩,⟨⟨Z433,Z3380,Z433,Z433⟩,⟨(R u71 Z1153 71),Z4029,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1850 100),Z2541⟩,⟨⟨Z596,Z3603,Z596,Z596⟩,⟨Z1389,Z4114,Z1389,Z1389⟩,(R u121 Z2098 121),(R u53 Z2716 53)⟩,⟨⟨Z778,Z3859,Z778,Z778⟩,Z1523,Z2265,Z2887⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3258 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z3965,Z1004,Z1004⟩,(R u65 Z1685 65),Z2414⟩,⟨⟨Z484,Z3437,Z484,Z484⟩,⟨Z1198,Z4047,Z1198,Z1198⟩,(R u6 Z1915 6),Z2613⟩,⟨⟨Z633,Z3686,Z633,Z633⟩,⟨(R Z1422 u90 90),Z4132,(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2156,Z2790⟩,⟨⟨Z840,Z3885,Z840,Z840⟩,Z1549,Z2305,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3303,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),(R Z3984 u90 90),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,Z2434⟩,⟨⟨Z522,Z3508,Z522,Z522⟩,⟨Z1322,Z4066,Z1322,Z1322⟩,(R u7 Z1962 7),(R Z2646 u123 123)⟩,⟨⟨Z686,Z3742,Z686,Z686⟩,⟨Z1460,Z4151,Z1460,Z1460⟩,Z2214,Z2813⟩,⟨⟨Z903,Z3909,Z903,Z903⟩,Z1572,Z2333,Z3095⟩⟩⟩,⟨⟨⟨⟨Z35,Z3186,Z35,Z35⟩,⟨Z947,Z3933,Z947,Z947⟩,(R Z1612 u64 64),Z2374⟩,⟨⟨(R u65 Z399 65),Z3333,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1120 7),Z4015,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1833 100),Z2482⟩,⟨⟨Z567,Z3574,Z567,Z567⟩,⟨Z1377,Z4089,Z1377,Z1377⟩,Z2019,(R u100 Z2683 100)⟩,⟨⟨Z749,Z3809,Z749,Z749⟩,Z1494,Z2253,(R Z2856 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z984,Z3951,Z984,Z984⟩,Z1637,Z2392⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨Z1163,Z4033,Z1163,Z1163⟩,(R u53 Z1866 53),Z2571⟩,⟨⟨Z609,Z3615,Z609,Z609⟩,⟨Z1393,Z4119,Z1393,Z1393⟩,(R u121 Z2106 121),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z789,Z3863,Z789,Z789⟩,Z1535,(R u100 Z2269 100),Z2896⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3263 u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u53 Z1022 53),Z3971,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u100 Z1721 100),Z2419⟩,⟨⟨Z495,Z3445,Z495,Z495⟩,⟨Z1212,(R Z4052 u90 90),Z1212,Z1212⟩,(R u70 Z1935 70),(R Z2619 u59 59)⟩,⟨⟨Z656,Z3710,Z656,Z656⟩,⟨(R Z1427 u90 90),Z4137,(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R Z2167 u122 122),Z2794⟩,⟨⟨Z856,Z3897,Z856,Z856⟩,Z1559,Z2311,(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3307,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z3989,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1773 100),Z2448⟩,⟨⟨Z527,Z3515,Z527,Z527⟩,⟨(R (R Z1344 u25 25) u59 59),Z4070,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u7 Z1971 7),Z2651⟩,⟨⟨(R u7 Z703 7),Z3760,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1468,Z4156,Z1468,Z1468⟩,(R Z2221 u123 123),(R u53 Z2818 53)⟩,⟨⟨Z913,Z3913,Z913,Z913⟩,Z1578,Z2354,(R (R Z3099 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3104 u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z3920,Z925,Z925⟩,Z1584,Z2360⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3316,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z3998,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1780 100),(R Z2459 u64 64)⟩,⟨⟨Z550,Z3527,Z550,Z550⟩,⟨Z1351,Z4076,Z1351,Z1351⟩,(R u71 Z1991 71),Z2660⟩,⟨⟨(R u71 Z721 71),Z3778,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1479,Z4165,Z1479,Z1479⟩,Z2227,Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3194,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z957,Z3938,Z957,Z957⟩,Z1618,Z2380⟩,⟨⟨(R u65 Z409 65),Z3351,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1139 71),Z4021,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1839 100),Z2487⟩,⟨⟨Z577,Z3589,Z577,Z577⟩,⟨Z1382,Z4095,Z1382,Z1382⟩,(R u100 Z2042 100),(R u100 Z2689 100)⟩,⟨⟨Z760,Z3828,Z760,Z760⟩,Z1507,(R u100 Z2258 100),Z2878⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z3237 u59 59) u61 61),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z992,Z3958,Z992,Z992⟩,(R u65 Z1670 65),Z2398⟩,⟨⟨(R Z473 u90 90),Z3424,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨Z1178,Z4039,Z1178,Z1178⟩,Z1889,Z2586⟩,⟨⟨Z618,Z3620,Z618,Z618⟩,⟨Z1408,Z4124,Z1408,Z1408⟩,(R u58 Z2136 58),(R u53 Z2756 53)⟩,⟨⟨(R u65 Z824 65),Z3874,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1540,Z2291,Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3295,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3976,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1731 100),Z2425⟩,⟨⟨Z506,Z3469,Z506,Z506⟩,⟨(R u121 Z1257 121),(R Z4057 u90 90),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1946 70),Z2632⟩,⟨⟨(R u70 Z670 70),Z3722,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1442,Z4143,Z1442,Z1442⟩,(R (R Z2191 u41 41) u59 59),(R Z2802 u117 117)⟩,⟨⟨Z884,Z3902,Z884,Z884⟩,Z1564,Z2326,(R u58 (R u57 Z2953 57) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3143 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z3924,Z931,Z931⟩,Z1589,Z2365⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3320,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4002,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,Z2464⟩,⟨⟨Z555,Z3546,Z555,Z555⟩,⟨(R Z1370 u123 123),Z4081,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1999 71),Z2675⟩,⟨⟨(R u71 Z729 71),Z3789,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,Z2235,Z2840⟩⟩,⟨⟨⟨Z88,Z3204,Z88,Z88⟩,⟨Z973,Z3944,Z973,Z973⟩,Z1623,Z2384⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u71 Z1148 71),Z4025,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1847 100),(R u121 Z2528 121)⟩,⟨⟨Z583,Z3596,Z583,Z583⟩,⟨Z1386,Z4100,Z1386,Z1386⟩,Z2061,(R u100 Z2693 100)⟩,⟨⟨Z772,Z3832,Z772,Z772⟩,Z1516,Z2262,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z3962,Z1001,Z1001⟩,(R u65 Z1681 65),Z2410⟩,⟨⟨Z478,Z3433,Z478,Z478⟩,⟨Z1187,Z4044,Z1187,Z1187⟩,Z1905,(R Z2592 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3680,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1419,Z4129,Z1419,Z1419⟩,Z2150,Z2765⟩,⟨⟨(R u65 Z832 65),Z3882,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1545,(R (R Z2302 u41 41) u61 61),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3300,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z3980,Z1057,Z1057⟩,Z1746,Z2431⟩,⟨⟨Z516,Z3501,Z516,Z516⟩,⟨(R Z1263 u90 90),(R Z4062 u90 90),(R Z1263 u90 90),(R Z1263 u90 90)⟩,(R u70 Z1951 70),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3737,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4147,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R Z2196 u41 41) u59 59),(R u53 Z2808 53)⟩,⟨⟨Z898,Z3906,Z898,Z898⟩,Z1569,Z2330,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z3928,Z939,Z939⟩,Z1601,Z2369⟩,⟨⟨(R u1 Z379 1),Z3327,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z4010,Z1110,Z1110⟩,(R u100 Z1828 100),Z2469⟩,⟨⟨Z561,Z3566,Z561,Z561⟩,⟨(R Z1374 u123 123),Z4086,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2004 71),(R u100 Z2679 100)⟩,⟨⟨Z739,Z3803,Z739,Z739⟩,Z1488,Z2250,(R Z2853 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3209 u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R Z3948 u90 90),Z977,Z977⟩,Z1634,Z2388⟩,⟨⟨Z434,Z3382,Z434,Z434⟩,⟨(R u71 Z1155 71),Z4030,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1851 100),(R Z2564 u49 49)⟩,⟨⟨Z599,Z3611,Z599,Z599⟩,⟨Z1390,Z4115,Z1390,Z1390⟩,(R u121 Z2100 121),(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩,⟨⟨Z784,Z3860,Z784,Z784⟩,(R Z1528 u90 90),(R u100 Z2266 100),Z2888⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3259 u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1009,Z3966,Z1009,Z1009⟩,Z1687,Z2415⟩,⟨⟨Z487,Z3439,Z487,Z487⟩,⟨Z1200,(R Z4048 u90 90),Z1200,Z1200⟩,(R u6 Z1920 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3689,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1423 u90 90),Z4133,(R Z1423 u90 90),(R Z1423 u90 90)⟩,Z2161,Z2791⟩,⟨⟨Z845,Z3886,Z845,Z845⟩,Z1550,Z2306,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3304,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z3985,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2435⟩,⟨⟨Z524,Z3509,Z524,Z524⟩,⟨Z1328,Z4067,Z1328,Z1328⟩,(R u7 Z1965 7),Z2647⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1462,Z4152,Z1462,Z1462⟩,(R Z2217 u123 123),Z2814⟩,⟨⟨Z905,Z3910,Z905,Z905⟩,Z1573,Z2335,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3187,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z948,Z3934,Z948,Z948⟩,(R Z1613 u64 64),Z2376⟩,⟨⟨(R u65 Z402 65),Z3335,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1122 7),(R Z4016 u90 90),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1834 100),Z2483⟩,⟨⟨Z569,Z3575,Z569,Z569⟩,⟨Z1378,Z4091,Z1378,Z1378⟩,Z2025,Z2684⟩,⟨⟨Z751,Z3817,Z751,Z751⟩,Z1496,(R u100 Z2254 100),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z985,Z3952,Z985,Z985⟩,Z1638,Z2393⟩,⟨⟨Z460,Z3388,Z460,Z460⟩,⟨Z1170,Z4034,Z1170,Z1170⟩,(R u53 Z1869 53),Z2573⟩,⟨⟨Z610,Z3616,Z610,Z610⟩,⟨Z1394,Z4120,Z1394,Z1394⟩,(R u121 Z2107 121),(R (R u53 (R Z2726 u49 49) 53) u61 61)⟩,⟨⟨Z790,Z3864,Z790,Z790⟩,Z1536,Z2272,Z2899⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3291,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z3972,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1722 100),Z2420⟩,⟨⟨Z500,Z3446,Z500,Z500⟩,⟨Z1213,(R Z4053 u90 90),Z1213,Z1213⟩,(R u70 Z1938 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3716,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1428,Z4138,Z1428,Z1428⟩,(R Z2168 u122 122),Z2796⟩,⟨⟨Z858,Z3898,Z858,Z858⟩,Z1560,Z2315,(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3308,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z3993,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1774 100),Z2450⟩,⟨⟨Z528,Z3517,Z528,Z528⟩,⟨(R (R Z1345 u25 25) u59 59),Z4071,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u7 Z1976 7),Z2652⟩,⟨⟨Z709,Z3762,Z709,Z709⟩,⟨Z1475,Z4157,Z1475,Z1475⟩,(R Z2222 u123 123),(R u53 Z2819 53)⟩,⟨⟨Z916,Z3914,Z916,Z916⟩,Z1579,Z2356,(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2195203 ok2195203)
