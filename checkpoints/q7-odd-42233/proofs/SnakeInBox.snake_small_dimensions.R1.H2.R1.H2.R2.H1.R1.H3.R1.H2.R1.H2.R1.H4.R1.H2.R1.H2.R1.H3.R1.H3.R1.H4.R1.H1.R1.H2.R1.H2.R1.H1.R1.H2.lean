import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (lf 155655) (lf 12416524441) (lf 9150666052579048063144) (lf 16912539772)) (node (lf 401425) (lf 8412670172895966150788) (lf 679987) (lf 116561118134336)) (node (lf 3422855203) (lf 16040714443) (lf 3244303) (lf 3422855203)) (node (lf 12685025453) (lf 121510733455565) (lf 3408249) (lf 12685025453))) (node (node (lf 565253) (lf 35738221977629) (lf 62129722662989) (lf 15301640209)) (node (lf 117108525703317) (lf 7896134315035445444742) (lf 2039929) (lf 136352864600136)) (node (lf 8412526037914533249156) (lf 6107586627) (lf 3391797) (lf 8412526037914533249156)) (node (lf 62126769446959) (lf 14967038111) (lf 57349) (lf 62126769446959))) (node (node (lf 368657) (lf 11806208975238779568160) (lf 62129856897071) (lf 116558433779736)) (node (lf 828750302635262088) (lf 58829979639883) (lf 17249050813) (lf 138552827412566)) (node (lf 8486285992611741450374) (lf 991319) (lf 3342667) (lf 8486285992611741450374)) (node (lf 31339638579237) (lf 128108474179749) (lf 1089642) (lf 31339638579237))) (node (node (lf 647185) (lf 1613893) (lf 1657386792527724592) (lf 11275157544)) (node (lf 12684861589) (lf 14027432133) (lf 3162371) (lf 16107044970)) (node (lf 8560118009301034123400) (lf 104576584825608357357961290) (lf 3359083) (lf 8560118009301034123400)) (node (lf 35737953542169) (lf 132506789404901) (lf 14227767303) (lf 35737953542169)))) (node (node (node (lf 9518817198302440767492) (lf 101716973658265) (lf 109412288176133265261609034) (lf 11275477032)) (node (lf 1450129) (lf 56630687948871) (lf 2040021) (lf 126456722931776)) (node (lf 11476983971) (lf 1712209) (lf 3227941) (lf 11476983971)) (node (lf 3288719403) (lf 139103053766813) (lf 3506553) (lf 3288719403))) (node (node (lf 1613957) (lf 12953559221) (lf 68726792429645) (lf 868369)) (node (lf 10268893331) (lf 114912455614661) (lf 16712016057) (lf 125358553464916)) (node (lf 56627600613411) (lf 14832804037) (lf 3326271) (lf 56627600613411)) (node (lf 91880723694654925561987088) (lf 1585318752055590944) (lf 12080685108) (lf 91880723694654925561987088))) (node (node (lf 630829) (lf 869298094524989600) (lf 132507192058031) (lf 126454038577176)) (node (lf 14698127515) (lf 120410416455883) (lf 2097374) (lf 131956025983066)) (node (lf 10920724715757726105608) (lf 8120885273) (lf 3318163) (lf 10920724715757726105608)) (node (lf 11363446580124630417428) (lf 13208400242012121219142) (lf 16644087928) (lf 11363446580124630417428))) (node (node (lf 1302673) (lf 55531042054213) (lf 9445818464107210014896) (lf 105565196386356)) (node (lf 14966595743) (lf 8707854109071898132676) (lf 3227907) (lf 138554572243056)) (node (lf 11745468587) (lf 122610245001371) (lf 3342701) (lf 11745468587)) (node (lf 66524279119897) (lf 132506789404841) (lf 14630469639) (lf 66524279119897)))) (node (node (node (lf 1204359) (lf 9150449853405299277976) (lf 62129722712165) (lf 12886089792)) (node (lf 10134659219) (lf 127007083520195) (lf 2072757) (lf 138551351017536)) (node (lf 55528357437477) (lf 114912858317001) (lf 3457321) (lf 55528357437477)) (node (lf 4228243499) (lf 6376087639) (lf 3375485) (lf 4228243499))) (node (node (lf 581639) (lf 12685058221) (lf 132507057823917) (lf 16643981329)) (node (lf 10671546515) (lf 114912455614601) (lf 8389615707) (lf 136353669906516)) (node (lf 11342766243) (lf 14899929286) (lf 3522881) (lf 11342766243)) (node (lf 132503030849709) (lf 7181492323) (lf 14362001413) (lf 132503030849709))) (node (node (lf 1679505) (lf 1597507) (lf 16040911023) (lf 138548666662936)) (node (lf 1946378261) (lf 119860593516738) (lf 17249050865) (lf 15301689444)) (node (lf 128104447402149) (lf 8120868937) (lf 3391845) (lf 128104447402149)) (node (lf 846777897163456660) (lf 131407277777063) (lf 11274616839) (lf 846777897163456660))) (node (node (lf 1433735) (lf 117111478853827) (lf 1007735) (lf 119858847760436)) (node (lf 1318945) (lf 6375989319) (lf 3547567) (lf 1318945)) (node (lf 3288703019) (lf 122060489179290) (lf 3441009) (lf 3288703019)) (node (lf 66524279021593) (lf 132506789388489) (lf 15436144742) (lf 66524279021593)))) (node (node (node (lf 1597587) (lf 12617859226) (lf 59930565189677) (lf 14228267092)) (node (lf 29138736029715) (lf 118211393151171) (lf 1135043460841767092) (lf 125357748158536)) (node (lf 95119098552483) (lf 1080978823360086160) (lf 3326251) (lf 95119098552483)) (node (lf 16040452267) (lf 14967070935) (lf 3473789) (lf 16040452267))) (node (node (lf 1630343) (lf 16980091037) (lf 1135037413527748780) (lf 92369177608216)) (node (lf 101715094462613) (lf 1044945627757707400) (lf 1711436586065690684) (lf 126458199326806)) (node (lf 11745419427) (lf 712789) (lf 3227975) (lf 11745419427)) (node (lf 106114751766697) (lf 1603340847750594596) (lf 15301910628) (lf 106114751766697))) (node (node (lf 1679533) (lf 13356277955) (lf 1657386792662171728) (lf 117659019165736)) (node (lf 12684861595) (lf 14027432139) (lf 17248952513) (lf 15435907174)) (node (lf 6789194545579406164104) (lf 598041) (lf 3408231) (lf 6789194545579406164104)) (node (lf 12349390998) (lf 130857454854310) (lf 12885426183) (lf 12349390998))) (node (node (lf 1695919) (lf 125908377215173) (lf 1007715) (lf 131953475846196)) (node (lf 864779649745649808) (lf 14966989007) (lf 3260685) (lf 864779649745649808)) (node (lf 11611234469) (lf 68725718605909) (lf 3391859) (lf 11611234469)) (node (lf 16711622837) (lf 136905372803241) (lf 16107233392) (lf 16711622837))))) (node (node (node (node (lf 286727) (lf 16711622825) (lf 8855486620552901755048) (lf 10200743953)) (node (lf 663569) (lf 1630279) (lf 13651140118577370775602) (lf 117660629778496)) (node (lf 2886000675) (lf 14966972615) (lf 3293455) (lf 2886000675)) (node (lf 12684992677) (lf 139103053766869) (lf 3424633) (lf 12684992677))) (node (node (lf 1122437) (lf 68723839311925) (lf 62129722662957) (lf 15302008932)) (node (lf 117110136316053) (lf 8486430125394151096454) (lf 206716307161144) (lf 138551887888456)) (node (lf 8412526040113556504708) (lf 6107586579) (lf 3424565) (lf 8412526040113556504708)) (node (lf 62125695672361) (lf 1004422578034032798) (lf 10201636888) (lf 62125695672361))) (node (node (lf 630801) (lf 11806208975238511067168) (lf 61030076833871) (lf 117657945423896)) (node (lf 1269787) (lf 58829979607107) (lf 17248936159) (lf 125358956118106)) (node (lf 1384489) (lf 712729) (lf 3473751) (lf 1384489)) (node (lf 33538661834789) (lf 1062977070777794724) (lf 16107044869) (lf 33538661834789))) (node (node (lf 253959) (lf 55530236715075) (lf 141303419347177) (lf 131952670539816)) (node (lf 14832607389) (lf 14832771277) (lf 3187075) (lf 16643981418)) (node (lf 8560118009301034107016) (lf 104576584825608357357961242) (lf 3391851) (lf 8560118009301034107016)) (node (lf 66524816023605) (lf 136904835916005) (lf 14228185172) (lf 66524816023605)))) (node (node (node (lf 1204357) (lf 136902151184553) (lf 109412288176133265261609002) (lf 12080021521)) (node (lf 1712273) (lf 98530627489893313900199942) (lf 2039989) (lf 12885770304)) (node (lf 93469629776035) (lf 7583965263) (lf 3162407) (lf 93469629776035)) (node (lf 3288719399) (lf 1135028616763637916) (lf 3539321) (lf 3288719399))) (node (node (lf 73735) (lf 12953559213) (lf 68726792429613) (lf 1187946)) (node (lf 10671562903) (lf 128106595147973) (lf 141303956185273) (lf 126458065109076)) (node (lf 56628003282983) (lf 120960574849172) (lf 3350935) (lf 56628003282983)) (node (lf 91882494582086001678942224) (lf 6913040483) (lf 12885991488) (lf 91882494582086001678942224))) (node (node (lf 9887797121271134814212) (lf 1153027620096901296) (lf 16175194319) (lf 10201415704)) (node (lf 14698143899) (lf 120410282221763) (lf 17181819102) (lf 136354072559706)) (node (lf 10920724719606218145800) (lf 696393) (lf 3490145) (lf 10920724719606218145800)) (node (lf 11363464596172608667668) (lf 13208400242012121219110) (lf 16912523388) (lf 11363464596172608667668))) (node (node (lf 1433745) (lf 55531042086981) (lf 8892402629997261095088) (lf 109963242962996)) (node (lf 10671579287) (lf 6376005711) (lf 3326211) (lf 138555109113976)) (node (lf 11611234467) (lf 122060556427466) (lf 3285391) (lf 11611234467)) (node (lf 35737953443865) (lf 136904835915977) (lf 15301640199) (lf 35737953443865)))) (node (node (node (lf 1335431) (lf 1540266) (lf 68727060930667) (lf 13422362641)) (node (lf 10403094675) (lf 118211393167559) (lf 1876181) (lf 116561655005256)) (node (lf 55528894308389) (lf 132505178579145) (lf 3522857) (lf 55528894308389)) (node (lf 11879702699) (lf 6376087631) (lf 3391869) (lf 11879702699))) (node (node (lf 1122439) (lf 12685058205) (lf 1135039063399366860) (lf 16644186232)) (node (lf 14429642899) (lf 128107132035269) (lf 8255266907) (lf 138552693194836)) (node (lf 11745435815) (lf 14899929238) (lf 3178821) (lf 11745435815)) (node (lf 106114751783081) (lf 6913024067) (lf 14362386518) (lf 106114751783081))) (node (node (lf 1286277) (lf 4765294659) (lf 1080995317645164718) (lf 98967321215016)) (node (lf 6241624093) (lf 5167996997) (lf 17249050817) (lf 131956697071716)) (node (lf 101716705222823) (lf 5704851481) (lf 3424613) (lf 101716705222823)) (node (lf 1507494) (lf 128108608413863) (lf 11275395112) (lf 1507494))) (node (node (lf 1695879) (lf 117111747289283) (lf 974947) (lf 125356405981236)) (node (lf 35736342732825) (lf 7449862223) (lf 3178765) (lf 35736342732825)) (node (lf 3020251173) (lf 1810525) (lf 3457393) (lf 3020251173)) (node (lf 12953526453) (lf 136904835899561) (lf 868359) (lf 12953526453)))) (node (node (node (lf 1597603) (lf 1392794) (lf 68726792478797) (lf 14362001425)) (node (lf 29139004497941) (lf 127007486173379) (lf 8121147495) (lf 126457259802696)) (node (lf 125905692598437) (lf 5839167571) (lf 3178801) (lf 125905692598437)) (node (lf 16040452263) (lf 14967070927) (lf 3506557) (lf 16040452263))) (node (node (lf 110512261243017) (lf 9298023808193998979228) (lf 1957999) (lf 98966247473176)) (node (lf 720660063086346376) (lf 1044949476249747592) (lf 1711436586065559612) (lf 14362165334)) (node (lf 127005338427555) (lf 5839167561) (lf 3342663) (lf 127005338427555)) (node (lf 3557187619) (lf 1603336999258325028) (lf 15435874309) (lf 3557187619))) (node (node (lf 918828892453732484) (lf 13624713411) (lf 1657386792662171696) (lf 119858042454056)) (node (lf 14832345243) (lf 13758980293) (lf 141304224686273) (lf 131956831289446)) (node (lf 8560118009301034123428) (lf 991257) (lf 3424615) (lf 8560118009301034123428)) (node (lf 1360022) (lf 127558852591782) (lf 12886007872) (lf 1360022))) (node (node (lf 927837191354318982) (lf 7822338331541218279556) (lf 1007667) (lf 136351522422836)) (node (lf 864779649745617040) (lf 16040730831) (lf 3293453) (lf 864779649745617040)) (node (lf 12684992683) (lf 8389369941) (lf 3424627) (lf 12684992683)) (node (lf 12953526441) (lf 132506789159081) (lf 16643981319) (lf 12953526441))))) (node (node (node (node (lf 548871) (lf 16711622809) (lf 9150634525732254580904) (lf 10201735192)) (node (lf 1187977) (lf 56630687899719) (lf 2072825) (lf 119859653066816)) (node (lf 11208532131) (lf 16040714439) (lf 3277083) (lf 11208532131)) (node (lf 15906349229) (lf 121510733455517) (lf 3449251) (lf 15906349229))) (node (node (lf 1220741) (lf 68723570810925) (lf 68727060930637) (lf 15435874321)) (node (lf 6641530511650192507012) (lf 8486466157489704943750) (lf 17249018089) (lf 117661971955796)) (node (lf 8412526040113757855876) (lf 1744981) (lf 3473717) (lf 8412526040113757855876)) (node (lf 62126769446957) (lf 6376104017) (lf 11275378728) (lf 62126769446957))) (node (node (lf 368645) (lf 11806208974138999439392) (lf 16175194343) (lf 119856968712216)) (node (lf 50029725442067) (lf 12175256455500821782594) (lf 17181819102) (lf 126458467762266)) (node (lf 26940786663461) (lf 8120885321) (lf 3359067) (lf 26940786663461)) (node (lf 11363464596172608782372) (lf 1892455) (lf 16107217008) (lf 11363464596172608782372))) (node (node (lf 647175) (lf 55531042021443) (lf 141303419314385) (lf 136350717116456)) (node (lf 1302559) (lf 14832738501) (lf 3195139) (lf 16912449642)) (node (lf 1400875) (lf 104576584816600607743361050) (lf 3441003) (lf 1400875)) (node (lf 31339638497305) (lf 136905372803303) (lf 14362001415) (lf 31339638497305)))) (node (node (node (lf 1335429) (lf 136902151184537) (lf 109412288167125515646877738) (lf 12080783412)) (node (lf 1204243) (lf 113812943986883) (lf 2072805) (lf 131954281152576)) (node (lf 1351717) (lf 7583965261) (lf 3227943) (lf 1351717)) (node (lf 4228259887) (lf 1135028616360984732) (lf 3187075) (lf 4228259887))) (node (node (lf 188423) (lf 12953559197) (lf 110016824868412175078228012) (lf 16107044881)) (node (lf 118208171548823) (lf 110514274869385) (lf 140754200363192) (lf 14227947604)) (node (lf 10846892702916925472774) (lf 103367511432038389123694614) (lf 3408193) (lf 10846892702916925472774)) (node (lf 97318524526761) (lf 7181475939) (lf 13422862408) (lf 97318524526761))) (node (node (lf 1286289) (lf 1153027620096835744) (lf 16175194287) (lf 131951596797976)) (node (lf 14698111123) (lf 120410416439491) (lf 1949918) (lf 138553095848026)) (node (lf 10920724719606218129416) (lf 991317) (lf 3514795) (lf 10920724719606218129416)) (node (lf 103916265447589) (lf 13208364209366475784230) (lf 139271) (lf 103916265447589))) (node (node (lf 1695889) (lf 97926090784102505085681668) (lf 9445818464107209818288) (lf 116560312827956)) (node (lf 14966579355) (lf 5302214727) (lf 3449251) (lf 14966579355)) (node (lf 11745452195) (lf 122060556427418) (lf 3375473) (lf 11745452195)) (node (lf 66524816023593) (lf 128108608430249) (lf 15301927012) (lf 66524816023593)))) (node (node (node (lf 1597575) (lf 1540250) (lf 62129722712109) (lf 13422960712)) (node (lf 10403111059) (lf 127007486189767) (lf 1876149) (lf 117661166649416)) (node (lf 55528894341157) (lf 941365585509941392) (lf 3162411) (lf 55528894341157)) (node (lf 11879702695) (lf 6376087583) (lf 3416479) (lf 11879702695))) (node (node (lf 1237127) (lf 16980091061) (lf 1135039063399366828) (lf 16912449553)) (node (lf 14429708439) (lf 1044949476249747652) (lf 2072701) (lf 119861129461846)) (node (lf 127005338443943) (lf 14430027926) (lf 3342661) (lf 127005338443943)) (node (lf 132503030849705) (lf 1876069) (lf 14630469637) (lf 132503030849705))) (node (node (lf 1417373) (lf 5033730115) (lf 1974385) (lf 105564391079976)) (node (lf 10805813403) (lf 6241755205) (lf 17249018097) (lf 136354743648356)) (node (lf 101716168335497) (lf 8120868889) (lf 3457381) (lf 101716168335497)) (node (lf 1507478) (lf 131407143297191) (lf 12080021511) (lf 1507478))) (node (node (lf 1433759) (lf 125907840311491) (lf 974931) (lf 126455917625396)) (node (lf 4362346521) (lf 14027448523) (lf 3195149) (lf 4362346521)) (node (lf 3288703013) (lf 6241869909) (lf 3482023) (lf 3288703013)) (node (lf 12416622761) (lf 128108474212521) (lf 1106026) (lf 12416622761)))) (node (node (node (lf 873787397950718084) (lf 1548349) (lf 68726792478765) (lf 14362484822)) (node (lf 46732801155093) (lf 127008023044291) (lf 8121147479) (lf 13422641224)) (node (lf 6641602578041397330052) (lf 6107603027) (lf 3211569) (lf 6641602578041397330052)) (node (lf 1071953480082866342) (lf 14967070879) (lf 3539325) (lf 1071953480082866342))) (node (node (lf 6198790635083801870468) (lf 174826577051678) (lf 62129856929895) (lf 105563317338136)) (node (lf 828746454143238280) (lf 1044949476249731208) (lf 14020088513050138345532) (lf 131955757547606)) (node (lf 15503515811) (lf 8120885333) (lf 3162443) (lf 15503515811)) (node (lf 3557187603) (lf 15906709733) (lf 15436128358) (lf 3557187603))) (node (node (lf 253969) (lf 13624729795) (lf 13577312605488510795824) (lf 125355600674856)) (node (lf 10805813397) (lf 14832738507) (lf 141303956250817) (lf 136354877866086)) (node (lf 8560081976655523119240) (lf 8120770585) (lf 3457383) (lf 8560081976655523119240)) (node (lf 1515577) (lf 1071984270166769830) (lf 13422362631) (lf 1515577))) (node (node (lf 139273) (lf 8412634141899923931268) (lf 811091) (lf 138550545711156)) (node (lf 2617548835) (lf 13893198023) (lf 3326221) (lf 2617548835)) (node (lf 15906218155) (lf 8389369933) (lf 3252619) (lf 15906218155)) (node (lf 12953526425) (lf 136904835670185) (lf 16644104312) (lf 12953526425))))) (node (node (node (node (lf 548883) (lf 136902151184565) (lf 9150666052578913616040) (lf 11274616849)) (node (lf 1319057) (lf 56630687883331) (lf 2040037) (lf 125357211287616)) (node (lf 11476967587) (lf 16040845519) (lf 3178789) (lf 11476967587)) (node (lf 8707709976289488486564) (lf 139103053766861) (lf 3473785) (lf 8707709976289488486564))) (node (node (lf 1351813) (lf 68723570810909) (lf 68727060930605) (lf 15436226662)) (node (lf 7822230220957683957892) (lf 1646665) (lf 17249018041) (lf 119860995244116)) (node (lf 1368103) (lf 5704818709) (lf 3309887) (lf 1368103)) (node (lf 62126769446953) (lf 6376005665) (lf 12080021509) (lf 62126769446953))) (node (node (lf 368669) (lf 141300197728441) (lf 132507192058063) (lf 125354526933016)) (node (lf 1270031589472165906) (lf 12175328513094859710530) (lf 2097390) (lf 14630600794)) (node (lf 10920724719606218145828) (lf 5839069209) (lf 3391835) (lf 10920724719606218145828)) (node (lf 11363464596172608782356) (lf 65428391780423) (lf 16643981317) (lf 11363464596172608782356))) (node (node (lf 9961593105864873607174) (lf 55530505183301) (lf 141303419314353) (lf 138549740404776)) (node (lf 10805829783) (lf 15906480325) (lf 3219847) (lf 136355548954736)) (node (lf 1342097980676988962) (lf 122610379350171) (lf 3457387) (lf 1342097980676988962)) (node (lf 66524279119913) (lf 132506789404873) (lf 14362402902) (lf 66524279119913)))) (node (node (node (lf 1597573) (lf 136901614182553) (lf 1941613) (lf 12885426193)) (node (lf 5570207763) (lf 118210990497987) (lf 2072789) (lf 136352327729216)) (node (lf 55528894275619) (lf 7583965257) (lf 3408169) (lf 55528894275619)) (node (lf 3154468903) (lf 1826911) (lf 3219847) (lf 3154468903))) (node (node (lf 319495) (lf 16980123837) (lf 132507057823949) (lf 16107315312)) (node (lf 14429659287) (lf 128107132035271) (lf 8389615723) (lf 131955623329876)) (node (lf 96218610196643) (lf 122609976533143) (lf 3473729) (lf 96218610196643)) (node (lf 106114751783085) (lf 6778806307) (lf 14228168788) (lf 106114751783085))) (node (node (lf 1417361) (lf 1153027619828400288) (lf 16040911055) (lf 136349643374616)) (node (lf 981871590655615122) (lf 113263389532354) (lf 17249050873) (lf 126459138850916)) (node (lf 97318121824421) (lf 696345) (lf 3375461) (lf 97318121824421)) (node (lf 12685090997) (lf 13208400238163494748198) (lf 10200743943) (lf 12685090997))) (node (node (lf 1302663) (lf 112713432342723) (lf 9445818464106941382832) (lf 117659824472116)) (node (lf 14966579351) (lf 7449731147) (lf 3482023) (lf 14966579351)) (node (lf 95669055742114) (lf 120960977551514) (lf 3408241) (lf 95669055742114)) (node (lf 66524816023577) (lf 136905372803301) (lf 15435874311) (lf 66524816023577)))) (node (node (node (lf 1335443) (lf 12617859226) (lf 68726792478821) (lf 14227767313)) (node (lf 1220629) (lf 127008023060679) (lf 1745077) (lf 119860189937736)) (node (lf 88253503491431971867082756) (lf 1080978823360118928) (lf 3309867) (lf 88253503491431971867082756)) (node (lf 11745452199) (lf 52232909938719) (lf 3441021) (lf 11745452199))) (node (node (lf 1368199) (lf 16980091053) (lf 1135039063399170220) (lf 16912621692)) (node (lf 7895918115861830975622) (lf 936859236700815496) (lf 1711436586065690716) (lf 125358687682646)) (node (lf 15503532199) (lf 122060220711062) (lf 3211591) (lf 15503532199)) (node (lf 132504104607919) (lf 1603340847750594628) (lf 15301640197) (lf 132504104607919))) (node (node (lf 1679517) (lf 5033746499) (lf 62129856716849) (lf 116559507521576)) (node (lf 10537361557) (lf 7315497029) (lf 17249018049) (lf 138553766936676)) (node (lf 128105521160359) (lf 991305) (lf 3359079) (lf 128105521160359)) (node (lf 12349390998) (lf 130857454854342) (lf 12080701492) (lf 12349390998))) (node (node (lf 1695903) (lf 117111747322053) (lf 974899) (lf 12080463924)) (node (lf 106113677910169) (lf 14027448519) (lf 3244301) (lf 106113677910169)) (node (lf 4094009381) (lf 8389369947) (lf 3359091) (lf 4094009381)) (node (lf 12416622745) (lf 136905372803273) (lf 16107044871) (lf 12416622745)))) (node (node (node (lf 303109) (lf 35738221977645) (lf 68727060930661) (lf 14630469649)) (node (lf 117108257235091) (lf 127008023109831) (lf 7986798679) (lf 131954818023496)) (node (lf 8412490009117514285188) (lf 6107619411) (lf 3244337) (lf 8412490009117514285188)) (node (lf 1450033) (lf 14967038159) (lf 3383707) (lf 1450033))) (node (node (lf 237585) (lf 1581121) (lf 62129856897103) (lf 109961363914776)) (node (lf 828750302635278472) (lf 1663051) (lf 1711436585126035516) (lf 136353804124246)) (node (lf 15503581351) (lf 712777) (lf 3244363) (lf 15503581351)) (node (lf 1482805) (lf 15638241477) (lf 868357) (lf 1482805))) (node (node (lf 385041) (lf 111063963566275) (lf 1657386792661942320) (lf 126455112319016)) (node (lf 14832378013) (lf 15906480331) (lf 1157563659344281792) (lf 138553901154406)) (node (lf 8560118005452542083208) (lf 1794139) (lf 3539303) (lf 8560118005452542083208)) (node (lf 35737953542185) (lf 130857387475110) (lf 13422878792) (lf 35737953542185))) (node (node (lf 270353) (lf 8412670170696942895236) (lf 811059) (lf 109964048269376)) (node (lf 2885984291) (lf 14966972619) (lf 3211535) (lf 2885984291)) (node (lf 11879686309) (lf 8389369885) (lf 3375481) (lf 11879686309)) (node (lf 16711688377) (lf 9150666052579048063176) (lf 16912449543) (lf 16711688377))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15ac15283ad076d16ce2d986e1082e1b4a2dec0ef016d16e613b82b68b5316b42d445b38826107c36845af816607522d6c34106b6190a2d5c3410b0916a635f83430c9d169633783410cf5167e01c803707bd1636083858c8b2b03d40f582448b1b05e408e411182221cba00ec5c5003916162d985948afb16bc2c6457b8b5616122bcc5cb0af915de2e4857a8ad717042bc45498b5a15da2a3c5a90ad514ae2de8548854b16e42a3407b8b4a14aa019c0230065009e01382a4807b008c01e4015802a01ea009c01300f50046008807a803b17e400e45958bce00722c6c5e3003916162ed801c8afb180400e457b8bfa00722bcc5f5003915de2ef801c8ad7175c00e45498be200722a3c5ed003914ae2e9801c80e301c400e406f80de007201cc039003900de01b801c806700cc00e407380e6007201ac0350039012e295804a801314ac00445298a5614a228cc52b0a31019e2a4806689d715ac27544e98afa13a2284c57d0a1114562c685148a17163428544838b0a120a2a2c5950af1140e2ca854689f3167c27c44fd8b3e1512241c57b090513e62bb848280cf140c033404b89fa012a27bc4f7009513ae27c804a801313ac00444e989d20022399c3ab0e651db61d587b88e5b083c3e3472983fa1eda18cc1dd0ed906ae01c872c835302040d54117810206a200fc01f022d04b6017812c851700c4145426d804209b218bc4af0e510a960bc87ce8117022c18c42a380720a92150c039054109fe01c82a2805300a413f431581160c520c4c08b062d029601280a4814f009405340fb810e03ea01ec033007905c60b88188816f00d405b427b805209ea092c027024903e604380f8828300dc0a0428180520a0213ec02904f9048e0138122823f009c08f4121804e048208ec02702391ea616d87a88ecf00a43b347dd81c60e343edc059047515d614f83de8acf15d42b347d980760302291c5850a45158e2ca85628faf05a40ce437f81da08520bec17d02dd089e1bf8227097513ee025854909f51f5625787d3882612e228ec3770d4d10d621a845889cb139400444e78352012c273851c8fa3087410947cf820e048a3e6c10904251f2e25887c986ee12da3e3c3fd095915b622c85578ada155a3e2c45b086b12e4218c5930add10be218842e886710cc02c84348e5712bc39547c3895e1ab23e0c13703a51efe09e81da8f7b091c0e947bb861e10f420984588f73126c251873f079d1ede05581d48af315e424147b589aa1d2a3d9c44d098d1ec626a84c68f5f0e842644525822614943c447ad8bfa01ea3d5c3ab075a1b62292c52503891ea612d82ce8e670f2439983b68f4f18ac3d2c4af082e12da3d1c1a708c1154e2c285528f43134426444e38756107c271479f812a08523cec3c90f3710ec2664799882e18aa3cbc4cf098915ce2ba85728f2b10443c9c3ad0771140628080668a9b134c264454b8a9a152a3c8c4af082612da393c727081514c600c80cd0a611e3e0b782128f1b0d0430e45838946107c2c1456d8b3e15b23c5c43d07620f2211ac23504251e16043808503ba07bc3c2478982261cba2adc5850ab51e1e05786048f0b18143c1c0af017d093e0448087049d1e06043808503ba07bc05f86048eff05bc10d477d834e116a3bdc4d509911de638f83b88eef04f41ed4531859e0dc2278c4f10a6112f625e86f98df2154a3bac30f08c1014602886268ee712bc3b9426784ce0eda3b9c4170971163e1d684f588220eda272c58f09c911be27a806680a3022c0448051009e1114237843908d51dc61cc84cc8edb0224043876c8df710ec263446f81160224268846e89e713cc02545838df6160a3b7c1370711138e13483b689c3138c270476d83c6093c308476b844612ea04ec09d038d1da623981130ed214941dc476988ee027408981e5039114f62c6853c8ecf096c16d82808ecb112409d83d8871307ec0e9438787120e1a3b1c29507ad1d860fe81d48ebf0f9c1ec475d871e1322399c7330a9d1d6e14283c88eb3033410d442f885e016a289c4f10a251d563aa84ba8eaf008400f873c8eab1be4291475387560f3a3a8c13707b11d3e2a8850e8e9b0a5c1eb45218b2a14822a8c5950aa113b627685828a2308bc10a44ef89de14423a5c445098d1d2609b81da8e8f07ec0ea474589761d0e2c085938b2a164a3a0c1f303a91cee39d85108a4b1554292473f8e6615fa2b8c5830b0a15c239ec3ab07751cee2ba85868a1b15f42864739824e076a39bc29706691cd614b83da8a7315f429c446f888a11ba38ec71d0a411cce2cf85568e6309a41dd472f87560ee20c4c18902cd1cb6228830500f51cae1d6841108151ca61d6841708111c9e2c885618b3e1582392c4d509891c8e093810a8e4305a410b471f8aa21c762ca85808abb15d42ae46ff8dfe002238dc3a109991c66066836c8aab13bc2aa471786621bb21c3c38700b513fe26784c889eb13fc02584e789ce13d238ac43d0795138627080088e27002402584e10b1a13ca388c16b04251c3e26784c68e1b08a410a470b883e1c2611184b88e0f0a5c1984705893e0f22381c28d0e030b3412f46ff80ce13942c784fe8dfb13fc03346fb896e1be627685968def080405f46f5815e0cd2379c49b09451bc61a083570d291bbe1a086b68ddb1bb41a683410d491bb635883390d7d) (q (ReplayFast.packedGroup 6 0xd3c0cd86490156029a20cc4190dfd0c6620f87c4851300c414442f783ce2082169c5bb0f9d07ee0fd8822849f0954169408785fa021a104c261056906a624f848906721aaa06bc2b905ee0af2053c04d0026004400a852a81231d8c0354089812a2112042c21503b603ac3cf80b680db05943e8406b809a004400a80130b3d01a610282010cb21274332405180261f92027c4a1091a123c35486ed0d2602bc19a804f05061ce43b6404f8d561f7c376404d809e18640268623090e0d34319404f809a124c311404d809e12240428637009e01b403580690112150402887870c0a1864026837b03ba083410786110c12088c0118113101e165a044c48b009d0216242804e80a3013c3cc882c809f18cc027849d0c3a126c3c08626809f013c3c3860500a20214247804c810b124402740518c66035c02784d30c22029c2c0855109a218bc3c3860500d601a403681f7040215043158608809f035c3c38605009e115426f81fd0c661e343c387b70c09013e31786370f32013c06b84d90c2218cc035806900da0d041ab824f0c3a18542a0878507f6211c304404f8c660ed4027849b00a1013e3cc863301ae136430880a70b02164c027860903da211c30683190f4d013e3c38605076a0224042804f0352080404881628353164c2a887870c0a0224042820902c62134086847881af18cc0d480d7049f0d34127484d896e0c661bd824f892e186206bc6370f3201ac034806d0a820c641278611108e18243c386050682187405780d6908f088c08988150b2e211c384855508e2161c251424f8f0e18140fe824e835306a4319462b8f2a18aa120c13103a506a61a6848f0c3106361208245031a06a2285c50b02591e1e3c3834f0c311e1e244878684d309a41bd811e875f0ebc07e83b8905b121431b478786b618ca3afc4450ebd1e061ad83570c0a1f7c30a40918122048a060c3ab0795029e25183410f010246044808502c604140b0408784ba09fa026c087010a013406080bf0122029a213c427034a116a179c10904350bae17582f308b11e063c081ef0f0e18720abc1db02ae075210cc0cd0431204620b83b8823f107c08f83b68def20b41204249819a0dba0e8c7bb06f615bc2c98790829f0c3c134845910220eda08fc5550b3212da06bc087010a1bda06ac0d501ae1c3206ac49500aa07cc0e881d30426085408480d5023e053c124484b81b2177a3f0c3210fc111fe2a9852308fe0eea133c42904cd20d6269871f88a2131a17fc4a30e3e163a070c2ff06d9029607080a4900f10f433b47e9899216f40ed400b8016201a14fc00b053d1f9600587e480e3002c038406f801601ba01ac00b006901ce0058072806f002c01b4039801600e22cfc00b0b3d10be005842e870f002c1c3405b8016016a173c2e704f9168e20f872e8047088c25f400f801600dc01a81da801b043c0dd81c88017003c006800b004620d4011800f001a002c1a783390b46161410287e88047003c006800b0afa003c006800b091215dc2d5835b0b461fa405781fd0045212626884c6908f12e423cc4790771211607580b6843f087c08a81ca908702d40ed484181de075241fc4890af920f622684cc90770a0c3b6483987be0cbc266483787aa0cda41ac34d0aed20ce26c874a9063069c11187c4905f12e4416c5930a591e4e26c84c680a710f422d402586f212c425d402380a6009401180bb81761e4c19943e987d20f62415c4dd07ee12b23fcc2250ff10bbe1778255058915fe27c857e905308bc109482783660672412c19f06121182411c13303b1208608987798ef2128a0a3c1a7028d1fa601280230fd11c1614283b10e09039e06080bd01ce03e22bdc4d70af5207e26b84c8903b13e42c842ff85fe0dba3c9c0e901f11c1621e87048dff04543c9443980ae015421c4289850e0a2437f481b843605ec11d4819842a05ec10d481788b215c4251418f831e040c0b348158446077c089880e90271df4408c5510add203e2a98523077211fe23f81c485a70b4c136442b844a10ac25c480d875e06ec2a2480b83f2074a404c39f038f113c2664099813206f40e3409b8446078429185530396071404d809908fe06ec1dc83bb085210ac13187128e2b0ec438a48078026005401a480586ba0d1c35f4803863a0d8a38ec71d038d200624484870d511ffe155825904f91e5608987948ffb00ac01785eb022605223fdc14d022618823fcc42709711fde12d82db04f903c6078854b075102760f2809c8feb0fac3a647f18fe20daa3f9c6e3075a1b523f8c0ed06dd1fbe09f83de8b9b1ee4324409381ae024c0524111885604422a0c60d0022005400985468a3b0dec28e42c783fa1eda004c2c70a82012c2e680088fdb004c2bb47eb8912178213cc27907851fa605780bc8fcf0f9c3a6429f827a0a7c3f2414d80fa02040a647e5802a004401b442188420c3422c47e385fe1ea23f0c32309d11f7e05787368f9f18942f7846e8f7302bc19947b7815e0752300c339067e1a4a2fec6b707221b0a2fcc671072219ba2fac5f503da078c32945f58caa079c33445f186ee1b2a2f6c39f074200522f3c2f906060aea2f1c6bb0d7a1ae4257843d0815177e07680ce8bb706640cd810a8baf04ec1ef408b85f2022a2e9c4b1095e1b1a2e5c3770d8d172621e84088b8b1eac20b83b68b83) (ReplayFast.packedGroup 6 0x76c3a087b1027e071c02847b1894208d426484cd09be112c30c4235899a066c0a0810904691e76118849b0f3a1eb61ad86488f4f13343cfc44d0896002a3cec7990efe20e43cc80b3027e20240054799846216b23c6c13f03a51dfe2278451056117b62f683368463126c24e81f703a607543db80ab01521ae409f813d00a2113c266839b0f1a08c411980cf0efd1e361098215019e01540b747878f66131c22582b08f0b0814101803c8aff126c1d8857e8f0708b4115805a8f0308e411b805a8eeb104435d4769875a1dcc20b8726809b131c2648199060e0042005c04d00150a7e026829e802701340094011809a004200ac04d002917b602685ec885f01342174387809a0e1a0d5c04d035500f6026803c80b7013402d4763811a19ec24a86d487bb0a541ee46ff809a01440088015002600e41ee469f84021e0a1c2c04d070a0e0402d462f83c61bca2bfc57f0de518ae1d688108c1308043db409983c202622d3c04d002a1fb22a0c04d07360e743d644c5898e18640ed44318862116218dc4df09910bf605981da84d31144266410188961312046c48b0cee122c134808d0cf2121433e84870ce6105c17e8307089a15041ce86710f96122c1348307011a19e42268541073a19c421d84850cfa121c3398417075a12bc2cc85910ace04040b2840a85fb122c04687b10cf109a6245808d063505ce09f83d882031224245866d02020e3c242867d095e1822080c48b090a19f4244837b0cd902360808173060e10ec24584850cfa122433684870ce60dec04687a508a216642a0856701da1cac0b2821a82e7122c242867d090e19cc244866d075a12bc134866b08aa036c31541018c5e023624584850cfa121c3398675013a11541478417075a12bc2d384890cda175417e837b0f4a047c16885970b32098413285530ab615cc2b385a301820f2422d83170e5604340808173024e0a0c0a282bf02ca042c12f801f0a8e141c04684e08c5f121c2458673075a121433e84af091219b4134866b0fea18ba082c105104e049231bc183042518ce0ff81d28c5f122c315c4890b7719b419c866e86371dec33c40db8e0e036a17ec489091619b418d831d0cde19c417ac39901b50b4640e84b681b7036c26641d180aa0e3206dc48506620ccc26481d101b6097417e84d7091602d41588199059e015c02c823b042507460d48331090e0b442d981d085a30cc417e825d05a10ac602680110015074615887b903a10ac624581a909ae036c244851d05ea165c2ad8283013a0ac435586af0f161ab217ac4b7096219c4011868485631ee42ad809d0b760eac3ce429387560eda147c679100e19d20e8c4870c8e0d3c400415b855a0ac417440db809a0ccc25284d70912121c242848b0bbe036c1b8836b01d602541b987dd02b60af4149828f05ea002a0adc4a7094a135c14181a9013a1224243848b02b61b3c36988010d320744368415b82b61abc23cc34b0d3d056e0ad86ab06961a6a0adc41f075611e41a5866d0d02008c2cb85990aa6156c40a85730b460f3c32b8775021a049c0cf815a88f319ac33f80230b2e156c3c5869c835311e40d4461d85ba0b3a17ac03305b305b410940db85b20dc41b580db05c60e3216cc2f505b206222efc76706e20dac06d82e5071911e624284a709121acc23c8485091203ee35983390d8103e609981d281bb03e407d80dd007602f20d4c61d098e1324183844d0bbe121410480ed01de06a40ea86278406086c08481408c4703bc30c45df890a13242ef83a10411187626384c9060e114c0cc819b035213241cc81db0426086c059884a8c2b0a4c1984209809a004c00a80110af106a60268489090a1b0424381d303b6080c2548205007a19442de834700321a8c15182b905760b84140409d88e611c42448487090a06a404e85df0d6e1a94360861506060c1c17c84c706f6135425286bd04d2082230ac1a9090a02742ef86c109121a9424386b708e611c426484cd09aa129421d830505f6184435e814f06f6082634a8209023d177e1cf8525899a0c14198409d8352122424285df094e027436086b308f31edc1a78650813b01342458487091211e40d485df09ae135425284a703a61854266847308e207540778051026616cc04e866f0cf219cc33687b7065e09a41bd803d023e19ac13082b8813b11dc24484870a4a1edc04e86550c7a1a1c3b48680813b122404e861d0cad027623887090b2e154c24387891002088c23b84710e12165c2a985230f120274323461d869e18e2292c6b70d061af432c8223083e077c29246158bbe129c24484c30c2a074c30cc19b00a1185630a80b50665185635281d5015618361a786428bbf122424384850916131c26485df0d6e1a94360866f0c1a066c308805101de075410182050cb21da43214051809a0142308c4170d751836026848b0bbe19bc24286c109121a9424386b70992131c0e981db0406081407786590fd2190c0088769089a16ca2efc4c90bbe181602683a10bda004c008800e8bbf13241cc84c70332066c10d821301b2177c04a81da88f306a42388489090e121435586b90dbe181423c84c9071e0e841cc837b014e1b1422681990b6612dc2c8860989fa200c061821a88f311e4302c1a90d72122435584c7094e0d3c3db86488b770d3c324447989121aac25381d303aa))) (q (ReplayFast.packedGroup 6 0x6720c3c195030d05460b481ae825f05a40a8818680f706cc0974029836200a41b583bf09121d9a014c1b1090a09f43f187f1043a06c427a807b0736004c15583bf050a12942ed8489030600a41fe8124855713543d9428589121a9203dc7e3049209842b5854700e615e425783990b0a0a1400e807b0dde104c37c85c084fb06c427a848505561d44388827c855709843f182490fe20e6c1cc82ab05670b6400942ab8ad6151c2bc8585095e0a1400e807b054a0eb408f837b107d01ee2b5801d082612bc03883e307e614ac229807b087a131c418857a850b0fbc1fb83e509aa0a942a4852b098e105c142849f08761cca097c12f0339075e2fa84a283630b6c1df80e1019610040d883fb0fee1274009844d02da04bc0da819c8363100407080cb05b60efc0eb84f5080a0aac15987cf0fda0e6c0d88351002506c607080c90fca11340b6821308da08ec0d88139033911b622684d908d910061df81d708020ffc15587cf01c2032c3f6839b10050b6e3a887e3049201c41cc87e484fb0dac1b682db0192016a0ebc3bf03ae0f9c13e83e70fee092424e844507321cfc2cf87e483af0efc07080cb019a075a38ec303060e0f7a0ebc2610fda0e641cd873f03ae004c228871c8217042c09d801283af15dc01b8035054a00742b5804f03ae0bfa393c4af08261c9c3e945db8992131c1cd85db08a51a961f183eb005105460a8819c8c23088c3e944f5892e13d2293c687082e1a2a27ac48b0c2112fe23a85cd09ea0edc2aa85510b3215bc25f86670dbe1ba43728691087a1df225fc773097e0dec35644f588ea173436786d70da6197434386d10a4e12bc21e81a709ea1a92413c5c50df21dca411c0130272042a308c3bf0c2220863e786ec8217042c00946a58ade116a300c6010d2b1a541a586a4900f201c360480581560ac205cc1d30172076a028c051100a0d2434a481d8826116a409c095006906be0d78186902304e40ed480786f61a9227bc4f7003d17b62f6865c8e3b01ac2cfc5d70b3d056638e84a2823304640ac480380161cd609981d303b6080439a47f588a204d41ef47ed899a0dac3d4c3010f51014632183450c7d002e008800b00a2076a3f4c64f069e1ac213ec7f704fa0b941b5446d836e11b23f2c39b073a1eaa3e7c39906611eb621e88308f57150400a876f802600442d544f58b9a15442c984b709e91d4638c836b0f52096c039473f855609641504735812a02da27ac6d70dca13d437446ef8b6612e2308c2ab04b200a2306c687044619ca2f6c1a70d0d17362d985cd0dad042e0b6810a8b9b1b9420886e88b7b1bc4350833f0d7d163e36b86e90b1e1b922abc7050aae1eea2d6c3b1079515d602786bf009e127c36e452786f61aa224ec39b06d511d63d586d107621b3a239c6ef0da911c6238833906861902238c60d0d49075e0ee81d687ab03ac10d41498226077c0a441fd809e030439f84a283b3104c257804f087a0ec41e4840b0ac61562070c0e10f520dba0e3c5270479013e24e83d5009e1adc250806989261bb2027c49d038e0f54337804f03b211143c9868300d2196426384d10d82079c3088846809f11d426683d5093a1af402781fd0eea1ada0fec04f093a0f5435e848d0aea1b02027c3d5093a07f402786c083fb11cc2cb849d07aa07f4238404f893a071c1ea866f00d219640f3834d0b5a0d5c0274473893a01a41ea8659038e19bc25084730aa61bb424986b702260ee2238c47109721f2c10e86b506fe0e6c11841fd896a11d41ea81d90942131c26f85ad03fa1e322bac4130d7511d61ea849d03b21144227823108ea1ca42d64475893a0f5435e847509921aec21d80690cb2071c33784a10d06137c3f4849b8f2a10444094475893a0f540ec8451089e08c407787bf07d303b410d837f02f705ec0b743d583b20d7611a82fd873e0bf42618605027e076c3cc832f0bad0bf62638235073e1144302423586ba08d426683d505f90d7626682690f9e1efc3ef85ed006e076a0ecc1d9093612741ae86b887bb1364264435d86b617320ecc1c7093619d424e86b908ea11c41c783a1073e0e6405386c503b21b7c1bb835b0c9202bc16386890ed6164427e83630186086c0cb81da86a3113442441d98936123c1a686aa80d3126c24e80690d7218243d640b182660e22037c20103b101a62ba849d026e0d440a187c100d2190c1ee83db0ea206ac058806f05220d721eec3ed06bb0d7434a4351826e076c00b83510aea050c3e080690b7a12743b786a5091e04dc1f484a106350d5609981da86a3127424d83510d7218241aa864886a304dc0ed849d06a21cd409b83ed07ba1f94228823101560d5432147e9891a1ada3f2c13706a20fb41ec40b18162076a1eec44f07b91cd61f681370e690d4624e857506a21a523cec3030999076605581d887d311141f445758f3a04dc421857508a20f7c0ed832f04d11f7e14e80388f9f02d43bf479d826e1e6642181db05fa1dfc01a829d07bd08d60598336838f071c3cc80b50e820e84250879d046a0c6a27bc50909ed08d605a81d503ea076c1d084cd046a1ec61d080b5106d1e760e38799074202d40ea81f503b601d426684450282073c3e64575827a004c22785748463005400880130b09071e3ce81db0462126c0e387ad094204fc028839f0b51071e3ce81d503ea) (q (ReplayFast.packedGroup 6 0xf7a045c4890e3e05a4119840708a2022c3fa825d06de0324247843309be0ba43c181b3025e016a0b4c38507020e0c1b38169042e137a119c233053709a4266844f06a2002a14cc6e30daa105c3754233873a0a6a0fcc6e70da61b8433c8663075a0bda0bbc1df0c7100561cd839d0029054625787ac827b183417a40e38aa6168a019c011002a00ca039c4af087a10d201bc037073a032c2b6881f099e013410a821b02ee0424405404d81960f6a01bc10d006e0f9426a82ab0532111437f4037821a08cc0398037003203340718759042a0e6c026800b099e1e340fc82e480e71efc09e877f03a60f6425584c6806f043401b8073073605440054037821a00dc14dc39b001611440b94233821a135c40f871f0736002a0a7c01b00260a8422885d680e704341f583e301c604341348073002a01ac11980d30afa007421d856b075a053a039c10d089e01cc30287970bbd038e0868269002e033438c801106e2113c164879701c500de0868037053609a400a429b889e0a6c1eb42e580ae1f7417243db80ea07421d2c76500250e361b482cb042d0866181830707ad07461d2821a8073033401c871882ef1f741b6405780ae1f6a071c1d1071a05bc0718218807305dc2984037806e00e41ed460585361c0201ac015002600d22edc2030f810b6e1ed861907ad0a1610180f883030a14109821b03020b6a0c2c185042516fe1d8840a886f10dc0c240898112086a296c3f300b50a0638c816d02d20a0403842f58b9a14b4369410d821a0e643bd82f488df16fc2f9862908dd16de2db85eb0c4211ba01ac039006a0cda0dac1b5026605822e2c4170ced0d661ac8693069e18fa1acc34b06b219022ddc2bb05720b840c4452f86e218741b6442b885619e2092c183024906160c2823a85df08143db410d821a0bbc26e82ab053215b400542ef821a135c17784c9098e0e6c30c86328a5b1b3c343865d0dae1b440d384af087a1f1221bc05700aa10da086c48b02190ece21e86e4874b20640b74287893e0a1c1d9410d890e0432011c223048a14b429785930ae6008c1d2845c8adb0e74264410d890a043222cc43d061e15b438241a18f46116421e866082c7068422d410d8b7606a42ed810d095e0ce435d410d8bb6043419c86b6821b176c2e28605100e1ae434186bd0d2a1dac1d5841f0b2e166408f88150aa615cc13086590b460d3c1fe810d0c8600ec1078163104a0af2302c3390bb702742e286ab0d521abc3e1841f0d021c2c2cb855b102a195c10181d3024e1c5435645c983aa189c0ed45c58556135414c877b073a002a2e0c4d907ba1ecc2a045a7841a20aa119c011002a08ca2bec011002a004c2a44233802615f2116c43d0d59048e21181150e5d009e013812281ab08cc06a4105845a0ffa013c0270209167e027881683af013c0eb4583895e18422bdc0750e69056602781588a8f013c3bc43e980ea0fa227fc39f0c090fbe25783ee89eb12bc3b442ff809e0bfa17bc04f05ed12fe0278582894707dc3db429f827e0a7a24ec04f094501462508050893701fc0408244829f10440a744318d6e19bc341865909361aea215c673082219da20cc6530efa19a218cc431096d034e00880d285df08c420c42dd8342110418c42d584da0c3423042a58ce60eac33a423180ee01d42294229876217220bbc2dd06e100862a885930ac60082069c013002a0a92010c4af0f4a17143b984170c56008416a821d01a605dc10984f302ca14f420582ef0819029e21d844d014e004c00880150462152411482a488330e7426544058aba15cc22080c10316116a201c2c905960a8a200c3410d710ffe064821487e705a410943ef88321be42154351819620641a843c186b6180a1dfc031005e0f3a135c26b08520eda18bc1130c5509f62b185930f4a09f418b40a9815200d21d9c3b307910d461c2836c85cb0b3c12442db819208ea16cc3990b790b36109821502de03341b4825f00e10a661cd8100850b086c0ce80cb00250a061b6836b01920b2c02d427d86e60afc1b54275819a1c6440c821506e20e1407182dd071909be381807284b700442d3411d8c6e0472112c22509750966166801483a301640e841b1869a06c211bc183047506b61b880cd02d605a401c8299002a032c1b84029835a096427f8237077e00a417287ff1041096611b83bf035a177a125c68f044619ea0c3c187028108de194802884530eac3ad42178f06085a0d6c02904520e1c0d6836707360e7411b8014830f065c0c34237846e1c82114c02905ca08a41c680e306ce0852114c1210051081e40a8596835b00a41728121077e0a02090c36710320e12014c02904b606b4242836b0052096c1b780c90fe209640d6812107360e6400a848910060efc130820704de0fac02d84bf02d21f42103c40302a3129438f41218052096c1b780c90fe209640d6839b0732135c00a82070e3e122409083fd0c01048613a801b0242100c1378150840f08a410382130326092a13ac3c104ea05463c1815100b509ce0b4805a84b306b4014825b0fe20e6c1558014835b00a412d81ad06d506c61ab8692835f19b40898656835b00a412d87f104b20e6c1cc8015077e06b4376827107fe1fd420341ad8052096c1b780c907321fc41cd801504b211343f786ed077e11341388273080a016c0d681690266) (ReplayFast.packedGroup 6 0x1ad2066c6c30d9a105c36340cb8226107c40740c98e5e116c1d78175028a13da060c51d0d9a0dd435940ad8a42151440681cb037a138411084f2814b03bc049c0110745021e37386dd0e2a1b8a00ec51702cd004e28a81708023004401b8012802b1ec44214013803a00540098524809b0f841eb403986b60d343204035815a0cca00ec015003a004c01c80350196013400d852e80e7013c2d686e480e305e40b7406b834a105422d4021882a068c22d401d802200dc03a80790026007426482a10999007600e80130992133422684de803b004c26484c100420fcc1c34013802200dc009401580221bb2009c01107321bb2008c015070a00441048012802b00441b6801301a61334008c49702420e6c1ce801500220064009848f003a03341248215059e0c4c16f846d00ad005624b839d07360e6424487ab002611343c98015003a09c40388013089a0e6c247816d0272060200ac39d07360e64244806b0a820054039406b892601aa03dc201007606d2035c121002611343c9832b00d6024c052821480d7123c050806b10360852035c0a1073a0e6c009848f003a0da4035807b00e20acc11b882280f712242478399010e0da403d825e810f1b8c33d86d50dd60a6412586dd0ee6165c2a987890af6199203dc28308ea12241cc8575091e0e741cd835f100602e42fa8127093a16042c3855d079e18940ad406b810e1d7c09d80708067107c33c40298da6191c32e85ed0b2a1a1a013c2310999004e24b801280430a041094013804200742448027070a0e041c18329099a00cc00982750992137c3c180290426114c0b5826e8027113c0c480128067032c40c402780420dac1b684cd0f52009c049832a804f00841b680cb099a0dac18086190f520572009c2690356004c01982b68043124c24b8489004e1b8c36a86e7075a0084130806b06e60e0c37584af023d01ae01087e3003a09dc13882610912009c37180e10daa0e741cd8249019215dc02d82b3043a1e040c186eb0216209a010c1210912009c33d86e30daa1b9c1d683990d7e1504318801d054e0c941af848f0dd601ac21d8451033215d436e83ef0042084c2ac856f043a0a1c0608421104e13d4136818f0a3214d2035c4890daa1b9c20886eb02d201ac0a784890dba10f41cc85750daa10442a08169075a18c41ce839b06be04142bb802102da0acc03d8559024a1c8c060414f891204ba082c6dd087a15d420883ad0c620d7c08280210ab215bc06083c908b6049c141819f04be0674165827280d712242a0839d07360074263806b029e137a0b4c4af075a1d6412480cd02ca0afc10a840d043a159c2cc877280d715dc03582b3024a042a013c39d07360e6401380150edd01ce00985aa804f125c090802703321d64013845108ea0074247839d07360e640b4826104e209dc0708071056608743c180730b02200c0eb40738b9a15442c983b70b1e01cc36886d30b061a1a0b4c489004e0e741cd8619073216a40aec0b90655056e36786d900421b7a013c121004d04d607c808a80d70fb403540f98dca0eb436b40878522097a013c39d0736002c24b8169004e1e0c014c3ff0a59009e263816900520e6400e805904ee009c1b78403026a085a039c6770cf21f5433e402782d20164013801d04ee131c2448029091e021c1ce839b07320da4066807304be208c038407384ee0ba418484750b9a0a0c157815b08e6169420082f702ba084c10e824701f207e404580730cc105762e68165032e064c0ae81f90116076433041698912123c097c4df098d00a6247839d0736007424484c709be053c09782cf0f0600a2097c4df00b2009c0858071019a1d640978214829f09c414883df04be065c1c64087891e10ca014c249056601c200ec1690052122400e86a10dc61b7424786eb095e021c2e086e7061e10f420987bb0ade158c11482bf06d60dcc18c4087829e123c0b48259045600a41b5836d0e32021c06587a7066d053e00e84890052123c0a78169035a08ae1048384835b00742448029091e053c0b4836d019620f412d80a78896133200ec0a7003a08cc1c28169005208ac1988087035a084a12cc4890635029e00e8385014e05a4104c4cd1032034e226844b0196002a053c489003a0e0c12e401d82d200a41b5836d010e00740538337012a03ac3cf8770814f124c00e848f02d20dac14d836d0196096438c8029099a013c21d844b014e004c06982090ab209f42b5401d853600a40b4836b010e0db400e833701d60b24158401d8052123c14d816906d60db438c80cb04b2007400982c98602133214dc16900f201d414d82330ee21324150c61903321ef4109429b853605a441e429b8912123c12ec4df02d21322119c4890b79085e1cd839d05660b3200ec56b003a16142a4852b0aae15e20a7c6e30dce1bac209814e82d3122416c414f8d421afc37186e708b21b7209ac21b025f091c0cb81d281171b5c33e82f70ccd00a60148399053501ae09a83d880530a6c090839d0736053c0458445005201ac24787b300e213640668249042a0b3c24b80568053022c1198445002a1d2c233846308ca00a41b4825d0436065c1ef40298052097c1b782e907a603243eb805a81170a6c249839b04661224203808b0e7e00a417387f50029022e1ce839b001608cc24484070736114409a808b0542)))) (q (q (ReplayFast.packedGroup 6 0xd82071c78d100a075206ec13901c6165a048c0dd02b610ec0b584c702e6024425388410999056e08284890c0104ee20987c8820b05ac06e843b07ae0f6426683a1053d037621d80dd0e1e063206ec43b01ba063c09d40dd891206ac21d81bb031e06dc00881f909160a3c21e81f30c96056c082820f040e1a7419c80dd0d7504ee36c81d9037605ac21d808d0342083c104819300760a1426681d502f204ea104c489040f0d2c0ad41a18cbe06ec0db81ab034a121c0d041d9837610f432480110d8a122c0ec41f98b960ddc21e86c483b302340dd81ab06ee07cc3c8859b0b3a152c278834f03b2122434041d983c207620f9c6770d161dac0f0859b0b3a152c27881d98876088c07a824508ae13340e5c38f075106ee0dd834f09121aba063c505018e0d920dbc68d0d1610f4344415b82b61aaa0d0c6cf0da210f436941938d3610f434e418d8dbe0ecc374416b8876129426340e9872203a20b3c489006d05461bb822482170d3c0dd4105878a088c11f81bf096a068c22a810502a21f5432b81670b2e06342a984ed021618bc2718665069e06841028638820b12d40d184550d5a05ac33081df044608fc08286e3037e0f140d28487021506362cb84ed0c5e0544243866482d7059c1bc86c90d8e054620981508113022426240f1860e0292059c4b500f60a640b584b500f6085c14c407b839612d4078852700f602cc2c08593002203340d183770ed606da03dc193041216cc1fd835b068207640c6807b006b13fc30a80350015072e1a6820c816702cc24e4193896a064c1ab8298836f125c0e5419f8dee12ea0c9c33f031a0bbc0ec848906a608320b5c19f03b103c625a80f1053205ac2d984dd031e0aac264844b020304040c980a501da1722078c0f106ae08220d6c09f017903c62d983dd096a00440668377034616cc26c840f071e07cc1848341031a13fc0db844d08d20fec05981ad093a08742c480f1049907ce2d9840f08da13fc1a0818c82030aac08087af001507ae25381d482d716cc3da84b503d606340b58345053107ae0f982fd099905ae104820703d605ac0c681f9096a0d0414c4207841205ac103421789120d3c10641f3888a16ca0f5c16b0b660f9c0f58295052207cc103c1d9068606320f9c0ab074a02a20f5c5b307ce11141eb416b8b660f9c14b87770e6e02d40b541ad896a02cc082419f8b6613540cf416b82d606b400741b5883a105c2db40b383e602ca0c6c6bb082e1ada059c207016607ac0c681cb03ce06d414c420d8d5a105c35442098d3a105c34c420783d602cc2e6866703e619f40f382990b4e1a8c2448207039206a2103c6b306761b020f9c1eb0b9a13642e681dd016607ac3a0872903a6128c0f9844b0f2507ce30c80a5099507ae0f9866703d61a420f9c18d03e61a1c0f681df0ec507ce0c684170d1607ae0f681df03d502ce05981d9031a07940f881eb811a0a620e5c5c50ce502ce333865103ca19f40e5818d0166076632584170c8d072e3338651016707c4059829881ab03540f981d50e1a07160e280eb002d071640980eb003104963a68297024a1c1a09ec2070e11032610080dc80930124064409580220252085c4b50279009e0768026819f0ec408540b3837e0232007c0b3001d027e04f800e803300640674017802e033a05bc017016d059e32d83790cad0346068816683770344326411187220442068c4890d5e11e406881b5841a135c0e984c9098e1ca4183861881a3034410781b481a3122c33c81eb090e1b4c10286630d1a076436d80d10223004436440d18226077c111862d0bee170c25883770ed607142cb8591090206ec0de85530a46205423f84fd0222072c21480d107221edc35e40d186c60d8406882550e2507e610281d483b307640f5c4850dd107660f581d90d1a083424486af08f20fac25641d98022076436441eb80221b2426b84cf0d1a1ba40ecc4b106ee08140e98487026e1b4c331848b0cf21dac2d9820683af1e741eb41c58eaa07120e4c2050f721bd42d787df065e1efa0dac4890d5e037419c86bc8343173425b85990ae6068414784188343173425b85970aa611d409e83b7077216642b385730226043c32d86550cc2197c0d08223045210f418687c50e4e0b0c009826d069e18e419c87b70861004e0098532835b0a741eb41ab802212140d1c5d303461b9204ac4c9098e0c1c1188453098a0664109821b0472025406741a583be1c2c11180cb0b2d05de0d2863d02ee18ea0d2c1a503ca078432a41a58cd207ac3294101873e04020d1c4b30d990576258815c833f132410281d5033b03bc3c341938016024c2268724824b0c1c092418f89ae131a0c6c661082e19720c4c0110bf1060e26484c704620606183809282f30c0c077800a815b077c08983ab0aa214843c483bb043e072416b826508f6120423b80ac82eb165c276849c8193048c21180c8824b0cd4092833080a3014435f864f068e1a8201cc0390fd105c610684ac82d71124223800a82d3004435a41678d7a0d0c32640e980221a1206ec03b0f7202bc34f80e901b9057618783770631056e11686ae829f0c7c1b141458d4e0ce435a413b8bce16ea09cc41f0f9503ce079818c824b0cbc07782da82430a5c1f5833104320b6c077833482170b042218408820b1d1424e40e18022187a069c6c106ee) (q (ReplayFast.packedGroup 6 0x47c2cb8599022a043c0e084830ae6101403f83210646147c03181170a660b52006c0970d6e1af435a82a70d06078c31785810b0e154429085630ae6003402182930d7612cc21e82290b7e116c009824e80871dd435e40418de202e41fd86bd07ea1adc05084a10b5200ec10086ed04c209dc138805b0082028c04f85a50262010c34181e305fe1aea020c201017a039c02080a88173028425086ed0b521bc408880b8814312842d486f10076080437680a1019a02f406f832b04e2090405440b98076080406b800b026605840d980b901cd044625085a90de200ec10086ed01561d2403780bf017a1ae42498127026203dc05186b7013e1a0c2d2827103c620ec15c40d780760804088805b01ae09c408c8131015206b208cc15f02fe0582088c27706220af2066c2010fb101b608c808d019a024436386c9090e1b0c088865b0f2a153c2aa85610b321cac03687d4819b044432d84870d861214366848b0ce2048c34281ab019a04f2091c4d5099220cc080411d89aa04042644119890a1b32088c11109121a9a088c34f0c8a0444396834b0d2d04461a78645064a0d2c34b84d701920512086c58d02390406263830705560402082c07900ea024a074c05d0a1a04b2070c53900b9031e29e802c8103062c04040c582221af2056c35b0ca1026e05984b6810711040b1402f8a7614dc091810f005e0314033404982ea1ae201fc03f00910006000803f0159020601f84e680ff00043f0407d800200fc04d407b807e0a22033c00109c9019600084e880c700042704061800200fc37e405d800200fc280404b800200fc0334031807e13ea017c03f009500b601f84f2805703a434140098daa1bac3718299097a18aa001c07b0f95000600085e500060d042fd400180020d742f740038006179424483390bc1000e00085ef0242177400185cf09120d4c2f04003800207242f74001878a000c04e805d00060004017802b077e15642af85510a2600242f5802d0062174403087fd029207942ec81710b9d00c61df80090bd615642a880030002080c24487c70bc2177424285ff095a138c1fc85f6805b02340014009890e000e01685e50012173c16380090b9e17ec01685e50bb2000c0f184a30ba900261ad85fa800b13fc26440018002175401885fb069a125c2f040038bf6013c0014001806217ec02780010bb2078c001c49d0b0e157402e83be800301f401f80110bd2134c2ff84b106ee13642fb80310bf6013c03280050006018c00085a10b02161c2c985030aba1f2c0a8813b044e0efc212800909d611f4063407d806217ec01685e5093a0d6c0f385cf0c121742018c4870bd60eac01685e5005e00c400884cf09aa17a42ff85f70272165c2ad8105079900b600885e9063e127c017802d00620e4419685430aba01741e7406180c217dc2f585d10f12107c24285fe80c317ac1d583f707f217742e881130e621faa02ec3b10be500fe02e8617007e0ce430d405d80ba1224318403f80ba18c401f86070406017431884890c2e01841a5861280c3185c02e863100c2043430f837500fa0204307807f01061214046863509621dac2cd854b09aa072c06d407d80ba18c401f807d0c0d020602e8631007e181c10584d700fb1f1c30984890696185a030c05d0c6200fc2ed860680bf10f42cf405d807e181c1a0861b0c120f02021c1b9023101060dc8131023100fe01f8635091e185c070834d0c6100fe0708631007e12740f381930c1500fe0708631007e182c02081ed03e2183c3018741015e186c19e8178808300fc305858709de0384318808100fa052c09381d303ee0f0201fc58b09e2161c277803f0c5a0384318808100fa079c0a5812703b6059c30784d9033a132201fc0e10c6200fc31a80430c16079c020404381c2064c318404182d618a201fc05d00be0104030803f0086049416980e10c620204041814d0c1e134c248860b03ce1bcc2c385730df6117a0a6c4b5029a1244305414d81c218c40f6805d00be0104030803f00860494169808100fe020c31785870b1606342b984f10226117c3d18243087a10b411e85290ad103860db80e106ee12c40a6862d00ba017c0208061007e010c04184870b6e107c18c814d0121059e111849a829b053430784890c2e0d2c30981ff10550536046862900ba017c030803f008612bc0da81ba824b0104030804300be00fc02e846f0342182c0b38631024a18d40a6862109260d3430b414d83ce044c18b874f029905ae0408083082605aa092c1a10c16059c31881e7024a0104030804300be00fc02e846f091a123c2db81d90ff6185c08983ad0c5a143c1f385510e62184a092c1e700820184021805f007e0174237848d091e16dc30b8113075a053428785510e62184c19e81250c350766030805f00ba010c01f80410b6e1fec3a7879482cf059c0dbc4850c69059e0d581a10c160104030804300be00fc02e846f036e06ec30781d902ce0f9426e8171091204841ac416783560104030804300be00fc02e846f0102020c316809108ba15bc2c9813b02ce187a0ecc61b0672122430b41bb8446077c417849a836f018402f805d008600fc0dac487036906860c9848b0c61064e1a68178831b063424e416b82d612720c6c73b029905e624b861682eb0eac35b417382ea12da0b5c57108c1056e14582ed05e2) (ReplayFast.packedGroup 6 0x11ac1e182e1062a0aa419a4023839a043200dc1db003601340cd80228037004c10d801100361efc00b807701da0a8c2498716809b0504222804d07c2133418183e90dfd018e00981d506aa08042d4806189fe0cca02fc3d5002d016e02d80af09260176009803880b7004c034404b802610ec37581db03aa049c30c81dd089e1b7c039855d0b0e1bca00bc213002e086a020c0af015900c605580b5006100f612384de8077004c21d86eb03aa076c0ee804a806f004c097403180261bac32883490d8100ae0088006804b041c038402183a2071402a80d90f1d007608480410f99004e24484850056004c00e805d0d01007600e84850056004c4008657006e001c258808d034a016c357401d890a080c3e0811d0056004c24386a90d5e107c01b80070962030425b85970aa6156c0158013090e1aa420f85db0d560eac1498261013a080c0ea85db0d56074c093828507960f3c21d8283099a13fc052860105f20ff415a4007800e007436640078ba6001a00ec06d0d960d3403140078042001c24b8670800f018401886cd0d8e001c01a86c90822019a003c01d0d0a01b436581e30b6a001c0de80250d9200d626887a1000a00cc2634007803a1a1403686cb03c616d401a86c90de615fc21e805f004a16042c3830d0616001c04785630ae60564114806b044200f201ac06d0d9613440028064804b0ec402786f3087a017c2c08587061a0c2c2b1855d0452102c3c5871504ae0b14081802480631b1c00e8685044600c43618493004100c63b9874300dd0086036803b0d950076030801d0d9a008426984c7099213fc0cc882880430074366802109b608bc3d084c706fe0602010c01d0d9a0f142698182803b0074364807d09b21e4c01984c8803b00740a1806d0d96035433880350de6161c2ae85730b02164c11f804f0b6a1b1c2e98715087a01fc40e87f9044e020200ec06d0d96035433880350de6161c2b985810ac6164c2da865b010604a409586c70ba610f403f8413004216fc11380310039020e03686cb006a1bcc2c3855d009e1c54363407f86fa106c0b9407d89b20f7403dc7b309fd01be03686cb006a1272030c0610d89005e06c801680c301b4365806105fa0d0435a4067891a1b0a032c6b5067a018e24786a680c301b436584cd04d2113c00580150019012e09381fc805b0fd4016404984260106020821a807b031c162403580da1b2c01a803b869a1a9a01ac49703ba01b4365867103c6079c0f4865b0c8a01b434286cb0076003405781fb006900ee3db86b500da1b2c1a286968067112c0c080a501da0fa417981da805f012c0e3402d823609e2014c2230b2e148c04c81e10aa61e241d5859d09e20edc03e826704c6045408780630a3603cc016402580ca14fa002c7b30009004e0148025040a004c01784a50432038a017c013004a00a426381c9040a130c01d40298026009410284cd089e038a012c013004a0bf40098235004b0c942384013823a00f40308013002201b418e837b0916121c046809d01a200a401984b1063a0dec012859109fa0d8c1b085970ab6154c0e9812706960ce402486b90b621adc3a9826b01ba095c017815a806712c4111860d0d1200cc20f83ab03860b42014c487091600f4030811d040a080c014406183fe135c01d40338d1a1a1c06e86888053004403680290d1a1a1c34486690caa044c06e402982ee0044036837b0066165c2ce84f102160184111834f0052032c31c4061869e18ea019c4b10f9612ec3b580330c1900f61778325007a132426a80db06b100f60378061016a0c941cf84ff065e0aac0e981330c3200f426384a500cd01be0308325094e12a43c284c9073e13fc19782ab00cf16ec1ac406186660e7c1d081eb098901760c784d703fe13240e981d5060e188a02dc4d509921d2c08040018e7a0c9c000402b835200ac244812101f5010e00881a280571a8c244834b0d65008e08284cc8027004c1c7881e80271d7426a80c5002201b41bb8043082600ac009805b034e1d7426a80910f2216642b9845d074e008c24581888047069c0ef8022808303640e240138022004c24385fc8027176c0208143002201b4258875d09aa00ac1d5801301a2062420f870b0446165c2cc859105ba154c2ad85730526168c3ab82eb021e01bc1ca805d00c214e403f8067008203a404883cc80cf12c41298067051606f40ae83c709f101be2ad831f072e127c24180e9037a01ec1e74013802201b41c881bf0bb601041d583b502860044036875d09aa00ac25a838f0d7a0e541c98013083e03742cc85730ace020c02e850900de007c07f85e280df1e6c213404180821ae202dc0410cb1010e35d804187220044036403b8992075407884c6801b0d0400640138d821adc35e813902d1003625086ed001a125c2d2865903ce124c24786b70d8212742c08551062e1aea006c6f1054e12842d486ed040200ec05c83fb07da0fd435e86b90d6e003407280ab00de02fc05e8127026203dc051809f0d06169412881e303fa1db421f844101c20a2a006c0410de2028400884a10b5200ec10086ed001a02f4073832b091e0e2c05882e30482002c2dc828d0151003637880b907ea1adc1fd86bd07da012435c80110d6a050c25086ed0b620a9c2d4834d009e028c2d2800d047e123c36080d30962107c09c80dd097e))) (q (q (ReplayFast.packedGroup 6 0x10400d4009804a0084208800e800b00b400b8039000a19e4015800d001219f401f80330ce500160028445002e0d5c01887e70cd5003600b834d0019001600b8015005619dc2598037000a19f4059800902e50036247866c800b005c00a8037005a19a400f84d1000a003200fc0170cea19cc152804f0cf20a3c215849d03fa151c2c0858701fa15442b9840500761df400f850b0a0d0106268807b0f4100de0168037002d0056246801480670d34019402d8006134c26384c9060e144401680ed001500ee023803a807f12d402184be807b1444001403b808a00fa003c007004500e601b81e300720d5c33f40398bea00dc0f181e90c7a03240064037801a17d433481ef0c1218ea019c4930cd9004e00982988063004c2d2402f80261992014c0130b8d009e009868e804b004c371402180261b9a00ec0130d41006e00986be8033004c3584017802619ea008c0130db9003e00986d480130ddc33e4007802600e406481b08007004c00180150022010c00485cd002e008400e805f03a605940ee8019000e1bac37280f9011612741c48581006e158c21d840a800f00440018017004200740e981dd002a00242e680430036004400780068037004c00c80110006005c010805f02ca00740048015000e1b8c3f986e700360e24012401b80261b9c01b824b08761c9a00cc0130022000c00b8021003a074c00480d503ee073c04284ff0635005e0088003009206642668105002600440018049032e074c0ee816d005a005400485cd000e010c3cc847509be0e2406a80190116003e1bb81728013004c00180150022002424b80c1001e113402484cd032e04140e980af00661fa2007c011004200740e981f7039e085404280eb09fe029c00540098026000c00a80430932005c00780090896002c05580b50b51002600980110006010c00a8499002e003c010801d03a602cc0048007099a03bc27f801b016e00342cb82010daa1b74332867b0aa61e22007c0130166002423a84550022001c016844d009213642668165032e05b400d810503a6165c2cc800f015e0cbc0ee84ed0ace12742e386e30daa1b7433d868f0c9e103401482bf0d4209c412f40178026000c3758017089a13340208104802f000c00b84cd089600c400540178026009c37540098022111426680ef05fa04140498021003a1c72001c1db000604fc0048017088a1334013c4ff0019006e05987ca802f004c00d84c9002a000c0ed800903aa077409b849d0b02164c2e68011000e005c26f401b802a000c0ed813f001207540ee8137093a16042c985cd0f7e004400383e909fe060401b801781aa1f2c09a40098026076c0018137002a0a64375813f0f7e074406180430012005c264801980261b9c00a8011000e009406a84de802f004c02180150006076c09f87bf03a2030c375829900121b9c09b8011000e0fa427f80250302035401b40098026004400384450be213343e5838f09fe164435f84fd029d000e00981d503ba076c09380150022001c021801902121f34098821b002e08740e780ed099a10ec01780030daa17c4332867b0226002200cc0130032005423a81d503ba076c093804303a205043a3801b03ea17340138037001610ec0258305060e0cdc2ba803b0aca165c377821d0496183410981fd02ca102c36c403b8026156c276849d010d0066009801503aa076c008807900ea00b440883550336065c26682130436091c0e780d90422015c24c8019013e041400886f504fe02ec1c582ad065500ce0ee8043093a16042c9809b015900b603a80790022131c26281990091006e00a81d503ea1d1c0ed81310076054c0ab802d07d213fc019801b012500ee21c817d030900b6009874703aa08040fa81db026e077400a8011000e133421d844b0016039401780b30f96165c276849d049600b2017c6d700761b7a016c0130022001c02186eb0dc61b5414c86dd0d1e17c432784b909ea03d42cc819f0ace0644067802e804b004c02186eb0dc61b54332867b02761be418b400388ea013c24e85810b0e164c2ae83cb00061b7a00dc2f908d50056009801b0426016c0ed81970f9a07542498015009a080401c40158926006c109805b03b61f340cb816f00aa0164012817d042a07540088015004e061c00c800b02ae1d1c0aa83c3006e09ec18282fb0575005600984930036016c0ed8213032e005400588090dd9005600d8493042a0054011c0130dd9006e02d81db003604240cb817a8037016c0ea81db0036008c01687bf026e04fc01e8063001612541f48437048e1322016c0230036086c02d81d503b6009c1de8495086e1d1c123876100c2018c04440238036016c0168023007b07540ed83d1098e091c01b40238026016c00d802d02ae086c0ea81db0022009c00b814100f2008a016c0130036086c06c805b03aa076c01e8355026e07d41008747004e08ec01b800b060e0c1419b8471005a014201ec01b0436016c0ed806100c600f401386190126133201ec01300b6076c031801b03aa1efc09f800b07d200f42644063802201dc03c80170282113c0eb40618436076c0088015002e018403c88090281005601380150e35018600981d5004700f4262401b8436016c031801b00c2016c03180d9085e07540ed801100f201d4408819b032a04fc00c802300ca0fc413f833480cb) (ReplayFast.packedGroup 2 0x32401781a700110006008801906960074011805d004e00a400285510192000401740098012014c01240078922123c01c805d004600340038041015e12742c384ef069a1aa40d786570d5e1ce40a3400d869a1a02000c113000100260018009091a003a004c3b500260024247801880130ed400980090672)) (q (ReplayFast.packedGroup 1 0xd400084d3012a00042a684d3098e0c1c41a800b01da00f2000c48d0922123c0038023008200641a5801d00460174007802700420d7400880010ade) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h48 h52 h64 h91 h93 h117 h122 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1409 91),Z2695,Z3976⟩,⟨(R u7 (R u6 Z318 6) 7),Z1744,(R u57 Z2928 57),Z4091⟩,⟨(R u1 Z800 1),(R u71 Z2000 71),Z3385,(R u1 Z800 1)⟩,⟨(R u70 Z1097 70),Z2360,Z3859,(R u70 Z1097 70)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1493,Z2765,Z4001⟩,⟨Z460,Z1794,Z3052,Z4110⟩,⟨Z895,(R u57 Z2081 57),Z3564,Z895⟩,⟨Z1172,(R u127 Z2427 127),Z3895,Z1172⟩⟩,⟨⟨(R u6 Z256 6),(R Z1610 u64 64),Z2813,Z4021⟩,⟨(R Z579 u108 108),Z1866,(R u122 Z3197 122),Z4130⟩,⟨Z947,(R u48 (R u44 Z2229 44) 48),Z3670,Z947⟩,⟨Z1271,Z2583,(R Z3930 u117 117),Z1271⟩⟩,⟨⟨(R u7 Z287 7),Z1693,(R (R Z2885 u52 52) u64 64),(R Z4043 u117 117)⟩,⟨(R u70 Z676 70),(R u70 Z1944 70),Z3317,(R Z4158 u117 117)⟩,⟨Z1002,Z2297,Z3801,Z1002⟩,⟨Z1387,Z2674,Z3957,Z1387⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1415,Z2721,Z3982⟩,⟨(R u71 (R u70 Z344 70) 71),Z1763,(R u122 (R u121 Z2975 121) 122),Z4096⟩,⟨(R u65 Z830 65),Z2011,Z3491,(R u65 Z830 65)⟩,⟨(R u7 Z1113 7),Z2365,Z3863,(R u7 Z1113 7)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u93 Z1508 93),Z2770,(R Z4005 u117 117)⟩,⟨(R u91 Z503 91),Z1826,(R u122 Z3093 122),Z4116⟩,⟨Z902,(R u122 Z2160 122),Z3612,Z902⟩,⟨Z1184,(R (R u48 Z2459 48) u64 64),Z3908,Z1184⟩⟩,⟨⟨(R u6 Z263 6),(R Z1634 u95 95),Z2839,Z4026⟩,⟨(R u93 Z616 93),Z1880,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z4136⟩,⟨(R Z975 u52 52),(R u44 Z2233 44),Z3756,(R Z975 u52 52)⟩,⟨(R Z1293 u58 58),(R Z2615 u52 52),Z3934,(R Z1293 u58 58)⟩⟩,⟨⟨(R u71 Z301 71),Z1707,Z2907,Z4050⟩,⟨(R u71 Z721 71),Z1952,Z3321,Z4163⟩,⟨(R u93 Z1032 93),Z2317,Z3817,(R u93 Z1032 93)⟩,⟨Z1391,Z2680,Z3961,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1427,Z2754,Z3990⟩,⟨(R u65 Z396 65),Z1775,(R u122 (R u121 Z2979 121) 122),Z4100⟩,⟨Z858,Z2038,Z3512,Z858⟩,⟨(R u7 Z1124 7),(R u48 Z2383 48),Z3873,(R u7 Z1124 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u93 Z1512 93),Z2792,Z4009⟩,⟨(R u91 Z512 91),Z1832,(R u57 Z3111 57),Z4120⟩,⟨(R u91 Z926 91),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3619,(R u91 Z926 91)⟩,⟨Z1193,(R u57 Z2499 57),Z3919,Z1193⟩⟩,⟨⟨(R u70 Z273 70),Z1640,(R u127 Z2850 127),Z4030⟩,⟨(R u6 Z638 6),(R (R Z1904 u69 69) u117 117),(R u127 Z3292 127),(R Z4148 u117 117)⟩,⟨Z981,(R u44 Z2237 44),Z3776,Z981⟩,⟨(R Z1316 u89 89),Z2627,Z3945,(R Z1316 u89 89)⟩⟩,⟨⟨(R u71 Z309 71),Z1721,(R u57 Z2919 57),Z4054⟩,⟨Z739,(R u7 Z1976 7),Z3339,Z739⟩,⟨(R u6 Z1060 6),(R (R Z2328 u105 105) u125 125),Z3828,(R u6 Z1060 6)⟩,⟨Z1395,Z2685,Z3968,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2760,Z3994⟩,⟨Z424,Z1783,(R u122 Z2998 122),Z4106⟩,⟨Z872,(R Z2062 u112 112),Z3525,Z872⟩,⟨(R u71 Z1152 71),(R u127 Z2420 127),Z3877,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u93 Z1517 93),(R Z2804 u117 117),Z4015⟩,⟨Z556,(R Z1849 u108 108),(R (R Z3180 u58 58) u64 64),Z4126⟩,⟨(R u91 Z935 91),(R u48 (R u44 Z2224 44) 48),Z3645,(R u91 Z935 91)⟩,⟨Z1200,(R (R Z2563 u52 52) u58 58),Z3926,Z1200⟩⟩,⟨⟨(R u70 Z279 70),(R u65 Z1670 65),(R (R Z2880 u52 52) u64 64),Z4038⟩,⟨(R u70 Z667 70),(R u70 Z1935 70),(R u127 Z3299 127),(R Z4153 u117 117)⟩,⟨Z998,(R u48 (R u44 Z2241 44) 48),Z3786,Z998⟩,⟨(R (R (R u91 Z1373 91) u95 95) u123 123),(R (R Z2642 u113 113) u123 123),Z3953,(R (R (R u91 Z1373 91) u95 95) u123 123)⟩⟩,⟨⟨(R u71 Z313 71),Z1733,(R u57 Z2923 57),Z4059⟩,⟨(R Z789 u112 112),(R u71 Z1993 71),Z3376,(R Z789 u112 112)⟩,⟨(R u70 Z1089 70),Z2335,Z3835,(R u70 Z1089 70)⟩,⟨(R u91 Z1405 91),Z2691,Z3972,(R u91 Z1405 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u91 Z1410 91),Z2696,Z3979⟩,⟨(R u7 (R u6 Z319 6) 7),Z1746,(R (R u57 Z2929 57) u58 58),Z4092⟩,⟨(R u1 Z804 1),(R u71 Z2002 71),Z3388,(R u1 Z804 1)⟩,⟨(R u70 Z1100 70),Z2361,Z3860,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1494,Z2766,Z4002⟩,⟨Z463,Z1795,(R (R (R Z3074 u52 52) u58 58) u64 64),Z4111⟩,⟨Z896,(R u57 Z2083 57),Z3566,Z896⟩,⟨Z1176,(R Z2430 u112 112),Z3904,Z1176⟩⟩,⟨⟨(R u6 Z257 6),(R Z1612 u64 64),Z2818,Z4022⟩,⟨Z580,Z1869,(R u127 Z3245 127),Z4133⟩,⟨Z951,(R u48 (R u44 Z2230 44) 48),Z3721,Z951⟩,⟨Z1274,(R Z2590 u113 113),Z3931,Z1274⟩⟩,⟨⟨(R u7 Z292 7),Z1696,Z2896,Z4044⟩,⟨(R u70 Z679 70),(R u70 Z1946 70),Z3318,(R Z4159 u117 117)⟩,⟨Z1003,Z2299,Z3803,Z1003⟩,⟨Z1388,Z2675,Z3958,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1419,Z2722,Z3983⟩,⟨(R u71 (R u70 Z345 70) 71),Z1768,(R u122 (R u121 Z2976 121) 122),(R Z4097 u117 117)⟩,⟨(R (R Z840 u89 89) u113 113),(R u48 Z2019 48),Z3498,(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1116 7),(R Z2379 u112 112),Z3864,(R u7 Z1116 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u93 Z1509 93),Z2771,(R Z4006 u117 117)⟩,⟨(R u91 Z506 91),Z1828,Z3096,Z4117⟩,⟨Z905,(R (R Z2165 u105 105) u108 108),Z3613,Z905⟩,⟨Z1186,(R u57 Z2490 57),Z3914,Z1186⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1635 u95 95),(R u127 Z2840 127),(R Z4027 u117 117)⟩,⟨(R u93 Z622 93),Z1883,(R u127 (R (R Z3261 u95 95) u125 125) 127),Z4137⟩,⟨(R Z976 u52 52),(R u48 (R u44 Z2234 44) 48),Z3762,(R Z976 u52 52)⟩,⟨(R Z1295 u58 58),(R Z2616 u52 52),Z3936,(R Z1295 u58 58)⟩⟩,⟨⟨(R u71 Z302 71),Z1710,Z2908,Z4051⟩,⟨(R u71 Z723 71),(R u7 Z1967 7),Z3327,Z4165⟩,⟨(R u93 Z1035 93),(R (R Z2323 u105 105) u125 125),Z3823,(R u93 Z1035 93)⟩,⟨Z1392,Z2681,Z3965,Z1392⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),Z2755,Z3991⟩,⟨(R u65 Z399 65),Z1777,(R u122 (R u121 Z2980 121) 122),Z4102⟩,⟨Z860,Z2049,Z3515,Z860⟩,⟨(R u71 Z1139 71),(R u48 Z2384 48),Z3874,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u93 Z1513 93),(R Z2800 u117 117),Z4010⟩,⟨(R u91 Z516 91),Z1837,(R u57 Z3122 57),Z4121⟩,⟨(R u91 Z929 91),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3632,(R u91 Z929 91)⟩,⟨Z1194,(R u57 Z2502 57),Z3920,Z1194⟩⟩,⟨⟨(R u70 Z274 70),(R u1 Z1644 1),(R Z2855 u117 117),Z4032⟩,⟨(R u6 Z653 6),(R u6 Z1912 6),(R u127 Z3294 127),Z4149⟩,⟨Z982,(R u44 Z2238 44),Z3778,Z982⟩,⟨(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z2630,Z3946,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u71 Z310 71),Z1724,(R u57 Z2920 57),Z4056⟩,⟨Z751,(R u7 Z1978 7),Z3372,Z751⟩,⟨(R u6 Z1063 6),Z2329,Z3829,(R u6 Z1063 6)⟩,⟨(R u91 Z1402 91),Z2688,(R Z3969 u117 117),(R u91 Z1402 91)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z2761,Z3995⟩,⟨Z433,Z1784,(R u57 Z3001 57),Z4107⟩,⟨Z884,(R u57 Z2067 57),Z3545,Z884⟩,⟨(R u71 Z1155 71),(R u127 Z2422 127),Z3878,(R u71 Z1155 71)⟩⟩,⟨⟨Z187,Z1533,Z2806,Z4016⟩,⟨(R Z575 u108 108),(R Z1850 u108 108),(R (R Z3181 u58 58) u64 64),(R Z4127 u117 117)⟩,⟨Z937,(R u44 Z2225 44),Z3651,Z937⟩,⟨(R u57 Z1225 57),(R (R Z2565 u52 52) u58 58),Z3927,(R u57 Z1225 57)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u65 Z1673 65),(R (R Z2881 u52 52) u64 64),Z4039⟩,⟨(R u70 Z668 70),(R u70 Z1938 70),Z3305,Z4154⟩,⟨Z999,(R u48 (R u44 Z2242 44) 48),Z3787,Z999⟩,⟨(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),(R (R Z2644 u113 113) u123 123),Z3954,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1741,(R u57 Z2925 57),Z4060⟩,⟨(R Z790 u112 112),(R u71 Z1994 71),Z3378,(R Z790 u112 112)⟩,⟨(R u70 Z1091 70),(R u48 Z2341 48),Z3837,(R u70 Z1091 70)⟩,⟨(R u91 Z1406 91),Z2692,Z3973,(R u91 Z1406 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u91 Z1411 91),Z2697,Z3980⟩,⟨(R u71 (R u70 Z342 70) 71),Z1754,(R u122 (R u121 Z2973 121) 122),Z4093⟩,⟨(R u65 Z821 65),(R u71 Z2003 71),Z3446,(R u65 Z821 65)⟩,⟨(R u70 Z1103 70),Z2362,Z3861,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1499,Z2767,Z4003⟩,⟨Z468,Z1798,(R u122 Z3089 122),Z4113⟩,⟨Z897,Z2117,Z3568,Z897⟩,⟨Z1178,(R u48 Z2437 48),Z3906,Z1178⟩⟩,⟨⟨(R u6 Z259 6),(R Z1613 u64 64),(R u127 Z2837 127),Z4023⟩,⟨Z587,(R Z1874 u5 5),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4134⟩,⟨Z952,(R u44 Z2231 44),Z3733,Z952⟩,⟨(R Z1291 u58 58),Z2594,Z3932,(R Z1291 u58 58)⟩⟩,⟨⟨(R u7 Z294 7),Z1701,Z2902,Z4045⟩,⟨Z686,(R u70 Z1949 70),Z3319,(R Z4160 u117 117)⟩,⟨Z1004,Z2301,Z3805,Z1004⟩,⟨Z1389,Z2678,Z3959,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1420,Z2725,Z3984⟩,⟨Z368,Z1773,(R u122 (R u121 Z2977 121) 122),Z4098⟩,⟨Z845,(R u48 Z2025 48),Z3501,Z845⟩,⟨(R u7 Z1118 7),(R Z2381 u112 112),Z3866,(R u7 Z1118 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u93 Z1510 93),Z2778,Z4007⟩,⟨Z507,Z1829,(R (R Z3103 u108 108) u123 123),(R Z4118 u117 117)⟩,⟨(R Z919 u27 27),Z2196,Z3615,(R Z919 u27 27)⟩,⟨Z1190,(R u57 Z2493 57),Z3916,Z1190⟩⟩,⟨⟨(R u70 Z271 70),(R Z1637 u95 95),(R u127 Z2841 127),Z4028⟩,⟨(R u93 Z625 93),Z1889,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z4138⟩,⟨(R Z977 u52 52),(R u48 (R u44 Z2235 44) 48),Z3763,(R Z977 u52 52)⟩,⟨Z1306,(R Z2617 u52 52),Z3939,Z1306⟩⟩,⟨⟨(R u71 Z303 71),Z1715,Z2909,Z4052⟩,⟨(R u71 Z727 71),(R u7 Z1971 7),Z3333,(R u71 Z727 71)⟩,⟨(R u93 Z1041 93),(R (R Z2325 u105 105) u125 125),Z3826,(R u93 Z1041 93)⟩,⟨Z1393,Z2683,Z3966,Z1393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z2757,Z3992⟩,⟨(R u65 Z405 65),Z1778,(R u122 (R u121 Z2981 121) 122),Z4103⟩,⟨Z863,(R Z2059 u112 112),Z3517,Z863⟩,⟨(R u71 Z1142 71),(R u48 Z2386 48),Z3875,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u93 Z1514 93),(R Z2801 u117 117),Z4011⟩,⟨(R u91 Z519 91),(R Z1846 u108 108),Z3158,Z4123⟩,⟨Z931,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3641,Z931⟩,⟨Z1196,Z2541,Z3921,Z1196⟩⟩,⟨⟨(R u70 Z277 70),(R u1 Z1647 1),Z2859,Z4035⟩,⟨(R u70 Z661 70),(R u6 Z1923 6),(R u127 Z3295 127),Z4150⟩,⟨Z985,(R u44 Z2239 44),Z3780,Z985⟩,⟨(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2639,Z3947,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u71 Z311 71),Z1725,(R u57 Z2921 57),Z4057⟩,⟨(R u48 Z758 48),(R u71 Z1988 71),Z3373,(R u48 Z758 48)⟩,⟨(R u6 Z1069 6),(R u48 Z2330 48),Z3830,(R u6 Z1069 6)⟩,⟨(R u91 Z1403 91),Z2689,(R Z3970 u117 117),(R u91 Z1403 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1481,Z2762,Z3996⟩,⟨Z437,Z1786,(R u57 Z3002 57),(R Z4108 u117 117)⟩,⟨Z892,(R u57 Z2070 57),Z3546,Z892⟩,⟨(R Z1158 u95 95),(R u127 Z2424 127),Z3879,(R Z1158 u95 95)⟩⟩,⟨⟨Z188,(R (R (R Z1560 u27 27) u29 29) u63 63),Z2807,Z4019⟩,⟨(R Z577 u108 108),(R Z1851 u108 108),(R Z3183 u58 58),Z4128⟩,⟨(R u91 Z939 91),(R u44 Z2226 44),Z3661,(R u91 Z939 91)⟩,⟨(R u57 Z1226 57),(R u122 Z2578 122),Z3928,(R u57 Z1226 57)⟩⟩,⟨⟨(R u7 Z285 7),(R u65 Z1679 65),(R Z2883 u64 64),Z4041⟩,⟨(R u70 Z670 70),(R u70 Z1940 70),Z3308,Z4155⟩,⟨Z1000,(R u44 Z2243 44),Z3789,Z1000⟩,⟨Z1375,(R Z2645 u123 123),Z3955,Z1375⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1742,(R u57 Z2926 57),Z4061⟩,⟨(R u1 Z795 1),(R u71 Z1997 71),Z3380,(R u1 Z795 1)⟩,⟨(R u70 Z1093 70),(R u48 Z2343 48),Z3854,(R u70 Z1093 70)⟩,⟨(R u91 Z1407 91),Z2693,Z3974,(R u91 Z1407 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1414,Z2699,Z3981⟩,⟨(R u71 (R u70 Z343 70) 71),Z1760,(R u122 (R u121 Z2974 121) 122),Z4095⟩,⟨(R u65 Z824 65),(R u71 Z2004 71),Z3488,(R u65 Z824 65)⟩,⟨Z1105,Z2363,Z3862,Z1105⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1500,Z2768,Z4004⟩,⟨Z472,Z1799,(R u122 Z3091 122),Z4114⟩,⟨Z898,(R u44 Z2132 44),Z3611,Z898⟩,⟨Z1181,(R u48 Z2444 48),Z3907,Z1181⟩⟩,⟨⟨(R u6 Z261 6),Z1626,Z2838,Z4025⟩,⟨(R (R Z601 u5 5) u29 29),(R Z1875 u5 5),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R Z4135 u117 117)⟩,⟨(R Z973 u52 52),(R u44 Z2232 44),Z3735,(R Z973 u52 52)⟩,⟨(R Z1292 u58 58),Z2611,Z3933,(R Z1292 u58 58)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1705,Z2903,Z4046⟩,⟨(R u71 Z717 71),(R u70 Z1950 70),Z3320,Z4162⟩,⟨(R (R Z1025 u5 5) u29 29),Z2306,Z3806,(R (R Z1025 u5 5) u29 29)⟩,⟨Z1390,Z2679,Z3960,Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1421,Z2753,Z3989⟩,⟨(R u1 Z377 1),Z1774,(R u122 (R u121 Z2978 121) 122),Z4099⟩,⟨Z854,(R u48 Z2028 48),Z3509,Z854⟩,⟨(R u7 Z1122 7),Z2382,Z3868,(R u7 Z1122 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u93 Z1511 93),Z2791,Z4008⟩,⟨(R u91 Z510 91),Z1831,(R u57 Z3110 57),Z4119⟩,⟨Z925,Z2214,Z3617,Z925⟩,⟨Z1191,(R u57 Z2497 57),Z3918,Z1191⟩⟩,⟨⟨(R u70 Z272 70),(R Z1638 u95 95),(R u127 Z2849 127),Z4029⟩,⟨(R Z628 u69 69),(R (R Z1901 u69 69) u117 117),(R u127 Z3291 127),Z4147⟩,⟨Z978,(R u48 (R u44 Z2236 44) 48),Z3775,Z978⟩,⟨(R u122 Z1308 122),(R Z2618 u52 52),Z3943,(R u122 Z1308 122)⟩⟩,⟨⟨(R u71 Z308 71),Z1720,Z2910,Z4053⟩,⟨(R u71 Z730 71),(R u7 Z1974 7),Z3335,(R u71 Z730 71)⟩,⟨(R (R Z1053 u69 69) u117 117),(R (R Z2327 u105 105) u125 125),Z3827,(R (R Z1053 u69 69) u117 117)⟩,⟨Z1394,Z2684,Z3967,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u93 Z1478 93) u95 95) u125 125),Z2758,Z3993⟩,⟨Z421,Z1780,(R u122 (R u121 Z2982 121) 122),Z4104⟩,⟨Z866,(R Z2061 u112 112),Z3524,Z866⟩,⟨(R u71 Z1148 71),Z2395,Z3876,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u93 Z1516 93),(R Z2803 u117 117),Z4012⟩,⟨Z522,(R Z1847 u108 108),(R (R Z3179 u58 58) u64 64),Z4125⟩,⟨(R u91 Z933 91),(R (R Z2222 u105 105) u123 123),Z3644,(R u91 Z933 91)⟩,⟨Z1198,(R (R Z2562 u52 52) u58 58),Z3925,Z1198⟩⟩,⟨⟨(R u70 Z278 70),(R u1 Z1653 1),Z2869,Z4037⟩,⟨(R u70 Z664 70),(R u6 Z1924 6),(R u127 Z3297 127),Z4151⟩,⟨Z986,(R u48 (R u44 Z2240 44) 48),Z3784,Z986⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2641 u113 113) u123 123),Z3948,(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u71 Z312 71),Z1730,(R u57 Z2922 57),(R Z4058 u117 117)⟩,⟨Z771,(R u71 Z1991 71),Z3375,Z771⟩,⟨(R u6 Z1074 6),(R u48 Z2332 48),Z3833,(R u6 Z1074 6)⟩,⟨(R u91 Z1404 91),Z2690,Z3971,(R u91 Z1404 91)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1492,Z2764,Z3997⟩,⟨Z451,Z1789,(R u57 Z3013 57),Z4109⟩,⟨Z894,(R u57 Z2076 57),Z3547,Z894⟩,⟨Z1163,(R u127 Z2425 127),Z3881,Z1163⟩⟩,⟨⟨(R u6 Z255 6),Z1587,Z2812,Z4020⟩,⟨(R Z578 u108 108),Z1852,(R (R Z3184 u58 58) u64 64),Z4129⟩,⟨(R u91 Z942 91),(R u48 (R u44 Z2228 44) 48),Z3665,(R u91 Z942 91)⟩,⟨Z1269,(R u122 Z2581 122),(R Z3929 u117 117),Z1269⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1687 u105 105) u113 113),(R (R Z2884 u52 52) u64 64),Z4042⟩,⟨(R u70 Z674 70),(R u70 Z1941 70),(R Z3316 u112 112),Z4156⟩,⟨Z1001,Z2276,Z3792,Z1001⟩,⟨Z1386,(R (R Z2646 u113 113) u123 123),Z3956,Z1386⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1743,(R u57 Z2927 57),Z4090⟩,⟨(R u1 Z798 1),(R u71 Z1999 71),Z3384,(R u1 Z798 1)⟩,⟨(R u70 Z1095 70),(R u48 Z2345 48),Z3858,(R u70 Z1095 70)⟩,⟨(R u91 Z1408 91),Z2694,Z3975,(R u91 Z1408 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
