import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1095578 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033171985) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 53331750395977) (lf 1974385)) (node (node (lf 29138736029715) (lf 125356808634426) (lf 29138736029715) (lf 29138736029715)) (lf 31339638497305) (lf 122610379350171) (lf 1720445434923434078)) (node (node (lf 14832607389) (lf 15436071014) (lf 14832607389) (lf 14832607389)) (lf 106115691372719) (lf 8302034753247350751392) (lf 3473689)) (node (lf 127005875298467) (lf 8486466154191170060422) (lf 128108474212521) (lf 3482023))) (node (node (node (lf 1613957) (lf 138548666662936) (lf 1613957) (lf 1613957)) (lf 91880723694654925561987088) (lf 6241820693) (lf 9445818464106941382832)) (node (node (lf 47832447049751) (lf 12885934144) (lf 47832447049751) (lf 47832447049751)) (lf 105016045559979) (lf 53332555816989) (lf 70927023611969)) (node (lf 1318945) (lf 141300197744817) (lf 125909316706469) (lf 3391803)) (node (lf 101716705222821) (lf 8560262142083443769540) (lf 9224444022773874507946) (lf 3539327))) (node (node (node (lf 9887797121271134814212) (lf 12214255668) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550824083) (lf 999917328870719638) (lf 827477)) (node (node (lf 84628054252200188107194376) (lf 15704342612) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738222026797) (lf 1135030266232520860) (lf 141304224555201)) (node (lf 15235063971) (lf 8338874188302428700867) (lf 1071984270166999206) (lf 3490121)) (node (lf 102815948431523) (lf 981897982156300482) (lf 139104127639757) (lf 15704563818))) (node (node (node (lf 663569) (lf 105565330604086) (lf 663569) (lf 663569)) (lf 855785096552530086) (lf 136904298930391) (lf 16980599003)) (node (node (lf 120407194837147) (lf 125359358771296) (lf 120407194837147) (lf 120407194837147)) (lf 1135012671898615964) (lf 123710025195679) (lf 3514795)) (node (lf 1026915284316102788) (lf 56630687899719) (lf 66528037642313) (lf 3490145)) (node (lf 11879686315) (lf 7449731143) (lf 69826572574823) (lf 14362402902)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 132506252353741) (lf 111225898279995991998988336)) (node (node (lf 46732801155093) (lf 136351925076026) (lf 46732801155093) (lf 46732801155093)) (lf 136902151184567) (lf 122610245066907) (lf 14093889002892771967038)) (node (node (lf 2080595991) (lf 15704506474) (lf 2080595991) (lf 2080595991)) (lf 864796144299327662) (lf 15772459235) (lf 3244315)) (node (lf 8486322024707362447494) (lf 99135754527523827993837576) (lf 136904835670185) (lf 3375481))) (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 132504104607919) (lf 1540282755513507862) (lf 2056371)) (node (node (lf 118209782161559) (lf 125357748158536) (lf 118209782161559) (lf 118209782161559)) (lf 103916399583387) (lf 68725987057741) (lf 70926889525345)) (node (lf 35736342732825) (lf 9445602264933595545760) (lf 1062977070778040484) (lf 3375425)) (node (lf 128104447385737) (lf 8560262142083443769480) (lf 62129722712141) (lf 1089588))) (node (node (node (lf 918828892453732484) (lf 688180) (lf 918828892453732484) (lf 918828892453732484)) (lf 1499191) (lf 66526426882133) (lf 2039929)) (node (node (lf 6789122479188201341064) (lf 1032276) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738221977645) (lf 53332690034775) (lf 141303419248833)) (node (lf 12013887651) (lf 125907571876035) (lf 1908841) (lf 3408215)) (node (lf 129204361715875) (lf 13758980293) (lf 132507057823917) (lf 1032197))) (node (node (node (lf 1712273) (lf 123157516910646) (lf 1712273) (lf 1712273)) (lf 855784546461073558) (lf 136904298930329) (lf 16846119099)) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (lf 69823350956091) (lf 1843297) (lf 3195149)) (node (lf 56628540153895) (lf 113812943986883) (lf 128108608659657) (lf 3408231)) (node (lf 11879686309) (lf 14966989007) (lf 61030076833871) (lf 15436144742)))) (node (node (node (node (lf 1597587) (lf 10201235480) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 8855446076609906966672) (lf 132507192074449)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 136902151184537) (lf 9224371956933029675162) (lf 70927023841393)) (node (node (lf 14966595743) (lf 138555109113976) (lf 14966595743) (lf 14966595743)) (lf 860289795624386718) (lf 15504007363) (lf 3522857)) (node (lf 89464347826477860678582280) (lf 128106595147973) (lf 1630363545496281162) (lf 3219847))) (node (node (node (lf 1630343) (lf 117659019165736) (lf 1630343) (lf 1630343)) (lf 7084346957107568115856) (lf 119311441748119) (lf 137454121795762)) (node (node (lf 7895918115861830975622) (lf 136352864600136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 102816351084699) (lf 139103322218715) (lf 70926621089857)) (node (lf 7084274890716363292816) (lf 5033746499) (lf 1892455) (lf 3547567)) (node (lf 8560081976655523119240) (lf 58829979639883) (lf 110016824868412175078228012) (lf 13422862408))) (node (node (node (lf 1695879) (lf 15301640244) (lf 1695879) (lf 1695879)) (lf 1396146674501730326) (lf 53332287348761) (lf 141303956054201)) (node (node (lf 7969822190145161560200) (lf 126458199326806) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557187757) (lf 53332690001951) (lf 3162371)) (node (lf 29139809902627) (lf 8412634141899923931268) (lf 66528037642343) (lf 3539287)) (node (lf 1053937981860438178) (lf 14832771277) (lf 139104127590573) (lf 425991))) (node (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (lf 66524279136309) (lf 1794139) (lf 141304224653501)) (node (node (lf 10537361557) (lf 128658162139236) (lf 10537361557) (lf 10537361557)) (lf 69823350956063) (lf 106390194929471084095471648) (lf 3211535)) (node (lf 96218610196643) (lf 127007486189767) (lf 136904835915977) (lf 3539303)) (node (lf 15906218149) (lf 16040714443) (lf 132507192058063) (lf 16912539772)))) (node (node (node (node (lf 565253) (lf 126454038577176) (lf 565253) (lf 565253)) (lf 62126769446959) (lf 14430134419) (lf 9445818464107210014928)) (node (node (lf 30238650343447) (lf 128655746220096) (lf 30238650343447) (lf 30238650343447)) (lf 11584834534455803985946) (lf 1810525) (lf 70927023808609)) (node (lf 12819095703) (lf 96718788228421268288241696) (lf 8634112179769926238370) (lf 3424567)) (node (lf 92919941079177) (lf 119311039013061) (lf 9224444023324234498218) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 128654135607336) (lf 110512261243017) (lf 110512261243017)) (lf 12550856883) (lf 999917878962176198) (lf 991285)) (node (node (lf 18143619768341) (lf 14630469716) (lf 18143619768341) (lf 18143619768341)) (lf 9224218816401005428890) (lf 139103322218701) (lf 141304224751841)) (node (lf 1335331) (lf 13624729795) (lf 13208364209916567142438) (lf 3227975)) (node (lf 58827831877675) (lf 129207314784459) (lf 132507057873069) (lf 15033475168))) (node (node (node (lf 927837191354318982) (lf 16643981364) (lf 927837191354318982) (lf 927837191354318982)) (lf 101717107859607) (lf 66526963769429) (lf 140754200232120)) (node (node (lf 50029859659795) (lf 138552827412566) (lf 50029859659795) (lf 50029859659795)) (lf 139100906021021) (lf 69825364418639) (lf 3326211)) (node (lf 125905692598437) (lf 1630279) (lf 57731273269289) (lf 3375457)) (node (lf 3288703019) (lf 15906611405) (lf 1957999) (lf 12886007872))) (node (node (node (lf 12013723795) (lf 109963645616186) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 1558297154224209946) (lf 1153060609606910140)) (node (node (lf 12684894365) (lf 128658296356966) (lf 12684894365) (lf 12684894365)) (lf 69823216672799) (lf 123710025212065) (lf 3162391)) (node (lf 127005338443943) (lf 127008023044291) (lf 132506789388489) (lf 3285391)) (node (lf 3288719399) (lf 8781650092566125297862) (lf 1080995317913796814) (lf 1187892))))) (node (node (node (node (node (lf 1204357) (lf 1032209) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 62127843418185) (lf 62129454063665)) (node (node (lf 46731190509587) (lf 126456320278586) (lf 46731190509587) (lf 46731190509587)) (lf 66524279119913) (lf 121510733439179) (lf 1720445434923434046)) (node (node (lf 8117414157133615939732) (lf 131957099724906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691372703) (lf 9445746397716005126304) (lf 3490073)) (node (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 136905372803273) (lf 3539313))) (node (node (node (lf 73735) (lf 10201579544) (lf 73735) (lf 73735)) (lf 91882494649641645491191824) (lf 12544200349672429617172) (lf 9445818463007429755056)) (node (node (lf 84023517546408279781031942) (lf 13422461000) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105016045559963) (lf 51133398294557) (lf 70926889590897)) (node (lf 35736342749209) (lf 106115557171377) (lf 130307766132933) (lf 3522875)) (node (lf 128104984289445) (lf 7969930299079227113608) (lf 1941613) (lf 10201636888))) (node (node (node (lf 1417373) (lf 12482723892) (lf 1417373) (lf 1417373)) (lf 837769598262853778) (lf 1777753) (lf 827445)) (node (node (lf 101715094462601) (lf 16107044948) (lf 101715094462601) (lf 101715094462601)) (lf 68723839311931) (lf 1135028616763637916) (lf 141303956250849)) (node (lf 11476983971) (lf 1613893) (lf 1044962122311188646) (lf 3490127)) (node (lf 129204227498147) (lf 1053955576194228418) (lf 139104127639725) (lf 16107217008))) (node (node (node (lf 1187977) (lf 109963377180726) (lf 1187977) (lf 1187977)) (lf 855785096552530070) (lf 136903762043081) (lf 16980598971)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 122610245099727) (lf 3547567)) (node (lf 1368103) (lf 56630687883331) (lf 62129453998121) (lf 3514795)) (node (lf 11611234469) (lf 100949364644900102929465414) (lf 62129856897071) (lf 15033491552)))) (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 132506252353737) (lf 111225898279995991730552880)) (node (node (lf 83572884127876) (lf 12483280954) (lf 83572884127876) (lf 83572884127876)) (lf 136901614297257) (lf 122610245001371) (lf 1720444884026638398)) (node (node (lf 4228112407) (lf 136355548954736) (lf 4228112407) (lf 4228112407)) (lf 864796144299327646) (lf 15369789635) (lf 3424553)) (node (lf 8486322024707295297670) (lf 99135754527527676485877768) (lf 8855486620552901755048) (lf 3424633))) (node (node (node (lf 1122439) (lf 105564391079976) (lf 1122439) (lf 1122439)) (lf 106114751766697) (lf 1540279456911376406) (lf 1859795)) (node (node (lf 118209782145171) (lf 126457259802696) (lf 118209782145171) (lf 118209782145171)) (lf 105015911276715) (lf 68725987057693) (lf 70926889525313)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 1044961022799544484) (lf 3440961)) (node (lf 101716705222793) (lf 8560262142083443753096) (lf 62129722712109) (lf 12214902838))) (node (node (node (lf 9961593105864873607174) (lf 14362001460) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638307581975) (lf 48934106603545) (lf 13872528070709319761976)) (node (node (lf 7969714099905612644488) (lf 119861129461846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738221977629) (lf 69825498701915) (lf 1157563659344281824)) (node (lf 15235113123) (lf 125907840311491) (lf 62129454243941) (lf 3424599)) (node (lf 129205167055019) (lf 14832738507) (lf 139104396091597) (lf 1089662))) (node (node (node (lf 1543675923) (lf 125356540198966) (lf 1543675923) (lf 1543675923)) (lf 1515577) (lf 136903761928345) (lf 139105067180253)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211743) (lf 106390194929471084095537232) (lf 3293453)) (node (lf 56628003266595) (lf 118210990497987) (lf 128108608659625) (lf 3424615)) (node (lf 12685025453) (lf 16040730831) (lf 61030076833839) (lf 15704580202)))) (node (node (node (node (lf 1597603) (lf 117657945423896) (lf 1597603) (lf 1597603)) (lf 8781505959783715651750) (lf 8855446076609772716176) (lf 141303419347177)) (node (node (lf 17044108140563) (lf 123158187999296) (lf 17044108140563) (lf 17044108140563)) (lf 136901614182553) (lf 9224371956933029609626) (lf 70927023841377)) (node (node (lf 10671579287) (lf 16644030584) (lf 10671579287) (lf 10671579287)) (lf 1581121) (lf 15504007331) (lf 3178801)) (node (lf 89464347826477860678565896) (lf 110514274869385) (lf 1630363545496281130) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 8855234388183685070992) (lf 122610110881943) (lf 1024121)) (node (node (lf 7896026202252887867526) (lf 138551887888456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9224227824150620029098) (lf 123709890977949) (lf 70926620958785)) (node (lf 8264866511433774596240) (lf 13356277955) (lf 1612349146718330950) (lf 3178821)) (node (lf 8560118005452542083208) (lf 113813212455107) (lf 132507057873125) (lf 688133))) (node (node (node (lf 1433759) (lf 15435874356) (lf 1433759) (lf 1433759)) (lf 11437260579666835849238) (lf 66526426882121) (lf 136904835801273)) (node (node (lf 1269787) (lf 128657222615126) (lf 1269787) (lf 1269787)) (lf 106115557187741) (lf 69825364451415) (lf 3187075)) (node (lf 95119098552483) (lf 1026930679425286276) (lf 62129454243913) (lf 3391835)) (node (lf 1053944579064430763) (lf 15906513101) (lf 8855504637150434525356) (lf 1105972))) (node (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 35737953558569) (lf 1558297154291458122) (lf 141304224522429)) (node (node (lf 12684861595) (lf 131956697071716) (lf 12684861595) (lf 12684861595)) (lf 69823216705591) (lf 106390194929471083827036192) (lf 3326223)) (node (lf 100616656707747) (lf 127008023060679) (lf 136904835915945) (lf 3359083)) (node (lf 15906349229) (lf 14966972615) (lf 132507192058031) (lf 1032199)))) (node (node (node (node (lf 1122437) (lf 128653061865496) (lf 1122437) (lf 1122437)) (lf 62125695672361) (lf 14698569923) (lf 9445818464107210014896)) (node (node (lf 47830836387863) (lf 131954281152576) (lf 47830836387863) (lf 47830836387863)) (lf 1414164371881812010) (lf 53332555817045) (lf 70927023808577)) (node (lf 14966579351) (lf 96718788228421268019740704) (lf 1876069) (lf 3473719)) (node (lf 128104447402149) (lf 128107132035269) (lf 8781713157805590528170) (lf 3441023))) (node (node (node (lf 6198790635083801870468) (lf 131952670539816) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12282388643) (lf 999917878962176150) (lf 1024101)) (node (node (lf 84628054252200188107210772) (lf 15033172052) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9224227823600260169882) (lf 139103322218653) (lf 141304224751809)) (node (lf 11208532131) (lf 15235342531) (lf 131407277777063) (lf 3375433)) (node (lf 58827831894059) (lf 120410416439491) (lf 139104127639781) (lf 15301640197))) (node (node (node (lf 139273) (lf 16912449588) (lf 139273) (lf 139273)) (lf 105015642841239) (lf 53332287332377) (lf 136904768684216)) (node (node (lf 50031738740763) (lf 14362329174) (lf 50031738740763) (lf 50031738740763)) (lf 139101174472877) (lf 69825364418591) (lf 3350935)) (node (lf 774711505958748292) (lf 56629748359235) (lf 62129454227529) (lf 3408225)) (node (lf 3288703013) (lf 1695823) (lf 62129856929895) (lf 13422878792))) (node (node (node (lf 12013756563) (lf 12482936890) (lf 12013756563) (lf 12013756563)) (lf 35737953542185) (lf 122610379350227) (lf 1153060609606779068)) (node (node (lf 14832378013) (lf 131956831289446) (lf 14832378013) (lf 14832378013)) (lf 106115691405495) (lf 123709890961617) (lf 3375385)) (node (lf 127005875314855) (lf 127008023109831) (lf 132506789388457) (lf 3375473)) (node (lf 4228259887) (lf 1712209) (lf 1080995317913796782) (lf 13422362641))))) (node (node (node (node (node (lf 1335429) (lf 92369177608216) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 62128917192781) (lf 111225898279995991999184976)) (node (node (lf 29139004497941) (lf 128655343566906) (lf 29139004497941) (lf 29139004497941)) (lf 35737953443865) (lf 121510733439131) (lf 1720445434923302974)) (node (node (lf 2214846487) (lf 136355146301546) (lf 2214846487) (lf 2214846487)) (lf 105015911309487) (lf 9445746397715736690848) (lf 3522841)) (node (lf 8486285992611741450374) (lf 1646665) (lf 136905372803241) (lf 3277173))) (node (node (node (lf 188423) (lf 11274715176) (lf 188423) (lf 188423)) (lf 97318524526761) (lf 1761367) (lf 2056419)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 103916399648939) (lf 68725987057749) (lf 70926889590881)) (node (lf 53328528793625) (lf 106115557171361) (lf 128108474179749) (lf 3309885)) (node (lf 101716168319113) (lf 8560226109437932765320) (lf 62129722712165) (lf 11275378728))) (node (node (node (lf 1679517) (lf 12885426228) (lf 1679517) (lf 1679517)) (lf 4094074917) (lf 53332287348821) (lf 696373)) (node (node (lf 119307280507017) (lf 16643981396) (lf 119307280507017) (lf 119307280507017)) (lf 33539064504365) (lf 1135030266232406172) (lf 141303956250817)) (node (lf 12013854883) (lf 55531042054213) (lf 1071984270166769830) (lf 3424597)) (node (lf 129205167038635) (lf 6241755211) (lf 139104396091621) (lf 16644087928))) (node (node (node (lf 1319057) (lf 12214501430) (lf 1319057) (lf 1319057)) (lf 828762948696850582) (lf 136903762043033) (lf 16846250203)) (node (node (lf 120409073901723) (lf 128657893703776) (lf 120409073901723) (lf 120409073901723)) (lf 35738356244535) (lf 122610245099679) (lf 3178761)) (node (lf 56627600613411) (lf 56630687948871) (lf 132506789404901) (lf 3539297)) (node (lf 12684992683) (lf 14027448523) (lf 69826572574799) (lf 15301640199)))) (node (node (node (node (lf 1597575) (lf 105563317338136) (lf 1597575) (lf 1597575)) (lf 12819226791) (lf 8265082710607389065360) (lf 111225898279994892218925104)) (node (node (lf 85771907383428) (lf 109964048269376) (lf 85771907383428) (lf 85771907383428)) (lf 136901614297241) (lf 9224371956933029675210) (lf 2105473)) (node (node (lf 10805829787) (lf 138554572243056) (lf 10805829787) (lf 10805829787)) (lf 864796144299262110) (lf 15369789603) (lf 3457321)) (node (lf 1384489) (lf 99135754527527676485861384) (lf 9150666052579047833768) (lf 3449251))) (node (node (node (lf 1237127) (lf 109962437656616) (lf 1237127) (lf 1237127)) (lf 132504104607917) (lf 12617996333166656798742) (lf 1859763)) (node (node (lf 118209782210711) (lf 128656283091016) (lf 118209782210711) (lf 118209782210711)) (lf 105015911276699) (lf 105181121517887267174711324) (lf 70926889394241)) (node (lf 53330676293661) (lf 9445602263833815416992) (lf 1062975421309026468) (lf 3473729)) (node (lf 128104984289417) (lf 1663051) (lf 68727060930661) (lf 12482723845))) (node (node (node (lf 1302663) (lf 14630469684) (lf 1302663) (lf 1302663)) (lf 1396149973103861798) (lf 53332287348809) (lf 141303956185305)) (node (node (lf 7969822186296669536392) (lf 123159664394326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311925) (lf 53332690001999) (lf 1157563658807279808)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 57731273498697) (lf 3473751)) (node (lf 129205167022243) (lf 15906480331) (lf 139104396091565) (lf 10201653272))) (node (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 35737953558581) (lf 1117015867454570696) (lf 139105067049149)) (node (node (lf 6241394717) (lf 15033417824) (lf 6241394717) (lf 6241394717)) (lf 69823350956087) (lf 106389051217826615441096736) (lf 3326221)) (node (lf 56628540137507) (lf 127007083520195) (lf 136905372803303) (lf 3457383)) (node (lf 15906250925) (lf 13893198023) (lf 69826438291535) (lf 16107233392)))) (node (node (node (node (lf 873787397950718084) (lf 123155503644696) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450033) (lf 14698602707) (lf 141303419314385)) (node (node (lf 30238247673875) (lf 125357211287616) (lf 30238247673875) (lf 30238247673875)) (lf 864792845495894168) (lf 9224362949183415074970) (lf 70927023841345)) (node (node (lf 12819095707) (lf 16912466044) (lf 12819095707) (lf 12819095707)) (lf 35738356162593) (lf 15772442819) (lf 3211569)) (node (lf 97318121824421) (lf 119310502125705) (lf 129207851638955) (lf 3359103))) (node (node (node (lf 79790579942186610048679940) (lf 125355600674856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8855301943827497320592) (lf 119311441649815) (lf 991333)) (node (node (lf 7896026205551422750854) (lf 13422805064) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9224227824150620029082) (lf 139103053766861) (lf 70926084087873)) (node (lf 8265006124671624773776) (lf 13624713411) (lf 1612349146718330918) (lf 3260741)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 139104396091627) (lf 1089620))) (node (node (node (lf 1695903) (lf 15704342580) (lf 1695903) (lf 1695903)) (lf 101717107957911) (lf 48934106505241) (lf 140754200363224)) (node (node (lf 32437539397651) (lf 131955757547606) (lf 32437539397651) (lf 32437539397651)) (lf 139101174472891) (lf 69825364451407) (lf 3195139)) (node (lf 125905424130211) (lf 1026932878448541828) (lf 62129454243881) (lf 3342685)) (node (lf 1053944578930204834) (lf 14832738501) (lf 9298240007368015970476) (lf 12214919222))) (node (node (node (lf 14161191059) (lf 12214845494) (lf 14161191059) (lf 14161191059)) (lf 35737953558553) (lf 12765570287955624935450) (lf 139104127525053)) (node (node (lf 14832345243) (lf 138553766936676) (lf 14832345243) (lf 14832345243)) (lf 69823216705583) (lf 106390194929469984315408416) (lf 3358995)) (node (lf 127004935774371) (lf 118211393151171) (lf 128108608430249) (lf 3391851)) (node (lf 8707709976289488486564) (lf 16040714439) (lf 131407411994831) (lf 1106046)))) (node (node (node (node (lf 1220741) (lf 131951596797976) (lf 1220741) (lf 1220741)) (lf 62126769446957) (lf 14698569875) (lf 8892402629997261095088)) (node (node (lf 47832447000599) (lf 136352327729216) (lf 47832447000599) (lf 47832447000599)) (lf 1414164371881811994) (lf 53332555817037) (lf 70927023743073)) (node (lf 14966841503) (lf 96718788228420168508112928) (lf 59930162274341) (lf 3506487)) (node (lf 101716168335497) (lf 128107668906181) (lf 9224444023324234301610) (lf 3473791))) (node (node (node (lf 7379382255801213173892) (lf 136350717116456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282388627) (lf 972895731106496662) (lf 1024085)) (node (node (lf 84628054252196339615170568) (lf 15301640276) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1548349) (lf 1135030266232520908) (lf 141304224686305)) (node (lf 11476967587) (lf 14161633475) (lf 128108608413863) (lf 3424585)) (node (lf 102816082665643) (lf 129207314800843) (lf 130307900350669) (lf 15301910628))) (node (node (node (lf 270353) (lf 1032244) (lf 270353) (lf 270353)) (lf 100617327796375) (lf 48933972287513) (lf 1153058409375531192)) (node (node (lf 50031738707987) (lf 123159932829786) (lf 50031738707987) (lf 50031738707987)) (lf 139101174472861) (lf 123710025195735) (lf 3449251)) (node (lf 1026913085091496068) (lf 47834058006599) (lf 62129454227497) (lf 3440993)) (node (lf 7315267629) (lf 5436465227) (lf 69826572574827) (lf 688135))) (node (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (lf 35737953542169) (lf 122610379350219) (lf 1139548160517701820)) (node (node (lf 12684861589) (lf 136354877866086) (lf 12684861589) (lf 12684861589)) (lf 106115691405487) (lf 123709890961569) (lf 3408153)) (node (lf 100617059360931) (lf 7896134315035445444742) (lf 136904835899593) (lf 3441009)) (node (lf 4228243495) (lf 53331750412361) (lf 1080995317913600174) (lf 688145))))) (node (node (node (node (node (lf 1597573) (lf 10200973336) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 62128917192777) (lf 111225898279995991999184944)) (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023593) (lf 121510733373595) (lf 14093889002892771967038)) (node (node (lf 4228128799) (lf 138554169589866) (lf 4228128799) (lf 4228128799)) (lf 105015911309471) (lf 15504023779) (lf 3162395)) (node (lf 8486322021408760414342) (lf 99135754527527676485877828) (lf 132506789159081) (lf 3252619))) (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 106114751783085) (lf 1540282755513507910) (lf 2056403)) (node (node (lf 118208171548823) (lf 123158724870216) (lf 118208171548823) (lf 118208171548823)) (lf 103916399648923) (lf 53332555767837) (lf 70926889590849)) (node (lf 53330676293663) (lf 9445602264933595545776) (lf 1062977070778040516) (lf 3350935)) (node (lf 128105521160357) (lf 8560262138234951729288) (lf 68727060930667) (lf 425989))) (node (node (node (lf 1679533) (lf 13422362676) (lf 1679533) (lf 1679533)) (lf 3557072917) (lf 48934106603593) (lf 13724936103171109584948)) (node (node (lf 101715094446217) (lf 16912449620) (lf 101715094446217) (lf 101715094446217)) (lf 33539064504349) (lf 1826911) (lf 141303956119745)) (node (lf 15235080355) (lf 97926681115943859833552900) (lf 1071983720075411622) (lf 3359063)) (node (lf 102816082649251) (lf 14027432139) (lf 132507057823949) (lf 16912523388))) (node (node (node (lf 1450129) (lf 117659958689846) (lf 1450129) (lf 1450129)) (lf 855785096552431766) (lf 136904298930377) (lf 16846250171)) (node (node (lf 120409073868947) (lf 131956428636256) (lf 120409073868947) (lf 120409073868947)) (lf 35738356244511) (lf 1008928926440472734) (lf 3178765)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 136904835916005) (lf 3359079)) (node (lf 15906218155) (lf 14027448519) (lf 69826438324327) (lf 15301927012)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 8855378520966094717072) (lf 141303419363561)) (node (node (lf 85772108734596) (lf 12885590080) (lf 85772108734596) (lf 85772108734596)) (lf 136902151184553) (lf 8191345281055680184474) (lf 70927023841401)) (node (node (lf 12819112095) (lf 16107159664) (lf 12819112095) (lf 12819112095)) (lf 864796144030826654) (lf 15772475619) (lf 3506473)) (node (lf 89464347826474012186542088) (lf 119310502125765) (lf 1925227) (lf 3187075))) (node (node (node (lf 1368199) (lf 11274977320) (lf 1368199) (lf 1368199)) (lf 132504104607913) (lf 1540282755446259734) (lf 1728691)) (node (node (lf 6715326495144419672198) (lf 131954818023496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015911211163) (lf 123709890977997) (lf 70926621089889)) (node (lf 53330676293657) (lf 4765294659) (lf 1062977070777794724) (lf 3522881)) (node (lf 6789194545579406164104) (lf 58829979623499) (lf 62129722662989) (lf 12885991488))) (node (node (node (lf 1433735) (lf 15033172020) (lf 1433735) (lf 1433735)) (lf 1396149973103861782) (lf 66526963769431) (lf 141303956185273)) (node (node (lf 7969822190145161576584) (lf 125358687682646) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 95509714830349899516968988) (lf 69825498701911) (lf 1157561459784024256)) (node (lf 1351717) (lf 918844288368394372) (lf 57731273498665) (lf 3490135)) (node (lf 837765199746654370) (lf 14027432133) (lf 139104127590605) (lf 11275395112))) (node (node (node (lf 1234000593027235859) (lf 128655075131446) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 31339772813337) (lf 1008925627905540248) (lf 141304224653533)) (node (node (lf 10805813403) (lf 126459138850916) (lf 10805813403) (lf 10805813403)) (lf 69823350956079) (lf 106390194929471084095537184) (lf 3162383)) (node (lf 56628540203047) (lf 118211393167559) (lf 132506789404873) (lf 3506535)) (node (lf 12684992677) (lf 14966972619) (lf 132507192090855) (lf 16644104312)))) (node (node (node (node (lf 73733) (lf 125354526933016) (lf 73733) (lf 73733)) (lf 62125695688745) (lf 14430134467) (lf 141303419314353)) (node (node (lf 47830433718291) (lf 126456722931776) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 9224371956382669815962) (lf 70927023808625)) (node (lf 14966579355) (lf 96718788228421268288241712) (lf 15772442787) (lf 3359031)) (node (lf 101716168335525) (lf 128106595147913) (lf 9224444023324234498250) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8855301943827363070096) (lf 122609976533143) (lf 991317)) (node (node (lf 1253401) (lf 14362001492) (lf 1253401) (lf 1253401)) (lf 9224227824150619963546) (lf 139103053766813) (lf 141304224751857)) (node (lf 8265006124671624741008) (lf 15235326147) (lf 1612345848116068390) (lf 3342661)) (node (lf 1400875) (lf 120410282221763) (lf 132507057873101) (lf 14362386518))) (node (node (node (lf 1695919) (lf 16107044916) (lf 1695919) (lf 1695919)) (lf 105015777091735) (lf 53332287332425) (lf 140754200363192)) (node (node (lf 50031738724379) (lf 136353804124246) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021037) (lf 69825364451359) (lf 3219847)) (node (lf 125905692565667) (lf 1026932878649892996) (lf 66527500755017) (lf 3318163)) (node (lf 1053944579064422562) (lf 15906480325) (lf 9298240007367613317292) (lf 12482723847))) (node (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 1558297154291458074) (lf 1153060609606910172)) (node (node (lf 10805813397) (lf 15301853284) (lf 10805813397) (lf 10805813397)) (lf 69823216705567) (lf 123710025212121) (lf 3522835)) (node (lf 100617059377319) (lf 127007486173379) (lf 136905372803301) (lf 3309933)) (node (lf 1433647) (lf 16040845519) (lf 131407411994799) (lf 426001)))) (node (node (node (node (lf 1351813) (lf 136349643374616) (lf 1351813) (lf 1351813)) (lf 62126769446953) (lf 981902380672499858) (lf 9445818464107209818288)) (node (node (lf 47832446984211) (lf 138551351017536) (lf 47832446984211) (lf 47832446984211)) (lf 105016045559987) (lf 68725987057755) (lf 70927023743041)) (node (lf 8191210140627843104918) (lf 141300197744829) (lf 128108474425541) (lf 3522871)) (node (lf 128104447402121) (lf 128106595131529) (lf 9224435015574619766954) (lf 3506559))) (node (node (node (lf 7379454313395251101828) (lf 11275321384) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550824099) (lf 999917878962077846) (lf 1024053)) (node (node (lf 84628054252200188107210760) (lf 15435874388) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738222026805) (lf 1008927827197264028) (lf 141304224686273)) (node (lf 12013838499) (lf 15235375299) (lf 1071984270166999238) (lf 3457353)) (node (lf 129204361732267) (lf 129207314768067) (lf 130307900350637) (lf 15436128358))) (node (node (node (lf 401425) (lf 102266795671606) (lf 401425) (lf 401425)) (lf 105015642742935) (lf 53332287234073) (lf 16980599019)) (node (node (lf 10404224882845128286226) (lf 14630764634) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 864795044787617948) (lf 123710025195727) (lf 3482023)) (node (lf 1026915284114751620) (lf 56630151028807) (lf 57731139051561) (lf 3473761)) (node (lf 7315365933) (lf 5436465223) (lf 62129856929839) (lf 1106004))) (node (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524816023605) (lf 138003676373211) (lf 1153060608667254972)) (node (node (lf 14832345237) (lf 138553901154406) (lf 14832345237) (lf 14832345237)) (lf 106115691405471) (lf 9445746397716005191888) (lf 3424537)) (node (lf 127005338427555) (lf 8486430125394151096454) (lf 136904835899561) (lf 3457393)) (node (lf 11879702699) (lf 62128917192783) (lf 1080995317645164718) (lf 1187924))))))
set_option maxRecDepth 524288 in
private def p1095578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a0445e87b50ffe29cc33182d50cf219ec193832903da0f6407d80488daf0a3c53d46d58daa0002110c22100821b5c38a49ab93560aca551c2d50cf12a862c48a9f88d6197254ec5890cad03c62d288c080e701cc078808c82bf04f40af4a9b951a29ea54cc14502860aca546c8490d762a3254bc63f10912a5650f8606952700e423580ce952302744084a8f92b627d2546c63f118d2a2e235865a8b5b16b44634a898bce1a02543c1cd05652a1620a863082670434077813294f729ec4624a838b0a195a540c57f0cad287652d88488ecf28743b34a7f8b12283a53ec5890cb529ee31c884894f30d34293492d85760acc079892c94ef012c37786e48b9316ec2cc45c78b92171a50ac07d142929d6332859894e718ec4634a7182f609822aec55d13e529be491868314db0ba44304a6b808a010c2e9430b891a07cc079894300910c261858053061127a628989e894d3027422a842a8f1b294c341476b8ed61e343cd868289730df41f383f50c39069e25c84bb009106960d381a50755299e022804705bd299608e830c94c7101c2ed85530b4e18124a7c94f004214aa530c3d30819297e13982e50499265e0178996931f118c4c74a5d8aee14ba52dc64514b3190c45e433d8922124c19e83c28ddf1e3c3774a57866a0f0a3a2c78d0e89295611c86308dff1e3437f4a5394a61e7239ec78d0e791c7e398871e94a71db42994a51802201dc4f24a4f8b2a0aea526c07b01d1292e21385330eda1d32524c2430c6128162268a04948f14243338630944328844f84a4586b2109a521c79d1483182c51fc7810efd28f62a986f294770d8451cc407070d28de1748682946b17841b08a3393621a02518c09d04ea27d417689fd049d28be0078013083d28b64cc84ee94571d7427a47618ec61d82514c01101ce2792158c62f077e24a41588496944f04bc4fa84ef144b1d1c3ac4a2382d20942510c605143f1e5450ec7970ef5286e2ff859694330a340674a178bb614ca50ac9fb0c611b763b586dd0f361a02509c5670bfd28461b9857108c60ea2507c4630cb5283622d8a0b825e13ba504c1690a69281e22b8a05880e13aa4fbc9f70ffd280e34f82ed131a26d238cc78d0e3128063cd89ff8f1a1daa4fec74f0ec61c724fdc00f002214624fcc21f032127de32287f893eb027421449f3843e181a4f8c5dd0d0127be20e80e8936f1a844db49ed851609924f5c2bd0cf927a60c0854293cf1984258867a93cb0f0c24b472f8f420c64371c6e30e5d278e2f3853293c3133c340460d8d6a101c30649df8bce14d24eec09d13b70b9412747918ada1adc32b47178e2e1e5c37d40858252021405d46d58f221b52378c6f10095276604e825093af26b41c349278f2e249a4eac2bf06311b9e0b185348da71b9c02046d18da61b424e9c33507920d524b7c079015d0b7616e896e93a30f4c1e78526937b17cc0bf854086f70dec4de49cf87aa0d3a4e6c01306f214fc2a185f30305272e1ea8354938327044e5882d0aba22a24e5c5630ab620d24e0c9c111e527264e285cf0ba227222e6c5070a55172e4e285cd0b9627264988049138f0b7433d49c58cee19e416d893093870a0401980c0938322bc2af883a926312dc49849bf86e214fa4c9c0fb07b2264a39fc7810e7d26f62f8853e9377168c29349b983de01221c4c3890a6526de26789b585da1a124d9c4cf133e26c64ad84268e971e343a547478f2e1d1a4d7c5510de70d8429946db80961b6c37949ad8ece1e5c39d49ab8c5a16624d4c5ed0d01171e2e380488e231b8c388470b8f1a1c2a4d3c5cb13250e261c4876e934b178429949a38bc2152c29a49a186c2109a386c2fb0e19267e2678684933b0dcc29f499b8d0226664b38758932f083402c49958ada19524c9c5cd00911c0e3b18702932325443ac498f8b0619524c6c79b0dba1c64126498b8e2e1e5c394478b8dba1e2a383c78f0e0d26263c5878d0e55261e176824c930b08e416a82b493070efc24a496992d21a12386c23904c51b7e36f870c93031744024497f8ae625f6147865692f7141c2b3853e92f31184363865492ef159c32d497588c619524b9c661092125c61df84968d871184361496f85b601224b6c69d0d0925ae34b85e10c961a0c4b4c78912cf1e5c3ca49658512195a4b1c6bb12c30a2432c47418ace19521c4c3890dc31b843a0495f8b76197c33c495d8d16256e3a5878d0f351e1e1b985428e731e1c39c49598bce1a0a4abc7a70c8a1eca4aac56d0d871b0c32a495386e615c423185430c5610f24a8c7970ecd250e1e58942929f14ac29483d7069d251e1fa8946929b07342d0494b8b4a164a4a4c1750ae6150a3b9c7970ee5251e1088058928b176c4714943879a19da4a0c62f054e124249fc1bd056d24f629a893b8e361db63c0876c82db05b40b7891d923a000249cc0e7092124de04e824e926b05a412649338a5a149c2bf815a926312d4024492f85b22492496c5990b4207cc1e680488de31bc4374c0410daf1b5c374492b8bb614d2368c6d1000124a628a83bf0b3d249e3b38532924b170c2e0804892470bcc341492186e610e21b4c369123f0eec1a0491d80961b543c886f092371bc40254919866e0cd42cb445982f6150a227c91908b222dc22788ba88b3116422488cc9233231446b844511d1245e31a86371179) (ReplayFast.packedGroup 6 0x23c2567c57d0ca9271e33084b7138d2afe1488abe959b118c1d54acb857e049c18c4ac9801a002401745bf8a1216fc2964ac780660e32562c5070aca14a22d7c5af080a1812185c6610cf619dc185849095870fbc52b4ac18cf207bc0ad4abf88ca196255ec40708be13aa55dc4070bba181255cc0a908752ade0b381651239127624e8ab5880213aa559c52b0a4e07c40ad49d193a2103218bc21f062d2ac60548262955f087c3db4aad82d2277a555c903080e22b2554c5670aee298c20388fa9547040425f4aa1884e28945024a9d953a22ec22388a6953b111422688a292b7256c3404a9b8dc61e8254bc36114952a4e179893494db087c13d831694c7159c2be88aa94c30a4432e4a5185e6093a17bc3f506f9085e10b860a85eb0bdc17a86f0945315b432b49cf851a19624e6c5710ca90176030805d09e5237e10f87ae8003000439b48dd851a195a141c94306820f5c1ea867684ff2134264884a84f309e4143827f104909e64158283108909c6138827905062102138c82504e2209a465c8df1196237426988cc9197132c26788ca91bf23b446d84c911bd06fe0df859c87d30fa41f983a8934b1fd419d843c85870b0c18b492d839a24b24c5c40507fe1bc24b5c6330e9d2516105820f029920160bf85468f7316dc2cb45a180ae0fbc2d087b9039d1fd6018802d08791fc640e88191396203a3f7c12f09e11fb617482f310c11fae34287e114d91fa63f0887113e221ba3f3c5db0b211f8e08b80e88fc30bcc34247df80a6139a3edc051009a139a3ecc11b01691f56288853e80c72514472403d80c600f23e9c7cf104e09d440247cf850a09cc40447cd8156098a3e5c243005a00bc13347c7808a03a23e2c031005e151a3d8c13d0f611f0e403828d10811f062b8865a8f7f0efc1a047bd8afa196a3dcc59703ce16823dbc12f050a0c723d8c1e302b51ebe172827302d209343d5c98b062d1ea628889cc8aa315444b547a58cd2273a2e5c6610b951e8e34989e08f2f152c4d240158f8600523c9c7b70fa51e3e3da87ce8f0b1ebc3e647798f561e5a3b1c7c70f251d4e3dc878e8e9f1f143c247438f961de239ac7c10ec51cc63d887528e4f1ea43a742238f461d0a0afc7bf0e69019e3de873080b31e94393402b85f6088a00dc01b0055007e00f815e807f07fc033403d803600fa01dc01b007500de00d803c802f016c00b402380b600da00bc023002d00de0118036801b003402c400b80160162004c00900b100563f680148fa71f8400a47cf8fbe00523e6c7d900291e5e3ea80148f271fc400a478f8fc600523c2c7ef00291de63fa80148ec71fac00a47538fb600523a7c7d300291d0e3e680148e6b1fa400a47318fce0052393c7cf0029013e0278014809b013400a403180620052017c02f002900ae015801480a3014400a402d805a0052020c7270081000639380008e471de439a46f98f1e1be2390c7930ea51c163c987208db31e5c36c406f8e6201ba37bc7310e451bd6398870487c71d8c1f146ed8ec61d3a323c7850c8d0f8e3a183e280df1bdc03746d98dea01ba020c6ed0081000636c8000929b145c333894c925b199c49649cd801a27320b6c02702d912e601884b8942b01ec50a4a0f883a29424e7c41d1451172e35f85ca9357199c4d549cb8d52298a4c9c50913250ac633282b0810b09f404249af8bb626ba4dec6630cf526161498aa092930a4c54943678a2626f2111c6631309028e02f8222804b0094051434780520d9a00cc019068d00d62898948802f005c01a4037802e00da4a0c629128125be2be8a0e82bf078c0af47ff8d762a8a033c0670ffd01a60348a60804300844e744138042272a208c02d12dd0e0e018838286fb00c41be438180620e021bfc03106fd0d4e0108352807f00ac01f440f80d2104a206c069081908de0348410811701a4207401d803a022a046c01d011908ce03382328463019c118413180ce08da032c065026104de0328136807700ac01d403d805600f24a3c031128d02be01680ae816300b405840b3805a02ca0c4c02f0311060e0178182816b00b405a434f80420d3a047c01d011d08d6033823482c3007c0b0413580ca04d20c3c02f030d062e017818a830b00bc0c249298cca24a21aac02106a90d46010835086af00841ab415d803e05720adc01f02b504ce032813280e700740394a578792295a4e9c02113a529ee2bf865a8fff078411a4795847229c238ac12f04fa0c6236bc101098a011c1704697877a123227eca7b09fa2a6c4bf45b9943e1a0a27ec6d709fa08bc54d87ff0f6a2a5c463866305aa16e419645ad8c360fac31144fd953623243ff87b5118616b434b86910d3a231446388bb051e13f22d6c8bf118629ec54d828f0b5a2a7445145ad95360a3c54088bd0e2a1ffc3da85ad11762a5c46384fd8cc60b5455186590cf6069c27e81ed065916b62d6854b1192178420386050ef61e5c3ca8aa88b5b168c2d68aa38cc62a8a554c8c905c61a0a2fac3bd0a1e17d42cb4aa78666150a552c99909e52a3601c80d094e70a3c54047758f261dd24c9c5bd0b2e0f2429345b98cf2264c33d45b78b6e16e402446ef838a0aca025c6ef00951e061ea852c8eaf0e2c1c6832f068d1c5638a8a7a8dd701043ab86ea8eff1dfc3c0875e885b0274137825113fa10b238ac28f151a)) (q (ReplayFast.packedGroup 6 0x1e02013c027156d114e22985608aaf155c5ca4b7f8bb62dfa1d9c3b317112bce3508af295bf2bdc56f4afb8d422bea2d0c3f70b41269631589a49707154c59148058a2620125aec517170517d633285f4804b04240124add840e2b7226cc3ed175505260a484d8827b04f45ae47fb80ee1fea4dfc9bf178327dc004800d00161f124cbc9f7132d2b260058ac8977f0a3458649bd85aa26f25dec66115092a9e553834e93af113439dc361070e249c39d49af847e18c22b0c561135e0d844eb4bbb8d7619da24fc4cb093e13aa0c9c033050a064a5dcc4cf13e12aee2b18aba94ef0bb45b94145828a060a00bca77002d18360b98260895712ac110455f94021a2228ec55f00660a14097821f080e13cc3ae875f0e161cf451f8193158e147430641df83ba077c18e4bb782c205325dac4cb0d012ece3318a549763105452a4ae3888a2b8a2a7c2730a9e05a429a8baf8ee21c7c4c345b98bba16e42ae4bad8d42132c4da4bab86720dfa5d4c4190c612e9e2da8676974b134c4d04ba38bfe29d2030c21900c12e8618781430575136e20d86308137026c26d8428973f10740738669092126ee1a189ba973b0efc24644598ad611625cdc21f063924de176893697330cec1bf4b9781ce0ae25cac453152d2e4e0978a2c97230cdc1aa4b8f81ce12525bfc55316fd2e3654c818280e30344067807101692e2e1d48af107552e262de834b0b2e0fd41a04b878b0a2e161458656830b09940c282629707199c0e6859e8ef308fc12087788207038c0814b8188de00ec1d24b7f88aa2a5a5bec50d0a592dee1ec810100912de62d486630976069c4d38b7785ae19e22d4c6630cf619dc16c89a6875f16a41d78590945328a443646bf8d7e08bc31146a78d1e1a9c4504b758a8214fc1b6818100612dce136824c96e304b425384ee96df18bc1308265023202c25b6c84710ae212c2a9836114961ebe2ed8854843b2094429884110ae2114421884f043e1ad43d741af8362194c0d74061843a1bc2001c00300c1260600189809373000c4dc430b80060c2a572c00315c92b6e0018ada938b000c4e24ac980062b22496c0031259013e001804e8fb7000c3ed47b980061ee2026c003009900b6001802c8f97000c3e5405180060142017c003005d1fd600187f48063000c01847c580061f124d2c0031349171e00185c6834f000c0d345b7800616da4d3c003134d272600189c885bb000c16e45cb8006172a498c003126124ce00189328093000c024492580062492497c003125d2dae08080f5056d2da62ed8a9696cf134c3404b65879a0f0a26cc1e509b12d8e0f5823496c303cc07441d783ae07d25afc6bd0ced2d760f181ce96b71e3c320806696b3133c2228a3096af18d40334b55813a02ea5a9c4670ca9273623389cc965b199c28785f716592d461bf8440969f134c2144b4d825e02ea5a5c4d30d092d262648428968f1aec32b49c3891a0fdc2cb4185841a0612387c9c30e061c3a592cb250e4d10ae4fe842a968b1adc4ca4b43843e2d06203860a967f08441874b3d83a20ae259dc26d05d6028412749d58242032a172c26d05ca275259cc5730cb52cde32c86550afe0a5238bc0bd0e2e0942216c16906c210b259ac1830a8d0be617c8099049d2b2e265868508ee0b8c06982b485cf0b9c56549eb8b4627aa26cc2a5039d0d7626c835c9667132436f4b318e9e2cbe31c8726965b072c2cc4117823a045c15b4b2b88ca2ca61498658964f18ec3b14b258c7e1d8a591c361142d2c862698a30940b26845128a068f6b266450240078ae20df2002c6290c5e04d408689ad0921000e3da8007000a000c58fc6450e4d26b608881348dbf1ad45024315935a0e2a129c169013a0d842ac803314d21d343a886df0dea1c7c0c880bf062a094a48ec36306ca24724dcc6790cee14a408089b8963b0b8c15a4b1b81c61252578c333070528ce15a81e505751fee08980ae83fb093c0fe82508bcb1b14578438d8b0200e41d3406180160034016405b80c2016c1c687fa86bb17941ae8a3296331b1c4b04b178d8e2b3e2338ace9303173c4c04af78a0e2bda58ac285025e0c6a0b2c1650a692c06287865f0b7615a4580859896270cd41e4835095e70ba45794b1186c20e1a3c0c5090f02142429685290c1e15e448c834e961f07ec0c84af58cbe2bd2586c46b0f792bbe294852d0afa0d3a529caef117126a62f6835f14a626a24c5c061131526762b8899c8f8311ac3e04a198152119450c492188c62482585c2e914db0afc5364a45948a150a584c2e90d092c1e2038ac68fc71f8c24a4af995f21232582c52d16071ec42cf4b018f6214a257fc41d15fb08f43184afb85d211e615f871481db11342038a0501da13ca201c4030b5218121e2c477078a11e257cc11709292bde2b4899c95eb16ec33e4af3825e0c623fcc7f9001200340058726820f042c08380be956b002c3a744a989522ad2578c57712c92bbe4328811157222da036c06d08512ae620a846515712bb626c89b113512bae42b85e110a52ba642a85dd10ad2b9e04380c095cb198433d86790ba224c2571c4cf08510096036802495c314242944adf8a0e25ec1bc894e931b26343414add8286073a56dc9c7124a271256cc46b159d2b5e45082e510e9271633089c495ab118c4e64ad38bc2225a568c8f30bba) (q (ReplayFast.packedGroup 6 0x2aa41b0836302da277c4564aa98ace238c55484f298a3243c47d8903189a298e2f38a4a894b15fc2b3857d05c615240b1818905f620845bf86850f361e7c3a58761084e12941b086dd115912962b3889711c622fc53184a50dbd2dfe47688b5119224042528a049043243c47d86dd12051fc64108c430fe12086459890d11b2241c47f8b7f10411fc661282e31846268c342879b0f3a1e843a58a3f0dc610a42138c4d18a20bec60d809d102a1fc440d4c51978e0d84453888d105a30244074c4d91f60d8445749a3916a243c484890116fe208a47ac189029918ee61e823f0cd2004c171854906aa274c1a98047079e2d741c885710b1230cc2638c4b0c5618ec47a867d0cee0584150868d029a058c0f389a3189a313e47886dd11dd31362af8bc6934723ec48185e71345079e0f388f6989719a4624c4950546311e33e8c458c7623d647a8641118d310e354890f0d26239a354c6910d511f6602b805518860c3c3ec8291011a0332621c2fb0d9a273a354c6a911d931064878695113530f63348c3d09be30ac61d4c3f8c7e19144634c3d984230ee2ce8c398c6630de31e88c4986b230c31b890a98672d7426083f898632a14292850d047e19a4009834f0d5e0f245ae849309820abc29d814c950b143411f8669150916762ce8910985f235c26788e8985b144c3184c2b8cfa19dc16a86ce9853308431a4c27899e238231ac63b0c6930966128c271022114445d4c27888a112c40a4c25919a22dc22d8812984718f445b4c218cd2307c1da8c00983f19a424982a30cf9307631b88489837218c438886f10da272c43446af8a4a143411f866900260d3c1e483cf09260fe415783810a7a0532351c6a3121a244435788ea8c6b18d44884c199832216231ac63511e9306631a885098070b640244bd589c2043c2804b9d87320f3c1a74b6b82da09323dcc04907721ee22cec63910b5166e2ce86250b352b9e0688a7b007926ee332841b173924e620e8938933718ac283843d08760fcc5cc45eb82ce17ac29a46a78d4e227434a89128d631dcc37d466b8a0e15ac0aa894e862f28fc39f860513760e1a143c6b1050e0c5a2dac507180513c6017826888b30de40184327923a150a11ac50708b107fe31a88f683db1d8427941e78c822322094c12915cd06d65ea82b2836706d40d981e9046904ce4cd84f081d70f6433586bb03da0cac19380fb052201240f382b7056604cc0868241096203aa0f6c3d90cd607b402480f516d60ad40ff823f046616d40e84329851e0c9c194822b01f601222abc5e70aad185e0bd82648c27185c30981f4982f124424680e30772012260ac41b083a057a609c4cb08a228c2608c28d051600ea377c66705ae1bba607cb6f02e600ba606c6630c61302e0f281d298131ad460446dd8bce1b744ef4c09843e2c5217bc54105ee150a0e4c1c90015301e0c081730b19301626383f30d02151c2f388d085a70b4c1688048980715a44df4c018cfa2ffe16c82d700911726313862b0b912536313862b129a166449781f3079a175a5bcc6bd16f12dee0e082b28c7718ec31f885093ef27dc5bd4b8193ee2e025bcc9f716f116a64fb85a8800727dc001498193ee26024dcc9f713710c2e4fb830a95cb27dc57249c593ee2712496c9f712591ee64fb87b8801727dc005400993ee0022006c9f70019171e4fb85c6834f27dc0d345b793ee16da4d3c9f7134d27264fb89c885bb27dc16e45cb93ee172a498c9f7126100ee4fb803a806f27dc01b494793ee251a024c9f7009124964fb8924925f27dc497454593ee1f34004800d001600c42a24bfd8992268255ac9f7001a2ad25fdc6650b2d2fe648782ed11352fde434816911c52fd6176824e8f1b17842a9878c97e7197c4c943a193ee15c41d283a108d600ea5f8c9f7124a16625f7c9f70cc60b6416b82a3009224c41dc8492926f27dc1328543126e15025f6c0f50ab51a8e5f686a30d4a239a5f6c8e90d52242a1c5c35f07fa0e2a5f5c62d0a861f54107818297d311344d049a38d12280429a455f8bc2157c4d14be78d3e2f961768688839f133c518411f8b3e165c10581ce816702cc08f4be38b2e167428b8209039d2b6e4fb86bb15b52f6e4fb85c514f226e23c3c63d10911b56147865914f61aec5ed45378ede1bb422684cf134103560b485590a6d020e293852f0756143401c815a80df1ba436a808301aa01ba2bac5750f0d2f860aa894497bf090411f87268ab7044c2ad4bdd8bce21525edc8510c76216a204c9f70c3618641168409034e0b7433f4bd9823201fa5ebc9f7035600ea546c29315192f560db859297a7118c26c4bd1899e21725e7c3cb07852f3622284c909d5276e13689da979709b413d88269473010c262455b80ee03a21a2c55b068a115c51c454d8a9a152c4574bc993ee00240014bc7917e2f1632288528f5f215c3d78852878f0f941e382369787274c24b848d01ea0f542624bb9824225225d5c17704c12d36044827d16992e5609a813701ee00e40664b89929200e409a80f701992b7e4fb800b001a00243b14ac9874e0ea41e78354956f080c0da49378232251a48ec20f0f9b27dc564425388aa094a1d9c51507651e0613a89368bf7159c56f45f98d3a2ee22d9c23d0f9913062fc80570bf512f625e80450981094e1398252805300a448e45618b66) (ReplayFast.packedGroup 6 0x22cc20d854e91b3179c54b48b393a60d4c1ce87e3082a10743ed47e38cd2125407387c78fea1f6a3dcc6690ced1e2e2b98b348d97115c46646c1801a00245ab8ab48d5f05a4495468f8a7219a44e9805b0d46312229cc9d30b0e1a3c29c8c45061a2eec30f46a9891a1a9e20d841d00a11a9600680090f8e0d52347c53913a6016c3518495188a014c347861f0ae228545b0867c8d47106c20e804e8d23310c48a890d0d3a23aa347c35306ae00443e3442d87220ccc1a94303922a243434f889e81c323ec41d88af10e2207421688d480b7016c00980e10cd20c0c28685250d1e002c072811d091e295c1dc81cd069e16642b485790bfd1a3e11f820d0b3b071c0a6430381c208fc02d801306aa274c1a98047060604740058997038e187c2c48c450b3a2eda325c6911881187e52d8c188b3b19a4315854f8cfa0a8c24a4303983e3112161c83511de23c4435895914022ab2138c8c110ca223c45e88c3117e20bc2ee854e81c3004c00780e10c4a18ac28f835513a601143f1848c81c3016c2ce839b07220e742a4861f0a4a15a42c0834d0afa15e40708a570cca15440058bd5023a19942a8800b022a0464171843f0922113c31785ff0b32050c16183090a021a8c46886350f361e2c18182710c950c0e462863d12210b0e227811905c60c0c13286cf04d619dc35188d10c6a1e6c3d0878b0dc6192c485883d11122274488821f058518d634286830c76178435446338c8a21ea2a8c21104121662070c55101c204740058997041205343178629092a03cc313c67d1875038624780e10016265c104814d0c5e18a4246461f80b6004c1aa89d30b0e011400780e9091e14e424a841509ce311433e86770d82299a2cec01306a60d3c2868525008a0f242a8c5510b0f047408a848f891e189c24945518016265c2a882090c5205322a8c00f0016265c0748209092a18bc0a6416d8aee05b431f853790a6212c427885d10ae211c29b80ee88a7245448386dd11fd07fe203845281df214c42588551706211a02dc05b00ae015400981ff0a1a149407783b515de1544186425f882a10e207bc8371106225c5368852819b033406780f7011908ce4718883112e214c23c881883a7191442b416197ee20ca077c1ff0a4a143402d805700aa004c0078311061a08ec2c380ef0aee2bbc1448045008e03a40b084c709c6137c1fb8bfb03a605340b1825f046619845dd4233808a15f42bf803d0aee003c2a4816d18862084046859d019a110c119459d984a08ce119863d0adf230436e88be84672dfc46d41618c3e124a077c05b03fe015402b8311061a149428682e302c203bc1fb8bfb04660d342a8cc3b0a03198416e867c846708ec009834f180e15ba077c58700ae0154009800f0b3a187c24980e9008a010c07980ef069e0e741cd85810a0208cc33e844f0d96234419689a304d618cc4888551121918ce2278c350aa230da30fc0550026003c3138665091e13040748045069e0e441cd83f88b3b004c0078415091e03a4022834f073a0e4421c4587847614942868057002617d42b48181069e15be0a6804703a5058602a805b00ae0c4411d830d03fe14942868013001e0b8c2a485790aca172c1a78045008e03a42b78493098e138c26f83f7089e1ee446881d302c21a140a6879b02c61d2c4d186dd115a2684469456f80aa003c02280e9008e015c18685cb062208ec28686270cca123c0e984c709be05340b1856f122a241c47f81610db915be2b7816112261a94476456f8cca15bc4d186dd120a18dc460456f8c66244a0ffc05b00ae01540098353073a0c4418681ff12c21aec62245398cc231120ffc05b00ae015418681ff18760c7e33e831f0ced07fe330863482c30584554891082c31a3c34c88ea80b7016c00981610313160c2bb835282c3016c11f866900260b8c2a481610a1a15e4292857b0aca0d3c1e48b5d0312131c27184df089e07fc2e5867d0cee0a84346814d02c623444b489a304f21b74482427984f2192a0ffc8d1134630e448888b311b2155c483418980b605840098579069e0f245ae85650af61494286823f0cd2015c171854918422a1424986af055e17640a6818905f6058c0ff859d0eda14e44d141ff922618cc48a416180b619a4009854906aa274c1a98047079e2d742b78587189618ac614816107ee015c62384c7047e0a840a6816303120bec118861f0d1a07fc48b89050dba23f22cec79d0b3a1a9c34141ff83fe244a554c69311d1268e47e8637117d2346489863910b9233e0b486dc82db22cc0b6890c8fe3309c46746a991c6133c468463b921e235426788e680b730f411f86690026003c17183430a9218ec286857d0a4a159c2bf834f186200f402283c9098e138c26f8b5d00b61ffc33e8677135a0234150868d0c9a193c068814d184a058c06484a50d521784344879b13fe14e64ef8539115a1f661b088d28d53268c46d44a59202225c47188d1106e23e440c85f907b72a6c604405b898e15f42bf803d0ace003c2a487f10fb2110c32980c900b622cc0b6c91511b2241c47588ff024314dc5c1405b8a9215f42b380c90d52016a064cc5111a9016e2be857f007a159c11f83db00ae003c1718549184612940468c5116fe1a143cd879d0f3e1cf43a589ff147e1d8402d8429084e02444ab82650192306c09080a1013e)))) (q (q (ReplayFast.packedGroup 6 0x2b4c44249c9883a2722488cad711152226444891105d22272089c11b02252c461768876960f30bc48941138226123a086c4e1021a123a569c9f1110d04360868502938719941de89c28aaf089c0fa41c98392155a44dcad311351f660798a4c8aaf29d448e85570bfd0e1e47c88ad15561f641c34ab591c61bcc4534a3b908e213c51d8852939318bc13487cd139200ba0eec60b03ba1812557c811105e2abc4474a1590c621a443384071429288e43189a110d928564318b1110d9284e55a800b165d2726317817d04d1262645f88b711762fa445149458c5e25143514963917e2194511882e9003017440049198c66210a48bcbc1100a1f12483c5970416167a440c881124621aa475c7630bc221c43f088868ec7220c3f0886c8c7321dc176885e8b43145c0e1859e885b0bcc432415d873a0e6c27f411f910a0ba444c4115801203a202dc05b023e19a429c85a108360cdc216811502ba149452a86390ec60c3c3ff88fe913f227c2f085dd11f1227e47d85e712051d8e10182d711fd18e649888fe82bb047c33485a1085a106c08a83370a72016c1ea83570b12106c31c866902ba3112352c4df07f1057652a87ff05ae0c3c101815d0c6118e64988c448b43016c1ea85390b42147c2928aee8b43104c02d43518aee160c1a842038412080c0fa459b860a08e459e442d866e0cd420d86690b3e154448c82af092e0474216447b838a167a150c3f90019045608e811482bb08fc0ae429f8cd215440e28a750b3e0ef42ff416d85560a7c0fa411f80b60f54150851f0a4a047c332855102da166a184c85d10ae214c4238a15109505b6332801302da168408e800c854711f45fd83f70bfd0a1e203873a82db106c3328011077e0a8a08fc2a10a4a147c02d83d50686047c23f863906660d2429c828702da12c447f416d8ace04742738057061a05b4180c6bb13910a1e2bf8577023a11fc23d84c709320b8c27184dd001a23fc49882870612110c23283010d4a1d3e3a7876311ce1a7c44947638d3a1a8444d474f91da243c35a88a08d4b152434b86850f361e7c39e87610d4a228c45d88c30d7b2af440846a583a619144128847109e2c1c40346979192192e322885c864312cc0244311823a138c4cb800d0422151a184c3090622272416e8321041207d208fc05b0c72004420d8335023e245c24b43038c960c0a34ac8c11192256445f40ef81de215a31cc2a10a4a147c02d83d50b372bbc29cc5870a7223122c3c6391839155e0a6804e8a73191442c4501918622ec35a888e885b0fdc0064411882223ac350889e88231a543498892863f08ec11e80508547047c24b411580aa045452b84968543016c1ea89d3085a104c5c883570022106c1ce811f188a19842588497023a187c14384e700ae0c344b18310850f10f4318825b08220c240dfc6bb157d047e07a811501d1016e1518665023e14e428f805b15ea0b5c16c82a100920f242cf405b8546199429c851f0aa2047c02d831f023a2a5c0df857d06922cc20dfc31f023a047c15186650a72147c2a8805b1552155c1fb800d037e0a1a18fc2a30cca14e428f85510a4a047c02d89bb1272140418f878f00a20ee457786371569019e59380668a73047c151866500b6274c2c3883d0a0214e42ab83f7001a0d4c0288b310b03160c2b885fe8aaf19945fd859b0c560abc24a45398422246402745018cca1234247862b055e167a143c0090ec506fe2bb8a12823f0a8c33281bf0a3e154402d8287023a1684006811f0afa04745ab4449882a1af2143c2a30cca06fc28f855100b60b8c2a489bb023e0e741c88581069a15f42bc831f0a721e3c01680590e9e005421f8793164a112457a86770a020af4346878504f2262414345398cca107434b8008863f0454026841d0921047e554811f069d06fe151805b0cca274c2c381bf063e1a9c24685a107ee2e440238be2863f274c33286a5001a12541aa862b023f011c08f41bf842206fc5f142a380b614e42928907063e19a415188ff0cee19f416b82d9053e0b5402483c9069a0d2c41e8c1f005e00b4263830f04ca193c2ab496b855a18c23b1c96b0ec52da6500895896af00340048b308d5719a449c87b909190a8e33480570412080c3518a57107a125402782a301c60d2c3554a9780120fbc41e45578a3e207c554883d0e9e01442ab8565166920f6334841d171d155e3a187930e6a1cc42ab815e903f19a45d8431f952e23fc330831e8713241445888fd107a235c40f85e706c200cc1c44adf888210e423287fa8f0f1e1c56f4b358bfa2f0257ecb1f0f1d2a1654288c895d32ba442e4aa987920cd41a7483391ce238c47288690d5e20ca54bc9070a72147c02d8309061a015c3518a5711fe198433e849501e62bf407446ab83ea0122325cc410c961aac4504a85916a111c46d4a1586c21e324b4c909116a243c46d8b691201245e33088fe9223244c48288b111ae23f44ac83611402278a486c891111a225c5c1889a920f015452b858691ff1e1c46388b38c8a216a3c3c63f0f0d1ee652b833500a11b065ee88528d7b138c00680090fe91a3e1c8854f86660df229cc05b13a614e43348c45183e1ee434786b90a9d1a3e29c89d3188a19a4347805b0d7a1b0416a867c8d83307c3dc85870d9e137c36046bd8a72274c6228c1f0f7219a402d86bd0a9f) (ReplayFast.packedGroup 6 0x1ab4450415d8d02179c0ae435190ca276440842d185a2244c44e86a111d10b46168869b0d32224a168c8ed0d662282143c361088e292a0e5c855118222644728b4d103505f6342815d13e205f20cdc1bd0aad06260de819b03e9057644c89b510dd044e20d8af91386241c0064003882619a4001861f02261a3433b8189127212343a383c906a21a440e5815d0d56295c589823f185a070402b8525050d072e20981c507920d44334805b060617fc16888d28313104c334800302261a3433b8189158620f4592823f16fe31120e4ca8512d1044e30f8003082619a408981cb0392123424886ab0e8e250452b82a9185a0b5c0f78057188a0a1e28f857f050d07260e581130c3e000c209866900b62b0c41e8495054e07243ff86770c9a193c35b86b90c622dfc3e38c2d028e09841a943ef94861a021a9c54906a6162425241c9882619a4001861f0396044c5618495054e07241548c45098e152428f85250ace05340b183ef0c7e114a1f7c85d10a61b7442a428794aa23d20e5c1130006104c334805b0cfa072c3558747047e2dea0e5c669039208fc159814b0c610726561883d1649044e30f8003082619a40e583ef127212342488c170226250407282a903de0f241a883bd082617fc28b8287039117fe1e48351077a013c2ff8a750a3e019a1f7c1cb0c3e000c209866900b621b40c482d905ae19dc024864d0d720f243f141898312072c02d841310da1a3c313868f00b6104c436861f000619a41f788d9162615c415286308d1f016c209886d0c3e000c28f856713860a9452341898312187a0e5c61f0006104c334805b11a61a3c33e81cb1272123460b804f00a207144d585ff8bfe16042b38b128397016c209866911a6072c313866909160ad4120806683971a3c02d84130cd2234c30f80030a3e159c4e18a1b09160ad415b8241039601343c3468f882619a433e861f0aee3112313c83d00cd187e313805b0826187c352886d00061a3a436c66916ba122c3c9468f90da1a3c46cc62d0cd2122c52748d3847e2a1a313c4130cd2189a152c241054a013c5d1486d91a60f2443648d38cd21254154859e90db2ffc61d4793847e2f72352c61f022630ea0b8c1710425187e352861e8f13227c34046a5882619a4001851f135e1a923a3c669091a12441e480e300911cee43782ed11311a9600184130d562b0c347c83d1661167607282ba8af7090431841138006104c3348113182d11b611f8c2c873f27c42ee8a94873b0fcc1fb8546850f144c2ce817f0015044e16b867c819308fc13c40038826107406489d300062d745ad400381920d5400183530b12160c1cf839d008a274c236841d082a18bc209866900b6152414387ff0cee1a3432786b90d1e044c2bd468f811a04d406880b10af7098c252c4a503cd14f63218854894b09c432082c2870312944804287988a0326001846d083a18ac20985770afa2aa45dd862b0006149457783cf008a1054236857d07022aa42bf8577083a18bc209866900b60d0c2a488ff0ffe19dc346864d0c9e1ae43658287019222b447c88d312122394555889f0e75032629b86cb011a00f429e80e50226123c0668263098e094c06484a513e20e1c3cd453d8d9604d457380b104c6094c44f84a5070e1e6c4ac868102fa131c619859d02c624ac3b786e1142a0bb4322888e894b23ec1c484a484a7240441f88b511b621d4450825310450a1e20a86cb083a1cc460a8793002a1cd43a985db050d11b62b3857106a5000e001861e8337066c1094279809e01440268b34800709e4001417d97f221c2001c41300060e74554841508da2e74292817d18750e2644b82ed10d905f620a8381128a10743158b7902f9000e00182799876107459884130cd219f42b4834f079e2aa42b28525083a18bc3158b5d1856251434784df09260aa40a6853d0a761a92001cc3b17c60d3c1e7841507022aa4292841d0c56104c0018b79128a05f62c68bbb09821a9459880b58c5e18ac5ea4003883a2cc420a844f082619a433e82d50cee1a3420e8be3069e011404683cf15521494317862b00b60d0c2a48b5d17ee15ec307803d016a131c24489ad0576071c0a1817d01960244089800307121e2413c89a31162235c48988d912090e2626389670e8e10a44698c0511b505f62278388816b00f420a844f083a02341c0862f0c5619a424983f901ca05f409a80b501960e262c3838912252fde209866918552f8e2098669069a300461d4b9b920622645cd883897bb073415d42c390d6225417682c297ab002c0b8859c82fb002c0be859c928b0394270848e8d1f1054292851f0d1e25122cec59d0015251648b894516692eee3348b5d00a22ede5fd89070bfd104e29c8bb1176e198420986770cfa1aec53383548fbf015c3ef4bb7988a2ec647f86610a7215f4292851f15de0084022804717760b7c33e43878e7a27fc419838713c6277c5d88c4d11a92ec64ff873d142a2a740b483611061237e4458901121e20fc45088df10e928264128a0910812e3e412884514be210250dc665120e270c50d4b7f8a3e18c25abc8ef167b190c42940e1915e239c46a8857089a038254ec8ad0d5e20b2365ca9d114a1b2c45b4a5f82d2297a584c6451189226e584889b0d012cbe4218b0910892c9e51b884495af21e4174888c95a7169c30347e98fd2)) (q (ReplayFast.packedGroup 6 0x1eac5b948e9882a124424684d915bd236647985e111ed175e1ec85d6822b0134028804f0229235e44f85db12110c5618a853291a327fc37988b6916311a44e74455888e115440848a5827600ba44ec3611365222620a8889087510b6216887a911310e426c85a08d831b0442e45e79182179c46440d5911e228c43280d5105d170e2e784b50ced16862468bed092d120e49884830b861682436c9510e511dce30387730ef520c62e881570a59208644787ed8c8a21123f1c8f9113221bc52f8838863f293418f804507851f1e472812f10351efe43287798c8a21023a3c3f507e20d04028472f80ee283c24b83cb092103561b08a5f12760352307c41d0c1d1c4e1e584968d9f11fc1268864822b045400689e48b1b106c2c646bd8e5e2562359c925096e1984497867a8d5b0f1c11b83eb0b2d0bbe177898a8d33105431d468f87f6182a31dc41b083a303a104c2090569185624689ef092515ee4fd857a8c1b1984498847d09020b5c0e2847b0c5a0ae20e1c23b0c19054e0a981c303e9184e1dc8b5c854309041508bd9001102ee04380ba8a2f145c11f892c8c1f090415045ed8bda0d9429945618ac21bbc60145cb83d608c22b0c665056a0acc07185608b1b14543df4561838a01221abc66906ad149604880be8a4702ac1b580308a3f259c3c444f9926219f227bc775147e164426fc90311ca2aac30244b3964e210a257c0710c09113e2e284b116bd104604b802887770204013439b82ce2c3a02dc52300b50e4615683bb092d0a9628481ef053e0a9457a438785ae24c21c0c307060a002a1b4c169175e2ab21abc23f0576084c072800a865709045cb43218836124424680e3076e0122150c0e7127228cc15a8497054204041e584c486070da402841d78f62075c0ad42d184721de2150c4af0641094e0068bc916a1028e0258713014508ae1dd800c83ff011c51c41d783de0ada0cdc50b0a1a00b2001c05b0a72000c1ea8354830f106c00680e5092d03a645a88ed1682243a02dc69b000623fc258805b17620d240c3841b0666066c25b83350cc2125c2ad844107aa113c195801101d2015428f849906860c0c5db85370d2e227c20886451176133c45b419b80b62ec40088003187612dc19a841b030e198424b80e900a6015425889310692004c292851f07aa12641a1819b05a2075c1158bb703fe161c583422b800630ec258805b17620d240eb83d50a3e149400983351262004425b841b030e198424b80e900aa014c0cd822b0ac224a40f2867884570b442a48587111223420ebc00300b62ec419a8c3b096e106c0c38661092e156c1998440833719842e582dd0b1a2edc11581d681eb1fb448840e18cd218bc2428a3280e322ec20388a280b70a8433485250a3e061c00183d509320d0c2a4805b0afe15f4577803d1552106c1998a55092e03d4072804908f623fc258832b05ae0c0c09a8ae50c9a193c56f80710d9614dc1c080e10336094c1ab864511750d5e1c384cf0f3605f20cdc38111b62334452889110260e1c203812f1455038631d80e080b70a8433485250a3e061c00183d500b630ec49884b709620b5c57286cf0336137c1c8839b06920a942608357069219a43d284b289bf19a4554834f081e11ec20d83330982125c1fc80e500190d5e1fc8483090e0d5a259ca1301ca187c02642a18aee19a4292818700060f542bc8aa9069e106c199849701ea03940248c3b05ae2b9430a860f0542184a23fc82f02d22192152c66908f6071424383bd0c3e28cc15282b6854306f41504453806200b421f4357892e187c51982410f71061e00183d50a72061c1aac5670ae20d5a113c645109d061e00183d50a72113c113805b0606114c5c8835706aa16240c344538a72089c00183d5089e0c0c02d851f0a4a15fc0c38aee86071a44195874e830f004c346847d08fe12c427b84b309be13e4229830300922edc2608186889f15dc34742278a72089c2be869a844f089c27284e309ba14e434c8003090211f423f84c707aa126402d854906ae0d3c28f85670afe00345db803d11fe24c425b832b0c4e26b42278a190d2e1e243cf876103a615bc322884f108e2af4403456f91761af445141d383a6230a227c6ad089e240441f8909114221d444586af1276297a227c6ad02fa1e6c3cf871913fe1d842278833140e20bc45f886502d215ba356c83b11f621c40b4882085a70b4c15b44118a9215fc2be86cb0d5a10444c486450d4b2db442944118d961a943a6874b0e7e1db43ae8a3b08222ad432286df11451ab646a88b7119a22944188891140e101c10f8a410ebd1a9647d8c4d1495089e113869b94b62124209c64110a10cae35d89c4844f000c47f84b11262089c19b87df0d3214e426385490ace15f415181c9113e1a043cd874b0a6e19144c442278006120423f805b0826187c51982410fb5061e11389610656061c0f282128d33000c29c857707aa1a3e2c18356889f21e441688ab10c6297c446420b8416081c2a341ff889e07fc47488c511ae23f44858a05116107fe31b88c31182228c45d88b703fe22fa313c2d7127d187e11f81c10575000e001801108360cd419b88ff0bff198433e849515f218c41538b608aaf138c272800c894b0fdc2fe445389be13840064411921a22620cdc2d303360122089c66502250d4e208891511da) (q (ReplayFast.packedGroup 6 0x19144a08308810f1c64447884910ca073c46889db05ca228c0488bb880ef042447f80290d721aec3468a130982198408a84710d36021c212841512e6123429183ad049208cc048855b00ee02b402180f3033619f45de85a304aa08ec12d825d063e196c4b781d50456110c10982150c6a227c48a81d3113e2f1408f86830f361e6437f87750fce072a08fc11f15ae1f9c2a987728c6b2324480882312122284476890f10ba1f9c3588b4c846710ec5e98440810f246450980290d1a23fc35d86b90d2e074c4b48087021212cc38e86350f321e84371863b04651c7617487ec8c7718ec1458645109e2114387cc09104918ee3ba87050cc21914427884510aa3024412863b12e6123406983ad053a27ac3f344b38c8a201a043c8ff00521ae450980870966222a043c93f142623fc01486b90d1a1aec07a80870c6a1e6c38c83db0ca71d2c3228615909e201c420809d15c5021e61288db11921f243f98823114223b44878875025e203413a871d0e321c0c37687610e562d544fa83190636108404384d1058208644ac45d3867e1462291c4150ca623a2259cc2510fe21f4443880b10be22142678a8f0bf10f6e45b888f10222034432430d8c82225210ec64111c105363208816821b309445d88b7111e204446084cf172617e2084c02911fe19bc49884b50d721aec3468a13022a042434d810d15722efc0a685370d2e074c0ab8883105a249a0abc939029f191445f410d8d360424124802911fe19bc49884990d721aec3468a130cc20454238821d084a1054086814f02ae056434b889f061a220c43d887f10ee210c443880b1052116c0978089043e15541ed88790e1e064a1edc4630876148c21c430d83a62454322884f100e2114259882505d20f6a10ecc250d2e227c10e8633184a1a5c10e864512d10876425884f100e211425984cf1725042647f8931005219bc25a86bb0d1a284c08a81090d36053434b81d3113e03de48c80f514de1e6c3d087190dc603dc0e78645171d073e447884917961b3a0a6c29302b214a4297850b161a0d3a09cc4650cb5042601488ff0cde24c435c86bb0d1a284c33081150d3604240868159052a1a5c4b78139110621dc42f8829110a20b43e9836882731a5c44f81d301ea29bc3cd87a10e3227fc37187e3046620b44958a090c8a11fa086c4150a5214bc285802108c610ec21c836f138d04266128a0f12d224fc34b8645109e201c42281cf108100a650988ff0cc2045402e802912ca237432b86550e9e09ac145810d0cee0c2c33d862f083a105415e81f314ce0b7c079869703a60cf402a8057061a02c4134810902c6220c43f887d1052221426785550db904363a78661096a12dc498869b15ca260415e81ef137214bc285802108c61a5c48c810992d219141138853100e21144ee885481ab0ba435e405d8cc212c44f3867703e60434533821d05bd00a650988ff0cc204544ec8677061619ec315862f082a0af432b86550886174c18085c3130203cc19e80570d4e302c0148ad9052614dc32280d510f500a609c874f04d60a54507815501ea25a40a6893f02c6089c325889f14de133c3cd87990f3e1e8438c874b0e0a1d843718957049a2b8c213829d05360174119880910de025c08481bb0051174e47f81150616195432b86610cee19ec0f9841b082a284c53585d312860f5c1e9861500aa0e0c5338291051e2e024ecca1311fe198408a84b5096e24c434d830115ca26043a782bd03de26e4297850b0cae1954010826b08c611ac50780f512d219141138853100e211442e89d910a9286632088f6942b09c44644a1391fe1adc08a86550d3627be35b866115ca17144f786770a1624c40f781eb14ba2e74311440d8c4616b42064a0f90f621fc43e88771116202c5ac885e93f7213c42286a110b9124e249885693df19842e185c51371279654888b6938f271c2d049dd85d2276609786bc938f1cbc52b83c303362712416c82d0ab2154c41d482d915e155441649c5879a149a468c5e10aa623424e1c46b151926ae23489aa81ab22fc06a88b693672aa458149ab852619723e7c7cf04ea201a4d1caa9027b241c09e859e933f0a4c32b4969917622dc44788c9109220441748afb1536267a4acc98b09e925061498b0c91bf1b1c2348a60901b09d44ee47cf84da09bc406465388c61fec21d45bf8526196a29cc64110d5124e42286b5109d0f9642885a510a9045629c88ff0cc21a6c08a86b90962279c2e186770b76260410ec0f301f20cf424983e50a05045647f86610a721a6c180857f0afa15dc02d85490e9e250420a88890ca619342328ae50b860c2c15e84b7126219d40f785bf16fa14b4316850b022a254410e88df0f9e074c44f895911051f3e3a788df043a074c46b89591052217c43b88850f9e0da24acca6f0c8a1e8445d86e3155d254605581849283198418085770e9e15fc2be854903a62f1c493c6970bc224e443e882910f221fc43b8361080e087c493877b0c1524e6365892f127224fe4258645116d24e651a8361099e1e341748892925f24b4451410d93ce12c433089c705ba250c1e9810d0c2924b63228846922b21ec42488bb111e294c51b8a9b15f5244e23589ce9223296c428490d919222ec350888e9217190c32088488b7316942dc49058c82223a47ec273140523d632088f28f57) (ReplayFast.packedGroup 6 0x23fc2088555105e163c3cf87a10ec21b8c04f8443184a0a4c5df803910ca09b44c38bf502c602440d98949063b014c5ca409f899e1d2c38c86b50fba1ff43d982ef084e127c4088363177e027c43242ef8d6a09f409784f30c060c7418d82c905960bc4177458f899e1ad42fc85bf1181104634d88bf0c76232446888a31176133c4ff874b0e32223c42487fd0f66163c41781650b622efc4088c250a6a14cc04d842902ce10422d8c82f04f6219423f89868b1f1a6c32480f5117e18ec46488d1114622ec26789ff0e96223c32e8811184a14d421489f502c6024430744ad8dce175a086c88f11761ad43fe87b30dd601043bb87550b6212b42c7810c8cbb23244ff8719117e21243fe87b3177e21942f6853306c6027a329ca5505161a620d2c1a517fd18ee46186338bc623fa307c5d710c9129e253812b825613ba2ebc23913d9027e176826d013d16fe3348be70d122194171823905161bbc2b0822b04c6070c49883b9107a00b22cac83904f62e6a1c3c6690cee0e1c33c455f88d616242df44db877e061a226c1ff0bad08f6342868105c6176428b422b8a2a136a0f9c66900a60394248849707961b5c0ff84c5057203fc15081f30786004c0e841f3877e0734026419988ce15f432e40ef8d3603bc0b5c15311fd03be0778842829f09cc4c340ef908a005c42e82e9098e1a6c47f84b10d7205ac0a781990d161e6c4ff8acf01dd066642e86c104562baa07ac0f503e6216207ac0f511fe04460a9869a81eb07cc42981f3108607cc2ca80f51096005c307874f098e215c088885d109e211441282e9165e24e434d87a1177e1b8c60488068223183c00b88570e9e1f7c532828b0386131c42e884f108a0ba4597844d088a1e6c3cf88470e961d84088858915c6109c403809106b204bc133826309e6058c316823d07f6157c3e5891106920e940cc852a8c371e6c3a58ae281eb07cc42581f3002e165430780f50e9e131c42e884f108a2bac42b8841089a11145188847100e044407b460f91fe178c34d4595909207ce0438b08829f199425886b90b7619da07cc8f70b762422043c14f0c66165404384c7187e183c35c8661096219dc33d81f305be03e407e861b0c8a223c45b88c911860ba42f0868b0f361e8438c89ff0dc6156c417863b147a228a31dc9c30c4e0f6a30dc5e314b501a631080690c35021e0a7808711fe183e0a98a5a82370024006863a810f18cc2ca860f0c8a021a088c46b007216241f484e7023604444a44087898e223c461850111920ba444d89690f361e8446886e31146021c536846b051a29f4417465185262a0231dc00b0f1d18d62ed88c08c4f16245c2460f8c8a18fc4638a590bc71adc2bb89ef0ca9172635b8585133d170e1e982368b43262c2794595802e2c2229bc66d0a6d0a8633482a089a3117c26840a3801e028a064c24101911126272844881d703ac3ff45798af22f6a2adc69f16150c86334832086f319a4307431186f20c4212dc5550d5d044e300825a81430efc089409f849e028404f8b6a8a6f2ffc52442a181ce0a82291c26d0f551136226889c8a3b19945db44d18d6a1472266c4571409127e1b28aec814708f44a8405f80be028a1b4c27b06d1032631680c8890707344a6447b961a2b9a075c67501d5114e34e8aba86071a9c18141878cd2061a188c5110621113e20d89c8888f004c335440988b62d321b5c01317d50cae349849e863f126c5e643018d921022153c4471341097632f848284b714c446b41138a2a044a12ac66708f5090e331862684672a5c5cf422b8cbe2e9a10cc50d17c108562268bfc83eb197c5f840f5852e03d20eac3130f9d07262868830834b19842e1416b8cc2113a0abc6690655054e3308300827f199c46941218cce1e4a084c2a70fb103ce0f989f680f31ba4369891b00f21b42074c5bb15c1022e268812709dd01e62f1816b0a6900a62678a88802f284c47f8017022a022c014866100f203a2061c8a7111a211c57d880e80f310540458adb0cc2118c21d84390cb619542d0836b078e0ee407989d3159a304406182950ff62f5c0d28491126219cc337815303ea114c2ca8079177903ce28485bb15de2ef403c8255027e090a045cadb0cc21ae425889e70cee299c49280f301f21954247850308ce0ef4045402991fe005c01481150cc203a634d80778a1216ec29389a30a5100a634b88ff002e2b6c509874f022a1a6c28485bb0a5201dc01481d30f6229d42ec8bbf01ed01de28486610b76149c1a686ad15b61d3c48c807712d2191457540778b7614243308527069a26e4294834915b625a403b8aff114a03a43188b6f18220a2c32887b1075217241fa8af081d308ec58f407792d229bc3cd8653127d00a61498a8a802f23fc330811500ee005c20a8465087610e4444836b06de271c34d4017942600a434688ff0d761ae403b80b702120a3408a865b088611ac00b853701d2220c0ab88fa81d301dc084828d11fe045432d846b00521ae4509868d0d7602dc221801703a624e443f887d110a048443c401791b624043f9880312122284476890f116a176c2a983611706101c0e4831513fe1334268877d01d2087c10c8016839718ac20d894e821324640848bc6823f1914425410980521a3447f86bb00ee284c34b80f5113e29bc3cd87a10dc6074c043869b01ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c00a87430f0a057c028804f009a088c3988253025e101c263806389e62664544400980361434285862d039219a43a78029082a1fd4073801d098e138c272800900c603f405282950f7a196c4cd85490122031c42e8901114223b443a883f116a208c136816908ae00cc0448716818f01643cd86ff0e32020c23d82ed0fa6093a052c6690a16105428687f501ce007427184e5001218b4052899b00fe25bc2be8ad9018e040c41e8a57078e2b3207ec0e70cd210540c280ab060a01fc15a80fd011d018e01486690392006c28584150a1a1fd4073801d09c6139400484c70c5a15fc53d865504d60a2c1498103107a2d940314103926219cc0de815680c7039c334874f0cfa0b64047807f0122192c02c80630f35020e420886110d21024404406380c61de202cc2cd00b20e22031c71917ea208202cc2cd15121cea00ec415087210ec39783ed092d006e0e486690e9e00a420a8c0d176608fc120801b117e1ecc3ee88bb111e212446188c90f1e179c43282ed04da1a0c4c6879d0f3e1e8423f8a3f0ec21b8c2bf8411095a1364221846508c623a42d1881100e2131c1778604803700a420a8c0d048208fc5d981c90cd2127c00d846508c6007404184e5026e01642ab8063130212dc0814063898e1d3c2b084991262120412182e30c960b34031879f105a1d8447188fb140e22aa02cc241047e1cd45ef82d1002a01643a1878502be15541b4408388c6105447484b50a6e2b943268ab30f720d3c24b833315bd006e24f8029082a2ecc6068241047e0724334874f0fea13e426384e30aae020c24c89310902090c00d82e3052a1ef432d85490c96018e166879b0f3e27fc3b088330ef211ec2c78a07153a22aa00dc0290e9e072424f8669082a2ecc606823f048213e426384e3010612dc4c084b5046e1fd4031857d0692006a041c415181a090411f87f51766146c33485610b462604071849514ae0ce4559843d0a9202440b089011142243c43a883f01f2020c1514161913e058423d82a50b1f23ec42b883b06d2240a23dc8971056233c44c42a597ce0bb43cd879d0e3228fc12789f304da20920b0c86f10c221c4152882680c7127c01e8029082a3034120823f0fea19a45d984f90aae131c0e4874f093212d425b89310a6e120404689ad037a0adc23d80cb05c609ac048858f11ce23b4031886902c226322c7c58f059a2404450890f10ea20fc45a8083105a093c5a18a3f0e35163e3cd879f0e321d841278871140e218a2b0c6690bfe19f41db8bfe89f310543fa843908760ee41998339014e2acc2468497096a12dc29b8073026a2b94327847a893f00a420a8c0d04822ecc334857f08221194231801d093e12b447484e5026e13644c0810385b2040a26cc5270cfa0d2c5ff44ad896e24c44c081590a51127e3228bde882315fc20a8c0d048208fc5d9866914f619543fa8293003a0ee42728137015e10f41998527130219c433781028773105421c843b06721fec24b41c983921a6a1d9c41508721364246418584722ae4054828d1562138c1c0818487571acc1c340a18cd2105411f82410fea0efc05089250cde2c6a050c0a10c1a0ac214fc465082a2ae4054881f09c62e6421e41c991fe0a7c28486690b762ffc0e4867c84ab043412a402980521a6a0b5c29108dd00a60b58028853f0eac28485bd07720a7c353851c875716f430942a98cd2074415486a3092a174c318438d911e22f446188c9118216e44174353942a0b0e32088ef11e623dc41a855505850b3644f8688854b087c1cf42a384b61d9c4f9429f8a1219a42de83b9120e147450d82a30766125c0738bba845715f454f4029805224fa0e4c931038a095414f810d890e0ada07ac5531681027e3658bbf184900a604f8bc50c9203d434d802911fe020e2ec86690bc60434487889f0a1216ec041410d8bc6176428d86690bb6178408980f90a12020e08685970b322aa40e281cd126500a634d82cd0f3600a444988a101062782086c5bb0a1219a42be80e90a4e0d241a682a517fe13e2014c09f044e0b343cd869b0c9203d43348083021a217426787a300521a241b2885b10aa0b8c42085090b7608e457f85610456184c393408386a6178c3a7401b8106149c29783ab03de078c0e4850b02ae006a1b1c40706c5098611c826086cb133c5f2436380c2182a166c74b013e1a6c32480f5059a1804086884f10ba11142678ae317d2109c048884706b215f41b18555104a0e3430a82390516189c2eb86990822098c366817702e6142c183849f0e4d0d8e3a5884f099e2fa442387a70fee18044ff84ad104a0d8c4038bbf14110d8e4ff84450e96133c213836306ca2b8c04b809b004e14d2256c74b109e133c5f488470afa1114213835915c602444ff838d095a18521c6c293007211ac4a4838d07522e541a68055046d127e11980e7096e023c03f447186c614ca166c09f0d36043442b85e30c7a216a086c645013f1a6c32480f5117e18ec04f872b0efa1e6c24f888f117618ec35a858f105e155410f860b00e204345df88651192133c5f3410d9176223c35a882f043e182c20289f31092146c2388aaf05920b2c166810d1191163e45d88c90f46163c463409f8d3622fc31d809f093f178446444118cd2194a04fc7190c9203d434d88bf0c761804424888f1176232446888a30afa) (ReplayFast.packedGroup 6 0x1c3c40340a98f5a1f5c414880b0aaa087c4f98c09025e116c253860b03be023e178898a8113118c20a80a9051a04e404783970879006e01b801f0052001400b84c70112119400d4089806e00f400f8005002e131c014808f0037006c3a780ab1202232445088ed121e20fc41188b510ba044c019812f08b602245a187830dea09ec06040ab904202ac056c227117502ae3a781d3015622fc460881100e2228c097845f00c502ae44f801b0e9e1e243ce87a1147e1b8c05580c30c8a2d0c41240ab90f22d0c414408f81520a3405180cc806f00a401b846300b500de1458029000a005c27284e3011e11942198037015615fc34d40ab815605dc55b826681571f340d9408f851601ce53d869a803f00a400f8463000a005c271869b0cc2105428485bb177a2bfc28e823b077e1fd202dc28b14f901661468138803f00a4002869b0cc2005c27185090b7601dc5de851d00b608ec23e852d126607bc57a401b905a23ec41b856311550056176898c80130a2c540400591fe0724334874f00521054004857b000a079c00d83530052118c5ab84650886005426380590f3e1d84039401b8e9e07240048029082a19a42bd800508c6079c5ab84650886130411c8bb30036270450e808f061a131c2718433003e034436e816304d20e0418285570a31023e0148415113e2d5c32089c1112a23844798835102e22a4019812f050a101c5a183150efa0d6437f8525088101ce00f8905007e190445d88c3102201c40978062807f23943e38aab09e5007e44a88e111e623c440b88a9025e101c03140158052118c2328443082a19a42bd88e9093212d4498801517fe0d6400f4015811e227c00a8905167a15342998991007e0bb4039408f8a72219201fc8e50f8e2aac27a4015913e23bc44a88f310d622a417685530029007e2328463006e2b7c22080af00a6046415b861f003e00fc0c581ae803710545d9828b014a023c00d84e309ca10cc3e685d6811f118c21a8b990676175c0b9805080370a2c0528415176608e42328463006e19a422080ad1792006c1da833f17fe01440b9814b03660ae432684870615006e24683f9096a103a002c1c9001219a40148415000a006c04784c709ca02bc21e83590e9e079c02c879b0f3e1e844ff87610dc602ac45f88bd0f2e230a055c89f0c8223bc3dd87e5112a23844798851102e14cc22d82ee811f105421d83b90ff602bc24b897300aa2f3a00dc00500120724260874f0052105411c8bb3011e02ac0538305023610dc0f38a1d0052029c27184c7007610545d98669003603f4081864f070e170c1d183d71721046e4d2814704d1040e1d38337159103f618282390cb609842a48163040e0acc15e8c4f01fa225c36e889881fb03f436e8b3c81fb227c47c88550f8e14d443685948037227c01480a7060a138c2638415176608e4334858b061a2e6432a865b087a006c12c80c701a21a043cc877501fa19f416b81310426052c15440fd8b4619c40da40d191ca240c456881b09a220e2063c9c111c223cc47888a9106a27c450f8b42815710545d982390cd2097c19d87f5028e052c055836f07020d5c15981eb026102ae20a843b047219a42c583b30caa196c33982570565023e0148415176600240e4874f0516196c2a480a5014e097c1ac833b0fea070c171808f117e232403988c0811f1d3c0478a18814f138c272800b0891029611c83051755023e44f841504be0d6419d87f503860b8c320801480e72da44f1401591de23c43b589e2800b00240e4874f0052001445f888f117a230c46488c10bce16942a5801510ca09c417682930d2a04e43ce8589147e12ba00ac185157202a414f828d09ca2e22002c1c9001200a40028185002900763218840802b1d3c16140058e9e07240048029052604e42c48a19061a0a7c59484c1082a001400a80130676269421c8091098e01643cd87190a720bb400e401b8cd224c42408673037a0ae200ac62d0e9e28641868549098219a420a85190282052c00a84c709c6139402c800b17321e6c21e87190122006c0398931090219cc3378203146501ce1868669092a01cc071813501a206b40b882e30a72007603f84128037131c02c879b0e3219a41d6848b00360aec00e808f05c601fa047c3e510ad01fe136824e803b21ac43785a510e100563348415087210ec1d9837f014e19cc02b830f0565001644f8029052604e42c4829f0a922ca43348415181a08fc3fa8015098e13942ab80590f321e743ba8a3f003a168c535866f0036137c0468005075a164c0688495036e06b40cf82ad042500761498561096e24c4240808d026a090c112816d0352034200dc89f00b21e6427b879c802b105411f87f50cd210e421d83b306720dd40538bc9096a24c429b866f092e0894156818880130724334874f0052105400d862d0a16143400a87f5014a002407388bf1176223c42488c90bce007426384e309ca1a0408d879b0f421c64371807f01fa16c203fc66901ce007427184e502362124408857f01561954432810305da20f438a83c3057a173c33e401580361434285862d039200a420a844308ca118c00a807f096a12dc498802117fe260457281570c9a078c297407f81ce10545cf883d09c610cc1e1807f008a023a055c0e7082a0a2c05585b300fe0c14183808f096e08ca00ac74f0e6a)) (q (ReplayFast.packedGroup 6 0x1f1407186a312e1074605481ff000a15b433485430a7e17cc48e81d101ca1b5c15b404f800a013c0f0c0f711fd02c64728903016223c20efc3710741073e06a80050d4e09e45e18377123d0356002850701a903de07b86bb12fd062600285070311072e0e488fe834b106c00286a300621f140d28581033d072635d89bc838b14442898110837b075400a41b58c8a21420d7c21f0a4500762ee8a1d061a031c00a801c818f1fc406341ad86f2051c596800d001600c40d241a98a8614fc10785fc82f315cc0bc8542834b0c9c48b419f86fa245c2fb87868337143c0c484b50f4a03520c4c005173e03520bfc5fd0f1505de334854102fe050c2ce854482e319a42a38917028616720abc4b517fe24c425b8669124a071412a413f8d2e02d408f4113916e22ec4648865016b133c05a410d85161e5206ac5130a222d6a027c04f0d3502d64d8836481630d1445640a7924a0ac2052c543123a14fa027c669000a141c2b3804f082a207c06a86310482044422c85430a7e029c1b5817907e20efc2fe404f800a159c28380a50d9a0de432b804f00ae052c0c580b106e22b640b8803503020a52058c0050ace1d04334846f02ae194446e86d71719013e0028567014a1b3432b83790cd2043456c804f052a0de42b3850701622dd402981470bf9013e05286cd000a19a41bc810d0ace141c05a81ff0dae013c08985290a4e05541a48278809f0de40a3813f0f0e013c1b683490b1902d61bc80050ace141c334817702e603943c380b502f2035424685430672013a0bbc379028e26ec3c38177009d043600285670e82141c237865111ba0384009841b156618c41a5819a81c3141c1be8189129d029600285670a0e19a4052805500ae052c0c5810d06e216d41f5819f01c20e845cf834d02e22ffc54c419f8a0e12b40ba86a8821b015c283810d01c2055a0c5c3f107da14fa070c669096a24c45ff80e114aa2e320abc669173e123420d88a50395052e2a083f50a8504362838669088e12b43538b9f12e6123407183bd0f72055a052c0050ace141c05281a5021a159c283818b1262052c0708349019230320c5c66902e6038c4c08527031619f2086c669075616ec074819f0ce61ec4086859e834b141c33484ad033e05cc07280e3166a260405a852701aa1aaa0cfc5bb15ea149c0c5c34d17fd029600285670a0e19a4052819f02be062a0cfc0050ace141c33484b51262038452a8c0d0296066e1a7854f06d5062e2838669173e05cc07189810a52149c26c854f031322942a14173891e0cf41e489c482bf16ec07489b30a4d029600285670a0e19a422384ad173e029419085d109b102961be802f0a85021e24b80e7055a05cc318401785160292002c005010e137409a8016810f0014324815f010d06162aa89f2816b014c02b86a302aa02d20afc69b000a057c47f4177847e086428b41738a161434028417186060d24028415f8962057a0b6c53d11e1053611881e103d60aca077c013156502c63348379029a02c42274087810e03ba0b0c6b90755057e33486b9034a19ea0abc14b0a4e0f34024414d81aa08e452a850b033613c20a5c52b03e2149a09ac13511fd051e0a080e506f20484026414180a6015426d4137852629ea09ac6690d7212c44f38387137a0b645ff83d31286140c27f894508d20192098c05503e5046e56d88fe82270f642ea4111806200b4220400591fe04440024103851e1b1454140fd8cd2015402980e5009a061c0e883cb05a503de35d80eb1379035628689ae81a3082415c40c387a202be3118619040a08c2056c0a911fd02ae285850d0f1d02a635b83870b5212dc4d34005800a1a6a053c41515be125a044c6b7170d00a601488a308b6203a014c45708be2042002c6330009007e439801b8c7e2102002c697003e006c0028017098e1d3c044879b0e3200a2041c3a9074e0f3c11b40298e9e074c0148bc50bc203da014c8bf085a073a00fc01b000a005c263874f0052105400f84630b1201cc0e9869701121e6c3d086ff0e3227fc37180ad014e2444041826b0cb5029e002801b0052007c0398697002e139427184c712de09ac053408381522f143cb8359087a0244041824f14a22c42053c0ad0e9e02243d086e30f3e1d843cd81d3014e02a6216888f1022212423c887a814f029c22d84b2814f1c644ab86450fa2210c42288070ff221040538b71025e07dc17c82c10b4102264758088814f210c579880681131fac31c868880e7162401fc2930271007e47f80730036001400b84c7003e063405681d30e9e1a5c3f487a10dc600fc447881110ca212443d812f05c900fe3f4879f0ec21e7451f889f178a12cc22d8957094e200401f892d0aa6101c20180f50dba018c0ee81f9025e088201fc03f1131007e33080050112007c0028661011201cc00b801b098e1d3c0f380a7111e230c408886500e2228c43d812f0fc2117c55240a7814e225c3b188fb11562064097879f08ae101c0f640a791ea17840a6845b0c8222544548881025e101c55240898afe01da039c02908ca00de1498072803f087445d401b91fe001400b84c70052007c01b801b08c6029c0fb80890d2e02b4054826b0f7a1a6a054c74f1042074c05488bf11822044424887b025e0afc06a40a9913e1d3c5e287890f3a1e7c3d08a3f0ec21b8c05482e90c8a) (q (ReplayFast.packedGroup 6 0x15cc06281b2819701244c08a78818f06542a140b18a0e15a429340578166149c02b820501621862059c5270b5a188c058c39913a102b62838630815322dc43d886513ca10ac1ed40a78a0e159429f40a58686108a050c8bb111e212423c8810811b262c30540878bbe085a034c5ab0436181a033c40306c5017603888c280a722dc46188a3164622fa028c12f04ea2d52027c12700c101364a78ab302b6011c1a7403d82f60a2c49b8a70806b1ae432a401f8d72017200ec8bb155e230a006c71900fd001e002801d015a001a005c16b0cad001e006800b000a04740f080068017001c08d8007001a001447f80f703920bec17e8481166a129400f83f30f16002a003c0ad000d002e1f983f70a7d001e0068669000a00d447f8067007a004c11f8c2d177a12240058053023a04842fe8177000e05c201ec00511fe019c006803d0836105413c81610fb500f600288ff00ce00d400684c70cd2295401e805309c21394072811d009a1d3c03485fd00a21e2c2b3857106b20ce457c84b517fe045c0db804f03cd01a633481571305014633488ff14aa003401a803d09ca13843a7800500ce013402984c70bfa06a42a0835906da0ce40c186cb15f212b424c84b517fe045c0db804f11b623b44878aa11169013e365817d12221e6c3cc873d0e961dd402780510bba252a028c0b11181013e21388d4807b00146068067001a19a401e804f02c20eac273864d0141013e0028669001a019c606803d04f22cd402884e708b20c44105806904860adc498804f17fd01a600280670902122c2b0834107ae0d52028c6690d7212c44f38bff0212013e1db8494807b00c402780a50d7212c419c89e702121252005c00b038e0aec01e82110ae20df4402404f89ce11640524035801a19a40028057073a0fcc1fb853f0ae6013c01a8c0d14aa0512027c05700aa19a431786a7091206045d04035800a00341fb83f312f63112017c351116d00b627d8654801b04d4056800d000a0076283869a801b003447f401b85221f02006c01d047e303400681c9090a007a006c00d003a001411f8c0d005e2ef400d805700aa0b8c3a7830f0302052c2b985670ae200b41c68a190c822b42016c1e70e9e0e341868641018d007e11f8669096a24c45ff81c10571007600d8057001a001401682fb003a0fc40c583ed0f150076006801b0d4e001400e801f0cd2123424b81ff01c6039c0248051039e0d2c1bb8340803f19a400283bd010e007a016c00d003619a4353805700aa2954187401f8bea0ef4226848c803b1a9c3348067181a0e44028401b8cd2001400d862b0a1e03540c480e70e261e9200dc01d000a006c2b38c4480370034016823f00260074002803d05fe1b340f984150caa006c05481a90a820df41c7813b0b9a311200dc005007a039417f8053070208fc1718669039a0ae45b182bd0d9a001432b826b0caa110c20a869100d2120c2ec801f06b2208408988b3044e04fc00d401f8d22150c01a8163009e1a44341879b0e32093400f40698cae1954009800f01c22b6414a803502ea05541ca81b0805b0034002802d05fe0bf401e8069166900b6002802d00d2023420d841d04f10236006866912d60014334800d005a01a4054801d092e12441e581ff0dae0f0c2cd8339014e05fa034c01d00d2106c20e8415009a0692034c0050ae2159c00e800d011a039407382af00d226ec2268928811b00142b88567003a0034334849709220f2c1df844d098a154407f82a1009a01a6088819e805b00740068005007a00b40d4806908361074018406981ca19a40028131092e0ce4064402d81ca0504026841d005900f60528997128e1502016c0050cd2124424b86d707960efc262803101fe090406882a0803b001400e85070335007600682e30cd20014033802d002608fc1c08c2d177a00bc05480690ae6159c2b8803d06fa245c2a382ff01ca0464087816302861d3c15c838d05b22ffc04684b5091e250c32680cb02da20840e987d3003a192a034c00d000a00b4334823f185a00bc0548541132e039403440a9842217f2034c005001a00b411f8669185a00bc0a182b917fe12d40b9869a809f243c450885d10ea06bc41f402f847e19a45f7825d039a19f415c80e3124900b6033804f00d218bc20d86a3005a09e4017804d15b60eac187864f04c901a6033804f0cd2303452a82ad12e6125c25b806904f20ce40bf8211014f08342a3406985562b6c05381f5009a2cfa033c41d04823032027c6690062106c60681ad055a12dc24b80a7067206a2006c669000a013c2b680a906f2019c20a81c506f611b4006818680cf013c0548379000a15b4334806700d2015402b85f1029626fc29f837707ce014411f817502862a6415d80e301661b1431083230cad02ce2b6814d0972171c62240678a22144c283806680d302a41bc80050ada19a40e886c5001a08fc1b3800b01ca0ad44b2865705220c94059400d8d8a02a41bc80050ada051c018841b035a07fc07e80a5001a0db411485f300d1074605480050ada19a40c3823f06ce05dc00585ef01ca28cc15a82e1008a040419e418781520de4002856d0cd2051c018841b035a074419c8187092e17cc0718541098a08041ec83d10c3900c601780310a8506b6334848d0922039405283390061051e1bc8669028e06b42f785b71782) (ReplayFast.packedGroup 6 0xb8c3ca40518f361e7c3a5876108521b7c27780911772211a00bc293000e12f401188cb0d6e1a3424c8051002e1f0432288bb118622dc46488a30f6a17e200bc017000e12f401186b70d1a03e424c86450526232c44788b91186219445b88c9117e09b40d6811d001a162401c846b02c60244067831d0365005e00384bd0046232c35b80f9093208e400b855f00fe191444788c3035a22fa028c007097a008c46586b701f2126402882390abe1914036407f85260312036c88f118623040d680d1117d014600384bd0046232c35b80f90932191444788bb1172230c43288b711922eb43cf87610dbe0512011c023044e008c0038499097a03e40c3806d00fe022402887790fda047c322880716b22172028c023000e126425e80f9030e01b403f858501120a4c4c280d50d961fb40288a2910ea14e44338a230d4205ac3a5879b02b9014632580fb175a1e6c3a586450306214a011c007093212f407c818700da01fc2c28089031a0a5c424888f117622e443280230526261406a898911921d2c3cd8bac804722dc13688bb0ffa1f74612881113ca27d409787490ea21d2c32a87210dea1c7c3ae846f00a202fc0428b3b03fa13b41c2808100461b94383804b01be0f7423a407f8b0a02245958655088601fc44788bb11722194408890d11922e4c5d6407f8b0a19542218b2b0112089c3f6877900fe19144fd407f8d2e26d43cf876109de04bc259406d80fe01b4045828b0ef1022e540869a80db01fc0c380f9093201b404589851656089c322885310ae124c42384cd1095022e036807f01f2001c25e86630932022c0c280e5044e12cc32287d10f4e1fdc429885709262114423818903aa04bc20385530c821d743af8765036a1bfc4ff8a3f0dc615fc0b587af10aa181429a8a170b460d7c33c82bd06320bac12580bb00cd022e03f818701f2126461282270966047c0458645092501b603f818701f21264298857301aa19541498443033e01b2045c645144e2112036c007052e1d3c34b80fb044e20844da879b0f321e7c3a587210ec211dc087806d0116109a0cfc0d5052601fc0c380f9093206143a78697033e0bb43f6419f8d0a1e7c3b08645031101fe0c380f9000e126444788bb1172230c280819f00fe03541458293034a219203fc007030e03e44478501033e017445188c3117612f424c88bf00fe068c43281a7035b228c45c88bb116e1b2c5998a251341069e003818701f2223c0cf88b91176126459581a58ade1d644b38bad1191068e00388b90516196422184eb0eba1d643a58967042a22dc0d182e30d0a23220d1c2390386098c2d9843115fa14545d9407f917e03e42808187093201fc0d1886480ff001c0c380f9111e140445f807f05da23220cfc8bb093226143138185102230944328a27116d01fe0a688c1118622e445d84990346219403f83b107fe06944518985030a067c40841a58aa60d7c1f1876f0a65068e0a688c31176189c14580091146017432c80f10886154c302877f09d501fe424807f1022194434d407f9176126405b807f030a067e45b8c25144d01fe05b88bb0f661ff43ee88a30ade154c3ae875f0eca1c6451f86e300fe03d420187150132066e1658060830f001c0c388bb1172065626588c882831ad40a0418990ae201c4278493108a05044234187830e192a0a0c4070281061e00380fb0996089a072c18508862ca407241858b1225d207cc00709fa03e407dc645109903e627e822709fa03e4265864a81f313f407c8007093212f435d897f0ffe0f6416a832905c60bec14784bf01f60cb41178bc5030a1e6c325890b0335061622d874b0c8a1efc4fa885d10ae2bac36a884b0d3a1a1c231879f108e1d8455e40f989fa12cc27e8007097a1aec4bf87ff07b20b5419482e3051e12fc07d832d045e2f144c28abf0d96232c0c2879b030e06243a6876d032a19040cd80f91706243a0cdc68b11b2257c44f4195916a25b44574189884e0854626896d1169061e46d896d11a906163a586450307211c153884a82ff232445d88b900ba0caa0bec05d09d5031e0d180c682f7116429f8747035105de2348954827704ec0c1417589a60a1a0b9c6b916a5038633180e1130212ec16c867a82e3134c531416d8a52149c0cb83d5154d05ae28485bb0cbe19dc29383d513710586230803482af15dc34d402d8d721844016414d8c6a230a045cb7109360c7c045847708e613bc1ef80df066204bc384881d0e722ccc1a341479172230c43289e50bc204820a2c55f1145050e3ad87590e42259c5654141825e117c27a40f181e222f209fc5db030904d62dd8509160904c62b585070a8504ae2bf85bb01c601da090cb4f09a6256a08ec4d3140501965c5805507d213fc28280fb00c9046e1458a7a81e70ec42f48590800703cc08085150a5a14a41ea83350006012426181e50cbe167a08cc5330a6a0d7c1ad8027123603741e286e8822f0b7433c411389a628d2018c62b08361074018817505ed044624d8a2c821f204c4668a0b112104263998737009601041f081dc801b26d4176800d0f3503fe04e8451169103f631286b700ae103433f865703d20684191823081ef05ec2ba40e7894204aa072c029114e117440a40e18cc60382071c6630d72038633c867705ae069a06ac5730cad034628785730079031659c817b0c2e)))) (q (q (ReplayFast.packedGroup 6 0x63c49a825103f6076c085805f130e232202ec0151182001445c8443116e003441788bf005e228c2ac836102e22322017c443001a001445c88bf002a2304233846b08c6160c45d88b7099200bc4b288c911762044447812f11fe1a6c2e286a100c625a41fd887b015e198c5bb402f902200bc417400d801a1a6a01fc8a3002a22fc0a688c3000a22e446080cd116e118445d805d09962882006c005117222fc0068009023601844618073007e02d635d88fe80e7110c346846708c2228c4648113116d00fe4478015117e01840a688c3001a046c22180090d1a0a2c00288b9118222ec47f8085119227c43cd879f0f421d2c3b086e300e61b740b1803f116e262409080a10122175c43d403f917615fc00288b9117e25bc01f805d102204bc072407390921ecc3ee855305de24bc5df881080c3003400480498d6e23fa006c00d0206012447f800d0d6e26144c785c510ca15fc00288b9111e0184233840b0332188c0d5806480c3204445b80df11750036024884911fe219400288b9016a223c0778501001a0a4c03980e91309003647f88490092230c05a888f01de033c28088bb10ca09b400a88bf029a001445c88c10f661ff43ee8811184a04bc0c280850d2e02845f3800d05da21ec3cc87a101321af433180170eea1b8c15e82cb075e0c6c33e80610b4603ca077c57f02e5033e47f8049016a223c4248865000a22e428080cf052608ac03980e980220214048800d1191033e47f8049016a140445d88651092223c13688c3000a22e445f801511821ecc3fe87dd102204bc06f88b7030a021434b8a03001a0bb4031816f01321af41ff8405019d037e60988c8816b230c45f8005051e1aec58b8a7f045622ec61288c9116e1a740a3404991fe15fc45f80151182228c02480b5116e037c0b088bb005203a435d8a7281d3223c45f8811000a22e445d805d0a0204bc46480e58996018a06fc8bf1146012447f88651092204413780b5116e15fc00288b9002a23043d987fd0fba1adc3618103166e22ec486888f1192179c22184cb025e06f4176800d00c605bc35e809907fa1004067c2c905961bc205ac811114623fc4328015118210941b0845514d21d343b68b831186171435b8103166e02a4071846e809315fc1498139116e22fc43288ff06c215fc1498139116e005453d8a81168e172422184690d1a223c0a688bb016a232200ac01511fd00de176898d023a17644ce88b6805f11fc432827710ca204445b802f13fa03fa00ac015006e1a6c001c65f0a1216ec4af8677020201240f7800315dd00de32f80150d6e1ae446488c3006e037c2ec85e1117e143c2b885410a7e0db434d8b0101d216ec0ac80cf15ba166206fc0df0b761a6a06fc6b90d6e230c01b86bb11921a3400a869b0a1215f407485270692033c050887a819f033c284865f000e2ffc1e08af507e2005c3d8859881a3001c43d40a19092223c1748a370f421b8c2ad80a1128220ba067c5090cbe167c09e87b117fe005c57a40378d72005401b869b009f143c32f856700ee03a42dd8bff0a4e19f455480171605011e32f815f0d3501162b9803e806f1adc35c88a311761aec44788c311921a3400288bf117217842a9808500b61a044d4882f0f3a1e7c51f876101ea011422180370051011602e88a31176230c3d987fd0fba01b4279849d0942013a00ac04511fe005400288b9117e1a6c023882f0196016c46440cb8cbe170433b894307aa04d202dc8a30ab21a3435b86bb0d720214461805d111e087c2f083ee808f1424451865f0b8204ac2bf88bb0a4e14a40b5899300ee0d0c1a581550d6e176457e88c300ba016c2a989d7116d011602285090d35011647f8045008e1a6c2be80ca819b1bcc5008b66802b23fc2878047008a170432f869b0ace2fcc29380cb0a5205ac2ec85f707920d2c1ea80770d1a1aec4648b5d0b3e19f44478afd02921ec4424805b01a20bdc432816304da0052062c14b0a860bdc2a780ee801f004c00788a50a7614a205dc6b91161002e2b3800b0e81022e00789e916ea0fd42fe40558832105c57e403982c627e2008c46b00721624066894900222e5402a83830105021635c8195117501b60be88ba8047008c42e405b84822ea2011c0170396001c422802309962132011c85700b61d644b389b510821a043428aeb05c6043200bc007093212f433180f900461a3435b8673002e212442b884f109a211442e84cb00b61d6c3ac872112ce26d4036884080b7281c423855f141a201a00bc645002e001c25e80230d6e1a3407c84990fba1ff43d9888f117622e446188c90996016c149807308ca04e4451805d14f62ce42a488bd117e17844d481330d02049c096879d147e16bc1b1405b9176001c45c84bd0046232435b88c301f2223c00b86730d1a198c24c8085102209f445d812f09961ecc3fe87dd0ade1fbc231840507fe016c43282ed175a00343d080990dc61c540cd831a810b001c45c888f0eb61d643908967175a2194036c2391595005e00384bd004619cc34680f90cc612644658017184a1a5c03f8645111e22ec45c88b71022289c097806d10c901fe6128849100e213c426884510962d64097884100db13bc11c8142802f001c25e802311961adc34680f909320a4c00b884910ae213c4268845109621742228051175a2d9c5a5884115d6) (q (ReplayFast.packedGroup 6 0x141c42488b711fe00643d086e30f361d2c38c800d111e1a7c46280151182177430088bb099e0074050887b000e0094417821f04f600a41ac836d084e10bc0648443013e30940488c0d10ca28bc20f82ed156601d418d839313a900a6424800d111e00643cd87190e961a6c00e8025105e09ec46280151182177434f8001014221ec00388b911fe198c45d85070f421b8c300897b0352150c1f581df02c60d241a6803701922ffc4328c0d177e107c408807d163a3022012c8b71176133c46280010abe20446128781084e21941ac8234803b22dc45d84cf00021a6c283884900321e7c3b0879d147e1e6c3a58719001a223c34f88c5002a23042ee87b30ffa1f7445186cb00e20d74076842709e60d64093854300ce058c2b1882f046a29dc4324019801a223c34f88c5002a23042ee8001146e27c443d80071172134c26588b7117623fc0b085670d3500364628001002a230446485dd001a22dc34d8567003217e445d86c712ca23fc0a980e1117210b402e4019918a000434d8567001a22dc30088c906260054460879f0ec2007400d829111be1b2c5a388bb118e133c0bf801901a100763cd874b118a000434d8567001a22dc46488ff0d76054c3a089651172110c43289e5169d003634d800d11fd006603888a30b4e22ec34e85dd0c021ecc3fe89f10f321e743cf8775147e1d842c984530c1201b425481bb03b212aa006c8c9118a00042b3897911761a74283851b002a23042ee87b30ffa1f7435d8153168e25fc56a8abf12ca22e4135882f114601c4408802910ca132c2b189f10f361e643ce879f0e321cf43ba8a3f062e1d8417c8ac7075e021c0738109065e0062000c8c5003a00044648049117622fc006882f005e230c2aa800511720054460869d09961b7423f8289004a25bc34d4025802a22fc017814d1182003441788c3009222ec34e8555000a22e426589f10f3a28fc03486dd08fe22dc05a801511821a7426589f10f3627fc2f684710f321dd41d7879f0ec21d2c3d987fd0fba2584489844310220484073809b012e01e2000c8c5003a012445d802f000a22e400a88a30002230c45f88c10d1a1aec46388c91396132c28f877a8003231445f80051172003401788c3002a053400e8049117601c400088a3105e155446087b30ffa1f7432b86590b16110c28d8025142e24ac2f5816500a60d641af835b02c611fc55f80a3102202ac47f884900660a04020873300b6017c0488265119218bc314823b0d3a2bf401f82830b46045a02fc281017e02f409283ba80b71bf438087750e7e0ebc3ab404180961b4409280930102036405f86d90df50096462802f001a22fc00288b9118600540a6801d009222ec03880010cae162c28d86590886228c417855511821ecc3fe87dd0ed21dbc3b889ff0e0a1dd438186e10dda1c4438f877d075e08544e588b7157e20440198ac7062a0e2c3ab832f0e661cdc39186f90c8e0a0402d805f004a02f405f8081048e0494013818e804b09243d987fd01220094386887b053a0b1c162804080bf0e6c08386da80b720bc45f87fd0fba21944b1893501320e6c0254001914620bc2aa801511821ecc3ee826b05220a24408802912162124432847f00660c5412d835b0ed21dbc3b887750dc21c4438f83af031e09443ab8151012a0002024c8bf001a20bc01788c30aaa005400288b911821b1c46488ff0d36038458b88a30092196458c826b10ca10b412d893b0d9d012645f844300c211843b788b70dda2e9200ec8c5005e230c006882f117e0054460888f003a219412d87710e3e017c464401d918a0034417802f1186223c10f88bf0aaa00540a6800511722304464869f003a1df43cd813f15a627c451b85a3118e132c02d401d805e230c44788c90d3e0034417821f117e155400a814d000a22e446087b30fba1c2c4ff85eb11fe012400e844300c222ec26589f1073e1e743cf87a10b5628fc3b086e300c62d0c40889131145018e265869f025e018c073808f18110186233846100a5007601788c3111e1a7c006882f043e22fc2aa8015029a230432a89cf0d3621242be88111146064c122801d0e5a1ca451f8967027e2d0c51b85a300b722ec071887a803b230c447869f105e00742ad80e110f50126006882f005e230c447821f11921a7c45f8555002a23044ff88ff142e0d64024802f0d3622fc006882f1186155400a814d000a22e4460805b010a1ef42be89f118221e741d48a3f0d1d012645f800d105e00bc4618555002a23044ff85eb0e96223c464869f043e053400288b90f661f74221807311761b34265805b13e20e7c23584630f3a1e7c2d58811116e28fc3b080e701360232017c049005d017e417886508fe053a02ec4d30d1500be01781570ca900be00288b9117e017423088bb00be2324265802f0eda1e74066402f80ba118445d80051172017c47f88c909960034417802f114611944088033117e1564221801511821ecc3fe89e313be0d7c1ad80cd0f361e7c3d086ff0ec21b8c030888f121a0a1409780bf018213bc0358499004e16a442482e710f5033600a88c911822a2448680618bca1a6a02fc00d105e22fc01788a30ab20054460886500be2ab4464405f801a20bc02e84651022219413b88bf08fe00bc451803308c222ec2ac84430c021f743b787710dc21c4438f838b0322) (ReplayFast.packedGroup 6 0x4322884b001e201c2258009104a23fc35c80e1108621740088841001618045748017003b159c2be86a4802f0004322885d11fe1ae40708843001220940078807001618044b286570caa211413584670d3e004c174892f06121e6c2b180330a0e031438580388023027413b89f513fa2942004c0010c8a212c0078807089623fc00586010afe0044004816b10820074070884310ba2ba41798017003f131c269801f1099007600086451096003c40380110012210404e88ff0afe05ac42a800b109e217400dc61b0bf1004600086451096003c403844b11fe002c300868d0d761ae4422884f10ba04bc5ac84cf108200740028aeb109a0444340400f91fe0004322801b104a15fc010884f10ba003c00840218d7226aa008c0010c8a212c002884d09a6002c3008aeb10a60a4c47f84e9088a1a740908a35012224bc00886bb1309003e000864510ba006c41282930afe212c47f800b0c02141c3e080d516722d1c34686b90886211442784cf003a21044db879b00a21d2c24c849b084e21341ac80070cc200c44bd8179001e17f4252818b09190076283857f007a08d411c835913622cba00dc0b70002191442588ff0016063400d88410f8602ec5df884f0d9624bc203856310ba1a742678a3510a6141c2b380c5168e0604422804d1566087c19987d50bb20fba001c0cb0005006e000864510ba002c00086451096006c49785630c020074429800515d605d4426401d80021914425801b031a23fc00585070ace03140b1801d08d2213c26788fd108a0a445a3401d8ace23fc00580010c8a25dc01a826b0522213c42284cf1405006e47f800b000219142be846b10ba0074283801b0f8200d4422826b109e11144db84cf0f36280c3a58163148900760c6800b00021914429855500021914002884d10a60924005860115d6134c504876d0f3a1a045f3869d108a237c427401988c615f4508837315ee0fac041401792ba27d2009c69f146d002e00086450016215a007c65f00ed002e34d88ff000218dc32285c510b21adc2bb800b001e005c31285290caa195c2e484690166015c148802c801f1adc56c400b800218dc32288590bc615dc35b85c5100e002c4c7800f00260224420801d0332102c00c81ab0c4500760008645100e212c225863710b2213c13f897d0c9628c442240138b8a000431b864510b21adc403800b001e263c2bb803b0032004c52e85270c4a143456040198aee1adc58b840b08ce0192009c00b069a0004322863710b21adc4c7884b0896178c2bb85c5109e09fc00c8625002614a200cc677154619e2009c5770b8a1adc32a83990c46195c1358825001e214c4c7884b0a4207a42bc80af0cc6259442e884310820bcc4fa89fd1269003e2bb8507158a02c44ca89cd07320e3c05986190a86031c0f4800f02b5002e00086450c6e21642f1884d0aee1adc2e2892f002e189401385290a4e195c005801907aa00840b68013003a056c02184be8033005c00586b70aee195c32a85c50c4a149c29486630cfe299c07e834f003a0ccc0cb813080171adc2bb86570caa1714312852712ca00644be800b01661ea419180210cfd005e2bb86b70b8a19dc33c801705ba0b6c1ea83d114ba149c35f850d02b5005e2e286b70cf219dc2bb802f16f20b5c5ff8017018500be2e286b70cee04042bb8a6705be26e40f7850b00422972013c64510a6117431b88590d6e15dc0b585c50c4a198c29486550cae1b0442e8843004e211401788250112068442080b30d862c84425402f8c6e191442c85770d6e19542e28529031a15640ba884b02c202cc02b802d83d208c2013c65704d625940818841104a0bcc0b489350ab224f2012c285006604a42f58025004e046406e82c103720a62012c12301b6030421084768003161c00040158b5606e42c9400d8da61bac17a804b0e4a06ec167829a800323fc4628001001a230c2b686b7168a1e4400a810312ca1a6c28385c50a4e14a400c80b300ae08b4191813b02b619fc2a1801307aa0e3c1a740198a0e15b42e285290d6e259408183010d8627342f9813b018900564628001001a230c00a8b4508861e442b680190d8605dc34d85070b8a14a400e8089032e02a41ac8130803b141c2b685c50a52149c0bb86b7139a1b0c3c88295018a0604026815b066607bc0f480a70cfe00b431140198002003446188c50f222d1435b856d0d36141c2e280b300ae14a40f481a1046100565a286b70ada2de42d48663002e1a6c28385c501661ffc33c80570b950036464800d111e000446280151182177434f80190f3a28fc00e85670ae622f4078855d105d007634d88c511fe000400e8161117600643cf8761001a223c34f8015118217742838025008a204401788a30aea03dc0b181bd10c900be09785070d3e18041c2845f080e050422384f30932015426384cb117219845de8973091a01ec554817a804b231447f8001003a058445d80190f421b8c3ce8a3f0f361c64006888f0d3e005446085dd105e009443282ed04e62fd44c6809102c6254c45180298ac62d0a012c059105e141c0b088bb111e1a7c3008811155e302415e82e305d221ec3318bb304720acc02a84170f62071c045894e803b23fc00c87a10dc61e6c38c800d111e231434d8849003a1ae401a80e108d221ec1ed855b001220ba00ec0010d36))) (q (ReplayFast.packedGroup 5 0x17645748af717e6013a003c00b0002191442e800d109e1a743d088ff0d02132c426800702a6003e421801310890016005869d0c020004322800515d62ed4426400d8f421dc400488ff0016180400086450d7203840b08461108615242b3857f0cb2214c5758a0900260a2442240038002191442e800911fe002c38f80030d1a1a7c34e8845109e29cc070816108c2209442185670cb22584429826b15262102001c6e3001e0004322885d001223fc0058601001a131c001884f0996213400380050cc2105400f85070ace02b4490882500ee111c256848d12e6062c52b807b02f5000e2638009000219143d387f70fa223fc00586010d7203840b084610e82210c2a4857d0afe04544298aeb125e2094001884d10aa135c26a80110026248c42289611081004600580010f361e644ff877502ca285c2f58015075e0d641ad891b087e0244037400f801223fc000864508b61174427892f0afa0582006c6e30002191442e800911fe002c300800d109a001c00281530a0e159c4228b2f02c21e7c4278761003e04bc41284f3080e24bc4b78019033a15d2006c6f50002191442e80090f4e1fdc3e888ff0016180400684210936128c42786b901c2058423088430a92159c2be857f0cb2214c575892f104a000c1358681006621543cd8799018202f436e89ff0e421dd40828167002a0462006c6f70e3e02dc000864510ba002447f800b0c02003c18986bb14e6209401d800310aa2ba44f887990f3e1c843ba876108e611dc1d880d3001a210c4de80e101d600ac42782e3108213ac55e8277126a0fec4978a1110a5003600583af000219143d387f70fa218f400a80db01ae0032007c6f70dea0004322885d00121e9c3fb87d111fe002c3008845001e1ae4070816110862cbc2a485670afa15fc174879b0f32214c575892f104a000c3c689ff0e4214d41af835b004a2152007c0010c8a211442e800911fe002c300884f025e13bc3ad87590e42259c23b86810d0a2cbc06985d915d22bac1718663004608f40eb85fa801323fc00580010c8a212c0078807089600244128011109e007400b865f00061a3435d884510ba087c097801b0dc6007c60487b7109a0ba415e849b00fe210a00dc7650f4213bc597849b000e213200bc0010c8a0044427801d002e21540078009007620944258807089623fc005885d0d3a17e400d879b0f3e1e843a2874b0ec21b8c2138359003e213424d831f157a13bc1fd892f017202941d2401f90ba1a7400381531086211410f82e9162900765e8884a802f0004322884b001e201c225800b0c020072008c8ff00121ae400180e100021914425885d003e) (q (ReplayFast.packedGroup 3 0x18dc42c869b001223fc0008645000e1c7c001880708ca04dc41281bf108a001442786b901c202ec3a088431082297c429400580160004322885d0d3a00143ce8a3f001a00240038003100e119409b88250e3e00a44978bbf161a210413582ed17ea263449a809102c6254c4294005801a00240008645000e000c403846510ba002c007884f0d3a0014341897705221f0c1768844801f00340008645000e000c403885d001223fc00586b901c22afc007400d8012000432280070006201c232813710ba23fc00586010bb22ba45758af70a12159c02340078002191442e800911fe002c30087a1001a213c0028567000e) (ReplayFast.packedGroup 0 0x10c8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095578 : (runProg 6 (evenMask 217) (s1095578,get4 s1095578 0) p1095578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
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
  intro h58 h90 h106 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have good : Claims4 f s1095578 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1142 71),Z2022,Z2859⟩,⟨⟨Z424,Z4083,Z424,Z424⟩,Z1389,Z2306,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u70 Z679 70),(R Z4157 u127 127),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1565,Z2483,Z3436⟩,⟨Z939,Z1796,Z2689,Z3830⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4030,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1184,(R u58 Z2136 58),Z2910⟩,⟨⟨Z493,(R Z4101 u127 127),Z493,Z493⟩,Z1456,Z2333,Z3274⟩,⟨Z739,Z1622,Z2577,Z3591⟩,⟨Z988,Z1846,Z2752,Z3886⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4048 u90 90),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1261 121),(R Z2222 u123 123),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z553,(R Z4118 u106 106),Z553,Z553⟩,Z1483,(R Z2378 u106 106),Z3306⟩,⟨(R u65 Z828 65),Z1687,(R Z2642 u123 123),Z3658⟩,⟨Z1035,(R Z1900 u69 69),Z2787,Z3930⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4064,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1370 u123 123),Z2255,(R u121 Z3137 121)⟩,⟨⟨Z610,Z4140,Z610,Z610⟩,(R Z1533 u90 90),Z2412,Z3337⟩,⟨(R Z897 u90 90),Z1754,Z2664,Z3762⟩,⟨(R u70 Z1086 70),(R u7 Z1977 7),Z2811,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1150 71),Z2051,Z2883⟩,⟨⟨Z437,Z4087,Z437,Z437⟩,Z1408,Z2315,(R Z3236 u59 59)⟩,⟨⟨(R u7 Z697 7),(R Z4161 u127 127),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1582 u127 127),(R u121 Z2519 121),Z3445⟩,⟨Z949,Z1823,Z2693,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1198,(R (R Z2193 u41 41) u59 59),(R u121 Z2941 121)⟩,⟨⟨Z510,Z4106,Z510,Z510⟩,Z1462,Z2343,Z3278⟩,⟨Z751,Z1636,(R Z2589 u122 122),Z3614⟩,⟨Z993,Z1850,Z2756,(R Z3908 u90 90)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z4052 u90 90) u106 106),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1322,Z2226,Z3052⟩,⟨⟨Z574,(R (R Z4122 u106 106) u127 127),Z574,Z574⟩,Z1492,Z2383,Z3310⟩,⟨(R u65 Z835 65),Z1722,Z2647,Z3718⟩,⟨Z1043,(R u70 Z1938 70),Z2792,(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4069,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1374 u123 123),Z2268,(R u121 Z3150 121)⟩,⟨⟨(R Z627 u69 69),Z4144,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1538,Z2435,Z3373⟩,⟨Z907,Z1773,Z2676,Z3786⟩,⟨(R u70 Z1095 70),(R u71 Z1993 71),Z2818,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4021 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1156 71),Z2061,Z2891⟩,⟨⟨Z474,Z4092,Z474,Z474⟩,Z1420,Z2325,Z3266⟩,⟨⟨(R u71 Z721 71),Z4165,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1586 u127 127),(R u121 Z2528 121),Z3515⟩,⟨Z976,Z1828,(R (R Z2721 u49 49) u61 61),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4038,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1210,Z2200,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z522,Z4110,Z522,Z522⟩,Z1471,Z2358,Z3282⟩,⟨Z786,(R u1 Z1653 1),Z2594,Z3620⟩,⟨Z1000,Z1866,Z2778,Z3916⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4056 u90 90),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1346 u25 25) u59 59),Z2230,Z3097⟩,⟨⟨Z579,Z4126,Z579,Z579⟩,Z1509,Z2389,Z3317⟩,⟨Z847,Z1742,Z2652,Z3724⟩,⟨(R Z1053 u69 69),(R u70 Z1946 70),Z2797,(R Z3947 u90 90)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4073,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1379,Z2276,Z3199⟩,⟨⟨(R u70 Z664 70),Z4148,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1544,Z2459,Z3384⟩,⟨Z925,Z1778,Z2681,Z3792⟩,⟨(R u70 Z1102 70),(R u71 Z2000 71),Z2838,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4026,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1172,(R u121 Z2106 121),Z2906⟩,⟨⟨Z480,Z4097,Z480,Z480⟩,(R Z1449 u25 25),Z2329,Z3270⟩,⟨(R u71 Z729 71),Z1610,Z2537,Z3575⟩,⟨Z980,Z1836,Z2748,Z3882⟩⟩,⟨⟨⟨Z187,Z4043,Z187,Z187⟩,(R u121 Z1255 121),(R Z2217 u123 123),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z528,(R Z4114 u106 106),Z528,Z528⟩,Z1479,Z2369,Z3302⟩,⟨Z792,(R u65 Z1679 65),(R Z2619 u59 59),Z3645⟩,⟨Z1013,Z1886,Z2783,Z3924⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4060 u90 90),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1356,Z2235,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z593,Z4130,Z593,Z593⟩,Z1517,Z2399,Z3327⟩,⟨Z884,Z1746,Z2657,Z3758⟩,⟨(R u6 Z1060 6),(R u70 Z1951 70),Z2806,Z3954⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4078,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1384,(R (R Z2302 u41 41) u61 61),(R Z3206 u122 122)⟩,⟨⟨(R u70 Z673 70),Z4153,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1553,Z2465,Z3422⟩,⟨Z931,Z1786,Z2685,Z3823⟩,⟨(R u7 Z1116 7),Z2005,(R Z2853 u127 127),(R Z3984 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4013 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1144 71),Z2023,Z2878⟩,⟨⟨Z428,Z4084,Z428,Z428⟩,Z1390,Z2307,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z682,Z4158,Z682,Z682⟩,Z1566,Z2485,Z3437⟩,⟨Z945,Z1798,Z2690,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4031 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1187,(R Z2139 u41 41),Z2911⟩,⟨⟨Z500,(R Z4102 u106 106),Z500,Z500⟩,Z1457,Z2336,Z3275⟩,⟨Z745,Z1624,Z2579,Z3596⟩,⟨Z990,Z1847,Z2753,Z3904⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4049 u90 90),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1263 u90 90),Z2223,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z561,(R Z4119 u106 106),Z561,Z561⟩,Z1485,(R Z2380 u106 106),Z3307⟩,⟨(R u65 Z830 65),Z1693,(R Z2644 u123 123),Z3686⟩,⟨Z1037,(R Z1901 u69 69),Z2788,Z3932⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4065,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1371 u123 123),Z2257,(R u121 Z3138 121)⟩,⟨⟨Z616,Z4141,Z616,Z616⟩,Z1534,Z2419,Z3339⟩,⟨Z898,Z1760,Z2666,Z3763⟩,⟨(R u70 Z1089 70),Z1979,Z2813,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1152 71),Z2054,Z2884⟩,⟨⟨(R (R Z471 u90 90) u106 106),(R Z4089 u127 127),(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,Z1410,Z2317,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u7 Z703 7),Z4162,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1583 u127 127),(R u121 Z2522 121),Z3510⟩,⟨Z950,Z1824,Z2696,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4035,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1200,(R (R Z2194 u41 41) u59 59),(R u121 Z2942 121)⟩,⟨⟨Z516,Z4107,Z516,Z516⟩,Z1465,Z2345,Z3279⟩,⟨Z752,Z1637,(R Z2591 u122 122),Z3616⟩,⟨Z994,Z1851,Z2757,Z3910⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4053 u90 90),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1339,Z2227,(R Z3077 u59 59)⟩,⟨⟨Z575,Z4123,Z575,Z575⟩,Z1493,Z2385,(R Z3311 u127 127)⟩,⟨(R u65 Z837 65),Z1725,Z2648,Z3719⟩,⟨Z1045,(R u70 Z1940 70),Z2793,(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4070,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1375,Z2269,Z3192⟩,⟨⟨(R Z628 u69 69),Z4145,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1540,Z2456,Z3378⟩,⟨Z911,Z1774,Z2677,Z3787⟩,⟨(R u70 Z1097 70),(R u71 Z1994 71),Z2819,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4022,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1158,Z2063,Z2896⟩,⟨⟨Z475,Z4094,Z475,Z475⟩,Z1421,Z2326,Z3267⟩,⟨⟨(R u71 Z723 71),(R Z4166 u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1587,(R u121 Z2529 121),Z3545⟩,⟨Z977,Z1829,(R (R Z2722 u49 49) u61 61),Z3875⟩⟩,⟨⟨⟨Z161,Z4040,Z161,Z161⟩,Z1212,Z2203,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z524,Z4111,Z524,Z524⟩,Z1476,Z2359,Z3283⟩,⟨Z787,(R u65 Z1670 65),(R (R Z2615 u49 49) u59 59),Z3632⟩,⟨Z1001,Z1879,Z2780,(R Z3917 u106 106)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4057 u90 90),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1347 u59 59),Z2231,Z3098⟩,⟨⟨Z580,Z4127,Z580,Z580⟩,Z1510,Z2394,Z3318⟩,⟨Z872,(R Z1743 u106 106),Z2653,Z3735⟩,⟨(R Z1054 u69 69),(R u70 Z1947 70),Z2802,(R Z3948 u90 90)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4075,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1380,(R (R Z2297 u41 41) u61 61),Z3200⟩,⟨⟨(R u70 Z667 70),Z4149,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1547,Z2460,Z3390⟩,⟨Z926,Z1780,Z2682,Z3801⟩,⟨(R u70 Z1103 70),(R u71 Z2002 71),Z2839,(R Z3977 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4027,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1176,(R u121 Z2107 121),Z2907⟩,⟨⟨Z481,Z4098,Z481,Z481⟩,(R (R Z1450 u25 25) u61 61),Z2330,Z3271⟩,⟨(R u71 Z730 71),Z1612,Z2541,Z3577⟩,⟨Z981,Z1837,Z2749,Z3883⟩⟩,⟨⟨⟨Z188,Z4044,Z188,Z188⟩,(R u121 Z1257 121),(R Z2219 u123 123),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z550,(R Z4115 u106 106),Z550,Z550⟩,Z1480,Z2371,Z3303⟩,⟨(R u65 Z821 65),(R u65 Z1682 65),Z2627,Z3652⟩,⟨Z1019,Z1889,Z2784,Z3925⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4061 u90 90),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1360,Z2236,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z596,(R Z4131 u127 127),Z596,Z596⟩,Z1522,Z2401,Z3328⟩,⟨(R Z892 u90 90),Z1749,Z2659,Z3759⟩,⟨(R u6 Z1069 6),Z1958,Z2807,Z3956⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z4079 u106 106),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1386,Z2303,(R Z3207 u122 122)⟩,⟨⟨(R u70 Z674 70),Z4154,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1561,Z2472,Z3432⟩,⟨Z933,Z1789,Z2686,Z3826⟩,⟨(R u7 Z1118 7),Z2011,(R Z2854 u127 127),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4015,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1146 71),Z2025,Z2880⟩,⟨⟨Z433,Z4085,Z433,Z433⟩,Z1392,Z2309,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u7 Z691 7),Z4159,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1571,Z2486,Z3439⟩,⟨Z947,Z1799,Z2691,Z3847⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4032 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1190,Z2170,(R u121 Z2939 121)⟩,⟨⟨Z504,Z4103,Z504,Z504⟩,Z1459,Z2341,Z3276⟩,⟨Z746,Z1625,Z2583,Z3603⟩,⟨Z991,Z1848,Z2754,Z3906⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4050 u90 90),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u58 Z1287 58),Z2224,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z562,(R Z4120 u106 106),Z562,Z562⟩,Z1486,(R Z2381 u106 106),Z3308⟩,⟨(R u65 Z832 65),Z1707,(R Z2645 u123 123),Z3710⟩,⟨Z1039,(R u6 Z1914 6),Z2790,Z3934⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4066 u106 106),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1372 u123 123),Z2259,(R u121 Z3148 121)⟩,⟨⟨Z622,Z4142,Z622,Z622⟩,Z1535,Z2421,Z3351⟩,⟨Z902,Z1763,Z2674,Z3764⟩,⟨(R u70 Z1091 70),(R u71 Z1988 71),Z2814,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4019,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1153 71),Z2059,Z2885⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4090,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1411,Z2323,Z3264⟩,⟨⟨(R u71 Z714 71),Z4163,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1584 u127 127),(R u121 Z2523 121),Z3512⟩,⟨Z951,Z1825,Z2698,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1204,(R Z2195 u59 59),(R u121 Z2943 121)⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,Z1466,Z2354,Z3280⟩,⟨Z755,Z1639,(R Z2592 u122 122),Z3617⟩,⟨Z996,Z1852,Z2764,Z3911⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4054 u90 90),(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1344 u25 25) u59 59),Z2228,Z3095⟩,⟨⟨Z577,Z4124,Z577,Z577⟩,Z1494,Z2387,(R Z3314 u127 127)⟩,⟨Z840,Z1731,Z2650,Z3721⟩,⟨Z1048,(R u70 Z1941 70),Z2794,Z3944⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4071,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1376,(R Z2270 u106 106),Z3194⟩,⟨⟨(R u6 Z648 6),(R Z4146 u127 127),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1541,Z2457,Z3380⟩,⟨Z913,Z1775,Z2678,Z3789⟩,⟨(R u70 Z1099 70),(R u71 Z1997 71),Z2823,Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4024,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1163,(R u121 Z2102 121),Z2902⟩,⟨⟨Z477,Z4095,Z477,Z477⟩,(R Z1422 u90 90),Z2327,Z3268⟩,⟨⟨(R u71 Z726 71),(R Z4167 u127 127),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1595,(R u121 Z2531 121),Z3546⟩,⟨Z978,Z1834,Z2745,Z3880⟩⟩,⟨⟨⟨Z162,Z4041,Z162,Z162⟩,Z1213,Z2205,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z526,(R Z4112 u127 127),Z526,Z526⟩,Z1477,Z2363,Z3284⟩,⟨Z789,(R u65 Z1673 65),(R (R Z2616 u49 49) u59 59),Z3637⟩,⟨Z1002,Z1880,Z2781,(R Z3918 u106 106)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4058 u90 90),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1351,Z2232,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z586,Z4128,Z586,Z586⟩,Z1511,Z2396,Z3319⟩,⟨Z875,(R Z1744 u106 106),Z2654,Z3749⟩,⟨(R Z1055 u69 69),(R u70 Z1949 70),Z2803,Z3950⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z4076 u127 127),(R u65 Z403 65),(R u65 Z403 65)⟩,Z1381,(R Z2298 u41 41),Z3204⟩,⟨⟨(R u70 Z668 70),Z4151,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1549,Z2461,Z3401⟩,⟨Z928,Z1783,Z2683,Z3803⟩,⟨Z1105,(R u71 Z2003 71),Z2844,(R Z3978 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4028,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1178,(R u121 Z2109 121),Z2908⟩,⟨⟨Z484,Z4099,Z484,Z484⟩,(R (R Z1451 u25 25) u61 61),Z2331,Z3272⟩,⟨(R u71 Z732 71),Z1613,Z2560,Z3578⟩,⟨Z985,Z1839,Z2750,Z3884⟩⟩,⟨⟨⟨Z189,Z4045,Z189,Z189⟩,(R u121 Z1258 121),(R Z2220 u123 123),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z551,(R Z4116 u106 106),Z551,Z551⟩,Z1481,(R Z2376 u106 106),Z3304⟩,⟨(R u65 Z824 65),(R u65 Z1684 65),Z2630,Z3654⟩,⟨Z1032,Z1892,Z2785,Z3926⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z4062 u90 90) u127 127),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1362,Z2238,(R Z3104 u122 122)⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,Z1523,Z2409,Z3333⟩,⟨(R Z895 u90 90),Z1751,Z2660,Z3760⟩,⟨(R u6 Z1073 6),(R u7 Z1962 7),Z2808,(R Z3957 u106 106)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4080,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1387,Z2304,(R Z3209 u122 122)⟩,⟨⟨(R u70 Z676 70),Z4155,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1562,Z2474,Z3433⟩,⟨Z935,Z1794,Z2687,Z3828⟩,⟨(R u7 Z1127 7),Z2016,(R Z2856 u127 127),(R Z3993 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4016 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1148 71),Z2028,Z2881⟩,⟨⟨Z434,Z4086,Z434,Z434⟩,Z1393,Z2311,(R Z3235 u61 61)⟩,⟨⟨(R u7 Z694 7),Z4160,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1572,(R u121 Z2516 121),Z3441⟩,⟨Z948,Z1820,Z2692,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4033,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1191,(R (R Z2191 u41 41) u59 59),(R u121 Z2940 121)⟩,⟨⟨Z507,Z4105,Z507,Z507⟩,Z1460,Z2342,Z3277⟩,⟨Z749,Z1635,(R Z2588 u122 122),Z3613⟩,⟨Z992,Z1849,Z2755,(R Z3907 u90 90)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4051 u90 90),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u58 Z1289 58),Z2225,(R u58 Z2972 58)⟩,⟨⟨Z567,(R Z4121 u106 106),Z567,Z567⟩,Z1487,Z2382,Z3309⟩,⟨(R u65 Z834 65),Z1718,(R Z2646 u123 123),Z3716⟩,⟨Z1041,(R u70 Z1935 70),Z2791,Z3936⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4067,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1373 u123 123),Z2266,(R u121 Z3149 121)⟩,⟨⟨Z625,Z4143,Z625,Z625⟩,Z1537,(R Z2433 u127 127),Z3372⟩,⟨Z905,Z1769,Z2675,Z3784⟩,⟨(R u70 Z1093 70),(R u71 Z1991 71),Z2817,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1155 71),Z2060,Z2890⟩,⟨⟨(R (R Z473 u90 90) u106 106),(R Z4091 u106 106),(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1419,Z2324,Z3265⟩,⟨⟨(R u71 Z720 71),(R Z4164 u127 127),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1585 u127 127),(R u121 Z2525 121),Z3514⟩,⟨Z975,Z1827,Z2700,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4037 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1207,(R (R Z2196 u41 41) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z521,Z4109,Z521,Z521⟩,Z1468,Z2357,Z3281⟩,⟨Z758,(R u1 Z1644 1),(R Z2593 u122 122),Z3619⟩,⟨Z998,Z1860,Z2765,Z3914⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4055 u90 90),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1345 u25 25) u59 59),Z2229,Z3096⟩,⟨⟨Z578,Z4125,Z578,Z578⟩,Z1507,Z2388,(R Z3315 u127 127)⟩,⟨Z845,(R Z1741 u106 106),Z2651,Z3722⟩,⟨(R Z1051 u69 69),(R u70 Z1944 70),Z2796,Z3946⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4072,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1378,(R Z2271 u106 106),Z3198⟩,⟨⟨(R u70 Z661 70),Z4147,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1543,Z2458,Z3382⟩,⟨Z916,Z1777,Z2679,Z3791⟩,⟨(R u70 Z1100 70),(R u71 Z1999 71),Z2833,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4025,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1170,(R u121 Z2104 121),Z2903⟩,⟨⟨Z478,Z4096,Z478,Z478⟩,Z1428,Z2328,Z3269⟩,⟨(R u71 Z727 71),Z1609,(R u121 Z2532 121),Z3572⟩,⟨Z979,Z1835,Z2747,Z3881⟩⟩,⟨⟨⟨Z164,Z4042,Z164,Z164⟩,Z1215,Z2214,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z527,(R Z4113 u106 106),Z527,Z527⟩,Z1478,Z2365,Z3301⟩,⟨Z790,(R u65 Z1676 65),(R (R Z2618 u49 49) u59 59),Z3641⟩,⟨Z1004,Z1883,Z2782,Z3920⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4059 u90 90),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1354,Z2234,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z590,Z4129,Z590,Z590⟩,Z1516,Z2398,Z3320⟩,⟨Z878,(R Z1745 u106 106),Z2655,Z3756⟩,⟨(R Z1056 u69 69),(R u70 Z1950 70),Z2805,Z3951⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4077,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1383,(R (R Z2299 u41 41) u61 61),(R Z3205 u122 122)⟩,⟨⟨(R u70 Z670 70),(R Z4152 u127 127),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1550,Z2462,Z3410⟩,⟨Z929,Z1784,Z2684,Z3816⟩,⟨Z1110,(R u71 Z2004 71),Z2845,(R Z3983 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4029,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1181,(R Z2112 u106 106),Z2909⟩,⟨⟨Z490,Z4100,Z490,Z490⟩,Z1455,Z2332,Z3273⟩,⟨Z735,Z1617,Z2570,Z3579⟩,⟨Z987,Z1841,Z2751,Z3885⟩⟩,⟨⟨⟨Z190,(R Z4047 u127 127),Z190,Z190⟩,(R u121 Z1260 121),(R Z2221 u123 123),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z552,(R Z4117 u106 106),Z552,Z552⟩,Z1482,(R Z2377 u106 106),Z3305⟩,⟨(R u65 Z826 65),(R u65 Z1685 65),(R Z2641 u123 123),Z3656⟩,⟨Z1034,Z1895,Z2786,Z3928⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4063,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1365,Z2241,(R u121 Z3136 121)⟩,⟨⟨(R Z601 u5 5),(R Z4139 u127 127),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1528 u90 90),Z2410,Z3335⟩,⟨(R Z896 u90 90),Z1752,Z2663,Z3761⟩,⟨(R u6 Z1077 6),(R u7 Z1965 7),Z2810,(R Z3958 u106 106)⟩⟩,⟨⟨⟨Z417,Z4082,Z417,Z417⟩,Z1388,Z2305,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z677 70),Z4156,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1563,Z2482,Z3434⟩,⟨Z937,Z1795,Z2688,Z3829⟩,⟨(R u71 Z1139 71),Z2019,(R Z2857 u127 127),(R Z3994 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095578 ok1095578)
