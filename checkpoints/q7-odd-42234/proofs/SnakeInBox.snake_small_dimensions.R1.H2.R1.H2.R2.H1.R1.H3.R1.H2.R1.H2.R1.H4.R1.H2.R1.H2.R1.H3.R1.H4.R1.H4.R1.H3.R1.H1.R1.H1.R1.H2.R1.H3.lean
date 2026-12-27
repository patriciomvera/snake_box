import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 62129856913457) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 3359079) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472877) (lf 119861129461846) (lf 139101174472877) (lf 139101174472877)) (lf 8120868889)) (node (node (lf 1302673) (lf 14020102025498287898684) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 15704342533) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 140202833862815)) (node (node (lf 118209782161559) (lf 141303419248833) (lf 118209782161559) (lf 118209782161559)) (node (lf 91880723694654925561987088) (lf 14362001425) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466157489704943750) (lf 62129454243941)) (node (node (lf 8117414157133615939732) (lf 3244331) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279021593) (lf 131953475846196) (lf 66524279021593) (lf 66524279021593)) (lf 16040730831) (lf 68727060930605))) (node (node (node (lf 172037) (lf 132507057856689) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 3441009) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956087) (lf 139652607492186) (lf 69823350956087) (lf 69823350956087)) (lf 1810525)) (node (node (lf 1319057) (lf 17249067199) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 12080021511) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 123710025212113)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827363070096) (lf 16912449553) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560226109437932765320) (lf 66528037642313)) (node (node (lf 14966579355) (lf 3473719) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 138550679928886) (lf 136901614280857) (lf 136901614280857)) (lf 123709085573321) (lf 132507057823917))) (node (node (node (lf 1122313) (lf 2040023) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 3473789) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117039) (lf 136354877866086) (lf 140200686117039) (lf 140200686117039)) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 70927023808577) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 15033171975) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 1876069)) (node (node (lf 87421711769747) (lf 3260687) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307581975) (lf 128653061865496) (lf 34638307581975) (lf 34638307581975)) (lf 1053955576194228418) (lf 136904835899593)) (node (node (lf 106113677893785) (lf 3522881) (lf 106113677893785) (lf 106113677893785)) (node (lf 104466222637226) (lf 116561118134336) (lf 104466222637226) (lf 104466222637226)) (lf 121510330671253) (lf 62129856897071))) (node (node (node (lf 9887797121271134814212) (lf 140754200363192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 12482723845) (lf 128104984289447) (lf 128104984289447)) (lf 35738356260913) (lf 69825498701915)) (node (node (lf 7822230218758660702340) (lf 141304359002337) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 10200743953) (lf 11879702695) (lf 11879702695)) (lf 56630151012419) (lf 1892455)) (node (node (lf 2214830101) (lf 3211553) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813337) (lf 128654135607336) (lf 31339772813337) (lf 31339772813337)) (lf 15906513101) (lf 131407546245323)) (node (node (lf 93469629776035) (lf 3391829) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723839311917) (lf 126457259802696) (lf 68723839311917) (lf 68723839311917)) (lf 122060220711062) (lf 140203907735759)))) (node (node (node (node (lf 1204357) (lf 111225898279995991730552880) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 3506535) (lf 125906229469349) (lf 125906229469349)) (node (lf 7084401006900703232156) (lf 128657222615126) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8120770585)) (node (node (lf 1433735) (lf 139104127525053) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 16644087928) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557105825) (lf 140202699612367)) (node (node (lf 6715326495144419672198) (lf 9482770506746634698944) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 15033171985) (lf 132503030849709) (lf 132503030849709)) (lf 44535120437257) (lf 66528037642343)) (node (node (lf 4228128799) (lf 3244337) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297269) (lf 102266795671606) (lf 136901614297269) (lf 136901614297269)) (lf 14966972615) (lf 110016824868412175078228012))) (node (node (node (lf 1220741) (lf 141303419314385) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 3375481) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 131956428636256) (lf 34638576148511) (lf 34638576148511)) (lf 68725718556749)) (node (node (lf 1543675923) (lf 17114718431) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 12482723847) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 123710025113761)) (node (node (lf 101715631349909) (lf 3178761) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387139475112755220) (lf 92369177608216) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1663051) (lf 132506789404901)) (node (node (lf 8191210140627843104918) (lf 3391803) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614182553) (lf 116560715481146) (lf 136901614182553) (lf 136901614182553)) (lf 132505178579145) (lf 139104127590573))) (node (node (node (lf 110512261243017) (lf 2089143) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663461) (lf 3473791) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551866551) (lf 136355146301546) (lf 140200551866551) (lf 140200551866551)) (lf 139103322218701)) (node (node (lf 86321931657363) (lf 70926889590897) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 15435874311) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 1603338648727093284)) (node (node (lf 120407060603027) (lf 3522835) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579666835849238) (lf 139648178307096) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448837) (lf 136905372803241)) (node (node (lf 7084274890716363292816) (lf 3195205) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 104466155389082) (lf 125357211287616) (lf 104466155389082) (lf 104466155389082)) (lf 14295793812) (lf 61030076833839))) (node (node (node (lf 1286277) (lf 1024059) (lf 1286277) (lf 1286277)) (node (lf 101716705222821) (lf 14227767301) (lf 101716705222821) (lf 101716705222821)) (lf 96718788228421268288241696) (lf 69825364451415)) (node (node (lf 30238650343447) (lf 141304358904033) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 12080021521) (lf 12819226795) (lf 12819226795)) (lf 113812943986883) (lf 1612345848116068390)) (node (node (lf 6241361941) (lf 3309861) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023607) (lf 139649252048936) (lf 66524816023607) (lf 66524816023607)) (lf 8707854109071898132676) (lf 130857723322570)) (node (node (lf 55528357404707) (lf 3195229) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557187765) (lf 138551887888456) (lf 106115557187765) (lf 106115557187765)) (lf 5839167513) (lf 131407411994799)))) (node (node (node (node (lf 1335431) (lf 132507192107217) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 3244397) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298010295745849426076) (lf 139652339056726) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 121510733373595)) (node (node (lf 1695919) (lf 1153060608667254972) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 17046741118) (lf 129204361732267) (lf 129204361732267)) (lf 141300197630113) (lf 8265145767599913156766)) (node (node (lf 7896026205551422750854) (lf 3187075) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751766697) (lf 15435874321) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035271) (lf 66527500754985)) (node (node (lf 6375596055) (lf 3391797) (lf 6375596055) (lf 6375596055)) (node (lf 101717107875993) (lf 117659958689846) (lf 101717107875993) (lf 101717107875993)) (lf 1712209) (lf 132507057873069))) (node (node (node (lf 73735) (lf 9445818464107210014928) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 3473785) (lf 100617059377319) (lf 100617059377319)) (node (lf 96114251522628260181950494) (lf 126459138850916) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 123709890978005)) (node (node (lf 10403094675) (lf 1153061708313116862) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 13422362631) (lf 7315267629) (lf 7315267629)) (lf 55530505150531) (lf 141302345474209)) (node (node (lf 720660063086346376) (lf 3195149) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916265447573) (lf 105563317338136) (lf 103916265447573) (lf 103916265447573)) (lf 120410282221763) (lf 136905372803303)) (node (node (lf 35736342732825) (lf 3211583) (lf 35736342732825) (lf 35736342732825)) (node (lf 9150418326558640242840) (lf 125356808634426) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8855378520966094717072) (lf 9298240007368015970476))) (node (node (node (lf 237585) (lf 1144050660230742198) (lf 237585) (lf 237585)) (node (lf 89464347826474012186542088) (lf 1187845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200551833759) (lf 138554572243056) (lf 140200551833759) (lf 140200551833759)) (lf 9298167940976811344076)) (node (node (lf 117108525670547) (lf 70926889525313) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 16107044871) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 130307766132901)) (node (node (lf 120409073901723) (lf 3277079) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 105564391079976) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 9150666052579048063144)) (node (node (lf 8265006124671490523280) (lf 3162439) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738222026781) (lf 136352327729216) (lf 35738222026781) (lf 35738222026781)) (lf 6376054855) (lf 110621361574202983892762670))) (node (node (node (lf 1679533) (lf 876635) (lf 1679533) (lf 1679533)) (node (lf 128104447385737) (lf 14630469637) (lf 128104447385737) (lf 128104447385737)) (lf 106115691421873) (lf 123710025195735)) (node (node (lf 47832447049751) (lf 141304224751841) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 12482723857) (lf 16040583343) (lf 16040583343)) (lf 127007486189767) (lf 131407277777063)) (node (node (lf 12684861595) (lf 3309863) (lf 12684861595) (lf 12684861595)) (node (lf 35737953542185) (lf 109963242962996) (lf 35737953542185) (lf 35737953542185)) (lf 7449747535) (lf 130857655943338)) (node (node (lf 55528894341157) (lf 3318163) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665325) (lf 123159530176596) (lf 103916399665325) (lf 103916399665325)) (lf 8120885321) (lf 9372026984762366017710)))) (node (node (node (node (lf 1597603) (lf 132507192074417) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 3309935) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738356244511) (lf 128657491050586) (lf 35738356244511) (lf 35738356244511)) (lf 122060556427418)) (node (node (lf 270353) (lf 8523604031) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 10200743943) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 1843297)) (node (node (lf 2214797333) (lf 3293443) (lf 2214797333) (lf 2214797333)) (node (lf 7084346957107568115856) (lf 16107044881) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455598217) (lf 62129454227497)) (node (node (lf 12819112095) (lf 3522869) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703129) (lf 126456051843126) (lf 106115288703129) (lf 106115288703129)) (lf 101553310987325458780586000) (lf 139104127639757))) (node (node (node (lf 1122439) (lf 9445818464106941382832) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 3342715) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200686117051) (lf 138553766936676) (lf 140200686117051) (lf 140200686117051)) (lf 121510733455565)) (node (node (lf 29138736029715) (lf 70927023841377) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 14362001415) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 1153045214564941984)) (node (node (lf 828750302635262088) (lf 3326221) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101167217803412) (lf 119856968712216) (lf 101167217803412) (lf 101167217803412)) (lf 129206509461699) (lf 128108608430249)) (node (node (lf 123705863954589) (lf 3375425) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559979) (lf 136351925076026) (lf 105016045559979) (lf 105016045559979)) (lf 6241820741) (lf 62129856929895))) (node (node (node (lf 368645) (lf 17249018089) (lf 368645) (lf 368645)) (node (lf 101716168335525) (lf 11275378728) (lf 101716168335525) (lf 101716168335525)) (node (lf 9371810785588751483038) (lf 139654889193596) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 9298154428528259072156)) (node (node (lf 117110136316053) (lf 70926620958785) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 16912449543) (lf 4228243495) (lf 4228243495)) (lf 8412670172896167501956) (lf 129757943210148)) (node (node (lf 981886983952629915) (lf 3244315) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855785096552431766) (lf 119858042454056) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 9150666052578913616040)) (node (node (lf 2886000675) (lf 3178833) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860085) (lf 117661166649416) (lf 68723570860085) (lf 68723570860085)) (lf 14967038151) (lf 132507192090799))) (node (node (node (lf 647185) (lf 2072701) (lf 647185) (lf 647185)) (node (lf 128105521160329) (lf 15301640197) (lf 128105521160329) (lf 128105521160329)) (lf 106115691389089) (lf 123710025162959)) (node (node (lf 100615582834835) (lf 141304224555201) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446959) (lf 13422362641) (lf 62126769446959) (lf 62126769446959)) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 14832378013) (lf 3424553) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119897) (lf 123157382692916) (lf 66524279119897) (lf 66524279119897)) (lf 7449862223) (lf 68726792478821)) (node (node (lf 95119098552483) (lf 3391845) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021021) (lf 131955623329876) (lf 139100906021021) (lf 139100906021021)) (lf 8120967253) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 548883) (lf 62129856716849) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 3408231) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472861) (lf 123159664394326) (lf 139101174472861) (lf 139101174472861)) (lf 8120967241)) (node (node (lf 1433745) (lf 141304224653533) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 15704563818) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 122610245099727)) (node (node (lf 100615985488019) (lf 9482770506747171700960) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494582086001678942224) (lf 14362484822) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1646665) (lf 66527500755045)) (node (node (lf 1302559) (lf 3309867) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 136351522422836) (lf 106115288719541) (lf 106115288719541)) (lf 13893198023) (lf 68726792429645))) (node (node (node (lf 303109) (lf 141303419347153) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 3457393) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823350956079) (lf 125359358771296) (lf 69823350956079) (lf 69823350956079)) (lf 68725987057755)) (node (node (lf 1450129) (lf 141304358887647) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 12080701492) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1450199766641705027) (lf 141302345490653)) (node (node (lf 88520954929289) (lf 3514795) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 16912621692) (lf 1482805) (lf 1482805)) (lf 1044945627757707400) (lf 66528037642281)) (node (node (lf 12819095703) (lf 3506487) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 139650191573046) (lf 106115288604825) (lf 106115288604825)) (lf 132505178595529) (lf 139104396091597))) (node (node (node (lf 40134926082057) (lf 2039991) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707362447494) (lf 3359103) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200686117023) (lf 138553901154406) (lf 140200686117023) (lf 140200686117023)) (lf 123709890928845)) (node (node (lf 46732801155093) (lf 70927023743073) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 15033491552) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 59930162274341)) (node (node (lf 102815008792731) (lf 3293455) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103861798) (lf 131951596797976) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1053962173398221003) (lf 136904835899561)) (node (node (lf 123705863938201) (lf 3547567) (lf 123705863938201) (lf 123705863938201)) (node (lf 104466222637210) (lf 117660629778496) (lf 104466222637210) (lf 104466222637210)) (lf 14765695172) (lf 69826572574799))) (node (node (node (lf 1286289) (lf 1040509) (lf 1286289) (lf 1286289)) (node (lf 101716168335497) (lf 12483338298) (lf 101716168335497) (lf 101716168335497)) (lf 35738356228145) (lf 69825498701911)) (node (node (lf 7822230220957683957892) (lf 141304359002305) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 10201735192) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 57731273252903)) (node (node (lf 4093911069) (lf 3178789) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136309) (lf 131952670539816) (lf 66524279136309) (lf 66524279136309)) (lf 14832738501) (lf 131407546245291)) (node (node (lf 1351717) (lf 3359063) (lf 1351717) (lf 1351717)) (node (lf 68723839311901) (lf 128656283091016) (lf 68723839311901) (lf 68723839311901)) (lf 6510272597) (lf 140203907735727)))) (node (node (node (node (lf 1335429) (lf 111225898279994892218925104) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 3539303) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808194401697964) (lf 131955757547606) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1794139)) (node (node (lf 1695879) (lf 140754468831452) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 16912449541) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728433) (lf 140202699612319)) (node (node (lf 7895918115861830975622) (lf 9482770504547611443392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 15033573472) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614661) (lf 62129454243913)) (node (node (lf 6375612447) (lf 3309873) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719529) (lf 105565330604086) (lf 106115288719529) (lf 106115288719529)) (lf 16040714439) (lf 132507057873125))) (node (node (node (lf 1351813) (lf 141303419314353) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 3408249) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216705591) (lf 136354475212896) (lf 69823216705591) (lf 69823216705591)) (lf 68725718556701)) (node (node (lf 1812111379) (lf 17114718399) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 12483354682) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 141302345490593)) (node (node (lf 101715094446217) (lf 3211529) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387141674136010772) (lf 98966247473176) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 113813212455107) (lf 136904835916005)) (node (node (lf 1318945) (lf 3178813) (lf 1318945) (lf 1318945)) (node (lf 7084382990303170461848) (lf 117660227125306) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 132506252353741) (lf 9298240007368016167116))) (node (node (node (lf 6198790635083801870468) (lf 1892567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061863) (lf 1105925) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551866543) (lf 138554169589866) (lf 140200551866543) (lf 140200551866543)) (lf 139103322218653)) (node (node (lf 99516071190675) (lf 70926889590881) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 15436144742) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 1603340847750348836)) (node (node (lf 120409073885339) (lf 3195157) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149973036613654) (lf 98967321215016) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6241787981) (lf 132506789159081)) (node (node (lf 8264866511433774596240) (lf 3227973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1548349) (lf 126456722931776) (lf 1548349) (lf 1548349)) (lf 120960574849172) (lf 69826438291535))) (node (node (node (lf 1417349) (lf 1040491) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 14228168788) (lf 128104984289445) (lf 128104984289445)) (lf 96718788228421268019740704) (lf 69825364418639)) (node (node (lf 47832447000599) (lf 141304358904001) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 12080783412) (lf 16040452267) (lf 16040452267)) (lf 118210990497987) (lf 13208364209916567142438)) (node (node (lf 85837127663781805736280084) (lf 3162407) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772715033) (lf 100067638165556) (lf 31339772715033) (lf 31339772715033)) (lf 1695823) (lf 130857723322538)) (node (node (lf 55528894275619) (lf 3277149) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557187757) (lf 139651399532616) (lf 106115557187757) (lf 106115557187757)) (lf 6510272585) (lf 140203773485263)))) (node (node (node (node (lf 1597575) (lf 132507192107185) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 3309933) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 123159932829786) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122610245001371)) (node (node (lf 927837191354318982) (lf 139104060407996) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 1187847) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 9371954918371161129118)) (node (node (lf 1253401) (lf 3195139) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 15436226662) (lf 132503030833321) (lf 132503030833321)) (lf 114912455614601) (lf 57731273269289)) (node (node (lf 6375858207) (lf 3424565) (lf 6375858207) (lf 6375858207)) (node (lf 136901614297257) (lf 119858981978166) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192783) (lf 139104127639781))) (node (node (node (lf 188423) (lf 9445818464107210014896) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 3539321) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115691405495) (lf 128658162139236) (lf 106115691405495) (lf 106115691405495)) (lf 123709890977997)) (node (node (lf 10403111059) (lf 2105473) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 13422878792) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 141302345375905)) (node (node (lf 828750302635278484) (lf 3244301) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103915996881045) (lf 109961363914776) (lf 103915996881045) (lf 103915996881045)) (lf 129206375243971) (lf 132506789404873)) (node (node (lf 53330676293661) (lf 3277119) (lf 53330676293661) (lf 53330676293661)) (node (lf 9150449853405433495704) (lf 126456320278586) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8855446076609906966672) (lf 9298226494919463764140))) (node (node (node (lf 368657) (lf 2039929) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582280) (lf 1089553) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7084410014100092207262) (lf 139654083887216) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8265136760400524181660)) (node (node (lf 117110136283283) (lf 70926889394241) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 16107233392) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 120409073868947) (lf 3490073) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292327) (lf 109962437656616) (lf 12819292327) (lf 12819292327)) (lf 7315628109) (lf 8855486620552901755048)) (node (node (lf 1335331) (lf 3227975) (lf 1335331) (lf 1335331)) (node (lf 68723839311931) (lf 138551351017536) (lf 68723839311931) (lf 68723839311931)) (lf 5839052823) (lf 132507192090855))) (node (node (node (lf 918828892453732484) (lf 876603) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222793) (lf 14630821978) (lf 101716705222793) (lf 101716705222793)) (lf 106115691421857) (lf 123710025195727)) (node (node (lf 84022336846697872777953286) (lf 141304224751809) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 12483436602) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023060679) (lf 15638257831)) (node (node (lf 14832345243) (lf 3326247) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542169) (lf 116560312827956) (lf 35737953542169) (lf 35737953542169)) (lf 6375989323) (lf 1941613)) (node (node (lf 88253503491431971867082756) (lf 3342687) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665309) (lf 125358553464916) (lf 103916399665309) (lf 103916399665309)) (lf 5839069209) (lf 8855513644349823500462)))) (node (node (node (node (lf 873787397950718084) (lf 141303419363537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 3342703) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823350956091) (lf 131956025983066) (lf 69823350956091) (lf 69823350956091)) (lf 999920078253801626)) (node (node (lf 401425) (lf 14093889002892771967038) (lf 401425) (lf 401425)) (node (lf 129204361715875) (lf 10201653272) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 6510338129)) (node (node (lf 84626873552489231146975240) (lf 3350935) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8855234388183685070992) (lf 16107315312) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595131529) (lf 66527500738633)) (node (node (lf 14966595743) (lf 3359031) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 128655075131446) (lf 136902151184565) (lf 136902151184565)) (lf 114912858317001) (lf 139104127639725))) (node (node (node (lf 1237127) (lf 9445818463007429755056) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 3391869) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115691372719) (lf 139653278580836) (lf 106115691372719) (lf 106115691372719)) (lf 139103053766869)) (node (node (lf 29139004465171) (lf 70927023841345) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 14362402902) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 9445746397716005126304)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (node (lf 103366241058964) (lf 123155503644696) (lf 103366241058964) (lf 103366241058964)) (lf 129207314800843) (lf 136905372803301)) (node (node (lf 106113677910169) (lf 3408193) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559963) (lf 138550948364346) (lf 105016045559963) (lf 105016045559963)) (lf 5704818709) (lf 69826572574827))) (node (node (node (lf 368669) (lf 17249018041) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 12080021509) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588483047582) (lf 9298167940976408625308)) (node (node (lf 117110136348821) (lf 70926084087873) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 16912539772) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 981886983818403986) (lf 3277083) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 123156577386536) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 1925227)) (node (node (lf 11208532131) (lf 3211601) (lf 11208532131) (lf 11208532131)) (node (lf 35738221977645) (lf 119860189937736) (lf 35738221977645) (lf 35738221977645)) (lf 122609976533143) (lf 140203907735783))) (node (node (node (lf 385055) (lf 8389501021) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 15301910628) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 140202833862871)) (node (node (lf 118207768879251) (lf 141303956250849) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416605737) (lf 13422960712) (lf 35737416605737) (lf 35737416605737)) (lf 8486430125394151096454) (lf 15503777959)) (node (node (lf 12684861589) (lf 3457321) (lf 12684861589) (lf 12684861589)) (node (lf 35737953443865) (lf 125356405981236) (lf 35737953443865) (lf 35737953443865)) (lf 14027448523) (lf 68727060930661)) (node (node (lf 99517145063587) (lf 3424613) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557138605) (lf 136353669906516) (lf 106115557138605) (lf 106115557138605)) (lf 6510256153) (lf 1974385))))) (node (node (node (node (node (lf 548899) (lf 111225898279995991999184976) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 3424615) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971885) (lf 125358687682646) (lf 139100905971885) (lf 139100905971885)) (lf 6510157849)) (node (node (lf 1695889) (lf 141304224653501) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 16107217008) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171361) (lf 140202699612375)) (node (node (lf 118208171532435) (lf 9482770506747171700928) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526761) (lf 14630469649) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453701) (lf 57731273498697)) (node (node (lf 2214846491) (lf 3178801) (lf 2214846491) (lf 2214846491)) (node (lf 101717107974313) (lf 138550545711156) (lf 101717107974313) (lf 101717107974313)) (lf 14966972619) (lf 68726792429613))) (node (node (node (lf 565253) (lf 141303419347121) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 3482023) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956063) (lf 126458870415456) (lf 69823350956063) (lf 69823350956063)) (lf 68725718605909)) (node (node (lf 1712273) (lf 141304358887615) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 12214255623) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 123710025212065)) (node (node (lf 101715094462601) (lf 3547567) (lf 101715094462601) (lf 101715094462601)) (node (lf 1387141674337476644) (lf 17046683665) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1044949476249747592) (lf 62129453998121)) (node (node (lf 14966579351) (lf 3522871) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184553) (lf 105565599039546) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353743) (lf 139104396091565))) (node (node (node (lf 79791760533807327459983364) (lf 2089191) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 3383707) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015911309487) (lf 139653412798566) (lf 105015911309487) (lf 105015911309487)) (lf 139103322218709)) (node (node (lf 46732801187861) (lf 70927023743041) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 15301640199) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 1603340847951945796)) (node (node (lf 120407194837147) (lf 3326223) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149973103861782) (lf 136349643374616) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1053962173398212802) (lf 128108474212521)) (node (node (lf 123708011454621) (lf 3391811) (lf 123708011454621) (lf 123708011454621)) (node (lf 855787295844155546) (lf 119859653066816) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960574849172) (lf 69826572574767))) (node (node (node (lf 1417361) (lf 1024107) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 12885991488) (lf 128105521160359) (lf 128105521160359)) (lf 96716463925156082222497824) (lf 69825498701903)) (node (node (lf 1237015) (lf 141304358969569) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 11274616849) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 1612349146718330950)) (node (node (lf 6241394717) (lf 3195173) (lf 6241394717) (lf 6241394717)) (node (lf 35737953558569) (lf 136350717116456) (lf 35737953558569) (lf 35737953558569)) (lf 15906480325) (lf 130307900137643)) (node (node (lf 29139809902627) (lf 3473751) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570810909) (lf 131954818023496) (lf 68723570810909) (lf 68723570810909)) (lf 5839167561) (lf 140203773485287)))) (node (node (node (node (lf 1597573) (lf 132507192107241) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 3391851) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697948) (lf 136353804124246) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122610379350219)) (node (node (lf 1433759) (lf 140754468831420) (lf 1433759) (lf 1433759)) (node (lf 96218878664867) (lf 16912523388) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728417) (lf 140202699579599)) (node (node (lf 7896026202252887867526) (lf 9482761497348356702400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849705) (lf 15301640209) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147973) (lf 62129454243881)) (node (node (lf 6375596059) (lf 3326257) (lf 6375596059) (lf 6375596059)) (node (lf 106115288719513) (lf 109963377180726) (lf 106115288719513) (lf 106115288719513)) (lf 16040845519) (lf 139104396091627))) (node (node (node (lf 1613957) (lf 132506789224625) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 3424633) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823216672815) (lf 138553498501216) (lf 69823216672815) (lf 69823216672815)) (lf 105180088500219139439820828)) (node (node (lf 1234000593027235859) (lf 17114587327) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288703013) (lf 12885426183) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 141302345474257)) (node (node (lf 101715631349897) (lf 3227913) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608667668) (lf 100065759117336) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 128108608659657)) (node (node (lf 35736342749209) (lf 3277117) (lf 35736342749209) (lf 35736342749209)) (node (lf 9150449853405433594024) (lf 119859250413626) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 132506252353737) (lf 9298240007368016167084))) (node (node (node (lf 7379382255801213173892) (lf 1892535) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 1089543) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551866527) (lf 139653681234026) (lf 140200551866527) (lf 140200551866527)) (lf 139103053717709)) (node (node (lf 117108257235091) (lf 70926889590849) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 15704342535) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 13134568226422339960868)) (node (node (lf 102815008776339) (lf 3211543) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 100066832859176) (lf 105015777091735) (lf 105015777091735)) (lf 7315529805) (lf 136904835670185)) (node (node (lf 8265006124671624773776) (lf 3293509) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738222026805) (lf 128655746220096) (lf 35738222026805) (lf 35738222026805)) (lf 120960574849172) (lf 69826438291503))) (node (node (node (lf 1417373) (lf 1040475) (lf 1417373) (lf 1417373)) (node (lf 101716168319113) (lf 14362001413) (lf 101716168319113) (lf 101716168319113)) (lf 96718788228420168508112928) (lf 69825364418591)) (node (node (lf 30238650327059) (lf 141304358772929) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226791) (lf 12214255633) (lf 12819226791) (lf 12819226791)) (lf 127007083520195) (lf 1612349146650951718)) (node (node (lf 10805813403) (lf 3211559) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136297) (lf 102266661453876) (lf 66524279136297) (lf 66524279136297)) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 29140078370853) (lf 3342685) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187741) (lf 117661971955796) (lf 106115557187741) (lf 106115557187741)) (lf 8120967255) (lf 140203773485231)))) (node (node (node (node (lf 1335443) (lf 141303419363561) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 3342701) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1564735) (lf 125358956118106) (lf 1564735) (lf 1564735)) (lf 122060556427466)) (node (node (lf 1187857) (lf 1153060608667254972) (lf 1187857) (lf 1187857)) (node (lf 129204227498147) (lf 1105937) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 9371954918370892693662)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 15704342545) (lf 132504104607917) (lf 132504104607917)) (lf 128106595147913) (lf 66528037642341)) (node (node (lf 10805829787) (lf 3473717) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 123157516910646) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192781) (lf 130307900350669))) (node (node (node (lf 319495) (lf 8892402629997261095088) (lf 319495) (lf 319495)) (node (lf 127005875314855) (lf 3187075) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405487) (lf 131956697071716) (lf 106115691405487) (lf 106115691405487)) (lf 139103322218715)) (node (node (lf 84672462880915) (lf 70927023841401) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234853) (lf 14227767303) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 1153045214564942032)) (node (node (lf 828746454143238280) (lf 3260685) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103366442524836) (lf 116558433779736) (lf 103366442524836) (lf 103366442524836)) (lf 129207314784459) (lf 132506789404841)) (node (node (lf 53330676293657) (lf 3326271) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 128655343566906) (lf 1531963) (lf 1531963)) (lf 8855446076609772716176) (lf 9298240007367613317292))) (node (node (node (lf 630801) (lf 8658034793) (lf 630801) (lf 630801)) (node (lf 89464347826477860678565896) (lf 1187973) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9371810785588751548590) (lf 138555109113976) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9298167940976811344028)) (node (node (lf 99516339658901) (lf 70926621089889) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 16643981319) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 130307497435301)) (node (node (lf 837756402579759250) (lf 3162395) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292311) (lf 116559507521576) (lf 12819292311) (lf 12819292311)) (lf 14027432139) (lf 9150634525732254580904)) (node (node (lf 2617548835) (lf 3293511) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 139650862661696) (lf 33539064504365) (lf 33539064504365)) (lf 52232641372183) (lf 140203907735787))) (node (node (node (lf 253969) (lf 745531) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 15033171973) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744829) (lf 140202833862875)) (node (node (lf 84023517438318590189256710) (lf 141304224686305) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 12885426193) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 128108608413863)) (node (node (lf 10805813397) (lf 3375401) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023605) (lf 117659824472116) (lf 66524816023605) (lf 66524816023605)) (lf 6375989319) (lf 62129722712165)) (node (node (lf 88255274378863047984037892) (lf 3514795) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021045) (lf 126458065109076) (lf 139100906021045) (lf 139100906021045)) (lf 8120885273) (lf 9372026984762365821102)))) (node (node (node (node (lf 1089541) (lf 141303419347177) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 3375473) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356211759) (lf 136354072559706) (lf 35738356211759) (lf 35738356211759)) (lf 120960977551514)) (node (node (lf 663569) (lf 17249067247) (lf 663569) (lf 663569)) (node (lf 129205167055019) (lf 11274616839) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 53332689952801)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497320592) (lf 16643981329) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1044949476249747652) (lf 66527500738601)) (node (node (lf 10671579287) (lf 3408183) (lf 10671579287) (lf 10671579287)) (node (lf 101716973658265) (lf 131953610063926) (lf 101716973658265) (lf 101716973658265)) (lf 123709085573325) (lf 139104396091621))) (node (node (node (lf 1368199) (lf 2089209) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 3416479) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691372703) (lf 128658296356966) (lf 106115691372703) (lf 106115691372703)) (lf 121510733455517)) (node (node (lf 46731190509587) (lf 70927023808625) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 14630469639) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 1153045214564843680)) (node (node (lf 50029725442067) (lf 3211535) (lf 50029725442067) (lf 50029725442067)) (node (lf 846777897163456660) (lf 125354526933016) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314768067) (lf 132506789388489)) (node (node (lf 123705863954585) (lf 3440961) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399583387) (lf 139650460008506) (lf 103916399583387) (lf 103916399583387)) (lf 51132995510293) (lf 69826572574823))) (node (node (node (lf 630813) (lf 16712016057) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 12080685108) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 1826911)) (node (node (lf 6641530511650192507012) (lf 141304359002361) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 17046683655) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 127558718357668)) (node (node (lf 1286173) (lf 3440925) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 125355600674856) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 7449976939)) (node (node (lf 11476967587) (lf 3244369) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977629) (lf 123158724870216) (lf 35738221977629) (lf 35738221977629)) (lf 14967038103) (lf 132507192058063))) (node (node (node (lf 647215) (lf 8389369917) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 15435874309) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 123710025162911)) (node (node (lf 100615985504407) (lf 141303956250817) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 14227767313) (lf 62126769446957) (lf 62126769446957)) (lf 8486466154191170060422) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 3522857) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023593) (lf 126455917625396) (lf 66524816023593) (lf 66524816023593)) (lf 14027448519) (lf 62129722662989)) (node (node (lf 125905424130211) (lf 3457381) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557138589) (lf 138552693194836) (lf 106115557138589) (lf 106115557138589)) (lf 8120868937) (lf 70926084202605))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 111225898279995991999184944) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 3457383) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971869) (lf 126458199326806) (lf 139100905971869) (lf 139100905971869)) (lf 8120967193)) (node (node (lf 1302663) (lf 141304224522429) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 16643981317) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 122610245099679)) (node (node (lf 118209782145171) (lf 9482770506747171569856) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 14630920282) (lf 106114751783085) (lf 106114751783085)) (lf 5436416069) (lf 57731273498665)) (node (node (lf 2214846487) (lf 3211569) (lf 2214846487) (lf 2214846487)) (node (lf 101717107974297) (lf 139650057355316) (lf 101717107974297) (lf 101717107974297)) (lf 16040714443) (lf 110016824881924623630434348))) (node (node (node (lf 1122437) (lf 132507057660081) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 3252619) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 128657893703776) (lf 34638576148527) (lf 34638576148527)) (lf 68725987057749)) (node (node (lf 1204243) (lf 141304358756543) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 12214919222) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 141302345490641)) (node (node (lf 88520954912905) (lf 3383707) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387141674337476628) (lf 17046839422) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1044949476249731208) (lf 66527500509225)) (node (node (lf 14966841503) (lf 3359035) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 109963645616186) (lf 136902151184537) (lf 136902151184537)) (lf 123709085556937) (lf 139104127590605))) (node (node (node (lf 79791760605864921497911300) (lf 2089175) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 3441023) (lf 1384489) (lf 1384489)) (node (lf 105015911309471) (lf 131957099724906) (lf 105015911309471) (lf 105015911309471)) (lf 123709890928797)) (node (node (lf 83418980732527781374738436) (lf 70927023611969) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 15301927012) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 1603340847951945764)) (node (node (lf 102814874558611) (lf 3391763) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396146674501730326) (lf 138548666662936) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1679437) (lf 136905372803273)) (node (node (lf 123708011454617) (lf 3457347) (lf 123708011454617) (lf 123708011454617)) (node (lf 103366643761306) (lf 123158187999296) (lf 103366643761306) (lf 103366643761306)) (lf 14765695124) (lf 69826438324327))) (node (node (node (lf 1679505) (lf 1024091) (lf 1679505) (lf 1679505)) (node (lf 128104447402121) (lf 13422862408) (lf 128104447402121) (lf 128104447402121)) (lf 96718788228421268288241712) (lf 69825498701855)) (node (node (lf 30238247673875) (lf 141304358969537) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 11275477032) (lf 11745452199) (lf 11745452199)) (lf 98530627489893313900199942) (lf 1612349146718330918)) (node (node (lf 4093878293) (lf 3227941) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558553) (lf 138549740404776) (lf 35737953558553) (lf 35737953558553)) (lf 15906611405) (lf 131407411765419)) (node (node (lf 55528088969251) (lf 3490135) (lf 55528088969251) (lf 55528088969251)) (node (lf 95509714830349899919622172) (lf 136352864600136) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8120885333) (lf 131407411994831)))) (node (node (node (node (lf 1204359) (lf 141303419363565) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 3178861) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401632412) (lf 138552827412566) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122610379350171)) (node (node (lf 1695903) (lf 140754468700348) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 17046683653) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695665) (lf 140202699579551)) (node (node (lf 7896026205551489900678) (lf 3162371) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607919) (lf 15302008932) (lf 132504104607919) (lf 132504104607919)) (lf 110514274869385) (lf 66527500755017)) (node (node (lf 4228112407) (lf 3375413) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184567) (lf 116560447045686) (lf 136902151184567) (lf 136902151184567)) (lf 8781650092566125297862) (lf 132507057873101))) (node (node (node (lf 1105927) (lf 141303419117745) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 3449251) (lf 127004935774371) (lf 127004935774371)) (node (lf 96114251527134608856825886) (lf 139653010145376) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 105181121531399715726917660)) (node (node (lf 10134659219) (lf 140203773386943) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 12886007872) (lf 4094042157) (lf 4094042157)) (lf 55530236715075) (lf 123709890896033)) (node (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447589) (lf 102264782405656) (lf 103916265447589) (lf 103916265447589)) (lf 129206509478091) (lf 128108608659625)) (node (node (lf 53330676293663) (lf 3309885) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405433594008) (lf 123157785346106) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8265082710607389065360) (lf 8855504637150434525356))) (node (node (node (lf 7379454313395251101828) (lf 1761463) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582308) (lf 1106053) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551833775) (lf 136355548954736) (lf 140200551833775) (lf 140200551833775)) (lf 139103053717661)) (node (node (lf 99516339626131) (lf 70926889525345) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 15704580202) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 120407194820755) (lf 3227927) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639143) (lf 102265856147496) (lf 12416639143) (lf 12416639143)) (lf 6241755205) (lf 9150666052579048063176)) (node (node (lf 8265006124671624741008) (lf 3342661) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222026797) (lf 131954281152576) (lf 35738222026797) (lf 35738222026797)) (lf 1761367) (lf 110621361578709332567638062))) (node (node (node (lf 1679517) (lf 1040443) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 14362386518) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421881) (lf 105784551419033653416149022)) (node (node (lf 47832446984211) (lf 141304224751857) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 12215001142) (lf 16040452263) (lf 16040452263)) (lf 118211393167559) (lf 16040927463)) (node (node (lf 10537361557) (lf 3227943) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136281) (lf 105565196386356) (lf 66524279136281) (lf 66524279136281)) (lf 6376005711) (lf 129758144315562)) (node (node (lf 55528894308389) (lf 3162463) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472891) (lf 119860995244116) (lf 139101174472891) (lf 139101174472891)) (lf 6510272537) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597587) (lf 132507192074449) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 3285391) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 126458467762266) (lf 35738356244535) (lf 35738356244535)) (lf 999920078253801626)) (node (node (lf 139273) (lf 2089087) (lf 139273) (lf 139273)) (node (lf 129205167038635) (lf 1187975) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 9371950412022486253726)) (node (node (lf 2214797335) (lf 3227907) (lf 2214797335) (lf 2214797335)) (node (lf 132504104607913) (lf 15704662122) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035269) (lf 62129454227529)) (node (node (lf 10805829783) (lf 3506485) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703145) (lf 125356540198966) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192777) (lf 130307900350637))) (node (node (node (lf 581639) (lf 9445818464107209818288) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 3219847) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115691405471) (lf 136354743648356) (lf 106115691405471) (lf 106115691405471)) (lf 123709890977949)) (node (node (lf 1220629) (lf 70927023841393) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 14228185172) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 1013431976714698912)) (node (node (lf 828750302635278472) (lf 3293453) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103366442524820) (lf 117657945423896) (lf 103366442524820) (lf 103366442524820)) (lf 120410416439491) (lf 136904835915977)) (node (node (lf 87046200935750735069642768) (lf 3350935) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11584834534455803985946) (lf 131953878499386) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1744981) (lf 1957999))) (node (node (node (lf 237573) (lf 1693423836756508728) (lf 237573) (lf 237573)) (node (lf 97318121824421) (lf 10201636888) (lf 97318121824421) (lf 97318121824421)) (node (lf 9371810785588751548574) (lf 139654620758136) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 9298167940976811278492)) (node (node (lf 117108525703317) (lf 70926621089857) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 16644104312) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 129757943210180)) (node (node (lf 981871590655615122) (lf 3195163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12282290327) (lf 117659019165736) (lf 12282290327) (lf 12282290327)) (lf 13758980293) (lf 9150666052579047833768)) (node (node (lf 2885984291) (lf 3342663) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504349) (lf 116561655005256) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446259734) (lf 132507192090831))) (node (node (node (lf 385041) (lf 13946306041454304903226) (lf 385041) (lf 385041)) (node (lf 128104984289417) (lf 15033475168) (lf 128104984289417) (lf 128104984289417)) (lf 106115691389105) (lf 123710025195679)) (node (node (lf 87421443301523) (lf 141304224686273) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622121) (lf 12886089792) (lf 35737416622121) (lf 35737416622121)) (lf 127008023109831) (lf 16040911015)) (node (node (lf 12684894365) (lf 3408169) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119913) (lf 119858847760436) (lf 66524279119913) (lf 66524279119913)) (lf 7449731143) (lf 68727060930667)) (node (node (lf 88255274414894044026257412) (lf 3375461) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100906021037) (lf 128657088397396) (lf 139100906021037) (lf 139100906021037)) (lf 6510256201) (lf 9372026984762097385646)))) (node (node (node (node (lf 73733) (lf 132507057856721) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 3408241) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738356211743) (lf 138553095848026) (lf 35738356211743) (lf 35738356211743)) (lf 122060489179290)) (node (node (lf 1187977) (lf 17249067231) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 11275395112) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 53332555735073)) (node (node (lf 84122774184073) (lf 3449251) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497287824) (lf 16644186232) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 936859236700815496) (lf 57731139051561)) (node (node (lf 12819095707) (lf 3424567) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280873) (lf 136351656640566) (lf 136901614280873) (lf 136901614280873)) (lf 132505178595533) (lf 132507057823949))) (node (node (node (lf 1630343) (lf 2040039) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 3441021) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117047) (lf 131956831289446) (lf 140200686117047) (lf 140200686117047)) (lf 139103053766861)) (node (node (lf 46732801122323) (lf 70927023808609) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 14630838362) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 1153045214430625952)) (node (node (lf 10404368998033204142098) (lf 3244303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1499191) (lf 126454038577176) (lf 1499191) (lf 1499191)) (lf 981897982156300482) (lf 132506789388457)) (node (node (lf 123708011454623) (lf 3473729) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911211163) (lf 109964048269376) (lf 105015911211163) (lf 105015911211163)) (lf 1531274456545656852) (lf 62129856897103))) (node (node (node (lf 630829) (lf 141303956185273) (lf 630829) (lf 630829)) (node (lf 97318121824393) (lf 12214902838) (lf 97318121824393) (lf 97318121824393)) (lf 1581121) (lf 53332690034775)) (node (node (lf 7822122132367603810436) (lf 141304359002353) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 17046757502) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 129757741613220)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813353) (lf 126455112319016) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 13355938164705535279146)) (node (node (lf 11476983971) (lf 3342673) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311925) (lf 125357748158536) (lf 68723839311925) (lf 68723839311925)) (lf 14430036119) (lf 132507192058031))) (node (node (node (lf 9961593105864873607174) (lf 70926889492573) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 15436128358) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744817) (lf 140202833862863)) (node (node (lf 118208171548823) (lf 141303956119745) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 14228267092) (lf 62126769446953) (lf 62126769446953)) (lf 8486466157489772093574) (lf 1908841)) (node (node (lf 14832607389) (lf 3162411) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023577) (lf 128654940913716) (lf 66524816023577) (lf 66524816023577)) (lf 14966989007) (lf 62129722662957)) (node (node (lf 99517413499043) (lf 3539301) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472885) (lf 139652204838996) (lf 139101174472885) (lf 139101174472885)) (lf 5704851481) (lf 62129856946225))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1264ec22106852456652829d052e2c2c5618a77193a2454617886310da30b460981510296024c64c80730ed218fc2c68614922b3274652829d052e2c2c5618a77122a30b44338c1302a2052c53a8cbf00e61854648c5670ed124566528c9d122a0a7414f8b0b158629dc6668893111e21143b98c990f261e3445988e311ba30940a3816f0286308c6148bc71856318c00d809310922e541b48c81145624744fc86c5095a12ac2e584e919222fc2666cc9d122a2c2c53b817319323334669c89d111933365858a7702e632643b44c9d96162454666861f182621b46178867185a327453b8cd31932193c66bc83d19ab211c62d4cd38ed22b0c5858915199a187c609886d185e32fc22683c2993b32741e14ccd922a329414e8297199a304c4368c2f115a0f0a666cb0b158629dc30e8a75185e218c6168ccd0c8201ca48acca5053a2c2c56183bd19a630bc48a8c2d10ce304c30f8a758d161a24049491599a630bc6528297161629dc1fc83ef07ea332c0398bc7122a2de249ec91d13220c9a48ac93d18522114612883d122924f63ea8768922b30ac1ba83cb11ae1c2442b8a291456249c48e8a0113220c9419389150f6e1da248acb0b15862c245608a750dce1b940ea884710921da46018b95197e227427284e3044a060c445807f0c9a24f45f88915017e244c0034cb1800e07c46584cd3994a0ef414b8b0b14ee218c4368c2d18260fe40398ccd8c7e1872662c63f00e5329665283c715862c2c6628c2f199a32fc3b8876b194a29dc6658c2d10ce304c29d8093199f112c1e44ccd998a30bc652844d0791332e1fc8c98998f2c2c53b853d0a66304c4338c2d07f20fdc0394cc5994a2c2c53b8863185a33141e38cc190c630b41fc8cc0998b1dbc64c83f9078d32965858ac314ee33140b88ca502a232ec65f8c2f10c633046168c990edd32ee3b587710596156c0394ca5998a05c45858a77182632944338cba998b2c2c53b8cc702a6051c60983c110ce33146168c990ed5331e5858ac314ee331c0a8814b078233143b58771193214ec616809310c6332a663cccf185629dc5618c1310da219c6178c2d199a006c1e08415198a112421c876b172a2f1c3b9878d0f260da46148c2311ae1c5463f8a291456249c48e899b13f20d0c66386c6999b334c1e08cc5199a1dc2669cc1310da30bc22683c0999f29dc5618b0b0782067c662876b0ee2156c666801b199e052c29d807301260b24668c2ed03c1333e609815710da219c0b98c2f185a23744474ccd96162b0c29e85391826024c4368ccb889630ba662c19f16162b0c53b82f101261fac2c38c2f0ede218c4368c2d1826052c64c4ca59826219c616886d185e1dbc5858ac314ee0f2c0b883ef07ee0fd45e3807316f214cc2978cc5029a006c3b587b70faa1f946148c25194a332646b83750e12215c5148a2b124e247450089910dce0c94663c21703c60782662cc1310da30bc5858ac30126330e3f6876a99832c2c53b886310da30b460983f70a6a01ca65fc7ed0fd6024a65ec93d19730184498c915126132be1de817107762c2c53b815102a632e46578c2f10d6218c6138cbb993230b265cc3cb0e2a2c2c5618a771972006c65a8c2710ca21ac3ba8c2d185e0fbc1fb83f5178e01cc5bc88d70c7e14c41ba861518fe1a245158a2d0126247448f899113f2288419286c503de12b45ad85690b22201440587b70f720bd4612823305e532e65858ac303c232e4613876b0ede161c17780929973085c1e5871510ca30b41f783f5178e2de446b837518fe28a45158927123a28044c8832503de2d6c1178c25196f1ee4373490f921e001a65ac53d0edd32be0a883bd02e21b043fd8b0b158629dc16580730ace156c30a8689012632bc3d687ed0ee132be0b88b0b14ee0b2c039855b0aca159c2a38153077a0f2c38a8ac316122b0453a83ef07ea2f1c5bc88d706ea215c515891d132232bc1928327003607ac0f880b7093e172c5f880bf018a32ce0038cb180c2243c51a892e995f1c543b989f90d8e078453b8b0b02963264613886b185e05445618c9b0c2a0fd43448b79012607bc1158b5a995b0d0c655ca29195329144cd4ca78e2a1b1a651cca31275329641e8c2a9943136c2554c9b90d630bc64d888f1942227c30a4ca3946a2762650cb0b15860544049844b029629dc2ad8073193f0afc1e04c9b96162b0c53b8c9b0a76161429b852d184e1864432886b10e630b46178baf02a6052c00d807305260fdc1e08c9d9142223a64dcb0b14ee187430a86890b1a30bc437886b10c62ebc6138c2d0296326444983bd0ed932663cd879900e5325e29d8c958d121852649c3e90785324625b8bdc991f13a4646c5370955322e03f8913146e24f2644c93d00fd321e48f8a3e990b129c3b44c83872204da640c70910ad31fe38a885698fb07ec19c4c7b899a31e606c85c898d331a46334c7186ea2e2a634cc6918e2082463bcb8b18eb0df45a64c7397ea1c245fc4c7198d20db41b4820916a131be62d85c3099a31b66368c030c062f62636c5ed0be22f72635cb8d0be22e42634c35b066a319e6328b8b06ea2daa632c36306d22dba631cc63186e31043808c4e98c7318c61887091869318e3818715187d318660285ed1845316e62d8c5f98ba2fb42f68bf098bb17e42f38c0298b72fec60685e31855) (ReplayFast.packedGroup 6 0xf342344dfd842e1b9a6fdc375079a0c92497c92f00c137e621c8498922312dc362490f9222243a6fbc43f09351036253855709ad102e206806d0815351647b8df51a661e8c6a24df5911e22343278d829b0f16ac6c34235871608d41414d33880634ca6f9c5610aba1b5a6f6cded1be319243d3888a9bdb351c6f64def838a192c35c4ded911622343258d329bd733d429f4de98ace01cc32587b29bcf158c2684de58ac6135a6edcdd70f4e1ea46ed4de39636230c5934de18dfe00ac0168a670e3e377e36e8a7a9bbb375c3d287a31bb733140398dd98806223a6ebc88b111a10046624dd5832e068c24c4cc58c8233126e9c7e10b4620e26e8c3a31b9f071c09b4dcd87fe0cda69ec1c71a79366e06c8132933326646cd88569adf05e42b38d6e9b970c5c24a4dc99076371e17288309b8b08ac1404dc3899a17326e0c217068536fe16380729b7b223c446833702fa32626ddc3c1050a0a0c0ee82e7048936e62d687d3106136de52289f693c729144f14db5858e0ce26d9c2ff04a936c668189f69b5f250450b89b29b5b19344494dab84121cfc36c4da98f4a10144464da789be1b926d2c5ad1a31368e31d88929b43170419d4d9f872e35726cec3971a79366e4928a3293df28d44f749f387d20cd24a2c9f3123701fc48d89449b33054c30f4d9787ea224a6cac1530791364e1f7888e9b231e7c039497d924a25f24bcca2f12f1363e332889a9b1b0ffc19a4d8b804a008c3644d89899a1b5a6c3c79f1075361621983c29b071e8c6b74c87990e264a6c0c7bd0dc935fe26f86e89afb35c44bb4d7b804600841944d7985da024a6bbc4db0dc935d66b989ba935726ac1f34d73947a26426b8ca3d13f135be3d280729adb32a44ba495393ea254a6b5c7c70dd935a63218d678992170a6b2c99b148a26e248fc91f1459255651a89549ac728b451789bc9ac3069c22d4957946e255a6afc3ff111d357618b849a9ab70fd41e14d5986661b7a6abc7e10b4a20da6aaca311aa7331c373497b899e01ca490c92112f535463ed88329a9f1a0c29d861e9a9b0fbc1e14d4b8ce218626a4c4c30b85351e3d480729a8b19344454a3b947a28ea6a1cca9131d350621c8c92923b27e4373891d140534fe2d686bc94eb29d44bd4d3d862e127269dc397066934e629e861e9a6f18c430c4d35924a2662699c40100e534c65158d2f947a264419449e1947a2782696c9fd132934ae3dc87889a531334693c6450b8534965148a43948a290a691c4c1003534866818a289a3f202468eca2d145e288226ec4dd0dc929d65128a30934f192c2b38a7492df289c4b74927924e269a68dc8e31115346626685269a2f1e4c4464d15927e274e51389d29a2723d44454d1191da19ec35e4ce799ce2642687c3ff093934361ff888c9a170f641924d09916a215a683c35f04420ca43748d05931e340e5228a009a03158c0394cff896e1b2267ec3fb00e533d62ac8cf499f71b7436c85650f4201ca675c58b19d533e614f877099db1f4c3b84ceb85e2024a664c14b02a60544664801b05260a64039852d012533260a581510a6214dc039828f012532be29e829f0035326e2ad8a75857e01ca0e8c1d1184e21c44328c13185a33ac6578c9b03a2309c53a8ceb10e218646094caf94ea33ac0e88c2710e2304c30c81d1184e219461683f9161629dc1fb807307de2f1c53a8ced19d621ac617887118262b0c1dd8153116220f442288df0c2a30ac6128c290a621ee4664801a94eb07446138871182629d40a5886b185e2c2c6758865185a29dc67c83f507ee01cc67d83ef11162f1c41e88450f461e9c6158c251852308c3dc8cc9042632ba67dc1d1184e21ac44f8c2e99f307446138871182629d46758865185a326e64d889294eb07446138865185a21ac6178a77161621c46098ceb158629d4225889f0786222c1fc83f700e633ce2ad861c99db0744613886b185e22a46764cf1849e2804522897499db33ac0e88c2710d630bc4388c1316162b0c6788cf319d933c667581d1184e21c46098cf119e7161c30a4cc983a2309c4328c2d07960fd41de8cc916f133c667581d1184e21ac6178865185a21c46098b0b14ee33cc67883f900e6227467bc61519eb156c4454cf183a2309c4388c1316162b0c1e083c305d633c2679c1d1184e2194616887118262c2c56183f707820f0c1478cf182a2024a677c28f078933b6226844b012533ae0e88c2710ca30b44388c130c7621ac66b8c2e99d327e4673ca3d1455339607880ef1981338e1a18ce18dce336e4d08cc7944a281a660c223044a322e6458006994b0efc30f41d1998230bc0e8884717e23384601491583c61b7a0e8ccdb185a24546528297161629dc0e885590c9e01ca0e8ccdb185a33046178ca5122a1d9414e829f052e2c2c5618a771126222c66383bd07720fbc1fc801b00e614bc2ab80930b96227c05780cd03a206a2660ccdb185a2454652829d053e0a5c5858ac314ee21b46608c130a7a14ec29a801b012601cc0a9864119bd33862db85cf107a316a66dc915194a0a7414f829716162b0c53b886310ce30bc609853d0a7614d400d809300e6336c0a9844d02fe0f0a66fc3c319bb069c30c4cdb922a329414e829f16162b0c53b886310ce30bc609853d14ea006c66cc1530c31333651886c513fb24844fe4cbf81d6)) (q (ReplayFast.packedGroup 6 0x71c24b8f2502713cb65fc8f2b9202316a691c1fd1a453ca64248bff1086213c62d88f91e4f218c5fe4e778b22147a500ce7714013c961f483ed01c53c8e29c84aa9e4324042d688389e3f22cc45e88b517f22ff418b83ef09293c763d6883a9e3708244f94f198a5e14e4039801b07da3c5e0a383c29e2b132c36b4f1387920f040b88cba9e230d6c1b18b7307d2124a6c8c77310151eb63d08d908f571eac03887ac930b139c4c289d1946a2742787c7bd0dcd3c3638c8e3a9e1701bc03687ae9e1318ec44784578c321854165817119ea01ca22ac457011a1152783c8bd10ad3b4e76986ea9e0b13e42be858b10693c0e17582a29e03193c32680729dff192432580729dfb01bc03884089df71c0c42b8d210dd13be619c833502f6037a77bc3651deb105c1a14ef383fa1b626bcc03d1af13bc618687e310713bbe014802d0b913bb616184089dcb07bc7728e4a9dd72b5c0494ee9907a211c6064ee79afa094249dca3512753b9669683249dc7129c2a04db18dca36c43624ee1805205ec6c14edf805200b42e54edd9d8e2c7c748cebb00ce3b747488b0a9dbb3b1c58f8edb8bda3aea76ccec71d76173c0338ed78c6a3a5a76ac137027202bc0884ed399b60d0a763c0671d8e18ec57f8ebb0c6a3b462f18b0a9d9f1d1c73c4ecd8ee63b2e17f880a9d17029404f84db09be3a2a764c7010d893b1e5918e9d90c63a724fdca2f13f53aee5818e4f1d762c0a762c86316453b0e3e38e50934b270c4d24ec1802e02cc7174ebf841209ea75ec3a309253aee75d8b231ce3211c7384ebb80ce18d431d8b0b1d7317e457f4eb382123a9605983c29c6f1ee458b406792460294050806300ce2c1c71b86530cb23a947594e79814a027c54b80850a4a149c25f85009c6f38dc58f8e790c8a2c2c58385ed1606211c7594e49814a028c3db87c7106e1e3458b4e379c923a72712c0a3014210547128e370935389605180a11c4939ce3a685249cd71bfc3878e729c8b39ac7228aee9d6f1d0468c4eb58c062c2a759c86d164d3ac65128a229d5f17ac57d4ead90b22232755c83f0fed3aa642287f28a13142412a4ea78e5a3622752c8e10d793a8e39e8d889d43180c57d4e9f8eea1b1a74ec83d164d343e05180a10736343a74dc34519ca0d0a49fc93f00fd3a6639486d69cf7228473d4e95802e054c7174e8b8a3e2bea73dc83d163e39ec4748e879d0e2c2a73dce8b113a211c1e083c31d2a39ec58b88651646238474bc63b18b539ee4238e8b078622741e08e950c222c0c3b48b1f1d2e23b473d4e9791062c7c748890c9d2b0214041808100ce01940318b0702ae005400b82a30a7e1da4441886716453a4e07283449d17221c5918e8b11ca2c7c4238b0310ce2c1c748c6311d1f179c57f4e8d8ef61b12745c83d16163a1c58f4e898c0e2b8a743c8471d0b17b45814e8383c61b1a740c7730db139f657180d9073204e273cce79164539ce68c8afa9cd3183471fc8a90ed13466052809f1a31248e7398b031cd2248c5918e7d1c7d39fe11083469cfb219c58386751cf717b45854e7990ce2c1a491ce7312460214040863b0c8a1a4273bca45143939d63fb87689ce7211c734ce69164639c64318b269cdf029404f86ff0e3a149c2668b0e9cdb10541e584929cd7028404f835b06c60dbc5758ae301b204e2734c923010a020431d86450d25399e2e0851e9ccb1ee43724e638ee6223271cc4db1c71397605b8e5c9cc3034c19d4e5f875a03641d94e5d895a1722725c1ef0d8d36de6db899a9247019c03189231c9619ec34286529cb707bc3644e4b9c96248c5858aff0bf2393a72cc72b0fed395e3b986c49a2b345403f4e5581860ca2729c6ff0e9a2b9c728c2210dcd393e4208b1e933f28bc4cf4e4d948e28165178a0499ff07bc1928d2d19fd392e59389230ce239264368b069c8f04041c681369c8b028404f835b06f22b8c721c101026d38f64248aee92472bfc5818e3d15fe027c49180a11c8604dc57185e91605390e4918b0315fe0294050809f010a2a5c0318a551c8617a4571813101c6005c723883f0a0214947224e4795fe2c0c052809f010a2a5c0338a551c8e135c2f28afb0e6e140428f4e478e8239162f28afa9c870e842f48ae29c83136c28f4e3f907a2c7a4d1c5e31605248e57f8b031c7a2bfc32e8e3f01022a5c4918843021d248e050809f00c6295449180f9072a038c09c492381ca2bfc58180a50142027c0408a9700ce29545778111002e02bc09c835b07522b9c72089a31246279c2eb85e509b62bec292874109ae147a720c3470442382271fc0a1013e020454b8e3f1c822c7c421810f074204e2720c5e7160538fe5818081152e02bc08888431c7b179c58f4e3b85fe201a71cc7b70dc938de1c78aee9c6b0f2c4494e3399d21b1a718c635111d38be2a0861e9c5b237c4464e2b91be222a4e0c0a3013e1bfc38e828515cd249649289c09c53028c05080830102126c421883d08b9389e46d85971015389620a842b09320fbc5794e238f8e1b9a710c3830939387e31085ca9c3b036419d4e1b90922c9a70cc0eb1c2f105c1a24e1591ea2252709c6211125384625685ca9c1f1dcc4494e0d84421ba2705c8b3111d382641f8b129c0f1dd438a86c4922728dc4894cbd997a01fa702c84b1605380e15982ad08d938064228b269bff) (ReplayFast.packedGroup 6 0x3e264c88bfb130e3e1e3018bd6927724ec03f4f8593222fec4c38bd717fe211c7b949cd892a0e8c4e64f83857e0a8a448c89117f93e062b186de9eff1f543c78f7d8a6a1da27bdcbf912023daa7bcc2dd05b60d0a7bbc3a31eeb182459a43e581820f941934f719ee2024a7b7c99117f6261c5eb8f6f17fa23e47b549cb8f7a272a7b8cf7107853dce2f88bec9edf3dbc7a2493780c227c449b4f71829a006a7b7c99117f6261c5eb88ed1ed7180c5f846238c462fba7a9c3a510c13a064198561107126465358aff074a3a044c88f4f97fa20f47a24e8190822fb44c38bd711fe269e2f58bf093230fbc446888f092a125c162856702f201ca4c3c991074a0e8c5fd8b350bea2fb44e58bed13220e945fd83a3166a261c7b78bff134e2fe418b874b1d013d361f78f4f11193a0657f8a6b1ea627342d6883b1e9e3c9a4d3cf4d048e3ca45c7850313220d6c1d28bfb07462cd41cb8b73130e3dbc5ff8aff1e0e22f45158a31147a28944fc8a23140e3d4c4d38bf30e8a3a0424c8f6b13993a0617a82691d013dae57f8a6b038a37b479349a79b023c3c7b582250d8a12844d34f4f87de360c0e284989e9b26441d28bfb07462cd47b78bff13961edc3de8bf9062e1d2c7908f4e9227244c00349cd9e9a12624d3c45f15fa29a457f8a6b1ed61b1c36281f1139a23544648bf117fa0fbc446888f134e0f024e6c807100a0c042a4898b097627c44e64f6f908e3d462fa8bec930f26441d28bfb07462cd42fa8991074a0e8c59a8bed108e3d445fd4931860201844988986930b3c3c11289851b010b4e16982d10685261636386c5100e20140f884a10602164c4c24f6d89961b72799c3cb078132be1e580b7064d26464c88f33166a32bc2fa8bfa939328dc4e44caf995e3d92799ccaf1322173c7b28f6c9e4b01247928f329edb01245358c5b1e4a3cda7b5c7730ef62ff47b4c3ef11193d9e0e38c5a9ecb1d34430489187de3bfc4484f25838e04e47928496995f26442e78caf1e8e3cda740ce81100d3d8e058816f01c53d860ee82129ebf01240974f5d87de240a7a3c83d1e8323cc7ac4f2d8b22136c2924f2b83be0f02788c049026d32be4c885cf1e522adc6578f471e521d1455b8aff14d63d045fe8f2b07da0fac03984cb0dae1e544328bf6995f26442e78f29156e3d1c7888bff195e2fd441f89910b9e3cb45fd8ab71e5226442e78f4114d61fec4818f2f0092071c09c84931e4b02bc7924f4187de3cae2498ea5032e044278fc2bb07813c464c885cf11ce3c7a657c9910b9e32bc5fc88fd1e5532be5f988b313221ef47ad8bfb195e23e45fe877b1e5e3ca45c78049038e3d047888c7e9eb723cc7934f4789163a947a381109e3f23b462d4caf8b9e316a4c8cbed1322272e4258bf493232fb47948b8f195e272c78d884116e62fec1b18991108e2ffc78f8857146228945118f53092a0bd418b8bf90f7a201c3b98863111a2ff2731c2230dcd26463a2884117f63ca45c78f1b16e60d8c4598857145628f44c88e63166a211c7a8cf511eb33c9c5ff4f438b4e1ada6d7c7bf0f8201fc6d7842e9cc7012409a8137016e124419481e30509272e5f689cb1e8621045fd884717fe398c7abcbf9062e3d5624a8f5387de3c9a731cf1f166a3ca45c7836f0f7a3c1c5188a251446218c5fe83ef092a0bd473188069e9b3cec1e14f43939632bc5f68f3f17f63d0c4238bff1e9a2cd45fc89011e9d328e651807e9e9b22cc7948b8f166a0dbc42b8a31144a281c5118a2b147a27e45f987bd1e1e085c7a682f5100e1dec5fe8f5191f23d3e3038bf09e9b2fcc57f827d03c61b1c3bd8bfd07de23e46dd4f4397f622cc7948b8f166a0dbc42b8a31144a281c3a58bf9108e2ffc3de8d8109b63d0a7a5c29f07813d0e5ff874b17f22fec4598b351e522e3c1b78857146228945118bf3156e2bfc535886317fa0fbc47c8dbb07860bd41858277100e20243b987750b222fdc28f840d0bc206843b4858d012536ee1e18f3b0925272e5f98caf17da012409b81bb13963d0c5fe8bed10c6211c5ff49cb809204dc79486e1156e124424689cb0e9636ea4e5ca6b009204d409b8175091a21045fd8491116606ec7998f29171e117c55b8afd14d22bfc5fc884717fe240c4e58c7f06c62dcc64980cb0782055c4f981dd0576331400d8073112613ac25e85610a3d272e3de8503048e28ac5188f41147a28943be877f13f2288c5038f0f1b02085c11284db04f6078c36484ad094212ec28f89cb0b22289c404898906013d261e581e306493d1e0ce83c29e87012455b8aff14d60fbc24a849706160c440e0809300e613bc2cd851f097a37942b28890995f3d0c5f68f47195d3ace0cb848d1d6532be5ff8f2707de3ca4752886d17de2adc0848687033a32bc1e24f4797da03ec7a18bff0bba3d145fe83ef078232be55b8aff14d621ac4368bf717de0a5c6628caf0c293d164318bfe9e87211c5f64f41945628c451e8a2513f2288c50386c7100e1b9c0f182f5042e09ea79fc84117d939de26d8e769e7b16b40e28f1c9e7706540b681ca9e7306fc0a881a89e6701246e74f2990862fec4278bed1e663ca4421884f1e6f2fec5f68c5b0bea2cd479ac0491ba13ca64218bfb109e2fb47988f291e6717c45eb4f3197da3cbe2fa8b349e533ca41c58843109e29ac07c804918b6))) (q (q (ReplayFast.packedGroup 6 0x32045158a31147a28944fc8a23140e2614435877310da3e245fb8bef052e3e3e29d876e9f1b2adc57f8545086a10dc049843917fe11ec4f982051f113e2e2cd851e9f132bfc535886b10da2fdc5f7853b198a1a0c30a4f8791fa3e163a488609ef70fbc6b7849c9e83151421c8bff1e822fc447f8f369ee30fbc7184f419e8221045f683a50bd63d945eb4f418a8a10e47a04f6d8bd62f5a7adc1c70d7d36f61f78f1b1b7a223444789f31e16159c102807281cf06440738cc09e6f218c79b4f538f1a22327a8c53b0ed13d360e0849c9be72fec34c8df31f0d3d1e419858110753cf62a2843917fe239c79bcbfd07de3cda741ce8313e53cde4368e3117dd3ca657f8a6b1442201c43582f517ee12740bc8c989e3b151421c8bff156e2bfc21a84371d4a024a759c53b0fce1da2752caff14d621ac431886d17ee2ff45f787930a761dbc4498297198937ce5f88bfb0e96168c62d860709de2cd4664c0490a49273629d858e91cf151421c8f4491230d8465f45458a8a2f5c4488bf5107e212c7b98bfa9123224437f8aff14d61c2c387870517f22fec5f98317074a23f424a83ed07d601cc3d68df3107515162a283ef17fa3d1442289cc8a8b273441f8ea515fe224437f89cd0a8a20fc5fd8ab714d6125424b831706160c445fc871517e6239c0e281bf00e6024c26585a709e21472473c9cd101f20fc7974545939a151444886ff15fe29ac47383ef07da0fac0398f1d19922fcc2658f291d66203c36b4f2991ce0fbc5fe88ed1e893ace66a890299932fec38a8bf912023cba473cf1d11ce240479789cc91cf273478e8bfb11222fe438a8bf30a8a1bfc55b8aff14d6239c47c8ea51d660c2c1888cc91e520f047a381fd1f053ca66648f471e793a9679489cd156e0e8c4258f371d4a04327a3c7970ec61e543f38f5107893ace78e8f29139a2adc24981c71d66212c79b48e79e3a2fec4488bf90e2a2fcc4e686ff156e2bfc53588e712063324441884b18dd3cf66648f4d0db93c960a586189e3b20fc4e64f19809204e24e6c8910dfe2bfc5358bf51e4a27341f683eb00e63c645fd8c730e060c5c2d48f1d17e53c661d286ff10c127367928bf511221bfc57f8a6b1e322fec6398703062e2fcc24c8f3d13993c661d28495062e3c62792c8911e8e2fec63988eb11ee3d626ddc2070509332636b86d91b76132c10380728a8b224437f8aff14d615146648bd71e4a2fd441f8bfb0e421c6c5fc8bf3062e20cc3d683ed09320714797c84b18b53c9644886ff15fe29ac385870f0e0a2fe45fd8bf3062e20cc1d287ad07da1252664c54514d633247ad831709063d4c41f8bfb10962fb462d8f251e5d3d6e66483ef17fa0fac57f8a6b07da01cc2a288910dfe3a047ce8f538a8a3c62664c54511221bfc55b8aff14d6332418b830b06222fe478c83c3078220fc5fd871517e63e2c151822f03fa1bf436e84f109963d46049814300e53c6644886ff18e63d4c5fd4cc98a8a224424a83a507462fec59a8d2309321bfc5fa8c730e063c844198bf31f222fc22a2c8910a8a0c5c5fc8f1919922f5c3908f889e9b132c3d84cc99e9a2fec2a2831717f2224438a8bf31e3229ac55b86ff09160c441858aff07860f044258c5b11f23e341518cc903fa3db27a6c83f1e33151418b8bf91e9a2ffc4488c731eb62fea78bc7650c3936ee36b86d9098207f478b801a8a8b22447a38bfb0a8a2f5c3908f7a8a8b239c2a283ef1eb1264e51789928a8b3d1c5fd8f8f0a8a24045f888910dfe2adc57f8a6b1f260f041e184931f323e5c0b68233045e20d44c38f828a8b3d1c5fd854507462cd47c78d2390963d42664c0730f62051c36b8d230db115167a38bfb1e5222445fc871517e6124c7c78a6b156e1bfc57f83c3078205b46dd88f90d561ac435981c71d663c642a282bf0f62132c28e84f31e6d15161e083c31ede01cc26585690a3a160c66484ed0a893dbe10386d89e330f0414f829d052e3dc47b78f190b1d36ee44886ff07822bfc7c28dbb1f320124119822f050a081c1514f8f9e8e2fec4488c7312022fc47c9889117ea1c0c5f9849317e231cc37f8aff14d63e4441a85a91f1d3e4657f8a6b0f5a07047c84a0d947a28327c7c493106a3e841038f8f00e53e8614285190db5239e47588e69f173c4c14f831106163dc41e18f8b0dfa1e5412e80731f3f05b424b4f9d908a3d127cdcf8307813e6614180491b753e5e18b85a309263dbc11986fd0a260a0a7cac28f05e53e4e1d18f918c0e2cd27c7c1c11b753e367c5879500e60f0c1e08147053e1d9400d8f71098212aa7c5c3c10db20a7c12b86fd1ee313c42768f709f1320fc5fd4f859e9a1fec4488aff14d620fc5fd89030e2a2fcc3c9889307821da42ac829700e63dde0b983c29edf024c0ca83c29e9b1fec473c89111ce2fec4228c72932306841e1489195fe29ac4c88bfb1ede3e1444888bd116a22fc5fc8bfd17e20c5c7a64f758b561aea6b7c88d1ade223a4c3c78f0f2201ca448c99117f6261c5eb8f7711213d5e64c888c9eab0a5c1e048919f0a3dbc7ab8f8917e226445fd8f851ede3ca45c78aff14d63dd45b983631e0e28c45128a231f163d5417a8311100e1dcc43188909eab3e147b78f549f173e144c88bfb130e272e5eb89cb1ee53dd67c48bf113222fec7b7898717ae0fa424b81c71ee9) (ReplayFast.packedGroup 6 0x3e663628c3a9f2f1de43624f379e6e311c3bc8c349f272da46228e0d17453e462c687f71f1b023434a4f89805600a419c4f858116021c34a4f7b902a20743b44f6990d23d8e4318bbc8c0b18147b186030c122cea7b1cbdd0c0e2cca302cc2b168a18145f34f618992147a56fcd8115bd3d060d281109e7b1c643918c36809f027c0274f3b9e762d341b38b289e770dec1b28b2c9e6f1ddc3bd8c329e53035c2e34f1d98463c6e3038b3c958f2e5c5638b6a9e1f2ce40758b929b03360460185f516753c162e4817d0b852b0e491863915853b964338df390d22eb26f6c2b90ed536062f68607166d353651b85ed14cd342e25384c315a52afe00a8abe95bf30ac60685ef16892b6e5bc8b750bda2e0a56bc06f02a92b4e3b48aa30f692b3e36f8a9f83ba2a7a565c72310ad2b1e0f78d0a9587183431e8aa300e52afe0698abb86720cdc163820e956f14f429a860d09a6170a559c371155f07bc1924aab882e0d942334aa78a7a12aa551c769057e1dc254fc2bb04192a6e20b836504420d0c54bcd6508cd2a563838ee4951b23e46f64a738e02360200dca850035299e5378a9694b329ac54a4a4b94ca292a51eca5f147928e65468a38946f29dc51b4a35951228d2513ca91144d28965418a24942f299c50b49f594ba27d24f8ca5713e127a653f89e893cf29ec4f349d594b227524e3ca63138d271653989c494ab10cc6a6409394aa024a4e1ca55138526de52989b68073009c01c402f949a00ba4dac01d1369293e0158df2940f0b7c503404f804e013a025c02700950136013804c803f025c00f4047812e011a00fc031003d011e01880468127293c04940138026024a008c0110125003e007809280372b4c00d4a979576006a54acab70035292e557801a947b2a9c00d4a3995b6006a51bcac3003528d656b801a944f2b7c00d4a25959e006a50bcab3003527d6551801a93e32a6c00d49e99596006a4f3cac70035275654f801a938f2aac00d49c5957e006a4e1ca97003526de54a801a8113022400d4087810e006a01fc03f003500f601e801a807300e400d402f805e006a4daca4b0035022e045801a807700ec00d4061936e01824d4c9b7136926364db898c92e726dc4b9407f93e201fa003c9f1000d25fe4f889d4926b285c49a4919942e246248bca27122d259e5138966929f289c4a7492d944e24b24b5ca3713d1259651b8964929728dc4a5495d946a25fa4a4ca3512d5250651e8940815b28f40564947947a26a249cc9c31271250e4fa89e6894728942514877947221da251c9c7094525064e284a282d725740b540ad928e02b249cc949015901fe4a1807e926b250403f406192720182499c93300c1246649a8060800f24640034917922e001a6d7c56700e533fe3de8dae8e3f1c7c67f4ce580663392660c035198135be0508d6e9dc700fc7824ddd91ee3772637c85318dd3b561d48f649d4b1c047874e4b87523c426f7c7071c95166647c8dee81eb00cc07a430381360c0a0dbc099036d031e01080c68603026c18041f7804607da0f9c02303e507d601181f481e700cc0794229806a08a2113c035044d139e01b84e68977009425d4045813a166200fc01f0089011e00f80469be70aec7b04de791e63da26f2c39b13e5281e0518a069b7b0e5c78d4d0f91e6343a691c02d1bcd33ae0168de48a0300fc28044f9807e13e227ec03f09f913fe01f84fe89f700fc27d44d5805a1352027c039009d16d605285b48b5f02942d745b3814a16ca2d8c0a50b61037601480dc81c300a407040df8052037a071c02901c50c6e051831a8633028c18c431f81460c7a190c0a30641072605081c8839f02840e7404b8072012a026c0390099072e05081ca98e700fc675410980760422085c03b0215043e01d810e821b00ec0864243807a090a11ec03d0479044601d811089a300b4268431d81460c7210ac02b0429073605081cc848300f41204245807a091211fc03d047d135e01684d689a700b426944d9805a1362109c02b0425083e015820e842300ac108420d80560832522c0a11e7528be0148f62945b155c771440d805a1032503c2b9063927e63ca86d8933706d41b98468930b05fc32d854580e2104a073caff14d6151421c8bff01ce22cc4c2831713362ff41f7888f111a3dec6c183a50c962fec45f8bf0933722cc45a8bfb074a3e124c2c0e71166151421c8bff17f2230c79b8bf091cf23dc7bd40e78a8a3d040738ab715fe10d421b8093130a3cf447349858a8a3d040738ab715fe10d421b80931202239e6f98bf081cf3d045fd854508662e3c21c8bff156e2bfc21a8437012610544c28dbd06b60e8c2378b3511ce2ff444687731a462fe42b58afd14d22ad45fa8c731d4a1ef46408bf3145628c45168a29147a28945178a4513f2281c523899b0d8a3604787889b068a12840734dbd930a3d045fd854508662e3c21c8bff15fe10dc53588e717fa0fbc6de888f111a2dcc1b18f1d10962fb42f68ed49e3b1dcc5fc8bf518e61ef4640891f1e513b565f88bed0bea3b540e38b349dab2fb455b85f10bea2f5c59a80491da9288e29d8614930b26145f888f911ce2ff24c2cf410d323cbc2a284391e821a644818bfb08ea2fe42198b8f17fe2adc57f8435086e024c22f824715fa2ad45fa885118e63c743de85cf17e6180c7c68b7306c6)) (q (ReplayFast.packedGroup 6 0x1df481e51359a2e100c5465133837e1262898c84f171544be1bb837117a144b62f38bc0a257212c60551298c624252893c84b16e944961bd81b508d5448e10d86e6a243170c88fc4a7223b155c2694aab9556446e4378b86a0eb43842e54aab90d22aaa81ac35f20dd384642c86d8955721bc81a8c591c2230bc555907517fd2aae5b488f317aa23bc62982ff079a2aac5b488f317aa0dc41e68327016e40c47ed51198bd62faa555cd7313762aac8374e1190de30bc62b8e11216317e45ff4f819f0242c22cac5950aa22012858c6df0db2205439e8c8509a138464378c2f16d2315c1bb8c59206a384447b8bd5079a411461d879d223228ac6b990b0a233215c30186ff1b122faa858cb6918ae0ddc5ea83cd216142be617910d202d38464378c5716d20ddc629872310ae28ac6b98d7118b242bc61d81ef065202dc7088fdaa15f21bc5b4837718a61c8c42b8a2b185e40d485788830c062fac2668d730b9202dc88bc915065142be43790af185d445605b85caa22721345d15111899a405a877c0a901e9384631d8e1121dd443e0f790370651443631d9094a217181c61751098aae1872883c6d90dbe1d042684c87990e0c9a882c84b15713efe04e8fbea207085c75251018bc62f0a7ffc3cd1ffd43fe2be85b2a1fb160c2a050eba1d6185287dc78b0dad43e615e876aa1ef1b7c87aca9f0edd43ce394879d0db143c687085c6a1df0ddc822871d207a43b61e58e0ea1d7068430e50e9909e2bb2873c84f1719439657690e3909e437a870c16f0162037286fc5ed1601437621590db8e2208846568856a1b3213c5e150d78bf2307286ac7931125434e4278b00a1a317e45c750cf8bf22c72866c7930dbd432e5188cc70dd540d61da8f69206943263038b2aa18f2bac0078013002227d2862cb490bde41ca311c6270c45430e26685c8a18305e409c50bf909e300285ecbf50f7a2fe2858d045216230ea85dcbff0c42171a85cc6ff0db942de0728e7ea16b2fac42085eb182142ce38386c8a1630c9c05b8ff58c063fd42e450af8c0642545f549eb8c5a24644f550ad80222752855c011146942a64278ab8a14f0c5424d50a590862bb2851c5350b5d42864268b10a13f2134564509d899a1b6a84dc101026942664258ac8a12f17b456a5095899a170a849c84f1549424626385c2a0ef41dc617508f90822ae2819c63b1116223c8198456a11b12e465e508b97021ef45be5089911e22343d48cc4a10f21045ba50858bf22de281ad03510de30ba841c86f18b142060ef82a0a0fb25dc1275035a0fa40d283fc5fb169141f64379076a0f7007c12850799a2e1e4c3a0888b0db20b1c66250778bf2315c83ac5e320e72104608507197aa105c5d1506f90862e8a836c84f174541ae2db82daa0d3025c04d825485b7213c62d42d585aa0b6c12750678796223a832c7bd1795418e4208c0aa0c329ec3c9879d15061eec542505f986a1eec619505d979a1eec5e74a7f907e29fa82dc843154941666ba8326a0af0a543b5505587ae414e0628326a06b3f6c1da886f164e40d462c505183361262827c013001e00f2826c78b2091412e3cb86dea0931ca436c50478efa1654402504583de1c744ccc9990649410e204904182f6171a81fcd71207b07bc3665033880634cc67a85650c3a40cc2e5503b932640e61939037816e171a81acedf17fd115e447845711153f9e7ec863f0c823f9a784c58514593b7e31d888f11160b2c76f8f09206205ec0398cf50c3a40ce0588f9ca06318ec2e3502f909e2e52816c5f918ad40ae2fc8bee87ab0ddc1ea502989b629ca813cd2d065140963c380611429408e5888ac9197940860f78e5ca03f215c5158e5d9ae235cc3648e5d065140764258c16a037213c5c950199096311280bc60317d540564278ba0a0271b7436b82c90419404617f846687ab0f54807c1ed064937ae3c98deb1e02222a806cc470b2e2f8a6f5c7a9111a0b1c15e86df0ed61dbc26385871bd5402e5fe8c2d0bc6303a804cc2f200f3044802c5e317fd400e3c9888b111a1b5c2b1817f0ca53db67b68bf10bca2f727b6c5e31ed940063c986d9111622341638f009fff0bfc1b884669ffb0e9c4304ffb88560d127fcc73b0db13fde62b8c2f0bda30427fac4cd17d53fce26384aa9fe3213460b4fef985a31542f68c0e9fdb210c5c84feb882e2f527f4cfd90c9e19347f3cc991a662232583cb070026003c00889c49fcb0bfc54d4fe3975e3f865d48fdf8bc62eaa7eecb7316f2178c5ba4fdb90de21d46104fd99116223c2018c989faf210c5c74fd59846178c6024fd399ea12ac2b2856311153f4641f8c069f9f178c6004d538442354a7e6cfcd06fa0dd45a54fcd96a20ddc5b74fcb9f960db41bb8b6a9f972d2c1b18b4c95670f345594fc990de21b45d646619f921984609866918051986330866318013f266178c110cbe30827e3c2910ed93f162bf85890a493f0e20b83d308cd3f0614f8f129f7f16542c98cbc9f7b036c1fe83369f773eec5a6838116593eee1b7836d16513ee661d871d16d13ede0cd81ca9f6b1eb403984cf0dbd3ece17582ef03c13ec64c387689f5f02442c2877115460a827d6c86910ca2ed27d5c5890b0a12aa7d4c1a5021d3e9e2c485009f4b219c4328c189f47106c2158b8a9f333e647d0cc4d0ef230ea7cec1a102a9) (q (ReplayFast.packedGroup 6 0x3ac25181f113c60c9c4ca898f13fa32a443f8c5302d61b143828beb0182011c0208929236a15ac2f7811b185e254e2d6852482d7316443f835b108620fc4208c1105ae12b480283a517aa2e8c1d48b4901d60f7c42d885d0946278c193898f19520d1420b8bbd082a46746b989bb132607c41238b25151e1e0c0b580470be62faa023c35b108620fc4208c1105ae12b480282470a06011c060487f8ef6290208dc4a50a0103064218ba306b620fc4208c1105ae12b480283a517aa0ea45a480eb07be0c9c4c78ca9068a107c8ce8993147e265c4a9885d10b62c9456e8a8f0182046c0d581b50bd230bc5ff91c50ee61dec3c18c53197221fc2b58c88a38b0d6c421883f1082304416b84ad200a0e945ea83df10b629042b98c53227f16b435f49e3816e030c5ff85ef185e45ac4c4c867184115ce310888110ce234c6108631185d128e60880eb18b22f541ef8247188a12b41ad8b2515ba2a3c1928995131e265c6b9899313fa32a44f1895313761b2c3648347233a0d143b9877b0f0a1e0c38286e30446105420b841f18a62fac5de816b008e030465c892f191215ac43f80b9121e128c2b985d690ff30441ad811b036a17a46178bff0b5a12fc41d850104e61492060c0c10362046a0b5c3df064624ac4968cb91312057406081b10606473c236813b10fe05aa802cc4517462c9456e8b69044207bc38390b313ee27fc6818ca912fa3e4c373834704a2137c2728f7901e203ac89f42d790862e8c191883f188a217442d835b05ae31648e683a9074e2da45ea8221238e0f7c1928995131e24846638ca90686105420b8bbd200a30ec54a87070ee61dec12786e718a60bd43db8832a00b1b748098201153e0f041e48feb82e2104a16bc843174620fc62288411822217442d835b238a2da411091c705ae2ef480287731fd6472461d8a951bde0f344fb8bd519520e9c1a380eb169147265938a9121123f6a7f5c77304422c9c54883cb064a2a544c78c3b1952351c1a184031fd540165b491c7188a2e8c110888d0dae0f2c61d83250e0e26544908cc704a2472c7c942d79082304442d8b2715220b5c446888b07ee3bfc7809005185d0b5e8e28b69107e31141ad8b2715221dcc16b83cb07f22a546a38c3a85af471442e8323107e31144208c1110b6210c1ad8b271522223c8e491d117fe30ec7828df523b23d5c62982d7189947164218ba31082304442d835b074a0ea48e28bd4a3931dcc5d18323188a2c9c5488b690442471c8e88c3b0e0e37bc4fb89ff1a0625f47c985e504a2136c8e451d18dba351c54f8173078d471e0f181ef23a147161918b2715222d2407591c523aa2ef48ed899d068a10548e390baa3b72d248e28323164e2a446b983270796223444790bb23b3172478090e123af0afc1e351d5882e0f348e9c345127b24f44ce51d18dba30ea8e6cb49238a21046088843174603ac191883f188a0d6c62c91cd131e17a46548bff068e0d142e48f05044210548708b69074a473c5ea84171779473e1e183c9057a104a8e6c85d06b60ca419381e307be1b745ea8c3b074a07bc5b451cb89b6137c8e4c0410a462faa8e3c5c90b86438478091c387860af41e44a4190862e8c41f8c450e022104608835b164a2b7443491c116d20e941d48bd5169223441ef8a410d8a12b48e28327132628fc8e151c5816e030c2e48bfea3871c0446883df14821b1425688810c42170c85dc5e917fd29064ff89fd1a6a29041938881016e030c85d51c18e0237bc54a822113ee0f7c6818ca90dce0d1c1a1818f19fd3a7e1e98fe4923b201468e885685af1ee438083a107520e545c38b6917463a7c110891c8513065435b41d985ae076414451bf87860f1c1748f82a37b082436c51bb85fe1c8c40451b98e321eec36291b79e1a35c450f51b5868a467420f893a956f45ac31890e10c322adc30e51b18c8a222c44782cb236201cc2b086b50d7e12148d9c19b039146c60bd914aa35f0e241c38adea35b11241e051ab83a221d45d751a990d2469e0e88baea34b2c2c008800f146d32c60f58cb0a347210458e51a1873227ca8cfc19d021146761a282d9068d466e05c832692f7171c2e4817f12f533f67de8cfca3331d148cbc0490a4546566268cb71889464e36886d30ad1464638e8856a31f0044009803aa31b071c09c504586ee41128c5c6090be630328c4c5f517b1461e25685c29d33133c74c51858b561afa8c1c315106d460647a9140a28b19c48a2517f91ea223a8bec6450c62307a155cce7064d075e0eb82ab051545ee38a8b5ca2f302fc48b5177816e45aa8bac77b100945ce2f38ab4a2e3071c35c516f859610228b6c50d094a134a8b5c6310b8d45a638c8e9e928b251433751678c96223a8a3c6b90d7e15fc2d84e9f83de3a7a7eccfd90c96451a8b2c67d0cf2413a8b1c5e716a945860188035158a457e0f78250a2bb027404d8808a2b717f45f7515997c617f45fb4d478f4e351a8abd06903de2c328aac5e717ad454e2f88bdaa2a305d435f5135a26a1e4c8a1c02b005a1b7a491c9232285453e014802d14d619142e649238142029449186bea29b17f45fc514b8c8a171a8a4c1c71c8d451e7ec8f5708023bfa8a2c63508ad450e05080a50d794506322888ea27f24ec494801ea27b179c5fc513b8c6a19c435c5139808a01844ef51378972) (ReplayFast.packedGroup 6 0x479452b85cf24320ea44ea835d1bc229fc1a14de191e218d4445877323b600340058009133a26846b98eb1064a07bc53d90610f3a460400d8de1118a38ea90ec2a3078d3bbe7778a6b001a002c00485e71469486e1ae841f01e20d12829c3dd20a537fe1ae84171bfd48660148027001204d409c9215832e04428f2c00d001600248f28a3500d73bbc0355211884247f641e8a90a3cb0024005800d108229bc01680290bd247928edc00d001600241e583df147223c444751c791a21dec44040698016002400691f500d22a244208a6f0bc617a453b921514ad4606016802b0e821b72049c8fd0e8e2182034d211005200ac0348a5d07d20cea034d21114be47f4548800d0016002403480932287218c51c50b9805a00ac85c4093801a002c00489d5012629ec8a18a8394f61e4c4358a82935f21b44e24093876a0034005800910c628e41f781ef0e3a0d8c4d78857145635cc04991cc935f0024005800d147222cc45f88bd14ee26bc54240938652024c19249afa30229ac3008a57038e476a049c1670012002c0068a3908be294c00e8773056e0f9c4d789370efa2a1447b888c80d301a48fe8863152101a6908800d0016002451c806913e20024005800d14720fbc049860714ed4636016802923c1024e004800b001a28e447c80929b970f9c48c89ac8127223c322806b8c0229aa034ca5f06c647f4548800d001600241d1806b003601a46ef8f0680d30e8c014802700d204d2035d21107de009c005802b062e471c035827b0e6a10d4122406b91ee372a034ca2919520e8c8c68a7724220fbc52f836300d601a4013800b001200ac0728345068e105410b83c3078209ec0ce82df0222055c15180930d0614ec30a863b0bf229aa8edc02d0052009c006800b0012179c2fe813114ce285c2d691db0a3d474601680270dfe47446f0521793aa29fe1108a7ea42b0e9c8c6521390de2a428c6c029004e4632908d1fd152221bc531520f8c0e27c2906c33908de0cea905c9a5068d482623c86b8a40f211c6a65205908e47ee8fd8a6ea3fb0034005800923fa480e4238a669bbf1bfc016802b0e2a377a900c68b0c2947fe0a88618a3fb00340058009107a28d48fdc02d0052003400580090bce47928fcc02d00561bfc3818ddea3ef211c28051f59dde29626aac22106da355456551f387de0f028f8c3e90781363e3e18d8ea3df1f0c335889a82c711ac0b18466a3db0be47bc8806a3d723e444751e9846210ec1ac51e783e20f6c19251e58b9229628f1c29d0ed5478631d85caa3bf06ac0728029004e045c0988a56a3bb10841a151db8bb61af28ecc189197947560e3849aa38f009c01591c6a3a316b429351cd8e3a472e0f78e339c66215a8e4c1a703420f128e3c3170509471604784faa33b137c7325195827204d40cb81cca1ff1e343b450bb8a4643fc29350798ef6006a659c4b9096632ca802c5850c39400e0cd81cc9b5f0cdc19a888d111e03541648dae8f0b1e141f08880a00307c43634feb8f2e1e540394d018742322e06c8336953701bc03687b293f31d1c29349e389c613946454997880a101c03942d7911a222c20284071a01011e41f88431082304442e885b06b62c9c54882d7095a011c4fc8b490752265c8028c3b13c62fac2658a9b189a36fc6a388711842422443983f9177936fe446888b0db205fc6df4a9ba0f21e4c68b900311161b641638efe932f12b45938a910ae630848028c3b2002265a4fcc04705ae2104608885b21762c9c548857318423f6c5de8625111a223c780879b132f21c4626462587ee0fe478080730aca222a2b9cedf0c76223c44583f707f2159403940c1985e17ec5ff404785ae21046088047187618940238c3b10ba03043b986d903c631644218ba3064620fc622835b07520e9c5b48a9f17aa08841ef8325131e32a41a18415082e2ef41e483c103cb0b1c7f540c1808e30ec62c8843174620fc6228841182221741ad8b27164a2b745488a8f0182314c2b98977133a26ec5018a1f132e0ea41d38b6917aa088438683df11a20bfc1a38343232a2a6c127880704a611b407280ef01e2105420e8bbd03c607943db87bf008206ac78986d913f23f046448131057e244c039849f0192289a4cbc04718760b5c4208c110c4b2d2443f919c8ae7011c61d8c5905ae2104608835b0c4a2d242b98bd5132e46765f584cd217515ce2b990ba8c4b35cc51d80c118a6011c61d8c5905ae12b44218ba3107e31144208c1110ba0d6c5938b2515ba2a4454783a9074e2da45ea83df11a20bfc2b98325064e2a6c4408bff03c607b40f280bf018a2ef431086250c52219436c8c21126631342b289170f2e138c4a080730a5229060a5861c818331644218ba3107e31144208c1106b603045f584df132e2f5443f83a916d2088438986e9140615cc4f1c5e517fd15ce1ef8a3b1ae615cc81c4997908230441d3887f8be62d22060c04718760b5c4208c11099a2ffc0608bd5074e128e2f48b488183210460882d7008e30ec2668bff18b2210c5d1883f188a217442d835b07be17a45a483a916d2088425181e301820c92251c6d90f1605ae4328c4c818326544c78cc719520d1c2e985e3185e21942d686ed189a1edc3c58830808f316416b84ad10862e8c41f8c451082304442e885b06b62c9456e9005074a0ea45ea8b4907be))))) (q (q (q (ReplayFast.packedGroup 6 0x3c046d780de996300241ff89c31ade3d5c5128cb1111a26d4513843910e6271a6b7c00907fe270c0368d6f093a0e6c1cc8a3513e2357c77f8607146d35be1ff8d6e99630ffc24a8499073232c46b7c179111d32c60048a6b07fe021c044808b13863d5c0e58a6f144e357c3528ea9116129ae1ff88f714d61e944464a6b91ee0ffc535888e951305d424c4a6b801229ac1cb89c311ee0ffc4468d830f3a05f4107833a94f705e40e54a7782e6055a535c8f707fe29ac18b8315111a1e74107833494d7002447b83ff1ade12724ccc363133129361cb8ebe936b29bc17dc00913861e4c3cd8c99080e32c451a89b505f63bfc0be8a37066e0cec303820f073a27c24dac0090f26279c6588a3513863264203878d00361e6c3b98a6b149a223c53d8a4b151226d463f4a6b801232c451a89c319321e6c53549b5801232c451a89c319321e6c4da8a6b8c9e3bfc532ca590bf228da4dac009145232a45188eb10f26279c3c6801b196228d438a89c31932101c0ae879b0ee600bc4db89b5149a223c53d88e1149628dc4248a3d14d6247440390470b260be417e892f1d0646d217dc009138632642038cb1146a1dcc3c9879b0f1a006c4478a7b14962a2452689e7144e299451e8c7f14ee1ef417d4a8986b60dfc19b80d513e129de0048cb1146a289c3b987930f36270c64c878d0036101c4478a7b149629345148a4314ed29960048a270ee61e4c3cd89c319321e3400d8407111e29ec0438089067e116c4378a65138d29ee4718a7a94d700246588a350f1a006c3c989e7138632643b98a6b149a0da463f8a2b1ae2101c447871511c228dc36381e3067603549074a6b8f1a006c22f8a2714d62a22741c00906d231fc5188eb10e2a057401d8039005e26d448e88071e1a0bf44ea8fbf01d227c41ce80d5026932c600489c31932101c3c9879b196223744478e2782fa377e19b833b073e083a658c009108628f44e18c99080e1e3400d87990f361e4c3b980870112289c53d845b149623142108cb1066e05bc6ad8a8899630024203801b13ce00fc01c808b07420e7c4f889d5041e0bfc38c833b01b605f426b888f11e228dc2d9851f224a285c4df8eb11c4d29ee2038a2714f628d41cd88f31523223c542c17d066d29ee4e184af13ce1c545428a7b146d2a165158d71150a2a2643789c6950b101c5428397041e0cec0be816f111e11ec6ad4a859d06279a53dcf070bf20d6c7de8a58895f00242574a778012270c43789c707ea29bc3c9879b193229dc44d886d0cba27140a583c70eca331430d4a7780120fd401e803b082a10846ad8a3d02de0d6419d8385041d29be4358a248cdb19b4212889a94d7002451380870112270c3de87bb13d2289464c884d08b629966ad886d02962712531c8e11115297e1ef888094bb12e42598cb094af072435d4a538fa61bf2526c8b31192235c51c8d5f14950b5610f82d50dcd12be47c8fd885f721344f442f78fd2478a16cc571008906d61e68a94836318d444541ad895e1b22035c4db1df501a62d28830805b21343a8402b8c2a00a62c68768804f28044044009804e2a244218008804f002442791fa801b0b64006401d83aa0c92006c2d108cd002e1fa833a801300340058009003a009c51a8a5f00d2299421092051521009e52f80692422299200ec02d00d22994006800b001200740358a89004e28e445d91fc804f01ac544802714ba00a4015833b07ea298c41e921280d700b400e806914ca0034005800911b223044668a77152228e48a7800d001600242f39202805b009c52e835b1f1100760138a5d00d22994014800d001600240158a57133a26844cf89a51ae2278466389bd146601ac544833906760e7c1d083cb13aa27c4234846705ee0bfc17d81ad036a06c45428a7714de474441f89e9005a29ec8fa8a53149a007437486e70aee322465c84b90d8a154c08c85be805b00b4015873b0db9295e006800b0012377c4de891f14d628d4035c02714ba00a4006800b001200ac19c806b14ae0e744ea88570e3a42e453d4a6b94be0d0c0138a6b14b9377e52f8345004e29740348a65005200ac19d83cb23be11a2537c02714ba297c535c029001a002c004802b06720e7c90b40279bbe29bc0138a7720c22a44006800b0012218c51c886d138a46342f18a6aa01f0f6c80751e588960f028edc3db064a46061568466927302fc49c5061801200340058ddf14de009c53b883d1bc317b451a4ddf801a002c00491f50012002c006802714ee2104541c5f9146929fe14e83c8935f176c28f4027801a002c0048a7f14ce009c4238a90804f0024005800d22860024006800b14fe299c6f08a91004e19c44d7402780d2299452f8de1152210848f28a57001200340058a7f14ce0d74014802720c222cc47888f5146a006c6ef8857146228a45198cc7195224941a280e5026206ac35884690796003400580090bc2212c26d889313d229cc541506180d2299452f8de1152210848f28a57001200340058a7f14ce0d7401480271082212c51a89e9118247e442b8a31145228cc6638ca9124a21ac1a28a2501ca04c42f081ab09b611a41e5888d1a2e1e3453d8a7300353bbe178845a9bc30024006800b240629fe7778a7f23f9333e14e8cce94ff00340058009228600340058009135e3bbc0348a6514be1084006800b0012) (ReplayFast.packedGroup 6 0x39cc58d8aef00ce2c2c46380a5013e3b1c58f83691bfa291c48f88570dfe1c0c38d85ed16262bec29284f3160537f657783690842020c44b808108be116c0338b0b118e0214431889b10d621bc4368b230cba2c5c5798b071db21e3430a86190a7a054c4e1829f12521dac1e090c70fa60f2c589870310ae266451881e3198e37f40f04ec79ce62c6c763886b162e218c59188ef24db1e344454e7395de10840338b0b118e029404f926d24ea2c7c420883f16062c4c331889b148e28142f58a7315f6136c73952758ff610840338b0b118e117c44b885306d231fc38a890b145228cc521892510c6226c5918ed91116223c3b983cb123a1a74234526d80ce2c2c3de8b13107e212c7428b1ea4c3091413d4067a4da498459180a100ce029435b80830102021433a927390ce2c1a938c16508d12bae05b832701b22baa937c3df064d39c67388b029a17131c68548e585421fdc3b5406791ca2bfc318806691cb2394936cb2724c23b12491c36906910b5e17c82d68f031e0417e880691cb248c4728b1f0bce02940508b031d7619ec35b526b9086116a934c85b066d36ce1b380c307be24f493340438e4a010c1bd8db28af3037c19d456f8ade15e44025261924623c44709261163d499e2108cbea4cb14f430a5261a4c22c9a931cca9197d383e1fa8e0ea4c33b6405280a10106020404286b7046a2c0c92fc67124bb21b4583525b8562119a92cc8e1111d495e3b987ff24ab224c1e58466a4a71dd46d8525182a60f1a526c0a30142027c041835b025e03e4577824506da0da41b18ae715ee2934575524f87960cb2488c717122149260a9861c9bf3028c0508df89dbb0d7c54a4e8b8146027c10b822115ce0e943a48282847b3cac11e42359d162c4c2f385ed0be22bfc5858afb12461f145878edd046a1c5458d88f51d891f163968d18885b10b43e2889aa48f04e409b80af02213a2e44b85cf014a028404080850bce17b42f88aff16162bec7458b0f22521a5c03386b69d173a2c49142358b9e491c11a85e70bea17c457f8ae315f64924575924d81b2171a924c897010a020405080a50d6e1a5c5158d710146027c4318b232062170c06684ad097e270c36481e303de2b9c39c8e8f845e09fa11ac5cf0146028404f80830102021442b835b0bce17d42f88aff15c62bec09c813701b20334863811106ea0ddc57b8ae70e7208d2745ce8b24923a3a745d24710a61c0c7458ec4a497149408d85269d1728a45218a31198e28ac6b8924d15ee0294050809f1db223d435b8b1b0cba1ef47528a731136136c26f8e8b08422bec25685250d920754925524d91f23b12925ca29148628c466386e10d822a4c05280a1012a3b6447a86b716361d4432e87bd1d4a29cc123889b0cda1394211807f12e2089a924d2470e06028404f80830102021442b835b0bda2c2c49188630bea2c8c57188f902722bdc06c8375218d491e45988bf12462c2a922c795098a1da42c584aaa48710cc921816f1925490e1c18336a4830c5c419507b88063262494c3f50781079e5148ca9068e03bc0758343031e28c466389210dce137c7bc89e31276079c494907aa23b321488e523f802e037a91ec29f0edd48d619c833502f648d291dc33524730fc41f98072a46f0ce419a86d90dba05ec2b29235859601ca919c91b143533463b082c919a23c4a661c29d198548c614e83c105e21daa917c3c70c261dba916c3c3079205fc15e8072a4570e7c1d0804aa4530bfc46b8acb1a3a201a488c7751221489e2b3817f00e54896910864b1dfe360c911c3f711194886447888b07f2360a90fcc99080e223a90cc5cb0daa0cea90bc5ad0d69484e5778011001e004c51e5211a40a2f4c4608c58a40b22d44668bd4a40716b448086bea3fb009401186cca3f731fc6748e06a3f3034c06d8156a00b401430c51f595c60044009800f13e1477e1ae8342a3a31ee45bf51c1993a301a16bc2fd1979002600482d68ae700242b946258012189267ec00919f9265e0048996a2cb00248b2518f8012463a6a3c0091a8d3fae0048fea9eaf00247ab4fe980123fa28a2c009228936fe0048dbe92f700244bd51b1801246c222bc00908ad422600490889fcf00247f34dd78012375a827c009209d40ce00490329f6b00247da4deb801237aa7e0c0091f81022600480889f0b00247c24fb180123ec2561c0091585021e00480868077002401d408b8012022a01ec009007900fe004803e91cf00244734f0180123c023d6c0090f593bfe0048efe9e27002478949878012261a77cc0091df137d60048df49bd300246f44d838012360a6a2c0091a89376e0048dda951b00245464d33801234ca6eec0091bb933160048cc49937002464d4cfb801233ea039c00900e532ee0048cba9933002464c4ccb8012332a8c6c17f02e60f128a7c35f238142e62b284d2a0c3155c29f4fd985860c727c4c17102a936be3228d1294d71dec36349b594d623cc47c8a35136a213c6a649b5801229ac47188f3146a23e451b83ff010e022c4da88931b5e1a4c51a8f89109635327c4c009007600fc75fc5e110a1399e0be8e670ca53aa615d82a09d070c4413d49b594d6238c4da8a269b5f18ec6b7c5f914b132c615d833a94d7002453583ff011232c46b7839706360b144464d6f99620ffc6af800913860cd419b82c102fa)) (q (ReplayFast.packedGroup 6 0x3ae2031c06313822c3c4e18afb0e7a2c6c0428083010238dc86383770e5a2c4c0338b0b11aa2b2c5148ca9145635cc123885315ee028c050809f10922bbc1d88221068e0d0c072841500ca2c8c47184990796443a032c9c1161e270c57d873d1636021404180811c6e431c1bb872d1626019c58588d5159628a4654884915de08841a38343031e1bfc549809510d233fa031caf715e638f457b8af313822c3c4e18afb0e7a2c6c0428083010238dc86383770e5a2c4c0338b0b11aa2b2c5148ca90dfe2a4c05180a1012a01940318221068e0d0c20a818f0926126c4718411076a33fe67f8d5495e7270458789c315f61cf458d8e370e5a2c4c0338b0b11aa1bfc1238853164e2aac3de8af31d6a10cc6aa8aee9d6b019c05180a109263d7424d4ea18b9e3aec4e18afb138242545874e9188560d0a71bc9c315f627045878067161638dc58f89a39d6e268a71bc0671616181c74840a58ee6029471b88069d1300541018ef89cfb0f7c73dc35d064939e6210822123bd39be1e589989cd723cc4454e4f945a1852704ca9f078137e6377876a814b270458787730f2602924e1c9c31606019c2f58b0a95d7005406e49c39c12393a052cb2313862c0c0528aff00ce3b424e1c9c31c9d293673c8afe9387029472947c591a6297a052c0a51d3a2c7a052c06716163a2473787c5014a27045878aeb03fa270c0668a4d1bf227045878e6f014a2bac0fe89c3019a39f2575c0850106020473d90c70f8a2c4c0338b0b014a270458780a3013e3ad457582850e8a3a82575c0671616232c4e08b0f06b60e8c7358af710ae0f7c5158d7315d53ad60528e7d06b637e61d18af7010a020c0408e7b218e0f7c0338b0b1bf228fc76d903a9bf3021404180811cf6431c6fc85c69cf702944e08b0f041239ec757c0d91d0b0e7419c4e7b80ce3a245854e6f93822c3c2638e6f0b9e3aec2e14df98c42019c58588cb10c6297c4348881164e2bdc57983cb1cf637e2737c0671d0a2c2a704c0671d6938061048d3a8f8b212c3e2806716163abc58147c593821f1458740a595ce02947008b1f0e4e39bc57d4e0195ce02947008e089ce310848ef4e0193822c3c3888713163e3adc57d40a595ce019c5858e9d163e232c7008b1324ee2bbc1b688571462331c7068e7109b6270458780a5013e137c57d84cd0a3d49de0338b0b109e3a12700c8631c01482e9058a0a9c8f23f47fe49c193822c9c41e8e46a4670774107510f864e02dc0984e539ca62bfa6bbcd770a3d3a467488ae2a1db0a7c3b54e9180ce2c2c2fc8e91249a2bfa767ca3110ad391e7238b1e9d0f00540714e7d8142027c09c4e6d873a036478c4e4793822c9c0338e869c8b211c671c83d15bd32be25f85c294a3075436347d1a4661f424e0cce3163e019c5858e89138228a46548a2b1ae6021404180811cfa431c6718b1f14a22bdc0338b0b0142027c2fc85ed1d222bfc5818e471c8a2bbc65783a3221e2b9a657c0a30142027c09b813901ca2bac73683449383021404180811cfa431c6718b1f00ce2c2c45f860715c627042fc88570bda2bfc7228b02938339f46718b1f14a22bdc36080650dfe1c7457383a3195e270273ecce3163e294457b8ecf1cfa2bfa833c1550c3139f60338b0b0142027c3038e7c9d9f338c73ccb1f1ca7019c2fc8b0a9c4b0e646454de39ae21b12671cce315f6019c58588410bd62c0a682c01701b9338e6718aff14a22bdc44b8067161620fc5898d051636378c43187bd164623cc712884315de2104589806716162c0c73c86631ca6343e726889a9a0b21047674ce39c12294457b80830102021483388631646343c8638ce316361c04876835b071e0e941d38aef15ce2b8c11081ef1a0943b65288af710c62c8c47980a3014238a2745c7731115338e5288af710c62c8c4798e2520ce028c0508ce31c5312741f78e2899c70d6c1c783a515de2b9c745870719c5341672a8d050dcd419e5288af700ce2c2c05280a30f6e1ef458d88fd10721d1c2fb8afa9db327e408d85249bfb35cc1964303855e0c0a657d277042529460338b0b1bfa2c7c2f68caf14a137f64218a50995f213c5814b1786fa4642528c0671616231c549809514a22bbc2108caf15ce0d9458b8ec5162620fc58f871d232228c45148a331d62290c65489251bfa226c8ee8b1b0cca199c10e82ff1e1a411c49d81631d8f1dfc4974ec586ca1c1c739c2210dce381650589a523b92c5e7028b13107e2bbc0338b0b1d8a3b646578ae706ca1084463845f112e2c7c38e88571466249458b8b1b12160bfc8338466962f2bbc6578ae706ca019c58588c70e3a3b1476c80830102021458b90c703de47348768998962f21bc4358af3162e0fd4724c78d112538160338b0b15de3b146578ae706ca108446387bd04422c6c72488ef163e32b470249a395fe21044d14caf814a028c7398b1b1d8e1edc6578b1f0e9220e44778ec4a4ef028c04f828503b60a0a657c067161617b40338b0b15de231c7398b1b1d8e1edc1b48e05145232a45158d731606212c58987c7162e3b140408083010a2bbc4368b070842225c22f845b0f1a1da43b5853d24ee21bc1a28af301ca0a7c6ad89c3218e02d465783c2a4ef02040319277002a0a7c0aa5277810601944e18153054149d625484fa9c0b019c58588570e0617b47028b129d8f) (ReplayFast.packedGroup 6 0x18c4c34ee180c63b826fac0631be937a60318de89b07018c6c14d4580c635126edc0631bb52a360318a8c9a67018c6994ddd80c63772662c0631989326e0318c9a99f7018c67d404b80c6012a026c063009931ce0318c7280e7018c0394cbb80c632ea64cc0631931332e0318cca94ef0f1c1e0819f14ed4b5e19283290d92059c2a88932a5ab1c0c0f886c7056e0c92969c7330fba13c437e52d18e061b12721c3911c854b3e3c6876ca59b018c31e863900e54b2e0bb8c8aa593235c1ba8c8099fb036467e52c7858e084a962c063132e2234961c2c9067542ae031801321553bae03186890d163baa960c0631e021ec295fc063041246f436e856524694af62f38c10a577340c94052b9972a088461252b78d721af42af85b0a473018c91c4cfd80c6322c19c8cfd058e05fc20752b585960b2419e52b381aa0e6419b494b92962582958c06319321daa957c06307f20fdc1dd8073198a14d430d50ad80c6004c85652ad82e6386a955d2ab1192232c61452ab9856233c62752a9919223345e74991834e2642773cee7216526ae1af82210e0e07bc36489f713fe340c654897d1a6a1b9c3748343068e0b541278325065215dc0c782af08c2059c49d89aaa54f018c321864700e5343e32e86890ce6316461688c31a1d393644d8e4d0dcd343e3de8d0f1d494a9631c861ca5472314210889aa5434a744c48c58a53b218c4368c1e9e373144774c86318a52a46031921f251e4a743b987930f1a222464c879b02e605f4327864b1dd22a441e381d106760d6c14f81e3041e377c1ce8cd51e364a8c9508c5310da306a951cc1d10da315a950c8d51c671c547194f1b9e3630da86bc063001e004c17d4ee980c6487c94e8c990c96193c86b928f1f922ea45d78ee917794a7e3b7876905d60a8294ec06321ae22341fa921f080a3bfc5d7928f1f922ef47808ee917514a5641e8bb89dd317e42f18ee8a523018c008800f0026271a86bc063243e4a3c43a9291080a3c0477f8bef18264a5486b529b91561da294cc417252f0da474d5295a43e4a3c41e8fdaa5270ba4150529180c621d490f928f1eae192c609864f17de3f6c2fc883d18394a3e031863f0c82265c7ab521f80c6487c4454a9180c60fd45488f56a51b2f344608c48a423484462a528b974a23045dc528780c623cc7f35285874a20f45c3883f16fa21045ba928716e21d349428860a513018c26690950dae1b747828567059201ca943c83d170e3e1c5c084df0f7a1c2c3728063074a20f45c38f871702280c6b8928510c21d0c5bd8863170a17ac5bc84af16fe24445b986450b86222c44785651a654a16479928390c62e12940c2210e261ba27c3c3a51f0d49fe2c184a90a7d49f600c8539054549ee031853500e618dc0a28618a4f307f47d9410b802e042a70dc19d1c3549de0ba81c8a4eb1ddc5bf5271834e499e0cf8618a4af052c1e35245852e1daa8f4c74b162547461b78b6aa377088411181f287c30f8417e8466a37328cc4928a2b14760f8c9388880a33f24bc8f6893aa33b071c35e518f8e9620ea8a7c315093944de0828086a21f068c05a4ed99db24206031827300950d2e215834aa09f03dc043503b8b621ad2811c7ed201f218c5c34faf90663e0615c83189ebb018c35481c5130e20da77cc22f05013b6e2c480669da30b1c1e04ebb80c614f429a814b02a601cc66880889d731f1c7624eb780c61d1c2d680930d6a0e9c1d2804b13f214942528cea9d6b12dc754c4df0e0a36c2750c5590a813a761ae8e169d332ec40f78b4e958f2b1c5a64e538346114a71ec61f0c2a05cc0aa4e3780da196a714cbb70ef62ec270dc0b302a9363e031800f231d35e65c091d116f9355637287070e022d8a68cc57b0aaa16ca67fc40d0c3e18540b985630cb524f649e8cbe964f018c0088013001e28e2591c501163f148c292855d09ad2c6e0248284962701241414b0f85de0192585c5fb166d0196031806496071dec8a74afb8eea2bea535c36724cd1fc63808a6a8fdf018c0b780728cab1fbc04887f08ca31944037865494bb1ff492b40238046297257fc7111aa9278e01b89e295f723148dc4af78f163e02295c52b24892bce1bb91cc94fb29f4811478191a21e020dac37103692bbe4618d8e95cf0dc48074ae38f3e3a62549c719226d293646b91ba938716347d749c18e1646724d1c38b23d1011e41e8046846b0b9c84040a58b0649d2051c1dd1d510286059919e813f148c2be8526812b018c008800f002627a2042c0630022003c0098a4a8103033405a406780c635e2032c011209d018e031845f1c6e270c57d89c1161e019c58580650dfe1d043a2873d0e5a2c7c5738fcd16362c4c46c82ff190228c47588921014a02045778221049e078c36f84cd149902060408e1a8107083436f408180ce2c2c03189c1161e270c57d80650e822c7c46c86ff0e7a2c6c3968b130e8a2b9c17f8e3708be3f346408a311d62029444b890b10c62c8c44582351d75019603289c1161e270c57d8d19149901960338b0b13822c3c4e189a315f5018e4e08b0f13862bec0318b1f1d6e2bfc57b8067161601941d385fb15c501960318b1f15ee028c0508e9d164623cc714406393862bec4e08b0f00c62b9c3a2806480c7018c4e18afb13822c3c032cd191ca5018e0338b0b00c62c9c11a8b031d42))) (q (q (ReplayFast.packedGroup 6 0x14b41df84d103c21d1412153b984c240149f586130af64efc35a86b709024ee29dfc261200a0efc1dd93eb003214b4269814b00e64fbc29d8893277e4aac39c93d527ca314462a8c4b18722e145b3877515e54fbe048808f1096213c3a8845b03f24fb618882cca7d740141dd889304c248f430a93e98d0619cc9f3d3e527a54efe9df8750a7cb218c7fb53e398c230da9eac1ff27a94f8662493df90d6315a9eec89311160fbc48553db8c2a4f66341867318b54f5e19a833b073a037a9eac6f303c14f4e62c93d190d6312a9e7cbff279b21ac5fb53cba2d22d529e4cc0d180a302c7038c0884c31a249e2883d04c12c2e58593c9166a17bc5f853c98bc617a459d4b0b98062c2c5f653c7a24a24944ff53c58c2a14b49e0d2e9112509869e086d3278a401426684cf077e0eec0a588450eae0784039826105994f169e086d30d1211240488845278a1d1412181e1077e18629e2c01909a24f0e2ab86148deb1b4c00c84d10aae157430d858f077e13f437a81e0a7834f041dd9004a7831a2445088450ea21d3c28b93c10d6a33fa9e0d00509920efc0a58073277f07e4166826103c14aae9558c5118aa235461653bba7762e0a9decc5117a6312c61c837523f54eee5b58b8116fe2dec63291faa77318641dd889310b224129dbc3f900e54ed60448087011642ac42593b38be2299a9d8c14b02f60f1a9d7c631242e16b4480916b24ee1ada9d6c06d02f205f4009800f0072363c09891f50c02181c52c92a7146d4eae6608342a753052c42086190ce21a1c00791a52156003c2fc8a590b8e035c9d3c60723e94e969a493a390c62c9a9d0c0730a6a3ec29cfc76b0f1e261c92bd23924ad4e760d1819d07914e6e176845aa73306740598110a72f01bc0388410a72b24048ce53938e061b9c8b3cd2110ad2a362fc8c2e885317e42f38c2f0ce23042213c427085232223e4c8f922ce2a3210fc21f0f921b9a9c7c901038e0e649c7849d1b3a0c3c18a93910d721af469f85ab009e01cc0be8138a72319f433c9348a71f0e640e38901263a0fec2d591850d7a489c33e867926920c3c24d934b106d4d260089348a30b24048c2538d8aba158c35f538b861610ec24d4d15862e1cd414141e7844228c466386e70aee28a465481e7068e0d0c7bc84e7031e34529c4d005145a18728bbd3870c76315c1b193830ff60f2c2e184cf099a34cc5f5890b0e42215c5158d7322ee0c9a9c3c63b2112222c3c98d4702e205ec9c2d0050c3a28b42e553839166235c4648bd51bb631629c0c7d70fb2363a9bfc83710620b7c15c873f063144767d88987223948169028bd11176315a9bec4bd0a424dee2aa84aaa6f301cc98e93229df307ec77c53778ac64c729bacc7901b2171c2b18f01132e4dce102833ca6e3235c1be9010a6df237c986536d81f602d29b5c72d25114da68b48775236d4d9e0d083c913220af4151536596b61c8c61453638b923c1406e536184620d629afc6a30b854d76185827aa6b703f41ac53598a7a1da29abc6010bfa2cca9aac3df08d14d2e9a3934aa6a73edc24c53518b621afa9a7cd3311294d364648c52a5fb0b8c41b517f91164bf48bf534b834e16341789349801e004c51353478b1a069c1788010a68b2f5446b8c52a68720e441882c506314d064b38932a67f1f6c47588b0a67b14f494f533b801e00fa99cc013001e0044533533797862364601533585060a04160831ca66701cc26785c2a66301bc0ba85b10d6d4cbe160831aa65b4a9c2e3532b809e04da994c4ef0bc149ee33b927aa64f071c0994f778ace23cc7bb849902f2327c0394f778ace0b147bb8072a64b0e9424a8497062205e4039532381aa0cda990c091011e01cc0ab853b263e0c7c3d582cca63f20ac40e82cca63b0ff41fd8072a6371594039531981ae01ca98bc6190c2a052c29a8072a62b2a8c11a4d7588ce35d41924393872a0e4c025531387ee3d5292cc64524b14c469888b3106d22cb2988c37f06de2e2a8d9c6bf23661ad2987c87310e22eb2986cdf525fa4c2e446888b0c9a265a984c2bd0549449646d9124a60f07f436e530591e63fa2981c7751811449617f9124a60307ec19a52ff911e222c97ec7a3132d4bee3f08010a5f3012c28f429b8536004297bc64514c54bd60d58468a5e708ec1168756a5e3351c44952ef90521ae2976c3c7033e055a975c3ed07d601ca974c3f925cf0fdc03952e5911e222c1fc8d46a5c70fdc78052e191be488292dc3351cbe0cea912c8f524490ade15b925aa3030acc8c052df82ae01cc0cf83f725bb0a4c1e052db86b60ce47e552d9819a171a83dd07b16ba1c44618507b8e061c745af406380c641ea668c06319a1489e0319226a457018c915522d80c648b291ac063246948ee031923aa44b018c912522180c6488291bc063246d12be03184ae8013018c004457380c615ca312c0630c49265e0318996a2cb018c8b24d4780c6351a7f5c0631fd53d5e0318f569fd3018c7f4513580c644d28a2c063228936fe0318dbe92f7018c4bd51b180c646c222bc06308ad422603190889dbf018c76f4fe780c63f9a6ebc0631bad40ce03190329f6b018c7da4deb80c637aa7e0c0631f813ec60318fb08023018c008400f80c6003a009c0630025239e03188e69e03018c78047ad80c61eb277fc0631dfd3c4e0318f12930f) (ReplayFast.packedGroup 6 0x3e5aa25cc3b189a314c5d1944986c647eaa23c607169151165f5943b8be230427cbc08d1f2e00542e3941527113cde79b943b18714f9e45686149f2f037400c8f9727ce1b4ca199443002205440d38617145a14d414f84d10ed61cb439e87f6a8870bb4a1ac29903c150ce225844d00214f9e7cb80dd003212b426b840d09aa01bc038855d247a146c30a81a70022019c14c844b286a4f9c3a69432a87b22dc9dc543b98961dd462853e7834e0044222844b086a0a64033865d247a005420a86ff2872365c07181e103c60854137874b287a1a540888135236622cc9e7943b27ce50fca20cc0d0bd22d12a1fd31110ad4f9e5158a291ae2290c36493e7113550f6338861d12160eec44a543ba86e315aa1cd23d285550de61d8c4d17aa314c5d1836923f53e6662c8c3b1f32507aa1ac2990e7250ce0f082151b2e50aaa18c86b186550be4358c46a85b2fdc5c78bc117e62fe45fa8b550f763b12a15c16b27a550a65ab8b171785507e5b48b1717a93e5e06e941f0da63e5c51694210022069ca1092670021509e7b4886f1775508e5dc8ba90c022cbaa10c2f105d21daa7cbcf972846069ca10542596d2315c5c3837716d2311462b90db1745508e30b81452843004403382e903c1507e00c84d7081a01bc7cb541d920220da214c42917fd3e5e7cb941b834e067c30b4f97802a3e5aa0cc451089e0042a0bd41715562eeaa0bcaab1ec550560b78154a8272aac5d38bab0bd62ebaa08cc6d272f2f9c60685eb18554c869908c57272e3162152cc11188a35fc5f540dd854a03740478015200a05540b785c6a5772df45ba8b7f13822dc2735c1e11092090a152c0dd0122023c00c92bb0da639ac296853b0af6161488384d10e5a1d14152845d08b2213c62d86b509021adaa07d40d0bce2eac4398c08a81b2ee4a05c8731891419e09a813702ea038a152c849048600540f082a500da419a9edcc5518a2312c5b38ba118864ae63dc8afe9d134ae45ad4e6ba5761b4c06e8091011e006400a8c9508ba11649ed9107071e01bc03881550c361a0c339858d0ed20a940f083511cd601bc3a08743009e1cec00a93ef119e3a2419a80e3026a500e5558ba7175617cc59753fb9a66224a9f4d31d27cb0e0c19a5397919630ba744d39708e604dc74452bb81ba023c20680150032135c0378f9782aa187237ac6890c35037604880dd200a0efc37a86d30e7e1ca49f246f5a00a0eec44980dd003212b437f86f50e8e1d2439884d30aae48f464a86150d06210c9e88beb16d2313462c8c3b182231145d184df1f2e4aec4fb53bf8d923e5c5bf81ef16c131865f58c110bd630ba37ac6f5200a0eec4498c610b0a48f406e93bf27d14f567e58856a7a3218c9e8447788f611dc41b5321a6424f5462a5321916a22fc6164c6181ba1bd480283bb11264efc0a583bf0032005437f86150a5a160c29d857b09a601cc399874b18c21ad44598901264207fc9fb816b27a14fde62b8b69189a316461d8b870ef22bca630c893076a12b49fd88930b8e4fdc6309211a40a4842630cff72802500c7e68adb18c2215c5158d710d9207bca04c86316cd500e06c8ade9f3333a47cc53fb811e00542f085c7109e042406c93f510c609829f3cc330f8e30c29dfd0050296023c00c8689192a14b42bd84d30a361d2c42393bf278b23a435a53bf889201cc21c81cd0b8e397c92390e103fe48ea37ac0dd00321bd43a3873b09a91bd69ec80dd27f6500c00c873d09a2155c91e855d278a4efc37a88150d6a4f9aa03cc57280b2a345ff54038e7a1a243f093bf0de94fee06e801909ae103426a80710aba1ccc3a593faa80321ac624499b9466249443581d1179a2dfc4cd8b40a7ff303c9fec5ed185909861308c58a7f7187430a83bb0d0619cc344858d0122224c68793f7886621429eac8b91855343e18c8907106d0d4e0f0835310a11bc62fc8bf484c330bc62b8b6918763e845c388cb15e5037604886f1200a0efc41f80dd0da61d0c9ea40dd8de2343c41f90050776224c0a583bf04c20ed400a84ad27ee1a0c2c28673247a4fec28d874d0992171c06e8072a7f705ac9f75301873e4c029f7d3ef17d14fe61cf8334a7ef1bc4687883f200a0eec449814b077e09841da8019002a12b430a852d0a76134c03988410a361d342e380dd81ba07fc421816b27eb30e456c8b2118862d9c5d089ab17094fce62c8c0f0cc630b29f8c86327d72c9456e8b69187631145c38b0317450376048808f059a0c7c23b847d0866379492380dc9a1f1bc404880191a1e1d04369872b0e8613442ab93ea90ff21fc60853ef981e17ac616487f90fe2faa9f5c61d077e4f56421824303c1343e37882610032135c20684d500e2157428687370e9a4f5491e84150c3a0efc9f582151b2e210c0b58c511872310c5b38ba10442343a9f5c09127c9233e4678c53117230a2467c8b7119d4f960f083530485233e4678c2ea773314c45d8bce82d7218c0b546f184c2023c9dc86d30de2401426684cf077e0eec0a581e100e61bcc979939b059a0c443ab46f1a7721b4c13086f10d0616149f593e50c394fae30e86f3077e0782378d3b90da609849df86f10e5a18649f2c851077e0d4c0f053d5a47a19542c746f1a77e1b4c130801909a21bd42ab923d0c3619541df86f103c14efe36980910032213c30a86191096)) (q (ReplayFast.packedGroup 6 0x3c8d290ab296a483aa95c8472a0a0374a9581a70c1a51fc427845caa57541406e856322da213c2f081a32a53508422e552788b2241c97ec2f125f9549698e8336aa47548c61688c717a5548e45d88b9178d54860988ade9cb3158c88f8e5909a5547e47e9182aa3b024422e551b8bc2386c30f55199dd6545600995038022540aa89c017094e2c0aa82d50501ba544631d946caa1723ac3f09182aa13023c0cf8a2d0c3d541606e840d19d6005c56b861f29db22b4a3b547d862a51f29f3c40d19d6396600b8b038c3e2b5e0b9819f02a9037606e93e715ae2c0c36994211cb2131c93884cd099e53b4a8294e90116285ca79873b0e5616c43fb876b052e01cc42c93a90d2a45468a885c6aa0b53b4a108cd9262e1864045829707761dac166881929ff1bbc3fb54ed915a544a933d0d507ee0fe41dc8073245f155c3b74e59a7ce2c0ca108ad701ba53fc93381a729d239642658741098248bca774e59a4ce069c56b93e716065084a7494ff01ba530c3b4858d0026285c72c94f2a4cf4f9c58194210da62b5c06e926519b218549338a59011600ec01f8535220e42ac2f094eca9ff22b456b844d27ce2c0ca1086d301ba499466c861514b2022c29a8847220e299c2f390aaa21348e419d4b0395ae4424581950b24e22b5ca8a94ff29d24f9c06e9505097e450e8a18a26a45f53a4045884f08b64ea4039829707d648baa82d11f2a112c0ea85927115ae5454a7f94e9076a4f9c06e84ad089210e445388af0d0a1a2433a9213010a32143b4911f108a025444589e7005e26dc8d284150dfe2c9ca828a350e8e1d3400d89d50ef62c0c36290c713fe49344929510aa2f4fac6295515a4e22b5c9f380dd24ca336498b86190c2a0a5c1dd911f1126145ca8a876b007e00ec2f08089011653d48558d4d0d6e1ad42408815120954569f38ad72a274c5ca86c2972a19544689289f0aa1f0da442b550d91561daaa85cad727ce1034a84c76f077e1872a7ac7470e6e1fda56bcad729ea131c06e84cd24e24f9ca1095091386003c50b950b08ba210ca79c00f29e5542ea7a927127ce2b5c06e84c7115a5426a108619144605544e38171112621a451c4e598e763962a7ad3e715ae508406e94f5034e270c0098dcf0e82069c00780132a0e117442794eeaa0f003c8558685299553d69f38ad7284203749328dcf0a1a1d049338a23007651ae2f094ee9447288c0074dcfa98653d42684c5da4ca296436986150c3214d4a618155220e145c0b68a350d6e317256bd4ff01ba4f9c56b92712a02373c00794972009373ea7f80dd27ce2b5c938950708ba1164a84851b0a2e12fc427808b00763e1499c946b108642ac2fa8dcf13e1542688f861d02aa01b494f550781ba4f9c56b9271115a5402a82c0132a07003c6a65501a92e1862a7fd42127cd520647f9480a9fb0c9c5b654fb988a314c5c382ab190153e662b94f790c6315256bc40d283651fc56b89c30c292b5e2068ad6a9eb01c494f547f85e21da29f3d3e728fd442644983bb07ee0fe48848072a9e7022c51a85f10c064ce433891a4a9e329bc51354ef946a2964a76c5e714cd53ae0078a6594ca28d2a74c00f0b0a4922a73ca3529cb299c2f88a16a9c719d43428c5aa95f3364a558614a8ff52bca36947f111553865dc886918a9537e62b94a510ad537698e8e60a9b731344328c58a9b33124a6bc86518a953565fd8be729a7179460654d198ae533e5f594cd8c0630baa47d3210ce64d24009800f291e2c9aa65cc5b0ce6004c00794c9a672531e2f38a58a98b2ee44378c569ee752247b98bd6a2ab17c48aa534da69a316462a88bd18a1482623d9208a987155c25384d0a983420c5dd51c1972247045ab54bf985230946138b95291a2d6aa5ed31d067552bea579476a9773f3442b543da9122f029dcd3b9287a23445ea54b990de2eaaa57c8ad295d52de5f68bd70be62cd2a5ac131069a04e2a59c86b179952c65ff8b490c02315aa57c8490c3218540cf8a2d0122114a9f3c0dd2712054ca5583bb11264f9ca1554ad897e5042a55ca2d094e022aa54cc1117d617c462b54a790961d3a74cce9916d952965d18363170d528e1c18abaa94350548b5549f97be30142f98b3ca93b2ed45d88bb923f62edaa4dc39d066d526628b855d0b5d525ea0a85c6a92b08441665493801e006aa48c5f71805523e45a8a34a91b088465b548b98e22e7c1ae8bd098e3319463854898bce17f45ec5487917e30a2a42cc53185e235462b4ad795ae1872a41c5f9175d2b5e009800f15ae135aa40c4730d7d51fe23a8892a8fb23dc41b547b9822179c62b547982e2386aa3bd47328eb21bc4358bb4a8e72ef44398c4c9c0f30ec6268c531c0e315aa38c84f0d294d369a68c57116e313aa37cc5728962e1aa35c47b28d550560589414a8db3eb45dd8873189551ae23c86bea8d32ffc5f585e51821233e4678c5918a2230c616546797fa17e4616546597fa518e2f38c0ea8c32eec5c28bd315662d9aa2fc5170aba1362a2ec5f91845516e2f38bf69f2f143425284d481bb0374938801128423e5aa2cc6d328853e5e7cb80dd24e2004422593890776224ca15545798b231444628bd2a8ab2f241ef8b7aa8a70f7c54a545183fe0b327cbc0dd24e23e5c008534d916a4d32a27cbe7181a17cc5a2544d97d217c46074f97a842) (q (ReplayFast.packedGroup 6 0x56244285495876a4fd4ac582971f1e5252ac5d3e127ee4f54a188a2b1ae24efaac4d2cd07d6442471282bb078e183c05085e0a96b03742b184d30e66145c28d916d2a6e270c31d85c10c7a18c41a6890725fa56044288447039a52d456f55878ede14ec4319348ab03213c22d81a3034e1782a9bc0dd138618c4a9b957f899a551a957d2af185a315446c8bd2aafb303c5c28ba111222d1aa9bc0dd138618c41a684390c7a11340e68449259a18ec2e08563095a134c28d88472a6e0b1c15d957f2b0209bcabe557f8e9655fc19b83c707664e640985537908e4424a9b49cd8d121fac4e65537889a10e4224844b0dfe55fcac282971f1e1dac3f595369bc34ce46f091a4ab0b4aacac1d3bb291653649decf37277a215c6f1c8651456378c6195581908a1d42abfc74b075a55f609c8adeaaf70a5ca2bc7d50ed54abe9578bd111a630aa957c8cb119a2f1a4e1c0dd069a158c37f8ceb1a461b4c286872d0e8a1cf44e192af0c6e01cca2b9579a8420a5c3b5876f2adb14ec3fb54578c6a50aa957cceb0ac6515c957547181161fda957d471284255dc957956d0a7632943b7556da84221442f0950d8346363a957c44708660c7c1aa92af0cb626140a5817d0c3e0f1c05a853b053e4eb451a5471a9d60b6c9f093d51462331ca5f85f9279d1dde5cd87771739515e2b195392476196c004847b1215504e66283f72111270e06e8ceb1a461cf43a2872d0a2e1b4c1a685630dfe211c4e18c5b0c6e543403952af998a4abc14b82cc9387158c62d86750c6a112421c84151386228435e81ab2826549ca825413a7b63cec7e593d514662494aaa9355241b21945e64f3b90ca31224e1c439089248e491d833b0766228409486bc869b03742b1834d0da6515ca108f3b138651c439d87430e82441c31885c10c76233c421845510824834a095569974e17ac5d549c380322c0c4e181a7002551c606e8f3b28ae5084ab486312ada069c561845d0b1a51c2ab4c0dd1e76515c1a694211a461434396873d2aee55a442794b9aa8253142f394b9182155de30687690b1a1fdaab6cf3b28ae0d34a1086d301ba55b426685c10c76552422a951d08ba068c90695770e5e13ec2f09410aaef4c84a0b55759ed22eeaab9c84f175555b6691850d0e5a0b6cab4c45d03463afaa75c8b32642376caaf4f3ba8ae0374a75883d1e7553ae30688af0ed13ceea2b834d0da603742b18847160653ac31b86310c6a348c28d85170e5a1d140399421082a55a4424956d0346066422186bd075a22cc09b8f3b283255bca9e957190d22ea2ab7c869177155b6a1084531f1e467494d853b2672003c8fa85e914b155a6424956908a64c7423c8334aad3066445086bca9d70374a2b8b03108e0d34a7584cd2821558e15e833aa9d7211ca2b834d0da603742b18d230a361d14ab194210ac62124ab484432a5e196c0b9861f0a760044a75556b9ade4692ab4c3ad08a6394c0cc9567826e2b7aab2c36d21b5558e4509539251e196a581c0170a7a2c0aab0c8f31bb5557eaaf9561185223145e355619186231c5e7555f985e314c46d8bd4aabb2aac5de555b8ce61a8c35092fd0025556662788c31855555e46088bd179d54d65fd8be70bee30aaa89c63700e553b63018c2ca8af53b4a2b55078112541aa2bc0dd2a2654d29dcd3b928ad55564328b7eaaa75314a22886f2a9d554619d8335070e037aaa7cba9174e17945d5554d97fa552e5f485e5181d54e60be9538aa3b023ca8e5549909e5042a9ac0dd2a2254d295dd2bb170127066258be9181e310c4e08c50aa8f211ca085535869a1b4c06e953528ed551698e833488f311e423d86bcaa8707840445541975254fe4378bfeaa7b18042f38b36aa7305fc19d55358ac6441c423946d2a6718d462d552f91c6376aa95c387066954a66158c4f11b62f428cec8ed233911de23b9527a552313c4688bd0aa0b2ff460785e718a953fe5fe9441981e4f9e2f48b469cb32fe43008b4288ef2f4c62a88d718a111d6a208bfa88b30e1c19c434d81ba541423a81a70c1a51fc1a68c8508a31634009434daa0a037423a860d28fe069c23b92cd1f1e18ec2e0863d0c62183ca95856309a6146c28b84511cb21a5422e84591f0a233c2c6876d016a028c15c834d06a2537413d94169cb322bc5614451834e3e3c3a3845113861a52228c1a7114e22bc344918308a2114a23bcceb0032270c0094475aa56541406e856322da396428d851727ce18c431e85c10c764b3425f953308ea11dc96694ff2a5111dea7f884308ed53fe047808d2a5e53fc82b4477920611dc17884591f1e54d40078eb30a761d4430f83110716386c09a8a45093a528e15e876e9f1f0a547c7801088ef5084a9c4475a59a18ec31887470e661d2c428932108ea1f643eb8477087a4a4400894a3155511de9909527033254bca5a829506a607fc5558baf165e181c5dc4475a642273482b952f2a4e10ec8c18477252211d419b8aaaaa5f068ca97553381ba541472c93e7097e4b342e086310a2e54ac2b1916d2a66110c220883d2a7754e43f580112a6d54e64e690572a6f003ca9acd4d146954ce42492cd115654ca1e9c3d907a62dbaa99d0572536508430884531ca654b2a98c8eb230554be0cf952d816a021a79dcfcd1e762f42a0ccba11886315486d8b6688a311442279419039a) (ReplayFast.packedGroup 6 0x10343b455df9f0256bcaed87332bb213242e3884f2bca577c40a95ed0cee57ac9089416abdb4844adb94172bd7493456f55dfa42212b437f95d70cee577c5558bb917622d3c74c8bb31f9a215caf4cce921655796ad795db1f0257642e395dd0a761324af295e78fb2509c9a455e5a4221dacaef829b2bc20a44af1c3d3164d578603982a101a20222aefc0db01a601cc82b9427144d577630a95cd0c39576e88f87550fa61da2aecc4d7081a01bc03886152a6f18747ce9531802a4a7a7c0d5af0faa3e042b18ceb259a134c28b95312b5e3e042b188450faa33acac695a3255e2124a0c8ac32b5e158c8b684d30a2e273406e88470faa33ac96690572b1a568c2e088b11ef61dac308829105760af419d83d3010e02d407b8ade87a7003c85692912156431c4f383d320893e06ad787d501ba325ca9b85171f0223ac4589183106e1a2c187876b00220a827c0d5370e96145cad787d50ed21dac29a840d0b8e575c44f883705be3e02aebc6192a021fbc05895d5a0ae021aae8c3692ba1574ea0a833aaba3105c86d55cfa71240c4ae6c1a12829572e60795c98bea2d1aae3c1c72b8b17d45a455c3966e17c459955c190de2ee2adfc84f1fed56f66158b450bf62fea632cc6529162daaaddcaab177256e65d38603175d48565dd842b17412afe09c8abf242a04d2adbc5170d69566e30a95a108194ebe92686152b364ebaad7d5af28ed56d688f84d30ac61852ad9cbbb08362f4aad8c1ef170956bea368e2b2b5b18ec67555ab861e20daad4c6890d165462ad3c00f02a9569633a88e90d6a568e3188ceaa8332eec62a8b6717422f4c1b684172831568630a95012b37023c516559997ee17e46135537908a447c26984d50eaa01bc2ae8563254a3254900861502aa003c3f1830d28b3227c41b4eb997ca302c2f98b429387270c3de87bb1879270e61f87c7188d0d361fb942a82470e6c19b40dd869a270c228812301ba20f475c8ead28554f1e339858e9d5b0fdc7564eb9998a50aa4e1c123069a03742b188a513863ae4369872b220e4b3441e95789d73270c06e8563024622941a684ad0dfe45b426b84d30c6218f42e0863b259a146c28b874d0e6e55e420a844b087211344e681cd1f1e003c8d28d8f164e0214856801b13ce04c43bd86c5278e47d24e1c0dd0ac6048c75c86d31386441a75cc0dd0ac6048c26b89c38c76270641e942a914b1cec3a384d282470d3406e85630246129c25284512a123ae436984c11382331431a83f721124d5c00989c30b6a2294485847f059a0efcacf861e914b5664452858e9387048c1a684512a123ae436980dd138233141fb9357002618d426084a5094e567ca2c49c182463ae426384c10da60d342289509094a129c06e8563138654dc31b8073138250aa9abc2e905c60b324e0c637002e1bfc225844908725664009861f077e0eec1668845063e09dc455884727ae163c08880e30d5e04c44e0952717fa4d5c62a49c1a9b250fc5188cc713822194aadcbf70c022d02a9bc65b0296566c30f49c39d721b4c1a6812308a2542425284a701ba158c4e1863700e6556ca2cc61f077e0eec166882d2a6d270e75c80dd0ac60d3409184a7094a1144a8484c71386130400c865b00da052c0bf861f243a516421a80132b3f1a0ca08521d888a48724e1c44b1386004c2bf85a50c3e05cc32d4eb9869a048c22880dd1d72567c31884bf2b221d3a228c4a70ede508464283bf0c3e069c228559f81ba517c75c8123094a129c1a695092b3e331431a83f71e5e568c32a8c5b2b4210d400986830b1d568666283f70c6a5682ad1c44b00261a242c788a511195686485888cab3f0d34091950928be1294253959b2856112c00988ab0b1d567662888d717a5566ea15959988961a240094eb98246129c1a680dd1d724b34ac081231d7212fc06e86312a8e18eca1555978c062e52a5acb9706c62deaa2cc907296a116a75cc123094e0d3406e9459198a3ae4ac0c2970edd3ae6a2c834d01ba331431a856309b21d2c399945f0246129425384ad1bba0fdc4e186ff1d72560462d4eb985d20b8c22292fd059a22cc0f19597186e315c6248b6518822e7c75c8bd0ab2f5014a1886c913fa28c49e794b3162e564e2fc8b5aa8b30d3409184a7094a517c4e194590c3e0efc65a942aaa6f4c7c16692fd103252562c78012a8b30d3409184a7094a517c4e181a72856508464287d70025270e225844d00261a243f0858e82470d3406e8563138618c42e0863b259a54dca4a958d1206564c36984cd0e5e55e4a08884f28b2471421b83eb06220b341df8293048a048c1d186048247127413d8a7b0246020401c5595985e180c62b5459869a03742b1809128b202240a980b50bba3a52ac9c0dd138654dc2b194952b1a0d3426987390c764b34abc942a9d1b30ec6298e8d18b1563639f874b09a5525606e89c30c625254ac684cd0eae56464259410ab1f116ca84c1a72a11563606e834d13864b34a9b863b292a1d44a158df9852e37e2ac4c08908b5525606e89c30c7654dc966834d292a1b4cac483eb062a0b34ac5c2972855562606e89c30c76525439484cd0c6254dc48394b5282247164279581238a116aa5ac09129324bf2a4ac0dd138618ec318953726424b342e0834d0ac612b437f916d09a61ccca5a8435086e10cc1f58315292a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ec1ad94c529f6215c515886f1ae653f2714c2652b5a54c444996052bb25404445916b2bba14d44cb867311660f2c714961b001e004486390ab215a41144f35531ac0a0994ad684d7081a01bc038861d2a620552ae2d5c518215766b0282652b5a3754b03874f2bb21324445950127f6227c485562b815e00eaaecd5ad2bb1581eb0282652b5a3accb0395011096211434a562387662aeab02c2652b5a566ca3b889f111557864358b9aaa6f19dcb02461b82aa0a6c2c6861a84cb0994ad195370cee56d430c8517051154de6ea946d04ca239406e86ff2a6e19cc338962b0e9e1d4428d8517274a568c256962d081a4e94b16853529f24d342e395e105de0b94b11885706b609ecb17807303f20224057963186b22142b17c17502f61afc2498904abc358b429a95f70ed60a44af0562d8ed20bac3b7562ba8da099447295370ce63754ad196071c521d64264961b001e00448a1561b8fd257dc3b582912bc2171aa9bc2652b461854a80840c99630d8c1bc8b2c939b21bc5d848e5ab4619d4ada86150c32145c20686b7032a5402132d46d1baa32c4714874f04ca2734a9b88e5011e023434387f72c363e14abb85c7019a2b7ab0dc4c920ae55dc039961b0b8d23966ea946d196238a413289cd11ca3e447a8869491cb3754a368cb11c521d3c13289cd29f2240c95588e4ac5357b43de962790de2edaaf6c86f176523967148683274a54dc26480dd095a1bfc47285c7259a1834148876e91cb1a0c9d295ed11c958960fc827aabdb213c03682910ed60bbcb0a8089019a57b442b9623945635c4a138e8ca0470a44b10808891cb01cc06b80db02f603440ba80b711ca213c81148e580222392811c0892bee0b947d9849903c64c44a1f8a2b1ae60ca48118b849cd300446a649cda9c251b41328e691baa51b46588e290e9e143428b89cd108e099434595370992171cb0d807315be4b646a6829b03f20044b10c22b03c158765cb961d16f5587e5ce8b812c3b0d8c193560d801e5832b0dc0d715bd583eafb8088ac1b2c9c04a801113ce006caeac77b25a154de67584d7081a01bc038953684cb3754a368cb11c520994a7c89030e9e33fc264850d2556037425686ff2c1e18f496695d529f23da49ff55d5aa361784427853b2baa363c148876b05de585404480fb2c1a586661696178c0e2d1ab0ac1f903c15836b068f1cabab023408287f72ba958366c781cb060a58345158857287e0d6c24d5613826204d41d181ccac2302343fb95eeac1f185429d85c72a02575ca9dc08d0fed09966ea946d196238a43a78cff0a2e143425686ff108e09942e092cd29c22124b05953b2c1e4ffc95594e115be4f8c56d960d1456215c1ad948b03763c62b06cd712c1a21a43bd92d11765583e1028339073a2b7ab06c869176d582e3f682910ed5559e0a7808684cb51b430c8615196238a46ea874f108e33fc264851b0b8e5404aeb87ef016206540ce8767010e07e40f082652acd582661c9393188538a639c8eb32c0e447c26995b50ed24a9403787e90342569a658d46d1baa12b43a896072c12170496688450ea21bfc71486ef0ed60af46585609a8da37543ac87512c0e212c26484ad0dfe58244228e290b8e034c06d86ef1f0a415c0394e29a556530455594c517622d3c74c8b6d176e38a4366837719d22b2ab04d46d1baa1d643a896070992171c37795d6ac0f3acc67584d7081a01c43b790eb05364a7ab02c61b0d6e06540aa5603881a577c30a5601840a0cd2affc5f117d557cea4593baabdb0d6c7db93110616126aaf3c8450e9d577e33a8c5aab435684ad7d3892b9a171aa6ec587145951462148c56a1bb19dc33980109bab56bc6ea95ad2be656bcaed8dd52b5a49b46ee8893102a57b42649031132e05ec7c0c409057a4ac275fcba508422e226ead5af01ba12b437f8f812bbe43742b18ceb259a568c8b684d32b1a0c5439995e7263a5144a6e88150932375424a819b07063afaa6ed5e720ae021ca6e95e585761daaa28c563263a33ac96683152b4656bc06e9451102a126424a839914f551462b18ceb259a17043b582bb29794376aef8f812b5e12b437f90dd21d614d4206911f2b1a1cccaf288190ece57fcaf394510b8d57fe0df9202a8a3036c069931d00e6514404355e5ab5e4374875911f0e6614d4ac6840d1f0212b437f95ef0c32171c33b95e701b6034caf255e7abce57e69908aaaabcf2ee45d88b4f1d322eec5b68bb3177a0ddcb0050ddab5e57cc86e541d9ed2316286ecf812b5e579cad795db0e66145caef8f812bda1324a80876b0b8e577429d95f72bc20a4415c82bb291e003c9a48095252250744ea8a3515564fa49268a3d1f764372afbc29b0ed5577e7c095af095a1bfcaef856319d6170496695a309a6563428b87332bee0234afc95ff0c221d9cb01834f010e02d455d810301ee0ecab01d21115562ee45d88b4f1d322eec5d98bbd1f9a5806af48d08869f07fc0f08339069e090aaffd5fb010e053c30f95fd834a02d2afdc2950edd57e648395f4abef241cafa95e78fae579aafacded106d577ead795df2be756343a5806f00e2155ca9b95b4abe343ac29a808d2bde18640d28677016a575468755ef828a053caf2d5d500e5577e7c095af2bb61ccc28695df2bca43ac20685c72bde1a1c42855ef8c3205bc70d8ebeabdb) (ReplayFast.packedGroup 6 0x3e5ca2f92490ea25a1c8a1923d03f619549e39692ad2f054433b8616ad2750d411593a4ad132fd4b22c5e7180d53ce2f38c049a1f02bc06e8c691a1e1cec39592491b2e20f4b494d0f8da602bc06e8c692492365c687872d09a201bc2ae8579108a3cbc3699049120a1cb405792490d6a591433986f3286a285c04494f2a86b50d40084d0f8da602bc06e8c692492365cb44873d0e7e134403780710aba15e4b4c969d2d3e504430a86831a1e1fe47d980889a1f241c9bf8d0f106e5a5c044569fa49248f48a1569d815e0374634968924921b4c39e84d100de15e4b4c96630c2a19cc33b94e72d37004414c81e1046e21422bcc3e9234215e2b4cd5d10e7a13442ae86d3015e492430a88a90d12227c714883726fe0044b4bc2e103c14f1633a93c4ad2b1f549d05689815e365c06e8c6924925a24b49d42b2d2348f4045968aad1f19ccb46d42b2d171da4b1687f6ad1302bc4238c5b01ba31a4b43c6750c295a166358b9e98d3155c20692390da60f041e1910902a61fbc14b8293295502be057967918d256b4b3b565b9556596cb138bb1169e2db45d287bb26d13e360488f8cad0757742e35681988630e46288b6717a62e84b3fc7bd1d8959f642e94eb058e0cda74fce9f18b159ee42c91b2acf302bc634967910b24e1ab3ccc69015e1d04691967790b2222ab3ac7bd0dd553ae42e833898d331a4b235491abba4e245168f6d811e505273ad62d005639d274fcbbd188a314c5b48bd51d3e2e8a634c83d015d186e7b68bd929222fb2132c33b066a0e8406f40af84ca1b4c30d8c690c7618d4691850d0e8a1cf4b3a94eb298a18d431d80af290755045559482815f18d43208cc50c76158c00484051216316ca5e83350732037c05785e10d061a1c306800f2c5a51dab3ac61b18d218ec31a8cd4ace721245cf4c6984ca31a430d872d1a4618c4b38c72d2b2131a66349646ac37215cacec84f18c955c64349537acda2ea2a93c85706fa373aa7ec5e7178531a61328c692c353bde1108ef6a5532124a0c4c698c36099406e86ff0c6219d469188470a2e1d1439e8c6918aa4aa4b249526a55318c433a964918aa2124a7e4c698c6219d4634964922c74aa4ace4c698c6219d48b194651092592463488572ae228a42f38ca927b5458e318867522c622c442487b72a6e59268ce8474aa6f50649a0c869169e2ecc5db8aff1711458e2b1863700e60af462e946c9b9f458c5ab4c5d913a1daa30dcc5d28ee3174a62861b04ca1cbc3948c5d2c92222c44996710dfe373c48593fb0aae444e37787689b9f224c1e5888b116623e46e784cf132e444c42691779f9a589c42b8a33124a21bcb398b4ea227314c5c391772225373e75994c309a2373c9a0806f0aba0054a9b5673974a2e2421093708c37099462e96491116224cb3896730e7e186c26794c51116224c699890b005613eca3c944510de2e9c2f88baaace7222c44996710da61d5c40a8f7b0ed6530c15e8fb502f640c2b38c50d099a132c39e8d33121651e4a5c566f90de59b62f38baaacd721bc5d75669905a126a8c4d5c3231646220b2c16508d9599e2fc8c24a9cb003ca72566580ca363c1ac56638ce2185269dd31d1a75534ea698bfaacc3145c28686710d6e17840e28e1b0c314ae66298c57189a31145b492b91745597e5ff965d8bfa2faa896d12d1785596e4378bb4acb302cc01d5275a4ea2e02b2bc3b1093541c68388bbcacab10845d2565390d23162b22c6772c8a185ab28c6872821593e00794f3142d59369bf876aac9721bc4318bbaac933174b23cf69298159160ca86baac8758d430c564181ae4cb2015c53b005558fe148963d860e0b32b1dc29b2a8500a629d8028ac732e1c1ba8bd4a0cb41945e75637870a0cd230dd4c309a2373c3b4876f2c5a01bc00a861b011e1fdaa3cc6710c3251e42f056358ce22142b19cf910c295846b1786772c221862b17c53b0ce61852aa1c76b161e550c3fb4c5d84ca3174531961b908e5044b03c4cd18b554f630c861d0d1228b2900c04d075e09ea158c8090562201223ac4751e6354f47984e4f828a01ca62ecc5d0d160994ae88e4f108a023404786d3240218642ab8195029e57bc0438767108e227473587450b621aeca084e4f8d16023c72755d18d16023c90086190aae28b43ea95ee98bb3174ae8867529421862b02c00f02925766b058072abaf1f5445855d184ca55fc62e4d7ba52221a45934a5b9af6296aa98c9c7146a27544f48a4b2ba228f27cfc1711f3d503e26f8a31198e4a029edcbab17222f0c20b91c098bb335433a8265108e211430a94c30e8a1cf4adb88b3109231749ed940f2ae1541e4658b26951305ec5444c5d992e4d04265861918ba2274afb876b2a0e01ccb0595a6aa0f01b40a48089054153f65dc8b651882313c5e88e9f173d317664b884701ba22c43f6800f0022317271fce3f0c294d06a618dcf2c5a0042714c6892a0d291624a8499074629126eaca2d29ba1a2445848e5a68207ca132c2652b5a3754472808f21d628b429a911f112634cc28b888b1c52242c33b82890c3138a613295ad11ca43ac20690311116023c51685350d162274aeb42ab8556215a472c2652b5a375437f96052bb22394a988893111654041e588b30ce645ac05b95dd02f614d488f8073132e146c16182c7057a38a43a892b1161e)) (q (ReplayFast.packedGroup 6 0x222c9a6520f9da250ac44980dd015e15e43798b991bf23b449de8f0921d61874a1586550ea20ef49ee86730ce20044428822b241e5a729dec751095a1bfc95d829307820fdc1f594f92c2a08b481cd3bb2be64ef2768cdf9173202bc06e953d02a240e4768874b223e325400887e3053208ac18682f29da340e40578df917321bcc2bc80dd0eaa145c4238ed11c565694a9e814b2b521f8c14c83c128d6104c1849458a8d71f8c47595aa9da302bc06e92bb05263b44a355039815e37e45cc86f30af2037437f87510e9e211ca9e815120721a24008822b0296580c264807303f2539a81cc4ad0c2a4aec6ea8849052622cc1e083f707d6560a5ccc6f3015e15e437f86d31bf2005481c873f0e7a013ca35968711163774912889311660f2c1fb83f91f6a4aec80194c301c6187487583bd03c2085cacf969d075a04e4a58940127aa28c44cd8cc71732388caad56878de61b4c6fc90390e7e51aca15560797fe576e3008b48aba33024ad8c5f117c551ae05795d128d61a2433a889f2a5b5264b4f546b8c2a4aec5168293012239aa81cc0af1bf21b4c379903928564f7444983f7257619cc33886772d354aee30a86190aae052c0395113973610845e65039815e37e436986f30af20374a9e884702a240e430a86890cea50d4008822b2c0e1d5a81cd53d0296211c42486d30dfe155c6ea8a2d00e622cc04882931cd60f043a283cb07ee0faca6194d918ca215c5158a311ae6331c81c92ba9bf302bca578f0924922894ad88a350d0a19d46a649f1ab1601ca379c0af01ba1bcc75982f713e2444c6fc829f002205441e451138e661cd4aed4df98de602bc06e8df90dde224c989876907f2155c039503f815e562c98b4df98de627c46fc8739223e444a6fcc6f3108a4d344f880af0af2037425686ff1bf21bbc9ec876b0aae1034309829700e6171c0bd83c29bf3336451a89f5003627544f38a3906ee40fc56549f18de602bc06e89f10dde3f024f8c6f3015e0bdc42688450e5a1cbc02787291d6615e46fc90d511164f741f783f707f20eb498b80730d5619c433b84cf29d24ce49238a590bd227c26fcc6f3015e0bdc4228eb301ba37e49ec85570c260f0c1e482bd00e605ec9d281a52a594f6692491429bf31bcc0578df9262d1bcea3580af0de61cccada911f21d61bfc2bc873509aa492442293d909a601c410a967b0d0619cca085591989230cc5bf8b61173607bc4cc53d9895a28d44fa808913ce27540f783770d9227f451888571166523c31288948de751ac05780dd27b24e240a88153108a53c437987392b6a56441178673002259ec14c826b2d411bce9c4814b0eb21324039829307820b1c37994e6a7b351ac057857909ae135420680710e7249248758615042a2114a7893d92cf750d411c8010ab6321ac513546b815e51ac9c484cf029601cc422942b2b170fdc44954e785260782a35c72d0e5e013c057884d0e521b4c2bc84d1298601bc924861d0c2a038c422884b0de650ac445889327ba23e435583bd075a04e40f089f114b217a45335439964a2b7461d8b69170e26ac5d153c5987e22dc62253b584b60bca96ed5b116cd483e13582f2a07f1dec81f8a2a97332f2c2108b9894cb0a7c1e44579815e03742bc8a650ac617049668f1fa4723c7c8844a658af2171c06993b5015e29949078d9701ba4b74ada883d10823e1453280af0af2365c90780dd0b8e4b7488f883d28714b7606980db107a4b729dac57914ca45ac06980db01ba20f492680af241e365c96e911f09a656d4875855d0ce6450c008829907820fa4b3d52dd899248e403992dd2285483e36984cf10ba48ea634c3e91c492996057857901ba49342e380db01a6299463484c90c0931a691c807307820a4c51a920f146d29962bc85c701a6036c92680af1b2e03745328c69276a1ccc88f84d32b6a43acb31855d278a462451a53c58ce65a8c008882b061e46ca9dac0dd015e15e46cb8c690b8e299406993c5223e1d64ada90eb0ce651ac9da8a16a8d707ec1179434a78b31a42e380d301b64934264923900e60f04149884b146a27c42fa8a6698d3171c53280d3249a31a49e2911f0eaa0134ada90eb2cc619cca7381fb00220a64115830d07820cc413d53c58b8e31a406d851709924f1491c80732b160f02634ca6501a6036c3a784c9247201cc1e082970526450c33a94ae94cb034c06d84cf247201cc1e08297052628e44328a248af302bc06e85790ac633ac69192390da614343a083c107860cec19a953902a6183c3f780df02420a4ca354579815e03746348a650af13e6661c88651865343e52c8a370bc6299a532d2491b2e20f4a1c91428af329942bc8f2e95f730dca2e8bf28af3343c26a8a6509ae01c403780af1b2e037463492492d2e5a1cb4c8afb07d20f042bc8089054515e61f483c1249207742bc4afb8e721ccc25686ff064224147cc95b70ce65a8c4ea8a2513ce006c57d8a4aad47004411c82992d431bbc1795699acc6580ab43c0af01ba31a48894a65815e365c06e8c6924925a1c532923d2d3250aaaccd59918915a7e00894351f660b8441b569d802208dca1a5699ad0e3352b49ca350112022c0439143108e540ab43cd0f015e365ca2f80dd18d24924b319687278a5a4ca154f99a4223e6462b5693a47a53bab43c0af01ba31a4b4b8d0f1b2e) (ReplayFast.packedGroup 6 0x5a8e4d58b9ead4348b4a3b569fad3e5a6c1a685632d3a196c0bf860f01ba0f0ca36569fad3619d4a15569d869a18ecb4d969d108e50aab4ec34d2cee18c4a56569bacee0d34306962d2c9a5a1c62d9677069a1834b16964d2d0e52b2b3bc34d0c1e158c06e922d015d1d6614983c8869b1d64b3b834cad331d3430d56878d061a1c009564d8ce619dc009563d97f2302c2f48b42ac770fa41cd94f4869b0d3425386f313821d62b01c8632d01548e16183c0a9eb0f0416f84949f3f4baca7a80729f3b3e7c7ce48d3aa46316461788d317a957f65ff8beb0bca41caaf9c8410c352cde59b95f18bca2cce2f48b32966f2f642ff8b36abd358b4a1555d388260f023acc34d094e1d6430a4f899f12574a977d2ef0d6d570e166931f105a1aea3acc34d094e005c3ac95c30c3a43ac7c488929ed73dac5eb55c3869a129c3ac86f328d956a69a28c572a6b313c4628bd0a68b555c9a253b393e2315c5e888c7185527c64f888c1117e2f1a4f8cc2f11b22f523acc34d094e18740a593b32b5243ac06e87590d12004c42292e10e9e1d4425e807307ee0c1444a88a327691d669d9953527ba4ecc06e834d094e1bcc4f8861d029656a425e953511260ef497393cf1b2e005c07190eb0ce619c4009947b28021d3c3ac823311161aac37782f304ea09dc30081392b85579e5b981ef16a94b9e44984c325cd54d61a684a727661bcc4f884bd09864894a9a94052b5721ac8ac49f1869a129c30e814b13e24ecaad4c4c513e1516697583c0a7670d349d986850cea56a4a2c9603097e579aa2cc34d094e18740a593b30d0a19d48758689002652644228c5b2b521f8c25f84c30eaa01cc1829458ab531304a0855a587d653d6147963ca9632e7c2108bd0a91f17e42fe8bdca76b0a3c9da82cc98ef31dc1b4836d16a14f662f88bc2a7670d3425386f32855483e14783c0a07f15fc2c688369eab179c5ff46f3a1d600acb168012869b0d34b3b86f29bf32f8c60485eb184d1bce1a6883d0de650aa5cccc090bd22d02379c34d015e1bcc6fc8cd90c2a186498b8151077a0b1c41e8557114a14ec0578b992cf658ea5ccc557114a14ec0448b990ed537e61a696770de602bc9d98df901ba02bc2bc85570c26103497585c71da305ec8e74df981ba02bc1a685790e824ecca6185570c260f249758297239e05ec4bd46f3815e037444986f31eaa4c5a5ccc7f729ea1cac88f46f3869a20f406e80af1e964f621a6c0af01ba0d343798df917323b4498b903f07d611da768c8b3111638a69a6867525552e664598895269a2e6445886150ece0f026fcc6f3069a02bc06e8df91c52186498b903f077a0faca2b92109c530374057834d0de637e471493b31166155c206862525d6484433a92ae9c530374057834d0de637e4459888b241e4ecc908855725d537e64598f4b112a2e6466c9317146a28e414b88b528ae289a5cccf4b296249248758a3514720224465948f0cea28da379c34d015e03745cc86f32766155c97495a52b0e19d463896928de71bcc6fc80dd015e0d345cc95a5005638a4924968b0ed219d445188952d2538a606e80af29622e626fcc0af069a3b446fc958d0aae4eca6fcced101ba02bc1a68b992b4a38a437985790dfe1d5428b8df8ab4b48f43098a64ab3f266451e4df9895a4ecc2ab92e92b3e1f54638876b1bf20a5c1f68072ab3f4ecc30983c9052e0a743b3807307da05ec6fc95f129d13b461a680af01ba3d2c5cc834d015e037444993d90faa52c43b44e2997320d3437980af01ba00ac714873f0e8a3b449d9855725d2560cac3d3b30c2629941e48297053a01cc0bd91432bfa53a2768d5832a8538a63698b99069a02bc06e8ed121aa38a439e9587053e3cac0f05587ab064f66a5893d8ab071a14aadc675282138a61a68ed100561b4c5cc86f3015e03743ab84cd1c52550eb4594b18c260f0a768cb99069a02bc06e8ed10e7a4ecc2ab94c32766184c1e48297208201ca9d9c61d077a1dba907c02b015e1f5433a876b29320a5c9d0889f07da5932768c6d317320d3437980af01ba1d5c28b84cd09964ba40158e292d16184c532802b07920a5c14e807307da4ea40bb817b120a1afc7c295fd0d2938a63458c711da238a2638c68b02a6333ca744b99869a1bcc057857901ba12b430a8619262e40fc2ab853b052e2e64907958d07820a5c0a88cd907d60b1caa18151198600448558095218e212400d8c712c1a33a4640520f973215e41a680af262e0a5c30c81510c2a14ec37980dd095a1bfc1e08cd907d60b1c6fc8ed19f823ecc0084df9946a27d44f389e913aa52ec0f795e897330d3405786f30da62e6439f87450c2a14ec30c8151262e0a5c3b58b0f19b2408cb0a95432156285c42393b297330d3405786150a7618640a89317052e1dac58786d3207e336437994e7146a28e45cc84cd0e7a2964aa185f9113a56dc51b4b9981121dac3ab87d52b0d0d361a688b3111652c21a6d20f1bf22e6405780dd069a3c2430e90eb29623b443a584d5112618941de9225102a20aca9e959f002154f611582f29da352c4057834d1e1218740a586f31da22e642bc86ff0eaa224c25683f707de01cc2649451280252ec5158d7110d630cc5bf8e5b16c152c6768942a869b3b440578df901ba4aec149834d07814ef69fa88652b21483e768920f1166))) (q (q (ReplayFast.packedGroup 6 0x15e41a68563047a3e3481f84d7002e103439b8cff0c3e18dca854f8d8af23e3442390392a0a55c4a70503981ba0d342b18579047a135c39b8cff22da3e34423863700e6103430f801728be12b437f81512b0255fc3a8964900e640e491c9585840a4f5a81cc84908ee541481c8f3aaaff5a9c47480130fc622c27c6c34d0ac615e411e84d70e6e33fc31b840d0c3e005ca2f916d0b6a0554a8d808f032a1af47c68f7b2d1516d61a685630af208f439b8cff0c6e01cc206958c847b16d441e834d0ac61cdc2bc823d2cf2129c2da903f002e187c0b9950b82aa023cb459476a56f216495b45b5869a16d431a857918b60d3411e9679094e16d43208737094a546aa64cfa320e152b65da886b177916d611e9679098215e42da88472a0a55c4a6a4af796ae301c7288b908b6b08f4b3c84a70e6e187c00b834d02e605540478579094a2bdcb4585b529b23e56ab8950495ef08f4b3c84a70e6e187c00b834d02e605540ca85790ac6196c25286d31f2a2bdc6429417902e1af27cac61f0b6a3e36a82957127c116d60b98e1b0bc108f6a0b883d069a03747c68cc5262603741a68f8d198a470c30894170b6a3e342bc85170a1a0d3466283f70e6e158c06e8cd30782163c147823c8b6b3e341a68cc5282e18d47ca85790e6e158c06e94c309a216d4252861f02a20fdc6699495a92a0f027c6d4170af20d342b180dd108e3e34a5694c90cb552b631b93bd00e53e36a8288651f1a3022a0bc5790e6e0d342b194170e82530c30f817300e65604a1583f710b24222a4cd23904c9505e7ca86d30af21cdc1a6856301ba526466286410c6a0fdc844890b1f3e542c2868517277a1954a56823d89823a54a0b874509821b4c42796a9047a539aa85d4c309a216d4ac084a50caa187c2c78151002552661a6856301ba526403994c9829648b2a56cdf90b1d526606e96a50699505ea0b81510eb2021aa0bd0ab002253229f7cbfd0bfa2fa27cac5790e6e0d342b180dd0e7e1cf49f794c309a200642528849245a5a9c120817302a2004c03987e306123e529f7c6d30af21cdc1a685630e7a530c26884a50c3e05cc0a8807327de0fdc8448829102a525498f53ef8af20d342b1873d29861cdc30f81732b1a01ca7c6d45b189122962d293c68af315e441e8737069a229431d863d1f1a02bc00b84a70c3e0554047968c9f1b0d3431d80dd1f1933be2f58a16914b0d3431d942b0af21cec3a3911f0e6e187c1a685630e922294318863b259a170406e8c85196a58b4ac087d710320af415d8013032a4fbc19d88d3282d15e61a686310c764b342b180dd095a1bfc677957f295a1d3c25f80af0af252648e181532d260a4c1e092eb10925612a56ccef069a211c31894ad2a155aae6078be91b4e310ab53c7e1116220a42c7550b99de0374424834d0ac655fc4238631259a170431e80af09a648b428d851702a605449cc950b039a5482a85d46b2a165454855557f99de0d34318957ea9334b34b53958099df0d3431d80dd19de5aac3a784bf29315ab61159614ad570d3431d92cd01ba131c05796a5a8564ef66fc958099df0d3431d92cd0c7a1cdc2b196a519de45b49de84a72a365636ac0942aaa5b2f8c3018c26a92b0a3ca4a53bdad4a1cdc1a6856319de213c31d863126424b3406e84ad0dfe02bc2bc958d076a48b40a986112d52560414983c107964ef2677d6a5069a18c431d92cd0e6e158c06e86d30e7e131c057884f2d4e187c0a981512d520a4c0f08cef0486241c048952cad5300fc01d85e0ad4f184491656a5869a18c4a56834d0c760374a4cc0af1f1b50ac9668297259a1dbc6fcc611238533be18a92eb05991cde1a6856319de3e346fc872b0e6e13626fcccef107a0d342b18cef1f1a40fc6fc80dd2d3a5a9426c84d70e9a5262b52ccef1bf20d342b18f8d207e5a7406e86d30e865264883569d919e375caaf5499803222cc30686350c6e19cc352964d277201ccb4586552d3940fe39d874709b13e366fc8cef069a18ec318903f10823e3281fc731108a233a7c6ccef107a0d34318863b259a37e44598cef0c1a037446988cf1f1a0c5481f94990d2a547c0cd87f9294612626fcccef108237e2b47cc4516d231345ea8ba3177a523466d8ef6a8074bac1e24df999de20f4a018cef069a183c2b180dd1bf2331431a863b1f1a5a3c26c874d0e6e55dc8e18dd72cb7596c42c8008acb7596caae4dd791e6375ab47c34d1bf218d431d8cef2bd31d0430d4df9a80633bc1a685632d1e57a47c68df909b21cdcabb942a9bf333bc41f8df8a7df126442f84929bf357a41a692cd2d4a12fca018f912d4e4fbc4328df8ad4b0d3430780dd2d495a9e1a6860d190a1db414b80aeabd35a3c1a6860d2b4657a4b26568fa80633bc1a6860d0e565a3c7c8876928555a968e180aead1f33bc3959403069a1834b47569d860e210c24c8241057a0bcaa01ccef107a21041a68cef0e76158c3a384d90c76183c06e9403245a51b2a01c34d19de1cec2b1874709b218c496685c10e92013c4528cb500520a5c15d8695034a066c09894eb28055a6e5d38b5317c22e3477b8bbe99df5a6cb4e868519dd523e4358c269ed7523c7b55487917a521ab4fc8d5179d5a1e307922cacef37749d94cef81ba0d34307969f198a59dcb4e968728ee0fdc677569d869a5a7c31a969d18b5) (ReplayFast.packedGroup 6 0x2e1c7028745040e52a4662884f112639bc5d14e0584b6315c16d80af0dbe4ea42ee8c5327061d5c54f92b9109e304470293dd198a0b1c84483c10866242a702d1291ea9096e2ee82db015e1b7c12d8e050e8a07f41038be7198a222c9ee889307f201cca778a3519b24d7c33894d29c0b096c6248c4105b602bc36f93a90bba195437f8757153e555c9ee8cc5058e080484492511216381451a555796ca4ea454f8b830c6a222c44988f907f20fdc1908bd1225e01cc106899b0b4e076c5cf85690a5a550c761c447088a004212dc5dd05b6096c4598ddb2aad096e16d80af0dbe4ea40f185dd0dfe3b0c3a281fd040e096c1378cc511164f7444983cb07f201cca779587077618649af95aaab0f561c66c935f0ce22144b598358ab0f022c043808913ea5994acf54efad4e14c435391929d870b6c05786df2752177432a86ff0eae2a7c761820103b6331444593dd112623e41e583f91f9a0c8403988570b4e28cc2b489250a5a550c20a886b2966311c9b88b609d871b7c9d48a9f041a0b1c449908924a218d44858a6f1c0b2a7c10682c724a2323c1978437086a004a2eec5dd05b6489462b873d299d17762ee9400933708847028ec28bbb1cfc05782db0dbe4ea454f92251bba4ecc39e804f0dfe53bc00a820103b6331444588931052205441583cb07f201cc2b4852d2a8610541dd8619034e1a5442785dd075a170c833899b287d550e1e482f302a20042a77c73f05b602bc36f93a9244a1cf410682c711264eb631d8f6aa753365c1058cc4a70318441e3432f841a0b1c70442db815e0cbca1593ad27520b6cb5b8a27270200a4aa19421034e4d229d4d3a90052550ca1081a72d454eb691e829f2d6a14d429d876b040201cc3fb814b284229929d4d6b7270228d216dd42b065e02bc16d86df0412082c10187572d6e4eb4014968b0a6a183491c8073246226449d494e91f0a44a4a7753adad6e4e0498b96910116021c0449513259a14d49d6865a85b750ac19782db0052550ca1081a72745550e014968b0a7a183429a95872a850b6ea15832f015e1bfc16d8a31198e3c6c4318c430f7a1b9c10b96b727025a4451c85350a760a7cb5c81e085b70cbc9a686ff10ae50ac05796b727025a4429d86df2d7608040fe9317259a544c16d93d4ad7727d404380892d520ddca72874513a95ae6100876b262e01cc3fb942123194e060a9965119b2187cabc94210a6a14ec0399381001d5ade29e84ab0ed2162cb4556b5a47a0a7c0f0853b0ed60bbc3fb56b381f211d2b58d2cd0b955abe61385ed18115aae27584aaad4f186430a814b0a6201cab52cc4b1cca3142b28c15319b2470c1e1861f259a544c0bf964f8ab2196ab18d2cd0b85373ea8986b8991f323c0454acf815e1b7a1a6c3eb1e56539a197c0af0e7e1cf4a15968d23c60cbc9a4834d0cee59421a6d68d23c64d240a8834d0dbe082c10186190c3e14d429e8073245a4e04513434dad1a478c9a48151159e29941a64acf882a111c21b921128490d3636f8a9f069a0832197cdcf2856478c39e873f015e2b3c36f8203047e593c0d381a50d0e26441979630ac9f478cb4680132c9d4de61cc9378959f478cb468acf0ede184c9d181a70791373ea1591e32d1a1cfc0578dcf2d460544b5286df0416080c30c861f24f64b3429a853d245a196c51a938183464e02b52d68d23c65a8c0a886190c3e14d436f8a9f2d4a01cc0bf83c6ad4b0b1c1e356a3801e42aa6e7d42b0e7a02bc6e786df04164c5cb49d2cd2a263daa9c0c17d0169373ea1591e32d1a1cf46e79321116a2fa459381511a6e17f45fe4dcfa8561cf439f80af0dfe4e046e754e58022004ca724dcf8dbe59e4b498dcead3b544c98b5693953e1dac3db8a31198e218cb5553818e7a1cfc0578acf2d1a32d43b584fb0bc24e749c051e38fb2478aa89c6332a255a3629d87d70ed159e6a4a8c6c9b9f373c42b948906ee2dcab38c381168d40fe00a815319b2034c81f863904164422b2dc20b0dbd563663c8604aaff470c9665553858e4b32a85c0af292b18c42e1543d8a6e022a977c537002538de0388e369e073c0c9bf503f8c3e156491c8f8d87860f1c17482a29d5b071c9774df9a30601ca642d52728791cde6218b6718aa2f4c5d0837d21b516d616384128af328f44f48a352aca27521a6c2c7078902be11e883f047a211405740dd8026054430f40af869a02bc31d86351e5e08f2057c23d01ba02bc2da947681bb0d3406e8579259a37e42bc834d2b1a4b322bcc579069a158c11e8737081a212c67f95050c6e01ccac0886329b515e61a685790c6259c411e4579847a1cb439b834d0ac6530c30f81730af2212caa945b58dde32122bcc0732b02212ca8294d510ca456211ecf8d107a16d47c68dd70e6e15e41a68563047a136426b874d207e103430f86350c82005cb4e8ead02aa023cb45965aa76b50c461d4ead869a3e342da8ead19893e362bc834d0b6a18d466a8f8ca2db22cc4464f8d8af208f4206834d0ac61cdc2da86350c8245b47c6951b18b53e362bc823d081a0d342b184d70e6e16d430f8cc528be45b406e83f72b0205447c687510caa163c009830527693e362bc823d081a0d342b184d70e6e16d430f8151198a0fdca2f916d01ba3e34446503995aa2c746208b652d4630da7c6c815292916d67c6883d0b6a)) (q (ReplayFast.packedGroup 6 0x11420c8ca2a90709bc62b81ed1b0a096c6a387a70da21ea4a12910917fe0354aed517784de2f546a58c5316d20bfc62b8c45189a1ee437f8b87259228c475888070ee6096ca3b4d4b84de315c6a581ec9cdf5b54b6b4d4b8e7a2fac68994cc84df07b413788b31bb64ecc68993452a6909be6a595c11b0a07b4b6987930dbe39bc6a5917703fa081c138826f253e331429a90d511164fec039890b02f605dca4185cb109e04e423a54838a6a01cc0b88cc52c8545de6c281ed2da61e4c36f8e6f1a961bfc3ab917729060ffcb6bc20b198a4352a41c4af0f262a7c3b7853527f618eca4151778f265b041e582c7198a222c48591292daa55048bb884f2cdd5b5616387930406265c29a929eada7352ca3b56d187060ffc19a86d12d9f082c6628892ad971bfcb6556cd90de2ea2b65c84f2a4e44b2b64cf6b2d8f18ec2e1500d988e309c8068804ad8b598c61556c19126422431a890a9a9739bc0f68d8504b61e4c6a387a70da21ea40a5864107f242246a5800b284a48ec6ad91bf01aa11eca21890b243a116c4278474a43b19dc30c4d4b83da096c6a383f90c82052c73787930f521dcc37f96c10e8a352c1e383c305d2111c90e90050021352ea008d4b2d8721ac61e4d4b938621ac6238be316fe2e6c1b18857123a28c42cb8cc703a2369c6a58c08ad8307b412d8d47029639bc3c987730dfe50044e196c114aa3f3442b8a311d6221aca598c471c762d82b60c9c327aa52b65188cc710d62d845cd8e51187939be0f68d850f3a096c73794ad0dbe082c1018cc5253e435429a8996a95b07b43ce825b10de52b2737c1ed0f3a096c6c294770f3a1b7c737888b21120b1c6624d138f3a18d4689540f90d22ef20f6c1ed281e5072b5fc6710bc15af630f81731fd55aee07c803aa27b44f460556b998b631e456f545ba8b63022b59cba70bfa2ea2b58c1730c3d5a4e3f785caaccb2de41b18b94971b2dc41b18b8cab572dcc1b18b8eaaaf213c95e54b1a72a2d22a12c0db2d61503e0f69426a3b34c8490888b51d5b2fa430485f10bfa2d1c6078bfd0ce218c4756519396e217c45ba50ab8c6249326c2c6cf0479152e3048b48876317f45ff41ed8dfe096c3b986d121564d34a1587951fd61e5c0ae814b076207b44278d8523261d142b89557079653e47e694bb145628c45198a3b1ae63ac4492940f164a2a3c56e8c4518b22da45ea8b8718a6220476582ff26e2152c403846d15ce0b743df91d8a81f28c4758886318862d9c5e98c5105fe1ef44035193909e53e48c994449b0b4bac6c2519390c651322b8c63d2a26316a1d8c14b247254e4aab41ed84b650ac7f587970f2a42ac36791930e8a53e40a5815d269a1dcc37f93d5145628c45148a3b1ae63ac452183b11206503ca588b25151e2b7462c8b6917aa50945c38ba318a60bfc1ef8e7b1d96107c20e880703da15c42a58cbc92074bacaab43b1a69a4f545158a3b0c4205fc31e95131206503cacf9425082a0ec48c682df0635567e4319466a81f503c4318ba10e6e10845e95193a32653e2ac3c86318ad464e0a586ff23264bacb4995578c3a53a63b283c6a3274d343b98c65232653a498b85c3085153a63b9934d18ca464c42b8a29148652c6a1e865d262d50f678d886318862e845e987bd2545464e42b8a2b14761884a899193281f31645ea8a5f170d464e4318c4317d2314461687bd2325327e1f58c9ea77b156c2b38614a327165c48e50ab84b61e2ca1543b1892a12640e083b09fe752c462b4f038c4e30ba416d2cd0c311bd622684490896003c16d459f8296104a2bec57d0e7a1cfc12d80af0dfe1b7c2cf82030dea112c2248439089a20b464ad4e919b120b664a8ff28deb02bc36f859f0406082c2be873d04b61bd491c83e91e0620a42b4882d113e1862416d2390a5a0fa4101815302a20ef44164f0384b642ac1e48f030aaa1872855c15302a20ef464a882d90921cf439f86ff04823fcc3f1808905e614c441691929fe7004c5939213012a42ac8568085142e211c466950f281e299a37acf8d0782054c0a582a3192a01cc04485310956211c27f459f815e1b7c2be873f04b62a7ca1e820d0b3e1bd447585b5029622841e446f5841a005454f8ff30896112421c83bb05b60c6437a87e10af620da7f9c1db0792052c0a885b5277a00443448ff2a77b1f8c18782f28b3f4ef42cf543d8e7e2a7c12d82c7040249448d68c9507820b6e20a844b0872113416d4c95a87a325216dd213012a42ac8568b27010a0db416d54ef933e477aa69c011054515f639e825b0afa23a4aa3541397d2137c60753bd91420f022bec57d29b14bee3f088369fe71f84458457d815e1b7c39e857d04165a4a2bec73f04b62a7c9de857d041a4b342cf817f130a01cc21c855f079251ac307815125f622c22cfc3c70782052c2258439286601cc18c87e10b3e20da2bec73f153e096c16082c7040238dc92891ad1c1210542258439089a15f495785788afb004c3f08537106e15f47f953bd8e7e2a7ca8982c1058e49448d68fcb078210542258439089a355c59390ad012a021490982db919a436a12dc0af05b6096c36f93a90bba39bcb5b93bd198a43541fc80730a6a4924b4853bd858e55e49de90d49cdf1cfc40a8e05953e1daa2eed4131115096e12d8c570bba314c9c182db015e1bfc36f81e32752) (q (ReplayFast.packedGroup 6 0x1f2e3e584e50dc9388621a84372d45154622384452d450f569288a34856f07b41ea8551056e1e3495c42b78aa207b43aa83d5056e579c710863b2906436c72494fc9c4307b42a892b895cf4b3498b49038a7a5aaa2a8c3d5056e154431d878d194515460f6875507aa0adcaf387fb0dfe15443b98791103a207c4c392cd1c4259c44818b5f16fa0ddc8e54903ace22aac96687730dfe5b444818ae7297633a472b56d196da2bcc5a749038296240ab38d2cd2ccf036c2e34e218d7e05d48b545518aa25b8a6e5c607167d15461ea82b72a1602bc0f687552bce1fec37f8ae708be509c437886315162c845b38e21170a4b741bb8af310ae28ac6b88d7321664b5419483250aa2059c6e54e2198f259c47105643a5d65baa573c75b10c6469c5458b2116ce2f4cb0b8b8525ba2b9ab0bcc792c2d579e3c785350b52132431c8568ab27181c570545d8c0e2cba812c099013611aa15bc3d5056e2fd4b7194832ccd0ade0f683d50eaa0adc8128bf329065172724d2e91c9153f65558bb0a04b520c8129592a703003c8565025a9061e34057924310f21d6c3fd886f2dca2bf45348ba927022dccaf396e715cf2bcc1be8b17145635c46b9832515ce42cc1ee855120494e063c6899721b62a446628815052e4e0496753b78ada1b92921c78d0a6a16a431f8568a2635bac98993b6a1b7265c44942b783da4ae415b94089c435b44921841521b62e8216ac5f9178d0adeacf81ed07aa1d542d696e1056e0d6c1be836d06ee0e0489882d50ce219dc3398e20a2632f045b98b3512024c740e39203093a0c54a894e21a9fa24042f3847517222dd499c81c708764c7424b42d585aa28c466388630b5a5b845e98e2117090b562d696e12db644c215bc3d503da1d542d696e10dfe0b5433886770ce656cc15b96429bf3261c6fc56d1a63a5b446495643a84e218c5e98b2712024bac7aec7d9061e10d47ae8498ab672bf42f38b00856f1fec793845f10ae28c466396c1145635c46c5875b284e218c15b8b27170a0a7491c95b30782436c2228ba085ab07b437f885714662494518892107aa1d54b2196e91e4e1bfc42b8a31198e5b045158d711b1616b4b70886317a63884b6c8b850f6e0b52b76d2392dd70f0cb68c3c102965b52b21c5ad2dc21bfcb689642add33c9c37f885708be28c466396c1145635c46c585ad2dc21d6c3fd8863056e2e14ad990db1742213ca315593ab262d52b73cddd17815b962fc91a790de469ab71c86318855b863c780af2da55b7e80a93f2adbb2bf42fc8b08a2632f0489885e728515b6e2d689012db24e5435e87d70fb206fc8fa4e218dfe240498e96d90f6e20643eb87d91ca22c9c5d081bf1c4156ce20a95b324720f047a583c3052e083c3f7833a8aa7154c36256d18136025c37f906904a6078c1108aed2da24fa457a56d181360264b68846aadb316b448096d70f22460ab6bc073038a373a921d31d0866490c1e096d5852e01cab69c78f0a6a18cc2b456d18136026420a841b08da2bc41e583c11e960f0c14b81532a2649944db56cb909e2e3ab60c037006a1ba2b21cae906ee455aa9accc5262d520e31a93af91ea49b29c1c5350ad14ae64318c38a4671ad43c895129caf1bfc2568e57047945fe15d923287ab21ac1ea942b2246309c8bf924f8bf22fda8bfc63b261a170c40e823c8f8f213c3e3478389721e0c3625179909e2e6a891c63511ea45fa509c5650479283e31893af0b851e1e0e38d3e87ab07b43fd86ff285621e44358b15159a2a046198c3d16fe2d8457981ef06ee1dcc42b80af145635c46b986c9249e15445fb82b7179a23dc3c382a707aa33145da83ef11291e1e1bb8787142624dc062832885ab07bc1bb8857145635c436484b31462331c6b98af322464b548bc42b783de0ddc42b8a2b1ae21b2457985511462331c49082d5146624946b992b90f96283c21282b70f0e284c8298936941f0ddc49d8a0f25aa1e1a96bc3dd08d14ae60f7837710ae28ac6b886c9096628c46638d7315e6448c5739179a5ae45e4194524f8c76172c44980b7249d0cb606283dd065938060ca8ddb82da07226a5c8f5242d339e40e8ca3815e170a594c631242d1f1e2f38c088b2f16b49ca426f89d600fa12dc37d06fe2ca210fcbb30f8e2ed20f6c1ed04de315c10f88b32706376c6298d132765087e13781ed1b0a087c6ed88f90b2e1e4c12d86df1cde557410381fd198a4a7c29a93fa8b2f07b410f859707fe380413781ed043e165cb688ddd2571165e13781ed043e376c47c8c2f18ae165caae8745202d165e1378c5703da087c6ee8c53188a31343dc8ddb11f230bc37f825b0ee6351c0a58a55257252943a2891d0b2e2faa10fc26f18ae31140f68d8517aa352c629821f0f26096c36f8bbd03c639bc5c392c919ce37ea10fc26f18ae07b46c2821f0e8a2fac65182090dbe351c3d49425076145de06985ca994709bc10f874517d631146268d4b18a61ee462b9639288a51dc1378c5703da1bfc12d87731a8e2474320814b0b2e18643388c2e843f09bc6a58c53189a315c0f68d850dfe45dca41968f043e351c3d4884f284a10667aa8c10843f09bc6a58c53188a1ee45ea8b6929062ef43ab850318ae2b7459281ed0dfe5b041e589970a8e18fc445890b0d3244a4b658a3114663ac46638925149a087c73293710ada) (ReplayFast.packedGroup 6 0x315c67383eb23ff544c54651238e965972673c2b719cd283e15b83b118ae0fa48918c69169247fcb94938f141e442a9c7cc570c122faa8ffc63122153c0e78183c6a2470ec415b8c5717fe179c3008c1116924e3c5464ce798ae339c5465045841e07749f74ce799ce536a6ccc5ad0c0252c21d8c2b7076247fc6cc904511665cec9d95045856e07b461d83b123fe36641e58c570dfe448c5c39639208a215c1558b69145602dc6b88e570b961d2cb2f5123856e0ec48ff8d99132e1e8c05785c307620adc8919406ae875d0c44757418c7642c28ffc3b12e7e0adc61791ff2e8237d4ba1c81d11255d068588c56ae7f23d4718564f9b2e207491051ff856e366662b863b0c6a50121d8c2b703da30ec6228c59076228fcb278f6918b20f2c4328c4d18ae36645738791058e0b0c1f896d3170e58e48ff8c5724221bfc42b8a2b1ae631644328c4d15ce1e44b6980710c62241c1558325016e07bc5b4874b1e06187c29d85af106e1edc3ec93932692443c10b94e7010d3c0e30881532bf6289a6cccc5924220f2c4328c4d18ae2ffc6cc973f0ee60b2c440969d1e055cfe62c8865189a49948ffccd9144e47fcb834d9998b20f2c4328c4d02fe261cb69973f2472156491e8d99144d5cfe37f8b872c72215c5158d730bfa0c945f581ef0e962da2b27c2b718b23da415b964f18b205acb94ccd924ca289c14f8f4b078e067c0a589872e0d593e62c8c5729b621a4b278bbc876348440f682b71876315c37f891f283e215c3a5963917d65ca41d8564f99ce30bcb27879115ce42c2b27cce72da6593cb8394f7144e14ec6cc564f82a2593c4169739852e0f1ab27c15107860f1c0d1829f144e02d430f817d2c9d53deb839349144e0a749284ce78c6e544c4c38ce7052e1f5c3ec934902a20f1a673c2972da6415c9288a26856f0adc67394f71bba22cc9d997392b815cf631a973b91165bd640f96f51b055ce631a9220ae371b246968e7a9c43052c30e85851c4141460d390509c4338841e1570985d20f0aa7bcce729ed5be62649494acef0af465d4ead8a5a15a4406858e9b3b0c5cb70971b1b3a5be403381c51c9201ca673c2b71166339c75695cf8c76518e6fa9385a4da222c6c18ee102e24e12756cce7056e22d4459932124223ab43188b290b5a19c435f8c0f038e5722673c2b728c659dca318ddd19cd4be60e392f899cf339c33882b7118244b2a31d46319cf0adcae796772b9e339c15b88b32e72222c40f97091b055ce645987a511155cde0b88618ab9f0adc45a92112642573c3a58eacae6b37f451555cf856e07b49908ce71166485c3aa4ce7856e573c673571980264692673cce728c70adc45a932117fa19c4a3151d9a5d610d424c4ce7856e573c67391d9056d339e15b8ce72b9f18d4b3b53ad802a037a724c397040a09ea673c2b7116a4c849088bfd0b5a4e543008b469483573c2e142b79c9250047248a41056e4eb4a3b874b2e3218ec6739220ad9321ac5f154838bfa2bf29d6c2b70e9629049d696c9056e1d2c724948303da29049d6959b0b855b26b648f6aa90729040f682b70e964eb4a41972da2421852a41c74b1ed623d49104e499482520cb968e492b815cb615b948314825704b9695349c931e3405797331c9201bc0389383102e4e82b99ccc50c1a5602b98c0b705555cbe9748894a75b18d49d6572d86261e34b6983f72e2d520e52082b70f1a02bc3a59482ad9323d422b5483a9065b22520d42b148253dab90ca4713f65c82520ca41284d5cae4378b6cae4f18c4b31911f292953b65bc902f86c640ba520ca412e4e218ca7650398a7a5c140a5863d0c39290681c81ed056e1d2c31885c3047a447c5208986ae5327ec72b958cae4f0adc3a5972590c62fa2b91ca2b1ae25c8672b9494ae3f10ccb215039a07253dab8ec84f2b555c6eb708317072e240498e8494adc316acb7057199ed619c47b9536d819a4db2052ce1b014a1782919c81f24655c5e14b92512e0628d2b8ac1bd28295636a4a958cae270fc4b005711803a089ab87cbbf0bfa2f02b86d6a71449064e0c98944ae1721ac5bf5709aa261aec0b68618ad274b3441686150a6a5a4ab83d68d2e0e004299ec01926793fce7f98a589497292c04297078fb257da6cec9011b395c1629e84ab1c723ec2b32c869175d552642b9549171a180cb32570383f20a5416657018746071c24e56ff8a7a2a8ab7ed6a901963a12b7dc86917655be648081bf1b395bde4348ba6adeb05dc35d56f38a6a48f2b77c53502fa01ca887d651221e003ab69c53d2d1a478c06e4a85950a01ca9f7d2570a6a1dba92bd25700e540e615b874b10c64fba7f9c5fd142d0f562d596d2856f0adc1ea96ef0f1a5002652c997111d0f5615b94012dde02bc15b81ed0eaa490c1ea863b1126172c0bd886f00e60fdc5dc43d5adde377415b95c103da1d5415b96ef015e490c43c83b507aa2e0c6528ff32262069c222968d2d45329615b96ef03da1d54057924307aa2e0c1da88791fe632948984ff396ca44bc61b81ef17a22fec6208b9f1fe640e411091df133a5bc66b985bb06510f564cb90db111a331440a829720ae32d41ea56ef856e53dab74d6a32dcf05448e1882ca6b33f049ac8a34994b111c22296a30a761f5c652876cadb7054cb288d4f07921a1c14e800ea9fb48f47a5853525d5))))) (q (q (q (ReplayFast.packedGroup 6 0xec60c98c5904c207b49a694f90ea21d3c37f83b110ae0d6c2de8899170e537c1bc8b49038e01244278137182203f42f38bff0c6250ac7b4962f08664d24185849325d60faca1e489984c207b43a794f903260ec42de875111322d242fa860118222ffc3388d3a913309840f6874f29f2064c1d885bd18b21d4485584291ed23c0c8d045bda69a1bfc42b8bd5120a58e4a87941d1746555c5ff43b1832607b461d94f9145635c472b83b11822179ca4a8bfe876307b40c98c3b188a28ac6b88e5718b2098462987f10dfe3a345148ca914761a643bd934d29f21d3c3a8860b0ce20ec45c3886903e22ef42de942b120622645a4860117fe18c483a8d3691332e1c1d181c70092213c09c81371746529405b80e52c560d14155829f082a3cca2decb87151e2c945ea963907be297c155854f02d216f44f543b183da09840c98c59187631146298d710fe2078c3a883b1072e27cc7b443b183da09843a78671032630ec6b88e5718b21d444828869283a2ef41d8942a832707b495c819329f2226443193fd1b31339e61285ed180d291692680d918f2339c9664899832653e4a31826129f24d34522819326ba1bfc4318b851132215c1b19014913307b413087510e9e53e49a68a4503264d7478d86ff1132218c62187bd009228ac5188a291ae23ac46638a431cae29cc44d84db27a2509c20a851f12065b6c2c88d19228620143b9923c9133213c4318c43170a2e841b18857146228a46638ca914e6136c44c54b1ac0201ca9aed35d28c5372e6e58c24a8c7218cb0c53779852181c5a1535dab3e448e63c924d26ee38920c9c1ed03264ae2793d12317e5064e0c996e29a775be469d4193948a09849a681ed29f21d3c3a886ff10c631443de819326ba215c1ad8f271b3251942fa8631168e49340e38049170a04dc1b18ba12e4203f402481c70c62493444d93d1284e1054b178d8f061608c413d8493258e07e4975943d899258c2793c6711e4d4d7662887bd145628c45148d71198e290c72b8ea51136085c9e89427082a4d746cc85e72e462ff29aec67112065b6c8a1829f1e9653f4b0a9227262d064e1308863148a4d340f694f90e9e1d4437f865d032618c4b91885726ba2e141bc8b47038e4e1635b851729294d76b7c90ab1a762d1c2fa8d98832719741308863148a4d340f694f90ea21bfc0c9885728ca3c9e4278ba106c650f45c249ed84564d720c9c2611e4e218c6288a4503da53e43a88a311452331c6548a731d4a136c2ba9463170a064c9c2462f80c227b4317419396422b6434c860b0b9e5afc42780e51742426c1128192a8c71974a1ec39710de2eec78189f2a7e7293c13d4d3b8c6234eca4a8f032cc1426e1b183449d270a7c0f04a4584c24d340f694f90e9e1d44522946325725b8c4318c5117a630b484d8b8506ea4b245188a29198e290c6548a7309b62264a1e884f0bda366244cc65d27e65b7c44c8e930bc1426e4318c2d17a61bfca5888572a1e181c2f6835b1742426c5a354b190c630b45158d711cae585a84dcd9901b2012484d5463948a567ca7c54518bf22fca522c261120a07b4a7c874f148a5074b7192b910c631445e98b852e464b22a0ec631215645ac2e180db0a2e46ca522d4f9148a19c49c28f26948b5b8c52281ed25723c9c37f826129f24e149a694f92c3628c45148cc7148632a478d886314e62f4c5c284db06ea213cb5f943d1742039444c8344a7ef30e44348bb0a70b179c6cc52b582ea05dc19b4a45948a509a811c20512065bf491a80152bf6415c811956c948b098448281ed29f21d3c3a88a4517e63c0c770923b073a448e3008b3c948b07b413094f9269a1d443a789051e4e1bfc522885706b63b8491d8f03840a07eca8996a719b2450a770c6330b4e1ad2522c5e7148a36664318c0e948b28ac6b88e5727a20ec648183b119b21ae430c93172c5e450c0ca83f1040a4e94a218f4a876318dc31995132472081414b925127ad0ade52283c284c30adc1d8874b17d6098462b92b50c765d0c6cc88f52999366631d9384876309846ee82b703da315c1d882611b322da461d86ff17aa4ecc1be8857145635c472b96c72569366647a863528c610a2507cee11115098615b8c5704c21d2c5f594cd056e09843a58beb0762315c338943a84c30adc1d881ed18ae1d541308bbd141e3c0c61795f91b32501a81cc60718f22d22130c1ed0eaa0adc5b483b11876311462b86ff141e448c99092b527ee2e1c130837715e6579c42b877325d628c40578cc720723fdc341868729ed4fde6178c69288d4ad61d882b728a1448e50782b703da1d541d88c571e0719c460884290c62571c9014a0f83da0adc5b48c59076230ec62b8bd52422507c1be8a2b1ae235cc72b8a0f185e10a43038b4918f22e1c557c3df155d283ea4a945087630ec46ee8a0e9b33366492694469b330adcafc92cd185e315c3038b4918f203641cc8ce7a56a08f2507c2b7283a0adc0f68c57141e22cc9908ce71652536c5f54ce7856e07b41d88a0f2642315c5ff912318ae36643aa4a0f856e0ec40f68c57141e339ca5893f71e061d2c5ff8beb29a2536eb93943aa9633364b94926525d6289c9c7c78f2de53c0e62b912327ed339e50782b7076207b462b8ce717fe18c49668c2f1e064fdc3a590169e070fac3c882972da63c0a673c2b70762) (ReplayFast.packedGroup 6 0x3394b61826118ca4db40f687510e9e0ec4672942f0092064cae3877305963c2c03985652b3e58c4b0c55c784c23194485936d03da1d443a783b119ca064c024942f10de222c31f966125d21dd45da559f96fe1dd4acf96610b85319667296c303da09843a7936d0ea20ec4672942f0092064c63280af292a571c3ba8bcd16fe4b245158a311ae2331c6bb886f0b4e4ba45da536d99ca5b0c13081ed0ea21d3c0c983b119ca4db4485888d0ee650bc024888f2cc318ecacf9619ac32586e16a8bc0ac3355b4964559fa10a2dca9b6cce526da5b0c632c77303da09843a781930c6a1bfc3a883b119ca50bc02495c72ada4b64a4a8857099212fc1ad8c650f5e53c416482c5299b08b413d4ce5832607b4130874f19ca5334acf890b2b82332cb0bd2e92bf318fc445559fab3e332cae0559f8c6a02bc88a959da5d25702a66c26119ca064ca66890b29fa3264320888ea9fb22340c954cd832618d49b68c990f365334ae054f7948e29244fd8a051d6253f2a66c14b262e19cc33b96a3053a0f1a9b6c1930c6a224a672c19326da5334b0b8ce50ee63264665817702f6171caf681ed04c21d3c3a8804907621bfca7b88572b3e390c63254f7809255b2672c26119ca242c9b6888b032551e616382c304f53396b0b94cd032633943b98c99199657e2672c1ed04c21d3cb0b94cd26da1d4402483b103261bfc057911525d25254af68ce50812070c0bd813902620d6c1c880e510ae28a4654886f174a2db4a7b8b8899cb56743de82c3058e28ac5188a291ae23ac46638ca91b1645747528a73042e136c13d9479072221bc5d28b6d17562e243e584e30842339484d5617a99a4db41d8819303da09843a786ff179e2e041ba8857145635c472b96171216222c64c817b0b96518ab0bd6171996589ab0bd1152bf74ba4b1354cda6da064c13094cd1216223aa7bc421213553369b6819303da09843a78751299a5074449877329ee57e6af695bf2b8f07b4130874f0ea201241d886ff2ada567642b959d2b3d56fe06b916aab3f567c964912cab3f2dcc2f38b74aadb1ef437f8a2b146235c47588cc729fb20142c88d76a9ef070c036806f00921bfc0a59317030219c4339867701ae223c35394db06b6215c5158a311ae2331cb448d778dfe1ef472b8d76a9b704dc9238d8f088a5baaa66d41d2c4e070c036814b262e060433880d72279507664c8892a6db064c31d8cc50c6a50741fb936ca8c730a4a13c5f917f1507613081930c6a242c3208f56a6db21bc9aecbaf0bf22ea2814c79b140e0c14958876f0b0e1fda1d8c19303da09843a883b120524d74a00839707fe4db419a5029876240a4a0053fd97f617ec6155029876209840c981ed0e9e1434485928f205257029f4d6630ab658043d74d8d8a1a242c95c928e8763064c0f682610e9e1d441d883ff072e284c6c6935d2637224c785931b072e0cd413893e8a6370cd4102931b00e54fa610280730ac215942ad851f0bb218526c6c193076207b41308751072e36349ae936d872e07ec6e683ff11261e6464c879b1e2e033caee853d13693c5e0a58f1724ad4d761cb83ff2c023312781c3ff00923c0c28683ff0c7e3314441820506223924b1f93e92e060912509c8f91c610ec60c982610762284c4858e971116223c4cb931b8aca5ae2509c19303da09843a787510dfe284c855941d22d6525406d823d09924a3c44287af040a395cb1b89fd146250fa509c193076207b4130874f0ea2284c23a50d7a7ae00540a991bea05318d403790db00da44c492b931705d20a7c339867721ad284e37f839d00924ae498d89971426265c2d383f52572012431a851f0a6215a43b990292bba3a12298c52d0a62140298dc63511261dcc19a8205263640a60f182050d8e01cc4fb85a71a06147c89e90292d114a3e31a8c99015e4a3c44952b9873a03540e18f18a51f18d490f8997110a44562d393829e073c0c449502387ea365c781d49b01aa32621d8c19303da09843a787510762064c130890b0a1a3c0c80ac86b234e181c5a04f038326098448581ed0e9e1d441ce80491e06143422b888b111e1a1c78583f5132e073467a95dd02713c0e1ce863f198a265cb004e8d8b66147a286d28f243d0ec637f86350ce218641d890ab292a1434482d6bf109e02821d8c6710c6a1864b31840d07623964482884f287e028451896bf10d6331c26d8a731879241633886350c32598c4818535132e436c3cd8c990fde052419d81fb2d510ec633886350c32598c1ce83b128ee0fd46cb814b066a156c2dec20500e50ec61ce86710c6a1864b318535132e408c3f7949a832753e40c983b1185e16f4a2348999206289c0a996db1a9e10dc21a93488b7b064c37f8261269a0ec42de8899120a56fca6f490583261bfc0f6826129f230ec6298c59188a0ec461787510e9e16f444c85f917fe28ac5188a291ae2331c65487f11cae21a40f18bbd285627ac4828ff69a772a8c5734905920a240c51349eb853e078410b822d0dce2e8ca5287b706861054789490582a64db244ccc2f29f217e45ff8627a246511a2dec193076230bc1308c5303da30ec62c877b188a4d34a7c86ff17aa16f45c3963925920f7c5158d711476395c3e286210c4e0aac88a8bfe8b7b064c1d88c2f29f2511c0c983b1185e07b413094f90ea20e742fc8a4517fd)) (q (ReplayFast.packedGroup 6 0x215c9f18e432969372e3cd87991b96226c437841522622ec26e5c65d2a6a27326c5c1ed04c21d443a7819300ae30dc1388c231b1602bc2fc85c317e5362e31d9450967f242c4378bb10b2a31949ee49af832607b4130874f0ea23c0c6c64271a8621bfc1388b7b135e2cf41bc8857146228a47588a43167e2f2447c8d8b0b2a27326c5c8f90c6a02bc88a934e967f2cf41bc8635186230d43de86ff10de2ec44c6877319321e6c6658595100e052c98b865d0d56226c0c084612e6126be61a8c3104e22dec31a87bd009233945e492c91452290c4378bb1131a1e6464c879b1996070c98b865d0ce219cc33b92a329b60e445cb498d8c6a02bc88a93c084e34a3c03692b92ce23c9a02bc05704e25002180c63508ad09c602b8261032609c41808c990f36263403195c10c82388498b498d921657042cacc990c820d4e665888e860309c40c98261015e0c041a985938c76172c9ee93fb0a6a57721d8c6c700461b121a9c9af00ae2d1413893fc860309c413080570326242ca7e96172b8109c602b8c4104c2313c3de83b1135e064c0f6874f04e21dcc64c879b060211d48b5949521c2034428d84bf1a6e28d49b6865d10de226c5dc841514c90c0633895352b8109c60c9863500ae09840f6874f015e4454ace889280af015cb61819300ae098413886ff03da1d3c1d889af20d6372c64c8b7d167e0de442b8a2b1ae21dcc3008bf522d6525487080d1095a12fc69b861d2bda1b344f486710eca078c1a98a6480af064c1d889af20d6164c02b902f0b8e16542e140578dfe09840f6874f03260ec44d787510a0609c483585931386362c3b982470d3250bc02b8857259232c41bc8b3111f2213c89c847480af28ac5188a291d2e35c47588cc71952016c028805700ba1b1c9688807100a5b045398ea503d60b442b68045094227644ef894913a224ec4c6822709ce0c041b4841f1d3544e68b594951b2652426c5d38b219245aca4a8595a1c24e222c9c6ff03da09843a7850303260ec44d782710ee632640ae913929da546c2c988571b02213c65845938f7a28ac5188e971ae23ac46638d8b0d8e4b448ae88050b2a29cc0f8859300c212844e789d70976178c273551ba9da09844d79376a9db09840f6874f03260ec44d782710ee632640ae91390a061bfc34c94ed1d2e215c96483791662166447c86711fd211d274bc7bd145628c46b88eb1198e362c36392d122ba201453981f10a923a5aa76c6ff16860de442b8a2b1ae2395ca4a913b8c022fe289ccb811656432437f860116e65254257851b16de55b41bf88569d2f15b489c4d779aee2cfa138c9af015e09c489d8e970b8640ba74bd4951d2d4e2e5b98601165544ee4d7819320d718ec31a902fa05e376c59a502f8c0217e459d4e97920618049e64ddb8c0e18045f8490390d62d02138c193135e09c459f8903015e170c6bbc60117e9240e31a8dca84e302bc0f682610e9e09c46ed8261032626bc057827112064fec6bb4ddb8a6a4e2c9c14d77920a525423a490384e2064c130890327f614d473a490383da09843a7819304e226bc48189059216222a481c0af1206445433896110c32376c35b8511120909c64d781930c6a09c46c045159a3216cc2c0876884e3098481781930c7e3a5c69981ed04c21d4466283112e061d3c05789030c6a190431d89af07621bfcb549377220641ac6bb851504e21784a8d963f020a14ec6c7506b90ae43241bc8cb120d62cd2864d0c916f1440e14b9250a05f1a0c306968a9d2f09840c9863b0c6a242c63289af10de508a632c63f25d222324d7d02f135e5002173c2e703be09124d7cc65032640bc4d78e97193207040f682610ea21d3c67283a3009204e406b8c5a9d2f07b413087510e9e064c6728e9727ba57024d7c1ed04c21d443a7819318ca33941d18049135e07b4130874f205e1d440c98c6507460124057913b120618fc6628d3306225c5cae0502f83da09843a8874f0326319481796c319ca339c67283a30092440c4d7c799193219040e08139026e035c0b789aea207339461283a30092440c89dc89307de34cc20185350c3a577470d8134a20718ec378502f83da09843a8874f03260ec4632913b29da58648178ce507460124b18910318b540be67283a3009240bcae385f9279a440e2e184c91cae1ebc4fb83110592340c881827aac3309840f687510e9e064c1d88c65227653b4b0c80af19ca58c42e18c5aac6307b413087510e9e064c6328ce51d2d58660578ce5009240bcae385c329ed571e31d94f78bf24f32817c6ff184e2de43ba956d205e215aa76c1ed04c21d3c0c98c6529ee07b413087510e9e064c6328ce507460124a7695c70f3232640e08139026e035c0b78c5b135f353c2d9861d0c3210344d755c7a9da224c0c954ed83da09843a8874f03263194672863b0c7e3314320879b06225c0c0578c5b227607b413087510e9e064c6328ce500920ec437f89031aee215cb8e85f929d935de5158a311ae2331c5398d7709b634642d9857f0c3e546cacfc153011544ee13081ed0ea21d3c0c98c65285e44eca7bcd3300c618fc29a80af0ad24e2e2cd968aa277339461483a3009244ec4498c99038204e406b9426a27718eca134ce58746012431a88f9038e374435c913b0ce619dc923938b1b1d31966328ce528014db637f94f698cb) (q (ReplayFast.packedGroup 6 0x15a108c21103da261c02b88470f1a1dcc0c982790cea50443a5857110d24aa22b8d6d1176109e630c81452a01084602b81ed108e1e442b8898683db07b44c281ed042202bc13c85c287a73c0c30c427980ae23ac7bf87d519ca5c1c318863d1bf238fc3a585a31586339442488b1082a1104581857883db084402b87d504f2211cae781ed13ea1d2caad8a4a83db015c0c9821104f207b42c986f30d165c1c33a8689108e02bca08874b2bc65c1c379808907a63e54b4a45938faa2b0a0f6c05704f23dfc3ea8847042222c4424942125361dac2298e530a7a07b4af78631259a415c04380811b0109e602b88e91d3636745578829042202bc02b87d504f2499430c93831e4d09e637f8aaf1d36064c02b88e92a9228c46638a2b1ae61d5446f882b042202bc3ea863d259a18e482b903320d609e46218bd317762e141e683751bf65c1419381e30b2657bc851427980ae237c4748aaf1d3609e43019664a14702dc42480b5048a03dc900506bad1a003c0098592a067084496680570522515a7cac0d10b893c9eaf78f03a82a172a74dc6ff03261d2ca5d8a2919523f34557805711d2237c424884728324f6c2f69664955f015c47488df042227d43a58aaf1b3b1a14a084aaf8faa292e9228ae693eb08440c980570dfe52ec7e68d9d14564b3498b8d7318e21bcc64b868b14965c1c4fa89e713aa2abc51c4e3f9c7e1a242d74e3f8faa22c494d968d2145328e6518e9a8de714f43794d6f9142015a108c2110e96196e02b88471ee5084602b8755042226146ee865b11d61f546729707108e1dac94995df1161196e3ea88eb19ca5c1c8c18e970b4601c4036865b1c7e582c29e91a5001e35ba4c2c0570faa10e46ce87692d2a14d41f696ea8423064c02b8211130a3a6e6628e2a930b261402b88471f2926160c982110eaa02bc02b898511be490c662972e930b064c1088057130a5a540a587d5108e1dac8f18619053e1a2ca65498580ae544c4c287d52d1a1da437a85592dd5084602b8211194701b43ea92b1057a38b2108c0570eaa3a5c6ce8e3704220f4e3ea905700e2212471f968d0ed6582ca0c853d03da328c1e9421180ae1d5474b8e371b3a102c3ea9057042201c498f82910faa212444f968d2832499430c95ef07a53a5e3ea88e90b5a57d26ced57b00ad15e600785788327064c6ce89870c7a599a710c06d28493676057819300ae52546c6c8472d71164e2c98a3899cb110c651c68b1161064e02b819319a921de4348baa8b2721a44e341ed915a21240f6861884f35bdc5f4426181f600ea0c9c0570faa19d447496e1116248ccb4694210ed6064c21c931d2db2028c3aa833504f236720c9c8e90faa19d4424884711624a6ca10876b0a7a07b40c9861883db57bc1df84528327544c15c88370b5a3dca02bc1ed04c21d443a7819300ae315c2c988b3290a4d146728d8c8b27098402b81ed18ae064c43b8c2f1c42164c8168bff0c763a5c5c38ca30b8e170c25685652922512c3d78433193d328e02b819310ee30bc8168bff0c76328a74bc19300ae07b4130875110ee30bc7108593205a2ffc31d874f07fe0e5c98d459380ae21dc6178c570326164c64c86410bf22ffc794944685a3331c75887c10dce0b4440345939c4221dc0c98261015e164c02b8877280d390e14b9103196a289a710c05710ee30bc0f68c3b04c2314c62b81931216390c6268e972c7247ec25685f91c413a5e62b89af2161390e5ea8c3b188a314c2868b87259228ac6b88e571c85008e05f80229c872a34710d6c717fd21de0f6805704c2315c0c9874f0ea221dc67288f91b1b2d248a2898d8bea304243bc69903da015c61d8c4504c2314c62b8add164a064c3a785030ea2091c37f8bd510ee31343ba87b9131a38845c39639259238cc8fd9393123a28c451481eb0a923ac46638ca9100e399417c84a11b1938866268bd50c6a314c61d8c571c42525492684ad16920dfc8fd4e2197aa315ca3b8bff1e1630ec6298c4d0eea18d41fa8e2116920dfc71981e321ad38861ce93e92579263662687b90eea2f5434c8add164a140c37f80af292a2ffc4c68b872c724b2471991fb272624745188a2903d612e42598eb1198e32a44038e6505f236362b6804513b225244e8893b044e486c273498d8c6a365ca3b487780ae2f540f68c3b188a09846298c5715ba2a3c592819310f21d3c37f860b0eb626343b98c9902ba36345c39639259238cc51581f11ae2395c968949517fe0ec425c80bf00c20aac1e688769b1b064c0f682610e9e015c62b898d0f3632643a88d8d2ce2581a6e5c60117fd26365ea8635015e525488a8bff21b62e1cb1c8dcb169226340618bbd079a53ea6e5cc5317aa311431a80af222a436c5c392c9146624945148ca9145635cc6b89639292a2ffc34c8c3b15ba2a3c59286ff022626345de83cd20aa4b54a7d80bf07621df465c89610bce30444278ba31bfe3a746c5c187036d015e02b88b3032607b4130874f0ea2362c62788c511862f446158635167e33948a284749b1722cc45e9345290e339431a8b4322762cfe6c99032935f18ec447888b07ea265c2b2855b04e357742e5405783da015ca18805703da09843a8874f032630dc1388f1d00ae07b413087510e9e064c61b8271186230d43de86ff009226bc59f8d8b193207046e58a47123e) (ReplayFast.packedGroup 6 0x8466c2808d04221e5c94d46d180ae44cc2be819323064aa46c286ff1092211c98d86d11fd61e5c31b91c10c2a18643b2941502da05c40a492db1b9e0cec42b88ed114228ac5188a29064235eca988d7310ee331c65482cf05e6074c4348a5b042e2ecc5788b4f16da2e945c48347243603bc4f18e0ca6371b7c3b4876b042214d429e82bb2276544c30c52a98fd614ec88a95130c293d463f58f50a537544c93d8614a527051430b528f83861ada8c1d1330afa36148a2951324ca58bc30a86190a6a49ec03981491af602240fe829b2c413b066c2912923061d5a059c0b31d82187c2ac8618a26744cca3651cb95fe07b2899c057108e4ffc02b857d2266472c3a287b70326490e4249340a39715f46c281930eae460c7b551c18a7a4994b5e933ca3075a4c8a2c207209544ce8998570a27757dcb028088a26715f48998d8528da425489cc63d259a3facaf2904aa267015c4238c6ca22b14ec55149858c6234dcadb86b9032a261286bc3cd05553c9e29d8ad28afb3c9c02b857d215b211ca325079a426543c0424f2780ae15f442395709c8332ec15e840e9c5706640d181369b03003c008907913cd355e1cb9524992314d4648457d83261d3c2be8d370c62330c0ca9384998718c4a80457d80ae211c2be93fe810303dc0404a4b8882110c593457d8afa015a40ac311092515f6423966510d217b45d542db809239020c9c05703261cf4ac180570326355c525857d0e7e212440a8d8105b6292c3ea878b198536060c9857d00ae355c5258d8118a9205602b8a4b103a20547158f271987330cb69876b2d460a7c6b74e2b903a015c525968d1e4d355e2be8bb903261cf45f3873f16ca310402b8e2b2a5e355a851c8df2b9d3dfe3f18441116138ae2be94e09aaf2f444238c0d09be21245cf88199dee336c940457d83261cf402b8819149615f4342867518d9292e3ce8d568afb064c40c805710921cf439f8e2b14963c9c16dc57d0f3e203474a82db1161292e02b81930e7e1cf440c8849149638ac3f08c711e4e22c420a843928b6219439b4f27903a15f2715c7d50f16330cb69876b2d1a0a7c42394e51adf1134b2880869497015c57b8a4b1aaf237c2ee4a4b80ae2bdc525857c95ef1e843d6814b1059292e3ea878b1495206602b88190cea064c39e868518d920660c98d8500ae20643ce8e2b1c5a331416386de9033064c39e873f1b0a015c37f8d6f108e3c9c458880d102e206436f967928ca22c43f087d50fc61edc423884918da41aca898af71aae3216163913295ef32145188a29198e32a457b8f7f2d3541ae30c86bb1f2b06540b695a69eff369cb7d4f2780ae211c0c9873d11d231b26b7c057032636146b78f7f1e4e41ac7ca84430882355c35a86150b5616946fc4d57aa2618dc31987a1062a355c7174f95908e105439e873f0dfe32145148ca910925a6c2f88f94a0d7015c42381930e7a31b2819c5590c3d3e568e08b5706da2e427bfc7d50f163672793c057108e064c39e8d852cf13c0e30c85cb033e50526ced42104231dac05186de8327015c1088d9d03253b7666287a524450efe2b285c28327064c02b8211077e3baca6c91e3130e052c66743bf8326015c1088c551dba59441df881d102a4d640c994d89dbb064c02b821118aa112c22696a31b033cec69dc53b0cb65ac464b4ca38a7634ea108c0570422237cae794e300ae237c42395cf2a66115a557c78d1945261631883d2903f0f6476e465b930e5a321dfc8b10faa3cea108d4e10327015c10883bf0cea064c4238f730b5a59221dfc5710327015c10888eb032619d43188b292e59064e02b821111d6573c42393ff10ca064a11ecce507a5064e02b821111d6211c0c98c09130a19d459495b08423207c02b8211155e196c1df823d108e2194a32481f80ae08f4423819328b50efe6d48cc52c9d08f632d8aaf0422015c11e86750c6234dc594924d0c2a05440a5875503921aec40f88170aaa22c491c8073077e0814ae1423d80ae084432d88471b025ae492680d9047a159496682c92211261602b884703265aba3aec0110026279a32dc98500ae211c10881930dfe196c3a58f0328b621243ae4f039b3a015a32dc9850cb536769708cc50f4a0fdc71649858dfe36743a58057155e573c0c989849b3b015c6ce86750c625cb271fc60f2afd2abe02b8aaf1c7e1d2c02b88df03261bfc4c2c8491e061d76a5d8a31198e26144328c43170a2e845b38e510eba2bca781cc4b16fe3a6e5e683df2b2138fe02b88e91b3926164328c388423015c4c282111c7e394e33a83009c7f015c4c282112b9e3352229c08f01221f8422988b09c5f569c0098e2e9bf34bbc2a04d9daa8e015a6c6cc3116ba2f2477b8b9698e3211c02b4aaf903a02bc4748d8c930b015c46f8211832651b20f6c8491741064e02b87d503da2074410881f130e1e3c0c98985042227d621c9642930b19d431b8279838a1aea108c05719ca211c108868904f254542208c5b10532a242e345938746126a13cc63d18b508464238c5b0c7a09e20c9c1ed0f22015c10881930cea5a720c9c057108e316c0f689870422052c02b87d5108e1e443b981930dfe18f45738c970c3a1a2c638853d0af20214863801128220dd44f3874b239642b22bcc44b1f820222108c1ed103a015c108867524650846108857199aa)))) (q (q (ReplayFast.packedGroup 6 0x16b469f86b5025a27e4252c525094a568a76cc8fb0b5a1af435a81792a260724047808d1db2536e41d88390f221fe2a65c8fb10c1524e41e8bfea8af30b44318c2ea8a357b46225407858e01ca9dec0b102de037a98dd48f185d46962b3855f1075074e8d281d30c76171c30c85c302de02bc64c9490a4872d8c5db8c3f186a2e045e794070ae132165bd877516fd1b4600b8c850c3d074e0e9883d0da1419631f8cc5132e0b2444646d183a64694368906511e218d4718888b2e6e351a832c1d30da22104af44e4da48633de8449145132d1b460e991a50da2393447886351c62222c1658cf7081205dc35c4cf79c6218d467b8d329c9b074c42081d32d324c6c36891a503a641943a393bd28a251dc943955f1c9951465d98c45184a230c55553fdaa8251dc943955f15562eac2f18baea77b074c832874727f941968d281d30ea623bc30d973d2e7d2abe5ff8bf1118e2f02368d1a503a64ef4368874d155d1b460e991a5277a41945fa86d1184a178c60353bd91e218d4718888b277a265a180c8f106014196a3b81d3234a512c368850d250e22cc47893fd108639367268bbd17622d3c5c4967f174939367268fa3984630bc5ad8b952cfe2f1a726c6ff1c9a3e8c4378b689f4741947d18c112cfe2e42832c86f18753e8e7d182211dee26846638ea520113e8e2f18b8e9c9b2f545e18b8b16a241947d1866304423932a25c8ef1b52331497f5425976621a46214a97952e477aa06c5eb1851502e41e9646a80f350c559540197e62f7c2f28c04a7fb589c62953e998a21ef462c5261949e0a445039260a7b7023ca9d538b8ace1ed29c2c77b103d4e0e5ff84a389463042746c03f01163a324e6c9cd18754db64e187b918994d660089492821f043c05a534197e217ac5f6533d85820b0c19d51a583a6469441e94c0a637210c0e952338a6a18cc30a51a583a620f47b4475d801e1d72835c8631fe720f48044abf81b20e8455f4ec190de2e9a74bcb5717862dd41b8871e9b9f23ec3a38749009e0e9c0e381370d7a491c0d196689b3b071c09b92470346125a6c2c1db00792abe368861a930b17945d349338e8e186a368c84103a508f62c1821083a7015c0e98933047a3df436848db8f26222a368caaf0da2313c61588db1b9e2f42368caaf2552373c8e9423d9266074c459823d25561b4476089850e9d31c616082c709311b46a70805703a631c411ec93303a622cc02b87d51162212469d8a4b1b3a261411e8d850da1367602b81d312661f544598d3b149622c47f992331d2e02bc6ce8754949722cc45892af1efe33945258011001e004c51b88cb2d453a5e3ea8d3b116248cc2d68e972842544c8354ff380ae211c3a594d500ae074c459884712661f5469d874b09fe1cfc4588ff3255e33fc7bf8ce514962a9c46591a49fe7015c0e988b3108e24cc3ea8d3b0e9613fc39f88b12dc248cc26c9421154e3fcc98d85e7181e23345e1531b97fa23345e04ff38faa3394afb800f1fe524ce0e988b328da24cc956c63b08ad24ce499946ca553235c46c8c28a3a75a7c5e351458f4e57e27f2cc0f1196300a781c5e7171d114e61288cb188508f63188615223e08f42298ed70fc6205c8354ed78da222c211ec6311efe08f440b87e120d531c6423913d119251924b0c35f1705084630a92ad0c3d074e108940d03a636141088bb90326313c620805725521e4ca9786df17a239bc5c183cd12c22d947f2967292c31e4c36f914503fa331494f85352305074e108940d03a6015c6e792a883a708440e9940c92674c6c02b41d3a552258402b8f0326824aa4108896100ae310461b81931772313c6388c0d1dae2f445c183cd0fda1facb5181830f6e2c7456a8a870dfe186430a934f028a14d43b081d3109201cc0578b9f29160a9c2e18417267a2fec8e989e31b621b9425984b91406245c6b9905512654d06954896100ae3c0c9a0534fa4ca559c30c5341a55208444b080571882064c6278c71181a2ee45e88b83079a30dc3b980af0efa1dfc3f687eb2d46060c3db8b1d15aa2a1c37f8ed724ca186430a814f0a5228d40e98849173e522c20b85c317f6474c99e89e30dca280c6b98e7b20aa1b0c4998941122d4cf617c822508ce1b9c68189b8a63f21cc5dc4023818a008a4b0c21117722584a0551d381de02fc8e94961a552015c4b0931b9efa335296dcc9115a54aa610894e0a5271ea410086dea4873314441965a990b161c2a04c6f9ab2224a2b8cbcf173a3bdc5b1421180ae15c41088f7d190a31c4637457180ae08447be8570a38305b40e64e0d979a0da45cd4c85990a015c706959b0b86335229bc08f002e14dc0aa861ea307435430c82c7226705c40394fe7a18e02146fd9290990b084402b8c851efb18d44708456990b015c64282111c1a227422b4f03913a1432706c2110ae318ec2b84dcf91c63f9a2a9cf7d21b5153e2a78552990b015c108896119a9296e102963692c318ec30c950124ca18540a28535193257ba455c58b0b0e12ac04547f3811e02343f94211842251b2368c6311e0515f64b081b68423015c899857d0326460c9548d8504221fb452d8b270da21b7c9978849113a22ac94d8c852831296e02b82110f6e064c8c192428da33fac3b086372525084602b91330afa460c9548d8504221b44424931b28321e543cb88ed2dad) (ReplayFast.packedGroup 6 0x40a63a695e320513f5e76e883d17da2fd45f88bf31fae2ffa8dbd1b71bdd3f5e5fc87bd0cc61c045e08afd14d25864523899f140a29cc3e584e31fae5886210835d23f958669518fd6ac2f0be44034c6598ca222a667c44d1add15e62bc8153199d35be0a88a65011a1a2c6b7906b8a7a03722bcc7ed053a15e429e87709dbb3f8c80588ef1dba4882805d06b2015584e29e829f010d58463a08860ac0b12741718496a107218c5d04301a1062db418086752c0a55d2b03c8fb0b5a2184915924aabbf0e7c3a192bea107577c18086752106581631a88f1243e51da841d0830601577e180867522353f8e7f18c5aa9031d1495f5451841224f49b053ab9a32551a9b0c28505020b84122508dabc62c2a7cec5e3178d28063808f0d140239427b2c39126c1236e31a88f111b5375e1d28f649b931d04af64a1d98761e4c626498582920602134c8fb0e8e21842d68dc910761b6400882c104d2083210fd3ab1fc619d410f9450890b1d24a97421fa7563f8c33a86730cee3e745d58ba9177a4a444c288ff2c9618d4ab092871bae37745098bb1043e1dcc1658d331d6a55b42b28561090a2e9a4c2c2cf177a2ea41918ba52c9618d4478888b111e0b2c204815d02ee26143b988f1177a2bc45308aa9227e1afc5db8591118a1ef4a3b879317621c044028a21143a27ec5028a430d8a40043e5866d21193e769d58fe30cea19ccb0295df2c0d121633986bf29021214430874d25f2187428080171f39581e47886351116223c16583231dfa10240bb960726a223c43b9886f28ee2f543c98c3b036a2da43a695ecac1b218442183aaac0f23c431a888b0f1a51dab02d3ab1fc6420e33a9082abf316b47c395f58096492aaf6c04710c1420e43490829b9323ec3a385ad1b91570618695c0abd354fc58555e581461daaaefd28728ed54fe1d38092a203003c00995de9fc744047f14d439566350c77b5101aa7e20f488055e380921d347e28695034a066c725510190de440250bc00f0026004450b55df80222962ae3c7b917ed3a5e5ec83cd1d2d54fe41e953eaa7723bc39d953aab8715842d955c18e9220caa46c311040e2c6a9d5d3ab291a0c04ae08f7d18ad56c60de86b8ab3b18dc7f554f58b5a3322a46c30129c14eae1808c5aa0031dfc80041e78e0e079a998c0492c2547361b891cc9ea3053c7a852678f26499a0adc01502b548a61be9228a36323c48d8481d903a53d2520c63b14814ace0d39330911322246f343fd87fa4aca9bac7051b4d4db6386948ca5ff0e749ba4df18ff64db26f5d3871bd536a647a8da91dfe4bfa3e4c8f90f9237c469951fd868a03c407793aaa33f47f48cf559bab42170aa80c0132c193c5e78b8072a21f054c8874a9786ba2a5a746c0391d1950de036969c9ea33d44b0252dfa68a50da0add2df02b53b9e3838ee6a4531c6491452f98d524be2168c70105a1373e6e78ffca9eb489cb7a499b86e2266a9b3c43529e94cc604693669eef05f4998488991123dda75dc7651d753ade47e8eb6a58b01c49624cd1853e33426c0c0131b0134ee3448d3aa99310d4b1d4f1f80e23c7aa48c5c129210f8646883e0a91718f479445798fda15e2724c3111c914db6370936ca8fb1e94a3e4b0396064992960c56725814aa61da94c89eff23ac7bf4f7d8cea3df28e9d2a923a54e46191948a87070e0c6e6518990a646229a5c67b272149f6048927ca26b23e489a48af915e4d2a830c4a720c1489e165922696370e8c58d54e38132026c23654718f261b62a05c7c1001a1b9a9fec7bf19111f3621187cd1135498611286e688af1e2cb464301a8160c0442084570c353fce3c986d72a021b6222bcfe108ae20f4a0581d31fe614349308b0b074253b4662888711060cdc19a80cb057607fc65a876b011251c27f9c83d28163f8422b81d31fe640a49fe4ff39fe621bca7152618f2639bc36c5029a0521e4c36b86d90996081c6629182a0530ea442180491daa4a1ca76863f0c823314443888320525c0c28a92610a4e10343b754ed8c2a3464a76557f988a5a3c3868b68aaf708249fc556d8ab61ebaaadc20b0db1551e2c18524a85b23c45855101955e30427f0c83d28ed2abe2f18c2e918f50b45ff4457907a502c0e988ef08ae54ec421878d11de22349368cc5057a32d431a8aaf10820b0c7a3850110661f6416395ad118e3b5412188610a460494095876f03c2184405a8038918f2104a71886f2705115ea0588ef08ae18d4718888b2e6e360a22bd40b1bba512c477883d03a6552422b8aaf10824c6c4638fe0955f18fc3208cc51b06223416185ae918f3b545558861155e551c023931b118e4402aa4c841161516be41d8f470b5d115e4778456a9c7538c5d4554796f22dbc4638b86aa7745143ce8dbeaa6b336c3754b5396a61c4c3858b6296a72f943868b52aa6724f4104828505020c2c122523791fe218249ec203246d030e0618361127954c61d08860a1eb1e2c36b86d9298643d2a97c3a910c1549630c861f2a26530c3d086d6aa3723ec2d688610d7a1ad476c81c32a2633ec3d682c110753a161048e84aa03530ca7ed62d01461dba69fc8fb10c234fc76c4ffd91fe3ff2252c6ad094a149aa7dc6150c3210349cc80491c961acc2934e1986ce386274fd3b91d3d53b6206851d0952160c28054e3975617a45974d3f91f6)) (q (ReplayFast.packedGroup 6 0x4a0e9418b86997b01bc03687b495032a045668b15197954ee53c8ac5161a32f2a76c5670f61524e1228282911323cc4444029908200a2a25c23105052f1e5d78bc7172a3bdc5ad53f984ca4fbe0a593cfae120f1a73ccc43170a2f4c5b38e7917414ea641d883105ca0c629cfcbfd18722fa425b93f4a71f1494291855d0b653b165d28b4f17623b145c44ffb868a3fecb2a5369ac5221bc75f889aa6831d0c1cf9450a607019499a4ea18c3e3a8430c4b5f938641145238a49140a3ac46aa8bcb16be30f25a6cb4d29652d7e61f8b5f24d71dd47864b4da76a270c5a6886b187a3b145b0526386ba0d945a54b4d96d62e6c5c58b9d26d22d32642cc851701444e1ae8344a113116c1e050459ade21ac8894fe3987e2e045b1899b188d3f5e3208cc51a8e3dba7d1c2e505053e1616584129e2f159426c49c1858e48c22cac59518c9177673a80cf0c3900a641e89c1182200a46cc92870bb938de8bf83c0938320f44e048899112364a4e0c9c1263627042f193ce938320f401492871f09114629d861c84ab1e54b2140cf82963faa014c83d005230442ee8029182209547f18d9928961a6c78b869b2896033a014c25508a2512c01489c088a320f42284c9599b25c32228cf8508a2325412a8fe307ea4c044218e370052178c4634c95992a3e167ac85e328ad32567f1825507ea00a464a815324a23e348df82bb2052223264ac2550052114464a8843118e178c71bcc251f4630a26b7c9c3113532567f183f527f208146628fd71f1a365c2b2855b02a218548448f8480533f8c12a80291a1e20f464a4d0f853e42349cf87d7002205441e3938f2471325612a80291fc6210c687908d1929343e8228fe304aa00a4846884328961144687853d1ade43ac71b820f2a724e843db926317ea2f045f98bff171e3b145aa52638bc640246128bc718462e547628b5aa08b3f8c12a8029211a210c8228c9582a632548a28b0a992b054c22d800f192a0f0c913968ca28b032c07b80b4a08b3f8c12a8029211a210c8228d0ea11b1f6414e939ea08b14f412a80291fc635bc04790eb01ba264491c8563154e423427f4d6f8026116c32d806f2dd900a641e802899ff15e400894331add2a4e1fa8a9322064c4c044808724d500a62288fe304aa00a414f90452d6a078467f884304860bb41778f1299ff3f8c9fc83f107e6489c67f8cbaa08b3f8c12a84510052033c14f81fb03fe411492b938b0ab633e467fcf91262d2a16b408c58819f0a7c00a83f512524c041e3814b19320994abc904480533f8c12a88431e2e2a14014833506760e849de83c707860a5c14e845b19fe023c04392710fee033c6488072805348e41f8853519fe450c0a991250c3e00a4b454a859fc62a14107917f05920b1cabc83c0950b3f8c1cf820519fe450c0a9912527de2a1401486952d16264429a9238a24b1ed49c58cf2950b054c98b96510c3e0ee429a8a8499ff14f467f87b52716159493290eb21133eac34a4cff8a7a39d4b5b962d2aee33fa78bc3f50a1a3c5c814c85b06693c5e78b820f059255e49894f17840a2a4e6628d970f323c5a228c83d08a11e7e3cf8f14937301bc03687b088a33f8c12a845113721cec4218fed152600641018cfb00de54e41f9814b24ae0f0c14c845b011e1504a0d4a939fda2a4c7eb4fed80da082c67d4fd7a47201cc0a58f8c95271e7c5494cefa492289a549c6d70996186a4dccfe304aa2a4c58589090742584430d44519fc60954549884313721cec22b8edd0f16478c36c8203041633bcb76923900e6114422d8991010e033c8874cef899614d42628563249233bc51b49b984aa3f8caef88431fae1e54b7684151fba3fb41ad81d10bc62f045fc8b55166a449493189b89fdb48e4b76923b066e082c9de925700e60a740be80cf08b6584c30e4fdd87423f723cac7950a6a58b4b458e752aee14ac30f81532d213f7691c923b066e082c06a80729faf2e3c2f18b94952733dc1fa8a930d36210c7eb88830c7e190466293a904ca48ec0a9925110be356c147958f0db53f5e1fa8d971a8e1e9c3d4814b24ae356c8df829919bb337422d469b8f264ea4196c6df015e1b6212ac83d0d3630446cc869b182209547f1953b065a17764358c08865b1e4c19685dd110e331414b95812af218441e2432d8f264354379832d25d13f568e182a29f3b107417c846a8d371a6c0e88fe29e9f138c372469b8bc61a6a76ec73b21f539560a583c88d3709545fa869b1caa291c7a78bc10d362fc476e94929cab09545fa869b1caa3d3e3de94929cab095434d883d1eb239545fa870d16aa4d045eb87fb17fe2c2c81493cc9dbb198cb0c4e55907a2f045ff8a05133e2fd45b98afd14d2210c5c787cb0dca138cb104a9391ba25e6844892ba28a4ba234dcbf92a763d3a12acfdd1fae3f547eb82551f3a2f0a12acfd72c4e300c2fb8edd2c4e302c603883d18221ef47eb955f201609545ab8ec51fd90cb629a96f30659095612a8a4714422f646058c0718221ef43808c0312562c2c34d902926062012495cc0b180e30443de92a31fd90cb69248a6684ab302c6038701160229b44fd897913264004a768b5706e207bc17f8a9304aa0cb465c892b1caa007aa76cc071822302c5028ea5042e2f643a68b0b00920ea4af18281050653b41608cc4ac4f3f8c0e885e31fad) (q (ReplayFast.packedGroup 6 0x3c9691288fb1fa6116cb288f250d6a20dc31986372a264e7e16494989fa723ec7d781511e4a0f0c8e183c9106e0fcca898c9b2d2d3ebe0cc86bc8e3f00a41339225060236741da8843273e218c38f4f479b8e431a38fcbff17d62f5461d8ba3170e2da41ef92630e3d371e9c08085002602546e3921297333e0c64d80190022229627e88a494af50dc4c344d58ce619dc7e943d59b3a0c041338029244a23eca91884314ae116c047815117321fe48358d0f09aa49c404383d52a2648e48814b99a68616ac91c83c71f5e0afca924a578052099c47d95232a62367418092252ca23c94ae0939b173216947a387d714ae2a6ca8980df1e3d5706740883324725bb43d98a9b05920992aa6d1f5142e17fc88055239b3a099c014922506020ed447d884310c24e7ca34c863008d3c967928318a737023cac787f89b8f266c5124d9d84ce00a447d874927f2099c014922511f6210c3a4952f1b3a19cc33b9523061a01341809469082a3bbc9cd82e92b823a0413f82c900e6052c1e383cb1b8e4e0aa34d22511f651a2a5bc2c9042551a6186874928d2570474094b7239e0f2414e8a9aaa474ce4af891009b3b00a413388fb0e9254bc0268843244a3674046830d2a460e7c1418285273608ac1029651011254f6a8996a6aa47099c6ce830d011a00a447d87492a5e01344218301244a548c777939b2b823a0413f82c92a4b544c98b87b2aa47099c6ce802911f61d24a97804d244a0c343a494692b823a04a4f94b7829601cc7c2920ea93f48b430c5469811a02441758b0f07920f0413f814b0b693676014826711f61d246ce93f9873e21826cec02904ce23ec3a4952f108648946ce845b09b2169452b86372a260c4c7a382bf264f3e141e04d9d84ce00a40478d9d0ff205443a4922511f6584c31b9513062620cc8ecc2bf1f0a0f1a6cec02904ce367420a815111f61d24a978843244a4a6c14b83c7079621846e38047808e2e1a6e3cdc710c636ca6e3cb912be22e3a6d9cc0f17fa2e140618b469b3b054447d87492a5e210c91286a1aca204340d481b9239d0c06014826711f61cec42183010ce619dc6ce86a1173236cc6e38eef05c60ba46c388330f42495a6e3d1d902964ef43d68f1f00e616ac6e38d86a3b30f0c1e4923905be361a87ac2e310711a866ce8029060219dc339884304ce1cec47d953121ea3f4c8ec8eef05c620e46c388330d421eb40a5861d2986150400c9012a3b348948ec814b19f616d470451d9a39e0f2431b82990c3a530c8094fd3a672285c2f291009b3b099c014922510860c0447d873b2a5e01349a086770ce6136426893d127051abe2f48b7489a31e2c8f143019086099c39d802911f60c0426880910b4a116c6ce86af14ae18dca8987ad1e8e3c9615c95229b3b169439d88fb2a5e295c31b95130f5a0c4c7a34a578d76380430c44d18052099c18084d1108648946ce86af1e4a2e6452b86330c6e544c74a963a94af23ec66c8a5727f2080c1058fd2a077336414c828f1fa75a9c0444a57a4720fcc2d58a569e4b1abc6d9c73b11f65832357c04f0e76489447d95312a4a052c9cc8a2f0f5a33ec09886d70b6a2a7ca6183c10c2a3bbc22d82e30d5e20e26cec0290e7623eca97804d268213641868d871b3a18dc7924d9d861a1cec3d680732b82081c587827e89b30214593933922024d2490991f51b66431a268c8fb1dba1e2cb698d2309a216ac35a43018e7600a40a8952484cf00a44298267043f087c180426780521364339867704ce23fc6ce86a50c6618d4a8993a51d6b0c1c8ec4d9d8052099c47f8d9320752e6699c8a170be647d2599cffd074e071c9238743009d24461d381c7248d231e47f83a71b39099e01482670c6a40ea13bc2971fd61dba133d6312856136432e963128d219544219327005219cc27f867711e2223c44583f907ea4ba43b9855b24923d0407189111fa618741dd83bd04ce231c599954d0bca589a133c3a910c204d413b82672a8600e2599c65529e200445a683a92a7a218413b81349223270ca5b949f1222291c822954d2c4e3ad45e588c5187d2446a5b89fb173258f44888b3317b158c6014954b2075589e60588c5178555365f288c5177d552e4788594a64f00a4495903ba8d2218caa6492b91e224ac44744d9805238c426c942a99a3586436b855b00e5185e1d3932689b3589c0148e310c2e136430c815119a113667ac954b0c66544c97584d9086e10d49d28f592af23c9c3b987b710c658c226cd51322063d2c26c46178052589c47f87952c52033c29d903a819f499466c9691019e185ab14c7950c6e544c7f582972af256043089402ac4f00a47189629108658dca158cd10c66544c14b963f1dde116cabc96271d762b4ab1fd6eb245a489c308876e99a3336430a962f262e13640088cd124620b1cb5a5637805238c4b1488432c6e50aab1dc20b293158de014963708b650843cb969cac6f1e5401496512dd65bb4455914314ca052c7f585b5220d22ae29e92652a26489cac044d9a28614f4932863309b22b4c55388ab09fd58c66228c1117d63ad461d5629805238c40a886190c66544c916942b2c4f55e414b9227078d586636e82c90dad584e0a8921cabc7420c5d1558fa0d60544b288a65010d41ae046808f20d555de8e19513243938c647886351c62319497485610d69) (ReplayFast.packedGroup 6 0x48942d6830104ce34fc339924b06420eeeb06812d227e18ccb4343218e8e3b5413984d90fb220e2133c4570f1609a2067c029019e210c1338321285623c431a83f5111d0c86014954b06420eec23e92390f6a01b4881939e88fb18cc29a96971dde116c174877086431e541dd87972a26495c14e87652d2e116a133c84304ce033c014832114de0fd491c942b0c664ee454295e30a6a492423e877310c631146298bd518762da450087b71f82289c932880d2c9911f629a92492de61bcc8a14321819e00a440b832128550f563868e3a86431e54b764267819e00a4086874d10860e7c43088f11eb2099c1ea832128810eeea10957908b6544c33b931684cf033c014810d0e9a0e7c43088f1108650ac014874d073e21844788f5904ce5bb418086332c5e11f4190c8630945099e3a6839f10c223c4a15874d073e21844788c0f2dda0c04319962f08fa4f9a067c3b5021a00a406788430b2a099c1ea85dd07764ee435683212a2d0eee4788635111e222c97483bb19e51776014810d019e210c13383d50b2a0ed4aa585dc84cf210c0678415021a00a413394ff10c61a822cac843019e10540148817277216543568863188a314c5ea8ba3170e2da41ef82ff04422a5a356cc4318b231445d08e7916ce4fa44d0870d1aa51a865ff8c1117aa2e8c5c38b4907be030a2cac029019e210c40b810d07aa53fc431938287ab01241d48e2b08b6024423e43219e6e270c4318c43187231445e98b85236e2d9a067c029021a033c1338f5909464f440678029021a099c7ac84a300520434067826707aa0a744218f332bc6218c35040cf87aa02340488843019e0ed408680290642177423ec74d009254bc1d4924b0d66491a190c3d50122210c0678029021a23c431a888f1116165476a83cb07ee4ba43b986552ada0c842d385650e3e0bcc12080190a02147437f847d188a2f5461d8ba3170e2da49318a9488fb2d3423e94b3118a3f8a23ecb8b118a2e721eac029021a11f413383d528551a865e984211b6513562d084e925de4f1a1eac029021a11f41338301274a19cc29d965109aa450c7a58a6507aa48f226ac0290ce6499445586332dd511f642180cf076a0434014847d09aa177654284fd90c6545a26ac0290e9a0124a9783a9094a4cd4a7d90dd048911f64788e310b2a3b543398677218e4d2404a8011001e1d749c087071b8d099e4788635111e0fe497485a72365033e014810d0e82205c13385dd00965834067809124961ab43538cd908f9033e2ee82670052205c0868741019e210c12184fd09b219ccb2884d4819f099c01488171086033a2eec029102e0434350942b053a231c2ee8d950111177629e84c12d6e56742ee48c7a4f23f02350c10d0052210c13388170e82033c27e84d90ce6594435088db03fa26e446386dd1e56132ca73807291b73bcc35048c793723e12350cc8f0982022a27ec8170cee054435040cf8602136433980ce860319dcac742678052205c086874104ce0c0427e8091118e11f400b8153279e470c1e4841300de544c2a0871e88fb236c14c83c1079211f40a58f850db1231e048829d101a0bbc4638d9511b5231e4638f4a91b7404c2608088918f11f4a1a44fd8e82210c40b830104864e94339965109fa135240bc635125513f646d8795274a5bac339853b2c5e22ac91396512d21033e29d80cf0c6e09dca8944d589fa205c45284c109961b5426a808a914b382436e48179c121b6227ec4fd0dba1b5c4dc85b489fb1304265808b08fa1b6426ad4e70f6111f654f8e550b690c060a8957684cf210c3a08029009254bc1d488f104ce023492386ab2ca204448334267a66a09140fe8f2b1fb20a12086c02910a6087c014826711f60c040868de507d20e6c19b847d0866135427e93bd078e3e1c8bf44fd9ffa231c3a4804e89ab23ec1cd847d086610dc1f48de51666080c10593bd2a263e3430e94c31db911f61f48c93092e071c9de410d8602099c014922511f6043421b8433086a3e1c0278e372a9a2a24a1587d714ae13f42d2867310720c5423e95130d7504361338029244a043440b826709aa043238fc3bd0c3904361338029244a0c040868f87009e210c71b8a89273655343eb942a821b099c014922506021c7c7c3804f1a1e210c6ce8e37151259440868f392a9a13f454d8b9928b201c431988a489fb169447d951f015e544cb5386bb09fa071475680729c6f373c33b89109b3b5b84b214d0f80521c7c91288fb1ffa210c54496511a1e043479c954d0b4a20e441883152a261ecc452d6a70a5a2292687ca892b1e55342d28a5710612a2633986772a991c7e01488fb0e763e1c38f85ab25d62a247048ff8951316ac97587a10f5a209ca8981c502962a240c0471f907220c418a87ad2a26071435f43018052099c38f8301244a4234a154a6f87860f040a5815322fe099240bc7d92855203614e8f1289ab00a4912942b053a13543b544ff95364c9a26ace55130d0f560a58f848603367418082670052489447d84d507aa1c7c4218a6f102e13fc22d96510d6a18cc31b92391c6e526227fc80d015e205c047939b09fe1fe40cc8d0f2dc22a9c35b9239010e440ca894a6f8052099c1808d9d0e3e210c26a8f250b5616947e9845b001e004c00893492dda29ba7e9d23902a2584c1e386372a2645fc14b8e9504c9))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b5e14490951dad45be6288b8107b22eda768ced107853b5e41e8ed7189245bc8db8f090512132425f883d1dae312498f868b0d12492451a8e7925d2535a8dbc83d1dae31242e1916f8c76535a8a1d2391cf144ee31d888b111e3ce416587aea20720f434296b89daf3b5c31d86890d16440c87ad0f5001d440e34586890d0a440c887ca971cd1440e76b863b21eb33cca3650f189da12aa846c51d0a3e01243a84ed7ab361a2c34486851dae2a5ca814ed79dae20f434295ea9daf112c76b90f125d642340a983c2a1e3419c144508d85121a2434592eb1cf232bc0444487890e12349234ed7907a21146318ed71e6e1a144248c6710ae28ac6b88c630b8612b436293e2a0cf01c4a1e4ed79dae227c6324ed78f561a2c34482891dae3ce42a092e9249239e40444f3989925b1a76bc4bf2d8d395669d8a4a851320f41448f391caa354c62a8ed72add3ce641e828917ce30ac42385eb18193b5e1448e551e7220f4573857915123f8c661cccf2d450a2672a8f39108a20f483388b3255a0a243ea88b11a7640cc52581d324663b5c58186311a6e56d49388cc2a0cf395479c8845107a3a6c3188d37192e499430a853505121f540c990dd20664234661c78b2276419a144c2891e72395474d863124ca34dc42290f103a6330c94d814f0f2e3b840434cc39caa43c46618e9aa1e3395474d8f390c62325c69b857902a2211ca7242899e723a6c3188c971caa185429a85b11a6e0a248784d7f97d235fc60750f19caa3a6c31890f1211a3ce2878ce9b2e4e3ce43188c970af2539229bd057012214ec29b808b0eda034c0519562a1bb499430a86190a6a05144c395eea11b4994ada83d2a0cf579436c505f8faa40ce2ff8ae6a027082c8255011828a326444e95ee9fc718ec3cd958a9fab238c7f44fd382f63b627d7c8b3255a20f495792ab1efe10e445887e12dce3ab279cc8471e713e8e384870f17c93ce672a8e9b1aa620f479c94d89ee30f2c73c4f39aba2219472a8e9b1aa65132795c83d11d63dfc21c88b10fc25ba26ddc3111b753c96189820505091b460a984ff0da2187c2bd883505720b0c9284ee184021b6276ed49120613b666a3807311260b1c36c4ebd877a326c4494eb791c64ab274dc8471d350cf606c833c9d6b3bac756d5072e313a6e41e94109d2b0c4c14282c9106939e6008829928660f0272ac83d2b0538ee1ce92be9c6f3c2c8b74e31a3a654a270dc625111d382661c8b8515e62d9a6e3c14f1d4136ce3908bde8e2f1c5c61b4da198a21c5461c42598622124c12c82cc9b3b3f341554d958d9e02ba6a9c8e1255934fe6b98fad28c230e2687c0d31665328e651955499e7112c71f4ca390ca3a6a649c1bb1d791de66248c370ef23152643cc3928aa58725ccc3df05552b1e5638b88842308442a08ea100de386a5a6c1b308d12cce88483f105760f1a54ac3df15292c4e53792469537046c9c74a978d121a2c0094a95990e297a544c6890fd6328a542c00f002600e2537c1cd02ea295e0bc85c6945f20b496690f0944f4c0c5878fa2940303342e4492ba44e0b246d048dba23e1dc2463c779152915ce2b996c69157137c110836b01d6482c94048a58a7a38f240bc7e90ee114de30f861502e614da3cac55f0b651c7e04686a88df32f4c2108ba08d533f541e446a1907e087a30bc12d009517fe14b87910ed5177682f8c3a89ff054c27f8cd88b3f1be441a454580de15122cac53b0fce33e2298c293078d13fe8198e9489fb2f548088b6889b34f3c88744d591e6364a251cbff17d617fc5a4447d99b21854a57803f0072346429043bb89da1304553432189964ba210fc83d043d0c063a683a9162509ce47d848484d3160c28e426780e218cc98b425580920ea4833421f9082033a086d54307820f24161859e819f00a4429821f005204340678255012654fc3a385ad073657e43398eb708f2099a12ac029019e23fc0868dd704aa37941f4839b29924cbcb08849d066e45fc0e393bd078d095601480cf11fe3dc408688431bae0ed412a8437086a09cc9d286730b421af40e3826884e710d421b88ff2ac258441398673274909ce21a843708f248242d096290026004400794f084ab00a406788ff021a375c444825504e61eac18086730cee4e94190834d015e21749b392eb0c6615a435f853125f10d3647f8dd71ffa57d2190c5a70d524bac75a93ef00e50c06067802911fe0434444825504e61eac32a96511dc24baca4f83c102a2052c5278073069a56948a184d5274909ce067802911123d64421830104e619cc9d2829d1b2a04441e48a2f0c2e4e0c6cc85e905d7218c5a342738052043406788ff1dc2590a134c4fd29fd095601480cf11fe04346eb87411ffa012c12a82670ce619dc92585a70d524bac24c83c105be0ae4a69426791fe1d046eb8ee125d6527c45283c10296130454f8073193e441a067c029021a033c47d87470b5a2184421826904ce581ca9886731db109a623e86771f5d099e1338029021a033c3a388fb1086218491285ad04d234fc339867724960eec3a38ed504e6136441c883b05d613fa134c74711f6546c339867704d21e843d69513029644fc0bb83c284cf00a408680cf0e8e23ec42185ad0642099c69f867708fb3bbc87a845a84cf1d1ca8d867704cd0c86014810d019e1d1c47d884310c2) (ReplayFast.packedGroup 6 0x2a245814a2f907a3ccc13a8289047e33fc4248a2f199e146c422883d108e3a62727ce4f10593a660e984cd18c612b454d804929c238a69ea8a2b1ae24fdc3648e9910d24b726f0d0570ee63b7267fc84719c6211c144823f0992522c039883d099a28bc28d884518c612fc256827519fe074c7884cff8af233fc6f04a2f851208fc28d84c9097e09d431d92ad0c32404428d863b0c3208fc14484c904ea38a4036948b145d38a60398fe302a9146e28d8c9493d31a2c34489e90021146e41e8275047e12b414484cd097e21147148ed718c61a2c34486850992522c039851b1e232a6c01c804900222124a70960b27aa1dcc5158d71284a3b7696893f68a370a2411f84c9291601cc41e8275095a133425f88451c523b5c34586890d0a02bc28d87510ee60b2416294e118c64f8c6a68ce7002208ac968827b13fa0d6c7674ed78d121a142bc8cff1a9a3baa714c83d0d0a08fc56f863b051209d425f88450d161a24342948b1932222c05788a3153657dc01c4d55a44e4b0a11fc847047e20f4b5c4cb18dca310a11fc847107a08fc500ca0115bd2a5e5448ccf001d08fe11f9362914b21a461c423f952e170c4528275108a18ec31c92cd051220f42e48cb103a64a245818847047d2c0e047853b1c7908fe63181d30b66492c28e811f009204ac26d8501003214f4581823f15460d643db94e127aa28c467393e3198e3552658c27505122a2467f8ccf1e6d229613a88450c720a2404885790b66074c4528017108e32c2452c275012202342bc88a526c537e61d7827c914b074c14485c90a3a033445291f69bc702342bc81549963140428e4a978b862a5c64ac83d0d0a2b7a647d39118ce2e0a54bc63904ea0a242e480cd152e27a63f68ac28eef022414896ac8deb01bc0368ad30f6a14f4b07452d8e8a4c1a23eccb123a22caa13ac289107a09d4459847d1c524aac31886150d6a1684516949488fb4e1c89d4275851209d431886751a6e44a46a986150f5611f451680af011e16842c186b50d6e1494476816d0392049c8b5447da92a09d613a946d08fa09d476e447d84ea54442e1431f8b0612a475042db87463c4213aced7051220f416d8275099a40fc4228e21063e14b423e94d88a5b0a2426692cd0c720fc453c8db11bc639e479b447d9dae09d416d8289099a2124422903f0c2a18642e5815108fa01c41f88db11bc637e223ec1510fde14b42ad847d04061b7a23ed6a7192a28f404489e9003611f43dc874515fe4e0218fc63b1a8e365a13ac2db107a09d46248c8f29ad09d616d8ed7051209d425f84c91ee21eac18f92cd0b822ccc884815303fe5aa46a6431f8512132491c94af25761bd414981ff07820b3491d84390eee0c7a7b8c2db191f20f431d924d1e6509d616d828918f25b1c3d585c3259a18e453c8275191e054c687427587e236c414981ff00220f04166923b08720c7c8408275013d323e16d85c3259a0fc46d88a79051231e464793a72e3136c6225920e8eef0974b0a46f5a076479216dc289107a0b6c26685c30c762124a6c8ed705b6211414484cd0b864b342e486f51bc6054c066861f1a32160c28e851f0e8a012a37ac28905b613342e480b70b8636c496686f50ee61ddc93a83632c32220636f86ff03c634c442b46f59dae13fc16d8289099a170c41e863b1b62211431c92cd0c424a2453c86ff0e8a4f5437a8a2b147622041e583c11cf20a3c79bc0131d19378e0488289099a323cb0c820105261d147354db1908a18ec9668289099a312c6288c430f7236c48e58b669b631d14b0c42db9dae20f416d8c4929ae20f461b8b831892313c3ba8b1d150e0a2431d86191d6e5b1c30a8d67029612b45168ebd25d215ac4238849078230344228b9f272210546318c410d8a1ee44fb8db11952138c8fe4a79889a05448e142db907a2124799883d1dae29e431d82db0f5602bc4228c630b820a2425f84ad1e6e18e431e8621211a3dc47cc808f108e378c024933127324eac30f4de39bc64f527ccced709fe3e7a7b8c091011a3e6427f8a3f01123dc4440508d9896314461c8b8528922e8216dc83d05b63cce4238ade921b1c5461942db8b9203344228f33109220f41448ed714f218ec16d8c631e6e4b343108f9f108e42346478adb0526243421c8c6710ae28ac51d8a5f2419243645883c107d62432846c58b0b0242327cfca790c723b5c42380dd0c3e527c750844d25dd0376308815101ba39a216dcc63109231446218c4b0f722e1479b82db174216441b1891c9e672114424828914f2188431e86390c7620f463180910b664b34147844b1e6e1eac16d8f99147e3ccc4404f9993f6247c42b94b518ce3e6436342db98a22e145d08c4305b60d8c6908c809f33078c7cf42db9e6e382462182db2d4933265c28999174129e676b86151a320a2441e85c3095a52bc95d8a2d052602444238583109221146318a790f5602bc7cc8cc915bd3e6679b93d51cd628ac0f18d710d963e6253cc83d0c2a0a242e194af145a21146318849108e15ac95d8293095a359c75b92e918ce0f044498857082a1dcc5158a31145235c46638ca90d8a4f246198c3514f22c345628b9718622f2494b87b91e9d3b5e41e91b718924c7c41e91b71dd6112c71f8ed6a36f46dca888ed6952f1a2c3448a9700223a328dbced70d161a243428cf32a29)) (q (ReplayFast.packedGroup 6 0x43441e8289020a064c0e780dd11d610e40aa88b10fc2170c96683eb14f239e40098a85007e148a0e7c83d020a0a240c98af71b11037641e80dd1e650556082815505110376059810d107a0a240828193039e18e40aa826901b9055627f815302aa187a06ec10d020a0a2441e81930166073c424863d0c42428c06e85a3108e149c28e8111009213c411f80b704824ffc83d8ca281bb004cb5180111d425aa406e426982a2113491641cf8c2a186466c815125de05540088541007e2a142d48f6082ab168c13440b3907a04140868289012202347bf85c30c7a073c4248155002e02cc750941504eb3ccc11fc1cd04e905560e785c30c7a0234086883d051204140c98e3d19a220f414481050326170c046810d039e38f431e8155063e21147bf90a30456465c799422b85f608aa0e7c1050b864b341848621021a3dfc3f1883d0512064c851884508962124147884705e6085cb0c8db107962b7c2e480b70482319c0e7804927c608fc2914241970631543bc8bd127222a5211fc4db047d08ae3bc8240821b20f43428adf021a08ac069883d020a0a24344868b001e1f8c0c9924d259a0c246aa889f106508ae115810521460434344868b21e90a36024827e83271ccc0c9424197062ee461b8bd1188206d45b2422b8d121a2c086800f048208acad74241821a1a1441e8a008457005c08290a30512054c924844b078615042d4855b28d61512086c68b0d121a1441e95190512090426484bf021a1a2c3448685020a20f43f180892286524429b863d259a0c240ff828d1aaa52f411580af106a400c7a085192a4114de344868b0512132425f8089228656ba120d103021908de3d68ea2821b1a2c3448685107a54641448241097e04148518089021a4b34307823728d9146e5cf8b65103e310211bc44b0eb108ae227823705e5043608287e304823c2414484c9099a428c41e810d108a23ac1878441032620cc3d98c9f2d05043641e868515be09049c48289097e02247849683051204143f1868b0d121a14851883d089639e40a582991f0a104c801810d015e0c2411b822b106a0eb428c924684831a2c3448685107a09048878eea8a1b1cf4944440b9066489c24a84991f6e04a42e44241820a428c120946c85f741eca5d8d3f145509d699883ad0265090667985c2847f3bec67341cfa0f652ec5158d732b22321c43292dd1991072e574915715c9041641e8275020a18c433a8d371aa6185429a81cb116611dc35c81bf13ea52820e5c1050cea34dc0e580b122d5072e13a81050cea18c430a8535107a0a248948d531a6e499464b81cf215652542e384ad0396333c0ca8849108a1ae444e8c6311da57bc3b9942529c250fc5158d711db9072e0e5875d2d460044a0a801b2dda1c544228439089254046749078839f09d408286751a6e0a248948d530c62325c93281cb107a08fc25681cf010e065442286b70a32041433a8d5304ea18c464b8ccf051234dc0ca86b911da102c35b8591107a44a4a708c63033a4a6c30a85c7109202dc8708c67026e215c1d68a2b146235c46b98eb1284a37843db87612e060bd4404916f2c3d073e8638d8f0eba5a8c5938011108e360401c801b14ce211404a95010bea27f457991f51462275496481ce847f525408241cf9ba202120e5c08d0fda1bd46f1410584ea20f408292ab1faa38c2082c275051220f411f84cd099209040e582fb01a6073c54b850d0a3614dc0a79145016a041456f4537801e288c3f585372599146e144823f099a132412082fb04ea072c0e78ac70a1b146c3da41cf802a18ec9a781ce85f720f4144823f0396211412084c9097e09d417d850d010e393c14a81ff108e39ac7578ade8a1b08fc12081cb05f620f41448275097e2a24b518011240d0bee13a8289097e132417d8a89099a02342bc87ed011257dc3da82cb05923e2419d85c10c310bee41e863b1d6e436c4cb924d19320bec06d884906760cdc0fd83b283970904144823f099209d434286890d16072c069800f0fda212428692d91f5202d4309814900e63f1c28dc2cb05923982286d2cd0c1a35547e341cf81a618ec7ea90db132e4b640e789851931072e34586890d0a0a2411f84bf107a072c7348eea839709d4144823f097e1324120850d0d161a24266883d0fda0224afb884913d21ed416282cb05921bd444f88ad246a49343bb833b0396126472f450d913e1432120c847109220f411f8cff108a12b414484cd1cae09d428d8a9729c2074c63182410fd62a6c714804915bd09061208e57047e146c67182890992522c96c8073051213242668275222a2b4c00786110101090641e824115bd2b1e7a8960b10590906144823f099a09d43f684c91cae20f467f8ad3109202442d988450a362a5ca7081d318c60054a4592d9019a492c039861100920a44b0580b504824f5416280e505e628a45638441195236345d84a978af22a5a72bccff0a360a2411f84c904ea18ec30c814919323d42563c4ad29c2318c56d8ce71cae492c0248ac727aa3a2451585ed1ae2302caea8c0e9caf395c4fe8a3110ae0d8c5d0886917112b1ea708fcb158e215c9f187151d331c745b14ac7945628a46b98ca9068e2b1c5d04cff907a1a1456f82750d12146c345800f0fda2b0c96c4a2f90ae28ac5148d7119521b141a38b968a3709d428d8a2f1513) (ReplayFast.packedGroup 6 0x224c15f82c9078259ecac445dd8cea57842ee886b18922f3437ad50f1a4a4a8a2eec6752bc2177482e87bb08423124706950f145628cc6b8892514ba1b1233ad2df18ad15e670d85c289ff02049e98081121618ec11fce1b2d8d020641e823f0cea1d6427f8081118e1bd42bc48c7810208fc470857998aa15e4ab7436786ce2d122bcc0810eb215e466140818eb208fc33a84ff01011dde3c88ded10651c5e16282cb093102063ac80810eee1c5c46347778e2e1dda27fc0910fd613fc29d87eb047e19d467c969d0c3e5bfcacf496980264d62463c8472ae251923bbc0810af2333c88088470eed227e2c88eca905318dca89881f840e33ea3d9c013001e0044512477996a20e0459847778bce4ce23acc7591e761d64423808110ca516a3acc71718aa020485647179efa08fa37ace53047d1b463728d212a1d1a7601182aa8d1730244328c0e8b2706ec2c946899fca3032132d53904c91a160a88ea08a6f0f341db451b978e309227fc53b222a1dc458180150541114e3e09260881723acaeb43d38442094a1e7c69d10110d3e58d833183b6091218fcb9106c62dd2184c2bb05450bee1ce8334855325fc4b4428f8bce2ae2144c289189e3a6461a42899e7a45ec5b242758482313c61a871b17c90906120871717cd08fe41e823e84d32fd45e08b8f17e61c0ca8742418e2a36ca11fc08119a9074e61287091851073e67d820700e5064e1b48c7482ab25940f9414f879e119c15483b6821b1e4c5679470820b3a5c5ba40dd984e308c5bc916916b502ce4478e37111502061448105010219d44748b2881030414851883d01661f5404080dd029e395206ec10501661f5404088b3214620f495782892bce3dfc1878441158620a406e4081839e4b3408280b30faa18f44c390572dfe20f414495e7021a021caf7884701022b7a086c0b3021a05540c98105214634ec6bd41cf8166325c0aa810d020a1f5486e884726725c6441e85ed2d45064e82f810482ab0a2408280b32bce055431e80dc82ab043430c80b30af20234a4b410d8d161a24342883d2a320414144883d032602ccaf387d5113e0434a458c94821b261c0398309106503764c395d8816704148518289107a02cc45992af01ba05547bf810d03a612fc264823f263a185430f863d259a0c5413481ce83a720f413a80dc82ab037408290a3107a02cc95788b3051222b40a7830f02aa13240e9931d0c7a38949a941559c4231e47db849909364c7419886390b95053e3458689020a428c41e8eb481bb0414851883d01664abc459828902aa12fc264814f1efe043411f86150c3e18f4966831504d2292c7178f9501ba1f6ca8480870932090424d4269820a0a2417d8dd2847f0a2426484cd020a428c17d823e829f055408290a301663c240a7946c83a702cc78495a1029f1a2c3448289099212fc08290a3107a4abc975814f249239e40448ead1469055614780b3020a428c41e92af0b8618e431e810d1efe05543f08e2f08864b3418a88490fb6211c0e9961904d24d8c06ec01701b909a695788b30376126c1d1826882ab02cc0868105214620f49578f7f02aa0bee42281d2821b0414851883d021a4aba147c8a90166170c0a7868b0d0a0414851883d255e4b3418a863d11660a244248845115a102c95788b30e7a1d2c1348a7b2cad09a614792af1166172411e83cb04d10a3e5c18bb9186e31543bc851a84d33f942298fcb27c64ffc56d85ed184e231c5ad423d893204a424a414f8c1e18e408290a3107a4abc21c922c821b3ebc79540b3820a428c144883d03260434059814f1efe23ac13484cd097e132411e931d047e185430f863d259a0c546e981cf81ba3e5456b8498829f212441e8f33021a02cc0e7863d259a18e41448269097e1704147883d020a428c0a787db29ba1f8c3f0861f1f2a39b47d69418842341ec42b414f8166073c966828904d2170441e81050326053c2d18d55267a20d20a7c10d0166073c31e92cd0c720a2413484bf0b820a3c41e810503263a84108808d108a053c0ca80871cda07fc1a793090675084625f82110b8218e4966863d039a38bc0988d550612146441a428f907a48e44249109166629e419b820503fe054c0e683b3007200ec098427598f23cca134c0b318f239120e7c5c32b4220f40598289021a18542e18a2d0b0604142d184c9032652bc95d8849247207fc19a925b0a4a098ca7340b3821a20f414481050326428c05984cd097e13240e78f7f11d608f411f86150c3e18f496683151ba6569c7ca80dd2a12021c24d933f093209064239309058e39ac1d18ade847f23aca6e8a2d0b46374c41883150f6508f608288eb1efe3cac21c88b11baa1f8430f884702a25452115c0490261073e7228241016618f40e79491051212fc266810d107a04140c990a3108a2124115804904d2023c2d1823f047a1492134cea1042208fc0ca8130848302ccad081cf851202cc264883d020a04340c98849039e18f496685c104d209d442481052146211c9cc811123b21b420e7c10d10920ed414480b3099a12b441e81052146064c30a8619145a160c42281510296168c423939915be08fc29280b700924fd4a6c8c6720f6215c5158d711ae64efc64340b3820a428c059946c82ab0414475828919ca0f4c31e92cd0c720c546e98e2e81bb371c71740b38166))) (q (q (ReplayFast.packedGroup 6 0x5aaa59fcd8f08ba13bc1f483c7052e0a7c039803b097a3e2a2c7c35504ae1d3407b80f90e8a448c07f80fb0e960e8c02487ab18fa00ec59f81fb28be3e5c20689ed1b1e211c7ac94f90caa163c33c8b2298fb31d407c8101224603dc12b874d178e1d14024801909d62ca428f84bd263a01cc1028e4926ae091263ac3a301aa31ae0e08f189653517c25585550af6150a1aac0f901fe03ec1d1804906aa2cfc275851f26f60e8c5948f1903822bda594c3a301aa04745944b3f807607ec4f68d8f09de147c2cd954486ab03e407f810101f603dc1d1804906aa04740e08b3f1b1e2bdc25e803b03f627b259fc091167e006425e82451c9201ca59fcc7d00750d5607c912304ae1d147cb874d01fe0e8c0248f1901aa2ca425e962b03f627b46c788471eb253e41aa8b238bf2515a1aac679164503e61d18257167e03e46358c7501aa04741aa874d109231921aac3ff2aa209ac1aa8492990f13a428f4c7598d6095c3a683a31ece3c6259fcb3f18d703642e4924d0ac6355a59fc2570e9a0e8c0248b3f1ece491a5e3c08100ad2cfe12b874d074601240d181bb034a3c6406a8b2900e22cfc2888bc718b63bfc8ce8c659eb253e4613c5e70bbd2f1e0d286b718b52cfe0d18b290e9a2cfcb1584bd0a3e169c62d4b3f83462ca40d2874d0e8a006462d8b238b4e147c67586b695f707ec1ff93d684af03dc1d1804904ae023c07f80fd037654cc7368afb00322c8a57dc3a304ae06ec78c80d51cda03fc07b80fd0092023c9259361040a0ccc03985a70abe15844498351a016316a12bc25701ee0e8c02480d90196035408e848d2c560d4429184e909d6363c088893d8616512a246c01903f624f46e28011091a13bc58f4351ac5612f498e807306220d4207bc3a300921ce458180f71b1e13c457d80cb109a212c08840f78e720e8c0248ef901ee068c0dd80871e3213b406a85250a461574594d31d102a01ca581c23306160a0a1a8cb030506124c1a8824496070244046830b0506019c2494afb8746012478c85250a4607042ae8af7a63a4dcc03945df9b323042246c03b02220d5e0fd822d0501095e1d18049066e095c14184891e31095e1d18f1907460ce412b81fb066e355c02481c70376123409a804906ae08cc37d80650b3614921abc357048a02441778e81271e177c2808ad7802e0442567c0f703763d7a563c72d0dad2a5e2c0858d0d792a262668f0494f71d049444a7981b60e84965813890ff210443f4a678be63042525c365044233c47284a4187fe23cc4464a2591e222344458a238c92265a500c39f008d27d676f86a093d30cdc91d80db059201ca4c2cfeb0dbe082c101929f0ab201ca4bfd25914c625e60bd8d4689ff020427f942a8bbb047c2f044ff83a618ec30a92ad0c3213fc3788d1901025b1c81884ad145a447c2ab94912576160c9fd82c9193e11ec91d90e128de21ac61385ed1812212c2f08057023e149227fc081121618ec0409495206228b42ab949102de023c04892e91d7a42220e9c08127c202040e9934d268a0b5433886f1227a074c040934d268a0b5437888bd08510b56a43948483a702049f082d503a613fc33885dd0f9251922eed1290de2513227fc4ff0bb91eee2658ed88d5721aca3b924f03a1177633a94f7234d06260c48187068913fe040942b05aa13fc8d38603221a5b2227fc2d5010242ba16ac08127c202049e981d30f76177416a867510d6566216ac08109fe0b54a1882d51386318c040865510d6309c5cd8c3d15fe2d842f68c090d0e1a0c3d9830b12f20c8c1cb86aa92f318ec0408b7f06c631fc9c98a31042e51dc758843527ba0bcc3b982bf201a3ce43d747bb83a61bc43388675118e1bc647c8635167d177679785dd185217b489545dd8bba0b52355c63b01025b1c8188a4127124f742b287ef059227ccb8545dd909621acb5742d58c7602045d18c4d18760b54a52836f249a2d2216ad1fb048312b4b63423f81023fda0e9c1d301024f820e9c23f0482197404081d318a630fc6288bcf173a4114523891f2a1e3e8c88687ba83a708fc040824128560b54384872117c2074c33891292d11074e040890b03a64e1c37842d585aa19dc338865d12f24114523891f287e215c63390ab19ee1aac2ee49798ce20204a2291290ce90b56040890b12f251da11fc08127c2090404093d3010258d411f82d5121b43445ca42d598c6197433a9045148e247c134950f05a908fe040890b0c7608fc5204241810250ac040824128ed1d661ce94808bbb215ca1f835b248e44b41b49527009231aa120c2410bba02044bc890b0ce21d62463c86b28b51d66040875927c1177604093870c76242c9af8a41099e4e246ca814b1db1090612085dd189e1eee5fc85f90bce30a43388c0a8bbb02049e9808127c209042ee86710eb3516c43586748bbb177434ec08128ed19d604084288bbb0204485865d18ca1dcc33a888f07ea177434e890d18911a7657d871527bd1776485888f079617743ac8bf7159a2c546248b9b1c1a30cc5bf869d13311d663ac886b18751d669ef8c6718fe38cc5158d7310d65b745ff8add170e008c19346758c1e331491391d684830204a3b8081048213fea178c52848313fc04093d30c6208fc33b86730c621974040935f095a3c249c4916b249219d412085dc8ceb12fc26492e90fde) (ReplayFast.packedGroup 6 0x212c71c425784ae5a8c0098011001e2f1c51a8d4d2d52211c3494a35960e0044009800f007e00e45428e3d146a539271ec5ad0a3d2a1658380110026003c54291f50bea28d499c4a85960e0254542864510ce2c9a542c4ad160e004c008800f249a431c54294e50e7a145c3a589e727020ddc0f790b313fe27f469a8a311c9222ccadb86bf0d2e071c0428fe7064a0f7c9708a38950b0044009800f146b5aa4385c86d2695095eb518257002600440078a170c065c64a7296a924be4d2a12bd6a30022004c007803f0072148c29285ad2e3235342fc96a91096296404a84cd109e211c12b42558022004c007803f00721bfc51a809504aa5a8c381870f0e1238f212aca35012a1bfc0088013001e00fc01c8d8f150a006c380870b0e1a1d7450b89d50a46210c266934114b209548fa85e910824ce2542c8411c9e285c0088013001e00fc01c86ff150a2c7c51a809513ce1c1c4ea88431f0e14942d6971926720cc42f791f4950b393c50b80110026003c01f86ff007214942d697190a4628d46c784cd107a087c52c86930bc62a12727ca35012a004c008800f0e26275442093390bd617ccb8c827323e928d60088013001e393c41f8a349c9f003c0088013007e1bfc42593390072539471c85e70a46006c52c8715099a1d72724c8570dfe0044009800f007e00e464087030e1e38f64b4875d142e148c29284cd0b5a55aa71cc0110026003c01f803929ca35342d687330a49268e69489a3099a170c3268e8c9c6f01b414b92b09c5f23dc7a94e298f2e4912542c5e12671123e04084151e260a5c24780730a6a1da43cc93a4891f02049a4841500de44c49d14257ae324d24b5186930202095c3018a1684af5a8c0098011001e279c3819213117e00fc247885720f20db41b1836f13aa431c12b91f4891f5a8c0098011001e279c38184ad117e28ac5198d71124a1b14364886b10de1dcc3d989c72746078c9098011150a5a8c0098065001e5ccc6cb90c706c607bc4ea827f05020bd4247808508424952247c3ef091e22526f6c5c30c1a12aa6f1c421068a226c072865d0da2136c2f0433180923b541d48b13011e0234925882f23d20cc41424de1a54250ac96687d30bfd375660785ef168d374e2ae85630d7536ce5278a0704f536c63218f429b1b360c246c0db229503ee024839d01fe03ec246803e9b0b036c90c4d818ac60ceca9c85c10ca535ee42088431ffa071c6e78911011e4ada6abd24b011e3f1435a86bd02f207226a9c841107e1d042d688fb2c0e5844048839b24564d0c2c585249a7f23fc6eb4d37a44e05fc69b4d3ba44e05fc36f8d378ac6129ca5180729a4b489c36f4cef8de633ba690c849172534565828081164933fe4338ba301022e4a67bc5651a6533ce6ca949499e3069409b465780da195a674c3c70782067c7774ce7a0e24aa475f48bb974a22ec5dd4ce59f423162671cf0f180112de5f484b71871333e5c98421178933269548342998719ec35a4c75879a31d2651c6730b421ad264bc6451c35325691c84c918f131f65ea8b8724de316263ad0591bfd2cfe97483c296532edc5d88a7317652c8e435886d18312bee46b8c7e959f2a9c71c96fe952b0d744688a94950717f462b4a378efa3b1a4f6c88f0f363bfa4dacb490be641ca4d1c79d1d451286a42955c855b128427342498d8e201c52882ad04922392411c67926511a56446888b07ee3bfa348cc8b249a16a6913930a8b3f340406c88870923265c243c4c90b990d560d2810086a301241d18b030a4a38ac276933a869f0a0c140831104250c060398d471e29096602483a316060c5c68a8b1b00ca06ec18082c905760b1c71582588603012402b83170746345458d822f060206ec0398213069e361427684c10a420d442c9849d034605ec097435190462b1a1a7c3a301922b3a180c06f00e216a410984cb0f5a167c29040f991c6110c24b40f7874601241a7828280af03dc16d8049074604d40658dd101b203e402b835503760c041a885e109d65aa21aac05701ee4ca41aa8c7500921ce427885250b3601cc102831116350d5604880f705b606ec1d1804906aa1d344218ed5090e1244980949286ab03dc02483a3026a03646e88c5a80af03e407b8049074604d406c8dd100ae3f143a683550d1a316a1aad4f904df2c8c7ac405781ee0b6c0dd8049074604d40658dd102020c041378049074603dc16d81bb060237440808c7500ae095a180c1fb13da004212bc049074603dc09a80cb01b2374452c8a371096213c12b874d1505095ea998b1e80af040400c80131346212c42388410d26015c9b0937d0b7908f627584e902031a44040869481f303e407b8049074604d406580d918ea2bec4da82db037613a400989a3061613ac27681010882019c1808850820303dc16d8049074604d406580d918ea2bec4da81bb09d2004c4d1830b09d613b41ff823d11c623cc42840f980920e8c07b81350196036463a8afb136a0ffc6e880f92b0a01ca07cc4bd0a46147c3a5859b2b86157c44940f78746012407b82570e8a1d345e380f9224603ec63a835507fe2bec01d84eb1b9a0cd408e820504d601cc24984bd02022ca428f458f8ace194a1aac3550b1e040607c80ff01f603dc12b874d178e31d40ab8101074601244238b3f06160bb413d8e4903f601cc01d84bd0a66)) (q (ReplayFast.packedGroup 6 0x37c00a80170b9a1b844e389c513d2034c42083371bbe0e24915885f00e2172468784d3029a2a6c4f6c09108b527a604588f101125522132c2651135271e2e686e1138e037c00b8015011623bc46e88f311e202241fa957b13da012c4208a17279e0f0c4f490d50f26210c42c845b0dae023c54d8d22942f022c1fa80df016249a24f4c3f5078e3e3403689e88b9b21042e649e980e20afc3298d968b9b3f442e689e913db037c1fa80d31cc2082c78085c693d30224a16808a8b9b022c47888dd138e037c479808907ea27142e689e7985e27562f78b48938f037c00b80150116237447986a113563364924917715263c224e2c0df002a0fd46ad80b11e3e377a2e6cb0b002e00540698e61066e377c1c4807105920aec5998ce9029a116c048853f0eda523c43585ef1681037e04588f10112037caa4426590da1ef460d40df81be365c1328d4701b6002c36a85cc84cb099406f808b1b2e23bc4e283bf0f5d2716b338c98936f036c64c49a38b86171c2b287ee84cb037c6cb808b07ea01c442d89e881bf022c04483f5110626ac53b80df1e020aec81440df84ca077415d80df02fa49a206fc0df00e60cdc6ef856310be1b5a045c3f5111e268c04589ab8c761a824d1c3f5111a223c2b3875d002a0a8c7ab8073237e02c496242a380da389a045c3f5111a223c2b3875d14ee0afc780807304ca05f40ee8dde81130fd41d08c8b066a0cdc35080d5019625a415d8073011222342b3888e81130fd41d0833701aa322c35080cb12d20cd40ee82bb11e623744218089011a0a8c64c808700e6023c47785331d561da2044c157279e116c1e1408781160224043800e92d30fd4976892892a73f149c7475d87ea22344478d171a8e1ea40b9953904063e32385c8e114c6288c446431d8f2643da12ac2211462331c38886e6812b0b1418e402f805e1a52042c2b904fd01962d6874b0a4900fe18b874b1e4100e639a8a52805f332c4f6400f8036210c00d800f005e20f49a4400f810a47d40328969001e0044009801b10824ce401c953f1222285c2f59718805f003c008801300361c2c4209339242602148fa806512d200fc01c875d07420ea4863938104aa5c642f58a170e8e148c25684cd13ce21bc431801b0026004400789b7005e26ac41f809484ab006c3ae808523ea0e841d4800f0022004c385806512d2095447d883f1e8e218c51c87b38c8a49b23aec08523ea01944b4801b0e1609540098011001e00e46c7883f026e04d406c886302ea28e40e688f50c8a09cc9368f46810b01944b4800f0022004c00d8841267200fc01c85f30bde285c247971880cb006c42093390eba285c03285eb12a65c62032c9a30eba285c3fd801b0e1609540098011001e00e46c7806510c2210c41f883d1082484c04a93490fee4ce426f87bd0bd617ccb8c91f5026e04d448880d9035602dc042845b218e2314210835d1da621ac11087b318ea27544e387431b663c4a4d1c75d142e1fec00d870b134620f44209349267217ac2f9971923ea4e8c322914b0b8604a49c693509347216c00d475d8ff61d74385801b0022004c007803f0072217441e884110b64e3c9d285730c8a452c8d8869702521ae23aec01b0e161d74042883d26924e94479857324b91d760098011001e006c3858a7b13ce20fc04a87fb08be1d749c08843107a484cb3f934892a720f447893a48ebb004c008800f00721d34981470b803620fc10f883d160e21b49a4448f8e8e254a12bd2590c8a0b2c531402d8b4e3d8200dc011001e004c12b801b2d4600b445988bd1192235446b934914725c6404288472672179c2fa8a5923ea496432281c71a664e342e1402dad461c2c008800f0026095c00d8255005a5aa4425865d012a211c9a487f70f7a004c008800f10ae28a4437886d10d6290c4e389c50f66123c44d402dad461c2c008800f0026095c00d8255007e00e46c7933929ca35342f385f514b247d44d190c7005a215c51a81c7145628c49c08137026235c46b98cc7071a02dc06b9213150a148c28f83290b4e078c0f780730eba1cb4825809526da1eca4d1d24d2156191471c402d805a484c04296a3267217d48fa80110026003c2f38a591a9a1c2c12a80391b1e215c5198925134604c40d5914b164e4d542108867269202044e249a3816e035c1558b9907960f3451c89c70c8a4964449845b19323e6a016c0852d464ce42fa91f50022004c00785e714b23534a72870b04ae095401f8039147a0e441c39381218e215c5158d711346279c0f7802d0a4612b4859884d0129268e0098011001e268c8948e39a4e62c9a542c4ad099a396c4f34a3dad464ce42fa91f50022004c00785e714b23534a72870b04ae006c12a80391b1e019409b813506b206ac0e180d9082a431c42b8a33124a11a49aa846b079628e417a82ff134619144ea85c3112609ec2648c9905921eba385c0110026003c01c8d8f06b61c2c042836906ea0dfc51e90c723ea213c09a933901b2531a385c35b0022004c00780391b1e1c2c4ea8a35109e484c1b7836323ea431c09a8dd100ae03647b54a358026004400780391b1e4ce46a685f51ba247d2385c35b0022004c00780391b1e0e041b691f5147a04dc42781c71a99095eb5180110026003c01f8d8f04ae29642fc85e72e324ce4b5f96a90e162c1a12bd6a304ae) (q (ReplayFast.packedGroup 6 0x2a7c73bd0610b0e1daa3ebc7d70fb2003a736d27b21d534be1b881ef1a5d39ae3a083009cd323c44454e618e021efc9db880493db023c4f64e5b987631145d18b691b6f0d7c6db4e57922612c465c4e558e9629da729c78d0fb21d8c3eb87610faa003c0cf8e531caa396c62c8e57086e592a6f7c51d17d136de6f78db71939396e3ea8f690f1a1f643b187d50fae003c0cf87611ca60f1a72bc3c708a9395622394c1088e3da2729d22728364a82727c76b0b0e1dba724c76b0ee2156c29f4e3d834e003a6fcc7f11afa37e271cc5630b9129fe2228a7e9c4f035c0bf85c69bf30bfc38c824e9b7f4ba4477864d244135965ff86471e0a30bc26690b49627037c6304aaf993239d42ab8ed9223d037e3a680df170e35945578bff1082210caf688ef11e636fc41f8df900922c4c04787951536170a6fcc74d01be2e1c4208c111aca279a6dfc0df008d2abe2db874d01be2e1c6b2865081bf1d341cf8861108223c44778aaf17fe20fc4218a7b188a037c4438d67132d2abe4208c1111e22aba6b2c8f12bd91946420900884931c04800877f049117ee4208b0b107e210c35086511aca221c46e88ef0bf636fc30d4ddf878e0f040cf845a9b7f0ea43a680490f2a023c048845b248e47041e147958f2a492a6cfcf0b1119363e226844b001d1a3e347800e9acb57cc76a95488bf71a8407385fb182621047e745fba356039c2fd86a10ca223cc6f3856707de4c9421c8d6510da2d226b2c6a10ca223cc76a95f29abb18f410f4d4d8786327c0b980729a5b20942e390911a1f03440434cd9a4ca33640434d01988a2f545d18b691dee2ef2207c459066e2aec0ff840e99db0a7c1e34cc99c4a036498e8bd98992172213cc90104f12d0e2218441001d289e99a808d144d02160fc80852c2927c6276898d897e1472417cb430bea302a179c00f04720a6c3f482f2904f4624a2747358e6a2d1412e936b17ce212c8c54825a54e4cca3c7c1970d6d1cd612e936b1096462237dc6d90dae082c26780728d63036c32385c68a4340bcade420f8592083a11ac235182913e627c8bfb1ed64554b318bec89f313e47b591550bfa598c5ec44f997ce17942fb96c518190c360d2924685d310dc1e042a1886e003a135c26b0939097e039865306225c0212ec84b08e908d638a8c1a837315942b385c2828b0e5c7de931d296104be2b285ca807300e44258ff6807b051430e403998ae212c60880390b5a57fa01cc84b1822315c11a812f00721cd43e98835130e1e442f385f517fe59045a44039920223d44178825062600e4358803d00e6070c5a4884b131900f63e9884b0ed200f4608403986261f4c01c807310961da46088559007b155c2f385c317fd00e618987350fa601bc01e808f0ed200e412f86fb109649ec60890610a4257fa01ccd01007100f618682f5109a2e8c5ea836918b2003c4258c11007a2ef427c821725a657fa01ec30d001e3acc426845b00de1f4c7e0876924fe161429c8039007a051c91686b6825f1cd43e98c5705d20c4c186825d00e604bc007884b0b4a30442fa82a103862d22097c2e906261f4c39a825d00e6315c09780391096304468081b90ed2209c150c5e717fe4a9c35f425d8f1e16ac418412f85d20c341898735045e097412f8c570fa604bc15088308a97212c608412f930e209c0dc86bd0d7e45940d292a702fa04bc79844f99f86359466442e98e6a1f4c62b8839054316b45f5884b287508d645989f126424d3490887d30e6a0c5c01f92411d0220e43c589870f2216940e282350072212c27c8019095233b4150800f05d227a46cf804d149e09fa150c08d1a1e0a8211ac9f1269a484499087d3007e2fac62b88b30e6a49043c58987038a0c5c41c85a50f223a04119800f1a1e08d42a5922702f6212c46d8c110b963d522a5c3172e02152a687d2eb086e1262680d27b24fd27c64598c571a021f4c39a878d0eee49044f88eff24d9340662b9345095e521263ac7730ef6379c62c47df8fbe1f740074b5f91f234cc24b4b27974a2ec458b8b4e952721bc43a8c1101023002542cbf30e2a2fe253bc28d1bf1296615c831a80cb01240324a5381b2452a51ed2cd249903ee27580fa94730e14b898f011b2d28d6437887517aa02045e24271a59a09c250bc033006a0d1c55249e9874635724e3c39b246d2716a98924d01b259f4953485f8f26216e44586d70ac636fa42ccbe516863b545b147fd95c22b9458e8ed515f117363fe87ff08d915c66968ec88713223c3258f56821f571c5fc40df907a1b8404580df0712023ca0a810e87131b8406f80db071201c468085b30ae20cd4b0082c90096223442c924a8ae31b8406f80db071201c42d9922b10ba492a087c6e101be036c1c480d31a02022c08780872602012c0ff83350736557c42f863b0b8219842b8885b111915c637087730f364ed42e68b5f1cee15c242fd55f0dc2223c449900510be1dcc3cd8661276a17345af8f2d0ae11736abf8c528ae31b849b489c3148e2924762899f1d6215c4380880487133c0403983bf1125043e37080df01b6340425f84e90b863c0408783352c020b24025888d10b2148a087c4bf011648ac291885f1eae51da06fcd0101160cdc19d90310b8e17249158f010c9e12fc96281ff10be021c54d808f02b2043a045c3f5011623c447988dd11de) (ReplayFast.packedGroup 6 0x31e44208abf099e322ca038338992b036422c4b9da23e342c85c87688113022442c8c1b010220fc10f948b173930fe1af870720412e76629886f1e3604445db8c991bcd2916110835f0e0e457a4cdc5d30dd123761f489f329924cbc24e4859907a21b46294089907a0222348cc951915022677480888b3f291410f4089a0c631442e78859170202244788c290bc6167c5fc4089907e02245db83a1107a1a440678fda90b320fc191885917f2087c2f18c1b185223c44218ed510e2311c74b802f248521664218a7b186a0c8c5e78503107e30fc0898b9d11ba3b5442c92430e0e332c623899b1d8d332e6a183f719963c044454d43911e193c7ab48dd91ba314c4368c1b2d8e312c26495fa9897044431d903101ae5072618c439092d2f5e06c9194972f0e7c06c924d2936554c19c4b5d83f20a1259bc5eb2e492cd62f782ea9617447c516857b0092551a549cdd5185929065b78421170d23be477861f29564d8a477c017011e371a455c17b058e0ccc20444d59ace4f02088c8ab010250aca3b89ab09aa269c04588ef11e2074435080290b8640c42569389016e052c0a9815121c207345208a9310822c4c4358c090bd62f8c725884302212a4e4998a93188e30cc5b081ef0e321b241b89026952724cc4358b6918a630ec1b8877503de1c6481386c49483133c6a393c0934f2f344358bd492672dfc4358b8691df15cc35044a39f4a128c62548ab907a206242dd2e51e021ea49114819964631344388c2085db0bb41214731a78a310a2fdc86317a50bae1758b488a3721bc59744a390e2307a082c7eb0fda003a081c143079100a642184a30a3600a43a4885b0e8e013c08188410209146e25187310a3600a43a3874917ae2d545c78bc11e7e137c40c8ba9244a269a251c51b0bf600a43a388411a8a2f5c5f685eb17e2489425147318a3600a43988bf51a8a210428d80290e622fd408187470e92013c42d8105957e0412081c51b00521cc4477810311564c345fa48ab820623bc986851b00521d1c3a48bd716aa2e3c59a88ab1e7d040e420810290432a4c5d5451b80521d1c28d8841166d146e41088430a3600a43a38749009e23bc42081c7074e24446e78f11034a3c82473c6491a65208601487470b6e57ca28dc51b00521d1c4208da90b6e186a28dc8430209106e3c6876a820704146a2883d020a17ec081841b094712bc241441b926600a2081c5fb00521d1c6f3878d1042239c1d38102820b21042fd80290e8e041420d84a31b7e2e9a251c105083600a4398874910b6128c5ae8bb1180a2e5c5e48c3109be2062251c105083600a4398874909462eac5ba8bc317222d5c6a18c068947041420d80290e6217ec2518a411765128e082841b0bf6128c5c488751725128e47780290e921cc42fd81050836128c26f928116b221d45a744a3941626942f5851b0c8a49b42414105820a00a43a384a2820b17ec01487470e92216caa78b0b020a36fe43a8bda961721d45f74105a80217940828bc2948321d460b4a0f9f923f6c5de45fb80521cc447795cf043d14666fa8645141e452a251d2250c35106e4778dbf1be90eae5e2841b175900a601488ef075648843c68fe0816b02d4043448588861262081cb23094500ee081803a89074c3c5da887518310eae0148d8302fa1e94780885b0f1a37a491387a310820eac24182a31d663a8430d80190096135c4fc448380521e947808cc51082216c3c68de91b0605cc9138773090a23bc241861a875700a43d28f011082216c3c68de91b061e8c47783ab0c3600a43d28f01198a210442d878d1bd220fc6c18173244e1dcc47785a3090612141518eb30032012c2808522890b20f4421883f28ee0f0c20a8b231cb62e1a241ced516150eae4208de9107a210c0be817902e6489c78b8ceb0a32005c00c8861054657a41d5848516150eae1d581310222068cb50402991de222c446802900e24694324864d0abe120c52093f92751120e47785fb090621822fdc17f275217ec2044029907a23bc445888d132e4ba401486351e7100a6477883d00523ce64308f379f92011a014c83f11de573c014485b8f3a1cec477885a85c30bbc17088329e670fd400583c7016205bc4b44f3195e22aa403f4f2f838e240424e479f8e7a1e7a796c2c51dfd3cae1878441093535362b392271a993c467888efe9e43071c901932a9e2310048a74e158c8a38524c2c9850dbd3c3e47c88949df3560471b858720c13bae4788e988b1f223c2c7888c9b3f101c6cf4e99a43e0e249138a249d2f3a5c74c4edd81aa4302735c7411d6a39ac2038eb29daf069c0804ed391e2289475b84071a8d3b1e41e8c529d7f3afc20284071a8e3af275fc8e11d6d3af677f8a62930b3604449475d8eba1e4c90f8d17001205fc4c24eb7911a223c3d48efe9d6b1ea4aad4e8d8cfe3a32759c3a126453ab63c58ff89d57125c24e82e306353a861cf83369d331e4c68b888b02fe01cc1638d3b220d381674c86a125d214fc86a85870bf6381274cc76f29fa2a7c97485fb21a93a5e3cc888b19ea158c18e4e8d8d02003a740c39126b5359647d95ec943b2ef4360875b143a359419186d7099e503c62c8e790c7640c47e990d49acb16dc74086d70db2133c263820703fa01cc04380d11aca171a740cbbd0d821d6c50eca1d2ca539e636b86d929fa))))) (q (q (q (ReplayFast.packedGroup 6 0x28c46638eb1118a38cc64c815d15e22aa45488b6d03e210b45de8845108e2ecc5d58e612436467c2a4891d0f6e2c9a216cbb715f628a452186990482004432e842c969f3264478838902f620f45de8dcf1f9123165d2878d176e231446b929517792c9e0408ee517760e241e5896d15222c9c3b987931932489c0bd8bb1176e2db45d28af1155220f442488451772319c63188d718fe38cc1558a2b1ae21b1425680230b962ea2593c38921f23af24b6c7d524da192c77f9677071124160bd8c9890031bfc38a87030e362edc5d98ba711ea1e346dc410d821a3d2486a442d88be3f2444b94772c9618d4932885310de2ea430096b30bce2cbc5d5884b109e48cc5d98bc71712339c21695651762135c5a78b27009228c42938523198e16b47a147c390de3f24b25863521b62db47348bb91752225ca3b88f911ea2e945db8375085a2ec438a8c7f1452290c65485e71756212c4278bb31712154e3de8de2885b18d408691830ce259b2120c86f176e22f444b94771f92592c31d842d175e12bc12088930aa60434455914a8aa718ec44983cb095e2e945d88715206257743e1853506ea154a3e1c0b72bba0aac29a8553a1b62db2120c4af174a1dcc11c8c99176256fc38a8b2f06fe31fc5158d7104821b12216cfc92c9621bc44b842d28ed061e31d8186885b18ec34c88530c0e5a0c8188b2f0a6a035c64c8187a7f62412008cbaf2c963f2431a889728ee4ebc210889b08be00445b68baf2c963f2431a889728ee3d4c19f8bb7085a20045d88f3f18fe28ac6b8877f1466249438a87c3084229845788aa90aa625b44b88f3114ba03b40c392d71e81200608690d503c60f2c6ba88011331154e3de84210e2a31fc5158a29146635c4654892523ba29745288af3045100465d7964b1f9218d444b94771ea60cfc5308af1155236a42578bb7174a339c9b492a30f6e1f0c2a98773002232645d8815d0e2a31fc7198a2b146228a45198d711d6232a449286c51ff647748c084ad14a238845d48cb3097203b48cf4f5386d212bc5d24279862e16b43a5803f10761e343ce87a51b0637a413c81c50b1a414424c82f1001d3d4636c88951e8f081c77f4b278d82117c57d8bb71e8e215c59386ff0e0653d42798bb29e8f23044238bbc8eff1dfc0f88ca69e8b02fc1944f4389b62ca245dc45f11764a2c4628029176d3d0636386c503d6395a79fcc67112e339c437972b176e2ec45c48c7f1956426a79ec8ed1eb505068a5864501ae42446a388251dc2033201dc03b028202d2124c05f0491378e4608de29e7702048e24331aa7e0cc244cc081113133be0408cee9b3b0c8c6ce4e438102390a79cc0812d6d39d60408e74973323345cc4de19bc2591a6a5c14d0e3d1c06380900092ff19146a544538c8a25fa16ac70108a5033e04080ce82a7214c16a40d3a50e0442043c0d3010d051e0a3808682830504043414d829a021a083c107010d03260648086819b033404340cb8196021a071c153010d02c60588086814f029c0434017802e038a0abc01702ad005600a8156821300540844f21946624945188eb105fe3b2c235859103561ada78dcc8110ae1c445b14ec78f263b1c11c8ee89e2f23b49504ee9908e4a82763c79309f2315460795c90f2613e462a93ff0f2613e462a87971d8e3faa6e1c0d70c8e370a763d64128c9320e0248c829d672ff44338bee9cdb17cc6014e4b8e864a220b6c17702da33b26eac83d254131962bf86b8948307148a346f98df2316250eca4116d521663238d2c89f320f43c9823925410eee24e8859092d09c6a898e6c82930524043423989b202043c996468023038426c801110960204a5c401184e21e5ca898feb2c5e08e401e8a1d002108e63cb95132c5e09c493d8765002208e42e186d503c109c63cb951309b23fac1dd827101a3021c06885c684e314f42638270877703843cb951318ca021c29e83bb09f131963cb8feb01c21e4c0a495130c3202043388c6481c31e5ca8980e1002a34b435040e19fd6038441f821f01b645aa6e7d16b0d41287614d881681c33fac41f821f2b7e45ac26c80810f260384679964b143a2e1a26cc4d91b9e1a8226cc4d91fd602046ea86710cee19cc007829d2762392c62b8c110bce45ac5ff4e4b89b2375433b86731fd6003c14e93b10ce21e4c4318c55181e179c8b58bfc9bab02046ea8e4b2b0d3a869e7800e9a9f003c6a78c5a9c9702046ea8dcf1c96218c5464e4b81023d126f3ca65268e33e26e7cfeb02961e5c6e74dd58f263fac0a58797185a31542fc8bfd1b9f4b3430e8765078e4ec44bd44d99fd6052c26c8ced02fe186226ccfeb029634e43cb879319b2373c043922702fa13626e7ccd90a76187c0b9815300e614ac0434dc7838e1ada4b4c17d1e0218ec06982bb12d136fe2198aaf87de364c557888c9af70ffc6af888d02fa41946a382c91932159c6f492c10ca52abe2b38497092a05e41628072870703541c1485985c64cba044c85917f202245f285e520c521666df885918360204a458c53155e02bc0888c991af52abe42c8c1b0102314c5578d7b90c63142557c8591836522c0408dbf011220fc088863b155d244642083a7122133c61e5941c9223071c4888cf11af536fe0448be50b86210455f8c0b0c8a503255fcc5110ce3c6c0408c1a94f303641d0804f14f2) (ReplayFast.packedGroup 6 0x44427c8f49076a4fc21c9c86107261ad435f86171b090e4e09692270c963d5c088412d90c23c8409686b50d7a05e403986170a4a27e42c1858b15460442096c8611b0a012c915812d0d7e0e4c41f8861107a3d4c34a86351e6d3d4e095883d0d5a51a44304f2190c220f47908527009604b435f86490c664a82790c06f10c2158c9c686b5236604b46c2cfc513f320fc420924a825704ac014883d169d1fe610f92a0825736143a388fb10c216b43fc85c9025627e23fcc8fb0e8e210441f8d8510c216b441e84bf09923c84247812b025a45ac99686bd0ff22a5e048808d0d2d1fe69a18a970a7e536c3fc881305721dba790c11b0122162c9a14d858b5a23ec3a38d57809620fc4208d569aa720f46c2827311f6354c02396109b0b20f4617884114f6401a5a7c6a1254102ce32288f1169e170c70d80b29af3191447885c3228228942b2899699c3271c5c34cdf819602d2637cdf118892ca65188cc71f2621bc5944b8191e200ba5bec7d30ed52dee36088531f721c0c01c8c44941b1d7c9e786190c3a1614007475f82a2337a0ecc08103b218d454641d9810212e43fd845f10a60f2c447890b03b2598c95e41d98d821d6c3fd83cb11263c2c040845f10a6223c48585b70eea1c549a28bbd0a52156c64d956d054e0b240ec8b872476002c1e3892906b64ef4309841518fe0e747908b6883b31d6c04087fb08be4d145928a8f07ba0dd4497895d03b2179c2a58c4483b31dd463f8a2b141a37c49c981d90ebd2dae21d800f102a08c4a3c497b87fe0eec19a43398672082c4bd833696972d2c595cf01080a2caa5a5cb4b1a8e036c203921896972dac5a58c6e96d7172c5a5c4cf21b52cae780820b06763c04105864f1a8e170436f498590b62cac780863b1106082c4c24b2b9b2e36146a34a1d965a181c5ca408380e21e9c04146af96d62dbc9318b4b0d5e2e0c7a98f61170a2d2c3578b83143a2df45958b6b16de498c5bd8ce116e64324470864504ae49645c0904299c318045c14b81a44a00bc6bc4b7b96562dec3008b7296f71c445b5822116de3d8c6708b7b27261b9c46b88d914162e045bc89a5244a3bdc5b64ce18442216c5b68ce11ded3d8e3888b6b11660954a1f4f6196961abc5c18b6b16de498c4338b7701023d4e7a98b869ebf211c5ba4a1d8d5e2e0c59585f5224d1abe41f8b2b143a2dcc42086ae943b2d2c5b58b7d0442012c5958b6f24c63d845bd87071ebe20f44208b87143a2dd407585ef06922de44d08cc70dd21b9c26d848f21153d7e7af8b2a9ec32cac53d8f5f96e217cc8434f5396d6225c50e8b6f118255945be8b2b10c621b45c28b771ea628a46548cbf224d3d4e5958b6f16d62c5ca87860116f61c9c5b9910d16e1336e66d8c9c810b08bc0424c35987222dc61a4f498d3a21bc74f4f438f824ff2762c64501653a5e178950c9b8b1d7474b4ce590f2218c7628ce497af0e745eb40fb89d613bc02480fb026a04dc06581bd03f6371400d498d89d6263279fc38719153cc606681348d1f13ac25f91968d1b1a343474ec58102128a734c901062e39a2739d2a7242d39a62d6918e9bef4a9c8b84de38b4a345a6dcc43702a20f0a6bac5890b06185269dc7df00ce1bf268bc8eb25f533de3438683001d01a648087df00d21f7c007830f106510ee21d843d001d319e74688b0833b319c0ce801498cf59640ce8156977723b46fb4485837e12125dbc7a11d451b364978a3703e21b323d9c8f50f652ebe39c8bc6974f1cbc5e34b8996da1a745dc8b8906c60aaa4f4c1c7120227a21c7c38f246d1bee36c86fb0416080c42c48c58e4a3b2a34ec83f00222ebc462869c965f03942eb47c38f7a1c343e148c590822eac4628011175d23164628a7b0b9e55a2462c83d118916a66a185a9243d29861a38c3f133923164628029036123165de8bb71ec62eec5d38bad17661ef44218a611dbe23c45d780d317663b144628841165e17bc5d54ba7977a182c7e44b4f91e22c9e32285c3111e33dc4454a61843e20f44facfc917792316040821f11762314aba891da9160ea40888c4b0c765b1c8189683193222ac20480af058651c41428049223d231604080d32ae922ee5cb821e90031d14a2847c386e239ca34ecba910823f7a2b7c1c7071a126a241c74b1de100460d88011085b1a7424141b19776591c0408ee4802306c45de929503622ef44708081095e00442168eff0c9215bc5d88d17164e0af416387eb0ede34ec29f456f885a19145d481b1177a2384257896d176e2e9446b8a9116da21245c4835d14c22bc4554880115f628ac5188a331ae235cc663892520a60e2459383cb0f6e1f943f687eb13320aac5d9929103d602fc37283b12816060c51b893b09c2243a216c1b1177a004453141b19f9218d400884af1cd22ee40d888f50482224c2168b6d21b614d4b319536885b2e9445d83231dfa1f0a0d8c01103623f22008c4af002221245de8fc9085a2ee447889f4885b00444248bbd0f1a09045d485e72ae500465c48b4f17723d4c3c98bb10f1a1a643b98c9902ba2314400801111c210b2008cbb7174a2bec5158d710d8a28cc4928a291952290c5188eb11c662e245788aa9177a339c12080111ff646045d481910ade12e48cf442d8ee61e4c5d88b4f177220045c48f530f1a2edc5d28afb145635c43628a291952)) (q (ReplayFast.packedGroup 6 0x3134617890b199642c20eccc2f290a242c62b81d91876216c85841d98eb62f5462986c10e2a1f645c383f51b3e2234447856700e60b246aa82bf24763ccc49483c706b626bc20a885723f64ef451981d9073a249427e47d98eea1c543ad8b2515ba0dd442b91fb1c6628ac2568d731032076419380b723c2008c5ff41d9876a0f2c0ec8bff0c76223a1a9c35311151d1e3bd91cc807b05fc0bd803d0a7a02d2392c6312c251c1e06685c88d5b006409645bb858e05ec039453783fa081c03981491059135e3ec876b05224e8219cc50f0261093ea388793153e1b5c10cce770edd028ea38879329fa1b5c83084cb09820244051812c808f011c6178219049e29ec5ff833909ae39ac83f44d78432093c3a081110672135c36c86d70982132c0238a7b1c0a1a8473c4339849e08643a0811109ae1b6436b84c1099629ec19c8a9f0d4204b219cc219049e14dc3a084d70dae132c36c820b0672210c41f8fdd26f23a7a26bc4d7049d14de12782191aa60ce602382a790820dc2127c21906722e1c41f82a717aa093c014874718b2210c232c3df187631145b4870703de2e8c73e971b132a12b44908cc7148a3e4c02084db0a45093e1538bd5049e30ec41f8c4516d21c1c19c8b8718a60bfc0af906e854f093c08882a7260a3162153c21906722e1c2328c53107e21a415344658e8e23f4af6424f8432011c6178bff049e06b423288cf2a7e41fa232c047049e06b441f821f1fb614dc34e424f907e087c0238bff188a2da419c8b8708ca31640148c53206a3f6caae853717aa210c5b482ff18761c1c5c381ef174650e4110824f12ee16ec69745378052314c41f8339170e30ec421888918ea105472d446590f22d3a19cc83f10820ce41c792a101161ab21c7c3a1043e28f406c8db519150dc64f38c108673304402389e6854f210c9f5428b8b8e170c06b8c9925cd0876677958125990866420804718c106b60d688d283cb036419c41ad8052557a0afc22106be07bc61f907c808f011c5f5815f035a210c53c89b4835b011c5f58b69000e314c41f8c450e2600a462c804f170e359439d8c3b03de210460884df14ce2d244218ba312223e4c5ea8a031ae639f2021d2310fed001e3fd8111000e30ec02181ad11fe087410c883f09f20a2c54f81e510863a7a0f2d23d0ed6161c3fb82f124620794532428b800e30ec70881ac843b08640d68007187608741018e10843b044400384f9187508660888007187613e408880071876010c10c821d25421a8431886f3019908766e792a08433011c43f41ad9086011c5f580071876057c42081110086299c5a48a79170e57b467992a082bf011cafe404391e237ac6e2400782221d6c0238beb16d21c940278699151e2b741c78c5911e22e0425783891d321a745ea83cb170e0bfc0f78371156626544c78d7313fa24846548927137606b4021824f1692210c4208ba319ce304474e8219043a119407280ef035604c4487800702f6257c4c184091b160a9c0af828b0a6d185e1518ce8871f011c5f58b690e4a1dec1c74445895a1b045f5829d11b61edc3f48ea918890e3e43c86c102222fac7b492a10d4218c4b179495108212b488f8c110d8a5a5c4fb800f1a060a7446d87b70fd24dd46224047907e3114222804711e223fc47d861702222e1cb2392a1043e45ac35894951086132425f80732dda021c14b82ed03fe0782023c445008e1d1c088838f170e3a643fc964707363794a6483e911ba45fc09183c705d2071c9de91f9001e18c465147f9808e1d1c629844518760e3c5c381111d3231645b4883f188a210c5d1822117aa3a7c1b28df903c62174a75923b066a05ec2d387f9138a190c8d9492b833e00521c7c0470e8e0444222883f188a0e3c30b857317021ab67ed869c8c2f2da45ea837118a630ec62c877b28a50e3e0238747022212bc4218ba318a6111461d883f188a2da462c93851371011e41f8c45008e271c1c78617170d11163a084451b9233840234445907e23c422246178dc21ab41da8617125626e662c83230222545c27c87411b121fe2356c6e10d3a1ab462c88f10ae63f6a356c6e110f21ab40958e9e8d5b1a745d18b6906461ab46e48c3b270a314c495c7471ac91ab645988ff155504b63b5876f0b0e14fa044c111107a3f6c950801111e2332a023c83d10c204b40448695144a1a7443780468113210c41f812d011216842d38861025620f46ea821f14f618c4b0186ac8ebf3ecc3fb46ad9086044474f804724721d7c918800e872b21b460b412d825604b443083952a6220f441f80471256218c356492b8a02185e5c081108ae715cc10f450190de1a7226bc4f9022104b604485a7025620f4096883f2c1a210c6528393088b29ec3fc43938f561ed403682c9057e0b2c19d8f49078233a46ef83c728862a8c04680b11d76055a151c3c1088e1114007412da44e012c04485a10b4e04ac41f960d1086210409685230a0212a4151961909f23adca7642a38032489c41e82a3041e01cc19d82bf247e19143d58aa319d23d22096c83f244e169c41e8393025a195427c838909ae24ac9c54393a44e006426084bf0546083c91f833a825b20fc0968d791da633aa096c5a10b4e04b453d84f9043e26e432c412d8f564e2cad1853f154502266ab883f0256022443083952a6204b441e83930d5a) (q (ReplayFast.packedGroup 6 0x1f163018bda8f2b1d245008860850f3274110953484330a1c10c4705a0c2170a350c86308ad19664378b248c43211c592454b8be22c02268c5fd15f1115e41e8b24861f17a458042a591f23fa211fc30f1202071c797849b244e4bf207dc07100da1962011c0810182315c4938081188a08fc6088c5300d230ec0608c570e062f1c56e860b1a2a544c31a863118b24d345ff877b0c0217f45a48beb109e03ec5c394a529be38cc46e8a2b146228a47b4816b03c6008c2568d73198e32a44f5889918f903ee0248205073a03ec9b08019163d08fe04080c118ae173c11f86311ea908fe11f80c1810201a461d8621008e210c5d180c118a61a8431d92cd0c623164617877b054a2e5c41f8b87188a13444fd8ec9095a172405b8a9517aa0c4442084571821134604080691876030462980470d420a9441f8b97170e18ec62c877b0c6230bc96688430c4228fc3e28bd5062241cc5ea8c2f008e173c22bd119054f1d3402480f701221e52152c0810d4218c415340c18d4220fc06088430c6202040238c2f0e922104608833113a903060408069187631144218047259a0c4c31c802918b21d245d18beb10821c1460880c108ae2e1c1528e4717aa0d74432940f189a17fc14b87b719d2369c3fc8a03016e35cc63e42a598222d24026836101d60a0c10b920b0549115e3a48b97009a3c92060ca01008d01a603488430182020462b8c5900d2152c3138f6902d6134422b9349088e563c389ce3f0ce9152e318806901022ffcaab8c56818301a44c4884d0a9501a604080690a9603044c48c588a9702045e389c5008d030606080690a961c4c10f8111259a08e4103832c8e27020443c86272a26081c512832c8a97020443c80470c4e544c4328a25189a0cb477082c71c86503a060c08100d2152c62b80c1170e3fb4a8992cd2809030604080690a96315c43c80c1103e22cc99095130c621c4a2a5c081008e152c10f481f81820c8c040881f10522ffc2a589f92ab920a604080c1151a207e04089b48e270c543d0887f17fd0306040887900d22f541ef80c117fe087c62b92050bf230bc31b808100d231145d1882919f62da40f18711133103060408069188a2e8c966863d0c622edc2a58cfb11a62fac0238b6903c6315c389899880d30204034883f18ae030461781d90e5226242fc8de117fd0306040863117fe20fc62b80810181152e966863d103d01a60408069135e26e42a549af935e39322a5c08118ae152c61786270e523fb496690b0944b0204512454b8102544c318820b17fe0cb411c811118ae03062f3854a80d302040608729107e315c03489b58c6226d45ff4069810220fc62b80691692376c0608729259a18f467d82071479030604080691692299c060863b259a189c53d80470e860e940268dba818302040348b490182299e040863114ce20fc62b4a678102372a4dac0812a26240418a87a110ff20ec2d6965c80d302044da804718ae01a443f8927985e5d04313487f8102544c31a8c59281e21941f58c4d047221fc1964069810226d40238927147a544c31886371202071cb0c83150f4233ec638883b00d2068c2d6804f1a46005c0984a3d81023774023892718ae30bc990955d13f242c2512c239285527e6966863d2c321e841f58cfb098e3b8415d89e781c60f1a4dac0810e5e279c31d92cd0c7a18c441f89b493cf020441f8c5717fe1cbc4f3948d23fd279e41f808117d602045ff8081150527163a18bc69373577c02349b5840e33ec31349af9b2a2626040863b17fe18d46178fd7008e40b2493c729178d1ec629e90f11e71189e62b8c2f2162315c617901703b21ec462b8627185d1ec6629948503b21ec44938a29195228c46638a2b18b21dec62b8c2f170e3fdc4c48af316d1262662c8869177a219c6108d7118ae181c5a480490746213c5d194a5131203941a382172856406462b87150d821b843f88bc703c627ac1a74989809221a45de8867184235c462b8715109604d46228bc70fe21a3c0f180cd13d605aa493cc570e2a30bc2fc86071fee2ffc5a49123109e537a488c261016923fe21a962d11fb14d4b2145378a6e0cb243fc2011c851ec662b8c2f216231644c48c3b10fe23f43d886390b8523f662b8c2f202e1f663ec8d888f6321fc11c94d10f621f64b0c48dba1d6040430a48899a3a202a43fcc57185e42c462b9111185d0766a428c5303b256545f5887f18b2315c61786070bf22d245ff88891876236c25684c911fa493446e835b0d2233f246ec71511b923f638a963911bb333463f48db8e2a2f5463c8b872c7231fc5158b99147602dc70f8a5e91132f54266936b0b9231e462280b7170e58e43848b9890ff56545f581d918b2315c6298c2f0ee61dec61d85f917fe3a9c6c48bc725411f663968bc689fb08e419641d9985e315c80b81d91216315c61784fd187642c42668b2b0b96036c6a38d59112913f60ec890b290a315c61784fd17fe16a43ec89fd1462507c30392ff16911f665ff86c118ae30bc70384ad207113f65468c5683b307645de8bd51216521462b8c53185e2e1cb1c83cd205a2ffc3ec8a2b1ae60c9c27e80b71a863bf48188c5717aa30bc3ec8a2b1ae60f3419380b70b8e172469b8f01244e0af409647f98b8e172469b84d28fb3215c57d86030dfe30ec9448bea89fb51cc0eccc5703b2) (ReplayFast.packedGroup 6 0x2bd2127c5fd0c121f6210ec05300f2015403b805100ea0874540884510d62c9210ec21d07061a6c1278719107e2c74426884b15da2c041b685cd03c617b42f385f1115e2c2457e8af91ad252f239ad31d0c86121a395c5f90c0e2bf48918ae08e330974127872b0706214c391871d0e4e2c645868af90f161e7caad93790e69093e395821d0d362bd441f8b1d06fa1c64586824f16321e2c82481e30b9a1c9c57c884b1d4656ca2e6c5cd10ad093e04d809d0e46093c56581e314621b647588d908e332bd441f8b1d0e3a087434d883313711a6e590883f163a22d44dc4383843a2c8457487191632014c02a807500ee01e4028869b2a7607bc1c1469b8e322c6434d821d15d21cac04d809d107e211436c8b1d269a1dcc1bb872311122b2a38cc69b0e324134586471995d2087459082470d8220fc4228b1d164a1c741bb871914ea072a38cc377116a464234dcae9048e078c54f8719042a0b2434d4719848e2a7c574872b0e321ddc87d8b188eef2ba40f1821d07062c8238cc1e30daa1a6e10e8b2116fa2c641c1c25d06ee2324127c7230b9a2b2a10ec72b043a2c34a38885f03c6093c57a88f311ee238c58e8b19164a1c8c1c18ae906ee3c1c2e6ca7520d10e0e89a8b0907fe435459585f915f9093e10e8b0d0e561e4c22f883f163a093c0518d9716562bf42f3831990962c02051d47106323ad43c986d729fa028c2ab94c31e02436a18cc69b1cdd093e123872b043a2c3441f885f0f261b5ca38824f153e182c040876b0ede34543e9855710de242c578863524ce44c210ec21d06322c6441f8b1d117a26e210ec21d04bb20fc58e421d86322c6438c86c1048e026c04e821d15ea09741c18857146228cc7588921124a202c8ae81cb0ee61734446438387020db41bb8ae115da2ba41c183ff1ead097612e836d0eed27ae2ac876e84bb087457a88e3164a214c18c8b190e321b0439582470136025c04e8f07146228cc7588921124a202c8ae81cb20d2094c3b987b70b9a078c10b876911261bf42ac833524fe0e6431d825c843b214c18c8b190e321b0439582470136025c04e845f06fa2bec4da8a3107963ac4490880b22ba072c83482530ee61edc44681e3042e1da43b588930dfa1564422884d066a12a493f85830676242c1d9821d01950c66395824700522c7438e83191166237c47b8b2515ea20ce1be809b0132215c519892508d610843bbc84d15d90c663e9878d0ed61da441988310eee0b7c2aa83191a6638ba4e2c8f1071126e64228b24936b235c57d8d6329c51cae029805500ea01dc03c80510e5654ec37f82470136027441f8845109a212c58e8b2515da2c041b685f115f21ccc58c88bd1e0e28c45198eb1124224948ae880b039641a43bd81e31642173419d88af8bce17d43eccafd01b22b822e6c09907960ffc2e68af48e571cac3968b1d0ca32be4425854a86e32dec38a8c5284cf559c90e421da0ae09c414d416b810e171a01cc8791ed205ac95087d90ca200e410e923d06e226e4a89403990f23da40b587d90ca24a844da8039115e011c62b898718a6099c7a58433086a2e8c9a4853b2c5e165467c8c4500461edc4f548af808e315c43c92a102d63da43ec8039115e099e975867504cd22be43c92a102d608e47b487d90ca2261c4da89c5115e5a74b26829d086a0f02457c53d18a6011c62b80712dfe327cb8f87b7086a22bc5d193490c2a1f9c0118c4513d72bfc5b449d584725ce489249c581c60f1c15f91248ca34a8431b865093730fac72149b58cee10dcac747d9807241dc5ff421d8a6a4bac03988ff1b723e3c721403990f24a840b58f69008e087401c8627130e18f4328c14b07da283201cc03917d6011c62b8879254205ac7b4821d0c621c94b17800f086a17c4608880d0ec2598a1cbc39713e500e67b4816b10f24a8410e8773008e315c01c8b690ae230ec7dc8af3170e31a45a4838110ae28ac6b886c5095a525471089870c4d087647f821d0a6a14ec9758db9001d087691e821c8ae308e43ec403990f24a840b58f69008e315c2b88c2f0c4e1d2c18b95e700724bacb8f8651086a03dca234651abce5baa2b8c879254205ac7b486310e4a58bc9a484351ad2590a222c335073a576a06fc31100e503060a58a0c81132ffca3d8047808e022406f8b4f008e022406f8c590ca2314c7258c3b0ef6030469f8bd5088a210c5d1835d064620fc62292a122d6525405b84ad0ae231f2222c0470112037c0608b87073e111435888592e26591a42cd2a71ace01ca222c0470112037c5a74089abfa030422280888f2b1b5c36c84cf03fa081c42c80728ca3030402388fb0f29111606084451876194407081108ca3011c0608631065a07f41038d2c888b0304a4a86310d82044488f962f2d0643acb31800f182211143b98371a47a33ba060c841008e2c4c95089b5108230443288c2f008e03042e185c70bd62fac25f84c906e2522c76a83a900e60c4448443a98e9a0ea4a458049019a2d7403949b59082402461790c5008e1d24617883f10823044421833122311eb66658ede8f431eb43d09640935f39a49139202931319f4007456f862e24042b749278bce300244ccf2b1d1920a64228ac8903f20a456a47e38fc63a343f0881f001d21fe60e88cd178920a64668aac903f1b6447481bf282d1fe660e88cb1825)))) (q (q (ReplayFast.packedGroup 6 0xe2e029805500ea01dc03c80512a76006c572838b21c62c2432c856f1632213c58085f50bce17c45708afd15f21cd43508b210c8a1c622b7c01b15ca15bc4194659886610fc32c8af0915f00fc2f88af88d43093c04d809d0d4231fc3bd88888e571cac419cae10bea434a395c01b15ca213c58085ed0bce2c242188afc849f093c584872b15ea0da4872472b849e2c243958ae906c64392395c24f0e562c223c4c5ab12023cac2218e8d001e1aec2b38d168e6b22f43ec46a18e124282218c0d90861093e00d8ae5049e2bd41bf836906ea2b845768ae9109e2c042f388af15fa10c675782052659093e1ad801b15ca10c458086a115f218242fe8ae115fa213c576836315d2093c92686b10c862bda350c01b15ca1a84576836306de2ba402b8ae08d4310c4580801b15ca1a84570804922911a8600d8ae506f218045748afd1ad20512218c35b00362b942e785f50bce17c45708afd15f2015c02481c71e6a2ba409c836301ae2bb407e84310d421c649538b6b0b42321a38cc01b15ca012479a81c70272035c21885c28d4310c4b15822d0b9a01cc6d885a7005a149c39c8fa68b9b0c44b124431899212fc039962b012f0c44116962480371a8458e801b06ee0db41be838115d22bb457a8ae1012e2c042f385f10bda22bc57e8af916121cd479f43879a8a2c821afcf112405072e04d809d0f7a202204bc6a1163a006c1b690e88037006c0e58097043b218c59041cb803601d403b805300f2014402a821d14fa1a8458e8711048e2c6445e87bd22ba288448f8f1a812f072c57480971b522c2204bc01b00ea01dc029807900a2015410e8a7d0d422c7438888bf012e248476740978036072c574809707ea086e4378af0812f01d403b805300f2014402a821d14fa026c04b86a1163a1c44129822115da41a40f1838683ef0ffc9f241cb80ea01dc029807900a2015410e8a7d0d422c743888247064607dc518892103960d7c10d8aec8707438c584421b8f3a1a8458e884f1602179c2f88afd1d462be20fbc6a1163a006c03a807700a601e40288055043a29f43888857118222fc57a8b091bba12bc2188b0480371a8458e85cd15d20e0c57a837d164a07dc58c801b164201d403b805300f2014402a821d14fa1c4410d885711b22c24424922515da2bc41af8d6d1ded17363508b1d164a07dc58c801b1642237c6d4930d2db90e0e00d8b2103ee2c646a28afd07062c2435090ce8707006c59081f716322c946a28afd00ea01dc029807900a2015410e8a7d0d422c743888247012e36a442487c915d22bb47e5953b039608840f789772de23b9a00dcb250d421c6457086a1163a173457483770706233457a8b2500ea01dc029807900a2015410e8a7d0e22006c1c68aed04420d7c4ba8d0319520d1c423899b1601006e3508b1d0706232c58488cd15ea071c45981f716322c941238f2b1d1a1e1c9ca8af9009e16942f88137003603fc58045cd8d422c741c188cd15ea2c9438c8ae10732173238ccb1d0bea211c58045cd8d422c741238b2503ee2c641c188b3119a2bd44658b09038e3cac746878715f2013c127813887071a8458e8b2500ea01dc029807900a2015410e8a7d0e22086c2e6885684372c943508b1d0b9a28c44908b2500ea01dc029807900a2015410e8a7d0d422c74388809b012e094c110838283ef07dc5908b250d422c7410d85cd86da0e0a10dc6a1163a232403a807700a601e40288055043a29f4388809b012e32045188849124223ca0fbcb2500ea01dc029807900a2015410e8a7d0d422c74388809d03ee238410d8ebf2a76173457a837d11ae2c5c4da8a3107963ac4766888c8b9b014c02a807500ee01e402881f71a2a12bc218c8711501086e0fb8b2500ea01dc029807900a2015410e8a7d0d422c743888ae906ee086c46b869b15ea1c6458a82a5108e56ca10dc6a1163a0ddc0fb887900ea01dc029807900a2015410e8a7d0e2210c42e68af503de1f2458641f7964a01d403b805300f2014402a821d14fa1a8458e8711161223540fb8af504362ba41bb8c81146224841af838390922bb210dc6a10e562c720fbc6a1163a2c2446a887900ea01dc029807900a2015410e8a7d0e22026c04b837d0862086c12981f71065086e3508b1d06fa1fec03a807700a601e40288055043a29f4123892114623c6a0fbcae90d422c741be8b0911aa21e403a807700a601e40288055043a29f4388809b012e027412990690436078c3c481f712ce28444618383137e3ac44048d2b1d95230e58486a1070e2c723c4c6a1163a0df44da83cb070f0cd41c3959288631a8458e837d00ea01dc029807900a2015410e8a7d0e22026c04c809d259228c451985cd1d62248449281ef10123b2c1af94e308d61ee41e68789086226a450a470d90da2c92350c45713e62c243508b2100522c64461807500ee014c03c805100aa087453e86a1164200a458c87bd0e1a45745108a051ca242924f9c83d164a1a8459088f1043a15cc4368b0491e7094c419c22115d90f4e1ef94e286bf01d403b805300f2014402a821d14fa026c04b835f07a51f664248b248f43212c3d08b008d37232446b88d50d362c823d0c5e726d62bf23bbc60915c217f43018afd0f422c2238cc07900ee01d402a805100a654ec8ab8d7d22d11a6e57a87c916110e0e1e583ff29c6) (ReplayFast.packedGroup 6 0x85c1c18857145232a4576809b013b10541a1409b80a6015403a807700f20144013953b049e072c10b809b14fa4e4c3db83831f822034122409b81322c641278857146624943e9801b15ca21144258b251602266c2f68af5115e2c2204cc24f00a6015403a807700f20144013953b10ae28cc4928a311d62026c04e880b0ee61dd43bd8b15164202645888845164a266c57a884b095e437c584409980a6015403a807700f20144013953b0fc21edc0e583830dc21882013c1cb0706093c03c807700ea0154028805301322c6434d82e109a229f43848027162a32045188eb122ba1edc310c2e70ed5009e04c8b1900ea01dc029807900a201542688a7d0e121a6c0e58217013602743dc8027196d13463d0865085c3026458c84d10e422be417087a1162113463b9809916321a6c127809b013a222442b42e18ee6026458c869b049e026c04e87091112320204cc07900ee01d402a805100a602643c5879d15022194590409989a226fc57a86a100362b9439f81cb042e0e0c576824f013602643108b2505c2105423589bd133e477c6d58ae88c4313444df8af500362b9439f89f9237a2ba2170c8e905c2319c3ed89a904891346350801b15ca1cfc0e5838312021344592862124820b843ed824503b61f8a310c01b15ca1a8448084d1164a1a543bb44d18d42134457e801b15ca1cfc48083171b0e188410e47778eee2be2310c79d1a663852268c6a100362b9439f8621116626fc18b8d8709a222d4590879d1a663d42268c01b15ca18844df88b309a21a824dfc8b30d42006c572873f03960e0c57a88c1119a2c94590879d05c23af44228ee104891886350801b15ca1cfc0e583830bce2c042fe860115f22b84a7a84f3137e2bd43ac8ae90c4227e60e5821707062bb44cd842129de26f24dfc317007e0bbc07b49b58c022b82268cb250d2a1342350cb0900362b9439f85f915fa180c35049a983b61b621c3c8d911960e1c57a499b87062bb4127809b0132108423548f39656172c267899706751f86127871518fe34748ae46958e9616b47788e8d007e39a418b87e1001e06fc24292270d75086e18b86948397072c10d88339a2a21d4578421b8396086a2a5c83315f2152c57a85f11602211c59288b5117a2c8458c88c39a8a520a2a5c8c1164a211c2a5483395e211e443a8d148e3301241d181c71e6a491c0d281a31bee0c442c944799166006c57288bf118222d445e8b0915ea2c8458c82799cd209e43d18d32839701e403b807500aa014402981cb15fa17e42f38b091602212c4238a7d164a1c6446188328397072c20a8479108a212c5928b010be217b457c8b09137e20ce4cd8b1888f3072c20a801b15ca01e403b807500aa01440298a7d08f22bd44798b090c06236457c872b10661c0ca9d48f391e62be42f8870f1602211c5928719106523ce00d8ae500f201dc03a805500a2014c3958d692a761c0c4198719119a2c9439a8b2090670e0c576824f106511e603a807700a601e4028805514fa072c1c1885300362b9421a84370872003c59288510e32230c58c831711e62c2448086790b4a1ad423c93950c862b840a2860915f21cac411874b1cd20424a5b827c91e7006c57283170c06181c57c8ae10d2b0e8c8f441cb849e026c03c807700ea015404c805100a6072c4da8a7d0fb21c644618b1911e626f42358af50d2a2bf46a2821c8d2b026404d824f0fb21c6447989bd08d62bd42fc8695161123ce479801b15ca1f6438c88c316321d2c127891f10ae1c0c586928915fa17e44d448c3849e026c04e88c293e7247c78349b5839623cc422884b164a2c044da8b19137f22f4127801b15ca026c03c807700ea015404c8051013a014c2f685e716122bf43958d692a7631fc38a8a3114663ac4492880b10da11ac3b9877b22fa2bd49fd8b20936b212c5808845164a17b44d4cb091337489410e48f395f223cc3018b0892cf0fbc6c98d4d111923ce57c838315da093c03c807700ea015402880530fb217c4580884b14fa1c3c34a8af5118220cea878d6320491a561c5821c83970e0c576824f00362b9404d807900ee01d402a8051013a014c3ec842115ea23cc0e58af90c0617c43048b0916022b84425869513d229f458c8fa30f7a20ca479c38315da1f642108af5049e006c572809b00f201dc03a805500a202740298afd0bf2179c3008b0916022b84425869513d229f458c88c38f7a1c24419cd1f1901072e1c18aed0fb2108457a824f00362b9403c807700ea015402880530e5654ec4198b21071635145848b19290e17b463f8715160228c44258eb1039629f2419c8630fb32c9468a8847160217b42f385f116122bf457c8d690e6a219c5904735a5d24962395c74525111c6645f88b5117a2c24590922516311a869448af88d2b0e0c576801b15ca108457a83a3116622d45578b208adf051c03943d399ea4ba21c5c8f907de1a546a6888e87070e0c1c58af511821f621c1c84f1602179c57e838307162bd43958ae9049e026c04c856f14662494a71846b07a60f2c1e6841516422bc4322889307820f0c32cc2bf134515be127885721421bfc00d8ae5109e2c042fa8ae10be22be402485e715fa0e0c1c58af50e562ba438192c9161a369458c438b909e2c041c5801b15ca438c2fa85e70be22c245708afd15f2370c3a2948d1049)) (q (ReplayFast.packedGroup 6 0x28a4654884f142d115e01b803500622b544598efb158a215c2fc86030dfe2ad41d0d289156104360038ab9109e04321c3c03115aa22cc1c1c035006e1c243de90cb190104360868ac1006e00d40188ad511660dd477d8ac5154a285c4ce89a1134a35cc6638a331ad6543c9648acd0dfe2b443c588f50db22b640f18e7c821b00dc01a803115aa22cc1ba8efb158a117c44b8699120e0c6450b899d134235cc6638d6b10da17e45668abd156a18ec0864319800e42a2170ccbb053e3902018d08f000f0c6456e883d05c22b543818ac50e122b440188abd000e1e2c4388acc800f0b843818ac50e1e2ac400385e71b122ad21a6d09d040e3c0218cc03110da2af2170c2e115aa00c455e8035006600dc3748a091286175c41e866915b90b860188abd000e173c0198037051e2ad42f885ed15622b04b608a03141235c44a185d70cd22b741708ac506324b442568d2710ce2b6218cc77306324bdc56c43198ee62b143bd8ce515a21f542d688e910610b860039288806300c456a82e10bda2b02170c03115aa0b840188ad506322b641a6808115ba173c01a803707062b443de88bd0dd60a3c5018cc7156a35c451891292d8e1bc456284ad155a4b4458b92c910de543c3b98a9d15422aa451c8aa4870700c456a831915b223d4ae79172869b1c243818ad11a262b1218cc081061f218c56e403181022b74370803105b609e64788572843f23ec10f863122d616b489f8ca302ea0d348d9403181022b7401889e5198e09e4568802905b7218c56c4279806a00dc3de86ec8063020456e8ac10cc600cc01b85d6800f001c0188aa104f22b5416d8ac1107a2b744318ad91dd6044216dc037006a1bfc00386e91412250c0188aa104f22b5437080330bae17bc32f8a99157a0e842cf400784f22b543a08ab1000e17ac560400784f22b543a08ab10e762b443a186ff006a00cc01b883d000e1ef43758a091286179455a8cf3061d00c613c8ad50dfe1b8401a8033006e1ba45048a0b128625f4018874d05b62b0441e8add10c62b644788573061f2af433485d685b717ac5584031958a00c454e8a4520b509e637f85cf0dc200d4019803710a62f1c55e830f154217c42f385ed0bea2ac455a8ac1153209e43748a09198e250c51885d70cba19a456e82db0b5a25fc3a5939515b2207ca5d42db90a61b84568875125922ab40e388ed07461c646fb8311177509e62fa8a990bce2ad42f88ab1061e2a8439e8745099a09e416d430f8dc2214c37f8035006600dc2f885e70bda17d45588ab515822a641878ac50dd2282466389431462175c32e84310ea22a742d6897f272a2b64556881f162d0c3e2f38ab50bea2a642f88c7b15610b6e16d874505c317c455842db95a21b8442986ff153a1d5c1bb84cd0bda17d45608a991b861b7c01b8d471fd62b6456688c922ce399213cc6ff03c609e463c8aa084f32a74568803500620ddc1288975124232a45188a171e0e212456e425d90962ae42f3936b1569093e9538d690b8e1afc03980d724ed08760a480b48397004407ccee510ea307a04ec8670dca305a04dc29f052e05340a1853300e50266046808f0546377a03cc78d11ee223401483ef17721fec6ee887500a901de67a876880eb1d2c9204055983600a460e40538376413c16d405189160a0c142822f258d009e52794b70ed5006e0138b1d08ae08740288027163a006c572807500a62c1406981110c761eb402a8ae11176312c48e92e9110a40c414596f30199015602a8b01004e2c740298b0500ea04443d688f100ed014e029870c80ef17bc584407580aa2bf4580807500ee178c5844077804e2c7457e80551602006c47885e50ff901d657e830f00ab009c8d14053804e20f458e405184ba009e04d8b0900a6015403a807700f20144013953b01321c0c58885ed0631026e029805500ea01dc03c8051004e54ec04c8703162226e410e805300aa01d403b807900a2009ca9d80990e2a2c64912805300aa01d403b807900a2009ca9d80990e2a2c6447a801b15ca1c6c57c827915ea1c0c58881cb042e0e0c576824f15e2211477a8b25133e23044de899a813311e4170809d15f2026404d8b1911aa2c2446b8af511922c8445e8b251166072c00d8ae5070e152c57083a3038e134424b80f90b42019a2a5c2e10c022bf2268c0811e7a192c12f43878132026c58c88bd05c22bf404e8af911aa2c2446b8af511922c841c38b2488f30b8457e809d15f2026404d8b1911aa2c2446b8af511922c8445e8b251a660e1e2d386491e7a26d2170c09d15f2026404d8b19117a2c944648b2111aa2c2446b8af524b235a4699409d8132026c58c88d51612235c57a88c9164222f459288b30bfa2bf492c86451a66346c2b085f119862c0204dc09901362bd446c88cd16122c84912854a813702642a5809b164a22d423c8b2111862be204dc383039621141738439010222cc04d8b0911960e1c59092e107de22342b3918d0ca5026e21c88b310a6006c5728695108e27a441340998396085c1278857145232a41c18aed013a072c10b824f00a6015403a807700f2014442b8a31198e026c54082e11c462c44519892513362bd404c8b1900362b944258b010bea17b457089e916110b8604d87d90859026e1278857145232a40e5821707062bb404d8af11d2220ca04dc24f0396) (q (ReplayFast.packedGroup 6 0x13bc0078435279e0f0414c80e281ab00fc040912304dd00fe11f803f00ae0e6442983ff04ba02046ee815301aa07046e68127023a212c5e381d30bc20cd426d8d7b051e12048bf907b078212720e9c5d912a503561cc8dcd1bba08fc1ff834b007e0e6442980d503a60cd4147830711260ff430a82c92ad90c1e1ff8399066a015c06a828f198a0b040ff849301961054275884b0bc241ec0728857145232a41a241d39bba0ffc43c839903a633dc1fe8c99198a1834183947f092509761ff912307f6115c1ff823f00ae0e644298dcd066a049c08e825d09de4ca47e2857f0a3e1b4c23c425d88ae0e646e6811d07fe0cd40dd81c100ae08fc891825d02a600fc34985e10b1e136c27984eb0902032c10181dd20f624a424ecb2910ad115e22b8057073225ec44183fd2246097440c445780ae08fc891825d07fe0e6442988931b9a0cd406a86530abe158c2ac845710965a2c40c445789de147428f811f2652115c23cc84b0ea1115e1018fab019509761ff839904b908fe02b8399047e0204664845707fe00c412ec8e307f6163c44681c104b9115e11f8cc910a6115c62d42df85be296222bc0810732071c47681cb07d230c2214c85323224f8a1fec3ff07fa50721fdc8f707fa163a1d0ca91164508fe11f83a107f6389462f43a1847e317c06c8bd926f10e1e5ab8723181508fe018823f25410e0e4368bee847f071c11f90ab06924c745098c271eb108fe855839910a619cc33b800f047e0e0c0e984af28c90e0e43190ab085108fe0e385ad047e480a1a5c34b17420d7e4318cfe86970ffc7128b8f0bf200c45ca428f9a8e5b3a01fd123007e0db4147890c8693169c31986b6861f071c1cc8335066e082c10180cb26f212f427585a70956156435b428f807e0db41478ba30062420a147c03f06da00c40e3805707320204476828f061e467435c85a7263a389407d430f91da0e640e38e8d0cf611045c88497263a169c79e86431e050a3e47681c711321e1a12ec49d058a3aaa07dc0fb1d5500fe02b8cc916aa179c5ab85f916b6071c12e828f007e2da216dc86b16c104360e383990d7204347ad86790b4e003c98e9604851f23b433d86b884bb015c6648b550bf22d6c01881c70bce2d5c1cc803704ba2da40408d1111da03ec2d3931d1d55097602b8cc916aa17e45ad803f8062502201bc5ad272a08fc01ac679131100c60e38057073223e41af897a800f00c456a8035155a0d2c01f8007006e2a941b6836f153a015c54c4007807e00c456a8007061e2b2201fc0071592441401f8349158100fe1a5828f000e2b249b5825d1462248401f8a9d07422a8422b8ad9006a2ab414782db153231a48558ee485b7001c5649105006217d456a403f88ae2b640188ad5007e2b444648383158a1c5416d438388f20d2a12ec34b00622b540038ac9070e152c54e8383158200fc568871504ba2b1201fc34b006a2ab40038ac9062e24042d6803f0fbe06fc4d790510d79152e1c3834b00622b5438e847915890e1e0188ad508ae2b640038ac91a120e1a16dc03115aa001c5648857145232a416d434b956200c41a58ad488f30a3c003936b1591115e1478035155a0e0c56088f90c8a222c1c18ac1051e191422b85c3051d115e01a8aad051e0e0c56086450aca34cc8f5430f95420d8c18743a1958a00c456a871d22c10e1e4228adc8707001c5649105069300c484b4035800e2b241a48ad1006a2b74425803115aa0a3c55c85ed10da2b044318abd15b223d4ae7434b800e2b242f89104869300c456a8037154a0da450b89a514660a3c0038ac911ae2beca878ac50e424dac558431991c2095c322925914a6170c713862508110c3e4268aa485b7213450b428f956a00c456a828f000e426201bc007213d00d600388288063001c41f8ac8800f001c55c884100622b52019c37f11ae3202018c0071572152c01a803306322a940188ad1070e0c3c505836306d20db41b789a515422ab454e8a990696015c5548ab118d217f455a403186322a940188a9906de0b6c54e8711006d0b6e1b78349158a00dc3878ab10e7e4a243008ab4806f00d401b82da869300d401b870305b71ba450589a5070500c618c8aa500622b0416d836306d20db45508aad153a015c22b42db917e00d401b8efb158a17e43018ab50a1a2ac2018c319154a00c43708035006600dc1d086ff0e1e1c443818ab1153a2b1402484790ae60d244d08cc71ad62b3442f82da8ae7105421089e9155911e6552835b06c6200455043a1806200d4019847913420d2c554838306b60d8c1b4836d15422ab454e83e91a790e0e0198035068d0c3e45e8382821b19f4ad8403187420434550803115aa15cc1d088f911da0c3c56c4573958217e43038ab522462a6222bc60315610e86556803115aa22cc0038ab9006a00dc1d084571df50e86556803115aa001c55c8457158a0e8455a803115aa043455085730dfe1c4454e86011c762a622b9c03115aa22cc42b8a3108f3331cb6043a180622b5455688b3000e2ae401a8033006e11e477d8ac5074228a46548319154a248c210854b908e2b7223ccaad15aa115e1b49092874300c456a88b310ae1bfc38783a0821b043456e8007108e2ae2086c03115aa001c55c810d06c6424a1c3c035006e1c24b3a410d821a2ab40038ab9070e2b444808ac108ae) (ReplayFast.packedGroup 6 0x22e46018c251d122cec075836b091e2f7453d809318460e6c5308b78891f2104736420181a622cc420883f019e04443d6825d181e2d1c075836b040217cc5f4420184ba20fc06988b31082033c08887ad1886088453d8201187229845c2401b80361b32003c00700363d0a23cc01b000e3d02124c01b0491115e00d8a36884f006c0038e5687fb006c00387d087f7001c00d8cb28763006c47243a9803624c21cfc01b2c410b5e003801b05ad0e4e00d862e871f006c00383b08697006c00392988693001c00d92968663006c003894483cf001c00d81e6861f006c0038426860f006c003919e854f006c00391b48533006c4f14279800e3efa139c007122509c6003891684cf001c4874243800e006c644423f800e006c49f421f8036001c49d421d800e006c48d41fd800e006c49a407f800e006c03f41d380362462095c01b126d018600d80608247006c65c411b803624ba070c01b1981034e08880d3107a011c08d812301c2040c28040e181c2034c025883f108206c4b1780cf292a09e441e85650f6a0b2c09587f70ec20bc4b7596828257034c025883f04f2038442080cf292a15943da82c5059620f408d812322d606c40238b9d1a160ea48708a0d2c95048e420883f019e5254358839f024615942de923482470e7c420883f019e1ac402581b12c5e45ac13c883d2a161bcc73a89c7010e14d40fd930124761d7c720411b81c2034c025883f108206c4b1780cf292a45ac13c883d02361ac408f86f31cea021c29a807303fe1d7c82b411f907a210c41f856500e60b2c164833507360e4a08dc0e101a6012c41f8841036258bc067949522d609e441e804710de1a74392800f053a4ec4081856500e60b2c4ea96eb1d760bc45694103907e21040d8962f019e1c94007829d009645ac13c883d0de639d4a10923111fe1dac29a8ed10b761d7c05840e181a6012c41f8841036258bc067949522d609e441e80e119e6133c3ca832d0df62a7c2dd876b0fee48c4b23404b908220fc06794950362012c0708cf32122133c75687950df62a7c0e9404b908220fc067804b04e61d24a65821f073e2ada025c841107e033ca4a804b291604ac08f911c8097210441f80cf292a06c4b17811b0096123c55b911f0d6243ac3eb8fb081a7210441f80cf03fa034c41e811120ce040c023838f04cd040e31d90db136e40c2069c841107e033c0fe9067022220f4023821d0206034c42081fd107a048ca2b89090bbe3b5459a4123907e210c42080cf03fa040c3a68331047e2a4a081c0d3108220fc06781fd14f620f40238843024618ecb018841107e033c09192cd022220f431d8aab0d3a0a5c6ae80d3008e210c4c385ff0206478c65a87d719d21844121939d0b6a539c05a80cd04cf218c549412381a6210441f80cf03fa419c0888a7b107a011c42181232c0608762808841107e033c13882668247210441f80cf0b8e034c088883d00522aac34e830f0fae05449388ed081a7210441f80cf03fa419c0888a7b107a034c091821d15561a7497582990b8e0c1c506953f21c10a660888841107e033c0fe90670246034c53d883d043a2aac34e92eb1b725bac21a800f0a76105412e8047259a5604941877310c6310c61c8db716cd087609180d3108220fc06781fd20ce044412e883d008e210c7c392850bbe515c331821d259a0c4415382eb10de1a749758db92dd6105421a8891001e267c88a8a470f6e226a10ec83d01a620fc42080cf03fa29ec0888f87060e591a091c841107e033c0fe9067028a20f406981fd0222591c420883f019e0e6c04980d314f60fa46f28307024645fc96685c1078e0b240ff87b101c508061c78a9283fb044414c8841107e033c11c832d04024b34379802b11b614d403981fd01b6080c10e814906aa20b20fec841107e033c14c823904024b3401588db0a6a1bcc19681fd00e620f4106834915ce052c76b8a6484030a6411c832d107a081c10582bb04020b1c65a89e706932aac34e430f908220fc06790330bfe2b0c9d0814b2082283214cc299107a515c42085df166e011a183c841107e033c41e830700e214d495293171cea236c7c885890aca33e42e58c8d01610c1e41e8841107e590c21a8437001e3c9c29d96328533210441f80cf0052044431d96c7223e39d430e828f8f36268a12ec83d008e0974280426f880a265c7808d6684bb20f40238843047e2e84137825d04e30fe44d580c084df210c11f8ba1107a011c137825d005220fc08889ab193239d2137c843047e2e8441e8047108220fc12e80cf022214d4133cfe300e509764368b92847f20f4431804682071dbc3b889871ca6040c3eb41fd8a6e081c0fe83550c2601cc68780b483a7210441f812d0ed606c43eb82671dc209c208fc83f023e1f5a095c2732a7e04aa0e5c58d0d2d047e47d8841005220f40de811f0d724a840d8c631019d047e33b92a0821b07744f586ac81f748f42ac86ac806f1dc42c28e48806308fc4258399047e00fc01b8031038e448c02b885301f619c45e38349263a0c3c0e996bf066e0cd408f83bb0a461294206966281f70e6411f803f006e00c40d883e901f500de0e38037240503ee78b8031038e448c02b839901f604320d8c03f0062072a07cc0f9036103560dd80ff026500fe06a803f1dd208fa0e9c081047e591c6dc83e909d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1241c88c5b29162ebc17683050336003c07e8c82860b01241c8830500e6027c25f8355045a5aec798435585020b0414143058992166c29342ed84620a0c182906700e5066e4298c6d175e316c56f948b00920e440cd800f127a07320cdcc6d10a62b7c1c88049175e066c0408c1118b606ec1768d9883373f141aa8101033604da176c049072218ec95690312d8e522c48584c9097e360c03980cd05da224a2c7c3911e3116264248c2087074a8425183830aff203463345739096300223cc92d047d0f8625484f52d150e0e43c92a109463b94226844b001e1fac2b5886708922e4c21c8bc5082a29c4432929d0052211442388a1183a21fc60b8c012aca2d6423c8c1507c22afc1c185598bce3aca1f0c78b0e7e1da42bd88308707219c43c929d10ca29c420a92a11dca10e45e2844917261134225800f0ad600a460e887f108a305c4238c0108f23054ab28b5906d232045158a29146635cc6548925068a0d0c1f08ce301e2088c112838304862ddc4b283df03ea0c9223cc3690e06543c5158a31145228cc6b88cc7195224941a28343069203bc07882251e9e090c10e896514361f3c3bd8e3307c246e423c91ba8a97179c29bc8471801145e28b8081183a21c4624451791c63fa42578cd482a752140a995588a27487c5118f568a0308fc4b7822689f334cc78744f39a664fb226bcd8d1c2912964e9823e893b069c76d448f99b64db2232c77517910efe8e48692869b1d1484a8a891a8e0d321d6cd8311250e9606c8f01110e0e921d3c0710cad0e961ce937287431f9c3b8439b91063ca464c439581b2526a1c1c0d91d090dae0148c54865b098409842ed845a51e2175c8ab0dbd0a1e4718d1b111a1934699426391f2357a12ecb3d0bea301211ed58d1bda525411e404b84ba012c00c815104c618ec959861884c7080412ec04b20d614f487592cd052e560416591c884030204a1541b198922dfc1b18b9a807b054404691c307861aa401e8412809f04cc09882630759012e0a882010c3218ec027882d0102470c21b81b1052e026416182c7244e1c944698447034618e4046808f0096241c3b587b704ba078410b86f7178e21443af82ed29b616bc2f08513050a0d6c13388632c123152133cc5718764e4c622425d83620544100882d052e186404091c3086e0264913876b088e012c31d804f07e20b0c163872511a6068c20a808d016a033412e884b1e762f1c12293db1caa1abc39b886308ca2f5212ec08110a22a4c5be886303b108060d881a7034a38fc10090ea8363023c34281a71c7e05449c485c2809f0544047804b009e06c48e183c9259a20b487581a5040215046a5855b03ba0cb2100c1510786470c29a8a65007a01ca0d8c1b109b232d43798297259906c600c804b009e054438f404f809e17240a881a7105a068c6ca9509098e136477080b4809f05442238437034e186441681b10b8258645e3872d04022e9c02783ad1c5508060a8882d0c321704b0c863d15d623bc3779138836318e4599820b2476397c2e08ba70db906b633986150af61ada088c7c12c2d038610b80e11d26029a081c0e30c39030e7e58b6512c22e7a057c8e30872259a045ce6305321b92014c83d009600a49504055a49a31a406c8e3919f900a6014883d1082012c02a866104ba011c421883f0222469c7e4886d0116305c6008b7718361ef40579305178a333c95185eb148e2f6c4cf8a0514f6444c60a85d314e502be025883d008e21b44208c0100aa469c2f18bee81270f745a6405580aa024c257811080ab20f402380af00960e0c0d681030096097441e80471082210c42981b1178a3004667820111e201541338b770f862d6476a8b3901860f2c4e2811084cf20f4023804b040223c41d04201907a02bc5a741b1907a21b4023411b84ce046a0d6c83d008e20fc025839482072104025883d008e040c41e8047009602bc1c1883d008e012c2f2886d17b5047e10f811a820721b460040af907a012c05780292541034e37191bb0d9102be025883d015e4a82067d2a701670efc03940af815e452c4788d790c8a222c4478905016502be049914b11e2191475b89791115024e41e92a1009720f40238841107e033c06988b302221eb4049804b277202bc08f8dd7074a040c430411f96c622dc5b3410381a622cc420883f019e04443d6883d0126012c9dc81b12c5e5254679950b10ba2e7488f85650f6a1fdcb4182cb26cd02be08880930096210441f80cf048e047c0578cf30ea502be08880930096034c4598841107e033c3d6883d0e62091c08f8b5303624ee4057825d008e210c43089c706b62adc27c8eb9020622dc3de921528260a1a08fc83f1082033c06988b3012606c4088804b0f5a20f49dc8247015e1cc412e8221008e42542ef82eb01d60dac08f89c725060d1c4ce8c3f1869047e12e883d107e210406780d31166024c0d8811100961eb49dc8247212a35a4398962f292a542c42e95b70ee61ed433b806d05960b14007811f092a4d9c94184150d3a36dc45240afa92a3ff40e38cf30ea6145c35f409381a622cc420883f019e04443d6883d008e233c0d68f870402024c1d38e472a7e522c027865b130e135c057800f0b8606ec71590a7259908065b388b916b5024e41f8841019e034c45981110f5a20f446781ad1f0e097402388430402) (ReplayFast.packedGroup 6 0xc4c04f417986c61c0c42b8a29195228c466386e927260d0c1a38f790aee063c877894f047d057e08680850b8d043660188d502be302a042c085013f3c049668c0f10ce3002042c7390092300c5c8836300823014036808506aa0e8c04b8c0b062609fc16482bb16fa302404f87db10d6304204fc8350a161bf204bcbc317220d8c63f8a29146632a4492809f045603949cc91131d3a105404b409f978601b40d581cd033206546ff8097a3862eaa042c4bf18060d8c0208c05042e08bc0428c0b18fe28a465481f8810b08cc1178739009205e4007904f0262065405a401b897e13242568c0317220d8c0208c05013e006c60380851816235438a91fb18fe025c1558c09145628a40398d7119521b240f1810d0b82066c10b822f03f30d1c072933100a62f0c42291dd1821066e0248281051a0e8c1628bc317320f346078bab2b5a3be2086c3cb0b8e50740668c0f045e0f64a738baa810b2e4400d8c0718060d8c020809f009212fc264809700e604342e38085019904362648b9106c6025c03983130036301c6018041013e12fc08687a52b5a30044368c1111be35420bcc4f10b461492086c3a70102378204bd48b01ae30042e3864f05d9006e60183630082027c2648c050e06006c0af819b00e6035c2e3864f02f2303c78c8b9907462f0a00dcc0306c6010460287030dc2027c02484c9095a29b46058a9b11aa023c2b58857055628ac51483cb1ae235cc72e8ca925aa4b440f187730efa1dec6078da31126300432785c11e024cc404b80e50036048c0e98345054e26b418783e6813f12b4602836310a61bfc3a58739175e302c6038c0111aa47ec64082ab181228ac1e58d7125a2219c3b98c0f11263c0477c8820812f0f741eb8bc317560434279401f97220d8c6018041180a172405b80970092170c782801f232e149c04f855f00e616cc0af819b0e06301c27680850e0d066e189804906c6215c1558a2b14520f2c6b98ca90652078c58d827f1786085c1ef8e71181e30443d28e2c82bf214c3448d45266d025e601885316ae1c740f783291ae628ac42b868911aa4cdc6a28c0a803f172405b8c0317220d8c0208c050226140c37f80970e961ccc5ab8c07044207bc61f815f1a0e25dc4ce8a0305a6094464e83471ca2007c0c7857708f1025e37f85c9016e170c6018b9106c6010460288531816235442b82ab145635cc19481ef16ae2ebc6008867181e3c0404b879b00d5025e5d78739012d043614b806a812f30041e58851111a334c4718bc3079a2eac71b806b90e23022020c4cd0b923c1405b92890e8a1cf45ab8c0b11aa066a004c85318b62b7c636806b03ca2b6c004850d16ae30140208d45266e50a45158c0503de1c741bb8e5c808330140f7871d06ee3f9480f40099806302c46a806b16ae07e45e1837d10a631b462d8adf03ca2b6c5658a2b1ae6002415c85c91e0a170c04b8c05008204348868f01252603340ab86df03c62a7c1638dfb078e2eaa15ccc03181623540358b5703f22f0c1be885318da316c56f81e515b62b2c5158d731ae20e1c25684cd097e4f2460280970e8e2acc81e85c7181e2eac3b995ad1df23c020f2d24d235e079406c8c8b08b22aec2e4817f03fe132403941f990a6316c56f8c6d03f2332456d41f983f230144298c0b00d60e1c15c8c5a841b08342e142b996ae300c46a837704a746448108a2a841b12b436441f990a62b7c1c68c03181623540358b5718b631b426681e50b923c1456d80b706ee066e5658a2b1ae6010488b410d899a303c4328c090ae20e9c36f810d041901066a38feb0d1500266018c0b11aa01ac1c38b5710a6316c56f8c6d01fa00241c681bb087a04dc6cd835900822b6c10b8377159628c4490825304a20bd40f181ef092630142668d2521290026035838718162d5c4298c5b15be31b45e1837d001213349b59095180e172478280b701b22b6c9648a2b1ae6066c5cc8c0e833703647808d4725261b7c0f18dfb1756111c19740099786214c56f80fd1806302c46a806b16ae316c6368c05012e066c56d924d235e1a446cd8c8b0b924ad42079227110e00220cdcb17145635cc6b8874722d22acc6078c091756111c2e393131e01025e58b8a2b1ae60df44298adf18b602dc06c8adb03de0ca2035cc0318da140c4298adf18b60e44024806b0e961ce43a28c0b180e301446a8097030638ac07e8e81026e04d410b822d037603640668bc315b6127c1ba93931df61efc3e084a509cd025e15c885318b6172415c8c6d00d61d143a58523033630044298c5b15be07e404b82ed90ce303a04bc0490722170c78082ed012e1c1a176cc0102ae295443a8baa83f303646008049039a320c4338c0f0b86193478081f92d7621c4604879b0a2a147c274927f2c5a003a0fcc391045a07e46d981e08573300c636806b0e96302c46a8745180a148c0cd885315be01241c88c5b095a132425f807305da03640668adb045a07e413d85cd05720b145e186ad06ea47ec60442ed872204d48ca80972d7501ae291885318b62b7c636806b05d9148e4298adf18da316c06b8a570b1d0bb60248391060a003c118835500e61324293855f0b8501ae4298adf18da01241c88c5b1c5603f44268e81026e04d46039289042e08b40dd80d9180a03345e1933715b612fc1ba806b0a45066e4298adf18da)) (q (ReplayFast.packedGroup 6 0x107c0c4846885db21e49508fa511d21f541c142d38c022fba0b2c3e302c90ae6091857c854f00a4620428da54e4252140d2e921aa3d1ca38425387463d3211bd47d1dfd08be103909c82b7056c3b641df81520d1207ec1bd01fa04da0ddc01704c1067668290b8833705341e14187845a3a4a0adc53b001d04760b18061808a01844ef411b88923f0207fc563278503560b8819c81831b9c3c091ba816702fc062811a812f110c2c9405387320cf2028c051054a0ffc71293050c09002e1ff8fd5054a3fa49828d4500a6002c9ee8f01052e4c4c799847b12d23732005cfe90f2632643cc8fbd01b6051423d800b22fe24a2029c63b01825072028c2a5260a3514302941100873fa44598fd5054a4c141cd805300a23c04326863b110e010c05995ba80870a5cac08e37025a14e4425804280a73fa41cd8fd5054a4c1402993dd07de3c04326863b041a0a5c04b80cd04c20f04240847b0265025e25f84eb01aa172428a83bf0bba147a029c0971faa014c4fa40519fd20e6c4598fd5054a4c1444985c727ba0f2c05b80510166213c5558b8881670e8c7f493050166224c2e185c7091634cc26184cf0aae03343b794fd03be529c13e40b38746014c7ea82a51fd24c143278f010c9a083444383110166170406680d501fe003c34994212c5a205493f811d0bc103fe07f8c93034e1784086c84b07c1035627a8f2281670c441d185c901aa056448884c7094e213c3b794fd10961d3c173827c812f0ed402982a5012e0e8c0248057193202cc0864135819a098409a410da83a359c69940b38c9a083428a80b30b9204d425f8260816703342758e66812f3f547f488b3054a2aaa02bc0d70335014e31d948b2d06507429a8d3280a34c1437f8053051209d41d1805700a1014e7ea82a5260a1e4ca3886d7099e131c6998187025a435415d8f0080a3012437f82a51fd24c146318b0300a2025c29389f10a4a1324278800f00a606ec11785cd26323c6204bc0970a1613c485d95c31b59025e68c938f0b020e8498a86fc808319140bd82cb0165006e00d80090c8a214c020810d012e209c06b941d1b0609d442b8a2b1ae2461c42993c90be22f8c5ef91fb17c9043600486451125027e61d8c4d23f6314a04bc0090c8a170c004809f11ea1dcc00d8041095a025c64c80d704ba23744174097897e15942568009013e23d447c87730036010492c88531e16025c3d780cd057e08dc0ad810c835b0124747415b819a191443c88530a62056c27f82a31aea06b4093884d178e149211bc4ad11ea23e492c86450b421a9c5168615046e214c086d49d021a318c426886f25bd043642b8a2b1ae21b144e6409fa282002204bc25d105e47ec60485f51681010600486451c15006e0048645003622cc447800908a619142e184cd099e34cc02085f1182223045e14041977e23045f5401b8012114c05b885300360f2c0bd8d29104a209c20283f702821bfc02085f11d822faa020c2ab16e9006e004864510a634a42e1882702821b3c449400990a631b462d8adf001217b400d8adb02be091c1bb810d26ca010461184cd013e172406b8d47212a193436f85bb22da215c5158d73012d0946b9a8856812f02dc06b8d47099a445a020c0090bda025c00485ed021a30a40af824700361b044298c5b15b60ddc12880dd008222cc7f491d2808300242f6885300362b6c0af8c5b03f202dc818804084a330a442989fd14622b2c0a98081008108fe3268f010c764ba411bc15b0a61043608681e4841b1934780863b052a1ab20f2c15f10a6006c56d80090bda31b462d8adf03ca035c11b8c2303de08fc42a80b706ee0ca44ca89fd02be214c00d8adb03de083462d423f90a62b7c62d80d7016e057c00d8adb001217b463681f9046e308a0fcc37703de34c48c841e582be214c00d8adb06ee00242f68c5b18da17142668c23095a07bc38e86c913fa28c48c889ff1a6a0c941e581cd1a8a025a0e6c8b31bea4aba0cdc3a318d505e60f186c882bf214c62d810d0b86214c56f8c5b02be31b4264807301ae05e20afc0090bda2d6c0af809682f304342e3415f98da214c62d810d212a2b7c024815f175e5b1c81884bf019a05e458588db1f8a18520bcc08100da01c464c829520ae222c0c3865b16fa206c925415f801217b4020410d90a600242f68c5b013e18ec020409f801217b404bd1a927fd021638182aa808346ac609401b801217b44298adf18b631b400d8b5b007f01241ce8057012e493200dc85318b62b7c636824703ca214c56f8c5b01b2172400485ed10a62b7c636803f048e31dc62d80d9095a13342648c230e3a46a49ff89970676078c36489fd1462215c459930d1c6100264298adf18b631b4004810d00362b6c926803f01b2172425684cd09920104607809f16ae02140f1910910ed027e024839d012f3b745eb4085980a2e445e183690e3a007c2144041980a03642e484ad132e0ceca4d81e316ae50a438e801f945635c4364401b9722043460183630082006c5ab8c050e3a094a00dc01f18062e441b18041180a04340af809f181631fc5158d710e2a12b402481130036171c0428c0725a21b240bc877b03c6085c6078f01012e0e8c741415f816e006a04fc74b095a300c5c8836300823014086811302be301c3818857145635c436481e30036171c0bc8217051a) (ReplayFast.packedGroup 6 0x15ba06fc8f91a662d7c24a81c501bd03a60148c1d007e2ddc11b80e906c60ddc1bc8c1f17262d6459c88f90876071c12f8c651eb5097e47c86450c963bfc324840104bd08de11b92a1056623e411b8c2105be0e245914381993221ac60c42df91f234cc23986490d7d0ace11b8c210566283c150c43505410ace47c859d1a660aca11bc2df082a10fc21c844308823a345c98bad001e0e042578847108a30646008c17046e306c2478b59070616842ce8bdb1a66179492c8bee870723b44238c010706191477f864917de17a420084d116710e0e2208e8d11da1aec239888e846f23b42d28de3107208dc40e9742870321a460f42df88e211fc16f8c1f070637ca16fc88f1e5a2232159c86b0712306214cc7c9183d02e61769225183d00fe01f8c1b05da02e2138cc1504c71c0c60b41f78052307439387110e3a2f6c60b936b182905962f88c00807f02e443c92a10ff602e401f8c151dca0b7c7d2403f8052307405c88c9007e117c63f8a2b145235c46548845182e1fc40f18ee507d2468413840b9983e02e40fb88f907fe10a48a08bee8173307c3e488f9095e343413182c91bd101563218071019e48bc2e1403f90f200a460e835b01d200fc05c8bef02d22f140b28b590702015459c42198b4e3d6a0b2c0e9007e02e45f78029183a04445c9836f02c907d66a4816a83d30ccc2e34169805230741be837f02a905962188b3882ab2ce42188b58817303a40148c1d01722e4c1b48429178902e60148c1d109e249a01fc029183a00fc5ac836d01722e4a01fc029182630748158c13005230743e280e90052304c60e803f030903a60148c1d01d22dda088c8630b1103a61b1841d1725030618b8f2e813b215c4598c67001100ce0778298800f00a460e8369119229c438a877b01d20eac04e8c7f13fa3ac46638005044628ac51492d10d8e398c3748a3b195207a41a1841f000e272406091c70222153c01985b70a0a12ea060c3e308c2048c2a4880a80671dec0148c1d0e2a23240748eb11d962d6440589fd0d8e29440608b7703c64b444318c21006628a4654884917260da41a3834308c204447578218806700a460e80330b722ce47578bee81d300a460e88c90e2a28c4a878b1717262d641f380b881831dec464837503d638ca04ec029183a1c543bd88c92a1e28ac6b883ab0d8e28c47588cc71cc20b445148ca914760da419f8a7101823b2c40582fd013a153c8e38a5f03ea11845bb81f305660d144b18b3901d2087a04ec7150ef62324a878a2b1ae21b1c51882d1198e3ac451d836902ca21f4187809d02d205520b2c77b238e297c1f183b0818300a460e87150ef62324a878a2b1ae20eac3638a311d62331c73092d105a228a46548a3b06d229c42a480c1238e1e1452f83e30762048c64e841f048503063bd8029183a1c54464950f145635c41d592d10a921b1c51882d1146624946638eb106d221f4187809d12ca25ac0b480c10222200c2db846d02ca1a7c31641698e2a2324a878a311d621dec6638e61145232a45158d7106d21dfc5cc8169060d0eae60b8879072f211495042d9908a3082159c1e30052117c1e582b317de10c492d42b58e12154a13cc2d9180109c659c8029183a2f149f28b9306de0e5c5ac8e7f0433211c67141f590c630840ebc029183a074e4238008830b181c59c413f83ea2024372856d048504ae3958c148153117c1da80a90756105c6908c20817300a460e80ab909e0022054c029183a0ad45158d731bf6078c4348c1f06ea0f341938a33124a28a46548a31198e251c6b88279076a476c23484671ffe2d6417c8873085a02a460a94710f26433437f872f0e8a305c5ed80ab04320eda055c161030a02ac09f895b12ae07f400384dc815306ac0b083cd0052307453881eb0e2a02a40eb83b7030a02ac09f895912b6255413881d308ae12c436240a98052307438a80b706ea29c44c1898112ba04ac22b86c5096212d41388bdb015202e470b8b390b1e2e4a15ac279005230741ba8c7f2592215c60a8c170e422f6c9b58bef0bce15ca13ccc1b076a10f20fac809100e0ad42a681228003000405d81f504f21c5422b8804887b2eb44348c1f087a21bc6098c2111ea25b4216443d887a2eb443782d8887b00a460e869900110bb61768ee4883b21e420e4429805230742fe860105f72f6c0188b3885b3211c61042b38796078c0148c1d0c022ce4159952b17250ace0148c1d11921c543008b390bfa2f6c19f8031178a543c5188eb1145635c453883e30bf20acc3bd87830246276c17d8f0d05b23b2a17dc3cb03c60bec5ac441d90924a82207c029124e30721f3c029183a215ca87837506fe2e4c5bb8b390862213c4938bee87c3179c5f742df887223b46de83e923e20a7416f8c67090a1fac00743d9982a020461d43d7973e2e3c3008b2c87a71dbc3b593db0b0e2c3a1dfc1a50f1d0e9e2e185c70992343c03943878b8e170c06b84cf1db107369578e3127660e1c0e683a71772020443a8c1c874f4b8c97043a19c5a0f4c87f438799aa4eca1aac8b32619096e12d8778867b2d640408b68836f089420e8342822321ec4688029183a32043848a311d6204445198925198e2fbc315862914e2188c187809d02461e0417e87bf08da087c4af8601036d02763708007048620142b6809c861f28cc4928a291952))) (q (q (ReplayFast.packedGroup 6 0x2fbc9b58c15004e2d641198299183d08ce0148c1d007e2f145c9836926d63054074897f18362bec5188a331d62249416c8175807e2f1417f8029183a235c32281f717260da40748ccf26e211ac1e581ab11261adc3b9889e804f00a460e803f178a2e4c1b4936b182a212c37081750b5a306c1d58afb183e28a465488451842333c01380e52732385c8898bad1ab62dda013d36b182a2e4c0ba85ad18361b841d58c1f109621ac60c8027199606d2013c029183a00fc5e281750b5a306c46b8ccf26d630545c9836915f621ac60c86e10756307c519892522fa169c2d080e910961acc176846705ea0c5458382f304661fa40b5802714ed0c560d4886f175a4ba40a1941c85db0f2c0148c1d007e2f141b4801b229505d60148c1d007e2f145c9836926d6305407482ed183e45f44bf86b70d6a306c0d588b311c22bec6108a33199e2494435846918320f2ca0e817522950bb65c9803f178a4dac60a8299800e07161768c1a81d303a417681c482d732bc0b541c58532307a0b2cda9046d03a60b28c21109200a460e81c51802454c01f8bc518362e4c14c8c1f000e30540748869175a0c5484a92a710ca38a460c431597de00a460e81c5124d0a660b28c21038a0a6460042dfa4b24bdc020914a853300fc0148c1d0bce17d45f78319167105960148c1d038a30042f88bdb10c60f8460f816501d245f42e184bf10d6306414c8fc882d305a45bb42999f824c4c1d3426391ae1bd212ac28b0199071633d8c21038a4a7206ac2a301aa0f220e2c1c5007e2f140148c1d0cf63084460825516ee02a49128bac84ab36a40e2d01b0cf6308401f8bc50842306c32e81c504aa28a4521826284ab00a460e803f178a0da433d8f071841059632e803f178a00a460e8415034e09540488165183622b46108697038a213c5c9836904c627cc52342638052307460d88d704ca40720dac029183a00fc5e288d7175a02a45bb83691802001c57d8c1f145232a470c8b392572144c216416584aa0b8c20a80e9007e2f140148c1d04c619ec453844f089630045c98bad053230540b28bdb0b5a120c422883716b2305c3b99565036a23345bb8da9183d05960148c1d04c619ec0b242998052307417191530b5a1cf441c426384aa069c0488697007e30844278455244a4a7212ac1a7082a03a401f8e8d006a2c1c610845b1802161412a8c1b10d6306487f92a084ab00fc5e28029183a197413182550e123fc2131c03f178a00a460e837516ee05a41f042558ff600a460e8c2111823c1c5148a4304ca3fc2074c0e91152308211acb7701522eb20e5d225175a02a46d48b7681d33f2401f8bc50052307446080e90f6e19740e58b93199e0da444d8a47123e08d437f8b2310c6307c42f8097182a1f4c13142358052307401f8bc51182543a0e5d29d01d200bc44b9225109a1952074c03f178a00a460e88a30d46308450792a1164603a41be837506fe2d645bb9023167103a645192a111ea306c6108b23141e22cc3db865d007e2f1404b8a2914864a8c5c9884f109a4f6c0e54097983600a460e885715961bfc390823516b20a045ed87931e2900fe074803f012e3084169825511f24a7212ac299012e03a401f858d04aa2a5c3fa8a0f005e4a8212ac255012e00fc074803505ca126450783ef2541095604b803f0d4a283c6c992a0838b306c0148c1d0e12407204bc03f115203a201fc03f16ee00a460e81c51842025c1b18d20812f0b7c0e28c210532306c0748029183a025c4648314812f071461080e904aa30540148c1d007e2ddc14c8c1b05be305c6408a31198e23b43db884917260b5457f8097062b307c18a8105015e10b218ac4af0fe5025e5ac8029183a32045158d710e0228c47588d730e121edc22f8a710ef645d47d288071d9215243f587ed05ea0ea4007809707ca2ce212ac0e9038a30840148c1d0532306c16f8c171902211c60087b710922e4c12a8b5922a607146108847180200a460e872b07c10b7e16c81c5838a4a7212fd6d5025907160e288f9111623e40e28eff080222320e2c029183a00fc5bb8863183e23e40e2831506ee0de45ac8b39038e097c35c41c590c6307c16f81c519322c8a18ac863183e0a6460d8029183a3c1c11a85991a8d0b7e3b98863183e23e414c8c1b0052307445e80e90f6e28c475883150d76164416f8804862b192c1c0429981d20a6411b8811102624043d18d831a66192c0e284990d760b4e17881a70b1a003a14cc2370052307414c8bdb0b5a240418a8f5b1672351416943158052307414c8bdb120203a43228eff17de100418a86010bce2ce460081c70b2e0ec424c4299805230741768c1f07c60a641c184170052140c3aa82ed183e240444a84f90b5620ec2449184870700a460e838305da307c48083e7112a0fbc27c831701d20bc420e8429076e11bc3c481a708b910a61768c1f120211cc1f38894883b0bb460f890101d210ec2c683e7112a11cc1db441781d21f7c0df82ed183e0f9c8c284f887cf00a460e83e38c8a456a1dbc9011eea13e214cc2ed05310ec6178803484f317c413c438b81361da21c4c90111623d74633438393d20ace3048b38846f0bb460f40e981d208dc60f838b056610b216fc7c904690ace11b84af183d08de43c92a11f4a03a44768c67101a37ca04dc29d052e026c007852f24fa) (ReplayFast.packedGroup 6 0x242c1cd8ea3182a39740f78b590e961a3c0668261045602d40ca8a6e83af48c43b7876b1bbe161c151419f86ea479a0c2c3130599059e0f78af303f20c940b38456825b00a460e8007182604b48154165994e380c1fd412d805230740038c1302ca042460f81851e0219343278111141e206478f8b33052e32640cf8157025906160148c1d000e304c92681848397172c47984cf0daa436a0b4c007182600a460e860317b617e45f7800903ee05a20e2c029183a02bc5e28375000e304c46c85f90bda215c5f78c010c0607dc5ed816996b2212c1a6827082cb03640c2415591260f0414b8f00827f1f5446f878d074102be0148c1d000e304c057902a81ab0ea409f40af8212307c0578d450052307406a8007182607140218184815f042460f8155015e20620aac029183a001c609902b261e30640848c1f1faa283a084c87902c903560148c1d000e002480d833f000e304c0148c1d0c06181c17d40538c9e08fa01fc111254200a40038155141e0a7c6658053007e072c60a40538866111c48587d7083500fe014803f182e283c0298a29148628c46638ccb053e30840aa841501aa001c4288169183609944858a730cba10dc005804309b604242f04053941e035401f8c17005230740e2884f1726014c0e58c150e06215a0e5c1550f26083493385c2838b001c0148009183905560aa816582224a820aac155022200fc0b28c1b02d31e34106876f0ed6161c382416598421fec7e48fc11e9629949ed83f900290556088829f141d044600381d681ab001c6098029183a22fc3fc88d91842307c7ea8bc4812f1e4c106820321b6133c8664053805230741b4836f06da0d8c5e28b3916b22ddc1ff81fb00a500fe0038029183a009e4258008800f001c4238097184200fc013833f01aa044460b412b83c608146538eff1c1d035642580068173331c6d34007881e001a04bcb93217e00a460e85e7000d009e60d802702ca2dda013c029183a00fc5e28007004e23042a58c20804f00fc5e28c1b015202e45d6400797de025c0148c1d004e2f6c0038278812f00fc5e28029183a0dd40b4400797de001c60a803f178a00a460e88c1112e283c9508b230c8a489404b879321aa28ac6cb83cb25d235cc0aa8b76800f218c0038b931fe2307c4378bad0052307401f8bc51182009c5ed871b01aa2ddc1ba88571462331c9128c1b000e2e4c3de8da7217d03a617f903d03de142446240d590de2eb45f78c1f000e2e4c0138bdb005230741fa8f3f0565001e01f8bc517de03540958c15000e307c8be886b183203a45bb81c51932365c7e441c581d22ddc01f8bc501aa04ac60a8007183e12345f740e9807e2f140148c1d1182108406a83690256305457d8a29148621ac60c8bef000e307c6548a2b1ae245f43fd833f004e03a434c8a7101521dfc8898bad01ca0454a0e817519c60ad42e385e1182e13dc7bb417580de035c2e2828b09a504565148ca9222628cc4928a2b1ae60f2c9748469064e0c3c2a3811502c20ae2095c02717b600a460e80d50e4200fc5e2836911822fbc0958b770152215c5d68a2b1ae6218c4358c1f22fa30643c990d507964ba40aac325099e2452095c863004e2f6c0148c1d17de307c52982b281ab00a460e803f178a230460d81c50396307a013cbef004e305c06a812b183603a40ba412b8052307401f8bc517260da446b8c81145232a40888c210256211c600820b175a02a470c8ef702aa2dda105c7b70f7230640da844d0896003c2d081b5089a00fc5e288a105be093c60f8e29000e30520dacfc11e260a5c953828c825700a460e8709007e2f1446b8369190228c46638c210da2394426d8b590a6e3d3c2728a710052307401f8bc511ae0da46408a291952308429b834b175a17d459c8049005a1cd460f8007025504460148c1d178a235c5c98369190228a46548a430e12333c3de82630da20d1415a85d5180103560138bef036a082c11780d50946191497b8c2110de13545d640d58532306c1178111254e4bdc1468c21112621bc5d68d9725d20fe414f923d099232ec1e985870b8a078476187f715d6085406a8f64822300a460e803f178a235c038806d0222307c8be941d21b60fdc11a422f845e08dc3cd82cb057e307c4318232846f08bc60d82370533044460f4237a54e00a460e803f178a235c3cc8c99051a08dc2e3428d995e0e9a11bc7ef02f6036c6768234845f1eac78580cf04ae2062105c027036a306c5f7820b045e1ea43cb82cb057e307c60c886b0467308443491ad175908be1468bee84170a342668c17007e2f140148c1d045e2d641be86df007e2f140148c1d03c6082c5bb8d2921864b2460f80b714560f7c6fe422f8e8a08ba0dac0e917de05d64bf8236804f21345f786e1004e1ce45ac83ab0466307a013c029183a00fc5e28b9306d22fbc9b58c150dc2009c20a829918360eac57d8c1f146228cc758892505b206d45ac817526e230841e5925885b300fc37083ab183e45f40748a63184211544358c1911260bdc974845b033236c20dac029183a00fc5e2936b182a2e4c1b48c1b15f628a465486e10756307c20a884b180206d444b886b08aa30640178c990d620e6c5bb8891167106d6370936b182a0eac8be8c1f1096308492c88e1008206d470d85c4853303a45f7897f072d009e01f8bc51726)) (q (ReplayFast.packedGroup 6 0x507a025c0290a7a0204b23803d02a2052c039804b0c2a54f457380ff0ace324462d84ab0fae0432025c0290102591c01e814b00e608cc29e801902a2183c3798773130e15949a68fab00260a7440b8771178e53e41698b0f05ca012c43181f917fa08f42e283c11f0a084c70490e1074609f2025c0290a7a01cc37985651f56004c14e877105a602044c3934d18b219d401c823d2ba500f60258081007a092c43180470a7a187469c87132c8d012e040803d0496218c023853d0c3a34e41698ac30ce900f601480812c8e00f49e783c3078e33b414b8a0d2a264b346a781a70346187cb7780b4807b012c0409647009e218c081810700520204b23804b009e218c0819211008e0f2c5c3803d05c243b4057817f04720d7c08b8c3b03c60dc44cc403d80520204b23804b009e218c0818545242204640348cd908a204c453f800f034e069401e41318052114466c808110c62e1c5ea80470796182c1af813100e605ec05a80e5034a003c14e83c9082a444c4ce89a51ae628cc19294df03c60dc427e83d882630a5c165876a80d300a4040804f10c62e1cb23804b0206484408c8047079605a4913806904d60a5c8e18c3b016e1db420a8371016a14ec42b80e5273a28a40078ca914fe426c1af41038052020497580390a6a4c8467c8633020504660148081009e218c0239647023258e41f580390282544c99041198102012cb2383e9020f48e41f9853505c23244081404f8052012c040964718aa04c45e9804f06fe0dd41b48b47170a2e84057810719bd013e0148081026248440259647009e0fc491c83f30a6a0b8408c413180960204b2383eb25d614d467c811984aa040a027c04b0102591c0278a7f015e041c05a817b1da23e141dc844702b5041e01480812c8e012c0578c552d76041cae540af99f2299429d8ec2809f00a45e98b8518aa0f2c02580812c8e1be45d0804f015e0b84876817f0ee608e461c811703c639ec4cc89950e0627f462186cb109612b47829464822f0204b238a6528863372057c029015e315405a80e52226267c4de846902322d1c130946522d64ffa057c02918aa0204b2382ab064e263c6b98ca913760d0c84d846708d2085c072824d0356045c5b38b47026604c41368e930169013e0bd8ed11f0a0ee43b5404b80520204b2387b704ca14d429d87670ec20f241e39421082a0a8474b82d3079648e40079211009606642238c8f0c3205fc0b485b50586013c05a80b704d6218c62a8bfd015e17f45f4884b0fee091472a873684d702040238069170e30ec1b882aa809f00a464780812422591c74394e7042e013c431826b00d2212c133404f805231545fe8601009e2d1a135c8630111099630f80290102591c1328de70206544c16983c9053a33dc00494f884cb0a5c1e382cb0edd092e04096470a7a34e430e825504965bfa12ac02918aa544c96694668497163414b958105960f148e482f1002508de04096470296184411b80e30466092c7d892da84970204b23823701c618440a8824b00260bc4b168567244e5baa127ca2b146235c466386c5095a2b3a125c0290102591c11b80e3046631540a887d71b4231449a687b7187218440a58c590fce162c6218bc7154e12b42b180732b020b1416487730d8a27dc4fe8d711a0628c450f86e71e0e201c10b835b049609f45b3423780521844040964702a2052c62c8c55053e33e43b787b70fae1dcc2b3922704724d3462880732dd630e46d082c929ce31cc10b80670b2a16046218bc71d4a280c5028d7114421b1440284ad0a0e37ba119c151029614f426c82772c5a01cc295800e821700a404096470296038c3798987269a08e43b98cd90a7a054462a81f917fa08cc6078ad702164ffc2f8924d2c5e59345f48e09053a2ebc118804907221dc41a78a26846700a429e8c552cc6176c6168aa70c0612fc5f441f98052020462c8c550b6e17e4a329663234d0506228861d054223f2057c0292a09007e836802918b2050462992251a8a4ecc5ea8b49008e0da41198c3b003e2e1c11f8a2b1ae608dc05b80d703f20ca41938d8316d2078c1e58da311263c040578818847f00a49d9804710ae1c0c0138c44846f31642e4814118a6011c9128c2f046e12fc80b423798b22d242e380530b9212b4327864d0282314c00f8233067e48941da826109a602d4425814d188a4cc4a1c401f805208cc61d92251a8a4ecc023924d18f20fd41ca863b095a36047dc941f03c6007a11ac3f5130908ce0239225185e1e747519016828300a45a48c59008e1fec4278235170e52941198c3b10b622cc0a08c2f03b20fbc7fa80b701ae351c44985c111021b5a0a0c85b1166452c0a08645016e035c37f82ab1a8e38d211ac02918d2294c0ec423380522e1c02387150d821fec5a48c590466191431d81d900862062119c0470b8e170c05b80d7095a386c45982ab19e2027a117cfeb04bd0856014918a841b2cac4474111810204420eec1dd0611082e13583ba8407109c12141f78b1a160435b41c5853e489c07d4185820a3bba0b4c17f082504b616b835d08da3e741ed811e82131a745dc4047808e315a057c3f7052e0612054cf01051900fe12a85c6800f00a460e8007182602bc5e288d90212307c0968b7701520dd40e28bad1456044440c85f90c06181c004816917de2f6c59c8ccb007e) (q (ReplayFast.packedGroup 6 0x1dac0118769013622c442288b318861b7c36b83c303c61bfc1e589992a1e2e14514923904120ccc654853316ce42dc05a404f80264a8407c804b806e1dac14e868d1d1a00a40784039802603e401b876b053a4a84025868d0071012e0148013000e219c95080f9006e1da43b58023013621245d08d41170a10e462a88b1108a102c4598c43157e0f0c38483cb25d626642ab8914807300a4009800710ce315407c92a1006e1dac14e8e8d001100de009800710ce3b1c00992a1109200a4009800710ce315401b8da1157e30e43b980f925422e84034804f011e02440078039012a012c1b1836f170a2d1c6349464809700a4009800710ce3154950804b0139025601488b318ce4aaa025c013000e219c5148ca91462060c95080ef0052331c758845f000e219c6078c5510ea4a741688e6103fa26cc2178345197e55942f880e500962d1c5b38f3517d100e6014804f0122003c0c18013000e219c3b980371742023c607806918aa368465e8abf1872008c07c92a117a611dc04a884506d2543c62182451c6628ac5188a2905a23c4c6b88d731d62331c65482970d8a3984039938b095a087410f80390a8e277c4b180af068e17c405891bb060e414c2e18bfc81630bf440585ed00890246009800710ce1dcc01b8ba100d2203407c408f80263ba2027c0132542211c0148091011e1dcc01b8013000e219c5d0806918aa368465e8c39004603e4950804f0d8a27f4518809d06b60da41b18bd3170a35041f4815701620cda027c02901221dcc01b8013000e219c5d0806918aa368455f8c3901f24a840758ca713fa28c404e836906c60dbc5e98b85168e31a4018804e81d702443b980370026001c4338ba100d24a8407580ff11da319a07fc029002603c600388671fdd03be4228c4281d700a4009800710ce303c2b580910ee600dc5d0806918aa368455f8c3900464a845e98477012a0da4a878a3114523ac465491ed108a310c1228039015e0d1c2f8822117d200f40148013000e219c62a80f9036a1562057c0291462331c0f18c0f1872315454580f101d62d1c1a08efb1afe138c26f803303ce07ac5b38b8500920e7413d40698052004c003886718aa368455f8c39004603e4950929d0eb61054225844d0872003c5e984770ad60da4a878e33005628c451481d51d6232a48f683451dd2303c078803900fe0ff44b892290451013e25b8eb2807300a462a956516ce0da4a878a2919520d140728e33146624948c08a311d6247b45158d710d8a00ac5458cbf069203c42f88b47093e12cc258821f17d22ff41838963019a46ec11583dd25e900de0148013000e219c0118c5510ea03e49508791009e22cc4238c0f109200dc9578039115a17c45f48e7328c900de422898708720fb42058037101a0f0c4c8820f001e051c0b78fab067612b49fa404f80264a844248013254221140148013000e219c5d087fb1872315494e875b188601a4027824706da08841088efb272628a42bb82dd0f9e32a450c8347031e01fa027c01301f24a8420a804e8103211c01ec029007901a60148013000e219c62a8c430e062e844c3815d0ee62a2c07c92a12aca2d9c01b8bd306d2543c0158a2b145228cc11282231ae232a449286c70d8a0d148c0806908961134007856b108e303c07880ef040501a600980f92542013e01c8847009700a40038867007b057c62a403991d215fa01bc8eb08720fb418b8389056d00ae1b48cad2a1d008e0148013000e219c62a80f92542006414f811b19f243b47e080371c922e842bd855b082a10e45e98369005633b41e581c5197648e40bb8b85004600e461c884518861c0ca8789991452078c6548dc11d2500e600980f9000e219c76390ec8057004c003886701f23f0467c8019053e392401b90ed1d8e15ec00992a101f224ac0b9816d197a00ac0148013000e219c62a92a1108e0792015c8e90d75008e01488b30d764aba009c0812c8e00f40a8801301c60a7c01187711e2643b475d853b05423b0c22d40238102591c01e801301c60a7c015861100461dba015c0290102591c01e81510fae013c00980e310c64d3401c86270096052c015962f0ec2003c30a8fb305e20b247a5841303d219d2027c03d046e0204b2381510026038c0a5802b0ec218549a38f4b0596268c027402bade600ac039800f13823eca025c02929f1008e01482390102591c01e81510fae4d343db801301c6182c11b92272716218c7a582c9008e00e40c28e93030e2f5410b823b067a0df41334013804600a40408013008e182cb23803d046601a41b88c590a7a052c30786f30ee6261c9a68abf0c4e00e4b268bd5053a205c3b88c450f6e48a419e80af10ae543c025963917460b2c52d40af8ee614f4518824f198e01cc37285651941004e014860b0102591c01e823300d214f400c81510296218c62a823719b21bcc3b98987157e36840578a2b146235c466386c5095a12ac7d584db002629cc14e8817188502be01480812c8e00f41198c55029608dc37989871b424d3400c8cd90216054442b804b06b601c4b7f858d05a62c3cb76835925060d8caf140699872218c1ec404f80520204a7c86751eb2218c0fc402380520204b23803d02a2012cb7f87d7269a14f4ac087730466185411b8863008e30ec313803906e218c45ff85e71822212c0118c45049e) (ReplayFast.packedGroup 6 0x41422680010ec60f041e481a110922e8407f87d50d8232f41658073032a1d840778847015d000600980f92542008c082844d00023d2c0cd800100264a8401180ef01f2041422683c1052e1d9c05840018052004c95080230faa1f9436080ef006e1d44123800710ce310c62a8abf0e1203e408281830f6e2a2c43a929d0796040c075800101ca06940cb939d01021d9c24f80f110ae4e4c5148223044a32a41a2803308be4bac1f4842f0a8e2e144d8804b04e500ce01480132542008c3f287d501f204140cb81a5273a1d9c14b86c10ea2091c3a78033247205a40118013000e219c9508847113a1ae401e4033810203bc04a4001805203bc01b810301d6004c95080230faa1f94360874f0a06001c4338c4318aa2afc384810503061edc54580f9108e303c0568bd308ee2bec9c986d1145628c411284e51d62331c045821f00022e1491c85470bda00ca000c02912c6040c00992a100461f5455f800710ce315457d8a311d6228ac6b980eb0fca310c3db9393044a0f2c3608751048e1d3c384810503062a2c07c8e7b033e0aac083800103a102b60148013000e219c9508847181e008c08180eb07961f543f286c10ea2091c3a78abf188604140c187b718aa2a2c07c845f25d60fa41f58547170a027402592ab1e6a35a45a385e91d65012e384885727260aac4cc8a31044a02ec0f88eb1198e0352019cd71044a088c025803309ca138c10e821f139e277c4b18045100a0ac422b80d3027a12ec05e80ac820f02dc8cd8b47037a08aa081c013254203e4003886703da03fe01480ff18a903be0148013000e219c9508c5501f203bc08180290026001c43392a100461f946218c550faa2afc38487b709b632c46638a3101de03e408288572556458c340884725d606fc04840ef80264a8407c8023020a1134003886709b60f044c883c3052e050c0ca807310922e840778847012103be0148c5506b60da41b1836f17a62e145a3849711da3894a33403780264a8407c8023020a113401b80ef1e96066a077c029002603e4003886725423154077810390922e8407fc36906c62f4c1f48b8481df00dc00980f9000e219c95080230fca310c3f5810501d603bc0d0814d0286065491e825f20c2155404780910a3a504a077c01301f24a840118105089a29948e180a7108e02760148013000e219c95080230fca310c62a87d5157e1c2408281830f6e2a2c607804b198e28c442b804f27fe51942fa91630d0237dc5a340818052004c07c800710ce4a840118c55020a4e7414f904f226e572a025c2d5011500de0148013000e219c95080230fca310c62a87d5157e03e408287b700961dbcac080b1077a00dc075809d034a065c0788aff010200a4009800710ce315495080230fca310c3db87d5157e03e4082804b034a065c0788aff16ce1fb400c833f048a1b040778fd901fe48e45278a7704fa09fc092920081ff12ac00992a10046041469b855d077d03be97588ed01dd03c601488b32556458c97580ef9ba612aa04ec02900264a8407c8023020a11343ea800710ce315442380ef035205dc039809d255606fc8b1409d8052004c00388672542008c3f28c4318aa1f5455f87090f6e215c5188cc7013a32c2077c0290026001c43392a1004631540828681001103ae009800710ce07b495040378026001c43392a101f207b4014803718a902c60148013000e219c950802301f204142268c55078626440a18195108e01cc4248ba101622e14057835b06d20dbc5e98b47092e389401888ed0c3502be009800710ce4a8401187e5015e310a058c0290026001c43392a100461f946218c5506c602be048809da826025625e84aa812300a4009800710ce303c95080230fca310c62a87d5157e1c243db8cb1198e28c42f6804f2356519432186b88097004c950802301f204142268767078200a4299802300321b04009800710ce4a843f28c4318aa1f5455f8709020a060c3f687b701f20f2c975923917a611dc7ec8b85258e0dd49649393145628c451982171ae6331c4928325003a32c4a0592dd03de211c607941309ca29dc19f85008047004c95080f90096008a01cc38b0ed500de1b4836317a635045c240238052004c00388672542211c62a80090052004c00388672542008c42380f9181e31542f88be9036a5192011c029006e1dac00980f900461da404d829d000e219c9508849174200e461c8c55082a113421c800f17a614e42bd852f06d2097c42388451142303c621870301222694519950f255e519432386b481230d1465f80e500d22d1a027c0291166001c4338c55254231fc55f88e927fd00e600992a1108e00a4009800710ce315407c80370ed6008c3b4809b052e303c0278557007248b42f88be9051a156201cc029002600dc3b4804f0aae03e4253825f20c215ec2b584ad000e219c607803917a63154950884917420da43b58023013614a45458415108a22840488c4326fe1b6455f8477190255945158a2916ce32a43a2834928262502027c013006e1da407c876b053a4a84027844d001e14bc29c825f0af6212401c802301361b7c048c029082a001c4338bd318aa2e841b492a1108a2284621937f157e11dc640956514522d9c6548209068a55f40728069819202d2027c0290026001c433803917a6315495080f9009e21245d08369006e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3215fc091057e2de42f68f5e857f044415f887516d90afe00088e1005e2dfc15cc87102210ade3c9800084bb1b5c36f8745153d06ae5bc80910bf2180c0d541c588fa27a406141bd818623b4220830b032506c643a811083270d6c8ea847c828f064c058836501d5016e403854d101100b60cc90d9037e06647e681bd16de0de4598802d06b6173c2f88bbf0e96012403285ad2496162c2748fa71d2a016c18292a7251d016e2e78210805b06640168bbf109e4f62016cb6f06f22cc47e68199037a06fc1ad802d028e436402480fd001e173c12e84ad00b61334108405b97962f3c3848bc9038a06c45ea805b10da09aa0d8cbcb179e1c245e481c51d1a06c20e2c2b710da071215bc11104b237c49298bcc84bb173c2d0851f09d2160c7d381b1838a016e2e7886d042209740e6402d837e0adc01681b100b500b615b8b6f06f22cc47e68049037e136c0168a35174a0004322873525d2386c5ea889310d60e6c5e642b78332213c10842b38092147c8cc85a70b4236cc97482a280b72f5469385fa80b3016c02c404180824bda01cd0ed007109de03682768563182c32940158c1600520abc60b02ad0a663058542851b182c29f41598c160562003c61d000d0a2630c800681c7038c00341498292001a13ec641000d09e630880068297052c003415182a2001a13ac63b000d09ce31f800684e31a1c003426d8cee001a135c673000d09a6338800684cf18dc00342658c6a001a12fc633000d0976318800684b314ec00342558d06001a127c53d000d093629a8006849321e4000405980b20922020c04124b1092e39c835083cb0794a5f424580de290211ec8f50a3108ee134809484734b7c02341cf909e012a0e5c73f039d02ce59581ca80430084059409985d2026211bc73904b1009601283fa846701c4599422f870a0d5a115c7452919026e14f809a8453097404042258c9a359a110c371008d0876542809484270c7c04e4211a25a034a107d35d0211080e70680ba84032e3405641f9ab5602520f8d52d017507bea52804683db456405d41e9ab7204220f3d639008d07969b280e083b33c7404041d1952200020a3c1991f9a2dbc1bc8b31037e213c5e18231009206f41ad88492c72051c1ac85e717821cac2fd8db30c8a452c2e180d7097e2164b0a96ba828f0b8c141814710da001a0e6c615000d07164248bd4837f00244278198837b21340cc41b58c3e001a0d8c849033106ae5b98ea316e106a64e1943127265b0a0d3c86b01750696437810880d309840344029805207320cfc02907ad066e01481b0833300a464740c38052030a0cbc0290511063e0148266830f00a428b417f8052588a0b9c02903b105be01495a882db00a413a4169805214820adc0290941054e0148e30829b00a42a8414780522f1a0a1c029276505060149390827f00a40a9413d8052513a099c02908e904c60149422824b00a492d411b8052531208cc0292951045e0148ff6821b00a4a08410b80524f72083c0292775040e01492f281ff00a494640fb805244ba07cc0290c0903c60148ade81df00a41d940eb80522d92070c029185503560148a8681a700a45e840bd8052242a05dc029189102e601483ae816300a45cf40af8052313a056c02917cd02760148c0c812b00a45fd409180522e0a047c0291689022e014874e810300a461b407780521d42027c02918c5012e0148c5a807b00043ea88df0f1a38b401e80771a6500f646f926d007a04fc3ea817f1f0100f63c688df0faa223403b8996806f00a4b42403380524c445cf836717a1008e0148826802700a4a6a4003908e00a49cb400180020804251400180264a8442480290006004c00388672542008c3f280f9020a11340008c391d8e1f5455f8c430fda1edc62a8ba1006600dc1e183c10286065414b8073098a1b7c1048b6706362bfc459849922c500de0148013000e219c00180011872315401b84c1098e2fa42fe8eb2806f004c00388672542000461c8ec7108e1b7c009800300324a8401180f9020a11341978013000e219c0008c39040e00a4009800710ce315400180011872519400492a7212100ce00980f9000e219c5d080ff006600a41e580030026001c43392a1000230e462a8847006e131ca3240378052004c00388672542211c6078b850006006401187e501f20414226800118723b1c6218c550faa2afc38487b70dbe1b5c0f1832f0e8a0c945f480b9132900ce01480030026001c43380f900464a840008c390fca310c62a87d5157e1c243db83e924722f4c23b84c50a66328436840038052004c07c92a100460414226800314ca001c4338c55108e303c019904f2b9100ce014801301f2001c43392a1004604142268003078621245d080ff1152211c1e58a650fca310c62a87d5157e1c240d480b502ee02dc0198b85010e5192019c02906460aac8e781bf2555000e014801301f2001c43392a1004604140008c391d8e31540d08143032a0534117829f01f648f42aa8847113a1aec9ff400180521b04009800710ce4a8401187e5188631543ea8abf0e1203e4082844d03061edc54580010ee61d8c65e83c10792489c16581a1032a01cc4248561174203fc019808f181e0274048800309ca00dc02786bf001100de5158a311ae2331c36386e703c60382019c01301f2001c43392a10046) (ReplayFast.packedGroup 6 0x270a060c86d00ea09041508255021901d613a8897017a15e412040579116223c16581cd051233d489940378332030c02b803701c206f4060810d00ea23dc00040c1833203841ad80c300ae03040e381db0222086c4f441db818606640708317002e00dc02b835b10ce0dac47b807503b6071c06089e91a661e2410541db821a06f6423819901c2005c0de80790001066e127876881c3000401b8199033634cc07088928383212c02740e1833200dc070828703de064e436827481c3066400b818703de06640cd80c300ae00dc07081db06b607040cc80c3033609f40398311112e07e46998057006e03840ed8049002e0d6c0c997030426046c10082459c9e06ea109c0490e722c0c07b8515001e092c64941c18562070412941f98332066c69980c300ae00dc070835b045601cc0e082531125066e00b81f90332066c02b80c301c200dc47181db0216046a100c2e727e507e60cc819b11c607bc4368272833707e4326806f0332030c02b803701c2076c0cd820119ae005c08d420183320fbc7ab419b833609ca0fcc0371115076e47c813911ce3d6c2d38d3283770a5cac082a104f2500a070c1bb03de000400b80ad033207e447c80e103b60664028819283f3005c0dd81ef000206640fc83ef034907e601b888d000106ee00b8001006e066414381f903760bcc07041bb806e066402b80c3062604e20cdc871033505f6b16800f04da073201ac25904ee00d207bc7e701ed018e031876882bf010c004413991f25c0444a83111dfd037e3b485ff00c70934039403982a21f5c01c401780c600040cc8d45002d01d606f8074802f005c1b1803700ae066409c82010c062de40e388f90c8a170c9c684f88273030c02b8247033204e40af88f90e3104e602b801706c60afc0cc80431265018e061801706c600dc02b819906b607e40318b850bfa08042fc85e716f2084c0e38f351e3206ec0be806f09f1033e47c82651129018e00b8363057e403a01bc1990186015c01b8001062e360c47b813880af005c23e831b012100de0cc805700c6015c01b80ad0492030c0cc8847013a091465e810d11da097c06785e503f109160cc8057030d07160dc8d32806f071401b805704921eac0c38198806f0d6c0cc80c30492071401b80011faa335a01bc049038e23b412f8181108e12bc9c580368303071c0c087aa838b066402b806383de0004435886f10da02ec0848c9900c603260e0827d0191015e00b8363057e4a0c00b8363057e015c499418191f2097c3d785610389015e12280c3002e0d8c0cc8c9900ae07e425790848193052c67681810192093c0034245802e0d8c1008283050a030c0cc81c711f2097c77f88f9038a09142b08072850b005c1b182bf25050a0e3018b788493005c0cc8249057e0d8c0c3800084bf0c44165970084a705f478c4249856e06f60c981ee8273100c129413784b2073201ac25f04b209ac0e64017816211f40cc8137038e04e400b80c3037a23e4b80831106163bfc01a41bdabc602c400b82012b2e09245d080b10272005c1009259037908de12681cc84370004105c9011a66100c1f78d8311ce16aca8e92fd1c7a0eda0edc5f703f106f62fe81f88273005c10080b10272578c2f88847042504e600b820101620664699813911ce565a09cc017040202c423e81990bfa180c5c78b950b86071c47c938c826f2e5405880170c06080209ac7b7256100de09b830d0d7100d601b80350d71019e201830080cb21c413a401780ce0194058847d027206640f795e3002e010caf04017816211f400b8135172906ee74381ba832721ac0cd4139816211f400b8008826b17e40fc40f784b21da2033c199018602c423e835b002e1d2c10d8049062e0a140ed806681bf086c3a5831705de03dc3ee823680cf2e5402480b1001217e45c7868f02690196058847d03a6005e0618049016206641ad81c700ca019c09c80170b4e037c0de8ba311da064c24b831102f64bac20841bd912e030c0cc80b100ce0d6c03280170b4e037caf1406788fa019400b80c303320d6c0de806703dd06f623e8199037a3a348ce4067838e019c1889083038b23e477f86be80cf126c47c9082802f0d6c06180490332071c09c8dd10346491c0e282831a22147c00b81ef0cf200d48418067061623e49c6820a8507030c0cc835b0b4e16840078b43061607bc033820b850609ec2dd908311f2082a00bc0491b8e149428f817d0b821d1400b8cea838b030c024835b0332071c6e881a3248e13bc2ed800f00ce2d0c18581ef0506144484188f90d79019623e80c3033207142cb8065093a086a1abc14b000d0d4605e888e869f31bc629434ba78209021a4c03509f616c4007878f0bc10d1e4368046868709940e6434181c60a22133c7731b5d097e12f826700e50cfe18f8111035d0cf613586b6864b09946cb431f90e202ea18dc361011d0c5625490fc8627100475e4309879a0422183c337067608240774305a5ca223413992e885fb131c36b42fb8e5e3dba172c27d05c90bde424804685e717dc05642ed909e03c2174c169212a03e2172c27300e5077604681dd01310b8e1388255001d0b86446888b04e634ca0d0c1a102b10b762e381b385b206cc2e142d9839a573400341b39e1228b47b68288835f069c023411f836606bc08f42d3909e0272161cbcf08ca)) (q (ReplayFast.packedGroup 6 0x8a438a882e816719142e1914b01434384050404d847a01bc02680470046022e4368070809b191405980b50046452c2e1804d21aa1e4c84884cf02f601cc15e876f1c9e0a32026c0b7009a01bc05c816d287e28ac5188d711d62248406c83cb02f62bac963884b01164d846ce86ae81b305b403785c3009a02e401b88930ee642e400c94b71096022c9b086af10da2f5461d8beb18a603a45b440b58c8a02d42e184cf01b24ba421640d9816a008c037914b21c210b432285c3099e424459f89ed10964f3c1a440b580de00dc322816d229602dc2e180b5095a041c44983cb055502d6785819c816701bc0388022812f191497481df19ea189483a800680e319148a5826921c20a22037c07100de07c432288b30b5202cc9b78a530e1632946cf8096816701bc10981f080e301bc0f88645116607d4106406f80de265c326924d00de265c11280f900e201bc4cb864d080e238438580978ac246ca038c06f132e089407c806f080e101442c806f00e21ecc4cb87990c9a07d420383f50046452c45581c8810f2f545a48ba3177a3864608407180de0fd4216406f80e2021c059809700de036419d8f3f0b5201c406d864504ea3c04327864d017a07fc2e48157097e002413080b5034205642f081950671036e92680b38166191472280b304ea191403891ab10da511a059c0b3109201bc04b80ef02d502ce037941d01b6224c3c685a9229602f2037c07100de021e92c81d280df01c40fc8879010e044c06c8f3f22960e5403780b304ea0024425886d1876007c6808cab047d02ce9268087810e452c037813d1e02049442780b2827b021c2e34125810e452c07840a1800e3c241444087827a213c04b80a1027a064c13a81a9085a170413a822500a625a409280870e9613ac4c685a3053212aa0d4c86d02e5064e05080db02fd028606d8097027a01c40fc864509ae34a42e1816b095a027c43680a0826b0a4c29880990029028632285c3044a01cc13481b3026a14c40e680a1104628b20bfc3ad06a104f603881f9003504d6149853101320a8c70080150b420cf204bc097026a191474d4135812e3c0409e879b0b522cac326864f04ea191405e813501b23cfc0ab8c79223e53f470e4157a6260a5c119809913da055c146820a827b04f442380970c8a043209ec097165619343278f0104ea04d406c8c7909a610b488481dd046502ce19d81ff016504d604b864501f102ce19d820502fd025e10d8097108e025c92c810c812f025c42780971e7e008a046c019237e055c0468f830131025e04b80b30401025e449888f012e02f2059c07103f202cc26b85c3095a04d404f8071249a04d426b804d03f2224c0dc80c305920b144258125011609fc10b81a8826b452c06d92f08167493407c406f841a01bc05e407180e202cc2d4813507ea221c0fa888504de213c09e8c9501b2172c88f94fc826b02cc09a80711e7e0bb209ac645043502ce059864500e23c042028f3f045902ce03880b3026a064a0fac99707ea1e9c26782eb0b95064e92c81ae816701c4059813587ea069417b40b380e221241a8936f008e02cc1fa81a480e304d4529833f026a1914038816b01de1014203885881df507406d833b066e07ec0774071811e0cfc2d4813511c219140c98071015a452c06d941d19320fd44cb88ab042a07262e181f5223e1da4425875f27b607240fb4135832602bc19f85a900e202c406980bd045a4934780864f110e0e94075819705fe387442281e305760a9c09a8a4a845b064c19f85a91c8a02f210dd6672839064e9b78047067e1e340c98d97034902ce4498097acce360a038cb2b00e2011c0d390d5012e07d44cb407196563afc059823501b6351c86d8893099e0baa037c79d1656436c059889300de01c41998fb484171f5c96741f986b607e4105824904b6086c3268d670c9a01342e181f50372133c11681fb045e09ec426808b10564c2a124c21b0c9a493210dc20b03f20d6c4cb8f3f066e0cd406d8073040a096a109cda902dd082e06981f90416084c075837b011e325406c8f3f058e265c78084868427082c0fc835b04263c04926884f0436036c42c80f08437124419b420b83f2082c16941dd83ba055a109c40514b5082e2e7810d0403294c01141f980664bfc0f741f186aa054a0f7c14718ee034a0efc5c721c2001c144855726bd066636b86df0dfe078c12840ff8c8a1dcc449819918661f2407f833f0796077c47a8c4705561c843918be30e562d820efc6451d1506663228773033223e4445419984ce21b419f8bcd188e2bec5158d730d8219143b98893079621bc5da8325064e3212063c1df018d030e3d780c180e63c042e3817b112501d61ff8e24804f21b403a802707de0902013c86d00ea09d4a4388930186009c12080c1033235bc9b58f0b03de0a8412a800883df09d444981db0cb247ca0edc00719360f120ccc275112650743cc814b06ae16141508b3e8183030c120802710da09d444980c1024250743cc814b167d048643581f0818721b413a88930cba198c14480c30242351c0a58240824309d4070d1210399030e13a889305120734147855b290e0c543b9886b048230240a590951096170c03985e10b8e013c25684bf0592213c07280a12cb20484a738691002e085c517402790da09d41449487113609040a5941d004e) (q (ReplayFast.packedGroup 6 0x994449403d84d20d0a014c1af000607b4001886b2cbd008e5f280032299006e0018f7280334eb49de91be800701bc00188b30052332c6a18efd0036044401e81530c8a095c204817700461ae4054867f0d02006414d828d020a1dc2014c003003600a4011801b000622cc037864524b2095c02085c5099a325c76284090b5a05dc35f402983a600a2011c01b000600fc0118028807f006c0e9801b0047211c01f401b800605bc11e8142800701bc011805300ee000c2668055067d000e029801b000601de0298047034a006c03b8053010e011a03bc053035d01563c98deb04ba3172029c055004601dc3ce8ea30036014c43694ce80a701bc00d8053013209d401180770f3a224c0048efd014a09c4171842d0fae1dac14880c0814b0a240e681710149026601180770f3a3a8c056901710da0262056c099003646aa04cc099004601dc3ce806f003606fc13a889307964ba426785cb016e066204cc023015a01da029c06f0036008c9b580770f3a2b8c39482fd00a607a455582fb1de6072c78080d080a7008c394879d05fa43cc571936b00de213497488931e02014c17d82c10576212c19780991dc627b469d40ad8f3a01bc00d81aa80ef006c01180bd1bd6216c2164023815a01dc01181b1021102b603b8055908e02ca011c077108e01dc00d8023016603c405080551996221c7808297073605547278d8e81430c7c088408587ba115a03bc077010a30ec03781e7170e2ef45ea83cd003608fc5158d73064e02dc2e3887504e9021604280770349021643680b300de006c0df807704ea0b742e380b7048221bc3c6884b16da2ec44498bb30796021203bc077008e006c61788790142181c00f40a1803601dc08b408790da021a03bc86d00ee006c0378275010e02b42e180a10b8d02ce00d8008815b359c2e392e901ae05fa043c275199602f43c68893000e4ba203bc01b00ee533c023407780ee069403b8ec1003601dc301966a80ef01dc00d802310f2021a03bc86d00ed025e4258be080ef008c00d887900ee021e023910b003d01de00d802304ea038413882e300ee09d4665829d017a082c3c6824d278101de00d81208047006c0864007849a00e4003401b8036212411e801b109e006c011806f00ee046c037801b004601dc32285c3095a452c05b8d2904822e1c5ea81e718762ef405a809e80ef19142e184bf0992452c69492e9112601b402a80d7019a213404b80c3010e04d416482c50b4209ac0e686b7062a04a40938525299a01da036c5c3099201b48708096804702cc023801b034a1914063809d015e011c05686450102008c8a585c301ae213425682a70f7a3aa43b9833f10da224c97380b925d102ce059801b0c8a008c848914b070e170c06680d70d9e1b4c081882503c20af444940c78116008a059d1890c8a01bc8a585c301ae12b488f80b305b2031c64c941d08120af406c40c790da079c04f40b3816621b408c40b38c8a46242e18c970036447c8a580b700de0384003826b010e0f2c9748885098602e40b689a712660dd4155408791261964151407186ea00b200dc2df0035013643a8010807f0c64011401b8c8a013401f801b11ea16b435f81c31b0636ba00dc03f009a191400d85c7044a170c84a80d7095a12fc0668087047201c405940878c8a171c2e184bf019a035c112807300aa326414a876f0ed6393c146826910960a249ed941480e301cc9748293026a0f0413489ed0a82073200dc0710036011c01f804d0c8a01540d24071835e006e01f804d00de00dc322801b170e34a40438d290c8a0154322806f2296359c2e180b701ae01cc25f941d058e03341e58eed05561bfc02781ad032d01566658d6707364f0200dc04d007e006c322914b1ace035c64c834a80371914059806f007e00dc322914b1ace4ba400d403f847a00fc0268047034e0694322828b0b8e170c04580d7019a0154269403f809a191403780710b8e170c06b80c7283a326401f8efd08120af406c90910ede393c14685b104d21adcb8a828881b3447c3b740c7885a19140268071022621e4045801f10da09a40704071809a01c4063806f0c8a43541e5803722960e1c05b86ff0556464a063c071009a044c03780370d3216dc0b68857145228cc654892501b22e1c5ea8ba301b6339c5de9113079a37fc15581611b16252c06340db8c8a05d4a0e83cb206e0aaa06cc071009a09043228175007f1914a0e92e9007e015614f8054817309342e3923d019901c6026864500e2511404580b390da0b72045c5c3070e133c36793c080e301bc01b864502da215c5158d7100e2021e8c3823880e305b403780370c8a452c2e180b7095a041c4358c3301fe1b12026c645009a01c447a85ad22a246ca038c04d00de00dc03880d30162011c043808b0139021e048808f0c8a29ac4ce8d7310d602ec8a580b700da0c241934071809a01bc01b8645010e452c84a8071016e02cc036886d170e2f5461d8bbd016b088486b40b380de42542e184ad006e21b404f4097a5d2030c8eb8892810f013469480b3009a01bc32280b5145232a404b80b9010d025e05a8a2910da025a05cc5c700db4384036817b07ee2bac054406da83a33b403680a8812f32a4059864500de452c870800705120964136800f012e09040434097812e4f3a059c06f016621b4ae240b5a87e) (ReplayFast.packedGroup 6 0xc5ff8d7107ea0182015c055187600440468005038205bc00188571462331c02f803f188a2e8c16a8bff151e28cc4928a2919523ac45158d731ae2140c34c87bf00de007420f8189061e00ac1a2846b055e088c07687ff004a4b42037c00317fe05748298c9900262e1a030c12b0889017e629805d80ee0156002808d00a721b402a404588d60c0c234403f9096001600180050111007610f807100be01ba00dd3131dfd00160028076801b00cc95c8146800b0234008816f000a035406980af0102027400e803f012200345238a4913f6267c5028eb10036013c15386e51d4a3d3c3e584db042e0e7c058804501220204069800306b60dcc07d808f01d601241598db3095a103436287730edd011606a809d140a0a9c7a780d30122267c3e5839f016202bc75282170dca136c4fd87011326000c04a85030d32414c02d82f505fe03ac099839100920acc13d84ad02f1006e04c808c801b02440018095010202bc06980d5011a00440b7886d0036013c153800d06b60dcc0a080fb011e03ac02480fd008a15ac33587cb09ca05340078a091eca250c597404582de0044046886d06b6050402480fd00a603ec00d804f04ca140c34c8003008a280c3728ea509b6085c159840d06860d5c1358c992d150116336886d1ae235cc022405384ca0b3c02987cc808b1c041ae835b00fe087c038897113b201741ee80c5008a0cac0f181eb044e3a945028a2110120bd4231827b113608c4029c65d026e003a006c86d00360a9c33680d50d3221e4006866b23de1f2c27292a3140628245028d7113c235cc4a18a210bd21c042eb806120a6048c1c9894d01e63d1405f83270b7e11843618806801b0354436801b054e140c34c8053133a26ec5018a1f0dca3a947a7839f00f6108c17c800d02c60f6c02d407b8cda21b410f85d111361054989807b13fe34d4829845707aa201c04b850080f7087c4ec82650a061a64380807100ba05740228c9900e620242d3824d0ad20bfc256850103aa1b22029c66d1ae235cc380905300e20be43e6805b14422814029406189721df4362405b80b60182038c243043e048c22b84b91d91014e2e886e4803b0014057808d0f7a026415340058006084404294f3007e021404d8053011a0044281816f0d321c540528a2b146228a45198d711ae63ac46638a431952179c5368b7500e221b4829801b180e1b949c9800500fa39842ba856d08ae098c44d8a4d101225242309710800b4e4c66387150dca249400e807b084a226c0c681910316426c49c846b071e0bfc22b894913a2089c00284e6803b4e4c00e87cd05a219bc4f78456803b1c5400e833104c5021604d8053011a0044281816f0d32000c534821d17e62fb401f8b7300e231fc5158a31145228cc6b88eb1198e290c65489250efe21b4336801b17ea4e4c3e58f4f073e007421182f91012016c08e401d98fe28ac6b98d71043e059c2808a51010a007204dc053011a1ef404d87bd10da006cb2240a58bce2bec1ba8b748137000c5fa809990da006a01fc08d10da0fd41328325283a1e6c0a5803f279e2644135800e811b10b4008850302de1a64001808d0b9e02640238c4d17fe314c61d87150eea02940f38857013e28c425c884b1d62331c6378c45100a1b94730809a814b02645ea8047011a173c008850302de0c8c42580a506d241b2052cc4518a631bc6268c3b0eea011c38a88571c66027c0c78a2b146207546b88eb1198e016493586e51cc207cc15482ac813302340b780991096013c052833f0586321403888571452290c654942f10d630f415a9178814b000c008808d0132212c281816f285e069c05282471386013c2e793cd10d62f346198c3d16fe01c49648e33272628ac5188a2903d635c47588cc705a2290c65486c514e6398415a84b309ce089c4b989d6814b069c4358c3316fe2bcc5b0409981321dcc436832481330044046884b1386013ca17816f034e173c2818699000621ac5fb8c33187a02645158a311ae23ac466386c5100a29cc73084b901370ab402289d313b902665fb88570f8e080a04bc461003902360d780878006021c20c401987ea3bfc1328d55026a02340658018810f000c463406f93b20262029c003227900a6436803480270fd4043401180260044023802910da21bc084805304ca00f40378269051204dc12783f7052e054400780e307820bc4afb40879b2e3bfc14b81d680a71e6c436806e8027004400180128037099400d401180060044b2f402384ca00f412690da8037008c71b809700c609b413583f902963a82008c01100065c3a008c0110036108402985fd21cd014e00196ca80471fa43f3808704da003a008c029004621bc43680350021008e0b780290046014c0018f73014a28a4521886f113621b4008865d04ca00f41448137049a093c04d814b01c64ba464c861721d90186030880880a705b4001801b00a6291c48f950f2d95014e00196cd113621b432e8052812f09940438e37007d021e3f487e7001e054414440238046000c4e58097010d02960b685fd2a1e439a04cc457008a0b5c40540978f7a17f404b40878046000ca4489ca80ef21bc00840639932018a037c269007f09941a1824d049e4ba40398341029633b201ac793006a099401f817d049a4ba202ac26900a7099401e8289049a052c974941c807f)))) (q (q (ReplayFast.packedGroup 6 0xc2578005002e2ffc3008b490bfa2fac6268871003a10b2002c0030f92003c002884f000623e4099838d1b7e59bcaa0400f800612bc010804f138600640078037285e52b4783400f8032005c00188f9001e008c0124019800600a400c83ef00ed00a600b8003004a039c3008902804b4f34300851a8043000c257884b0041005600a8bf280470e640e3897a804300147b9813310da51d400ec00307de071c47c8265019e08647ad87af0b420a8438b400590da001200cc003030204e200bc645000623e48a081c5111500565fb8b7301ce4f2a007c00311f2003c6c94013917a2e3c5fa90bd10de2bfc5d480e716a900462578002801f192c00184af11f200640084005800623e43228d93054a0b843e49141059655b469982d9025d000e002800319ae0014088800f000a028400281110026003e007804c802700140888003108e003600685e700d5003e470802e801b21c45fb400797ea2d545fc810f15fd00160038347000a000ca02886d000f005400680050286000c00b8007001e00740098aab00420422009c84f001e1e3439f8ef31fe651c436b879f29fa081c26081cb04b209f40a48893002616ec01d81008043001c00280aa800f001c08d8003000e0014010886f280900860028003041d00763c6875d01461cf47bd824d2986436c809801c802f008400b8047034a001e00680150f1a001c00a800d0f1a00e40118b3f28423582011c78d00724ba4b9c8012802f005c010c0050006073a007c78d0072003c003c273000d003e53f92e907860f1c2238297001e01cc12c827d06ad004e0098289003b09f40394017800a000ca02961b002e006e437820e802f000c002890d280a10840028003280a5b94002800d002a006c0df878d0072000c025884b280a05a43fd814314d22fc45f98b8f17ea08ec5b98a2b145235c46b98a43195206dc1a28c9d25aa005c44d87b7033643b403480de802f28cc492865d0cca198c333801703fa151c303895125d203d40da8ced049e029a00bc6650cce005a00dc78d00720fd46cb83c704fa09ccb6a4015835e00140019405002a000ca7b401780fe047c4c58044802b001498d400d800a05cc436800d000a05cc0d28015000a02f400d801d25d2005c13e83570ec2225200ec27306a5005e9748015000a02f47ab401384e608da006c005017a004c001817310da21bc006820e80270014001961b0026013c00a8005017a05cc0a18003003a469c01080230bf206fc42b8a2914862fcc00480172d95008ea1391a68043000c00281730026469c2fc90bc803b001405e81d10029006e71b806304fa0fe40a5835729d2225200bca6908420da4131950f15de199c5188a3303a23ac44928b73208e024c09682d7079d005600a80bb000a21ac0b94015800a000c35581728027212c002800880230fd4446400da5ca0c1413e8d46800b00140068047244a01da006c005001a0044009922510ea2ef2009c005001a21b4008c8f504ca09a402b400d8006003403b8418801b4894002c021000a213c00b4005801a005c0b78ce71096001403b8ba3188a55945b44005802a00340088005002e004c425879302de000c3a28ef3006651c442f86d707963bf444388ab03c6130476c8177003604c472c819f1aee1c244cc911a8037012419640158022001400b800d0026212c0b780a30dfe1d140f78857145232a403b8d00802710b4006c017000a00440128793001a004c00e93db002a213c0c24015804600d400a801b21a9005697483f90996020c00a8a64804b005c4278011002e00140168029037a00940f74029805a05bc01e802b007a00b400b816f138650bc01f8028807b005c00280110e8a014c626887104ca09a401e828902961eec6684053934e50bc016801702de00feb618c811452290c65482b52bc100ce4498f470db100b642580168057314c5d18c4516d20d3c57f402997162f2c57f8b50804b0fd400187450eb2082418393bd1ab60f1c9e789ed1ac2281c173800f04fe068c2f0850f0a5a46fc36d40238f261d1478a8280802f005c010c04700ee011c0028029035d005e001841900ee000c00b8418803b1e4c71b876b1dfe097419090d4802f021c0148004801b00143c9801300221cb4563947109964ba41408a9f03ad0016002805d008d0016008808d000a00740068bd5109e00b40198c7725720082006c005109e00741b4808d000a00445d18017001a008664c886d0045007600e8bd5011a0014437805317490076002884f004200945de8005038205bc42b8a29195228c46638ba31c2e039400e884b188a1b9426d85e110ea09a200ec011000a07040b7800310ae28a46548021004a2ef45d18ef51c2e339c61d8bff151e28cc4928a311d6228ac4a38d731ae2017c28186991ef2212c62282230f7e21d41328269051204ec52e814f25a21b1c00e8189061e03b41e88164803b090c00e896520aa46ea012c077004300144278055187600fc622808d000a000c5ff8a8f002207040b78857145232a45188cc71d6228ac6b98d7100be140c34c8ba305aa00ac0c78e511cc601645b48061170e414c010805b003a0bd40c1841f068a045407280ed104600941c7800f0d921dcc14e81e3059a3bfc449402190ae28c466386e51cc63ac45158d7313c2398427087730efa008419483270d860f2c70985be80c3) (ReplayFast.packedGroup 4 0x6e43682750016006c01282dd04ea022a00dc2750006006c86a8d33099e093418e401d85ca0072012c005004a05a2013c1bb04b209da012c00b000a21b413a82e8803b019c86a401b80060d34028400f800a02aa005c0050156000c007800b006200147b5801380ea000a005c00b002651d200acaab041d004e002800b0036001400e800e8017004ca17800f000a000c0058013001e001461480030012010ca134013802650c4009800f000a04fc0018025004e1c5400193d5145635c406e80290bf20052014c00307de0b6c4368275112621ac3b98af316fd0096007800500060094013c03118d23daa012c013006e001409f8c7f1452290c8d3800310da008c00183ef000a09d40138893082a3c2c0ed8c9f1345008e2fc80e6803b057c0014013800a003c8d3800310da007401180250bf2004a012cc990006042c07b8273037601ca011c00307de0322005c03100163daa010c003000a057a007c00526ee00140ec8005143a00140b4800f1f76001409f8c7f1452290c010966b004e10aca2e4021800a4054002816910da007613a8016801f001400781688033005c001827d04e6326403982970489005e00183ef112650741ab82590eca0a848f9400f800a03e400b886d04ea003c1204017800608940a2400f80da171a002c0030f92)) (q (ReplayFast.packedGroup 3 0x74c002c007000a30bc8588007000a30bca2380130016044c003800510f25014007815b003e0022007c007000a30bc007872b202d003e0078007000a04fc01b8015013e501462684ad00ca170a00ac007000a002c01094048017001c5a48007000a442a003c0050156009400180070062002c0028b4b1ed5001e007801b000a518c00e801b000a04fc00b8015009624342fc884b000d007600b8015006e001409f8b5b159628c466381e5000a006c4074017802a51d400180170036008a00bc015000a523a00ac00b10da005c00d8025000a04fc00e8014802f1e4c001801705ca09cc013401d80063dac11587450039) (q (ReplayFast.packedGroup 2 0xc00481870012000c0078079000d003e0d78009800a000c6a28005001600248d5884710da42c2005c00311ee002a006c2b9008d002e17087a51b060b946ec4007800a011c436801903490016002800700220444007800b0019003e42380048017001400188e3050e001c8a086451a66159402085c4800f) (ReplayFast.packedGroup 1 0x2000c00388f9164e000c00384af0012001405d800d000a069a004c003000e12bc004831f00150026005886d10e23134423945a800f))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  intro h44 h58 h61 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z3784,Z878,Z878⟩,⟨Z1522,Z4123,Z1522,Z1522⟩,(R u44 Z2239 44)⟩,⟨⟨(R u71 Z301 71),(R Z3184 u58 58),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z3929,Z1001,Z1001⟩,Z1623,Z2418⟩,⟨⟨Z510,Z3310,Z510,Z510⟩,⟨Z1184,Z3995,Z1184,Z1184⟩,Z1798,Z2648⟩,⟨⟨Z682,Z3521,Z682,Z682⟩,⟨Z1395,Z4059,Z1395,Z1395⟩,(R u71 Z1994 71),Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2898,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3828,Z907,Z907⟩,⟨Z1541,Z4139,Z1541,Z1541⟩,Z2329⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u123 Z3244 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3947,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),Z2463⟩,⟨⟨Z556,Z3335,Z556,Z556⟩,⟨Z1215,Z4011,Z1215,Z1215⟩,Z1848,Z2664⟩,⟨⟨(R u71 Z727 71),Z3577,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1417,Z4075,Z1417,Z1417⟩,Z2042,Z2792⟩⟩,⟨⟨⟨Z141,(R u123 (R u121 Z3028 121) 123),Z141,Z141⟩,⟨Z948,Z3877,Z948,Z948⟩,⟨Z1569,Z4155,Z1569,Z1569⟩,Z2365⟩,⟨⟨Z433,Z3271,Z433,Z433⟩,⟨(R u70 Z1095 70),Z3963,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,Z2541⟩,⟨⟨Z607,Z3386,Z607,Z607⟩,⟨Z1339,Z4027,Z1339,Z1339⟩,(R Z1901 u69 69),Z2687⟩,⟨⟨Z777,Z3619,Z777,Z777⟩,⟨(R (R Z1476 u89 89) u125 125),Z4091,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2161,Z2813⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3104 u108 108) u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,Z3911,Z984,Z984⟩,Z1589,Z2385⟩,⟨⟨Z471,Z3293,Z471,Z471⟩,⟨(R u71 Z1142 71),Z3979,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1758,Z2594⟩,⟨⟨(R u6 Z644 6),Z3470,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1378,Z4043,Z1378,Z1378⟩,(R u70 Z1947 70),Z2729⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3708,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1496,Z4107,Z1496,Z1496⟩,(R (R Z2218 u105 105) u108 108),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z886,Z3791,Z886,Z886⟩,⟨Z1528,Z4127,Z1528,Z1528⟩,(R u44 Z2243 44)⟩,⟨⟨(R u71 Z309 71),Z3204,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3934,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1627,Z2422⟩,⟨⟨Z521,Z3314,Z521,Z521⟩,⟨Z1193,Z3999,Z1193,Z1193⟩,Z1812,Z2652⟩,⟨⟨(R u7 Z694 7),Z3547,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1405,Z4063,Z1405,Z1405⟩,(R u71 Z2002 71),Z2778⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2902,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3858,Z921,Z921⟩,⟨Z1546,Z4143,Z1546,Z1546⟩,Z2346⟩,⟨⟨(R u1 Z370 1),(R u123 Z3254 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z3951,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2470⟩,⟨⟨Z565,Z3351,Z565,Z565⟩,⟨(R (R Z1293 u25 25) u58 58),Z4015,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1852,Z2674⟩,⟨⟨Z735,Z3591,Z735,Z735⟩,⟨Z1421,Z4079,Z1421,Z1421⟩,Z2049,Z2797⟩⟩,⟨⟨⟨Z187,(R u123 (R u121 Z3038 121) 123),Z187,Z187⟩,⟨Z952,Z3884,Z952,Z952⟩,⟨Z1573,Z4159,Z1573,Z1573⟩,Z2369⟩,⟨⟨Z448,Z3275,Z448,Z448⟩,⟨(R u70 Z1102 70),Z3967,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z613,Z3410,Z613,Z613⟩,⟨(R Z1347 u59 59),Z4031,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1918 6),Z2691⟩,⟨⟨Z786,Z3633,Z786,Z786⟩,⟨(R (R Z1480 u89 89) u125 125),Z4095,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2819⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u61 (R u57 Z3112 57) 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z988,Z3917,Z988,Z988⟩,Z1610,Z2394⟩,⟨⟨Z480,Z3298,Z480,Z480⟩,⟨(R u71 Z1150 71),Z3983,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1773,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3495,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1382,Z4047,Z1382,Z1382⟩,Z1952,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z852,Z3743,Z852,Z852⟩,⟨Z1508,Z4111,Z1508,Z1508⟩,(R u44 Z2227 44),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2888,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,Z3813,Z895,Z895⟩,⟨Z1532,Z4131,Z1532,Z1532⟩,Z2311⟩,⟨⟨(R u71 Z313 71),(R Z3208 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1034,Z3938,Z1034,Z1034⟩,Z1633,Z2430⟩,⟨⟨Z526,Z3318,Z526,Z526⟩,⟨Z1200,Z4003,Z1200,Z1200⟩,Z1831,Z2656⟩,⟨⟨(R u7 Z704 7),Z3564,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1409,Z4067,Z1409,Z1409⟩,Z2011,Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z3862,Z929,Z929⟩,⟨Z1560,Z4147,Z1560,Z1560⟩,Z2356⟩,⟨⟨(R u65 Z399 65),(R Z3261 u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3955,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1699,Z2477⟩,⟨⟨(R Z575 u108 108),Z3373,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1307,Z4019,Z1307,Z1307⟩,Z1883,Z2678⟩,⟨⟨Z751,Z3608,Z751,Z751⟩,⟨Z1425,Z4083,Z1425,Z1425⟩,Z2060,Z2803⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 Z3050 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z975,Z3900,Z975,Z975⟩,⟨Z1579,Z4163,Z1579,Z1579⟩,Z2376⟩,⟨⟨Z454,Z3279,Z454,Z454⟩,⟨(R u7 Z1116 7),Z3971,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,Z2580⟩,⟨⟨Z622,Z3427,Z622,Z622⟩,⟨Z1365,Z4035,Z1365,Z1365⟩,(R u6 Z1924 6),Z2695⟩,⟨⟨Z791,Z3642,Z791,Z791⟩,⟨Z1484,Z4099,Z1484,Z1484⟩,(R u44 Z2175 44),Z2832⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u61 (R u57 Z3122 57) 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z993,Z3921,Z993,Z993⟩,Z1615,Z2409⟩,⟨⟨Z493,Z3302,Z493,Z493⟩,⟨(R u71 Z1156 71),Z3987,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1778,Z2627⟩,⟨⟨(R u70 Z667 70),Z3505,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1386,Z4051,Z1386,Z1386⟩,(R u7 Z1968 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z863,Z3756,Z863,Z863⟩,⟨Z1512,Z4115,Z1512,Z1512⟩,(R u44 Z2231 44),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2892,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,Z3824,Z900,Z900⟩,⟨Z1537,Z4135,Z1537,Z1537⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u61 Z3227 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z3943,Z1041,Z1041⟩,Z1637,Z2435⟩,⟨⟨(R u44 Z540 44),Z3325,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1210,Z4007,Z1210,Z1210⟩,Z1838,Z2660⟩,⟨⟨(R u71 Z720 71),Z3570,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1413,Z4071,Z1413,Z1413⟩,Z2033,Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z3872,Z937,Z937⟩,⟨Z1564,Z4151,Z1564,Z1564⟩,Z2360⟩,⟨⟨Z424,Z3267,Z424,Z424⟩,⟨(R u70 Z1086 70),Z3959,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,(R Z2484 u108 108)⟩,⟨⟨(R Z579 u108 108),Z3380,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4023,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1890,Z2683⟩,⟨⟨Z769,Z3614,Z769,Z769⟩,⟨Z1456,Z4087,Z1456,Z1456⟩,(R u44 Z2128 44),Z2807⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u123 Z3083 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z979,Z3906,Z979,Z979⟩,⟨Z1584,Z4167,Z1584,Z1584⟩,Z2380⟩,⟨⟨Z463,Z3283,Z463,Z463⟩,⟨(R u7 Z1127 7),Z3975,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1745,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3445,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1369 u89 89),Z4039,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1940 70),Z2699⟩,⟨⟨(R u1 Z804 1),Z3689,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1488,Z4103,Z1488,Z1488⟩,(R u123 Z2213 123),Z2836⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3158,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z997,Z3925,Z997,Z997⟩,Z1619,Z2413⟩,⟨⟨Z503,Z3306,Z503,Z503⟩,⟨Z1172,Z3991,Z1172,Z1172⟩,Z1794,Z2639⟩,⟨⟨(R u70 Z674 70),Z3510,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1391,Z4055,Z1391,Z1391⟩,(R u7 Z1978 7),Z2758⟩,⟨⟨Z872,Z3776,Z872,Z872⟩,⟨Z1517,Z4119,Z1517,Z1517⟩,(R u44 Z2235 44),Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2869,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,Z3786,Z880,Z880⟩,⟨Z1523,Z4124,Z1523,Z1523⟩,(R u44 Z2240 44)⟩,⟨⟨(R u71 Z302 71),Z3198,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z3930,Z1002,Z1002⟩,Z1624,Z2419⟩,⟨⟨Z512,Z3311,Z512,Z512⟩,⟨Z1186,Z3996,Z1186,Z1186⟩,Z1799,Z2649⟩,⟨⟨Z686,Z3524,Z686,Z686⟩,⟨Z1402,Z4060,Z1402,Z1402⟩,(R u71 Z1997 71),Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2899,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z3829,Z913,Z913⟩,⟨Z1543,Z4140,Z1543,Z1543⟩,Z2332⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3245,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3948,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1661 u41 41) u49 49),Z2464⟩,⟨⟨Z558,Z3337,Z558,Z558⟩,⟨Z1269,Z4012,Z1269,Z1269⟩,(R Z1849 u108 108),Z2665⟩,⟨⟨(R u71 Z729 71),Z3578,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,Z4076,Z1418,Z1418⟩,Z2043,Z2793⟩⟩,⟨⟨⟨Z161,(R u123 (R u121 Z3029 121) 123),Z161,Z161⟩,⟨Z949,Z3880,Z949,Z949⟩,⟨Z1570,Z4156,Z1570,Z1570⟩,Z2366⟩,⟨⟨Z437,Z3272,Z437,Z437⟩,⟨(R u70 Z1097 70),Z3964,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,Z2560⟩,⟨⟨Z609,Z3388,Z609,Z609⟩,⟨(R (R Z1344 u25 25) u59 59),Z4028,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R Z1902 u69 69),Z2688⟩,⟨⟨Z778,Z3620,Z778,Z778⟩,⟨(R (R Z1477 u89 89) u125 125),Z4092,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2814⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u61 (R u57 Z3106 57) 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z985,Z3912,Z985,Z985⟩,Z1592,Z2388⟩,⟨⟨Z472,Z3294,Z472,Z472⟩,⟨(R u71 Z1144 71),Z3980,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,Z2604⟩,⟨⟨(R u6 Z647 6),Z3488,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1379,Z4044,Z1379,Z1379⟩,(R u70 Z1949 70),Z2730⟩,⟨⟨Z845,Z3716,Z845,Z845⟩,⟨Z1497,Z4108,Z1497,Z1497⟩,(R u44 Z2224 44),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z889,Z3792,Z889,Z889⟩,⟨Z1529,Z4128,Z1529,Z1529⟩,Z2276⟩,⟨⟨(R u71 Z310 71),(R (R Z3205 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z3935,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1628,Z2424⟩,⟨⟨Z522,Z3315,Z522,Z522⟩,⟨Z1194,Z4000,Z1194,Z1194⟩,Z1826,Z2653⟩,⟨⟨(R u7 Z695 7),Z3550,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1406,Z4064,Z1406,Z1406⟩,(R u71 Z2003 71),Z2780⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2903,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z3859,Z925,Z925⟩,⟨Z1547,Z4144,Z1547,Z1547⟩,Z2348⟩,⟨⟨(R u1 Z373 1),(R u123 Z3255 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z3952,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),Z2471⟩,⟨⟨Z567,Z3352,Z567,Z567⟩,⟨(R (R Z1294 u25 25) u58 58),Z4016,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1879,Z2675⟩,⟨⟨Z739,Z3598,Z739,Z739⟩,⟨Z1422,Z4080,Z1422,Z1422⟩,Z2051,Z2800⟩⟩,⟨⟨⟨Z188,(R u123 (R u121 Z3039 121) 123),Z188,Z188⟩,⟨Z956,Z3896,Z956,Z956⟩,⟨Z1575,Z4160,Z1575,Z1575⟩,Z2371⟩,⟨⟨Z450,Z3276,Z450,Z450⟩,⟨(R u70 Z1103 70),Z3968,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z616,Z3413,Z616,Z616⟩,⟨(R (R Z1348 u25 25) u59 59),Z4032,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1920 6),Z2692⟩,⟨⟨Z787,Z3635,Z787,Z787⟩,⟨Z1481,Z4096,Z1481,Z1481⟩,(R (R Z2168 u105 105) u122 122),Z2823⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u61 (R u57 Z3116 57) 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z3918,Z990,Z990⟩,Z1612,Z2399⟩,⟨⟨Z484,Z3299,Z484,Z484⟩,⟨(R u71 Z1152 71),Z3984,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1774,(R Z2619 u59 59)⟩,⟨⟨Z656,Z3498,Z656,Z656⟩,⟨Z1383,Z4048,Z1383,Z1383⟩,Z1958,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z854,Z3746,Z854,Z854⟩,⟨Z1509,Z4112,Z1509,Z1509⟩,(R u44 Z2228 44),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2889,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z3816,Z896,Z896⟩,⟨Z1533,Z4132,Z1533,Z1533⟩,Z2317⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z3940,Z1035,Z1035⟩,Z1634,Z2432⟩,⟨⟨Z527,Z3319,Z527,Z527⟩,⟨Z1202,Z4004,Z1202,Z1202⟩,Z1832,Z2657⟩,⟨⟨(R u7 Z706 7),Z3566,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1410,Z4068,Z1410,Z1410⟩,Z2019,Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z3864,Z931,Z931⟩,⟨Z1561,Z4148,Z1561,Z1561⟩,Z2357⟩,⟨⟨(R u65 Z405 65),Z3264,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3956,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,Z2481⟩,⟨⟨(R Z576 u108 108),Z3375,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1312,Z4020,Z1312,Z1312⟩,Z1884,Z2679⟩,⟨⟨Z755,Z3610,Z755,Z755⟩,⟨Z1426,Z4084,Z1426,Z1426⟩,Z2061,Z2804⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3052,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z976,Z3901,Z976,Z976⟩,⟨Z1581,Z4164,Z1581,Z1581⟩,Z2377⟩,⟨⟨Z457,Z3280,Z457,Z457⟩,⟨(R u7 Z1118 7),Z3972,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,Z2583⟩,⟨⟨Z625,Z3437,Z625,Z625⟩,⟨(R u123 Z1366 123),Z4036,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u6 Z1925 6),Z2696⟩,⟨⟨Z792,Z3645,Z792,Z792⟩,⟨Z1485,Z4100,Z1485,Z1485⟩,(R u44 Z2179 44),Z2833⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u61 (R u57 Z3123 57) 61),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z994,Z3922,Z994,Z994⟩,Z1616,Z2410⟩,⟨⟨Z495,Z3303,Z495,Z495⟩,⟨Z1158,Z3988,Z1158,Z1158⟩,Z1780,(R u123 Z2629 123)⟩,⟨⟨(R u70 Z668 70),Z3506,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1387,Z4052,Z1387,Z1387⟩,(R u7 Z1973 7),Z2753⟩,⟨⟨Z866,Z3757,Z866,Z866⟩,⟨Z1513,Z4116,Z1513,Z1513⟩,(R u44 Z2232 44),Z2855⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2893,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3825,Z902,Z902⟩,⟨Z1538,Z4136,Z1538,Z1538⟩,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3236 u59 59),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1043,Z3944,Z1043,Z1043⟩,Z1638,(R u44 Z2440 44)⟩,⟨⟨Z548,Z3328,Z548,Z548⟩,⟨Z1212,Z4008,Z1212,Z1212⟩,Z1841,Z2661⟩,⟨⟨(R u71 Z721 71),Z3572,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1414,Z4072,Z1414,Z1414⟩,Z2038,Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z939,Z3874,Z939,Z939⟩,⟨Z1565,Z4152,Z1565,Z1565⟩,Z2361⟩,⟨⟨Z427,Z3268,Z427,Z427⟩,⟨(R u70 Z1089 70),Z3960,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,Z2485⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,⟨(R (R Z1320 u89 89) u122 122),Z4024,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1892,Z2684⟩,⟨⟨Z771,Z3615,Z771,Z771⟩,⟨Z1457,Z4088,Z1457,Z1457⟩,(R u44 Z2132 44),Z2808⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 Z3085 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3907,Z981,Z981⟩,Z1585,Z2381⟩,⟨⟨Z466,Z3284,Z466,Z466⟩,⟨(R u7 Z1129 7),Z3976,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,(R Z2590 u113 113)⟩,⟨⟨(R Z631 u69 69),Z3446,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1375,Z4040,Z1375,Z1375⟩,(R u70 Z1941 70),Z2700⟩,⟨⟨(R u65 Z821 65),Z3690,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1492,Z4104,Z1492,Z1492⟩,Z2214,Z2837⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u61 Z3166 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3926,Z998,Z998⟩,Z1620,Z2414⟩,⟨⟨Z504,Z3307,Z504,Z504⟩,⟨Z1174,Z3992,Z1174,Z1174⟩,Z1795,(R u123 Z2640 123)⟩,⟨⟨(R u70 Z676 70),Z3512,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1392,Z4056,Z1392,Z1392⟩,(R u71 Z1988 71),Z2764⟩,⟨⟨Z873,Z3778,Z873,Z873⟩,⟨Z1518,Z4120,Z1518,Z1518⟩,(R u44 Z2236 44),Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z3787,Z882,Z882⟩,⟨Z1525,Z4125,Z1525,Z1525⟩,(R u44 Z2241 44)⟩,⟨⟨(R u71 Z303 71),Z3199,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z3932,Z1003,Z1003⟩,Z1625,Z2420⟩,⟨⟨Z513,Z3312,Z513,Z513⟩,⟨Z1190,Z3997,Z1190,Z1190⟩,Z1800,Z2650⟩,⟨⟨(R u7 Z688 7),Z3545,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1403,Z4061,Z1403,Z1403⟩,(R u71 Z1999 71),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2900,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z3830,Z916,Z916⟩,⟨Z1544,Z4141,Z1544,Z1544⟩,Z2335⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3246,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3949,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2465⟩,⟨⟨Z561,Z3339,Z561,Z561⟩,⟨(R (R Z1291 u25 25) u58 58),Z4013,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1850 u108 108),Z2666⟩,⟨⟨(R u71 Z730 71),Z3579,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1419,Z4077,Z1419,Z1419⟩,Z2045,Z2794⟩⟩,⟨⟨⟨Z163,(R u123 (R u121 Z3036 121) 123),Z163,Z163⟩,⟨Z950,Z3881,Z950,Z950⟩,⟨Z1571,Z4157,Z1571,Z1571⟩,Z2367⟩,⟨⟨Z440,Z3273,Z440,Z440⟩,⟨(R u70 Z1099 70),Z3965,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z610,Z3390,Z610,Z610⟩,⟨(R (R Z1345 u25 25) u59 59),Z4029,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R Z1904 u69 69),Z2689⟩,⟨⟨Z781,Z3623,Z781,Z781⟩,⟨(R Z1478 u125 125),Z4093,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2165 u105 105) u108 108),Z2815⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u61 (R u57 Z3110 57) 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3914,Z986,Z986⟩,Z1608,Z2390⟩,⟨⟨Z474,Z3296,Z474,Z474⟩,⟨(R u71 Z1146 71),Z3981,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3489,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1380,Z4045,Z1380,Z1380⟩,(R u70 Z1950 70),Z2736⟩,⟨⟨Z847,Z3721,Z847,Z847⟩,⟨Z1500,Z4109,Z1500,Z1500⟩,(R u44 Z2225 44),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3803,Z892,Z892⟩,⟨Z1530,Z4129,Z1530,Z1530⟩,Z2304⟩,⟨⟨(R u71 Z311 71),(R (R Z3206 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1031,Z3936,Z1031,Z1031⟩,Z1629,Z2425⟩,⟨⟨Z524,Z3316,Z524,Z524⟩,⟨Z1196,Z4001,Z1196,Z1196⟩,Z1828,Z2654⟩,⟨⟨(R u7 Z701 7),Z3551,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1407,Z4065,Z1407,Z1407⟩,(R u71 Z2004 71),Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2904,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z3860,Z926,Z926⟩,⟨Z1552,Z4145,Z1552,Z1552⟩,Z2351⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u123 Z3256 123),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1069 6),Z3953,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,Z2475⟩,⟨⟨Z570,Z3353,Z570,Z570⟩,⟨(R Z1295 u58 58),Z4017,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,Z2676⟩,⟨⟨Z745,Z3602,Z745,Z745⟩,⟨Z1423,Z4081,Z1423,Z1423⟩,Z2054,Z2801⟩⟩,⟨⟨⟨Z189,(R u123 (R u121 Z3040 121) 123),Z189,Z189⟩,⟨Z958,Z3897,Z958,Z958⟩,⟨Z1576,Z4161,Z1576,Z1576⟩,Z2372⟩,⟨⟨Z451,Z3277,Z451,Z451⟩,⟨Z1105,Z3969,Z1105,Z1105⟩,Z1733,(R Z2567 u58 58)⟩,⟨⟨Z618,Z3424,Z618,Z618⟩,⟨Z1354,Z4033,Z1354,Z1354⟩,(R u6 Z1921 6),Z2693⟩,⟨⟨Z789,Z3639,Z789,Z789⟩,⟨Z1482,Z4097,Z1482,Z1482⟩,(R (R Z2169 u108 108) u122 122),Z2824⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u61 (R u57 Z3117 57) 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z991,Z3919,Z991,Z991⟩,Z1613,Z2401⟩,⟨⟨Z486,Z3300,Z486,Z486⟩,⟨(R u71 Z1153 71),Z3985,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1775,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3500,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1384,Z4049,Z1384,Z1384⟩,(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨Z856,Z3749,Z856,Z856⟩,⟨Z1510,Z4113,Z1510,Z1510⟩,(R u44 Z2229 44),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2890,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z3817,Z897,Z897⟩,⟨Z1534,Z4133,Z1534,Z1534⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z315,(R Z3210 u122 122),Z315,Z315⟩,⟨Z1037,Z3941,Z1037,Z1037⟩,Z1635,Z2433⟩,⟨⟨Z528,Z3320,Z528,Z528⟩,⟨Z1204,Z4005,Z1204,Z1204⟩,Z1835,Z2658⟩,⟨⟨(R u71 Z714 71),Z3568,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1411,Z4069,Z1411,Z1411⟩,Z2025,Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z933,Z3866,Z933,Z933⟩,⟨Z1562,Z4149,Z1562,Z1562⟩,Z2358⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3265,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1076 6),Z3957,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,(R Z2482 u108 108)⟩,⟨⟨(R Z577 u108 108),Z3376,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4021,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1886,Z2680⟩,⟨⟨Z758,Z3612,Z758,Z758⟩,⟨Z1428,Z4085,Z1428,Z1428⟩,Z2063,Z2805⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u44 Z3069 44),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z977,Z3902,Z977,Z977⟩,⟨Z1582,Z4165,Z1582,Z1582⟩,Z2378⟩,⟨⟨Z459,Z3281,Z459,Z459⟩,⟨(R u7 Z1120 7),Z3973,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,Z2586⟩,⟨⟨(R Z627 u69 69),Z3441,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u123 Z1367 123),Z4037,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u70 Z1935 70),Z2697⟩,⟨⟨(R u1 Z795 1),Z3649,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1486,Z4101,Z1486,Z1486⟩,Z2188,Z2834⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u61 (R u57 Z3124 57) 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z3923,Z995,Z995⟩,Z1617,Z2411⟩,⟨⟨Z496,Z3304,Z496,Z496⟩,⟨Z1163,Z3989,Z1163,Z1163⟩,Z1783,Z2630⟩,⟨⟨(R u70 Z670 70),Z3508,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1388,Z4053,Z1388,Z1388⟩,(R u7 Z1976 7),Z2754⟩,⟨⟨Z868,Z3763,Z868,Z868⟩,⟨Z1514,Z4117,Z1514,Z1514⟩,(R u44 Z2233 44),Z2856⟩⟩⟩,⟨⟨⟨⟨Z35,Z2896,Z35,Z35⟩,⟨Z903,Z3826,Z903,Z903⟩,⟨Z1539,Z4137,Z1539,Z1539⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u123 Z3242 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1045,Z3945,Z1045,Z1045⟩,Z1639,Z2444⟩,⟨⟨Z554,Z3331,Z554,Z554⟩,⟨Z1213,Z4009,Z1213,Z1213⟩,(R Z1846 u108 108),Z2662⟩,⟨⟨(R u71 Z723 71),Z3574,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1415,Z4073,Z1415,Z1415⟩,Z2039,Z2790⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 (R u121 Z3026 121) 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z3875,Z945,Z945⟩,⟨Z1566,Z4153,Z1566,Z1566⟩,Z2362⟩,⟨⟨Z428,Z3269,Z428,Z428⟩,⟨(R u70 Z1091 70),Z3961,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,(R Z2486 u108 108)⟩,⟨⟨Z587,Z3384,Z587,Z587⟩,⟨(R Z1321 u122 122),Z4025,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1895,Z2685⟩,⟨⟨Z772,Z3616,Z772,Z772⟩,⟨Z1462,Z4089,Z1462,Z1462⟩,Z2135,Z2811⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3087 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z3908,Z982,Z982⟩,Z1586,Z2382⟩,⟨⟨Z468,Z3291,Z468,Z468⟩,⟨(R u7 Z1130 7),Z3977,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z633,Z3454,Z633,Z633⟩,⟨Z1376,Z4041,Z1376,Z1376⟩,(R u70 Z1944 70),(R u61 Z2702 61)⟩,⟨⟨(R u65 Z824 65),Z3691,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1493,Z4105,Z1493,Z1493⟩,(R u123 Z2215 123),Z2838⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u61 Z3168 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3927,Z999,Z999⟩,Z1621,Z2415⟩,⟨⟨Z506,Z3308,Z506,Z506⟩,⟨Z1178,Z3993,Z1178,Z1178⟩,Z1796,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z677 70),Z3515,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1393,Z4057,Z1393,Z1393⟩,(R u71 Z1991 71),Z2765⟩,⟨⟨Z875,Z3780,Z875,Z875⟩,⟨Z1519,Z4121,Z1519,Z1519⟩,(R u44 Z2237 44),Z2861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z3789,Z884,Z884⟩,⟨Z1526,Z4126,Z1526,Z1526⟩,(R u44 Z2242 44)⟩,⟨⟨(R u71 Z308 71),Z3200,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z3933,Z1004,Z1004⟩,Z1626,Z2421⟩,⟨⟨Z516,Z3313,Z516,Z516⟩,⟨Z1191,Z3998,Z1191,Z1191⟩,(R u44 Z1810 44),Z2651⟩,⟨⟨(R u7 Z691 7),Z3546,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1404,Z4062,Z1404,Z1404⟩,(R u71 Z2000 71),Z2777⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2901,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3854,Z919,Z919⟩,⟨Z1545,Z4142,Z1545,Z1545⟩,Z2341⟩,⟨⟨Z368,Z3247,Z368,Z368⟩,⟨Z1057,Z3950,Z1057,Z1057⟩,(R u65 Z1673 65),Z2469⟩,⟨⟨Z564,Z3341,Z564,Z564⟩,⟨(R (R Z1292 u25 25) u58 58),Z4014,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1851 u108 108),Z2667⟩,⟨⟨(R u71 Z732 71),Z3589,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1420,Z4078,Z1420,Z1420⟩,Z2048,Z2796⟩⟩,⟨⟨⟨Z164,(R u123 (R u121 Z3037 121) 123),Z164,Z164⟩,⟨Z951,Z3883,Z951,Z951⟩,⟨Z1572,Z4158,Z1572,Z1572⟩,Z2368⟩,⟨⟨Z443,Z3274,Z443,Z443⟩,⟨(R u70 Z1100 70),Z3966,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z612,Z3403,Z612,Z612⟩,⟨(R (R Z1346 u25 25) u59 59),Z4030,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1905,Z2690⟩,⟨⟨Z784,Z3627,Z784,Z784⟩,⟨(R (R Z1479 u89 89) u125 125),Z4094,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2817⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u61 (R u57 Z3111 57) 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z987,Z3916,Z987,Z987⟩,Z1609,Z2392⟩,⟨⟨Z477,Z3297,Z477,Z477⟩,⟨(R u71 Z1148 71),Z3982,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1768,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3491,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1381,Z4046,Z1381,Z1381⟩,(R u70 Z1951 70),Z2742⟩,⟨⟨Z849,Z3722,Z849,Z849⟩,⟨Z1505,Z4110,Z1505,Z1505⟩,(R u44 Z2226 44),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2887,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z3810,Z894,Z894⟩,⟨Z1531,Z4130,Z1531,Z1531⟩,Z2306⟩,⟨⟨(R u71 Z312 71),(R (R Z3207 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z3937,Z1032,Z1032⟩,Z1631,Z2427⟩,⟨⟨Z525,Z3317,Z525,Z525⟩,⟨Z1198,Z4002,Z1198,Z1198⟩,Z1829,Z2655⟩,⟨⟨(R u7 Z703 7),Z3563,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1408,Z4066,Z1408,Z1408⟩,Z2005,Z2782⟩⟩,⟨⟨⟨Z88,Z2905,Z88,Z88⟩,⟨Z928,Z3861,Z928,Z928⟩,⟨Z1558,Z4146,Z1558,Z1558⟩,Z2353⟩,⟨⟨(R u65 Z396 65),Z3257,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3954,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1696,Z2476⟩,⟨⟨Z574,Z3372,Z574,Z574⟩,⟨Z1306,Z4018,Z1306,Z1306⟩,Z1881,Z2677⟩,⟨⟨Z749,Z3603,Z749,Z749⟩,⟨Z1424,Z4082,Z1424,Z1424⟩,Z2059,Z2802⟩⟩,⟨⟨⟨Z190,(R u123 (R u121 Z3041 121) 123),Z190,Z190⟩,⟨Z973,Z3898,Z973,Z973⟩,⟨Z1578,Z4162,Z1578,Z1578⟩,Z2374⟩,⟨⟨Z453,Z3278,Z453,Z453⟩,⟨Z1110,Z3970,Z1110,Z1110⟩,Z1736,Z2579⟩,⟨⟨Z619,Z3425,Z619,Z619⟩,⟨(R u123 Z1357 123),Z4034,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u6 Z1923 6),Z2694⟩,⟨⟨Z790,Z3641,Z790,Z790⟩,⟨Z1483,Z4098,Z1483,Z1483⟩,Z2170,Z2830⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u61 (R u57 Z3118 57) 61),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3920,Z992,Z992⟩,Z1614,Z2404⟩,⟨⟨Z490,Z3301,Z490,Z490⟩,⟨(R u71 Z1155 71),Z3986,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1777,(R u123 Z2625 123)⟩,⟨⟨(R u70 Z664 70),Z3501,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1385,Z4050,Z1385,Z1385⟩,(R u7 Z1967 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z860,Z3750,Z860,Z860⟩,⟨Z1511,Z4114,Z1511,Z1511⟩,(R u44 Z2230 44),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2891,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3823,Z898,Z898⟩,⟨Z1535,Z4134,Z1535,Z1535⟩,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3211,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1039,Z3942,Z1039,Z1039⟩,Z1636,Z2434⟩,⟨⟨(R u44 Z534 44),Z3321,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1207,Z4006,Z1207,Z1207⟩,Z1837,Z2659⟩,⟨⟨(R u71 Z717 71),Z3569,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1412,Z4070,Z1412,Z1412⟩,Z2028,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z3868,Z935,Z935⟩,⟨Z1563,Z4150,Z1563,Z1563⟩,Z2359⟩,⟨⟨Z421,Z3266,Z421,Z421⟩,⟨(R u6 Z1077 6),Z3958,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,(R Z2483 u108 108)⟩,⟨⟨(R Z578 u108 108),Z3378,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4022,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1889,Z2681⟩,⟨⟨Z761,Z3613,Z761,Z761⟩,⟨(R Z1449 u25 25),Z4086,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2117,Z2806⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3074 u58 58) u59 59),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z978,Z3904,Z978,Z978⟩,⟨Z1583,Z4166,Z1583,Z1583⟩,Z2379⟩,⟨⟨Z460,Z3282,Z460,Z460⟩,⟨(R u7 Z1122 7),Z3974,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3443,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u123 Z1368 123),Z4038,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u70 Z1938 70),Z2698⟩,⟨⟨(R u1 Z798 1),Z3651,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1487,Z4102,Z1487,Z1487⟩,(R (R Z2196 u41 41) u59 59),Z2835⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u61 Z3129 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z996,Z3924,Z996,Z996⟩,Z1618,Z2412⟩,⟨⟨Z501,Z3305,Z501,Z501⟩,⟨Z1168,Z3990,Z1168,Z1168⟩,Z1789,(R u123 Z2638 123)⟩,⟨⟨(R u70 Z673 70),Z3509,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1390,Z4054,Z1390,Z1390⟩,(R u7 Z1977 7),Z2755⟩,⟨⟨Z870,Z3775,Z870,Z870⟩,⟨Z1516,Z4118,Z1516,Z1516⟩,(R u44 Z2234 44),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2897,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3827,Z905,Z905⟩,⟨Z1540,Z4138,Z1540,Z1540⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u123 Z3243 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3946,Z1048,Z1048⟩,Z1640,Z2450⟩,⟨⟨Z555,Z3333,Z555,Z555⟩,⟨Z1214,Z4010,Z1214,Z1214⟩,(R Z1847 u108 108),Z2663⟩,⟨⟨(R u71 Z726 71),Z3575,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1416,Z4074,Z1416,Z1416⟩,Z2040,Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u123 (R u121 Z3027 121) 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z3876,Z947,Z947⟩,⟨Z1567,Z4154,Z1567,Z1567⟩,Z2363⟩,⟨⟨Z431,Z3270,Z431,Z431⟩,⟨(R u70 Z1093 70),Z3962,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,(R Z2487 u108 108)⟩,⟨⟨(R Z602 u5 5),Z3385,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1322,Z4026,Z1322,Z1322⟩,(R Z1900 u69 69),Z2686⟩,⟨⟨Z775,Z3617,Z775,Z775⟩,⟨Z1468,Z4090,Z1468,Z1468⟩,(R (R Z2142 u41 41) u58 58),Z2812⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3096,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z983,Z3910,Z983,Z983⟩,Z1587,Z2383⟩,⟨⟨Z469,Z3292,Z469,Z469⟩,⟨(R u71 Z1139 71),Z3978,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1377,Z4042,Z1377,Z1377⟩,(R u70 Z1946 70),(R Z2723 u49 49)⟩,⟨⟨(R u65 Z830 65),Z3696,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1494,Z4106,Z1494,Z1494⟩,(R u123 Z2216 123),Z2839⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3172,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z3928,Z1000,Z1000⟩,Z1622,Z2416⟩,⟨⟨Z507,Z3309,Z507,Z507⟩,⟨Z1181,Z3994,Z1181,Z1181⟩,Z1797,Z2647⟩,⟨⟨(R u70 Z679 70),Z3517,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1394,Z4058,Z1394,Z1394⟩,(R u71 Z1993 71),Z2766⟩,⟨⟨Z876,Z3783,Z876,Z876⟩,⟨Z1520,Z4122,Z1520,Z1520⟩,(R u44 Z2238 44),Z2863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
