import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 12215001142) (lf 548869) (lf 548869)) (lf 12819226791) (lf 1695823) (lf 141303419363561)) (node (node (lf 83417800140907063963435012) (lf 12080382004) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524279136297) (lf 66526426882073) (lf 3195139)) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (lf 139100905971885) (lf 1612349146718330950) (lf 3506487)) (node (lf 11745435815) (lf 55531042086981) (lf 1071985919098699946) (lf 3342703))) (node (node (node (lf 92369178460297) (lf 15436226662) (lf 92369178460297) (lf 92369178460297)) (lf 106114751766697) (lf 62128917192777) (lf 1693419987324829752)) (node (node (lf 84023517546408279781031942) (lf 15704965174) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288719529) (lf 136903762043033) (lf 3244301)) (node (node (lf 53330676293663) (lf 131956697071716) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372703) (lf 57731273498665) (lf 3342661)) (node (lf 101716705222821) (lf 56630687948871) (lf 132507057823949) (lf 3219847))) (node (node (node (lf 1679533) (lf 109961363914776) (lf 1679533) (lf 1679533)) (lf 11363464596172608667668) (lf 119311307530437) (lf 140754468831452)) (node (node (lf 88520954929301) (lf 2080954) (lf 88520954929301) (lf 88520954929301)) (lf 7084382990303170461848) (lf 794711) (lf 3424537)) (node (node (lf 1859749) (lf 16913465464) (lf 1859749) (lf 1859749)) (lf 35738356260913) (lf 66527500509225) (lf 3424597)) (node (lf 1053944579064430763) (lf 99135754527527676485877768) (lf 140203907735787) (lf 15301640197))) (node (node (node (lf 401425) (lf 116559507521576) (lf 401425) (lf 401425)) (lf 11437260579666835849238) (lf 119311441649815) (lf 141304359002361)) (node (node (lf 12483543195) (lf 126457259802696) (lf 12483543195) (lf 12483543195)) (lf 35738221977645) (lf 1603340847951945764) (lf 3506473)) (node (lf 12148088997) (lf 7121298999747529801888) (lf 128108474212521) (lf 3391845)) (node (lf 15906218149) (lf 1679437) (lf 9372026984762365821102) (lf 14362001415)))) (node (node (node (node (lf 303109) (lf 12886089792) (lf 303109) (lf 303109)) (lf 62125695688745) (lf 647239) (lf 8892402629997261095088)) (node (node (lf 117110136348821) (lf 131953475846196) (lf 117110136348821) (lf 117110136348821)) (lf 66524816023605) (lf 66526426865737) (lf 3350935)) (node (node (lf 4228112407) (lf 136353804124246) (lf 4228112407) (lf 4228112407)) (lf 9298023808194401697948) (lf 131407277777095) (lf 3309885)) (node (lf 127005875314855) (lf 125908377215173) (lf 1639371844329504812) (lf 3457393))) (node (node (node (lf 368657) (lf 16107315312) (lf 368657) (lf 368657)) (lf 7084346957107568115856) (lf 941365585509941392) (lf 141303956054201)) (node (node (lf 118209782210711) (lf 17047142454) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 136903761928345) (lf 3162383)) (node (node (lf 53330676293657) (lf 15705358438) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309487) (lf 66527500755017) (lf 3342663)) (node (lf 8560118005452542083208) (lf 127007486189767) (lf 139104127590605) (lf 139269))) (node (node (node (lf 647185) (lf 125354526933016) (lf 647185) (lf 647185)) (lf 103915996995749) (lf 121510599237781) (lf 139104060407996)) (node (node (lf 88520954929289) (lf 12885688384) (lf 88520954929289) (lf 88520954929289)) (lf 9150449853405299277976) (lf 6510223393) (lf 3440925)) (node (lf 1466539) (lf 70922862469153) (lf 128108608659625) (lf 3359063)) (node (lf 7315267629) (lf 128106595147973) (lf 132507192058063) (lf 16643981317))) (node (node (node (lf 1450129) (lf 126455112319016) (lf 1450129) (lf 1450129)) (lf 855785096552530070) (lf 972895731106496662) (lf 141304358969537)) (node (node (lf 1279055281669775380) (lf 16913072200) (lf 1279055281669775380) (lf 1279055281669775380)) (lf 106115557187765) (lf 130307497681093) (lf 3309873)) (node (lf 15369412773) (lf 9445602264933327044768) (lf 136904835670185) (lf 3539301)) (node (lf 3288719399) (lf 1495254455284244548) (lf 62129856946257) (lf 1916935)))) (node (node (node (node (lf 319495) (lf 14228267092) (lf 319495) (lf 319495)) (lf 62126769446957) (lf 14027448519) (lf 1859795)) (node (node (lf 116560313417877) (lf 12483739702) (lf 116560313417877) (lf 116560313417877)) (lf 35737953443865) (lf 53332287234073) (lf 3514795)) (node (node (lf 10805829783) (lf 15435874400) (lf 10805829783) (lf 10805829783)) (lf 35738356211759) (lf 1071984270166999206) (lf 3375425)) (node (lf 1384489) (lf 125358554316997) (lf 132507057873101) (lf 3375481))) (node (node (node (lf 368669) (lf 2064529) (lf 368669) (lf 368669)) (lf 12550840499) (lf 1744981) (lf 140754200232120)) (node (node (lf 1253401) (lf 14362820694) (lf 1253401) (lf 1253401)) (lf 136902151184565) (lf 1117012018962432152) (lf 3293455)) (node (node (lf 106113677893785) (lf 17047535718) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866527) (lf 62129454227529) (lf 3457353)) (node (lf 129204361732267) (lf 126457663258823) (lf 9298226494919463764140) (lf 12080021509))) (node (node (node (lf 1695889) (lf 136349643374616) (lf 1695889) (lf 1695889)) (lf 828761849185206420) (lf 990910679573217428) (lf 17181958334)) (node (node (lf 7969714099905612644488) (lf 131954281152576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399583387) (lf 15772459235) (lf 3178789)) (node (lf 29140078370853) (lf 96718788228421268019740704) (lf 136904835915977) (lf 3318163)) (node (lf 11879686315) (lf 8560262142083443769540) (lf 140203773485287) (lf 10200743943))) (node (node (node (lf 29138736029715) (lf 16912810024) (lf 29138736029715) (lf 29138736029715)) (lf 35737953558581) (lf 53332287348821) (lf 141304224686273)) (node (node (lf 14832345243) (lf 125358553464916) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 130307497435301) (lf 3424565)) (node (lf 125906229502117) (lf 46734143692867) (lf 9150666052579047833768) (lf 3457383)) (node (lf 7449468967) (lf 15906480331) (lf 111225898279995991999184976) (lf 2080775)))) (node (node (node (node (lf 79790579942186610048679940) (lf 1187936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 97318524526761) (lf 16040714439) (lf 2039929)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719541) (lf 136903762043093) (lf 3211529)) (node (node (lf 12819095703) (lf 2064480) (lf 12819095703) (lf 12819095703)) (lf 106115691405487) (lf 1908841) (lf 3522881)) (node (lf 89464347826474012186542088) (lf 56630151028807) (lf 130307900350637) (lf 3473785))) (node (node (node (lf 1417361) (lf 98966247473176) (lf 1417361) (lf 1417361)) (lf 1532083) (lf 186922882998292) (lf 141304224653533)) (node (node (lf 84628054252200188107210772) (lf 1917114) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288604825) (lf 138553297895628) (lf 3211543)) (node (node (lf 864779649611399312) (lf 2081002) (lf 864779649611399312) (lf 864779649611399312)) (lf 9371810785588751483038) (lf 57731139051561) (lf 3178833)) (node (lf 12550791339) (lf 40136939708425) (lf 62129856897071) (lf 13422362629))) (node (node (node (lf 113261375897744) (lf 100066832859176) (lf 113261375897744) (lf 113261375897744)) (lf 34638307581975) (lf 1761367) (lf 70926621089889)) (node (node (lf 7969822190145161560200) (lf 116561655005256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 1925347) (lf 3375401)) (node (lf 10773132750418941878276) (lf 141300197744825) (lf 132506789388489) (lf 3490145)) (node (lf 11879686309) (lf 8560262142083443769480) (lf 140203773485231) (lf 1523719))) (node (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558569) (lf 66526963769431) (lf 1157564758855909568)) (node (node (lf 12684861589) (lf 136353669906516) (lf 12684861589) (lf 12684861589)) (lf 106115557138589) (lf 1062975421309026468) (lf 3359031)) (node (lf 56628003282983) (lf 55531042021443) (lf 1071986469458690250) (lf 3309933)) (node (lf 12819243183) (lf 14832738501) (lf 111225898279994892218925104) (lf 11275477032))))) (node (node (node (node (node (lf 1161964988953313284) (lf 1523729) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 16040452263) (lf 5436465223) (lf 141303419347177)) (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136281) (lf 53332287332425) (lf 3219847)) (node (node (lf 2214846487) (lf 126458199326806) (lf 2214846487) (lf 2214846487)) (lf 139100905971869) (lf 1612349146718330918) (lf 3522871)) (node (lf 12282306727) (lf 97926090784102505085681668) (lf 1941613) (lf 3375473))) (node (node (node (lf 109961364504713) (lf 1916945) (lf 109961364504713) (lf 109961364504713)) (lf 132503030833321) (lf 101553310987325458780586000) (lf 13872528070709319761976)) (node (node (lf 100615985504407) (lf 131953610063926) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719513) (lf 136903762026697) (lf 3260685)) (node (node (lf 35736342732825) (lf 136354743648356) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117047) (lf 66528037642343) (lf 3162439)) (node (lf 128105521160357) (lf 98530627489893313900199942) (lf 132507057823917) (lf 3416479))) (node (node (node (lf 112161730035856) (lf 116558433779736) (lf 112161730035856) (lf 112161730035856)) (lf 1387141674337476644) (lf 119311307530389) (lf 140754468831420)) (node (node (lf 84122774184073) (lf 109964048269376) (lf 84122774184073) (lf 84122774184073)) (lf 9150449853405433594024) (lf 794703) (lf 3473689)) (node (node (lf 1400999) (lf 17047683192) (lf 1400999) (lf 1400999)) (lf 35738356260897) (lf 132506789404901) (lf 3473749)) (node (lf 1417261) (lf 99135754527527676485861384) (lf 132507192090831) (lf 15435874309))) (node (node (node (lf 663569) (lf 117659019165736) (lf 663569) (lf 663569)) (lf 105015777091735) (lf 118211661586583) (lf 141304359002353)) (node (node (lf 1286173) (lf 15705112648) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 13134568226422339960868) (lf 3522857)) (node (lf 15369314469) (lf 9445602264933595545776) (lf 136905372803273) (lf 3424613)) (node (lf 15906349229) (lf 5436448837) (lf 9372026984762097385646) (lf 786439)))) (node (node (node (node (lf 565253) (lf 13422362641) (lf 565253) (lf 565253)) (lf 62126769446959) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 98966516727957) (lf 136351522422836) (lf 98966516727957) (lf 98966516727957)) (lf 31339638497305) (lf 48933972287513) (lf 3416479)) (node (node (lf 253975) (lf 16913186902) (lf 253975) (lf 253975)) (lf 9298023808194401632412) (lf 128108608413863) (lf 3309887)) (node (lf 15503581351) (lf 125908377247941) (lf 1639370194458083372) (lf 3482023))) (node (node (node (lf 630801) (lf 16643981329) (lf 630801) (lf 630801)) (lf 8855234388183685070992) (lf 1080978823360118928) (lf 136904835801273)) (node (node (lf 100066162573463) (lf 12886425664) (lf 100066162573463) (lf 100066162573463)) (lf 136901614297241) (lf 1117012018962530504) (lf 3211535)) (node (node (lf 87045020344130017658339344) (lf 131956831289446) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911309471) (lf 66527500754985) (lf 3375433)) (node (lf 8560118009301034123400) (lf 127008023060679) (lf 139104127590573) (lf 1187845))) (node (node (node (lf 9961593105864873607174) (lf 126454038577176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996881045) (lf 119311307415701) (lf 141304358887615)) (node (node (lf 119307817394327) (lf 125357211287616) (lf 119307817394327) (lf 119307817394327)) (lf 105016045559979) (lf 8657838113) (lf 3490077)) (node (lf 1859755) (lf 96716463925156082222497824) (lf 136905372803303) (lf 3473751)) (node (lf 4094009381) (lf 110514274869385) (lf 132507192058031) (lf 2064389))) (node (node (node (lf 1712273) (lf 15704850472) (lf 1712273) (lf 1712273)) (lf 828762948696850582) (lf 118761685827734) (lf 141304358904001)) (node (node (lf 10805813403) (lf 17047289928) (lf 10805813403) (lf 10805813403)) (lf 139101174472891) (lf 125909316706469) (lf 3326257)) (node (lf 99517413531813) (lf 9445602263833815416992) (lf 9150666052579048063176) (lf 3359079)) (node (lf 4228259887) (lf 14027432139) (lf 62129856946225) (lf 16107044871)))) (node (node (node (node (lf 581639) (lf 14362001425) (lf 581639) (lf 581639)) (lf 62126769446953) (lf 16040730831) (lf 1859763)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 66524816023593) (lf 66526963769369) (lf 3547567)) (node (node (lf 12819112095) (lf 1917024) (lf 12819112095) (lf 12819112095)) (lf 35738356211743) (lf 1044962122311188646) (lf 3408193)) (node (lf 26940786663461) (lf 1630279) (lf 132507057873069) (lf 3408249))) (node (node (node (lf 630829) (lf 2080785) (lf 630829) (lf 630829)) (lf 1482931) (lf 48933972254741) (lf 136904768684216)) (node (node (lf 13745439023113) (lf 1523808) (lf 13745439023113) (lf 13745439023113)) (lf 101716973658265) (lf 1117012018828214424) (lf 3326223)) (node (node (lf 725166411895472272) (lf 16108044400) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551833775) (lf 62129454227497) (lf 3490121)) (node (lf 12550774955) (lf 126458200178887) (lf 9298240007367613317292) (lf 12214255621))) (node (node (node (lf 1433759) (lf 16912678936) (lf 1433759) (lf 1433759)) (lf 846776247694688404) (lf 972894631594852500) (lf 140754603065534)) (node (node (lf 7969822190145161576596) (lf 136352327729216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015911276699) (lf 1876195) (lf 3227941)) (node (lf 55528357437477) (lf 96718788228420168508112928) (lf 136904835915945) (lf 3408225)) (node (lf 11611234469) (lf 7969930299079227113608) (lf 131407411994831) (lf 11274616839))) (node (node (node (lf 46730922074131) (lf 17047027752) (lf 46730922074131) (lf 46730922074131)) (lf 31339772813353) (lf 48934106603593) (lf 141303956250817)) (node (node (lf 10805813397) (lf 126458065109076) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 1062977070778040516) (lf 3473717)) (node (lf 1026919682631073957) (lf 55530236715075) (lf 9150666052578913616040) (lf 3506535)) (node (lf 7449600047) (lf 14027432133) (lf 111225898279995991999184944) (lf 10200743953)))) (node (node (node (node (lf 79791760533807327459983364) (lf 15301640209) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751783085) (lf 1712209) (lf 1693423836756508760)) (node (node (lf 30238650327059) (lf 12214599734) (lf 30238650327059) (lf 30238650327059)) (lf 101717107974313) (lf 119311441764505) (lf 3227913)) (node (node (lf 855771900802187414) (lf 2080864) (lf 855771900802187414) (lf 855771900802187414)) (lf 106115691405471) (lf 62129454243941) (lf 3547567)) (node (lf 89464347826477860678582280) (lf 56630687899719) (lf 139104127639757) (lf 3506553))) (node (node (node (lf 1679505) (lf 100065759117336) (lf 1679505) (lf 1679505)) (lf 1482805) (lf 1531272257522401300) (lf 141304224653501)) (node (node (lf 84628054252196339615170568) (lf 16107651184) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184553) (lf 121510263619740) (lf 3227927)) (node (node (lf 1368229) (lf 136355548954736) (lf 1368229) (lf 1368229)) (lf 9371810785588483047582) (lf 66528037642313) (lf 3342673)) (node (lf 15772016811) (lf 99135754527527676485877828) (lf 1648379043718479918) (lf 14227767301))) (node (node (node (lf 1187857) (lf 12483625000) (lf 1187857) (lf 1187857)) (lf 1396149973103861798) (lf 1540279456911376406) (lf 70926621089857)) (node (node (lf 102815008792731) (lf 117661166649416) (lf 102815008792731) (lf 102815008792731)) (lf 846779546229620890) (lf 1876069) (lf 3408169)) (node (lf 10773348923201055662084) (lf 106115557171377) (lf 132506789388457) (lf 3514795)) (node (lf 12685025453) (lf 8560262142083443753096) (lf 140203773452495) (lf 12885426183))) (node (node (node (lf 46731190542357) (lf 109963242962996) (lf 46731190542357) (lf 46731190542357)) (lf 35737953558553) (lf 53332287348761) (lf 1157563659344281792)) (node (node (lf 14832345237) (lf 16913170516) (lf 14832345237) (lf 14832345237)) (lf 139101174472885) (lf 1062977070777794724) (lf 3408183)) (node (lf 56628540153895) (lf 46734412161093) (lf 1071986469458690218) (lf 3342701)) (node (lf 16040468655) (lf 15906480325) (lf 132507192107241) (lf 12080021521))))) (node (node (node (node (node (lf 73733) (lf 1523857) (lf 73733) (lf 73733)) (lf 16040583343) (lf 663631) (lf 9445818464107210014928)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 35737953542185) (lf 66526963769429) (lf 3227907)) (node (node (lf 4228128799) (lf 15705227350) (lf 4228128799) (lf 4228128799)) (lf 7084401006900703232156) (lf 1612345848116068390) (lf 3178813)) (node (lf 15503532199) (lf 117111747322053) (lf 62129722662989) (lf 3408241))) (node (node (node (lf 109962438246537) (lf 1917073) (lf 109962438246537) (lf 109962438246537)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 141303956185305)) (node (node (lf 118208171548823) (lf 136351656640566) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184567) (lf 119311307448473) (lf 3293453)) (node (node (lf 53328528777241) (lf 16913301604) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117039) (lf 62129454243913) (lf 3211591)) (node (lf 6789194545579406164104) (lf 98531217821735768159698950) (lf 139104396091597) (lf 3383707))) (node (node (node (lf 253969) (lf 117657945423896) (lf 253969) (lf 253969)) (lf 1387141674337476628) (lf 121510330785989) (lf 140754468700348)) (node (node (lf 101715094462613) (lf 116561118134336) (lf 101715094462613) (lf 101715094462613)) (lf 9150449853405433594008) (lf 794655) (lf 3490073)) (node (node (lf 1466535) (lf 2081020) (lf 1466535) (lf 1466535)) (lf 35738356162593) (lf 136904835916005) (lf 3490133)) (node (lf 3288703013) (lf 114912455614661) (lf 132507192090799) (lf 1916933))) (node (node (node (lf 1187977) (lf 11275075624) (lf 1187977) (lf 1187977)) (lf 105015642841239) (lf 118761685926086) (lf 141304359002305)) (node (node (lf 4093911069) (lf 131954818023496) (lf 4093911069) (lf 4093911069)) (lf 1423172670715166748) (lf 1603338648727093284) (lf 3178801)) (node (lf 12148121765) (lf 9445602264933595545760) (lf 136905372803241) (lf 3457381)) (node (lf 8707709976289488486564) (lf 7315529805) (lf 1974385) (lf 15301640199)))) (node (node (node (node (lf 73735) (lf 13422960712) (lf 73735) (lf 73735)) (lf 35737416605737) (lf 909391) (lf 9445818464106941382832)) (node (node (lf 116558702772373) (lf 16912908340) (lf 116558702772373) (lf 116558702772373)) (lf 66524279119913) (lf 66526426865689) (lf 3449251)) (node (node (lf 516127) (lf 17047404630) (lf 516127) (lf 516127)) (lf 9298023808193998979228) (lf 131407143297191) (lf 3326271)) (node (lf 15503646887) (lf 116561924391109) (lf 132507057873125) (lf 3506545))) (node (node (node (lf 237573) (lf 16644186232) (lf 237573) (lf 237573)) (lf 8855301943827497320592) (lf 14430150867) (lf 140754200363224)) (node (node (lf 117658348617879) (lf 13423296584) (lf 117658348617879) (lf 117658348617879)) (lf 106115288703145) (lf 977398781112287384) (lf 3244303)) (node (node (lf 87046201075363972919820304) (lf 136354877866086) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551866551) (lf 57731273269289) (lf 3408201)) (node (lf 8560118009301034107016) (lf 127008023109831) (lf 8855504637150434525356) (lf 10200743941))) (node (node (node (lf 1302673) (lf 15704719384) (lf 1302673) (lf 1302673)) (lf 846777897163571364) (lf 121510330671253) (lf 17181958382)) (node (node (lf 101715094462601) (lf 126456722931776) (lf 101715094462601) (lf 101715094462601)) (lf 105016045559963) (lf 12987084341976047943712) (lf 3178785)) (node (lf 1017911383730471076) (lf 96718788228421268288241712) (lf 132506789404873) (lf 3490135)) (node (lf 7315234853) (lf 128106595147913) (lf 140203907735759) (lf 2080773))) (node (node (node (lf 1543675923) (lf 131952670539816) (lf 1543675923) (lf 1543675923)) (lf 855784546461073558) (lf 118211594469526) (lf 141304224751857)) (node (node (lf 10537361557) (lf 117661971955796) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 130307766132933) (lf 3375413)) (node (lf 125905692598437) (lf 4765294659) (lf 9150666052579048063144) (lf 3408231)) (node (lf 7449485359) (lf 13758980293) (lf 62129856716849) (lf 16643981319)))) (node (node (node (node (lf 1122313) (lf 14362484822) (lf 1122313) (lf 1122313)) (lf 91880723694654925561987088) (lf 13893198023) (lf 1728691)) (node (node (lf 30238247673875) (lf 109963377180726) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023577) (lf 66526426767385) (lf 3383707)) (node (node (lf 10671579287) (lf 16107044960) (lf 10671579287) (lf 10671579287)) (lf 1432179319744348190) (lf 1071984270166769830) (lf 3440961)) (node (lf 22542605918217) (lf 56629748359235) (lf 139104127639781) (lf 3424633))) (node (node (node (lf 9887797121271134814212) (lf 2080913) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550856883) (lf 186922882998340) (lf 1153058409375531192)) (node (node (lf 48932092846103) (lf 15302344804) (lf 48932092846103) (lf 48932092846103)) (lf 136901614280873) (lf 139103053717709) (lf 3178773)) (node (node (lf 864779649745649808) (lf 16644915320) (lf 864779649745649808) (lf 864779649745649808)) (lf 140200551833759) (lf 66527500738633) (lf 3539273)) (node (lf 15772000427) (lf 1646665) (lf 1957999) (lf 1523717))) (node (node (node (lf 1695903) (lf 17046896664) (lf 1695903) (lf 1695903)) (lf 846777897163456660) (lf 990909030104334484) (lf 17114710206)) (node (node (lf 7969822186296669536392) (lf 16913006656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855787295844221098) (lf 15772475619) (lf 3162407)) (node (lf 55528894308389) (lf 106115691421881) (lf 128108608430249) (lf 3440993)) (node (lf 12684992683) (lf 8560226109437932765320) (lf 131407411994799) (lf 12080021511))) (node (node (node (lf 46731190509587) (lf 100067638165556) (lf 46731190509587) (lf 46731190509587)) (lf 31339772813337) (lf 66526426882133) (lf 1157564759124410608)) (node (node (lf 12684894365) (lf 15705210964) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 1062977070778040484) (lf 3506485)) (node (lf 1368103) (lf 46734412128323) (lf 131407546245323) (lf 3539303)) (node (lf 11879702699) (lf 14832771277) (lf 111225344864161882050265136) (lf 10201735192)))) (node (node (node (node (lf 79791760605864921497911300) (lf 15302008932) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751783081) (lf 62128917192783) (lf 1693423836756508728)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 101717107974297) (lf 136903762043081) (lf 3178765)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 66527500755045) (lf 3178821)) (node (lf 89464347826477860678565896) (lf 56630151012419) (lf 139104127639725) (lf 3539321))) (node (node (node (lf 1417373) (lf 12483493912) (lf 1417373) (lf 1417373)) (lf 31339638464533) (lf 186922681532436) (lf 141304224522429)) (node (node (lf 84628054252200188107210760) (lf 16644522104) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184537) (lf 138553297895580) (lf 3375385)) (node (node (lf 1400997) (lf 16913399920) (lf 1400997) (lf 1400997)) (lf 9371806279240076607646) (lf 66528037642281) (lf 3375445)) (node (lf 129205167055019) (lf 99135164195684672269221896) (lf 1648378493358686254) (lf 14362001413))) (node (node (node (lf 139273) (lf 105564391079976) (lf 139273) (lf 139273)) (lf 1396149973103861782) (lf 119311441748167) (lf 70926620958785)) (node (node (lf 10604478619) (lf 13422559304) (lf 10604478619) (lf 10604478619)) (lf 855786745484361882) (lf 59930162274341) (lf 3424553)) (node (lf 10773348927599370608644) (lf 141300197728441) (lf 136904835899593) (lf 3539297)) (node (lf 15906250925) (lf 129206509478091) (lf 140203773452463) (lf 13422362631))) (node (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023607) (lf 66526426882121) (lf 3162371)) (node (node (lf 14832607389) (lf 17047388244) (lf 14832607389) (lf 14832607389)) (lf 139101174472877) (lf 1892455) (lf 3424567)) (node (lf 56628540203047) (lf 55530505183301) (lf 1071986469458493610) (lf 3285391)) (node (lf 12819226795) (lf 15906611405) (lf 132507192107217) (lf 12080783412))))) (node (node (node (node (node (lf 172037) (lf 12885426193) (lf 172037) (lf 172037)) (lf 35737416622121) (lf 7449747535) (lf 9445818464107210014896)) (node (node (lf 117110136316053) (lf 15704948788) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542169) (lf 53332287332377) (lf 3252619)) (node (node (lf 270367) (lf 131955757547606) (lf 270367) (lf 270367)) (lf 9298023808194401697964) (lf 13208364209916567142438) (lf 3277117)) (node (lf 127005338443943) (lf 125907840344261) (lf 62129722662957) (lf 3441009))) (node (node (node (lf 237585) (lf 16107044881) (lf 237585) (lf 237585)) (lf 132504104607913) (lf 132505178579145) (lf 141303956185273)) (node (node (lf 118209782161559) (lf 16912924726) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 136903762026649) (lf 3326221)) (node (node (lf 53330676293661) (lf 17047519332) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117023) (lf 62129454243881) (lf 3227975)) (node (lf 8560081976655523119240) (lf 118211393167559) (lf 139104396091565) (lf 57349))) (node (node (node (lf 385041) (lf 10201333784) (lf 385041) (lf 385041)) (lf 1387139475112755220) (lf 121510330785941) (lf 1153060608667254972)) (node (node (lf 119307280507029) (lf 117660629778496) (lf 119307280507029) (lf 119307280507029)) (lf 9150449853405433495704) (lf 6510272543) (lf 3522841)) (node (lf 1859751) (lf 35738221944865) (lf 128108608659657) (lf 3539285)) (node (lf 4094042157) (lf 119310502125765) (lf 140203907735783) (lf 16107044869))) (node (node (node (lf 1319057) (lf 125355600674856) (lf 1319057) (lf 1319057)) (lf 855785096552530086) (lf 118761685926038) (lf 141304358969585)) (node (node (lf 4093878293) (lf 136352864600136) (lf 4093878293) (lf 4093878293)) (lf 1423171020843745308) (lf 128108474425509) (lf 3211569)) (node (lf 15369347237) (lf 9445602264933595480224) (lf 132506789159081) (lf 3506533)) (node (lf 1433647) (lf 7315497029) (lf 70926084202605) (lf 15435874311)))) (node (node (node (node (lf 188423) (lf 14227767313) (lf 188423) (lf 188423)) (lf 62125695672361) (lf 14027448523) (lf 9445818463007429755056)) (node (node (lf 116560313385109) (lf 17047126068) (lf 116560313385109) (lf 116560313385109)) (lf 66524279119897) (lf 66526963769417) (lf 3482023)) (node (node (lf 10805829787) (lf 15301640288) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 1071984270166999238) (lf 3350935)) (node (lf 1035927981531660455) (lf 125358017413317) (lf 139104396091627) (lf 3252619))) (node (node (node (lf 368645) (lf 2064401) (lf 368645) (lf 368645)) (lf 12282405043) (lf 14363033811) (lf 140754200363192)) (node (node (lf 117659959279767) (lf 14228602964) (lf 117659959279767) (lf 117659959279767)) (lf 106115288703129) (lf 1117012018962530456) (lf 3260687)) (node (node (lf 106113677910169) (lf 16913317990) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866543) (lf 66528037642341) (lf 3424585)) (node (lf 102816082665643) (lf 117661570236615) (lf 9298240007368015970476) (lf 11274616837))) (node (node (node (lf 1433745) (lf 131951596797976) (lf 1433745) (lf 1433745)) (lf 846777897163571348) (lf 990910679573217476) (lf 140754603065534)) (node (node (lf 6789122479188201341064) (lf 15705047104) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399648923) (lf 15504023779) (lf 3277089)) (node (lf 1351717) (lf 96718788228421268288241696) (lf 132506789404841) (lf 3539287)) (node (lf 7315365933) (lf 128107668906181) (lf 140203907735727) (lf 1187847))) (node (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 1515577) (lf 1777753) (lf 141304224751809)) (node (node (lf 12684861595) (lf 14227865684) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 130307766132901) (lf 3391797)) (node (lf 125906229469349) (lf 1613893) (lf 8855486620552901755048) (lf 3424615)) (node (lf 4228243495) (lf 14832738507) (lf 62129722499121) (lf 2064391)))) (node (node (node (node (lf 40134926082057) (lf 786449) (lf 40134926082057) (lf 40134926082057)) (lf 91882494649641645491191824) (lf 16040714443) (lf 15168323762)) (node (node (lf 30238650343447) (lf 116560447045686) (lf 30238650343447) (lf 30238650343447)) (lf 66524279021593) (lf 119311441764553) (lf 3178761)) (node (node (lf 12819095707) (lf 16643981408) (lf 12819095707) (lf 12819095707)) (lf 106115691405495) (lf 1071983720075411622) (lf 3473729)) (node (lf 89464347826477860678582308) (lf 47834058006599) (lf 130307900350669) (lf 3449251))) (node (node (node (lf 1286289) (lf 92369177608216) (lf 1286289) (lf 1286289)) (lf 1499315) (lf 1531272257522401300) (lf 1153058409375531192)) (node (node (lf 31338296188937) (lf 15436562534) (lf 31338296188937) (lf 31338296188937)) (lf 136901614280857) (lf 139103053717661) (lf 3162391)) (node (node (lf 864779649745617040) (lf 2064618) (lf 864779649745617040) (lf 864779649745617040)) (lf 7084410014100092207262) (lf 66527500738601) (lf 3440973)) (node (lf 129205167038635) (lf 44535120453701) (lf 62129856897103) (lf 12885426181))) (node (node (node (lf 1695919) (lf 98967321215016) (lf 1695919) (lf 1695919)) (lf 1499191) (lf 990910679573102740) (lf 2105473)) (node (node (lf 7969822190145161576584) (lf 17047224384) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844221082) (lf 1892579) (lf 3309863)) (node (lf 55528894341157) (lf 141300197744829) (lf 136905372803301) (lf 3473761)) (node (lf 15906218155) (lf 8560262138234951729288) (lf 140203773485263) (lf 12214255623))) (node (node (node (lf 46732801122323) (lf 12483723316) (lf 46732801122323) (lf 46732801122323)) (lf 66524279136309) (lf 53332287348809) (lf 1157564759124345024)) (node (node (lf 14832378013) (lf 131955623329876) (lf 14832378013) (lf 14832378013)) (lf 106115557138605) (lf 1044961022799544484) (lf 3522869)) (node (lf 30239724216359) (lf 55530505150531) (lf 131407546245291) (lf 3244397)) (node (lf 11879702695) (lf 15906513101) (lf 111225898279995991730552880) (lf 11274616849)))) (node (node (node (node (lf 110512261243017) (lf 15435874321) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607919) (lf 62128917192781) (lf 1693423836756377656)) (node (node (lf 84023517438318590189256710) (lf 126456051843126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614297269) (lf 119311441666201) (lf 3195149)) (node (node (lf 53328528793629) (lf 15705342052) (lf 53328528793629) (lf 53328528793629)) (lf 106115691372719) (lf 57731273498697) (lf 3227973)) (node (lf 128105521160359) (lf 56630687883331) (lf 139104396091621) (lf 3187075))) (node (node (node (lf 1679517) (lf 105563317338136) (lf 1679517) (lf 1679517)) (lf 33538661720085) (lf 121510599237843) (lf 139104127525053)) (node (node (lf 84628054252200188107194376) (lf 2064570) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614182553) (lf 138553297830044) (lf 3408153)) (node (node (lf 1466533) (lf 17047617648) (lf 1466533) (lf 1466533)) (lf 1581121) (lf 62129453998121) (lf 3391829)) (node (lf 15772115115) (lf 99135754527523827993837576) (lf 132507192090855) (lf 786437))) (node (node (node (lf 270353) (lf 109962437656616) (lf 270353) (lf 270353)) (lf 1396146674501730326) (lf 119311441748119) (lf 70926084087873)) (node (node (lf 12483526811) (lf 125357748158536) (lf 12483526811) (lf 12483526811)) (lf 1548349) (lf 1603340847951945796) (lf 3457321)) (node (lf 11611218085) (lf 141300197728433) (lf 136904835899561) (lf 3375461)) (node (lf 12684992677) (lf 13826097355) (lf 8855513644349823500462) (lf 14227767303))) (node (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 31339772715033) (lf 48934106505241) (lf 3187075)) (node (node (lf 8117414157133615939732) (lf 14362083414) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 61029808136231) (lf 3473719)) (node (lf 10846928735012546469894) (lf 55531042054213) (lf 1062978719843958954) (lf 3309935)) (node (lf 16040452267) (lf 8707854109071898132676) (lf 132507192107185) (lf 12214255633))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2a543c5a100852a1617d864495071e740cc86e38d261b8a540c2a50c611b763cb86dc947f002c004800704de09fc13a827b0f5e1ec43db89e914be18bc24c849d0a32157c3dd87b90f8227b44db4a0f947e1ebc004800502f6096c37c86950db2066450787cc94ff002c00484e494fb0e242794a7b8b4a183a53cc5a514b129de1918a0a939709bc0058005050e0a443d887af005e062431787c30a3215a43dc8a770736272c3b94a778a3205d40c485690f861ee41cd850494630c5c5184a7583121442516c00b00120014017829f02ea18bc28c8a2f033228b43dc4a73846a0cb416b4a718016002400286310c5a0aa415285190ac615743d787b70f8e1f04109819d09ca29be3b086da94db176c3264a6b8756143a534c7410d1b1334346875494cf152c3164a65853e18c2382c70505c929862378a610f72298e24887be94c318b4517c009000a14642b48a2e94bf0ac43184a5d8012001c123863105621ec2526c7a30ddd1ea600480070f51290600580050a3229041e184210f8d26fe24e89be948711bc526846f085a11a43df83ab1485296e39687618f461d8252cc5a70085295e4bb86d894ab1e6c529c75b0d8929363dd848b149a1ee2528c5630c59293e1c484f6949b0eac2354a4b8df21e9438849bf937e18b2524c46f0c5a1efc4df8a4389221ee24dfc175137e290a523c68d0f2929163ca87970e2929062a5856514821f0a521c7c30ad229060bd87ae947f15a44ef4a3d8cc228ee3df84930f9128e62b287c6946f0a9417d822f005e28d609d824c94670bc416b4a31846a09a2517c1990f5d28b61df87af073606243e14a2b8f3226542814a2988761eea513c22f053e09a2512c6f30332288e34786de94430c743da4a1f8b56010a50ec553057618ba50dc52b1411286625a8640942f12643194a15893218c2509c00b000e10ea508c2b10c5d283e28c85270a5a1f1c3dc8667141b12743164971863a25c2505c22f053209a2504c009000a281e0cc8621139b273436f46e58dca1ee24ebc51d13ad2816113836a94071eac23683ad0a1a0164193865294031a2c3c9861e93ff1a4c37b49fd8b8e19324fdc59f0c1d27e617e804293ef1e4c4fac7a30dde091a4f9c22f053609aa4f8c6910e8927be337863093db10ec4f5c7650f161d0a4f4c6690f99279e123874513cb1d6c37a49e38e5a27863d1873e93bf0ad431949dd93161bca4edc50113b326ec3c849d780160024272899b0c4127563ca89d38f2e1e1a4e8c3990a01273e39889cd8f161e623d4c62f0562091c3d847a78cca1902393c3ab0dc91a1e1c483da874b1ccc370402d8a8a18b2000c7a90016001400087a700961aa4356867f0d0e00b43938623074a1e6c4e5c3bf0e671a4439949c98b2a190a4e3c3230f9927161d0840d0a01270e15886730c5d27061d5851293331e3c39346e5885a125c23446cd8b8e18321a4c9990ddd085e0058005138104b617d836a805f08bc14f826a805b1b94366802f005a1ea41a4812d0cb2085a4e0c3bf08060f0a4dfc3ab0aa21274289861108d126f6139817b048e141437689bb8f4a1daa4dcc3f9008526de1bf84e493470fbc4d149b5885a126423349b389ee13d41fd85a3008526c627b84f507f60e324d5c419135526be0df8580935b06142a985129357081402c49a98cce1932166c2cd1225269e138851b042605ec0aa8503134b065c3b587a50db1268e1f8864093430cc41978058933f17344cec6630c99266e3b089998f461e4a4cbc6ff132b1e2c3b8499382fa25b64b6800293230cc432a498f80de091a166c1bf0599262e3478764930f05ec12d498389aa185a4bec5b50ca90b4e001815712f90b3648d82d3059a262c30982db05ba20641988983130e15f2169c2cd1316184c16d82dd1032246c198832f00b20f74169498b859a262c4c6c23905b5262e40c891b1316260c4c3857a9317246c166833104720b724c3c91913030bd44b942d392320bd41798042859f15ec2c081e307e2010a166c2cf01de20644c082cc859f0b4c48b84d91236246411c82d5061e0b3c196831d0af6226c46485830b1e165413e8915121e196c29789610f221e4c34a868b0df21d8412d898509c10b4e4c382d31236262448c498785aa045c06e80f1123624643308644859f045c40c820500b2175c48d42cd9232246c16f82cd059e0bac17888c9110213642bd85b50b82174448a8911130e245c4c4c6610ca1261e32d82890a4618743c887930d2a1a2c3b586ef0a06090c4c2c175029e05324c1c5d90bae0162355c6ab0d3f00d4341c6830d3d26064b989188cfb19f4001497f800625f601a867d0f3e1a724bdc25b12f31e444bbc7a50df125d629784e092e716742cd804292e308c417482d692df0dfc46e496d80961a043d086aa92d71aac0254969830a144a4b3c5230c3925961d5846492c7062428949618a5e18724afc5230c3525764428523111125464a8894e92ab0a24449495192a225540b7895b91262566149885892af23cc29188f692ab2544140827d02de21724a9c95311fe123c46d495388f211f446e495184de09344a7c94d11260a2443a494d84ee09f443c494b9296248c496851b1275252e4a5891d0a4624824a5c51d0a5e24aa4a4c90108f2243a4a3c947129223b423c88ee9293121423a88fe928f23e44848471122d) (ReplayFast.packedGroup 6 0x15a43fc8b1182f6140a37ec7970df92c3e3cb876e961b055412189dd136d2c2e123843309c92c260338065014e0a8c06b4b07891a01f45548620960b13542bc4b0380d2019c137827d025a2022580c06f08792bfe305882495fb019c032826f052a035c3fa4afb8c1a183c2e3859f1042147440e4af99552187a57bc5190a8a155c410882902f62bd6109819a95e7013401b80dc95e301340564aef806e0242576c63106aa013c02682f114ca0cda305c06b00d217042c7860a95d70ad415887f91012197c574c2130be52b9e1bf84348ddb1e943764ae5856a18ba571ca5b09c12b864cd84e095bf063428b4add831a144a56dc6630c851c6633186408d271a4c38c4a3b86fe28ea56cc29f045e093256bc8190cbe2b5621085f095a7197c21085f895a3147430d4acf86fa137a566c06700ca01340438251019e08bc0574acb82f61412564c037011a0952563c54b0cda18ba35ec6f90f4a1af24e9c9d30d812b1624e8499101a0dfc40847a1824601e405c46818f421a02561c12906a51aae355804a9583026422d4abf839607141a94abd82420c4c1a84aad80d2019c1448277155a202255dc07d08752ae60a78ab78b061382366c06b00d2198c366469d8d3a00d255ac1a70ff12ace18e8366956301f421c4aaf8a6a0dfc26f467f93da137a33ec67f0cf92ab6553880095532aa43cd4aab8a5e20a2554c9f108712a9e1918368954b0dfc551c4df154327ac21a430987da0e42183c309007a0c1a50cc671153e27e42d28a18953f191432184b714f12a760c481aa93f30bfc4fc45cb87ee0fcc279418b8b96062c2884a9b92461794298894b0756239a54cc9a307bd2a5e3268651064e26aa54ac3f907192a265448a9310be14cc46f4a938a7e14c443345b1807200ec03585b10c1d2a464758539124d2a265448920951f133c27b4a8d8516005c05f4a8b921a126447e4a8991ca14e44364a7194e2238429c886894e3147c290885e94d30bec1274a37946e1ec23d4c7a90ddd1b7e2a685108d1f1b7c3478a638f321872530c7b90f25296607b83fd14b1280621d8a010e7d297632e861e94b7266c30d4a49861e194251fc181035128f60c1826a9473291c30d47318f161cc251bc009000e091a517c009000e27dc30f4a2d8b0613ca510c9f70c39286e0c6826a941705d412d4a0993c21e4a501c2b70c6127a615b862e8f7f024c4da47b993c210da3dbc5c113511ea63d186da8e931e943af46918f4a1d2205ac2130339000604987a90f92000404c87b3016a0a3c14a87b10f6e29dc3e6468b94fe1f0205ac00101321ecc3d487c9016a024c00480070f9a1a443d882470dde1a2c3c9861f0cae1ee43db86e586461942348c7cd0d22187c3dc8a770f6d1a463e68007000a1e6c3df86910dca1eda4ebc4b50c9126fe0b7855b09e91efe1918a0b0f62002400389f68f5f0c04321472787361402362c4d10c2d00063d487c9012600041378283052a27a43d940018f521f2405a87270f6e1f3451080010c3e1ace32b86508003024c05a87a90f921c9c3db87cd1442002400380050f261e6c34586910dde1b1412380bf0f62040c50587b30e4e1edc000861f0cae1f34510865080031ef439387b70162002c0048007000a1e4c3cc879b0d161a3c34886ef0e7e1cc43628247087602fc3d887bb0f7e1f343d787c300021acc33587c68f5f26fc4eb87af0f820ab40b789c70f691c9e393861f0f7319743df4727800e00143cd86910dcb1b1451c80be842f05bc2ad84d10b1a13d2000c7bd085a1cc408e87ab0f861acc3e387270f72000401187af055a089c2a7836903560c9450140018e621b7c00480050a82085c504819d02ee0002359c9cb0d661b92502c2ad1409272e00580050a7628ea359c00b000a0e4c1d586b30f71271e11882e9049926fe0bd8a1a8d6714ec1df468980961a2435947a9816a024c3d480990f6626fc3d889c704de0a1c4f449c78f6626fc3d88009000e001412386ef0d161afc51780be937f26fc51387cb145a272c4e387b6945b001c00287bf145a1a3c36180bf025228dc3db4a2d8dbe1cc45164a2f945e28e609487be945f28f43db4a298c2615ea3d4c0b501261ef43d4826f147e1ecc4df8a5b13d328e43db49bf94921f323d4c7bf13d2002c0038005137e126424e87bb0f7210ec39f868b0d7e02fc09487a90f6d26fe4f48007000a26fc05f8129145e1eda4dfc00b000e1afc361868b0d1e1cfc4df8a2893d327a43db87bf0016001c0028129017e1afc345873f087626d43dd4a5b94ba12743dc87bf04de002c00282910f5e18bc28c85650abe1f1c3e0842114fe296c1e14a5d84de18c2524c6610f95290e534843694831cfc3d187528f53284c39f87450d161a4437a87a90f6628f61528a3994621ed23d4c7a90e5a1b6c0058009000a1464520819907861ebc2108a38945f297c3d88009000e26d43dd82470dea1a443a28a12937f18b428c842d08d20e4c00580050dbe1cc41df87b914e228bc4df87b2947710841e14a0f853e18ca05ac0b508f61efa05aca3b0f7a02d42378093141e1edc4f48a8114ba1ecc3778a490d161b6c5304a0f81261ef452187c314c61ee405a846f01620024002833f147a18b45388a0f0a3215a42ae87b30f5e1f0412c819914de29fa507c6310c5a29c42b487b3141e0b0251ec7cd147a)) (q (ReplayFast.packedGroup 6 0x130448946a98f3e1aa25abc9dd04852d3e07c8a789687198c3338940960719941378b03154e200259ec43513d61392598c51b06fe0eec594c9e308692c4e330864c95db084c2fc4aeb80d601941c9839b169d259628d84de8f2f08d4136477189462dea3a0c7970e811dbe2e8864c8ec708d430b472f8f2e1d8a360c7970d811c0e33486308ddf1e5c3974695892e2592304c71b0e050b2e3fa80a7100109961198616816f00dc01d84bb10322d444188609016e207440c82cb105a0d5441488350a5e01a4032803b085a2ca4233826510422594406838f091e114c310806f0f26135c3d186170dde051411b8233027e2cf43fe81a51686091a132c609016e20744188819059620b41aa8829106a10b4232839308ce2ca4297865912ce1e643c587710a0216d432a864d104a1994404869504ca1d2626c86168de3198c4fe46ed932a1d2a1aac35516ae20c21aac83115fe20d2165c831103202dc40e8609007200dc5c088350ca218c4316864d04de146416585c70aca17ec41087f90c860b7c1aa8aed060a1ff41968155100205ec12186ed16590b2e31685190c9a18c4328881d10522d7441082cb0cbe202409682bb0ffa1d243fc42cb809e014432686510c6218b45ae85df104220a42da826f061e00e401b803b15d6160c32182cb05be0d54576861110120c143fe8b83065a1c5440087970de21dbc1228b1300de2cc2575c821105218b428c8631103a2e142b487f9170e1e5c3c385f315d6084c3fe874910112e1e2b487f90a321d8c3b78b230ffa29945898800970b20a428c880d0ade108415d82bf0be220243fa8789025212443c5875709992e0e137834f069a04a410987f5057e1fe25c0c8310cc220d205bc0b710612dfe2a2851096fb12543114b7b8aba1a1a5abc66310691a1e03580650d0d02de05b8b5710492de63c5878896db10841dd4b5780a200ec2ca84d1131f0f7c2bc47958462185a05bc609009e01445b68b79016e20b43ca898f0596178c2a28b7309e90b2e01c803700a2198432186310ca20d54576830505962a642bf498f809e01442f085df0cc200b23cac04f00a218e42ca802d0bbd02de5b68b79105216d4304806b00ca013c01b80510076263c2c185950bc2177c40c84bb016e1e54406854707b51e5632c8b57091e10842f887870f2e1e543118b2916a102de32c806700ca0dbc1c4844d101a2d5c24784210be21e1c3c487970f161cbc3ca87570786188c26680b704de03643fa4b79809e014426884cf0bbd2dde29d84891413186c504843496eb0bac402498f8c1200ec01b84bb131e20845ba84f30a122da45b74b758c1200ec01b84bb131e2084222861716de1194284813f09e92dbe5a88818931f00dc01d84bb00a22db402784fd0bc6177c41485230c1220645ba898f076211142328b50931f2dbc41486590c3213cc27c8571029e05bc3fe861b0f2613043d188150dde10b4594898f08a52dd61c484f916e7014401d813d16e30f7c2bf4b6f88f2123c40a880d085a0e2430b813f09f12db641285c110692dae2cf806b00d219b42ab860e96d310b42324b678b2a20924f2c4cf02de152427b47458e8a27941224b6585e22012096c06900ce0ac40964b63900219445b0c32d10092d7e2a484f2960709bc5568b030ff92d762e888248d5b1ab40254b5b8a8613ca4bcc06f0126033a329c3230ca5182601b803b103212ec25f860909362d42304c81912f21824416849916a1182640c88350c12195c32e880913f6194257dc59f15b51a3603580690a322bea304c8350fea206430488290d1a2d6c24b8b508d1b11bc3ca84c10f2e20543aa8497101a2ca4210868d099a1944094880913f70c744024609906a10fc40c86630c121e643c587710982205424b880d08da19345ab83930b6a171c28088208c13198c237806b00d22d6c30485c710422b4440e855913f52d6e30c846f101a12c45ab8b290c452d662a086228c13182428c861a92f325e441a4b3b851e187a4bcc97910091a365ab86570cc61994311882910121e5421081290d192ca659d8b2910022d544044b578a3214a429d88210d9a20a25aac6650dc925e64bc8b45968a19424bccb51065a200418e8809061e024c237849b09321fd4416827b0cba09744bc861e967f1e6c3acc4cd0df31d6c3ac4695900209f41878b3f0f221a5437c8b53098220545a3846696a710b45a8c4c110292cfe30e8967167e14ec4108815101a25962168964969f0f4c4064b4d8cc220c25a5c66310612d165a2804d006e08e45a4c0dd05ad2d1e049825c968b18f44184b4382aa1fe25a0c06700ca0adc2538b3886d319a4034806706460a941b44b3f80d6019430f89610c3a11bc23e881d0a321a1c4064b3d809a031405547838f4a1e0a59dc06700ca09bc13b82830ffa1fd424d8b39810e036259bc6e303392cd60338065014e2cce15580d6954f01a40338665154d2cc61c784528e9309bc33082a506aa2004321817b0b062cb43a48b22965f160c3214b2580de2c92595c30f165617ca596c6f90ed6096c281830f165716d43274b2980ce0194137827d052a20043fa80a70936035a593c2c3010e0b1a592c36f08a52c8e0aa84e096431d2437c4b1f8942280a58ec4850c35182603580690c1a18e43044b1b8a96183258cc49d0c652c5e242895e962b01f41234b138a32) (ReplayFast.packedGroup 6 0xa2442b4bf790ba0a3443c4bf597ea0a04146887497eb215c13b885897e7246c5f8c4c1121906c60d8857c974b06fc5d24bef883e10743554bed81120be41274beb97d6216414b883a97d70a0c140883697d3249c29b887297cf168c0218be5871613e25f1c1ff040605322c8c5910af12b2e4398931159622a25f0c4d904c91e263c48be1091e12544234be191ba124c4204789922e214424888e68efb1e243be4bdf8a6614f44914bdd8466185c0a0824c97b708cc127402580ca0092525ca4b10b209ec41b4a4b852209e441d47898f1223fc24088468f3f114c07d844e8f1f07442bd478988f2124c422477d922e242423d88508eb722940a182668ea314f430e41038d3a040c354474d8aa218ca39bc4a30e371574319470f82520a441a9470d94960d32375c15309c11b563c485f88037017400d401980ba006200ec05d0039006e006801a8033003400c401d801a007201ac70f00691b4e387870c8d971c3c375404b8ea2012a351c77d0d451a163be868480071e3c00146c98f1e1b4a35dc78f0d751a6e3c7869a8d8f1e7c36a46b78f3e1ada358c71b0d8d03a63ad80e88d5f1d6c3a643e98e6e0fa2074c6cb01d11a9e36480e880971ac402546a38d5e012a01ac6a700691a8635080348d0b1a8c01a40038d0a000a4d7c4d9135d2a9628f8aa495ef09e457b49938022264a52cc06714b12c1e1478b06977713445dd4b178cb22c5a5b9c14116e51e8614387a08b6301a42d84b958a8e2e525ccc2371731268615189a0946708c45194b238a422c8a346c6630d19062e26b818a955b09bc5564a2f84ee28ba4e5c48f1395027e007809e8257017c095421580c208520aec00902b90566004815882b700240ad40a1801e02820bfc01102fd0e8e00983a28707002c1c1442380c6108a4d6c4d71359006e002801a8033001400c442580c6109200ec00500390206003808097b3157458c4bd78cde2ed25eac2b1138d2eae1568baa825b19bc09647a380d61e8a59ac4a11669182e331860a885301ac214442b80d610aa115c069045508a60348228826f019c09b413980ce04e2099c067026508b6034822c826b019c09a4bd38abe18ca5e8c129050e0d3a5e7c04106192e7e5cf831d11f92f3600f80d697970eb428b4bc98b1e190a5e3c6070826183a5e2c01f01b12f0e0ba8bc18726144a5dfc2bb0f052ef61c384fa9777165c2bc83ed09e529663218a590c8916462c8859300852ee60db82d48d531aa4025478b839a090a0f9c1f303e2096a352c0350ea21a923c4c7890f161d5a373c09304bd1a0634080028d07085401a86830dcd28a651482d48e3f1e3c38f4bb785be0b525dac2eb0c852ece00f80ce976305140a182d4975f026442146358ad2127431a4bad837e0b525d5c16f138d2e7e47e8b9f0ca12ea652a80bc8f07157c317476b8f061daa5d3c38709e52e9616e82d501de0b3a5d1c04b0d521a5a5d0c5830bf12a1e2ca857a8b47168c5434b9f8cca23ea391c79f0e452e760c48266973714cc5744b99831a09b25cbc03f007a16b25cac4cf0752144a56ec4d715b92e4e04c847f08b52e4611a82d505b60cac06e4b8f8c3e2e361a48242971712dc25a8042970b0d741ab8266970700fc0208304969f199c3164b0d88e210d257fc51d0c3a2a8e4ec850494e3094412680f90119268619080a304d11e8e1fb84288e8b159457241c18cce194433381c10b9e19320e0caff133e1bc4333876500b20c9c19a81190c9a1edc5c187a3076211ac25081c10e8a155c48f47458cce1d144d08aff0f6e18bc1608b0d1715268630885650c5e0ad4441859f0bf7058c27a41c18cce1edc3a281c10aca18bc15a88868383267c57f80590de2046433387650f460ec423584a108de26d419a8327134222bc57f86670eca1bc44cf864d0f6e2a8c538818f0c2a18445c18b850bf62b6c07e84bb008207045a7814c970b29c4333862f05822e145c5cadb0c1e0c041144b858c7e169425d80fb04a62d3e0a78b3d06fe238a551c6670e3219142fd862f05820c0c53c47a38cce04644cf86f10eca2e1239fc7a30e7e10d23a2c6670ca21bc43db8aa3133e199c3b28aff13421d1456d8b0d8b3e247a551c99f0cce2bfc5518499161a2d3a551c99f0cce1d9457f8aa30b062b6c58687449547267c3338aff161a2a8a3cbc32d0f2d2e262e7832f0c9d2a8e3338765169e11bc4578aa3115a147c45b4aa395460dfc4564b4f8cce1d943a28adb0c5a17ec3264a5189062b9a3b2c49d14a11d163a280fd0cce2bfc4d485cd0b9e1d9402080590ca204644da84ba8ecb1d1407e89a904761d941824b438aae13ea3b2c66715fe17342e78651064e01623a2c66715fe26a438c859f0bf618bc316826f094218645a1846f0b822d3c48f85c705be0dfc3b2884b00fa1d1421a4b838bfa2e0a5c3c42d093211425c1c429165b0fd43204aff8cce2bfa586c9a10ca11e9619a86508ecb198c38c85fb0c5e09bc31685ff0b060b7c5a7851f06fe2c3426f875f0eca1e943c586f3048a090c03e814f106e008c15481a7107605d45964b4f88de0b7c420807d0def091437b871b0e8e10e25a1c5c70b9a173c5a18b83170e1c645a78b890bf618b424c8a7905ea22c25c4c90900b210b422884970762194408c846c970f170447a4b85876211b25c1c5c116f529be537819896f7))) (q (q (ReplayFast.packedGroup 6 0x1e640ba8761132a069c280814f027a16d427081410b0634be2bd88248d9b09bc23786cd105235cc3c88977104a13542e8851114ea05d44008d2f04b52b0e1c98ac31042209426a85d10a1d2b0e032806b07260f541b784db016e1974137846f00d200ec28e8ad10f261e643ce8761132a1a4c26f84e50b06053c41281a70c1605d441485030bd60e4432484a505be2b0c3fa4d9181fa03c416c4cfd99fa10e26c7c3fb071d36361b784de9b1712940684d8987da0f7a6c3c0fb0976113422483d29b0b03dc0994d8381e203725c6c277171a18726c0c4d50a2d0b4e1c0837905a530c66bf86eb18be30c2375c6eb12fd30c6618896b032e072434f4c5f82f2317c2814d7f82a625fa6bec099017127b603e89ec9a4313542ea8d209af7174432a4d798ba2193a6bbc115015935d608a80dc9ae714bc3114d7187ce1c1a4f6c37f13da34f26b7c2e102ae0902106c20d02a6065a4fac15513e935b6054826c9ad70dcc2724d69825202e26b3c2e1041632826b2c6630ca1358e337862e9ac314dc30d4d5f83f208b26aec6550c021942518c2a3014e28c26adc1ef03d20d32645c4d1191535664bb89869aaf150c5474425899a10142124d558bde0d4a6a9c2f104a535461098d4f884217da0a8c2e102a2090a6a6c1c50699320e24d8c829a97153c2884d49997200626a3c205067502761388313013a0972624c2e31891351608e80d09a87154c3194d418662194269fc79313c230ea573c07d15cd1af605d86bd04bd34f60aa8539136d1c1e17286858d0a1c1a69dc60904bd34e64bb825e945705ec1408a2b0ea134de18e8d3585d60b52699c2fb04a534c60fd822a9a5f0c3c32a40e586a203941a64d2d841607cc2fb4d2b87c610d2694c49f08cd349e3cd86f90f322de42fb83450999349634f810b12d5348e0ab82e1048534860de857a9a3f16fc6364d1d8b9a193268dc53702aa3466570861c9a2f29241a74d15814a04d2573c15515ce091a689c4a11a230afc3184d0f8426065a686c2131a1705ec0cb4d09815601541d84d0782aa14cc1098cf10e2a0d32682c0d901aa044409a4d0387ae32741ed4d0182aa2cf267fc5690c6533f6639815700fe2e4e1c0837912fd1d3e2cc859700851bb622d86ed0a090e860bd8099073614b400b8b930e961d3c51186b10c12066c05e834504c10e7e1cf83a112d933ee1808303008526e6321864106020c0c4dc4cf985ae075416e4cf782de13d267ac2130a7a17da679c25d19c20c4c3544cf18e5e1382677c32d05a933b616688b299d70a7c1334ce380261a7c6714ce9855e271a673c669187d339608a80aa99c71024086896a99c309740f7825e99bf01c41224cdd8a6e187266dc5bf0a21336620c83b099af0e2c5ad4cd580c601741e1880a86930d241224cd38a5e219a069c2a301a533461e4838e999f2de42f84ccd801a00443f281550331332e03180610bed287e2d48a1e999331840aa881a998f10b42284c91899e3242662c28d050a234a661c29102520d42660c5870be532fe26a85950a8e1b3e367857a997b0fb41c74c858a8e321265dc5850b0e32e634d86a0993f327c1dd4cb7820e133265ac41f07ce17c262bc14f18ad32ce0378454996310b424b844e995f01b404f4cad899e15c2655c49b08a132a6254871a994f13d427c855d071932962168bf299470e242294ca180c62fba64fc6910e551d36254874c9667029c2508b32993b10442154c9b85be091264cc58d09e5325e27c8c95827a15fa367c13d09e91a8e11b8748825704ac35186ce992703b40454c138026003460987dc9923151c5354c8f8b2a1922646c3930781322e2ca84f8991304a41a74c878ffa0162642c4cf14f9320e2168452990303dc06c4c7f8a42139259dc493167528be51787b298fb029c11b82688003001c0028001017531ee3ed87df18121f4263cc38909f531de1c4844e98eb0d2430f4c7380ee10e2638c07b017d31be1bf83be98db15345354c6b86fe2822573c6f513e2121c5734c6989a213d262cc6a90d5a000c62c869c98cf1b6c0cb4c4f8952313a632c4a11829318e053849f075611a2630c05d00c2067262fc1ed03e2065a62ec4850c3e1e4c4f086a90d5a1a7462c800318b701dc57c4c5986ea10d2602c25d03e6301404f4c5786de13e262ac8010fea2cd440a4c5386fe138a608c49d182131461bf8436989f15743164c3f857a30fa626c4a91821312e2f985f104122fba624c07f0489311e00b83c2988b133c2a184f49887161420f85f0988325cc3214c3f894218c261ec07d13ce30ea069c0a701a530ee2438ab08b13162401a877a987312643164c37903e1f9c3554b258ec229342728b25048d30d6216849b1867029c2334c3182f225b2617c213069930b605382689857084c3874c278b2a309c5c58640985324cc21088e2984f16ac268864303aa15ec2bf8417153130961b7814f151d308e07e84ba98433084477847311b93086238847711b1307e20c83ae983b133c2a2850e9837084c5694c198a9618ba60bc4a7182b0aac3184c09894e3022609c421078130462a8862c981f301c25b84b512e627e43214c0d921e302e260890098130af43184c078c82191417f8972980b1aec3564c0382561a143674c01870210d25ffc4c110fd2ff64778bfb898223b25fcc9050ba2240a5fbcbf70526) (ReplayFast.packedGroup 6 0x22c705419f90020dbc4fd882100d601940288175033e18b42378ac5102a0ecc04c83d50dda0e6c406440980d20194317863115ae06921cfc835016e1984086cb650c89028633080b11bc609bc317863101422024143829104f61ff43fc880115ae00bc117861708be2bc2050c04f009a01441b482fb100209d4643409b906a026c14a8b031011026e40c865913f620842498ad10f36294c3cc8995106a02dc28d84af01360654404810d0a0234fc05084de832b1994542410d895e206432c89fb1042124c568879d0d261e6c5298799132a186426d80b70a36179403480650252365427084df029e0dbc05085051c3605d422a844f098201bc40a80bf092e06542b58ab48143206409484930219026e40c865913f620842498ad10f3a1a4c41a80b7009e01340288c87013602842c186410cca20240948d9481430144027804d190e12bc40c865913f620842498ad10f36294c3cc8995016e146c2f28b2309c2137c3fc814f0142141470b8809025204362608d97102902861b789fb1032186426d80b700d201940ba81a70ad632c45a8409b895e10c440c865913f620842498ad10f36294c3cc899516f2146c3e7805b0f56140c2808c4301422c8c27084df0be217cc0ab836d084210740f483830e3a1c84363867d0d521b2c01a817f01361e8410a40a1903219644fd88210a36124c568879916f2310c4ca85010a061e74349879b14a61e4c5268835016e1f3c02d87ab0b06161c324864105be199466f88091ab62f44204810d19c61ab41cf87a10d76096405044af809e01340288811095e27f464344af931e16d405b823b1a7e27ec410851b103219642498ad10f32265428083930a0620445bc8619016201ac03284e1155e137c2f885f3101a0dbc1bc841d038a064c0ac83d30da212bc39184590745263e40888190cb227ec410849315a21e743498619106a136c28d85e50162378c0358065006e27cc5a587fd16ba387c27084df029e0dbc1ea83d30ada12bc412898f191237bc5648617053636a2644c81905be18ec17d864f10120c3c644498f9bc6014401d898e9c3f02dc69fc58316eb2d943244b5d903219644fd882109262b443cc87310c32136c28d85e51bc601a4032880d0ad62abc4db842106fe20942c1814f188e15ec3fc8143034d2d2e40889fd903219644fd8b4b104127ce40888190cb227ec410849315a21e644ca86190a361794027804d00a20e4c2828175104a2dbc4fe89f3190e27ec41088191697124c69f8ad093fb01441d849f3906a136c6f1806b00ca00ec4f9856d072208cc1ed845d0c2d27ce6f1804f009a014401d82330c2e118c1ef89f30c9a19544d789fc96370e441ed49fb904a20d42e889fb101a378c028803b07be16040a18b5c93fb199419b49fb906227ec41689fd09b602dc41a803900761984320876f0b5927ee40c89fd1052108458d88350cb220c45a58809160619945be879916f22dd42f885b513f6193a5bac835016e19942c18b750c8d2d2e40c89fd105219642108b1b092204a414a8b3f16f927f641a8b4b13fa20d258dc8350a6a14c441688290cce2c6a70ec7cf00b61eac04b809512d9386e5a988189b931f3c02d85bd9b9216f270cc1290999385e41a8e15816e19946ef4e138c8220c25a4c04d006e2d22708c23510092d767078de316ba20d2707c81907562d42706c4930cb235ca5aecb5d0a2d1b7e2e386de9c170e3c22b4a5784be295c0cc4e0985163152703ca4d048138161f284cc9c07378c3b14ceb845e33aa165c8190c3a186c2378479059538061498cdc9bff161c34e4dfd80d201940d6813b035537ee2c786409bf301bc12280870ff937de028803b07be26ba6fac06700ca00dc04880d89b33082c6cc4aeb8f221a443c989e100ce019423a8aeb0872116c037809301a12c6e03580690b8e2c6a150c2a1173937ce0b482529be314fc05ac017052202d2516c36f145937be30a808d04a537b6202840d0be1258e2a489629657084c595834c9bd7084c1a94afd80fa1fd2165c27d15fa0a5416588149bd307241a64de780de10e26f2c61b1337266c2724de389b220926f0c69318552ace03480671565377e5ba86448c17182c4124ddd810e11426edc3b307b1376611386069baf1594154862e9bab0bc411882d49ba706fc2bf4dcb84a2093407c8dca9ba308c41268dcf85da0bbc0214dcd8466134c128824d09ea13dc07c83fb1b97078c0214dc98d121e026e3c2b5056e00826e1c42d1b85371626984f89b8712642274dc187fa03f40214dbf846236ba6dec2f30c8536ee322864105ea29e26dcc973060619126dbc3270ca136d633285dd1b670c943274db18ce2089c3074daf810e093a6d6c00b0012138a6d5c18d0a2136a630a865508da04640554da7811203726d2c27104b5368e30a8da184ce09ac08c80ac9b3b03e40454ad782ea157c2a988210ad220342b288290c4a146405b8039007616cc3228d9d15ae367e5ba88089b3b159401c803b0abe2c4c2d94d9b807200dc191832d06092b5e2c185b50a062c3c3c38ad6955701a403281a70c560692346c68d1555366610886aa9b2f0dbc216845500de02fc65883b9101936562c185eb0c920b7c1a94d9388de197413785190c461e4c4f08c3b0fea2b0e24f8b508d9b1974137846f00d2019456186cd104214745688aff0f26)) (q (ReplayFast.packedGroup 6 0x293404d87f500ce0194027804d00a21b1c643815504ba25e412346c7906a02844188665101220b413e810d0cae0b2c3ce86930cc620a402d87f904260d3416f81770f26278404d87f5073e2f6c342c06f010e0e7621c881080b720d405088310cca2024416827d021a195c165879112ee0e740ba825b100a0c3c02d86850ff9016e41a80a110621994404831306220e740ba882d04fa05dc086865705961e444bb879916f21e4c5268663105202dc04d87f510321f3c033806500b61eac12f8093019e01bc6b7824505be0b8c1a08bef174219221cec80502ee20b408680a10cae01a4032804f009a01440d2814f073a0c3c3428c87027a2e3411c8bb68d0b20c4026803701ba28ca203c2f10c910e76032806902ee06940a78805106a02844188665101220b413e810d0cae0b2c3c889770f2629343b080b701361fd4033825d0126033c03782470ffa0bc455b864882ef2014137882d021a20d405088310cca202432b82cb0f32288c331882901361fd440c804f009a01440bb8801053a0a9c11a832d190e1fe40aa8213032e05d41368397814e2d420bbc26f105a043441a80a110621994404865705961e74349879914462de43318829016e026c3fa88190f9e016c1cb87fd05660bc43fc86490426160c2fc85f315a6101c20f8abd02ee3724354817b0d2e006c0cd4177906a028441886651012198c41482130f3a1a4c3cc8a23021a195c02d87ab062205dc1a680e5041a0b9e34282e6872f095c137882d021a20d405088310cca202432b82cb0f26293426d823b058606441cb881118921b1c366880d0f421554410898f106a02844188665101220b4086865705961e4c5268c490f2225dc3cc89950cc620a404d87f50f9e019c032805b0f5616142c387210d421a74037807701a2024c67985b700060e7428047a180d6019401d8b1a8d9b20b440c84850f321cc43c98761014220d441886631052043404d805b0f560dfc21083c3155e32ec00c46c7906a02844188665101220b4086865705961e4c526826f18922064242825704760b0c0c887990e62198c414809b00b61eac39087a10b0a161c34f869900321b1c51d880c8d8f20d405088310cca202441688191b261b321cbc835014220c4332825704760b0c0c8826f105a0434404865705961e444bb87990e622de43c98a4d0cc620a405b809b0fea20643e7805b0d8e0b7c5c68df913f611bc412849b094a2054406809d084234b44fe84dd07760f0c1cb8ba3003127ee0338065009a11444fd80d08d8f20c441a80a10cca20b408688090cae0b2c3c987610cc6136c05b8039007619242c185ad0d8e27f6418879916f220d405086631052043432b809b0fea2064252880d084217c42da8df68d8f00e405088351062198c01d84db016e19242d686c70c9637da4f9c2390c2d1b1e41880b70c921b1c30a8b488d8f160c05b810d1b1a113a346c0a714ed12be0df857a821b20b441a868d106102864168835021a1464297868d014104360868830873f2064237848508f202dc4088815010e331a0cfc08704a5043641688351032013c0268051073e20a432c819f101a043464386c70ff20554257881113e627f44008b8d05be2acc40249fd81361fd441a82a3154d27ce41a89f316c51b2e1968650895f0144027804d021a321c36387f902aa20641cf88290cb202dc04d87f5007200dc25286410c8a160c16f84af171a11e44008815085a380c58483048d8f20d4028804f009a04346438aad10320e7c4148659016e026c3fa806700ca1b1c15c82a7100218743c98a4d0d9627cc40884a51b1611444fdc42d015d27ce41a8051009e01346438aad10320e7c41486590c3a1e4c5268809016e1f3c02d87ab090a31244f9864705be2e34122807705a628224f9c8191052196430e8793149a31242c1898f8e421e8640c84850f9e016c3d580770e7e0b4c57147218dda2062365c83500a2013c0268c87155a02dc03786ca8ddb121457c46c7906a0144027804d021a321c5568819073e20a432c80b70dda1b1a38ec18304cd1bb60378051009e0134643861d0f262934365c24505be1912363c81901361fd4033806515860362086c0b7021916c615984a5010e2f120cfc819105a0e7c4148659106a02dc210848f0c82160c0cf87f9095e1ff40ca880905262bb44ea8d72895f206432c8835155a05545708d72833f20d426d80b7105a191401c839f007619042d685831032123c41484210cb2013c026803700a2067c6438aad1ae61e645bc85f10b6a385c6fb8304833f067c40880b70c82160c40c848f073e20a432c809b0fea019c03282b3010e036424d8acd029e2b8a0cfc39f1032123c414865914b602dc3208583155d02860cf8828813720c404d883510321b1c404865f0c1620a204dc5b1106a20644fd88210136262c3cc84af105a1da434986c7101204a405b86410c8a028416f8d168d8f16c405b8dde8b63026c4c5879913f620d426d88190cae20c43318661129620b4249861a895f124c56843558b8219ac18e864e8137026c1aa8828873f182c41a419f906a136c03580690c1a17042d8409b906227ec410851b106a02dc04d882d0cc219041cf858313f620840588835009e01340288c871646138426f87f9029e102425782a9033d12be26d806900ca00dc01d81a7155615a4406837f1022) (ReplayFast.packedGroup 6 0xdbc3dc406980762034035806507b2383c4fd805b103a00ec406868700d601941ed836f058620240288a2507b20cfc0338037076628e416287211bc6118c034861685872024028804f009a2894643880104e220b440c865d1022121430f8793067e0b0c3dc8df515f9263e0a7898e95431ac43a349fb906210244fd883494ef00ec406805b103a296e1558ca894770bac3224825902210244124a3980b6207401d880d0ac237f2412c03b101a016c40e8de314f920264128808944b02dc418840916e927f61b78b0c872f05a453840a184e2090a04dc42d071900ee40c8b51007600e641283971bc600e401b8979085a0994050403b81360ed401d838c872f102405b839693f702dc3308640931f102427a4979885a185a412ce1710611ff64ea86228f57117431646cd802e0a440ce409b8136016c40e8de3081213ca363c5b50a011026412805b103a16544184369846a0cb4133409b81362dba124cd390f2104b611780a7053a09aa04dc09b1052033c02d881d1bc613e45b98824819f016c40e859f1061026e22c80b70a32016c40e88191bc6013c026805108420924416855f0a8a370c3fc88211022026c3aa8787025a321c3638369019e202432f821315da17dc2c185b508111b0e09e857a819f20840bd825700b620740678b671061033e028804f009a321c408805b103a378c27c814f0d861fd415e80ce8d87005c5128b1486d311643fc8051009e013464386c71032120c210880118aa1b3400b86c314461cc41e083690cbe084c2fb84ff033504b63fc8819016e370c4088483084204b43fa87ab1032197c70c412d80b620746f184a11406195c096880915da160c3d0c16909f1026e05b8249105a370c02d881d0a8a157c3fc851901361e843fe82790f551ff63fc845918aa0a443d547a18a320924416805b103a157c2a280b71b86026c37e86dd0f42200414f8b3502d21f3e1178a708f43016c40e855f0ff21e843fa801715ee1eae404812d825a20c23d0c05b103a157c3fc8545104205ec0338065056e128437380d681371bf4360881110421fe422c806700ca013c026803700a2321c36386cd02f6026c12f87f501261284390c09101a11b363fc8051009e013464388190906200462a807d151a04a41b4c80906d220d2363c2731c11092628c88190cb2123c51c82488957123c30d4249906a206425586c70b06196405b851900b620746f1804f009a00e401b80511062192427c82df029e092430a8af302d204f46438305171a0b746cd88008493053c16f8de3009e013401c803700a2185c1248c87060a2e343b188008d8f12ac2c18831016e1e9c41a44ab8f0e206432c84210a3217c4418805b09562072342c57b0c1704f427c439f893e0f6a0d1c83510620144027804d190e1e4c4f08819090a2ac43fa839f10522c341b787871c2a20240d1883100b620743fc853d042617cc255cb670b6a016c40e8de3081313e409e8d2e873f1e4c4f08819161a0dbc22c84310c32016c40e8de30b3e13cc2a18559104212ac57541a38f26278440c8b0d06de0144027804d190e121455887f508b210c430c805b103a2d9c02d881d1bc613cc27c8561034612ac6fa42cb80fa09d412240cf806e02440338065009a37d416580ce80d3016c40e806900ca058c0a281a6873b021c15982508413072c0e3819682ef34ec3ba410d8a8a18ca04dc17b1032108424880170dba1bf4377819b04be311c1e0820906da0e6470e405b906a016c5a68831106a182c02d8835016e191416f81771bc6185c1ce809b0fea2064027804d00a220a41cf8c8708122bbc0868c090c62202413782bf0ca2197c3fc830f1a0d1026028804f009a20a41cf8c8700b620d405b864505be0e7404d87f5103210243fc81550a661a1413782bd19e2202438a87870cbe2caa342c829073e102401c883500b602dc320803b09b616b4322809b0fea019c032804d0c6218bc06784a1095215bc0578d9b1af1102641a805b016e19040bb864501361fd40338065009a0afc318862f019e128456b80af1b36099a1cfc17700b60e7404d87f5056e2d044f48a031022146423784a9101a0dfc1cf8251029e2a84629439f9032016c04d87f5106a280c254880d08422d04408837f016e0654404865f08de27a428c82b70c8219141ce806f049610ec20487430ff22de4576439d816e160c7098b8100b50e5e324883082ef05dc1188804859712840574177906a016c05b88310cc219146cf883100b602dc41a86610c8a00e401b833f014308e4182405b80b620040bb809b0fea20640338065072e028402d88011032378c708861716a62bba086c44315dd028641a805b100205dc416810d014220c433288090cae0b2c3c989e101361fd41cf822f073a1a14128439d873a016c400809b0fea05dc40c806700ca092c1cbc397019d0e76418883500b62004117809b0fea20b41cf8177021a028433288090cae0b2c3c989e1049e36bc037839c80b705dc41886c7061e201402d87fd05e237541188461827a093202dc835014220c433288090cc620a402d87f9042620b413e825702ee043432b82cb0f32288c3c98a4d01361fd46f1806700ca01340aa8197048e20940ba817b00de208406780d90ba2145c23080ae8d8f016c3fc8835014220c43328809105a09f40bb810d0cae0b2c3c889770f26)))) (q (q (q (ReplayFast.packedGroup 6 0x293c46d4b65885a2d845b189030a321844288851313560cc44864b638a3210b430885290a56147446d88631202058c5274b618c3a271e21689c7113209dc5b0887e938f09bc2168615138e21fc146828910c6231c0c1831704cd271e137842d0c2a271c1338da3062e021c4638ac50526218a4e3c26f0276060c4e388630526231a5b0c26f04fa0a0c463884505d236fa5aec1cf1bd1072e0e58d4c96a70374021811705e606cc16a4b5196a2219c295891c96a3147429b8868806f00dc6e04b4d806e371a5a5c0371b952d2601b8dd0968b00dc6dc4b41806e36ea59ac0371b9926e601b89b8965700dc67d4a1f806e287a3a7c0370e9d2c6e01b8c40961b00dc6074b09806e2f9a581c037180d2bf601b8c2695ef00dc5d24af3806e2e2a2d1c0370b452a7e01b8a9e94f300dc53c4a19806e286254bc037152d27e601b89f8936700dc4d94021806e0082011c037004526ae01b89aa808700dc02142cf806e0b3a4b9c03712e5260601b898095df0b6c57782d495e304f416d8aef822e360a575c52b02f62b9e4bd861c95c30c743284ad78a3a055c27081cf04852b361d485149593147426f457d8b1e15f2562c61502c20942561c08701ea03dc6d7861508a12aee32d828912cd2ade16e8ab581de0372559c2a718592ac60f08252955b00dc5c585ae955700dc0b78cf709ee0fec6e54aa7806e373a53bc083055e2f6a3afc0370aa20f541e884a900411c1601b89730af512f601b826b0a2612f4288440b8156119c216808c86830cbc16a81ff0ca90426139817b0a420554272875f0ed226ec4bb86e313fe140c282825b04be317c0cb8243048e102c08481c70682039c3548704944b327c22d4591806e27ec2c8863f12e603c4512823114e306fc16d4a398cb228ae2978d18944b00dc4fd88c10b22163c45d8595116a25cc07d863f07fa160c26c823304a6053c09e81610f86216c1ef85330b0213842da85d90ba21d7c01d88b71376194419a850302f622422c8c5910c860bc432888c08b2300dc32182f113f6230418088b3171622bc67d83ef07c20bec45580fd05be26e418789fd0b2216d410285d70ba222ec45b803b066a046444884d904662f842bf842f027a13e445a851b144a28ac2378485090e22f4501883c9457146c32f87d90f6a200c21a843906f201bc128826f145620f415b82b3117a054442d4a2b8cbe04a403d8073069e000c38b86a116f208446604a25915e1cf44f089bb0f26140c2808b1702f60e4c45e885b08d60ad42508a7093fb13642bc4591806e170426c859093f700dc6dc8640938300dc1c48c7709e613dc3cf83fd03c2010a4c7c17b0a5a141241ac41507bd20c62a98510905b15544e0482982c62f8a412c5470a2120861d384648813159c204481d850621d240cc121194120560c281a8902322d40aa885a901b09c41428858901300dc32884bd0c992016298837f09062db2400c51f0a362392207c40f07d610aa3fcc07d050e35a23fac3330f711f0e2eb864c8f7317643274771840a177a390c3b30d0f0f5c1ec83f3072112f608c89aa8973055461e4463803e06b2204c01f0355080e101803a879f0a2c573412b88fe04aa1d0c03701da010a169c4b9007e12f2162c65f1a4d0b0e0048d7e8347002416941518a5628aa095c2790741033e1468d1a816f017c095406b8f8630da034c28502a1019e2d08cd680cb196c67a405b89b2374a02cc5d11b01014611a8cee809f10541d8404d87ae10441ed403b806e016201cc86f031224b201bc809067e289401d880d00b6207440c8de3009a14642ae85610ab2151c41687f917ee20a4410865d0426259c3cc8a23081200dc400817b032e053c27c836f07120f3c1614037906a2064404805b103a00ec406804d0aba20b432e85591052151c41085610ff2084c512833f17ee259c204879d0d2600dc3fa870f16c20b7c4188805168a192201bcb6f00762034512806700ca00dc01c80a7093e1c82026c80900a2013c0268a25190e01a40358289050e20b453b87f480d720d4067882d1062198440c880900b6207441880cf105a2dac414865f00a2013c0268a25190e00ec4068771102201a453b87f500fa02dc035862f0c8a0aa416f87f90482084c52682c4819f209440c848510121974028804f009a2894643806b171e01a440282df019e00dc09e8b90819f2024028804f009a2894643861900d601a4418833f00b620746f184f50346033c05b880504860b7c322867915e629ca162c7130e1d068e028804f009a2894643805b103a00ec4068de309ee0e24408806906de206437a8a4d13e21e4c0d1882d14ee1fd42438aba8347016c40e803b101a378c27b83891022206440484f5019e20a432f84850c3d01ae02d881d1bc6263a034c80900a2013c0268a25190e00ec4068819100209c44fd882d0cba01a4237861f0f262784162881100d6127c40a89fd00a2013c0268a25190e2004404827113f620b440c865d00d211bc30f803b101a0b14408806b093e2054523805b103a378c279858303450b164048051009e01345128c87100209c44fd882d10321974034846f0c3e1e4c526803b101a016c40e8de3071202dc27b814f1c3632cc123406b901228944fd87f500a2013c0268c87100209c441688190cba01a4237861f0f26293402d881d1bc601f458a814f09ee) (ReplayFast.packedGroup 6 0x197c46b4e2f81f603f41294e138536384a716c8b1013220f2715c2f71ae537361178dcc9c53245c49d865f11a5389e47b88ef0cbe2312613c295184d389614e8e129c470bdc1274e21923211e44854e1f8cde2a0270ec66f187d386e55382529c3309f430e4e178ac615442f149fd840a27f270ac9431c221872239c47311f91eb61f6838c88e723ac239890c800300043d6433780ae0cda709c22f04a1204640888769c2322a413b888e9c1f0acc1274955890623fa4a6c94d114a09c4469494d929a2552704c22f14d1380e49f891b0cb2250a6fec93d11aa197c48c4df991f62c7448c4df7807e01041854df58426232a6f7c239040206e40a64de9865e0cc401d4de390e6380446b4ddf840a07f42bd4dd382ca010a4a9c95311ce242423b8916828b145c0a286169ba3035406b80f30121373e1918c549b9b0bdc6e5c299049937261578dae9b8f2fdc3114dc1856a2d926dfc9250fde20bc4978871114e04244464dbb89ae185a6dcc22103c925264a489229b53192432082eb0cf1368e1268253056602326cfc93d1282196448c4d9b80f231da6cbc119022a0b726cac2010675364e08a80ae9b17055414281989aff147428189d90c3935e62ac8a7c94bb121452e4d7382de0ab412a4d6f851e14a43104d538462354a63ac455089e01bc2378c750489301e02182f7180d20560b088149adb0fe417b4c71899e06146384d6989aa17445354d4d899e15246a5c163136135261b789e49a7f14ec14982130ff928b65bc87310be228b41dd4d3b80f234de24d8ddc9a5f126c68c808708a20fe45798b2b1a5b05ac12a4d2788ca119c1d680a50075346e09381291a911c2e38583149a33021c641481990320d423fec65b091e1ff45694d178a2e145426785729a0f133c2a48510985f196c1498c2e99f7198c5784cf5899e151c4e04ca99952335e32a8cd7173132a61998335195133ce1998cf1866a00ea17fc7a70c8a0bfc50f4821892e2082677c4530f3e022a671c21d03492b362ed8acc905b15540c483ab105a14543088cd708d9337e2e38d4a99af02a42ee4cc7866a35b24b1c4cf12c531c62a485128247048c638431f86420c7c01d4cc380e60b0a2eac5d50ba600ea660c60d0c0a07741144cbb81520cd45cc4cb3845e0a6c5ce4ca9831a135c01d85db1795309e249853d184e2d9a64fc1ab035207641164c898bae195252ac297002e188c52a80ba95070a5c00b8a830c45321e20883ae98bf05a412845dd8bb6177401d4c558cf61932620c171169613e261bc3a708d5309e5228622983f0cb432a4c0f828a04fc0d342d987fa19bc607836701ee010c0eb82d9021e0372607c3fd03ba010c07882d784720b5a1b1c2bb06c60d9411080f7008530262a0862097f318fc5fc4c078106093a5fcc24f010629e25f7c18904d50bde17c82f700852f9e042804293d327a450184a90add2f9624c8b6897730bcc5dc4bb7974a20fc13e883a974b0a5414188929747213414a88ce95e32a7c5788ba18c86190425a8b2a96cf197c5b34b8b82c613da5c0c66f16192dbe2cb8545183a144441a8b6d828616025b3c21319852d960b0824c961319143208af18b4a2caa54cc511183e144a03cc42d00f222c20ddc1bb0075293e30a81650602094a4c2c18d030615c2353c6a706020c0c4c246a78c2a094c5b18447143e192203cc079085a1a9c483865911fd1a9e216890d0cae1a9c4854079885a01e448649c785b6218e08b80dc80f310b430a89c700f22d9416a4079885a01e44808863153218544e38b670086293c3c8830f065a0c7444c88c716122bc45b0890a961325dc21686150c222d945844b638c2a02241294b0985b60534076817516d9271e21680791202218c54c8611138e0bd448549c78b46271c4824a99885a1854308803f0082019c5848903029e04ec09e816916c62a6443f82df171a2264196826d1aea0b72431c42d10c6242a5b6c2531b4a21fa5b3c03d03662a6616a82db066203724e3c1bf0af6016c2eb83de90c72a64216890700f22404527879d0d261e4c52689c70c2a2d9c69b88c711fe2dbc0a7813b02c6059c0b4886315e621fc1098b6d0c920b7c17a834d0e1e0284187884511320b7413680a301b92dbe5b784458c2213e41c5844516eb19245b9c2f505e6010a5b7c42d16db16544824b6b8c8a190417a8a1e950f18445434a99885a24324c2c6110086287c5f24079885a2434216890b00f21ef633186a796c22a7c1798af280f310b44858b67149e1e644ca86150c22241c29780790b0624142bd805b0b6a17642eb8bf9153200ec281864b02ea0b5416e8dd5029a0b7c08a887f029e09b45c6889880f310b4483852f16ce18544858d37118e293c3cc8b79148e1f843de898505aa0b746ea82df05ea0bcc43f804301ba2bcc32a81010b6a23fc2f885f30842084410588db19420e1409386a700de01e422b84a5108926165b38a4f0f2225dc216832d11320c3c4838615138e184447f8a39130a096a5b3c42d16cb06fc4824b618cc62d02593c24d164e094a527c9c7085a18445b0851916c6240c527851116ca24044b089070b8e24325b2cb610a3210b45b189030c22293c289851108320ebc5b289c70c2a0e2464284f7027a058c16a82dd10c603bc3a885a3120d293e2168b6312061464308813b030a218c29b85411202)) (q (ReplayFast.packedGroup 6 0x240446f891d113a3c1c4334f3f89a206dc3a7857e9e7b15bc3164f3b89ee0784279412b921624bc474885310e204ac4534f39857e2f4a79bc03f007a16ca79ac7c50fd2208c3554f338f821f9440d86aa962b09d458a4f31857619cc2b2862e99ff127467f4f2f8cde0b6451d4f2d89a627ca307c60f0c0a07ec1144f2b815200ea3a4c2390e91375e3368dd690833cac46c848710813cae241849110853ca61ec83d707e610aa793c2b7178d056e368815a9e4b15a4791c2bf178d3c862af82b516693c7e4568d5110b53c761548cfe9e37217c49588690a7e238278cc2a90f053c5e138827910ad3c56138825c9e2705b427d46bd80fa1af2788c16d09e93c3e0ef8172861b07ec0d541e383c60c3251ec0a714793c3643984b910a937ae4678eb91bd53c2e2d08ba69e13134411881691d2126ce01e817113653c1e1cd898e9557157c15a8aaa9a9f14946a74f0585c23282781c2e319413c06188820b06a13bfe2108d990bed39fe73f869e9dfb2bb44354ecf895215a47674efb9d42090a64cc4d119313be63a084389def0ad42b4862e9737146c5cd876b16211e8e49385951271183630687a30c0d1ee619287b89deb0a1c41d4ef3857e1e0a5a7c56309522d3a74fcc731d3d3bc61fb842a9ddf08840b6846294f70e1c0214427884e29ea776c07f08713bae2c3815709c11bae29086ea94c312245304a8380be2a0a613c659184d295624a8a548ffb15043fe42d985b22f5a53bc2f914ed1c9e28f87269a5f0acc6974ee98ad212a476f4c318a4230c2375cdad0dd5312e6658c4a99fb002c67e4ea38cbe3ba25b7c4d716dd2cc62418b308e1b09c43864b5396a6037a70bc51b1d45346e20b8e169507001468d414589ae051252ac54114a91ff624a8a828c7f14ec3fe42d98c7e0b624f6c48b13d930262448c089adf12546b74d2f885a34ba3fcc4870ff135b62168d6c9d4b17647524dc18466370256fc4d715bd20862168820904b133c4124edd8a3a188269dc4591a752ab61fe8aac9053134c4144ec3867e3b7217ec67105f936ce3358db282cf134c0b34e659d8639924a6c23b1299382614c8e0898bf08cc62f4067899e019a01bc1e3006d118e15c84629dd307140e68abf099217e2773c05f00c20d4a634c59518d1356e2dc8d5b0a053b962db896a9db313442ca84f31db213d25e3c4a10c6510a63078bc708513b2e7658888975f2ebc476485f90be14b4292886c90bf2394293885e966b05a459a4ee387f213ca770c6690c5d3b7e15f86369dbb3b5413d88389db716e405b4ed98f5a325276bcca109993b561388275107d3b4e0ef80429da303b40464ecf857e18ca766c3fd07ea183a598c39b08422cc2765c8790cbe220260ac4a918291c363868da49d930ff42d9426589a609921cbc233072d3b1e1bf88ea9d8b19a43724ec38cb6197448a4e659cca2322760c65d11993afe139888a9d4301fc75041678b56059c27c4ebd916622bc43b88ab0ff220f275dca1f0c9213e40ef83049d73244c094884c9d6f05bc7094eb5919e09f4450433780aa0cda685c8b71176216c45582131a153ace44d889710ea30ec41d4eb180aa014c2ef4d0b90b6342c44844e78c26139c1264eaf8ca208146784ead859e07541854e23855a388a755c5df0ca936ce2e78db28d0b13443424e8b903e3a2c4054ea79196243c480889d1d4e2122754c3330c9d3a9e0948d7c9d4b0cbc57b4ea3932a2de42dc850303d217ca65bc5b90bd232dc4b54ea180ee068a74fc4e10346137a74ec493091a23ba74dc881092620e274cc877051e20f274bc27711453a563248e0f010625ca6b6c2331a323a3c6b68dc899c706046714e9384ee0972748c1bf029903ce07980f5049d3a3e2528ddc835f06bc16a42fd8b4e0bf43234e079c0e1e4a530cd6f00fa2982746c06300be133238ec2370e393a2e031805d10260e6c1e042ed85da05ac118824c803300641e14af789b208e457b4e8980360672743c4930fe53a1602f806106a1100e20185009d072cac3244e81802600442824e7f824e133273ec493017d39ee18f8268988301046204e7985260a5441b4e7789de165c5a54e7581060952739c87b04ee2252738c87d04ee225a737c10b020e02f2736c85b05022242667c28b01750cae2108cce86530cac194803a980f0abc6034e61889e115404384b09cb739842428e5a9cd721840bd88969cd3238c24789129ccf244c32f88ce9ccb19644684cf9847233e2731c88d11d223ec438892512320f3c4294e6191b2123c4774e5f9286246c32e88d69cbb21f40aa88609cb7122446e495b92b609f4140885c9cb3199c5c44e178bc6385c2a28cbc975b08e45d64e558472395272bc8330fe2249c439888f021222a271dce3b10e137ae49988cf1bd621aa72ac1bf05b9394e11882e91b91394672385e298431f6440188b510b622dc084889092ab308446d895511d9393e129824d056e0232726c08508a1392e447828911ad3926117829b049907262fb81c90be137d66fa886686930d2430e4e478af207fc2bf4e4584ee0a3c41d4e4382be06920d8c5d9036139060b5824c9c7f13640da857e9c7b245c428848711f138ee0aa888c83fb07f40fc81e49c7324f432d88d49c6f227413b88829c6b06dc2bf4e339232250432e88d49c3708c470d4aeb85022baa718c91b127e) (ReplayFast.packedGroup 6 0x18e478943cb89323d5c4ef8f23085a33bc1e589b485af2dcc16b43cb9eae3c8c24c89df0c660aa47dc8f590cde388c2168be507963ed401e84b7170e36740558053045a303c25b86490c2e13645cb4fb59f720e140218ce50cc21264216808b08a218f47a788c09eaf3d642af85690aa63d5c697866f0cc210b47da8af31b862e1c042804307f624e43a48b830c913ed624c842d08ca0104330804f19a2370c31c8e3f12713d3e11c8f4e9eaf3ed46e18af3093237fc7ac8f570cc223027dac5530ad226d47da8fc5093210b47ac86610cde157c2b486270aa626d40548fc708c93f2672080429f8f33441d884b507f6015c38e840706713f162af8be519a200fc25a808b170d3d6624c898f187218c47ac855305523ee64da8fb581563e9e02a83b117c9388e2b2866d187137fe2168cee9b47196c4b04ce98b0a37fa61bc8fd1f4e0ed4763874108692ece0538dd092db167c6bc4395872a0e644b64ba78be2140420e842117430db41d14a7b90822374245884694eb0f340124a3f806e2e8240ac5530c5d0fce7778a7a8643133c53a8963064226aa10ec043143e2e9a065c8150196087425283f2902b3ee410e45b19552186a065c0cb0572020c0988bb2843b032c5e6801f057208740978814843b032c61b8fb7003e0ae406580d5010e28fc1f940cb819608746b68a3f07e616c2671c3fd097528fe15c808302622f1240ac03b02c2338a2d8c16119d222fa10ec5b1045e28fc6d1808307e6368c03785b1045e28fc10e85690ace146440a4da38b6238247db4a3f81960ae40438ac508a6388c1fc8e8e8b6328fc2d8812f015d28fe05782b9023204bc51f82d305f60d943328bf297f713044774a3f9f6e06545f94815928e367c48c87210c361e4c4f0843917f51c86260890887e7058411982fb1b45087640a80cb0572007c10e8055014a04bc59a85b10e41087606582b9003e28fc1f9821d00760e9c7da421d843a05842314a3f81960ae400f808702c22cd451f803b1f6a0e9c3434fc3830e08740d54fc19c560e1c4f24fbf85d222fa7ddc9151a5b130448340cb9a5a0ae424f80cb1f763efc3328fb69f7f0d941938323015d3ef63358a049f770bec7dcc49f1f6f242c26089189a5b0ae4063816104aa0bec4a243f38572007c5e283d907ae04c41f982f71a5a010a7dac0af1f6705840c181a8902b0ae400f855510293ec61478071048d3ebe267854709e53eb624c8bf29587022415b84a7158603624d2c27902f626945884fab8e862784398875307862a0e54184cc9f530bec337864283f723f47638fa903f52dde3a18805886a23f20fdc87303f623ac493893f1236197c210843516ee13043a18943121a2de43988d51100a311c2da839310aa128479384650ade18442bd81430a2d3ea64758fa791fa120c48d4fa5856a0aa445482bf057609bc48d862d1daf195c44788d710aa23f43f887cd025230ec2438945187a1d1c4f0866d098a27fc3498753127e31247808abf1dad2d26118824f169202240f080429f4715e42bd87ad0c15046e325811a9f43175c2e883b08f4313443a787a09d8f23f476389268f1f09ec42845938b261e3c3034f9f82e213d27cec5d91ebd3e466bd83331f2133de2a48cf696032c041284f9b90ba0a5c41f49d98a02276470c4ea98b9e3aa27ccc55315c93e5e7178e4e8ed71dac5884f95899e150c287443786de10da7c9ce9d108612144234cdf830a337a694c0a51a51276e4ed861a9df727845268efb08693e1e2dc8f869f2333c46bd4f8f86de28227c6c17b0335342e4088d0a9f17226413b887e9f13228c13b88889033039440c4d2b9996284c2f985f11a5636627c3c17d0a053dbe1178f6e9f0b06246834f6f81463dba7bec013001e116c3f04cd389ae06147a24bdf97be24ec7be892097bf2f7c669886e9f073d8c49d8f65924214d44724f639eca3d8c473496f91de25bc4874f81915e12144594f658a5e3d923bfc77f0b75256613e89589d13084c7444f6d9eda238429a891c9eff0b7c0504cf991c214ec4954a639316298a566c18915990cbe1978cf899931fec66487f69efb14dc4364f7b8a0224ba4a7c94d129e222a5c5c56117152076722881d10713de62a384cf1e752f3615c8bcc9b8b05a46e241af865e06ba510c4f90a32053c5104f77911a2e344534d7d825209ec6be4f75899e185a558ce8316562ac27b9c8ad116a1c9c45841e9884207246a78d7f188614040f4869d07321aa27b8c66516193dbe14e82689edb147429488de9ccb148c7324f6b943e010c32481df09e906e611c803b037237a416a4f69939e0f0a732c53b11c138a67328e289ecf249444680cf10e13d9629d88de9ec714c44914d3f9a7e21aa7b0c127069d30663338c189b7708dc6dd4d779aee09b27afc3330ca920de14288369ebb129c79c4f5b89a22702186c03b04060c327acc4a71a213d5e15a82ec8ed71dac6a8498f894615a43164177873605ec13f809902ee263a3a6c2b70e993d5607981349ea7133c30883ab093a1a1c2348633019a00820fdc93f124e14c447541f783f607dc2884bcf807e2f3a7a8c417082a2b7a7a7c1b305b53d3610285e09e97084c38649ed91fa23ac447887310aa27b44934f498a26080c2874f47882e10542874f458a2210642894ef59d863bd27a1c52715d13d064f589649e0f))) (q (q (ReplayFast.packedGroup 6 0x198447e48db85a63704000433b85b60b5408b833a908b0fbc41a473d8ec2278474f41c794da37a43284001800223f43288de90f8623d2000c36305a602345eb864d0d9619442da8205061e0cc401d84010bb6267c2eb896f19da2ffc00081c70e7a1304422473d9dd23bcc4aa8c0d086a0dfc26088da838f1cf43a18747137625dc348898b16f21cc44ff8933109a0afc7748ef30c5e25544678c0d0a323df432f8e8b1886228449482711e2a3bac53f8f8718923492000c0b1090e071c2b4862f04de01f461d88cf0e7a1d1c4f0812912ee1ac43498753126602e453880010cbe042c5e884cd06a20b8c6b3496f8c562e7c68981c792de1d1c4f086b10d261d4c6eb8933109a33b44678ef50ff204a462b865f0002003c085889506a22f442668f01038e3c0a62bc65f18ad375e444883911023b2c43c8c5710f525be443896f187621325ebc36305a602345f98b9f1236223c6898855059730ec4f087530e8e27fc31588eb10aa008c7cb8dd711522c54165814f05be2f5c3214f979236235c718893f18af10847e54bd78b0618ac47585650b3e249c552893109ae06140d385ff0a2125be21c843500fa25bc7798846973f18ac2378d1114f518ae2b48a0c86c70b4c3378bd707fa0bac1b1831d12360b4c5cf866f143a2f5c1fe82eb06c60c7415d893117e633fc62b8783124d04ce250862b09320e5a079c0f302653e4e0c78e90931b06fc4c64f85864e0c9401d4da5829a0b540ba8da4993f327c029830c9ecb1844770c3891715393e08c86549c7b3e4c71e4b6d89aa17445b680588aeb13541f888350ae916ce0f085b286370c6c16a4d73863600ea17cc03f007a0be40418d730b6536166c2861a9c1708cc1264ddb82c23922390c721122d12ce2368467075612ca6cac2fb1b29369e11888c0942319bc5084d9584660ab45b24d859ec63d9266dc2ad17da0bdc7e445758aea143a258c45708aa10b42584c6d8a9e06145cb4637857a128431b4c5791d6120c5528bc38b062f5c4a24b9789aa336a5a6c8f10a5e23da566c29d185926fe2e38c6c9357167c4df42ed85360bb4579840692c70ccc19a8acd007520a67c288290312258c4d58119046e09aa577c535095529c60078011149f097c3eb484f8abe3b822f5c56114f913be2778a108bcf14fc511873115ea2f0c1df446191ca213c774886c87f7179c2f58352826f0cdc32840ff95e6111c52740e181c204dc07f43f7856227ba0ebc08d118106ce02b833a811b3f343368e7504620bc40d9840703ae0fdc1fd824f08c202321fdcfcd07ee075c0d984070cda19843378e7504620bc414f83fb04a6393c230ced114e22e5a1fdc23105e204f46ea82db078e271c0a08117007e2e5c19d858100ae0f7a1fbc1b3080e16547e686611271075e0d984071f9a0bc40eb8a1f0b5202245a48d530c5213c422b41d783ae06cc2038fcd0cda2bbc2308b4d07ee06fc2d643f79f9a39d41fd83f718ae00846c2862707b52d367e684070cda19845a685ad07f6370c5f94b4d92e6166c0448e0a88c33f3411882f10c521182577cfcd03ae06cc203866d0cc219bc11882f11baa0b6c08b8aef1b4e093a577c23105b6045c14f8b4d0c4e18a41e3833b1b2a015c7788aef0c2210b42888ddb1b4e363c22b4aef889e11441fd83a083af06cc203803d03ae271a0d9c23105e22bbc7cb81b315e53f3617886430c8a08c457781d715e63e5e09e8f969ceb08c417882b7049a093c041813d138f08c417889c69b8319845f94d8584620bc4126824f027a02244e3c9c71ba9315e1788dc089df19841588fa905f6065462b82fb1f520ac433089e9143e13bc73a4c578ca20c9c1928d8506d6077411546cd8d9a315c6234fcb82521244266470789b206ec2bd41cf848e090c07381cf0e0d35c65c784e11bca091c07381cf1ae13f1e2ca8c9789a2325a7e2c1dd04593ed64b98648964b05545924f958eaa1d0461d4b0b8ec229345854da5861e369238cc59f0e313d5e01e81b70e092f263388bc89e0b2af47808f0506a53d56794841307b13cae13e8a5c9e270ebc21a4d1591d619844744a939f322a4c4934c8780f610e2549cb1f190e2a4c42a4c87982223aa549c48715260dfc21084350e861cc462388729667126415b8ac3010e321c06a80d90cde3452089c2b7045e2ccc61681131ea93ae601083da905306242a484cf1e8a3e1411b8b9910523caa711c3f904a638bc22684ba9bbb01bc043843911f9367603c84509a8f0aa45e94d0792b2123c3114cef912a20ec44d849110b2330652584ff842614942108017025213343aa87570dba1bbc5bc8af5078213fc6a74c87885a129c5618d191bba0fe425f4ac79d72233a4e1cac7183225122e4c6b101790f1e16d82d5022e351a1d7c8e906fe24920c5c18b1f2a171c0b48c450b3e25120c5ccef099e152c0b484f704662aac0c589c30c5a0f1c4d88c39190e0ebc2e48cc099df05a4622859f0cce2512550caa1017d334e02a80aa821f03d40878134981f2a9c1c28d18879712647ab8f2313be0f2c34a8c0f19a612d424c842d071e33ba669cc0f1eae3c8c24c83cb0d2a277c6e18b87071e00fc0454c0f9eae3c8c7ac8661093218cc15483cb1c4626d4055816319a606140298c690bc2341a1e5c4991eae18cc1548f230796303c1c48fb8981f3d5c7ac8dc315e6) (ReplayFast.packedGroup 6 0x315a1b1c55f06c60f2c54f8ed911712ebe7618ed510f10d8e1e58ef50abe3c8c1b184d111ea02345454a9f8c5619844aa4a8b834224cc5638913109a221c7338487187627843a98939099a19843158c2886c70f2c2af8163136218ac67f866106c529fe4268c3b110d19b6425891118762212306c661038d0b2e16589ac88e7130c62c42cb87560f2c6a641db915e20f461d8876838319840e088cd038e22aa0e0c4990cc2194458981a109fa0704653877083831f0c46741a18cda06843068baf161a22e20d0c2cb08e619b453f8459038206845458a648343183433682cb14fe319423981db0ac606844578499153e37fa5fdc83d092222ca306ca7f038211cc30688fc94ff11cc53f860d17f929fe165866d0bfe2302165cbaf14fe18344588baf0c1a0b2a5d7c47317f623b40e088fc94ff2ebc2168a7e975f2ebc3368af1175e023423988ae975f11cc0ed85630a96159428c81a11846334430688d910c223cc44b884310fa3974735828b002e295c5d781c113d933460ed854b19a22d044984cd188e622bc44881db0aca216c0ed8563115a076c2a585631f7220f40bb88b0984711cc0ed85630a9615940d0886711be2474478889d10923ee40bb8900967b01bc77c447388e6076c59e8d5d133e0cc47864b4f8c862e0c6114b418f6e22e259ec4730cda19342e088b893cf01f44f3447383b6158c47581d70862076c2b18565034219b459e847318ca27b2239c43103b6158c2b285190342223c493887308e63b1c6804b3d83b6152c49881a1124e076c2b2837f0342395a17ec041007a12ec17e4a9f953e2e0c1c74a7f894e076c0d0866d0c6226d45b480c508a2114c25a8cd08ecb3bb42c4460f82aa01a4624824700ee2e4a306c66d167a2a7a2ffc99f1aca3aa467845a797fe22021b3c8b10597130445941db8cda0b2c5a081db0b1e22e2165c1db0cda0d9c2ff864d17e6076c2d38af3034219b43b2862d0c1e12841658f3113d90b2e336862d094211bc30781db0b4e2bcc33687650342223c48d88fd10aa0b2c4f6436783b6169c579858f06ce000445c43678c1e19b431781db14fe267c3068b4f06ce3c3601d85cf13510d9e2c78a7901ee03c401b8367058229cc45c4367864e0d9a306c66d14fe267c0ed858f0c1a173c01d866d0ca20cc445c4a7f83b60684307866d0c5a169c5798a7f13da2d0e2508bf294ff19b453f862c8e8b3c34447460f83b6163c04688b886b70e441e841db8cda190432180fd0c5a0d6c02181db1fa90d6e336862f01fa010476684b507ea0d6c30780010e8a0c120d0c66d0aae167c7eb862f0c82190c07e81db06b6010c1fc83f5168606843074fd78b3e19b42ab862d0c823b347eac4290946308a7e9c23105e2354c16d80ed138d3f463288fcd864e00ea785c5591e1508ae439822b1cf221747e68bea84573b5c43286570cba196442e887110da0bec3218a7714f1074611a83610456074416a422b846a08ac0fa82d49daf2fdc76b8bf49f9b2d544384ed790e22d544394e9f8b2a3d54645412d825a3f32671c64519c6190a3fac66f05f62c0c76b8b1a8f4b1f0c3fa87a50075329e74f8ca69f9f19846274c8181063202669cf2919a611aa677c89f19de224a660c8b3115620f442d8cc111593f3621782649f93157c5724c238c82308c3214b5b899e2d6a7cfc30f184d3df600a83d29eb7020c14e824e9eab388c32449b98b2a27ec4e489b901fa1e827a9c5ab1f3d341e32e85411a0d3c0e2178f2c9aa314fc6a84ef58cde2efa779c36506d607e41154ed781f60ac45ed4ca789a216544e4864101fa010c0ef8ca69d973b2c26883df082e1b0a765c4d119293a7e2cd86411b83268c1fc8fc69b57135c54c44eb89d611526b3c4a31eb5349626884f309ea325409e8d89082e15ea2e2cbad01de39522e1c5c30b8a00ea4fac28513e9345656e8dab08321782201c51b0b6e100c2f841b380aa06ca590c927126222a44398273164133de34083770d3d2c865918b21130d2f5e11882da97ab18445e9c57b082e15fa5e5c5d31795045e08b823100ae06f416a82050e922f463088b9f8af616041f883de822f08c45e8824d049e04f416a82db022e2e7a5e8cbd104620a7c0df82d505b60cec08b8ce50076175c3e1862908ce11ac30884150b012f461188bd505d20ac409e824f06360b6c5cfc0ed01b92dde1098533032d2cf65b9866d096a2d0206ac4a7056e021c06a474d857a27ba0fdc5e511ae38c46a841f7911e10c42f281f711d625542a8874d093a0eac0108f531eaa143a0fbc88f0862179471888d7076a108424181f71e4e14642a9854510e63b1c5bb8b7915da24e42c181fa83ef120c21083b50862179471888d70046215462b87550ea61d5c36e86ef16f207dc366cec70e7d07de44788d70bca151426786cd10e633dc15a816f0b5606b40fb822c8d9b084c29f8aed0b061b324aac95511fa0f2c5f949558ad210c44aa8fa514ff12745f9495599fe2fca1b1c6291f490006169808d000219844478ced12aa236c16980010cc219b41b1808d14fe235c49f8855050e30ec76b89e111521d4c1548c5719fe345253fc95511b60b4c00086610cda195c1b18191057e3c942508bc717a6350c28c892711ae24fc47589311d8e29442418421167a2a940ab896f8b0a3eaa472c8e514a224824aac2d30002)) (q (ReplayFast.packedGroup 6 0x1904511839307ea3df46c5460f904e1f1c35085890d36138400d8a6e88e30a1403487a90419118649e88d109520ed44f6892b0162209c3f587c708e22a244448a8711ee286c7748461182a2034451817b127e18b47e78519124204241c0860f0de61bd44c58a2313e22c8c106876495172224544ce75117511c654388f708e22452543ca1b117624cc51dca2d05e626045798640945b191425b8b1a9437198449f430386062f6a4f6c93f13da1dbc0e349ed8cc224f24d6c2ab014e26b430a8a1a935b12846194987810e341246dcbaf107621d41438892902b226c373c4c111310c1646b891b10e6306c47542cd81f2077c1258304838f22e449c89370cc2071c1664473857e2052166c93911720684046866105b224cc36589291142233c46d88f5130e1b9c1668e67135a3f3c23984a110bd26b644388a1119e09c442682c1090e18bc2ae8cd8930f24e449481a11172198436588a105b2233c04688871266247c3b5886b127224a445c86610d96228446d88f505b202345bd89051a262a2a46dc8b9011a221c49c82d9119e06844998661059a1c3448f876b10d63d6442fc4c112091dae109817b0a4e09c43b542d98cc228ec18e82d88ed705544d381970b6a1b643278977061e261a386cb6b15e616ac6de46e786c6236c5b54473834213f478d80251e2e24cc12b88f511c621ac4438939042605ec3308631058233b473384210906079c1d884731df919de0d0893288e716d42c1864f0c860c3c16f870c87631e1c5bc86fd0dce11ca0f3c65f0ed5026e67683b11c3a1984308842d094220c42f281e711ae217c78d88a910e624c446089390426026c0df87ad150e322c2da814f13491786100818e88e71d0c3ab8439099a01bc6a241e78cae19dc42f8545021a26c476c826f02762dfc7a285130b6a17841c981e7127e223c43988a911fa23ac3e687f11066235c29f82130906108451687430de61c5c7768c7300d22af4239485f9512223c43988fd11d63b1c49384831a012176052846a90630ec430a82ab106228f401248378c5a329c2b74831894210b41558bb2899719843b743b1906e21740e0842d0c22210444788fd11d60ec432b88311262132c42f8927156a2a92265c42d0382223c1d888fd10aa30ec3a386b100fa23ac420887309962a32418c855143a21cc4f6828b0a8a2d044d843b1838210b4418888f10aa217454a83b1135a24c25a0c14f10010ec647e8c3b0e862de4475893f08420ec42f88ab59786230254ac1c110aa10b442088fd1062223c61d89e10ea623ac49f8421099a049426284c310661fc43e68a95126224e42dc86a9156a249c1028944956b33a45524a95838226b649c81c1128a21740e0842d0cde081450e89ec90bf157c614485d8382223c41881c1085a20dc47588fd10aa3e547cb48378382246a418c1c10c51200648d88fd187a2152314c1a112890b7616e8ab505a91176116883f106e20e2116c22d05160a1c42e422d90f20a4442b41c1885a2a541168831100218a40e08363085a068454a8b411c4e29ec22e866d045a20c454587c31bd22d3c2c1885e83832a5431481a1168210b422e822d10620b04318862f0ade08144d681c1066e0b3432f8932968318a42168a95045a20c45a08de90f86327c5458629034210b454a845d045a20c45a08de90f8624cc16683310156193420c846b08de19b41608cef0c5e2ebc2b781c119b321ac42684ff11c5327e21688f4968310b454a845d0c5206841168831066e2d3c2c189ad115e19b453d885e935b06842168a9508ba08b441882050ee31dc4326485f916a2a944564629885a2a5411688310c5234746f48b408c532a543144801865a1e9445c4629885a200431448318cc2199c3148661100322343a087a190a6246461d88fa87631464292885f100230a446f422d952a10b411686511912198433383b10c531d54312c93d11aa214c48c8c5711d10ec63a0830d8f42244a116c83108ba2a5421686110762194432a86610cce08b423580ab19ca3ac472a88be845b16d43338661004618a4312830d0bbe26b464f813b028606b47e2822d0afe01041ef430d8c4a18a433085b50cce008c029830d135b3c6c46a8a4b135906ee0dd8bd09063117454a842d0c2a184432886550cc2199c2da883104ce09bc31382a91e3626b2521c5d70bb200ea4d6c93d11aa214c446891911f6398c474848700fa290a418c6510cce10b454a845d0cda198432b8183127a2354429888d123223ec43888e9090e0a1c27f445d88ba19443308d7b126d117630889ad0c962b7c22e818510612b7e67983ad15bd11764d6864b08ba10b43308a9505820434731445d8c22189422e850e935b1dbc0e388b88f57154c3d589ac952b19a453fc651064e0c9401d87c315c222e23d0ca7f11e908160d084d10b2a33442a287a119e2329c330866f0c4a013c232809b0f5a322c09e8bd50af60f7c2f1803f07de014c10280dd1caa3aea04dc5951f8e016c04d8a951706323a027c59509a2013c66c857899e31e8466889b90c4e0e5a3d0ccd10b2a068424c842d15fa1b143308cf11bfe1e7c3d04cf189a226d411b8149015615fc2bd80531a3533462ca8d24948704a432f842118ae290c3aa87570d8228b41dc80be8cdb2334425892b11e624444708a410cd930a62698d4a984701bc75b4a419482) (q (ReplayFast.packedGroup 6 0x216c45588bb185e291455d41038c2a02a4081832d06d2050c55b8bb08207040c21680a7072e024c74c883d10ee22bc246807d15f210e432b87470dca1ac475e410388be10b40538397020602a430a88bd04ae0cb43ad82dc82071c6c41840d392ce1874295886c815707042ca894101a623ec0558485123102ae2ca81c1128202ac49780d311f6163471c893d0a46160c30d879916f2040c27b85f10b6a31544a241038b2a163449e81c1128224bc29180d311f602ac71c861b0f322de42c1894506f617cc081818f861e25f2081c5950b1a24f40e08941125e148c3cc8b790b0602ac71c85f30b6e16e42da879d0d261e444bb874f11aa108c41787ef0f96038c1a8834d0882229c0c7888d05c2040c78a418f8b6a165405588bf15ee0be40c744418b2a0cda211c293052a09f4144887110a6229c44680831d6d0dee2c685950e9e038c46a893d105e1fbc3e5837b0b6e3664262891886f716543e5882f0e9e038c46a858d127a084401a873b0b06250471c85230c361e645bc87ef0be20dec6cc89db098a108c1db8a0886f7148c30d832b8f322de46f6432786f6282217cc2df0f2225dc2ca88d50b32165c26888bf065a229c11c8163131a06fc1d08da504a62232069c595015623542c681c1128238e454a893d125e148c2c180d308de126c24b8853123219ec47482950c461e645bc8ad5128a083e2da864c81a72a54216874f0b2a13443cf8389128a25e42328fa1041d02ae54a80d30b1a16540e08d9f127a24bc3a785830156246421689410a460be43cf838911d22b542478787148e257a17cc9191282148c2378497088223a41958798815710b42c6859509a216d44a2897912fa373c193820f16d211b424d80aa841f165c268883502921602069c58d0b2a07044a08a951b3e116449e892f0a46160c47d89191bf21e645bc8995128a034c187897d090a148c504882f0fde17cc0f585f1083a13143568999174d034e2ca858d127a25042918d9f1bf21e6c37c879112ee1e645bc879313c223ec48c87ef0f961d3c07185970b06034c0988853098a171443882f90be6083c62540d38b2a250448c858d1b3e24f429187ef0f961d3c07185970b06034c2e288710cda17cc10784c5189519b62c685951b3e0be62da894112fa373c57588a681a7121421c806f067e24f429187ef01c6160c42980d311d2108456a840d098a3b6c26640d3893e034c45382f9111a3a4c0498aeb179a21c217cc2f915d621c22e2c48d160e10e4446806f1c5513de1f18a088883257c4a04337983e22fa0e0c5951f6e042e07580af0abe2a243a780e30b2a163479181c10f9624f43f7882f111a23ec48c8853090e30ec3a389e10d621a4c3a9894514de23540958625050e1fe4266849d1e3a042c261841f114e366478241c18cae2efc6fe410984721b12075c0af0abe03ac0848a951e4612646a389b51a121192084c0af01d6157c2ca858d09a210b47ae816309ee0dbc2208d47127a24bc45388e91232214c4858421073614942488099144903ae2af8f651acd02be2ca89451516070419b8595015e2a242c6858301d629bc6fe855d0a3219b40848025111a24bc47d88a710e2246447488d504e61712336cdfd08ba19b4420893d10e2246447488d509fe214a420c84114f623ba546ca8d118d03ae0e08337015e134411c8ab901d63a947c940eb8e9e16342788f0301d6175c1d389af081e0f42075cea5007637a40754ab98b1a2a2419b81c10c6618b433482c10212195c1378595015e160c78d8ced11f62354012892f114e21c447485c582f6084c241842107622b4a0e0c595151213442e28a950942070430b8ab5847222fa555cd41007529be33487b98f72193432885d71f991716057849d0b2a3c0c45f43b3898233b219bc74f0b2a22fc19685c48257246446a812910a502be26880af152a08dc4bc40f58cd22a02075c0db1ca902be544874f0b2e16342688a6f0cd202bc2ae873709460e246b382c109ee10b4042813d08ae00dc078898d066e0f4441a83b308321602057c59709a202bc4bc842d093211940a488351f421602057c5950e9e29bc334812b004a03ac55588bf1b2602bc08c8e5481d716543a780f501d6263445f412b82562352555c085094e0342537c74f14de2a562ca8fb6951b13044644a898b2a2a2411888be95132a1c2cb84d115562a245458aa7151a063e26881691e122bdc6f7818e951b17642eb857700760cc416a4a8b8b2a22fa19bc42b066e3222544c29f1cee2cd2543c595128929be24c842d187213b43cf4a1b82ea145a4f6cbfb1159271e07d8af303a6271a0cac19507fa190a41bc0831c111ea60438e08821304242508fba8cef329c0e34109927e24f43d489ed0212198468888370ced044e05382ab004a044c6e847a9927a1ea4253810913da22ec49f86610e1a3cf24dec4b515e6167471f81b517aa0f7a3d4c4a70f52344206ac2b7094e009459c80d5022202bc406cb33163d1f1e0438e248f53286c49e4765997a363c2bc470384e61484592410982120af42548703127d183e1188c0f1b5d118655c814c821324f4545893d143624f423089071e4a21b446884a913da24ac0588c150c5a313c4518519124222ec33b817b08e2209c3f5810906de24f40aa8285076a28ec47b83810c1e038c624807f163625cc37989bd16e6) (ReplayFast.packedGroup 6 0x1e644ca8aca951308d40538c2d02060ca24c7cf9711d5204626d8be90a3a31b449846838aaa2a720e2c5f10bf207140f6868288230e242ae84a307b60f5c20888108ebb08e47ba473795e60c045798171144a1b06579844d02cd13ae386823109d62bcc31c81711eaa059a275c2310d4e101c50f85a90112386c2758616891b161c4ba4209893e11920bbc88f111a215c0bb888b0412221441c887510f23c5c24685b5111621e442b8881133a19547cf8888891b14ac43a88390d8221f424686210f32265458846c190ea05ec43c86c10e6e220c6bf865d11011cde38688768d8321d432b866302a22222104c88d0b4e05dc445883910ea21e478b88570ff61ec43ea86c11112084c29e865b111e220474d8129184e371c18983110f321e6c3ce8b7914461be4349870f1bae082439b80e70d2a2be443e473785ce32847028aec84130eac29e820902ea016444346c18de2223a0bbc2c110ea21e478b885702ee223c41c88790e6e21ec00b8c191102222409484910a7e375c3aa875d0d821b7434980bd15ea09645b347378aa218cc24e85a682ef05dc43e8857110a20e443c873710f6122c44081c1111e222440cc98f10311cde1608a8910fe127439b4a89898222020bbc2c102ee128c39bc631111e1984446417790ea215c43c8f1705821cdc442883910f605dc43f84990c6618c42b78667111d1cde442817b10721cdc43d852d002e05dc43f8a17136a155c049888915ea34e436c4a7b8b723b92523c2351a42016c0df8f51065200ec6cb8b98947f2084694803a941f0acc4c34a03853a36ba4c7c6671cb234745554985893218cc50782ab1bfd25a603e867a8eb70a9c3ad482988ca1dae30889688eb7029c11b8bee8dd708bc73d467f82ca094a2f3c5b70bd239fc65b44ff897a099a1a4c877015e22f44488277069111fe154882883b7315c0ed8756815f22fc05788c10cc21dbc45c447b85222bd21d8cb370ed1076e1488017099e288c2f38c251be102be45988c108fe02bc2ae86eb130a18b2057c819117602bc33f88ab115a1dac23f88b71166130445881db148e044e250811283b722bc241883d18ae07043aa885b0e82076c6118438815f1d6c33f88ab112213fc43b8271116629ec456876b115e120c45b847f0a4a108426088b108f6076c21a8a4709420dbc42d8025117205ec10980af09a20ec42fb84f90b6a1b0a23dc8b7115a22cc46085250cfe22ac3a189e116f21d4c62b883d117e291c58985b508f513fe45988c109fe13044588985163d13fe40c88bb0cfe22ac4598a7b08fe22dc79084fe8cff19fc46048119de2134c53e476b9182261423f88b915fa22fa33fca6f117111fe33f88c10ed611fc4c282a9116618c424c88e088ff23044c2847e8e97315c456447f8ed619fc23f83cb117d11fe33f88c10ed6263c4568891148e20f445b88b11c5a0e6c23f845b0e9626541078f728ed722cc40c88c10cfe1dac2b78985187223823b5c76b115622dc45a885b0a4219fc2518a3f107a2a243188c17140609bc45c889110ee204468588bf0db628b45268f7e951326144604a3f918226143b5867f118222e43d284a30c6222e405882c1117e27ee5168a3f13f51dae460867f0ed622fa53dc65f0eb51fd61b78dfe8ed73dc445c467f918219fc45f46eb893a238233fc8b9116a29ec3758a6f0cfd1d36254874c8cff21dc45788b71166068445d851b0cc21ed440187d911562d3c32f876b0b0625cc41e81db01c6121c03e828702521d0433f84c509862a241c08d988dd722bc45b88b514f622cc0d088bb0cc21ed440187d90fea3bdc4f488ab10b620f432f81290522084c2438a890e5e1d046008439086a01ec03983790dd6161c5c94a898e2a29241a84a7b915e22d44568819117629ec544883d115e0dfc21a89e111721d4c4598c5714de22aa544c819117622b445788b5116e22cc59888b1094222bc40c88b5115a0dfc6738a470ade3c9c0898c2110ed29ee456848311651d6e3ad88be948f22cc45f88c10cc2344c470476b917622dc4608661182a22447e788b51dd21dac42d4a3d846e09b239fc4830a620dfc2c382110e7e1e145694a258466094a4f6c5310b0e054c62949858cc222fa353c1690d4d0c862c3815712e90a862a48321054125fe0a1857a91c313044584841893e30ca418c077048d20660d088be8eb7068445d474f99ee137a39dc53304262af407284f70d5233a4576471b913a14bc451467b954210e2336c919084224f20f4c51d03d11716740897e8b33197c77f44ff93da330227bc65f103111ee32f8f1e816b3c6c05a41c18cbe070222fc6191b090c9e244832688bb0644683444188f635f2211c23714790e5e32f8d50871b146c775437b845e3d6a19ac51b1f0d0c361178acc860f174458242f98c32380a05ac8691096238449580b511990b761488d0e83830a4427f4103874e127c235408f8c2a040c135814304d233cc04781c105a70cb445c41c18e9e2f52047c615020609a419a832d04d633cc191813b0286060c0c6842d0c2200fc0e0824d05f20c1c1d3846b08de127c04780e108ba0b4c4cf82dd1c5222f430f879313c20c32183c9b1071a261427c86031a39070630a810304d609a4679832d06460c3c09d8183031a0b7c07c8251060e267c0e088bd05f32f6441842dd81562f520e0c877116e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x377412a40b7927e250c701852f0c361e4c3b08975029e137c3cd86f90f2225dc3cc8b7905ca0cfc48d88330f9a1fc40a9803307c20ddc1f18c43099a14846f6810703da02dc356804b0dd2085406782970326223c0018dcd1152025412f4153928624fc2978e030c361e4c3b084df12ea053c3cc8b7913c22514172833f123620cc3e687f102a605540ab8873038a1a84210869b003a0b0c67e88fc8587108447587cd10661a8438f836f0a5e186c3cc899508620e0c1b6837300de0b0c42a8463094a0884579844f0993130403c44638572007c23181a50aaa05d42828930858714bc30d879b14a60a3c16143738982243403c849708a50b0e26480be82a724fc4a18e030a5e186c3c9876112ea053c26f87910d221e644ca894505ca246c44782fb0b22178c454815306e60db411988eb1b92093442a82ad15961a54560890c82a7053c17d85e3115210c4297861b0f2225dc3cc8b7910661f343f885b104de0ab4157887310aa054c16186a1012a1c7c12f83830326108429045b1829e0bec2f188a9086214bc19f88330f9a1fc412a806f010e16c442a86a10e3e0e0c21081c50586025452a45e3845e372a2d8c2fb029e070c0a98af310e60ab449c825501123ed22c8c94505ca24fc4a18e030a5e186c3c9876109be23f41bc888f12ea0bec47e85910a5e16c22c8c14f10661fc40378255055a0abc4398cc310a9148630d850d93aa17e2255c53b09550b96172894489eb1a9c39b808708a912362c18fae85cb23044a1893f05ca249c29789391236380c33c88330fe228ec47e848514122c743c989e1091a10e42c8888f1df63a8416f8b2f1471123646b826f1c960a5411882f1049e21540418ce285cb24e448d8e030cf2250c5b58afd139226e447e82df16e6223c725848507f2322c0a78b8e8483055429e828d091a1a9435087090d363a24172420389b22b0a100c4d1040107ee728857882e71574506409b89a231a42ca81fa809f013c04d855d127213440b9820189ea07ee27983871d9505ce04d8a871271026e31486c111ae013c04d84a3124e080449888730a4207ec4478155127e24e44a2821302e61da43ba8b2318fe160c1b780af040622a458882050b6a18442574203846a080c324844f1e1e0bd430881bf059e2f542f14203896e2bcc179820282e721cc49381fb111e0804498809b009e1b0446b8939128a24fc14281550dc627fc5bb817502f602bc4548a3b02e612dc579863d040706dc5c84173894605cc16f8b7304820e14037845682e708d4324859d02e61a8c3088e9081372514377809b10e6249c0fd888f02aa013c10188010952143405746ef8402246c47e8927126221cc0fd888f009e25140d0893f040623043a284a90a1a235c37782ab15122fca377c8730426249c290888f02aa20cc3e687f11152395c0bd89a70702065c23886db0dc21d844fa86f9164610cc2f3450d840207ec4478e1f1e5e2f0c1878b2084070a1414588d70e9a2152100c629127208043a480ae8403251449c84d5009e154430a8201031a3d1405781bf148e2604194420184061854027893909aa07ec36089450dde154405781bf040218ec5b98f0f00b615ec1c2814d081e14343af4203927213540fd888f10e61b0446b8285009e1544493815517e60eac24e8a6b0a26174c400885d04051bbe6088bf28d83013c360874d12891b0643981fb111e2154145892702aa24e44a28b81100107ee4a2808d015d048e55b86e0813707ec4a2404f97e6048c250809b11fa10b4619804e860b195c4a28c3f03f70684718404f91520094091809b11fa2034447842d094223ac43989450342387449f893911ae14fc10981fb126202bc51d8205009e249a102c17b04e605543818c6683f724e405781f789aa07be21689f283af13544f9409b928a048c21881a1127e24e425081ef194e075c027ccd10a8a013c04d846483df10c448d88eb09063b1c21a81a1127e246c0918e1d11ae23ac493873f08623b1c439853f1c62120c41987cd0fe21d0c4f08b790ea607ec18285850bce24c468081f6824723ac48d887310aa124436088fd024625140d0866f127e24e4653853f0842249c7638a5113c6311a091c6c110e618a442a88d70522246c09488fd11d6005c24888330f9a1fc449f89390a7e10844a28205124e3b1c623872d0e6a1bbc3b089e10d621b8c349878713da048c56980bf1cde2bd45b381fb00da07bc2068c588d832f94548849910e623ac42a8017123612441c986c106de261449889b50a5a024c1df87350d622b4c46b8a810cde2512569c129052202f24c2ca91085a2612360ca91085a1b044c2c237130624e2360ca91130a1b04314856e8d8312646e1842d08a61b044a24a91952210b449c8109015d2a465f28aeb10e62a4442a88a904fe23ac00b8ad31b8612d44a24ad3872610b424c891b11d62154248836f07f20efc5c3873500de1ac45694aeb97ca21cc5488855115209fc216849911d6005c48d8491072618a449f842107821cd4358838f08a601bc569c0bb159b024c2334abd8ec608d40df8ac317aa2af2561c57b0afe105c1ef4abd979e0ca22f1cbe30bc5080616a83c706760804288432986520b5255cc2df1855258e4b18cb2956f1be462b4aa1919e238c4898c5710992a7662b8848930f0adc2538ac3130d2a5624881c09517) (ReplayFast.packedGroup 6 0x202c05f87f2825b18744e68c60813731a47a9859509e6325404d83ed0f5a2bcc741402f805e04b4668881a825b07d4413812d0452201c182c65f102d08a609681f5104e08a41e1882a845300bc182412d805e08a44158305100e0d2c1428279025a1fea1a5c22910560d2c0468802869700bc114882b060a201c0fa88270a66136c26a819100c2018c6648a230dba1c5c3c38ee70bf2332c16f85830b6a192428788450af10c166b18b81142209bc15e880f102e1fec25c87f2845307d4413853309b6064403080630452201c182834b0c3a1e643ce8b7914461a4c2fc8ccb1992160c1b9864286970a5c140828d0fe61ffc3fd883705f62c6a182c229100e09963328832845307d44138533005e1354030805d00c60a4c6d183e30f320b7c5bc8a230bf2332c0cd85830b6a05d42bc8649108a14520fac02f032207d4331883283eb13542df858f0af615e430386050b2607d41f5822903ef27e45e4402f805e07dc415402f905e00bc13784d505260a5c140828d100e1fcc3ff87fb05f629dc117824d134204f40c682650a121c120fbc82f005e07dc3fd8305025b1ffc40b834b100e0a44096434b85f62e047d4866f1c12338c07d8b44860b09fc13c87f3100e29dc4b98fa883ef205c017827305161ffc096c7f3135a031e2608812817f35b4409402f805e0c1441585511016205c2418477101e204c0fb8802805f0c144158551101600a40158045008e0124013812d1e6614640c8802f19921b843998cd506fe203c4178803017e28ea017c305105615444058029005601140238049004e04b4799851900c20174017817503361b843998cd506fe203c41789fb017f1984000402f860a20ac2a8880b0a96209c014802b008a011c0248027025a3ccc28c84d500ba018c01786e10dba1ccc3c38cd507820dfc1c9880f0a2e16d46658657018d00be182882b0aa2152c4138029005601140238049004e04b479985190322018402e819b18c200bc21d814f017e094a017c2df087614642a8880b029e00bc3ff854b104e018402e805f017e094415882b70c4e201c3f983830e6a1ac434980bd04b20d2a1c1c80b19aa0dfc40780c793f620ba05fc80b029e00bc26a806100ba017c031806f018e33541e0837f09ba0e4c407851701aa16d43f985f513a602fa063c06f00ba017c396873513c21ac405f87f3010e3144407402f80c2017402f8063045e2b64675829f005e0b7c187811904a2024c132839307821cd43588693017a0d2c3f98807018e2e14540430587061e645118304870700a40158045008e0124013812d1e66337432b876f10650c16014802b008a011c0248027025a3ccc28c819100c20174664819b18c205d40a78383060a18843cc87310836209c21d825305be0fea21dc2311005106e28c84d500ba018c2df854d0a2e323440543fb87c6201c17d882e860b1864119825304a20b7c4c183051016153441383e3100e0abc3f98e3d090201e21f1c65b1b46291477343838a3204b40c88cc9046601bc28c8c6100ba04b40c88cc9005200ac02280470092009c799805f070618843c9879b0ec2278452980bf0fe6021c40783e309ba10ea1f1c51900c2018c557880b0a9a209c29083c38cb2205a1c1c383101e121440b43838706135403c86168707120423a880f010e1fca1b9c05f05be0bec1fd8806825b04b42a3880b0a8a20ac28c83730ff60a341c1880b078620aa1b9c12d0a8a20ac2a3880b0a320dcc1c183c388de11f4182846510250dce2a2882b052e0dcc3f943839056018402e80630c421e645118731033631841e18175029e0dbc02c8c8b12890dce096854510560a4c14088070ffe08bc4d0818d04cb13542ea8516825b151c40585450a3213541c9850b04ca1fec4158233025909961c9882b051a09942478816825b146409687fb051a0994182861684cb017403183c1139e1882096c51900ba018c132830507821cc43cc862104de0a5c1408c5f0fe61ffc043812c860b122423e8079101d0b0e408852f127d071626a8d1e8327246c24288fc82a71e64568400197e6000402783cb12890006314893f0002246c027819111fa054c15f819312622fcc79c89270a3625144aa89ef060a23ac76388d7090610845288aa50e7e25ba0c9c04f02a60afc0008d4282a721540a98001009e3e9431941538c520004027855f0ad223ac61b8755131e0aec4f7894480033eb4027800112aa2512000c153009e2514337893916060004460415388de054c3aa8741168612b44a2804f06c63b1c40241539236054c2508bf082a721544a281a1131d047e2a78dd8820f121458e879313c231cc5048eed1725033e595824d04a609bc0378a00816f18546f940319286380c49f852f0c361e4c4f0876109b62514172891b12ea137c0a7836f016e00c420d842111d6033c44782fb020e054c5f98497023d054e4a18e03127e14bc30d82e5128a1e4c4f082fb020e215464388fc823f08cc12682ad00420f4c1ed83ab0ad9033e0a789430a5e186c3c989e110661fc40aa8cfd10e608ec47580e306de14bc30d8799132a23f45f9842d092e32c42298af3096a08840458463003e0e4c6c34031928624fc297861b0f322de42f8852103da00c43c9876112ea053c3cd86f913c20cfc41987f1099a049408f8ded10aa012c3748215019e223c17d8107855e)) (q (ReplayFast.packedGroup 6 0x195c204841b101e017440d83c3104e205c32e8807105e0c54113859f1d9a10a220dc12d0092011c022802b004e00a423188270cb620cc417841b100d118e231812c881304b4150880b004a1fdc0248047008a00ac01380290812156c799805d101e118e40b843b8cba201c50c882e80bb122402e4409825a0f0c413412d825a205a1fbc61115310dce39b845507162cac512412d8542202c247812c8543012402380450056009c0148f3506e60a8440f85d110650fae110852f12c227546654373804a1fdc150881f0aaa012402380450056009c014851109aa3cd2150c3eb0542205a16cc8270cb6201c16c8832854320cc11080250fee197432c8807104e20bc1508a1907c60dcc3fd43eb804a1fdc1f5880707ee159c40b840907d6201c41983f70442018402f879d0d260d441878d65105d10261108a5d0c3e1874407846f08f2147403c881b07f7134c4e043f7904e148c403822100c2018c0cd8967061e1e644198b7912fa17da1f5c22100c2018c40183eb104e148c4b3879916f217dc2da8833063a19521f5c221004a1fdc02f806307c61fcc4178a19102e3a7459f861e87c7089c1f1439d82de382a0cdc19b0ffe08841ce43e3857210221cece19148a3a121c1c9a316e509962c7882e8337205c132819b100e1974096c221025a187a1b9c22d0fe50c5632c8827105e20cc2cf87a685b32b84401426588f21214409880f186a3a1a02ec22100ba018c1bf85351ed21882110c221100e09f43ff883305121fec14a87f30452204c186832d100508a62608816844320bc132822105f61fec13b83150ffd088601287f706e6088440b82d9104e196403080630c8619142c183fd15e6010c40780fb090a148429d852f0a4608a4405881b103e1ffc7e082770ff50dce1378049008e0114015802700520c543ff827705061fec3f982fb06d604c458d8f3485b30b643fd827703361ffa18acb5510650b6601287f7106620bc150c66b05f629647de4229804a1fdc29785231036207c102c2370541066e4198b55105d03d60b0839c817f0884721402f845e0bec6e54025804a20ac07a88070526011402380290092009c015802f00d614ac05f81f50c3902fe0cd87fb004a20ac41980bf104e20bc3318045008e00a40248027005600bc035852b0f32288c1c185ff0ffd066e012882b01ea201c1498833017e209c4178663008a011c0148049004e00ac017806b0a562bc40fa8817101e18740aec485025b1e6c37c8e8c81eb20cc05f8827105e198c012882b01ea09bc1b9828d052e1fec3f98a8505f62fe432140f5905e02fc41388331432203c40b802510561214022804700520124013802b005e01ac295806100ba18843cc8a23033605ec5aa87fe817f20bc4198045008e00a40248027005600bc0358025105614ac0308063102e196407a88070cca02fc3fd828d12ce1e645bc8a230bee0e0c2da86530ffd02fe332802510561964022804700520124013802b005e01ac295806100c60bec05f86431d1a160c36a40f5804a20ac40b8659008a011c0148049004e00ac017806b0a56018402e829301ea05740cd812d07f50576012882b05261794022804700520124013802b005e01ac0c88a230f32034a096c7fb004a20ac14988170cb2011402380290092009c015802f00d614ac0318c61029e04b40ae86c90eee0814114871716f2162c5764205902e04b440d822f008a011c0148049004e00ac74f8f34825b08bc012882b0526196402e805f19ba0f8c3cd82df14a6094c126806f053a39f43f940f5804a20ac1498045008e00a40248027005600bc035852b00c2017c0318abb0f321e740968b7914461a4c0aa8aed07060d442c583150da61dea012c045008e00a40248027005600bc0358191105e0684413852701ea202c012880f040a201c18288330cc2205c24184c1152a3a3440987f30eaa044c58f86dd0ffe0e0c3fd4205906620bc06ac2d91005009640b80f51016011402380290092009c015802f00d620bc0d088270322081401287f30982204c24c83f7152a201a012c025094e261c06a866f14c908163fd82050fe60a2c1f5420581ea202c022804700520124013802b005e01ac41781a1104e149c03084a7087611dc409842d186a1ffc10288331036198438688028877031c25380f51016011402380290092009c015802f00d620bc0d088270a4e0174031842d087633541e0836f0726320c23480c50c621984419443b8e6a1b8c1c18c350ffd0fae07a880b008a011c0148049004e00ac017806b105e0684413852700ba017c3f984910982204c24c83eb136a1cd404985c881eb011402380290092009c015802f105e06844138191102e20cc33080f50cbe201c3a684ef0fe61fec145822d08373dc479a422d80ba017c407848712d103d6417883301ea16d458940f5905e20cc3308817008a011c0148049004e00ac017806b0342209c293819119961e1c3c686dd161e1be420d8b110ffe30543f9843b101e128c53280f5045a332221dc05f00c6121c266441b82e6031a1fdc17b0ffd0fae66a87f51d150e0e022804700520124013802b005e01ac030805d04e63e32017c049008e01140158027005200bc79a4373851a0a043fd822f0ffd0d2e29b862084530b7c17d8ee7100d07d632e8816805f00bc41740bf890a123c2498479101e) (ReplayFast.packedGroup 6 0x18dc3e842299d02034c3f287750c121dcc399808f019e031c3f082650c6a08a43ee426584de0aa45384229818e1f8404780cf001a004c11441339d02034c3f287730e66031c3f0808f019e003400987d5026618ac15a87dd0453285431887df08de31ba099c08f0faa3a0406987e50eda1d843ba80cf018e1f843e981330fae0a7c5328229142a12740a787df136e1f72099c0cf018e1f840478b1f0fa21824008800f04fe097a069c7750c121b8c06387e1011e033c008800d001e034c3ea8fc90fa604cc0cc814f149e08a658f829f142a1f3a099c0cf018e1f84047826f0c5e04cc31840d38eea18243b98a53011e033c06987df04521f5c538826f04e61e0c3e94229811e033c06387e102e61f74006800f18ca3c643e887d300fa122c66740d38c121b8c04780cf018e1f84008800d187228542ab855f04de1fac3e98a7115ea0a943ed408f8fda033c3f880d304ca08a43e887ed0fe2031c3f087db011e09f414487d70faa0c14186408f8fb608a43e887ed0fe2004400987e30cba2bfc3f282d90f3226541aa87d7011e1f4c2958e80811f031c3f082a7011e21043ee85291d010d563c8833b92ee0044007825e85b3004c008865d15fe1f940638a5d0c3e18743ef846f091e146403c83fb0fb908a63f687f1019e08a416c87db0fc60c56006800f092619740948ba90c3d0c1619687d885b3033c3f880d304cb1fa42e0826484530a0c14a87d70dca1f6a069c7eb0a4608a406987d1060a257c24987e281a71fc43f585230452031c3f0830505b21f4c069828d05260a043ea87db0d1a1f5a16cc7eb05b21f7418285230022004c55180c70fc20c5411087d6862b187470c82770fb6032c3ea43058cb21f8a16cc7eb0a461f8c150c3b5091e08b44e78c1284cb1f0c7c2864e845b19642554221854e108a0cdc2970502066a067c22d0fc608a415080cf0fca099411087d5025a1fb406387e1162e1f7c03c849718ee1cdc3f742a184ca08b409687ed0fba123c60982d90e55033e132822d019e08843ea812d0fda195c06387e10022004c28289950f322b443f18b1709261f7c3e88d6d09561f72132c0cf0fd619c43f7422d819e08843ea812d0fda146429185290a5614743f587dd0fa61f940b782ad073a0bdc2d08bbc819f08843ea812d0fda195c00880130fb61fbc13287d704fa2bfc3f2822d0a32148c294852b0fd61f743e989ab0b3e05bc3098c7909f61f8c3ef836f070e1214067422d8fb604b43f682650fae09f411642658fde1f6c09687ed018e1f84008800d054209943e9852b0fe2198c3f58af50db20b664dd8e8084cb09943f282210faa1fbc0b78e4905e21f62150c7db0fda09bc14a82930fa2108c3e94265818e1f843f787db04421f5409687ed0cae0044009851d15fe141414a8293132a1f443e987991a5e2b443f184850fbd08b609687ed0cae08b2110c12d0fda1fc411085230fd6198c3f74221825a1fb432b82210fb60a24116c61d04531e644ca8e8084431fc433287ee83eb0b3c0df8eac825b04b43f7419b8fa20c343eb412d8cc21fc206ac7eb03421fba063c4c10fc501ae03587e50a3213f4008800d0fa615bc6c58ccd05161f6c3e8874d0fdd01ae3f28519002200342b185650fba1f4c6c58ccd051605543ed89b70ce631ea031c547099e0eac289813b151d0186117818919660a6c26b84bc80bf0cc45d6405d8982240a02ac51909e6252a024c05300aa0ca419d40478b1e19c432181a105d622f2022c35f030a06aa015c5530053174426a81850a210016012800519720072013c025000a003435540258452017441580250fee009c13782b5057e1fec3f9882f079608b440b402780ba20ac01287f7004e0f2c4174027902e031c403805d105600943fb880f0052202c013881b06c620ba014c05d1056009467f87f6804f0dfc022804700520124013802b00be01ac28f8061004a018c2418fab14a1031e022804700520124013802b00be01ac02e882b004a1fdc15d8833109e19a440b8f330c6a202c28f8a15101e0dfc2418b2919a90186419805d105620bc0d08827060a0354403405f804a1fdc02e882b0aa620cc40b882f0cc211cc572862f0fe61fec137822d1872031a02ec049008e01140158027005204b4799805d0a3a14bc40f882710661bc4417405d80be195c16c805f00ba07d4403405d80be200c419805d02860c7432b8817087620bc5b082eb0c860ff46c884ba80bf00a40158045008e01240138f3510060184403805f104e0d54419415d85d62f22030c029005601140238049004e04b4799822100ba05d4150806b1afe16d40a1805f104e18743ce86931dce066c40182df061e0994514405f844200a40158045008e0124013812d1e6618743ce869307d616d4419822100c2017c32a830f06a2201c18e8802825b01741108049008e01140158027005204b441383c302ba0a840358523104613444b3879916f2332c2da897e854300943fb818500b908a6114881282bb017401287f702ba061440f415d8b0604b441383c30442018403185230a1a259a096c221102e04b41508807062a203c0ae8a5c862b205c26080791e5a200a150c2a10cd620ca150c82f004a1fdc2ad859f1b622cb44fc8642825b00943fb855b0cae19744038833105e0c54113859f1d9a27e456d405d804a1fdc150880b025a))) (q (q (ReplayFast.packedGroup 6 0xb43f6800f0faa003453886ff0c12288c3ce80110fa602ec3e88e0d14321faa05dc02d0fda01ac3f380bb098218843f08535018d02ee01687ed00d61f9c23c813280231f9401687ed0a6e3332006c063005a1fb403587e7001a124c23c848f0fa21f8403c8c630fb9003601687ed0022003405d87d30a6e055450340bb80261f6c031806b0fce28643f581230fba034c047400f805a1fb43f280130fb6003400782fb025a1f442498173030e01bc05d8a530f360d2c6ca87d2830f004c3ed8011001e38245274173805a1fb424980130fb6003400787010c12294c3ce80bd0c3e0d2c706811d0cae1f4c50287ea825b004c3ed8063005a1fb4008800f010e38243eb825f143218243f5879d0cb22582009c02d0fda0044007812d0fae09f412f802d0fda1f8c32e8013025a018c03587e70dfe1824511879d02e6380422e87eb0fca1f74267896d0fdd05ce009802d0fda04b43eb827d0022003429e8af4802700b43f6806b0fce1fbc0b986090f3a004c32d87f10de21faa0b9c02d0fda04b43eb827d14e1004e031802d0fda04b43eb827d0fa6004c3e8806b0fce187c24084950fc21a543ee41338fc2123c063c0d50fb9004e00981330fd601ac3f38173030e062c2378d27018d062e01687ed025a1f5c13e8a710c121e7430f865d0fc505ce03587e70a9e2e5c3f44133805a1fb409687d704fa29c4304879d00c601ac3f3865b1b46187c70c87e508de14ec67a87dc802700b43f6812d0fae09f4031806b0fce003c009861100f2061453887010c121abc3ce845b08fa1f743f886df1eca1fac6d187e4825b04b4063c0c70fc104b601687ed0fc604b43e88295062904b661a806380c61fc2069c3ab0aaa2b72067c4cf04663c2c4d98c0680c71f7c01687ed0022003c06787d301a61f5c14080630fba092460440638fc6031c3f0806b0fce1f7c03187d5019e1f4c01687ed090a04b43f284cf0a8e26fc0b487eb151e14f432c8f8e825b1f7c01687ed090a033c3e980d30fae0a04008800f04920d2a069c0630faa033c3e980c70fc21f7c01687ed00d61f9c09681330fba1f8c24281730fca0d2c008802d0fda033c3e9800d018e1f8403187d5025a1f7c03587e702661f743f1848502e61f9429b8a07029e08bc3c9879913c2288c21c806f01a615343f58af503161fba069c06b01a61f9a0c5cd330fb505ce1d584cf1922151c2ed8cbb1e9104ce06387e1019e1f4c03187d5025a1f7c01687ed00d61f9c008800d091215046048a070fc61e4c0a7812313c21fac21a8a5106de355c3f2412d805a1fb40cd829306461f6a031c0cf0fa6031c3f0802d0fda01ac3f3828d00c632a453840638fc6033c3e9802d0fda0a343ef86090f3a30243ee86fb13c2031c3f0806b0fce12141a584350fca0dbc03140cf818e1f843ef802d0fda01ac3f38011001a003c06787d50fc6121409687dd105a03543eb87d11c8a1af2096c7e300d61f9c09187eb0b8e26743f74123805a1fb429d82a0821b00b43f6806b0fce14642a785550fd60a843ee40d58aaa0eac24f8828819f031c3f0806b0fce033c2aa80d39ad21fa2067c7df00d61f9c01687ed001a004c3ee8489019e10d43a18731077e146429a87e5099e05bc4d840cf80d61f9c1b7837f13ca1f92016c7e3005a023e26087e0805b01ac3f3800d001e004c01687e5025a30443ee808f0fa2033c3ed80d30fa614e406a87df09160dfc1df87350d622b4c3f140d5819e1f6c04787d101a61f4c148806b0fce04b460887dd005a1f9429c8011001a126453387eb15ea048c3f140d3819e023c3e8806b0fce04b460887dd002200340078f990aa61eac6dd87d518721f5c46d87df09161af2067c06b0fce04b450e808f0fa201ac3f3812d18221f7401687e50fa6033c24c87e30fbe0f3c3ea82b113861fac3f4876f1525033e03587e7025a30443ee802d0fca14e404787d114be1f541458ccd0db61d8406787d7054a285469e87de819f00b403587e7025a30443ee87e50a72023c3e8828b199a0cec36c408f80d61f9c0968c110fba00b43f28011001a003c4d684a1163e1f5c3ea80cf0fa609cc04740cf8aa63b7a047c53902aa295a016c08f04de01ac3f38545099e004400687ef03420b2c3f587d30fc604b4608802d18721f7423789b10a7e053c60983a50331023e03587e7021a1f8c2a28bc70fa2285c3ef846f17b21f74006800f011e033c3a187470e621ac406987d500fa02ec13a828b0fae11fc3e940d380d61f9c006801303161fac29f84210fa635241de40cf80d61f9c61d84350faa0dbc0c589e50fd614fc3e9408f80d61f9c2a28a170fbe04343f18bc70fa211bc5ec8011001a023c3eb80cf0e5a1cd44f086e3187610d43ea836f13ca2a3c3e9814f04fe0662067c7e300d61f9c086846f0fba15140068013077e304c1b787eb1932071a047c06b0fce04343f1846f17b2023c60989c30fd5023e03587e708fe1f4c2a28a170fbe04343f18bc70fa211bc006800f0e5a1cd44f086b1187610e456987d500de1f6c1178a690fdd01ae047806b019e1f9428d80d4819f031c3f0808f019e01ac28c8c390fbe0044006800f02e618bc31687dd04de11bc250852d0fa21f4c78c8fc90fae1af43ea406b811e033c06387e100220034740876d0eea1d8437180d30fca04cc11487d300d633346c5828b0fb6) (ReplayFast.packedGroup 6 0x2da2097cf7111810116586842d0646195c7b88b810c9211446d482df06ae0d74037804518fa0d22022cb810a3202fc5ef8f830572129402240bf89a2165463484f3071627e45618c8f03a62bca022c01f0a322c345c0894b1f86011419283db07b20e141d4803b025e061405f8be717890c9619283c50752340c77889d6864b103c26a8f2908260c940a1851487f3059c0378611088e13e43208649029e195c16f83eb9c0e18721ebc4b515e62dcc5a98f4e879f134c6bc4203896a2bcc0da8202879b0a340aa89f719b90f263088450835706ac23c8cec835718640d589468787007c1598c81141d06ae0d584d9120906ae03c8617047222c20d4c1a903b206aa1dfc27f00c907d626c81f4877b10b424c8dc30f3e12fa1d2cf3b09e60f6c1d285cb0b5d0e9627983db07ae165c64e40eb89a2157c01580eb0bf5044e52d84a11a8e30d4089439d84f62d9c6ac8710872b24d433286450c862c6c45e831d1b2215dc327439193f236e215dc2bb109d0e1e260884686ff08dc6d041fd96ba07f2063c0c70ef2162a1b5c9890cc206843b8436593f219121b1c42d19550d7e0b08e1286ab08bc501433d865a35dc539433b845e0a6c72043258ba61602191c6391c9a25ca18ac49b1a4d059e22b816715e50c1604382b3158a3a3a07ac61501e90bf627c8cad09f50be673c862316b214ec43642cd859a13e217bc55918f10b9e090819a85b7129422b42d9870a32c2165c615052a0a4c42480f510cd0ac649a888704ee2282157ce45171d0a965fa886f1d7e2292150c2e31ec10a5e25a8af313f216ac3214107821a02ea012c0cf017500360068025020d0a2e0128c02848300941204283804a00342f3427f801a009453d4275804a00343a74273804a003439d4265804a33a212ac00d004a1cf2124c00d004a0e52115c0251ae108a6012800d0b79089600680251725073e01281ce83d3009400681e8843f00340128c58843700940068efa83fb003427b41fb801a34aa0f0c00d004a16620eec0250b89068e0128588833700340128d98833300940068ea0832b00340128cb6831700941734187801a00940d14173804a00346184171801a009462e4133801a3282096c00d004a3012091c00d0d01000e0068002821b003433e40d7801a00944b540d3801a009435640cf804a003435440c9801a0094344404b801a009402540c7804a1a9201ac0250069030e01286a08183009434f40bb804a1a72047c025132501ae26088c680c7226c449865f11460684453403192223b04496402d8062249a009c0131f7e0abc705813d002608cc031802c802319ac68e801080c700fc03180dd05b622fa031c31b117d00b6157802d0c2a09340b28c06805b02ec031806b011e35b424f82af046600b423580a5049e093460380830186074c0f0817103b235d41eb836105b60c2419e89fd127102ee031806b011e004c24f82af074e02ec098804308ce03040b282548177186415788bf08ce029401d831906ca0d8410f8674811f127c6b680cb055e11946948467074e00ec59a8db3064a0e4421583db01920d8410d8d310ca901ae031849f01960abc30c806b026204bc02180bb08ca023c1d380108177004c4a2408f846600b41d583c90ada139c620406b8026018c24f82af0c3201ac1d383cd01ae036405280830076010c10d816506c20dac0fe83250c0619d2035c20900c500b624f823308d60304127401385f6018c6b6806b046600b41578a6901820bec12680cb00c635b405d82f9093e004c2358393075605a45a88a8b0c3900b606380cb055e00b431c808f00c635b405d8938818f032c0318d6d01760bec1578649046629a41268083097601041fa83f907de031c067814103f624e2067c2fb01960abc26b83ab027604f428b857f1a623d341b040c7893e0e9c1e980c3020500b617d8ef3005a1eba05dc2fb055e02ea031c0cb055e2fcc0318fb705f602ee332806b19c6190c098802c80c70abc2528087046609440318a6905ee0e1422984570c2200dc1f78c95126d023e17d8a771f6901ae3388a7719c5018e1198dc880c3127c40a401380d6004c140889b00c2372444b8485055e018c451853d0cb2023c30d406380c237240098281055e018c32b88a714d20bf44548083032a010a031c0130502225c44d848500c20abc031808f8f26278421c88a700de29a2031c0130502226c44b848500c501ae009828105f6229a031cb1d1ac21464295853d113a227c06788a280c3032c1188e6c8027032c009823110b500b61b581dd1de5004e065801310c200b42428864805b032c1158013055e00b4030887114d201bc035861b0f262784065806280d70abc1268165019629dc02188670a3214bc5a8806b10da169456d8bf280d7135c1d58a350a25018e21c886080c300b41578169049900b606582e910b5004e0658e5310b5003600687ee802336cc01d400d80261f6c031806b0fce00340088c85005a1fac33880670a8627e42148647044a2bca016c7e300d61f9c00680630022321409187dc802300342ca87e8801f14ec56a400d8fc6004c3ed8063005a1fb4006800f0fa60a5c14682810fa21f543d487d6801f00b43f6806b0fce043400787d100221f5413b87d70eb6023a008c0131b2a1f6a007c02d0fda01ac3f38283051e1f5c03087d4801b1f9400987db00c6)) (q (ReplayFast.packedGroup 6 0x18342b74063912e229c0d088a3057e216429982b710ea05544548661057a224c109806304de226c05887b3076a313444f82bb09ca1d9c3b4876113e21b8c3c2864d087a06742da807f003617cc62186990b0e030215dc53302aa084c1bc838105761b6c0ce801b0d2e1a6c086883100ee1bcc37a898b071a030c09382e301d10aee1c083790ec227d41c681068573114422780850716134c7b542b5913618b425086e685570e2c27a42a99cbe38a432b88bd053f34745c48aaa84f7170432642158cae2bc2100ce791f3507d60be831104b504161a6810506a507b6110884a83b7196401984c31886161420f8521099a07b42628129042a012c37441d5943e02140b341cb8a3a2d740e58ae28383125c6cd412b910e01f4426406d80da097208bc5d115be35ea089c89514a22272085ca4114a100ae015894481df31fc21989f480573edc089802b03ea03bc0e3810b0401044e0e387b7038216d419b802b0226076c429893d038e0754077802b0c5a19a446a812b022e277c44682b91f6e02bc128c42d0e91045e0fa80ef0c5a19a446a863303b6214c49788a7124a24f428d81c703aa00ac48c887100423edc160817b19a602bc1c981170a0a0b7c6f0877483b724940fa892f127a146c07781db0055070649281f5125e24f428d80ef005609440e0885303b712a4767862d0c6619a415b81da838324f41288fb703aa02c40e38a6f025607d40158919124a24bc28d81c111aa03bc58c82b5111a0ae42168749117d09467db80ef124a071c0158b1904de0aac154829f10a6223471d820f11f6279c3d0420f885a1a8a0fac02b01de071c0f1c4d50ba2144428783a902862e7a0eac65701de00ac3168113893a3eda077c9371f6e044c015856910e2158c49e8a6f11aa084c6fe80ef114e1544497855d124a14640ea81db015e08c430781e311f616d45888b9b134a1db426e814f13c22c020f1c23109b206fc57b89af173e15ec2f083dd1e6e374c0a641db90e2229c46a8279127a24bc0bd89250f96223471d8b7708e21b6c36c8dbf0ec229344dd897716460284123850504be1614171836d00da07720eac02b093a15a443880ef114e29bc46a82790ac624f46fe8551125e05ec2ae89250a32246442981c10b6a02bc0ea888d1c760b7461e86db11f610b438141d5822e0bbc0fa41c190a621c446a8213114e24bc4928b11134a1dd445f8e3b0d262ae408b4113805615a443880ef114e29bc46a8563127a1544497855d124a146448c8627022627a44298a490739044e438893d11aa084c453892f1c76083c4d240ef9d8a071c01581130c4e15742b181c1015e0cb41b484d91762395455e80ef03c507061178be103aa2b6412881c101f20cb45138d751ca907565f08611027a04ec675864b0b0215ec1f885b2838318441178ad904a203e46fb8ead06162d2c2eb81d516e105b61968af682271b2c45f40eb802e2b4a015c02b0cce03ac2e685cf0076194419880ae81d726a4015c02b0b6a23a448c80eb10a612440e082bb1f6e235445f897d183e189418788a70eaa09ec3a086fd1e2609743df88fa805723a4336891901d600ac49e81c1124a14c415d8fb711aa18940ed875511f62c3c5f283930a0100ae49781c701d6070442988e900561d5c5378624805700ac4388017127a24942988919092219b4511873107820e4c02c817514de11ec46a40eb81d60aec46a40eb927a23a448c87cb0cbe05b4497811311f6120c0758323124a3c4c55283498e7e27842c2875305050c8e07585b5126e05b448c81130982242c268810b1f4503ae0b6892f11d2246449e811311f61304485866d01d6076e47484830a4a197c4928f13075e2a9439f87430b0a2de41cb8faa81d723a4292833f01d62462089c1db126d03ae075811310e2079c45341db82da3edc0ed84d906461d947d38a4286470ef46e1804107de3b242bc8e470bae00ec05289b483b73edc2688ab512f105b60b6893709aa22fc0f78fb682db05b4438802b126d05b6474891911f6120c49e865f0cda14fc0b68f13075e1d0c5bc873115da0e5c1dd89370b0616d41c984d512fe01620b6c16d126d070649e80eb10e223a448c885309220aec46a81c10a8a076a0e0c91911d2124449e81c1125d0aee537893681d7157c7db8f2310a603ac47d82bb12323c844468c3b13c21d4c40c862481d703ac49b42b9850e06441da891911f6121c03e8c3b1f6e130c262867b0e8e33fc00e869305521a5c4538f01019d07a61198df2832b1684771416d89a215142e88c1d177620d45b78578820f01dc03f8106825f18543088727073616d4282857b02ea118205fc0bf025e04967b88b0d1702286411881251b522bcc0db8bb91fa60d644e38a68824b08c4586897317da02241ac8d53027a375205fc34906463dc45c08a19111e215409780bf0b06165401640bf97023dc44a1893111d635bc3cd86f90f3226543988b79051e286449f891b08421f345868657057236a457984b5098613340e181b7098a04940b6857110e602fc6238927005a0df40f480c1032905b60e18943126235bc3cc89950f2629343b0893f0f9a0e440a7816d1f62249c0168d6b0b0a07721a4cf7114320c960228bf286472e0450c8789008a254a15ccb811432146405f8f82808b10b45868f7109360c8c26c804515e612d44608e35106a) (ReplayFast.packedGroup 6 0x7544c682df059e2a9c4468085048e249479b8f6705fe24bc28e8e19171a1e440a78977141600da123c8bf037e13645cf89af128a2bdc18e81d5131a021413083f1154e223416f88d5082a0c3c0b688a70b1a02ac49e8c7100b221c40ba8f4a83ab000445f894502da229c4a08af7063a235413e89af037e13645cf8415061e098404281d50b1a02ac49e8c7100b221c40ba897b0ea107560008945117e0c7443180851282235413e830f0b06249479b81d50c0615d4497851d1c321e4c3c8876112ee138412d814f03cb05d401b41d59a3a2512042c0011c65011642a8045186a22a2022c001128a011449f8a191cbe235c42a836104fa0c0c493837d111e0d743c98a4d03aa01bc04283cd048e091453c8873029e0b7c3248af303ca24e21aec0011cbe246c1b0861d1bc614741ae893083ab08e44a2885503aa0d8a1bec0010606249c50c8e5f06c208c469d8d1905e20c141b78e2317d2378c0a7899a86070c0c1b9c2f109d50c0e00083611236167c1e788eb091e286446b827d1cbe223c30f8793149a0c0c0378c9b05cd0c0e1b180af84720752022c00110aa25142f280af00890b9e0378085143e192422684d3144213ca057c0011ca60b92022c2e5008a24e2000c001015d071e08d8a4281d7049c173408381060c0a015c867109203ac46f4001838e00ac0008b130cc219442eb8de8806f136401b436b954e2d22075c49101d509c60cd827106a63c04170802486cb02bc45e43618002250a1aec61f15de06ac24988eb01aa21520f2c2f3036e07921acc14f1915088e1448d2283cb088c0f241058426148c32e8d5b06a604140938133077d0d5e53a80d0866f11541b9838b09e23a0a130c4d9095d020613086b500da02040738f6084c31adc0678caf03e20982191c49719450c7e0bd8228863314f40ce430b84620a74196837b14e635d41344305810e383a17fc4d719bd0bf632482df18e90bbe3328db514da3f4216ec4d50ba60eb45e5850f02ea146457342c18ac2087215fc31d1ac90af63328ae0857719943dc42978cca0a5c15bc66505fd00463358db700210ad617d8bc8853306fc5ea41e3891e1084255863f0f360d1c3ac41d5896e0f5a0e6c9730c762d8a0c6c22f09aa06340df8bcb065106860ba8d7e81db03b46a94167853a28cc09bced11aa5044618c8d7281e70a64117831f06c203cc08886ea8197032c25283c30609044e18980d6815b17dc2f981cd07ca0302046cd65133e33ca01bc2391d21005e2a38389151e04fc267861707123de42a38a8f099e29f409d8825034202b400b8457155a174465240178a8e133c53e84a30226165449a80ad094610fc2a384cf14fa0e245478f65011a04ec2898037022616a409b82a5094a11bc1c98099002d04de32b83651c51044e09b8944813301e430f87910d22116c04c8386815b0e242a38a8f0276209426780ad14f900de1c48547151e04ec41284cf14fa00dc056c59f0b7e24da01bc615022606842a384cf1eca0e24547808d02762e5409e842d14fa00dc010816709460b2418f826d015a365c02988bf0b2a2d5468a41678712151c2678167074900de30a81a10712151c547813b172a04f42678a7d094a059c22b8037065222fa0d0cf650712151c547813b104a133c53e844303420e242d185fd010a3ae20d0c4431eca0e242a384cf14fa06840ea85a90042340a0d0c9450a8e04de0f189368227151c267818d09fd02361c48169151d013e2698ee0802f005c454402980961c2a00bc8a1002e126c40a4017802e20ec44d8029113e068409b8895011a134444e88a7009e2294577879b0df23dc4031889318ae228a046c1a111360234089427b92f205242bd4113913a216408988a30b82156c2c686ce8227013c45285290226108402788a511262e945be879b0df23f2a046c04f114a068444d8aef0f361be404688a3084209ea0d0c89b009e229432e88a71ee2224a014c89b00521a543734029913620ec00b8859009e229444a876f0cae068445184210052152444e8aef0f361be413dc8a71ee23f2c44941a18cc6229a089cf71114d005e0468113113a005c2ca88a6802f044c44e88a3026e225402788a50a7a13440c8846f113619642108815093620ec5f5801716b21e643988c4707820dbc1c984f305fa15c40a785d11a2e05d43fe4113822604de24b88148227013c452808d114606444538f7112b6224c6d1879b112a226c2608899156e126c41d408d914e018e331827a809f229c4548661009e06842518631056a044c031808d1ee22282046c661058202344fd813706d506860d088a90cc2226c15b804f056a044c2b784c11872226215bc8a7009e0ad403181130042226c15b84c11f72226215bc1a10821013e15b88a70226013c3308676856f227445088a705760adc08980631496216444b883b10ea3acc0aa89e68577224c53788a8856f023444842b5914e228426588a88227229c08983cb1029044e4538113112a2a7c40a4113912e0ad44498113114e0684451889b00c620ec4548c570cc21d5457287411d65044e45381a11146226c031883b0abe15a444a8a4102250ad64548a6f1141018e45382b500c6229c4508a3b1121018e03182b70c62128440a42b7914e0ad633088a880c7229c454866100c619dc44e40639122136c45388a90cc20afc0d08063056a)))) (q (q (q (ReplayFast.packedGroup 6 0x25dc32a8c1f061e097443a413f80f21d22064c87b07320e4c44080ab110e018c444804d11062214244887906c61ec443f8075027e21f203acda30f32196c28e86ed090a28241bc84c5074603ac394872300ea03241328e168733130c440413f892e2da2075c3a302461c92055c48908c20d8a026c4ad009901ee14c8de9175901364408363091221e4444865b08d222143d881a9009a21ec24786230f321e6c5bc87310df2130443f80190b6a221c05584d10af209ec3d6868480331084247865b00ca17dc105807b07321314069869b099a03ac0948cb5003101ee210865b0392019424783c1077632d4541404d8b4e01342348363091221e4444865b00f604fc0108857002a06a444283db0d1e2bd21edc17502f621d4053817f82fe11aa09fc3db093901ee2348363091221e4444865b07b6127409f404d88d20d8c24488791112196c0d487b1009a11bc311879b0f3a1be43498bff093e125c41c887d02521bb426284c3099a01ec20f819b06a20d4c18782df110e2eb443b413f8b4e122443c888910ae084c23483630cb606a423786230f3a1a4c24f817710720b24613870f061e0b7c43b8bb106d101362348363091221e4444865b07b606a40268bff0c3a11a444287991446221c055848910f2222442b821306c606a404284d110ae322c0a7813d032e15ec0ba817b148604fc663887487b70d8c1b7838910fa1214504404d8ac201341ed8ef102c613ea256c063110d1226042866515c221da13cc959075209e41e242738cbe09ca151c115054502b623a80ac83a30c5c0e8441180822ac219bc6a7066d0fce01e8f3e84e709e413942a388223a9a10dc21b0ded02b62148dea8013002405642759b5a09d20f3c52d03cd074615181d087231854232433d846a0cf2104c209070d0536244814c866f1cdc19b431b8a3a2b8a083c0410721003e32c800e800f001c083404986360122112c56107e5002e0058224838311640e044ab8aaa258a04dc4d101350ca611a8328895310b451f44a785363eca251c4d5179512862b08eee893b134c5c54323885a0c8a24cca2f077d0b6625a82d885870b0c1b044958e360ea2248cb4d06f9122e7c58396890f3e041b244819d6a0eb223fce73073511f671b82e888f739c41be44799cd20eb223bce1106c111d65d183ac88e7272c1df447192ae0df2234c95d06c5118e76b83c48313007c2aa818885131bc421441a988c20a24147883f17ee06a422344618b4e111c5fb8879052a088441c41a984422a320c4c189046e1a0c0d48d5f173911761d283c30606353c1cd445b8a46140a154c4d50a1d000600082a88563000415844478002253a152c0010549110e0008bde872b00041ca443f800212c2172c00105c910f600084b2805b00040164031800200c202ac00100a910ee0008f828867000471e442b80023d8a214c0011c51108e0008e608837000472f441580023852208c00112911026000894c87fb000470143fb80022c9a1f8c00112a50f960008da88073000401c43d9800233121ebc0010f110f36000877c8797000454d42c780020b1a164c00105910f16000886e8787000448b43bf80021f221dec00111a50ebe0008678875b000449a43a9800222921d2c00112750e760008940873700044734397800224221c3c001128d0df600088f886c70004445435b8002214218ec0010ae10c0e000892c85ff00042b542e98002248a168c0010ae50b3e000856c848f00044a542098002088471e41a1874e08220bfc3a719e628f20b4c45108aa125c6c7415188de396c1d3835a80c7018c042414d8a6a31aa08ac001176e22943c788d2814700043904085926e251404288bf14860cc472a88bf047225140428a43022a00044a280850bae22fc2e88a430662136405189250156016c6c48bad05be24bc4a085c1127a148c328865709f2053c09d816904da3dda051c14d0002251404285d1125e25042e0893d0a4622fc52183310bae16d41c98f7b132a1e640d0817f048e028c08a8150848f00044a280850ba224bc4a085c1127a148c2da83931ef626543cc88bf14860cc4359861c834300044a280850ba224bc4a085c1127a148c45f8231046a223445382771b3e18720bfc945117e02140a9c05f148505364a288bf010a290c1988bad000205fc45f8239128a02142e8892f14860cc42eb8941029a05460d088a704fa09dc46a82e91119053616f817f117e08e40a9824705a23edc0008945010a170449e85d1125e22fc52183310b6a2504235865108de195c76e81511afe1e4c4388175149a05340a7816104862232123c8bf128a021452183311ca905fe45f8239128a021452181bf1b2d054e4a280850ba224bc45f8a430662175c45381a10002251445382df010a174449789410b8224f42918a430202175c2da80a91d5e242c32b82471afe1e643ce8175132a1a4c5c289c511aa356c02580290dae30bc0bf40a38002251404285d1125e25042e0893d0a4622fc52183310bae16d413782cf114e0da41348175014602a42818eaf10a6242c4ca86570902054a167c001059e25020d0c0010b6a2504757826904da195c13781a0859f09f413b88d512e22232123c0010cae2504710861e83ab0c3c6bd416d8b7603243c040858002250445f8945037e13640b689af04c22bdc453858307e20c3c18e88d504fa) (ReplayFast.packedGroup 6 0x8bc1258118834b02b40a08201008612d401f811505e20bb40d28644843302b40a08a8d052a20f20a0c1150f8e0584056814119f6060646b829310e505ae1c282da828304543e3822f0282185c08a8043055608bc13784430f8e04ec09e80ad096a34ec0a7803f0392099c1728cf302d625cc5ea416b835608ec0078ae30596233a021c0ad022a08bc1378b2b06aa093c1268089008605ac10040ad822a0604056836483030ef408a822f04de0d6c14883c50302086459580430112093a10cc03f042a04541de835b05220f140c08af31f6a0eb210ac2f106c9083e21680f50307060c1bf41f9822a08bc137824f0c8a192404481a594f20eba0c0c301067504660c1871d04d6069408c81f90671045608a81771a5e06020e4c215085106060518a8d04fa20520bbc27912b60ef20afc5b713a1052e0e4817707162bcc4fc8648822713cc27c8519029e0faa07cc08d1271032e26280d6818b0c44089408b885a125c16c8233007a2cac0b5801f04a500f62d680f8803f00f416c8663092e10b434a84670116007c0af80cb165639242058eb11c9d022e24b842d08ce0b64332808b046625e4595816517ba052c1fd826305aa22e2045c497085a119c01e808b014a12a406e832f1171007e01e842d08ce022c00f84a9018a057c0c08219034903e60218af308a203e4324420b86fa2b8c47841bd8c2a2d9201ac477037a111c15e80348393133c5af4035806a0d920dec035073906b60de85d90af505f6281850102fa092206cc2bb075900d606c803481f72c742428aa881b309dc001888e80c3007c2b0839e806b00d406c88a2806b11dc04283a9006a11fc43a889b045a1e6c37c879916f21e4c4f084210bca082c247853b00c20a3c3d98447067e0a5c332847b099a0c9c2628eed0c9a0a2c2da81c880c311dc1d480d91f12018401a847f08fa111c4538665113608b43c989e114a2225c51682b081b322a403182b080c3111c04282eb112100d623b83a9103a0a9400f844704de00d4113856707c604ec0d64035810a111c1d4881d00c23e2444d820b054a03ec23e8495006a036444b40358752111c260803505de227a07dc6650262007c2508561056e089402183f5152e0f52030c3a91f12226c10582a5088e01840378085041e11ec242843913c21e4c58e8b170a32125444f84a1056e133c07d821c841f021422380d99ee20ac2030c2a504de01845e24035903a122c24f82a5003e0ed43d98875163a12143c987990f361d844f089950df20e3406c84cd080a107c21c807f047a095401a8de50bd21ca41bc83a30a01036658e879313c2121440e826f023a379c06c420b87fa000c32c8e9683ff08ec1468462832b03f42a18c45032a3b4a0dac4d30bf505de26785491e2104e61b982f1049e093476881028243111409d816305920dfa081c13d17ad037e1788dd514663b4409e8252819310c41e1835b087a024c3fc40b589ae27ca056c23505e2280a012c12702420092020c2f10462067a015c8cf0cba244a007c04d0b06000c0078333005601047af81ff1baa22e2020c05300ae1764383402b9f3a24da007c0c9001e000c04284590b062d5405488cf075a037c2da85df080210642098417020610a409c842d10422da423683d711c6024c0158af31d0619241ff82df08960d7c17c879d0d2602b2015c8e307ae10a41d688cf048e160c117804106023a0c6ed84491cf20be412987930f321e6c0a787611446265452986f9016a14040bb802b121d05de2148ac709ca0edc1dc84cd017a211a09cc8f5075a233c12384290866186c3c9879b0ec2278437c868b02720ed448f8475126624a4489807513b504e647a88e31226294454e88e482070eb45aa80a7186a040c47a88e30852053448f40df8b0602a460f88b88153083c3d28b55045e05dc2eb8a430c96331c7b780a904d204ec0b384d9028615fc1ef803f0272037c0e34177845e195467986a30c222f542bc813d036a0f740218e2f1d050326031808d126d003e00782d3001e335c026cb7b1209003e2c18f911ea20c1a001c8810006003c43d804d09120d8c0d488790cba146430e879112ee15545ff83ab195221d40bb849f09ae02ae2358093014a097c2ee8a1a809b000c007887b17fe35a4443400f910e0d8c24783b5091206a443c865d000613f43d88063111214ec21086230f261e6c3ce89e10df21a4c26284c317fe35ec187800f0b062d74026887d14a20c9c2668127018d013600184d51bbe018c244842d062a375a007c48f0cba14ec311879916f218fc007820b0451000e440888700c62224026888306c6122443c80ab1b461e6c37c87990e622de4442851d0f62000c00c85b50192024c12e40c9910e018c444804d11060d8c24488790156368c4408003098221fc3c989e114a221f403c879b0df20ed4233849b1bad000e1cc80c90b6a000a064c881110e018c444804d11060d8c24488790156368c3cc8995110a147428084c10191000e43b8881110e018c444804d11060d8c24488790156368c3c889770f32265432d88850a3a1ec42db85b9098a130460f80d3027e032443a887d0a0a0964376848514120de40368002873322044438063111201344418363091221e40558da30f322654442851d0982032428085b504bb0d8c443806311120134441848910f202ac6d1879110ee)) (q (ReplayFast.packedGroup 6 0x7ba025cced007a13243ae404589a2165432482df16e60e2c22a806f022500fe57984b5036e0fcc5e983de803f235c460803d05ca167c1e7803f05ca1794033800f035200f448d8bf1085a007c3cc87910f3626544bb8a530f9a23ac4988045091e14a409484c3127213443b188a903ea01c40258313012e3c52025c04b0efe05f2038c071012a02e200fc42d0c3e11bc1eb80af003d019e17288c1007a167c0338b73015e192201fc00f111d00f601e8365007a00fc45a406b82460434082815a807f00f4455800f00d6000c01e81a9007e22e403182470c3a1e4c3b0868b19da1e6c37c8799132a1cc45bc88b711760c8404388ad016a2382043c48f003216e404340b590420b641ef8497085a136430b8149072216041c986c6810f1084043815f004900fe05a806b01a210b401f40d1807a0d9a01fc98309aa17440a481450e0a160401f8834816b22e401ec03d085a028c01e83b300f100f63a4803c81170cd44cb81f4807b0eb4035808b08b202d409f82d916e6125c3de803d0472050205ac0d1016a1d2423c40d18e92247a05ac0b50e92233a05ac0b5001e06a403587bd00061d24471843b0c3a1e4c3b0868b0f361be43cc89950e622de448989330642021c21089290032057c2dc8025804a1332056c153183d02663ce86930f361be4132858505060a8409382e31aaa0b1201cc00304de00d4142803906d1022e67684c10e922412043c585159d01ae4608bf304a224e2024c5bf04c1010e64982d680830a9c0c4402387da2dca00fc44f05720e2c2768b74801f072410a800f05e22cac25a801f1a760d9a010c4430956091a00fc00f16560bc400f82d906cd007e00782f11156003c178801f19f6010c10a8b2b096a092c45d883d11660f5c21d86230f361be43a5401f801e0bc4460400f842a010c011800f13f601040438355094a08cc19b8253060a053c09e802119f6007c57984b7096a03fc31c845306de01240d084a907be06c2024c367088606ac31187991446017c5eb81351b2603446f280151242219c6fa8318803f01040438337004608cc182802119f6110c129814f094a0d5410a80431a76192422b8d9d0356160c1b78623003e1e64465890f113a24844338df516f2288c2638ae9032e10340f8831e80430104007835513f6008457984b500920eba020c00f04c60102029c05f14863d5a020c00f042a19247da8c8f0b06166c0448021008208bc129814f02d204f41e6805100a622dc18d88b480a713642e882668083003c7da80890c92163c2c18c8f042a010c0d2806b08aa0dbc11982531306053c123801f11690086020800e803f298c271400f804624e467d80ad001e08cc0cf801f02ca2bca00fc233010e05ac32484110b59003e49c80ad19f6008c10a823b003e0084117800f04a6093c0a7829b0886014c57984b5049a0f345718c0c80a724e40568cfb0042007c117824f0536110c129814f0476003c01182150c8a192411e83cd15c6247a010c01f127202b467d802300a60084579405380d61924029845480d718541074053870a16b4010c2330cfd007e49c80ad0046022c57984b501fe1134224802100d6007c0c1402199f608bc19d86170042135c029408b927202b467d80230c8a192404c823d0115026649c806b049222e2035c939079a01bc0568cfb042a010c40a8099088601aa04cc93900460854056881519f6010c08a82330131045603783cd048e01ae311879b14a633b403580f5909a1104482409989ae155430b8099030a2f0204cc3cd0132205202bc30f1baa2302029c2cf1a0501264608231177206dc02481b307be0892011c05300462bcc2ce820280a7008c39b84b500a607e402640539272008c10a80430e6e33ec21d83d70c461e6c37c80af154222ea011c023191e09640118c8f0c92163c21d89fb042a010c69d83f10c461e4c3cc8761132a014c2118079039a03d409e813b05a20fdc26088dd121e04bc48840538046323c6c78648808319242c783af13f5008e10a893919f6192401185831226376c47188cf1a7e24ca011c8b9127202b467d8649042a08c40208d3b085a25e401184d705fe014c08c81610229014e02b8053037104567e28147034d010611889390c92160c67d80ad0876085402183f10c461e644ca8219060a010408a814f15c63c1a10cc43b07e2188c3cd8a530f261d842c1821900de0a8c12e8d8d084509765bd8078842b085412e416b810e05aa133c5811ea20f7a12ec3ad015a0974131c9bd17c109763248fb5011205a405142598c923ed46c78089087d09361aa833b004208bc24b8ca9059e340c226867e84972cac17886a70b520e2c26982cd08a9092619e832d176108f611782d912f2125c2d6801f079105a621681688433363c21f420f84a6093c0b082c6840313041cb41f9871e34620d7c4d90f29069617884071f6a166c1b58089058e058470d418388ce20242324141904206bc6f486951d55045608a8cfb04620104182813b05a236aa045c645085a022c08cc2c717b9022e67d808a822b10b469b40ad8e6e0cdc26983730112287c741864907160b32021c26f022a02b40a08201030602b40a08201022a010c16c8023023233ec137820f045e185c2698ca905fe129a08cc1410086069410c82d90046045413780ad040212d40fc811906bd08962e1857c8233) (ReplayFast.packedGroup 6 0x2bc2aa81750286216c12d870515ea083418880e3004d009600f804900c610a411d800f05e2017c52180250f82232c487892111e2227407a827d0f261e643c8879b0f3a1bb44f0899512ee1be43498435098a130c605845901ce1954123891d061e01b4047836d01d6315c040817c811f09f403689d90a0a02040478129190e0dd40cd8350804b012400f82f10462017c5218063085200940a680e51192234444988c30a5e186c07d879100de25dc6a9824f029e09bc07680e706821954466803b061e0c6c1d3858300f62d1c23640ed951a0396012801f0092018c21482f101ca039c123861b0f261d844f0843900de354c0a784e10b0601ec0d740e5804a007c0248063085208c41788ced01ea1e4c3cd876113c21be421c806f1aa6093c0a7826f01ca20541238a1318020534076805d0982241c261858700ea0a0c4ec40ed848e1382072c231001e10bc4c14025801e225c5fe800f11de007c024806311ee10a4248861b0f361be4261879d0d261e644ca8b79118a09f43dd82f100be290c11d8655061e039c4798335039609cc26280cf0da203b42c28265004a17bc07240ed82b2082a073c2f10462017c1a0803b1306039c4b9807a81cf0bc4251813b01da2632024c0491172037e117801f001e0bc4196830b01bd012600f80490cc6015c45c40319dba00c2068c8ef0cba231202bcb0905e208c40688a791c5e03c40814049923e10a400f800f126614bc67688b905e223d424080fb00de354c0a781031472160c203813d1b060cc46ea402188be008430d401f86c2003c0c9801e807b1d844778881121e219404b8910803f007c0d4803d05ca24e42c7841b001e187c3c989e111fa10d41b7804909a213cc6458559027a23047e3810517a618041c18328809306a420d861f0f26278447e891b111e30ec42a84351dda13143cc899514461d844938c0106f2230447e888f123606a420d86ed00ee1f345f884c300920884498817310e5007e1b0803d11ae246c00f8181052a012e42a822117e1007e00788fd1236064c46b82e51272163c52e879313c210d41b78dc51182003c0c988fd1236235c52e879313c2249c600879d0d26106c376806f0f9a00f4117893905e2093c14e8bf310aa012c0948c87003e24c201ec36100ae00d449c803d09a20b9400788d711fa246c4548193111e29743c989e1149a10d41b78c8b1932053c2ac80a1020a0b7c08a405786c20b9449c803d042e05dc2c785e5001e235c47e891b1152064c4398a5d0f261e644f08a23132a10d4262836f19162d6c64c814f126214642ac817b11d6281c0cb83b9040e044c283403d85ca24e4007803d06c200d42f2841b0f9a235c47e891b124e064c447835d0dda0b0c3c9807f00ee086c504818705c20e040d18ae2807b0d8446082e51272179420d800f0f9a235c47e891b124e22a40c98bf109861314161827d1e56282457c814d007a1e6c3ce838100de24c437c86931aa6039c0a7831b0346072c09e8056822b18044e44113881a05b2086c897090a226a084c8f5090a244a073c12701ce10941a9834f0e7207ac067401f8476007c18781cb03160d3a082c5950af615e409e87ad191503fe24c87b081eb2c74795849481df231424288c881a30bc432140b985ea037472a40b59e8e0f7a057c3ab1b01025e0aa80ee812b146412383ab055101c60f9822880830ef4143840907b201041ad406781ae033c060826507022592020c041078901961f38434803f08c400f403d89aa08c4178804b007a06fc1e3404b85e20632021c19b04ca17ca01ec79515ee06cc0df8bd0803f0c3406f400f801e195c00f8a3b007a018c1b288bb0cb622aa01ec41b001d007e007802b0001005e00088cb0cba243a007c03d002e003c1b284d103de028a00bc3ad001f003c46484c100f2233c3a488aa801f003c00f81a9007a010c0338389002e01c4025859509a2322c2f5860b00aa053c2bd861d0b6a290c3cc879d02022de451186930f6a22dc45988bb10b6084c7a18065032e10740bc817b005207f2038c71915f6167c57981df05ed019e021800f035200f40258ced00ce01c447084d11cca18743da879b0df21e643988b790b2a22dc45680190b6a09ea038c01f009633b401e859509a217442bd84c100f205244c140678096007c03180431175012e45c8043801e007c00181a9007a1ef4386804b0712005c021859509a2019c645860b00aa290c325814f027601c4084842d07f2017c0d584a505be0aba038c2351b2e09b2021c03d0096005c1c4801f0f7a003c00181a900e2010c308842d088a0154057814f07f2192425282df02422e3440a404380e2244c01e801f00961c3400781a9012a12d431e885f00060c8c4108de905ce010a04ac03d0712003c00f800303520bf2038c913007a007c025870d001e06a431c863b038206ac30f879b14a613241c48c7708aa1294037824901ea2052025cced009613243a440678b2a0982025cced003e1ef400781a9007a012c03380710c22111405781630c920c745b9838b09e501c6471804b003e1ef4038852919f101c600781a9003e000c0258ced091e187c3cc8b790f221e6c37c84c112ee1cc4482892900e211cc00c85b5183e19544508aa1061e126c5668f1480cf238c264870d0c72160c260890500ce000c63a81e300e31ef4499406789d2))) (q (q (ReplayFast.packedGroup 6 0x29c559826d10ce37d40ba80690a0a065c1b6823f00d50076006801503520024003801f000600a4214801c8053023400f401d80621e4c4f08c011dda284c3cc8995144629343b0824719da30ec5288c5b086a061c1bc822304362b8c0d1824103ba21a40f6805c801b003c00f802b001e23c400488f30a3a034446288ef002a06a4018879d0d261e644ca800704ae007c00188f7001a0a8417184c31ab61314014400d801e007c00a80030352001c00480310f261e645bc89950f361be447788c501a223dc47887610e621eec479851d0642021c26088ed11ea294c457801d018200340808a43183d007662185b5183d00361968235118a1a6413f850302ea0da41368093014e210c1648129017a064400e4009800e007c004890f098232a448040098012007c0038015011a06a400184290c3e1e4c4f08a130ec200dc2978321001a33b201bc915195234b2004c007001e002400f402b80c623d2004c8ef11ea130408b88ec800f005400f800f0056001c0868009090a33b2004c0ef00c610a42488e190f2225dc0d4800308de10cc1c38e5b001223cc0fa8793149a23c44778e9d115e131401b82e3171a09140a784c308b2034c35d8caf03ca097a01bce190f2225dc0fa879311ee1d841908799132a2de447787bb076a116401b85851456100c564814f01a60ddc4cc83a303ca141201bc0c100a5002626a83ab0155001e03184290352000c30f80ff0f261e643c8879d13c22de44bb8693000e091c0048eed006e232c487889d1242247426284c303ea05c4024c2e11d462e3a01bc4290c3e1e4c4f080091dda091c5268c01006e2324376843504aa06640e740378c3e1e4c1238a4d19da088c0064009848e10a430f879b0df21e644ca873116f21e4c526876111de231444b88f111e623dc01080870012187c3c8897703ea1e74349879b0df21e4c3b0812709820a8417184cd06a6130c18985ed0bde034c4ec8ac913322e82004c61f0f2225dc0fa8793149a00843cd86f90ec2130c2628053019e04cc04c84cd0a4209d41a2834700da0912003c1a900c610a430f8793149a27843b080ff000601247768c5b086a001c46588d1030e14bc11540078c3e1e4c4f08ced086a000c77685d101fe018c2628007113a248445a84c309822404026861f0f2225dc27e80710f3a1a4c3cc8b79196a00dc0cd8271018a0d0c0048b8e800f187c676879313c210d43768a4d18020de41118006809b025421540498352018c21488ef112e22bc26088ed03aa00de2e8899109aa0b740dd89f28057003c0848037002a06a400f800300621e4c3cc89e1149a26540128a131dda22e405488cf0056228448f892918b610d4123802118020de40ee40318c3e00c400b4037801e042400a81a9003e000c026802519da22e405487c5119e00ac48f8933029a2be452e852f11c604ac03f807d0f261e6450480d50ec2086c5118381048221aa010c15705c2028200ac01f00420054047859509a202041b2401580420d9401b8021002a003c1be801f011e0f0c241839b070e10cc031846f05e208c402f8a43068200ec4c689af074e0374078840f06123a5416783d0806f008400a800f06fa007c04783c309060e6c1c3843300c611bc2e884d5075602bc5b6846b0286103c184870507a603340414015804200541b2402786de0d6200ac015003e0bc4118808f0b2a01ec36240158042005406f8364802b00841b2809b003e023c031824700420e9417483030752003c1be83c3000201441de83bf05e208c402f8a430682195401d830f004e05dc1e282cf0bc2084c065839b074e038c24f81a10d0e01ec01b8015029e160c02440e3878a0ef41ad82c716ce093c59e871481972944552834903cd009e047800f004e0bc44c68161026d02a6331829e8137008400f8051011e039c1b2408f80420eb2029c4c30195014601080a280930ec4270402785660bc41188b648043008400f800f004e01242ca84d10102121a024c00f0042121c024801f0042003c01383870866018c178823100be290c1a0803b09b226344d783dd00a60e842078e0f059e0542024c01f004e003c010838701ce121a013c021001e0422010c01f001e0084013822f0092165436280a9085d01260108027117208bc00f800f05e20cb41858051027204f40b34027803e0084007802700c6165426884290092023c040809b0a32186c3cc8a2314120dbc645814f02de22ec0bb88ab112222dc686885a81c3017c5218260811f003c00f8021004e165426888af01030bc403d879480eb003c5fe404989a21744183857b028620943d68dc4804f00ac45c8ced004e0094010801f05e208c457d89510dda187c03787991aa6288c0a7816f125224cc450886b0a4605ec0cb8213119d009e0128021122622e402482f10462009c4a8806f0dd90126144801e804f0bc40f44025801e23d2010c02501be08bc00f804900c610a401380210f26278421c806f00ea1e94054863b0c7225cc129837b0276331c070407599da009406f88e0804f009406f800f115d009601288b5004a012411d800f115e22ac448801f00c610a467680f50f26278421a84c50872284c3ce86930f2225dc3cc89951446053413e88e108b2009c12388bb098622dc03a8501031e023a013c27d003e13144f08c01029a018c45d852f098613542e888ad1ad2) (ReplayFast.packedGroup 6 0xd9400f80010b2a038419682350d8a008400780b90276331c2174003800e0d94011800109a2165400f80150006003c003837d07520ef401a801b003a0e9432f83bf035a009437b807d00ee0d6c01386fb0e261e1426284c3001600cc0e1821104e20d3408e830f0622034c35d820108b2002404f83031912194432a825f007616d40bd80a5023611741e280db0581002e00383bd003e003c1be84c3098a0054001801d077e080422c801701820f845b9800a804f007c007800706fa0ef40008015000627845268435004e0282012c02305be002e00f80010b2a002a011c0070759006e1e18007800e000400f800d95f61c6407e8015001e12ec0548b82800f003c00a801f000606a4214861f0f26278400388c5086a0dbc5268001119e1654645814f0486003445540198246005a006c00d119d001e0078015003e000c0d48ced0852187c3c98a4d13c2000400c8c3b086a0dbc00d80070b2a1344645814f04860b7c4e48c8f098202b44588c97107a029c1f784bb01e203dc0e386c2800f007c00d8015000606a467684290c3e1e4c4f08019086a1bb403b8a4d146e1e644ca8a231266130c0038523098204ac48288b9014e08d4196826d156605d4435850515ea0db41dc80ea800f001c494401b802a007c00181a919da10a430f879313c2006421a836f098a29347768a370f2225dc0038001003616542688c8b00aa053c12182df05c2008c012802900162242014c4c305c213140fa8170804b187c261879313c210d4376807718761e444bb879916f2227c2608071002e32d40604023803e005400181a919da10a430f8793149a00044f08019086a0dbc0038a370036322c0a7824305c21bb403b84c51dda1e444bb88a3125607d4261821e8037187c3c989e1086a1bb403b879b0df2131461d8eed0f3a1a4c3c889770f322de449984c31252148c45081f5009204cc79a84c1099a32d41f3812d068a148200cc015001e007c00181a90852187c3c98a4d0032009400d8243029e22bc010c0011916165400f832d175a008c02d401b803e003c16f80ad115d0066000800f003e0054001800719da10a40d4861f0f261e645bc89950f361be45268a3711e623d42ca847111ee1cc4457801b171e053c63480190b6a098200cc45b003239ac2b088d880370004007801f11ea1654006c2df001701ec79640078002007c267800b000e2bea005c00b001a007c654885f12260036000801f001e16542e8801b060e32fc3d6400b802a06a4214861f0f262784005800d086a0dbc00d88ce802f1ae406b809f19c1003600f8015000606a4214861f0f2627840058001001a10d41b7801b1142187c3c989e11dda005a00dc001099e007c2ca85d10d86322a00bc61f0f26278421a84c50dda284c3c889770f322de427e893302561304261890500e2005c29e853b10d60354471401786de32d40cd81e10be61234471400d803e005400181a90852187c3c989e10016284c776879112ee293400084cf09fa136c44d8915122616542e88009060e23fc04e800d002e14645dd80b4802f187c3c889770f322de43c989e1065601c40fd400d80ca031c170878a8017003c03a88f500130004267801f001e17446488104800f1c642cf81948003007c00a800f000e000400283c306fa120c1cd8387086611bc17483bd00060e94004824700161b6c0068221014e0f141ec81550426065c0ba817e801b0c0c00183a9006a0034093807f05c6312407486f4801b003404583bf098a130c033813301ae033c39780c104ca0e041f4400b86060f0c1be838708660ef400187610016088404b83c480170c0c1be83bf075200d40018a4d1892022c3b0838d098a130c0334009874a120c1cd82e9077a010406a83ab078a110c0aa821300121b6c0cb817500b20eb2004c15516150006003801f0002001603183ac8003001c1748009003e0f0c00783bd002a000c1d2801700020f64143846306b608840514001801e007c00a8003000e0ef417483c300120e94123801706fa002c36d87130f0a028c00e83c3074a000426183bd098a0c0c01483bf0336008400280c301820d6c34d827f03c2006c11083c502aa0672014c58507023d046004021871a055c1708b56800b04a403e8c3d021619ec55f81550009002e00f800f002a000c00382e900120e94181837d0ec227841c68eed18e6002c21a401786060df41df83a9006a022c00e84c50986033c00680bb00ce27ac600400d871a27740104009803e001c1de801509fa002401c83648013007c003800f002a000c378837d00121afc37d8785001a0e941be8001077a007400b85190856110c05183cb01aa1dac064401d80fe0b8c37b401787520f0c1d284c3098a028c27e82e9077e0eb42e8807118860784021839b019e02bc1888a0a80130ef44f08eed18e610d4004800d9952028a004c2e9149a0ea4010800a800f007c00a800f0352001c0048433070e03bc104808d014e32a45a884290c3a1e4c3cc8a23007a12144788e5d10c223dc5bb848702ea1e5a004c0150352007c001800900621e4c4f08a4d001a284c7768017119623346008c73086a147412a8187039d005e00f80150352002400680070006007404680310f2627844878c3b109210d400b8c5b0dda2474509879d0d261e644ca8a2316f229344908247116a08d419684c11202)) (q (ReplayFast.packedGroup 5 0x21cc29e80fb00de133c05b8008800f000c000800517562302001c001000a246c49f83fd124e14bc0018e0900de001c07d88fc800f00040178e0905f60d54044893909b225cc7da8af303a607645e980f28007002c0c988fd124e22a4001887305020ff466e8799132a288c3c989e10ec224fc297800512361f340008a5101f630044758a090986004c1bc8855190e01cc0038931098a05ca003c9390982243403788c10002001c6a981110276128a005c0051182000409289388007001400082ad127e249c297891b07fa000c47e80fb00de369c5344003800a246c000800b1272130405f80031219002e00082fb055a135c0de80098f2a2302002c00b001a230411a8009027a24fc1fe888f03fe21cc3a8879313c20004175853d000a246c00788fd032630ec504885506de134c0e884f90262287a007c00d118208d4004813d000a003c49c400b927e000448d888f000a003410289310a46002c475804f11fa2c1c025400b927e000448d888f000a0034116879313c21304486800b10aa005651888c0801730ec47e800b1271003649c8035000a24fc1fe80010b2a134400a887311821d441f2879313c2003447e8193086a0dbc6458fc7027a0fbc5e984bb02223642006c0170019005600680b1000a13442ca888f115200d448d83fd001623f40c9861f0f2225dc3c989e10f9a1bb421a8077098613141b784f30ac223ac1b884c10031003600284d10b2a00d4454888f12360ff442a849316761e4c4f08a4d001a23f426088c100f200fc02240059272005400288c0802b24e44938015127e14bc44783fd082a1e4c52689e10ec200d448d87cd00020cfc00b88fd03263bb407d80771412061c1154017864a000200ac855127e249c297888f07fa10543cd86f90f322de43c98a4d13c200d4454891b098230ec48688fd085a005443988c1002e125c0eb87031261005e216800103ae02fa00ac91b092624fc493852f0f9a06440ed802d1182160c000833f05d6073c324814f15e606dc083400f8002322c1c58389046e27e405f8983137a323a006c07d162a053c21b8c8a801713442ca80010bd6052c05f400980020c5c69a400580020c5c0024007800200161758bac8007000416c823319b50006000801f001a00141b28003001e0df41e184830736007c1c38433002a11bc00083ad0b2a13440d68f2d053201ec6f4803b05e60bd472a80a5043a0244087846b0ac20d5a002c003001e121c00a800308de000400f800f08660e1c72d81090b2a1344796826100b60a6403d8a43081e37a41ef82f305ea029472a83ed043a0244235810f00c20d5a001c01f000e001400380030046) (q (ReplayFast.packedGroup 4 0x3400180011432000c000800b19da2fc4001800f03260044001800f000a00d4003892710e623f449c834b038a1b343c940118006003c0c98005006a000c007800716a2179431087930ec22784526868b124e223c43988fd12623bb46008b2315ae068a006c0010ce2167c00688b9000219c44e48dfb1b8227e2006cbb50001001600680f900090036000800500c60574460400580022d54002400b857e018c45c40078016001c000800d057e22e2006c00b1272001e003806317e5002e00380030145001e003800d0016156c2cf81b4801b000433882fb14b22812005c00700022864003800f127200340058007001e000402380111cb63db448d892711d623f452889e10f26188400a8034801b001c007800d1272004600082270ace19c421381f6801b002c003800f001a0d82007c0110001003644788eb11fa3b1c42a8a611261002e003800100160bbc49c400b800219c42df858f023d002617d839506c1001e001800101b200161b080038002000c3328a7e800700041fe893f1236001400588fd000e21cc29e80031c1201bc07d4003800e21cc45482810016064c1fe893f0a7a186c3c8897711fa000c26d80051236000407d8a0906de0024498817b12721e8c2688c8b09e6053c18e8a0700262154059825e8013000417d891b11fa) (ReplayFast.packedGroup 1 0x10a000c00080090009000e000800500060ad445c80010ce2015a002c001000e19943dc80050759001e1b080058006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h13 h37 h41 h45 h46 h81 h112 h122 h123 h173
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := negOk (f:=f) (i:=173) (fun eq => h173 ((endpointIff z 44 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u109 := (R u45 Z2276 45)
  have u47 := (R (R (R u45 (R (R (R Z2298 u13 13) u37 37) u41 41) 45) u46 46) u173 173)
  have u61 := (R (R (R u45 (R (R (R Z2301 u13 13) u37 37) u41 41) 45) u46 46) u173 173)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u45 Z3111 45) 57) 61)
  have u63 := (R u61 (R u57 (R u45 Z3117 45) 57) 61)
  have u53 := (R u61 (R u57 (R u45 Z3122 45) 57) 61)
  have u29 := (R u61 (R u57 (R u45 Z3124 45) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3986,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1153 71),Z1958,Z2890⟩,⟨⟨Z442,(R Z4055 u112 112),Z442,Z442⟩,Z1384,Z2233,Z3319⟩,⟨⟨Z686,Z4125,Z686,Z686⟩,Z1525,(R (R Z2615 u49 49) u59 59),Z3578⟩,⟨(R u81 Z925 81),Z1710,(R Z2752 u125 125),Z3825⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4004,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1200,Z2028,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z500,(R Z4072 u53 53),Z500,Z500⟩,Z1406,Z2259,Z3375⟩,⟨⟨Z749,Z4149,Z749,Z749⟩,Z1566,Z2651,Z3641⟩,⟨Z988,Z1763,Z2791,Z3868⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4020,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1290 u25 25),Z2145,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z554,(R (R Z4089 u29 29) u63 63),Z554,Z554⟩,Z1422,(R u47 (R u45 Z2383 45) 47),Z3434⟩,⟨⟨(R u81 (R u65 Z828 65) 81),(R Z4165 u62 62),(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1589,Z2667,Z3710⟩,⟨(R Z1054 u69 69),Z1824,Z2834,Z3925⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4037,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1347 u59 59),Z2205,Z3291⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z4107,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,Z1492,(R (R Z2563 u49 49) u58 58),Z3514⟩,⟨(R u81 Z873 81),Z1634,Z2689,Z3776⟩,⟨(R u70 Z1102 70),Z1905,Z2856,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3990,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1170,(R u47 (R u7 Z1976 7) 47),Z2908⟩,⟨⟨Z466,Z4059,Z466,Z466⟩,Z1388,Z2237,Z3328⟩,⟨⟨(R u7 Z703 7),Z4129,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1530,Z2626,Z3603⟩,⟨Z933,Z1733,(R (R Z2777 u53 53) u62 62),Z3829⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4008,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1210,(R Z2059 u112 112),Z3097⟩,⟨⟨Z519,(R Z4076 u63 63),Z519,Z519⟩,Z1410,Z2269,Z3382⟩,⟨⟨Z758,(R Z4153 u53 53),Z758,Z758⟩,Z1571,Z2655,Z3651⟩,⟨Z1001,Z1778,Z2796,Z3899⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4025,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1300,Z2156,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z558,(R Z4094 u112 112),Z558,Z558⟩,Z1427,(R u47 Z2444 47),Z3454⟩,⟨(R u81 (R u65 Z835 65) 81),Z1607,Z2677,Z3716⟩,⟨(R u6 Z1073 6),Z1828,Z2838,Z3933⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4042,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1371 u123 123),(R Z2220 u123 123),Z3297⟩,⟨⟨(R (R Z656 u13 13) u46 46),(R Z4111 u62 62),(R (R Z656 u13 13) u46 46),(R (R Z656 u13 13) u46 46)⟩,Z1508,Z2573,Z3550⟩,⟨(R u81 Z880 81),Z1638,Z2693,Z3783⟩,⟨(R u7 Z1116 7),(R (R Z1926 u37 37) u46 46),Z2862,(R Z3969 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1178,(R u71 Z1991 71),(R u121 Z2942 121)⟩,⟨⟨(R (R Z472 u66 66) u73 73),(R Z4063 u29 29),(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1392,Z2241,Z3337⟩,⟨⟨(R u71 Z717 71),(R Z4141 u112 112),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1539,(R Z2642 u123 123),Z3614⟩,⟨Z951,(R (R Z1744 u66 66) u97 97),Z2782,Z3858⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4012 u62 62),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u121 Z1249 121),Z2117,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z527,(R Z4080 u29 29),Z527,Z527⟩,Z1414,(R Z2274 u112 112),Z3388⟩,⟨⟨Z777,(R Z4157 u63 63),Z777,Z777⟩,Z1576,Z2659,Z3656⟩,⟨Z1034,(R (R Z1795 u67 67) u97 97),Z2804,Z3907⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4029,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1319 u122 122),(R Z2166 u122 122),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z575,Z4098,Z575,Z575⟩,Z1462,(R u121 Z2519 121),Z3488⟩,⟨Z856,Z1612,Z2681,Z3756⟩,⟨(R u70 Z1086 70),Z1846,Z2843,Z3943⟩⟩,⟨⟨⟨Z424,(R Z4046 u62 62),Z424,Z424⟩,Z1376,Z2224,Z3305⟩,⟨⟨(R u70 Z668 70),Z4116,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1514,Z2586,Z3566⟩,⟨Z889,Z1695,Z2698,Z3789⟩,⟨(R u7 Z1129 7),(R u70 Z1941 70),Z2880,(R Z3977 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z162,(R Z4000 u112 112),Z162,Z162⟩,Z1190,(R u71 Z2003 71),Z3052⟩,⟨⟨Z484,Z4067,Z484,Z484⟩,Z1402,Z2252,Z3352⟩,⟨⟨(R u71 Z729 71),(R (R Z4145 u62 62) u112 112),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1562,Z2647,Z3619⟩,⟨Z975,Z1752,Z2786,Z3862⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4016,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 (R u81 Z1260 81) 121),(R (R (R Z2140 u41 41) u46 46) u58 58),Z3198⟩,⟨⟨Z550,(R (R Z4085 u29 29) u53 53),Z550,Z550⟩,Z1418,(R (R Z2376 u109 109) u112 112),Z3424⟩,⟨⟨(R Z791 u112 112),(R (R Z4161 u53 53) u63 63),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1584,Z2663,Z3689⟩,⟨(R u81 Z1041 81),Z1803,Z2813,Z3915⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4033,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1339,Z2170,Z3281⟩,⟨⟨Z579,Z4102,Z579,Z579⟩,(R Z1478 u125 125),(R u121 (R u81 Z2532 81) 121),Z3508⟩,⟨(R Z866 u17 17),Z1620,Z2685,Z3762⟩,⟨(R u70 Z1095 70),Z1850,Z2847,(R Z3951 u29 29)⟩⟩,⟨⟨⟨Z433,Z4050,Z433,Z433⟩,Z1380,Z2229,(R Z3315 u112 112)⟩,⟨⟨(R u70 Z676 70),Z4120,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1519,(R Z2592 u122 122),Z3572⟩,⟨Z905,Z1701,(R Z2747 u125 125),Z3816⟩,⟨(R u71 Z1144 71),(R u70 Z1949 70),Z2885,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z3987 u29 29),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u71 Z1155 71),(R u7 Z1965 7),Z2896⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,Z1385,Z2234,Z3320⟩,⟨⟨(R u7 Z691 7),Z4126,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1526,(R (R Z2616 u49 49) u59 59),Z3579⟩,⟨(R u81 Z926 81),Z1715,Z2753,Z3826⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4005 u53 53),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1202,Z2033,(R Z3078 u58 58)⟩,⟨⟨Z506,Z4073,Z506,Z506⟩,Z1407,Z2263,Z3376⟩,⟨⟨Z751,Z4150,Z751,Z751⟩,Z1567,Z2652,Z3642⟩,⟨Z992,Z1768,Z2792,Z3875⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4021,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R (R Z1291 u25 25) u58 58),Z2147,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,Z1423,(R u47 (R u45 Z2384 45) 47),Z3436⟩,⟨⟨(R u81 (R u65 Z830 65) 81),(R Z4166 u63 63),(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1590,Z2674,Z3712⟩,⟨Z1057,Z1825,Z2835,Z3927⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4038,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1354,Z2211,Z3292⟩,⟨⟨Z633,(R Z4108 u53 53),Z633,Z633⟩,Z1493,(R Z2564 u49 49),Z3515⟩,⟨(R u81 Z875 81),Z1635,Z2690,Z3778⟩,⟨(R u70 Z1103 70),(R u6 Z1918 6),Z2857,(R Z3963 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3991,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1172,(R u7 Z1977 7),Z2909⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4060,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1389,Z2238,Z3331⟩,⟨⟨(R u47 (R u7 Z704 7) 47),(R Z4130 u62 62),(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1531,Z2630,Z3611⟩,⟨(R u81 Z937 81),Z1736,(R (R Z2778 u53 53) u62 62),Z3830⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4009,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1212,(R Z2061 u112 112),Z3098⟩,⟨⟨(R (R Z521 u67 67) u73 73),(R Z4077 u29 29),(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1411,(R Z2270 u112 112),Z3384⟩,⟨⟨Z760,Z4154,Z760,Z760⟩,Z1572,Z2656,Z3652⟩,⟨Z1002,Z1780,Z2797,Z3900⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4026,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1312,Z2158,Z3246⟩,⟨⟨Z560,Z4095,Z560,Z560⟩,Z1456,(R u47 Z2445 47),Z3456⟩,⟨(R u81 (R u65 Z837 65) 81),Z1608,Z2678,Z3721⟩,⟨(R u6 Z1074 6),Z1829,Z2839,(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4043 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1372 u123 123),(R (R Z2221 u111 111) u123 123),Z3299⟩,⟨⟨(R u70 Z661 70),(R Z4112 u63 63),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1511,Z2577,Z3551⟩,⟨Z882,Z1639,Z2694,Z3784⟩,⟨(R u7 Z1118 7),(R u70 Z1935 70),Z2863,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3995,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1181,(R u71 Z1994 71),(R u121 Z2943 121)⟩,⟨⟨Z474,Z4064,Z474,Z474⟩,Z1393,Z2242,Z3339⟩,⟨⟨(R u71 Z720 71),(R (R Z4142 u53 53) u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1540,(R Z2644 u123 123),Z3615⟩,⟨Z952,Z1746,Z2783,Z3859⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4013 u63 63),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u121 (R u81 Z1251 81) 121),Z2132,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z529,(R (R Z4082 u29 29) u112 112),Z529,Z529⟩,Z1415,(R Z2275 u112 112),Z3390⟩,⟨⟨(R Z787 u112 112),(R Z4158 u53 53),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1578,Z2660,Z3658⟩,⟨(R u81 Z1035 81),(R (R Z1798 u67 67) u97 97),Z2805,Z3909⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4030 u62 62),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1320 u122 122),(R Z2167 u122 122),(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z576,Z4099,Z576,Z576⟩,Z1466,(R u121 (R u81 Z2523 81) 121),Z3491⟩,⟨Z858,Z1613,Z2682,Z3759⟩,⟨(R u70 Z1089 70),Z1847,Z2844,Z3945⟩⟩,⟨⟨⟨Z425,(R Z4047 u63 63),Z425,Z425⟩,Z1377,Z2225,Z3308⟩,⟨⟨(R u70 Z670 70),Z4117,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,(R Z2588 u122 122),Z3568⟩,⟨(R Z897 u66 66),Z1696,Z2699,Z3791⟩,⟨(R u7 Z1130 7),(R u70 Z1944 70),Z2881,Z3979⟩⟩⟩,⟨⟨⟨⟨Z163,Z4001,Z163,Z163⟩,Z1191,Z2011,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z486,(R Z4069 u112 112),Z486,Z486⟩,Z1403,Z2253,Z3353⟩,⟨⟨(R Z735 u111 111),(R (R Z4146 u63 63) u112 112),(R Z735 u111 111),(R Z735 u111 111)⟩,Z1563,Z2648,Z3620⟩,⟨Z976,Z1754,Z2787,Z3863⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4017,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1269,(R (R Z2141 u41 41) u58 58),Z3199⟩,⟨⟨Z551,(R Z4086 u29 29),Z551,Z551⟩,Z1419,(R (R Z2377 u109 109) u112 112),Z3425⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4162,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1585,Z2664,Z3696⟩,⟨(R u81 Z1043 81),Z1820,(R (R Z2830 u53 53) u63 63),Z3917⟩⟩,⟨⟨⟨Z315,(R Z4034 u29 29),Z315,Z315⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2194 u41 41) u59 59),Z3282⟩,⟨⟨Z609,Z4103,Z609,Z609⟩,(R Z1479 u125 125),Z2541,Z3509⟩,⟨(R Z868 u17 17),Z1624,Z2686,Z3763⟩,⟨(R u70 Z1097 70),Z1851,Z2849,Z3953⟩⟩,⟨⟨⟨Z434,Z4051,Z434,Z434⟩,Z1381,Z2230,(R Z3316 u112 112)⟩,⟨⟨(R u70 Z677 70),(R Z4121 u62 62),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1520,(R Z2593 u122 122),Z3574⟩,⟨Z907,Z1704,(R Z2748 u125 125),Z3817⟩,⟨(R u71 Z1146 71),(R u70 Z1950 70),Z2886,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3988 u29 29),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1156 71),(R u47 (R u7 Z1967 7) 47),Z2906⟩,⟨⟨Z460,Z4057,Z460,Z460⟩,Z1386,Z2235,Z3321⟩,⟨⟨(R u7 Z694 7),(R Z4127 u53 53),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1528,(R (R Z2618 u49 49) u59 59),Z3598⟩,⟨(R u81 Z928 81),Z1730,Z2765,Z3827⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4006 u53 53),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1204,Z2034,Z3095⟩,⟨⟨Z507,Z4074,Z507,Z507⟩,Z1408,Z2264,Z3378⟩,⟨⟨Z752,(R Z4151 u62 62),Z752,Z752⟩,Z1569,Z2653,Z3644⟩,⟨Z998,Z1772,Z2793,Z3881⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4022,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1292 u25 25) u58 58),Z2148,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,Z1424,(R u47 (R u45 Z2386 45) 47),Z3437⟩,⟨⟨(R u81 (R u65 Z832 65) 81),(R (R Z4167 u62 62) u63 63),(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1595,Z2675,Z3713⟩,⟨(R u6 Z1069 6),Z1826,Z2836,(R Z3929 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4040 u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1360,(R (R Z2217 u111 111) u123 123),Z3294⟩,⟨⟨(R u6 Z647 6),Z4109,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1505 u29 29) u62 62),(R (R Z2565 u49 49) u58 58),Z3545⟩,⟨(R u81 Z876 81),Z1636,Z2691,Z3780⟩,⟨Z1105,(R u6 Z1921 6),Z2859,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1174,(R u47 (R u7 Z1978 7) 47),Z2910⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R Z4061 u62 62),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1390,Z2239,Z3333⟩,⟨⟨(R u47 (R u7 Z706 7) 47),(R Z4131 u63 63),(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1533,Z2639,Z3612⟩,⟨(R u81 Z939 81),(R (R Z1741 u66 66) u97 97),Z2780,Z3831⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4010,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1213,(R u121 Z2093 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z522 u67 67) u73 73),(R Z4078 u29 29),(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1412,(R Z2271 u112 112),Z3385⟩,⟨⟨Z763,Z4155,Z763,Z763⟩,Z1573,Z2657,Z3653⟩,⟨Z1003,Z1789,Z2802,Z3903⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4027 u53 53),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1317 u122 122),Z2161,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z561,Z4096,Z561,Z561⟩,Z1457,(R Z2461 u46 46),Z3469⟩,⟨(R u81 Z840 81),Z1609,Z2679,Z3722⟩,⟨(R u6 Z1076 6),Z1835,Z2840,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4044,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1374 u123 123),(R (R Z2222 u111 111) u123 123),Z3301⟩,⟨⟨(R u70 Z664 70),Z4113,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,Z2579,Z3563⟩,⟨Z884,(R u1 Z1644 1),Z2695,Z3786⟩,⟨(R u7 Z1120 7),(R u70 Z1938 70),Z2869,Z3973⟩⟩⟩,⟨⟨⟨⟨Z141,Z3996,Z141,Z141⟩,Z1184,(R u71 Z1997 71),(R u121 Z2944 121)⟩,⟨⟨Z477,Z4065,Z477,Z477⟩,Z1394,Z2243,Z3341⟩,⟨⟨(R u71 Z723 71),(R Z4143 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1560 u29 29) u63 63),(R Z2645 u123 123),Z3616⟩,⟨Z954,Z1749,Z2784,Z3860⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4014 u63 63),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1255 121),(R (R (R Z2138 u41 41) u46 46) u58 58),(R Z3103 u123 123)⟩,⟨⟨Z537,(R Z4083 u29 29),Z537,Z537⟩,Z1416,Z2372,Z3412⟩,⟨⟨(R Z789 u112 112),(R Z4159 u53 53),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1579,Z2661,Z3660⟩,⟨(R u81 Z1037 81),Z1799,Z2806,(R Z3911 u29 29)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4031 u63 63),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1321 u122 122),(R Z2168 u122 122),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z577,(R Z4100 u62 62),Z577,Z577⟩,(R Z1476 u125 125),(R u121 Z2525 121),Z3498⟩,⟨Z860,Z1614,Z2683,Z3760⟩,⟨(R u70 Z1091 70),Z1848,Z2845,Z3947⟩⟩,⟨⟨⟨Z428,Z4048,Z428,Z428⟩,Z1378,Z2226,(R Z3311 u112 112)⟩,⟨⟨(R u70 Z673 70),(R Z4118 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,(R Z2589 u122 122),Z3569⟩,⟨Z898,Z1698,Z2729,Z3792⟩,⟨(R u71 Z1139 71),(R u70 Z1946 70),Z2882,Z3980⟩⟩⟩,⟨⟨⟨⟨Z164,Z4002,Z164,Z164⟩,Z1194,Z2019,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,Z1404,Z2257,Z3372⟩,⟨⟨Z739,Z4147,Z739,Z739⟩,Z1564,Z2649,Z3632⟩,⟨Z977,Z1758,Z2788,Z3864⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4018 u29 29),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1283,(R (R (R Z2142 u41 41) u46 46) u58 58),Z3200⟩,⟨⟨Z552,(R Z4087 u29 29),Z552,Z552⟩,Z1420,(R (R Z2378 u109 109) u112 112),Z3432⟩,⟨⟨(R u81 (R u65 Z824 65) 81),(R Z4163 u62 62),(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1586,Z2665,Z3707⟩,⟨Z1045,Z1821,(R (R Z2832 u53 53) u63 63),Z3919⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4035,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1345 u25 25) u59 59),Z2198,Z3283⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z4105 u112 112),(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R Z1480 u125 125),Z2560,Z3510⟩,⟨(R Z870 u17 17),Z1626,Z2687,Z3764⟩,⟨(R u70 Z1099 70),Z1881,Z2850,Z3955⟩⟩,⟨⟨⟨Z437,Z4052,Z437,Z437⟩,Z1382,Z2231,Z3317⟩,⟨⟨(R u70 Z679 70),(R Z4122 u63 63),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1522,Z2594,Z3575⟩,⟨Z916,Z1705,(R Z2750 u125 125),Z3823⟩,⟨(R u71 Z1150 71),(R u70 Z1951 70),Z2888,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3989,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1168,(R u7 Z1968 7),Z2907⟩,⟨⟨Z463,(R Z4058 u53 53),Z463,Z463⟩,Z1387,Z2236,Z3322⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z4128,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1529,(R Z2619 u59 59),Z3602⟩,⟨Z931,Z1731,Z2766,Z3828⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4007,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1207,Z2049,Z3096⟩,⟨⟨Z510,(R Z4075 u62 62),Z510,Z510⟩,Z1409,Z2265,Z3380⟩,⟨⟨Z755,(R Z4152 u63 63),Z755,Z755⟩,Z1570,Z2654,Z3645⟩,⟨Z1000,Z1777,Z2794,Z3895⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4024 u112 112),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1293 u25 25) u58 58),Z2150,(R Z3208 u125 125)⟩,⟨⟨Z557,Z4092,Z557,Z557⟩,Z1426,(R u47 Z2389 47),Z3439⟩,⟨(R u81 (R u65 Z834 65) 81),Z1601,Z2676,Z3715⟩,⟨(R u6 Z1071 6),Z1827,Z2837,Z3931⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4041,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1370 u123 123),(R (R Z2219 u111 111) u123 123),Z3295⟩,⟨⟨(R u6 Z650 6),Z4110,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1506 u29 29) u62 62),Z2571,Z3546⟩,⟨(R u81 Z878 81),Z1637,Z2692,Z3782⟩,⟨Z1110,(R u6 Z1924 6),Z2861,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3993,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1176,(R u71 Z1988 71),Z2911⟩,⟨⟨(R (R Z471 u66 66) u73 73),(R Z4062 u63 63),(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,Z1391,Z2240,Z3335⟩,⟨⟨(R u71 Z714 71),(R Z4140 u112 112),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,(R Z2641 u123 123),Z3613⟩,⟨(R Z949 u67 67),(R (R Z1742 u66 66) u97 97),Z2781,Z3854⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4011 u62 62),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u121 Z1246 121),(R (R (R Z2112 u73 73) u97 97) u109 109),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R Z526 u67 67) u73 73),(R Z4079 u29 29),(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1413,(R Z2272 u112 112),Z3386⟩,⟨⟨Z771,(R Z4156 u62 62),Z771,Z771⟩,Z1575,Z2658,Z3654⟩,⟨Z1032,(R (R Z1794 u67 67) u97 97),Z2803,Z3905⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4028,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1318 u122 122),(R Z2164 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z574,(R Z4097 u53 53),Z574,Z574⟩,Z1460,(R u121 Z2516 121),Z3472⟩,⟨Z845,Z1610,Z2680,Z3724⟩,⟨(R u6 Z1077 6),Z1839,Z2841,Z3940⟩⟩,⟨⟨⟨Z421,Z4045,Z421,Z421⟩,Z1375,Z2223,Z3303⟩,⟨⟨(R u70 Z667 70),(R Z4115 u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,Z2580,Z3564⟩,⟨Z886,Z1693,Z2696,Z3787⟩,⟨(R u7 Z1127 7),(R u70 Z1940 70),Z2875,(R Z3975 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3999 u112 112),Z161,Z161⟩,Z1187,(R u71 Z2000 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z480,Z4066,Z480,Z480⟩,Z1395,Z2251,Z3351⟩,⟨⟨(R u71 Z726 71),(R Z4144 u112 112),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1561,(R Z2646 u123 123),Z3617⟩,⟨Z973,Z1751,Z2785,Z3861⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4015,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 (R u81 Z1257 81) 121),(R (R Z2139 u41 41) u46 46),(R Z3104 u122 122)⟩,⟨⟨Z544,(R Z4084 u29 29),Z544,Z544⟩,Z1417,Z2374,Z3422⟩,⟨⟨(R Z790 u112 112),(R (R Z4160 u53 53) u62 62),(R Z790 u112 112),(R Z790 u112 112)⟩,Z1581,Z2662,Z3674⟩,⟨Z1039,Z1800,Z2812,Z3913⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4032,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1322,(R Z2169 u122 122),Z3264⟩,⟨⟨Z578,(R Z4101 u63 63),Z578,Z578⟩,(R Z1477 u125 125),(R u121 (R u81 Z2529 81) 121),Z3505⟩,⟨Z863,Z1617,Z2684,Z3761⟩,⟨(R u70 Z1093 70),Z1849,Z2846,Z3949⟩⟩,⟨⟨⟨Z431,(R Z4049 u29 29),Z431,Z431⟩,Z1379,Z2228,(R Z3314 u112 112)⟩,⟨⟨(R u70 Z674 70),Z4119,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1518,(R Z2591 u122 122),Z3570⟩,⟨Z903,Z1699,Z2730,Z3813⟩,⟨(R u71 Z1142 71),(R u70 Z1947 70),Z2884,Z3981⟩⟩⟩,⟨⟨⟨⟨Z187,Z4003,Z187,Z187⟩,Z1198,Z2025,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z496,Z4071,Z496,Z496⟩,Z1405,Z2258,Z3373⟩,⟨⟨Z743,(R Z4148 u53 53),Z743,Z743⟩,Z1565,Z2650,Z3635⟩,⟨Z986,Z1760,Z2790,Z3866⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4019,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1286,Z2144,Z3204⟩,⟨⟨Z553,(R (R Z4088 u29 29) u62 62),Z553,Z553⟩,Z1421,(R (R Z2379 u109 109) u112 112),Z3433⟩,⟨⟨(R u81 (R u65 Z826 65) 81),(R Z4164 u63 63),(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1587,Z2666,Z3708⟩,⟨(R u81 Z1048 81),Z1823,Z2833,(R Z3923 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4036,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1346 u25 25) u59 59),Z2200,Z3284⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z4106,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1481,(R (R Z2562 u49 49) u58 58),Z3512⟩,⟨(R u81 Z872 81),Z1628,Z2688,Z3775⟩,⟨(R u70 Z1100 70),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2855,Z3957⟩⟩,⟨⟨⟨Z440,Z4053,Z440,Z440⟩,Z1383,Z2232,Z3318⟩,⟨⟨Z682,(R Z4124 u112 112),Z682,Z682⟩,Z1523,Z2613,Z3577⟩,⟨(R Z919 u17 17),Z1707,(R Z2751 u125 125),Z3824⟩,⟨(R u71 Z1152 71),Z1952,Z2889,Z3985⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
