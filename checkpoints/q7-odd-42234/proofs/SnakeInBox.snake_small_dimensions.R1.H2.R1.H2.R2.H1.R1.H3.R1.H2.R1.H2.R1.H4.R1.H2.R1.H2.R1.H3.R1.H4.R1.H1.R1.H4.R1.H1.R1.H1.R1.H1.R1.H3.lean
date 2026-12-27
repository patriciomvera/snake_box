import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2223214 : Store4 := (node (node (node (node (node (lf 286725) (lf 136901614182553) (lf 130857454854342) (lf 12214255621)) (node (lf 46731190542357) (lf 1646665) (lf 958563) (lf 1187952)) (node (lf 6644129827) (lf 103367511432038939215151126) (lf 8389599345) (lf 117660227125306)) (node (lf 16040452263) (lf 9298154428528259072156) (lf 3457353) (lf 139653412798566))) (node (node (lf 565253) (lf 139100905971885) (lf 62129453998121) (lf 16912523388)) (node (lf 84023517438318590189256710) (lf 58829979607107) (lf 7852564565) (lf 125354526933016)) (node (lf 6641602578041397330052) (lf 53332287348761) (lf 3416479) (lf 16912449600)) (node (lf 93089501971846011145191444) (lf 140202833862863) (lf 3539287) (lf 93089501971846011145191444))) (node (node (lf 9887797121271134814212) (lf 860289795624386718) (lf 68727060930667) (lf 15435874311)) (node (lf 101715094462613) (lf 16040730831) (lf 16712007896) (lf 128654135607336)) (node (lf 6715398561535624495238) (lf 136903762043033) (lf 3408153) (lf 14227996756)) (node (lf 93696104730989123407855638) (lf 1013431976446263456) (lf 3359083) (lf 93696104730989123407855638))) (node (node (lf 927837191354318982) (lf 8412634141899923931268) (lf 69826572574823) (lf 12483436602)) (node (lf 6375596055) (lf 64327135043605) (lf 139104060407996) (lf 139650057355316)) (node (lf 58827831861283) (lf 51133398294605) (lf 3473717) (lf 138553095848026)) (node (lf 35737953558569) (lf 107598678058756990325784612) (lf 3375485) (lf 35737953558569)))) (node (node (node (lf 1597573) (lf 11584834534455804051482) (lf 1908841) (lf 13422362629)) (node (lf 117110136283283) (lf 99135754527523827993837576) (lf 974931) (lf 16912621692)) (node (lf 29139809902627) (lf 122609976533143) (lf 8389402689) (lf 138550948364346)) (node (lf 62126769446953) (lf 52232909938767) (lf 3342673) (lf 16643981424))) (node (node (lf 1613957) (lf 35738356244535) (lf 136904835915977) (lf 10200743943)) (node (lf 118209782210711) (lf 14027432133) (lf 8121147495) (lf 138548666662936)) (node (lf 30239321546787) (lf 53332287332377) (lf 3383707) (lf 119860189937736)) (node (lf 93091568025196665124454420) (lf 140202699579551) (lf 3342691) (lf 93091568025196665124454420))) (node (node (lf 1679517) (lf 13356277955) (lf 68726792478765) (lf 16643981319)) (node (lf 7969822186296669536392) (lf 1712209) (lf 136904768684216) (lf 100067638165556)) (node (lf 89464347826477860678582308) (lf 136904298930377) (lf 3211553) (lf 119861129461846)) (node (lf 105015777091751) (lf 6778806339) (lf 3482023) (lf 105015777091751))) (node (node (lf 1187977) (lf 56630151028807) (lf 61030076833839) (lf 13422960712)) (node (lf 12819095703) (lf 102762974708232082422267924) (lf 14093884494345342271550) (lf 116560447045686)) (node (lf 15906250925) (lf 123709890978005) (lf 3408183) (lf 128657893703776)) (node (lf 35737953542169) (lf 129757943210180) (lf 3473789) (lf 35737953542169)))) (node (node (node (lf 1335443) (lf 68723839311931) (lf 66528037642343) (lf 15033171973)) (node (lf 7822122132367603810436) (lf 128107132035271) (lf 679987) (lf 98966247473176)) (node (lf 55528894308389) (lf 999917878962077846) (lf 3162371) (lf 14362001472)) (node (lf 3959857203) (lf 69825364451359) (lf 3473749) (lf 139654620758136))) (node (node (lf 581639) (lf 34638576148527) (lf 136904835899561) (lf 524295)) (node (lf 7896026205551422750854) (lf 15906480325) (lf 8523800663) (lf 102265856147496)) (node (lf 56628540153895) (lf 53332287234073) (lf 3326221) (lf 13422690376)) (node (lf 103915996881045) (lf 1843297) (lf 3457381) (lf 103915996881045))) (node (node (lf 1302673) (lf 55531042021443) (lf 139104127590605) (lf 17046757502)) (node (lf 50031738740763) (lf 941365585509941392) (lf 2072763) (lf 116560312827956)) (node (lf 89464347826477860678565896) (lf 52233044189259) (lf 3375401) (lf 14362214486)) (node (lf 104465954168998) (lf 6913024035) (lf 3473779) (lf 104465954168998))) (node (node (lf 82814444134824463330082835) (lf 98530627489893313900199942) (lf 140203773452495) (lf 15033171985)) (node (lf 35736342749209) (lf 120960776315076) (lf 140203706269886) (lf 126456051843126)) (node (lf 8707709976289488486564) (lf 139103322218709) (lf 3522871) (lf 126459138850916)) (node (lf 101717107974313) (lf 1892455) (lf 3441023) (lf 101717107974313)))) (node (node (node (lf 1089541) (lf 68723570860077) (lf 62129454227529) (lf 917509)) (node (lf 47830836387863) (lf 8560262142083443769480) (lf 8121131061) (lf 109961363914776)) (node (lf 99517413499043) (lf 48934106603593) (lf 3227907) (lf 15435874368)) (node (lf 3691405347) (lf 140202833862875) (lf 3408215) (lf 3691405347))) (node (node (lf 1630343) (lf 69823216705567) (lf 13355938164705535475786) (lf 14362001415)) (node (lf 84628054252200188107210772) (lf 6375989319) (lf 7986667575) (lf 117659019165736)) (node (lf 127005875314855) (lf 119311441764505) (lf 3490067) (lf 119860995244116)) (node (lf 103366241058964) (lf 123710025212065) (lf 3408231) (lf 103366241058964))) (node (node (lf 1695879) (lf 55531042086981) (lf 1135037413930401964) (lf 12080021521)) (node (lf 12684894365) (lf 5839151171) (lf 1925307) (lf 126455917625396)) (node (lf 8560118009301034107016) (lf 12765570287405265141786) (lf 3522857) (lf 125358956118106)) (node (lf 1515577) (lf 1876069) (lf 3375481) (lf 1515577))) (node (node (lf 46730922074131) (lf 127008023109831) (lf 62129856946257) (lf 15435874321)) (node (lf 123705863938201) (lf 1761367) (lf 8523817025) (lf 139650191573046)) (node (lf 11879702695) (lf 139103053717709) (lf 3547567) (lf 139653278580836)) (node (lf 136901614297241) (lf 108203214782563847118569510) (lf 1187973) (lf 136901614297241))))) (node (node (node (node (lf 9518817198302440767492) (lf 833265998702641304) (lf 130857454854310) (lf 12482723845)) (node (lf 46732801155093) (lf 40136939708425) (lf 958547) (lf 16643981329)) (node (lf 11208532131) (lf 103367511405016791359471638) (lf 8389599297) (lf 126456320278586)) (node (lf 16040583343) (lf 1826911) (lf 3490121) (lf 15704391786))) (node (node (lf 1122437) (lf 139100905971869) (lf 66527500509225) (lf 17046683653)) (node (lf 100615582834835) (lf 1679437) (lf 7852564533) (lf 126454038577176)) (node (lf 8412490009117514285188) (lf 48934106505241) (lf 3482023) (lf 17046683712)) (node (lf 93091568025198314593337380) (lf 140202833862815) (lf 3359067) (lf 93091568025198314593337380))) (node (node (lf 1286289) (lf 35738356162593) (lf 68726792478821) (lf 15704342535)) (node (lf 101715631349911) (lf 14966972615) (lf 16712007864) (lf 11275206696)) (node (lf 8486285992611741450374) (lf 136904298930389) (lf 3473689) (lf 136353669906516)) (node (lf 93696104703966975552176150) (lf 1013430876934635680) (lf 3391851) (lf 93696104703966975552176150))) (node (node (lf 139273) (lf 8412670172895966150788) (lf 62129856897103) (lf 524305)) (node (lf 10805829783) (lf 102762974726248130400632900) (lf 2089087) (lf 102266795671606)) (node (lf 10994736874783114616866) (lf 68725718605909) (lf 3506485) (lf 139652607492186)) (node (lf 35737953558553) (lf 107598678076773038304034852) (lf 3391869) (lf 35737953558553)))) (node (node (node (lf 1204359) (lf 11584825526706189451290) (lf 62129454243941) (lf 14227767301)) (node (lf 117110136316053) (lf 99135754527527676485877768) (lf 974899) (lf 17046683665)) (node (lf 55528894275619) (lf 122060287959238) (lf 8121098305) (lf 139650460008506)) (node (lf 97318457409680) (lf 69825364451415) (lf 3375445) (lf 16912449648))) (node (node (lf 73735) (lf 69823350956091) (lf 136904835915945) (lf 11274616839)) (node (lf 6715326495144419672198) (lf 14832771277) (lf 8121147479) (lf 139648178307096)) (node (lf 56627600613411) (lf 66526426865737) (lf 3178765) (lf 125357748158536)) (node (lf 93091568025198314593222676) (lf 8265145767599913156766) (lf 3375461) (lf 93091568025198314593222676))) (node (node (lf 1679533) (lf 1613893) (lf 68727060930661) (lf 16912449543)) (node (lf 7969822190145161560200) (lf 62128917192777) (lf 2089213) (lf 102266661453876)) (node (lf 89464347790445215167578120) (lf 136904298930329) (lf 3227941) (lf 125358687682646)) (node (lf 105015777091735) (lf 6778806307) (lf 3359091) (lf 105015777091735))) (node (node (lf 1319057) (lf 56630687899719) (lf 69826438324303) (lf 14228267092)) (node (lf 14966579351) (lf 102762974726248130400518164) (lf 17114718431) (lf 117659958689846)) (node (lf 12684992677) (lf 139103322218715) (lf 3424567) (lf 15033303136)) (node (lf 31339638497305) (lf 129757943210148) (lf 3359103) (lf 31339638497305)))) (node (node (node (lf 1597587) (lf 33539064504365) (lf 62129454243913) (lf 15301640197)) (node (lf 7822230220957683957892) (lf 128107132035269) (lf 13651122103079349665842) (lf 100065759117336)) (node (lf 55528894341157) (lf 122060220711062) (lf 3187075) (lf 14630469696)) (node (lf 3557187619) (lf 69825364418639) (lf 3490133) (lf 139654889193596))) (node (node (lf 1122439) (lf 34638576148511) (lf 136904835670185) (lf 1105984)) (node (lf 1253401) (lf 15906611405) (lf 8523800631) (lf 11274813480)) (node (lf 56628540137507) (lf 66526963769369) (lf 3211535) (lf 138551887888456)) (node (lf 103366442524836) (lf 6510338141) (lf 3506533) (lf 103366442524836))) (node (node (lf 1695889) (lf 46734412161093) (lf 139104127590573) (lf 10200743953)) (node (lf 50031738707987) (lf 5839167571) (lf 2089195) (lf 117659824472116)) (node (lf 101716168335525) (lf 52233044189211) (lf 3408169) (lf 138552827412566)) (node (lf 104465954168982) (lf 7181459523) (lf 3506547) (lf 104465954168982))) (node (node (lf 10134659219) (lf 127008023060679) (lf 140203773452463) (lf 15033573472)) (node (lf 35736342732825) (lf 120960776315028) (lf 8523849841) (lf 128655075131446)) (node (lf 4228243499) (lf 123709890928797) (lf 3359035) (lf 128658162139236)) (node (lf 101717107974297) (lf 108203214782563847118798918) (lf 57349) (lf 101717107974297)))) (node (node (node (lf 73733) (lf 35738221977645) (lf 62129454227497) (lf 1089648)) (node (lf 47832447000599) (lf 8560262142083443753096) (lf 8389566565) (lf 116558433779736)) (node (lf 125906229436579) (lf 66526426882133) (lf 3260675) (lf 15704342592)) (node (lf 3959840803) (lf 123710025162959) (lf 3424599) (lf 3959840803))) (node (node (lf 40134926082057) (lf 105015911309487) (lf 13355938164705535475754) (lf 14630469639)) (node (lf 84628054252196339615170568) (lf 7449862223) (lf 2039929) (lf 119858042454056)) (node (lf 127005338427555) (lf 136904298930391) (lf 3522835) (lf 125358553464916)) (node (lf 1499191) (lf 1013431976714764496) (lf 3457383) (lf 1499191))) (node (node (lf 1433759) (lf 125908377182403) (lf 1957999) (lf 12080783412)) (node (lf 14832378013) (lf 6107586627) (lf 1144052859522465978) (lf 128654940913716)) (node (lf 1400875) (lf 14967087323) (lf 3195179) (lf 126458467762266)) (node (lf 35737953558581) (lf 107598678076773038304280644) (lf 3449251) (lf 35737953558581))) (node (node (lf 46731190509587) (lf 7896134315035445444742) (lf 7584211025) (lf 15436226662)) (node (lf 725166411895472272) (lf 52232775720983) (lf 8523751521) (lf 12482773050)) (node (lf 12819226795) (lf 139103053717661) (lf 3211591) (lf 128658296356966)) (node (lf 101716973658265) (lf 131407277777063) (lf 10200743941) (lf 101716973658265))))) (node (node (node (node (lf 1204357) (lf 1531963) (lf 127558852591782) (lf 524293)) (node (lf 46732801187861) (lf 99135754527527676485877828) (lf 958515) (lf 16644186232)) (node (lf 93469629776035) (lf 103367511432038939215052822) (lf 8389533793) (lf 128655343566906)) (node (lf 35737416622121) (lf 53332690034775) (lf 3539273) (lf 138554169589866))) (node (node (lf 1220741) (lf 851282596235411612) (lf 136904835916005) (lf 17046741118)) (node (lf 118209782161559) (lf 6241755211) (lf 7852433461) (lf 128653061865496)) (node (lf 8412526040113757855876) (lf 66526426882073) (lf 3514795) (lf 116561655005256)) (node (lf 93091568025198314593337364) (lf 140202699612375) (lf 3342687) (lf 93091568025198314593337364))) (node (node (lf 1679505) (lf 4362592289) (lf 59930565189709) (lf 917511)) (node (lf 101715631349909) (lf 16040714439) (lf 16711876792) (lf 138549740404776)) (node (lf 8486322024707295297670) (lf 136903762026697) (lf 3490073) (lf 138552693194836)) (node (lf 93696104730989123407757334) (lf 6913040483) (lf 3457387) (lf 93696104730989123407757334))) (node (node (lf 270353) (lf 1630279) (lf 69826438324327) (lf 1187904)) (node (lf 12819112095) (lf 102762089264516544363790356) (lf 8523800687) (lf 12214337590)) (node (lf 102815948431523) (lf 51133398294557) (lf 3522869) (lf 125359358771296)) (node (lf 31339772715033) (lf 130307766132933) (lf 3416479) (lf 31339772715033)))) (node (node (node (lf 1335431) (lf 1548349) (lf 57731273498697) (lf 14362001413)) (node (lf 117110136348821) (lf 99135754527527676485861384) (lf 811091) (lf 17046839422)) (node (lf 29140078370853) (lf 122060287959190) (lf 8120967233) (lf 13422362688)) (node (lf 97318457376912) (lf 52232909938719) (lf 3391829) (lf 17046683760))) (node (node (lf 188423) (lf 35738356211743) (lf 128108608430249) (lf 12080021511)) (node (lf 7895918115861830975622) (lf 15906513101) (lf 8121147447) (lf 98967321215016)) (node (lf 30239724216359) (lf 48933972287513) (lf 3195149) (lf 126457259802696)) (node (lf 103916265447573) (lf 9371954918371161129118) (lf 3391845) (lf 103916265447573))) (node (node (lf 918828892453732484) (lf 46734143692867) (lf 62129722662957) (lf 16912539772)) (node (lf 32437539397651) (lf 101553901350691461298487312) (lf 2072811) (lf 12080119860)) (node (lf 89464347826474012186542088) (lf 136903761928345) (lf 3162407) (lf 126458199326806)) (node (lf 101717107859607) (lf 7181492323) (lf 3391859) (lf 101717107859607))) (node (node (lf 1450129) (lf 56630687883331) (lf 69826438324271) (lf 14362001425)) (node (lf 14966841503) (lf 121510599237829) (lf 17114718399) (lf 119858981978166)) (node (lf 15906218149) (lf 139103053766869) (lf 3473719) (lf 138553498501216)) (node (lf 35737953443865) (lf 127558718357668) (lf 3383707) (lf 35737953443865)))) (node (node (node (lf 1597603) (lf 33539064504349) (lf 62129454243881) (lf 15435874309)) (node (lf 1237015) (lf 128107668906181) (lf 8389599349) (lf 102264782405656)) (node (lf 88255274378863047984037892) (lf 1777753) (lf 3195139) (lf 15033172032)) (node (lf 3557187603) (lf 105785658228184424664121374) (lf 3539285) (lf 3557187603))) (node (node (lf 1237127) (lf 69823216705591) (lf 1049465172316979368) (lf 13422362631)) (node (lf 13745439023113) (lf 1695823) (lf 7986798679) (lf 109962437656616)) (node (lf 56628540203047) (lf 123709622509781) (lf 3244303) (lf 139651399532616)) (node (lf 103366442524820) (lf 6510321745) (lf 3539301) (lf 103366442524820))) (node (node (lf 1302663) (lf 55530505183301) (lf 1135037413930598604) (lf 10201735192)) (node (lf 2214830101) (lf 6107603027) (lf 2089179) (lf 119858847760436)) (node (lf 128104447402149) (lf 52232909905995) (lf 3457321) (lf 139652339056726)) (node (lf 101167352037526) (lf 7181459491) (lf 3539315) (lf 101167352037526))) (node (node (lf 1220629) (lf 127007486173379) (lf 1076488969238724782) (lf 15301640209)) (node (lf 53330676293657) (lf 118761551593620) (lf 8523849793) (lf 12214730806)) (node (lf 7449468971) (lf 139103322218701) (lf 3391803) (lf 15301738596)) (node (lf 136901614297269) (lf 108203214782563847118798886) (lf 1105925) (lf 136901614297269)))) (node (node (node (lf 172037) (lf 35738221977629) (lf 57731139051561) (lf 16643981317)) (node (lf 47832446984211) (lf 58829979623499) (lf 8389566549) (lf 117657945423896)) (node (lf 125906229469349) (lf 48934106603545) (lf 3326211) (lf 917568)) (node (lf 1482805) (lf 140202833862871) (lf 3473751) (lf 1482805))) (node (node (lf 7379382255801213173892) (lf 140200551833775) (lf 1941613) (lf 15033171975)) (node (lf 84628054252200188107210760) (lf 14027448519) (lf 113643491687329514818043960) (lf 125355600674856)) (node (lf 127005875298467) (lf 123709622509721) (lf 3277079) (lf 126458065109076)) (node (lf 31339772698647) (lf 1013431976714764448) (lf 3506535) (lf 31339772698647))) (node (node (lf 1695903) (lf 125908377247941) (lf 62129856929895) (lf 12214255633)) (node (lf 12684861589) (lf 6107586579) (lf 2072701) (lf 12080513076)) (node (lf 58827831877675) (lf 1810525) (lf 3375413) (lf 128657491050586)) (node (lf 31339772813353) (lf 107598678076773038304280612) (lf 3187075) (lf 31339772813353))) (node (node (lf 46732801122323) (lf 8486430125394151096454) (lf 62129856716849) (lf 15704342545)) (node (lf 2886000675) (lf 103367511432038939215151174) (lf 8523751489) (lf 109963645616186)) (node (lf 16040452267) (lf 8265136760400524181660) (lf 3375433) (lf 15435956326)) (node (lf 136901614280873) (lf 128108608413863) (lf 11274616837) (lf 136901614280873))))) (node (node (node (node (lf 1335429) (lf 11584834534455804051498) (lf 130857387475110) (lf 1089600)) (node (lf 117108257235091) (lf 99135164195684672269221896) (lf 974947) (lf 16912449553)) (node (lf 1351717) (lf 103367511432038389123694614) (lf 8389533761) (lf 12483166266)) (node (lf 35737416605737) (lf 69825498701911) (lf 3178833) (lf 139653681234026))) (node (node (lf 1351813) (lf 1564735) (lf 128108608659625) (lf 1187975)) (node (lf 118209782145171) (lf 5436448837) (lf 8523817079) (lf 10201464856)) (node (lf 1368103) (lf 53332287332425) (lf 3547567) (lf 117661166649416)) (node (lf 93091568007182266614972436) (lf 140202699579599) (lf 3514795) (lf 93091568007182266614972436))) (node (node (lf 1417373) (lf 1597507) (lf 59930565189677) (lf 1106032)) (node (lf 7969714099905612644488) (lf 16040845519) (lf 136904768684216) (lf 139649252048936)) (node (lf 1384489) (lf 136903762026649) (lf 3522841) (lf 139652204838996)) (node (lf 93696104730988573316399126) (lf 7181475939) (lf 3285391) (lf 93696104730988573316399126))) (node (node (lf 663569) (lf 47834058006599) (lf 61030076833871) (lf 13422362641)) (node (lf 14966595743) (lf 102762974726248130400632852) (lf 8523735103) (lf 109963377180726)) (node (lf 129204227498147) (lf 68725718556749) (lf 3359031) (lf 126458870415456)) (node (lf 35737953542185) (lf 130307497435301) (lf 3441021) (lf 35737953542185)))) (node (node (node (lf 1597575) (lf 35738222026805) (lf 57731273498665) (lf 14630469637)) (node (lf 6641530511650192507012) (lf 128106595147973) (lf 811059) (lf 92369177608216)) (node (lf 55528357437477) (lf 118761685827734) (lf 7584096321) (lf 14227767360)) (node (lf 3691421747) (lf 69825364451407) (lf 3424597) (lf 138555109113976))) (node (node (lf 319495) (lf 69823350956087) (lf 136904835899593) (lf 12214255623)) (node (lf 7896026205551489900678) (lf 14832738501) (lf 8523800679) (lf 100066832859176)) (node (lf 56628003282983) (lf 66526426865689) (lf 3244301) (lf 128656283091016)) (node (lf 101716973625493) (lf 9371950412022486253726) (lf 3424613) (lf 101716973625493))) (node (node (lf 9961593105864873607174) (lf 55530236715075) (lf 68727060930605) (lf 17046683655)) (node (lf 50031738724379) (lf 123709085573321) (lf 2072795) (lf 109963242962996)) (node (lf 89464347826477860678582280) (lf 8265118743802991411352) (lf 3227943) (lf 128657222615126)) (node (lf 105015642742935) (lf 6913024067) (lf 3424627) (lf 105015642742935))) (node (node (lf 1712273) (lf 56630687948871) (lf 69826438291535) (lf 14362484822)) (node (lf 1318945) (lf 121510330671253) (lf 17114587327) (lf 125356540198966)) (node (lf 15906349229) (lf 123709890928845) (lf 3506487) (lf 139653010145376)) (node (lf 66524279021593) (lf 129757741613220) (lf 3408255) (lf 66524279021593)))) (node (node (node (lf 873787397950718084) (lf 68723570860085) (lf 57731273269289) (lf 15704342533)) (node (lf 47830433718291) (lf 7969930299079227113608) (lf 8121131093) (lf 10201071640)) (node (lf 125905424130211) (lf 53332287348821) (lf 3219847) (lf 15301640256)) (node (lf 3959873587) (lf 123710025195735) (lf 3359063) (lf 3959873587))) (node (node (lf 1368199) (lf 69823216705583) (lf 61030076801067) (lf 14227767303)) (node (lf 48932092846103) (lf 5436465223) (lf 7986798647) (lf 116559507521576)) (node (lf 88859811120685952352403462) (lf 136903762043093) (lf 3326223) (lf 117661971955796)) (node (lf 101167217803412) (lf 123710025212121) (lf 3359079) (lf 101167217803412))) (node (node (lf 1433735) (lf 55531042054213) (lf 1135037413930598572) (lf 11275477032)) (node (lf 10805813397) (lf 6107619411) (lf 2089147) (lf 125356405981236)) (node (lf 8560118005452542083208) (lf 12765570287955625001034) (lf 3506473) (lf 123159932829786)) (node (lf 104465886920854) (lf 106993846205060452603936802) (lf 3252619) (lf 104465886920854))) (node (node (lf 29138736029715) (lf 127008023044291) (lf 1144045712696787118) (lf 15302008932)) (node (lf 87046201075363972919820304) (lf 120960574849172) (lf 8523817073) (lf 138550679928886)) (node (lf 7449468967) (lf 139103322218653) (lf 3350935) (lf 138553766936676)) (node (lf 136901614297257) (lf 108203214755541699262988326) (lf 139269) (lf 136901614297257)))) (node (node (node (lf 303109) (lf 68723839311925) (lf 66528037642313) (lf 16912449541)) (node (lf 47832447049751) (lf 58829979639883) (lf 8389566517) (lf 119856968712216)) (node (lf 125906229502117) (lf 53332287348809) (lf 3350935) (lf 16643981376)) (node (lf 64324987297813) (lf 123710025162911) (lf 3490135) (lf 64324987297813))) (node (node (lf 7379454313395251101828) (lf 140200551833759) (lf 62129722712165) (lf 15301640199)) (node (lf 84628054252200188107194376) (lf 14966989007) (lf 136904835801273) (lf 126455112319016)) (node (lf 127005875364007) (lf 136903762043081) (lf 3375385) (lf 128657088397396)) (node (lf 93696104730989123407855654) (lf 1013431976714698912) (lf 3539303) (lf 93696104730989123407855654))) (node (node (lf 1695919) (lf 7822338331541218279556) (lf 69826572574827) (lf 12215001142)) (node (lf 14832345237) (lf 1744981) (lf 14020088509751603462204) (lf 138550545711156)) (node (lf 58827831894059) (lf 53332555817045) (lf 3391797) (lf 14630649946)) (node (lf 31339772813337) (lf 107598382910851810972958756) (lf 3219847) (lf 31339772813337))) (node (node (lf 29139004497941) (lf 8486466157489704943750) (lf 974965) (lf 917521)) (node (lf 3422871587) (lf 103366625961301253300994070) (lf 8523620417) (lf 116560715481146)) (node (lf 12819226791) (lf 9298167940976811278492) (lf 3408201) (lf 138553901154406)) (node (lf 136901614280857) (lf 131407143297191) (lf 12080021509) (lf 136901614280857))))))
set_option maxRecDepth 524288 in
private def p2223214 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20dc26083e3862a0d1c1f143b5800217ec1a084c5000217ec1a0832f0bfe007c00e81f90402180430285fd031e069c2af85210aa620dc26043338bca154a197c0010bf6008400d81ff06660cbc29b851f068e0d341a5860b0c12184430284a10c26130c21884250bfa186430a83b5059609ac2ac82870a4e16122c1c7a705f915562f68596865f0ccc00085fb03fe155426187c90c2213141a3834d0c161824417858d0a420cba2aac0010a6e17ea2a7c7d90c0114de18a851f83fe13121dac01f003610541754333800217ec0ff860d06630d0426242eb83120542172c26b07e5000600087e28033013c28f853680030bac04d8601003202543f48000830b16dc2f6857c80030bac04d86010132006404a80010c0a02cc00f801d05ca03d430883430c160cc42ff84a5105e164c29285630342087c0c243318fb220cc093861f093a20b2172c01d003602fc2a185230aaa160441585ff10860cc40c2c20f0c06187a000c6010002181407a861101de20642ff8021003e007400d84c50982211c0fb84090c1217f43eb81510aa6155c29085250abe16342c181a1051a087c164861f07860d741b882e50c150006302801b003a02fc2a185230b0215543008021003e1314260884703ee102430485fd0faa0a240a68151030a09ac0004331843e210a175c60d003202541758605064a0cfc30483370c160cec30881d90042006c0f181ed0c0217f440b84c30c2a102421886190c260b2c250884d10760a32192c1d909890bae3068019012a0c9419f8609066e182c19d861105d61812197c57f10790bae010801d003603d405f84ff0a82150c31185210a4616342c082e506be0ed43078287074a0baa192c605012a18342a78623100a20d2188c24904f90bae1328312829707d42634019864a181400c861d012a0cbc30640b78a4e156200cc6050c1a02dc04a814b0c0217cc19982eb0c220c5440c80b30bea00644238609065a182c3e2830f073609f4009824905ea0bc41b9808e85d70c5419888488297183418a80950a9e188c17583330fde185430584b706520cb4308860909820e7421784330622186430985fd04ca0f1400f801b0fca06240a587bb07ed214e3ff87cc90a30c54260484d8042007c2fb47e98c0a0764010801b03d207b42ff85fd0fb204e42618615081210cc25a8609109a09ac3f485bc909f0f141f9484d8812049c09c843308621854304861304d6212e1e283f687c720bc30543df87be12041f148318272100a415c021003e006c3ec81f5024e130c2048831029a20ac30448338fb22094093883310590c9604d8601062a0c9419180b70c3a212630488478042007c00d84c5103213040fb85ff081210a421785fd0c0a186430a86130312128c1e2815107c216b42a9484584e61002421c01f003a006c05f81a1107e1502420c17f00c120c600f801b081210cc418483f8bca157a41ec02100361024403c28d059618623e9c39706190cce18a87d3062a201c187861104e60cca41dc57f0b5b17942d645458b4e15123e9c60b06520cb43088609073a1f4a3f7c80710691f4e139831085d70c54175433386621822175c4c106661824198832d05d50cce09387d306650cbe19787ee8667185421981310bf90cbe197833305d7182c403861085cb0b9424182ea90730cec18648378812007c00d87d702a120d6308850f0c3120ce2fa80190fb207d40bf84c509860d0c30584a10c26109421881430022040c0d981b704460242418c14d0bf920be010801d104d20b6010801f003a006c3ec81f5098a130c1a183490812182c30482d305d2163429085530afe0534415c2890bfa09ac09c861490530974178460389a2180a413c2d305d120960fa81d29047148c2aa4821892615742f685ca903f114c026481d8bca178a40bc1f7102d206e19b84c4903307d426248178272075240ac33b0989204e19f84c0902310ac406480f8f421572406c1fd0985202e29085b890130cec4024807866a20161ce830c900707dc26145658a4e1592400c5250b251ffe17487fd8b6217242c847fb8b261fe62d385628fef17942c647f583fa131a3f9c7b10ac11fc619d84c08fdf13e431145eb8bda17aa2fbc3c507c117ce311854f89fa18620d5c343098100062fb80010be6013c09b85350bae153a0d0c1a1090a06aa2b9c5290ae51fb63f385568fd7109426047e985121f9e29285828fcb105430c47e38c3a18142858618857709bc17e82bb07e5166e274859b0bb617c23f0c3450fbf10bc26047dd896a0b5c1c4826f05f91f6e13284048fab008400d87d48fb307d40ea47d7831218623eac289056e0a323e9c2730852101224cc49909791f460c8821703451f3e2f685b68f9b128412b83e08f970f141ee47c9869613123e3c2d509251f1619b830c8f870fb41f582b104bd1ef616287bc8f830f1c21f843a8f7f17b42e047bd830601823ddc5b70bda15423dcc09f013a1eca3dbc56d0f6b17242dd47b3826604d43cdc79b00051ec629185b08f5f026c0e047ad826206fa3d5c30105ce1e9e3d385968f5314842c682e68f4f14a42c5453387de0fa421881208a5b14cc28bc0410a2e14b23d2c45d07e9144628880028f47000c02085110bba14aa3d0c5ed0acd1e7e139830a8f3b12d41f9479b809e14542ef85328f3314cc0274797814a0c3a3cac1390809) (q (ReplayFast.packedGroup 6 0xdd61ba837700990896024804b044917060db81b301ba02422ddc7c300520fb22d8c3c50b8116be0f08197045206fa2cbc5cd0925164e01b88408b1f06440c786e28b1b0cdc179458384ae1f1c1ed87b10ba1157e088855f04c515c607483128ad70f141e3877a83df12e43d381ef03e5157e3f981a28a6b124c0f782fc8a4b12d42924529831e1eba1bec5db0b1d09fe2ed85ae815f15e42b84045878a112c2fe4043814601bc0358043008a09fc057837c8a4b0bf41f9837f8f6a1672057c37f06e202ba1bfc27f014601bc0358043008a0f041bf4523884a100a290c2cb05090df61e0837c8a1b047421383ec8757164c3fc81a4870310fc1d5427f8c1a1a140228043015e0d0c1c0866504fe132c346441f8136078c0f9822f03f607021d5c3c707b9013e29a804e86670ccc2f140a381460db628686888147107c051805300a20db41b883aa8a1b1f5c33244bd8116032a20fc41f0fde028c029805106da0dc41d6449988ba10b61e683f28847063c0d143a580ea0e9220fc681073a1f521d2c24b05e9098e25181110f95028e02280430146098c1ce83a506f90ede1a0851e8733020c0d3431b82620fd2131c2630d190a6e098849307ea202c2e642998be20a5e2ed856a84ff13f434042638d0213f433241fb8b3e169c2b740a3814602ba0f7c5990bca1732051c3b70c1e1314051866f0cd60e0c1ae806b00d2010c2fc81d903de196c0fd8655018e07e410080750126197c32b80130972063c260866b094a19bc037806900a6189c02285f9053219dc1318111034e158c29285930fca0c64334842904fe0a5a14cc2d3085e1094334867b063209ac2c187e483f707bc32d84a503b20b4c18e80830fca162c2c685910b2614a429085230a4a165c2a985b10ac607cc32f81f70cca195c26081fb05fa12d42af867b084a19da0fdc40903f619ec21484250cd219dc340803b02220baa0fdc40904ca01bc034826b0cd210bc14b8677049604442fb41f38972201a0f7c1d905a6206440b81ff03fa197c32a86570cca026c18e83010b2e167429485230aa2162c2dd84c103de19a401d81f30cee128440241f38812109433d8681026207c60c4814e83df10240378069085e10a433b867b09420f1409882e307ee092c1328296815f1d9433940a38cde19ac1c1835d012a07bc33983170a1a1a1405784c50cb6028c0ec84a50caa020c3f286650b1a03d42908541017107be04a866b0cde0b4c1c1835d00de01ac03480af0cb612940f7868509560c6c18087ab0b2e01d404185290caa162c2ec80cb05c60764125849908120a6c20f41ef8cd60d741c180af0cb6129404a866f05a6011402180a30caa0c7404187e50b1614a42cb830109621a341cc84cb0701028e32d806b00d2010c2fc81ef014607e404980ca83df0254335866f05a601bc035806900a2189c02285f90cbe02c425c818f002601cc06581d90cca07bc2b785250b3e0c04183831904ca19a414c842f04c60a5a0f7c1c1045e08a434684d70cc102be035806900a2189c41681ef0d0a206405781ff019507be04a866f05a601bc035806900a2189c24b84ab06360c042cb85290b161764171824b03de02bc06581d903f6108a0f7c24b0cde0c6c255849703e6004c051865503e210b433482570cee06dc08e865703de20aa216c66f095601bc03480530c4e0a6c14b840904fe10b425e41f180de01a40ec81f1084712f432b840908460a6c33441f380d601a40288627015a02c40f980ca905b025433780510c4e01d403980b110321a1418d87ab85a6125c25587aa9057108c25e4827894a180a40bc4ab09721a140fa865e900f026c180480584ae0b8a3f7c68d0d1213cc34047e985a60b8a3b2c7650d011f9616982e68fc711941fa43af899e0eba286c50d0cc9159e2b385ed0a7d1f5e28386808fab1d9433947a7832e124a3b2c50f0cc918761818283017514562ef85148a5b14b40274613831e070203fc07f0349184604188268c1f1a14306c6650a161a02295c52b0081182e1c183be8c070b4c04182e6885b10b40f786568bfb095c1ed45138ffe0f6a20fc41f0cd1144628985108beb09ac17e441f883e1a022f9c0830349170612b83db0ffa0b8a2dbc48708fe04442af85818fe60f722afc48b08fe020c08881eb034d156615682a907d1153e157825e8a6f1d9419d874a87c70f8c29b86b508361caa29bc42108321af21f1c3e30ee9149e0f5803b017d0f8e398841d0d850d5626f85e10a5217042e5843906aa124a1dac5c90b010cbe0ff84c2837b187419783b5090211fc0ec80010bf60254010801b098613142048315068e0d341a583410c161824308860d094a12842ff8613084a186430a82cb04d60a342be85290b6e0fdc09381bd0a9d0ed600085fb076a0c94204802100360c541a3834d06960d0430586090c22183429b882e876b0764261432f8c3a00042fd832f0bfe0ed423f8481094a128c3058613068e131400085fb068e02540fc82010c0218142fe85270c1a1304204842f084a20dc30486150aa209ac1f1452789820c3c2048425106e099430a855107c704c429485b707ed0ed600085fb065e17fc1da860d0a4e008400d84c30812131418a834d06960f8c30486110a6f1634290857f100d149e00f801d03f2080430086050bfa063c0d3855f0ac6148429285530b26) (ReplayFast.packedGroup 6 0x16303862509960012303c88f0c0d08b625c818f03b608b404f81c08727043442142fd8726099c17e460381c602c2004c42b098d001e169831d0106129444281a50aba158c2aa85450c39001600280070012224c03043ab81060c741d58602914f131426084310405159e05d85670385229621788a386921302435c111083a21aa450c141080d227e40781a4913b02bc0e1489184ca22442b7489b85aa226a20dc26b05990e0620d83809137020c43c429b88ba0f3414d4899845e06fa447c009000e0014447412582ae05640bc812490d7095c25287cd034e123443548978682225610084c4912700240038005002e141c30348918b3e0b323cec26b079a1e72447c4fd002d223625c87ae91170f3429245f5896a17d23cec45d0f39090e19a82f2830b0614145414f8262026c25a826b082e00ec166859d0b42208c2a380af029e02f412181c491130884111804c910f02bc249488585a60c7404183ab05d1220e3c9887f90fe1e32440c20f0e4521fe283872290c704741f5438189460f1c431838081cf0eec1e180e701f5160e250858290fb218c1ed487b83ea074243cc4a5042e0d8c3fdc1a50ff60b9a43bc077032a06923d2c3cd0f4921d6006800f0069212618782c304f506f61b8870e803f05d43cc401b803a006c0de801f109217ea439c8010b5117ce0f485f290e3163417a836f10df0a3c12482608f8f1f1c3e5486d88360e06088838090d71fec174486985920f02431c7b10a61207e015802f0c7e04440a6445188a2207a051c86300d601bc05183c290cf0dc4179486585aa064403e80d30a5d218e035806f07812186018802d0605217e1e6859690bb0dac1cb83bc86b301042c4435786b20d5c06980cf06c21e8a42dc43f07b52166098861a82570f4409583f48b470d342d1485783d617ca2bdc5550af909c62bd82708b630d342d8479f867e1e7a42ac13f080d1936018802b0c9a18d203fc191042a01fa11cc239046e1e62339c1970ce5213605281d28003007400d8001017521262b185450175210e08487a284b7096c17848418f6a14c241ec3c70db520ee36d845f0db920de04080be906b095c1444833870e1f5a417c76b08be1da23efc34d0fbd20b6169875490571c8c11486f88fcb0eac3f248178a7216ac1ee480b86821982403c13d04f21f421efc25707bd201619f86468ff31dd422f87728fdf1c6c22f871c8fc70f1c3a747db869a191a3ebc2d306011f46007800b006d1f2e01d828c8f8f0ed42a147c38e2e109438c47bd899a1c6a3dcc33709811ece07a80bc874b16b441f83e1074a069a3d5c3390f4f0294186479b85b6165a3b2c12f02561e6a346c3ed07d205b409045e58262179200fc01d003e069a344c2e9034e14f6125810707d9146e28d853c8cf7005408185ba8cef09ac2924673846a0702337c2c5031919ae21284008cd308e411b852c8ccb0d1c330c1f90989194606987a28c9b0b2c145464788521302319c1f909851886093814e8b4f083c2d3461b832e06fa2f6c7050e3608a4104417d82fa0604082413b8276101a2f2c3cd095e1f8a2efc22b046a1b92225c3c707b501a6225878308861dd2011c069004517762ee86af03c61a3a2eec1ed03c21a4a225c44108961dca2edc2f501be0bc22ebc0a703a5174600885d08bab00e401b84068ba7044407b45d18112173e0db81b502d6048a2e5c26105e1171e1a285b18852131a2d3c19103ce04440d145a3885e131a2afc4a10abd153e207854e86f312841bc4045893a011200bc61b002d15de30385a680c318842d140338c4a15da011c023006500f6011803c801f003c030400d801a0182005c00b00c1005e32380168b4f18cc00b45a38c9a005a2bbc651002d015e02b801680ab015400b40398072005a01bc037002d016602c8016806b00d400b40418aee0102001c5770005146e2e3851a8a33175c28c454b8bae152a2adc5df0ab515362ee854c8a77176c29d45978bca165a2bac5e50ae914e62f685388af317b42d140718af201c22a3c5790a8d14be2d3852e8b3f169c2cf44938baa124a2d4c5d3092514ee2e784928a73172c24945318ba2124a1ebc5a907ad01c629d80708a5f14e403840418a62010228ec52f0081000e28e80028a37146c00145198a32000a2afc3c70b05107e25c841e8a9f128c2af4379881a16c215dc4b505750c4601687b885a300bc3d9404588260112166c4b906f1098e207826281ef127c3e840a1805a0282032c06501ed045600f8114826f00bc09b4271806209c213ec067059909ee01c8310805300a42a7418d807209ea01fc03904f900ce019803e811f01bc1684025804a023a048c0250121024e012809280db01b40c640fb80d603ea01ec0330079097e01c87bc815700d405540ad806a02b20a0c037028102c601a80b0831700a412f412580da062a013c0270249051601b8144828700dc0a1426180520982091c0270245048601381208cbf10c4263465b84f2101a2e4c249080917162e485c48caf049c3ed45c38bca170a216c26b0859145628a80028cab026c34d4627880a049c0e14133896e04cc1e883f48c1f10cc19f84c68bf310c4261445785ae1ce222ac4550096115a2fbc13903a1178e2f184b309721d522f1c6eb09621be22ecc78109621d322e6c13d03ad0de604d832306050dde1bd83790099))) (q (q (ReplayFast.packedGroup 6 0x13ce279865091df1e1421f878a91631df4457c4fd0e311d0e24a849d0e85222e25784b30de1144e289877709421d1241bc6d90da61b6c3ce86ce8c170f341fa42958e820b4c3a8428f852a0a3c18545d98c1617643aa48298ea21e343be87830cb61194445465b8efa09ac39845d9895e17622b5c56b0ee60f343b846518f1a13d438e460b896a17622e0c35d0f15144e24d849d0e75143628684b9096e1d32286c6eb096a1bc20dfc2d1037d140e21f83c710f911a63bf83630eb508ce08881e7029908c611882330f3104be097846907e900ce006803289df0aa415783c2895b0f3445744ab8942144a254c7e905c60b543a444a7849614321d4c0cf04110e9e04588b8827712b409d86f50a161b92189c4270805033e0678650827704ec25584a70996140a09dc4a9094e04ec189823d047e13b4305865b039e20a2189c4f111de075c189853282770ea41d384ef09d6170409f81d7106e0c2409d433d814a0cf418645db85ea176c0124829916220dc11e84ed1052101a43cc0830df621e439048f584ee00e2477c0a911dd20de45881d702fa23bc41b8034916308fc458483784ee101a253c4a711e500ce005800f006503ce079883691e71c8c285878c86270ea405483ff062520a613b8279001600e232dc13d001a11c432d460b862609e42e04533827e182c18942b785120adc14644a989521df42858718824720a402640478a660244023812291e304fc11e81d091df11c423987d08a6b0b4c258853491db0cdc18548eb88660d140fb84c68ba721b43f985d28cdf169c25183c5104114b6201866f0809140e3a985030e21078614e852c833309ac29a412983c206640948898916b126c24f86d68087010c45a400580860012228c04308a1182e021860a801b010c006400b8086002a007c043001d0dde021837686eb010c1ba403d808600f212fc04304bd0136021804c91730ce417a40d981b221d2158c3c7117105be021811d10c60fb4158816e91d31e34117871c85570ef41e082ab011d239e25b84990f6e0702464c04303aa101446484028a031404281871c91cb01cc05548e383020502470c04306de0dcc02648df80221f640fa80730b9d1d5e3c5879309fa1c821bfc7570a1e1d7a066c131082e0fda03dc26b064612d43ce837f060901c628b851500f60334038417d814e075a08bc11702f9237602d805f031a236e00980ac81af035c07d48d98bce0df43f448d7811e0eea46ac33b0615234e09f840291a3165c2f784e886f30b4c18c8378919f1b7c36e85070d991b2e36581970d9114860ed81e70d5d0c9e20c8257064e1482466c40d08161cc23e8c04300161f42457c84109311db604181e9115d0d763b6850f0e4102e60c782d30136020c18e81df111a15a42b787f70a8a167c173835d0171227e44f888c9197141c38748c981d2097a463c711118b141c3a845d583021752461c0a90619175602185d48a0b141428387148537105414d414f8646053a43cc2d510f114a60ef852890db128c436435785aa0d5a1d2c4a307490a6e25b829a90d71074435414f83c2053a43cc19110f11d96017876480a31174028489b8322226a1d5c4a507552216252888483a70f1c0e94399894a0e6244cc4b3113114a625c85288a9f079c2a742fd89620bf23ebc31d0fad181e0f3860690af129442b479d88261e722fec3c70bf9187624e861c8217128c08545a78946169a19ac33510cd230638c85070ef922fe37a88bd8a0e1b9244ec5070ee915de021800d0016003c2bb45c18086002c007800d0b81164e02185928bab00342ea45958a8e16522d1c1f90b4520ce008811b0a651f5624f821f0847076c21145c98b92062a3cac03b03da0542342c01100491a0629988bb002205fa33bc08303be0692306c89d0b7d169621284c6875f07d42614395831e070a021c68100861f521b6c01300490d9e18b883284a712741b3825305c5010e021836c86d7109426142eb812a2092051c0190b4a0e52037c42100d700ec0f682ea80a7109c3ca405188260f3433b404380de01ac02183bf01460144029860d0d0a0cec26583ae80870dac02148bb836e01cc29948b988860f722fec4a1083217f23d7c5970ad21eba45bc2110dc5160620e81110b02169a0e9c43f087105fe0ea817f03a500a606f8029002602420b7c1b7036603740b748b5836e06cc1f583ed01ba0ac40b7c16f0099209e18e88268cef0c8c33b45fd887e17f2459c33705e122260cd859690eb022c0da4859900e12e40df81c10262026c35148078e9a1c0425b8858800b001444447d1800a21d2228c00508a1182e00288068bab00143e84057800a015a02ac00500a900d6002803480b3001402c4037800a00da01cc0050071170600285d486ef00141bb4375800a0dd2299c0050b810ae60028532809b0014026419386060ae418040b98602182c05c410b8216064c0d347ff8692191a10dc0830946107412b87ff10d5044e10d811303411f5e04c838d0fad05260c3810f0291153e10781910a9d22c605481d690d70444435848f0f99093e12783c907c122be07a80b8915b0b5c1c28300906712c441948ab85a60c0a454c37f060505fe0bf8142912706040a1488f83f60c0a15bc2b704f91e8e12687a28c1703bc305484386ba0eea312c31d03e5187616a836305cd181e10d810d0345) (ReplayFast.packedGroup 6 0xd2c44a8435098121363c389350dc106a60c781a8812309ac098809082db0fb40b683e8829f1d4c3bf87330d521b140a786f68cbf080432f4459886625da159c2b308b114ee0ef8398814b02940fc853b1099265e38487210d8a16bc37b47d181521f424bbc20112ed253e4a78706808710c40fe8042932b1f642c988248237046c3be86bf08421cb24c9c1f70bf1259608389648c27076c30949918dde1bcc21f86f4931f020c2b3453b8b2607520b7c43103fa05ba0bcc18f0a75055e18c8730828b13f436e4043823a010c0ac815702f205124c6c5b9019913261a684c893171acc0e086e4931307cc0fd8948930f13f438d498589fa1df24c1c6fb0e1613f438349818e2225fe27e875092fb13f438849678e1e1d1c4b1c4fd0e81250638b85f30d4124f635581f30df1200e10085f88cef117439f454b8866200a0d4c4a50ced0456252852b0a3a14442a5807d034a06a40f3811480e3128403840b9894a02e2371c4bf0dc5227e0c7889e90a700444b1476d881a214a0e0c4150ed906fe219834d12cd027e25a81c1013e02740df4071897201c2420c4b5108104ce25a8132817312e405c4091897202423f2c4a50fc9180e4878602913f129444f42b1896e0ac2305c4b50c1523f60f389408b03128c2c045f3894a17ca216c4b50859214e25a893c863712dc18d476d896e23f210dc32d043504be1e6812e85cb12d417240cd896e0332194c3290ed919ce1f888528b5f12dc2d7433d873a0cf22efc4b30ce5081610285de89e7138c279402985de00a24bdc78112761054363420b84161bc24bcc7370e1e1a6c4a486e892ef0d0426346558caa1cda4bac7f10b81046e08d841708261b0a08dc731082a1ad2021c11b0085227e04181df113d25ce1a581ff099125c64b581e30d2125be08d85ba9293065c0f1894892db141c353421b83d6086a4b5c1db03be1a5a4b4c16b0099259e10084c692b30f1412b8872929b25643be480f8d861c1c3be87750dba1c74407894c8ecf1d9c287871891ff1b0c38386dd0e3a251c0f3819111fd25960fa868092c7029c0bf4961869a198248ec78d123a1daa439c87305c5179636187830dea17942df80af1299257e460877e92bb07740f5869290832104172480f901e169a4adc25710f925663a887410eea0de439849578f1611843c948ff8ea21d041d586a690a7249422e878686d30da41a182f08cdb003447f4185830a0fca2e8c2570e6914c61a4881887eb065c3734311820e01d40db426f83d6221212cc08b03fe0d1c2e84091859a026c0f280910b4109462cf85a8826b095c0da81b300ea041c42940ab802602aa099c7090e661b14390866d0ded01c60cb83c505a614c4249887d0f6a096412883f307ea04cc1378135062201c43cc495584d612b24a9c191094a12b24a8c70f0d9a0e6434b494f8efa253638e86f50b5e1b0a4a5c74f111a1a92481c05d12052526114888c928f1c7410786dc88eb017402d84748cdb09ac158c5af0f6e0332145c1970b2d018e33c80630ccd07160c88538812302bc0e2406780220242031c06700c619b4135828a854f00c401783f684fb0444158401980321624144828b054e09f24a2c1eb0175250e3da87a4928304c42f2818f0f6e226224cc78509321e2a232c4650a4924fe07182aa8bbf177c415460b8c160fe4135872e927b0f1417247698ed2143c38d493b91161e0436387870e461be438588fd0f6e16ba49cc78b09361dd2483c9070e3523ce39786c10e9e1b6c39f86a505a6086c18c831d0d3113de27b871f8f221e2427e871e89ef13dc4794701921a1c0249bc2c3058e101a0b2c165020924d63c686c70df2063c14d4927924e1b12499c8e90de924c615480e6925f1ba424e86f6921304fc0e8470192121d1a371c1f901cd01ee37e87030e0e1c0434a86e300f61c12496c71904521bc22d7c1310b5d24ae37e822b0e1920b6161803e877b035c1de482b90561c2a403c70304561c623c7c82d0e8d082e3a681f30d4505ce39886a70dea196c1664163841608240b981628e871c0437587110452201a365c6e70bea1bc224ac743092a1e3a308c71d04521bd201ac0730069180e3a987450dbe1844354422f8df608bc371458f8b1e1b2a2e8c0cb0ba2180c06449298e0a08ac38d492782221b7a492c92508c2117c3bd49258efa11943c147e38fc61d2a491c7530dbe1bdc29486a89243246c38ac91f0ed613f438a491f89f6247627f871c92371dbc3c689198a1e1c8a27cc6c70dc2215c35544f789f213dc38e49178e8a0b4c3a9491586961982489c7850e661d4c3bf879d0f1524460cb829a8a0314043c787890a0e1c7a280c5010e42142c3c545c18a0a1702487c90f0e8a129436f490f893e1274368490d92161d1a41dc83b0dc1201e37588070d71242e39a83190ea924263c387350f1a1d543c0826b05a60f3422e8524892b125c24a87448bf722ec0ea4001800217ea483c7110e1a1c643ce871c920b064410782089207017c12048b5916a240a14cc29909d1240e3bb84a30dbd0636124818c8a0b1414480c71d0a121daa450c42b114123fe005801691fb04c43d248fb8a0e1c4247cc4cf09aa1d5a42dc7770f0a216c3c547578eae21fe279887e9117222c37c84b70f0101ee04d807a8397072c26248f789460f82477c06911de1dda158c49b0561)) (q (ReplayFast.packedGroup 6 0x1e044bd841503ea14c43408735020e1e7401d87bb02a10b8639181ed0dfa0c743808485084a1ffc1d787350df2081401d809b111a15b42b782ed0a8a01ee17080ba802f005c4be8700802f05bc26684cb09a2120c240801708121094217874b0716107c2628315069620cc03d817f012a166c403892b125209ac1f4407b883e13141a580170e960e2c217842502de133426584d1090a120c240807a883f005c3a5838b085e10940b784cd099613442428483090207d40ff807b87d601ec20f860c8e971c04267874a802f133c38089730986005c1c5874b89fa1c4a00bc70109fa005a380c6fd0942127424b84a509061e2436e87750f16134438387010ed6133c265875f099a1e343a587510716055c4b983af0d4e1bd418e89890e39055e3a88409084a10bc0ab88288e97132c3c684cd09a2120423f87f106761024212843110321df44a789250d861a5437a470389961e32380c6fd093a1e2c26589c881fb1edc3d640cf81fa033a1d1c3a1074509d634684c304061f6c213812104ea06322fdc1f50bf51bf638789670e82141c265874487470e8c00542b3856616a2296c99f080a14b40c689768d3b064425646958f6e0c6a30dc197110e186a064c34703fe022c064467785f214343ba872b0ee21a843b986ef04d61e7404d88a88bb31e343bc8787087e242a2cdc2f90bb21c0418089250b35195e34c84d10dfa065c2cb85690a37252438640a18a3602821bfc37f0e2514ee2198812851f063c29d40738f8a0a3c17a80730bb518960fa817f00b603a40a1887a8c3b127416a832d0c3a0b8c129808100f21e8a2b8c72309a61c6a1b9c3cf0f3503ae18780eb0615048e470812280b302341b982f280af23d4203859301da15c202ac05500b2015c005455b81060cb408881dd031e0e643f9886a88cf0f1c26986a486271c0c38c86f112921a8a12fc69d0d721c9c39b821b0e9505064d580ea8273119c1dd40538206050201bc313006e04e4029825f01d207521cac02d005e0e5431741638ab6145406981628b9310ac101446585ae21021f5c9990df10fa61c5846485db108441183b503e2195c144415387d60fa40a982ed055e17222eac7310d4e06fc36141a98be606a43724577904225420a2c1450d9914be33b874080c325ec3c6403383ea1be200bc1f503b2134431285a1015e1a5c372871101361c3c16986fb0bbe132c415400f8d421a7434d86930d2a095c25089be801b1bcc2fe86ee801715dc007800d0016005c2ea80330a0e132c030407783220b5c069809700ee21dc29785628cdf064433740ef81de21a2336c5450b3e02f418080ef07060aaa2eac57709fa19b216cc2d907a6165a075c30901d617522fbc42b0bed109e335811791c6101201bc05304ee04e4213899f062605f401b85cd022e1f4220fc97f083e22dc18e8962883f065c20f88b789fa1a9a415c6f90eaa1d1c35587230e160c744c4478f87760f04233c0db01f510e614f84670871057e0af8206808f173c0398046845f1e3c26a822e8af71ccc35486c50dee1d143a9877713ae00ec166841d0af60a223a4c6e5116e1bda22bc9dd0e9108be22b89cb0e6d08164158205045d27763ac876108861d724edc61d05d2275e39982570eed1d263a484570eb21ce435d875d13ae1ca24ecc2570955275e1e38257083a12aa22bc9cb08ad275639083630e1d24ce102861a90730e7c41c4463826209a423183f88c2724cc38e86dd0c261bd2424c33710921f12416c2f50bb601cc00987c5105a0c3a043c347010d274e268870a93a3208c3ca421d8a22087429549cf80ea173a09ac4a10269273612b84a10b5a1fdc1ef831186220ba24e5c2d505a61d22485c7790f1e1d1c2e8890b095516961a581ff0f1a1694330897a81b30b0416383c0819702340ff834701b2032a3c8c2d50ec50cae39a8747062a0cac19687910a3e1aaa4e4c3b112410ce619c8796938307a410f8363075517463a385d10ef11bfe37287170d2e065c37f488f911e1d024adc74508121094214851311de26e43bb895b0e6519b6007866c90c7109c43148cb93821d42447c8cb0e891bfe388871b097222341e388868cab1cdc37f86e90caa25e425c888e8567167c181416d87d205b4159431382720c4a455c031005a22ac31c47058e0a08a437949c78e36271638685fd0e2d270e37d81c50d99270625c86f4937f065c25c887c937b07d447849bb8f161b7410b8706936f26dc38149b98f0a0f1c3bb49b78db2085c3bf49b58b4e1fcc436490192021e2a4d9c42b098526c60f3868e935f0d1c32f4087810e0bd2464c3471129183638c86970e221c3435986e5031709ac25a813103ca026c30680cc824316ec34681210096062a2fbc13903ee23242fb47098df61c1c2838708808f011c2e746258c4a1c3a4a0c9410dad26b60ff85b093570b0c163840093531e343bc84190e69269e36e89a58e820a544d1c7750d4e1b0c10d8730905f20bc3a049418e76268c4a047f98e62117c39744038ff21de201cc5d50b26097c2014037806e00e420249a38dae063c37749a18e8e1cd437086c70d56086c3bc4477880a10040c08476905f117c39f476f905e1dba2eac4050baa10024cfc403058a10124cec1ff0f91266e15e83c093331b9427e86f48c4b1c44372869705a61892479c8f30ee525de00a868c926b) (ReplayFast.packedGroup 6 0x15e00a8277084d009609d87890f1a12bc25884b30efa1d4437a8025004f07e41a087a70f2e009c2eb8056804f0d043cb82790f4e03b405240258f1a12cc37a84b10ea212bc3be813b0f12009c0678025084a050405488391241050601c899f1356073c29940cf92421e3425986f509621d4409d878906762062013c78d09621d4409d8789004e033c3c684b30dea12c43a884af0efa04ec3c48819004a0c2c18784250281033e3c684b30dea12bc3be813b0f12033c0a8814b07fa21ea0a8c0cf0f1a0544012c13b0f121e3403986dd004a1d0425986f5095e1df424485f713450546257877d02761fac3c440cf8f1a12c43a8813b0f12009e19d891c804b1e3425986f509621d44257877d02761e2419b835f084a033c01387ab11da0ff40a8887b0bb621bc02482af004a0bca0a8c78d09621d4409d8789004e12cc37a87c5066e072a013c78d095e1df409d878909621d4419b84b30dea009c49b8279061e073426240278f1a0d7c067813b0f1212bc3be8425085612c43a8833709661bd4039802700ae0c3c054813b0f121e342588751091612bc3be835f084a1dd421586c309661bd403980cf004e002c09f887b0dba044423f805706721a9c0f5848708120cdc2ed824b07c216d42b281a700ea16340d1835b075a1c7419a821f0f15015e47a83090b99009e19b80ed0b26002c0c1817b080e015c13b8309132a041405280270bb5033e09d8789095e1df4212877508561b0c20484b10ea20cdc25986f500e61cc4245848708fe19fc3228619014e1f1418782c307fa237c0be81d50dba089c07681d903f204441d2871d00161a9c2a9823b007605441198707030e13fc4a385a70ed615842ae83970f6215cc3af88f7049e24141038255019d1326076803886bf1e34258875102761ee43c4402784c2012c013407380e6187c3c6407386be1df425a8751099204ec3c4835f0efa12d43a8833f096e1bd4284839d0fe2245440c80728a131dac38e85090a97132c3c5435f82761e24402835f02761e242a588ca86bf04ec3c4835f068a1a1a1afc13b0f1210a426a875f0e8216dc4658687069a0d243b5835f075e135c47f46878276191c3c445b7827620143c444c9899204ec3c4833f098210bc26584d311dd132609d8789067e130429d8409085e1b0c3ba874102761e243438751119612d43be8429075e1b742db86a703f21322343c13b0f120cfc402877d096e131437a81f503f21b742db86a68c3f04ec3c484af09621df440287508c1b0b8434986c903d21b922fdc3470013080400440eb81d621122d2c4190955166e2f187870e1608bc37c81970a071e3400b89a90ef21744281427384e61bba2adc4331145155e0df89348aa31c7436e86c30f0623f4381429b8d9a063c359829b0e35144e354874504361cca26cc75f0e621a9c36e8707065a226a09cc0fb01b303641608138894303ec07282aa81e703cc1b287a90a81127624e869713621a4224ec49d03d607a4359449d8d9a07b4356421b8dbe1b1410d877681f70aac06d80fa89331c3c34b870d065a125e38786970d9a21e438942e192e225ac366429f88620b820f0c29f03c1125639184b10e2112163f988f6890708a430d441f8eaa0b5c3b1435d8ad6165a163c6e10ef21c2c39186c70cde1e02139c6c90d5e1ba4349821b0dcd09a637687590e521aec36a869f0ab61ce212fc35f10e5091e12f86d2843b08d444641fb8d62064435641f3831625041e3871b0d4a17cc39f41a18dfe1bea0c5c83d0dad05fe36986b90a9e1c420b4c70b03221b820acc7910e8d03ae19f842904e61e7c16380ea824b13bc43740db8556012406d88d6823b141c359411389fa1aca07fc3d10b2e03fc1fb410b8216044c10e81a0822f045c20040178dfa125c00b849509961c7a00bc0170dfa128438b80170a261c0437e84a109fa132c3bc40f189fa1c5a03dc09b03ca07cc0fd85de802f1bf42528017121e01ec26586e080f7005c37e84a50e02010e27e86cc802f005c2e088a50086204437e849d002e1b140218733024a1d4c18c80f107d61c0424183af09860cbc497842703b21aa4390826501360b3401d859d0b420bb42a3807a80871bf424e8017024a1d4c0788733090a12043bf83af125e0cbc354803d0316010c36240fd83fa0474431815902d203f2092c01712ea03c600b86fd093a1ccc092835d0dfa127400b84310d8a10943bf84090e42107c2a887cf002e102437e849d084a1dfc21886c50e42107c2ab85450aa21e8435481ed0eae00ec19686870c3e1c0423f84d903ea214c419805502fe091c04a84d3017602f43c2849900f203c43d282690ec9136637e849d002e1b14380892f132e070426c8784883f1bf424e86a903da00ec380806b03e2041c09381310bf624ba1aec6fd002e127439981250d520cb421886c5084a1dfc20484850906120423f8753031609ac49781f5106605fc04a83030b3a1ed448982e509a6255a092c6fd093a005c380899d06b903f608e8124802f005c07e82e18fe20b821f5c01512dd03f62128431083e07d426681d90812134438084cb07d6081449d84fd0e021bf4250848508fe1c6c3e186b301fa262a20fc017102a0b862658920802f0b84271801712410b8600b84cb1235005e2688701099613340b780170d8e1d543c385a50e461aac0c481ed05c2)))) (q (q (q (ReplayFast.packedGroup 6 0xfc42cc85b90bea0b341c186f509e2264c22d811b05c909d61b187f7103a217c0cd861d0432112426f425f8ee601a41bc42598ee201a412b88d909bd0956034836306f107ee0ec81f503ee125c35686c503f61aec35b89c10d1d094e37b86930dda1ba4357889b101a1b22127c131090508ee19d822d0463132c3a9422d8676231a10fc8fb0ea505f649a80fa827f07e409f817d10a908762158830825f00ec2dc812e81330b5c1c680990601082e1cf88c282ef0fdc0bb83f28413103c0c78111034615842ae87b50f420c6c273808884030e8c278416783f216c201bc1f7006d04661a584c0802307d409e8010820b0da447084db0232059c08241ff83da07c2008c1d10fb203a400841d5849607520ebc0491261075601d805905e6039c03a82c90f8e02ea0e7c3431166016407381cd855205ea0e5c3450c8d06fe0f6803b10460bb429e806e834f0b7c00b82e90b2a02ea097c12f00310086010884880330c8c13582d7096a15fc2cc83030fba026400c419583ee10d20c3c98309961c220c1c347098d057e27080dd0dc60176047805d057e0ef2087c419089a043c1ef407d832a01f40d3404f832e146428a804f0462057a0bec8dd03ad05ee04782bd07360c2a0bcc0170b16178417384df0e89054648b857a8277128c09d40f3810203ca035c11b00d5029617c80a4829f0f341f440ad896e118a053c1970439024e1e68438811312dc3d6405581120152010c0a700a9004e009809280230044056401d803a0b4c16f801700420ba2035c6bf0d461cb43be806b0e31052e3c586c500d61cca094c6bb06c61ada08ac9d50e25038e1b082e6819f1b7c3a287530dee02e435440cd810a1a9a065c71305aa1c3a060c14f0e410296286820b0d960c042fa809b0d3102862ee86970d66079437240918e321c4434b86b30dca0244386409d86462622045c4690e790216042834b0ed6247c058878c810b021404e877d0982198444a851f08121bd42668550810b1304042851f0dba19840c786f4810b022c3a080a10e6203043a88319013a1df425a875711f21d7c3c5836305aa005c33f86450c3225643ba84310d8624044ce87c90dba1c740ec821f0fca02140658569014a198437a40a583760292065c21f063212d41b182d512b21fdc41f859706e6094c30383d1022903063ab80c10dea17040458741013a23e43af82d5002e0284398877d133a0e7436e88950616063c36182650196134c3c140c183f220542e0408b8e3a022c3af84d50f1a030427a878a81830544045c08b068e1302045c0c10f1a022c058c4cb0b81022e05888c90d86199437a808b0dba063c1a380a10e6202743be84cb0f16127c2698783079a033413d80cf0ea20e7418540cf84d60b5c06540cd8d861c7437a87310efa0e8426b87070562099432d830b0ea1032e25b83cd10be2632060c71d01161b7433286f5068e02742718757112a10243be86c311fa05ea058c347098a02c43c588c90d86199437a834701421cc404e877d019e15a42b6883f0f6a032c24080cd04ca196c3a888b901820c3a067c6f50efa12dc268894e819702c43c5808b0dba199437a88c90d8607740c7834705ea01d40d289470193134438340b1868e02c403a82f48163022c36e849f0cca1bd446486c303ba02743be818f096e194438e821f034a15743d080a589ae253a045c1ff0149021e04581ff0046032c04383b704b2097443a8969036d021e06481ff068e12f40718087074e02c2054c2d50e8102860df80a90142135c43f40a98d861c1c054878d019e168c3ba80a10e3a01cc1a6809d0efa141428f8665067a1b7414a866e819f01cc1a6809d0a3e1f7c40740a989e60286054875101420edc36e40a18f1602a43a88459033a01cc04e89610fbe0282054c78b0e3a01cc140809d0efa02cc17c81290dba02a414a81bf0baa258429086f502621c0c36e818f002e2264067856882530d3428f40cf90be05ea054c6650fbe0674039809d037e0286268880e813b027448a80cf12410276067878d004a02843a8867f0c8a186437a871d11d202a43ba814b03b208040ff86c30dba128c08884f50f161f6c39883e309a21c1c2d381790ac215743d885eb0f42093c3098129126608b404e82fb0a3204b4274804f08d605ee266878282f31864322867f004a1e3437a871d0dba128c08884f50f161d442d385610aba1ec43d08555049e184c0948933045a027428c812d009e0bf416b8151899e1d7a0a5c0cf098a0d2c49041418f0623e41e3825f0ebd033e067854a8277063c088881681db109431980a8819f02843a884d50ebe0b5c26e80ed11961bd438e850501520d2c26987751272147c3c188ef0dba0f1c10f818f019e14e42f3855d09be108c1b181110e8217ec36140ed922a1412067c8cb02f21bd2054c7eb100610943ef8347065e09d433d852c814b0d1c26240a181521e2c052842b0d8610943ba8409100a028401386f50682147c26986dd0f060774088827d0b6a159407b84d70e0d02a640284cb014102961a084c081430d0428f833104021cc41a087eb07c61e34013871d04021b0c1a084f50f1602cc49080a10ebe217406187d28143186432280250f1a1b7437a818f0e3a23a43f587750222128c27a878b05f2134438389470b4e15842ae87b10f4215cc12781290c26082406880d30141) (ReplayFast.packedGroup 6 0x1b64396873d0d46022c4db81eb04b2264c35f406b802e12d4094806b0c5a1b6c41b85ff0cb21b4434882bf0d9d01ae00b84b5025213740c8821700d61cbc3928699079a11041b180830a7205e2035c017096a04a40e8826b095a0b9403583631326097a094c6d50e5206440e881288303005c04c81d1030212d413582e504321b540c8812885cb005c39f869d0da1086610c862d0db620dc2ff86590d220afe13a85b88433254c44d86a483a3046c20c841313261dc207fc18709c608bc26a850d0b1e183404c80ff0826060636c81810eb503fe04c8017025203fc36c81818e7a226c35140ff802e03fc4aa82c282531d6c4aa875c80e300d409f8279030e134c1a1801706920d2c19d831509aa01c40a184c306d626cc204806b0302074435a86bd025209f435b41d192ba1a440f286c8830306040da414389ba13540a141b58d5a1aec35b889b0d1d060604c8421028e005c13481550e76174c368415586c609f436b889b0d4101c601a813f09ba09e41a1834906961354038814383b2141c24c40998e521b3c392889b0d3101c626181d111e20262035c75d0e7e1a9436d86c103d6226a01ac23b09a60d2c1a1833b00e2050c25c80350ef61bcc408806a806b08ec0a184b9027e09e41a1834b0676110401a8811117a01ae1d781f5104a00442128046806b050c038813f09ba0d0c00b834906960cec26a808b0a1a21ec1d781f5104a22ec08381550206189446d8035036a0834035833309bd050e038813f04f2061c11d84d309c60cec1a1822f002e0d241a5831509aa050c2cc87f7103a0afc22081810e5a190417283d5111106061a1818704f204fc0a1859909aa0c541a5834909a608ec03882bf0a0e138c19d822f0e1a20743fb85ad0a0e1c3c2208507138a007426e801706d610940fa81170d2e1c4c33181150dca18c413284df032e026c159821907aa060215fc5990fee167400b877b0eba1cbc39f86a510220d8c36087e904ae1dcc21281bf0e35050e038813f0476134c271833b068608bc00b834906960c5426a82bf02861fdc175877b0eba1cbc39f86a50de620441b182cd0fd2099412b8773084a0fac21342eb862a0d0c1a584e3067608bc11d82bf027e09e428386e506860d2c1a484e3067608bc269823b04f201c418a82bf028616b400b8187027e141c0cb8597078e1c64386870f0d2e271c3e182cd04ca045a172c4dd002e185433c875b0e7a1a8c04581810432137a0a1c34b027e09e40a185070d2d050e2b4831506860d2c271833b045e08ec15f818709a6050c37989490e35050e2b48143062a0d0c1a584e3067608bc11d82bf00e204fc26e8279030e005c1a484d508820c4c40882e512f20bac08b8265059a1bb435787490dca0d8c0df85e909bd0bae1f182eb0dde0bb64a4871685d70f1c12b827d10fa0d8c0cb86ec85cb0c541a1834b09c60cec117823b057e102413c813f088201c426e81870686135444785070dca1f0c38981970abd0afe43d83af03ea209404a88bb060205540818383008e13c41b58892828701c40c3823b06920d2c39686990a361b9c4de887b075e02661fd820080e304fc13c81870476134c271833b068608bc00b834906960c5426a83f1096a050c07f8861014a0e0c278845b05860f3422082bf0b721e7430486670e4a1ca434c86e706c602640e081970d6a0d540b7880d043219dc204807085871cbc352841b0de50afe2e187f7002e0f34220885f0876065c0cd815d0dda1b9c349865d0c021ba40c0c3630c3903fe25a80170b3216743da80ff0f3a0fd442f40ff8b3a1ed42cc881d0fee12d400b86430cfa185c3ae872f0e7e1a941b1826b082603fc30e8219089e137a0a1c23b096a0fc409f827909a6138c19d8343045e0d241a5831510f60ebc0fa8825012a22ec0aa8103028606042788383060216743da8507120d04fe0c3823b09a6138c19d8343045e005c1a48315027e0afc25a84cb12261e1439985b90b7a217c135859f0322065c18186df05d61bda15fc13f0507132c3bf41fb8832276209fc279030e08ec26984e306760d0c117801706920d2c18a84cb0e661aa409f84f103f61bdc25c81970136256c26181d9043626e4141840504ca0b342d080af12921c82141c4c303b21aa437b809b09721d14399812707fe070c2b4856f0fee167c16681170dbe180c04182830acd045e40883eb022d086e25c8493056602bc132862683f707ec26183fb03a107ee3548745030e005c18a84d503b212fc0fb81f503f6086c36f84970322020c10781bf0ac2069209fc34b09961aa40c3823b09a6138c19d8343045e005c1a4831507060e8c27582bf03de1bdc09f8908857f121c247895b11a61bdc4c4872084f3061c11d84d309c60cec1a1822f06920d2c18a84d504f21df42a582958e621a9c3a08187002e0abc1b58425052a076424784d910220ebc1f586f50c22045c448888c855f1d7c1b184dd0e621e0c034877504ae09f425483e306fa20442f389bb09bd0a563538741030e005c1b5842503b2136440883af07d61bd44658117032e026c13282b284fb095c22184a90ffa112a13cc34909aa1d7c1a1874109a60cec1f8827909961e2c4778363129909e62698783079a08ec25a83490e6219fc30c864506961a9c26a875f06861d04271833b045e005c18a827904ea152a13cc73104d6)) (q (ReplayFast.packedGroup 6 0x1c82031c3c709ae061c46789b50b021cc2029c001098210ac36186b3008f132c28386c4808b12e42af4039878e007600e8782806b1d4c3a885d30e9d0076283871a80371d843af85d30eb9003e38b84cb113a1dda000c4cb0002003c1a4881100360f8c26984d709c60cec1a1822f002e0d2c18a84d5006a07d400880470b9e1f6403a8127003a1c3438787170e36045413e8720803b115c1f18017003a1d14392869b0e821adc01d80450aa607fa00ec9db0b221ec400e89b900c900d626a831506760d0c1a5834909c608bc01a822709ae0004269800f1022006c01c826500c6014c48182410b2611cc20340398142005c01c81a080a700d402d84bf0002003c408834b068601a4276840700a606cc0db80dd00cd01a627688a080c7089c05084e3045e005c0d084d500c613b42004063802e099401cc65502a2007628382ae8037000400784d309ae00d41a4834306760dac21284cb03ea045c4818039099200740c680e502da0efa007c00109a6135c0c3803506920d2c1a1833b062a1354007823d047e002c23884cb043a127424c801b06d60724291401b89c608bc26a851311e601a40da80990036018c39d875911361b5a031c017078e10742c086d102aa1b5200dc0170d3e1a6c350841d02a9003e03184d70b1e00042698187006a089c271833b068608bc1a4834b062a135425d806b1366269c134800f04e6006c0f281df0d59006e123809b002e23cc446808b0ad215bc0c583c707a61fdc41f801b0e7619d431f86bd104e01fc147886506c20e4a045c4b90f5d01ae03184d70b1e0004269803509c60cec1a1822f002e0d241a583150762076425f806b001e022c39387370e9e1b4c29b87e3010610fc0fd408b862a076425f808b030d003e26984d709c60cec1a1822f06920d2c34c86a108ce1a9420c843f001d022e00b84e3045e163c035808b0dd21b9c4c886f30d921bbc0418257078e1692045c58f044e138c11780170136223410d8569031620fc0d0820f03e501ae3a886a70dea1e0c3ba809b078e086a031c00109a6135c01a822709c60cec1a1822f06920d2c18a84d506d610940318903003a033c11681430529018e000842506d6135c01a83490696240c10180390992039400e83bf06ea114c0a9401d8ab2023a000c33b00021c44006c4cb118a1d4a000c4cb006a000411e823f0016134c26b833b06860d241a58315076200340c384e3045e135408d888f003a1dfc39087330d521e143c589130d8a12d413589530b7e062436f80b712ca1e5200ec01700c61fdc00e895f096a022c03585070ebe1a9c322867f04ea1e0a045c70d0d2e1c4c318871b0cc609d2031c11b0afe16e403189070a0e013e08d877d0ebe1a9c32287310f061b0c25a812e801b0ad40c384e3045e264c0fb804f0b3216e40068913120e141c3be85f50e61013e477856b030e005c2d6895f096a0d740c884c30812013c022874500cb275c42d404f8e821cc43ba89cd0db901162d68507138e1c3a006c01709aa15fc2cc85b9120e244c108800d0e5a1cf40458258801b138c035822f096a21842b5826b06060384006876d081a14bc031817704aa028a006c7730f3a1dd2000c4d7030e00d411384e306760d0c117801706920d2c18a84d50a1a003402785410ad215fc2cc85b9014a132c0328197012205bc1708923062625e402280010132194c34f838906c6027c1e7824d10e50246271822f01221ad4347841b0d7d02460c3819701422162032c0a509aa1ba437386ed0d26197430086f104d60e341c48303012e0194357841700760a24126876507ee0f340484065828e05bc218860d04a5013e19d850d09ae061c2718343045e005c1a4834b009e1ba437386930de20194048c4d30de5019626a86ed0c5e180432e827509961bda027c575001a0cec28684d7030e00d411384e3068608bc00b834906960c540cb80910e5a1cf4351859709a61dec16c83d5009e1afc0b786d90e32083c44f404f813613543ad86790c2a19040cb83b100760794446856f0a8a167c05e80bb0fae064c06a8079009e145426585490efe08440324091801a135c0c38035044e138c19d8343045e005c1a4834b09a6065c2868597079a0b0c35285a1015e01164a48529012205bc366400d8676135c0c384e3068608bc1a4834b001a1cac3b886ef0d4209ac16685a1015e0bb2006c33b0a1a135c0c384e3068608bc1a4834b062a1354006872d0e7a1bc412b8197008a15a418940458e7a005c3fb835d09521334045400d86760d2c1a48343002e138c11784d7030e01c42868315119a0f1407f800d032e165c26b818709aa0c5419d834306960d24271822f0a1a005c03888cd01fe00340cb80a5078a00d411385690afe16e403182bb008a182439287290d320e3404d85a90566071c400826d0cae0b4403c89da808b1e7426982c2801b0f1437486e70d26095c1358303001a15fc2dc828505121db405a847913b100362d68045001a133437b40ff878a0cec2868343002e0d2418a85990b3a16b41da87b501fe1ba4373825704d61db4142847907b503fe2cc84d7030e138c19d8343045e005c14540718a1a1df437a8071078a065c128407182e61d4201ac4d7006901ae2838730806b08ec26984e306760d0c117801706920d2c18a84d5030e09e409f84dd006a01c407f818100d6) (ReplayFast.packedGroup 6 0x34007880901860072007c00100161fac260842f086200340428915006a006c26b801f001e0f3426585070265007e26b8187003600d4269800b001a24540008085133a1304218842f07b213543e186cd00ce0f3424f84cb0265006e01a800b001a245400087eb09a602144ce84c1086210bc20484d50eba1b043bd871b0db6007c268801a803f1bcc098818f0e5e09ac38d86170cfa190c0c38705041e16bc15885690ada12041e783d1107e15d43da86070bda081c30580ad02c6034400f403589a61d3c005800d122a1bac00084c108621ae43f5874d098a1c4404281d90a0e07043a985bf09a202bc3a1401d873a0c2c4cd82aa801b134c0058001098210bc3f5800d073a135c00e807f08ea04e200ec39d00160004260842f0416235407d82bd0f1d0036006800b00021fac38c877d001f141c141400d801e002c00084c1086210bc20487eb09aa003438e870d0e261c44483871b0d2e1acc22e826b05ae12d42de803b064614942cf818507060b3416486e50f1e016c23a823f040100360058001098210c400680470d850036006800b00021304217801d0e62141c2658732803b007426b8186803b09ac007801d001600042608431085e10243f584d507620ac401a80990072011440c84cb0181011626586de8073007413582b107621354000800b0fd61304204842f086200d42a5879d0b7e02dc2de854508ba12d40c884ad09961aa40a5805100760c8c0cf8383030a03bc293403584d600d428386dd10321bd201ac191093e025c25a82d7095a217c33f804e803b1e0c265801b8a0e1e12007c00f00360f34048401b801e000400587eb0505003e000800b0fd623041e6801c8017000426a84e3001e00d422d800b0036014c4ce88190982131420481fd00c6134c26b847308e2061c03683a3099623bc22a8069008a00e4026404591de223c45f822f030e065c03285710e1a1c4c022871080cb141c4b688c5063a0a52026c0db009a012c032808f108501a601a806300a6267400d800108e2132c26b8187098a07f40ec881900161ccc04c86c50e421d4c37b86a9007612e4191809b129219b42b7406580ca22fa026c04d11c20eec15482f080cb126c0ec819700ca137c10887130e221a5c35982d7013612e43868323007619b42d4406583b2179c2f4827f052e17141ee83db020e092c17a81ad02e2056c21d871b0e0a252a029c05300c7000401a84eb09a6006c49a847501b205f200dc00b006a116c007800109aa134c26b84cb09821314323855b030e10240ec856b0036206403287210dee1dfc36286950b5d006e03480630035002e1ce8001061a002c3f88429000200d4262839d00e2235414883c101861e3a005c001006a0e74039847308e2202449f800a80e7000401a839d11aa0b140be807189a611d201ac00109ae00d44ce881900e201cc1ce807e80e700d4000881900e61b9426586f70a0e1bd2039c071006a000440c899d09ae061c00784d509a601fc1c180730e1a1c4c34b87110e360c8c16b83c703de126c265872080e701cc1188035133a01cc04c84d7030e000440c807100fe0e0c2658733013a1aa204cc4d509961d4c16b876080e7000426b8035103201c44ce800f098a13540ec807f0706134c0c388c500e60b5c04bc5070ebd01ce24d80730a0e0332039c229032e022c4c483c706461cba038c4d7000200d440c84c1081213140fe8429133a01c4286800f03b20194039409189961e12039c4cb0efe1b143c586f709a6265c0988785128615b2038c001073a13c446a830d052203a43c7406589aa126c0c38065125a1844269850700cf1acc38986e50e221c6c16b891080cb143424d80650d661c4c38c86e50e2204c416b83c50c350196286849b118a141c3af86f50d861df416b83c5049d00d6033805309ae000401a806500e21d341ce880909e203a4481817c80e3014c0328719006a1cb403386f109aa1d6c00084d7030e0b5c039855700fe1a8c1c1809c80cb019436680350d9e019c36484d50daa014c26b8187000224d4348807f07060e7436982d70139019600780350002019c032805309ae1354039855700fe0e0c1ce80710996024410f875081230b5c3b0875f0a0e1c4a038c50d09460f140c3807101221b9c34986eb06460662048c3c5094602441e28001098a076404b85070461025e11484a30116141c26586a881231c343728697096e16a42cf841b0e2101fe2788903094101ce01a80010982014c21a40358996134c45a855b0002130426281d90812019c032805309ae061c007856b11de01cc03f8035119d01fe35f86af0d861b0435c839d061a13c404a822706160994473403589ae044401a83dd073a16d42788565044e0c3418581a301ee025413289b713761e1447386f680e7156c00084c1098a07642048187001e135400dc8ef0ad622d400d406780ca014c26b8187001e000426a84d3099615ac45a84c1098a245420481d903ee019c11e84f1073a01a40ca88ef0037233c03982d700361aea039c06b00e61dec3bf85d30d7d01ce25a85390b560f74131811d124d01ae38e86c300e619bc3be40698e9a1d3c3a9844302fd019e1d18201047e002c3c782cf0869019626584d7030e018e0c888ce80a7134c2658053003a1e12029c001098a07643ff800f00a6135c0c384d311de018c366871d0ba6))) (q (q (ReplayFast.packedGroup 6 0x102439182df0f0e13442128431085e061c3c086c712f61cd40c489150d56008c0fa88190d020cec08387550f2a1eec21640238d8e1aac01d81ed065a0b7c00b868b0c46193c3708169041e020c27c85610aba158c41185731002151403782e705d202fc084810d06c2093412283a880230b7c0ac876311461fc400884d1030e0b7c45187f1121a1d5439a8723002e1e1c3c684c302320764355801d00461be410285e31292026c045856f079a167c3c0830304ca100423b8117058202e437040238d560b7c00b868b0c46193c1d789930dc21b1c10783ab00ee09bc0c4842109f20d941b0824d0ac20e4c4e8401d830e065c019816880231d543c38779078e1e3416f81590ec6005c00287350ba226a42ec890d0bfa16ac2d987bf0aaa20040e984a902320d44355893d01060ebc3704005800a001e26e8028800b00fc00880470002008c002845b11f2107c08c81ab0ffe001c37c83af043a2684335852d008604f41248120800f06ec023800100221e4c01187ff0e6a001426184c1062a046435581ab007e1d5400e8723000e13440fe81870b361b1c4a481bf0ad9001e008804700021c8c01f8755000a008c3c981190d56026c25c84c303b21ffc39a81ab0e8e20ec0c78007041e01362688186808f02c4490404583f2060a021c3ed02061a3201fc043007e1d5c021c01d002200143f884cb12321dba020c08313b1008e0118011003a010c00080448047004400e804300021d9a00ec0110f1a132c014878a8023008c02680410ea213cc3c588f9003a0e2c271802505ae033400886f501360c042d080af000a130c0ec85df0191010627180050fe20102011c00510a1004602684f30f160334042892509c6001422d83af098620ec3f7892103b207dc3ff81ab0fe22694417875109a2148c0c3813d041e0644346824b1109001600887ef008e001400688f90022007449284290ff2138c21284030856013c22f83c7019a1b0c0288343001e13443a8818707160c8c03d86f50046206441d40518e2a0042027c01109fa1e0a023c8f9002200742718925084a10a416a82d7105e011c3c1874f001e13ec3b74047802223e400e82d5105e0b5c492842909c6109422f8751001e010648f876e803b1d7c22f875c800b0144008882f009e007400684e3008e20ec26881870336065c2478925084a100c21487f904ae005c21583f111f2102422f846d0c3219fc066875f0d861bd4196803b03ea04d400282a30fde07b407980530aa615fc27f82b70b0e1624020854d026e0522029c5ad0fee0c441f04051802201343c1404f89ca004200ec011105e005c2718925084a100c214842b11f2013c02887830c86185c33e875d0d821cbc3528257065a00742d687f70b2e043c17483c9079601e428c82e301020d8428e401d8022249421586c108521cbc02786a500760cb427184250806095c3c184090aa615fc146828904ca00740f687ee80a30044417801709c624942128403085210ac47c840908be0f1c30c867f019a1d7c36187310b2e160c196803b04ae15fc2238445028221cc15b836506b1013e008804d0109011e008892508561094214882f008e013627e87ee808f02144d140118022132c006404588ba1da2008c00d11f210243c68787008610ac21284290d8e100c39a843f078e011448d89150d56011c3a381590ba2268419681f5103212ac19d8010808f0d0c391881909a21b842c08186808b24843c6847b008610a439a8425080610ac3638787001a102402287470ba2011c2fe800b0b661aac3f3832d0f95011e268859a808b003437c87870f1a010c2128403078e10fc214873508561b1c47c84090686003c1b883250eaa107c2f1813b1076021c355832301360754178400d801a1702021c6730f0100fe00085c0802300444e74039884a015a01ac45f03a500a600f850080470d0c38e81ab06e2102426284d103ee0bc40c386c30496169c0888484803f13743ab80010a09007622d847d0c42101a00dc01d06ee088400d401d803a1144046822305ee0f9c0dc401d803e00741f781b109c1007e17b801d84ba0014270401b86ee047c0dc8377023e0dec22882ef07dd004e3db8088801f004c46a839f0002003c005833b1166090c06b83c309de05ea009c33b0f72002c000801b0026082c06b800f024a22ca00dc33b10e1004e19d87b90016004c01481d710dd004e19d84c50f72004c00585c91059004e005833b00021ee426281cf103207f41b788e106e210d4009886f04ee0ff417a8055035e0594082401386762354187839f11ca02ac13082f480170cec28f80850676002c3f88409001a245426288970026006c268858f008613f438b86b30dca12cc26684cf0e36032c1c0401b912e000439187790e6a1b8436381110e8e006c1ef85b50aca169c4e9401b800210fc266878680270cec19a8371018a0f0c0e688b2801b00043ab400b86761304212833b0cbe008c000800b061a0c3c1cd827b007e0054006801301f20ee400d83ef057205ac2708756803711443ab40138002031c1e180df0026003e1b88756801b023c156804b0571002e19d84c50186002c1c182ab07820af446a400b8676025448a84250cbe0214000800b09a21d5a005c00111160cec26281d9030e08143ab84cd12f6249427485f1052e177c4cc40018002002c26084c5085e) (ReplayFast.packedGroup 6 0x1912014c637001218fc0038639002e00a4322403785fe0d9c02d80268053095c18c82d3005a00c4193857f0afa1fdc2aa82e307660bfa004c0090c52001c01180ed0c81009e014864e8013008c320800903b20dac004863f004e18b40f48630804f18dc12b800903b2001c31c831905a6005c0158031004d00260048630804f191420c82890afe15f42aa8861090e014a004c281016600f400386390c6e0c6416980230c8200ac01680090c7e1094013862d01fa191431581bf0a86167400f88610c7a12c4000864e804f0b4c015802d010602ec0d385410a7e092c41f855507da2184083848b0731002605980070c7218dc18c82d30502008c320802b005a00c412b81a7010618b4004862b08561fd4322834f08320004144864f0afa12c42aa8050801318dc12b80070c720c64017802b0062107401c400780461904017802b0062001c31f88050c6a00243148631004e18ac20e81ed006e18dc196825700730a242c280b700bd00de31880230c8220140038645001e143c31e4027801218a40118641100a18d4003863f005e00ac0168811085617dc31687b90c5e183431b818f065a095c04185670912069a004c0230c820d040048631076e18b40118641004e18bc0ed88050c6a001c31f862b083a207c0888553107e1f542d3804d0c95001e02780070c6207d431680230c82009c31480370c5610940758635005a1fac3dc8315067618dc31e83290a8606fc3224007809e07640118641084a00bc01580070c960a7c3f886450c5600e431e88050fd61ee431a83150b761084083864d0fda053202ac0230c8200ac018864508420b2c31584a7050d013e011836b0c81008e0238023095e193c000863d0c8a143c3184023809e016402a8639008e013c20487b90c6e00bc015802d0046130c260863503b20c541a084170c5218ac4c9816f0c5e18b40c7898e809f00bc018804f079a0f14321863f00c201741fc404f805e00ac15385bf016e018431f8063009e018c15380610c7e16fc05785bd0fce011c02a863900ce183c032863480cf07640fb839480cb015431c8047005600c40324063854e018431f85bd0fce015431c8047005600c431680630a7607f431a80659036131431b83151069018e023862d054e018431f85b90b5a16fc02a863907e218ac031862f03ea2064032881b067e041c31b87cd0c69018e02a8639008e0edc31480b7005e00ac0f2806680c316fc05b8047005e00ac030862d02de18ac031806780be18c2032c3b703ea206c340406380aa18e402383b70c5205bc31581ed0c6101862df80af0b7a151402380610c6e018c317839503b207742fc862a80c7011c02a8639004618d4015802d1016264c314862b01060cb44a24061816e011c02a8639005e00ac3dc881b08620764318862b00bf07c43224047808e192202ac05f00aa016631f840b0c89015647c863b05ae12d4016803100b2016c18385a1015e017c02a80610c5610543224061898607644c9880d072a18b202cc05f00b2192202fc8f90c760b5c25a802f005a00c4023864900b60c1c2ce87b507ee0fe41e6864300bb134c32784610c89016e1c583850022000431e40598822191202bc4fd0c6101563228031005e102425a80550c7e212c2de859f008e19240168059006200bc20484b500aa18fc42585bd0b3e00b402b8307070a23e431d405785ae18ec26a84fb0c9d01560238649081212d40178031085e191431a80570c7a0c7c02a857d0f9e15541fb848d10c1015e02386490c8a102425a802f005a00c4000801108c20fe42de859f00ad016631e80010c9e015e47c863b05ae0e2c18340558c6a0c7c326405185f20c64455404f8c5608cc31840478c8a142c31840338cfe198c285850f09fa00cc3414043800213f400840418e8217cc06640338d160004338402989aa18ea011c42f1025007e07a81ed017900661358561107e1ed40bb8018802300442668882803b0d241b884e110ce0bc406e829301ce03141e14015914610bc21481870002007c0ec801512c20074458401f8ebe1dd436e80a900d5007625784fd0196005c38b86b30d9a0f1408881910aed005600b888b101e00740a28015041e2664266871901960a6a00ec159058d00560a284fd13321c5c3598719078a0822008c8830f0e1e3400f8779087e00443a3891b002a1b841a184c10812128c1b884c509a2076400e818710ce0bc403a824b089616d42b288810349005648d80110e8e0d0c28f80110e8e246c1a18819003e13441b8878d098213140fe897b00b20bc43ff80e70552023c437826100be0b0400a88a0803f00443a3891b11061f841b883430982007c48a886705e20f9412e84e101ba0174073401f80221d1c48d83431106130421884d10fd60182008c92105be1e34002801f11f21e4c3b181590022008c20482df0f0e1e340028779087e0f1c01486e100661cd401f86ab122a002c37c85e3031e140a01fc32d008100ce002878d00521b843c3843f0e460b7c00b868b0c46193c21484330f021b1c426826303ce044448a85ab0b6a1aac3df85650106074c03e82a1053a042a014c4090f0e13440148735085210cc298897a805313440c383c7087e0b7c00b868b0c46193c14085fd04ae0cac2d585b309561efc40087c103a60b8c0ae8161054a0a841b2852b0a2201e44ce86aa8047)) (q (ReplayFast.packedGroup 6 0x1c00b874105aa0cb400587f106761024262881903b207f437a86c3007603cc0078775084a1df41e6824e801f065c16a8257078e157c009861b088e11141c7812d004e00ba005c0cd065a23e401182d50f060014012801104561d441c5898909d21bd42f781f5075e10240ab877504ae0f1c029400791f21cc4005800100220dc41a181cf098a20643a881fd003e1bd2001c019030e002400680150016000400883b1033a0644107800f07b223e40248043019a009439881e9000606ac1b88343099a013c2048431084a0bc4453825b0f060bcc361877d005601d406e803b079a0694342800700421d42001c0cd03d2186410781910456005c3a0804100360b54041832d0aba158c3fd85eb0ae62004482820705d20344069835302020934274802d000605d421b802908de0f5a007c0090002004427e80090032061c1078191033a0004008822b001a005401e84cd000200943ba8011000a23e43c18023078e006c007875105ae0e2c468401b8e82010416a8820803313440064009801a134400680150011004e1ec887d11a208d44c8400991f2002c34b870d030e00040088023003a133438d80190e2e05bc00d80330d66032c387832d006202843728205002610943f880090e2100c6000801110320ebc19d87c3008a1c42017c03100520e444684019899a1c6c00280010046002c34b86050e3a1c3400883d9083210fc1e3802f01961c3c4e2832d13b216ac03c80810f7e00d43e082a1053a05840ae8018805f133438d83c707b2001400586970e1a0004008800f06861c44262881905ae0e2c19181d90dca011c0f7401d8002008c00586970e3a1c340c386cd03221334002871b003a00bc1ec8419094610fc1e3803f0e1e003c1b883430e22125417882d7049621f2017c71b000a061c36681910002008c34b860500221c5c025804f002e032c3878083065a0134109821500a21fc4261871103b20e2c01783d307aa01542f585550af213a43eb8037046e00e202ac58b0aba1a22017c38b0322071429a88d10b16099c071802e80a31c5c38d80050d9a064434b871d0002004420484310f8612b424e86b3079a119442f8265007626042a080bb06760254187404f83560dc41a184e107ca0bc200ec1870d9a064400586970e1a0004008820d044a007438b804d0e1e06f40d5834304b610243e18425114e0bc417983cd00560374342846500422602026c04b0e2e061c36681910c0a000400884a505aa0cb4026855d0bd615544e183cd07a60f5438c87c306d61fc40ec871100ee0e2c17e802d006213a2026c1a910ae264c359404b8002004425784950f861fc200ec6cd00161a5c38e870d07b2106421f83c7003a00fe16a803e803b002c38781bd06860bcc06e836d0b95002e000834b133a002c48a8085112a178c025801d099e008c02686e50d661b34388818f05ae0e043de404d80860212025c34b098a076448a8001112a021400884d10fd613340c3820509fa004a00ec001010a03c400840158692130421980010022005408986c2802b0d24006804f0a621304219842f098a1ffc47c80010022012c3ba877d0e3a1b742688187002a153c21e801c8097133402780010022261c29880010022051402581910099012e00080110ffe22bc000801108be0d2426281d9108e1304217840911f2008c14084af01e210fc43683810b560b5c16d82dd0f9e1efc427812b0126012a027c0010ffe0d2426281d9098210cc204801109a213340c38205002626141028013111613f42f240138e361c7437287190d66065c009404b805a09c2024c0490047008c008404980020dfa023c47f046a0a64053404584d6053a015c01706860dc443384c505e207dc21a802b07ca057a009c013038100f636e84a30ee900ce359870d08421c72015c0170096012409140238e2613f43af40198056008a003c033000e006201cc033000e078201bc00700660d5a018c007006608e2017c033000e19a2001c007000500b600385148057001c2884029800e00cc3cc40278066145a011c0330a55007e06686c30ebe0c8c16b8009871601ea003c047005a00c40038639003e1554014863d001218dc1698317006d0026014863d003e15540118641001218d421480070c7200b401880270c9e135431d82d700b60bfc1838321097200ac3144027801218d401186410b8e0764014863d003e15543d08429000e18e4017802d006212c41c38027060e0c842488629038600ae022862e803f18c429f80090c6a001c31c80230c8200bc016801f0c5e12e4014863d005618a44d6862d031e076c0e1856f0b3e009c18b81cb0c6d009e0168031060a22b41c38026805700ac01680f503c60c8405e401f8046190400486350852228c01c86370a7e008c32080090c6a001c31c802b005a18f418b803d0c5a26b4314801f102218aa01ec0390c6e14fc004863500461904016832902ce18a201cc53f0046190400486350852001c31c802b005a23ac022862b0c5200a431e8321003d00a6004863500461ffc32040098c8a002402b864e801319140048281000e18e4015802d00621354000863b0c7a0b5c02d831f05fe16742d083b50a8e193420c84210c7e18ac02a89af0c5a18a431881e90f6500260038639005600c431b8319001218fc12b80290c7a000432784b100a216741da82890832) (ReplayFast.packedGroup 1 0x184cb000213da001c5010003003426589210012010c00180010022002400c8187045600540068619019a009436e8731099a001447c87830046)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223214 : (runProg 6 (evenMask 217) (s2223214,get4 s2223214 0) p2223214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h96 h120 h122 h123 h125
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223214 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1421,(R (R Z2641 u113 113) u123 123),Z3909⟩,⟨Z434,Z1799,(R u57 Z2916 57),(R Z4008 u120 120)⟩,⟨(R u1 Z811 1),Z2193,(R u64 Z3275 64),Z4080⟩,⟨(R u71 Z1155 71),Z2380,Z3656,Z4157⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1525,Z2666,Z3936⟩,⟨Z496,Z1869,(R u57 Z2954 57),Z4025⟩,⟨Z892,Z2230,Z3331,(R Z4100 u96 96)⟩,⟨Z1290,Z2416,Z3724,Z1290⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1581 u96 96),Z2755,Z3967⟩,⟨Z556,(R u71 Z1994 71),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4043⟩,⟨Z945,Z2259,Z3433,(R Z4119 u120 120)⟩,⟨Z1345,(R Z2486 u128 128),Z3801,Z1345⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1742,Z2811,Z3988⟩,⟨(R u7 Z704 7),Z2137,(R (R Z3210 u122 122) u128 128),Z4062⟩,⟨Z1022,Z2334,Z3568,Z4138⟩,⟨Z1380,Z2565,Z3873,Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1451 u61 61),Z2647,Z3915⟩,⟨Z457,Z1823,(R u57 Z2921 57),Z4012⟩,⟨Z847,Z2214,(R u64 Z3280 64),Z4088⟩,⟨Z1181,Z2393,Z3696,(R Z4162 u120 120)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1535,Z2681,Z3943⟩,⟨Z519,(R u70 Z1944 70),(R u57 Z3001 57),Z4030⟩,⟨Z900,Z2236,Z3341,Z4104⟩,⟨Z1294,Z2427,Z3774,Z1294⟩⟩,⟨⟨(R u70 Z278 70),(R u65 Z1670 65),Z2762,Z3973⟩,⟨Z577,Z2011,(R (R Z3104 u122 122) u128 128),Z4048⟩,⟨Z973,Z2266,Z3470,Z4123⟩,⟨Z1353,(R u57 Z2496 57),Z3830,Z1353⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1752,Z2819,Z3992⟩,⟨(R u71 Z729 71),Z2141,(R Z3237 u61 61),Z4066⟩,⟨(R u70 Z1099 70),Z2356,Z3574,Z4142⟩,⟨Z1387,(R (R Z2588 u113 113) u122 122),Z3877,Z1387⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1485,Z2652,Z3923⟩,⟨Z469,Z1831,(R u57 Z2928 57),Z4016⟩,⟨Z860,(R Z2221 u123 123),Z3317,(R Z4092 u96 96)⟩,⟨(R u57 Z1223 57),Z2398,Z3712,Z4166⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1545,Z2688,(R Z3953 u96 96)⟩,⟨Z526,(R u70 Z1950 70),(R u57 Z3011 57),Z4034⟩,⟨Z907,Z2241,Z3380,(R Z4109 u120 120)⟩,⟨Z1312,Z2435,Z3780,Z1312⟩⟩,⟨⟨(R u71 Z301 71),Z1701,Z2796,Z3978⟩,⟨Z596,(R Z2060 u120 120),(R u125 (R u121 Z3138 121) 125),Z4052⟩,⟨Z977,Z2278,Z3508,(R Z4128 u120 120)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u57 Z2503 57),Z3839,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z391,Z1768,Z2849,Z3999⟩,⟨Z745,(R (R Z2164 u105 105) u122 122),(R (R Z3262 u123 123) u128 128),Z4071⟩,⟨Z1105,Z2367,Z3579,Z4147⟩,⟨Z1403,Z2594,Z3883,Z1403⟩⟩⟩,⟨⟨⟨Z35,Z1490,Z2659,(R Z3931 u120 120)⟩,⟨Z481,Z1850,(R u57 Z2950 57),Z4020⟩,⟨Z876,Z2225,Z3321,(R Z4096 u96 96)⟩,⟨(R u57 Z1231 57),Z2411,Z3718,(R u57 Z1231 57)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1550,(R Z2721 u61 61),Z3959⟩,⟨Z550,(R u7 Z1976 7),(R u57 Z3015 57),Z4038⟩,⟨Z933,Z2253,Z3408,Z4114⟩,⟨(R (R Z1320 u89 89) u122 122),Z2465,Z3786,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z310 71),Z1710,(R Z2803 u120 120),Z3983⟩,⟨(R u70 Z673 70),(R u57 Z2078 57),(R u125 (R u121 Z3149 121) 125),Z4057⟩,⟨Z1003,(R Z2302 u61 61),Z3515,Z4133⟩,⟨Z1375,Z2541,Z3858,Z1375⟩⟩,⟨⟨Z425,Z1789,Z2862,Z4003⟩,⟨Z778,Z2170,(R u64 Z3271 64),Z4076⟩,⟨(R u71 Z1142 71),Z2372,Z3620,Z4152⟩,⟨Z1411,Z2619,Z3902,Z1411⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1422 u96 96),(R (R Z2642 u113 113) u123 123),Z3911⟩,⟨Z437,Z1803,(R u57 Z2917 57),Z4009⟩,⟨(R u65 Z821 65),Z2194,(R u64 Z3277 64),Z4084⟩,⟨(R u71 Z1156 71),Z2382,Z3658,(R Z4158 u120 120)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1526,Z2667,Z3937⟩,⟨Z503,Z1905,(R u57 Z2955 57),Z4026⟩,⟨Z894,Z2232,Z3335,(R Z4101 u96 96)⟩,⟨Z1291,Z2418,Z3733,Z1291⟩⟩,⟨⟨(R u70 Z271 70),Z1595,Z2758,Z3969⟩,⟨Z559,(R u71 Z2002 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4044 u120 120)⟩,⟨Z947,Z2261,Z3436,Z4120⟩,⟨Z1346,(R Z2487 u128 128),Z3803,Z1346⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1744,Z2812,(R Z3989 u96 96)⟩,⟨(R u71 Z717 71),Z2138,Z3211,Z4063⟩,⟨(R Z1027 u5 5),Z2335,Z3569,Z4139⟩,⟨Z1381,Z2567,Z3874,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1453 u61 61),Z2648,Z3917⟩,⟨Z463,Z1824,(R u57 Z2922 57),Z4013⟩,⟨Z854,(R (R Z2217 u105 105) u123 123),(R u64 Z3282 64),Z4089⟩,⟨(R (R Z1213 u96 96) u120 120),Z2394,Z3707,(R Z4163 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1538,Z2682,Z3945⟩,⟨Z521,(R u70 Z1946 70),(R u57 Z3002 57),Z4031⟩,⟨Z902,Z2237,Z3372,Z4106⟩,⟨Z1295,Z2430,Z3775,Z1295⟩⟩,⟨⟨(R u70 Z279 70),Z1693,Z2764,Z3975⟩,⟨Z579,Z2028,(R u125 (R u121 Z3132 121) 125),Z4049⟩,⟨Z974,Z2268,Z3491,Z4125⟩,⟨Z1354,(R u57 Z2497 57),Z3833,Z1354⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1754,Z2820,Z3994⟩,⟨(R u71 Z730 71),Z2143,(R u125 Z3251 125),Z4067⟩,⟨(R u70 Z1100 70),Z2358,Z3575,(R Z4143 u120 120)⟩,⟨Z1389,(R (R Z2589 u113 113) u122 122),Z3880,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1486,Z2653,Z3925⟩,⟨Z472,Z1837,(R (R u57 Z2929 57) u61 61),Z4017⟩,⟨Z863,(R (R Z2222 u105 105) u123 123),Z3318,(R Z4093 u96 96)⟩,⟨(R u57 Z1225 57),Z2399,Z3713,Z4167⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1546,Z2693,(R Z3954 u96 96)⟩,⟨Z527,(R u70 Z1951 70),(R u57 Z3012 57),(R Z4035 u96 96)⟩,⟨Z913,Z2242,Z3384,Z4111⟩,⟨(R (R Z1317 u89 89) u122 122),(R u64 Z2438 64),Z3782,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z303 71),Z1704,Z2797,Z3979⟩,⟨Z599,(R u57 Z2067 57),(R u125 (R u121 Z3142 121) 125),Z4053⟩,⟨Z979,Z2280,Z3509,Z4130⟩,⟨(R (R Z1371 u89 89) u123 123),(R u57 Z2505 57),Z3840,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z396 65),Z1780,Z2850,Z4000⟩,⟨Z751,(R (R Z2166 u105 105) u122 122),(R u64 Z3266 64),Z4072⟩,⟨(R u7 Z1124 7),Z2368,Z3589,Z4148⟩,⟨Z1404,Z2615,Z3895,Z1404⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1492,Z2660,(R Z3932 u120 120)⟩,⟨Z484,Z1851,(R u57 Z2951 57),Z4021⟩,⟨Z880,Z2226,Z3323,(R Z4097 u96 96)⟩,⟨(R u57 Z1234 57),Z2413,Z3719,(R u57 Z1234 57)⟩⟩,⟨⟨Z161,Z1571,(R Z2722 u61 61),Z3961⟩,⟨Z551,(R u7 Z1978 7),Z3052,Z4039⟩,⟨Z937,Z2255,Z3410,Z4116⟩,⟨Z1322,(R Z2482 u128 128),Z3789,Z1322⟩⟩,⟨⟨(R u71 Z311 71),Z1727,Z2806,Z3984⟩,⟨(R u70 Z674 70),(R u57 Z2081 57),(R u125 Z3155 125),Z4058⟩,⟨Z1004,(R u125 Z2305 125),Z3519,Z4134⟩,⟨Z1376,Z2562,Z3861,Z1376⟩⟩,⟨⟨Z428,Z1794,(R u64 Z2867 64),Z4004⟩,⟨(R Z786 u96 96),Z2177,(R u64 Z3272 64),(R Z4077 u96 96)⟩,⟨(R u71 Z1150 71),Z2374,Z3644,Z4153⟩,⟨Z1415,Z2627,Z3903,Z1415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1428,(R (R Z2644 u113 113) u123 123),(R Z3913 u96 96)⟩,⟨Z440,Z1820,(R u57 Z2918 57),Z4010⟩,⟨(R (R Z840 u89 89) u113 113),Z2195,(R u64 Z3278 64),Z4085⟩,⟨Z1168,Z2383,Z3660,Z4160⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1528 u96 96),Z2675,Z3938⟩,⟨Z510,(R u6 Z1914 6),(R u57 Z2956 57),Z4027⟩,⟨Z897,Z2233,Z3337,Z4102⟩,⟨Z1292,Z2420,Z3757,Z1292⟩⟩,⟨⟨(R u70 Z273 70),(R u64 Z1597 64),Z2759,(R Z3971 u120 120)⟩,⟨Z565,(R u71 Z2003 71),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4046⟩,⟨Z950,Z2263,Z3437,Z4121⟩,⟨Z1347,(R u57 Z2490 57),Z3806,Z1347⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1746,Z2817,(R Z3990 u96 96)⟩,⟨(R u71 Z720 71),Z2139,(R u64 Z3216 64),(R Z4064 u96 96)⟩,⟨Z1035,Z2336,Z3570,Z4140⟩,⟨Z1383,Z2579,Z3875,Z1383⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1481,Z2650,Z3919⟩,⟨Z466,Z1825,(R u57 Z2926 57),Z4014⟩,⟨Z856,(R (R Z2219 u105 105) u123 123),(R u64 Z3283 64),(R Z4090 u96 96)⟩,⟨(R (R Z1214 u96 96) u120 120),Z2395,Z3708,(R Z4164 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1540,Z2683,Z3947⟩,⟨Z522,(R u70 Z1947 70),(R u57 Z3003 57),Z4032⟩,⟨Z903,Z2238,Z3373,Z4107⟩,⟨Z1307,Z2432,Z3776,Z1307⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1695,Z2766,Z3976⟩,⟨Z586,Z2035,(R u125 (R u121 Z3136 121) 125),(R Z4050 u96 96)⟩,⟨Z975,Z2269,Z3498,Z4126⟩,⟨Z1356,(R u57 Z2499 57),Z3835,Z1356⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1760,Z2821,Z3995⟩,⟨(R u71 Z732 71),Z2154,(R u125 Z3252 125),Z4068⟩,⟨(R u70 Z1102 70),Z2361,Z3577,Z4145⟩,⟨Z1392,(R (R Z2591 u113 113) u122 122),Z3881,Z1392⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1487,Z2654,Z3927⟩,⟨Z474,Z1839,(R u57 Z2947 57),Z4018⟩,⟨Z868,Z2223,Z3319,(R Z4094 u96 96)⟩,⟨(R u57 Z1226 57),Z2406,Z3715,(R u57 Z1226 57)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1547,(R Z2696 u120 120),Z3955⟩,⟨Z529,Z1958,(R u57 Z3013 57),Z4036⟩,⟨Z916,Z2250,Z3385,Z4112⟩,⟨(R (R Z1318 u89 89) u122 122),(R u64 Z2449 64),Z3783,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z308 71),Z1705,(R Z2800 u120 120),Z3980⟩,⟨(R u6 Z644 6),(R u57 Z2070 57),(R u125 (R u121 Z3143 121) 125),Z4054⟩,⟨Z981,Z2287,Z3512,Z4131⟩,⟨(R (R Z1372 u89 89) u123 123),(R u57 Z2506 57),Z3841,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z421,Z1784,(R Z2855 u120 120),Z4001⟩,⟨Z758,(R (R Z2167 u105 105) u122 122),(R u64 Z3268 64),(R Z4073 u120 120)⟩,⟨(R u7 Z1126 7),Z2369,Z3591,(R Z4149 u120 120)⟩,⟨Z1405,Z2616,Z3896,Z1405⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1493,Z2663,Z3933⟩,⟨Z490,Z1860,(R u57 Z2952 57),Z4022⟩,⟨Z886,Z2227,Z3327,(R (R Z4098 u96 96) u120 120)⟩,⟨Z1269,Z2414,Z3721,Z1269⟩⟩,⟨⟨Z189,Z1578,Z2753,Z3963⟩,⟨Z552,(R u71 Z1991 71),Z3076,Z4041⟩,⟨Z939,Z2256,Z3427,Z4117⟩,⟨Z1330,(R Z2484 u128 128),Z3791,Z1330⟩⟩,⟨⟨(R u71 Z312 71),Z1736,Z2807,Z3985⟩,⟨(R u70 Z676 70),(R u57 Z2083 57),Z3158,(R Z4059 u120 120)⟩,⟨Z1013,Z2329,Z3563,Z4135⟩,⟨Z1377,Z2563,Z3866,Z1377⟩⟩,⟨⟨Z431,Z1795,Z2869,Z4005⟩,⟨(R u1 Z804 1),Z2191,(R u64 Z3273 64),Z4078⟩,⟨(R u71 Z1152 71),Z2377,Z3652,(R Z4154 u120 120)⟩,⟨Z1416,Z2630,Z3905,Z1416⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1450 u61 61),(R (R Z2646 u113 113) u123 123),(R Z3914 u96 96)⟩,⟨Z451,Z1821,(R u57 Z2920 57),Z4011⟩,⟨Z845,Z2196,(R u64 Z3279 64),(R Z4086 u120 120)⟩,⟨Z1174,Z2388,Z3689,Z4161⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1534,Z2677,Z3942⟩,⟨Z516,(R u6 Z1918 6),(R u57 Z3000 57),(R Z4028 u120 120)⟩,⟨Z898,Z2234,Z3339,Z4103⟩,⟨Z1293,Z2425,Z3763,Z1293⟩⟩,⟨⟨(R u70 Z277 70),Z1640,Z2760,(R Z3972 u120 120)⟩,⟨Z575,(R u71 Z2004 71),(R (R Z3102 u122 122) u123 123),Z4047⟩,⟨Z951,Z2265,Z3439,Z4122⟩,⟨Z1348,(R u57 Z2493 57),Z3823,Z1348⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1751,Z2818,Z3991⟩,⟨(R u71 Z721 71),Z2140,(R u64 Z3220 64),Z4065⟩,⟨Z1037,Z2346,Z3572,Z4141⟩,⟨Z1386,Z2586,Z3876,Z1386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1482,Z2651,Z3921⟩,⟨Z468,Z1828,(R u57 Z2927 57),Z4015⟩,⟨Z858,(R (R Z2220 u105 105) u123 123),(R u64 Z3284 64),(R Z4091 u96 96)⟩,⟨(R u57 Z1220 57),Z2396,Z3710,Z4165⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1541,Z2687,Z3949⟩,⟨Z525,(R u70 Z1949 70),(R u57 Z3010 57),Z4033⟩,⟨Z905,Z2239,Z3375,Z4108⟩,⟨Z1309,Z2434,Z3778,Z1309⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1696,Z2768,Z3977⟩,⟨Z590,Z2042,(R u125 (R u121 Z3137 121) 125),Z4051⟩,⟨Z976,Z2271,Z3501,Z4127⟩,⟨Z1365,(R u57 Z2502 57),Z3837,Z1365⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1763,Z2823,Z3996⟩,⟨Z739,Z2161,(R u125 Z3253 125),Z4070⟩,⟨(R u70 Z1103 70),Z2366,Z3578,Z4146⟩,⟨Z1395,(R (R Z2592 u113 113) u122 122),Z3882,Z1395⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1488,Z2657,Z3929⟩,⟨Z478,Z1847,(R u57 Z2949 57),(R Z4019 u96 96)⟩,⟨Z875,Z2224,Z3320,(R Z4095 u96 96)⟩,⟨(R u57 Z1229 57),Z2409,Z3716,(R u57 Z1229 57)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1549,Z2713,Z3957⟩,⟨Z537,(R u7 Z1965 7),(R u57 Z3014 57),Z4037⟩,⟨Z924,Z2252,Z3390,Z4113⟩,⟨(R (R Z1319 u89 89) u122 122),Z2462,Z3784,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z309 71),Z1707,(R Z2801 u120 120),Z3982⟩,⟨(R u70 Z670 70),(R u57 Z2076 57),(R u125 (R u121 Z3144 121) 125),Z4056⟩,⟨Z1001,(R Z2297 u61 61),Z3514,Z4132⟩,⟨(R (R Z1374 u89 89) u123 123),Z2511,Z3854,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z424,Z1786,(R Z2856 u120 120),Z4002⟩,⟨Z763,(R (R Z2168 u105 105) u122 122),(R u64 Z3269 64),Z4075⟩,⟨(R u7 Z1129 7),Z2371,Z3613,Z4151⟩,⟨Z1410,Z2618,Z3899,Z1410⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1494,Z2664,Z3935⟩,⟨Z493,Z1866,(R u57 Z2953 57),Z4023⟩,⟨Z889,Z2228,Z3328,(R Z4099 u96 96)⟩,⟨Z1289,Z2415,Z3722,Z1289⟩⟩,⟨⟨Z190,Z1579,Z2754,Z3965⟩,⟨Z553,(R u71 Z1993 71),Z3098,Z4042⟩,⟨Z942,Z2257,Z3432,Z4118⟩,⟨Z1344,(R Z2485 u128 128),Z3792,Z1344⟩⟩,⟨⟨(R u71 Z313 71),Z1741,Z2808,Z3986⟩,⟨(R u70 Z677 70),Z2117,(R Z3183 u61 61),Z4061⟩,⟨Z1019,Z2330,Z3564,(R Z4136 u120 120)⟩,⟨Z1378,Z2564,Z3868,Z1378⟩⟩,⟨⟨Z433,Z1798,(R u57 Z2914 57),(R Z4007 u120 120)⟩,⟨(R u1 Z806 1),Z2192,(R u64 Z3274 64),Z4079⟩,⟨(R u71 Z1153 71),Z2379,Z3653,Z4156⟩,⟨Z1417,Z2639,Z3907,Z1417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223214 ok2223214)
