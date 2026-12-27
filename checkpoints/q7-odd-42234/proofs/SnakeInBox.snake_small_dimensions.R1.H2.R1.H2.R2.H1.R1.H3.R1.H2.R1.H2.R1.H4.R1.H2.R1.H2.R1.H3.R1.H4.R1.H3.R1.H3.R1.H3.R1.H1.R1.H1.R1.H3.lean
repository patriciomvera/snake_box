import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s1095404 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 6789194545579406164104) (lf 138551351017536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453641) (lf 132506789388489)) (node (node (lf 1187977) (lf 3506557) (lf 1187977) (lf 1187977)) (node (lf 103916265447589) (lf 139654083887216) (lf 103916265447589) (lf 103916265447589)) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 7969822186296669536392) (lf 14630838362) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414164371881812010) (lf 53332555817045) (lf 1720445434923302974)) (node (node (lf 7084274890716363292816) (lf 109962437656616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 96718788228421268288241696) (lf 123710025179297) (lf 3244301))) (node (node (node (lf 303109) (lf 3408215) (lf 303109) (lf 303109)) (node (lf 4094009381) (lf 15301640276) (lf 4094009381) (lf 4094009381)) (lf 128107668906181) (lf 62129722712165)) (node (node (lf 46731190542357) (lf 11274616837) (lf 46731190542357) (lf 46731190542357)) (lf 101717107859607) (lf 122610110881991) (lf 9445818464107209818288)) (node (node (lf 837756402579759250) (lf 12080021521) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665325) (lf 1135030266232520908) (lf 70926889590897)) (node (node (lf 55528894308389) (lf 12080283700) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595545776) (lf 130307766132901) (lf 3375385))) (node (node (node (lf 79790579942186610048679940) (lf 3539297) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 91277957943850287122169894) (lf 123159932829786) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7315497029) (lf 139104396091597)) (node (node (lf 47830836371475) (lf 14630469637) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136297) (lf 53332287348761) (lf 141303956185305)) (node (node (lf 1302559) (lf 15302008932) (lf 1302559) (lf 1302559)) (lf 35738356244511) (lf 69825364451359) (lf 141304224751857)) (node (node (lf 56628540153895) (lf 119858981978166) (lf 56628540153895) (lf 56628540153895)) (lf 125907571876035) (lf 131407143297191) (lf 3424553))) (node (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 35737416605737) (lf 128658162139236) (lf 35737416605737) (lf 35737416605737)) (lf 16040730831) (lf 61030076833839)) (node (node (lf 18143619768341) (lf 17046741118) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297257) (lf 123709622509721) (lf 1925339)) (node (node (lf 8191210140627843104918) (lf 109961363914776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 9371950412022486253726) (lf 3195139)) (node (node (lf 1384489) (lf 126456320278586) (lf 1384489) (lf 1384489)) (lf 98530627489893313900199942) (lf 62129454227529) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 119860189937736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 99135754491495030974873608) (lf 128108474212521)) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (lf 103366442524836) (lf 8855446076609906933904) (lf 111225898279995991999184976)) (node (node (lf 32437539397651) (lf 15436144742) (lf 32437539397651) (lf 32437539397651)) (lf 1548349) (lf 68725718605909) (lf 1153061708313116862)) (node (node (lf 8265006124671490523280) (lf 123156577386536) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691421881) (lf 141302345474265) (lf 3162383))) (node (node (node (lf 1351813) (lf 3539287) (lf 1351813) (lf 1351813)) (node (lf 11879686309) (lf 16643981396) (lf 11879686309) (lf 11879686309)) (lf 8560262138234951729288) (lf 68726792478821)) (node (node (lf 99516339626131) (lf 12214255621) (lf 99516339626131) (lf 99516339626131)) (lf 101167352037526) (lf 122060287959238) (lf 991333)) (node (node (lf 4093911069) (lf 12483436602) (lf 4093911069) (lf 4093911069)) (lf 106115557138589) (lf 1135030266232406172) (lf 70926889525313)) (node (node (lf 99517413531813) (lf 125356405981236) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 129757943210148) (lf 3490073))) (node (node (node (lf 7379382255801213173892) (lf 3424615) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 131956025983066) (lf 16040468655) (lf 16040468655)) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 87421443301523) (lf 15301640197) (lf 87421443301523) (lf 87421443301523)) (lf 31339638497305) (lf 53332287332425) (lf 140754200363224)) (node (node (lf 2080595991) (lf 16107044881) (lf 2080595991) (lf 2080595991)) (lf 69823350956079) (lf 123710025195727) (lf 141304224686273)) (node (node (lf 88859811120685952352403462) (lf 128655075131446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1026930679425286276) (lf 1071984270166769830) (lf 3457325))) (node (node (node (lf 1302663) (lf 3342709) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 139653278580836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1071978771065200838) (lf 132507192058063)) (node (node (lf 48932092846103) (lf 11274616839) (lf 48932092846103) (lf 48932092846103)) (lf 136902151184565) (lf 136904298930377) (lf 2072701)) (node (node (lf 53330676293663) (lf 123155503644696) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588751548574) (lf 53332555800657) (lf 3326211)) (node (node (lf 89464347826477860678582308) (lf 138550948364346) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007083520195) (lf 62129453998121) (lf 3277119)))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 1597575) (lf 1597575)) (node (lf 58827831861283) (lf 128656283091016) (lf 58827831861283) (lf 58827831861283)) (lf 114912455614661) (lf 8855486620552901755048)) (node (node (lf 10134659219) (lf 57349) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 5704818709) (lf 111225898279994892218925104)) (node (node (lf 50031738707987) (lf 16643981319) (lf 50031738707987) (lf 50031738707987)) (lf 68723839311931) (lf 53332555767837) (lf 70927023841377)) (node (node (lf 1306066984232058915) (lf 131952670539816) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691389089) (lf 8302034753247350751392) (lf 3326223))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 15906218149) (lf 123159664394326) (lf 15906218149) (lf 15906218149)) (lf 7181393999) (lf 68727060930605)) (node (node (lf 1237015) (lf 12885426181) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 122060220711062) (lf 1024085)) (node (node (lf 12684861595) (lf 688145) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 53332690034719) (lf 70926620958785)) (node (node (lf 8412490009117514285188) (lf 136351522422836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277955) (lf 1892455) (lf 3277089))) (node (node (node (lf 1417361) (lf 3359083) (lf 1417361) (lf 1417361)) (node (lf 12819226791) (lf 125359358771296) (lf 12819226791) (lf 12819226791)) (lf 5436465223) (lf 62129856929839)) (node (node (lf 118208171532435) (lf 15704563818) (lf 118208171532435) (lf 118208171532435)) (lf 66524279021593) (lf 48933972287513) (lf 1153058409375531192)) (node (node (lf 12819112095) (lf 16912449553) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 140202833862871) (lf 141303956119745)) (node (node (lf 100617059360931) (lf 139650191573046) (lf 100617059360931) (lf 100617059360931)) (lf 43435608825923) (lf 57731273498697) (lf 3375413))) (node (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 132504104607917) (lf 138553901154406) (lf 132504104607917) (lf 132504104607917)) (lf 62128917192783) (lf 131407411994831)) (node (node (lf 84628054252200188107210760) (lf 12214919222) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184553) (lf 1117015867454455960) (lf 17249050845)) (node (node (lf 53330676293657) (lf 131951596797976) (lf 53330676293657) (lf 53330676293657)) (lf 35738356260913) (lf 106390194929471084095537184) (lf 3482023)) (node (node (lf 89464347826477860678565896) (lf 117660629778496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 118211393151171) (lf 128108608659657) (lf 3440961)))) (node (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (lf 119310502125705) (lf 7315742763)) (node (node (lf 1220629) (lf 1089553) (lf 1220629) (lf 1220629)) (lf 1396149973103861782) (lf 1540282755513507910) (lf 132507057856689)) (node (node (lf 102814874558611) (lf 17046757502) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977629) (lf 139103322218715) (lf 70927023808577)) (node (node (lf 93469629776035) (lf 100067638165556) (lf 93469629776035) (lf 93469629776035)) (lf 106115557171377) (lf 9445746396616225063072) (lf 3522835))) (node (node (node (lf 1368199) (lf 3440993) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 131955757547606) (lf 3288719399) (lf 3288719399)) (lf 663629) (lf 130307900350637)) (node (node (lf 30238650343447) (lf 688133) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 66526426882133) (lf 696373)) (node (node (lf 12684861589) (lf 14630920282) (lf 12684861589) (lf 12684861589)) (lf 9298010295745849426076) (lf 69825498701903) (lf 141304359002337)) (node (node (lf 30239321546787) (lf 105565330604086) (lf 30239321546787) (lf 30239321546787)) (lf 55530236715075) (lf 1612345848116068390) (lf 3227941))) (node (node (node (lf 1417373) (lf 3375473) (lf 1417373) (lf 1417373)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (lf 909391) (lf 69826572574799)) (node (node (lf 7895918115861830975622) (lf 16644087928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297269) (lf 66526963769369) (lf 2072763)) (node (node (lf 14966579355) (lf 98966247473176) (lf 14966579355) (lf 14966579355)) (lf 106115691372719) (lf 122610245099679) (lf 9482770506746634698944)) (node (node (lf 6715398561535624495238) (lf 117660227125306) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630151028807) (lf 62129454243881) (lf 3424567))) (node (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (node (lf 8855301943827497320592) (lf 138554169589866) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62128917192777) (lf 9372026984762097385646)) (node (node (lf 119307817394325) (lf 688135) (lf 119307817394325) (lf 119307817394325)) (lf 9150449853405433495704) (lf 14967087323) (lf 2089087)) (node (node (lf 88521357631641) (lf 98967321215016) (lf 88521357631641) (lf 88521357631641)) (lf 70922862567473) (lf 123710025212121) (lf 3211529)) (node (node (lf 128104447402121) (lf 126456722931776) (lf 128104447402121) (lf 128104447402121)) (lf 7896134315035445444742) (lf 136904835915977) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 8560118009301034123428) (lf 139650862661696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 48933703852041) (lf 132506789388457)) (node (node (lf 1319057) (lf 3359103) (lf 1319057) (lf 1319057)) (node (lf 103916265447573) (lf 138555109113976) (lf 103916265447573) (lf 103916265447573)) (lf 8265082710607389065360) (lf 62129722695729)) (node (node (lf 7969822190145161576584) (lf 15033491552) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414164371881811994) (lf 53332555817037) (lf 14093889002892771967038)) (node (node (lf 8264866511433774596240) (lf 11274977320) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 96718788228421268288176160) (lf 141302345490641) (lf 3260685))) (node (node (node (lf 565253) (lf 3424599) (lf 565253) (lf 565253)) (node (lf 7315365933) (lf 15435874388) (lf 7315365933) (lf 7315365933)) (lf 119310502109321) (lf 68727060930667)) (node (node (lf 46732801155093) (lf 11275378728) (lf 46732801155093) (lf 46732801155093)) (lf 105015642742935) (lf 122610110881943) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 12080783412) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 1008927827197264028) (lf 70926889590881)) (node (node (lf 88255274414894044026257412) (lf 117659824472116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9445602264933595545760) (lf 128108474179749) (lf 3408153))) (node (node (node (lf 79791760533807327459983364) (lf 3375461) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 125358956118106) (lf 11879702699) (lf 11879702699)) (lf 14027432133) (lf 139104396091565)) (node (node (lf 47832446984211) (lf 14630821978) (lf 47832446984211) (lf 47832446984211)) (lf 35737953542185) (lf 66526426882121) (lf 141303956185273)) (node (node (lf 2214846491) (lf 15435874321) (lf 2214846491) (lf 2214846491)) (lf 69823350956091) (lf 69825364418639) (lf 141304224751841)) (node (node (lf 56628003266595) (lf 123157516910646) (lf 56628003266595) (lf 56628003266595)) (lf 125907840311491) (lf 130857454854342) (lf 3457321))) (node (node (node (lf 1302673) (lf 3506545) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 131956697071716) (lf 62125695672361) (lf 62125695672361)) (lf 14966972615) (lf 69826438291535)) (node (node (lf 13745439023113) (lf 1187847) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297241) (lf 136903762043081) (lf 1925307)) (node (node (lf 1318945) (lf 10201235480) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 1843297) (lf 3219847)) (node (node (lf 26940786663433) (lf 128655343566906) (lf 26940786663433) (lf 26940786663433)) (lf 98531217785703672605851654) (lf 62129454227497) (lf 3440955)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (lf 99135754527523827993837576) (lf 136905372803273)) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (lf 103366442524820) (lf 8855446076609772716176) (lf 111225898279995991999184944)) (node (node (lf 50031738724379) (lf 15704580202) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026805) (lf 51133398294557) (lf 2105473)) (node (node (lf 1335331) (lf 125355600674856) (lf 1335331) (lf 1335331)) (lf 106115691421857) (lf 123709890961569) (lf 3211535))) (node (node (node (lf 1613957) (lf 3359067) (lf 1613957) (lf 1613957)) (node (lf 12685025453) (lf 16912449620) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769480) (lf 59930565189677)) (node (node (lf 99516339658901) (lf 12214902838) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552431766) (lf 122060287959190) (lf 991317)) (node (node (lf 6241394717) (lf 12886089792) (lf 6241394717) (lf 6241394717)) (lf 139101174472885) (lf 1826911) (lf 70926889394241)) (node (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (lf 4765294659) (lf 127558718357668) (lf 3522841))) (node (node (node (lf 7379454313395251101828) (lf 3457383) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745452199) (lf 136354072559706) (lf 11745452199) (lf 11745452199)) (lf 1062970472298815684) (lf 1957999)) (node (node (lf 100615985504407) (lf 15301910628) (lf 100615985504407) (lf 100615985504407)) (lf 35737953443865) (lf 66526963769429) (lf 140754200363192)) (node (node (lf 4228112407) (lf 16107315312) (lf 4228112407) (lf 4228112407)) (lf 69823350956063) (lf 140202833862875) (lf 141304224555201)) (node (node (lf 100616656707747) (lf 131953610063926) (lf 100616656707747) (lf 100616656707747)) (lf 1026932878448541828) (lf 130857387475110) (lf 3522863))) (node (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 128658296356966) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1712209) (lf 132507192058031)) (node (node (lf 48930482233353) (lf 11275395112) (lf 48930482233353) (lf 48930482233353)) (lf 101716973658265) (lf 136904298930329) (lf 8389500989)) (node (node (lf 35736342732825) (lf 125354526933016) (lf 35736342732825) (lf 35736342732825)) (lf 9371810785588751483038) (lf 53332287299617) (lf 3350935)) (node (node (lf 89464347790445215167578120) (lf 139650460008506) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 118211393167559) (lf 66527500509225) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 131954818023496) (lf 837765199746654370) (lf 837765199746654370)) (lf 119310502125765) (lf 9150666052579047833768)) (node (node (lf 10403094675) (lf 1105925) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 12544200349672429617172) (lf 141303419363565)) (node (node (lf 87421711769747) (lf 16644104312) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504365) (lf 68725987057741) (lf 70927023841345)) (node (node (lf 11208532131) (lf 136350717116456) (lf 11208532131) (lf 11208532131)) (lf 141300197744825) (lf 9445746397716005191840) (lf 3358995))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 15906349229) (lf 125358687682646) (lf 15906349229) (lf 15906349229)) (lf 7181393987) (lf 132507057873125)) (node (node (lf 17044108140563) (lf 12885991488) (lf 17044108140563) (lf 17044108140563)) (lf 31339772813353) (lf 1777753) (lf 1024053)) (node (node (lf 10805813397) (lf 1187924) (lf 10805813397) (lf 10805813397)) (lf 139100905971869) (lf 53332690001999) (lf 70926084087873)) (node (node (lf 8412526040113556504708) (lf 138550545711156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13289160899) (lf 61029808136231) (lf 3391779))) (node (node (node (lf 1679505) (lf 3391851) (lf 1679505) (lf 1679505)) (node (lf 16040452263) (lf 126458870415456) (lf 16040452263) (lf 16040452263)) (lf 6376005711) (lf 69826572574823)) (node (node (lf 118209782145171) (lf 16107044869) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719541) (lf 66526426865689) (lf 2089213)) (node (node (lf 14966595743) (lf 16912621692) (lf 14966595743) (lf 14966595743)) (lf 69823216672799) (lf 123710025162911) (lf 141303419248833)) (node (node (lf 127005338427555) (lf 105565599039546) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 57731273498665) (lf 3391797))) (node (node (node (lf 1695919) (lf 3473785) (lf 1695919) (lf 1695919)) (node (lf 132504104607913) (lf 139653412798566) (lf 132504104607913) (lf 132504104607913)) (lf 53331750395977) (lf 9372026984762366017742)) (node (node (lf 84628054252200188107194376) (lf 12483354682) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184537) (lf 1794139) (lf 17249050813)) (node (node (lf 87045020344130017658339344) (lf 136349643374616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 70922862583869) (lf 106390194929471084095471648) (lf 3514795)) (node (node (lf 97318121824421) (lf 119859653066816) (lf 97318121824421) (lf 97318121824421)) (lf 127007486173379) (lf 128108608659625) (lf 3473729)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 3288703019) (lf 14362001492) (lf 3288703019) (lf 3288703019)) (lf 128106595147913) (lf 1630363545496281130)) (node (node (lf 29138736029715) (lf 1187973) (lf 29138736029715) (lf 29138736029715)) (lf 1396146674501730326) (lf 1540282755513507862) (lf 9445818464107210014928)) (node (node (lf 120407060603027) (lf 10201735192) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311925) (lf 123709890977949) (lf 70927023743073)) (node (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (lf 141300197728433) (lf 1876069) (lf 3178773))) (node (node (node (lf 1630343) (lf 3473761) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 136353804124246) (lf 4228259887) (lf 4228259887)) (lf 761933) (lf 139104396091621)) (node (node (lf 47830836387863) (lf 1089620) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 48934106603545) (lf 13724936103171109584948)) (node (node (lf 14832345237) (lf 15033171985) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 69825498701855) (lf 141304358969585)) (node (node (lf 56627600613411) (lf 109963377180726) (lf 56627600613411) (lf 56627600613411)) (lf 46734412161093) (lf 13208364209916567142438) (lf 3227943))) (node (node (node (lf 1679517) (lf 3408241) (lf 1679517) (lf 1679517)) (node (lf 35737416622121) (lf 138553498501216) (lf 35737416622121) (lf 35737416622121)) (lf 7449731143) (lf 69826572574767)) (node (node (lf 7896026205551489900678) (lf 16912449541) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719529) (lf 66526426767385) (lf 2089195)) (node (node (lf 12819095703) (lf 100065759117336) (lf 12819095703) (lf 12819095703)) (lf 106115691372703) (lf 140202699579599) (lf 9482770504547611443392)) (node (node (lf 8486285992611741450374) (lf 119859250413626) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687899719) (lf 66527500755017) (lf 3473719))) (node (node (node (lf 270353) (lf 3375485) (lf 270353) (lf 270353)) (node (lf 1482805) (lf 139653681234026) (lf 1482805) (lf 1482805)) (lf 101553310987325458780586000) (lf 1974385)) (node (node (lf 119307280490633) (lf 1106004) (lf 119307280490633) (lf 119307280490633)) (lf 1531963) (lf 14967070875) (lf 69826438225983)) (node (node (lf 123705863954589) (lf 100066832859176) (lf 123705863954589) (lf 123705863954589)) (lf 35737953509409) (lf 141302345490653) (lf 3227913)) (node (node (lf 101716705222821) (lf 128655746220096) (lf 101716705222821) (lf 101716705222821)) (lf 8486430125394151096454) (lf 136904835915945) (lf 3178821))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118005452542083208) (lf 13422461000) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 99135754527527676485877828) (lf 136904835899593)) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (node (lf 101716973625493) (lf 139654620758136) (lf 101716973625493) (lf 101716973625493)) (lf 8855378520966094717072) (lf 62129722499121)) (node (node (lf 7969822190145161560200) (lf 15301640199) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414164371814563866) (lf 68725987057755) (lf 1720444884026638398)) (node (node (lf 8265006124671624773776) (lf 117659019165736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 96718788228421268019740704) (lf 141302345490593) (lf 3293453))) (node (node (node (lf 1122437) (lf 3473751) (lf 1122437) (lf 1122437)) (node (lf 90673421238059478307651620) (lf 15704342612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7969930299079227113608) (lf 62129722712141)) (node (node (lf 83417800140907063963435012) (lf 12080021509) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 104465954168998) (lf 119311441649815) (lf 9445818463007429755056)) (node (node (lf 2214830107) (lf 12214255633) (lf 2214830107) (lf 2214830107)) (lf 139100906021045) (lf 1135030266232520860) (lf 70926889590849)) (node (node (lf 125905424130211) (lf 119858847760436) (lf 125905424130211) (lf 125905424130211)) (lf 9445602264933327044768) (lf 130307497435301) (lf 3424537))) (node (node (node (lf 110512261243017) (lf 3359079) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 15906513101) (lf 139104127590605)) (node (node (lf 47832447049751) (lf 15033171973) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542169) (lf 48934106505241) (lf 141303956054201)) (node (node (lf 2214846487) (lf 15436226662) (lf 2214846487) (lf 2214846487)) (lf 35738356211743) (lf 69825364418591) (lf 141304224751809)) (node (node (lf 56628540137507) (lf 125356540198966) (lf 56628540137507) (lf 56628540137507)) (lf 125907840344261) (lf 130857454854310) (lf 3506473))) (node (node (node (lf 1433745) (lf 3539313) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 136354743648356) (lf 62126769446957) (lf 62126769446957)) (lf 16040714439) (lf 132507192090855)) (node (node (lf 31338296188951) (lf 1105937) (lf 31338296188951) (lf 31338296188951)) (lf 106115288703145) (lf 119311441666201) (lf 1794235)) (node (node (lf 35736342749209) (lf 117657945423896) (lf 35736342749209) (lf 35736342749209)) (lf 7084410014100092207262) (lf 53332689952801) (lf 3227907)) (node (node (lf 31339370061833) (lf 131953878499386) (lf 31339370061833) (lf 31339370061833)) (lf 98531217821735768159698950) (lf 57731139051561) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 125357748158536) (lf 58827831877675) (lf 58827831877675)) (lf 99135754527527676485877768) (lf 136905372803241)) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (lf 101167217803412) (lf 51132995510293) (lf 111225898279995991998988336)) (node (node (lf 50029859659795) (lf 16107044871) (lf 50029859659795) (lf 50029859659795)) (lf 35738222026797) (lf 53332555767885) (lf 70927023841401)) (node (node (lf 2617548835) (lf 126455112319016) (lf 2617548835) (lf 2617548835)) (lf 141300197744829) (lf 123709622460577) (lf 3244303))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (node (lf 15906250925) (lf 17046683732) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443753096) (lf 68727060930661)) (node (node (lf 702645114753925252) (lf 12482723845) (lf 702645114753925252) (lf 702645114753925252)) (lf 104465886920854) (lf 118761685827734) (lf 991285)) (node (node (lf 10805813403) (lf 13422362641) (lf 10805813403) (lf 10805813403)) (lf 139101174472877) (lf 53332690034775) (lf 70926621089889)) (node (node (lf 125906229502117) (lf 128654940913716) (lf 125906229502117) (lf 125906229502117)) (lf 565315) (lf 129757741613220) (lf 3178785))) (node (node (node (lf 9887797121271134814212) (lf 3506535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12819226795) (lf 138553095848026) (lf 12819226795) (lf 12819226795)) (lf 1695823) (lf 62129856929895)) (node (node (lf 118209782161559) (lf 15435874309) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023593) (lf 53332287332377) (lf 140754200232120)) (node (node (lf 6375858207) (lf 16643981329) (lf 6375858207) (lf 6375858207)) (lf 69823216705591) (lf 123710025195679) (lf 141303956250849)) (node (node (lf 100617059377319) (lf 136351656640566) (lf 100617059377319) (lf 100617059377319)) (lf 1026932878649892996) (lf 1908841) (lf 3178801))) (node (node (node (lf 1695879) (lf 3375481) (lf 1695879) (lf 1695879)) (node (lf 106114751783081) (lf 131956831289446) (lf 106114751783081) (lf 106114751783081)) (lf 53331750412361) (lf 140203907735759)) (node (node (lf 84628054252200188107210772) (lf 12080021511) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614280873) (lf 136903761928345) (lf 14020102025498287898684)) (node (node (lf 53328528777241) (lf 126454038577176) (lf 53328528777241) (lf 53328528777241)) (lf 9371806279240076607646) (lf 70925010214945) (lf 3416479)) (node (node (lf 89464347826474012186542088) (lf 109964048269376) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007486189767) (lf 132506789404901) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 136352864600136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595147973) (lf 1925227)) (node (node (lf 10403111059) (lf 139269) (lf 10403111059) (lf 10403111059)) (lf 31339772698647) (lf 1761367) (lf 132507192107217)) (node (node (lf 102815008792731) (lf 16912449543) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 68725987057693) (lf 70927023808625)) (node (node (lf 11476967587) (lf 138549740404776) (lf 11476967587) (lf 11476967587)) (lf 141300197744817) (lf 9445746397716005126304) (lf 3391763))) (node (node (node (lf 1122439) (lf 3375457) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 126458199326806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1486246156383649858) (lf 139104127639781)) (node (node (lf 30238247673875) (lf 13422362629) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 53332287348821) (lf 827477)) (node (node (lf 12684894365) (lf 14362001425) (lf 12684894365) (lf 12684894365)) (lf 7084401006900703232156) (lf 69825498701911) (lf 141304359002361)) (node (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 1612349146718330950) (lf 3178789))) (node (node (node (lf 1286277) (lf 3441003) (lf 1286277) (lf 1286277)) (node (lf 16040583343) (lf 128657893703776) (lf 16040583343) (lf 16040583343)) (lf 7449747535) (lf 62129856897103)) (node (node (lf 118209782210711) (lf 16107217008) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 66526963769417) (lf 2072811)) (node (node (lf 10671579287) (lf 17046839422) (lf 10671579287) (lf 10671579287)) (lf 96114251527134608856825886) (lf 122610245099727) (lf 9482770506747171700928)) (node (node (lf 127005875298467) (lf 109963645616186) (lf 127005875298467) (lf 127005875298467)) (lf 56629748359235) (lf 66528037642343) (lf 3359031))) (node (node (node (lf 927837191354318982) (lf 3506553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 62127843418185) (lf 9372026984762366017710)) (node (node (lf 101715094462613) (lf 12886007872) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 6241869851) (lf 141304224653501)) (node (node (lf 87046200935750735069642768) (lf 138548666662936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356162593) (lf 106390194929471083827036192) (lf 3547567)) (node (node (lf 101716168335525) (lf 123158187999296) (lf 101716168335525) (lf 101716168335525)) (lf 127008023044291) (lf 136905372803303) (lf 3506497)))) (node (node (node (node (lf 73733) (lf 3473749) (lf 73733) (lf 73733)) (node (lf 3288703013) (lf 14630469716) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 130857723322538)) (node (node (lf 46730922074131) (lf 10200743941) (lf 46730922074131) (lf 46730922074131)) (lf 11437260579666835849238) (lf 1540279456911376406) (lf 9445818464107210014896)) (node (node (lf 102815008776339) (lf 11274616849) (lf 102815008776339) (lf 102815008776339)) (lf 95509714830349899516968988) (lf 139103322218701) (lf 70927023743041)) (node (node (lf 29139809902627) (lf 105565196386356) (lf 29139809902627) (lf 29139809902627)) (lf 141300197728417) (lf 13134568226422339960868) (lf 3162391))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 138552827412566) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 132507057823949)) (node (node (lf 47832447000599) (lf 14362001413) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 53332287348809) (lf 2039929)) (node (node (lf 14832607389) (lf 15033573472) (lf 14832607389) (lf 14832607389)) (lf 35738356244535) (lf 69825364451415) (lf 141304358969569)) (node (node (lf 30239724216359) (lf 12214501430) (lf 30239724216359) (lf 30239724216359)) (lf 55531042054213) (lf 131407277777063) (lf 3375401))) (node (node (node (lf 1679533) (lf 3441009) (lf 1679533) (lf 1679533)) (node (lf 62125695688745) (lf 139653010145376) (lf 62125695688745) (lf 62125695688745)) (lf 14027448519) (lf 69826438324327)) (node (node (lf 7896026205551422750854) (lf 16912523388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719513) (lf 123709622509769) (lf 2089179)) (node (node (lf 14966579351) (lf 102264782405656) (lf 14966579351) (lf 14966579351)) (lf 140200686117047) (lf 9371954918371161129118) (lf 3162371)) (node (node (lf 8486322021408760414342) (lf 123157785346106) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 56630687883331) (lf 66527500754985) (lf 3506487))) (node (node (node (lf 401425) (lf 3391869) (lf 401425) (lf 401425)) (node (lf 3557072917) (lf 136355548954736) (lf 3557072917) (lf 3557072917)) (lf 101553901350691461298487312) (lf 62129856946257)) (node (node (lf 119309428007061) (lf 14362001415) (lf 119309428007061) (lf 119309428007061)) (lf 34638710399003) (lf 122060556427418) (lf 1720445434923434078)) (node (node (lf 123708011454621) (lf 102265856147496) (lf 123708011454621) (lf 123708011454621)) (lf 70922862469153) (lf 123710025179345) (lf 3178765)) (node (node (lf 128104984289445) (lf 131954281152576) (lf 128104984289445) (lf 128104984289445)) (lf 8486466157489704943750) (lf 128108608430249) (lf 3227973))))) (node (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 117661166649416) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 99135164195684672269221896) (lf 136904835899561)) (node (node (lf 1712273) (lf 3408255) (lf 1712273) (lf 1712273)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 8855446076609906966672) (lf 62129454063665)) (node (node (lf 1269787) (lf 15301927012) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 53332555816989) (lf 141304358887615)) (node (node (lf 8265006124671624741008) (lf 119858042454056) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96718788228420168508112928) (lf 123709890961617) (lf 3326221))) (node (node (node (lf 1220741) (lf 3490135) (lf 1220741) (lf 1220741)) (node (lf 11611234469) (lf 16107044948) (lf 11611234469) (lf 11611234469)) (lf 8560226109437932765320) (lf 62129722712109)) (node (node (lf 99516071190675) (lf 12080685108) (lf 99516071190675) (lf 99516071190675)) (lf 104465954168982) (lf 122609976533143) (lf 1024121)) (node (node (lf 4093878299) (lf 12215001142) (lf 4093878299) (lf 4093878299)) (lf 106115557138605) (lf 1135028616763637916) (lf 70926889525345)) (node (node (lf 125906229436579) (lf 123157382692916) (lf 125906229436579) (lf 125906229436579)) (lf 9445602263833815416992) (lf 129757943210180) (lf 3473689))) (node (node (node (lf 6198790635083801870468) (lf 3408231) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 14832738501) (lf 139104127590573)) (node (node (lf 84023517546408279781031942) (lf 15033475168) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023605) (lf 66526426882073) (lf 136904835801273)) (node (node (lf 4228128799) (lf 15704662122) (lf 4228128799) (lf 4228128799)) (lf 69823350956087) (lf 123710025195735) (lf 141304224686305)) (node (node (lf 56628540203047) (lf 126456051843126) (lf 56628540203047) (lf 56628540203047)) (lf 918844288368394372) (lf 127558852591782) (lf 3522857))) (node (node (node (lf 1695889) (lf 3277173) (lf 1695889) (lf 1695889)) (node (lf 62126769446953) (lf 138553766936676) (lf 62126769446953) (lf 62126769446953)) (lf 16040845519) (lf 140203907735783)) (node (node (lf 48930482233367) (lf 10201653272) (lf 48930482233367) (lf 48930482233367)) (lf 106115288703129) (lf 136903762043033) (lf 1144052859522465978)) (node (node (lf 53328528793625) (lf 119856968712216) (lf 53328528793625) (lf 53328528793625)) (lf 9371810785588751548590) (lf 70925010329633) (lf 3252619)) (node (node (lf 89462576903014139050622984) (lf 136351925076026) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 118210990497987) (lf 66528037642281) (lf 3309885)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 126457259802696) (lf 58827831894059) (lf 58827831894059)) (lf 99135754527527676485861384) (lf 136904835670185)) (node (node (lf 1234000593027235859) (lf 3539327) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103366241058964) (lf 6241820693) (lf 111225898279995991730552880)) (node (node (lf 50031738740763) (lf 16107233392) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026781) (lf 68725987057749) (lf 70927023841393)) (node (node (lf 2886000675) (lf 128654135607336) (lf 2886000675) (lf 2886000675)) (lf 106115691389105) (lf 9445746397716005191888) (lf 3260687))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 12684992677) (lf 119861129461846) (lf 12684992677) (lf 12684992677)) (lf 7181393997) (lf 68727060930637)) (node (node (lf 810733704834072708) (lf 12483338298) (lf 810733704834072708) (lf 810733704834072708)) (lf 1515577) (lf 999917878962077846) (lf 1024101)) (node (node (lf 10537361557) (lf 13422960712) (lf 10537361557) (lf 10537361557)) (lf 139101174472861) (lf 69825498701915) (lf 70926621089857)) (node (node (lf 6641602578041397330052) (lf 131953475846196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 581699) (lf 1062977070777794724) (lf 3211553))) (node (node (node (lf 1286289) (lf 3539303) (lf 1286289) (lf 1286289)) (node (lf 16040452267) (lf 139652607492186) (lf 16040452267) (lf 16040452267)) (lf 663631) (lf 69826572574827)) (node (node (lf 100615985488019) (lf 15436128358) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023577) (lf 66526426865737) (lf 136904768684216)) (node (node (lf 10805829787) (lf 16644186232) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 123710025162959) (lf 141303956250817)) (node (node (lf 127005875314855) (lf 138550679928886) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 62129454243941) (lf 3211569))) (node (node (node (lf 1433759) (lf 3424633) (lf 1433759) (lf 1433759)) (node (lf 106114751766697) (lf 136354877866086) (lf 106114751766697) (lf 106114751766697)) (lf 62127843434569) (lf 140203773485287)) (node (node (lf 84628054252196339615170568) (lf 12080701492) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614280857) (lf 1008925627905540248) (lf 17249050861)) (node (node (lf 53330676293661) (lf 128653061865496) (lf 53330676293661) (lf 53330676293661)) (lf 1581121) (lf 106390194929471084095537232) (lf 3449251)) (node (node (lf 89464347826477860678582280) (lf 12885590080) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023060679) (lf 136904835916005) (lf 3408193)))) (node (node (node (node (lf 1597603) (lf 3375445) (lf 1597603) (lf 1597603)) (node (lf 1053944579064430763) (lf 138551887888456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013063) (lf 7449976939)) (node (node (lf 84672462880915) (lf 1187845) (lf 84672462880915) (lf 84672462880915)) (lf 1396149973103861798) (lf 52232775720983) (lf 132507192074449)) (node (node (lf 120407194837147) (lf 16912539772) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977645) (lf 123709890977997) (lf 70927023808609)) (node (node (lf 11476983971) (lf 139649252048936) (lf 11476983971) (lf 11476983971)) (lf 141300197744801) (lf 9445746397715736690848) (lf 3424531))) (node (node (node (lf 1237127) (lf 3408225) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 128657222615126) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 130307900350669)) (node (node (lf 47830433718291) (lf 13422862408) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136309) (lf 48934106603593) (lf 827445)) (node (node (lf 14832378013) (lf 14362484822) (lf 14832378013) (lf 14832378013)) (lf 9298023808194401632412) (lf 53332690001951) (lf 141304359002353)) (node (node (lf 25841275035683) (lf 102266795671606) (lf 25841275035683) (lf 25841275035683)) (lf 46734143692867) (lf 1612349146718330918) (lf 3195173))) (node (node (node (lf 1417349) (lf 3285391) (lf 1417349) (lf 1417349)) (node (lf 8781505959783715651750) (lf 131956428636256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 647239) (lf 62129856897071)) (node (node (lf 6715326495144419672198) (lf 16643981317) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 53332287234073) (lf 2072795)) (node (node (lf 12819095707) (lf 92369177608216) (lf 12819095707) (lf 12819095707)) (lf 106115691405495) (lf 140202699612375) (lf 9482770506747171569856)) (node (node (lf 127005875364007) (lf 12482936890) (lf 127005875364007) (lf 127005875364007)) (lf 47834058006599) (lf 62129454243913) (lf 3408183))) (node (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 136355146301546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 62128917192781) (lf 9372026984762365821102)) (node (node (lf 119307280507029) (lf 13422878792) (lf 119307280507029) (lf 119307280507029)) (lf 7084382990303170461848) (lf 1558297154291458074) (lf 1153060608667254972)) (node (node (lf 87046201075363972919820304) (lf 139648178307096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 70922862583841) (lf 106390194929469984315408416) (lf 3383707)) (node (node (lf 128104447402149) (lf 125357211287616) (lf 128104447402149) (lf 128104447402149)) (lf 127008023109831) (lf 132506789404873) (lf 3522881)))) (node (node (node (node (lf 172037) (lf 3359063) (lf 172037) (lf 172037)) (node (lf 7315267629) (lf 15033172052) (lf 7315267629) (lf 7315267629)) (lf 128107132035269) (lf 1941613)) (node (node (lf 46731190509587) (lf 10201636888) (lf 46731190509587) (lf 46731190509587)) (lf 105015777091735) (lf 12617996333166656798742) (lf 8892402629997261095088)) (node (node (lf 120407194820755) (lf 11275477032) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187765) (lf 139103322218653) (lf 70927023611969)) (node (node (lf 55528357437477) (lf 109963242962996) (lf 55528357437477) (lf 55528357437477)) (lf 7121298999747529801888) (lf 130307766132933) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154468903) (lf 139652339056726) (lf 3154468903) (lf 3154468903)) (lf 6241755205) (lf 132507057823917)) (node (node (lf 30238650327059) (lf 14362386518) (lf 30238650327059) (lf 30238650327059)) (lf 31339772715033) (lf 66526963769431) (lf 13872528070709319761976)) (node (node (lf 8117414157133615939732) (lf 15301640209) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244527) (lf 69825364451407) (lf 141304358969537)) (node (node (lf 56628003282983) (lf 117659958689846) (lf 56628003282983) (lf 56628003282983)) (lf 97926681115943859833552900) (lf 128108608413863) (lf 3408169))) (node (node (node (lf 918828892453732484) (lf 3457393) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 62126769446959) (lf 126459138850916) (lf 62126769446959) (lf 62126769446959)) (lf 14966989007) (lf 61030076833871)) (node (node (lf 1253401) (lf 17046683653) (lf 1253401) (lf 1253401)) (lf 136902151184567) (lf 136904298930391) (lf 2089147)) (node (node (lf 14966841503) (lf 105563317338136) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 9371954918370892693662) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 125356808634426) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630687948871) (lf 57731273269289) (lf 3522871))) (node (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (node (lf 11363464596172608667668) (lf 138554572243056) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132506252353741) (lf 70926084202577)) (node (node (lf 6789122479188201341064) (lf 14362402902) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584834534455803985946) (lf 1810525) (lf 1720445434923434046)) (node (node (lf 123708011454617) (lf 105564391079976) (lf 123708011454617) (lf 123708011454617)) (lf 96718788228421268288241712) (lf 141302345490649) (lf 3195149)) (node (node (lf 101716705222793) (lf 136352327729216) (lf 101716705222793) (lf 101716705222793)) (lf 1646665) (lf 136905372803301) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p1095404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c0f885e911692e862598af916c6181c45a88c909ae23143a186af11b5190e320864295eb1d1457a480f8db2236a342c2af0046007416282cb114a228456781cf0d9623342e6860f116a1a141ed880f10992c9e3658b370b9a183c30688cd116a234c1ed8ad98ca616d2421c23103611a162e681b5039e183c46688b507b616e22cec2af01be201c2ce88a50592228456c86ca8b3b210c40387bd0046008400e8acf167e06d41ac86cb0b9a2b6445081eb164e23342fc85ef0bea22d446488d3081e1a142ce4b279126006c2d88b2695b31734011801d166e183c56c88cc95f72bec37f4b9f8a6a1c044418777106a15c428788b8973b194c2e785b697370f6c24c435786ae0a9a5a1c0230042007456782d9036a1b2c2e68b4903da2d0c45a4b4b96962cfa5b2c5350e01125e05e88a9016212cc26384c1098a125c07488d7118a22d456a874316ca236c5ccc33b167e2cf256acb4d0d9222943028ad496cb1c2c3a887430e9a1cf445888db11a6237c38088830eee1fb41c083850636099c5b288a4972f0fbc2e14b958dfa2e4e3dd88348fa7008400f801d01e609fc3e987a29723237c39c8af4971f2cfc5c04b8d84a201d25c5c81b0aee1dbc41c4b898bea1b2222ac4550df92d26010801d0b9a183c5a44b8785d21b323e9c87f0fa52dae011801d0b9a2dac207847911a52e1619586f69707151c2554b818d7222925bec4b316f9190e321805e90eb21d43d4c83f0f512c3600f801d01e62c343d04b7f9172134c26688c50ea2235a5aecb5d11bd2df645c84cd09a2231445a855116ed2dee364860b0bf22dd446988cd0ca61bfa5a2c1ed04ce1f0c5a2838496c32d8446b4b798c161b22591c70b16461c04466852b16ef0fbc2574b7591121dbc3ec829696e71f5444287ec96db12cc3648b6d16e322d426888b896db06d45638b6c90df1dbc4374b6996c2235c39e8b6896df21bc43887f096d717d43068b6b11992db6466860f16d707044504b69918a2d9e26688b896cb22845b1c60f15f12d8626988b88e731ce439a88c509b2235a5afc2971151230636b88c096bb1b7c4564b5b868e0a5a5acc4df09552d5e30688d296ab0b7c3a286cb112e006c1958acf05120e9c0c981f7045209dc2ff81b096a71ddc441870096a30cac16983a2969f0b840f388a0969b0b643664b4b9126006c56782d904a21b2c45c86b5119217bc30381db0026064c144828d066602b2580c74316012d260f688a0968f1f0c1bf8b458ee21fca5a1c40b11420f6c0e788cc96832b6c59fc2d9054d2cf635988a496771dc43e14b398c8e017a59bc5fb166b0bc43654b338e161d3c37e865911a521f643f887c966317bc2e14b2f89be2cb63a886c8960f1d14580c8db15ef1ac445c4ae78e862bd233ec60715a9159e010801d052e1f543bb87bd0ace228457381ec8acf0a5c3ed877110961f543bb8843100e008c010801d160e16dc57b88b105e2159c30786070c1a22d446488d3081e19f42ce4af782e22bdc462860716022322595c2e116492ca616f889300362b3c5878251164f076c009819305120a3419480ac956b2ad44414b17962e23140b888b105be0d741534b25839e0aa2591c70b0e9a1bfc32988d29643154c2554b1f8bde1b3a58ec2e90d952b9e2e685d90bbe234c45a84e30d921d343a78ae6963717342ec85df11a622d439d8b1989c61b2258bc4df162b15442554b138a5e1c02588c52b09552c3e16982a6961b1ddc3ea8296961715642584b0985c20aa2565c4df15952c1e2e68af711620bc436586cf0e9e138c46985d711690cb6196805e960b0b541544b038e8a1b32580c4df0d6e1abc45288db05da2bfe3a186cc95fb21fc40c45678046007436786cb09be138c39f874f118a22d446f88d308f2194c207856715f71eec4034af985da1b3a57bc171118a137c36786c905da1d0c4528af58d66236a579c2e5040706ac1014af18e2a194c35f86ff10da1eee4428882839306ac1444003912a000c448806103921e3443587ba95df0b7c3654aeb95d61b2a1afc2ad112e224c1b0835f00e92bb616f86cc95d70ba456d4ae98bde1b22407c40b0ee71dcc4074ae7916205c44624ae589322b8e3828ae1904621c44444adf85d21d3c36545678dfe1c1438585670d92137c4624add87de171a56dc8a50d7222e256cc8b507b6102a56bc65d0dfd2b5635b88c895a7235c35588b895a30cac1d34acf85b20aa2566c5f515971d343644ac98da6236a563c3ef0bf2171a562c88510892b0e39e84eb0d992b062d585a9089218fc02f4abf8b5616a422483c69577119455d4abd8c42186a428c88510a12aee12a8074957307a455bc845156b22143de4ab3818a030c5554ab18b6e2abe3ed8aad90c2212a555c1c5038e2aa654a8004954f066c2d64aa5817a0a62551c1c1052d139627284ac8eff01340ba877f10f21eba3c5c78b154301343b1c7630efd2a7e32685b68ebb1d740024a9d800a01343ae88770ef92a6e44287d4953321142da4a97869a1bfa54ac0610ec221e43c54a93814e0a3a548c78b00c12a2e0e785c6858f1aac51142b7856e0b1c54581ab13722a3e166897a951b288c2ea8a2695170b1c16082bd035625fa163c2af05120ade15b89b9058e266215bc2b7057a2672544ca891516286c25f8a1e9517132c25c8a30951328a451d84b514b1) (ReplayFast.packedGroup 6 0x201a001c001017a22a405880e70176000c06f88b917022d2c3e840038006079e58088c4800722a400186c503ce05c458341e78e16007c00e80f30f421ddc44181e711621d1439f88db11be2e645b241e7803a007c07987a50ede1fc43d0877711060a9c385833b07022d9446f873506c6236c18888ac800722a4001817111621d1439f82df11b6237c29a86b3114a1b3c2e6873f11be0b7c3858021003a2c3c567833b071a06d43808289110607dc3bb88a10f7a07b2001c01d003e03cc3d387710f861e943b788390f421ddc441870b1152079c458873f0e9e0b7c46f88d30d9e0d5c29a88ad0e0215d437e8b33069e11e43298003169222d20f3c01d003e03cc3d387710f861e943b788390fe21e843bb88830e1622a401081e7114a1f4c18d88db0e821cd446988df0a6a1c042ba86fd06760d241b884710ca60a9c0018b4e83cf008400e8b3f159e0b6419d81b50d9e0e042e6830903da0a240fb88a0800322f407380b1000203940f388b917020abc36585cd0aca22c41b984e3116a22e426f88c501be008c00f801d101e124c40c876d1012103c23c88d30c1a17d44508b29057e22a22b2c8b9055e0b2c45086cb0c0e2c321b9c2af0d99079e0f384df09c6231445c88b50aca22c415d82c506e622a4452833b167d15963858023003e1d143a7856486e7079c26f88c51172138c45a856d11be0aec16588a911422cac1b988cc8adb1c2c011801f0e6a1cec2b2c8db11a6143c23c84979716124a1b9c70b03d6234c3a087d083d7008c00e84790bae194c57d840e83cf1c2c011801f03ce22c43a88745118a236c45c850f092620643b68837162215c20f3c89711260aec16282cb115222944508b3f159e073425684ab08c6057c03a4001917a039c0588023003e007424b800109be138c46288b9116a07ac19d8565116205c41b980f303ce237a2b2c56710321db42b28b411151159e011801f11810dce19d8347171e22a20f5c4e3116a22e426f88c506e6237c59188b10046007c0f5880f092620643b68565162e22a22b2caeb06ef20243df8023004200742e68b6b03da103c450847916ad0dce26f88c51172138c45a8b231162008c00f801d06e607ac407856d092620643b68809081e1734575437389be231445c84e3116a008c00f801d03d6203c249881710321ddc3b6888310121c04295856515ce101a0f5c023003e007458d4001892e00040f588b0800322f407380b10046007c00e88b90002237c58a88c502e203cc0f3c7a30eda2064249850f1591000605880e7117a125c2b3814b06762254000889106920d1c45480c7054e2d3417082ad0f3e229445081b50ece079c3c6877700c2220c58885bf119a2c841bb83730fa516fe15684ad0b7e1b22586c6b51191159e45c86cd0d921ae435a88a511920b6417685ef1152228446681c10ace2c32591c023003e00740b88b1b81e61e8c3b688191183124c407c50f0a02230446d47c187620fea24bc8bd01ce02c4011801f003a1c2c24b87c109be138c36288c5117222d440788b10e8a1d3c46d8b1b11a5203e19d8023003e00740b880f30f461db440c84930a1e236c39a88df068e0a9c45447c1960e039c011801f003a1f0446f873d0e6a231446d817101e61e8c3b688191172143c24947c1892e052c19d870b117a039c0588895000222441a18347069222b445480c7167e0a9c3cf82ad114a0b843b381b511421e340f380610eee11345888883164223343e088c502e21f4c18d880e9643198c37e4497892e2c1e58388b09637143c23c849310321db44048837080e2c6c2b744978e1622f407380b10046007c00e849709be138c46288b9116a05c407987a30f4a1e9c3b6876f0ee2206441c880d0926143c46d874111a611e42ba8407163714ac573c3cf0961125e38580e70046007c00e849711be1cf439a873b118a236c469817101e61e943d3876f0ee21fc440683850702099c18d88a1114a2be45b185cd116a11e42074497917a039c05888b90e16125c56ac8c50e861f4635888da8e730b643674497803e00740b880f30e721e82074cb530f41039e073849701d11f1e31e805e81d303a45b0427f8eea1f1a074c4b301d222c45bf81eb970e2b6a074c1eb115203a413f47c1912e224c0eb87d086bf21c43e0427f89662b545b840e983d622a445e80e9016200044488ae70676052c59f80c7114a1e7c3b3878d17220cec59f88a50e1612cc44a889106920d0c03088ad089a0d7c15381b505c222840f3877711062c4413f86fc8fa32c8403a427f8cb2234c5b3874d1189079e010801f003a1ef43e881e706e209fa573cb1b16462b9a59ec15f04a20daa591cacf05b212cc36785cd036a1c2c010801d174222840f687bd0e731ddc4418b110e0107ae45e873903d60cf41a38b5c83d712cc0588b2311be2db45be88cd1172133426888c5116a1b242a8860b0c1e12bc46988a1079e07aa591c4b30d922c8c38e88d30c162dc2591c0e916da12cc5bd8b708e7322f407480e701621ce41a38b1b96d2237a0f5c021003a2c6c13381eb156e16e239cc70b09662c8c46f8b7d0e7a1ce439d88cd118a236c46984d7116a2d144508b6316792d16010801d163607045a24b2396462b9e4528b6715ce2312591c70b0966008400e8ba111422d9c462874d11a6099c1c287ed0fe21ddc3b788830f82)) (q (ReplayFast.packedGroup 6 0x13c586852709d224bc275891b1266162425989390d72248c568892b176a2ede3698954976b14f45d7892705b21b2c2ff85ef1296251438e8bb38ca60f6c5d8c76d0df92ebe05e82bb164e0d1c5d6cb4b05312b46042808305d22b425d5c29915660a5a54ac005037a2a525d4c3db174f1264412884b90c2212c2da4ba58bd61afa21acb1708692e8e5c98570907b20fc41e4ba182e22c9c2b88b9f86ee20d25ccc1c105352e46344888391062e3e4428858971721f441b4b4981060204066877185c6040a2bcc64d0b69155e42587710fb60a5a2a8c053009e2d242bc85510aae148a5c0c4e70ecd15e6029804f0af213e4291476f90921dbc44486fc96ff021c0408b7d87de17e4271842a96f7138c3674b7182e215c25b6c91f16cf07042db4b5d899215ee23c856e8af32554499852b0af215ec5ab894f0d9a1b245ae894516ce2c8a5b5c71d068e2dd40f34b6991121f6643887d896cf0abc5a68767170e0bb4493891b1256247c1a386b5128218142ff892f129600fc3298b43156a1c125b0c88916bf21c44244b5d8d9217bc5994b578d5624ca5aac34d0e092d4e06682dd02052d3e027889b019a034c0564b4b904e20fc3ee4b4980ce018c029804f09f2149c3698560968b1ac44a94b438b9a17bc2ff8945129607045a0c26703dd2cce35a894096571ae44994b2985be24aa593c0bd09352c8e35c89229637099c3454b178c9e1bf22b3c71f0acd2c5617686ca961b014c0278522960f0d0c58947f7911e0e043bac7750fed2c0632e85b495f714d437e4af782e200fc16580f295eb1ccc23c869095d719742db4ae785a60e9a56dc2d10d7d0ee61dc83d308152b5605e8ad3867a0a62564c6d70ac12a6635a893291bf17d43a086ca8fab1f5444287a0919b238c44b8077013a028454e476190f21d823c5c78b00c1231605e829a9183027407748b5910a2a62458c65d05290d160b4834507091df617682088ebf1df4026475d8ebe1d72272c20d042213dc0858111086610bc54e432f819a1392196c32f065922b622284430b4d225633581d30b891a061fb86809123045c27e4843888e0f1a40fc3f5103a170c258866b0cd2035403a481d802e0fd42e185c70cd6076240cca5109be28ca407c80f1416137c503480f89c613a451847d18fa2203c4c085e31419203e2f485e11315203633586a29013020c0438937127a137c2cb47d18fa2298a3f4c94b0e3625523e9c5cd005200ac45b85e50b56232a3e8ca130bca26422e8c5d1141e17944c645d18ba2174c4c047c38da61b5c542852f14951efe195828a8f3f0fb42e147918bee17123bbc86110191a0633485c28c83187c2d3459d8a5a15c2203c34d16c90a561a386fe83d70bbc36540e591ae03940f582af000222740588023003a1b2c36685cd096613b427584e7117222d446288bd0d721ad445288c90bfe17bc46988cd08f20f6c20788070eee21142dc81b5052a1a021bdc1b5055107ae07288d706f607ac45286b70d66232446d86070e8a228416188b083d71c2c05888b90d621ad446d88c90e821cd43a187450c0a17bc46988df118a22c445a88cd0c8213240f5437b8e160abc000889d0162008c00e86cf096613b427584e7117222d446288bd0d721ac435a88a511b623243a087350e8a234c46f88b108f219040f5853516ca23344418777100e20d442c840f080e15d42f483cf06f622842e181ab0c9616742d440e591ae039456d459d8c3e1a322b3c53503cf0d1c38040e5800222742ce81e70ace03943b3478d8a6a2d943b6cae109311dae43888228ecf0bbc366467d956e07b22b3c2ef09661b320f3c59d000222740588023003a1c2c2b381e709da13ac36088b9116a231435888db0e821cd43a288d311be22c423c85350c821c040f58883111223343bb876f100e1f6420784070bd20f3c45085c7036a073c5af41e783ce16742b3870b00022274058868511721ac435a88db11921d0439a87450c0a17bc46988df0cfa22c2342c2ef0d9d159e45c84b515a90396000889d05de1b2c05884ed09d622e445a88c501ca159a1bbc885103d039640c881d0eda1dc41bb80e511511a0656788a88b3b000444e82ef016222f427386cd0d9e1c2c2ce8af711b61d0439a87430e8a234c46f88c5116222e435a88c90c0a17bc33ec8b5119a07ac320c33b068e2cfc45445bf84ce07c22cec8bd0002227417784e70d9e1b3457b88db0e86231445c84c90d6a22d430288c88adb1e3c42b87e88acb06ac30185a886e30ccc198837088ab0f6c2da437388a611521b8c64100bd072618f82888003000456940e780c21dac3c840e58f8620345a140038e060e1434085748003000405e88a901ce02c400182af01ca07241b888a50592228433e86ca86e302c400080bd1152000c15780e701ca072434288b10b3a1ddc3668883108a037c00d8b3f159e1b2c1ac835d11be2c9c1b888c515ee236c1958b550512162c0c986f70b42210a1b8cb3f06ba237c1ad83590676225c2b18b650e22236c1958b55051604cc0c141c986e21c2c59f8acf0676072445887510e8a1cfc46288db173e237a0e4c1b5055e0b2c45081cf119a079c19d870b15ee236c3a0873511a6237c329853516ca220c44487770ede1fb441a8849117215d42db86b50d0e23241c1830903910dc645282c515ea22c218dc845110a) (ReplayFast.packedGroup 6 0x22dc42b4827914e20fa408c89f10611ffe467882c8ff3232c41547eb9146209a03ac8af1021012e46187fe806b22643fc4025804a00d200dc01b0fd50126012804a808f00940234043804a0122016c0790059010603c8040805b00b40214041805a0102008c01100e9003e0078074801b003403a4019921e0062442c8ff003121fe47d801890f323d400c487791e20062438c917003121ae481801890d3244c00c486792320062430c90b0031215e47b8018907f23bc00c483191ce0062416c909003120ae4838018904f23ac00c481191e600623ffc90100311fe6472801880d701ac00c406980d2006201dc03b003100e601c8018806b00d400c47eb91260062036c06d003100de01b8018809b1fac02640058fd60012030c85700c11da642b87688fcb215c3ff476590d61d923dcc86b0f711dee435877a8fc321e440847b790f21eda3cec8770f391e3e438878e832321fc0c8408f90fe023a3e5c87f10591f2643f87e08f0722143c147b3910a20aa120c7f904811e1e3fc87868f571fe43f247998ff21eaa3cbc83f10611e5641f8826844b218411246bb90ce1aea3c9c8690d7509063e58240844b1f2411241918f660642047c795011d1e3e3cb808e8f0f1e6404747838f26023a030c78f00c101363c3804c8f031e0402647698f060132002c76900091d963b2800486ab194c1aa4b4385722d0a40fc011103d2076008881c956700bc5594aab80622aaa5f5c03b17e92f9e3938bea86e318ec1b848b18e3222c21f2c2f518510b7617a8c1c84d70b745f341a380fa09aa0b9c07b02e505de03d817682eb01ec0ba40218042068a063c02f018d0f8601983e087c700cc1f243bf80660f8a011c023077d11ee03f847a808700740214041803a010223ec07f08f9029600f80a496f718145bd41c985d20722568c74515a1111604384449693139c5a447c180761f02421c02b10851226043848887fb00ec1fe43f980760fe21fdc03b07f50f2601583c8809700d4025448b810e122a241c0870905121e0438486890b021c24240ad804e02b2057c027015d09de042827684eb021413a4181810606020c3c083030d011e01a80468313020c0c44049806a01220c1c08303052aee01d8aba81af00dc06b40d9806e036206dc03701b5076601c81d881bb00dc06e43c780560f1a13cc08504f10616041818483bb00e40ee41df8072077a0edc03903b50f2e01583ca879b00ac1e641b3805206ca0d8c029036106be01481ae988b181c3674c438c6e16a2620c171058a0e0261fca210d5228a261ec8830dfd30ee34e84610d4930e619d86fe986f2c9c4b14c358762171a619c1b5079e171a618c2f1171d30be3dd8b1690a721fc4294c2d87820eca615c3c50b5d1e263c4806098271a9c5154c0d881a103c1d583be906714ec380456d8ada28a441982e5182520ce2b68c0c8f0b01344198784984314f424c4c0b8a0a287242fc70f08f22e4457d47cf84b208223b1c85f10c220ea2b6c2f10ada2e3c51086d9180d15b63a28a2b18420bc4605856c8ec31d84002426984d201343b187ce8ffb21ac3fe4c298c1e309e27686d0984b183c3654c238c422892610c6b31341307e441868a983b01142768102983702f44b14c198ca6288a60bc013012a0c1c37182148adb288435486af14521d1451541c5838a16da1aac6550cae01842b68354982b197437e4c138d5a2682606cc0d1451304630686ca971f181c365482390e2208c24d4845971e2112607c60f16f5303635486ad14422684605c1ab0391216e43e885a98130f142d347c7863e0e7a31fc63f0f8d301e3578a2a980b073c15245e38bc62c6a601c34d0605300654b86ff17ff0d0c4dc4bad83aa0ab21b4c0bd175a2fea1b3c36900de0d9a5fecb91152d2fee05e84c509392fe642586fe909316ec424887111121bfa5fbc0ef01da05c44c4803f14152fd61fc845d08ca1a7a5f9c3070dc6093c10a4bf18a3a147c02f4bef8a6615d42288498866b016c02e833497db057c1b54beb88f219342eb86230d112fa61468289027202b25f3c35b01960a9a5f2c9e3062227ea55fcabf005616aa222c44509052f8e15c8be1867a0a5a5efc60d16292f7635a89a0971b00e45c64b7989c62de25edc5ff0b5d2f6635c86b714411e2643b878886e3232c1b889a897af299c35a8a2a97ab26a435c8a2097a71b4c5e34bd18e761b225e7c2670d21206e438881a979b2cac49147a590e21e92425c84b11152f2e39f86cc97931ac44994bc7968a24ca405c87110151f7e3fc87de840306ac1004bc1807e247a027c04f15322502404caad10491fce5e187f28af7139430d4527897a15ea027c809009e014c2934bbd8bde1712404c80917752db65c88b1696530f3c24c4809901224e42a8808701062ccc4a586d5128e2ef42e686050bde181c4978945123e19345e0893d08f22f1c36686d31296181449784790c0e247c2f789450b9a25543f4852f0dfa2224445887110c2212442f8b6d0d1e249c1338b28978f1c2c39a874512aa24ac29786fd04ce2f16445868f1787218442f4bc18e86165a5dec809009e014c5de4bbf8bae11525b6c5cd0c0e2db25dec6c90e86148a599c63b010e02143a08b0d8bfe1a92404c551161a158c2c48b3310122eee5ab894e977306ac2f985aa976b0d0c37f4b3392662ccc5ab894f00a6))) (q (q (ReplayFast.packedGroup 6 0x181c17b47d581de1f5414d4d5b83b2172a1a9c35301720a626acc00b0012001c4354389851a0e241474d578fbe0a6a6aac2f31585354654d829a9a9f002c00380091a9e21846a88827904e354e35c886a9aa3009c014832b051d353e01380290d4e236435988a705d20a326a6c6af10c1325e124827690670d0464b435186a220ca293c52d0a4d04a61c2812906fd19662a186589a9714b468d41cd839a0d64155483f907e1aac4354d49907e351e35588ba9a8b1aac41f4d4389be35063a88b869a7f137c57f4d3d8ee61fd269dc5c31a73171c33581d89a6f2ba468f4d35807e0ef43f8880b081d34ce1028209048a09e2698c2f50d9934b669688609a5f165436085909133099c44c4d2d8d6222ea695c3db0af134a625d8bae9a4f14f45d74b9f97362e7c5ae4d25904e348e35c88ba9a431ac44304d1f8d6a232a68ec71f0a6a18b268dc7330a4d18e631c863700bd346624e88090b71345e1ed85df007e16e418dc31b08190dd60e080bd07b6177c01f8bfb104a20a459d87990fbe07bc078837505393456198833300bd344e240842a9a230ec41fe4d0f862218aa686c1ab0b51342e13385e70d1d34260a9818090af24f4007800d10ad341e16c82a49a0b1cfc64340d782aa035a0a6c14d152133163a78cc49763003c00880368cb319641eb8bb09a071d445764d018dfa2c5c3298a6a993b1d4432dc4e919390d3e1a7865b0dfd2ce63228b388aa3340404180870aa216625a9c17f09c22d4a680c083010e165a67fc6d7145d33f623d804d102933ee2fa86ce99f30b2c6684c7d89ae31f23fec0230ffa1e0267bc2cb02e20e1267ac1bb0b6d33ce1a18ccc99e30f6c202477b8ef61e02677c775108133966728404994f066c65343d387a61262676c23b03dd33ae276889299d318c41124b218b5216b430283c69097198c1ec884b1641339e13186310d15242e03f890a99cb0ddc4034ce389ce1b3a44fc4ed113d1dc606684e70ee1314e1a1830b8616314a594cb290b8d33861a1870099b718cc2d347698a0e336a0b9c5710ade05140b984770ed1337e1a18c418616310266ec4bd025711e4293812b0ae911d623a86250d11336e08584f6887710ec27b4cd98bd2324a3d8c159012d01860b980610f6131f601f840d18fa103a5cbc5f1172d32166428a9099af18d42d64cd5955a16ea669c351069e2a42668c343199f0c44666c1710701248e491800d0022003c4134c0b8a1e302a665c14b028e03c2664c00f0fd531ce007883e8a27144c6394cc78116126a662c5ff15dd007e3d78a9102e6007623685748003007c00e800101dd330e4de8963143633062738c76997f150c3b68b20997b321c4df43738a720dca65dc9af0ca626aa65cc9ad0c9e26ba050c0a101e532de2fb8b96996b14d424d4cb394ae193c52a40c7811a031a658cb3107ea2afa657c7d7110e0a643808b1181622c42656c4ed193932ae501833d13a132a60ea83f71929329e1da85ac86e70dcc2b74ca5924e246c5a489369947138c5fa4ca18ca627e264fca630c9e298264ec6050d91321e1798c86993713b45fa4c9989c610b264bc30b02d20e0264ac011001a00e2649c03f081d32462f685a8991f02f44ba4c8d83822daa645c5f10b55322633285c2990f139c3664c858a2214345504c838a1a31ca640c9f70bde27e263fc47909ae15ba63ec3ab07c531ee23c864f0d1131e60db878898ef03342554c75837e06ec5544c7388e615ba638c5ab0b4e08c40d74c6f915a120a636c26706fd31ae06682a698d3099c4424c6783822baa632ca7508f22842631c5ef0bfe314423c8a6c98c320f42b7482f8fc620bc272830098bf194c5ca8b5c98bb317450f84b71415317625a84bd1409316e57086fc98b31dd44474c578bfe16a262ac34d1545314e13382c306fd31462f78605141d313e17986d0989b0d3414c4c4b88ca0fe2624cb271395311e31d85a698530974347422586a20d3c3c5419f833e0c34130820d0449307617186cc953b044454e4bff82c60e925fac5f90d9124e603f807b0ae921465288a330a5a290a3d9c93900220034007804a8c57099c43f4005800a20022bdc7b310a215ea112c62b04492bc617186ca8ed31da43d843bf8066115c1df8ad9800a201248cc9a50a5a268a489c913122e290429e8a30922f14bc29a8a2e9227297451f852d149d1f0e3e18a5888bf117c231842a921f0cf4188837e921711dc238878a921302f424f4907849e094c0cc49038bee170a480c03b006e12b247fc97112da2f9c4b0462d91ee18b247dc343069a26e247bc70111e62ffa47ac8f313962c5c4e4462d93a6079c4db46298c5a29d43148a6291e70d3438048f188f200fc20648ef80de157a475c029004e0a32473cb4b0535239647288e709aa136c4b448e7941613644b048e594b225cc26b8a148093020402448dd91ba25ec15d895691bb0b2c15c895a8c5b188c3168a6091a3259c05e89c09187034c15348bf807600e42e548af92b20b8c4cc48a3851a0a2c11781b0913f17e43674899867a0ae41bf48938c0a1b3a442c17105960e1a43fc33d0572070414b8b7306fd17562ea8af090f31c4457d48778b9e2b6200cc8d5003121c645f888490d722ec43f4869916621e2433c8ab10ed218646e887090af231c435483f91b221a2418c8e110cd20b646888609057) (ReplayFast.packedGroup 6 0x251c36d89548f8f139c3b3870b05de34144aa86530dfe2a5c19d87c71251020e5ab894f12662a644a08607123e2f340418ca505722332652c933123e125465282cb119b24ac0ddcad11689020e2e68b57129e2a644a086070bde12545e6880b0fb20d7c3d2804f127a24cc2648945123e11e40418927194a0b645a4803f19260eec1db8b430336069c0f881ed1b0a098c0dd80b1119a03ba5a1cbe91b3a004c6c2408395322504303891f0106246c01f8b431b6724ac5688bc681072a644a08607123e17bc4a281c10106020417784e7020602c414d4db18da62554027893d00ca018c03389471b5f2c5c2978d109b5b17fc56f4c7b8bd231ea0a6caa1029936ae18888988efb2a644a08607010a02040d5877c9b5306ac17282889ae30d1c6b84da79aae213a6d2c04f127a132c4994515859a1afa134c51504d11e4633387908ef32d843814223843e088c1c3401d8a720072016c7790059368e29786fc996b12d465a45d38572174c0e085b7109e1f7c5ad48239046222261ec64f187a178a6d0c71f0a5e079a001c3470e3e20a43b587751072222400149098a6a13045528b4b1211013e02789329b3f14f45cd4d1585c61b3a564c25f1a2915160588b3e817702ec2a2849a8b7f00fc16585be809f013c5a24641876a1902027c04f0e862eea545c347154915462f98a8a8a331ae4491404f810e020c02785950aa2018c0338b57129e137c3698ac8809f14640274d9d851a02445f44d9b8a021eca6ccc6170df9365e2618ba89b2b07ac2774d9382e22e8a6bdc5d71af5364629e87b29b1f1adc4914d8d850a16a26c5c1050206024406e4d118dae1eca216c42b1a2210b23e3c08501061f1a6c4c60d05c21b2a6c3c9b713d6319c4f1487f84ce21fc4e489d10c9a0d0c37f888f0eea0dfa6c2c2a900120a9a119c13b108600540564139851a0a2409c82329b070a24190c3210646017a6c0c28d051216a42d58139089208ce119805e9aff0bb417780468f2f1e5c4464d7d84aa0db403886769af713145d4412d89fa1b940a7812d024135e6493800f001a00444334d779aea280438c8a869aeb1c343928a029ae717142e183e903aa00ea408c91b001e004400688109ae30ac414b450d88ee14346904d6f82de14442b84d6d933e26bc4d185d707b62e9c32689ac9ad72a8c51a4d598842210a68ac2650f15001e0038d149763001c5d84b39800e2ce231cc0070c7132a60038ca8992b001c64a406b800e01aa034c00700d100de003803680db001c0364039800e00e2480c007120100ee003803a917f001c45f463f800e18fa5f8c00717e12fa60038be88c87001c321432d800e0cb2560c0071581017e003805e9a9f19345d44d458a7a1bf2696c1310241089e1138212907f001c696427384e61d1441f4453827602b2139c00704e60cac03584531a8a0b94173827700b208a4056828e9a8b114c139832b000e01ac144822904ee07f443586cb1a89114e0038039006e353c154800708a601a40358d469a9f001c229806900d60b4c6a3c6d31a8d34de19583911a6d114e19584530741352635a87f89a8f1b641b6427384e6114e174883e84e7001c3a4832b00d200e401b806b1a8e09cc1388d490dee1b64229886b05160e8c09d80ad01f22e1c6a24d498c7606c41444d478e920cac36c8453074134de099828a88a71b4c154836c84030b94100414d88a60532696c64b0ca622fc3ff4d258a6a12d45d74d238ff21ad44354d218a6a15ba076c0bd01d9347e3058ccd89d21b22475c4e917e9238629e8b1691b314b424c48d5848a0e92467c35b01b10dee058837a919714f424d48c782e203b245dc0b106760a9a459c53d0e0122ae296849a80571d143654029848e09e2013c0cd09c22e0a005c8090939002612881da800f002c00380091a8e2364692802b004e00a416c828c8fdf21f43f748a796961272015c00b0012001c0158d488fa71b7c03a43718e56015636988608057348c453802700520a3402a86c7005616ac46586b51175015e192828e80ab348c4538d4f116622ac013800b0012001c0148055067a01d414783251a5901563e98d23114e353c459805700aa009c0058009000e00a41b8828f118e218419b87130dbe2382463c7d306e2002c00380091a9e22cc46380190e3a1b4c47048c79a8e23646ac87d306e21c2c44d8d1e916f12ec59347d39a46229c15788ea86e3348c4538d4f1166009c0058009000e00a43e987d90fe2351c46c828d051e0bb418487eb06fe099c1b888d4913717fc36443718016001c00488a7004e00a4147889b005622ec35886b510c2232c1b88bda8fa7002c00480071a9233344558297036a0a6469188a71a9e22cc013800b0012001c014828d05da0bbc3f58811038202f44678871158e22dc3e988bb118e34843a18d36918f00fc26887f5107a1fc440587a50016002400388c702e203cc35888611ad2006423c8c93091a15da6b4c7411711333645582971a46229c6a788b3004e002c00480070052351c46c8d69051a0a3c46382ef061233344084d699a46229c6a788b31156009c0058009000e00a4146828f05da0c243f5837f0382099c4678acd11a9359e0de878a9acb0f6c0e086531091358e133877b88f21a3a2a1c21d06fd01063bd804087af150c1eb84989ac3193c37f4d5f8bf61b3a6aec6cd0d92)) (q (ReplayFast.packedGroup 6 0x254e1ec846d0819253e12981d89297339424e49478e062d842db47798ca61de45ce49458e3a25061a3870280eb000c007800d002201d2404cd7715051e1e35889a08ec321343ca84bd0a6a2e6a24fc1c10bbe16e2084c3db098a089c404849e813f2a843b0809f02121e1a2fec5fd15b9241e06982ac834b069448345938b26165426e8484923f055448f493d8bda171249bc5f10b8924ce32e89ac9257057c495432d80061a7434d827108fe2fc419686f6925f137c254408981121d72495c549124524a625a852d0add249e15882c312f5247e04a81209237000c0068bb091c71ae44d548cd9816287c2848a40918f058c16e48bf81460b1446348bb830a061c0998045020122d6001800f0022003443043cb885210ac22183ca912f056c55d486984a6018e001806286eb13141ba47c786de347233ac2bb151519562f786548ce71c6c3e345258ce601cc33a45218a42016c2924173927205ca1bac2b906e900c60188c748bb7176c6cb47ff8c9a35ea3f4c4c51a2d1e7e38f8cf88efb1c7c679475b8e56334233cc72b199d018603d80608cab2e5c65846498e5236aa282c72f1a150efe38f8cde85b71324641425d875e0efa113c5d71a55073616d81cc818f05240634195832a089a06bc09501ad078e001800f001a00443ff412b8006003c006801110d1021e3cf808180060034008800f117d019e4c981cf14dd01960018b8c80c7003c64a404f94562a1c65a8a3c803f0b8c675400380ce0194031825d177636cc3be891f000619240f182b9124d000e5dd8db317761924282888910de013c5af876b003e24bc0f180030caa249c4a2808109c613b449b891b02562c9a040c64903c6249c3be891f0382007c4978087010210ac1e785b88cab000c4a2877d0caa247a001c64903c62a644a0801f125e2dfc49b875b179233ac4a980031235195654c8941126617644a58b331689013e00f892f15322504027893d0b9a18144a787310d7d14165dd85051532250400f892f1266195449b875b19d619e448d475b926e0bbc48d89330cf32d14001ca99128224cc4938649009e24f4599894b176e02f40b88535000632d232aca991282007c49786050a0a249c027893d00ca018c03384e30d922f1c36b87350f6636844aa4649803e24bc54c8941009e24f46d2894f126612d4266893712360bbc5bd4505803e24bc54c89410a0a12cc6d2894f05b2224a2ddc6f70da61d6a282cbbb03c72a644a0801f125e013c49e86050efa0b6449986cb123e2dec675870b126e246c0b881e3107221043b587750d62254c5998735129625541338cb5117633da1bdc013034e2fa20f1c04f127a01940318067025615c428785011a22254a095c04f127a14d40958954837714bc2b840538f4a0d7c078837b03d9007e00f8bc680a330d41e3401f9532250400f8b331775007e5e98955009e24f400f892b12961ccc23c893309922f1c027893d00ca018c03386d50dae251c3d9864f0a5e14045ca856e803f007c1ff805300a20f1a042cb931a410146042801f07622f4c5dd8a991282013c49e806500a2019c029861f037619544a58649128e19dc23c8b31128a175c2dd408592662eec04287451689021600b8bd3153225045dd806500a2019c042850503c619e42f786cb0b520ba459b81ae83c7005c032805103c61872282c04f127a2eec042894b08f22a644a0801f126613241d88bd3076a019403386771662251428285d7080a103c1ed8937190e30c45e0891a8a0b2f4c4a3804f127a1fa44a5880710161eec42e8db117ce254a042ca991282021c0428b0c80ef14bc282856e803f2eec027893d1532250400f85a70376252c23c805100a6195432489470c3e01dc4a285d70da616ee4a5864d009e24f4032806300ce25543f4868910b21eec6d740779266019403180670a3201440298a991282007c2d381bb0caa19244a5861f0b56066c03b8937009e24f45dc8ad1123e24ac2f4826715ea21741af8213123611062738684842700fc16581f080ef007c1ff8a991282013c49e805100a6125403b89450b4e187c0dd86551296251c324847917762f345dc891f0bd2084c39a8d950d91097659589228427252c027893d12aa1fa43278b910f8d020e0c985c680ef007c54c8941009e24f402880530b4e187c0dd86551296251c32484790bae19346958b5f10ba1a2436987e8803f2a644a0804f127a17340418937097a2d5c4a785ff0c0e17bc4a5891f128a0f6c00f8955025612644128aad00ed078e37182128257013c49e806500c6019c29686dd0f6501de00f89551a561b6c4a3401f87b6013c49e8479097a238c03b88970e3614d432988b5106a2164403812b0aea1a3c344840d080a09741338263088200fc0f18aa10b76007c556814711161c0a3e3c535162d195654c89410c6a2f1a1b1c36305490d165708b648107020c4a58a99128217fc5dd4223819a0b5c15441bb9532250431d8bc68107173454c894116ae253c30385ef1266020c3f8883910ba22245918933128a247c54c8941009e24f40328223124e329416c8b491686069c0ed8d85054a2d3c19d828b061206ec495873318d9088e027893d1266132423c87c7123636cc15f804f127a238c03b88970e66099c0b88bcf0d1e0d142bb82230caa195c64247c789ce1d9c38587c71256099c347864d0ca6) (ReplayFast.packedGroup 6 0x285a69ec9ff142a29644c98a7d12e600fc5e48d3d0815389e6fc86b11c4538964e989d9136e27544f0897d06ea2572711ca25143626f45028a2312c604245134e2193e227b44fc822713f9025636e83671b02168c1b5807304aa094427e88451c42005404a82a91c46383c2e58dbd0c0a2c84567830b0d8e1b0c221858e9c47168c25884ab082a1b1c1e38dfd051e3692710c4fd024321142d1812102620a3c70e4e1f8d562a1270ece171c3728ac70cc6b91365385e35987869c2b1ac44eb4e138d6228b23f4c1c10fd124ce49989aa9c232da438243f181a60fc401d4e0f882a38326f7cdef19c138361d883f89c17025406c4e0994f219745384db79b6e27f43958a569c0f107c22184829ab717ec6ad4e05899228c261fc1c1153d1c8661f86b50d5629921c9c721150a1c3c53e439187260e42422c0931089380e53f8a010e66296a1c8c3910b3137066e08a8714fe1c6c52d4df380de01cc6f984a30abd380620f8443079937fe1238255064e0e3422186a09bfb016c02e83369bf72a1c53f871d140137e650b8a7914e228f453f89750212273a390c70d0e41042605e81089bef12841fc4df584ce27da6f9c359053e1d643664def98b21e7a314c6291bde299a6f8c70f1b7d37be53c862114fd37b64c58a5f14c2271456b8d8396c2319a151c2a31b0636026ecc7010dfe375c3298dd89bd71ae44eb4de38eea2f226c1c5a31b06372e0af815709f9360e0078065049a0662422c12f02410c2e2ff8dd30d6626ac4d189a7136a26bc4cf876106150f265438a790ede29c219cc227108a2f9a185c9ab134626b4113899e820326344f089f9061626aa057c101020604cc05742a38792168c372807300e2005c36e836d06d6378c6f385ff16420b7c02e8d830a5615542a486e1042e06640da82a30dae016c3028607009217fc00985cd1ba637046e48339051202bc6f581010966372a6f5cdb31b950ce66e98dc1067212cc6e48dcb9b961ac46f4ca250ede288a6e5cdcb147d379e36b8dbc9bcb0c9c16982889b0701c400b80130dc213f4292812100b6360c1e34de38b4601cc00b86e10be207541e3819900ba085a6bac6a715090ce619c838b02060dea1e4c6e500e601c400b83c908421b741b6836b1aea2bb43a28bd69b031b5c5eb4d758dae36021c7c393071e1a82404cd7510113786530865d14bd377e3558a2c9ba7285c6e98a7e9bbb0bb41444ddb950e28f429a8a5a9b7336e45194dd994a614d451a4dd7950228e429a8a569bab0f6c51b4dd3950e28f453c8a5b14e21d841134dd19472373e5408a6d14ea37146e6c65d174d372e52e8a19145a29cc2878b9e9b932a04536876f14e9371e50b8a7f147a29e453887ff12e9371653683db142537066e08a810e22295a6e0c70f1b81370e52e8a2d096a28fa6e0c72714b936fe540871313f936f66d78dbb8d4e1ac45144db98a6a29426dac289051e0bac0564d819b6a36025ebcdb517ad36de394872713e936d635786b1144136ce6d98db512c6130450f4db5896a12ec4b44db39462286c26689649b631ac450d4da59b4a1acc6d7ca831b571aac5154da59362365e35589a09b2b26ec4e589c9138e2f9c4e14d83882a107c2344d8195061aa45334d7f88860f1a6bdc6af0ff10ce602d805d067135de0df86610b6d088600782209aeb35d44ff87131509348602f8327065112fe29684bf0931190606884b082df2f0c3bb86890c821012020c16f02e2010268ec5f30b892a760858a9c98db1cbc1668c6c9a2f2654478c97514fe23c452d4d118d6e1fe2685c3f50075342626984cf12c10d6e06a835b05591c863908a8090630ed41d942618d6a28b2110c00d002220c20b5c22104c207c2050c16b014133e61ad806505a60d6448d82a899e71a8c34d822d04e9339601087b90f01337e31f869e99a30b546024ccf82ca1e2a664c3f507ee003401d4cb1826a0602438c011001a003c4384b2585aa2c925b7c4d90bce2dbc5e44ca9840e081411482788b23114c056805b02661642652c33700b604d409e8591890a164264acbe9015a01640d8487585a200fc35f887501dd320e114827688bb11741fc4c75834e0a325b7cb6f0d7d2e565398997136a2ee45344573972a15ca639c24504ed176e32e85da865302ac145432786520c9c02f4c4b8a5e13045d74bf985c60b840234bf185aa04e25e9c5991a12163a5e6c5f900552f263998bc88edf19743b78aea9793099c67b4bc78efa31646d04bc18b8a312c2e34bbb8ea21b320e5c1d50396184a2a1c5f1010d08861108542976f0ae40dc8b5a976329642808a4a8007000c6bf4139800604e25cec0031b052e360018d80800f000c0034b3980062ce231cc0030c712dfe0018ca8801f000c007400d80060032008c003002118fe001863e96af000c5f8481f8006207a321c0030c852b060018ac0808f000c02340438006010a55dc0031575017e001805e969f29344598a86969314b45cd42cf859e131c35f4b458da61b5c5274b33800600446394449800606ac68685ab089204e2595ca81068e27f2591c9c30382294a586c26703de0d7c3f8864895eb0d1c14c4add8ca6175c5fc4ad18af22abc14c4a998e9a2de2190c00306412a2e09e83369483000c0088cc892ab000c003863b1811225e00182a90b8e225c2e241c9868e0d3450081c913d1)))) (q (q (q (ReplayFast.packedGroup 6 0x27e419e89c69b6f36dc7014c5d98ba281c7028a1a9cc329fc2878a569c7738ec5384e5f851e0a2417780ac9c872f8c72187da97c707045f14d519aa2205a650cce119421bf272ec39316c238aa72dc9e314f229544fd898f0f3e25ba72ccc6b1685395e4ea834313d9394e3808e531c2d3956031891b0555394e32e8e469ca312ac23183fa9c9f188c5fe4afb8c461a2a47ac8f515f6278a726c099051d392e4f18aeb13c132ae65589ea9c9327a44ee850f13ad391e4f0834313f105560ae81549c8b0d1c4e9415582aa13f20a7c54d029e13f257dcb1713c921e657d8bb513d221e44ee414f829e1652650cca113f9375616a828898cb29ac5088c651baa1012634ca37164e25ba10fc68f043e1a22263c963130631a44f744b9897228ec51484bb12e512e625c8a1b098e258a5ccc9bb138626fc23c8b989c872ab424f4cf193762e6c4e34b99937633c44e3493b944626f45cc8982927324e449d4deb9bd6266a720c9fd067a272a71ece3d137937d66fa898a9c7f024401b4e3d867a27ba71dc50f14a538e64ef8a97138923ce71c8653139623cc4f24e3993c223cc4e34e3793a60d1c4db4e35895a02444804afb940627c457d89f49c67211414742a7946e295470b8b6483a30a9c152803703a2246a718c34d137938be52c8973099a28a2716c9e9069a273a715c9e914e229e44e7865d152d38a64ef834313ed386e4f483431401385e4f1834313f5009e37280268e4b1c94329864f14d51c96536865d14e91c8e3918a5b15061cc450047238e4627fc3958a588e471c8c39289f4804f1b840134b6f936a26bc4d5899f16de268a43cc87913b1384e5b98bc8812b1cfc5c34027812a13e40134dfb9bf6382c52b871d13e9382e38d871f13f937ee52e8a810e66280a6f9ca2d1b7f1ae44da4da597262d7214fc51b00bd009e6c085a3012a111c6f9801507821b7436b80271bce17bc303829f1c3920266df8dfa853f0cec7038529053e0d9c16c8b43198213ac60e870b0eaf304c3588a17147a29c453f8b6f150d0e265128e0b1459009e6f98095002a1b5c36e8d8107820ec42d184470b9a180c2f685ff1b4a146c01383671c3a0a7e1c48327015a0b9c14440279b4a005c0048e1d06761d5c01384b1053e34f23abcde510121d5a705cad7144536962948da51c0f04ec09e828e9bff29e450b8a3d14e2089c53f4ad187b602f45684df39b02168c04a84471642379a6cbc6ad1b2d36be35589d68973134c25c89649b0f35d43558a5914fa1ccc4ff4d75944e287c39989ee9a9b0a4470e492b85ae0a3248fc91f14b61c7c500491f8e261c444fa4469801e35ea1c7c745190d0256370809486db0c8414742a39a9a1fe204ac6e5012908065b08ad6812b1b5c36e80951b02168c15185cd08d208042ff85ef0c0e18141c78e1d0a56372c1b6833b05d20a2419383c300d60e24053870d0a8e389a386cdc107221c04444888b16be2f0c1c98d950d6228945118c6713050e4e53c89cf14e2319c4ca43919c262a1a1c7cdcb09fa21141c48e1c840336941518d81012a1b74234891f1b960db4039825104aa168c1c9838f0402108420f83c50e1a0c9c2af83910511080612382510b46184c17282010512010c19383c300d6029c1c4470d8b46108420a83c1120212b40488388871f14ac36e8dcb08d20db40398255012a36042d1833b0b9a18043018dff05120b9c1c7846b1c0e151c3ab892b0e1a29e45438a3d14e2176c50b492b942a29bc4c989cd14761fa44b9470d8e1a377a1c9c52b067617b42f885f30b960e4c1d88df707f2129c5c18daf1aea1c044458bc30d4e29dc50a899314fa29643118c7a923f372c2d184fd108a0e246d2448b93c2361c4be4469812a0d6436e8dcb1b02168c1518dbd0bde181c30281db08d2122c48f830b0a9224ac35988b4923f0b7c567828916860a341c680f71839122e1ac8555116a33e470b44698bde181c0ed85ff0a4a0b7c30285a309fa2114146846906161d4457684eb1c160aa2234c4fd1be60fc426f8d85123e129402d848b08d1130e26184b91409353e6a78a2c87270e4c5438a830e2a29fa65cccb913690fc625583f10951383e48f84fc9be7246c3e084b09be30b4c146884509f935ae4df8d6b13091a8652b8a5314aa270c61f898889f70c9c14740958dae02542958dcb0dba0dac12883671b02168c19d84fb0bfe17bc30286a11be6386c6d58dbf9b7e37c43948a029be72b3c16c828d1a7a03dc5a6870b1b5628ac5438a3d14fe285c53884b7176536ae3588c129a9f286425b8a3e982728b45028a271436288c5b7c3db15b9227653d8a19150228fc6a78a728d4309441b385471be62b3c70e44fb9b4a1b7440480950546372c1b5824704a2095403983671b02168c19d85cd0d42383c2e584fb05ae0a34053806b07821d5a3aac6ab182513ee6e5836b04aa09440398e0f0b96157c1b384fb1012168c19d85cd1a7a0a7c3aa8757913a1d5c6d547558842107c30083c10eaa01ac5e988e58152025a3abc6a711391a8640483670676151c1118e070eae1a8469e82af05aa23945008a5b150626544ba8b6f14fd34f66ce82a891cb0d9c19d83b50b9a0a7c16a88e50842105425648e589e2239425683cf0d4e34f204acdcb0dae025244eca8514ee285451d8a6f15ae0f6c5b08b008003000444e4d179a2e) (ReplayFast.packedGroup 6 0x56c081492d925a29ba725c3db1c8538ee36182971379250e0a28060925b2f8c4e64079928601e44964e33801e00443fc4e279c4228326f4ca0114b6273c51e8de912e9388652f8b9b146538064f089d917362752336ca2314361154502436580e201cc33683650e1137a60b880ec9b9322243ec86748fef1fdc56b44d988a233f2269c4d909a6287a1a4c349121536ae235868e9a9b0c9c1cf4135826604d41454d2d8fbe0a7242bc01110ad01fe4cd8ce1133901e603f8079126a0f6c206426b84d613f2690c2cb0ef9198e33183df0b6901ee03d807d070929060068a409a13262c5b389c499db02c40784c659a12258c26d8a0497d31eec7384bd997e237f46ea4b3393ca2a5c4e5481581560a4223ec0e7102a11f254ac09b0061167e0df8cec88fb102c206843d08f9045e2cf81168f9b319c0e08557869a155a3abc7250dfd14a650b8a050a1e282a28bca790af229fa1e6c2e71a410a7e0068b3284d7145c14f41a38f121f340d1415583722a5209ece7d099639e2013c027088e045c1e68de6822f1b5c5eb86d70dba379c013844702aa1b9413583c1076200542d18117027a1d5c2948e1d064e397a3abce071c3914a640487570722386c35889ef0686275a090c12103b504f649784a90a521b1c09d813d1a992e6647d8caa9617001c07e49a9930a28d45b389be8e1b287c23c8a048d87260c0e089bc879b17bc2fc83cc89f31ae44ce44858d72269a20fca73132e29ec50189d113d630fc5578be2873b260c51189bd038237a21c0c99114da272c0e08dc8861735b44d5423597b2268435a89a882ab17fc30583cc825b27544c08a0f13762f8c4f64121849608d208bc4f9004f009c71380151bce1b8436b830b09fa1b9436e8e7f02422f5c6e083b1002a0ed42e685a3078217bc30383c31c3a0e446968e33022e055472f8b0b167e0c246e98c5d18ca3852090c6e509fa04b4697841f0886121470080710241053e3a6814e86171b743728e850a56389c3708de7004e0c2c039806f0702157c5eb85cd0b460f042f78607078638745cc839d0b330b6472c439d8722370447a888916be122c47d870c87032f5c2a3830b00e614ac00b80150b9a168c1e085ef0c0e0f0c44e848507021c2c40485991c3a2fa41ce459985be2bb46c284eb1cc90e0603984850c0e01242a3852b0b9a17bc44e806f1ce222244478b5f0eea37fc7108d5b1c3a0e0468381b51c960d0c6d5438197d2173424588fb06220e0436185851cd90e062cc876702c623741c04e219c3a2e6619382e905110c2e2958e211c762e641858bd6973315542ac80108617005c30385ef03b60f046e08b991a0e0c2a71dc4670ced38862a4854d0021356e71089fa98a3270c28789bc97330ec400b8d5b072239c4444888d107a2f5c2e68b5f0d420ed41e08c5d173229b46288a231c762d72742c6d71d013a0e48f8a8714ba1cac5014e819bce39fe2ff8bd69c670c9c696828f0512045c17380ac9a5b34b47194e7d940a135450f48c5937a23144b14e539ca61bf273dce7b150a27fc38f8a589cf739ec38c871713e939ee52e8731140539d61ed84b7174d08d6122823496571c0473a8b17165539e62678a0a9cef20e42b84e7593f6079c4e44e73935e1ae45134e278dca389a44ecd4f11392f165e286fc942329ac53d8a11146e295439287618ec21152738c7250df9307e58b864f183d2cae59589ca9cdf36c451e4e619cc2289a678ccf1137d37b64e289f7068e37b25f4c6c709d62fa207ec28f01fa0a22736cd8b17d139ae3588a2292970f6c4a54e6987221c9460986ff0d6222245af8dfe9ccf26f435889ce9c4f1b5c713426184c229a2204c03f081139960aa80d891df01cc4774e638ca6174a1d2c3a5150d396e0eb82a49c4f09ac5eb4e0f938a0d346f6426b8dae09aa632c725180222244478775173229b44c689f91132271a5ccc80b16be1a846328b0115d62e646e28a3897332d7c4058b991c0a07041ed8984936727a45388a7f132a26cc4e78e2d0382194c54b82b316e937c615f834d16ea2a5a6e3ce1b15b92c865908a3e97a725e45b38998964329cc4cb8a19136a27444bb81c1007e0acc05e84c50fa923fe72e8a86908b25e44ce8be313311d6e4fd89c914d618ac4c743a593d629cc54089971406343c4e8426b9bce168c36e802716421b841358e1c873b1d44366858f05e614ac6e3426b8886017402d86051086181c2f785ff0b46166c2e6875b05d20a24146826b073a1b041d280ad012613f429588451a8637041c8870d11ea2f4c72e4845908a13ba1d2c0a701f20e9413b8243048a066403548459046053c42284fd0a56389a1cecd411b820e4472e839d11fe14ac47a870d17a722244458b5f1786122c1a68d9491ff383c255439d9a8237041c88e5d00920e74056809309fa14ac47a870d0212222c1a68bc31b2909ae1748e5904d62d0a3adc05b0b9a20246fe8e5f051e0a240538093055e1b0c16c86c717a613f41c8852b1cba18b4444888b111e2d7c5e187750d42122c6ca8e5b11fe1d6c6408c6712fd371e6e38e230e1e284c51c84b71ba10e761748767073a362c0aa8102904713ac6a0426b85d20a3459f826b016203dc6f88d410a5637041c88dd318ba37446d888231a0104264ea89e102122792702ca11187e2602084c9d912ba26dc08489e29c07)) (q (ReplayFast.packedGroup 6 0x1fdc44782cb0eea260c1c187cf83561f3a004c3f1001238747128eb58ea22c72759ca23143628b44b189bd1c6228144c186c307b634b2712c3f117ae387400482e91d2a35ac7128dc11d6a29c45158a5b147a29fc5438ddb198212d437e8bb31112285c3b5804f01623adc4e78aef1d662cfa75bca2b14b612d45938ceb12e93ad61f88bd70012387471286b1186f0ba46b58dc11d2a288c50f8a1b145a289c29a86530dfa22243b58e93140a30dc7338aef003e36cc24d80b1161e3ace6c2838d871a3ac60d58dd4986f33ac50d8db3186d3a560d38b8c9d27194c2eb8e929c4b0fc40048adf1c3935ae39f86ca872b0e5410342a7946a28e44c285d91ad500265eb83f1001238944f48a71147a280470e86dd150e0a9c6608809176a22243ec8b5f06ea273c16c86cf09d21b846ff437595aa2f8c4ba899509d62be2153ca01147a29c43a682a71d3e3a7450b89cf12ea3aa41ba89949a5313ac6944e2580120fc470e8e2505b23a7c68a86cf051a162427e4e2597ae002470e86dd1c4a202435883911d2a288c2c884e916c538961f8874d054e3a7c74e8ea91c4a14de74f8ea90d62288c29b8a1a9d5306ac1768b8c9d3b13ac17786d09a2b13ac68a4d2985ea1b425d5ce9d05762562153c74d199900265eb82a713d229c45158a5b147a280425a86dd1d062a1c6ed8e1b19c21e344448a170fb21dac24c83dd07be00245d589ce80130a9c52d86dd14e228f45438a011d0627a46ed8ce111121dac02780b1145612d470d878d142e38745eb83f105b2007c59f8acf06f611240044bab92a2245446d8d29175625d41578cea854f39ac36e8ea918ba1b8475889dd13b227ac29a82a715c23802758cea90dba1ac4757ce8318ba287c50d89ef145a28141a1878c9d5b069c55f4eab85ea1b2a754c3f117ae1b7470e86b11d5213b43424ea99d06287c4eb86791d0e0b642244ea7943e286c4f78a2d1342258c1a183bf18b22d92752c2ef19d53a8e48585769d430bd467546799c7a26f44f789630576287c50d89ef137a258c33c8b7315a9313e3a884eb189d3a7e16c86ca95ab0aec56a4e9d85620ad44af4e6593de38f474e89bc8f3f301c51043738f3e275a146c09305160a346fe8e64854f3a0c1534093812604bc056435185ea1b3a11ec17111f61fc441c88890efa0e141b9857706a23004186830f047a11cc3c5479f945628b471e898312c627bc71d8b730f3d3a7615d86789d0f28ac51689831436258c74389ee9d371ad44e24e998bbe262a1f8c6d707e1034e0698d849d1f281435c899e9d0313b460e4bdd945a287c38f89ee8d6f1adc5ee4e798d6a297a336c6b50cd930f63a18e8e8c43188461e4e6993ee1ad44f74e6394a229744c489c31cc627d271cc2b916d50fc61f88e159cd629c26e7c33b0a8935ae4d48aaf1ad5360e48d800d015d0fc61f88e1c9a1f0d6413b4cc39036124a660ca7f0ca62a1a652ce3914d12cce392864d14f50fc636e83f08673289419c8a0493c71ac42c8cd0f13ad0ce650f833914350fc66f38bd70c0e3a042e686e11b9e164454383f11cba37046a1880887e316445438e8114fe194c6f38bd70c0e26543028a171456373c08b85cd05b23304725897506f606b401f84d11b0a034c43083f114b611e473445919b9e1b846f38bd70c0e181474085cd0b221d6e1c88725194a350c4978809079e2ccc3ad86230af22ab45af888b10ba300473c475b8eb6278a652cdc10e4a2ccc6528e150c461c9435889bd0e1a2ff2652c6b114492cce53a89911396360c59945919bce373c5eb86070c0a3a0416c8cc11c960dec0d68d8501a60fc4661839087e3330416c8d4309be0fc465285910515330e6f38bd70c0a3a642e68e811bce2f5c30286070dc20b646e787251d1a33041bd8d8501a600dc1498495022e1ac450f898319861c3401f84d71cd30c6c1e783b286370c6c2da4dcf8dc2379c5eb86070c0a3a042e68dcf14fe28ac51e8a17150e29e46ff8dd3096e0f6c4268795093a02c473489cf10b62fec41189749cd30b6474b8d850e1639fc1bd4dcf8dc2379c5eb86051d0217346e783911d1a1c3c74a4dcf87223a6442f8e8d0e1e1ac473489d7144a286c19d83431d2e0f6c68389ef016206d46a084b31a3128461bd8d8490bf0e446e78a1110be3a663588a0490bf188c39286b1143e217c50d4e97959e2cfc0da833b04022a7a6e7cc5d1472375c6e74e958d6238c46094e9396be115450d4e4b85b2392a748c3bd14313a3e2748b4c9d1b1ac45134e8b943e1c9c5134e33801a38ca687ca27130626f468789ee9d13213c15f8d57817a355a743c5351bdd3a165b4829c9a5b2fec05e82bf1a5a20a273fc4eb1839131625b84c512c539f60c980388f1b0f6c3c641d199f20742153c2a70cba21e2725ccc1168538c671889d6926724cc4da4de19bc229a2642ca250cba28b242dc9e9142e26545008e4b139d14de4f78a05137a392c4c1453386222c6c42d86ec8083132423c8a6f0c9a253448888d7147611541ed884d16be2e9c3b9883d10ba14dc299840d0d1e11d410f804104be32142bb4e7993c227944f1864d13ca25f458d89d289f313e44f74e6d94da29ae4fe89cb17c6264252aca6b13f627245f1898e92df29540b8896e9ccb08bc098805e97cb04ac19e8d788eb72f943ad4e5f88ca0ecc0364e5982a2) (ReplayFast.packedGroup 6 0x1a1c1c38385062e0c641a583488ec71d8c34447f38d161fcc1c345118a2205b60b6857086a313b4307835088d3003400884688b2313a430286d08b0312dc509454b85d21d446818cf9054a160446a8e548a6f13ac6c5437586ea3092203c2b916b50dd67158d810dae385420380090a9614ac29b8809194222243b58b5f06ea0b641c6859110b62e6c757485b8d62285a2c8ca1b144e2efc50243758a6e002429584070a96202465088890fb216441ba8eae8f3f181c686437590123284444876b0fb22e6c3588e671402285c30283748b2328ac6f5859109d6157e3038af88a6f00242a4874d0bfe3a7c2af85371d52216a2afc74d09d2120436880030859101e004854b07210e362748892868b182422441df83563a540ef40c58daa29da027c04f018a1b5c54141df8412081412281de818b36ec027c04f0689030e6e78700809f389471586d71d561b5c36e8e871b82002429580c3018a296c5438a7f19821bf4444876b16be013c0588b3f159e0cec0da87790b6e299c2ec8dd3071a2652062c6b10dae1e7c42f8c3681871b5c36e8e871b8200242958407147a28ac52d88db12a22a1c53f8cc1139e38b425a86fd097a07444448a170ed62d7c0278b2709320314061897507ba2aac2af85b70bb22652203cdb10dba3a1c36b8bd70d621b5c6e08a1f145a289c4de8c37080e18144448e9314093aae75589d69d0f1b5c7434eaf8d6228f2743cdad17ad38ae36b8e1c9ba73a7c42fc5cd0c0a1b8442f8dd2868b0d14712ca230dae1ac45384345868a30964eb86d71d55301e36b875897db22243b58cb48d6725fc59989b8868b0d143594bdb85da30925ecc96b138a23be5938b4b15a90d1600486dd0dae23bc5f68e831c3a2f6459f80b10d6228f452d8a871c360d140274bd99d0614ac5ec8bdb0abe1ac45438a01139e265447b8b6917c52f6e5cc8e830d6228f452d8a87097a285a5eccdb30d6228f45438a01139e2ebc4ba485b90b628f2359c6b313421b7436b89ef145a00242958bdd19c222245158bd90eb2289c3cf8e93140a181474f8e2b0cf12f660048c0714421b842ff8a2b17ba287c76182d90d9e3abc6758e871c4a06ac2118bd917b53b0e51589ef145a14ac5ee8ce111121f6433c89bd17c6260c2af8eae9d830bc475ec60f0da12efe3298bbe8d471a8c222869c9d571ac44f44dd9801a00446ec455f89da0114307845f0abe05740a982dc90570034008800f105537be17a8b8e9bb3003c4354cbf8c9a2892359c6b90d661b5c5154c7b8e8218347554c538c1613b45e8491f921615d2395c9ef0e56287a11ec36f047921d637c8dd88f1b247c3c640d38026034a26dc4db10e9255630089548a1b1c6c2864b9f8e3a314a599c5d9187d2cae33d8b328a671ca429948798df22caa3c6c6f910f112f625e878c8e231c446f74b0d85722c321efc4c9173d07461ef8cbe83470b4c0e8407d80fa068a43ac5eb10e924a638d8c7a8a1b12d428648bf899a22fa03bc71100ed1d4e2808928865b1d4c19647c785f61f1a5cdc4b717352cce2d88b32969312f45a44b7f83ae2dfa5ccc2fb17312eae1b78baa9d1b0b4c3df4df788c637da32bcaa10ebe2a4432b875c9cd718d42d446578cae070c2db46618cc2071c2db4e4b8a6a3052004c6d700110efe50589ed133e0efc4b04e2b85de3a4c6758a049c1329cc20f85d9132d375e35c895898571bd46158006989336cc51c89711bae31226f5ca1b13de258c56a89bc983703dc6c249278d6a277a47fc6b514a1212635a896a908b1ad451941018e4a37ac5cc8c011112223c3ec8775020220c435c8844906327bc4d089271c75120e35a8a68825f1a9461d8482806f306c50d400987e2002401b892f09be1b7459783cf0d921b3c255870b0e9a0abc0588e1d05b20bb437083a50e4a04bc60088890fb23134733412f93c2274c4f289b712fa0d1c0e085d9109100de01b812f07370ba470e4373943e1c44516412f873604bc01b839b0e16387416c8bd707e21cec370837313d228045438e2b16d23b021b9c03707361cec70e82ed05de0b641b9439b80120fc436484e3006e387417682d90dc21b74741839b14e21d6e50b88ff0bbe26521cdce1d006e0b6436e82ed05de0dce1578e6b04db20c43588372825f1b743ac403780122f5c1f886cf16f61b2c27380430e16387474a86dd1c121d3c37083910eb629c453f8a1714f2175c136839b1d2e392c06984a5006e06b409783b284db09b447f475b9cd61b843ad88318d62287a3adc6dd00122f5c1f886cb1c121d3c70e8e950d9e139c5bd804309661d6c1cd8d851d6e034c25280371d1a1ac4418412f87860c9c02f828b025e04ec27e483192c6281451289830e1a2f9c42e880b1062324a1cdc1ab1baa0e6c104475b8d961d3c36784e716f6010c136875b1d6f3adc2ef85d713213ade50985d9130109b674a81ab0412081413681de9c9f28145138a25137a11e42eb8e4e9c131b7470e800917ae0fc4365870b0d9e139c5bd84b30dc23af44f48a7114b628045438975142e38240b88bb511121f6476084491c963adc4ca4ec194e23aa475fc9cf17c6265275ec3f117ae00245bd8e1d0dba1b2c370870b0d9e139c0218ebb8d62389275cc9c317c6262275bc19b0bbe0b2c01f80529c4b275c5118a1f13de258c5168a25190a0c441a18bb502e2))) (q (q (ReplayFast.packedGroup 6 0x170a232c5c508ca171a48fc6dd00111e1e35a8e32872b0bbc56143758e9a1834694404f85ea02ba004c04f06ea151c372800886eb013c1ca86e506ea38ac3a882e90b2236022e8c5d91635045e4048a71150e29fc5008995139e29e408b8b61166515664dc871d139515564f889b9116e257a2a6c1c10a97194c5ba4395809e0e5437283751d0e38aa2a4c81110e220ac0f189231af2290405e84bb01460ad401f81c10fa914de2e885371419095e10582568a6f3a6452f44a39b1e38ca1cec01718e10e6e008800d001e21c441581e3148233bc4164395809e1b9400483750a921534715854b1b02013c1ba8e2b0012153429586d7072a010c43286e11bf21ac47594395989e0bcc0bf84eb1b16181c024439385e605fc29b413382660e9a1c0c4eb1a621844364429594721c744f841cd94261c744f641178e4a0a52080c2f51889013e36e8d810202013c08b86d70725045e36b811717ad068e70789de822f040408b86d71b5a387208bcd810dca1b8402780090a56040436b8dc10722045c1c082f1188a139c021886503461c945118a1f1456393c4eb41a39c321ae43c3411782021b5c02786e5001215642aa82df039a034c70e81a3077e128c25386cf022e0eca0e6c2df188a30c430384e70946010c0e68e5500c60e521c9c39b16f50e066e08eb7072239c4444888b111a2d7c5e1883d0d420e4c6ca838107391d6e4648905127e1e2a136c2f10e9e3042080c6e5001214ac080804f1c561b5c4d9891f17ae17fc370844104da294c4fc8a73131a25b44f0871114e109b6741875b055e09b454389e316d218b23adc0470bfe3a0c5bd8ebb0eb528464ee8eb913e9278e4f48ebf1401247e4d981011c561b5c027860d15f2247c17684e30086077c5eb49b3820238ac36b804f0dca00242ac855513662f5c16c85ff1d2a1b3c2518d849367183457c84a31609247e3068ece91e71a9434d824904e922fe6c987009063035448d47038db22f5a242c7411b110e961d28a05099a25821d2c4c909ae258a161cdb1143d08de0da8b7482031b94161823702020e94731848513d632ac5398a03150227444cb89771c262f8a242c23705860e9408086e5001214ac6fd87031112223c3ec877511c620c445f43a5846e0b0c3728dfb074a08dc161804f0dca00242958dfb0e0622243ec88e3090a138c30288f28d0f13340b885750d0e0e12214c42b0852110c24344858dca08dc0808dfb001214ac1618703111e1dd424288be91e7301c36448bf94a627e4723898d179225b2242c6e5058608dc6fd8eb70dae1b844f18e5c820312140808df3145a3a942414101890a013c273823705861b94004852b1bf61c0c44487d9020208d417786cf117e238e73689e4917f1c0c447877511121f6445f88318ca620c447186b510ed238e7188a210d861de245fc9f91c8e26344e389e10572099c62683850162058c256841b020521de4fb89c517c6262a418c9d312fa277c2e989b6820337ec37282c3090a08dc7528e730dc20402242c23705861b946fd8485074b1b5c1d24485809e139c2428c070ecd121616186e5046e37ec004852b0e0622243ec812d111a20f4739848510622d7436b850f136520c65118e31106108de16186e5001214ac6fd804f1422138c3078b631da239cc6f987031112223c3d287d916be1dd4242823717aa21dc15786ce846f1b94161804f1422138c5b18ed11be600242ac85550a562dec157823690ef23cc4718877079e12b405888bf11ef0a646268e44846f12146fd8703111e1dd4446883d111239cc11b88f39c6227bc4b189a11882275a11bc237099a375a11bc7d90f4a000435c88ed133626744ac8923133223dc6b78171046e0d4c186891e8e0723cc38148f793361df44ac470391ee38dc3814ed18c1e3b3e17a8ce294230b0c36b8a1100862f5c4328e1c94231d646f78bd691ff27bc4b182bb1379219630382ed03bd13e647f8a1e8587013c36b87590586138c76742c389f21b5c37280090a56013c43284e709461b845eb82c305b22842432c6d71da113e636b87591da62f5a1a5c34b12150efe76b8ace85873adc6fd83bf14e628b45018a5d1502265c4bb8a19136a2cac01f8171099a028c6b188650f320b0c07943bf89f20efc242c485143d0efe6fd8e73077e288c51289630e1a28140b884d717250efe3928eb71bf639c4445888f17861dd476c83bf0d72358c4bc4ed993aa358c4be4b05960a3b5e0328b3e9953018c6544ecb85c6338a75bceb714da26342f48a0e87030e041c9850f1d953b561a38b749da70b845c74ed18eb23b3e5a68e1c99db33b4258420184022c02766c2b105312e4e2ba8b93182922fe4cc89b9138622fc4ad4ecb96ba38145074b7596ea1bfa764c6b11bb13b1e17984ee9d8b248c761c6b91bb137760d58ddc9d5f1cec5ef4e6394a6398c52b4ded94be298c534898b0bb237b2749ce830df90d861b080cf167d032605380c9012d3896176860f1951385631e8c088673288c51383391455374e02c81ad158136ee1ed849e9b631ac452d4cef8cba177c5d44cdb8d62280261bc6071d51309e3028c26984b0bbc613477b8bae1dea5dfcc5d003e36ca533ccef0aed013e35e86e5009d235623c88d4928314d44a048d595921a3a42fca19003e27421eec3dd0b69216e2ff8cda86931ccc16281710aea) (ReplayFast.packedGroup 6 0x2a402d873b0e8230dc2fa8dd315be2c7c145832102622a2c04b80651d4a021c06d82511cb501961fc8df700e613f413a86e70c662faa000c5f500721a0408e80d113660034032886907de091412580ff0c3e18ec31f863301522b2c351870b0e76000436284a5051604c404b40018bea2b2c05483ef10d22dfc0da844115be33ec15781570162035c25381890dce020427f8e670722336c1a3829d0fae1f743ec887d0f521fc403d8eab060e245450b897514b60e94000823c860f0c44376418986460c1a0abc0970956046c2ae40ff8d3e1a743a68c6e81a317d43408c371ba62b7c03780d104ea03fc0af8161172e31bc66f411d8bea00e456f85c50b8e192c333866b19920344567815f02c218fc2d3811d076a055a0b0c11311c9057e2a98b58823b17d42d383ef0d02110461b8dd315be31bc4798741023a33b467d411d81a21b1425083c700b606240b0811d0519055e068844106760d9c0af81570db21b9425580970966137c7418891058602641c881bb8dfe2224446881b107a124c4f78a1d12c605c40dd40ff81a217040ec80ff0c81032e2fa85a70cd619a46868dd307620f041e180110b8e012402f81d90e720b6409a80cb1b96207c06a80ff82be2cfa065c0cb01fd3a165188e8513860b6446f82c282f3032c0bc80ff815603fa6e5c3c109dd047e067811f167e025c6e580a9088e017a742cd1d0cce29742fa8ecd13122b7c4fa85c7036a19ac3258293068e0ae40ec81a71d2a3244177863b12d23a0c05e8e850dfd3b365ef86931a193b1e364874d0e72270c36782ef12d228c45e88a5d05d227d41a382af0e16192c37f88890fb22a92676cc910d02069c14280390f6226cc00683ef0cd6091467647b181a21ec42554ebf8b8a1a7c12281d8843f1fec4008789009a116c10f458383ce0d1c2c18888998f270c29789c0994b300471b86fe928f1dbc70b8946898302f426088aa872f1dc41cb8c6a8ecb06b402f412f8e82092409786f70d9608a40fd839904e915a62d386c10ded141e0e785fc87c30f541ec8aa882db141c0b640c188f211442b4876b0a0e140c55e818f04360ebc27a8aa10f02242c401876507c2331c0604bb1976228a2466ca21148614045284891919a293452d85011455106e1d28a0b09a225a2137c41b0091081e2fd86ca840b2c6c4418c0083a72f54652408189fa224408d808103a600e20d9c207040a09bc0d94ebb87d20f042134c0980be2ce46044e1f945628f452685010b39377e50d84bf143935460d5872083e707cc2e3433f84b60cfc67b4c1d8be2169a57fc4eb05de2a0458f8e09183a1d0c1c842499876169c039824915fe1a6a61dc5a718761a9457fc41d18dd2ae615c81c115722d9a267c563147e244c1ef410583c201242678a19145a1b5c3998e1f0bd211e408288391076202c5e184051ac60f3c3258b3114e61b54595410588f21ccc2b18b5d0aee244c0b1817112ee0bbc3b884e713a204140818b1f057202640588a73092607046a844cf943228b425984cf09a21324542897714ba0bbc57f4daf9406158c24a86e5145a293c489850117421b6474147fd86ee171c1e78bfa858f0b1c4448ddf0e4a2a5c6d742c7858e2d7c3558b331305051e0a38145053110f621e87fc868b0bac1a24e91945a3a445344eb993de1ca45134e99835a16a2744c5f31a1920b6008800d001e20b2743c4b317ea3172739c6b11c891fbe51589d7137a289c4c183110c921fbc3764d8b8022362a738c5fb1629336e66d89ee8f0f39543c348a79436275c4de8037114e37aa736c795093934762f685c2988327e45078d631319134e1da84928997134c4b184cb12d128465088a52951f270c54782989857287c4f789a11882258a614c1ab18563752132c2650c4e1a2a3c7c90b0d1d0306060878e8ca319446144033839e3472017c033005e127447e42638c4e098c3454c358be630d45dc4e6382e22582727cac9070903b60768962853f393c14f4a8f93ba270c19e89f491ab0af4547447588ea235272ac5ef1365393e3558dd89c8b275c715c679145538664ab88ef12f52f964c1873516290b6e6b7847905b61dec1ec8be50ae9095e345861b04b2095a709c70d144d34ae50d8a27140a34ac5114c3f94a6287c5058b9b146103b60b882bb01d910fe4b6895b187e255a21ec43f087a15ba707c69f0487090c0ca4df98c3e3432676cc6f0d3d1ede3db8a9088030f3c2008cec9bc7012407f4be582d22b2203acbe500e9375e6ca88109b6327e44af89f113da25fc6ca89b89b1f38cc04a8d8e9b2b0f6c24f81c11d11362e1fc89b2980b2afc63881af00ba0f1a44bc1cf05c2225c6024d898e861b226c0ce671bd61ac45008a3d15aa25d264acc95114522de4ec89d7136e22dc4ae45558aaa27ba314c61f0b4e18a2698c297139533be177889e88330bb420c4185826a06123c3c7871bb132ce50f84c7144d30464f689811bc625822c1c7d91d9915f676386ca88cf12644df446388c6119c2e14245849209142e2424f8afa160c364424b8496093c2e24ac39586289a462c8c51435301e2c386c897ab327c5344bab85e6227a032c9b300ca2aec2e24039807200ec2e34b6397563b5233bc5c70b86094c33b4b058d6222d2561c64f144925066598a5c8edb14d43b644198d9e1064103476d8eda25024d9c5c710d2)) (q (ReplayFast.packedGroup 6 0x27bc4de8963145a275c5e38a1c81b7044c32184450246036c679864b0d6a27bc45c893111f22f744de8983145a275c50e8a251bb22a5c281814111162dd40cf84311acd061e36e817b8da622420a7c081000213e208ac0dd010635a425980010dae17d4220808115be39a427c811502e205ec5ee89bd145a053c50e417b82f21c7c241417982f21ad4521417982e21ad44e2814f14d1055e4ba8a01139e28ac5438a4d02e213340a7c52f1746368208ec50f1cca258a06ec0010e06020400085f515be03746778db301061b5c4898115023a28c44fa89c311de277208ec115122636cc08e8131023639a2098ca330d6a286a08ec9d913ae26dc4f589d313b61c7c2808ba0823723bc4de817111de27444e0871f0f8e04662808ba2822b21244b140dd8002037417788df17ad0376040800109de35a45eb4081800217d456f874d1d3a2b2c74f8b150d921b2c25984e9055e020400b8d3b079e037404186d90dae044c45380e9108a045450c89d106d225da08acd3b079e14f4610876b11121c1432585c5036a076408a846b01b5045641288290eee1f7c14b89c512f626ec4ad85e5077a102206ec74d0bea199c2e281d904a2036c1278708810700045eb40818bea1d3436484e9162a2b2c56f80dd0102020c2fa874d1d3e2c5456f8acb0d9213a469d80dd87f2117403980dc810317d43a68b151d3e020469d40cb862228aa040c5f50e9a1b2c58a8e9d00022b7c00985c30b8e19a443481b50102032c5eb411399562e6471b40ff8dfe1c1429e811a81db234451740e994861ad450e40cb81920a3c198800708fe23ca064c283012702b409d86f68103199c32585f50e9a1b2c15786c909663a7c5658e9d00022b7c34a8bd70db2190c28f817b0b2a14ac0408a0313a228fc4bb88ef13d5020604089ef137a286c5d789628103249c5cc870511121f640328e9a800317d40008017034e32440658d1d0d261b2404084e9157d02060658d1d0cce17d40008e9505b2005c0d38c910d2603fc36484b30c76192c31e8ac105de0abc7038c3715be3a1474180810192026404980e901da14ac27e891681db3a4c44487a50ed6155435889bd01da286a074ce83139e07246ed80e91bd10326147836d06123914652888f0eea1ac406440ff96f22afa065c3cf01fe1d3406540ff8bea00040d385ab002e1b242098abe81bb19a467940cb8002069c648863d0c7617d474a82ef05b22b0444a801715be1c2c39d8693127a065c32a85ab076a2afc2a18081058636cc06586e506da045444889130132062419d87011112223440d87a50ed620f424984670aaa03b408f40cb9c8a3aac6c087d911121ac46ed862c810336cc5438a5d13a228fc4bb8daf1ce500062fa8001002a03fc3a680810e720b6444b80cb166224f46b983f507620fcc0eb84ef0092169c6c581790c7d032e07f874d00021a4c0654081800203741fa800101ba0ec45dc80ff0bea169c349893d03b201bc0da863f0b561d0439d83cf02621d342cd8adf04f616c40408cfb055e0bbc1408285030e047437281191ce6273c0898a3c823b31742908391027e041c08e40dd8bea347476680d0810303fc3a685f5000204c4277801515be2ee42d3863f0d2602ac49e81d900de0374040413187820fa45dc80d0823f25945188b7113e103fe00085f5162a3a7c06886cb076216ac2d3863f0c760a0442d83f307d20f3c36484b3103a07ac6e984ef01fe1714333866b0d2a362c0a78391023e04c20a7c51b029d04c652686b11439047e32584f30dce04545f9833b1cde14f457240ff800217d458a8e9f01a20fa40f586c9103a13bc36583b10b56169c31f863b05020a141e782af0966166c56f827b0b6206d40ec85c104a2036c12785870b1a1c2409f810701fe1b941c8811d9cde04744e0898713e628244b383471a59047629e8499104220a43b587cb0fbe222427b811d023e26f428489ce823f0d1c0f3829d0e26323a08eca010a1227ba07fc0ff023328645ca89d1147e25dc6558d2c81ff03fc08d811913721c4c4e7411b947a1c4c4f8411982261c4c4af89ed13a625fc5cc8d2c8227285c4ba89951c3634b207fce6f1cce03fc3f18889194a18b437d8113052e300c3ee8795093a02f44af831112e9044e4ae89d513b234b44be40ff8fb21dac032895d13aa2fec4ec406597320a5a000c5f5186e00040328e9f0d92034408984e90826311c07f411388ba0fe406d81d908c903fe2fa8039186e019474f80d10d960abc36481eb0002374c56f84ef1c2a017c20983ed082e16ac14080db001a076467987910c960584058815b182e0e44733878d11121f646268eaa81b7091440640d19a723472064c975132a280469089e881030bbc67781851bc501963a6873b0e8200042fa8039186e374c56f806500e201bc040811302c20324058815b019e07642e285c70c96199434983f9042a169c0c484131c8a3b1c67d82af1cce0e443c688890fb21dac6268cb513b10206032806f00e21cec3a080010bea00e461b8dd30c7e017c2d383c507f232242e381d906c2047c3734065800217d401c8c371ba62b7c03d808100ca18fc02f85a7078a38345f5807304e902062e284650cd6003203dcd1d0cd23952032c5f5007202a439d8741000230dc2e0806505b20bbc0ec80db0496025c08c811b0dce18cc30e40658b82) (q (ReplayFast.packedGroup 6 0x40c0424035801e0044006803b10d600d41108361036500d601a86c7050621c40078011001a006c42b886b09d220ac275881100f6006448d8063055635e424681e307b62fec4128aad044e20b436a8b04806b003c008800d0036215c43584e909d61d4448d806300720dc401a40398022003c0068221007206ce1418871001e0044006801b10ae13a4415807b0032040c0f18085923e0c8c3d9403585060044007800d004a018c58e83bb0a9230c417881b28037006c1f1882b0ac601ec0078011001a00ec0128085085200d4435812b0e7e2c7428c408587c620ac008800f001a1814691403580361b743d9800f002200341f1882b10d614042768811050621c429681031236018c5d0808480370f8c415800f001a004403d8019044200d40f186530506158c110800d001e004403d83e3105600d40f188710a6a040c01d802500361bf42e6888908521dac276840d10222c9c6bc40358bf200e200dc28310e2088429a86fd11122d7c141887107ba14d4007800d0022040c01a801b0dfa0744444876b093616dc559840d10cd0f8e1418871001e0034008807b003212340f185d707c60884329876087c7003c006801100f6006424681e3050621c436e87b316922094556822707971b6c41641e78022003c006803b03cd0eee007800d002200ec1b04283801e0034008803b10d60a0c1b0ce551a910a0e21a800f001a0044435828307761faa141c28309be215c0078011001a21ac48f87b30a0210346bc81e307c6139c40884e3105601ec00c8103057e0d840958ec9079510d621a83e3081a35e414184df10ae139c40884e31056003c008800d10d601ec00c8103091a078c48f87b30a02137452082bf06c2135409544dd801e0044006886b086a01ec0128ca909ab00ac58244358506003c006801110d61b1c362848d086a1fac58a8518891b0034007801100761e1a21ac43502560abc1f1828309be215c273881109c620ac0078011001a21ac03d80190206078c48f8d9b06c110d6006800f00220ba441343cb879621821f1c00f0022003403d80190506137c42b872710c221ac399812b079709cc28c43bb8c0e35221b8c2df05570d74155428380220a0a042c3bb10cd01ee26a840d1af221c40078011001a00ec012848d10560f8c21a812b10ae040c435807b09da204469282210dba1ecc280852d06e22e8203dc00f00220034435803b004a123441583e310ae182c21a812b081a35e408183cb085601ec235891f17a21ecc11085010e3e02146d044d5891a20ac305800f0022003401d802507c6246c0318ac709c6247c2578bd10ab9129e2968ba0891b0044007800d10d635240078011001a21ac1ff84351d86248c2ff8ea9160a17fc3a0863b0b4e0f1c221805d11e510d6008800f001a3b0c4918273116a10d42ff8d7a886b3b0c56f8922881b246c0318acf1d890f8e274840c87772b3c28c41e79caa3442081c29f0966003c008800d0076009448d806310d60eec43884b5096e12ec42b882b1022103400c83e30206360c0b1817f077e3894677812b1af2247c1ca8a4104ce1ecc11082b90a7a1c741a381e718b20e121f1c00f001a004414f886b077621c425d83e2881b182c68943e390220bbc28c43bb802212cc141c00d001e24020cfca01139e27a43168b1115a5065e7418a5b1122055a0c3ce83030d053e26e8b76823b1aac546863b0ea9036e2148461085500762d88e49032e202c3d28495033e3a0c2f78e1d01b611043ac8ca31ce214a41d2801d1cc211e4515828312ea26542468cd8803b0e9428788b911f227bc513811d11fe258c3fa81711c26260c41e801d0bd2053a10ac5011702328c1d28e710cf61f442d884950d6a2834534896b131611e438d852f007e31fc41c883510161eec649840d07760edc22b83e310061f8421a418585d2341c58781d5042904560e480db05b204520a8c2ef0ee231ac0a88184894317ec44b44679662253c2e341a58aa20fd40e785f308ca00cc4838039175a0694418445d888e381c291444588ce117422284bb1306288c6468a26888b25b4222895688cf261451a8c8d147111765d78e1912da11166468970885b274451f8a2d12ee280c4f58181897623ba09bc42d00e2117c2c78597026e060221dcb7b0006326220bca1909ae2a04539899705960d842808a2c88130b8462243f98ea213a476043f391aa135435f43ed8b6a16dc1ec83d500622a44088843b15410da64e883690a5e0ef6630888c86db26ec4ad89c309ae25ec46e83610a0226f21b4c9c713a21c6c3298da286c3099c2eb8479007e05c42bb883910760d7c4058bc3168210342d9877a864714f45d942c3950e14bc526429d92de27ea0c3c18712e90a364fa89c312d22b544ee41879402061c4e7428392ea265452d8a0115ee285a125c9f51312092c4b4425192ce27cc4c3824b85962fda06dc0db05b2072211ec28d09f9085645180911929036e06d82ed0393237c041419f98a2273a0c3ca871bb6061a0cbca870a1e28b20c3cdc903cd053e01f81710f4a1f6440580f1176e10346498c7d016a0eac56c40dd876234ea06dc4ff010200042fa8adf029e061c06e808308821b5c46f8d690e821b6436a88cd055e12cc271868101b61bdc184833111e611ac0a08501149e259c4f989db130e28243be85e51a6906264058c928283) (ReplayFast.packedGroup 6 0x11a668585c31cbe19da22fc32b05ca0a240368d50886b0244467406d8bf601ae3a28b1c80d301a4036806b001910364878b7300c90fe62758acc87c719ac334800c879706844b584bb14650efe4f089f9138e2b544b643bb8e7e2bba1cdc2d905d206820b9c8e1111a20f429e88870f961da442987c90c9e0d3418284f502e6189c30d43938da61b5c36c86d5126a276451b8a2f14761d9c38587410e8628e44898a310c9e358450d8887111a14043e58853107a13945ae8abd140e3a9451943718a7a22cc382871d0c96197453e890314dd0da616b8c6a86c31c8c3698e7a846f32dc1f785f70c9608dc2e342c590da1eec6cc41d98c7615920d2c19303b1006e6338aaf003500ce01981a5039e154455d815b05510ace173832b07450aae3038d6a84df26ec4de891f13820aac4e18751138e274432985d7058a0acc38789cf04de0a8c4df42c589a212dc65e895a856726f448f89c10556270c4e889c7064626fc1378e668557274423c871b0a0213241b442a38a7a39d2141c743050617fc31d8dd30b521b2c5ab82810ded0a0e36b89c10e8627444e389cb04e6194c64e82e91a8626ec36689bf0bae12cc29e8ba884e727444e389cb0ca61d0c36c89b9022609cc4448b5f05061b544e489bd0d72266474e829f008626ec432822704de2374153429f8e863332141c6d913a2271c4e5865304e622245af85cd0c0a26ec22a89bf137a09be1ff86d309be09ba139c559194909be4e887430d9a0abc36485cd1376271c13789c50bfe181c4e5897b0ca61b644db86b913320ba45c089b90ab2256c600820511120d7c5af85bf19ea09cc36a89c884e722a4492861510fe0c3c186862519c909be2cd8e9a844314f46e641f98bd22cec3bb8b411866102a0f4c2e90ea21b420f3c73d0d9101462d485a703ea111c02841e389be36220ddc7430d2e301a0d9ccbf144d068651989f717b2277a0c0ce09150104ae3108bc912d5040e50e8a27137a00dc32981d0810b25b45398a451446294c39284cd0a0206ea03dc45f0851018e17482d9055e1b642aa88290fbe257c4dc89f1017a274c62686d3085901564ea8a0712c228140c089ba809f168440a404b8426329c649403b82e2135c2bb40398882139c0a88223019a07e413784ae806b308c5104025807e11f200dc2c118a9006632685d0802317cc2e3400d801a0a7a007cb570ded00360818011001e003403d8019050621c400d848d03c600d4110871b0e3a194c42b812b004a0fe441585d708aa21343ca8d9f123e012a012c00f0022003403d8019003600d4110870f10c21c6c42b871d02561b54246870b050621c40818a41004a219c576891f09d236441cd4025801e0034008807b003212340f185d9003600d4110870f10c21c6c42b871d02561b54416827312460a0c43880250526319c0e082b30726213c6ab8810806b003c0068011034200e424681e300361c2c007800d002201ec00c8b15006a17645204039801e004400685cd034200d600d800f001a004403d8019006a04ac3948054806b246c1df8d79050621c424681e300361c2c007800d002201ec00c8103012a09cc45a872710ae3554274881110d620ac05e806307b6290424e81c10fd2209433f8cd48037003c006801100f6006448d801b10ae00d4095804f04423b0c49183bf1af20d1c01d88610e8600e43fc80851ce2290431086d510590216008800f001a00e43fc801b10ae00ec430874312363b0c49183bf1af2013c1108035025601ec00c81e30366194c2e980750fd500e600d8857001e0044006803b10c21d0c0278221006a04ac48d8ec312460efc6bc8347050621c436b87b3116622243ec8675102213ac1778c2715d200e4415403b809e088401a812b12363b0c49183bf1af20d1c007800d002201ec00c803b0dd2079c52082b908d207a4233808483d311a448d8ec312460efc6bc803502561ba40f38a41009e08841a3828310e2003c006801100f600642e685ef0c0a078c6b2882a83cf3b0c491803500f60044007800d004a0bb46548607054502162a681e2809f0044007800d10d61ae400d8857009e13a441584eb1022003c008800d10d60a0c438873d0076246c49183bf1af2018c5208d9506c2078a031c91b077e003c0068011004a39c44328d48809f006c42b873d006a0044007800d00c61fac027892300eb0bb4366404f8022003c0068025123609ec03a804f102101d6008800f001a04ac141887100f6006416286cd0d920b842e6860f0bf61b7c36d8d791056078c03a8ad11059018e007800d0022246c031808510ce2b3c0d0cd5312450216007800d002201ec00c848d03c60a0c43880350256099c00d88570e7a0ae404280bd10221d9c49181a117c61f4a0d0c28310e20704007800d002201ec00c85d90e7a1f6c59d8aad03d20684719865b1b7620aa042c48d03c6070401a812b0572003c006801100f600642ec829b0fb62ab454f83ca806b006c42b8035010a025449181e7165a0a0c43881e31b1e18143038d031aaa20ac5208dd71af1021601a801b10ae1d44364828310e2088401a801b10ae1d44007800d002201ec00c803b1a8220fc5dd82af05e20b7c1798a411af2204405e8085105636540f18e5509450746465853d18b502162e68bf503c607046d385b68073078c1418871001e0034008807b0032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a7c58e8a1b12c626f44f7852d11dd14a651689ef13ae0d0c67789631792260c1768029181e37aa290c6e513ad146e4d089ef06862ed44478775173e30ac75089828a332e445da45099ac6220c5da43378bf63b3a11cca050bbe1c2c3a087450e8607dc5138e1313de099c3298bc480c31b5403041898c0a3022030cbd70c6e01841e286050b4d01865eb8e1d0c6e1e7c4c18a2b0312247c50e8a2311f228142ef8337188617fc5138509143e22447098e8b0db628b4329852f0dfa212c2b98889110e222c4468b5f0f962f0c41e85b709ee358c3bd8c7f047204940a180608a132f5c0c48e1d0c6e1e7c19b8c430bfe289c50284891446260c2ef8a2b1c3a247c50e86530e1e143c50d8d4313de133c37f888916be16dc0da86c305b2088c5a144cf9c3a0cec1a385991ccd0cde5eb8189144614242ff8a27066e194c244c6db1459112e3ca8b49143d0cde5eb85090bfe289c2d18e1d034e066c0c48a230c6e1e7c4c18a050bbe28ac48f8a1d0db61b8c51689d70e1e143c50d81951a8627bc1a18add079e0ecc19b41958a42112c244807308c2065430e433794561c3c4eb805d00b6350c26f833713de38d414583110686099c267450f88aa2d846a2450997ae38740c48637145622b422dca230f3e260c50285df123e287436d86e3145a275c22d8437143611044b185090966137c50f83730a5e1c4437e89ef111a36b441e80768a131b3c3648739055e0ba438588fb137a1b0c5ba443787b614f421b8ba688b71b6c51686e30c96194c30e8e0f144d10de25986850989062636a8e1d17ae18dc2f7879f0b4e16a44c183b5078a0f0c0cd81a700d210dc0008a27140a17a42f78a2b0db61b843718a2d143a275c387818913de0c441338343099e2c7c365845b0eb1133e15782ef06fe258c3f8821386be084a22dc4df09d6286c4b188b3156a084a0c4c001144e28142f485ef05d22c7458f828b0ea212cc053870d00ee258c0c48838886f1b545eb8e1d0c6e1e7c4c18001144e17bc2d383c5140a17a41da85a9145610dc45c893111f20c241408b1f0d9612cc38586db0dc21b8c5168a1d13ae37f43a88a1f11221c3403b852f107220dc41a880b10fa1f2c3dd84050dda1da437e870108b633a2121c69d048618721cec4650b8e2f04706839c85c7005c0098e7d0b7a16a201cc2e318d6088c59e8038886b1d0c73f40a38e8a10d452e8c9d1862028c35c89b509070ba41958d410512168c2d081ad16ae15a2051c997092a353c50c86cb163a2bbc62782af136a27444bb803f014602f459080ef0faa1e840da87fc886b1b5c527852d0ac612543a286d5086a2864618899708fa29cc5a483db0bbe209444e8aad198a127c4e8447d8bde15f457444358e8a181458e8df288332abc5b343fd836a2d021c5c499093a14b446842fd932e1b644f5897701b61b5c122ca0304ce05c4266867b0ac637ec52789130ae220dc42087cb0eea13dc44282fd1791056e36c856307f9036e4da867b0ac6091450c815b0bf233bc27183ef008e036c2e14245936a09141c58440848b132423c83ff0cf6158c6fd8a03008625dc27e883910760d7c4058bc3090626d4501867b0bde012c4cb8e8905da06ac3238209048a09e2025c2670bd22f3c30f804a82f326d433d85631bf6280c738899704ce05e45c08ca3074a25dc50c84fd08f217a441c883b06be202c5e185bf19261a3c0cd8e910c9619520bcc9b50db2158c0bc8a190bf2326c74f83fd835210b20bcc5631b8619ec6fd8a0307fe0ff42778977169a2ba436b817887fb07ac1c5c5ef09050b762f48a0304ce28fc33d85631bf611e43a9883b17861a3c5e783910c2e1b5453d4255899e1404527415b9be6183c17686cb145a1d0c1768c0f02b606a636b891282b70bb460787450db2183c1a8842d1852120a057c4ed008a183c05782dd002a22ec03883fd085100a60e48cef0c1e2c9466881cf1b3a056c0d4836b0052095420c85c884c339e45348a6318be28320fbc7430e6a287c2978a2c839b11f450f40e98bf6183430381cd0daa002e27584b301d2298c5068a5f12d629844e283db044e02f400540e9923e13ac36986b5092a28b40748e22839b17ec48f84eb0ac6181c36082ed09660a4c36982611b3a07dc1c581cd141909862fd84950c0e1b4c48f860d0b9a12cc59f833b0daa098439280e90e0a22243b58b5f0cda389a1c5c49503fa17ec48f860d0c0e173436c82ed1a7a341c56781a9067602c40ad8b5706d6036436a807301221584145838b1a5e11ac1d0843501d314f4074443594e63a444a543a1892a227424d872515c507362fd860d0d82125436c84b31416284c5078a0913762864275853d0ca607f40e68e570ef207440da80b1159d07f6176832b1d1a0a240fe81f7074210d45674503911222343b5883d0936346c2b880b1118e267a27ec73308f200ea27cc60f1631137638286d50e4901de5168a1f143a384c03b41db85b23a540d5806f1b0a1ce406c846300d101be16c8d8500de056c0ed8d0689ab139c363837b0bde034c5a18d8500d2168c231c4a50765060e09a818287170e2c658415d894612e426a84b3095a12a40ae84630e41132e2658e2e88c717c42314231846206c2231c4631365135625c83ef094731944b98a2909a22852246ca6914a214bc521447d9c2615ba0f9c1fd03e5) (ReplayFast.packedGroup 6 0x71e0228e1d01fe05046ba8a1f137a26844f782b1144e247c50e8a2300c2289445c893111f2258c0b88243143613e439a81f71be62dac2c183471726071c05c87f708e211dc0f4424398960a020a0ca271446247c1788745193a0aac6078c27143e36cc5168a1b0e36040a07fc0451c3a181c5118061144a281407f81411436090c0f18a1f074a0ad43a28c30856b27bc5118963123e287450f8e131aea05c412782818da628b2127c52f1725090e5118045140a03fc70e89bd1342258c15a81411436181c48f8a1d00c2289445c893111f21d04565826d0da6357450f8bdd13de28b464284b30a5e05c45b183470b062e4c0e387f7017211b423981e9862e0c643c5414192c6281470e89bd00c2289424a83db098a2fec4128aad044e289c13686d9114d03fe0228e1d137a181c51182f519c6286c1ed860705ea338c50d8061188a2e3c0158c7b096613ac385873513de06cc50f876d145901164de860705da077c0d58c45008a010c07f813581f60a42022c2ed0356181c0ef80450aa503fe303804301fe001c322879e81ff110450d8a05123e28745118061144a28ac07f83751d5e287c1b98a2d16922b8472540ff8882286c502891f143a288c0308a25144e06cc19c8227072a313c5568a2d13de222c1a380fe80c31b5470e8bd7186e050450280610daa387409a832113ae0c9c5eb898303d217bc00082431cce0b6474f8b8d03361b6c51389ef145628b43ac85491a2a258a121c6d51c3a018409a832714562f5c0f480011d72289c4c189ef0642275c15c86490fe21fb43ec87bb17c206d45de864b0cde2ed451641e9923e287451189830282281436a8e1d00c204d419389ef0642275c1848bd7145622e449888f903d21b6c5168243144e17fc5658441143e0e7c4b1424386861c4c2ef8add0ca60f545da8889110e222c5af87c9178633d418185d119ce18bc54e41e9828228144c18a230bbe1b6c50d891f143a288c0a08a050daa38740308135064e27bc19089d717ae28ac51687130686143c25e8c130c96287c31985ff0e9a090c2ac414180c21b5470e8bd7026a0c9c19089d70282260c30289ef061228ac752896303d2287c1278b7b0d96286c6d9828100021cec48f8a2d12261c42140c96313de287c0b88a2b0e5632cc3ac87f50dba20f450e88910b39093e03086d51c3a04d419089d717ae0a042ac85a90c3e00720f4c6d51c3a018409a832713de2f5c19089d70282260c75289630596181451584e903ce1ce43648a2d022626f4385874d144e099c32482fb08190506176879f03562fc41a28c0f071a38aa09ac6d517ae387409a824f028213a42af8983026a1b545eb824f0282181427481e703d21b8c4eb42fb937a1b0c2a541e9826a093c0a084e90daa38745eb860503d227bc51583110e720bec4de88ff145a1c4c364874d144e18ac1338649081b288c20687ed036a1eec5de864b1949093e36a8bd71c3a018417783290eca0a220a0c6e313ae122409a8141144e281436a8e1d17ae37744c185e912c6018422d819b086e093c1e3445b94561c3c5eb8e1d08b617bc2a48eb513dd152638785e90596099c1888343168e16fa22dc5e9123e288c50e86530a1e286c6a189ef0b7e2ad45da44378daa28ac3878e1d17ae37744c182890b5a16ac16c82e90c3e17bc4f78c190409093e00b81350282289c50286d51c3a2f5c6ee89830bd2258c01f8a2b0762093c14482d905d226f44f78b0d0d86288c2f78466849f1b8450e83b50282289c36a8a2b0e1e28144c185e912c600fc5eb8e1d0b4a168c127846716621ce474f864b0966137c3a88a1b13de351416581f91115093e3708a1d140a1b545eb8a2b1c3a288c22d8653049e10dc4978a1a82831b545eb8e1d0c66159404085ff0e9a3a7c36d8acb0dc63aca09ac6d517ae28ac70e8061143e05040d681ab00be260c09a8001123e0ca450e89630dc61b6c6d689d7145a27bc1cfc52f0e2104d62a480610daa38745eb8141035a017c0d58a1f065204d430285ef074a15a209ac6d51c3a01845eb8141035a017c1948549034e06ac50f86e313ae00741458135015215841d28569163e1b2c2778d0b0db6119c59887590ce2325c67c839e8ad3260c5138a050bd2384c36a8a2b1d16247c51186db145a01dc32987628ac31b545eb8e1d034e01a40d5804712c6260c50f806107820fa45bd891f1446076c50e84878d8626f415f89bd12c6286c4628b4b09810fa675d83e9090e1184598454980c21b5470e8bd7028228ac30f86eb0ac21b8c0d6805f034e169c1948e8b144e06ac4c189d70a920f1c03480a905160b6417489bd13de19e43158a2307de119a2a4c963076a289c50f86e10782281470983a50bd2152464945618daa28ac0308e1d17ae05040d6805f0356260c35785cd0c0a17bc48f8e13140a24c4513862f1172048c318804d1002287c1948963074a00fc60685498eee20ec36d807686530bbc1944141943e1b545eb8a2b1c3a15642a486e30c3e1bac2d485ad004e0a2415782d905d20bbc36d81408ab318cc62b45498dc615244eb45538c0e077c62285ab0846010a2a6cac71409152636a8bd71c3a0a2400ec2d905d2007213bc3a7048e09da00eca2b13de0c444de82fb1d16289c50f82ed05de260c3f78cb30cf218ac60587f114461b7400e4543943e17e46518e871936)) (q (ReplayFast.packedGroup 6 0x350c50d853d00ca289c5118061144a28143ff882312c5064e3a88e1d14562f5c1748d430e1e164450d850f140905063a88a230016260c0328a270bb201845128d5512c61b4c70e8bd705d235046a18591096607dc50d8a05109a36541ed87951cce12741ae854481ff28a40328a270016260c5118061144a27bc0a089bd1666213c3ef80ff17c607f20a0ca290016260c0328a2713de099c51185d900c206cc48f8a250282064c6ba82391c3a28ac44882d90c462bec299885d13ae2d7c1b181b5153d08e651486d30281064e0328a270326052e394814a83271cf4511800b1306019451385d900c228940c9801910ba2d7c0fb8b4d043b1b4c70e419380ca289c0308a250c46052e3698a2a8283002c4c18065144e27bc1338a230bb201840d98a25145a1c740a0885d11122bec5da8075145505060328a2713de28b438e800b1306099c51185d900c206cc48f8a1d144a22e447c8b5f153e35dc0da81930282052c25981f7143e14bc58b8c1f111622344478627178620f43ba821d1ac6258c7408a04843b14bc38e8171172605b41a58bc883ef13a426f8d2a8297019451389ef0e3a002c511806103662d344d0814b0fda071e3dd8bb500e9052e51389ef13062e7c03a41418016260c0328a2713de099c516871d144617640308a2516be2a7c0da81930af20f3c0a0814a8327288c005898300ca289c2ec80610366289470e8a2b1a0e2bec19d88590f760e220a5c0650182288c0058983144e176403081b3123e2874512823903ee224c3028b1717f2222c2158bc31b550506511800b1306019451385d900c228945af8d770ed627bc516871d04ce06cc48f8a1d117223e425981c7143e1d642978239162e307c27684e311162234313896314362f0c41e816d01761e3a032c00b123e28745118061144a019438587410e761d3c3a68e1d17ae28b464289ef143e22442ff852f182a222444687d9107a03fc39c82d909663a542b88d8502e202c44b181d10882286a07fc983137a1b0c203408b969a226c11a407d8a7a1c12032c07d0016260c5118061144a1b3436482af0b9a17fc5eb82350da60b6436c82e9145a26f436189d718ce2abc032407d8016247c50e8a2300c228940a084e709be287c03e81030da628b4297808b155a222c60a814b17ba331416f823501a62d0c0c98c948117050426f8a1f123e287403e81030da628b4297800b130603fc50284e712c600fc51185df0966018451288b912622c0457583d907aa06d40a58889111e1e943ba821d13de2f74165817101e203cc058808b159e00c436c89a11066275a10ec103198a2bbc16f823501a63a34195835b08a61bdc0c18699074d052e0308c85145a28943828c1506762f746838cc5046901f60a084df143e139c4b1800b1306288c07f8a050bbe12cc48f8061144a26f415f807d18ce127c51686d31c3a28ac5eb88911b5a27bc395817102961fd473286df13ad052e3d4883d0ae215dc295840080fb002c4c1814109ce258c4de82bf14461b0c07f8a05007e137c50f85df096619ec47c884d109e1dcc13f87df12a607bc0f68aa3053608ec10e814b00fa0cf45ad81fd93ae07a636f8a2c828303fc502800b1306247c50e8a2314360f6c0a089bd1b2a127c4b1884d09d6112a0a0c061144a247c50e84b31436002c4c18a2301fe28142ef83db044228b436981039c3a2f5c2ff8e9e81ff002c48f8a1d144613a427684e30c16287c0228e9f15de38741408a1f13de387437c871f1d4e01d636c89d6808b258c2438982801701145eb8235001618343a08b1480170504022823505da28845eb8a23123e018451380c1006a173c3698a2d001601d425980ff181e13b40818a1a80eb011411a80c100e9002e513871d0e3627bc50f8b8709d2002c26f8a1a828301145eb8281008a08d45eb848501822f6c5a68e9f1446288451385cf00c200d407f871d0e3627bc50f838109be07f207fca0500c2288c0d98a27123e2874512850f1436137c50f8e130a5e2db2060ca231442289c2e78061006a06cc5eb86d913ae247c50e8a25117224c447c870b0e6a1d143a181f7145a27bc6508a1f128e307c1a185191112221c12f82010f96214c55e80c109c9011648f8a1d1446018451288b9126223e430380451da610243858141144e06cc0e38a1f01fe15b43a283bb13ae38745158891145a06ac311852f1baa15ec184887b0dd9071e259870b09d21cf426f8a05145a0c8c50d40ff93de018451181410366289c022840909663b4c38582e1123e28745128a1f01fe1cd40fb8a2d162e2234447883d0eea071c0f4876f036a090c50d81d101622c22121ca1f0c0e247c50e8a2316f63b3c709896302e2093a0f4c9a1117223e42eb83491d1e007c4b141c785c2181c22440ff808a0b8430380fe8283011476982e10c0e1d0407fc4491c3901160a0826d01fe011470e81410e820f945bc863b137a181c48f8a1d13de071c27484810b221a940ff8136838f258c50d8243143d050607f8351008a38744d080ff144e05044f781e9038e35d450f89bd0562018451181b3123e287451288b9126223e44b18db302e213e439a81f71be625142c18347111e02e43fb8775063210bc1c28431159107a6303829e838f011470e80ff028227bc4d089bd123e28746ba81c705ea309c76880af0e6a07dc05885831459) (ReplayFast.packedGroup 6 0x1344de834705722dd40da8ac7140a01de2f48d62809b3b2c4c181e3143e27bc4b18bc9068601d2022c0370046223c3ba88890fb2002c4f78a29008a08d44d0804d0e86362436c84eb13ae37ac5cf8ed313050136022800b13de08d40268a2900c22894327871d0a36275c36c8036809b286c50f8535000a011411a89a10046223441e888b178622243b587d9001627bc38e8a2900c2289432788b9126223e45028c5d0e1a196466e84990aea0f3c0b485c708ea06d42f489830aa235c44de4045943600dc3748023111e1dd4446883d11162f0c443885311121f6400589ef0e3a28a40308a250c9e1be400288b9126223e413d86d9008a275c3a18a1f0a6a14a45028c5d0e1a196466e857502d211d42f085e914421e4c4c180e71d12083c30f861a806f008c4458bc311121f6400589ef0e3a28a40308a250c9e19ec0028e1d14562f5c31185ef006e286c026806512c619d44de82d908920e344c18a050bd22c6a032c2ef09d62c7a026ca1b0df227bc3ac804583d63a7c4b18675137900de514800517ae17bc0308a251456188c70e802311162f0c37c800b0cf600dc26f84e3143e1d645028929162a260a01bce1d145200145eb85ef088201845128a2b0c46008c4458bc311121f6400589ef0e3a193c57c8739130626f447f8b1b16b617a40da854c8047002c4f7871d14520184512864f000a2ed458b86ff13ae0d1c37289bd143a14f42978a1b143e137c36c8e1d17ae17bc39c400b945200140308a25001628b43278023143601142f780370ce6287c3a88b1d15de387436b86d9143a38c403e40379452001402285ef0046286c33d800b145a0dbc0308a25111a20f401b8bab05e6313c62e802b143e28ac29a8077009a148201bc8890ed628a400280450bde008c50d800b145a019470e87450dae2ba45778a1d096626f401b88ca80cb258c443885311121dac5148005008a17bc0118a1b00c228940058a2d0c9e16c445c82e9163a2c7c0158751096628ac50f84ef0c4614d41ff861b09322c9c24d8e67016202dc1ab825d0422275a022c023143628a40308a25001628b43278005117224c447c8bd7144208d401a87450db20ba40368b1d170e275c5e689830b9a12cc5028045143e1b5c2758a1d12c614f401f80650e0a2224443880b0ed6214c1dc83d7093602ec55e80b70422083c55440658676061471840458ce600ce4418928804728a40308a250cf6002c516864f000a008c5eb8235006a1d1436c8d43170201b465189d7143e260c502870d0fa21c6c4948bfd10b226f43dd8c390309008e24a8a2900c228940058a2d0c9e0dbc00285b1126223e42f78b2f143e1c6c0118e1d14560ba4220862316f6258c02183a5140a1c3402286e513ae013429d853900ca217442c880b0f762a5c1a78e6701ce00cc40289830bd231f2032c71b0c9e24a434687cf130501363868a050c46287c38d864f0cf622e44988b17110e222c4468853178620f430d89290d1a0734289820f043609a2022ca2d143e1c6c33d8a1d00ee14bc61788348047002c5168a29000a17bc5978a1f0e36166c0308a250c9e22e449888f90e8a1b5c0158b371946321c5778a1d055e260c502870d12c60e944de852f0bd22c5c444888b111a1f644058bc302de20f41a98c93085e19440b6821f0756008a005ca29000a1cfc04a85ef163a0872002ca29123e288c50e800b01fe050450f8005009a28b403284e309da01141dd8605012b1b4c5eb40658e7e02543648605046901360a08a1f1446002c4c18065144e176448f8a1d00c2289438d852f0ede1b0c16f804d16f6138c11a80c1169901360308a2300ca06cc512800b1306289c0a08a1f0e36176448f8a1d0a5e2c5c4458bc304c61dbc36181b5143601343a280c11c3a2efc56780b103a101360308a250e3614bc58b888916be198c1ee842f111a20f43b588b9126223e45768e810966258c0e8816d017602dc32b4005945203fc0a08a1f00ca247c50e8061140a00145138a23144a1c2c3a2873f145628b45f3852f17d22162002ca291446247c50e800b00ca289c03081b301fe050450f870d000a28144c185d9144a22e449888f90d961b3430884b30b3601342bc8a9f1aee33d469583d907aa06d43618c8709aa258c4d0803f0592026c3fd80c7021a02c4154410d859203c407781671529031e3d38777085e303204dc7890eba059c059809b021a03c43c187a0809b28a4032800b1446247c50e8a2700c206cc07f8141143e1c3400286cb0c22166c36684b3140a260c2ec8a25117224c447c8847109a213c5af87c90f521dcc3ca827f0fbe21742178b4917ce286c6438963007e324c18d8953181a0eac3fd88010fca1e7435d82c90326067402680ef01e2026c13e8167006207b2026c293117224c405880c706ae275c1818315062601320cec59f1996039a0c9c983144624c447c89bd12762a8c05c859f0f11001650289830bb2018451288b911f20abc17982e905be258c1d286b7134226f4361803f06362ccc1ea884d109e1dcc13f87df085e07b414d8c0d033a02d400241419446002c4c18065144e176403081b3123e28745128751028228b40c981fd046a1b6464e8a0503ee1b3468182af137a38c45998aaf1c7507de51184b303ee137c4268a1b0f2a367a0fec75105d207f427486cc83fb0504516891f143a))) (q (q (ReplayFast.packedGroup 6 0x143aa800b144e007450f872d10da1eec065c6d30daa1b5c5168a25143a14bc58b40c78016289c002801d143e1cb43aa86d30daa1b5c0638a2d144a2874403852f185d031e00286bd0e42365c06085ad034e002c513801d143e1cb474489830bce02dc3aa806113de307409e86bf058226f474680a700d20ea43868a050d5222e449886d30daa1b5c36c8a2d144a2b0c50e89d70c4e14bc58b8887111622343e58bc3107a1da4347843d03ca103a060c00b144e001435e87211b2e3a244c185e70eaa01844f7832b003a287c39686d30daa1b5c5168a25143a14bc58b888910de02dc17387bf051202ac05381ad034e017c1e18068816f1af40ae8adb12c50186002875500c20a02041c0a9051d01860058a27000a007450f872d0eaa1be436c86d713ae28741a18b071112222c447886f17861dd4041807500c2260a03ac72d0bce0b3413385050d7e15ac1c2401d8016289c00286bd0e421d546cb801d0be6260c03a8309064a0cac4eb89ef0e5e1b4c516834318da1fb43dd8bb501071b545614075800a1af4390801d0be6260c2f88049140a17340058a270eaa365c45c89310da61b5436b86d9145a28945618a1d13ae1c5403e89ef0e96020c04d888910de1afc15782890b4201d437b409b800a1d543a58d970dfe351419d8e3114362d441698e8d06d205f446180ac81071d2c35e84b302ba130c173817f14360e9c1d18b53048e39646a3407d8e2a1aa435682cd04ce0d0c5da88891116223c1af886f17861dd435f842f04c61414094878108061ee40f881ef031a008203ac00b144e00143aa86d3145a1c5436c89d70dae287436a8ac3144a1af4390801d0be6260c2f885cd1b2e14745ab81ad0b5a0a241478843055e08cc1d882e716160b5c07a84ad13de286c10284c30a7a0b1435f401d800a1d5400e89830da601860028d970eaa1af43908e8908be27bc32281ab17e226f415e800b144e1cbc0038635144a2ce430f8a2d15860d1c5ba8d61036a221c429861b041606ac0cc828f186a01360548068803b00143aa8d970d7a1c840228b570016289c45c893111f2179c00e89ef0daa0cac36b874b0da61b645128a1d0dee28b44eb861f0c8a2ce438a8ac3079a048c0ae896305a21afc439886d17861eec21782630d121bfc58b834f029901163238e98803b002c0028755003a0a04016c0050eaa1af439086350c3e289c39785e715862c6c0e38858803b002c5138267000a1cbc16685e70d7a1c843aa88b9126216a436986d9033628b44eb83430daa289456186d71ac22874444888b111e0d7c4378bc30eea07c435f842f04c61a3c09483851542100c075802c8017001435e87210eaa365c2f6863b03b2374c005874716ae1bdc1958007115a23ca005c00b13de00740028d970eaa1af439081d91306287c3988a05059a04f45d2886d0f761b4c36c8a2d13ae2c1c03e401d800a365c00e8a1f001627bc39886bd0e4217b43aa863b0b52069c2d38dd30dae0f046048955143a01a43698a2d009a01143b58889160e01d2026c0a90516240c2e383e305420582022c3cf07de013200ec005143e002c4f787310d7a1c846cb85ed0eaa18ec2d481a703b2260c2d38dd3137a034406e83cf003a23cc75f87370c9628b41a386ff11121dac4378045140a1b5c1f78dde809b12fc50d40458e6217ac1f9401d882235fa005ca1f000a1af43908d970bda1d5431d85a9034e07644c185a71ba61d2436b832b0db21b4c37b8a2d088e148c38b83cd0276258c74682d1137a034406e8e31079e0f1c11b89091435001651480050016289c00e80831c39007651480050016289c2fa87411ad2237c00e826d15be2bbc11a863b0b4e16a401b8c3b049209c41cc81a5035e1bdc2e38017088e104c1e340378bea18ec2d4874115de2b7c136832d159623ac33581a50739007651480050016289c36c8d690966237c2fa801d01022b2c1fc82350c7616a4011848503ea229c1e78010804717d431d85a90b4e0fe43a088eb1596020446f82f7073a075460281af076208bc1148d1d0dee06ec352401d800a002c5138a2911be35a43a085f5003a08d431d8c3b049216a411481fb04e9007651480050016289c36981148017002c4f78023145a052c0118a2d043a28a40028037004628b400e873d162a260c1ca896303ce13a4502803f0bd21b2c1578e9f09be12cc00589ef008a275c4538deb079e1f6c2e38b3b07f9007600e89d7008b008c0f4401d943e00dc0118a2d0dba287400589ef0cf600145148061144a01144b18171009a28142a1873514562f5c4488623060e00744408b7b107a286c6d9859c809b27bc50f89630dba01343fa883d02f613f2026c96313de01342508e9f098e1cd4065404d93de399471e8a2b17922f92022ca1f006e008c51686dd143a002c4f78a29000a0184512844103d633bc50d8735140a28ac44886231a962e2c1834037804628b40028a290bde025201ac2d91a79008e00589ef000a28a40308a250c9e1c74011888b178600dc2f785fb144200d42f18982806f28a401b8005008a078c50f8023111a20f400589ef0e3a0184512864f009a0cdc4b1809b140a138c2fe850715f206d45b189bc813705c438e84d708f215d4297807d8dae2872026ca29006e001402281e3143e008c447877511162f0c00589ef0e3a0184512864f1306) (ReplayFast.packedGroup 6 0x1b5c52586d514ee1b4c54281d91326244446b894d0c7616a40cd801d0e161d1c3a487c314b22ec44ff8ce10686221c3e487cb09ee13943b4842f086610c40878301061a01f654e875f18f2064200ec63b0b52069c0cd85a71ba6001435586d900c2279c36a8a770da62a140ec8993003a0cac01986f70f86296422383cd00be25cc09d8e8d05162734157834d00fa29bc32e8e11154501f64e680d101ba0f3c421890907de28ea00ec0050d561b644f386d514ee1b4c54289930dae27fc03e801d11e60d0c3e1836114b22ec4537846b088600b4380800700be273444680b7107a05742b7406183b218ec6d687410bfe1b246e9807d1876092413a401d800a1aac4ff8a851cf60072016c2b9000a1aac52c891111ae25345258bb10a5e368444488870fb21f2c5db8b5b053213dc0de8149011a10cc2188aa8803b00143558a7714b2244446b894d14962ec42978c15110e1f243e584f7085e10cc21886d913ce0d0c2728111021e0c04018830d0322018200dca8513fe27340e082b916b61f644448da100171b5c5254005800a1af439087551b2e00742e68de7143a00b450f80c7145a14bc38b801b064a0cac4eb89ef19c22224437800b144e180c3008983027a1452005c00b000a1af400e8de7143a365c3aa801b064a275c0638a2d065627bc1a18309005a287c297871719c2221c3e483030222043c180888f0eea22245af85cd14461c8445c893111f2194c63685b50b6e260c11f818f0c120f8450240cb885e032403ac43101cd006e0058a23018e28b400d8a270ca600b450f80050e2e1af46f38a1d0a5e1bf444388530f961f2439087551b2e1a9c35688b9126223e436a86d9144a275c2178769019210c4073836f019601d4758898281cf2a8466987850fce0c74181810f01350326313820d0c35026e3af8785044a1e243f3820f063a0c0201ec42f0b6a13dc272810f0222115c219809a803700b450f8005018e28b438b800b0d7a00746f38a1d0a5e173451187210eaa365c31d86030c02260c50286d50db2032c51289d713de006c2ed876f0e9226f450d81b50dee0b4c746822301a6114a016c0050eaa1b4c00580050d7a00746f38a1d0b9a288c39087551b2e22e449888f9145a039c0168309064a0cac4eb89ef06861c6437f8889110e223c5af87c90eea16dc2da830306020444087823f031e0f8450286090c02260c6368a26805b28b400e80050d7a1c843aa8d9701d603fc4f7803d1baa260c064863b0059032607580051b2e00743aa86bd0e4203fc4f7803d05120b5c4b1828f145a1c640058a2301ce173408686d90dee03244eb801501222ed42d68d591086222420a886f095a0b3c50d410d800a365c00e87550d7a1c8407580ff13de00f414482d712c637544c182af0016288c0738a2d0e8e289c13380050e32002c35e8de7143a17345118755117224c447c86d90daa275c5128343176a0804444888b111e2d7c5e187751aee10bc282826502520e142288cce807b28b400287191b2e1d540058a2301ce173435e8721033606ac2d081ad0b46260c5ab82cd0db21bdc36a89d70e8e28941a18bb5144e184c10088891116175413383cf06be2f0c259868f03e211ac01e842481ff1d2c16980f58512003e2d081ad001d03ae0028d970eaa002c51180e7145a00742e686bd0e4226f403a86d5144a1b644eb801b1b52260a073c6d5190901d64de89ef068e001438c86bd0e420adc00e85cd0016288c6cb8b750dfe1b0c44481ab0c1221bc14486bf05d6319200ec00b1446001435e87210eaa365c45c8931003a27bc03a86350c76191408e8a250366289c003872f0da628b4016898303562fc409c89bd056e0bac4b188b1068e2dd444482010fb20ebc22b829906a602d455540b7815602da03ac01d00ea00143aa800b144627bc6cb86bd0e4234344c180450da601f4065ca2d0e320b342ee86bd0daa1b645128c8513ae0d0c5da801b040222244de83cf10de1afc2658a89065e04f203ec74716ae23cc37b847f000d01d6002800b1446365c35e87211a1a260c2ee8755008a00744f788b91262289c39780c7145a194c36a86d70db2289450e89d700fa0d0c5da8a0504022224445888f181221bc5e18775024610bc132850500ea1362063c0050da61d52060c267157102de16b828a80c310cc54e401d8016288c00286bd0e421d546cb801d00c1026e30d86270cad01860198a1f0da61b5436b86d9008a34342d385a9145a289450e89d71306069c38b852f0bba006c3b789bd036a0b4c74682a9013202c471f83c307820f3450284db12c500ce195874b0dee01145ab401d800a1d546cb832b0016288c35e87210c3e18d431d8b39023a289451381b3003a1b5c3a5817d143a1b4c36c8a2d0e2a026c444888b16be2f0c54f868b036a09645798ae70d8500760028d970eaa1af439086470c8a0f344b186350016288c31d81b3144e289408e861f143e132c396801d035616944c182d10d7e21cc4368ac5008e15e41e78bc30d1211ac2138e12803b289c3968a250656379414489bd05ca1b4c36c82c68017002c51380051b2e1d5403089ef0066117c4c185e70d7a1c843238645003a287c39680cb079a222443780b68067002c5138005003a287c39686bd0e421d546cb8e891306030460e8a0501ce031c36986d5019628b40198a2481cf)) (q (ReplayFast.packedGroup 6 0x1bd409a401d8bde18143038a6d1426238c5cd80391471004600286b9000226bc3558a7d05de158c3588a7f0db227944a488d30d6a298c36b86d51702309c5248a7518ba28e45098501171e07ac4c885cd0bde29b46e28b9b17522084412865f0f962ab427b85b9021e044421980308003001435a86ab000229945eb82350dae1d040088a51003a182c5bc813110a2008c612896a804712d435a86ab14ca1d0474f89c50db2277c36b8a4301be13041e5839b0ed635ac36a81c9111229a46f08b54803b001435a823517ae1aac53286d70022233452886d90e822834264801d17be008c36984e714d212344b5802515be0ba419580370dee0a2c144813b08a6148c009805d036100de19586430d3204cc145402593ee38a438f88be8047001435a86ab14ca2f5c3a0823517be262c00e801114a2283426486d7119a1b644ef8a43127e241446486b9026213bc42880df05de07ac0e485cd14be38845d483db1042209457e87cb155a13dc3b485b9021e044422c81bf0f1200c43cd83ad014a124a00ec0050d6a00445288bd7046a1aac532874101161d045c48a5f138a1b644ef86d714862f7c5c389f710ee1f644448da100371b4c5344011800a1ad45eb82350d56299436c89df0dae290c3a085630102297c36986d517be29a46f08d1f141a14dc1518a331032022c6848aad1a861f6c43b4001800a1ac435580111506387400085ff003600743a68a990b2212042748e9d05d2000c09b401d800a1ac470e86ab150617fc56f801d1cce00143588a5b003638743558a830002247c5268a711402008c39d8c531d5e2de44ba88dd132a28f40e080bd11ce1302011c0050d62007400d8e1d0d562a0c000891f1d4a065a00ec0050d62296c00d8e1d0d562a0c000891f149a17fc66287391d3e007c50084b309c61c2c39d8975147a376c1c881711c3e20e441a876b0f76030c465401b800a1ac470e86ab15060004538891f0bfe285c00d870b0e9a1d3c39d8a5b11220e4426482c3003a30dc16c8e950e72280453889950bbe2e340cd8d850162008c51e84e712ea05c401f82cb00a639da011c3db097a346419d81b5054900761c880050d62280470e86ab1506399c0ab8347088212f451e401b800a1ac450b8e1d0d562a0c0008a71123e17fc0818e6703d625d40218865132a00fc2ef8d95057e28f45658dad032e006c3ed86df13c5006e0e08b3b155a07bc5b382590c961a8c2ad86df06c9004600286ab0d7218ec00d89b10e8217fc00885a90d921b2c63d84eb1876092417980248023001435586b913621b5c2ff87410c7625640088b79003a008c242899900a21644240803703fe1a92028c0050d7225644d184bb0d5626c44d389190da62cd46df8baf1339008e31d80050d561ae44d8874112b2004400e8b790bfe011c01b80230b4d00de2ff8741193a120427481368047004400286b90d5626c43a08b79134612ec36b85ff0c76269c48c85a90bfe18ec3a086c9083a1a9436582af12f200744d58b79134608a447986d30db22bbc4da899b13320d345938b4b154500762ff8c91183a2e24475841d082630ec34d85c703e608a417181ae8023001435c86ab13621b5c4d285ff0e8218ec747801d0b52169c36580370022111c4218051002e008c0d780590a45004601b87410bfe1b2c364863b0b4e16a436c86f7066a04bc1e38023076207d400840378e8217fc36586c90c76169c5778037166a11f461d881d0732210c37b401d8d7226ac26886ab13621d042ff86d50c761b4c36c85a90d921b2c49989b5133600744ce806112f212140fd899918762b2c69389a280c31aac35c89b10bfe1d04364863b0b5207842ef82a31346078c61d8249004b08a413a401d8d960abc577826d133225e41a681c11546177c558401b8c76001435586d30daa1b5c36c81d900c2264c5428a771496279c00e85cd0bda18045378a150cba0a8c51d808d00360cac37b80250f8602dc27880dd08a6004c06340dd9d1a1efc4e682af0f9903465578aa2818f114c00a80911ca238d205bc5cd05ce0a2414581a70b46029c03483b3079e16d4556888b0e0a0cec1a68c6b13990096195851d16ae06b427d85ad05120b9c119401b800a1aac36a8a770da62a14537865d0dae292c50a82a314761b644f389ff0686006c2b180c715ae1c14295802509c231dc25489cd079e390a012c5410a7e14ac1a180050d56197450a82a31476244446b894d12e6128c165803f004a35dc5808cf501a20f3c1f087a3016e12c2012c84d109e1dcc06e8025041e06fc12d824081bb213c13f884d0f5200fc16583cf07aa12c405880ef01e202741be803103dd03462a0852b0cba35dc5808cf5079e0f842588111013a02c404740c7868600143558a6f0cba28541518a3b1222235c4a68889110e1e943ec8b5f0f921f2c4968aeb160206d41e783d507b2088c4b984a3059600fc050852b0a8212c401880b781622302050c2cb007e02846bb80b700620fb4088830d041a0bfa05bc165021e03cc24784f68037001435589ff0daa29dc3698a850cba1b5c52582a314761b644f387c306c229645d8801a811b001435580610daa29dc3698a850cba1b5c52582a314761b644f381d913261c2c3a387490f8629645d889ff003733843b784c9003622340da8223107a2dc44b9401d800a1aac36c806113ce) (ReplayFast.packedGroup 6 0xabc46e8b1f03562ee4104842309dd00e6028805500021b640088db300ea014c29a86f90cf637ec0898b6511121dac45b8555123e046c4ad803905da06ac2a940538df2044c33d8dfb13ea0a344ee80530fb20f3c4448875003a022e3258b3080eb01540088db300a21be436c80010cf60ba419587450dae1b544898075128225a44e189dd069a02065718b2680eb1be4489836f1b66000433d80050d621aac35c871b11ea2224443888d0ed61f243e58853107a00bc65a838b116e143449c80e511a20f3c28087690ea615c42388163074635f4598872500ea272406480e680eb1c6c5938c6909ca05ca02ac0510df2004436c8001000a1ac435c88fd126a22f451889d9137e1c6c02a836f0dae1b5467f8913146e2c5c3278071910e1f243e588530ed2032a031c42f00e9015636c89d900a20d34000801114621c6c4b28db30df219ec00289f100aa247c43a8913145e2234280883d023d015636c89d9069a17bc02a86d5146d015615d81710e36193c6b08b75111e06d43ba8bc9070a261412c82ed0405014602886d3147d01460088001000a1ae402885ef00aa0b6444b8e9f00561cd452e806305fa14045a240638bde225c74f8735132e0b64015829300c6217a02ac0510022000400280550e8a1cd452e815b05de3a9450c8061132e018e16e8b4480c306ac7448b390dea205202ac0510bde004436c86d703d62c7436989130859014e4b4828d13861f7405e8e6c80a30044000867b000a014402986d50da61b6452e80a3030237bc0ad4053923e1c2c3a2873514ba29cc12a815b1d4a2862028c91f0022000433d80530c0e06ac7698c291cd61cd40288a190bae29ca029c00500a61b4c05140538526247c00886d900020014029870b0e6a27ac52e8997149e29cc12a850110be09144bb40538022247c000867b0daa3a7c2e686050da60146489889c80231b64000867b000a1d0c36986d5186e00444cb8a3f14f6028c57f8a0312ee099c165805114e638242ec82d9187a2d0c50c819b044e00fc55b81f080a3280c1658005097600042f788eb1d3e28644e88113007e02f455287db0fba07e43d48025892203ba008cc370e861b5436c80010cf600444c289d9146e193c01285ef11d62ba40328e9f163a1b2c50384b312ca27c414a82af0bd200fc00e82051116187c0fc83b50b4d009600087430daa004451b864f0db2276461b89850cf628d42ec8025137e26a41a68aad054e222c6b082af052a1b2c19580f4804b004461b8985000228d42ec87430daa28dc32786d913b2158c5a684351d3e0b645a1880f12ca120c0cd89f1003a008e55a85be802330dc3a186d50da61b64000867b002217342f78605004614f424180250d9a12cc275837b00a2361405883a11c8e395c70b83db044101463a180250d9a13ac0088483004614f430285ef186e1b5436986d9000219ec14181091b6200e646e8444804b004424180230a7a18142f78c370daa1b4c36c80010cf60abc16c82ef050604242228db080471b54000867b002217bc39286050dae1b6400289db1412291c52284b707b6089c4268aad0f2a222c24e801d13e60cac41180ff01d9007638e8bb480231d0c36a86d30dae1b640008e9d1d3e362458e86cb09d2044c15784b3002214f44f989db148e03b44e0871d1ac22da45694011986e1b6400080630e3a015438088890fb21dac0008bb3077e12641e78b310b8e119c12981a5002e2afa000c0050d6a1ac435586b9000229f44d78a6314fe1b644f2801114ae1b5c3a186d314921b54540801d147214f40118e9d1d3e25c44e584bb11de01ac4fe4023947217342f786050b02374200ec6d315021d0c36a86d903c6350c26f85cd0bde181c5a68a6d11c61c944c884191395004600286b1000229fc00886d7149214bc01c4011800200143588a7f0d7226bc3558a7d0db2279435a8a63002225c426680230b9a17bc302860714da247c4c88a490a02009400e87450da61b545408dd114ea1b3426a89cb03820d3415f8c67155e34c200ec011000a1ad40008a630d5629f43588a7f12e2133401185ef123e292428086d913ca007401cc6d3150100963028a130c0e264401f85ef14da173436c89e5121a252446982af05d20b6436a89fd139639045358a7502e207043ed87dd0fb22cec41e882f03de0de42b84023800a00043588a7f0d5629f436c801112e213344f2802300561b2c39a80391501008e00280010d5629f40088023142625c43588a7f0d7226bc15782e905da264401f86d313fa05c426685630d6229fc36c89e5150237ec00e8ce1091e22243d280f280470014000801112e213343588a7f0d7226bc3558a7d0db227940128a81004600dc01cc01d0a021b5c524403785d22f32011c001000a1aac53e86b9135e1ac453f801112e213340128a810db2279435a8a63123e29242808023003a1dac3a288891d3e13741a689ca804b1b644f287350d923a7c58e84e3139627f44778a38804725c42b186d913ca2a0400e82e90e8a2dec74f8c48803b382c4fe8d9319c100462b18001000a1ac453f86b9135e1aac53e86d913ca1ad453180110e161d1439a89fd1502338444487d90ed600742208a39096a126c24c80b11d4a0f3c2208a3905de3a5439a87450db2371458f8b310b8e011412982790daa19dc038836b167e119c74481ab0412)))) (q (q (q (ReplayFast.packedGroup 6 0x1d603d84a880df138c3028b7d07de2e5c230842880c31b5c008800d002e00140f1841b0db21b5401786c50e6a1c2c17682af000200e423383f51a160fdc55f86ef050a169c3d883b50aba12ac058805313ea25a45058989151e00fc0fc87da80a7044c000867b000a1ae4026850101b614bc43c80551822223a028c571107220dc5af87cb10a61da401e402f8022003436484e3002e1b5436b82ed03c61b64000867b005e066c14286d31bf600e423384a51a16025c083805113ea25a452e89dd141626244e189410bd216fc55a8a9680a3000433d80050d72013428081790a5e21e43cb84f6809b276c52789f31412291c4c3864f0bd2142201cc0010cf637ec0028eb700de107c392804d0a020142017c011001a1b2427180170daa1b5c17682af03c61b642d48abf0b5619141da83b1000e119c000867b1d6e01bc00286d3051e37ec089841f01321d5c0268085111214043ec89c11546261a00bc0171d59003600886d9000219ec2e685ef0c0a181c006801706f60abc17482d90d8e1b5436980390226107c13980530e3a1d5c44487d9053202c425584ad0a9e0fea006c6d9000219ec01782af05d20b6436a800d00c21b4c6fd406f94222abc3504061800a181420d85ef123e181c2e6800100c201d403788e9123a22844bf897b1312255c4c78987130219342808479007620e43ec8b5f053215e40e28661017202d41f040758da6044a037c5cd000201bc02989b880df099c03781c115461f6c3ec8aad0fe22a7c14e838480df0db44e040618c0e17bc52989e112da318c4fc8a45131a380c0b88bc90a02299a006c5ef0c0e00bc16c81dd0daa1b1c17482af002218142e686d9000219ec369827302260d9c20f85250e4a014c38e8757195e2224445885306be1f645af8bc3025a0a6424580b114aa057c25584ad087e153c1e787c1001a16d412b898d0c3e2a9c2df40538002001435a89fb190225fc06886b2805f004469f802e809b000433d86f91bf6044c029402f805e0132029c0010cf6001439287571112222c44687d916be2f0c41e8a11025a31045ae805316ce331a026c6070c0a17bc2e680110db2000436986d500720cac3a287bf0512066c2d086f7009a13fc048806112ee29cc50c899713a200fc15f8b2b16ce070433e4061800219ec030871b12d2270c4ee898916461a8415f855680c3000433d872500c225a44e189dd13122c8c6f84061923e000433d800504de018447a80551112283c5af8e0480c314ac29784b113b6291452383cf069a080202ac67b1b4a23d2029c001000a26344c389810a5e317a01cc6d50da617bc48f86070c0a173436c80010cf600146fd811300721d5c3928889111622343ec8b5f178620f4508812d0916310452a877b087e1acc13384fd0a02261a017c0110bde181c0698d85168601a405885a3005e118c5a6405193b627cc5048509130d00e66fd86070c0a17bc01c404d850e024a017c6d50da617bc48f86070c0a173400886d9000219ec38587450d821bcc1458099005e00e64bb8a4f14ba105c501402f800a106c000867b0e4a00bc29584a9079e00e43d387a1155a1eec2da8e470ead00e6125852f04a100be000867b0e4a001420d8e531112222c44687a5178620f412582511882140462f85711cc627b2008c01100720b64017837b009a17bc302860700de361427780d9169a0244028404d80720b64017837b0022000433d8e9f0e7213bc6148b8d008e06b40c4805b06660a2c02680a90b4a01a41f481da809b169c0c483c1009900be01c82d9005e3a5402980ab014e2ce403480450b4e0f0c02f405385b23a7c028c6f3051500be01c801f00a21be400880010cf6014c6fd8bbf05b21b6400285cd0bde181c48f891300aa31d46c280b10daa394c392888911162234405876b16be2f0c41e8079187e00bc24d8d5b188222f450382db0b69015636c801100a200e416c8bbf00a6007c2f78607123e015437c89130b9a000433d8dfb0daa1bcc7298725169a222444580f70ed62d7c5e18acf187e06d42db8c4080ab1be448980010cf637ec144828b034e361405880f7000219ec00286ab0daa394c444876b16be126c0178e011ab622f41a1839280a70b64195874515de3a345768c31051217bc30281a7183613ba01cc0010cf600e4177805306561d14035860716060a2c07e80f9035a09dc159405380a600e475280510df20044000867b1bf627c44fa89ed000a14d437c86d902262d94446883d00022d7428086d713e5014e02886f90db2044c00880010cf637ec0028053123e21d44898889111a1f643b5883d00aa18143038c5d19e230fc700812d16ba14044c38be31489015600880510df2000433d8dfb0db2044c43a888b178622245af876b0fb2247c489803905de015475286d5187e1c9403081ab1bde04040ef80fb05221bd43cf4061800219ec75b812d18822ea44d4405585de12cc367405380720bbc02886f900221b6400085ef19de07ac74a8c5d0daa018423383cf03521be433d8dfb0c5a2224445876b178612645188a07146e261432780768073014437c80110db2000433d80050d5636cc02a80751bf6044c029853516ca2224446888f0ed620f43ba802f196a155424c850d1ade24e407283cf007217bc59885c7008a06d41298279011a2dac4ad80bb02e22fbc727408d8bde) (ReplayFast.packedGroup 6 0x2652011c0050d62247c5268a71096e0004385832307221cf452d88910a5a0f7a008c00d000600143588a17000219ec2208043002228040188023132a0bb40d581df041201e41158dd48047000400286b114e2175c48f844112ea078401780230f8a012441e8a5b112213f2018c011000a000c3588a17001a11044ba84d10086005c000867b009626542f480350dba1b941c8880900720b64233803107ea137c2a38abf170606b406b826a80970bb40d58e89041208b403c4035800a1ac400180111402285c006844112ea1344000867b006a012452d8db7112211e427e883910760d7c4058bc30095012626f81e6806b0014358800300222804006844112ea0b2c50b80010bd2078400b867b0722202401c82d91cce119c0cb834707ea137c55f819b0b7e1ef43dd8a9b1ac200d40cf40398d9e1b2c26f87588023001400186b1142e0034220897509a2000433d82e91a8635ac52d8dc107220044538803911220b0c63f8839106a202c3dd86fd0c962cc432a83cf0356345c2f489948073000c00286b1142e000461b89950bd200341748d6b0dca000c00286b1142e350c0088a710002296c23c83910cf63704220897509a2005c0f08031171a1b840d68a790c9e00e437f833b167e230c15280d508d201a463981830786353201cc67b1112222c4058bc319261a241da862880630784220867b08ce38b41e788f1100e1b843dd8d6114f100462d8891f0071003600180050d62285c00085cd0bde181c5388995001a25d4008802300620ba46a1873f1796296c26a84791cce07040248b330db629e2024c2bf007e1344426884f0f521dcc13f87df192607bc14b849104b20cec5ff80f28063001435880030c0e26542f78a710b9a280401787bd158a000c2e680050d6217bc5388607132a280401787c50f521ef454d89750596008c01f84d112a2236c000867b00920b64069837b00d236141d480b10db603bc0788a790a2e02740b28a9f07b200c2024c0050d62000c4ca80011cce278c59980358dc629e2017c0050d6225d4165803f000216fc5a0819b036a070401a8e66804700143588975132a247c53880010cf60e4466080391a862804404802f0b6e2d9c0da8e671a0e0b645a1833b0336008c37f402f800a1ac4538891f0072350c01740398722000433d80050d62296c4488dc1009900be556888b109e09fc00286b114e2000433d8cc10722265450088090b7e1bfc0cd84ce8023001400186b1142e00344ba84d10c0e26542f78a710b9a000433d8a3d1b2a0f6c73382d906f63614058849d104a2ab46ff84550db63302006c0050d62000c2f7891f149a181c4ca8a710b9a285c000867b001a28f425b83db002220943b58aad107211542dc849f198206d473383951a0e296c448835d1a962802008c0050d62247c5268c2111b20e441ca8a5a801b181c02485ef123e000c00286b114e2173450b800117021c2c0068011005e399c01c8d431a0a296c4488391009b0b0c62f403986122e043858607132a17bc5388a010c561b8c4f4402f89ce2e041778771019a0e5c0a88585095500465c082ef000a1ac4538800114f200bc1cb801102a21cf41c8402f800a1ac4538800114f219345c0870b132a19ec733802f16660c7c5af8a01022e21741ca807714b500365c0870b000a1ac40018607132a17bc48f8a710b9a000433d800d0dc61b7c53c83910022399c08b81c11a860f241618a5a80232e0438580cd1d2d00363038049000a1ac400189950bde247c53885cd001a0042017c0050d6229e44ca8a710002399c72e8b330722213c68287df13c5004600080050d6229e432682ef0dce0a241ca8d050336054450080c11ccd00361778b810e1617bc48f8003000a1ac45388a17000219ec00680110b5a06b40d386db05160ca41c880a700be01a40ca83b30ea20f3c6e34011809e18e2006c5a30511000e36c8011000600bc2f78607001a247c0248b810e8a1d0c39a81510daa00e2017c0030022000433d8441008601ac01782d9009a06ac6ea833100f10136029891f005e3a7c39a870b05b200440358003002e110400281e308361b6436a8b8d01a636140ed80b1076a1bcc1458099009a222440d87a50926092c2808250809b000433d804d128201ea026c001000a01342808061132e041450140618a5e3402029c02f1d3e1cd4385873905b200440358003088200140f1841b0db21b5400086b9112e1b5c37986ef0516169c04c83b500a6018419d8b3f094a170c325807b009a14046d180da80f727d452e801d13b90186000867b00c229744a086fe80c3000400286b9009a140458980da80a72224445881b0926014c280804c80a727d44b48a0b13120b2c01f81f8805f00440358003002e110402186d9000219ec03086cb0e161cd4017804500f21b5c0294079835634ca029c6d503c6000433d805308ce27d44b48a5d13ba282c4c489c312820fd413385e9152e2afc444819b042500be0088441000601ac03086cb0e6a010c36c86d503c6247c43280388007004436c80010cf618147528b7b09c6078c15782e900060b64176802f0e161cd436b806f00ea0f3c1f586d500f202c4255855d02b2054c302804503121bcc37886ef1b1a04fa03cc113000219ec00281810e4a1d5c444888d111e1f645af883d0eea284447b895b198e271c4dc86870b69)) (q (ReplayFast.packedGroup 6 0x1b544d68cb9162e221c3e5885309ee10c401186d91335008e000842f000a1ae4452892111da1ac4064810f0216026a006c7ab0f32001435c8003136a0024452892111da3874000867b133a003436c81e3133601fc2e685ef0c0a181c1a18889110e26ac65d8e8f12f21b5456e8b5f0f9616dc1ec83d5014226b2006c003000a1ae44ce89b51c3a269c0b88571106a1eec36c807e8013000c70e86d50046001435c8003004a269c018802f135a002400680471346256425d8e1d000226d438d8673002e2224446881b0ed620f424c83cf0dae2694280875318fe15c42358e8f01c2134c21340319346246429a86dd136900960018e1d0da60092017c0050d72000c4d1800912b212ec000867b006100960018e1d0daa001435c89a3136a009400286b90006268c0048959097600344bc8e1d0db2266c4da802b1332000433d8cb9005e00c62f78605061500be00286b9000626d470e87430db2266c006897900122564000867b15de1b2c364899d055e13a438e801d06863a3c5b788890bd200fc1ce835f07f900ae05e82bf164e2d2c626400d800a1ae400189a30012256425d8e1d000219ec0068ed30daa266436c899b004626d465c834d0102009629e80108047000c10e401797da19ca006c0050d72000c4d1800912b212ec70e80010cf61c2c3a287430e6a26744d389b502e2349429a8999001a247c65d89a502321bf2004c0031c3a001435c800912f2181c01289a71bde1cd44da8017004500963a18d288047001435c89a3123e269429e80010cf632ec4d582f51c3a158c25a871b03a22ecc0588e8f015e1d141f24017800a1ae400189b5001225e417a86071346387400082071abe00ac3858743096626744d38535001a26642b385030a02004636b89a4801b181c44b400981be001435c80031346387400081e1001226644578435003e269c62e8e8f08f217a400689b50e3614d45d989ab0bde0e7401581d5133a301463882670762170c3258bc4801b001435c80030012266400f8e1d086a31744d380010cf61b7439a891915e217bc4d586d51ad9002600286b90006387400486d3136900260008003000a1ae44d180091d1e17a433d800d1356247c65d82a31349003600286b90006268c00481e11c3a00042f7839d036a003427589a70a6a38e44ce82f3005500362f780031c3a000400286b9163e362415782f3134e267429a8b6a8013000c70e8001000a1ae430284ed001a26d40048bab113e36244ce82af134e12d42b3853511122dac3b581b5165100260f08001000a1ae44d585d90011003639a8cac8013001435c891f134a26ac14980010cf632ec29e8bd3155a222c37e89450e36267462789a68007003475280050d62000c61b8995001a1814000800916f6138c15782e905b21b245008e670e1600440248391068e005c0588af50fb2222437f864b0ca62e5c5384017868e000400286b1002e1f6444487010dfe14ac329814f14e1005e1a38b5b154606d45638a7080230034302800909c61b24385800316f60b6473380050d620ba450082af186e011c4ba8995000219ec52d806f00ea13340b88a71123e0f3c2ec81c1112216e4423884d109e2bf441e827f0fbe15dc5a0829b08d6038c269843a8013000c00286b112ea30dc4ca800d0c0a000433d8a3d09760044500800914b636dc0b880171d3e1d6436e8a4d1c3e14b441c88410ed61dd424d8dcf1791005e000867b1b6e00143588a5b140225d451e84bb1cce061c36e8a4d1122129a004c0050d62000c50084bb001a1814000867b09d21ce40f38e670722202405e83470cea2ebc3ee87d90a7a1e544448a4d093a1bfc00483cf0115004600180050d6225d400682e906f600443a885908023000c006860505d235ac00286b1147a000433d8a5b1b82376c001800d0c0a0ba46b5839106de001425d86b1186e265448a895111b6000435c80111cce005c4448887111a1dac3e48853107a126424d80bb0a2214341e780b11b0a2cfc1ab8b3119f227a4325844d0ce229e4064809a802f00343028003000200143588b650dfa0cec32586531a0e2cfc53881d71ae6033c0434011800a12ec358891512a2000405e8b27057e20a43b587df111231341a98aa505361bf41aa81b50c9624dc538400d986e008c00286b10006004451e800d002e285c01780310dca00e44ba802505b21ce427785890afe1d4411e4039800600143588a17000200bc3858011147a12dc01886dd072219640118995122a19ec06f806514b61d646ed836f006a1b8453c403588f217a425b86731112222c446876b178620f424d86510aea33744a14031805e1c2c011800500061ac450b8011147a12dc006801700022934018806514b622442968527107220d43b587bb093222ac1e780b108ce2cc459f833b0e0e2d3a018c0050d62000c526802f0e16285c00089950bd2008c0088a3d096e003400b8975004a0b6439c8b8d09de066c39e8751072228042df87bd0f760ddc5a78dcf1195009600286b1132a00fc00085e9096e399c23380bd057e0f3c24e882510521ddc3cc8025081500be00286b1000626540118a17002228f425b800d002e000474f86cb03d62c747338467055e25d450083cf017a2fec01f8825105207e43cc8024804700143588003002228f40068a1714e2008c74f8e6703d625d40218d9510ca) (ReplayFast.packedGroup 6 0x5d40a389cc801b001435586b9000626c46de8721008a173419881ad04320ed400086d3150a002453b864f09fe1bc4147828901320abc008899300260b9c4ff801d04ce22240068cc28027001435580030e421ae44d881ad1b7a0cc414782890022264c04c84ff0c8e01641da800914ee1b4c5428973046602b42f883c1082a10840098091024238d451d84b90a7a00ac24989cd102e0b4c15687bb13fe0cec1b840118c120bac119400d8966000c00286ab001229dc0008dbd0da62a14327801d110e214c217888f0eea222c5e187cb11122d7c1a1871d0ac6244446b894d0d1e0e14094846b02c62a842cb87af0a5600f427b8a6f021e057406f81748013000c36a8dbc8007000c5eb86d50006001435a801113ee0034506823517ae1b644ef80010cf629840048a6917aa1c74714801d111e1dd400f874314a2005c677896b025613344c582ed181e00a400d401f8002000c00286b5002227dc0048a690e3a0034506823517ae19ec00f8c3d09d223ac6f682ed1d79007e00180050d6a00245348011001a283411a8bd70db2005c2fc8cef17ea328c74f84b3003736e40d040178006001435a8a51000219ec0048bd517ae1b644ef8a61002227dc534801d110e214c06487cb11122d7c4478e29127e24144648a5f123e290c24688cd085e1da427284f70ebe10cc218803d0c36043c54e87890d06070c1204011800a1ad40018bd70daa02545348003000a1ad411a8bd7001a283401b8a5f0e8a1b640008a6117b601ac5c385cd09d2138c52881310e36005c0d180b11d2d003600180050d6a08d45eb86d913be000433d83ff001a04c425b80110e16006c4fb82e906560024534871b0dae2944521853d00d62e1c41180e912d6262c308802b138a3a340c2828906b2320c1d38d370b1602b437b80130461006e008800317ae000400286b50e3a006a008c003000a1ad4008800914d100460018bd7000a1ad400f80050d6a000c5eb86d9002238a4000800d026212dc32c83ff09e614f419188b314be2224443888d111e1dac3e58853107a0f4c0108a51119a149a010c775000a1ad4001823517ae1b6471489f713be000433d87431ce2262c3e88df500420c2444c837f138a0b2c21a896a8043000c5eb8743000a1ad436c89df127e241446480010cf61b545308c9f085e032460f861f0dee13fc27b84e5021e042c54e875b036e0902008c0050006003409884b70d6a08d45eb86d913be000433d82e906561d1436b8a430a7a0c8c52f806d170e262c00884eb0daa25ac64f802b03a227140588185159e0a241ac81d5190608c41d3858b0ded004600286b513162f5c1b78001026212dc32c83ff120a294427780df006a1b54530400d87fe000c11a8bd7000219ec00286b5001229a40088d430e8a294438d800d042a007a008c003000a1ad40048a69092a08d45eb86d9000219ec35c89f71c521c740088a5110321d0c0f18b4d0d9a2e042e689c5055e0bb44b5898b1bea008c36b8a430a8214fc01086d503a5008601f871d127e2414444888f06be1f643ba85bf03de2edc0b58021037a1eda011c0050d6a000c11a8bd7002229443a18b8112d6125440c86cd05da262c01f82af169a27140f185cd0002002453489f70e3a1b6471489df127e241435c8ce116d6222444781bd03720d7c3ec87750b7e2b4c1a9816b004202c43da8b830daa1e24521843114c100460008003000a1ad40048a6913ee1c745eb86d913be11e42648011003f1b5c5214011960e14bc28083bc801b158c48f848d119a0982004c0950007000c70e86d30012000c70e80050d7200443ef800d12b2139c0808979071e267400f89a70e861b6421a8ae9133626645f189aa803f000400286b9000626d438d802511162f0c0118009002200344ac84e7020225e43ef80771d1e007c6758999055e0d1c5ba8aa3036a2b1c4d540258046002400286b900060044006895909ce26d4000802f134e1c6c01286ff163e0bcc4578347133900be01180050d72000c008800d12b226d40048e1d00021d0c36c8c87005d008e00286b900063874000867b0045004600286b900063874000867b0022008e36a8cb88023000400286b9000626d401189a70e36223c70e80110df900be4cd801d13390096000871b0cf6001435c891f1976368c4d24023911e213c00480031c3a000433d80050d721d0c36c81e309be266c2e685ef0c0e1b344d58cbb17a6007416f899c801b001435c8003136a002470e80010fbe0034385871d0e3626744d38c310db2078c26f8979133617bc3668aed13560abc62a8998801b008c00286b9000626d470e800d004a269c008c52f002100962958009000a1ae400188a5124223b470e80010cf61d0c36c81e309be2ba44cd85cd0c0a181c1f889ab19763a3c4bc86d5134a26b42a0853f004a007454b899d15da2662012c001000a22244438b5f10a633d42bc8d77019210bc1e783d5152212bc058809e804700240018e1d000a1ae426684d1134e3a3c30281e2801b001435c80031c3a00443cc80050d72000c4da8009114a24844768e1d000219ec006848f0a02142c4d387430db2078c26f899b0b9a17bc30286070d9a26ac65d8e8f12f21b5415786fd007e26b4444888701e603bc3b78b5f0f96214c0a281bf01920fb2006c7ab000a1ae400189b51c3a000433d800d06de))) (q (q (ReplayFast.packedGroup 6 0x236451d40118006001435589ff13261ae44d8800b1b7a0ccc00480010cf61b5c5d88a4b1b0e29640088a1508f201dc431883d0076004a008c003000a1aac39086b91362002c6de83330106273400a8a3b00220be41bd801700d100461998010802f0f9c61640158006001435586b91362002c6de833313fe0024000867b1b0e296425a852d1742004e4b9801181560a3a007c6d31b79002e0018dbd0da6000c00286ab1b7a0004542800b0c9e0312005c003000a1aac6de80c50002000c00286ab00122964542871b0016279c35c89b10e4206ac4c9819b1222235c4a68dbd0dae1f0c5258bb10dfa221c3e588530ed2139427b80c9085e10cc2188024801b000400180050d56002452c871b13ce244446b894d0d621ae429780710df9002e00186d91b7900260018dbd000a1aac00486d913cd002600080050d56000c35c89b11b7a1c843698a85001229dc327800d00161f8c42a8889019200744ff832b0e96003c59c81230025003e2d3800f0b59002e0068001000a1aac00186b9136236f439086d3150a002453b864f0ac6244446b894d0016169c2d685cd0042066c0d581ad13262d5c01188871116223c3e4885317861dd4064801113fe1c7458d8625002a0c3c55086d7149618642198431060a043c54e8a91036e064200ac00104ce0014355800311ae2534181837f07060b2c09281430efd0046195874b0ded002e5af8003000a1aac0048a770d7226c46de87210da62a14000867b0c3e191459c8647000e048c00581ab1326005c00880150e161c7453789ff166605f44e68b511a1e2b9a00bc33b06860d344ff89cd0e9605f45a84015800a1aac00186b913621c840d58993034e16846de8b390a3e048c322861f001a00043698a85001229dc327867b00221c2c38e86d713fe292c0be8015110e1c14295853d147611a42c980a900e6119474681a4802b000c6de87211672048c00080050d561b4c542800914ee193c3e488530192004a008c001000a1aac0018dbd0da62a140048a770c9e158c46b894d1ac2221c44587c910a62f0c06480131636099c2f480110d19004e00180050d56002453b86b91b7a1b4c542891111ae253435886d700c6292a005c0031b7a1c8459c861f001a000400286ab0d7226c43698a85001229dc2d580210026358444380150015004e00180050d561c8400685ab0fb2004c2f88a150d7226c45dc89931b7a00842e68b3902461914323880b0f4a1b4c54285631222235c4a680010e3a27fc27d8de5079a04e404c89cd12e605741578c4d052e0d4c0de81b9007e02d407981770f5a1e243ae83d108de0edc2024013800a1aac00187211b7a1ae44d880210c8a1b4c542800114de379c52580130e3a27fc6f28139139a0abc1728aa31325004e0018dbd0e422ce430f80050d561b4c542800914ee2b5c00a8886801b001435580030e4236f435c89b1003600345ab80010da62a140048a770c9e244446b894d0d62004c52580170fc6215444480c9085e007438280230a7e2ce409180e680371b4c5428343069a00844ff89cd00660cac16985a50511005e3ec8003000a1aac0098a4b00021ae44d88dbd0e421b4c542800914ee193c48888d7129a10cc218842f002e006c0cd81ab0b46264c01989ff0686007444387c910a6032400f8301060a049c012c10f00f9007e00080050d56000c6de86d3150a002453b864f003a221c42980c911162f0c3e4826706861c7421784310866158c48888d7129a084430c8a9d0d161a3418185e9061e33f200dc003000a1aac0098a4b0fb2005c0048a77085e10cc40d8dbd001a2d5c1da80010d7226c439086d3150a193c48888d7129a16a42e6801b00be0f141e180210046221c44587c910a62f0c064801f0422186454e830306121bdc385874b0d1627fc133830f13261d7c0448db48047193c00e8d6113fe1c2c5c2401f800a1aac001891111ae253435c89b106020c1400f8309153a128c0c58a9300d100863698a8506860d344ff89cd065603fa00fc0050d561ae400189b106020c1418484f51c9a124a00dc7d9002e000c00286ab001229dc217843108662d7c40d8dbd001a2d5c1da80010d7226c43698a850c9e244446b894d02460ccc37b874b051e27fc04c80ab0686007444387c910a600540648619060a043c08884f50cae124c0ae8a6e802f000c00286ab001229dc2188433001a000435c89b11b7a1c843698a850c9e244446b894d0c3e191459c85a5000e0054443801d13fe37944e68289079a0d3415782e512e6313414b899306a602d40aa40158246000c00286ab001229dc21784310866000435c89b11b7a1b4c542864f1222235c4a687cb10a6032430d875f0422083c3ae8a9d0f12150427b848f011e02cc05f8973139a02ac49540138006379a008c439089e33f2006c0050d561ae400189b11b7a1c843238045001a009c525400d800a1aac35c8003136236f41988721035a191c02c805d0002011400686f70e9627fc0088267132618246da8015078d004600180050d56002453b80010d7226c46de87210da62a1432783310c8e003437b874b13fe0074217888f0eea222c5e188890fb206b414482af06860a3c38580450b9a016402e82190ac6235c4a6868f070a04a455087af102600440568015078e0ffc218847a80230abc00286ab0d72000c4d880df05ae) (ReplayFast.packedGroup 4 0x124c27e83b5142a00546458a6e802b000c390800b000a1aac35c89b11b7a004c59c85ab0b9a048c30f8cd714ee27fc0048a59001e0a2416b897302e2132c0008dd51326099c157867b0dae2ec45258d871222235c326801900221fcc42e88630a620c345af883d1aee3a8a009c0030e42002c2d640118002193400180050d5627fc0048a5912e605c4265867b1b7a1b5c5d88a4b1b0e244446b894d00a1003e000867b00061c846de80050d561ae44d880090dae002c0078b39002216b422e85ba8023000c6de80050d561ae44d88007064a1c840078b390012000433d86d71762361c0058a590da61b543e185ad150a01541e28a14801f000c6de86d9000636f436980050d56000c4f3800f0e421ae44d88dbd139a0024000867b0dae2ec452589ff1b0e296448888d7129a2a146d0852f0daa221c02a8a770f96214c50a864f09ca18246fc861a801f000c00286ab139a36f435c89b100121b5c4ff800b13260044055800f00ae2a14089802d01890046008864b0006001435589ff0002264c13387210d7226c40058dbd0666020c02d89cd001219ec6c38a5912e60be41bd8b9d00d2279c009833d0fda33da007c003001d004e00180050d5627344ff82b90e4236f400486d71496296454d8377125a2f840da89370b9628541e783f50992)) (q (ReplayFast.packedGroup 3 0x1c00b8a591b0e27fc1848973002a264c16a86d514ee34f40e780671b3a279c2e6860900222854278852b0956010200bc2d71256029c2d685a9078a0f0c03481cb0daa0664152824d042d005613388850fea20f427e8a15078a16b2009c0050d561ae400189b1001e0024000867b0e4236f436b8bb113fe361c0058a591222235c6ea828f0512264c04c82af05ae099c4b984cb02e21b644f3801517920e1c19f8341061a0c3c48584970aee0ed441d80131786187c34885cd0b55005600286ab000600043908dbd0d7226c4004800f00160a3c14482d70db2279c265897301321b5c5d889ff14b21fc43fa881b107a) (q (ReplayFast.packedGroup 2 0x36f400386d3150a193c1b7800d1bce292a003c00b00060014355800914b21ae44d88dbd0e42000433d8d8713fe1b5c5d8800f00260c2419283310666001c59c801712e600544c982d5002216bc03c83c50085004600180050d561c846de86b91362003c0008009001619ec36b8bb100260ccc59c83250662) (ReplayFast.packedGroup 0 0x636f436a86d90002000c00286ab14ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095404 : (runProg 6 (evenMask 217) (s1095404,get4 s1095404 0) p1095404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  intro h37 h58 h106 h123 h125
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u101 := (R u37 Z1852 37)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095404 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z998,Z4100,Z998,Z998⟩,Z1806,Z2685⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3878,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1306,Z4164,Z1306,Z1306⟩,Z2054,Z2869⟩,⟨⟨Z577,Z3962,Z577,Z577⟩,(R (R Z1450 u25 25) u61 61),Z2330,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z786,Z4036,Z786,Z786⟩,Z1610,Z2468,Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3718,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1074 6),(R Z4116 u106 106),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1839,Z2754⟩,⟨⟨Z434,Z3905,Z434,Z434⟩,Z1356,Z2201,Z2909⟩,⟨⟨(R Z627 u69 69),Z3983,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1512,(R Z2376 u106 106),Z3275⟩,⟨⟨Z860,(R Z4052 u106 106),Z860,Z860⟩,Z1635,Z2580,Z3432⟩⟩,⟨⟨⟨Z162,Z3764,Z162,Z162⟩,⟨Z1132,Z4132,Z1132,Z1132⟩,(R u6 Z1924 6),Z2793⟩,⟨⟨Z487,Z3921,Z487,Z487⟩,Z1384,Z2230,Z3095⟩,⟨⟨Z686,Z4002,Z686,Z686⟩,Z1537,Z2398,Z3301⟩,⟨⟨Z907,Z4068,Z907,Z907⟩,Z1722,Z2639,Z3510⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3830,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1174,Z4148,Z1174,Z1174⟩,(R u71 Z1994 71),Z2819⟩,⟨⟨Z528,Z3938,Z528,Z528⟩,Z1410,Z2256,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z735,Z4020,Z735,Z735⟩,Z1572,Z2434,Z3319⟩,⟨⟨Z951,Z4084,Z951,Z951⟩,Z1768,Z2659,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z4104,Z1003,Z1003⟩,Z1822,Z2689⟩,⟨⟨Z368,Z3883,Z368,Z368⟩,(R (R Z1317 u89 89) u122 122),Z2062,Z2880⟩,⟨⟨Z586,Z3968,Z586,Z586⟩,Z1481,Z2335,(R Z3262 u123 123)⟩,⟨⟨Z791,Z4040,Z791,Z791⟩,Z1614,Z2473,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3724,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1095 70),(R Z4120 u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1849,Z2758⟩,⟨⟨Z453,Z3909,Z453,Z453⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u6 Z647 6),Z3988,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1519,(R Z2381 u106 106),Z3279⟩,⟨⟨Z882,Z4056,Z882,Z882⟩,Z1640,(R (R Z2589 u113 113) u122 122),Z3437⟩⟩,⟨⟨⟨Z189,Z3787,Z189,Z189⟩,⟨(R u71 Z1146 71),Z4136,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1950 70),Z2803⟩,⟨⟨Z501,Z3925,Z501,Z501⟩,Z1389,Z2234,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z697 7),Z4007,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1543,Z2410,Z3305⟩,⟨⟨Z924,Z4072,Z924,Z924⟩,(R Z1743 u106 106),(R Z2645 u123 123),Z3531⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3849,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1184,Z4152,Z1184,Z1184⟩,(R Z2005 u101 101),Z2838⟩,⟨⟨Z537,Z3945,Z537,Z537⟩,Z1414,Z2266,Z3158⟩,⟨⟨Z749,Z4024,Z749,Z749⟩,Z1583,Z2446,Z3327⟩,⟨⟨Z973,Z4088,Z973,Z973⟩,Z1775,Z2666,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,Z4108,Z1022,Z1022⟩,Z1826,Z2696⟩,⟨⟨(R u65 Z396 65),Z3895,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),(R u58 Z2137 58),Z2885⟩,⟨⟨Z599,Z3973,Z599,Z599⟩,Z1485,Z2342,Z3267⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4044,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1619,Z2483,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1102 70),Z4124,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u37 Z1866 37),Z2768⟩,⟨⟨Z474,Z3913,Z474,Z474⟩,Z1376,(R (R Z2222 u105 105) u123 123),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u70 Z667 70),(R Z3993 u106 106),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,Z2386,Z3283⟩,⟨⟨Z894,Z4060,Z894,Z894⟩,(R u65 Z1670 65),Z2594,Z3472⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3801,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u71 Z1153 71),Z4140,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1965 7),Z2810⟩,⟨⟨Z513,Z3930,Z513,Z513⟩,Z1395,Z2238,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z720 71),Z4011,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1550,Z2414,Z3309⟩,⟨⟨Z935,Z4076,Z935,Z935⟩,Z1747,Z2650,Z3563⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3861,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1204,Z4156,Z1204,Z1204⟩,Z2019,Z2844⟩,⟨⟨Z552,Z3950,Z552,Z552⟩,Z1419,(R Z2275 u106 106),(R u125 Z3187 125)⟩,⟨⟨Z758,Z4028,Z758,Z758⟩,Z1589,Z2458,Z3335⟩,⟨⟨Z977,Z4092,Z977,Z977⟩,Z1783,Z2676,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1057,Z4112,Z1057,Z1057⟩,Z1834,(R u37 Z2710 37)⟩,⟨⟨Z421,Z3901,Z421,Z421⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2191 u41 41) u59 59),Z2898⟩,⟨⟨Z612,Z3978,Z612,Z612⟩,Z1493,Z2358,Z3271⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4048,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1624,Z2487,Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3760,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1116 7),Z4128,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u37 (R u6 Z1909 6) 37),Z2786⟩,⟨⟨Z480,(R Z3917 u106 106),Z480,Z480⟩,Z1380,Z2226,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u70 Z676 70),Z3998,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1532,Z2390,Z3293⟩,⟨⟨Z900,Z4064,Z900,Z900⟩,Z1696,(R (R Z2618 u49 49) u59 59),Z3491⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3826,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1163,Z4144,Z1163,Z1163⟩,(R u37 (R u7 Z1974 7) 37),Z2814⟩,⟨⟨Z522,Z3934,Z522,Z522⟩,Z1405,Z2242,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z727 71),Z4016,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1565,Z2421,Z3314⟩,⟨⟨Z945,Z4080,Z945,Z945⟩,Z1752,Z2654,Z3575⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3868,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1213,Z4160,Z1213,Z1213⟩,Z2028,Z2857⟩,⟨⟨Z566,(R Z3957 u106 106),Z566,Z566⟩,Z1426,(R u125 Z2305 125),Z3211⟩,⟨⟨Z766,Z4032,Z766,Z766⟩,Z1602,Z2462,Z3352⟩,⟨⟨Z987,Z4096,Z987,Z987⟩,Z1794,Z2681,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,Z4101,Z999,Z999⟩,Z1817,Z2686⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3880,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1307,Z4165,Z1307,Z1307⟩,Z2059,Z2872⟩,⟨⟨Z578,Z3964,Z578,Z578⟩,(R (R Z1451 u25 25) u61 61),Z2331,(R Z3236 u59 59)⟩,⟨⟨Z787,(R Z4037 u106 106),Z787,Z787⟩,Z1611,Z2469,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3719,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1077 6),(R Z4117 u106 106),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1840,Z2755⟩,⟨⟨Z437,Z3906,Z437,Z437⟩,Z1365,Z2203,Z2910⟩,⟨⟨Z633,Z3984,Z633,Z633⟩,Z1513,(R Z2377 u106 106),Z3276⟩,⟨⟨Z870,Z4053,Z870,Z870⟩,Z1636,Z2583,Z3433⟩⟩,⟨⟨⟨Z163,Z3775,Z163,Z163⟩,⟨(R u71 Z1139 71),Z4133,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1944 70),Z2794⟩,⟨⟨Z490,Z3922,Z490,Z490⟩,Z1386,Z2231,Z3096⟩,⟨⟨(R u7 Z688 7),Z4003,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1538,Z2399,Z3302⟩,⟨⟨Z911,Z4069,Z911,Z911⟩,Z1725,(R (R Z2641 u113 113) u123 123),Z3512⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3831,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1176,Z4149,Z1176,Z1176⟩,(R u71 Z2002 71),Z2823⟩,⟨⟨Z529,Z3940,Z529,Z529⟩,Z1411,Z2257,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z739,(R Z4021 u106 106),Z739,Z739⟩,Z1573,Z2435,Z3320⟩,⟨⟨Z957,Z4085,Z957,Z957⟩,Z1769,Z2660,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z4105,Z1004,Z1004⟩,Z1823,Z2690⟩,⟨⟨(R u1 Z370 1),Z3884,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1318 u89 89) u122 122),Z2063,Z2881⟩,⟨⟨Z590,Z3970,Z590,Z590⟩,Z1482,Z2336,Z3264⟩,⟨⟨Z792,Z4041,Z792,Z792⟩,Z1616,Z2474,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3733,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1097 70),(R Z4121 u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1850,Z2760⟩,⟨⟨Z459,Z3910,Z459,Z459⟩,(R Z1373 u123 123),(R (R Z2219 u105 105) u123 123),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u6 Z648 6),Z3990,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1520,Z2382,Z3280⟩,⟨⟨Z886,Z4057,Z886,Z886⟩,(R u1 Z1644 1),(R (R Z2591 u113 113) u122 122),Z3439⟩⟩,⟨⟨⟨Z190,Z3789,Z190,Z190⟩,⟨(R u71 Z1148 71),Z4137,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1952 u101 101),Z2806⟩,⟨⟨Z506,Z3926,Z506,Z506⟩,Z1392,Z2235,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z703 7),Z4008,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1544,Z2411,Z3306⟩,⟨⟨Z926,Z4073,Z926,Z926⟩,(R Z1744 u106 106),(R (R Z2646 u113 113) u123 123),Z3543⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3854,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1187,Z4153,Z1187,Z1187⟩,Z2011,Z2839⟩,⟨⟨Z545,Z3946,Z545,Z545⟩,Z1415,Z2268,(R u58 Z3176 58)⟩,⟨⟨Z751,Z4025,Z751,Z751⟩,Z1584,Z2453,Z3328⟩,⟨⟨Z974,Z4089,Z974,Z974⟩,Z1777,Z2667,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1051 u69 69),Z4109,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1827,Z2698⟩,⟨⟨(R u65 Z399 65),Z3896,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,(R Z2139 u41 41),Z2887⟩,⟨⟨Z607,Z3974,Z607,Z607⟩,Z1486,Z2343,Z3268⟩,⟨⟨(R u65 Z821 65),Z4045,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1620,Z2484,Z3401⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1103 70),Z4125,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u37 Z1869 37),Z2780⟩,⟨⟨Z475,Z3914,Z475,Z475⟩,Z1377,Z2223,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u70 Z670 70),(R Z3994 u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1526,Z2387,Z3284⟩,⟨⟨Z896,Z4061,Z896,Z896⟩,(R (R (R Z1687 u101 101) u105 105) u113 113),Z2613,Z3479⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3803,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1155 71),Z4141,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1967 7),Z2811⟩,⟨⟨Z516,Z3931,Z516,Z516⟩,Z1402,Z2239,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u71 Z721 71),Z4012,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1553,Z2415,Z3310⟩,⟨⟨Z937,Z4077,Z937,Z937⟩,Z1748,Z2651,Z3564⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3862,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1207,Z4157,Z1207,Z1207⟩,Z2022,Z2853⟩,⟨⟨Z553,Z3952,Z553,Z553⟩,Z1420,Z2276,(R u125 Z3188 125)⟩,⟨⟨Z760,Z4029,Z760,Z760⟩,Z1591,Z2459,Z3337⟩,⟨⟨Z978,Z4093,Z978,Z978⟩,Z1784,Z2677,Z3617⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u6 Z1060 6),(R Z4113 u106 106),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1835,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z424,Z3902,Z424,Z424⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2193 u41 41) u59 59),Z2906⟩,⟨⟨Z613,Z3980,Z613,Z613⟩,Z1494,Z2359,Z3272⟩,⟨⟨Z845,Z4049,Z845,Z845⟩,Z1628,Z2541,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3761,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1118 7),Z4129,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u37 (R u6 Z1914 6) 37),Z2790⟩,⟨⟨Z481,(R Z3918 u106 106),Z481,Z481⟩,Z1381,Z2227,(R u58 Z2972 58)⟩,⟨⟨(R u70 Z677 70),Z3999,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,Z2392,Z3295⟩,⟨⟨Z902,Z4065,Z902,Z902⟩,Z1704,(R Z2619 u59 59),Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3827,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1168,Z4145,Z1168,Z1168⟩,(R u7 Z1977 7),Z2815⟩,⟨⟨Z525,Z3935,Z525,Z525⟩,Z1406,Z2243,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u71 Z729 71),Z4017,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1566,Z2425,Z3315⟩,⟨⟨Z947,Z4081,Z947,Z947⟩,Z1754,Z2655,Z3577⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3873,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1269,Z4161,Z1269,Z1269⟩,Z2033,Z2859⟩,⟨⟨Z568,(R Z3958 u106 106),Z568,Z568⟩,Z1428,(R u125 Z2318 125),Z3231⟩,⟨⟨Z769,Z4033,Z769,Z769⟩,Z1604,Z2464,Z3353⟩,⟨⟨Z988,Z4097,Z988,Z988⟩,Z1795,Z2682,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,(R Z4102 u106 106),Z1001,Z1001⟩,Z1820,Z2687⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3881,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1309,Z4166,Z1309,Z1309⟩,Z2060,Z2875⟩,⟨⟨Z579,Z3965,Z579,Z579⟩,(R (R Z1454 u25 25) u61 61),Z2332,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z789,Z4038,Z789,Z789⟩,Z1612,Z2471,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3721,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1079,(R Z4118 u106 106),Z1079,Z1079⟩,Z1847,Z2756⟩,⟨⟨Z442,Z3907,Z442,Z442⟩,(R (R Z1370 u89 89) u123 123),Z2205,Z2911⟩,⟨⟨(R u6 Z635 6),Z3985,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1514,(R Z2378 u106 106),Z3277⟩,⟨⟨Z875,Z4054,Z875,Z875⟩,Z1638,Z2586,Z3434⟩⟩,⟨⟨⟨Z187,Z3784,Z187,Z187⟩,⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1947 70),Z2796⟩,⟨⟨Z493,Z3923,Z493,Z493⟩,Z1387,Z2232,Z3097⟩,⟨⟨(R u7 Z691 7),Z4004,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1540,Z2401,Z3303⟩,⟨⟨Z913,Z4070,Z913,Z913⟩,Z1731,(R (R Z2642 u113 113) u123 123),Z3514⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3832,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1178,Z4150,Z1178,Z1178⟩,(R u71 Z2003 71),Z2833⟩,⟨⟨Z533,Z3941,Z533,Z533⟩,Z1412,Z2258,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z745,Z4022,Z745,Z745⟩,Z1581,Z2444,Z3321⟩,⟨⟨Z968,Z4086,Z968,Z968⟩,Z1772,Z2663,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1013,Z4106,Z1013,Z1013⟩,Z1824,Z2691⟩,⟨⟨(R u1 Z379 1),Z3885,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1319 u89 89) u122 122),Z2135,Z2883⟩,⟨⟨Z593,Z3971,Z593,Z593⟩,Z1483,Z2340,Z3265⟩,⟨⟨(R u1 Z795 1),Z4042,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1617,Z2479,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1099 70),(R Z4122 u106 106),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1851,Z2764⟩,⟨⟨(R Z469 u106 106),Z3911,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u70 Z661 70),Z3991,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1522,Z2383,Z3281⟩,⟨⟨Z889,Z4058,Z889,Z889⟩,(R u37 (R u1 Z1647 1) 37),(R (R Z2592 u113 113) u122 122),Z3469⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3791,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z1150 71),Z4138,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1958,Z2807⟩,⟨⟨Z510,Z3927,Z510,Z510⟩,Z1393,Z2236,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4009,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1547,Z2412,Z3307⟩,⟨⟨Z929,Z4074,Z929,Z929⟩,(R Z1745 u106 106),Z2647,Z3545⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3858,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1194,Z4154,Z1194,Z1194⟩,Z2016,Z2840⟩,⟨⟨Z550,Z3947,Z550,Z550⟩,Z1416,Z2269,(R Z3182 u61 61)⟩,⟨⟨Z752,Z4026,Z752,Z752⟩,Z1586,Z2455,Z3331⟩,⟨⟨Z975,Z4090,Z975,Z975⟩,Z1778,Z2674,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1053 u69 69),Z4110,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1828,Z2700⟩,⟨⟨(R u65 Z405 65),Z3899,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1330,Z2170,Z2888⟩,⟨⟨Z609,Z3975,Z609,Z609⟩,Z1487,Z2345,Z3269⟩,⟨⟨(R u65 Z824 65),Z4046,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1622,Z2485,Z3403⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3758,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z4126,Z1105,Z1105⟩,(R u37 (R Z1875 u5 5) 37),Z2784⟩,⟨⟨Z477,Z3915,Z477,Z477⟩,Z1378,Z2224,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u70 Z673 70),Z3995,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1528,Z2388,Z3291⟩,⟨⟨Z898,Z4062,Z898,Z898⟩,Z1693,(R (R Z2615 u49 49) u59 59),Z3488⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3805,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1156 71),Z4142,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1968 7),Z2812⟩,⟨⟨Z519,Z3932,Z519,Z519⟩,Z1403,Z2240,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u71 Z723 71),Z4014,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1558,Z2419,Z3312⟩,⟨⟨Z939,Z4078,Z939,Z939⟩,Z1749,Z2652,Z3572⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3863,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,Z2023,Z2854⟩,⟨⟨Z556,Z3954,Z556,Z556⟩,Z1421,(R u37 Z2285 37),Z3199⟩,⟨⟨Z761,Z4030,Z761,Z761⟩,Z1595,Z2460,Z3339⟩,⟨⟨Z979,Z4094,Z979,Z979⟩,Z1786,Z2678,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3712,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1069 6),(R Z4114 u106 106),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,(R (R Z2749 u101 101) u113 113)⟩,⟨⟨Z425,Z3903,Z425,Z425⟩,(R Z1347 u59 59),(R (R Z2194 u41 41) u59 59),Z2907⟩,⟨⟨Z618,Z3981,Z618,Z618⟩,Z1507,Z2369,Z3273⟩,⟨⟨Z847,Z4050,Z847,Z847⟩,Z1629,(R Z2564 u49 49),Z3422⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R u7 Z1120 7),Z4130,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1918 6),Z2791⟩,⟨⟨Z484,Z3919,Z484,Z484⟩,Z1382,Z2228,Z3052⟩,⟨⟨(R u70 Z679 70),Z4000,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1535,Z2394,Z3296⟩,⟨⟨Z903,(R Z4066 u106 106),Z903,Z903⟩,Z1707,Z2627,Z3508⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3828,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1170,Z4146,Z1170,Z1170⟩,(R u71 Z1991 71),Z2817⟩,⟨⟨Z526,Z3936,Z526,Z526⟩,Z1407,Z2254,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u71 Z730 71),Z4018,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1567,Z2432,Z3317⟩,⟨⟨Z948,Z4082,Z948,Z948⟩,Z1760,Z2656,Z3578⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3874,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u58 Z1289 58),Z4162,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z2035,Z2862⟩,⟨⟨Z569,Z3959,Z569,Z569⟩,Z1431,(R (R Z2324 u101 101) u105 105),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z781,Z4034,Z781,Z781⟩,Z1607,Z2466,Z3372⟩,⟨⟨Z990,Z4098,Z990,Z990⟩,Z1798,Z2683,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,Z4103,Z1002,Z1002⟩,Z1821,Z2688⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3882,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,Z2061,Z2878⟩,⟨⟨Z580,Z3966,Z580,Z580⟩,(R Z1475 u89 89),Z2333,Z3246⟩,⟨⟨Z790,Z4039,Z790,Z790⟩,Z1613,Z2472,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3722,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1089 70),(R Z4119 u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1848,Z2757⟩,⟨⟨Z450,Z3908,Z450,Z450⟩,(R (R Z1371 u89 89) u123 123),Z2214,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u6 Z641 6),Z3986,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1518,(R Z2380 u106 106),Z3278⟩,⟨⟨Z880,Z4055,Z880,Z880⟩,Z1639,(R (R Z2588 u113 113) u122 122),Z3436⟩⟩,⟨⟨⟨Z188,Z3786,Z188,Z188⟩,⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1949 70),Z2797⟩,⟨⟨Z500,Z3924,Z500,Z500⟩,Z1388,Z2233,Z3098⟩,⟨⟨(R u7 Z694 7),Z4006,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1541,Z2409,Z3304⟩,⟨⟨Z916,Z4071,Z916,Z916⟩,(R Z1741 u106 106),(R (R Z2644 u113 113) u123 123),Z3515⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3847,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1181,Z4151,Z1181,Z1181⟩,(R u71 Z2004 71),Z2837⟩,⟨⟨Z534,Z3944,Z534,Z534⟩,Z1413,Z2259,(R u125 Z3155 125)⟩,⟨⟨Z746,Z4023,Z746,Z746⟩,Z1582,Z2445,Z3322⟩,⟨⟨Z972,Z4087,Z972,Z972⟩,Z1774,Z2665,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,Z4107,Z1019,Z1019⟩,Z1825,Z2693⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3886,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1320 u89 89) u122 122),(R u58 Z2136 58),Z2884⟩,⟨⟨Z596,Z3972,Z596,Z596⟩,Z1484,Z2341,Z3266⟩,⟨⟨(R u1 Z804 1),Z4043,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1618,Z2482,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1100 70),Z4123,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u37 Z1860 37),Z2767⟩,⟨⟨(R Z472 u106 106),Z3912,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1375,(R Z2221 u123 123),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u70 Z664 70),Z3992,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1523,Z2385,Z3282⟩,⟨⟨Z892,Z4059,Z892,Z892⟩,(R u37 (R u1 Z1653 1) 37),(R Z2593 u122 122),Z3470⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3792,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u71 Z1152 71),Z4139,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u37 (R u7 Z1962 7) 37),Z2808⟩,⟨⟨Z512,Z3928,Z512,Z512⟩,Z1394,Z2237,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4010,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1549,Z2413,Z3308⟩,⟨⟨Z933,Z4075,Z933,Z933⟩,Z1746,Z2648,Z3546⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3860,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1200,Z4155,Z1200,Z1200⟩,Z2017,Z2843⟩,⟨⟨Z551,Z3948,Z551,Z551⟩,Z1417,(R Z2271 u106 106),(R u125 Z3186 125)⟩,⟨⟨Z755,Z4027,Z755,Z755⟩,Z1587,Z2456,Z3333⟩,⟨⟨Z976,(R Z4091 u106 106),Z976,Z976⟩,Z1780,Z2675,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3707,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1054 u69 69),Z4111,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1830,(R u37 Z2703 37)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3900,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1344 u25 25) u59 59),Z2177,Z2891⟩,⟨⟨Z610,Z3976,Z610,Z610⟩,Z1492,Z2357,Z3270⟩,⟨⟨(R u65 Z830 65),Z4047,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1623,Z2486,Z3405⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,Z4127,Z1110,Z1110⟩,Z1905,Z2785⟩,⟨⟨Z478,Z3916,Z478,Z478⟩,Z1379,Z2225,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u70 Z674 70),Z3996,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1531,Z2389,Z3292⟩,⟨⟨Z899,Z4063,Z899,Z899⟩,Z1695,(R (R Z2616 u49 49) u59 59),Z3489⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3823,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1158,Z4143,Z1158,Z1158⟩,(R u37 (R u7 Z1971 7) 37),Z2813⟩,⟨⟨Z521,Z3933,Z521,Z521⟩,Z1404,Z2241,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 Z726 71),Z4015,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1561,Z2420,Z3313⟩,⟨⟨Z942,(R Z4079 u106 106),Z942,Z942⟩,Z1751,Z2653,Z3574⟩⟩,⟨⟨⟨Z315,Z3866,Z315,Z315⟩,⟨Z1212,Z4159,Z1212,Z1212⟩,Z2025,Z2856⟩,⟨⟨Z557,Z3956,Z557,Z557⟩,Z1422,(R (R Z2299 u41 41) u61 61),(R Z3210 u122 122)⟩,⟨⟨Z763,Z4031,Z763,Z763⟩,Z1597,Z2461,Z3341⟩,⟨⟨Z981,Z4095,Z981,Z981⟩,Z1789,Z2679,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3716,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1073 6),(R Z4115 u106 106),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1837,Z2753⟩,⟨⟨Z428,Z3904,Z428,Z428⟩,Z1354,(R Z2195 u59 59),Z2908⟩,⟨⟨Z619,Z3982,Z619,Z619⟩,Z1508,Z2371,Z3274⟩,⟨⟨Z858,Z4051,Z858,Z858⟩,Z1634,Z2579,Z3425⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨(R u7 Z1122 7),Z4131,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1923 6),Z2792⟩,⟨⟨Z486,Z3920,Z486,Z486⟩,Z1383,Z2229,(R Z3077 u59 59)⟩,⟨⟨Z682,Z4001,Z682,Z682⟩,Z1536,Z2396,Z3297⟩,⟨⟨Z905,Z4067,Z905,Z905⟩,Z1718,Z2630,Z3509⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3829,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1172,Z4147,Z1172,Z1172⟩,(R u71 Z1993 71),Z2818⟩,⟨⟨Z527,Z3937,Z527,Z527⟩,Z1408,Z2255,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u71 Z732 71),Z4019,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1571,Z2433,Z3318⟩,⟨⟨Z950,Z4083,Z950,Z950⟩,Z1763,Z2657,Z3579⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3875,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1290 u25 25),Z4163,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z2051,Z2867⟩,⟨⟨Z574,Z3960,Z574,Z574⟩,(R Z1449 u25 25),Z2329,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z784,Z4035,Z784,Z784⟩,Z1609,Z2467,Z3373⟩,⟨⟨Z994,Z4099,Z994,Z994⟩,Z1799,Z2684,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095404 ok1095404)
