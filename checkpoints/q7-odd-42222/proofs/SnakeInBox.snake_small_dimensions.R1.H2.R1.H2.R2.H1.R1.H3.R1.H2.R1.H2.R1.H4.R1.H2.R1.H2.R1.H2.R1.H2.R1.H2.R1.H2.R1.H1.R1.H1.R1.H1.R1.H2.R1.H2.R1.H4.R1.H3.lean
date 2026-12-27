import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (lf 106113677893777) (lf 12550774941) (lf 1859683)) (node (node (lf 9887797121270329483268) (lf 12214919222) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100617059377319) (lf 811075) (lf 130307430383788)) (node (node (lf 1946329093) (lf 13892911144) (lf 1946329093) (lf 1946329093)) (lf 4228243495) (lf 909391) (lf 3187075)) (node (node (lf 10404369013426501148690) (lf 12885549120) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 169328347742228) (lf 15101272217) (lf 3457321))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (lf 11208532131) (lf 1135009372759752860) (lf 59930162274341)) (node (node (lf 1302663) (lf 16643981319) (lf 1302663) (lf 1302663)) (lf 10920688686960707141640) (lf 15503909063) (lf 974899)) (node (node (lf 47832447000599) (lf 117659287601196) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622121) (lf 679955) (lf 3227913)) (node (node (lf 14832345237) (lf 16643981379) (lf 14832345237) (lf 14832345237)) (lf 105015777091751) (lf 8389369947) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3211639) (lf 13221666949) (lf 13221666949)) (lf 55528894341157) (lf 106115691372703) (lf 8121016421)) (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (lf 32438613270563) (lf 630851) (lf 7986798647)) (node (node (lf 7896026205551422750854) (lf 125356405981236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766673) (lf 1531274456746983444) (lf 3227927)) (node (node (lf 10671579287) (lf 123159664394326) (lf 10671579287) (lf 10671579287)) (lf 106115288719513) (lf 139103053766813) (lf 3440961))) (node (node (node (lf 9739988966106397196292) (lf 3441021) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125906229502117) (lf 175926223028272) (lf 7315742765)) (node (node (lf 14161240211) (lf 13892812828) (lf 14161240211) (lf 14161240211)) (lf 1417261) (lf 6241755205) (lf 13946297033705294348346)) (node (node (lf 119307280507017) (lf 138550679928886) (lf 119307280507017) (lf 119307280507017)) (lf 12550840499) (lf 8120901719) (lf 3178785)) (node (node (lf 53330676293661) (lf 138553901154406) (lf 53330676293661) (lf 53330676293661)) (lf 9150449853405433495704) (lf 53332690051105) (lf 3293515)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (lf 123705863905425) (lf 12953493661) (lf 7181492323)) (node (node (lf 112711552966797) (lf 12886007872) (lf 112711552966797) (lf 112711552966797)) (lf 127005875298467) (lf 1859779) (lf 13503516619794991923246)) (node (node (lf 99516071190675) (lf 126455112319016) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 1712209) (lf 3260675)) (node (node (lf 102815008776339) (lf 125357211287616) (lf 102815008776339) (lf 102815008776339)) (lf 12148056213) (lf 8255152219) (lf 3260715))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (lf 8338730055520019054755) (lf 35738356244511) (lf 129757741858980)) (node (node (lf 1187857) (lf 2080775) (lf 1187857) (lf 1187857)) (lf 101716168335497) (lf 13356277897) (lf 811091)) (node (node (lf 84023517438318590189256710) (lf 136350985551916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 26941055115281) (lf 14430134419) (lf 3244301)) (node (node (lf 2214846487) (lf 2080835) (lf 2214846487) (lf 2214846487)) (lf 100617327796375) (lf 8389402717) (lf 3506487))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (lf 99517145063587) (lf 105015911309487) (lf 991333)) (node (node (lf 14027202705) (lf 136349643374616) (lf 14027202705) (lf 14027202705)) (lf 58827026554915) (lf 876611) (lf 206716307161176)) (node (node (lf 48929945346069) (lf 17047126068) (lf 48929945346069) (lf 48929945346069)) (lf 864788446912544912) (lf 103367511432038939215151126) (lf 3408153)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 139103053652125) (lf 3547567))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 92919001325701) (lf 92919001325701)) (lf 8412490009117514285188) (lf 175926222913568) (lf 8389501029)) (node (node (lf 29138736029715) (lf 126454307012636) (lf 29138736029715) (lf 29138736029715)) (lf 11068532859376786292772) (lf 6241755149) (lf 208915598884972)) (node (node (lf 7969714099905612644488) (lf 13087752250) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282388643) (lf 66526426882073) (lf 3359011)) (node (node (lf 53330676293649) (lf 17047715964) (lf 53330676293649) (lf 53330676293649)) (lf 11585104751532957909034) (lf 106389051217826615441096736) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (lf 8265006124671490523280) (lf 16980123805) (lf 15369789603)) (node (node (lf 647185) (lf 1695879) (lf 647185) (lf 647185)) (lf 8486322024707295297670) (lf 11953940561512599404548) (lf 7449747505)) (node (node (lf 702645114753925252) (lf 98967589650476) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819226795) (lf 15101206733) (lf 3350935)) (node (node (lf 1286173) (lf 17047224384) (lf 1286173) (lf 1286173)) (lf 34638307581975) (lf 8255135771) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (lf 55528088969251) (lf 34638576148511) (lf 129757741613220)) (node (node (lf 2214731785) (lf 94568200896536) (lf 2214731785) (lf 2214731785)) (lf 792726454291169416) (lf 14564335813) (lf 1859795)) (node (node (lf 118207768879251) (lf 102266661453876) (lf 118207768879251) (lf 118207768879251)) (lf 35737416572945) (lf 6241804309) (lf 3244303)) (node (node (lf 4228112411) (lf 15034081376) (lf 4228112411) (lf 4228112411)) (lf 828762948696850582) (lf 68725987057693) (lf 3440955))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (lf 125906229436579) (lf 140200551866527) (lf 1621361843396968488)) (node (node (lf 5570207763) (lf 94568469331996) (lf 5570207763) (lf 5570207763)) (lf 10994736874783114616866) (lf 1794253) (lf 16711876792)) (node (node (lf 10330573015638421454868) (lf 13087719478) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3959857203) (lf 119311441649815) (lf 3195163)) (node (node (lf 35736342749209) (lf 136354475212896) (lf 35736342749209) (lf 35736342749209)) (lf 101716973658265) (lf 1135028616763637916) (lf 3342661))) (node (node (node (lf 10268844169) (lf 10470088732) (lf 10268844169) (lf 10268844169)) (lf 30239724216359) (lf 106115691389105) (lf 7315497005)) (node (node (lf 3556941843) (lf 94569274638376) (lf 3556941843) (lf 3556941843)) (lf 15906218149) (lf 15906513101) (lf 16980484317)) (node (node (lf 7969822190145161560200) (lf 123157785346106) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 6863008549520194945170) (lf 66526963769369) (lf 3195173)) (node (lf 106113677910173) (lf 855786745484361882) (lf 123709890961617) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 6644080675) (lf 16979959965) (lf 6778806341)) (node (node (lf 9961593105864873607174) (lf 15033491552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 2751782949) (lf 125907840311429) (lf 1657385143260282928)) (node (node (lf 30238247673875) (lf 11543273516) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 1008921229322190992) (lf 3514795)) (node (node (lf 10477894764999764770828) (lf 15033172035) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 11437512784544503578646) (lf 1810525) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 106115691405487) (lf 130857387704518)) (node (node (lf 5436088337) (lf 105563317338136) (lf 5436088337) (lf 5436088337)) (lf 1400875) (lf 118760544960648) (lf 8121147495)) (node (node (lf 118209782145171) (lf 12080242740) (lf 118209782145171) (lf 118209782145171)) (lf 97318524526761) (lf 1531274456747098180) (lf 3358995)) (node (node (lf 6375858207) (lf 16912449615) (lf 6375858207) (lf 6375858207)) (lf 101717107974313) (lf 68725718491165) (lf 3277119))) (node (node (node (lf 1122313) (lf 3342715) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 9371810785588751483038) (lf 7181459499)) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (lf 102815948431523) (lf 1679437) (lf 8389615707)) (node (node (lf 101715094462613) (lf 123157516910646) (lf 101715094462613) (lf 101715094462613)) (lf 3691405347) (lf 118761685827734) (lf 3391773)) (node (node (lf 35736342732825) (lf 136354743648356) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184553) (lf 12913153249393756454942) (lf 3162443))) (node (node (node (lf 24740957921293) (lf 11543830572) (lf 24740957921293) (lf 24740957921293)) (lf 88859811084653856798556166) (lf 869299194036617376) (lf 139104127590605)) (node (node (lf 29138736029701) (lf 105564391079976) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 14832738445) (lf 2089150)) (node (node (lf 50031738724379) (lf 138550948364346) (lf 50031738724379) (lf 50031738724379)) (lf 169328347856932) (lf 16711885015) (lf 3227943)) (node (lf 123708011454623) (lf 16980123835) (lf 123709823844512) (lf 3490135))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 286725) (lf 286725)) (lf 123705863938193) (lf 16980074669) (lf 6913040483)) (node (node (lf 86321394720901) (lf 12482723847) (lf 86321394720901) (lf 86321394720901)) (lf 127005338443943) (lf 1614019) (lf 138554371571884)) (node (node (lf 3557007381) (lf 117659019165736) (lf 3557007381) (lf 3557007381)) (lf 7449600047) (lf 1712335) (lf 3195139)) (node (node (lf 102814874558611) (lf 13893107776) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740197) (lf 136904298930329) (lf 3522857))) (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (lf 15235063971) (lf 1564735) (lf 13134568224772871192612)) (node (node (lf 1433735) (lf 16644104312) (lf 1433735) (lf 1433735)) (lf 92919941079177) (lf 8486466157489704943750) (lf 1007715)) (node (node (lf 47832446984211) (lf 123156845821996) (lf 47832446984211) (lf 47832446984211)) (lf 3288719401) (lf 6107619411) (lf 3326217)) (node (node (lf 8117288054694580748428) (lf 16644595832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015777091735) (lf 6241869853) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3228023) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 140200686117047) (lf 991335)) (node (node (lf 14026940553) (lf 123155503644696) (lf 14026940553) (lf 14026940553)) (lf 58826892337187) (lf 745551) (lf 7986667575)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (lf 106114751733905) (lf 1761367) (lf 3277079)) (node (node (lf 12819095707) (lf 125358687682646) (lf 12819095707) (lf 12819095707)) (lf 136902151184567) (lf 139103322218701) (lf 3473729))) (node (node (node (lf 9740061023700435124228) (lf 3473789) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125905692565637) (lf 175926223028256) (lf 68726792478821)) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59926672416811) (lf 7315497029) (lf 2072701)) (node (node (lf 88520954912905) (lf 17047142454) (lf 88520954912905) (lf 88520954912905)) (lf 12148170915) (lf 5973401625) (lf 3244321)) (node (node (lf 35736342700049) (lf 17047535718) (lf 35736342700049) (lf 35736342700049)) (lf 1531963) (lf 53332689952801) (lf 3342667)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 16980123829) (lf 6913024035)) (node (node (lf 918828892453707908) (lf 1105987) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005875364007) (lf 1613893) (lf 140203773452463)) (node (node (lf 86321931657349) (lf 136350717116456) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 6510223437) (lf 3285391)) (node (node (lf 120409073901723) (lf 126456722931776) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 6241869851) (lf 3309867))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1409392645) (lf 1409392645)) (lf 1351717) (lf 35738356211759) (lf 1062975421309026468)) (node (node (lf 1140957193) (lf 2080903) (lf 1140957193) (lf 1140957193)) (lf 97318121808009) (lf 14564335815) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 138550008840236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3288703017) (lf 14698569875) (lf 3326221)) (node (node (lf 4228128799) (lf 2080963) (lf 4228128799) (lf 4228128799)) (lf 105015642742935) (lf 6510321693) (lf 3522871))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (lf 125905424130211) (lf 105015911309471) (lf 827433)) (node (node (lf 7674638256168252833928) (lf 138548666662936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831894059) (lf 876635) (lf 2040024)) (node (node (lf 18143619768329) (lf 102266795671606) (lf 18143619768329) (lf 18143619768329)) (lf 864788446778294416) (lf 103367511405016791359471638) (lf 3424537)) (node (node (lf 18144022470681) (lf 17047404630) (lf 18144022470681) (lf 18144022470681)) (lf 106115288703145) (lf 1135030266232520908) (lf 3178821))) (node (node (node (lf 10268778629) (lf 10200743943) (lf 10268778629) (lf 10268778629)) (lf 8412526040113556504708) (lf 12953575609) (lf 7315693613)) (node (node (lf 1677893651) (lf 136349911810076) (lf 1677893651) (lf 1677893651)) (lf 11068532859376786292748) (lf 7315496973) (lf 208915598884956)) (node (node (lf 7969822190145161576596) (lf 12482895930) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12282388627) (lf 8120967257) (lf 3391779)) (node (lf 87046200935750735069642768) (lf 11585104751532957909018) (lf 12986944728738600517664) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 12148121757) (lf 15504007331)) (node (node (lf 385055) (lf 14362001415) (lf 385055) (lf 385055)) (lf 1384489) (lf 15369609413) (lf 893009)) (node (node (lf 810733704834072708) (lf 100067101294636) (lf 810733704834072708) (lf 810733704834072708)) (lf 12819226791) (lf 14027432081) (lf 3416479)) (node (node (lf 18143888236557) (lf 1597519) (lf 18143888236557) (lf 18143888236557)) (lf 65425170161687) (lf 14832853203) (lf 3522861))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (lf 29140078338083) (lf 11732417495893935505438) (lf 1892455)) (node (node (lf 3288473609) (lf 98966247473176) (lf 3288473609) (lf 3288473609)) (lf 828755251310133384) (lf 118761216065732) (lf 1859763)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 4362477609) (lf 5570600981) (lf 3260687)) (node (node (lf 6375596059) (lf 15301640271) (lf 6375596059) (lf 6375596059)) (lf 855785096552431766) (lf 8389369933) (lf 3473723))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (lf 99517413531813) (lf 140200551833775) (lf 7315742819)) (node (node (lf 1812127763) (lf 98966515908636) (lf 1812127763) (lf 1812127763)) (lf 10994736881380318601250) (lf 1794255) (lf 16711876792)) (node (node (lf 10330573011789929414664) (lf 12214460470) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3557187619) (lf 118761685926086) (lf 3244315)) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280873) (lf 1135030266232406172) (lf 3211591))) (node (node (node (lf 11342585993) (lf 11274616839) (lf 11342585993) (lf 11342585993)) (lf 56628540153895) (lf 12953526449) (lf 68726792429645)) (node (node (lf 15944596496389) (lf 98967321215016) (lf 15944596496389) (lf 15944596496389)) (lf 15906218125) (lf 14832738501) (lf 16980476124)) (node (node (lf 1269787) (lf 125356808634426) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 15101272279) (lf 3227941)) (node (lf 123705863954589) (lf 12953542837) (lf 123709890896033) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (lf 2886000675) (lf 864793395117523100) (lf 7315693637)) (node (node (lf 1187975) (lf 15301640199) (lf 1187975) (lf 1187975)) (lf 3288670247) (lf 1026932878448541828) (lf 1007735)) (node (node (lf 47830433718291) (lf 13087637548) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 1728595) (lf 3547567)) (node (node (lf 10478164982626875818004) (lf 15033983072) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11437512780695877238806) (lf 6510321755) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 106115691405471) (lf 130857387704486)) (node (node (lf 5436219409) (lf 10201096216) (lf 5436219409) (lf 5436219409)) (lf 25841543503907) (lf 118761216065672) (lf 8121147479)) (node (node (lf 118209782210711) (lf 13893009460) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783081) (lf 1531274456747098132) (lf 3490067)) (node (node (lf 86441664369572614550798358) (lf 16913129596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101717107974297) (lf 105181121531399715726917660) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 13745036271621) (lf 13745036271621)) (lf 125906229469349) (lf 1581121) (lf 109412288176133265261609002)) (node (node (lf 12013723795) (lf 10469531676) (lf 12013723795) (lf 12013723795)) (lf 95669055742114) (lf 5436448837) (lf 8389615675)) (node (node (lf 119307280507029) (lf 125356540198966) (lf 119307280507029) (lf 119307280507029)) (lf 3691405331) (lf 118211594469526) (lf 3490077)) (node (node (lf 53328528777241) (lf 138553766936676) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184537) (lf 12913148743045081579550) (lf 3195211))) (node (node (node (lf 24740957888517) (lf 12080021511) (lf 24740957888517) (lf 24740957888517)) (lf 96218610196643) (lf 565315) (lf 139104127590573)) (node (node (lf 1677893637) (lf 11274838056) (lf 1677893637) (lf 1677893637)) (lf 4228259887) (lf 663631) (lf 17114710206)) (node (node (lf 50031738740763) (lf 17047175226) (lf 50031738740763) (lf 50031738740763)) (lf 169328347856916) (lf 14564384921) (lf 3309863)) (node (lf 88521223381137) (lf 12550840493) (lf 123709823778976) (lf 3539287))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (lf 123708011454621) (lf 16980074653) (lf 7181475939)) (node (node (lf 95118293082253) (lf 12483354682) (lf 95118293082253) (lf 95118293082253)) (lf 127005875314855) (lf 1630403) (lf 1957999)) (node (node (lf 3556941829) (lf 123156577386536) (lf 3556941829) (lf 3556941829)) (lf 91277957943850287122169894) (lf 1695943) (lf 3227907)) (node (node (lf 120407060603027) (lf 117660629778496) (lf 120407060603027) (lf 120407060603027)) (lf 12416622757) (lf 16711884953) (lf 3195179))) (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (lf 11476983971) (lf 35738356244535) (lf 130307497435301)) (node (node (lf 1433759) (lf 16912449543) (lf 1433759) (lf 1433759)) (lf 101716705222823) (lf 14027382981) (lf 1007699)) (node (node (lf 47832447049751) (lf 125355869110316) (lf 47832447049751) (lf 47832447049751)) (lf 4362477615) (lf 5839151123) (lf 3178765)) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (lf 105015642841255) (lf 68725718605853) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 140200686117039) (lf 843817)) (node (node (lf 11879587985) (lf 125354526933016) (lf 11879587985) (lf 11879587985)) (lf 58827831877675) (lf 876623) (lf 13798705064517816729654)) (node (node (lf 18143619768341) (lf 136351522422836) (lf 18143619768341) (lf 18143619768341)) (lf 864788446912544936) (lf 103367511432038939215151174) (lf 3326231)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 101717107875993) (lf 123709890863261) (lf 3506497))) (node (node (node (lf 84122371432581) (lf 3506557) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436549) (lf 1441187619047604256) (lf 59930565189677)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (lf 59926403964965) (lf 5167947789) (lf 68727732019293)) (node (node (lf 119309428072601) (lf 105565599039546) (lf 119309428072601) (lf 119309428072601)) (lf 12148170899) (lf 66526963769431) (lf 3277089)) (node (node (lf 53328528744465) (lf 138555109113976) (lf 53328528744465) (lf 53328528744465)) (lf 34638576050203) (lf 53332287299617) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 12953428125) (lf 106993846205060452603936802)) (node (node (lf 253969) (lf 1597575) (lf 253969) (lf 253969)) (lf 6715398561535624495238) (lf 6778626117) (lf 131407076245678)) (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 6510223377) (lf 3293443)) (node (node (lf 837756402579759250) (lf 136352327729216) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 6376087635) (lf 3391789))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (lf 24741763391523) (lf 35738356211743) (lf 125909249589412)) (node (node (lf 2214731789) (lf 85772107743256) (lf 2214731789) (lf 2214731789)) (lf 6789194545579406164104) (lf 14027382921) (lf 679987)) (node (node (lf 87421443301523) (lf 17047060524) (lf 87421443301523) (lf 87421443301523)) (lf 35737416605713) (lf 981902380672499858) (lf 3162383)) (node (node (lf 6375612447) (lf 14362001487) (lf 6375612447) (lf 6375612447)) (lf 855785096552530086) (lf 68725987057741) (lf 3359035))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (lf 99517413499043) (lf 140200551866551) (lf 8120999977)) (node (node (lf 1204243) (lf 17046896664) (lf 1204243) (lf 1204243)) (lf 58827831861283) (lf 12175328519692063703106) (lf 2039992)) (node (node (lf 10330320810210796666888) (lf 105565330604086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1466419) (lf 103367511432038939215052822) (lf 3490073)) (node (node (lf 35736342749213) (lf 125359358771296) (lf 35736342749213) (lf 35736342749213)) (lf 106115288703129) (lf 1008927827197264028) (lf 3195205))) (node (node (node (lf 11342520453) (lf 10201653272) (lf 11342520453) (lf 11342520453)) (lf 1368103) (lf 12953575601) (lf 8389501005)) (node (node (lf 29139004465171) (lf 138548935098396) (lf 29139004465171) (lf 29139004465171)) (lf 11068532859376786243596) (lf 14027432133) (lf 1711436586065690716)) (node (node (lf 7969822186296669536392) (lf 13893058618) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824099) (lf 6510288921) (lf 3457315)) (node (lf 87046201075363972919820304) (lf 11585104751532957843482) (lf 12986944728738332016672) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 2617548835) (lf 16980025517) (lf 1876069)) (node (node (lf 647199) (lf 14362402902) (lf 647199) (lf 647199)) (lf 26940786663461) (lf 13758931077) (lf 892977)) (node (node (lf 1237015) (lf 102266124582956) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 123709085556881) (lf 3449251)) (node (node (lf 18143888187405) (lf 14362001475) (lf 18143888187405) (lf 18143888187405)) (lf 11437260579116744491030) (lf 14698569883) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (lf 55528357404707) (lf 11732412989545260630046) (lf 7449927751)) (node (node (lf 5435957257) (lf 100065759117336) (lf 5435957257) (lf 5435957257)) (lf 828759099802173576) (lf 972891882010476680) (lf 1728691)) (node (node (lf 118208171548823) (lf 12080144436) (lf 118208171548823) (lf 118208171548823)) (lf 3288670225) (lf 6241853509) (lf 3293455)) (node (node (lf 4228112407) (lf 16643981391) (lf 4228112407) (lf 4228112407)) (lf 855784546461073558) (lf 6241755165) (lf 3522875))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 95119098552453) (lf 140200551833759) (lf 7315742763)) (node (node (lf 82814444134824463330082835) (lf 100066027552796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 96218878664867) (lf 1794243) (lf 16711876792)) (node (node (lf 10330573015638421454856) (lf 13893025846) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3557187603) (lf 118761685926038) (lf 3277083)) (node (node (lf 53330676293663) (lf 17047486560) (lf 53330676293663) (lf 53330676293663)) (lf 136901614280857) (lf 53332690034775) (lf 3227975))) (node (node (node (lf 11342651529) (lf 11275395112) (lf 11342651529) (lf 11342651529)) (lf 30239724199971) (lf 12953526433) (lf 68726792429613)) (node (node (lf 29139004497941) (lf 100066832859176) (lf 29139004497941) (lf 29139004497941)) (lf 8707655931444491223180) (lf 15906480325) (lf 2089198)) (node (node (lf 32437673631771) (lf 126456320278586) (lf 32437673631771) (lf 32437673631771)) (lf 29140480991253) (lf 136904298930391) (lf 3162407)) (node (lf 106113677910169) (lf 12953542829) (lf 123709823844560) (lf 3424599)))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (lf 6644129827) (lf 1135012671697354924) (lf 7315693605)) (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (lf 2751782921) (lf 1630279) (lf 974947)) (node (node (lf 30238650343447) (lf 11543371820) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622125) (lf 712787) (lf 3178761)) (node (node (lf 10478164982626875768844) (lf 15301640259) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11437512784544503480342) (lf 68725987057755) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 140200686117051) (lf 127008761233574)) (node (node (lf 11879456909) (lf 13087473688) (lf 11879456909) (lf 11879456909)) (lf 32438747504683) (lf 118761216049288) (lf 8121147447)) (node (node (lf 6715326495144419672198) (lf 117659824472116) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766697) (lf 1531272257321074708) (lf 3162391)) (node (node (lf 10805829783) (lf 2080847) (lf 10805829783) (lf 10805829783)) (lf 136901614297269) (lf 139103322218715) (lf 3375425))) (node (node (node (lf 22541666164741) (lf 3391869) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130181) (lf 35738356162593) (lf 1941613)) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (lf 102266259734699) (lf 7315529805) (lf 8255266875)) (node (node (lf 88520954929289) (lf 126456051843126) (lf 88520954929289) (lf 88520954929289)) (lf 3959840803) (lf 1777753) (lf 3522845)) (node (node (lf 35736342732817) (lf 17047519332) (lf 35736342732817) (lf 35736342732817)) (lf 136901614182553) (lf 1843297) (lf 3244363))) (node (node (node (lf 42334217805837) (lf 12080701492) (lf 42334217805837) (lf 42334217805837)) (lf 100616656707747) (lf 581699) (lf 130307497500845)) (node (node (lf 3556974613) (lf 13087604776) (lf 3556974613) (lf 3556974613)) (lf 3154468903) (lf 647239) (lf 17114710206)) (node (node (lf 10404368998033204142098) (lf 12885450816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387137825643986964) (lf 136903762043033) (lf 3408169)) (node (lf 106113677893785) (lf 12550840477) (lf 123709555343520) (lf 3277149))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 106113677861009) (lf 12953493677) (lf 6778806307)) (node (node (lf 95118293049477) (lf 12885426183) (lf 95118293049477) (lf 95118293049477)) (lf 100617059360931) (lf 1728707) (lf 7449960495)) (node (node (lf 86321931657363) (lf 125355600674856) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 1958095) (lf 3252619)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (lf 12416622741) (lf 1794139) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 12013854883) (lf 35738356244527) (lf 129757741859012)) (node (node (lf 927837191354318982) (lf 16912539772) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318121824393) (lf 14564253893) (lf 1007667)) (node (node (lf 84022336846697872777953286) (lf 126455380754476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416605737) (lf 14698602707) (lf 3195149)) (node (node (lf 2214846491) (lf 16913031292) (lf 2214846491) (lf 2214846491)) (lf 105015642841239) (lf 6510321741) (lf 3424567))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (lf 95119098552483) (lf 140200686117023) (lf 8121016361)) (node (node (lf 14027071633) (lf 126454038577176) (lf 14027071633) (lf 14027071633)) (lf 32438747488291) (lf 745539) (lf 2039929)) (node (node (lf 13745439023113) (lf 138550545711156) (lf 13745439023113) (lf 13745439023113)) (lf 797232803100295312) (lf 103366625961301253300994070) (lf 3375385)) (node (node (lf 855771900802187414) (lf 136353804124246) (lf 855771900802187414) (lf 855771900802187414)) (lf 136901614297257) (lf 139103322218653) (lf 3522881))) (node (node (node (lf 92918464454789) (lf 3539325) (lf 92918464454789) (lf 92918464454789)) (lf 6641602578041397330052) (lf 1441187619047604256) (lf 68726792478765)) (node (node (lf 15944596496403) (lf 125354795368476) (lf 15944596496403) (lf 15944596496403)) (lf 11068262641749675245580) (lf 7315628109) (lf 1711436586065690716)) (node (node (lf 6789122479188201341064) (lf 12482797626) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550856883) (lf 53332287348761) (lf 3326241)) (node (node (lf 53330676293657) (lf 17047683192) (lf 53330676293657) (lf 53330676293657)) (lf 11584834533905444192282) (lf 12986944728738600517712) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (lf 8265006124671624773784) (lf 16980123821) (lf 15504023779)) (node (node (lf 385041) (lf 1105999) (lf 385041) (lf 385041)) (lf 8486285992611741450374) (lf 6778560517) (lf 139654017433774)) (node (node (lf 99516071190661) (lf 17047027752) (lf 99516071190661) (lf 99516071190661)) (lf 11745452199) (lf 12396644407632502292496) (lf 3326211)) (node (node (lf 981886983952621714) (lf 138551351017536) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307680295) (lf 6376087579) (lf 3440941))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (lf 29139809902627) (lf 34638576148527) (lf 1062975421309026468)) (node (node (lf 5435957261) (lf 92369177608216) (lf 5435957261) (lf 5435957261)) (lf 828759099802173604) (lf 14564253833) (lf 13651140118577370775602)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (lf 4362477613) (lf 6241853523) (lf 3211535)) (node (node (lf 2080595991) (lf 15033172047) (lf 2080595991) (lf 2080595991)) (lf 855785096552530070) (lf 53332555702301) (lf 3391803))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (lf 125905692565667) (lf 140200551866543) (lf 991273)) (node (node (lf 1543675923) (lf 92369446043676) (lf 1543675923) (lf 1543675923)) (lf 10994520702001000833058) (lf 1695949) (lf 16711876792)) (node (node (lf 84628054144109948558278664) (lf 12214362166) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3691421747) (lf 119311441748119) (lf 3522841)) (node (node (lf 53328528793629) (lf 126458870415456) (lf 53328528793629) (lf 53328528793629)) (lf 136902151184565) (lf 1135030266232520860) (lf 3227973))) (node (node (node (lf 92919001391241) (lf 10469212167) (lf 92919001391241) (lf 92919001391241)) (lf 30239321546787) (lf 12953575585) (lf 8389500973)) (node (node (lf 1946329107) (lf 17046929436) (lf 1946329107) (lf 1946329107)) (lf 15906218155) (lf 14832771277) (lf 208915598770268)) (node (node (lf 7969822190145161576584) (lf 117660227125306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550824083) (lf 8120901657) (lf 3178789)) (node (lf 88521357631641) (lf 11585104749883086422042) (lf 12986944727638820388896) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (lf 2885984291) (lf 16980025501) (lf 7315693667)) (node (node (lf 647215) (lf 15033171975) (lf 647215) (lf 647215)) (lf 22542605918217) (lf 15369543813) (lf 7315529777)) (node (node (lf 17044108140563) (lf 105564659515436) (lf 17044108140563) (lf 17044108140563)) (lf 16040583343) (lf 15101206673) (lf 3482023)) (node (node (lf 51129505521677) (lf 14362894422) (lf 51129505521677) (lf 51129505521677)) (lf 11437512784544503578662) (lf 120960977617050) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (lf 55528894275619) (lf 106115691405495) (lf 131407143297191)) (node (node (lf 3288604689) (lf 102264782405656) (lf 3288604689) (lf 3288604689)) (lf 828759099802157192) (lf 114362498449544) (lf 15168323762)) (node (node (lf 118209782161559) (lf 13087703092) (lf 118209782161559) (lf 118209782161559)) (lf 4362477585) (lf 6241853461) (lf 3326223)) (node (node (lf 6375596055) (lf 16644694136) (lf 6375596055) (lf 6375596055)) (lf 106115288719541) (lf 8389369885) (lf 3244351))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 125905692598437) (lf 7084410014100092207262) (lf 7449960491)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (lf 102816082665643) (lf 119860593524930) (lf 8389615723)) (node (node (lf 10330573015638421438472) (lf 117659958689846) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3959873587) (lf 972895731106496662) (lf 3326235)) (node (node (lf 18143888220177) (lf 126459138850916) (lf 18143888220177) (lf 18143888220177)) (lf 106115288604825) (lf 53332690001951) (lf 3342663))) (node (node (node (lf 1155085) (lf 11543085063) (lf 1155085) (lf 1155085)) (lf 56628540203047) (lf 12953460897) (lf 68726792233005)) (node (node (lf 1946361877) (lf 102265856147496) (lf 1946361877) (lf 1946361877)) (lf 3288719403) (lf 15906611405) (lf 17114710206)) (node (node (lf 32437539397651) (lf 136351925076026) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 123709622509721) (lf 3211559)) (node (lf 123705863954585) (lf 12953542813) (lf 1013430876934635680) (lf 3473751)))) (node (node (node (node (lf 873787397950718084) (lf 3309929) (lf 873787397950718084) (lf 873787397950718084)) (lf 87650737709102135901454371) (lf 1135012671697289372) (lf 6778560549)) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (lf 2751766537) (lf 12027736546106338197510) (lf 974931)) (node (node (lf 47830836387863) (lf 13892943916) (lf 47830836387863) (lf 47830836387863)) (lf 3288719405) (lf 745555) (lf 3211529)) (node (node (lf 14832345243) (lf 15302418532) (lf 14832345243) (lf 14832345243)) (lf 93696104730988573316399126) (lf 53332555816989) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3539315) (lf 11074183301) (lf 11074183301)) (lf 29140078338053) (lf 106115691372719) (lf 843877)) (node (node (lf 10805715081) (lf 10201194520) (lf 10805715081) (lf 10805715081)) (lf 58827026571307) (lf 647245) (lf 7986798679)) (node (node (lf 7895918115861830975622) (lf 123157382692916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318390276241) (lf 1531274456344330260) (lf 3211543)) (node (node (lf 12819112095) (lf 2080975) (lf 12819112095) (lf 12819112095)) (lf 106115288719529) (lf 123709890977949) (lf 3408193))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 1441187619047604256) (lf 8389501035)) (node (node (lf 12013756563) (lf 10469629980) (lf 12013756563) (lf 12013756563)) (lf 102266259726498) (lf 5436448781) (lf 8255135803)) (node (node (lf 119307817394327) (lf 136351656640566) (lf 119307817394327) (lf 119307817394327)) (lf 12282405043) (lf 6510288983) (lf 3522847)) (node (node (lf 53328528777233) (lf 136354877866086) (lf 53328528777233) (lf 53328528777233)) (lf 7084382990303170461848) (lf 53332690051153) (lf 3260747))) (node (node (node (lf 9887797112474236461060) (lf 12214255623) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127004935774371) (lf 680003) (lf 139104127393965)) (node (node (lf 29139004465157) (lf 11274936360) (lf 29139004465157) (lf 29139004465157)) (lf 4228243499) (lf 778319) (lf 3162371)) (node (node (lf 10404369013426501156891) (lf 13087801408) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1387137825643986964) (lf 16711950553) (lf 3424553)) (node (lf 123705863938201) (lf 16980074677) (lf 1013430876934635680) (lf 3162463))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10944f5c32f08c1 0x27be324895a93db 0x27c6324864313ad 0x167e2cf85d50bd5) (w 0x16be28585af0bdd 0x10b42a486ad0731 0x152a4f9c1250bae 0x27d636181210ace)) (q (w 0x21244fbc85f0f31 0x217442f884893f3 0x27f636d86e893f7 0x1f724ffc7150f35) (w 0x2c2668705108a 0x280e42f87e89403 0x2816221844d0835 0xdea503c71b0f8d))) (q (q (w 0xd441bc4a09869e 0x207641a881c9417 0x2c383c7070e09 0x1c0c42b872e941b) (w 0x5d4507c00b0132 0x66c03d8a1182ee 0x21343e04a13833a 0x118c50bc84b142b)) (q (w 0x3c00c82689433 0x286e43487a284d3 0x117c1cb8a1d8f7a 0x287e360832704e6) (w 0x1b32510c3d30d99 0x217c42e4a23877a 0x1bac513c7bf144b 0x289c2314a2988c6)))) (q (q (q (w 0x28a60f38a289457 0x1fb2516c35106f5 0x27fc4304a2f8e32 0xd44376837b1463) (w 0x28d611e83789467 0x214a51bc48b0a79 0x8340534a398e36 0x9041bc4a3b83f2)) (q (w 0x28fe11c8378947b 0x1cda520c5b10bd5 0x1c72388c0990e22 0x264031872d10aa) (w 0x290e41c86ae8e6f 0x1baa522c209014d 0x28bc3cf4a478b6e 0x186c1bc85391493))) (q (q (w 0x1bac37786a70c3a 0xde430f85388c3b 0x218438a879b0fd6 0x21a442d461d8c3a) (w 0x1abc37588391497 0x293e22186f8949b 0x1d22528c65d0dd1 0x29563cc8a5390be)) (q (w 0x1c6c3d04a5782a6 0x17142df84d694b3 0x70e0e1859694b7 0x7a52ec84d0f4d) (w 0x183c31d4a5f86d6 0x298e426884a94c3 0xfaa532c35f075d 0x7842f54a6782e6))))) (q (q (q (q (w 0x1c6c3d54a698b56 0x29ae3df84688f57 0x2042536c85f1019 0x29be3e288119026) (w 0x1be2538ca2708d1 0x184435b4a738846 0x29de50e839894eb 0x1f6a53cc4f70d05)) (q (w 0x264266872f10ae 0x1e8c434874694f7 0x29fe308862c94fb 0x1cf250fc425143d) (w 0x102c49e473d90aa 0x96c1594a81930a 0x15ec4e34a8387a2 0xf444854a858b0a))) (q (q (w 0xf4447c4a8787aa 0x82c4824a89879a 0x82c0b74a8b91f2 0x209c3c44a8d8b02) (w 0x82c4e647898eaa 0x213440d4a8f9312 0xf741eb898c9037 0x2a4e2b086c89523)) (q (w 0x2a561ee83d11289 0x24ca54bc5850da9 0x249254cc3d107ae 0x280c4244a9b84a6) (w 0x1e1642b8784953b 0xddc54fc9f70f7d 0x29b43f44aa188be 0x1e6c426878e94db)))) (q (q (q (w 0x1e3642f878c9547 0x15023a8c8570ea1 0x18f2552c5ab0ad6 0x16dc3764aa78942) (w 0x2aae25084ba9553 0x14f2556c5b70ddd 0x2ac62b08aaf8a3a 0x126a559c715101d)) (q (w 0x126e25d84b909da 0x1be255ac3d1152d 0x217c40c4ab7887a 0x2ae619d80a69033) (w 0x2aee176878d105d 0x218c3c8c8350f21 0x1d7638d875c957b 0xec255fc2810569))) (q (q (w 0x29a560c27d06d2 0xc2e1858ac3837e 0xeca562c81310c9 0x2b261408ac7887e) (w 0xe5a21dc43b014d 0x1e7c1c04acb869e 0x14f4566c7ed0e32 0x120c24284b8959f)) (q (w 0xdf2569c01f15a3 0x94c15b4ad5869e 0xbb455e86e895af 0x2b6631b86fc957b) (w 0x14fc56dc6a50dd5 0x2b7e36d86ea95bb 0x28bc29e4ae18b6e 0x2b96250855695c7)))))) (q (q (q (q (q (w 0x29aa573c42508bd 0xe04535c7990e26 0x2bae37c89d495d3 0xaca576c67b1161) (w 0x13cc3794aef850a 0x11541d74af189ea 0x2bd6307862c95e7 0x1d6257bca9f0701)) (q (w 0x1284481475990be 0x2be635c86bb1212 0x2bee130867b0c51 0xaca57ec60f0c4d) (w 0x29241bf4aff8496 0x16040ff816e9603 0x2c1612b82b69607 0x15e429e851d1181))) (q (q (w 0xf743694b078aba 0x2c2e524853c9613 0x17ba586c281014d 0x88415b4b0f8b52) (w 0x111c0534b11856a 0x1aec3644b13888a 0x2c5e35e86c8962b 0x1b2258cc5650d91)) (q (w 0x11a43e3c7c71472 0xbb432a82d29473 0x19d43774b1b85ce 0x2c7e1ee8a96963b) (w 0x279a590c44d075d 0x10e421d4b238df2 0x10ee2b586c88873 0x5a2592c6a10d91)))) (q (q (q (w 0x91c1564b2783fe 0x297e1b48a5e9653 0x1c4c595c8490d91 0x2cb637c89908e27) (w 0xd445804b2f8846 0x2cce34f86c89663 0x29a59ac44d1321 0x2b52227c44f08a2)) (q (w 0xdfa228c7ef14b2 0xc3437e4b3786a2 0x7dc0df8aea9673 0x2cee35e8a3895d7) (w 0x1d6a59ec25b0715 0x10941f5475b8e32 0x1f6c2664b3f86ae 0x2d0630886288fb7))) (q (q (w 0x1baa5a1c4a10ab5 0x16045934b458d4e 0x21843f68adc964f 0x1e6c3cf87150e32) (w 0x1c6642687ea8e2b 0x289c2324add90c2 0x2d1e36d84250dd6 0xc3618a830d0569)) (q (w 0x2d260fe81ff130d 0x2d2e4a2823d13b1 0x8425a6c51d0a91 0x18f2107c20f013a) (w 0x8462508ae50d62 0x1ba25a7c84d10c1 0xd441bf8b519462 0x2d5642b870296a7))))) (q (q (q (q (w 0x13325abc13715c9 0x1f2a380c7010fb2 0x2d6624887d910aa 0x23a25adc71506f5) (w 0x292c3d64b5d8c86 0x2d7e09980a69497 0x125c00f85290aa5 0x15bc45680750972)) (q (w 0x233c307863d04fe 0x21c4324864f11ce 0x2d86250855d11ba 0x238a5b1c5270aa5) (w 0x2d865ae856116c2 0x18f41428b1711a9 0x193c47388cf0c1e 0x2d765ae8b610c92))) (q (q (w 0x23a42508b1511c5 0x2c565b08b5d0c86 0xaca5aec40b11b1 0x27ec3744b6184ba) (w 0x1ccc41387b896cb 0x2d9e04c84350f73 0xd0c5b4c3d708f1 0x21a43f84b6b840e)) (q (w 0x2db607e83808fe3 0x1fc3ec88550e49 0x1f66285850d099a 0x1ba25b7c9f906f1) (w 0x1341cd4b718d46 0x289c2304b738096 0x1b6c2128b758dd2 0x2de64fc837a96ef)))) (q (q (q (w 0x2dee197866f16ed 0x2df63608273072d 0xec25bfc60f154d 0xdc52f4b81826e) (w 0x4dc1d8816b02de 0x7de0fb8a4494bf 0x1b2a522c351147d 0x28543a54b838afa)) (q (w 0x2e1624b862c942b 0x63a5c3c8130e99 0x1c2c3ef418f8382 0x9f41d641c1899a) (w 0x1f7e0ae82ac8e17 0x14f25bccb790d91 0xf141d74b8981fa 0x1ae44f14b8b826e))) (q (q (w 0xf242c186ce971b 0xf6c2be86ce971f 0x2e4e21183ac9723 0x11a25cac137075d) (w 0x3640c74b97865e 0x15b40f3815081b3 0x2e662f08150831f 0x1fa25cdc1370aad)) (q (w 0x2e760ab8a5394a6 0x13325cfc1d908c5 0x1af44b147dd8fba 0x2e8e09c83b09743) (w 0x1dfa5d2ca6f0bdd 0xf3c366477f909a 0x2ea614283ac974f 0x287a183c30705b9))))))) (q (q (q (q (q (q (w 0x1c5c3c04a1f86ae 0x1f0452e8b7c8e2f 0x2eae52a81568f03 0x1d3a397c72f0131) (w 0x21343a5471b8e36 0x1d3e33486e88e97 0xe625d6c1db0bdd 0x1b3a5d7c1210d86)) (q (w 0x2b7429d4bb18aea 0x14ea5dac6ed1767 0x2ee61be8bb78d5a 0x2b525ddc7990fd2) (w 0x4645074bbd847a 0xd3c1bc4bbf823a 0x2f0e352853a9783 0x2f162508b6309ad))) (q (q (w 0x117c50eca1d175d 0x14ea5e3c42506ae 0x182c5004bc98b52 0x1d425c46098c12) (w 0x2f2e07e81568c17 0x2b765e48add0dd5 0x1b225e6c1bf075d 0x2b7c4bd4bcf9432)) (q (w 0x2f4e32489dc97a3 0x2b0a389c71310b9 0x2b0e1d883af0626 0xdea5eac0f506f5) (w 0x1d363a688130f3e 0xe6a5ebc64f121d 0x1d340ab4bd9869e 0x2f6e2bf86ca8e9b)))) (q (q (q (w 0x29925eec5790421 0x9b41da4a65877a 0x15b407e874c97bf 0xdec52a814c97c3) (w 0x2f8e3f184cc829b 0x1b6c5f2c5b10dd5 0x40c5db8b7897cf 0x1b24424885f0fd2)) (q (w 0x2fae524853a97d3 0xf1c3664bed86f6 0x1b325f8c96317df 0x1b0c4b14bf387b2) (w 0x28844a44bf59396 0x4841a7814c97ef 0x2b261df8ac8829b 0x14e23facab30fe9))) (q (q (w 0x21143904a9d953a 0x2ace35d8b188e43 0xa145fcc0750569 0x2ff62d486ee97f7) (w 0x2a3e7c8450f9d 0x15125ffc8550dfe 0xad2291c5230baa 0xb641144c0180e6)) (q (w 0x300e08a855485b3 0x2d12602c44d0df1 0x1baa603c6a10e26 0x1a6c604c79b169e) (w 0x302e6038b7906f6 0x2de2606c885014d 0x1baa607c6ad0d3e 0x30241bd4c118e26))))) (q (q (q (q (w 0x1a8434f8bec9827 0x15bc07e8c0a982b 0xa145bf4c178b32 0x2d860368b609833) (w 0x173a60dc2850765 0x27022e7c5d309a2 0x217c09a88491526 0x25c456f885d038e)) (q (w 0xcec1fb819f014e 0x22642cc8b6b08f2 0x1b8c2e781fd1362 0xb945e0419f87ae) (w 0x21843cb83e90dda 0x1e8c42688690f62 0x59c08a83990f4e 0x29c36d806f0342))) (q (q (w 0x10f4222844712e2 0x1af41a7819f0846 0x16641eb8a4f12b2 0x173c0fe89b11132) (w 0x3024522419f8dc6 0x193c48242e58db6 0x261c461819f0ba7 0x1a6c375419f982e)) (q (w 0x213442488610d92 0x1e663cc879b10be 0xde23d3cc07147e 0x18ea3cccc070f32) (w 0x301e14189b18d16 0x1e62604c51d0a95 0x30762cc819f0ad6 0xa1460fc0750565)))) (q (q (q (w 0x1a7c29d4c2193e2 0x308458b89ee9847 0xf5c42e885f1092 0x1e9c33789070dde) (w 0x27be120822b0ad6 0x1bac610c6a50a71 0x217c43087e9184b 0x309e4258849109a)) (q (w 0x2b163f68ac50ddd 0x14e2614c66f0ddd 0x21343f58c2b9666 0x309c33786ef10c2) (w 0x8ac4f786310916 0x16640cf856b183a 0x27be37182e114f2 0x2314318848b1855))) (q (q (w 0x21242b5822b0482 0x21343f5885d10be 0x306446347eb90c2 0x1bbc3f58798983b) (w 0x15ac60b89ef0cde 0xb8453c8599033e 0x30644a647998dc6 0x1b2435d86bd130a)) (q (w 0x1e9c47c86431316 0x217442f88490ad6 0x26223f5c66f0dde 0x16643cc87eb0c92) (w 0x1440b3419f833e 0x108405381a100a6 0x11e421e8445088e 0x1bc065479987ae)))))) (q (q (q (q (q (w 0x1b244fd8ade8fd7 0x262c03a8aaa93df 0x15742b08643130a 0x217442f88490d92) (w 0x253433786bd0dde 0x2aae38986ee94f3 0x1fc44234c2b8cde 0x30be58986f8985b)) (q (w 0x17f2618c6bd1855 0x166453c820b0b02 0x81458a4a79833e 0x1e841bd85fd0206) (w 0x157442f87c91092 0x1bbc615885d10ce 0x22d433786bd069e 0x305c2cc8a791172))) (q (q (w 0x145c6174a79833e 0x140c45c886d1867 0x14c09a80a6986b 0x1e6419d8075151a) (w 0x1e661eb85f30a06 0x5c421e81a10841 0xf5c3cc806f16d6 0xdea0d0c5f10be6)) (q (w 0x4d43d0816901ca 0xc5c43380a70f92 0x145c37c86f50dde 0x2534337834f00ea) (w 0x1b8c1b981a11112 0x17cc28182e10b32 0x225461945f18be2 0x158461a85f1130a)))) (q (q (q (w 0x29e40cf8503182e 0x17ce61889568be3 0x16642f986bb1855 0x1e66618894c8be7) (w 0x1b8c1b981a10be5 0x6862cc879905c2 0x17c40d08c311169 0x67c60b859914f2)) (q (w 0x262c1428a5e8343 0x25fc35d86b9130a 0x5ba2f8c3c51112 0x145c2fe45f3826e) (w 0xad40fb83490f33 0xa1403a8581180e 0x190c4c4898b0c1e 0x260c1e282e10c92))) (q (q (w 0x11540534a5f9112 0x293c52f4a7988a6 0x2ae61a18ab894bf 0x297c618ca4f1171) (w 0x6860cf8c170342 0x1be422682e512c9 0x68452788f90b32 0x297e32788f885cb)) (q (w 0x296c4674c358342 0xd3c51f4c3791fa 0x90411c89069873 0x30f632788f49877) (w 0x1574619cc330bf9 0x22bc43a8a8b1856 0x30f435e864f1202 0x17740d082e5186a))))) (q (q (q (q (w 0x67e60b8599033e 0x686220843f014d 0x258a172c51b0a7d 0xf5c03a8a8d026e) (w 0xf5c0b880e51412 0x1e840cf8bd700ea 0x19bc37788670f92 0x10fe2c0820b0b32)) (q (w 0x30d635d85611855 0x16640cf843f1396 0x13cc27784b2887f 0x16042508bc509e7) (w 0x233421f8990987f 0x30aa21fc19f182e 0x30ae5c689d50ad6 0x19241428b7f1189))) (q (q (w 0x2c5c45788c1116a 0x1bbc42e885f1092 0x154a620c7a70cde 0x128427985cb0b26) (w 0x31044e584f38af6 0x1b8c21f819f1856 0x27522e5c599182e 0x67c21f85cb0ad6)) (q (w 0x44a0cfc599186a 0x82c2e7443f807e 0x4bc0b345cb83fa 0xf601e808a982f) (w 0xebc1d681331619 0x30ae28e853a961b 0x30fc61ac6431315 0x15bc4c389851172)))) (q (q (q (w 0x260c4bf856b0ac2 0x30fe61f84f29883 0x18ae12b860f0c55 0x2624621c25715e9) (w 0x147429c848b0c92 0x16643718c3f130a 0x67c48b898312fe 0x212442f87e9186a)) (q (w 0x253435e8c410d92 0x311632e8630986b 0x1a9424589890dce 0x14ec2a0822b0c3e) (w 0x30d445c80fd15aa 0x217c43087a10fd2 0x214c424884d0f92 0x31042cc86c91096))) (q (q (w 0x155230fc94d0d7a 0x1a943734c358262 0x158454e86c89883 0x12842a94a9d8a3a) (w 0x187e30f8a5e988f 0x30ca624c1150735 0x6442e84c338ae6 0x21c421c88d69897)) (q (w 0x302c2b788cc989b 0x1aec35e8956989f 0x2d3e5a78ade98a3 0x314e2b585611381) (w 0x31562b5856f1185 0x1cca62bc40d0b9d 0x1ee404c4733904e 0xc8e19183350866)))))))) (q (q (q (q (q (q (q (w 0xcd63718c570c3d 0x2452219c64f11e1 0x21344308adf07ee 0x1af42b586c91096) (w 0x166419a89131246 0x1b8c2e7819f0c3e 0x1ee6589897a866b 0x133262bc6491139)) (q (w 0x172c3cc4b5996b2 0x140c2fe47998b02 0x133c26985d098b3 0x2fa42068c4d099f) (w 0x212c426886115be 0x1b8c3cc85990d92 0x10f44df843889a7 0x15622e8c6e30f32))) (q (q (w 0x25b43dc4c4d8942 0x30fc4ba47b995be 0x25a64b6896912de 0x1ddc3b8c8570ee1) (w 0xbf40828279048a 0xfa45168379042e 0x192432189690db6 0x1e841cb8b730c9e)) (q (w 0x21a43e487a30f5a 0xd3c3dc885b10ce 0x158421185990dc6 0x255458989628f73) (w 0x1b8c3cc85d10f72 0x224426b44d389a6 0x16fc26985d1911a 0x16645e844d38b8a)))) (q (q (q (w 0x28b41a7894a8f73 0x1e8458a810306f6 0x219c42f87c91092 0x2c4c21c87b910ba) (w 0x5a221cc6e3099e 0x14c00680510226 0x1e642698439002a 0x160437185cb06e6)) (q (w 0x212c5a788d689a7 0x2da23dcc6c917d2 0x25ba446c6e30b96 0x40c51648919866) (w 0x1f2442487a1162a 0x2b7c42e886710be 0x2174442889090bb 0x1ee42b0888d17ae))) (q (q (w 0x134c20684cf07ea 0x134e37185cb0b32 0x1ee602980511519 0x30da442c1350ab1) (w 0xcf462c81910c9e 0x1b8c2e5858109a6 0x11c43dc8438911b 0x11c60818c128873)) (q (w 0x10e419e86f917ad 0x10e62698341111a 0x2e8444089551865 0x10e4269c6bd18a2) (w 0x296a21cc6e30b96 0x24b23dcc91f1236 0x2fa42b089211866 0x21e448f87b911a2))))) (q (q (q (q (w 0x1b8c2e584d30872 0x18c447344398b32 0x122c373865d0cd2 0x14ec2a0822b0d4a) (w 0x3f443087e91776 0x2124456884d10be 0x1ee63648be91096 0x22b40818ab7189d)) (q (w 0x1ee42b788b70ade 0x1fa62cc840d10ba 0x134c238820511a9 0x1664350869b0d7a) (w 0x15bc52d87b889a7 0x1fa448d891f1162 0x187c19a843909a6 0x1d8219ac19f0b32))) (q (q (w 0x264221cc72d10aa 0x10e404c44d38df6 0x187e13682b48873 0x302a3b0cab711dd) (w 0x89c35b47b98206 0x262c27988b88fd3 0x1aec35c80fd130a 0x15ac37189ef1816)) (q (w 0x10044b289870b32 0x22365f5837c89e7 0x22ba448c44313a9 0x103427949698c9e) (w 0x22ac22183b289e7 0x2d3e11582f4951b 0x262c4c28c1911f1 0x190c35d89890c9e)))) (q (q (q (w 0x2c0a5b4c9ef0c92 0x15844c28075026e 0x17c42bb89849607 0x1d40b845f18d76) (w 0x2f4653c89909777 0x13cc4bf898314b5 0x25b64b68c0c89e7 0x110c45589bf0341)) (q (w 0x303637c897a94b7 0x2332609c1370ab1 0x10342794c338df2 0x2cd659a833489e7) (w 0x25941a886db08e1 0x13cc46c8599166a 0x2ece5d986ea966b 0x173a59acb351659))) (q (q (w 0x59a2e7c6e30f32 0x14c00680510226 0x173c0d04799802a 0x172c1e08799099e) (w 0x25ea267c3730dc6 0x133c23c45cf90ba 0x133e37185cb0782 0x22dc081856f1815)) (q (w 0x16641fa885d11ae 0x2edc1bd44cf899e 0x1e6600881128b97 0xfd437c85990b9d) (w 0x133e267834114b6 0x230209dc13b075d 0x2cd22e7c5610ade 0x133e19a84f3099e)))))) (q (q (q (q (q (w 0x24b2279c133038d 0x133c48b8b35949e 0x2b520cfc19f066a 0x1c1c3a943358456) (w 0x414267c17d0016 0xde410b80d3035e 0xe641f483eb145a 0x1f243d187ad0f42)) (q (w 0xd3c423885310d2 0x15ac4f747078db6 0x2ede35e87a38b52 0x17fa61bc0f1141d) (w 0x2d3a61fc55d0a2e 0x1ba41bc82b90cba 0x21843d0817307de 0x21343e481a30f5a))) (q (q (w 0x212c42980e510d2 0x1af43648b79108e 0xb7a5a7c6db069e 0x2dfc17a828304fe) (w 0x19744c4898b04ae 0x1ba430b864311f2 0x20e443086af0c9e 0x1e5c3cd8869109a)) (q (w 0x1af429b852f145a 0x26144b286db069e 0x2d8c06c42df8ac2 0x1d40d18b270942) (w 0x190c47c80e51316 0x1f243d0864f145a 0x261416f8adf10ce 0x67c5a7855d0ac2)))) (q (q (q (w 0x25945db8b49130e 0x1c3c3dd881685bf 0x197c17ac00b0c1a 0x1ba41bc82190c12) (w 0x20e443087a10d5e 0x14c4434884d0f92 0x16842d9810501e2 0x1924423884b10a6)) (q (w 0x1af436489ef16f2 0x262a297c6db069e 0x260c4bf8643178a 0x14bc2b089850aba) (w 0x14be443897d1302 0x10044b282df0112 0x19640be83ee8113 0x16cc38384cd0862))) (q (q (w 0x211c43487ad0b42 0x1c3c3dd87e30db6 0x2c38288450ea6 0x4141a783790432) (w 0x1f243d08a2d01e2 0x21a452142df90a6 0x211c29882df0c13 0x1af43648b7913de)) (q (w 0x14ba16fc6db069e 0x26244c5862b0926 0x192432188f90cba 0x2134430864f0dd2) (w 0x1b6c29b8a2d0f36 0x5c41528b7e8a5f 0x3944c4898b00ea 0x28b4324864311f2))))) (q (q (q (q (w 0x219c3e487a10c9e 0x15844c2852f15be 0x25f444382df0aba 0x2edc5a442a59302) (w 0x2242008965054a 0x2f22044c191129a 0x2592152c5a91882 0x22e42b7840105be)) (q (w 0x25f444381910112 0x297a044c94d1302 0x122c4c4863104ae 0x1bbc38a865d0c36) (w 0x1e6c42688610b6e 0x2364081834f06f6 0x29a044c94d0112 0x260c224844b187e))) (q (q (w 0x14be2b589871112 0xc54147879902d1 0x1bf429484a1095a 0x26442fb85550ab2) (w 0x14bc1d783b5078a 0x15844c38985026e 0xdcc605855d0ad6 0x40c1b38889033e)) (q (w 0x22420088d90b6e 0xed418a84d2895b 0x26140fb81370892 0x302c2b58561130e) (w 0x100446c85b70206 0x2241b388891306 0x15ac5b444ad895a 0x23e2269c0890b52)))) (q (q (q (w 0x2de4297c64f0be2 0x212429786c88be3 0x5cc1f587af10be 0xd442f880e50346) (w 0x108c4b28085187e 0x23e41e28b028a5f 0x67c2978bd08be3 0x1b6c04488891306)) (q (w 0x12b44b284d3130e 0x8643298a008a5f 0x1e8435786e906f2 0x21343e4883910c2) (w 0x211c425885310d2 0x183636d83510d92 0x156435a8ad90769 0x262c09b85770aaa))) (q (q (w 0x1aec35c8991130a 0x3c4298860c8c2f 0x16841a88b79020a 0x193c2f8460d8b66) (w 0x26044be88870c1a 0x5ac1e28a5e8be3 0x4dc3d08a2d01ca 0x158443389850f92)) (q (w 0x17c44f78adf0aba 0x261c044852f0c2e 0x226256896509a6 0x14be46c85b710b9) (w 0x22625689650112 0x91437f88550edd 0x2d2429745f18016 0x12b44b2808909a6))))))) (q (q (q (q (q (q (w 0x15bc2db8c0a8113 0x4e41d744ad81fa 0x186c57e898889a7 0x1ba45c4865d0916) (w 0x204c4c588610fda 0x1e7c34f86b9109a 0x1b6c5168b790f36 0x2364200896506a2)) (q (w 0x22e407e856f095a 0x184411440898112 0xc2e062830a895b 0x1eb2297c649120d) (w 0x1f243da460d90d2 0x15ac38986e68c2f 0x103404446ff8b52 0x1c1e03382ac8e0b))) (q (q (w 0xc62381c7030015 0x8ec50643198506 0x11c23ccc35506a6 0x2d5439f44718b6e) (w 0x1ccc04c479b8016 0x182e250860a8e67 0x1eb628e81210a91 0x1ee23dac4a10c71)) (q (w 0xfd404447b98b6e 0x3f41e088ac8fc7 0x1e842218a2d08f2 0xb7c3e488d511de) (w 0x237c58a88d710a6 0xb7e3dc886f11b6 0x1f2429b87a11459 0x2c5446b885310ba)))) (q (q (q (w 0x21742fc89708f43 0x15742b587a10b6e 0x2f0c37542df85be 0x1c143f182de8f43) (w 0x128a044c089033e 0x141c34742df890a 0x14b6243852c8947 0xa32148c0550521)) (q (w 0x141c346428d80aa 0xa3e02a828e8d1b 0x50209ec0530279 0x14c09f414180a6) (w 0x140e2818518827f 0x4aa094c04b0251 0x13ec287412b8096 0x127e027849e8a1f))) (q (q (w 0x18a030c04900c1 0x13fc2ec40638092 0x176627f85da8a33 0x1242280c5010d11) (w 0x13413c449188f6 0x49e025812684f3 0x2a5a2edc0751505 0x1aec549468987b6)) (q (w 0x1c162b78bca8d1f 0x1eb23f1c4550df1 0x12439b47ad8ac6 0x126e568849a8e6f) (w 0x2c1a3f6c6c313e5 0x13ec3ec48178b0a 0x20e60258bbe8fb3 0xc8a425c3c51619))))) (q (q (q (q (w 0x1c3c00543238666 0x1c26384800a8e1f 0x262005c70d0015 0x1cb404c470d8e62) (w 0x26639a80988e5b 0x352398c73b01a9 0x1d7c0dd40d58e72 0x1cd63b5821e8377)) (q (w 0x87a39cc76d043d 0x1e54182421f8ed2 0x13363f084cc860b 0x1aba32dc8210cb5) (w 0x20f4357473b9076 0x1abe41f86ae8ebf 0x1b123b4c8410d89 0x216437046c59086))) (q (q (w 0x35643480d48dc3 0xc1210fc869043d 0x21a432d430590d2 0x1dae41a88328cb7) (w 0x1fe239cc8350e71 0x204c398476d9026 0x1e5642f87ae8e63 0x1cea39ac85f0e69)) (q (w 0x21343af473b90be 0x1e4e3e487928ebf 0x6ea3c1c7c90f05 0x21543ff41bb8f92) (w 0x1dd642a87748f5f 0x1c9a396c8550e59 0x215c3e6472790ae 0x1c0e42b87028f93)))) (q (q (q (w 0x1f523e6c8570fb5 0x21143a047d5908a 0x1dce42287728e83 0x1b123bcc8450ef1) (w 0x209c38446c5908a 0x2e403800a8e13 0x133204cc8070131 0x1eec39144cd900e)) (q (w 0x1cae3dd872a8e47 0x1d5a3a2c7bb0e89 0x1eec3b347578f76 0x1c3e3dd870e8ecf) (w 0x7a244c489003d 0x121c00f44838906 0x1216242801e890f 0x7a26ac4d5003d))) (q (q (w 0x246c00f47bb9326 0x1f8647e801e8fb7 0x7a3fcc9ab003d 0x237400f47ff933e) (w 0x204e4cb801e900f 0x7a410c937003d 0x254400f482792fe 0x20d64d1801e9067)) (q (w 0x7a41dc8bd003d 0x266c00f483d934e 0x6e00d84d6803f 0x135a009c01309ad) (w 0x11f424f401d803a 0x141416f449f89fa 0x121602b848485bf 0x1f6a26bc88f0f75)))))) (q (q (q (q (q (w 0x21d43f0450590f2 0x1f6e45587f88f77 0x201a3f0c89d0ffd 0x225440947f990e2) (w 0x201e43e88208fff 0x20ca409c889104d 0x228c41a48219102 0x20ce436883a904f)) (q (w 0x7a41ac8a71079 0x1b0c3d6401f9132 0x20ee36d8b528f5b 0x1dbc3ee86730489) (w 0xe6241ecbff141a 0x1b5c3ee483f869e 0x1bbc37485a50b72 0x210e33489069083))) (q (q (w 0x1822422c6070c11 0xd54506484d8c0a 0xdb426a485586a6 0x27dc3d2485786de) (w 0xd3c41f837b10b3 0x20cc2b487fe90bb 0x1bc19f82ac90bf 0xeb40998449014e)) (q (w 0xd9c123827d0762 0x5a4154816a90d3 0xaa6136839b022a 0x21c6192865f14f5) (w 0x26644d78897141d 0xe5c34d83e890f3 0x22f61ab8271057a 0x1cd246ec09d068d)))) (q (q (q (w 0x1b2c46447358d3a 0x14ec2da8be291fb 0xfa42c886a50dba 0x1c3c41c82bd07ce) (w 0x164608c80f706ae 0x20e248dc6cb1215 0x17bc2a084fb08f6 0x209a49bc0f70b56)) (q (w 0x277c1098ae50a52 0x271c2128a1f0b22 0x1b2c4d089b512ee 0x17402f81150242) (w 0x1d2c0ab81510092 0x1efc3e0860d1406 0x3dc19384690f7a 0x1b2c494495183b2))) (q (q (w 0x246c47e895112ff 0x246c36588ea9237 0x1b2c2fc89d09237 0x23f647e89518ada) (w 0x1b2c4af491b9236 0x10bc2c8491b9236 0x17bc27d804b126e 0x3dc2d5854108f6)) (q (w 0x1ea43b6854a926f 0x265e1e786ce9327 0x25944bc840b1261 0x279420589449337) (w 0x268e365899f931a 0x22f44d3c26f1071 0xd5c50d860d072e 0x284a4d5c05f00ba))))) (q (q (q (q (w 0x27ce0ce826f00f2 0x18343ac8397117a 0xd5c3a387491436 0x290e20588b8943f) (w 0x209a541c40b122d 0x2532568c01d0036 0x246c4d14ad98816 0x8b416087349237)) (q (w 0x109449b89ab04de 0x26544d689c106ae 0x17402f812112de 0x1d2c408815702a2) (w 0x1f043e2860d1406 0x76423487bd0f7e 0x2f1a39ac32701ee 0x235c47288e303ce))) (q (q (w 0x15742bf85790e6a 0x16ac6114735864e 0x55c0a889d11356 0x271c501874b0ae6) (w 0x2f1c3de87bf0f82 0x109407b81d908c2 0x26844da897711d6 0x26ae2ae83270e6a)) (q (w 0x261c581c40b127d 0x2c3621788bc960f 0x2522593ca73175d 0x102c5d78b4994e6) (w 0x234a5a7c7471436 0x2cbc50f4b5396ba 0x261c2d581db02a2 0x3dc443897d1302)))) (q (q (q (w 0x542597c1210d86 0x3dc58381db169e 0x15e45408b2f0242 0xd5c2ae8b530afe) (w 0x27cc1cd4a819336 0x287c50d8759085e 0x4840a887470e92 0x27242d581db0d86)) (q (w 0x3dc2bf857913a6 0x23b445289a51372 0x2a044cd83570aba 0x269e13889a693e7) (w 0x267e4d589f3133d 0x1c3450981011419 0xe5c091826f0a1a 0x1fb436185ef0732))) (q (q (w 0x230c46085ab03c2 0x22ec2ae857f0af2 0x1d643f888bf10d6 0x22f43e288110f7e) (w 0x11843de8a1b0c1a 0x287e2128357064e 0x22cc45688c91486 0x246c4cf88cb116e)) (q (w 0x255c2d58c2a933f 0x280c2bf857912b2 0xc9c0ec84690f7e 0x2b64521c0f70aba) (w 0x257c4b088b511aa 0x267e48d899f125e 0x24843a58121031d 0x15fc2bc87c11246))))))))) (q (q (q (q (q (q (q (q (w 0x3dc48a8425173e 0x244c5418a8191a2 0x24a449589111162 0x240a4cfc91b133e) (w 0x1ef450d8baf0af2 0x22bc1ab8425173e 0x2cbe20588f8960f 0x233c486890b160e)) (q (w 0x267c47988f711ea 0x146c29e491b9236 0x45425c8ae50916 0x12840ab815100b2) (w 0x7400d87f8933f 0x2d4e20a8930969f 0x24f25aac4151165 0x269c1cb4b5d8af2))) (q (q (w 0x2ede193846096d3 0x105c5dfc3df0d9d 0xbb25e2c45b071a 0x1ac42a94bcb80ee) (w 0x308e20b88b297a3 0x30fe00d801d0a09 0x1ef450d8baf16b9 0x105c4888bb716bb)) (q (w 0x308c2128357178a 0x2f1420b8930978b 0x1cd639a86ca978b 0x1cd639a8a810d95) (w 0x22c44568a1f0d95 0x26ac36547358e6a 0x2f1439a8915116e 0xe3420a8bbe8e6b)))) (q (q (q (w 0x2e7a50fc73508b6 0x287c20a88d316ba 0x2d5421283570e6a 0x287e39a8b530e6a) (w 0x287a540c50b14f5 0x119a39ac7350832 0x232c50fc1e70666 0x2d4e50d87bd084a)) (q (w 0x2d4e5a9857f13a5 0x2d4c5d785791391 0x10941ab88cb0d96 0x2d562bc86ca96a7) (w 0x2efe5d78b5d9392 0x1cd639a8b5312f1 0x1efc5a9c33308c1 0x40c1bd8bc593ee))) (q (q (w 0x10941a78419115a 0x5f43c482d09847 0x31062128bc48f13 0x3104627c0fd06f5) (w 0x308e1a78c231883 0x2edc3df89f7147d 0x10946118c411162 0x10b41914c23869e)) (q (w 0x7643df846308d2 0x106462788d713ee 0xc8e4b58883069e 0x1184606c4231819) (w 0x313c19389f70f7e 0x308c45b8323122a 0x2f145164323869e 0x25e407e8425178b))))) (q (q (q (q (w 0xc8e39a83231196 0x251239ac64b13b1 0xc8c4f28c23882a 0x128408a85589883) (w 0x76407b895102a2 0x277c20b89ab11d6 0x1d2c5d78b7d138e 0x2edc3de87c11436)) (q (w 0x27944a28c411252 0x25dc21283571192 0x3f45e249518646 0x23244bb842512a2) (w 0x1b7c5f143238646 0xb140c9807d07d6 0x1e5c30682e905da 0x1974195879d0f22))) (q (q (w 0x77c0e787110de6 0x22f445f886b1176 0xd5c306840f1162 0x230a0c9c7971436) (w 0x28fc0c981cf97b6 0x103c458823906ae 0xb0436e83e88327 0x1f43888a1317c6)) (q (w 0x6740ba817900f2 0x1d6c3cb860d0336 0x16ac0e749518f3e 0x22b4081819312a2) (w 0x21ac45d88bd0822 0x1e5c3068a1b117e 0x103c4588357147e 0x124440b41939166)))) (q (q (q (w 0x192c39686cb0f96 0xbb403c807d00f6 0x197445681030656 0x10c421786f30822) (w 0x1e7451787910326 0x21ac1ab8a3f0f3e 0x22c44598239117e 0x64e45c840b081e)) (q (w 0x73e20a840f1265 0x7400d80131025 0x105c4f989a2902f 0x25460e789171266) (w 0x7400d8013100d 0x10444f986ca9347 0x73c4a8840b1222 0x2546290853a839f))) (q (q (w 0xe344d5c3df0d99 0x4c61f4bc586e6 0x76c2bc899e987f 0x249c5d789210ada) (w 0x15d42fc499f96fa 0x23444cf89231883 0x2f724cfcbaf1242 0x2174565811504da)) (q (w 0x2ebc4718b7d11d2 0x1a62474c3571436 0x1f644118bdd8a02 0x166c2d3802f0f9a) (w 0x23a434f8c150a7a 0x28bc07e88df11b6 0x22f45be876b0f3e 0xbb43cb8a1b0c1a)))))) (q (q (q (q (q (w 0x8e419582e9058a 0xd5c627879d0f22 0x24dc0a848238ada 0x1ec474c1db0ada) (w 0x183407e882300f2 0x20445178b870f2e 0xba416082ed0f3e 0x1e743c882390656)) (q (w 0x238a411c357189e 0x17e249bc8e51882 0x5dc43c8b7d8afe 0x26b42c84c5982ea) (w 0x17e42ae8575132a 0x2dcc08c811d10f2 0x31641f5869b10ba 0x208c49b807900f6))) (q (q (w 0xcac17682e90582 0x1e7c51780fd0cba 0x8e45d7879d0f22 0x1e5c50d860d117a) (w 0xbb22c8c357189e 0x267a194c32900f2 0x286c5c38a2f0b22 0x3f462787970f3e)) (q (w 0x1bcc208840f06ae 0x1a6c50883ea8b23 0x1ec1608839107e 0x183417682e900f2) (w 0xddc3ce87910f2e 0x2f121bbc35701ea 0x1be449645918b22 0x24de37c88ee9047)))) (q (q (q (w 0x267e290811901a9 0x26544d68893141d 0x542508c5f90aea 0x1474090853b032e) (w 0x267c43c8a110ac6 0x24dc03c807b11d2 0xbb417483e50582 0x10c421183570656)) (q (w 0x8e4306865d085e 0x2cb420784111046 0x2e1c51788110f22 0x313c3cb879f0f3a) (w 0x1bcc211835701fa 0xc8c0c981cf0b22 0x17c0f281568327 0x164642c837c839f))) (q (q (w 0x1bca43cc01315a1 0x183445e83770cba 0x8e452287971436 0x102c208894511d6) (w 0x26d445089a10656 0x263420789291192 0x22f62118b2286ef 0x64e191819306ee)) (q (w 0x54460a805d16d1 0x15b40ed85ab17c2 0x235c1948c4112e2 0x25bc37984110cba) (w 0x286c4b58967175e 0x1e443cf8b870f2e 0xd3c07e837d0f3a 0x303420789150472))))) (q (q (q (q (w 0x25944bb88b71336 0x24aa0c9c3230326 0x1b3c203840913e6 0xdde4c78947079e) (w 0x23a63d68b990a75 0x2d544e4851d0242 0x1ea45018b870eda 0x2efc2b680fd0f4a)) (q (w 0x28bc474499b94e6 0x1e5c3cf87f1170e 0x23a6090851d0ada 0x25e446583571335) (w 0x1c343ea849e9337 0x10bc139805f133f 0xe6c2a581530862 0x286c3f88b87175e))) (q (q (w 0x1b0c1ab87970f3e 0x158c28e8c4f0242 0x266c4e98c411392 0xd5c1bb80fd13d2) (w 0x26e4465897913ca 0x64e1918193114a 0x22ca191c5790da5 0x266e45a83779446)) (q (w 0x23124f9c645118d 0x169c5f14a118c96 0xf0c3664ad18b36 0x30ca596c8b91647) (w 0x27dc3df84610846 0x2bb43144b699416 0x183c5b4822b0472 0x284459689f30666)))) (q (q (q (w 0x266e45b88b51336 0x18e431e83150945 0x2cb61328b8493e7 0xa3a5b4c60f0c51) (w 0x37435b428f8626 0x3dc2d5853a9733 0x1fc43a34bbf8ada 0x2f165018bbe8e8f)) (q (w 0x6c4104c0d8f7e 0x25564aa801d0026 0x244c46a8a430d95 0x290e4978415082e) (w 0x30ce0f381d911c9 0x4fa5a4cb4908c1 0xec40e2813f81ae 0x24ec4d14c59875a))) (q (q (w 0x2d261998b489347 0x18b4065822b1795 0x18f428484a7095e 0xe8453c8699068a) (w 0x1bd437c8685062e 0x244449d887d0c1e 0x24ec32289429277 0x1974199845b0cf6)) (q (w 0x2f2e32589409277 0x1bcc5e5893b0d99 0x1efc3c686cb1292 0x24ee5a487c30ed6) (w 0x24ea5a4c6791345 0x24ee4cd8a431446 0x288c521cad9125d 0x2c8c4994ad99276))))))) (q (q (q (q (q (q (w 0x64c49d8a4315b2 0x290e11c8ae89277 0x2a7c2314ad9922a 0x31765358a2c98b7) (w 0x317456c867b0de5 0xbc272807e95b3 0x2df44e04c5f9712 0x1c9c2b18c5e96fb)) (q (w 0x248c397823905da 0x1b2c2bf8897135e 0x2d545becb7d0a3a 0x109c379865d0cf6) (w 0x28bc3c887bf08c2 0x28b43cf879d13ee 0x25c2630c33301fa 0x7646308c6397b6))) (q (q (w 0x2b640f381d103c6 0x2ba256cc33301fa 0x318662e8973047a 0x2732632c64b11cd) (w 0x1b2c2ba8c678c96 0x1974632841916fa 0x1efc23084270de6 0x1e744fb8a2f0f22)) (q (w 0xccc07e8a2d0f3e 0x7440f181d918c6 0x3f456c8c6103ce 0x1240a94ad98666) (w 0x4c5a74b7d8096 0x318628e8bbe969f 0x2612634ca9f08c1 0x15fc2bc898718c2)))) (q (q (q (w 0x1b2c627879f145e 0x103c4b288d906a2 0x260c40b4c6b8832 0x245c5918912902f) (w 0x12443e787289307 0x2e2462f802f09ca 0x26144c3851d039e 0x1b2c5aa855d0afe)) (q (w 0x3f41b9841b0322 0x1e7c5178b870c2a 0x31b64c1823916da 0x14840bb81170e61) (w 0x1f745f18a0d0e22 0xd4416082bd058a 0x161c4a5811781fa 0x2554194807d00f6))) (q (q (w 0x253c43f895311aa 0xba463684111646 0x1e7c3ce879105da 0x8e432e867916da) (w 0x1cc637989830656 0x256a4c1c64b1311 0x1cc44c18b230c96 0x1cc64cd8ad918d6)) (q (w 0x1fc16287010e49 0x45a4cdc2ed05d2 0xbb4174807d00f6 0x1e743c8879f0652) (w 0x24ea08bc23916da 0x2912194c1930e62 0xde2398c7bf13ee 0xc5c251493b953e))))) (q (q (q (q (w 0x2b662b985528947 0x32a635c4930c4d 0xa7c28482ed00ee 0x29e434283450d32) (w 0x279c37c86f508a6 0x271c2b1815700b2 0x26dc30786b70a4e 0x1efc3c689291146)) (q (w 0x1f043a587c30ed6 0x31b64c6833308d2 0x31b4637c64513bd 0x19744db867910f2) (w 0x26340ec80f70de6 0x105420b88eb0e6a 0x23244af835f0816 0x147c2cd853a98db))) (q (q (w 0x31ce08a815098e3 0x257c63aca4f13cd 0x1efc45e846098ef 0x26341998a2d13ee) (w 0x23244a280fd18ee 0x64c194897718da 0x22f61a88c4e8653 0x27a2636ca4f13d1)) (q (w 0x1efc23084230df2 0x263c1998a2d13ee 0x232c4a380fd18da 0x2584511896112f2) (w 0x64e0c9832913ca 0x233c197841911e1 0x14740f38bbf18ba 0x15e42bf8903120a)))) (q (q (q (w 0x3f4516879f145e 0xca659188f90d96 0x4c00e801b0f75 0xca619488ae98db) (w 0x23dc1948a2311e5 0x31e62bc85548653 0x2efc0a8851b022a 0x3104482856d03b6)) (q (w 0x2e1c5178b271206 0x233c3cb879f1436 0x3f4487841106f6 0x22bc47c840b11e6) (w 0x23dc19488f506ae 0x24064808c6c98f7 0x112636c45b1355 0x6742a080770916))) (q (q (w 0x16ac2fc890498fb 0x1d2c0ab805918fa 0xe141c387591406 0x23f436787bf0f82) (w 0x2c1c0ec80f7173e 0x105420b891b119e 0x31ec2128c6d06e6 0x2434485832911ea)) (q (w 0x64e0c988f7115e 0xca623f84810c11 0x4aa0f6c43903d9 0xe1e28e85210f36) (w 0x1e6e0e881b702a1 0x23f6190842708c1 0x246e23f847b0a79 0x2c1e0e087fd0b75)))))) (q (q (q (q (q (w 0x31b629d84e10a79 0x13fc2f64c7b8f9a 0x21142484c7d89f6 0x1c0438787cb06ba) (w 0x122435b484597c6 0x1f3c2484c7f890e 0x105420b88d09903 0x102c20b88d89907)) (q (w 0x321e2cd85ea990b 0x32261948357129d 0x118a645cc6d160d 0x77c2f74c8d83c2) (w 0x17c0f1815683bf 0x2f7e2118bde991f 0x245a648c8550fb9 0x24ba649c32b0666))) (q (q (w 0x1a7c5e24c958d7a 0x15bc2348a390f7e 0x1aec5a64bc583b2 0x32662b985f8992f) (w 0x20d264dc1e708c5 0x26ec00e80130036 0x327622183ae9377 0x176264fc4310731)) (q (w 0x1123d7c7cb0f5e 0x31b45f14087810e 0x328635286dd0dbe 0xba417384eb00fd) (w 0x329630884889947 0xd1a653c1e30e19 0x269c1cc43479672 0x193c0c949a7872e)))) (q (q (q (w 0x32a629386b69673 0x241435d8c991205 0x233c0ec8bc51472 0x11825e2c56f082e) (w 0xcbc5e24cab942e 0x183c57d88f1165e 0x192432189071212 0x266c0f18c5c965f)) (q (w 0x8419781910b0e 0x99c478841b1202 0xbc432e86790456 0x122c37982890c5a) (w 0x2e2463688f50c7a 0x1e4434f86bd15f2 0x1e7c3ce8b79145e 0x23ec47f845b117a))) (q (q (w 0x23cc1a880fd0ade 0x23d25e2c60f11ee 0x2de4656c6bd149e 0x22bc07e856f121e) (w 0x24245e288f906a2 0x23cc3248643120e 0x64c457890d165e 0x28da0c9cb3911ee)) (q (w 0x246453d4a3781ca 0x29ea48ec91d10ee 0x21fa597cb7d1236 0xbd43044b3996e6) (w 0x11fc23d8538978b 0x20861b28820995f 0x32c627d84ff0bcd 0x32ce2d9866d0dcd))))) (q (q (q (q (w 0x234265ac1af07d5 0x55265bc409080e 0x248a0e9c1d3023a 0x11a265cc8e50826) (w 0x32f61988cbb83c6 0x1cbc65fc22f0e05 0x1f743038a0c9983 0xd5c08e8c9e9987)) (q (w 0x33160d383ea993f 0x118a663c1ab0731 0x17aa662c429198a 0x2702664c1a9036e) (w 0x16a46084ccb8942 0x2d943644ccd8ad6 0x218438c854096cb 0x14ac1b286b6999f))) (q (q (w 0x10c4217870c99a3 0xccc53886ea8863 0x28a2669c6db03ce 0x15b45e44a298b52) (w 0x334e2d48cd299ab 0x15b428681e5161d 0x33662b18c2a99af 0x336e1b28363104d)) (q (w 0x1b9a66ec35f0715 0x333e2b685a9199e 0x2b92557c563155d 0x141209cc1390a52) (w 0x10344884ae584ca 0x10344724cdf91a6 0x1db43d44ce19246 0x33963ab8be299c7)))) (q (q (q (w 0xfa41f5865502fa 0x54a673c3eb01a6 0x15d43654ce994a6 0xa3618a828c99d7) (w 0x2b7a676c63d0c72 0x28c41bc4cef9462 0x19a411e8cf18dd2 0x33d620488d699e7)) (q (w 0x2f8a67bca710ddd 0x33e637386d70db2 0x33ee1ac835b0e05 0x46e08f811b141d) (w 0x33f61b4836b0905 0x33fe1af83bb0761 0xeb41d7828b16bd 0x55a5afc3c10342))) (q (q (w 0x502079c05d01e6 0x300c0a84d0181b6 0x1c9c3974c03970e 0x66c0ce81b10102) (w 0x2c2e585837c9a07 0x1b3a660c23b1981 0x111c37c4d058786 0x89611282da9a0f)) (q (w 0xb6e5d78ce30f59 0x2c2e01380291615 0x2e22671c24306f9 0x27dc501837d006a) (w 0x3e458581570e92 0x89618782249a13 0xc3e2318a9f1179 0x1f0a685ca270dd1)))))))) (q (q (q (q (q (q (q (w 0x79c5f047c38ed6 0x2f24524837a9a1b 0x6d43a181289a1f 0x34461cd83970e12) (w 0x10b4689c1d508c5 0x252c36d89609a2b 0x3466307863c9a2f 0x54268dc3d50d99)) (q (w 0x29cc1cc4d1d83b6 0x348626e8a7a9a3f 0x313a691c0fd10b9 0xc5c3464d2593ee) (w 0x1ea2693c6f90dea 0x33ac4b74d29945e 0x3f44748bbc9a57 0x23dc4988b5512de))) (q (q (w 0xf6c1ec83cf116e 0x252c5ed89710d9a 0x19ec48a4bbd9646 0x34b6115823916d2) (w 0xdf45aa88e912dd 0xf6c45b8bdb12e2 0x34b4591894b069e 0xf6447b83cf1262)) (q (w 0x3f45de89730d9a 0xf6c1e788b71262 0x280c3f94bbd8d9a 0x34c65f988f69a5f) (w 0x2ef65de89750c8a 0x1532699cba71261 0x29f40a94d358bc6 0x11143464d378736)))) (q (q (q (w 0x1a3269cc6f90dea 0x34ee37a86f908a6 0x2ba269ec1e708cd 0x34b445b81e701fa) (w 0x25cc4ba89310792 0x192c3228a230d9a 0x25941998bdb12e2 0x16143654d2d977a)) (q (w 0x28d61a78a349a7f 0x22da6a0c64b12e5 0x2d5468d896f18c2 0x11a43df8a0312e2) (w 0x25c420b88d703c2 0x2ef44b2833317b6 0x11a454f837a98c3 0x22da6a1c1e10206))) (q (q (w 0x11a40f38d459a7e 0x245451f89ff0f82 0xd3c6a188d70832 0x34b44a58c611262) (w 0x25c45de89650666 0x23a46274bbd97b6 0x252c630c34f01fa 0x22dc4b783c71262)) (q (w 0x2c7c5aa86cd1442 0x2ef447b8bdb12e2 0x1ab434f89a6977b 0x34b617f8b66934f) (w 0x1434540411f823e 0x351e12b8b689503 0x14e26a4c51d0a89 0x1f0c34c4a6d94da))))) (q (q (q (q (w 0x19ec6a347c388ce 0x5c406b81409a8f 0x1cb4392807e9a97 0x29be53785ec9a9b) (w 0x353e1b482890769 0x1b9a6a8c5d716cd 0x1fd42a24d538d4e 0x355606781268feb)) (q (w 0x355e01d80430565 0x356601b803f0565 0x356e2318a1502a9 0x357628e80fd1791) (w 0x2b7628e85a915b9 0x1e661c0879906f5 0x29ec6afc6d70dd1 0x357a6b0c32510e2))) (q (q (w 0x122c5674d5f8cbe 0x183c5b486270456 0x358e0728170959f 0x1bac62786a517d5) (w 0x172a5f5c0fd168a 0x219c4308a590e32 0x16a45f5c0fd17d6 0x16142bf88b712e2)) (q (w 0x1b2c2ae8bbd12f2 0x359e1e486cc9acb 0x1c0c42a80e906f5 0xe026b4c72f0e1a) (w 0x288c4984bab9756 0x4541d84d659aca 0x175c2ea8a7a9ad7 0x1fd63fa85e69adb)))) (q (q (q (w 0x59a6b7ca250fe5 0x7a42344d718392 0x7a453d4d738662 0x11842348d150856) (w 0xe5c14a83789aeb 0x139c2ce87dc852b 0x1baa6bbc6eb0dd2 0x16b46b04d798db2)) (q (w 0x148c6b786ea9af7 0x72467b45238db2 0x1eac14a84609afb 0xa561a78a0714b2) (w 0x11826bfc6a70dd1 0x39c5064d818846 0x3ac07d870281cf 0x18f43078d409b07))) (q (q (w 0xe74136827312ea 0x252c6a281210d86 0x287c4b84d419aca 0x350450d87bd17b6) (w 0x16a42f54a1f9a8a 0x36160f38d418ada 0x287c6c3cb5512dd 0x300c66c896e943f)) (q (w 0x34f43df87c51406 0x25e40f3856d0b52 0x3352601cd45177a 0x2ef44bc8c030a36) (w 0x351469e87bf1406 0x128432289749807 0x3ec4d389f512de 0x1fc44088cd71806)))))) (q (q (q (q (q (w 0x34f43de87c51436 0x2ef44bc896712d6 0x12746a28d651296 0x27d2601c333143e) (w 0x15e43f8896f0a3a 0x25c469e8c030f7a 0x35944a5833317b6 0x27d650f849d1a8a)) (q (w 0x360c02e8b9d19a9 0x15b4356835919f6 0x142c3498cf8943f 0x17bc3d28a250e22) (w 0x15b42d487a91022 0x1ea44088cd703ce 0x25e4441896712d6 0x25c4216842b177a))) (q (q (w 0x35944a589f517b6 0x4846c34b9d9a8a 0x335c40a871b02aa 0x79c5de897900be) (w 0x252c5ed89710ada 0x124240acd451aca 0x33e429c80fb0cd2 0x1764285858d18e2)) (q (w 0x28944078d850bde 0x79c3a4874b1406 0x163640485a90ada 0x360c6048d2f19b1) (w 0xe6c139826f093e 0x16a42b68d870242 0x79c3978a1f173a 0x25e46a28bdb12e2)))) (q (q (q (w 0x1c443eb8967177a 0x27d4216842b102a 0x220c4b58d651296 0x122c5368b0e9013) (w 0x16425d84b90a12 0x15e4250858d02aa 0x1b041c9896f12ea 0x1f24404869f0d86)) (q (w 0x16a440a872f0e22 0x220c4b3896b0ada 0x10b42158bbd12f2 0x27d45ed897103ce) (w 0xe4e6a28d651296 0x14a409e81c50df1 0x18b22c6c5530ab2 0x34a41cd48098456))) (q (q (w 0x203e090834f1aba 0xe4c4b2834f1a65 0x54a40acd651296 0xdf438d89f5852e) (w 0x2f2440788e90fde 0x158c28e81210d86 0x2ef44bc8c6301fa 0x252c6a28d87102a)) (q (w 0x1fc42a6480f9aca 0x9c41378a0e902b 0x25944078d32943f 0x16b43e643938726) (w 0x6ac5d7480f8b3a 0x48438d87ab02aa 0x300e4008518973b 0x1b4a631c55d0d9d))))) (q (q (q (q (w 0x15743654cf987b2 0x34be51089309a53 0xcdc438c66d10e1 0x34bc07e814c9a67) (w 0x252c1c988f708ba 0x23da0a6cd451aca 0x356a697c3931442 0x24c420988d703b2)) (q (w 0xcbc48a814d1a46 0x35944a581210d86 0x313a0a6cd450ac6 0x4841a780fd14ae) (w 0x3dc67a4a578ac6 0x16dc67a4d3d9a8a 0x35145de897919b2 0x24c469e8ce91a7a))) (q (q (w 0x158c0a6896514ae 0x35146b2894b0242 0x16a456d8cd4829b 0x25ca56dca251406) (w 0x2faa674c9150cea 0x361a5f5c5a90ada 0xe4c698414d829a 0x70440285d89a63)) (q (w 0x1bac26e86d70db2 0x35040e985ef19ee 0x1efc512856d0b52 0x1f1440887c10e96) (w 0x25c42a181e708d2 0x35140a68d3112ca 0x2ef44bc8d651296 0x5520e9c96b12ce)))) (q (q (q (w 0x74c4b781210ace 0x79c23487c10e96 0x35146b2894b12e2 0x5366988965029a) (w 0x351452b8d2f1261 0x5346958d651296 0x5440f18736829b 0x10ac216879f170e)) (q (w 0x3f46918c4f1616 0x14746978931069e 0x25bc36181210ac6 0x35944a5896b19d6) (w 0x74e0a683931a8a 0x25c226ec1e708d1 0x351426e8d2b83a6 0x10ac21687369a5f))) (q (q (w 0x51c34d8399016a 0x1bac5a285ef01f6 0x79c2b685a915b6 0x289440881d312e2) (w 0x1ef43df87c51436 0x2ef44bc896b1a5e 0xe4c6a28d651296 0x187c1cd41d3829a)) (q (w 0x1bac498869b07a6 0x2ef44bc85a901fa 0xe4c47b8d651296 0x35140a6814700b2) (w 0x1bbc36c88708c3f 0x199c37448718dd6 0x16746bd4d2f8dae 0x187a438c42d10e2))))))) (q (q (q (q (q (q (w 0x10ac39b461f8636 0x219c5038d1508c6 0x35944a5896b0c3e 0x79c0e980b30726) (w 0x187e0a680251a8a 0x28943de887108c5 0x1efa69ec7a51436 0x35140f3846315b6)) (q (w 0x24526a0cbbd12f2 0x24c41e9832f15ae 0x219c52c837b15af 0x23dc30f8d4110e2) (w 0x79c69e831b00b2 0x74c0a680b31a8a 0x25e46b2894b0726 0x25ac4b38883177a))) (q (q (w 0x187c1a78ad68c3f 0xe4c47b8d651296 0x74c18d814d00b2 0x8ac15b414d9a56) (w 0x534698896483a7 0x52c62d837a829b 0x12846094147828e 0xe4e1a78b268297)) (q (w 0x183c5bf828d0f69 0x220e09681668c3f 0x2b5e0a6864912ed 0xdea593c2371419) (w 0x21543818bbd81da 0x155262dc2370486 0x10ac3864d2b8d6a 0x34f63bc870c9a63)))) (q (q (q (w 0x17ac05d81b90e19 0x5b26a0c2fb0bde 0x5ba0dec171037a 0x2d9a6a2c3c50266) (w 0xcdc2344d658166 0xdea6c3c1dd1af7 0x1f044fb8a63164a 0xa141584b258f7e)) (q (w 0xf145774d8980b2 0x15ac2d58be895df 0x1a2c22286f69b17 0x363e10585f89b1b) (w 0x1b222d2c5a51af1 0x15c46054d798ae2 0xeca6c8c5b101ea 0xcec0d080a70266))) (q (q (w 0x330a6c9c3d70686 0x2f0c3734cc38c0a 0x27d64fa839a9b2b 0xf861c5840707c1) (w 0x31fa6cbc5070de9 0x6c00985d106e2 0x15dc09e4d99803a 0x12143ff855b0aa6)) (q (w 0x174400d801d090e 0xc441898228827b 0x26dc33c88788623 0x179e53685e69b37) (w 0xde2470c8e1169d 0x29b64fb8a251aa6 0x97412584850c79 0xdac5d14b4f8c1e))))) (q (q (q (q (w 0xabc06082b29747 0x354e1b484848183 0x1e826cec5b719b1 0x1e7c4ff8a2f10c2) (w 0x36862d486ea9b3f 0xde0b5803702dd 0x368e1b482890761 0xb2e3ee82cb0e19)) (q (w 0x29ec0be86dd07d5 0x283a6d2c7330eaa 0x11741f4821705ee 0x1a4432d42f783d2) (w 0x1cc15b46919502 0x36a603a82b69b4f 0x36ae461855f1181 0x36b62b685631381))) (q (q (w 0x28945704dab9b56 0x36c65018cd89b5f 0x206c31185331499 0x2582299c6e710c2) (w 0x15415a4db3949e 0x128425c4db580a2 0x28bc4308d949b6f 0x262419789249b73)) (q (w 0x262c19789269b77 0x261419789209b7b 0x218440d86229b7f 0x3dc2db8bb29b83) (w 0x16dc562853a9b87 0x1a1434c4ac581ee 0x92412c87da9b8b 0x13c627885029b8f)))) (q (q (q (w 0x3726036825d056d 0xeb415a80730341 0x8cc5064db59b6a 0x373614283b09b97) (w 0x373e0368497096d 0xada385c3690e15 0xcfc0338dd184aa 0xabc01c82b49ba7)) (q (w 0xa0422983ac8073 0xabc06083489bab 0x14c02a83b09baf 0x280c5128c249bb3) (w 0x376e2df8596984b 0x377636d8c050299 0x377e02980550765 0x2ed26f0c68d0ded))) (q (q (w 0x378e28e85b701ee 0x37961d881c50759 0xada6f3ca250ddd 0xeb2033c34300ce) (w 0x11261b382810892 0x4ee0d0813b014d 0x4ea0d0c60f13e5 0xa146da413b8d66)) (q (w 0x2a9e1428aa70d66 0x18f41a1833b0275 0x4ee14284a1154e 0xeb219dc2550e0d) (w 0x10de21b870786ce 0x369a553c2411251 0xa1468c4da78686 0x37a61b588269b6b)))))) (q (q (q (q (q (w 0x125c6e784f10c61 0x2e405b869889e3 0x1a4634b86909bd7 0x26fc00e801b0fb5) (w 0x1bc0a0816e8d2f 0x28c43774ded813a 0x4842b38d1c9bdf 0x37ce212885c9be3)) (q (w 0x43c6fac2590715 0xadc18482909bef 0x40c2d5888c8523 0x2ebc3d586ae911b) (w 0x3f42c8839a8d5f 0x294c5df4591869e 0x26fc00986969bf3 0x109c0f4870c8d2f))) (q (q (w 0x25da6fdc46108d2 0x15c16f4977829a 0x21e64db887885bf 0x337a48fc91f187d) (w 0x158464b49b7996e 0x325e3078c6a987f 0xcea66fc3dd1b51 0xd445ea433b867e)) (q (w 0x35762b68d5c97ab 0x2b0a5abc57b16ad 0xf144344ac39bb2 0xe1e025838690d3) (w 0x4ea56ec55f15b9 0x974278413b877e 0x2c2e0828b0a89e3 0x269a08dc04b0235)))) (q (q (q (w 0x13450f49a788fe 0x35b627f8d6c943f 0x3542540c4fb1501 0x31f46a04d5189fe) (w 0x30be6cb8c2e9a83 0x3582348c4fb0d21 0x11ec4224d61866e 0xd1404f834a908b)) (q (w 0xd2e35d8a9c868b 0xe1a434c01710d1 0x1bc0b3438788fe 0x1ac43134a9d87ae) (w 0x61e0c385969b2f 0x40c28e855f17d9 0x91c16c4dfd8b56 0xe6216cc36d0c26))) (q (q (w 0x10e40f5436d94fa 0x29f62bb85f88873 0x28326ffc3c1075d 0x29ea700c23b045e) (w 0x16b43774e038b3a 0x1ccc3a1812a9c0b 0x30d62948c349c0f 0x1b6c59b8a310dd9)) (q (w 0x382e33a82411c13 0x36565018a251b29 0x5560f2805f02a9 0x15020f2c3631041) (w 0x16a470548218b52 0x383607e853a9c17 0x2152707ca550701 0x2d141bd40ff81fe))))) (q (q (q (w 0x1ba2708c9f7144a 0x19f400e4e138d36 0x385e31f89dc9c2b 0x2eba3e1c3330f85) (w 0xccc4824e19869e 0x387619988f29c37 0x279270fc6451315 0xb62710c9d90cd2)) (q (w 0x192c4ed42d984fe 0x389632789069c47 0x1c0a713c0fd1191 0x2e02714ccaf01e2) (w 0x388c4864e2b8792 0x295652a81509c47 0x218452c87191771 0x16a42b686e710ce))) (q (w 0x193c4f34bb981fa 0x353c0ac83ac9c5b 0x193c4ec41598512 0xe7435083949c5f) (w 0x38c654f8a08873b 0x542719c0fd1189 0xe35836a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,119860593524869),(13,119860593524883),(14,119860593524899),(15,1008895386771816544),(27,7969822190145161576581),(28,828759099802173573),(30,918828893057810573),(48,1188963496839159812),(49,1188972292932182020),(51,7121271967703062683781),(67,59243748473242993550229637),(68,53199119357137855168643125),(76,14942214005766452543494),(96,828755251310133393),(106,124824616366432827151122451),(108,119859250946199),(115,982944339723124794798035222532),(121,84628054184646193965113349),(127,119988322805688494993874950),(139,1204362755334056931519491046516668190142177286),(141,1764762774112797123438590556241924),(143,14456936638108021314906324916519436294),(147,10256632915856673923090),(148,10256777031044749778962),(149,10256777044239291965458),(156,1040450275608289427),(157,69823399110544168339185798),(158,557138911736567513753108643926),(159,963857191877664917),(160,963870386419851410),(163,19647332203721133792616457),(165,1040450275608289433),(166,16711630906),(170,84628386437713650757320721),(172,69822476669749443752566933),(195,990912328639144093),(199,10330613566177009647636),(201,8117405154332609020028),(207,995364245246312501),(208,139653480751302),(221,130869688240410236721250326),(222,7969822189595405746312),(224,14794766178158820032578),(225,990912328639176863),(231,84628386437713650757304337),(233,828759099801927717),(239,106389051208817216625811473),(242,819754649997312054),(246,1947304459941199242945950717706246),(251,8301962670360853946502),(263,1008911880453062808),(264,1040450275608150166),(271,124825206662251983023669283),(274,11544125607),(308,1026915284316102803),(316,10847144907794660253730),(326,1076460377775333538),(327,1035932928931324066),(328,569508035374353242383164129416),(330,130870573697653067947089961),(338,114860497212369227651678228),(340,51511966255614090670908775577913057330),(357,65798611401359282513404559324264660998),(364,1040434329870999715),(365,3468379733113528795161),(367,15436792007),(370,1531339877957271572),(378,2150187987981889525463080228667396),(379,1924905699427054138844654218362020541764606029068599607300),(386,124825649438156246720266278),(387,102266461061291),(389,927846538478362758),(390,1076461477756739720),(391,2398355985198288732185),(392,8338788606713825362083),(396,71939609518613187676946601),(401,16711868600),(404,1860053724232704050),(410,1387199398630826004),(413,6789181034780523896965),(418,105564995944616),(419,9408695258839394877584),(421,66526628208708),(438,10367601628269349584918),(443,1121496922730168344),(451,3062402729309374701572),(457,11438129791437348708377),(462,1396149973036613654),(496,5030488246590375301226297874907284),(536,119686534117683002794442758),(537,94569275269164),(539,869297544769233062),(540,1947304454500553425822304321011718),(541,206716307161185),(543,810738653106184338),(548,842274297670394025),(551,9408767324131020636294),(552,1535757713060167700),(568,563017027187785757),(577,887298196832829572),(578,109412279795844),(579,950348591616016516),(580,1022406185653944452),(584,1459221259950268420),(589,1026939475584942212),(591,21878325319),(593,17047609535),(598,8449410519962276364451),(614,14942340130748496445506),(615,1825580282690812405835944039596036),(617,7932955736791659724947),(618,986377388634980484),(619,89070240825423),(622,1441205211434975257),(632,8449617700938499358853),(633,7010586994713040208025),(640,1648378493627318318),(641,123159329734800),(642,774708206148550700),(647,1513262256791060496),(652,1576312652513886238),(657,309520676712106431784491343942),(662,119861130453138),(663,125355600846888),(665,20771662180297450013076752979150012437),(710,9408812373322172383384),(712,35665341059191342092197910),(719,106389051204313617468227613),(722,208915598630941),(727,12986944725439058542621),(741,12545173129391166103572),(743,117657945710681),(744,14631403655),(745,123156577591392),(748,1576312102422495262),(749,1031423831812915353),(755,29319919527920164615618628),(760,2028404381750012634529708617285636),(761,65289927187904618030112904),(772,15237560108916392214578),(773,8523368657783979581593),(774,3383611),(779,3547451),(782,37782658519639600772063282),(783,8523427204578195865762),(789,8707903660212067082409),(813,124826092376219787239112746),(836,16711688345),(838,16040902830),(839,25233924183),(840,4605269957576641661647759859619637851299495942),(843,17047437516),(855,2474746155116667824822939088732185),(866,14647255291908456103990),(880,15053101678127867445306),(895,4612235524110300315745),(896,14352044320389790793794),(897,14499438098204019703812),(898,10330721645971466559496),(899,855786745887121574),(900,14794586003383372529668),(901,855785096552456355),(902,14610172612439680614406),(903,15089733908562725355524),(904,15089787958356128956422),(905,209465086230616),(906,1391681010508791828),(907,3481897),(908,3449173),(909,3547417),(912,3252489),(913,3350793),(915,3219725),(917,3350797),(918,14351918195407746891782),(919,14462598659850004201478),(920,1445687919536087081),(921,14794640053176776130566),(922,136354743648297),(923,23575750763100529028571140),(924,128451984121095870547787811),(925,15385134061506068627506),(926,3186967),(928,3252503),(930,3350807),(931,2810137),(933,3449113),(934,26598323611591230288461832),(935,208915598884965),(936,3219739),(939,3350811),(940,3416349),(941,3514653),(942,3547421),(943,15532708014095745040434),(944,106115422715932),(947,3350817),(948,14462787851171360587830),(949,3481969),(950,3514711),(952,3219749),(953,3252517),(954,3186983),(956,3252519),(959,3449129),(960,11843273600171703156777),(961,3547433),(962,3219755),(964,17614096474918247351157474233877225490),(966,3416365),(968,3481901),(969,3547437),(970,3416379),(972,119997251088368065889599494),(973,84628312650750550461325332),(976,14021056788618216669204),(977,563016481794433083),(979,37783396389402547207905321),(981,3547447),(982,1540282755446136857),(983,1463722111738232862),(986,130857387704535),(988,563016479780806685),(989,756693807639068712),(993,33249444896445932046196768),(995,176479737397336),(996,3219781),(998,14499618272979467206722),(999,3252549),(1002,3252551),(1004,262472608100405034159400132612),(1005,139648849559684),(1006,14610298737421724516418),(1007,455615133428830169469295992983),(1008,1026909785281298532),(1009,17114259615),(1012,124258908168355),(1013,62870636635070971071570060),(1014,846844682201284956692020650015),(1016,3383639),(1018,2393564522011669832017055712936006),(1020,729668911339962396),(1023,963859390498111574),(1027,810737003167514676),(1028,125909249589285),(1031,118781573940590636859768898),(1032,3514721),(1033,864780198695960640),(1034,124825944730198607066087446),(1035,119860459208768),(1036,3416421),(1037,3449189),(1038,3481957),(1040,12544348973408136495124),(1041,12752093228),(1043,1116981777828708472),(1049,729666712316706840),(1050,1134996176338190460),(1052,1582191373794443236556237485244420),(1053,4612172439626294001684),(1054,11419197076555677939049360733958707010131013451780),(1055,11437512784544503603222),(1056,119697676230353639839383581),(1057,1026913082406707240),(1058,37726371519691933227391263385283316031883854266372),(1061,510088726914318432774606946438),(1062,124826092412248034099478578),(1066,14647012061241271173124),(1067,986391134744920196),(1068,2548021),(1070,4353710854812477866004),(1071,64683508779089959310008409),(1076,62266579616690820777009305),(1080,517249968874847473924858459855352206852102),(1084,136354073247864),(1089,55616491376532992417751176),(1090,972895730300870809),(1094,29319698121936040225964061),(1096,1008912432222363744),(1118,169328750534681),(1134,797232803100295327),(1136,119860458913820),(1140,11400524734548804837396),(1150,1441187618846269481),(1152,119860459012136),(1165,186922882850836),(1166,425883413369146834369548369936),(1167,119860459044908),(1179,12751962140),(1181,176475173437476),(1192,1531274456746590227),(1194,119860459126838),(1204,92369178271768),(1206,837765198806908986),(1211,12483231802),(1215,118758799507500),(1217,125357210992681),(1225,93998336303003415255498774),(1227,136903694753973),(1229,27404360062709763976092039114932252269254893764612),(1231,30830486412029406969200646),(1233,119860459110452),(1235,6287752498754880331020211216056324),(1237,9187343339903450939544),(1240,1148544913740521638),(1243,106106362101788),(1245,138553096503420),(1269,175926223028269),(1270,1441187618846335021),(1271,4612231018859660509243),(1272,15436906617),(1273,139653480726726),(1274,421996660355358394052522362193109764456468),(1275,3416373),(1276,3088693),(1277,3121529),(1278,208915598770235),(1279,3449141),(1280,2150158270771006118228631549427716),(1281,3416405),(1282,9408699765738094035100),(1283,3547457),(1284,169328482099220),(1285,169328750534692),(1286,14647012050793696116740),(1287,1582191371073917402547305542893572),(1288,125354526449688),(1289,25942680003081725013854013281011702741382419578886),(1290,2629913),(1291,3088705),(1292,207262304419872),(1293,3383607),(1294,11843201542577665228825),(1295,1582191373794258791636246970105860),(1296,16711590057),(1297,16711606453),(1298,3416445),(1299,3121473),(1300,4612235510912603635737),(1301,209461327675424),(1302,169328750534676),(1303,3514709),(1304,3121461),(1305,37783433354950488090910740),(1306,1387164214258737193),(1307,1531332185201246290),(1308,4464643538976615301152),(1309,8301962680807086891142),(1310,1387164214124494893),(1311,1387137825644060713),(1312,106390084249006641569333277),(1313,19647000139807061178581012),(1314,1387141124380270633),(1315,208915598884893),(1316,2793781),(1317,3121467),(1318,37783433399989785114329138),(1319,17114341559),(1320,208923115102330),(1321,2793753),(1322,11400484171913575448596),(1323,391843407707971592),(1324,3547445),(1325,106115691372688),(1326,3449143),(1327,105564391546944),(1328,130857387729062),(1329,3449209),(1330,1121500773102297238),(1331,11585253403306211369010),(1332,12986944728738331893789),(1333,169878908960800),(1334,15385147566806989709348),(1335,11843246596168339816480),(1336,209461327560736),(1337,2089023),(1338,125908175700131),(1339,11843341154166113714198),(1340,9408767324130752200838),(1341,2150158270771006118235229424582662),(1342,1013430876867133593),(1343,125907236061347),(1344,262472608100405034160608231430),(1345,1139510223070298156),(1346,119307280253014),(1347,833265447134494760),(1348,833265447134036008),(1349,6198831172425498492968),(1350,7121271975399778336903),(1351,8412440461270913384512),(1352,833258850064728128),(1353,206716307161175),(1354,833258850064728116),(1355,16711614617),(1356,833258850064269364),(1357,8412530542063915925548),(1358,58336906516562834594365585),(1359,2629941),(1360,160950945412883540674370338836),(1361,2531629),(1362,12544330959008284516372),(1363,9150359745673321422885),(1364,1711436586065690653),(1365,4612231018860734283864),(1366,208915598770205),(1367,1531271706625384468),(1368,1531290399598477332),(1369,206716306989143),(1370,136901345747097),(1371,17114341563),(1372,7600927850414539522182),(1373,13614183541548704366604),(1374,37783433354926297895436300),(1375,6789226074625692475528),(1376,828762948092846230),(1377,62266468936229126761791632),(1378,4612172455571158704153),(1379,7121271975400382447766),(1380,869295345141883030),(1381,11437512784544503603238),(1382,187470289600532),(1383,71335146784397873803337748),(1384,15053020599040051101762),(1385,7969723103255637049476),(1386,1387138925356941332),(1387,12483076154),(1388,123709488251078),(1389,1878069770599997460),(1390,563017030140878868),(1391,208915598639163),(1392,208915598368797),(1393,1932092624157048852),(1394,69217681669002059599462444),(1395,11806208973589176516640),(1396,2398315446753187594260),(1397,88521357598816),(1398,9335119980313002213400),(1399,8523220013705361301640),(1400,16980222149),(1401,9408668240540568117398),(1402,127008962543780),(1403,176475173322772),(1404,896308692944609320),(1405,1139536614974202029),(1406,129757876101316),(1407,8449437541010284765320),(1408,1535756613347213332),(1409,1139533863979843636),(1410,8449437544859045273736),(1411,2515281263158786803703400460992540),(1412,136903694557337),(1413,3246996281282739118085),(1414,94912114086816707875545129),(1415,12987070831177165832224),(1416,828759099802149000),(1417,9408767325230800699526),(1418,206718655995932),(1419,206716306915383),(1420,1693419988264427607),(1421,6085460710890110692861538700902412),(1422,1711436584656273453),(1423,16711491737),(1424,9408681751889541742742),(1425,16711688375),(1426,1445722006745423892),(1427,982954919004746136508650536964),(1428,55617081735402543207702664),(1429,228706539716696),(1430,125909249466501),(1431,3791507817615253964055638824045838769959632912),(1432,1535759912083423252),(1433,206716306915411),(1434,106115154411564),(1435,1387141124380196884),(1436,1396215947962236935),(1437,4464508418342739378208),(1438,8449437547608159887508),(1439,11585104753182225391642),(1440,129757741351075),(1441,127008023134358),(1442,208915598639155),(1443,37782326356633139330547744),(1444,9335119980317432512564),(1445,9150611980239077974053),(1446,12618104422856315822102),(1447,8523427179288354660498),(1448,169882936098924),(1449,175926223028265),(1450,2040023),(1451,1040449725516931225),(1452,262473514794756239832709087236),(1453,4612100386980058513428),(1454,138555176222806),(1455,571990564950823309456392192134),(1456,1031425481080356997),(1457,120411020517574),(1458,4612235524110300315736),(1459,193137688850243785514731831302),(1460,129757876101284),(1461,869299193029795985),(1462,169328347742233),(1463,207261499015204),(1464,208915598770275),(1465,1396180759362289671),(1466,4612235516959917588528),(1467,4612172442925231693872),(1468,4464643538975810011156),(1469,562985691509088301),(1470,1261056275853246471),(1471,127008962699430),(1472,7932928714643804045465),(1473,16711868569),(1474,125909249327237),(1475,3514649),(1476,12544182331974244278297),(1477,7932955736241568293017),(1478,139653412757623),(1479,136904298651801),(1480,136903627645081),(1481,828762948696850495),(1482,7932955736791659724953),(1483,175926222888992),(1484,124256760553619),(1485,7969961829224420925593),(1486,1072082673599152034199323746312),(1487,1441187619047448601),(1488,139650191532151),(1489,968375087236694163),(1490,11843246595068828188704),(1491,16711688373),(1492,8523251547150365376681),(1493,26598323548540835505274888),(1494,106389051208817216625811481),(1495,11437373172956055093273),(1496,136904298913976),(1497,4612235508165368234004),(1498,37783433354950490037305364),(1499,1441187619047579689),(1500,37783433354953236467187737),(1501,7969822195093433688212),(1502,1387137825643929619),(1503,1531277205123080217),(1504,169328482099236),(1505,1531291499445813268),(1506,37726371519691933470824745679074433960165406457860),(1507,26296534919090384597680153),(1508,12544348973408136609812),(1509,125356405588009),(1510,6789226075724264497302),(1511,4464643538976615415840),(1512,124809067028678),(1513,17047519353),(1514,1387141124380139545),(1515,17047027833),(1516,11437512780696078565398),(1517,2040033),(1518,911234489611508778457467584558),(1519,824256598410518567),(1520,3578907068569842032648),(1521,15053020595190753755202),(1522,1711436586065600541),(1523,1711436584387567645),(1524,4464643541177182101533),(1525,68725986730009),(1526,3394597271413300019220),(1527,16711606441),(1528,139654688219190),(1529,16711688361),(1530,139652339515511),(1531,139654688219188),(1532,828759099802173593),(1533,8523224525002375504025),(1534,208915598770273),(1535,14351864145614343290884),(1536,828759099802173585),(1537,1765463836863447070),(1538,17114292407),(1539,1148544913740521641),(1540,12618104419557713690646),(1541,4612231004565740625940),(1542,1445708812203040793),(1543,544983938993922068),(1544,4612235524110300184664),(1545,972895730301067417),(1546,535978939097980948),(1547,55617339931263982684496008),(1548,1040457422433869993),(1549,8523251547150365302934),(1550,69218936097140866101854232),(1551,828755251310133401),(1552,1531291499445813316),(1553,1139547056777396276),(1554,1878069770264969284),(1555,1697925785170149444),(1556,208915598639149),(1557,1531274456747139092),(1558,3088727),(1559,140200685731974),(1560,1148518520494489624),(1561,1008892082800304153),(1562,118761685459091),(1563,12961311729172318836749693278151032836),(1564,1387138925357015081),(1565,1026913077574344741),(1566,100066833408054),(1567,1540297599323136022),(1568,1121520017039089824),(1569,1040457421158719657),(1570,125907236061293),(1571,127008090284242),(1572,11437661434118532382758),(1573,1135028616763637789),(1574,127008090284182),(1575,169328347856921),(1576,117659958976631),(1577,123159664599129),(1578,123155503849561),(1579,15301927033),(1580,64684320575458385446764693),(1581,8053089726611606117099180201844742),(1582,2398342471100536193044),(1583,6896682827702018444225516669108237),(1584,436896996302168089),(1585,16711614553),(1586,125354794885148),(1587,125359358738473),(1588,169878909075504),(1589,129757741859021),(1590,1531272257321148436),(1591,136354877866025),(1592,1531277205727543316),(1593,10330856773201741160468),(1594,136352395354232),(1595,136352394838070),(1596,136903627784342),(1597,7971828805501675565280994429255700),(1598,1585320401054588960),(1599,801729803912790148),(1600,1787984032748314628),(1601,139100367978524),(1602,139100368142364),(1603,12986944728738533408800),(1604,15237830327094399754299),(1605,3791295481418417005295087201510005413263933460),(1606,1441205211435089949),(1607,84628054292737532555853841),(1608,2150158270771006118239079124484100),(1609,105564659392553),(1610,819754096349077556),(1611,129757876101325),(1612,123709823836320),(1613,1441205211435089945),(1614,9408708773487305965718),(1615,11437512782895235981337),(1616,1010261835289832949582676844564),(1617,6085386431465328322524682710548484),(1618,1031449119036588164),(1619,980472087565787576298069237766),(1620,124259512541362),(1621,207262304419888),(1622,9408708764687051710504),(1623,186923151458371),(1624,1585320401323098191),(1625,208915598884941),(1626,94905178124557991190716439),(1627,106115019145244),(1628,1008905828776116252),(1629,1441187618107891729),(1630,1441187617638129681),(1631,973040820109872077192202076164),(1632,12961311729172319095035640455412973574),(1633,2048768509300306193827614299308036),(1634,96725650673923516201844767),(1635,93696104699460626004828182),(1636,12986944727638819987479),(1637,1040454672580345942),(1638,563017031751745633),(1639,37783433354953237473730580),(1640,124259512262803),(1641,4612122903329330503705),(1642,12544348973407733489684),(1643,1585335794820915217),(1644,1531274456679522324),(1645,1116992225403764856),(1646,828762948898160788),(1647,1121493075581239449),(1648,1008912425845882908),(1649,11363649242107861958661),(1650,10441334576763365851202),(1651,28683330126454147512456834814838538996538088325143),(1652,8412553061708635938874),(1653,16711950551),(1654,8523413684433464918178),(1655,169882935853115),(1656,4612235516959112183844),(1657,4612235513110821486633),(1658,869296994811068444),(1659,4612172457769041264672),(1660,136903694753961),(1661,14499438109751106387972),(1662,887309743919513732),(1663,824258248752439446),(1664,963870387829194903),(1665,25942680003083386629978382538154258800297690316804),(1666,136903694753975),(1667,17114341535),(1668,26599393536268200399020037),(1669,176480005865580),(1670,3578961113415845879816),(1671,37782510927669312105103380),(1672,3456776133339972999802994985281808532812906500),(1673,1441205211435089951),(1674,1441205211435032607),(1675,1135009372893569078),(1676,127008962560166),(1677,16711590041),(1678,84628386437707053687554068),(1679,11438129808479778914326),(1680,18112881600841156542584293692463513606),(1681,4353710854812477890582),(1682,229251731570713),(1683,2089190),(1684,2039897),(1685,118761685672086),(1686,193137688850243783865464389638),(1687,208915598762029),(1688,980472087565864149586362368006),(1689,2535571098588731946571302363709446),(1690,6936876267617840779204269000892438),(1691,2393542227302386202213211216969736),(1692,17114644673),(1693,17114644663),(1694,10883930309550351187974),(1695,2039961),(1696,8032705742153564118512365650313222),(1697,3578961113415846068253),(1698,65288746528717261757423752),(1699,1139537714687090857),(1700,12618104422856315822150),(1701,4381530368342877992108847482986632),(1702,1582216129874555527191914881269764),(1703,1040435979809480854),(1704,1967628966458137380985054450286598),(1705,896316943174353028),(1706,10256632915856673923093),(1707,887310293004501125),(1708,828755251310010501),(1709,26598766387492194846162952),(1710,12544348973408069263385),(1711,25502392427),(1712,63140865323836744350787136037151031302),(1713,7969822190145161461781),(1714,1582183947061197104456279076708358),(1715,16711606425),(1716,419240837358325359305714266051415610802180),(1717,828762948696850455),(1718,2150175607069896720337866078683142),(1719,3121495),(1720,6789090952341407989793),(1721,1441205211434917905),(1722,435579043897361967706576557386363226685446),(1723,980563363679120083354257047618),(1724,1693419988264427545),(1725,175926222782481),(1726,5940414601067699380272),(1727,208915598770227),(1728,175934678769712),(1729,14499438098204489588742),(1730,12987070831177568362521),(1731,175926222757905),(1732,8523220017553987633161),(1733,545000432607862813),(1734,140203236270255),(1735,1013430876934512793),(1736,4612231007312170688537),(1737,510089633608678640147733094534),(1738,15385147566806989996052),(1739,129757741736132),(1740,8043708269823272599732),(1741,9335169524312118607992),(1742,12544348967906618581012),(1743,1391681010508955668),(1744,208915598884961),(1745,1040432681274597526),(1746,234970917046957106232311787439121556788302328103043078),(1747,869295894495002769),(1748,828759099802157209),(1749,123159664853081),(1750,123159664336921),(1751,229256563482653),(1752,1878051627987050516),(1753,1148556456397602870),(1754,1040457421293019305),(1755,1040450275608395912),(1756,129672789981700228234543124),(1757,1026926279700283441),(1758,1035933478955040817),(1759,963875884916981809),(1760,14056905428458348773412),(1761,4612235505965941891097),(1762,1657456061760274480),(1763,1144013822497169554),(1764,1031425481550143621),(1765,982944340424173133789904551940),(1766,8523224525002509721750),(1767,1031438677166071941),(1768,6789194547778630516869),(1769,828757450534559877),(1770,9408668240540568248489),(1771,58035228527042230006104228),(1772,101167352135815),(1773,1013430326775750810),(1774,1148554806459080827),(1775,104465954168967),(1776,140203169136814),(1777,37783433354948290946506777),(1778,828762948696850591),(1779,229256563884124),(1780,9150409317708909805688),(1781,1657385143259897873),(1782,4381530368342878032642343640907921),(1783,169882935984220),(1784,84628386433217747979804692),(1785,35665710021103761037115412),(1786,6789217068525546537093),(1787,6789217068525546578053),(1788,1265564827108220953),(1789,8032626513990533241755717719015430),(1790,436896996167925789),(1791,7121298996998347890838),(1792,119988322805682997972582406),(1793,170158797699037393845380075860786378047494),(1794,1711436585126076493),(1795,1744480360882367976155257424183302),(1796,37782916774040687840886804),(1797,37782658542141654044090388),(1798,12544200349672228167705),(1799,154484940767252),(1800,1878069770264682516),(1801,208915598860396),(1802,8744788135113588580515),(1803,17047519335),(1804,11437373172956055117849),(1805,1008898681950707761),(1806,810740296265924657),(1807,126456722620457),(1808,1135043460841013357),(1809,138553767297148),(1810,125355600846948),(1811,1116976278525091861),(1812,7971828801270361252001118416846852),(1813,9187446923244502040729),(1814,17047683113),(1815,136354743484457),(1816,176475307679764),(1817,1026904284635504661),(1818,84628054283725385901482004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33da71bc6491215 0x11240534e398b52 0x11344f44e3b9bca 0x18b427a86829c7b) (w 0x141c37a89be9c7f 0xc9c11c82e88a0f 0xc74196872e937f 0xf446d44e418f9a)) (q (w 0x390e1968a7a9b53 0xe6a438c32d10e1 0x7a43884e45819e 0x360618d8d809c8f) (w 0xe02724c4251919 0x4bc1d84e4b8472 0xd7c1dd838a9c9b 0x39460e481929c9f))) (q (q (w 0xe0210fc607043d 0x19bc37440ff81fe 0x39562dc86ee9ca7 0x19b43774e578cda) (w 0x396e3368e049cb3 0x348a72ec215141d 0xcf40444e5f8242 0x3a407c870e8113)) (q (w 0x77e28681de81f3 0x2e2a730c1e91af5 0x10942304b8b86ce 0x39961e386d09cc7) (w 0x2482404c48b1011 0x2762733c9c30cf6 0x39a64ef89c716fe 0x39ae34d86a119e5)))) (q (q (q (w 0x1a8449dc93b08d1 0x39be24b84829cdb 0x12ca738cb551381 0x21e2739c4950a22) (w 0x2bf273ac5c30b7a 0x4e44138d9b092e 0x12842b9828916c6 0x27644e389df1cd2)) (q (w 0x30c06482b49cef 0xcbc5358c4e8187 0x21e4739882694d7 0x12845b1863d0c26) (w 0x39ce14285730272 0x20f273cc0fd031d 0x2d3c157483d846e 0x98c24c86309cf7))) (q (q (w 0x144e28984bc8933 0x272224cc67d0931 0x238a73ec9610d86 0x261273fc8d50d86) (w 0x36da740c94d0d86 0x2482036c06d092a 0x1a5a6dbc9130d86 0x29a741c5c30b7a)) (q (w 0x141c51d40a78a0e 0x7de28381f69477 0x212a561c5071585 0x141c589484b8a0e) (w 0x113e283844e9627 0xc2a53cc50714f1 0x141c00e430b8a0e 0x21a62838868803b))))) (q (q (q (q (w 0x4a00dc5070035 0x141c5af40138a0e 0x36662838d9896bf 0x364a09ec5070279) (w 0x141c70a4d938a0e 0x2ae62838ab89c2b 0x38ea09dc5070275 0x1a6c5f245078a0e)) (q (w 0x38ee5aa89ca97cb 0x3a164e086c312b1 0x29be0f38a6f08c5 0x3a1e4e786bf1381) (w 0x3a2648486bf1205 0x165a745c01d0ffd 0xe8c2ac4185830a 0xbec39b43a38df2))) (q (q (w 0x39842348e8d836a 0x34340c78d0908c6 0x3f434f81e70ada 0x27fc3e0879f170e) (w 0x47a0c7c6a1189e 0x168c5508151022e 0x1f443958c5f03b2 0xba4176802f0922)) (q (w 0x2df43ce879117da 0x28bc6368b891236 0x1e7c5c38c8f0d3e 0x47e07e86a1189e) (w 0x47c4e9867b1245 0xccc26e89af1ce2 0x313c4ff87c10c2a 0x15742bf865d0d42)))) (q (q (q (w 0x122c313862d0456 0x313c3cf8a2f1712 0x183c34f855d0d42 0x73c395807e823f) (w 0x12444c387d1177e 0x245c176802f0afe 0x47c4c7867b1926 0x2e1c30a83c3071a)) (q (w 0x3f4636879d0f22 0x189c32e862d0456 0x1e7c5178b890916 0x1a7c2ae86a1189e) (w 0x1974709411f8c1e 0x1a8462789ff10c2 0x2e242458627023e 0x1a84627879f145e))) (q (q (w 0x183c365855d0d3e 0x13742bf8904823f 0x23e433d88f1065e 0x384c4864aa18786) (w 0x122c313865d1542 0x28bc3e088611712 0x47c627879f13fe 0x157434f86a10c1e)) (q (w 0x15fc743411f8d96 0x27fc3e084dd0af2 0x387c3508333189e 0x2a8636583c3023e) (w 0x23c470fc32f09b9 0x2efc48688cf0832 0x241451787c117d6 0x313c675879f13fe)))))) (q (q (q (q (q (w 0x47c55088f91d12 0x47e1e1869f0d42 0xccc26e857f18cd 0x27fc3e0811f0d96) (w 0x2732550c6a1189e 0x2a844c14c678afe 0x241208fc11f0786 0x23e447f857f031e)) (q (w 0x47e1e186cb023e 0x260e2bc857f1d09 0x2d5473e84111cfd 0xdcc08f83df177e) (w 0x1e7c517869f0286 0x1b2a550c6a1189e 0x47e08f89839306 0x28bc08f8bc91541))) (q (q (w 0x1a8407e8c4f0f3e 0x47e365855d0d3e 0x10646db8e1f1d01 0x2a865aa8e7d1cfe) (w 0x2a820c2c5270309 0x1a7c3cf8a2f177e 0x1a8462789ff0f82 0x260c08f83c707b2)) (q (w 0x260a550c11f078e 0x1e7c5178aa119aa 0x1a7c07e86a1189e 0x35a208fc11f078e) (w 0x47c366498385f6 0x2a865278958823f 0x38b266ac69b0e9d 0x19344ee4db7823e)))) (q (q (q (w 0x36de6db890e9cfb 0x1f726f4c3691bd1 0x358273fce011abe 0x3a1637585ad0b3a) (w 0x3a1e2e485c110f1 0x6d43884e8991d6 0x1a840a3846905f6 0x39e45c484910fa2)) (q (w 0x2e1c51787c11d1f 0x1e7c4ff85a700be 0x18546278c151a1a 0x342407e88a1136a) (w 0x1a8434f856d03ce 0x387c4944e91823e 0x1f045df88eb0832 0xdf43cf89ff145e))) (q (q (w 0x2fac4f28e911696 0x242c4c689d101fa 0x47c1b9869f0d42 0x3a3a748c64f1697) (w 0x11a45c38a2f0166 0x3434592879f0b4e 0x23fc30a8c4f182a 0x15c468480fd10e6)) (q (w 0x14bc350869f03ce 0x2d2c52f8b4b1d22 0x25da297cb4b0ba6 0x23ac4cd8b4b880a) (w 0xbb422f802f032e 0x1be449484230472 0x366c33d83330b0e 0x323c5c48c6d0cba))))) (q (q (q (q (w 0x1a7c60a85990de6 0x2e1c07e89a1136a 0x1e743c8879f145e 0x47c62789ff0f82) (w 0x39dc2c641978d42 0x39de4e386330942 0x1be437a83170d1a 0x18540cb855d0ac6)) (q (w 0x47c4c6890b0286 0x242c39a852f1b6e 0x1741504197823e 0x18c418084910456) (w 0x1c0432e872f0f96 0x11a470981ab0f9a 0x18541998b531abe 0x1c5c60a85a10b66))) (q (q (w 0x27fc43087c10f3a 0x122c07e8b87191e 0x313c3cf8a2f1712 0x26844da869f0d42) (w 0x65c4f2890b1142 0x2762647c11f131a 0x27944858c8f1cd6 0x1b12647c11f032e)) (q (w 0x29ec3ee842b0c8a 0x1bac23481ab0b42 0x32cc5a98d5f197a 0x26844da869b0666) (w 0x21843e0811f1142 0x158c3508c4f13fe 0x26340cb89e5191e 0x2d4a0cbc11f1216)))) (q (q (q (w 0x65a647c6f90846 0xd9c5904cbd8c9e 0xc3c2cc8e509643 0x108c22688f7182a) (w 0x23d447c81430df2 0x15bc07e8db70d7a 0x2b626dbc197197a 0x365c35d890315f2)) (q (w 0x122c30d865d120e 0x28bc4308b891c26 0x36dc627879f13fe 0x14bc0cb8cbd0ade) (w 0x23aa0cbc69f0d42 0x30542d5852f8822 0x2b6468789e495b3 0x47c57cc69f0d42))) (q (q (w 0x27440cb856d01fa 0x1bca65ec64f023e 0x293c4ae4d0f8cf2 0x4c00e801e9b2f) (w 0x16dc5f64db78036 0x25dc19581169ca3 0x197433d83f91252 0x30542cc85a30de6)) (q (w 0x47c45089a1136a 0x110c4af411781fa 0x168e4ef86f90d82 0x45c2ae85631cee) (w 0x279c4f2841111d6 0x45e30a811f0286 0x1aec4e584a113e5 0x39de08b8b8d0c1e))))))) (q (q (q (q (q (q (w 0x3a2e009801b1d15 0x343a747ca4f18a1 0x37c0c64d0f8b86 0x16f42938ca90b2e) (w 0x10f44ae860f12aa 0x3a3c37c8443088e 0x1af435c84111a1e 0x45c73b86bd1b66)) (q (w 0x47c73e89e681bf 0x37e0cb8cbd01be 0x45e3618a4f12bd 0x12842c6418d823e) (w 0x1b042b989df0b1b 0x271c37c844312be 0x63608f8143031a 0x29c28b85730bf9))) (q (q (w 0x111c22288811476 0x1af474786f90886 0x32f40cb80df031a 0x116c0cf85f881bf) (w 0x1aec4e58573040a 0x279c65e80df032e 0x1a847284597823e 0x165c4774a3b8d3e)) (q (w 0x37c07e856f1476 0x32f40c6811f13ce 0x65a06fc64f032e 0x37c485890f195a) (w 0xdac6a940df823e 0x2e3460c8ba0831b 0x279c35d89cb01be 0x19244f34197823e)))) (q (q (q (w 0x65c4ee811f0b2f 0x9041978e6c832f 0x32b631f89d89477 0x270a65ec281014d) (w 0x63468c4d538c92 0xd9c1da4db3850a 0x19244e64e51889a 0x45e08b89c69cef)) (q (w 0xa1431e80390319 0x1afc4ef40398d66 0x1aec4e24e7d938e 0x63a4e2ce7d0d72) (w 0x47c4da80df0526 0x2be408f89d1131a 0x47c07e89d10ada 0x118c0598e8c831f))) (q (q (w 0x39e42348d0918fa 0x37c14981e71a1a 0x27fc3e08811170e 0x15c43508c4f0f3e) (w 0x2dfc4c44af98d3e 0xa1457c89850c92 0x34260c786bb01be 0x63c35e8af91299)) (q (w 0x2be44c54d099a12 0x2be60c786b91a12 0xa143248b7f1399 0x2be44e789c112b2) (w 0x1af435d86b901be 0x65c5278af9831e 0x258420888d49a13 0x3f460a85a90b56))))) (q (q (q (q (w 0x63c35e85711a12 0x1af40cb8aa115f2 0x279a0c7caf9031e 0x2e344f34af99742) (w 0x39f620288ee9a13 0x12cc5b185110d2d 0x2e2424585730942 0x15bc627879f145e)) (q (w 0x128e251863a8d2f 0x63c34f86a10d2d 0x47c4f386bb1396 0xac2746c6f90d2f) (w 0x80c1858a0505e2 0xa1403985170bf6 0x3a3437988a314f2 0x3f42b18c150b32))) (q (q (w 0x1a5c06f8373138e 0x47c739811f031e 0x2b3a60ac18f01be 0x19244f589c31cce) (w 0x261407e856f164a 0x1be421186bb0d3e 0x12845e8863c9ccf 0x30547338bd18ae6)) (q (w 0x37c142818f0d2e 0x305666a89d88d2f 0x1a7c34d8a51159d 0x47c4e38563182a) (w 0x313c4ff886101fa 0x63c08f8e730d42 0x1a5c08f89e501be 0x18ac337892094a3)))) (q (q (q (w 0x122c32e861b1386 0x28bc4308b891c26 0x173c627879f13fe 0x50c34f86a11392) (w 0x63c5e886bb01be 0x1a5c52880df050a 0x16362b9858c81bf 0x1b0c4e38af90286)) (q (w 0x37c0c7811f12be 0x12cc28889548c37 0x122c2b984a116c6 0x313c3cf8a2f1712) (w 0x186c35e8c510ade 0x63c34f86a101be 0x186e69d8d0881bf 0x37c4ef86c112be))) (q (q (w 0x47c30d4697823e 0x1a5c35c86bd12ba 0x293c2c640df81be 0x279c0a181170c37) (w 0x168c06f818f023e 0x47e06f811f13ce 0x47c0a1861b1d1d 0x365c06f818f032e)) (q (w 0x47c35c86bd032e 0x134c41340df81be 0x3c4700411f9bd2 0x37c1e488cc831f) (w 0xa2441341978d9a 0x183c5c28b7f0272 0x11845ef82a08273 0x65e0cb89e68b47)))))) (q (q (q (q (q (w 0x5b4185803f0559 0x59a30dc069006e 0xec401c8d590616 0x1a41e282850766) (w 0x29460f08e6c8d2f 0x37c4668b8317e9 0x323a0cbc19713ce 0x1a841bc89ff0f82)) (q (w 0x8e45768b68959f 0x284406f8acf0456 0x1b341e480df115e 0xde440485389423) (w 0x219c4308a590e32 0x232c6d585a90dd6 0x1a7c34d86a11186 0x20266b3860f01be))) (q (q (w 0x22bc4658e6b1189 0x28444048d6701be 0x7ec0b84809832e 0x2bb603880a69423) (w 0x284217bc1d505ed 0x4cc0534a1180e2 0x29e41d683af0516 0x359c45c4b839bb2)) (q (w 0x32fa404c80901be 0xdec1bc803101e2 0x2d544044bd18d42 0x230435f88c69013) (w 0xf2406f8a970d7f 0x20245aa80df0d7e 0x2a7c22f46bf97b6 0x97404180449013)))) (q (q (q (w 0x2bfe13e8afe8107 0x2f7e6ec8a791095 0x1afa5fac33f056d 0x2c42d146bf97de) (w 0x37a424181eb025e 0x125c115824f0ece 0x2bf45b4892917c6 0x6ac32e866f0b42)) (q (w 0x1ba46598d5f0dd6 0x1f044308b5308d2 0x26d43ce89ff0e2e 0x37c46488a31342) (w 0xccc34d86a108e2 0x1c5e144863c8b47 0x17dc29584a518fe 0x21e46f485bf0d6e))) (q (q (w 0x8ac31684970926 0x228c2c085a306f2 0x23ac4e881ff0c1e 0x232434d86a108e2) (w 0x106449444a581be 0x37f44758acf0472 0x323a2d1c9c70d42 0x16a43758867140e)) (q (w 0x168e34d85a313ca 0x21e42de85170bf5 0x114c53c81f71a1e 0x37c46488a30df2) (w 0x25da2fbc5a313a2 0x12944f24767980a 0x271448585a30bee 0x26340cb890b0e6a))))) (q (q (q (q (w 0x37ec5a544a58d7e 0x27fc0ea88eb0f82 0x1a841bc8e6d14a2 0x168e19988a1136a) (w 0x168c115857b0271 0xe342a186330d8a 0x4e639a80df1192 0x7dc43c85c314f9)) (q (w 0x1be42aa84530a4e 0x228c09c89d10aee 0x4e606f88c9026e 0x1bac4338a5917a1) (w 0x22844d0869b0b52 0x150c1c686330ed2 0x21e428a85fc8b47 0x1be42298a7903ee))) (q (q (w 0x27442bb85550a4e 0x65c09c89e50b46 0x4dc485898d1146 0x37c35f88c9094a) (w 0x4e4637890a8273 0x2ca441341398d7e 0x26c2252c33b067e 0xf145ef80a70d66)) (q (w 0xbc6a645a3850a 0x109c21485f789ca 0x20741f582ed0c46 0x1e5c3ce860d0f22) (w 0x1b1634e869b0d42 0x1e44311848d1335 0x1a743d887b31036 0x10a41608a0e8ed3)))) (q (q (q (w 0x1da41f583ef084e 0x1b141bf810501e2 0x10144bb80d90b0e 0x64474381a302e6) (w 0x26844da869b0d42 0x223447546c59142 0x2f44ec866b0d8a 0xecc30d8de88d8b)) (q (w 0x1da61e288a30762 0xdfc3cf855f15c5 0x12f40b8848b01ca 0x1d415a80c3018a) (w 0x271c1e2869f0d42 0xa143b481330b46 0x228c06f88c9138a 0xec434b8de88f67))) (q (q (w 0x271414283c51146 0x2d3c18d86c49037 0x1a7c3508aef056a 0x2a40af815b0aba) (w 0x4bc0b084a51252 0x37c46483c5050a 0x1ecc40d81330b46 0x37c46489c51146)) (q (w 0x4cc06085a282c3 0x8ac14283c51146 0xcec55389d88d8b 0xecc6f48a7916c2) (w 0xf1445186c50762 0x3704374433b850a 0x12f433789d90916 0x1a6c57780c3169e)))))))) (q (q (q (q (q (q (q (w 0x1bc25289290d3a 0x1cb2362c3c5050a 0x151c50685d70576 0x1fc24e87290e4a) (w 0x14e4245848d096e 0x41408180f105d2 0x1fc43c9871913b2 0x21845a785a915ba)) (q (w 0x30c2ae885b10ce 0x2af436286e915de 0x1294494832f0cde 0x27942d180a900de) (w 0x58408a8133025e 0x26d434f869b1036 0xf1445188a11342 0x271419d8285138e))) (q (q (w 0x44a0b0c0df1192 0x5c42fc8d590b8e 0xa14097820906e6 0x206c09985a300de) (w 0x37c46483c5138a 0x37c46485811146 0x5c22a3c16113a2 0x29641bf80e50b02)) (q (w 0x24a433786e910ce 0x168c0378209094a 0x279440d8133025e 0xcec0b089d10a8e) (w 0x1a6c35089c5050a 0x37c46483c51146 0xcee01f82b682c3 0xb3453d454780ea)))) (q (q (q (w 0xbc1658a0d058e 0x5d429f819d09ca 0xfac1f485ab02f2 0x209c08f80cd0846) (w 0x18343ad8a2f0a8e 0x1a841bf87970f3e 0x26844da869f0d36 0x5b4072827d1142)) (q (w 0x23ac06280a90392 0x4dc03a816f03f6 0x74c06f88c9078a 0x5bc5908977018a) (w 0xf140b0813700ea 0x2f7a08fc0df1192 0xb1e09b83c51a56 0x37c4648161023e))) (q (q (w 0x47c10489d0823f 0xf14163806f02de 0x37c4648161026e 0x42c0838826823f) (w 0x582163c1fb02ce 0x47c06f88c90af6 0x47c2bd8768823f 0x263409c8161026e)) (q (w 0x65c06f86bf1192 0x4e61b989aa823f 0x58647a86c31205 0x4e2165ce011a61) (w 0x368209cc11f1a7e 0x4c09e42cd8d36 0x10ac3368e02827b 0x118437486eb1abe))))) (q (q (q (q (w 0x7540f487c110c2 0x1a841bc8e6d13fe 0x743f045478d36 0x3a122d1c0130036) (w 0x27fc3e088611a2a 0x1a6c35083790a8e 0x22d436188c08a8f 0x1b160fd80a68d7f)) (q (w 0x2d5406f8b1f0d7d 0x10ac19284608e5b 0x4d403780a68ed3 0x27aa3d9c16b02e2) (w 0x1cb409c481b94e6 0x6c4194139823e 0x32a46cd8b688e5b 0x187c5bf82270442))) (q (q (w 0x124c316488d8c1e 0x26c633e88789357 0x283e12e824b104d 0x19fc43c8527188d) (w 0x21e085808694a3 0x118c272802f1a05 0x28bc3e0819d0a7e 0xdec3cf89ff0eb6)) (q (w 0x40c2d58337064a 0x1a7c35081e11a86 0x188c3b485f6954f 0x1e4440e87c105da) (w 0x7a40f0879d13fe 0x28ec197837903aa 0x1a7435082410cd6 0x1a7621184628bef)))) (q (q (q (w 0xb8420c8aa711d5 0x4e44c688a1136a 0x21e40c28ad2959f 0x182c7438af1092e) (w 0x2dfc446827f00ea 0xcbc6a188eb1146 0x23243508acf1252 0x271c36089df01be)) (q (w 0x263408f895f0d86 0x3a2437941858272 0x17dc4948a51154e 0x22844da818513b2) (w 0x271c36089df131a 0x4e408f895f0d86 0x91410a8394830b 0x29cc2aa8b53022a))) (q (q (w 0x65c17089b10a4e 0xc442d8a1b0c2a 0x151c3508a5906f6 0x398439787711342) (w 0x1da445089b51a2a 0x16a43758867140e 0x257c34d86c3138e 0x26340c289e5023e)) (q (w 0x206c49443958272 0x17dc1ca86288bef 0x16a43758867140e 0x277c0cb869b0c1e) (w 0x257c2a3822b0d82 0x26840c289e5023e 0x4e44c688a1136a 0x345461b837a872b)))))) (q (q (q (q (q (w 0x281c52c8e610ed2 0x3354121823710ce 0x151c350839513b2 0x6144f2811f12be) (w 0x263445089b51342 0x39d453e41858272 0x228c37a868b03ee 0x151e37a8196872b)) (q (w 0x21e42df847111d5 0x7dc2fe8a7d09de 0x1a6c35085470d16 0x27441ca89e51146) (w 0x277c36189c7030a 0x232408f895f0d82 0x15ec09c819701be 0x47c4af86c3138e))) (q (q (w 0x47e09c80df1192 0x2c8c1ed8b550d7d 0x4e608f80df0d9a 0x61610381f5014d) (w 0xeb22a3c2630c5d 0x17de6f488270512 0x1ed40388315014d 0xad235fc60f16fe)) (q (w 0x14ba3b8c2851b26 0x293c0cb4a518206 0x2a444464a7d823e 0x1b0c4e3811f08b6) (w 0x4e406f88c912be 0x19c403e82ec954f 0x1be422386be959f 0x271c08f88a302de)))) (q (q (q (w 0x23240cb895f0d86 0x29f4553813901be 0x15745288ad895c7 0xe544e8811f15c6) (w 0x65c4af86c3138e 0x29f409c80df1192 0x1b0c44689c6872b 0x209a446c13912be)) (q (w 0x2ae458882b7007e 0x228c08f8171111a 0xe540988135154e 0x1b0c4e380df1192) (w 0x294609c8a7d12be 0x4d4053806f1119 0x257c36189c7072a 0x363406f88c914fa))) (q (q (w 0x4e44518197023e 0xdc41138d18911b 0x154437c86b7087a 0x4c44468a510a9e) (w 0x257c36189c7072a 0x232408f837314fa 0x183c0cb80df0272 0xdc637c8196844f)) (q (w 0x2a441cac7351215 0x36340c2822708b6 0x228c06f88c9032e 0x5ba2a7c139023e) (w 0x37c09c88c900e2 0x61411387348aa3 0x37c46481971b1a 0x89e08f81391146))))) (q (q (q (q (w 0x1044089803f00cd 0x4c4113890b0f66 0x271c1b88b130aa2 0x29f44af86c30a9e) (w 0x65c4518d8d030a 0x47c09c80df1192 0x257c3618a8506e6 0x37c09c88c914fa)) (q (w 0x128424984b880cf 0x65c5b18878832f 0x111c45184a10d7e 0x1b0c4e3822786e2) (w 0x279c08f83c112be 0x1cd409c80df1192 0x232422d8a911216 0x2a1409c811f01be))) (q (q (w 0x47c1e0895f0d86 0x153e09c80df1192 0x2bca2a8c2851b25 0x45c4f346bf8266) (w 0x89c08bc139023e 0x4e406f88c913ce 0x37c4648a85023e 0x89e08b85430272)) (q (w 0x3941bf822b1b4d 0x242c43387b314b2 0x1a6c3508e6b0dd2 0x37c46481170a9e) (w 0x111411389d90cd2 0x279c1b888a31626 0x4e403389e5023e 0x232408b8543150a)))) (q (q (q (w 0x612033c13901be 0x47c4f380671b1a 0x37c09c88c91146 0x277c3608c7680cf) (w 0x19e08f813900ce 0xf1460d41178c9e 0x4e60c683b0823f 0xf1414280370ab2)) (q (w 0x2e8409b8117121e 0x37c46686bb1396 0x4e468c422780ce 0x23342bd82268273) (w 0x19c35d89cb01be 0xa1434b8138844f 0x16a456f4139878a 0x6141458ac686e3))) (q (q (w 0x954496454f8782 0x27740348a3b055a 0xc2c1b48e7b0fb6 0xa1408f8ba30762) (w 0x264408b890f078a 0x4dc11381c90a9e 0x2e8446688ab1396 0x89e03386bb01be)) (q (w 0x205a166c9fb0599 0x1cb234bc5c10b92 0x2312350c013003a 0x1aec4608b7f0c92) (w 0x37c08b88af050a 0x2d846a946c180ce 0x47c385812f0ffe 0x45c4818285078a))))))) (q (q (q (q (q (q (w 0x282a396c0670d76 0xad4115831b18d2 0xa141e2807515de 0x52e2bd814a8e6b) (w 0x2d846d946c18d82 0x281c4f5488d850a 0x2d8c4aa49fb90a6 0x1d430584bb09da)) (q (w 0x45c47a857b0942 0x13b662880df116a 0x19c35d872d1181 0x1cd44b7472d81be) (w 0x26143968423089a 0x240c06f88c1044e 0x1cb603386bb022e 0x377c1d685510071))) (q (q (w 0xf14142872d0886 0x1aec06f88c11206 0x1b0408b822700ce 0x45e03386bd09da) (w 0x2422071c18301c5 0x45c03386b90c9e 0xc6c5828dbc8307 0x5bc07281c918ba)) (q (w 0x25d44c5807502da 0x2e3409b83c51642 0x231c35e895d0306 0x45c36389c501be) (w 0x231c2bd80670d72 0x45c36389c501be 0x1c0a06fc0670d72 0x19244eb4183846e)))) (q (q (q (w 0x19c35c811701be 0x1af44ae8b8d149e 0x19e03381170d72 0x339a06fc6130e2d) (w 0x9644134117996a 0x7ec56142278492 0xc9c521416582ca 0x1b066b389e689db)) (q (w 0x209a38bc3c50d99 0x1b02396c109021e 0x3fc1bc473597ae 0x13c604889281ff) (w 0x13f44cf48c78096 0x1c7403082a09213 0x2d9c0828bff0602 0x11841c0835306aa))) (q (q (w 0x29141938239147e 0x255670080fe8e3b 0x25d60e681dd0e19 0x59206ac17f01a9) (w 0xd345c9416582be 0x8ac18d837908c2 0xa1403a8aef056a 0x42c403417f878a)) (q (w 0x281c52c817e9317 0x1b042ae86c910a6 0x30aa0bfc7351292 0x264239ac5ab0206) (w 0x1e8c4bd417f82fe 0x5fc20b89e907fa 0x11a24cfc9d50d82 0x105449689c5864e))))) (q (q (q (q (w 0x34824ebc8ef03c2 0x175c19883210dae 0x28e437586ef0bde 0x275c4f485b11482) (w 0x281c51288110b3e 0x1574429884910a2 0x7844de89a91152 0x243c4e58ab311de)) (q (w 0x15ec4cf817f0d82 0x12224cfc99113aa 0x56c25186131bea 0xa1467f83ad025e) (w 0xd7c1dd8dd9133e 0x144576417f82fe 0x12c027854c8913 0x153632389e28947))) (q (q (w 0x243a4cfc90f02fe 0x280c2e5454d8a9a 0x16144f345cb93ee 0x1a9c56e499f933e) (w 0x33fa51dc1031bfa 0x94400f428f851e 0x105c4eb4a4384ca 0x29461908d5093af)) (q (w 0xeca53ecd6f1811 0x1182553cddf197a 0x3946b84ac7964a 0x2b8e61686c895b3) (w 0x7bc3624aed987e 0x1bc0fd81668d8b 0x59c0f780a695e7 0x2c46034810b15e6)))) (q (q (q (w 0x2142594c10f0715 0x20c2784b619022 0xc7421c4083892e 0x13c62318461016e) (w 0x2a9a5c9c2810559 0x59c0e481ef0d3a 0x385a34ec3c515e6 0x1162041c0750106)) (q (w 0x91c43482ad0672 0x24b222cc27d078a 0x1c2c211845913d6 0x4bc1e280830fb6) (w 0x264403a869d0266 0xce419f80a68107 0x1f6a123c247055a 0x56c08581071582))) (q (q (w 0xf146c588ef0106 0x267c2bd82df13c6 0x1b244298a0702fe 0x20e4ea89e70aba) (w 0x56e29280cf0a95 0xadc12d864113b9 0xd7c03a8ac3018a 0x278c4f380831292)) (q (w 0x59c4cf83c502fe 0x3164cf83c500ea 0x3140978dc70715 0x20c4a483c506be) (w 0x9f415940c5933e 0x43c6e3817f8fb6 0x252403a80c50212 0x16144cf83c50106)))))) (q (q (q (q (q (w 0xc9c11c82a08107 0x1ad40c68b9a818b 0x1496198870c88b3 0x259234ec23d1415) (w 0x2fc5614869945a 0x4dc4cfc16d02d6 0x5b4035818c954f 0x2e8609b8559154e)) (q (w 0x25564aa83551779 0xcc619881e91471 0x1cb22cac5950a59 0xd7c09b8aa71b46) (w 0x6d42a44ba38776 0x4240878484977b 0x4dc55385591b46 0x1b3a2acc3bb06be))) (q (q (w 0x100c4884bd18792 0x306e0568438982b 0x304c560810b0909 0x30ae1e281371742) (w 0x4bc0b780c71585 0x12e424b8ad319fa 0x1d41e28aff0976 0x12e457f8e6e985b)) (q (w 0x30aa61bc8a313b2 0x2e861e28ba1020e 0x30ae1428b4f15dd 0x31a6084812f02d9) (w 0x21e24b8263010d 0x24b42d4841913d1 0xcc40ea871c98df 0x23f4660471d938a)))) (q (q (q (w 0x106456f89e898ef 0x2754637840112f6 0x1b244248a25125a 0x27546c588ef0ad6) (w 0xe340a1871d13ce 0x281c4de89a91152 0x1b24429878314b2 0x27544f3856b121e)) (q (w 0x142425a471d9322 0x7242a585ef093a 0x122c0b68171022a 0x19dc36c8b5898df) (w 0x1bbc3758d2f0cea 0x26f44d48413125a 0x16a41a58033144a 0x281c4eb89e91792))) (q (q (w 0x1b244248a0310a6 0x28e25acc56b0a3a 0x2f9c198846314a2 0x2d6447781e114d2) (w 0x15644e589d713d2 0x204438e89490a9a 0x21244288a07144a 0xe3448786c910a6)) (q (w 0x15ac4c888a90106 0x31ba2a6c9e713aa 0x1fc41a5853b01ca 0x20444248a03108e) (w 0x14742b586c910a2 0xad418d8a388ab3 0x7240fd80a70502 0xf144558171037a))))) (q (q (q (q (w 0x275e12083808e3b 0x28b4528c40512f5 0x16a44f4871d01ca 0x214c52c83c50ab2) (w 0x2e844e5856b0d92 0x26444ea8d8b11de 0x1d4041854d13ce 0xcbc51c45598a9a)) (q (w 0x33725acc92d0e3b 0x20c1e28c691b8e 0x2e862ac89490a9a 0x371c5d0810f02fd) (w 0x153404183c518d2 0x153403a85591292 0x153628f85d882ff 0x20e0bf808317a1))) (q (q (w 0x38a0bfc80f0e5d 0x9443dd40e38a52 0x2e421c455984ca 0x18e4110828c8173) (w 0x4c407142218c7a 0xccc73140e386de 0x18e65db8c82851b 0x203e025804d0739)) (q (w 0x28225d0c1d51c8d 0x183c57d4be78206 0x38e08380e295f7 0x209a043c06b010d) (w 0x12e2634c25104ca 0x118a637c49b0086 0x2fb265ac1031c62 0x10644884cbd8a42)))) (q (q (q (w 0xf543674cbf882e 0x254607889509983 0x335628e85210251 0x287a66ec4970c61) (w 0x1d040944ce786b6 0x215411983789a07 0x338e0828ce29a13 0x32f2690c0bb0bdd)) (q (w 0x29242a04cbd81e2 0x4142478ce31a57 0x354610a82789a63 0x11c26a9c32311c5) (w 0x6f40534d59869e 0x3fa508c10d1422 0x3fe397870d18b6 0x23ac62dca191629))) (q (q (w 0xd94084838a9adf 0x365e0e680fe9ae3 0x296423489550a49 0xbe472e4525940e) (w 0x11842318acb016e 0x7a41968b3a9b43 0x369e11987030e5e 0x3c46d0842514a1)) (q (w 0x2de468a8bc1020a 0x214c50d8a0714b2 0x362c36488ef108e 0x26f44d488a90ad6) (w 0x27540418963069e 0x36ae69f89e71322 0x4942eb88150f79 0x105449648159a2a))))))))) (q (q (q (q (q (q (q (q (w 0x1f04531843a9b67 0x23bc4bd8425191a 0x27544f3841707fe 0x252404189631322) (w 0x36ac4a48d1b1b56 0x1174690872e9b57 0x36843e68d750856 0x41436b86d909c6)) (q (w 0x33346128d150dde 0xd3c65e85cb1782 0x16a44de89a91152 0x281c4238a1b0ad6) (w 0x2124512885314b2 0x27a421d88511022 0x21c46ba445d9322 0x1b5c36c84e3191a))) (q (q (w 0x309437788ef125a 0x22a41fe83fb199a 0x15ac2d489bd1352 0x21245128853140e) (w 0x25243d1897b0876 0x27546d589e908ba 0x11764c8808312c6 0x3682438c6771ae9)) (q (w 0x3486018883f019e 0x34546978e431ae9 0x28f433a8dee9b43 0x34bc36c88709b7b) (w 0x1f0443086eb0dde 0x16a451f832713fe 0x39046ba4871869e 0x1bbc69786771b83)))) (q (q (q (w 0x31126e3cd150b52 0x2f04377848b0456 0x31164fb8a25184a 0x21c46facb1f121d) (w 0x21c64de89a91152 0x380e68a8d331ae9 0x23ba165c2cb0529 0x2fb40818e318802)) (q (w 0x2b7c375897b0d4a 0x27a4496834f0b52 0x35cc1654e4193aa 0x2f046fa82cb9a2a) (w 0x22a4720886714b2 0x16a465e89bd1352 0x11744f38871069e 0x20c4b18dab13d2))) (q (q (w 0x31143df89d51322 0x27a44ea85a913ba 0x21c604189631b56 0x16a437586a50c39) (w 0x3504234461d869e 0x2834215870d03d2 0x2f0450482371a42 0x219450d8a591022)) (q (w 0x345430e885b10ce 0x32f44de89a91152 0x18761a785a91a62 0x30945e086210ddd) (w 0x18743df89f7144a 0x2644041896310e2 0x36ac4f489d50b52 0x23bc0818b5a8c3b))))) (q (q (q (q (w 0xd3c70184e30802 0x1b5c56f897b0dde 0x1bac36c8dc7125a 0x22a44d489bd0b52) (w 0x21c64ea89631322 0x3c41658b09121d 0x219c52c8bc11412 0x26f44d488a910e2)) (q (w 0x36ac4f4845d13ce 0x157404189631322 0x3292165c9d50c3a 0x21c63188629092e) (w 0x27746de8a351079 0x197447780e310e2 0x8ac4bd86d70db2 0x1bbc081810501e2))) (q (q (w 0x38445e08adf0dd6 0xb2c3df89f7144a 0xd3c30e855f1396 0x22ac4de89a91152) (w 0x27542d4808312c6 0x24b2071cdab13d2 0x22a46e382cb87f6 0x25ec36c89bd1352)) (q (w 0x18762d486eb0db6 0xfec49686750921 0xcc27187010f96 0x1efc5018c251792) (w 0x1bbc4de89a90c3a 0x25ec36c86d70d4a 0x18762d486eb0db6 0x323421283fb12f5)))) (q (q (q (w 0x2e5a41ec41311de 0xff4477887183c2 0x20f44968b7b12f6 0x252430e8867140e) (w 0x258c6d589e901c6 0x318c4ea89910106 0x279c071894907aa 0x34546e0408388ba)) (q (w 0x11ec5c488ba81c7 0x1f24248445d88fe 0x20f642a83788c3b 0x1a8251ac3551979) (w 0x375a5adc5c90b82 0x142c2f74b97850a 0x162c2dd4c458b4e 0x14840be45bb98da))) (q (q (w 0x2bdc22f4c638a3e 0x324257bc3270472 0x27dc708837b0b42 0x329602e81569923) (w 0x267265ecd2f1c85 0x3486240847b0c46 0x119a6d5ca031785 0x2e9619b850d174a)) (q (w 0x54a645cc8b1785 0x32926e0cc090e8e 0x12c7034ca581f6 0x37d61ab89769b8f) (w 0x1cba5a0c2511681 0x9343dd4e0383c6 0x141212fc8f104be 0x97c129824904b2)))))) (q (q (q (q (q (w 0x14742b0853a84bf 0x156612d85589c0f 0x390647b83fd119d 0x1baa721c2271215) (w 0x104c4924e478b42 0x15dc6094e5d91ce 0x16d424685389ccf 0x262e083898a8b6b)) (q (w 0x355a735c13502dd 0x289c52342918522 0x28946af8c909cdb 0x39be01a88549923) (w 0x2a9a287c50f0d31 0x63c5e04e7381ca 0x86c13c418f9412 0x329e0e88ca69cf7))) (q (q (w 0x365a742c679123d 0x11842318337064a 0x35ea6cbca0714b2 0x35ee42a8d69194e) (w 0x380a744c34f189d 0x15fc7324e0383a2 0xf741e988b29d1b 0x3a4633e89a29d1f)) (q (w 0x19ce2d986730dcd 0x322a749c56f0d91 0x4546044c8b8d4a 0x35ee1a98d7a9d2b) (w 0x276a74bc339014d 0x3dc0a84c199832 0xd429e4e9983b2 0x2de45b686ad1af6)))) (q (q (q (w 0x280c4298a59140e 0x3f42b786c91092 0x2f3e0ec8bce9af7 0x21ca74dc1dd08d1) (w 0xd541bd4e9d8c9e 0x308c4944e9f81e2 0x30561ff8c149847 0x2322750c06f0559)) (q (w 0x351c4a1496992d2 0x2fec4f84ea39282 0xd7c0f24bfb878a 0x3a962ee8c5483cb) (w 0x22124c5c10d1315 0x19c5654ea78aee 0x20fe033883e9597 0x2a726c5c0671b15))) (q (q (w 0xda40ac4a9d840e 0x37de1e88df682b3 0x348a027c04f1211 0x19c2c8490980ce) (w 0x348e0338df28b23 0x182a6f9c6c31cbd 0xf145ef460b8af6 0x91e00b824697bf)) (q (w 0x2de2588c00d1621 0x19c42e4b7980ce 0x141e6ec850690bb 0x330a30dc00d0c35) (w 0x13ec05c4cc38902 0x2fa60338be88173 0x1dc214ac0670529 0x19c5e74771877e))))) (q (q (q (q (w 0x148e2ce8522979f 0x1aba40ac6c31029 0x157c39a46af8d86 0x141e1b385068e6b) (w 0x38a25d2c1e91749 0xc7465e4e29820a 0x369e11f8da6997b 0x397e202840311a1)) (q (w 0x3a8e32186491d45 0x3aa647584171289 0x31fa751cea31221 0x1652755c013003a) (w 0xdb474c40e181c2 0x16561dc8dcc86db 0x320a6e6c3b91751 0x34c6e34ead93d6))) (q (q (w 0xa141da4eaf835e 0x3ace1fd89289d63 0xe2a75ac423176d 0x255275bc10f04ca) (w 0x2a7c5e04eb9953e 0x209a75ec9eb1d77 0x10c24140df81be 0x3afe19487968087)) (q (w 0x2f8a760c0f510b9 0x1674761c6770cce 0x2eae07a8baa9d8b 0x3b1e1fe83fb11a1) (w 0x3b1c46984011221 0x233c20988f09d8f 0x3b2e54f89c49d93 0x209a766c51d1589)))) (q (q (q (w 0x33765a08c6919ba 0x24a2767c27d104d 0x3af2768c32f082a 0xeec5ca4ebd8482) (w 0x303c29e4ed386be 0x540068832981f 0x3b5e08183809dab 0x3b664a184a11279)) (q (w 0xe02684cd091419 0x342476dc105047e 0x39be7378b6c9dbb 0x3962723c6d91c8d) (w 0x138c0e04e598b66 0x1bbc6128caf0dae 0x28947238a030dd6 0x391c72c8d609dbf))) (q (q (w 0x108c1fd88229dc3 0x2bb635d8aec9dc7 0x1bba772c32f1dc5 0xff449b4ee78cee) (w 0x33da774c423126f 0x16dc7718ee50cde 0xc0c2874ee39dd2 0x76449b450f811e)) (q (w 0x1fa49bcee30846 0xb617582e9005a 0x29ea771c5b31dcd 0x2f5a772c9951126) (w 0x1b24774cb8d1b9a 0x1aec5718d489dd7 0x298c70986c895c7 0x288c4f34eed944a))))))) (q (q (q (q (q (q (w 0x109453989631ddf 0x32ea778c93712ee 0x396465dca7b1ac2 0x28947238ef39abe) (w 0x3bd64298849140e 0x3bde27e8d491359 0x26a44de88a91de9 0x10944b1835f1dd6)) (q (w 0x29cc4bd84270852 0x24dc2118ef10ade 0x26c64d88928926f 0x2d92529ca5319b1) (w 0x23c448386bb0cea 0x48452a4b659206 0x3f4744856314ab 0x3b964d68ee49dd7))) (q (q (w 0x1c646278e6f155d 0x3f4433886114b2 0x1b6436b8cba9cdf 0x25145f589d09977) (w 0x24bc5f589589de3 0x3be67238a009deb 0x23cc4a08ed91b69 0x190c32786491286)) (q (w 0x38d277ec68f1df7 0x21847794e358356 0x3bfe7238ef38f82 0x150c463874716f9) (w 0x13fc77b47478ac6 0x22844da8ef29def 0x3242779c8611c8e 0x280c5b68c0f006a)))) (q (q (q (w 0x16cc429884914b2 0x302e2b78c0b0d92 0x26644d780fd00ce 0x2db2780cbeb112e) (w 0x3c0e11c89bf1546 0x3c0c0e881e31a59 0x34b633780fd09da 0x8ec5128e591921)) (q (w 0xccc2348ae90f7e 0x3c162b78b789e07 0x218477f4f0781fa 0x26f44548c0a9dff) (w 0x302e07e80671352 0x3a24784c9ff1dfd 0x22a44b1842b085a 0x24dc4a489a9137a))) (q (q (w 0x7647184f0b94e6 0x243c6968f03125a 0x22a4785838d1d1a 0x275407e89a9137a) (w 0x25ec60589e717d6 0x34b653989371292 0x109c2148f091179 0x26f44a489a91a5a)) (q (w 0x24de49b8a731152 0x66a696cb610d91 0x1aa43484e318b56 0x1cdc014853d0d4a) (w 0x55c48d85d90bda 0x17b6399880518e2 0x18a348c5d313a1 0x55c2f682cf0006))))) (q (q (q (q (w 0x2643c5870d0e42 0x23b42e289d28133 0x174400d8eaa859f 0x277c57d89d88ba3) (w 0x17ba4efc6450c96 0x10944ac4eab8a1a 0x35943824f0392e2 0xd4417d871b1c6a)) (q (w 0xccc2f6470590a6 0x28bc5c3879701fa 0x17b60f3879f1022 0xe4a04cc3330131) (w 0xe4e74487971436 0x11a2692c8551a49 0x1b245bc8b250e0a 0x1efa382c0fd00ce))) (q (q (w 0x398402d87b71a4a 0x182202dcb67086a 0x1c29082d10cb2 0x371c2f68ca10f0a) (w 0x2cc517872f0e22 0x31743cb879f14d6 0x19c02d88bd06a2 0x3f40ab81511c6a)) (q (w 0x16e1a78b78800f 0x1c1427e84ff15c5 0x19c07e87470ac6 0x19e457e44359dd6) (w 0x19fc37945ed95e2 0x3c144f3467f8b86 0xffc4a4834f01ee 0x24dc4f4840511de)))) (q (q (q (w 0x29cc4b1842512f6 0x398404c474799d6 0x26f44548e1f09ba 0x20443e0856d03ce) (w 0x1e7c4ff8b87145e 0x10b42158e890f2e 0xffc4a480fd13aa 0x10944bd89cb0e8e)) (q (w 0x29cc4b1893713d2 0x3ba42b7871c8133 0x2641af8415125a 0x105c477842303b2) (w 0x1d1e539893713d2 0x3bba3dbcb33177d 0x1d1e53980990e8e 0x10144bd835116f1))) (q (q (w 0x24dc4f48af191de 0x29cc2b78b3381fa 0x34940ec87049a4b 0x2641c689bd1152) (w 0x279c2b787471292 0x33ac4ea470594e6 0x1c1653989cb0e0a 0x25ec496832f18b9)) (q (w 0x1a62ec4050832 0x1efc3a484dd05f6 0x29cc4d489bd1152 0x25ea003c56d03ce) (w 0x172c45e85ab1cfa 0x1c142b6800713ee 0x27a43a3894901fa 0x29cc04c838d126e)))))) (q (q (q (q (q (w 0x76407b819a800f 0x1c1674189d48133 0x24dc539841713d1 0x1a3a3a3ca7311de) (w 0x45474c4d259092 0x76420a8b589acb 0x158c49b89e90e8e 0x1c53989e70d76)) (q (w 0x1d1c59989488e8f 0x29cc4f380070ac6 0x2ccc0ec84349667 0x29cc4f387471292) (w 0xd445f64435800e 0x16644a4897b01fa 0x27a43798417080a 0x158c28e893714e6))) (q (q (w 0x2fbc0c94747800e 0x24dc0a18a6b0392 0x25ec212896306a2 0x1064378892d14e6) (w 0x27a420b8949080a 0x23bc3a38435126e 0x294c74c474794e6 0x10944b18a65022a)) (q (w 0x27a421183ff12f6 0x1c2b18a73126e 0x294e3a380f7086a 0x24b41e38239121d) (w 0x2db408a8403075e 0xd4452c8e9912f6 0x258c3f78749069a 0x3bac70685cb17da)))) (q (q (q (w 0x1bcc2cc8a531292 0x24dc53989e90846 0x10d400385630a3a 0x294e3a380f703b2) (w 0x299608a874b1d31 0x25ec2128a2312c5 0x24dc53989e907fe 0x2fbc4874a6b886a)) (q (w 0x100c49681d909da 0x10d449b89e912f6 0x2524775896301ee 0x1c3a381d914d6) (w 0x192c4874b3394e6 0x19ec4ea89dd1d1a 0xf8c1a8841b1bfa 0x252477589631666))) (q (q (w 0x27a422d8a5314d6 0x10d4003893714e6 0x1e3a381d90322 0x10d64f28adb13a1) (w 0x11847718e471979 0x118c34d87c68e8f 0x176249bc1e71452 0xe644028d85023a)) (q (w 0x1f1450d8edf1022 0x1a6c36c87bd0f7e 0x16a451484630d4e 0x3bb43e04a5383ce) (w 0xcbc33784610f7e 0x294e0038a5294d7 0x118c23081d11dc1 0x214c4248a07144a))))) (q (q (q (q (w 0x15bc2b689d09667 0xb8e171878896b3 0x25723c4c5271bb5 0x163636486b90b1a) (w 0x5f4631858b0a75 0x1c443a88ca107d6 0x51417c81e31c06 0x327c23184610232)) (q (w 0x281c5018399072e 0x214c4248a1b0c1a 0x15bc0038b17108e 0xb8a0a2c3570d7a) (w 0x46417e821b098a 0x5142308e470dd2 0xe5c64f83eb07d2 0x281c512880f0732))) (q (q (w 0x212450d860d1912 0x1af458b884710a6 0x15bc36d800706ae 0x118c3538a1c85c7) (w 0x257600381e71452 0x14644008d8318f5 0x163c0d98659043a 0x237c5998b14843b)) (q (w 0x24da50ec8db10de 0x257a49bc56f000e 0x104c494897716f6 0x1ba263dc8eb07fa) (w 0x29ac48a4a2b9456 0xb8c53589129913 0x104c2b780071912 0x1d1c7634c8987fa)))) (q (q (q (w 0x74446b8a07144a 0x35bc17188531092 0x236c43788df162a 0xdcc0038c8911aa) (w 0x5144bc42e398f6 0x23b44f2896107fa 0xb8c45289b9134a 0xcbc3378b7485c7)) (q (w 0x25dc36d84131252 0x1d1e00388eb07fa 0x2e5a5bac2dd0451 0x24946ea892704b6) (w 0x3b2432483b90c86 0x1c535835f08b6 0x193c20987470ade 0x1c3a38a1d0e8e))) (q (q (w 0x27843248c188e8f 0x1a3a493c9c90c86 0x1c486892713f6 0x23b4209892b13ca) (w 0x2eda493c2e30e8e 0x193c49347c78f8e 0xb8e171874713ca 0x2dec4ac474799d6)) (q (w 0x2dec49049279972 0x28a4493874712ae 0xff420989770db6 0x1d1e17186c7000e) (w 0x286c5128d7f175d 0x19bc23087bd0f7e 0x231c10e4927865e 0x280c3b683e907d6)))))))) (q (q (q (q (q (q (w 0x1ea427f84810f2a 0xe6416d86af0f4a 0x14742a1812106ae 0x23d40b0821d8ac6) (w 0x25dc36d8a291442 0x1c3a3854307fa 0xb8c51182e30d8e 0x233c1e98d5282c3)) (q (w 0x87216dc16105c6 0xfec4bb821d8db6 0x1b0c4ae892711a2 0x1b1c00388d505b6) (w 0xeb20b0c16105c6 0x288c0b042db889a 0x2f6c171416185c6 0x13ec27f8a6e8d5f))) (q (q (w 0x27023a3c00714a6 0x26b44ab8dad14a6 0x1d1e2b68746924f 0x334c4fdc3fd0299) (w 0x2d544934a1d92b2 0x872493c2e30d5e 0x6dc28c421d8d86 0x257410e89fa836f)) (q (w 0xb8c3578a1d000e 0x329210ec92702c2 0x1f743e68a0d1c06 0x391c1ad835904e2) (w 0x2ebc1ce8d5f1cb2 0x1f0450d8a250e96 0x4845a987bd0f7e 0x236c43788df11aa)))) (q (q (q (w 0x1c4938563043a 0x19bc763416182c2 0xb8c5118160843b 0x2ebc19189c882c3) (w 0xd5c23187bd1436 0x24341fe83d312f2 0x274c0f38961000e 0x58417188ed17b6)) (q (w 0xe740aa8ce686b3 0x5560908baf0fda 0x1fc43a58ca516ba 0x118c3de87c11436) (w 0x274c0f3856d06b2 0xb8c003896117b6 0x288c0b089a51372 0x37cc4af416185c6))) (q (q (w 0x27fc77942e3928a 0x26844af8e890ed2 0x24d47704359928a 0x28944078e891272) (w 0x214c4248a1b14b2 0xe760038b17108e 0x254c03383251af5 0xe74497894f10fe)) (q (w 0xe76003846106b2 0xf4e4a28e8912bd 0x1b2458b8067125d 0x4743e083588d5f) (w 0x257c1e9890913fe 0xe721acc007128a 0x214c503846303a2 0x1c1ac856f0d5e))))) (q (q (q (q (w 0xe764ae874686b3 0x27fc3e087691dfd 0x225c4848e89023a 0xe7449f8999135e) (w 0xd645ed80071dea 0x80c53c435982c2 0x22f42008976873b 0xc944948ef313fe)) (q (w 0x118c23089eb03a2 0x1d9a3a3c9a1000e 0x1d1c3df89f7117a 0x1c599474791d6) (w 0x21ec49a89451dfa 0xccc122480f9272 0xd43108bff0ede 0x303c22e86e9065e))) (q (q (w 0x280c5128b6d16fa 0x214c4248a590e36 0x3a4c353835306aa 0x1d1c2b78f07158e) (w 0x50c407806701fa 0x15d41d14355800e 0x2f6c1aa43a39762 0x24fa1aac35902c2)) (q (w 0x28a2310c9371e02 0x3bc4003893f1bba 0xc8c4e047478c42 0xf1c7708ca71cde) (w 0x118448281d1064a 0x26640038b5308c6 0x1dbe5f58897135e 0x24145c4855d1cc9)))) (q (q (q (w 0x1ab4648823b006a 0x28945b68c4f1cb2 0x1dbc3df89f71406 0x3f44cc89af112e) (w 0x1884778874717d6 0xd560b0835906aa 0xc9423181d11af5 0x1c2b78ac7164a)) (q (w 0x19c4d289b9114a 0x11346f0435981fa 0xd645ed89e48c43 0x51c6864359928e) (w 0x274c003834f1212 0x1d1e5928462828f 0x2c841e3829f1219 0x2db473c8157022a))) (q (q (w 0x1f040a689f70e96 0x2794231830f0f7e 0x15b40a389610e8e 0x3f41ac89d303ce) (w 0x1c0b08355128e 0x281c0038eac828f 0x51c20b8b1510a6 0xd565ed88ea82c3)) (q (w 0x5860a3841702c2 0x115a1acc417028d 0x79c38e4747837e 0x238c65281548edf) (w 0x1c5108b55119e 0x15b461988df11b6 0x286c3f8874b11ca 0x235423187bd0f82)))))) (q (q (q (q (q (w 0x1c6198c5b11d6 0x30cc62d88eb1446 0x5860b08359000e 0x24bc5ed81451289) (w 0x24c449a887b1272 0x5840a388d3080a 0x1f045318efc828b 0xcbc5ed894508c2)) (q (w 0x51c0038cbf028a 0x10ea0a2c16111a6 0x24f21acc6bd1432 0x24c41978bc716aa) (w 0x24bc0f38405197e 0x17242e089a2901f 0xd6440789448b93 0x234c0a38007125e))) (q (q (w 0x5840a2893f03ce 0x25145598efa901f 0x1bdc1d0863a9213 0x46c15e83048743) (w 0xa7c11682991ab6 0x1a143e1850d1336 0x19144a1860f0742 0x24e45a485870d9a)) (q (w 0x1efc3c687bd126a 0xcbc32e81e708c6 0x2fbc4798ca51796 0x32fc4988b55127a) (w 0x234c0a386f3080a 0x1f144088c450e96 0x118c3e08a631212 0x15b4407800703ce)))) (q (q (q (w 0x17240b08145127e 0x46e0b088d3028e 0x118c1878b2512ed 0x271a0a2c0fd000e) (w 0xd444a5416185c6 0xc5c22b429f869e 0x1be464c81bf0dea 0x3a244fc8b1485c7)) (q (w 0x582182c8d511d6 0x27dc4248e9317b6 0x101414f82e3189e 0xdcc003845b0b8e) (w 0x387c4e8430f80ce 0x1f044248e931252 0xa7c62789ff13ee 0xe8603384050832))) (q (q (w 0x2d542e4cdf31381 0x27fc3e08c9b12b2 0x1c202829f189e 0x2392187c30f0742) (w 0x238c3e08c9b19d6 0xc147448df313fe 0x51c003830f11aa 0x1b7c64543058236)) (q (w 0x162c583430f8dba 0x18241f483eb0cb2 0x15c1ce43a1861e 0x171c1d186f91882) (w 0xe8677b83a0873b 0x24542b7832f158d 0xe8e07e800712ee 0x21e41878a670f11))))) (w 0x17e42fd855d0a2a 0x177437186f914f2 0x26844da88a30b8e 0xcb3)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,4362592281),(5,14942159955973048942596),(9,14631403653),(13,14631403667),(14,14631403683),(15,1008895386771816544),(22,6085386449600359341903236829511696),(27,7969822190145161576581),(28,8523224525002576887977),(30,918828893057810573),(33,887299847174111366),(39,459406197741830160),(45,544983937114873876),(48,1188963496839159812),(49,1188972292932182020),(51,974901),(54,8523368657784583561349),(65,1144037463540572278),(67,1031419432960991365),(68,477897147441575260404673151029),(76,10478165000768817676313),(83,95668115996806),(92,237708969987889299084955287558),(96,828755251310133393),(97,941353488532947089),(98,89462908966927663184003080),(106,562193327265861663952377045139369488449555),(108,119859250946199),(111,74961924103682403976904824),(112,14363025563),(113,435579043897361967706576557386363226660870),(115,982944339723124794798035222532),(121,84628054184646193965113349),(124,123615100264523036400721926),(127,51177326554227825285614408649511403526),(139,3501383072076922303766703468608220092350824471),(141,1148453642597269529),(143,8523251546599669833878),(147,10256632915856673923090),(148,10256777031044749778962),(149,10256777044239291965458),(156,69823915515782244624154758),(157,8523364142088851890310),(158,8302016730050466136150),(159,963857191877664917),(160,963870386419851410),(162,6862585147924846739481),(163,1148556447806881817),(165,127008022913177),(166,16711630906),(170,255943102419650082809103505688598347543500720653410308),(172,8523251546599267180693),(173,103367511405016790553763859),(176,74961296842324652801376281),(178,8006711184589094887577),(191,20771337609745775615846075549136060422),(193,973051398690463094309457543172),(194,869290396399902854),(195,990912328639144093),(198,109413689352324),(199,119997251088369166206705670),(201,8117405154332609020028),(203,8523427205130166575240),(207,995364245246312501),(208,139653480751302),(219,1576312652513886231),(221,130869688240410236721250326),(222,7969822189595405746312),(224,14794766178158820032578),(225,990912328639176863),(231,84628386437713650757304337),(233,828759099801927717),(239,12986944727638819971089),(242,99517815881782),(246,1947304459941199242945950717706246),(251,1013405584475758726),(263,1008911880453062808),(264,1040450275608150166),(270,842241857110310940),(271,124825317342716425280978979),(272,8523413684433464918181),(274,11544125607),(275,9150400305012298367096),(291,55616971036922052972101768),(303,815242252061605928),(308,1026915284316102803),(316,10847144907794660253730),(326,1441187618846335017),(327,569510151031485099876788936854),(328,4665442012832665715650458215841925),(330,15975173135896802664489),(335,102266795630643),(338,114860497212369227651678228),(340,51511966255614090670908775577913057330),(355,5030493192607359946244923663122552),(357,139650527567916),(358,207266331418721),(359,9298154421375527026716),(364,1040434329870999715),(365,9408681751889541742758),(367,15436792007),(369,77077323026175907593666742),(370,1531339877957271572),(378,2150187987981889525463080228667396),(379,234973840262091569683185329389895085664624758602383364),(386,1148517964899909657),(387,102266461061291),(389,105015240040582),(390,1076461477756739720),(391,56494705144212044536396942278110969876),(392,8338788606713825362083),(396,71939609518613187676946601),(401,16711868600),(404,1860053724232704050),(408,36574359911841474718015505),(410,1387199398630826004),(413,6789194545578265084037),(418,105564995944616),(419,9408695258839394877584),(421,66526628208708),(426,123705528090652),(428,4464548950739855532064),(438,2393542230325143549682491213422614),(440,208915598680123),(443,1121496922730168344),(451,3062402729309374701572),(457,1148465737426706457),(458,136354744041592),(462,77078356174453923623919773),(464,1391947954406944437312527490408278437607977163858601825846422011084820),(465,6862963450293881577497),(489,11364311342180310384665),(496,5030488246590375301226297874907284),(536,119686534117683002794442758),(537,94569275269164),(538,126039814970854102020595732),(539,869297544769233062),(540,1947304454500553425822304321011718),(541,206716307161185),(543,810738653106184338),(548,842274297670394025),(551,1148522920890466438),(552,1535757713060167700),(556,7969961814379738636420),(558,1531307442095808565),(568,563017027187785757),(577,887298196832829572),(578,109412279795844),(579,950348591616016516),(580,95668116070537),(584,1459221259950268420),(588,125907840114821),(589,1026939475584942212),(591,21878325319),(593,12618104422856315822087),(594,5030493195932348730587519055364216),(598,8449410519962276364451),(614,14942340130748496445506),(615,1825580282690812405835944039596036),(617,7932955736791659724947),(618,986377388634980484),(619,89070240825423),(622,1441205211434975257),(630,2398315445104255696916),(632,53171067135856878937199985573459329030),(633,7010586994713040208025),(640,1648378493627318318),(641,123159329734800),(642,774708206148550700),(643,6899911046515465175184),(647,911225422667816618447591571503),(649,972890232608399496),(652,1576312652513886238),(657,37783285731457754704044102),(658,589382020818824303714407374620712511971334),(662,119861130453138),(663,1139547058119573532),(665,20771662180297450013076752979150012437),(675,8707894651363544899717),(678,1576312102154035230),(679,69822587350204539489927302),(680,69822587350213336656715910),(684,1031423831544315944),(710,7626817428403073896357654407348278),(712,2029380559781438365718),(714,8523220020303370723478),(715,17047683173),(719,106389051204313617468227613),(721,125358956970084),(722,208915598630941),(727,12986944725439058542621),(730,12544240882068874698781),(733,57828314142947229433195568021849202708),(740,67707741537262434251087897),(741,1878051628054388756),(743,117657945710681),(744,14631403698),(745,123156577591392),(748,1576312102422495262),(749,1031423831812915353),(755,29319919527920164615618628),(758,139103724937421),(760,2028404381750012634529708617285636),(761,65289927187904618030112904),(763,614088081962222872140983599224),(772,15237560108916392214578),(773,1040449724577292441),(774,3383611),(779,3547451),(781,534847829968333896031388483717),(782,1769969634238832644),(783,8523427204578195865762),(784,1148544361367527598),(789,8707903660212067082409),(796,96723400436858901852659740),(812,17075641725487865764201119692798718998884049388684477840195604),(813,124826092376219787239112746),(825,1711436586065633357),(831,139103322087597),(836,16711688345),(838,16040902830),(839,25233924183),(840,136354475606112),(843,1139532214645792832),(846,1387164214527172649),(848,119860458881048),(855,1693453527530020952),(863,9408668240540568117401),(864,139650258903160),(866,783714856385847430),(880,15053101678127867445306),(895,4612235524110300315745),(896,14352044320389790793794),(897,14499438098204019703812),(898,139654957080672),(899,855786745887121574),(900,14794586003383372529668),(901,855785096552456355),(902,14610172612439680614406),(903,15089733908562725355524),(904,15089787958356128956422),(905,209465086230616),(906,1391681010508791828),(907,136901479964825),(908,3449173),(909,3547417),(910,4464643538976615276576),(912,3252489),(913,3350793),(915,3219725),(917,3350797),(918,9150400301163202388088),(919,14462598659850004201478),(920,1445687919536087081),(921,14794640053176776130566),(922,1531277205458821149),(923,23575750763100529028571140),(924,128451984121095870547787811),(925,15385134061506068627506),(926,3186967),(928,3252503),(930,3350807),(931,7084410014100092207265),(933,3449113),(934,26598323611591230288461832),(935,208915598884965),(936,3219739),(939,3350811),(940,3416349),(941,3514653),(942,3547421),(943,15532708014095745040434),(944,106115422715932),(947,140200014446650),(948,175926222970927),(949,3481969),(950,3514711),(951,36574359911841474718048281),(952,69822587350208937536323718),(953,3252517),(954,3186983),(956,3252519),(959,3449129),(960,11843273600171703156777),(961,3547433),(962,3219755),(966,3416365),(968,3481901),(969,3547437),(970,3416379),(972,119997251088368065889599494),(973,84628312650750550461325332),(976,14021056788618216669204),(977,563016481794433083),(979,37783396389402547207905321),(981,3547447),(982,1540282755446136857),(983,1463722111738232862),(985,4381532844222661455497714086346886),(986,130857387704535),(987,113651571374734152049074201),(988,563016479780806685),(989,756693807639068712),(995,36574359871296433486667817),(996,3219781),(998,14499618272979467206722),(999,3252549),(1002,3252551),(1004,262472608100405034159400132612),(1005,139648849559684),(1006,14610298737421724516418),(1007,455615133428830169469295992983),(1008,1026909785281298532),(1009,17114259615),(1012,124258908168355),(1013,62870636635070971071570060),(1014,846844682201284956692020650015),(1016,3383639),(1018,2393564522011669832017055712936006),(1020,729668911339962396),(1023,963859390498111574),(1027,810737003167514676),(1028,1391648023146528800),(1032,3514721),(1033,864780198695960640),(1034,29319698144463385218441247),(1035,119860459208768),(1036,3416421),(1037,175938973737005),(1038,3481957),(1040,12544348973408136495124),(1041,12752093228),(1043,1116981777828708472),(1049,729666712316706840),(1050,1134996176338190460),(1052,1582191373794443236556237485244420),(1053,4612172439626294001684),(1054,119997251088368065553940484),(1055,1396149973036736534),(1056,119697676230353639839383581),(1057,1026913082406707240),(1058,37726371519691933227391263385283316031883854266372),(1061,57430728741759516167766150),(1062,124826092412248034099478578),(1066,14647012061241271173124),(1067,986391134744920196),(1068,2548021),(1070,279253417023684628),(1071,64683508779089959310008409),(1076,11364059142792415715348),(1080,1441205211434950685),(1084,136354073247864),(1089,55616491376532992417751176),(1090,972895730300870809),(1094,8523427187535832834217),(1096,1008912432222363744),(1118,169328750534681),(1123,1540348728224448519),(1134,797232803100295327),(1136,119860458913820),(1140,11400524734548804837396),(1150,1441187618846269481),(1152,119860459012136),(1165,186922882850836),(1166,425883413369146834369548369936),(1167,119860459044908),(1181,2398315447853504561184),(1192,1531274456746860563),(1194,119997251088368065889673222),(1204,136350717378584),(1206,837765198806908986),(1210,119686534126683053747314694),(1211,12483231802),(1215,118758799507500),(1217,3434420939639604184864141953612790400483901444),(1221,729669461565677620),(1225,93998336303003415255498774),(1227,136903694753973),(1229,27404360062709763976092039114932252269254893764612),(1231,65288783485265699161686164),(1235,6287752498754880331020211216056324),(1237,125909249663140),(1240,9150652539580336504876),(1243,106106362101788),(1245,138553096503420),(1247,90673421260580225223573545),(1250,1441187617906696224),(1259,1387164214124453908),(1263,9335169493522034130985),(1269,175926223028269),(1270,1441187618846335021),(1271,4612231018859660509243),(1272,15436906617),(1273,139653480726726),(1274,421996660355358394052522362193109764456468),(1275,3416373),(1276,3088693),(1278,208915598770235),(1279,3449141),(1280,2150158270771006118228631549427716),(1281,3416405),(1282,9408699765738094035100),(1283,3547457),(1284,169328482099220),(1285,169328750534692),(1286,14647012050793696116740),(1287,9150616477794412150904),(1288,534845714237491619038409851014),(1289,25942680003081725013854013281011702741382419578886),(1290,2629913),(1291,3088705),(1293,3383607),(1295,1582191373794258791636246970105860),(1296,16711590057),(1297,16711606453),(1298,3416445),(1299,3121473),(1301,4612235516959917588512),(1302,169328750534676),(1303,3514709),(1304,3121461),(1305,37783433354950488090910740),(1306,50583440891923),(1307,1531332185201246290),(1308,4464643538976615301152),(1309,563003285574164509),(1310,1387164214124494893),(1311,1387137825644060713),(1312,106390084249006641569333277),(1313,8449617691592382103648),(1314,1387141124380270633),(1315,208915598884893),(1316,2793781),(1317,3121467),(1318,37783433399989785114329138),(1319,17114341559),(1320,139654956556346),(1322,93392766584030482925821972),(1323,391843407707971592),(1324,3547445),(1325,106115691372688),(1326,3449143),(1327,105564391546944),(1328,130857387729062),(1329,3449209),(1330,15532838601990049341465),(1332,12986944728738331893789),(1333,4612231002365173940269),(1334,15385147566806989709348),(1336,209461327560736),(1337,2089023),(1338,125908175700131),(1339,11843341154166113714198),(1340,1148522920622030982),(1341,2150158270771006118235229424582662),(1342,14056950457307058716694),(1343,125907236061347),(1344,262472608100405034160608231430),(1345,1139510223070298156),(1346,119307280253014),(1347,833265447134494760),(1348,833265447134036008),(1349,6198831172425498492968),(1350,7121271975399778336903),(1351,8412440461270913384512),(1352,833258850064728128),(1353,206716307161175),(1354,833258850064728116),(1355,16711614617),(1356,833258850064269364),(1357,8412530542063915925548),(1358,7121204404911619604625),(1359,2629941),(1360,1148541063234584630),(1361,2531629),(1362,12544330959008284516372),(1363,65289927187904619238072468),(1364,1711436586065690653),(1365,4612231018860734283864),(1366,208915598770205),(1367,1531271706625384468),(1368,1531290399598477332),(1369,206716306989143),(1370,136901345747097),(1371,17114341563),(1372,869292046204256390),(1373,13614183541548704366604),(1374,37783433354926297895436300),(1375,6789226074625692475528),(1376,828762948092846230),(1377,6789226075724264423568),(1378,4612172455571158704153),(1379,36573252963067569612652564),(1380,869295345141883030),(1381,1396149973036736550),(1382,187470289600532),(1383,11068393247788337758237),(1384,15053020599040051101762),(1385,7969723103255637049476),(1386,1387138925356941332),(1387,12483076154),(1388,6789090952340601839637),(1389,1878069770599997460),(1390,563017030140878868),(1391,208915598639163),(1392,208915598368797),(1393,544987237864628294),(1394,69217681669002059599462444),(1395,11806208973589176516640),(1396,2398315446753187594260),(1397,88521357598816),(1398,544987237864628246),(1399,8523220013705361301640),(1400,76776124143014186607411220),(1401,55616823408919120069165201),(1402,127008962543780),(1403,19647332203718386087362580),(1404,139654621216887),(1405,1139537714687156397),(1406,129757876101316),(1407,8449437548707067486344),(1408,1535756613347213332),(1409,1139533863979843636),(1410,8449437544859045273736),(1412,136903694557337),(1413,3246996281282739118085),(1414,94912114086816707875545129),(1415,12987070831177165832224),(1416,55617007930405251917725829),(1417,1148524020670529670),(1418,206718655995932),(1419,206716306915383),(1420,1693419988264427607),(1421,6085460710890110692861538700902412),(1422,1711436584656273453),(1423,16711491737),(1424,1148520721666203798),(1425,16711688375),(1427,982954919004746136508650536964),(1428,6789217068525211033733),(1429,228706539716696),(1430,125909249466501),(1431,3791507817615253964055638824045838769959632912),(1432,1535759912083423252),(1434,106115154411564),(1435,1387141124380196884),(1436,1396215947962236935),(1437,4464508418342739378208),(1438,8449437547608159887508),(1439,11585104753182225391642),(1440,129757741490339),(1441,127008023134358),(1442,208915598639155),(1443,37782326356633139330547744),(1444,9335119980317432512564),(1445,139098757988410),(1446,12618104422856315822102),(1447,8523427179288354660498),(1448,169882936098924),(1449,175926223028265),(1450,2040023),(1451,1040449725516931225),(1452,136354474958873),(1453,1139532212296941592),(1454,138555176222806),(1455,69822587350213885338714246),(1456,3088737),(1457,120411020517574),(1458,4624919279959403911872482791587880),(1459,193137688850243785514731831302),(1460,129757876101284),(1461,869299193029795985),(1463,207261499015204),(1464,208915598770275),(1465,1396180759362289671),(1466,559605119375428575655932231843),(1467,4612172442925231693872),(1468,544983936980631572),(1469,562985691509088301),(1471,127008962699430),(1472,7932928714643804045465),(1473,77077544224957612397109392),(1474,125909249327237),(1475,3514649),(1476,12544182331974244278297),(1477,7932955738440927092889),(1478,139653412757623),(1479,136904298651801),(1480,136903627645081),(1481,55617340003333672759754888),(1482,7932955736791659724953),(1484,124256760553619),(1485,7969961829224420925593),(1486,1072082673599152034199323746312),(1487,1441187619047448601),(1488,123616244075262640916799494),(1489,614088082921593175564677750904),(1490,3579082729848245305361),(1491,16711688373),(1492,8523251547150365376681),(1493,26598323548540835773751304),(1494,106389051208817216625811481),(1495,11437373172956055093273),(1497,4612235508165368234004),(1498,37783433354950490037305364),(1499,1441187619047579689),(1500,37783433354953236467187737),(1501,7969822195093433688212),(1502,846786653651262990050518360095),(1503,1531277205123080217),(1504,169328482099236),(1505,1531291499445813268),(1506,37726371519691933470824745679074433960165406457860),(1508,12544348973408136609812),(1510,6789226075724264497302),(1511,36573252963067569612496921),(1512,136903694672025),(1513,17047519353),(1514,1387141124380139545),(1515,17047027833),(1516,11437512780696078565398),(1517,2040033),(1518,911234489611508778457467584558),(1519,9408663734191557648528),(1520,3578907068569842032648),(1521,15053020595190753755202),(1522,1711436585864273949),(1523,169328482099229),(1524,544986138352721949),(1525,68725986730009),(1526,3394597271413300019220),(1527,16711606441),(1528,139654688219190),(1529,16711688361),(1530,6789181034780389679240),(1531,139654688219188),(1532,828759099802173593),(1533,8412539553111730233465),(1534,208915598770273),(1535,14351864145614343290884),(1536,828759099802173585),(1537,1765463836863447070),(1538,17114292407),(1539,1148544913740521641),(1540,12618104419557713690646),(1541,1143983032949448729),(1542,1445708812203040793),(1543,12544330954060482387988),(1544,4612235524110300184664),(1545,972895730301067417),(1546,139100770697260),(1547,55617339931263982684496008),(1549,1947304454500553425822304320987142),(1550,69218936097140866101854232),(1551,828755251310133401),(1552,1531291499445813316),(1553,1139547053220069420),(1554,1878069770264969284),(1555,1697925785170149444),(1556,208915598639149),(1557,69823915515782244624121992),(1558,69218973058190705654177926),(1559,140200685731974),(1560,1148518520494489624),(1561,1008892082800304153),(1562,118761685459091),(1563,41210449360086653717811972865256259684),(1564,1387138925357015081),(1565,1026913077574344741),(1566,100066833408054),(1567,1540297599323136022),(1569,1040457421158719657),(1570,1585320401054572576),(1571,127008090284242),(1572,11437661434118532382758),(1573,1135028616763637789),(1574,127008090284182),(1575,169328347856921),(1576,117659958976631),(1577,123159664599129),(1578,123155503849561),(1579,15301927033),(1580,64684320575458385446764693),(1582,76776124305131128809062420),(1583,6896682827702018444225516669108237),(1584,436896996302168089),(1585,1270060726664527899),(1586,125354794885148),(1587,1121521666104262752),(1588,9150616484391481917560),(1589,129757741859021),(1590,1531272257321148436),(1591,1026939475585179784),(1592,1531277205727543316),(1593,10330856773201741160468),(1594,136352395354232),(1595,3568225410830828503389053222119651370225238022),(1596,136903627784342),(1598,1585320401054588960),(1599,801729803912790148),(1600,1787984032748314628),(1601,139100367978524),(1602,139100368142364),(1603,12986944728738533408800),(1606,1441205211435089949),(1607,175938973737001),(1609,105564659392553),(1610,819754096349077556),(1611,129757876101325),(1613,1441205211435089945),(1614,9408708773487305965718),(1615,11437512782895235981337),(1617,6085386431465328322524682710548484),(1618,10330573020586693566469),(1620,124259512541362),(1621,207262304419888),(1622,136354743648359),(1623,186923151458371),(1624,1585320401323098191),(1625,208915598884941),(1626,2398355982999265476637),(1627,106115019145244),(1629,4237577169922159561787197415239810013039108102),(1630,517249968732870609721648218416342255255558),(1631,139098757431340),(1632,136903694655641),(1633,250093812170447533423001124868),(1634,96725650673923516201844767),(1635,93696104699460626004828182),(1636,12986944727638819987479),(1637,1040454672580345942),(1638,563017031751745633),(1639,37783433354953237473730580),(1640,124259512262803),(1641,4612122903329330503705),(1642,1252046328155013143),(1643,1585335794820915217),(1644,1531274456679522324),(1645,1116992225403764856),(1646,9150648035978226319480),(1647,1121493075581239449),(1648,1008912425845882908),(1649,1387164214124494853),(1650,10441334576763365851202),(1652,8412553061708635938874),(1654,8523413684433464918178),(1655,169882935853115),(1656,4612235516959112183844),(1657,4612235513110821486633),(1658,869296994811068444),(1659,4612172457769041264672),(1660,136903694753961),(1661,14499438109751106387972),(1662,887309743919513732),(1663,824258248752439446),(1664,963870387829194903),(1665,14647102120587623063570),(1666,136903694753975),(1667,17114341535),(1668,983017480915911197966488092676),(1669,176480005865580),(1671,139103590686925),(1672,3456776133339972999802994985281808532812906500),(1673,1441205211435089951),(1674,1441205211435032607),(1675,1135009372893569078),(1676,127008962560166),(1677,16711590041),(1678,84628386437707053687554068),(1679,11438129808479778914326),(1680,1603406818917769252),(1681,2398342472200383283220),(1682,27918278743),(1683,2089190),(1684,2039897),(1685,1391662868298498068),(1686,194071923441752),(1687,208915598762029),(1688,3726656682437116313605),(1689,2535571098588731946571302363709446),(1690,6936876267617840779204269000892438),(1691,2393542227302386202213211216969736),(1692,17114644673),(1693,17114644663),(1694,10883930309550351187974),(1695,2039961),(1696,8032705742153564118512365650313222),(1697,3578961113415846068253),(1698,65288746528717261757423752),(1699,1139537714687090857),(1700,12618104422856315822150),(1701,4381530368342877992108847482986632),(1702,1582216129874555527191914881269764),(1703,1040435979809480854),(1704,10847144907794660253733),(1706,10256632915856673923093),(1707,887310293004501125),(1708,563017027322028061),(1710,12544348973408069263385),(1711,25502392427),(1712,63140865323836744350787136037151031302),(1713,7969822190145161461781),(1714,10330856773203955785753),(1715,16711606425),(1716,419240837358325359305714266051415610802180),(1717,828762948696850455),(1718,2150175607069896720337866078683142),(1720,828761848245592211),(1721,1441205211434917905),(1722,435579043897361967706576557386363226685446),(1723,980563363679120083354257047618),(1724,1693419988264427545),(1726,5940414601067699380272),(1728,175934679687233),(1729,14499438098204489588742),(1731,175926222757905),(1732,8523220017553987633161),(1733,66526963474461),(1734,140203236270255),(1735,1013430876934512793),(1736,4612231007312170688537),(1737,58337423101966889293914246),(1738,15385147566806989996052),(1739,8782533445845597685855752194072582),(1740,981896881436541108),(1741,9335169524312118607992),(1742,12544348967906618581012),(1743,1391681010508955668),(1744,34714232175998011382568290275386300969195655241734),(1745,1040432681274597526),(1746,234970917046957106232311787439121556788302328103043078),(1747,90551810770939383988772501663127280812403616542507014),(1748,815248300920045721),(1749,1878068670753341460),(1750,123159664336921),(1751,229256563482653),(1752,1878051627987050516),(1753,139654956752940),(1754,1040457421293019305),(1755,123159933714528),(1756,129672789981700228234543124),(1757,1026926279700283441),(1758,4612140932570844381229),(1759,963875884916981809),(1760,292180448849430001262786674696),(1761,4612235505965941891097),(1762,1657456061760274480),(1764,1031425481550143621),(1765,982944340424173133789904551940),(1766,8523251546600475345065),(1767,1031438677166071941),(1768,6789194547778630516869),(1769,828757450534559877),(1770,9408668240540568248489),(1771,58035228527042230006104228),(1772,101167352135815),(1775,104465954168967),(1777,37783433354948290946506777),(1778,828762948696850591),(1779,229256563884124),(1780,1116993324915392632),(1781,1657385143259897873),(1782,4381530368342878032642343640907921),(1783,169882935984220),(1784,84628386433217747979804692),(1786,102262634897459),(1787,815249400431583365),(1788,1265564827108220953),(1789,8032626513990533241755717719015430),(1790,436896996167925789),(1791,7121298996998347890838),(1792,119988322805682997972582406),(1793,118477608307068424572575750),(1794,1711436585126076493),(1795,1531290399934177300),(1796,37782916774040687840886804),(1797,37782658542141654044090388),(1799,154484940767252),(1800,1878069770264682516),(1801,208915598860396),(1802,1067479020399337635),(1803,17047519335),(1804,11437373172956055117849),(1805,1008898681950707761),(1806,810740296265924657),(1808,1135043460841013357),(1809,138553767297148),(1810,125355600846948),(1811,1116976278525091861),(1812,973123632967573395019667775494),(1813,9187446923244502040729),(1814,17047683113),(1815,136354743484457),(1816,10478187500625012670484),(1817,1026904284635504661),(1818,10330573032681254363156),(1819,136350716960808),(1820,4612172460517820334112),(1821,17047691350),(1822,1135012122008674428),(1823,9298226492170550214820),(1824,815243895423434780),(1825,9150400302811999830056),(1826,93696104699460626340290579),(1827,25502392411),(1828,11806353092076055748637),(1829,1387137825308483604),(1830,6789226075724599992467),(1831,824258248618221716),(1832,1148520721598955670),(1833,208915598884909),(1834,1711436585125912605),(1835,208915598516253),(1836,25502392397),(1837,208915598680141),(1838,1026920227554033692),(1839,139100770631708),(1840,175928370536465),(1841,1441187618846335024),(1842,136903694672041),(1843,1013428126947401881),(1844,9150332724075624693846),(1845,65289927187891973579284616),(1846,176480005865501),(1848,136904230830166),(1849,65289927187904619238072341),(1850,1139547060267884664),(1851,125359358943328),(1853,10847144907794861588519),(1855,517249968732870609721648164368748143329286),(1856,963875885588340800),(1858,9335119980317432447020),(1859,1139547059998924920),(1860,169328482099225),(1861,119861130395734),(1863,1121498023382646808),(1864,8744788135111843749940),(1865,206716307161113),(1866,12618253054838158581830),(1867,6530926617748053295238),(1868,10330573033780631773206),(1869,1441187618107924497),(1870,11275280391),(1871,20669964307),(1872,55617081717386495296479377),(1873,9334863242146812952620),(1874,83571004678233),(1875,1013428126947205273),(1876,1139547053220069404),(1877,12986944727638819995665),(1879,25994783057009696403808272),(1880,8523251546600273944726),(1881,1116995524072767532),(1882,1441256888481456169),(1883,8449437547608159756421),(1884,119997730703713982338015238),(1885,176475307679780),(1886,3726535070953660391469),(1887,1391679362986172466),(1888,2287643992258494275606),(1889,123315045777652445849600045),(1890,1010196855010560369844457848877),(1891,102807827218460),(1892,815243894483910684),(1893,1391648022005620768),(1894,4612172455571494248473),(1895,74960153085638142573183096),(1896,9335169493518476910641),(1897,968378385771700377),(1898,89070643503128),(1899,169328347742237),(1900,896315288739037236),(1901,169328347815941),(1902,119997251088368066158018566),(1905,208915598516269),(1906,529870376669163829950157144080),(1907,1711436584052170797),(1909,391843407708028953),(1915,1540348728224448591),(1916,63140865363450825607919287789412204548),(1921,8264979114614571147327),(1923,66524010659865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1415e858b165d 0x31b418783e907d6 0x271c28e856319b2 0x7240e881e30cb2) (w 0x26d44d0832f08be 0x177437180071252 0x318c2dd8bec8cb3 0xaf439987550ffa)) (q (w 0xd4418783e907d6 0x117c0e881e31a52 0x26544908dbf03a3 0x1c22d8893135a) (w 0x177407e81470dc6 0x1e7c51787970c1a 0x46c45e89ff0f82 0x31b422e83a0861f))) (q (q (w 0xc3c28e856319b2 0x21247498659073a 0x1fc45c38a2f0f82 0x1e7c4ff89f70c1a) (w 0xe8c45e83510f2e 0x1c0a184050832 0x3f403381470dc6 0xc3e2ee83050236)) (q (w 0xd441978e5f11ad 0x1c2b78b79158e 0x51c187835501fa 0x79c0a2430f8236) (w 0x3a4c4e8435592e2 0x27dc3e088491936 0x2d641aa88bd13fe 0x7421aac067000e)))) (q (q (q (w 0x1e5c30680fd065e 0x26bc4cc879f145e 0x27fc3e08c9b112e 0x248a0e8c007117a) (w 0x1f0464d81d10832 0xd540a688bd13fe 0x51c3718007180a 0x51e18783050236)) (q (w 0x30cc2b68c050289 0xc14187814711ca 0x16c4e8411b8236 0x39b4231414792b2) (w 0x118c50b8e9283a3 0xc3e6288305800e 0x47408c8ce50301 0x28941cc80991cb2))) (q (q (w 0x1b6436d8a1b0eb2 0x1efc353869b0dae 0x16dc23181d10f7a 0x257c4da89a113ca) (w 0x258204cc1d9000e 0xc1434d86bd03a2 0x2660ec80070132 0x24a41e9832f1011)) (q (w 0xd56003840307fe 0x116c1aa8e7505c5 0xb8e08d809903b2 0x1f0435e8a630b19) (w 0xb8c2b78463060a 0x46c0ec80070286 0xd5c1ff897685c7 0x158c09086c306da))))) (q (q (q (q (w 0x1c4af8161138e 0x264171830f06ab 0x74204cc11b03b2 0x76400383050d36) (w 0x39441af841a85c7 0x1652187c2851d62 0xc3e1878a0506be 0x2fe18580bf0569)) (q (w 0x27940e886db0ecd 0x16521cec1d9000e 0xd7c3a589e11aca 0x24344a387c10d72) (w 0xb8c5e78463060a 0x1c1ce856f0c9e 0x34ec04c439d83b2 0xe8e325890a8743))) (q (q (w 0x1d2c74c8115061e 0x24a4197845f0f82 0x7641d0845b0cfe 0x2641ce80070322) (w 0xe7468789d90236 0x3622187c11b0132 0x242c1a8874d05e2 0x3b4419989450836)) (q (w 0x7640c8845b0636 0x37a178c97701ee 0x18b42fa8497094e 0x1adc295851718d2) (w 0xd7c20a86810c1e 0x1efc4fb88bd128a 0xc3c43c82f108be 0x1be42268a7912ee)))) (q (q (q (w 0xe741d088a30de6 0x1c08d81d90132 0x46c04c839d1cea 0x17d42e1887881bf) (w 0x29e4250851716c6 0x15742b186f9138e 0xe7445183a101be 0x66206fc11b0132)) (q (w 0x234055812b01a6 0x1f4439e872300c6 0xa432484910f96 0x14f46368e9902ae) (w 0x1aec3ac8a030e96 0xc143df87c10d3e 0x37c2b7864f08c6 0x7640038099071a))) (q (q (w 0x3232046c11b01ee 0x3dc00384350f7e 0x8c410f409993a2 0x124403182c904ea) (w 0x283467d87cd0e66 0x200440287cf0e42 0x4642c785d91006 0x17ac66485af0046)) (q (w 0x6742a08e9902ae 0x280c3a588111c62 0x1efc3e087c50eb2 0x150c5d284630f7a) (w 0x764003895f06aa 0x26d44508b5901ee 0x2644e885ab1342 0xd12055c11b011a)))))) (q (q (q (q (q (w 0x32c2ca890b13be 0x1642848a791a4e 0x1dc1af86f9022a 0x251474c81570bde) (w 0x172c3a58811033a 0x1efc3e087c50eb2 0x16ac04c80ab08c6 0x76400388a313a2)) (q (w 0x2341078b5901ee 0x116c08d81910286 0x1efc50187b68133 0x35aa055c7c114c6) (w 0x3a6414283b906be 0x1a4449f89cf12b2 0x2ac35c86bd0e96 0x2f3c23183050f82))) (q (q (w 0x1c0468b590132 0x1efa046c11b03b2 0x16dc23181d11b56 0x2ae5ed808c8133) (w 0x1c1ab812106d9 0x37c1ff814c81bf 0x3dc6ce40df8d86 0x4ae40488bc8233)) (q (w 0x274a0ccc5c9127d 0x36b44ac89c101be 0x37c450a846283a3 0x83e0ec89611392) (w 0x2320ccc19912b1 0x269c5df421f96aa 0x286c501874b194a 0x118c3de87bf0f82)))) (q (q (q (w 0x37c4d68903174a 0x37e2d581d9000e 0x255c2318db10f7d 0x83c2d58a2101be) (w 0x764003809903a2 0x36b4046811b01ee 0x24ba04cc0ab043e 0x172c3a5893d1be2)) (q (w 0x16ac23187bf0f82 0x87c6d680990332 0x46c07b81d9000e 0x23451180998156) (w 0x24fc70d812a81bf 0x7640a2412b800e 0x1474606845e8333 0x4ac0cc893d1c3a))) (q (q (w 0x37c5f78c0512ee 0x2ac04c821f1b5a 0x1b1c08d81d9000e 0x18cc346408d811a) (w 0x2345ed89e68133 0x27545f58bf68157 0x1a1c32d40df811a 0x12443028665057e)) (q (w 0x1c9c3e487cd0102 0x8c03187370e3e 0x2e942a08bc30b1e 0x67453481570f36) (w 0x26f407b85ab1c62 0x1d643de808d1352 0x1f043a587bf1406 0x118c3e28811188a))))) (q (q (q (q (w 0x46e2b681e7000e 0x105c4a480fd18b9 0x37c4f4811b11de 0x27540f389e70526) (w 0x87206fc08d0156 0x2b6c67b897b01ee 0x118c3df85a919a6 0x1c05589d503ce)) (q (w 0x23406f890f0666 0x1ac44f9411b86e6 0x272c2508579188e 0x258c322815513c6) (w 0x286c4f389a9137a 0x1d2c65287bd0fe2 0x15b400384630f82 0x275406f890f03ce))) (q (q (w 0xc8a095c08d0156 0x2efc4774155877a 0x5544e5851d082e 0x279c08d89e90256) (w 0x1c23187bf1406 0x23405589d503ce 0x27a4201892c8237 0x3f45f58af7028a)) (q (w 0x37c487811b1292 0x2ac4ea81e70ada 0x24b2055c08d000e 0x15bc003841314d6) (w 0x23405582e311de 0x37c605894881bf 0x23ba06fc08d0156 0x2be418281d9082e)))) (q (q (q (w 0x37c4f480ab0d8e 0x29942ca411b811a 0xc142318b8d0f82 0xd7c20b88ef03b2) (w 0x2ac2b780070236 0x46e04680df13d2 0x46c487864f0155 0x2f3c578411b811a)) (q (w 0x37c4f4856f000e 0x2ac08d894901fa 0x1552046c08d000f 0x114c1da40ab8a4e) (w 0x90c59340df8502 0x4ae52a8a088237 0x8cc5e0823f1ad1 0x85c16941459782))) (q (q (w 0x32ec27482eb05da 0x34bc33786ef0dd2 0x66636d8e5282ab 0x2f020e8c2150be1) (w 0x1b646bb41d98482 0x624413420f8fba 0x2b7c5188a2c8313 0x30474b82ae842f)) (q (w 0x87e07a8a08843b 0x25da118c36b09a5 0x2ea431042c98db6 0x18f2171c44d0892) (w 0xbc61428ba90d66 0x1e140a28aa302a9 0x11a4701842d03c6 0x5165bd876913d6))))))) (q (q (q (q (q (q (w 0x556215831d08c1 0x78e23e847f0a95 0x33a2182c6bd0e39 0xc3e37586ef0db6) (w 0x23dc48686db16c9 0x994128848686ab 0xe762128bb686db 0x1b2201dc03b0521)) (q (w 0x1f045128a6317ca 0x9f412342918f7e 0x15c45b786c8848f 0x49402743a180ce) (w 0x59a1dec5490a8a 0x64096826b0212 0x192c47c426b801e 0x10d6268868087a7))) (q (q (w 0x6a224c64f1319 0x234466445f8cfa 0x134e07b8df088ff 0x2cf229ec08d1191) (w 0x11a22a4c35f0772 0xd4451e458d83c2 0x118c0e68d608b1f 0x1f722d7c5a508c2)) (q (w 0x16ee69786ef0b5a 0x172619b83250871 0xe5a310c6331a4d 0x1efc50d8a25168a) (w 0x28943d046598f7a 0x146c63c465b9406 0x1d2407b8c73130a 0x2632332c1db0ada)))) (q (q (q (w 0x46442486650876 0x16dc32d8bbf0d3e 0x202332c0f70ada 0x1d5c0c080010cde) (w 0x137c36b8be30e56 0x1bbc37581b3015e 0x38c40ce8ae11c8e 0x1fbc38c875d10c2)) (q (w 0x20342f78a410cca 0x3dc4c0897d0cb6 0x60ed856d0b6e 0x2362040c3fd11b1) (w 0x37e426940018002 0x35744c240af8a3a 0x137e07a8df08367 0x1822332c403122d))) (q (q (w 0x28bc2a0467d8db6 0x16dc373886501ee 0x38ac35a8b9a8cff 0xa5c6a8457d8afa) (w 0x19c35d893c852f 0x1a1e0908ec08d03 0xde2346cb7712ed 0x358474d46b1853e)) (q (w 0x357c2d28e5714f6 0x1c8421685ae8e43 0x4a2391c7691cae 0x1cce1cd8397036a) (w 0x1cf6221812f1bfd 0x3b4a3a5c5b11851 0x4c42ab474d8886 0x2a8c17641318a52))))) (q (q (q (q (w 0x155e11c832b06fe 0x27d401380b10e6d 0x54c0a88e350602 0x1c6c70c839b06fa) (w 0x1f9c3f78a1b14b2 0x48407e834f00ce 0x3b8c72387dc82a7 0x158457147579a5e)) (q (w 0x1d9e74f8ef88eb3 0x1242329c6530c11 0x76c5d547898066 0x1bac76286e88f37) (w 0x1ede3df8c8e8f43 0x19c3b385310ca5 0x289437584e7108e 0x296451683511092))) (q (q (w 0x292c37447c390a6 0x34f473d47e787d6 0x331417c80b70536 0x398c231839707d2) (w 0x1af450387ab0c2e 0x398a3fec42506ae 0x1a5636d86e90d2a 0x1f343bb864f04f1)) (q (w 0x162c17e821b0caa 0x1ef430683eb07d2 0x10941ab83970d2a 0x219c37486eb09ce) (w 0x195636d86bd0ffa 0x1a5636d87fd10a5 0x4bc1b58af317bd 0x3a845ef4803878a)))) (q (q (q (w 0x20261e2836904fa 0xeba406cd2713c5 0xd7c00c812f051e 0x42460b428f8776) (w 0x24262db8e06901f 0x1242493c5ab1759 0x47401484db0f5e 0x2a9463885eb124e)) (q (w 0x280c408815702a2 0x214c42488510e36 0x15bc35e80f71d26 0x39448440298b56) (w 0x4740e581508f5f 0x1a3c50b89ec823b 0x214c5038722924f 0x2c62391c849144a))) (q (q (w 0x9c4c1493793f2 0x118c51c81b50166 0x19c0f3815102ae 0x2ce1bd83530702) (w 0xfba0abcd7318ed 0x19c3b743ef86a2 0x15ec2f9476f8ae2 0x1d41eb82b68be7)) (q (w 0x257668487569287 0x41460780350701 0x260e199858c806b 0x10a4213817f15bd) (w 0xde4214815682ff 0x281c52c8b531d3e 0x367c50449a386a2 0x273e4aa87dc934f)))))) (q (q (q (q (q (w 0x273a4efc5b70b95 0x16946af8e5713ee 0xa545a988670f7e 0x16dc2b08be8939f) (w 0x2964512895c93c3 0x214c424810501e2 0x1f0a4f1c6c916f2 0x1b6c50586e9045e)) (q (w 0x2124512885314b2 0x257674f895c8f87 0x14c4b68e511155 0x28c050809b00aa) (w 0x234409409b9102 0x376476a83b70143 0x14c00a81e519fe 0x220402a8017001a))) (q (q (w 0xec435a855a8147 0x3c1c45183c30ab7 0x220402b805500a6 0x26c051887d06a2) (w 0x22ae22188aa92db 0x25b443683c10ab5 0x220402b805500a6 0x333473388988ab7)) (q (w 0x234436857d1146 0x21f4033855b1026 0x5c00680150146 0x1b6c440805700aa) (w 0x21d2051c09b114e 0x7fc3e18167078a 0x1b243fc80e5020a 0x542b089e116f2)))) (q (q (q (w 0x11c00b800d00a6 0x2204028888b111e 0x21f404d835100ce 0x154440805319fe) (w 0x156e45380a3112a 0x23f453d80d10ca5 0x223c023833102ae 0x33145bc80671116)) (q (w 0xeca023c3510c1a 0x21d41e282ad1b02 0x8ac273859d008e 0x289450586e90dd6) (w 0x214c4248a0714b2 0x7c2b28b19108e 0x5c00680150ab6 0x28c44a86db00a2))) (q (q (w 0x33fc43e80670136 0x229c02a888100a6 0x118c56c8a2c808f 0x1440298a0714b2) (w 0x7c1b8886700a3 0xf241d98423171e 0x33fc43e80471146 0x5c0068053002a)) (q (w 0x229c04d888100aa 0x3460468ed4808f 0x3762023c017008e 0x220400681e5076e) (w 0x14c45583b48663 0x11c444888100aa 0x1974314889c89cf 0x282c374822b047a))))) (q (q (q (q (w 0x214c4248a59144a 0x21d4451885f0d92 0x541df83c10786 0x1b6c4408017001a) (w 0x2a34359809b00ce 0x220402a805309ce 0x2224198887d0146 0x228a023c8a7008e)) (q (w 0x5c06840a38d9a 0x220445180a30792 0x5c00680151026 0x291420c850481a3) (w 0x8f63fc885314b2 0x21d40338d8b0d92 0x21b467f83c510fa 0x154029808d0ad6))) (q (q (w 0x54409809b1102 0x3440238017001a 0x1b24081823c89cf 0x5c006801516f2) (w 0x225211ec35100ce 0x21d411e85611cce 0x21b467f83c510fa 0x14c2738899011a)) (q (w 0x26c440805700aa 0x5c00680151026 0x2252023c0d1008e 0x1b242ae856108b2) (w 0x234436805110a6 0x14c02a83b30846 0x21f4033800d0136 0x11c1d8888106be)))) (q (q (q (w 0x220402a805301a2 0x5c00a800d1026 0x3b5478388a2808f 0xd4400b83c10786) (w 0x377c04d833110fa 0x3400a87db0886 0x11e4408047002e 0x315a028c0e51411)) (q (w 0x15c02a889f1a32 0x1440b340538c86 0xd3c0818bec80a3 0x14c36588a280ab) (w 0x26e50d8d1e80af 0xb7a051c0530145 0x183c40640d18c66 0xb7e31989f0847b))) (q (q (w 0x2032198c63d1019 0xa1440644e78c76 0x156e309880c850b 0x20322bec68b1019) (w 0xa2440644a18942 0x9fe13f880c8513 0x2032307c6371019 0xa2c40642838506)) (q (w 0x184e5bf880c8517 0x2032108c2111019 0x301c406462b8c56 0xc6618c880c8c6f) (w 0x203231dcb691019 0x332c406463d992e 0x1a2e5af880c8ca7 0x20323e1cced1019)))))))) (q (q (q (q (q (q (q (w 0x187c406485f95de 0x21b66a7880c8c3f 0x203243acafd1019 0x18cc69c47b58f6a) (w 0x22066c6880c90fb 0x2032444cb4f1019 0x2d5c406488b9a32 0xb6616c880c911f)) (q (w 0x203244acb431019 0x3134406413b8276 0x5660ac880c9133 0x2032036c06d1019) (w 0x1dc440641398272 0x182e305880c8ee3 0x203244ecc431019 0x153c40645f78bee))) (q (q (w 0x47e08f880c8a9f 0x203201cc0391019 0x2984406488d911a 0x65e0cb880c913f) (w 0x20320a5c14b1019 0x154440648a79706 0x22ae5d1880c8aa3 0x20324b6cda31019)) (q (w 0x2bec40641a18342 0x886110880c93e3 0x20324f9cc2b1019 0x351c40649f995ea) (w 0x28166da880c93f7 0x203250acba91019 0x16544064a199b9a 0x17b62f6880c8b2b)))) (q (q (q (w 0xea178c2f11019 0x18cc147403b8c66 0x14e02988a2851f 0x15e029857f00ad) (w 0x28c1e78c61100d 0x15c00f804700a6 0x54006808d1026 0x2d540294047802e)) (q (w 0x5c00680150ffe 0x34fc4194047808e 0x5c0068015008e 0x1ab45da400d80a6) (w 0x27fc6dc40158d4e 0x40c00a837f0f3e 0x79463f40158b6e 0x11e22d80a0802f))) (q (q (w 0x201c00bc00d002d 0x3472029c0670d7a 0xf0401b405781ea 0x3422050c459026e) (w 0x2824420823f01da 0x212452c8a251782 0x14745f640a390a6 0x79608185b70ac2)) (q (w 0x18ce2d4856b1555 0x7da053c00d014d 0x3442541f7801a 0x20360068b128fff) (w 0x29e2227c00d089d 0x341854813801a 0x121e00684868617 0x1352425c00d15a5))))) (q (q (q (q (w 0x3424144d5801a 0x215e00688568907 0x1a2a451c00d18fd 0x3467e468b801a) (w 0x28a60068c2e943b 0x2ae2518c00d1b25 0x3409d4a41801a 0x4e600681388277)) (q (w 0x153a3b8c00d0ee1 0x343d9454f801a 0x61600681848f67 0x30b22a8c00d0aa1) (w 0x345084a4b801a 0x876006821c9423 0x10a05fc00d017d 0x343624043801a))) (q (q (w 0x36006836c8d8b 0x163a1b6c3430fd5 0xa0c05347eb94b2 0x14944aa897494a7) (w 0x3ae43ee452594b2 0x357c2d28e570e42 0x10b4215852510ce 0xe4c5504525939e)) (q (w 0x275446189871382 0x25565f989868727 0x261c3448b550725 0x273e6b389588727) (w 0xe4c0468d3f1185 0x295632189d08727 0x2c44530c133014d 0xf141428c1e94cb)))) (q (q (q (w 0x29ae1e28a1494cf 0x125c78188571b6d 0x27e431d885f09ea 0x1d41a683790456) (w 0x125c13f801e94df 0x194c30586130262 0x194e2ae856118a6 0x18403f87270e3d)) (q (w 0xe4c32789d080c3 0xa040ae82b480ff 0x5761eb81851592 0xf5c0ae889108f1) (w 0x203403782b482bb 0x19c211839704da 0xc3437b489187ae 0x224423c818500ea))) (q (q (w 0x2f9c3cb8a1b13aa 0x25c41a8815d12b2 0xf5c20883f911ca 0x290468389d482bb) (w 0x230c03f890502ba 0xfe44b8415d93a6 0x3f44e98b7906a2 0xe4c4e8815d0ade)) (q (w 0x3c0c5378a6a82bb 0x281c52c84610846 0x295432986c910a6 0x1064491832f080a) (w 0x23446189d100ce 0xe4c4e889d31cee 0x1fc482815d130e 0x2e2a448c10311ca)))))) (q (q (q (q (q (w 0x25644b88a6f889a 0x273253cc34f06a2 0x192432186c90ca6 0x2124546c08d1186) (w 0x230c53c837b13ee 0x29e603389d5011a 0xd441e282e312e1 0x314c5bc8147069a)) (q (w 0x1fc482889114f2 0x261c04688c313aa 0x1fe1c989d102ba 0x51e21481cd08c5) (w 0x2c0a0aeca5b0ffd 0x230a171c9d300fe 0xe4e1718987011a 0x1af44f68a171519))) (q (q (w 0x261c1af889192b2 0x248c1ff897105c6 0x1fc49f89d3082a 0xffc4488970942f) (w 0xb8c4c384151246 0x224603f893f13a6 0x224413e80c117bd 0x285c6fb801f13aa)) (q (w 0x24fc1c983d11ae2 0x19042ca439380fe 0x96c73b4891825e 0x174c03f893f0726) (w 0xeec1af8eb68727 0x275611e86b693a7 0x24fa50bc4a10261 0x234461807f1a36)))) (q (q (q (w 0xe4c4e882e3130e 0xd8c1b2801e80ff 0x2345d3898685c7 0xe4c68d88c28727) (w 0xd1e1a384788727 0x26bc4cc889712b9 0x8fc512895d80fe 0x248c3d289f706f2)) (q (w 0x2c7c4614a79869e 0x25544e88aa1811a 0x2a8e4e88a3f120a 0x230a552ce191ce1) (w 0x29e44e88aa50d12 0x27fc3e089eb130e 0x2a8e1a789231546 0x150c6294aa58ba6))) (q (q (w 0x4a606781490252 0xbac01684e90ddd 0x21240518793144a 0xbf409486c910a6) (w 0x9e40478093063e 0x2ffc3a1877b0e4a 0x225c06787090016 0x19bc03389af1332)) (q (w 0x184c62940a380fe 0x27340518b79019f 0xd3c120823f0466 0x2732051c29304da) (w 0x21243648649019e 0x19c0518bc113ee 0xf5c5fc40a384da 0x2a9432180a2819f))))) (q (q (q (q (w 0xd3c53c83991596 0x28e4918aa300ce 0x2712094c689130d 0x4a421685251836) (w 0x1f0417482ed05fe 0xcac3ce89ff0f22 0x2c7c48282391872 0x28c4d78999112e)) (q (w 0x50c03f89230cde 0x52632986c88253 0x2414033886114c6 0x8fc4ae431f8c9e) (w 0x522274c9231782 0xc7c27489f71092 0x190c327890500ce 0x274473b812913a2))) (q (q (w 0x212474941298252 0x526461806713ee 0x1b8c11e8e3f0c75 0x190c03f8649139a) (w 0x5245e0831f8456 0x2344aa44e98252 0x230c11c89050e4b 0x6e405681ec8e87)) (q (w 0x270400a87ad1dd6 0x225c3658b550aba 0x514461807f135e 0xcac17482ed05fe) (w 0x1f044308725120a 0x1e744ff87f10f22 0x225c3a183790f2e 0x19bc1a789af1332)))) (q (q (q (w 0x13a44e888c300fe 0x28e05189230252 0x278a094c65318a9 0xc7c1bc414580ce) (w 0x212451286e90d4e 0x19c33786c90292 0x52662a807f1246 0x25640468b23130d)) (q (w 0x28c0a489d11186 0x7b61b382da8293 0xc7e0a480a3139d 0x4e42e944e994aa) (w 0x27440a480a312b2 0x274473b84e9063e 0x1d44f94653863e 0x4bc2e98649139a))) (q (q (w 0x28c4ac84e90ca6 0x28e18f89d10292 0x1a420a4c06f056d 0x28c49f831f8726) (w 0x194e2dc8ee689d3 0x24fc1c9864913a1 0xd5c33e46918146 0x1acc5c282e28cfb)) (q (w 0x13a41e8825b0716 0x2732274c0a3127e 0x307a274c4e90d22 0x13d4316472584fe) (w 0x2704654863b003a 0x1bbc43087191212 0xe4c4e889230cde 0x23942db82e301ca))))))) (q (q (q (q (q (q (w 0x1844521807f021a 0x42400f8691139a 0x28c49f84e9021e 0x24fc1c989d10c86) (w 0xa24114401f8146 0x1a46250855289d3 0x230c0468409130d 0x2394051893f003e)) (q (w 0x19245c289cc8e87 0xe4c4e886b305c6 0x2c5a171c0a3127e 0x4a424585b7184e) (w 0x24144e6823d0c5a 0x274432786430c92 0x28c49f807f0726 0x184c09f41298e86))) (q (q (w 0xa142ca85491bca 0x192448289cd0772 0x4a44ac864f0c86 0x28c49f839313a2) (w 0x174a00fc2e3003e 0x274432489cd04b6 0x28c49f801f0726 0x9241e5838a803f)) (q (w 0x1d3c03f40a386c6 0x4fe1b58e4c8253 0x282c4ff88610251 0x94c12b893f139a) (w 0x25c436d801f0456 0x3b408d42e380fe 0x18ea076c37b06f2 0x217c4ac47438d72)))) (q (q (q (w 0x190c546869500ea 0x197409489cd0e86 0x230c4d788970dd2 0xb8c4b886db011a) (w 0x1652094c07f13a2 0x27044ac835f026e 0x1ae435d86bd127e 0x14dc51642e380ce)) (q (w 0x219c3d286eb13ee 0x14de36d87fd0caa 0x23446182e31519 0x2124512812885c7) (w 0x2f7a094c9d105c6 0x69c2e442e380de 0x1b6c5bb87e71456 0x4a65508128834f))) (q (q (w 0xf143a1c12f1641 0x4a41fd801e8f5b 0x1ff620088e48fcf 0xd2a484c401003d) (w 0x29bc4ac49238922 0x85449189c10e66 0x2d1408283791402 0x230c04181291c22)) (q (w 0x1f3c033845b011a 0x39643ee86490e82 0x26bc5128d5f1c8e 0x1fc3f3893f1d3e) (w 0x2392041c8971332 0x296404185b71212 0x211c42988491436 0x19c03f8129151a))))) (q (q (q (q (w 0x2742041c7e7127e 0x2344618083163e 0x4a620689868107 0x7a3f3c01f0106) (w 0x20c4c3890987ea 0x2556203801e9247 0x255449f835108e1 0x25c436d8083130e)) (q (w 0x1fc3f388e51246 0xa043ef8ac88107 0xce405347df830a 0x14dc36447e7867e) (w 0xc7a29bc0670d2a 0x234094431f8106 0x1b6c23888e5003e 0x1fc18f893f06a2))) (q (q (w 0xb8467089868253 0x45c5bb48e5803e 0xa3421287bd0c1a 0x109453b83510db6) (w 0x273c1a88067051a 0x20c48289af1332 0x11c409488c311ca 0xc7c49f83510db6)) (q (w 0xa344e7492380fe 0x24147238867140e 0x4a446188e50106 0x24fc1a886db08e2) (w 0x273a146c07f063e 0xa34491866d16ee 0x24fc1a8847111ca 0x230c03f86db063e)))) (q (q (q (w 0x27444728e1b0252 0x20c48284710c9e 0x24fc1a8807f0db6 0x24244b84129863e) (w 0x20c2e9428d8252 0x2346b388c2863f 0xc7c4e8828d130e 0x3804082883c88e3)) (q (w 0x11c44ac45d38f32 0x391c72c8e7e88e3 0x27dc5128e9f1782 0x11c429287fc8f33) (w 0xc7c4e88393127e 0x4a44b8828d130e 0x1fc4d78999112e 0x7e0418905003e))) (q (q (w 0x88203fc49d0661 0x35b2041c23d1646 0x4a62f785eb0176 0x79e2b881e718f9) (w 0x28241bc80310489 0xa3631089bc848b 0xf6418fc08d1301 0xe4e36683dd117e)) (q (w 0x27d2238c57f003d 0x1fec1be871b0f56 0x26b477b812111d2 0xd3c1c988ff00ce) (w 0x34fc45f856d01fa 0x14965ed801e8727 0xf0c4a98b550726 0x34fc45f831f0d9a)))))) (q (q (q (q (q (w 0xe4e12b863a863f 0x26cc18f86491369 0x1ff625083308aff 0x26ca41ec56f117d) (w 0x15c469648978c92 0x22f44b541e783ce 0x26043fd8a5907f2 0x22fc4d6808d1a92)) (q (w 0x19c2ae85810ae6 0x135a45ec4ff09fa 0x135e00e801b0026 0x12840a58ea70279) (w 0x237c5f48561135a 0x17e42cc85bd0b8e 0x18dc04688bf03ee 0xc7c4da823d1a1e))) (q (q (w 0x26f42bf828d117a 0x2d8c2028d98827b 0x12840a5857b032e 0x362c57188df135a) (w 0x13fc27e83730ad6 0x22fc03a828d0afe 0x260409e801f03ce 0x4f6033831f136a)) (q (w 0x15ac21d8b611961 0x19c2de801f032f 0x135c2cc831f136a 0x79e146857f0bda) (w 0x65c2d5841111bd 0x2de46c7883c83ef 0x22f41a888df0206 0x7c1fc896b0822)))) (q (q (q (w 0xc7c4da81e703ee 0x26d209ec13d00ce 0x23fc18f81e78c9e 0x81400f413d827a) (w 0x8162ba801e83ef 0x7a2bac583003d 0x80c00f457f8b8e 0x7fe0ff801e8407)) (q (w 0x7a288c511003d 0x171400f45838b86 0x145e28b801e8b87 0x7a28ac515003d) (w 0x15cc00f45818b02 0x15de2bb801e8ae7 0x7a105c20b003d 0x16fc00f45bd8b7a))) (q (q (w 0x7e60fc801e8b7f 0x7a0f9c1f3003d 0x82400f420d841a 0x17162ff801e8413) (w 0x7a2e3c5f5003d 0x17ec00f45f58bf2 0x7e2fe801e8bf3 0x1732281c5dd0a05)) (q (w 0x81c1b645cd8bba 0x17762bd8a1686db 0x33ca2fdc3d70fbd 0x116c04445fd8db6) (w 0x143e17d850e8113 0xa21dec6c30779 0x82c2e2402983b6 0x102c49c45ff8b02))))) (q (q (q (q (w 0x23445f413d827a 0xc7c49c8d1b0fbf 0x20f609e8981136a 0x13f627f84fd0eb1) (w 0x149c26b85ed112d 0x25404884fd1dca 0x131426184bf012e 0x1a4477248bd907a)) (q (w 0x25c04a809109fa 0x20f426284c3097e 0x13f44d648bd917a 0x22fc45e857b1187) (w 0x4f44c0883d011a 0x1f7e3ef8980827b 0x1b3a09ec28d0279 0x814367483d8aea))) (q (q (w 0x26246fc3cf117b 0x31c2e348e5862e 0xf543ef49058bea 0x1b3418f8939079e) (w 0x16a42b585e6863f 0x12e425d848b0a2e 0x4d428d80a70912 0x13fc27d88990aa6)) (q (w 0xc7c4da813d1372 0x65a27dc57b0942 0x26d409e89b90b52 0xc5427d413d863e) (w 0x65e309823d0f6a 0x230a18ac25b1ae1 0x65e18f89b5032e 0x13ee18f84fd1369)))) (q (q (q (w 0x135a0f3c31f03cd 0x149c294848700da 0x1af409e85730aa6 0x184c09d827f12a6) (w 0x24427d8ee50942 0x130c25f8097012a 0x260418f89b5098a 0x23fc0cb88bf011a)) (q (w 0x11b4157409183ce 0xd7c12d8a19050a 0x12842b984b2812b 0x4ee2b98552812f) (w 0xc7c4da8091112d 0x83400f4091851a 0x4d4520413d8a2e 0x1d4105816f08f2))) (q (q (w 0x7e405341978ae6 0xa3612d8a9a83cf 0x22c418fc08d122d 0x12ce086841308db) (w 0x12d225fccab0d1d 0x29446e44b58a2e 0x131662788ac8987 0x17da26bc10311ad)) (q (w 0x13f66ff84fb825e 0x3e007801904cd 0x135a133c20b0be9 0x135e1bc838106a2) (w 0x1cda27fc0911425 0x2445b345e78122 0x1f7e04888388e6f 0x34ca41cc0911081))))))))) (q (q (q (q (q (q (q (q (w 0x24438648418122 0x1f7604887dc8e1b 0x1c42397c0910e5d 0x2445f147118122) (w 0x1f3604887cc912f 0x1c020e0c0910381 0x24426647018122 0x22fe048899a899b)) (q (w 0x29ea422c0911089 0x24421848c38122 0x45e04881168863 0x353246ec0911ae9) (w 0x24450f48ff8122 0x248e0488d609213 0x2b4249cc0911b49 0x24417b493f8122))) (q (q (w 0x254e0488dfa85ef 0x25d221cc0910871 0x2445d049558122 0x25760488cc292b3) (w 0x3682278c09109e1 0x244071496b8122 0x25c60488cbc81c7 0x3fa4bac0911b4d)) (q (w 0x24475740ff8122 0x261e0488d969303 0x3b0a4ccc0911401 0x2442d7499b8122) (w 0x1c8604887208b5f 0x17223abc0910ead 0x2440a945c98122 0x16ee04885ba82a7)))) (q (q (q (w 0x2ca3b3c0910ecd 0x2440ab40b38122 0x5fe048817e82af 0x195234ac0910d29) (w 0x2444d146558122 0x1c8e04887229347 0x5123d0c0910f41 0x2440d341458122)) (q (w 0x14de0488536834f 0x83a3ccc0910f31 0x4bc67f40918122 0x33645aa8984841f) (w 0x1664744879f145e 0x253445c80fd0de6 0x15024d6c3c707ba 0x18a4245822b159a))) (q (q (w 0x199443449af8c4e 0x15e44c246659c96 0x1e7c517853b0a3a 0x1a5c46c81030cca) (w 0x16644d688f90aba 0x22e2332c6cb0de6 0x26b607e88699a7e 0xe344d9cd3f07bd)) (q (w 0x1cac49f49b58526 0x73c28e8cd918be 0x1b2c23889850aba 0x25341e488b916aa) (w 0x155c17482c5136a 0x245c4be8c930472 0x1e443cf8a2f170e 0x24cc1a8837b0f3a))))) (q (q (q (q (w 0x1cae0e485f48aaf 0x26144748eeb08e2 0x253445c89b596aa 0x155c47c83c707ba) (w 0x10140a6835106f6 0x19ec32e88d90d2e 0x155e49989ad0cca 0x3a2447485bd1369)) (q (w 0x11c234bc3c7129a 0x1e7c3658a2f0e6a 0x205c34b88f91c96 0x19ec48b89ad0cf2) (w 0x155c5aa89850cca 0x1c322abc8691266 0x15d46604665941a 0x1aec49b8a0a8d2f))) (q (q (w 0x24de3e787dc90d3 0x17424d6c35f0d6d 0x25ea2e8c6b70a56 0x16dc5708c290596) (w 0x26d674a83b08597 0x59a4dcc8e915a9 0x4dc44c406580ca 0x2dc431149bd8b02)) (q (w 0x1e744ff881d10c2 0x1cc15849c19782 0x273636d8a328563 0x29a4e7c44f0df1) (w 0x171a0fcc1f9041a 0x26437a45c78ae6 0x10943c08b528133 0x10a4689478186ae)))) (q (q (q (w 0x278e40986f893a3 0x1b4a4fac2610c75 0x160c3794a0188e2 0x17d4277801e9427) (w 0x1afe1af86be89df 0x38120a4c149014d 0x15742fa4a179336 0x80e10180a6943f)) (q (w 0x4e609c812f13e5 0x1b323f5c7eb10a5 0xdac3ed49b39366 0x10ac23049f386d2) (w 0x35cc38683211457 0x15844e543219a2a 0x290e74f8edc9467 0x57218ac3d10629))) (q (q (w 0x190c32a415d93e6 0x1f6a4f9ca1b0cab 0x190c11e827f170a 0x279c18a825b0bb6) (w 0x8d44cc4a55963e 0x277455a8596846b 0x10941ac459794aa 0x295636689e686b3)) (q (w 0x2fcc4f38849162d 0x165c466808d1322 0x234205899094df 0x29dc16589e894ef) (w 0x10244778a6f144a 0x165c466808d1322 0x1b3c4f342cb92c6 0xf2c165855d0ade)))))) (q (q (q (q (q (w 0x165c466808d1322 0x1b3e38989fc8597 0xee4321809517a5 0xb2c1dc8a550596) (w 0x165c466808d1322 0xb2e0338bd8812b 0x2f0a2cbcb2312c5 0x3f45dc86a71602)) (q (w 0x10da389c56d0b52 0xdfa21bc3bf050a 0xa0c11581851ac6 0x2c5a52ac2b5056e) (w 0xaf44614a6f8ade 0x9745c24a77858a 0x22e41e588ae94f3 0x33d44b24a7b9512))) (q (q (w 0x2a241f980809513 0x2a262c08bba8103 0x842546ca0d12a9 0x29a108c2df0ae6) (w 0x4541654a9b837e 0x1ff444c826d1543 0x156c13f87fc9133 0xcb418e870c9547)) (q (w 0x2a9628b85c4863b 0x7e1048517003d 0x204c22783170e8d 0x24142fa86f50df2) (w 0x2ae6170841a9557 0x254a563c5771555 0x27441198a0d063a 0x290c3ab4ac99416)))) (q (q (q (w 0x212452c8a43944a 0x34409c4acd90a6 0x82457580a695a3 0x25cc0cc892495a7) (w 0xe43454ad993b6 0x15441e2877100de 0xf142fd84788073 0x28c22a8c06f14b6)) (q (w 0x572153c551054e 0x18b470b415d8686 0x1acc01c815d0082 0xa9c1e2813302ce) (w 0x110437c8a4103ea 0x16dc32d415d9482 0x17ec1d284788687 0xf14153815d055a))) (q (q (w 0xa9e2d886ee82bb 0x5745ef844316d5 0x2fbc01c864313ce 0x1d42c0816e82bb) (w 0x17ee32180388aa3 0x1b523b8cc9d13cd 0x4bc3b846d5878a 0xe23b8c3c506d6)) (q (w 0x1dc450789d90c7e 0x17ec01ccbef02ba 0x17ee14080a682bb 0xaca3b8c0691ba1) (w 0x2e4a518c27d0492 0xc1c25643398672 0x37240648dce860f 0x29961e28a648193))))) (q (q (q (q (w 0x271c03a86430271 0x271a56dc3c5152e 0x2b6c4e187170c92 0x2bbe2ba8bd095b7) (w 0x1552578cdd314c9 0xf145ca86b50af6 0x2b0a2aacadb026e 0xdc30d8209074a)) (q (w 0x15dc2aa8137078a 0x8240b746b595b6 0x154257ac06f15e7 0x1ad422c8af51586) (w 0x2b6c09b83c50aee 0xf1403a816e8d6b 0x116257bcadb026e 0x4dc1e283a50c36))) (q (q (w 0xcea22cc55515b6 0x2a9c0b185550616 0x2b6c1e2845915ee 0x2b0461a848482c7) (w 0x58c56d83c5026e 0x2e6c09884868617 0x4dc56081630616 0x2b6c2bd83c515b6)) (q (w 0x58e05f81668263 0x29e4185c6491281 0xcec2c289448677 0xf1430d83b10d66) (w 0xec61e2813e8677 0xf141d88ac1100d 0x1a9c1f6433b8676 0xa0404c43b187ce)))) (q (q (q (w 0xcee19d8949050a 0xf9e35586a307d5 0xfb60bc81751185 0xcec08f86431289) (w 0xaca19dc3c5152e 0x201c12e80c90bf6 0x1d409c8aff01a2 0x4bc0988543078a)) (q (w 0xcec4a2830b0266 0x1f34601425d8e2e 0xcee28b84bc8617 0x374c3f08641104d) (w 0x4bc04e82470daa 0xad2123c3c515ea 0xf1419f8247050a 0x16041e2833f160a))) (q (q (w 0xecc31b8a60848f 0xf145ef88130d66 0x1f9c55f43b3850a 0x16046a28459814e) (w 0x279a123c247078a 0x2bac22c455593c6 0x91e1e282470412 0x116603786430765)) (q (w 0x3234496841311dd 0x1b244298a070f8e 0x17ee48789cb0d76 0x15ec2c083af0846) (w 0x4245e6816b0aba 0xeec35f813306be 0x15ec2fd85808c37 0x191c14445fb8aba))))))) (q (q (q (q (q (q (w 0x243c2fd8037090e 0x379456183af0846 0x1afc099809d06be 0x243a2fdc61b0776) (w 0x160401b46378c8e 0x4cc31b896d0fb6 0xeec35f81bf0c36 0x1f1c6d989e8806f)) (q (w 0x272a30dc56b0f46 0x186c35c86bb111e 0x108c225897b006e 0xeec35f890f0bf6) (w 0xeec099835f075e 0xdc68d89e6806f 0x267a01bc3bb0d7e 0x2bca225c3bb06be))) (q (q (w 0xeac18980a70912 0x17ee24e8e948627 0x122410484b502de 0x12744da461b814e) (w 0x1a8e11e89ac8c6f 0x17e2355cc8311d9 0x19e400d46d58b7a 0x14ac2f6801a8e2f)) (q (w 0x5c147823d135a 0xe3412d89d304a2 0x5e1af83bb0716 0xda413e84a517bd) (w 0xf146e944a58032 0x38c40b981c68fb7 0x40c0f087ef0eba 0x4cc12e82470e6a)))) (q (q (q (w 0x2f7c40980a706be 0x26344f381310fb6 0x1a412a83390072 0x2bc447541c7878a) (w 0x1a412a8339038e 0x12920e3c3c5104e 0x279c1e2836905c6 0x29640e98b3685c7)) (q (w 0x97412387350fde 0x59c47580e50212 0x25dc037833f058e 0xdac09787ad17be) (w 0x279c09883c5038e 0x1bc5fa41c785c6 0x279c1b58bdf078a 0x40c59841d39216))) (q (q (w 0x8ac129825d0e6a 0x1eb44bb813103a6 0x1b144758bdf0412 0x4bc4f3836b01be) (w 0x1dc206fc90b038e 0x18fc1d941c7878a 0x279c0e3833f03a7 0x160424c8502838f)) (q (w 0x276461b80c91b9e 0x299c0688069078a 0x150c171882704aa 0x71c41342478262) (w 0x242c06f824705c6 0x71e020817081bf 0x217c04f809913cd 0x2662aa890b00d2))))) (q (q (q (q (w 0xb6a123c55b16e9 0x279c1e287431d9e 0x35c441342559bd2 0xc1c40442e3878a) (w 0x9546f489e704fa 0x106a183c63f13b2 0x209c171812f058e 0x2f7c03783c5060e)) (q (w 0xe412a89e71bd2 0x4fc123882685c7 0x375412a82e3050a 0x279c1e280991bd2) (w 0x1cd204cc0df1216 0x40c544837f1492 0xd4411588eb087e 0x179469a425592ee))) (q (q (w 0x1dac3e0869908ca 0x1e5c3ce89ff0fe2 0x22fc246862285c7 0x185c3c9881907ce) (w 0x18dc2c387fb0fe6 0x157c0b980d9020a 0xb8c1bf80e50346 0x9540c88e870bf2)) (q (w 0x2a4115832f1342 0x19ac4bb835100ce 0x454211892913b2 0x2f405f80c31582) (w 0xcc424e806f056a 0x139c34283c50e16 0x4c45ef8a0f04ba 0xe44c689e704fa)))) (q (q (q (w 0x18fc01c841d0446 0x29aa05eca0f13b2 0xf1431f8285017e 0x199205fc9e717be) (w 0x75407882bd0582 0x1e4c232837f05d2 0x18dc3fd8a0714b2 0x22844d080c3096e)) (q (w 0x2a41978131078a 0x26344f38bdf00de 0x19ac1a880670072 0x29ac21182850aba) (w 0x2fc0b8863f1512 0x209c0218021007e 0x283c12e89d9017a 0x26411583c51c86))) (q (q (w 0x1bc06f892912ee 0x2f648589e717be 0x18fc4ec825b0835 0x4bc09f82c7050a) (w 0x2f7c03780bd0032 0xe404c89e7078a 0x2a2200cc0df1216 0x37a401f83c50412)) (q (w 0x5ec21481ba817b 0x1f6447f8d6d03aa 0x1a6415e82c50a16 0x1dac17482ed0e6a) (w 0x1fcc3fb87931406 0xbc424e8c090ff6 0x157c31f84e70d0a 0x4c41e288a11342)))))) (q (q (q (q (q (w 0x2a43358067065e 0x4541d48039131a 0x9746f480210d66 0x18fc08f403986be) (w 0xe9c0b140398072 0xf1405e8039074a 0x37a401f80690456 0x74c1b58a0f13b2)) (q (w 0x641b58a0f13b2 0x24a448589e712ee 0xa1200cc09901be 0x1d0c16d8a0f195a) (w 0xf1404c801906ce 0x2c0200cc90b13ce 0x300201cc7350206 0xefc2208a5b1482))) (q (q (w 0x266046898c807f 0x6405ec8c918ea 0x30e1068478817f 0x3662de858310f1) (w 0x30e06181e708f1 0x3a7c67181830e5d 0x1da468a8e611782 0xd3c4338a0714b2)) (q (w 0x47e58f892881bf 0xf6c1ea83c91365 0x1b3449488b1023e 0x1884496411f9252) (w 0x5ee2ba86ca82c7 0x60e2de8583123d 0x1b3449441a38de6 0x24a4238897e8377)))) (q (q (q (w 0x24840a98cd883a7 0x3d45aa856d0b56 0x24a420888d103a6 0x79e08f8b351226) (w 0x24a40f38ba71221 0x88e5aa892083cf 0x79e08f81e7063d 0x357212ac08d023d)) (q (w 0x74c08f856702a6 0xf3c48883c31226 0x95448b89290376 0x24a411181e71256) (w 0x24940ddc649023f 0x79e219811e83a7 0x191c559814b1241 0x22441464223823e))) (q (q (w 0x47c11188f104be 0x375c478425586be 0x2184531822304aa 0x16040b383710756) (w 0x107c2598a110d8a 0x122422689151256 0x24b435f882308a6 0x74a111c46d0776)) (q (w 0x160400f42558bb6 0x11b412a81e684bf 0xad62c0831284ab 0xa2413e864711e1) (w 0x37dc219427d823e 0xa12171c35f023e 0x5c49282690c82 0xb8c28281091ae2))))) (q (q (q (q (w 0xeec111825504fa 0x88e488811f08da 0x47a12ac2db1259 0x944572427d8c82) (w 0xb8e21380fe85b7 0x141414080c914c9 0x8ac07288030566 0x362c4348b7911a2)) (q (w 0x2bfc0688a4b0b02 0xd4449280750272 0x88c49683c5122a 0x11b409885610a86) (w 0x3260dd811f11e2 0xd9c13e828504a9 0x6ee47883c50192 0x4fc28388890181))) (q (q (w 0x58c060c3c5050a 0x23c406481bb124a 0x8ac31d40c988da 0x88e32489248377) (w 0x32212ac3010e6d 0x2482064c11f0c9e 0x293c064427d8ac2 0xfe142803e8193)) (q (w 0x5c2064c0c91259 0x27c038861b146e 0x18ea140c51d0b02 0x16c488428d851a) (w 0x249432e828d05e3 0xc1e08f80c91226 0xc1a189c3431091 0x10cc08f86690c86)))) (q (q (q (w 0xf445444307823e 0x7fc50489110966 0x1c8c42988d114b2 0x21dc48b846d0d92) (w 0x32448986bd1232 0xc7e65b811f03ce 0x8f425c860f0f69 0x16042ed89210916)) (q (w 0x381c2a0892500ea 0x29bc38c86491162 0x1bbc42488610c86 0x244c18f85b70686) (w 0x47c0f383070192 0x47c064891305e2 0x2904155826a83cf 0x16a46ca8b2a8557))) (q (q (w 0x244c35e830703ce 0x14120f3c11f0192 0x28c359836514f2 0x79c072825b0716) (w 0x28e08f82230796 0x398c66288410dd1 0x391c48a83570db6 0x244c48c88771d8e)) (q (w 0x281c423860d0192 0xdcc4248a2510a6 0x245c3648723122e 0x1af448c88770146) (w 0x28e08f80c91226 0x1f72178c35b1c89 0x10ca183c6d70db2 0x1402051c11f0146)))))))) (q (q (q (q (q (q (q (w 0x28e44618deb0c6a 0xfdc48b89230ed2 0x1b9428c891515c6 0x1ccc39d81b50db6) (w 0x20a44008acb0596 0x1f3410a82190e82 0x357c4cc87dd099a 0x2964512876b06f2)) (q (w 0x21244278a1b140e 0x21dc364884710a6 0x47c1a786bd1232 0x41407e80c91226) (w 0x244408188d101e2 0x16cc0f385310146 0x47a0dac5a10b52 0x79e0648913162e))) (q (q (w 0x197433486311249 0x8ac61386ef0916 0x212452c8a2506f2 0xd3c0da81e710a6) (w 0x28c48880c91226 0x6d649b84908147 0x79e72c8d5f0ecd 0x304218fc5310c11)) (q (w 0x398c48943398b62 0x1cac23143438192 0x16040648913084a 0x60e0c1845b08da) (w 0x17c21adc33311e1 0xde410a80351d3e 0x21dc30a8cbf052a 0x244c21283571232)))) (q (q (q (w 0xa5652c811f0192 0x118c08d80b70e19 0xd5c74f83791a2a 0xa544928cbf084a) (w 0x2964501839705f2 0x211c42988491436 0x246443b856b0876 0xd0c21283570d7a)) (q (w 0x244c0c18e4911a2 0x14da05bc11f0192 0x24ac48c88770c86 0x324489811f016e) (w 0xb6c6d4835a8307 0x60c48883430636 0x157422d846d186a 0x24ac05185611242))) (q (q (w 0x2de0e9811f016e 0x9f20c1c9f30f79 0x1af4364855d0156 0x2ae08f80c91226) (w 0x31ac48f41d39d0a 0xe6408a81d30156 0xd5c35e87bd1436 0x24640c1892b084a)) (q (w 0x1924492823d10ee 0x47c05b87c114c6 0x2ae0b180c91226 0x361c3b4842d01fd) (w 0x2de52c8a07130e 0x3fe60a8be71cbd 0x24520b1c1e91d55 0xe620e9c0ab182a))))) (q (q (q (q (w 0x362c72f4295885a 0x74c08f80ab122a 0x215c65441a38346 0x248411e8e8514f2) (w 0x193c347892511e2 0x2ac48a86490c86 0xef20d1c1a3023e 0x296407f41d39ada)) (q (w 0x32448981a310a6 0x10ea07fc0ab122a 0x47c06489130d7a 0x357c72d891c8347) (w 0x289468a87691cc2 0x68c4298849140e 0x3fc49580c91226 0x149c13e80a28347))) (q (q (w 0x1c8c46885bf030e 0x324489891910ee 0x47c49580ab122a 0x12845b140ab81fe) (w 0x190c2ae868f1242 0x1af40d180ab0d92 0x161c08f80c91226 0x7e00f844e8157)) (q (w 0x61e08f856b0145 0x25a0d1c0ff1256 0x1444249811f0c86 0x28c2b089210346) (w 0x247c08f80ff1256 0x25e08f82230156 0x2ae36c859d1821 0x5c207fc6bd1af1)))) (q (q (q (w 0x2a0a0d1c5810416 0x65c1a34223812e 0x82c496813d101a 0x15844588921079a) (w 0x28c0c3855d0ade 0x245c08f82231256 0x99c4584223812e 0x28c0c3855d0ade)) (q (w 0x25c48b811f033e 0x20320c3c2231222 0x2de2133c6f9027a 0x1044468827d8206) (w 0x88c488834f0ad6 0x245c0648913023e 0x15cc13342db812e 0x61c49582db05f3))) (q (q (w 0x61e4968097122e 0x24ac04b8411122d 0x61c49085610146 0x145c2fc40a3823e) (w 0x190c4408a2903f2 0x37f45f6859905b7 0x147405188d10206 0x24b40c389210ac2)) (q (w 0x24441a78097122e 0x324489811f0446 0x28e14180ce812f 0x257a064c0a91451) (w 0x155c366411f817e 0xfa40d884ce830f 0x132c16286dd07de 0x7cc10141b186a2)))))) (q (q (q (q (q (w 0x19c5668e9283e7 0x1a9c11f83788407 0x88e2dd86e91a12 0x8fe0ea81e90e5d) (w 0x25a1a1c0f513ad 0xe44e34347881e 0x12d21adc94511d6 0x157c29c43698912)) (q (w 0x7e00f86f8874b 0xe9e3778a2716a5 0x71a1d4c1e119ed 0x12ec24d84b9018e) (w 0x71e40983ac818f 0xeae0468e8f0da1 0x25a1d4c5b10751 0x9c432c43bd8806))) (q (q (w 0x25a1f3c7690856 0x23445943ef87ea 0x10ce04689328837 0x20e5f9808313f1) (w 0x10cc366846b0df1 0x10cc69f88b28867 0x25a21fc9490867 0x113c37e44418a8e)) (q (w 0x10fc2b78944889f 0x25ac2d68ee688db 0x21245038a2502aa 0x159455980ab10a6) (w 0x281c07144998d7a 0x19dc33388530156 0x1af4319843b0ad6 0x230c3428dea81c7)))) (q (q (q (w 0x391c211842d0dfa 0x11842348d2f1cb2 0x281c512876b02aa 0x19bc4298849109e) (w 0x2a8c403449b865e 0x8f44798c3514f2 0x1924321864f1282 0x1b2423688b30aba)) (q (w 0x1af449e843f128a 0xc72252c43f128a 0x126c4a444b39a06 0x24cc252893510f6) (w 0x1514321849e8937 0x19bc37486a50ac2 0x1f4c42387f10d7a 0x25c2252cd2f0f9a))) (q (q (w 0x12d62318469085a 0x6b60d681a9187d 0x12d40d685190949 0x126c24c87cd1002) (w 0x1fc4697887b126a 0x25144298a07108e 0x394a0d6c933087e 0x16cc0d644998b12)) (q (w 0x1af45498c290932 0x6b621f89450936 0x6b44308a631525 0x10fc4a2849b0d7a) (w 0x266c72a8896835b 0x34bc27887110b4a 0x2ef2196c461065a 0x262c03244998bae))))) (q (q (q (q (w 0x2852008c011026e 0x15fc4704065911a 0x160c167449b9376 0x19bc56242cf8936) (w 0x22bc48688cf0a3a 0x126e48585cf1206 0x22ba252cd1b1171 0x95c04b44b5811a)) (q (w 0x12ee1a88dfc8973 0x132e26f80f51c1d 0x2a14267c08d1181 0x13ac03044df8d8e) (w 0x18617382e90046 0x218458d8d2f02fd 0xe043ce89ff0f22 0x1400180250046))) (q (q (w 0x3afc0bf40038092 0x19c50586db06a2 0x130447f8b1a800b 0x2639787850012) (w 0x1e8436c8a1711b9 0x1439b80090047 0xc4ac858d1a5e 0x754024872f0f0a)) (q (w 0x1cda002c46108d2 0x11843ce8bc11416 0x11a40ea80490472 0x12012cd73064e) (w 0xde4002c9ff10c2 0x1e14001800910aa 0x94397870d0f22 0x35cc230858d0472)))) (q (q (q (w 0x124193846903aa 0x8e43c880608007 0xde42d48b448013 0xbfc00488630f3a) (w 0x35cc230858d0472 0x282a004c32709ba 0x940018791000a 0x35cc11c83270012)) (q (w 0xa8402687368007 0x291411c80031872 0x35cc230878314b2 0xc9c503846903aa) (w 0x266978022800b 0x8e4e5861313b9 0x26e2012c08d1189 0x26241e7843f1c66))) (q (q (w 0x34fc4e188c5011a 0x2764366852516aa 0x158c6e040618532 0x1820bfc12101fa) (w 0x157460440618c96 0x159c604438184ce 0xe643d4876d0702 0x1b0c21e897706ae)) (q (w 0x185473486f90242 0x9b411e8331093a 0x1c321c0c27300c2 0x1fec5068b9d0192) (w 0x370460480fb01d6 0x4841c0838f0ac6 0xa741378271009a 0x268411e8331093a))))))) (w 0x9cc73486c3131a 0x3ae13680610c2a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084252354572324438041),(1,792319407653467446512659537929),(2,1072093856531963388639928754217),(3,17046183961),(4,555403967635451943373432559532556947922950),(5,14942159955973048942596),(6,1031440325292630162),(7,810742502202318995),(8,4361173682033826073711957572100148),(9,14631403653),(10,4612172455569212604445),(11,9335083926229162860692),(12,1116993323170463784),(13,14631403667),(14,14631403683),(15,1148536664785887328),(17,1144005571663134806),(18,125354526933057),(20,36573695829053720991342617),(22,6085386449600359341903236829511696),(26,12545173145334084706309),(27,6752323574879898247233),(28,3579060192607648120861),(29,487803992781518142590420033639),(30,918828893057810573),(31,869299743725264998),(33,108312969625746),(35,729663412841750553),(39,459406197741830160),(40,762626680691143759082440548405),(41,729663412842209399),(42,3394597271413434261533),(43,84628386437720248095547414),(45,544983937114873876),(48,1026886689429463079),(49,1188972292932182020),(50,8449464570855527096422),(51,974901),(54,7969961826473695289446),(63,124255954845767),(64,99510097756188),(65,9187509981886830616678),(67,1031419432960991365),(68,58337054131051667529867317),(70,532505),(72,119697676230352541602906178),(74,17047134377),(75,1409068),(76,136352327729177),(77,15238159087663946547222),(80,65289927228437015951573145),(81,7121235942204914212966),(83,11678236816),(85,4612231018859996078168),(87,436896996301971481),(89,3568538506166380563053765629552914523060600838),(91,1072086601833347569394869575686),(92,237708969987889299084955287558),(94,136351724011640),(95,136351723749416),(96,8449451059505949515878),(97,7121298997547969658976),(98,89462908966927663184003080),(99,68916741603287597042507912),(100,17114341393),(103,869291496448508057),(104,14362927207),(106,562193327265861663952377045139369488449555),(108,1139547059998621792),(111,943340838891370662472672780294),(112,14363025563),(113,309521583406354034870194642950),(115,982944339723124794798035222532),(117,631424377863866885513150783513),(118,983017482207241834321506705414),(121,84628054184646193965113349),(124,123615100264523036400721926),(127,1693419986854797337),(139,427414925790639929054189556803002207272983),(140,1531292598621413401),(141,119989614136321549866778630),(142,84628054247696038992486420),(143,136347495350312),(147,10256632915856673923090),(148,3925075450783719799298179654463236734967873542),(149,26599578012717786016718868),(152,100616656592982),(156,8449433037409784758374),(157,118211594469472),(158,118760208998496),(159,828762947891437715),(160,963870386419851410),(162,309521583074312634946017402886),(163,1441187618846138397),(164,55617081739906142700814489),(165,118209782161510),(166,16711630906),(169,12581075822869570035737),(170,1441187618577834029),(171,435577547887050109217807182445045920972806),(172,7010586996361904955494),(173,103367511405016790553763859),(174,106115154387097),(176,74961296842324652801376281),(177,12986944727638820266001),(178,8006711184589094887577),(189,16711360608),(191,35666521727382600158486536),(193,794795288617486432798153039878),(194,106114550341785),(195,9335174023511216128064),(196,74960300628061137415471224),(198,109413689352324),(199,119997251088369166206705670),(201,8117405154332609020028),(203,64986884103283865640181856),(204,208915598368813),(207,995364245246312501),(208,139653346279526),(209,7121271958905895845984),(211,170159129985684600992166132798790010339334),(214,7084360440960562659373),(216,427412432615927460145371988204940930629636),(217,841863911329520697180749733913),(218,32040223973968167576289284),(219,1576312652513886231),(221,129757740843045),(222,7969822189595405746312),(224,1806001730732261442),(225,990912328639176863),(227,9408668240540568174736),(231,84628386437713650757304337),(232,2028404381750012643538557139468292),(233,31240779576294896377889521364360956343180261982214),(236,1387164214258737197),(239,12986944727638819971089),(241,12618104419557713666070),(242,4612231001814612721693),(243,940927521756982620511921029124),(246,1148520721666203814),(249,95668317429856),(251,106113677893728),(252,106114550341728),(255,88521223381088),(257,37783396272289714905751558),(258,136903762042976),(260,88520954880096),(261,106113677860960),(262,106113677795424),(263,824258248752439443),(264,8412683662800972619872),(267,563000534916046868),(270,6789181034780524052638),(271,1387138925356883993),(272,8338820134109770457190),(273,517280375533232808550152481855633786814470),(274,11544125607),(275,9150400305012298367096),(280,968378385838825619),(282,17614319690372283231802289712321839108),(286,15369789542),(287,14462684238689358585862),(290,6247705145132832023588402897420322),(291,460567498233375961318052618342),(298,19042721724458782177755142),(302,824257699197952052),(303,10268844128),(307,140202229637216),(308,1026915284316102803),(309,4624845003556936266237876657873032),(316,10847144907794660253730),(318,544983936980631581),(319,92919941062758),(320,465562773870024232585188786012213905915991),(321,96218610196582),(322,100616656707686),(324,100616522457190),(325,100617059360870),(326,71335072781293328414834732),(327,6752323574879495544935),(328,11843372711801917210653),(330,93696104744499372198453270),(331,10847144907794593128457),(335,102266795630643),(338,114860497212369227651678228),(339,1711436585126076445),(340,51511966255614090670908775577913057330),(341,37886912840539042921129371954905817235),(344,792726454291169425),(346,57732997112668219841388640),(355,5030493192607359946244923663122552),(356,102262970998904),(357,1396146124611698710),(358,207266331418721),(359,995415372738592796),(364,842268249416818790),(365,1148538864211533920),(367,15301812327),(369,419244658888842956638648887774712046944262),(370,1531339877957271572),(376,11437512780695071793171),(378,2150187987981889525463080228667396),(379,28683330110116605952551014175987435084999932559364),(380,140202162528352),(386,4464508418342739353632),(387,1783494180170465346),(389,32040076422541273087885342),(390,1076461477756739720),(391,14020552419000424833116),(392,8338788606713825362083),(393,1697925784901230612),(394,1031423831812808851),(396,71938096822548198619160678),(398,14610114067294798987270),(399,124826092412243085760020501),(400,119695462494940364083109894),(401,16711868600),(404,1860053724232704050),(406,4237577169921611907014013183625775077092687878),(408,124258102853734),(410,1387199398630826004),(412,37783433413511579448311837),(413,972885281383448672),(417,11363649242107526488089),(418,105564995944616),(419,16980123692),(421,66526628208708),(426,5111731785462529393129645130055720),(428,4464548950739654205472),(429,614082943658428493065328410660),(436,534849946031262593001563758688),(438,7674714822310257369228),(440,208915598680123),(443,1121496922730168344),(451,3062402729309374701572),(457,1062975417752035430),(458,136354744041592),(462,11806208973589176492073),(464,4464548944141980303385),(465,136350717116517),(466,12544222869869724057668),(467,4612172457769041379369),(468,4612172460517820334109),(469,1121515065812983860),(472,1414164371814563866),(473,9408663729242681507942),(478,16980074540),(489,105564391383104),(496,5030488246590375301226297874907284),(499,37783285708925460701110313),(502,2150123604822501389363800002658310),(503,12953542700),(525,98966247579700),(536,14610105065593773359110),(537,140204444123188),(538,130307430506668),(539,869297544702009446),(540,237698391407338813264566026246),(541,206716307161185),(543,16711581748),(544,8707894651363544571948),(548,136352327270441),(549,7969817698090406297748),(551,140203705983120),(552,1535757713060167700),(556,9408663729242681450617),(558,1531307442095808565),(559,1067479020399337619),(566,98962019614745),(568,16711884896),(575,17046896705),(577,108312768168068),(578,109412279795844),(579,116009349562500),(580,95668116070537),(584,1459221259950268420),(588,846786653761943454492775669791),(589,623996741096610919615184609320),(591,21878325319),(592,14430036070),(593,12618104422856315822087),(594,1121501872478748696),(598,8449410519962276364451),(601,1744448172930152388262226250842118),(602,92369177813032),(604,125905424130092),(605,436896996570603549),(607,544983388030222384),(609,97318323159199),(610,11363896994513394483228),(613,29319661106850701928275993),(614,1824016129241743426),(615,117657945423937),(617,10330613578273650876441),(618,120407396073604),(619,1387210950280912932),(623,1121515618588868673),(627,130857051668582),(628,68311061118291729234288742),(630,2398315445104255696916),(631,118761014427744),(633,7010586994713040208025),(637,5030508054537882609381064693448806),(638,41209982844858729100866673924759289958),(639,3166831053069703132748883200831401373210902534),(640,1648378493627318318),(647,111233572103004958306590767),(648,14027432032),(649,972890232608399496),(650,114912723607648),(651,14026940512),(657,37783285731457754704044102),(658,2039904),(662,119861130453138),(663,1139547058119573532),(665,20771662180297450013076752979150012437),(667,2535600812776009528177120678158342),(670,136349643374657),(676,1031424932129874068),(678,1576312102154035230),(679,7121267459704650645606),(680,6789163015433339715680),(683,76473745600603882857594944),(684,1031423831544315944),(685,15235047526),(697,14564384864),(698,136903761535072),(699,119311441272928),(702,140203772993638),(704,14563876960),(705,139103053652064),(710,1441205211434975261),(711,1387164214527172653),(712,2029380559781438365718),(714,6752323580378127450214),(715,139654688415798),(719,106389051204313617468227613),(721,125358956970084),(722,208915598630941),(727,7708107968794513469805570184945670),(730,12544240882068874698781),(734,139103053766752),(735,121510732996704),(737,121509793472608),(738,990910679237263456),(739,120960709165152),(740,237704134395291305010513772550),(741,1878051628054388756),(742,995415378107793505),(743,117657945710681),(744,124258505605267),(745,119997251088368065889583110),(748,1576312102422495262),(749,1031423831812915353),(750,118207768846438),(755,1697280615260121800708),(758,139103590522982),(760,2028404381750012634529708617285636),(761,7932928714642595979400),(762,120960775880800),(763,614075690251206369365896134758),(764,120960239009888),(765,12618469245764227498071),(766,4612140914428902522921),(767,990906280184062048),(772,15237560108916392214578),(773,968381683366830182),(774,3383611),(777,125908511146086),(781,465542171079537907590752302271392547274839),(782,1769969634238832644),(783,8449577159745693040742),(789,8707894634869326946406),(793,563016481794523233),(796,96723400436858901852659740),(797,129757741351014),(798,129757741686886),(809,1711436583045275677),(810,767560607753208066750372306950),(813,1878069770264969236),(818,163421989087109479419942584324),(825,1711436586065633357),(830,124826203092707527279206455),(831,37783433354948289671438361),(832,117659824758903),(835,3210012722242485723161),(836,16711688345),(837,7121267469050499432550),(838,56219662838590017286627376),(839,25233924183),(840,118761685925990),(842,933444573017611153173440290822),(843,136901345615968),(846,1387164214527172649),(848,119860458881048),(849,1031439775671165030),(853,815237302782885916),(855,1693453527530020952),(856,1387210952025743396),(858,824251650809790550),(864,139650258903160),(871,4612231018860734251067),(874,1139531116207931488),(880,15053101678127867445306),(895,4612235524110300315745),(896,1751958535203815490),(897,14499438098204019703812),(898,139654957080672),(899,855786745887121574),(900,14794586003383372529668),(901,855785096552456355),(902,1783450743219552262),(903,15089733908562725355524),(904,1841997538375368710),(905,4612172460517014929433),(906,1391681010508791828),(907,1139541013222342803),(908,3449173),(909,3547417),(910,4464643538976615276576),(912,7708107968794144530410048858595334),(913,113945870481970540329541638),(914,6789163017633034084454),(915,3219725),(918,9150400301163202388088),(919,1765436344710070278),(920,1445687919536087081),(921,6288235307460345269194200354848786),(922,1531277205458821149),(923,19042721724462630468452358),(924,128451984121095870547787811),(926,9408708772937214402707),(928,3252503),(929,9408681751889541537939),(930,3350807),(931,7084410014100092207265),(933,1711436584387452957),(934,9408807857626910466201),(935,208915598884965),(936,3219739),(939,1783634368037142573),(940,66526762426438),(941,3514653),(942,3547421),(943,15532708014095745040434),(944,106115422715932),(948,175926222970927),(949,3481969),(951,4464548950739251470361),(952,6789194547778630656133),(953,3252517),(954,3186983),(956,3252519),(959,3449129),(960,463906499706937385),(961,3547433),(964,1459221259950268437),(966,3416365),(968,3481901),(969,3547437),(970,3416379),(972,126035128678111334384345094),(973,29319697991322303774007304),(977,563016481794433083),(979,37783396389402547207905321),(981,3547447),(983,12544457075194570924061),(985,534855083523274103454310801556),(986,130857052069990),(987,228715531870249),(988,563016479780806685),(989,756693807639068712),(993,8338820134109770432614),(995,36574359871296433486667817),(996,3219781),(999,3252549),(1002,3252551),(1006,1783483732595408962),(1007,163424709612943488351884935172),(1008,1026909785281298532),(1009,17114259615),(1011,97318390276254),(1012,124258908168355),(1013,1697912588815736877),(1014,846844682201284956692020650015),(1016,3383639),(1018,2393564522011669832017055712936006),(1020,729668911339962396),(1022,124259243704422),(1023,7010587004609315938448),(1025,77075773269958246540673171),(1030,140200686117008),(1031,55617340025843423485517960),(1032,3514721),(1034,29319698144463385218441247),(1035,119860459208768),(1037,175938973737005),(1038,3481957),(1040,12544348973408136495124),(1043,1116981777828708472),(1049,729666712316706840),(1050,1134996176338190460),(1052,14611532742963090702365),(1053,4612172439626294001684),(1054,136901546942560),(1055,1396149973036736534),(1056,309517956370640773950334025734),(1057,1026913082406707240),(1058,4605269960899894192796785007392835296508821508),(1061,972866589752885380),(1062,124826092412248034099478578),(1066,14647012061241271173124),(1067,120409074065540),(1068,2548021),(1070,279253417023684628),(1078,855784545454309478),(1080,1441205211434950685),(1082,129757741613158),(1084,136354073247864),(1086,17114341479),(1089,55616491376532992417751176),(1090,972895730300870809),(1092,8449369985366539518054),(1093,125907370295398),(1098,118211594076262),(1099,1837526928123854914),(1100,93700089921350801614626869),(1102,1031432078418583654),(1103,130857252995174),(1105,97867407704196),(1107,77075810226508333615022182),(1109,614083549412732016268386697318),(1118,136903627571296),(1121,262470491963644309505084358662),(1123,1540348728224448519),(1134,53171270007002193249724695823788670982),(1135,1121514517668733024),(1138,16040583271),(1140,11400524734548804837396),(1150,1441187618846269481),(1151,188180789725234124029280960516),(1152,119860459012136),(1154,120960775757920),(1156,163424709428498568361369796612),(1165,186922882850836),(1169,7707625161601091249870353375412230),(1171,4464503914743380500525),(1179,1463728159052103746),(1180,28682973269609710580374689862505882422717125361670),(1181,2398315447853504561184),(1183,1837526928593756226),(1185,869291496448491673),(1192,1531274456746860563),(1193,980545228758551464768329465862),(1194,14610114065644726231046),(1196,15089873537195483340806),(1198,30529029805961730265759748),(1204,136350717378584),(1206,828762947690086502),(1208,63140865323836139518937934852383817734),(1210,11053687838247442659766109386456814423665044242438),(1211,12483231802),(1216,3173083200348500451344),(1217,1441205211434917917),(1219,1072086601833347573243160272902),(1225,93998336303003415255498774),(1227,136903694753973),(1228,262470491963644302907209203716),(1229,15053106174029839482925),(1233,1072085392907527956964718223366),(1235,4612100397975309033492),(1237,125909249663140),(1239,71335072983912979508928532),(1240,9150652539580336504876),(1241,1121501872546807976),(1243,106106362101788),(1244,29319661106850701928243220),(1246,968374535467090016),(1247,90673421260580225223573545),(1248,37782916814578032423903268),(1250,1441187617906696224),(1254,4612172457768638652436),(1255,17114292368),(1256,1441205211435065375),(1257,1031424932129742981),(1258,125908175700070),(1259,1387164214124453908),(1263,15385147555809255989268),(1264,563016479713697821),(1265,17114259600),(1269,175926223028269),(1270,1441187618846335021),(1271,4612231018859660509243),(1272,1139536611954237542),(1274,1062975418288939110),(1275,3416373),(1276,125907236061286),(1277,1139536611417333862),(1278,208915598770235),(1279,3449141),(1280,16711614560),(1281,3416405),(1282,1031433178601300070),(1283,3547457),(1284,169328482099220),(1285,169328750534692),(1286,14647012050793696116740),(1289,139104060285024),(1290,7010591510958326489190),(1292,7010587006259187490918),(1293,3383607),(1294,108314177724548),(1295,120957017260121),(1296,16711590057),(1297,16711606453),(1298,3416445),(1299,3121473),(1300,17114341520),(1301,1441187618577842223),(1302,169328750534676),(1303,3514709),(1304,6789226077374068842632),(1305,139652339015769),(1306,50583440891923),(1308,4464643538976615301152),(1309,563003285574164509),(1310,1387164214124494893),(1311,1387137825644060713),(1312,106114751733918),(1313,126041880452160737409081350),(1314,1387141124380270633),(1315,208915598884893),(1317,8449581672142420123801),(1318,37783433399989785114329138),(1319,17114341559),(1320,139654956556346),(1321,761200156850913382),(1322,419263769117443048353647082575662521163826),(1323,391843407707971592),(1324,3547445),(1326,3449143),(1327,105564391546944),(1329,3449209),(1331,824251651548455014),(1332,12986944728738331893789),(1334,15385147566806989709348),(1335,206716306645017),(1336,209461327560736),(1337,2089023),(1338,125908175700131),(1339,1825605051164074658084741137432582),(1340,125909249368197),(1341,833265441161150488),(1342,14056950457307058716694),(1343,125907236061347),(1344,262472608100405034160608231430),(1346,119307280253014),(1347,833265447134494760),(1348,6789163015433339699296),(1349,6198831172425498492968),(1350,1338799979950018800216235059494916),(1351,8412440461270913384512),(1352,833258850064728128),(1353,206716307161175),(1354,833258850064728116),(1356,833258850064269364),(1357,105015038714000),(1358,7121204404911619604625),(1359,2629941),(1360,1396198901304172582),(1361,118208842719334),(1362,990910676015915104),(1363,65289927187904619238072468),(1364,1711436586065690653),(1365,1148538865755619424),(1366,208915598770205),(1367,1531271706625384468),(1368,1531290399598477332),(1369,206716306989143),(1370,136901345747097),(1371,17114341563),(1372,864793395117391917),(1373,13614183541548704366604),(1374,37783433354926297895436300),(1377,6789226075724264423568),(1378,4612172455571158704153),(1379,9408830387720278974560),(1380,435612606904196111780845518657596449406980),(1381,1396149973036736550),(1382,13909408017817864085510),(1383,11068393247788337758237),(1384,69218899275718010443341960),(1385,95668317397088),(1386,1387138925356941332),(1387,12483076154),(1388,14020660528482165817444),(1390,563017030140878868),(1391,208915598639163),(1392,208915598368797),(1393,544987237864628294),(1395,11806208973589176516640),(1396,2398315446753187594260),(1397,88521357598816),(1398,544987237864628246),(1399,136901479833696),(1412,136903694557337),(1413,3246996281282739118085),(1414,94912114086816707875545129),(1415,12987070831177165832224),(1418,206718655995932),(1419,206716306915383),(1422,1711436584656273453),(1423,16711491737),(1424,1148520721666203798),(1425,16711688375),(1428,6789217068525211033733),(1430,125909249466501),(1436,1396215947962236935),(1437,4464508418342739378208),(1439,11585104753182225391642),(1440,129757741490339),(1442,208915598639155),(1443,37782326356633139330547744),(1444,9335119980317432512564),(1445,139098757988410),(1446,12618104422856315822102),(1448,169882936098924),(1449,175926223028265),(1450,2040023),(1453,1139532212296941592),(1454,138555176222806),(1457,120411020517574),(1465,1396180759362289671),(1467,4612172442925231693872),(1468,544983936980631572),(1469,562985691509088301),(1472,7932928714643804045465),(1475,3514649),(1476,12544182331974244278297),(1480,136903627645081),(1484,124256760553619),(1487,1441187619047448601),(1491,16711688373),(1495,11437373172956055093273),(1497,4612235508165368234004),(1499,1441187619047579689),(1503,1531277205123080217),(1504,169328482099236),(1506,37726371519691933470824745679074433960165406457860),(1508,12544348973408136609812),(1512,136903694672025),(1513,17047519353),(1514,1387141124380139545),(1515,17047027833),(1518,911234489611508778457467584558),(1520,3578907068569842032648),(1523,169328482099229),(1525,68725986730009),(1526,3394597271413300019220),(1527,16711606441),(1528,139654688219190),(1529,16711688361),(1533,8412539553111730233465),(1534,208915598770273),(1538,17114292407),(1540,12618104419557713690646),(1544,4612235524110300184664),(1545,972895730301067417),(1550,69218936097140866101854232),(1551,828755251310133401),(1552,1531291499445813316),(1553,1139547053220069420),(1554,1878069770264969284),(1555,1697925785170149444),(1556,208915598639149),(1560,1148518520494489624),(1564,1387138925357015081),(1565,1026913077574344741),(1566,100066833408054),(1567,1540297599323136022),(1570,1585320401054572576),(1572,11437661434118532382758),(1573,1135028616763637789),(1575,169328347856921),(1580,64684320575458385446764693),(1584,436896996302168089),(1586,125354794885148),(1587,1121521666104262752),(1588,9150616484391481917560),(1590,1531272257321148436),(1591,1026939475585179784),(1592,1531277205727543316),(1600,1787984032748314628),(1602,139100368142364),(1603,12986944728738533408800),(1606,1441205211435089949),(1610,819754096349077556),(1615,11437512782895235981337),(1617,6085386431465328322524682710548484),(1620,124259512541362),(1623,186923151458371),(1625,208915598884941),(1626,2398355982999265476637),(1634,96725650673923516201844767),(1635,93696104699460626004828182),(1636,12986944727638819987479),(1638,563017031751745633),(1639,37783433354953237473730580),(1640,124259512262803),(1642,1252046328155013143),(1643,1585335794820915217),(1644,1531274456679522324),(1645,1116992225403764856),(1646,9150648035978226319480),(1647,1121493075581239449),(1649,1387164214124494853),(1655,169882935853115),(1656,4612235516959112183844),(1659,4612172457769041264672),(1660,136903694753961),(1664,963870387829194903),(1666,136903694753975),(1667,17114341535),(1668,983017480915911197966488092676),(1669,176480005865580),(1672,3456776133339972999802994985281808532812906500),(1674,1441205211435032607),(1675,1135009372893569078),(1677,16711590041),(1680,1603406818917769252),(1681,2398342472200383283220),(1682,27918278743),(1684,2039897),(1685,1391662868298498068),(1688,3726656682437116313605),(1691,2393542227302386202213211216969736),(1695,2039961),(1696,8032705742153564118512365650313222),(1697,3578961113415846068253),(1700,12618104422856315822150),(1701,4381530368342877992108847482986632),(1706,10256632915856673923093),(1707,887310293004501125),(1708,563017027322028061),(1711,25502392427),(1718,2150175607069896720337866078683142),(1720,828761848245592211),(1721,1441205211434917905),(1726,5940414601067699380272),(1729,14499438098204489588742),(1731,175926222757905),(1733,66526963474461),(1736,4612231007312170688537),(1738,15385147566806989996052),(1740,981896881436541108),(1741,9335169524312118607992),(1743,1391681010508955668),(1748,815248300920045721),(1751,229256563482653),(1757,1026926279700283441),(1758,4612140932570844381229),(1760,292180448849430001262786674696),(1761,4612235505965941891097),(1762,1657456061760274480),(1765,982944340424173133789904551940),(1777,37783433354948290946506777),(1779,229256563884124),(1780,1116993324915392632),(1781,1657385143259897873),(1782,4381530368342878032642343640907921),(1783,169882935984220),(1786,102262634897459),(1787,815249400431583365),(1790,436896996167925789),(1795,1531290399934177300),(1796,37782916774040687840886804),(1797,37782658542141654044090388),(1800,1878069770264682516),(1801,208915598860396),(1802,1067479020399337635),(1804,11437373172956055117849),(1808,1135043460841013357),(1809,138553767297148),(1810,125355600846948),(1811,1116976278525091861),(1812,973123632967573395019667775494),(1814,17047683113),(1815,136354743484457),(1816,10478187500625012670484),(1819,136350716960808),(1820,4612172460517820334112),(1821,17047691350),(1822,1135012122008674428),(1824,815243895423434780),(1827,25502392411),(1828,11806353092076055748637),(1829,1387137825308483604),(1831,824258248618221716),(1835,208915598516253),(1836,25502392397),(1837,208915598680141),(1838,1026920227554033692),(1840,175928370536465),(1841,1441187618846335024),(1842,136903694672041),(1844,9150332724075624693846),(1845,65289927187891973579284616),(1849,65289927187904619238072341),(1856,963875885588340800),(1860,169328482099225),(1861,119861130395734),(1864,8744788135111843749940),(1865,206716307161113),(1866,12618253054838158581830),(1870,11275280391),(1871,20669964307),(1873,9334863242146812952620),(1874,83571004678233),(1876,1139547053220069404),(1881,1116995524072767532),(1882,1441256888481456169),(1885,176475307679780),(1886,3726535070953660391469),(1892,815243894483910684),(1893,1391648022005620768),(1894,4612172455571494248473),(1897,968378385771700377),(1899,169328347742237),(1900,896315288739037236),(1901,169328347815941),(1905,208915598516269),(1923,66524010659865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x379a07dc58104cd 0x35243fa87f30d26 0xe062af851d0b52 0x341c2448513014d) (w 0x263407588c90afa 0x8f427388790926 0xe3e136827300c2 0x1c645e487890a71)) (q (w 0x1b5c32f86e710c2 0xe043978d6d0f92 0x16a428e855d1342 0x17ac3538cc68703) (w 0x1eac512880b0dce 0x1fec3f987f10d26 0x4942eb8c090fea 0x13062d4851d0d86))) (q (q (w 0x157426080c90701 0x1274138804d071e 0x185473486c30662 0x263407588c901f6) (w 0x21e42f689e509b2 0x184139826d047a 0xcc50683068193 0x365429c86e702b6)) (q (w 0x20bc3f88a03144a 0x56e28e8699105a 0x296450584071289 0x25dc36d86e710ce) (w 0x134432e868307ea 0x282a1c0c5a90dc6 0x25144bb838f99de 0xfd62d489f507ea)))) (q (q (q (w 0x13763378def1781 0x25a275ccd119b9 0x13ac4a284dd07ea 0xe0611e85a90702) (w 0x25141a7841106b5 0x3241c089e50816 0x150c07588c901f6 0x185414c898d1cd2)) (q (w 0x326139826d00c2 0x11d4239803d0195 0x129c255862d0822 0x1b34365823d095e) (w 0x28a4198840f09a2 0x184c4e4403d847a 0x9cc13688cb02fe 0x1212075c067053a))) (q (q (w 0x3ee00e80130036 0x10fc07585ed007a 0x127436683db079e 0x9cc136823d0662) (w 0x48407b8dc0807b 0x105c740898511b2 0x155c2ae8613094a 0xf44c786cd0d96)) (q (w 0xcc424e829d071a 0xf6139826d047a 0x27e443a82610d05 0x3ac25386ca81d7) (w 0x5fc45c40eb8dc6 0x3ac21f86cb0b0a 0x22e2075c49d09a2 0x1b2c2c2847118c2))))) (q (q (q (q (w 0x1434397435b887e 0x13046e0815b1b06 0x1b2c2ae84710b52 0x19741ad84a50242) (w 0x3ac40b84d90c7a 0x25f43098e81130a 0x9bc138804d071a 0xcc424e829d0536)) (q (w 0x9b411e84e70d0a 0x1372075c03d04e6 0x56e14c80970b52 0x53436d8b511415) (w 0x117c29586b710ae 0x56c1278263090a 0xf3c21f84710532 0x21d432e89f90d9a))) (q (q (w 0x8f419886cb094e 0xf4075827304da 0x118201ec0610192 0x1fc43e08c090722) (w 0x19c5e0879713fe 0x3ae12780968193 0x116c1c682931365 0x29cc1d3415b807a)) (q (w 0x93e04688cb0b52 0x20cc12785ed0ba1 0x99412883830cba 0x23425389f910ea) (w 0xf436586cd0b0a 0x8f4198852502b6 0x56e139806104da 0xe9c377839114f9)))) (q (q (q (w 0x25a127c55f0b52 0x2d2c475426f93ea 0x281c230858d084a 0x25141328cda84e3) (w 0x164c47586b700aa 0x1502132c5990b82 0x1e34176802f0056 0x143423489090f7e)) (q (w 0x1a642ef85e30246 0x1fec41b8d491812 0x19ec04b82710fde 0x21e413286f30cba) (w 0x268434282990bda 0x157c40a851d0d86 0x1854734829b09ce 0x56c11e8331093a))) (q (q (w 0xf4136827300c2 0x19bc13789448057 0xa6412780c90cba 0xcc42af86c3093a) (w 0x56c30a8e690536 0x184136823d007a 0x177c29c402f84e6 0x1fec41b8d490d32)) (q (w 0x197424582710fde 0x2794015863b0c5a 0xa6c2af851d005e 0x139c3428331093a) (w 0x39a4361803d047a 0x18430a815b04e6 0x16042fa402b84da 0x2344648ad3005f)))))) (q (q (q (q (q (w 0x3262f688790b7a 0x25dc3df8daf11d5 0x17d400f8b530b7e 0x234464858114e6) (w 0x160456984ee849f 0x994127887884cb 0x279404688c915a6 0x139c2be802b0192)) (q (w 0x184139826d047a 0x33c2015c15b007a 0x158c4c9403d8cde 0x18628e8121175e) (w 0x2332064c02b13cd 0x56e064802b1a7e 0x50c015847f1321 0x23a471d424f82b6))) (q (q (w 0x1494015815b0192 0x32414c80fd15aa 0x2e9c21f402b82b6 0xae064824f0056) (w 0x32632684a11385 0x168a015c64f0055 0x25b4451415b8b7a 0x4dc05085dd00d6)) (q (w 0x2864e38a850be6 0x2512127c2571285 0x22ca12bc43f0d92 0x1a04497808d0296) (w 0x251412b86b90d7a 0xcc0da414b887e 0x309432d86d709c6 0x28947238c110dde)))) (q (q (q (w 0x23343b789e6836b 0x2b2a12bc9911292 0xec2132c42f04ea 0x286c3068acb05fa) (w 0x15421f4271885e 0x9ce5f78a21116a 0x2b8421f83fb12ed 0x16c45a286c71a86)) (q (w 0x1efc512874b012e 0x22e419981e108d2 0x1efc430872084eb 0x10ac70889ff085a) (w 0x22d40818be7196a 0x21ac45d8e650756 0x9ca14cc5b103c2 0x15742bc88c10a3a))) (q (q (w 0x22ba139c5b10532 0x9ce45c827304ea 0x231213ac415012d 0x1b1c3248969183a) (w 0xa6635d88c10d72 0x1a82130c261012d 0x26aa14dc5bd0b06 0xa6c379429d84b6)) (q (w 0x241418b8a9a86b7 0xa6c37c86f50bea 0x233218bc8cd08e2 0xe0e14d83819556) (w 0x17e437d85091b89 0x1c744f581c90846 0x1dac4298a07065e 0xe9e03386c9109e))))) (q (q (q (q (w 0x361c4c3814705c5 0x100c46288ad116e 0xe9c04b867b0832 0x1b244298a0714b2) (w 0x1bcc32e83830aba 0x19c43588bb0536 0x22e446683171192 0xc5c16d88c885c7)) (q (w 0xa6e14d82e3119a 0x19216dca4f1199 0xa6c459403f807e 0xe02171c4150537) (w 0xa6c20586f10ae6 0x232425f88c106b6 0x102c45c832f062e 0x108c17180970536))) (q (q (w 0x1c72171c8cd0df2 0x22b40f082991d4a 0xb8c20a8097082e 0x254c192870c86b7) (w 0xe0673089d1064b 0x2b241c1c419012d 0x4145038a59074f 0x2de442988ad01e2)) (q (w 0x22ec752843b1b16 0xd44171829910d6 0xb8a14cc35b1166 0xd6e1ad88b31b16) (w 0x22dc1ad84051159 0xa664668c310532 0xd6e14c8bef1191 0x72404b87311389)))) (q (q (q (w 0x2d6c37181930832 0x23344568c05116e 0x34a42e543ab915e 0x260c08185ab0f7e) (w 0x23241ad88af0756 0x23241bb82e30532 0xa6616d88b90532 0x282411d82f11a21)) (q (w 0x30a11dc34f06f2 0x30e05284470986 0x35e0b780d702e1 0xd3c11d822f06f1) (w 0x33543a28896845f 0x11b4459423b8a3e 0xbc614c88b485b7 0x1eca16bc2d7012d))) (q (q (w 0xd6e1eb80a503ea 0x514044c089012d 0x266c11143778ad6 0x3a452c8a2501f2) (w 0x2de442988490466 0x15c407f83a10156 0x17d2055c34f00ce 0x2c2c2f340e98aee)) (q (w 0x295c0eb81cb085e 0x3dc1ab812b0d0e 0x1b6c19c40f98a3a 0x4ae36d8d5881ff) (w 0x2cea0e5c44d1429 0xb8420e41d783c2 0xce620380968447 0x25a1d0c413012d))))))) (q (q (q (q (q (q (w 0x103404b43ab8802 0xd061a080968763 0x25a129c253012d 0x98c04b433f867e) (w 0x936126809684c7 0x25a1fac3fb012d 0xb8421043fb8cf6 0x100e170841e8803)) (q (w 0xd2216ec2e105b9 0xcf404b434985c2 0xbbe1778096867b 0x1a0a179c2f3012d) (w 0xb84045440785c2 0xb5616a80968117 0x892042c085012d 0xb846dd422585c2))) (q (q (w 0xd161708344881b 0x25a207ce15012d 0x27ec04b4087810e 0x87610e80968827) (w 0xc3a1aac2e106a9 0xb84134430f85c2 0x9ae170826a84d3 0x25a20ac9f1012d)) (q (w 0x18ac04b42d985b2 0x107644e80968833 0x3a1c9c393012d 0x1f9c04b400f85c2) (w 0xf861f08096883f 0x91a210c2e115b1 0xb8421a424785c2 0x117e7488096886b)))) (q (q (q (w 0xaaa236c771012d 0x93c04b42ab85c2 0x30e17080c2812f 0x18a2127c2691ae1) (w 0x944c44269881e 0x231432588ae804b 0x11e023883285c3 0x263a00dc01b0026)) (q (w 0x129413a83a10002 0x94c48340018a4a 0x9cc456440f84c2 0xe8468d82739196) (w 0x4292808d04ea 0x23445a40018672 0x14ea23ac94d08e7 0x6a242c52101de))) (q (q (w 0x3184462401b803a 0xc5c46544ab9386 0x232a18bc6cb0aea 0x55c50544c1811a) (w 0x219c0788a0714b2 0x130e2d48371042e 0x1184231810505ed 0xd442128bc1134e)) (q (w 0x281c42d860d0db6 0x1c644a8886714b2 0xbde2d4837110c2 0x19c36d85a91499) (w 0xbfc4df44d986a2 0x264ac800889d7 0x13be19389c502aa 0x266a092c1250529))))) (q (q (q (q (w 0x16f416742958e22 0x8644ae85f0859f 0x23458f88ac89e3 0xf7a281cbf311b2) (w 0x23bc281837310fa 0x141604688d887bf 0x22b41ef8433079e 0x54c55743df91de)) (q (w 0x20c5aa848b11c6 0x2364365855d11aa 0xcd2041c0fd011a 0x129c47189f911d2) (w 0x10fc07e808316aa 0x149404688d9079e 0xf7c46a88ad0d96 0x20e28188cf18ca))) (q (q (w 0x20c1e185051159 0x23aa041c6cd1a7e 0x233a19ac0830c86 0x29642628a4502ba) (w 0x20c4758b1510a6 0x19bc31943df86a2 0x140e56686c88867 0xdc76982b51701)) (q (w 0xad61af83bb0262 0x211c3f8828113c5 0x15843f188491406 0x141e1dd880e8a0b) (w 0xb3a286c5d5190d 0x26c42342cf8dc6 0x26e04188eb162a 0xab2289c6dd1099)))) (q (q (q (w 0xfa219fc459067e 0x9c417e817d0dbe 0x10941cb82790126 0x183450d835100ce) (w 0xf1419f83b28127 0x1dec04988d5050a 0x8dc08d800b0ea6 0x282c74f88cf0456)) (q (w 0x214c52c869d19c6 0x22b44778b15108e 0x21bc46c8ab9011a 0xcd404188eb11b6) (w 0x5f646b835106e6 0x5f41a387eb1629 0x5f646b808311d6 0x26c08a8a9d1451))) (q (q (w 0xdec47788cf01ca 0x235452c8c39098a 0xd1c58a83df10a6 0xd44033808311d6) (w 0x6ec505409b91ae 0xfec58a885314b2 0x5f4473809b1572 0xcd404188eb06e6)) (q (w 0x108c31c409b91ae 0x274c08487f902b2 0x214c5038c85002e 0x5e04188eb162a) (w 0xcd400b864d11cd 0x234456808311d6 0x5e04d88d3190a 0x4bc3fc8249048d)))))) (q (q (q (q (q (w 0x233c2ca82851bee 0xeec453809f002e 0x1b8c355833506be 0x3214477808d115a) (w 0x235200bc09b11a6 0x214c503801713da 0x235c04188eb162a 0x234c64286e30d56)) (q (w 0xfe446c40178136 0x1924475409b802e 0x1a1422741598106 0x11a43868deb0152) (w 0x27ac1978769085a 0x8cc31d8a0d0cba 0x3a7c76d88ef0456 0x564473841306f2))) (q (q (w 0x26c1ff88d3069e 0xcd446d886f119e 0x214c52c8a07002e 0x23ac58a884f0ed6) (w 0x2adc46c409b8106 0x30e41ff88d282b3 0x2c544298a59002e 0xef404d808311d6)) (q (w 0x3014477409b802e 0x5e04d88d5002e 0x5c204dc2d70631 0xc7a0bec10f00d2) (w 0xd4456f803109e2 0x235c26b86db145a 0x236c566884700ce 0x214c52c8e9f10de)))) (q (q (q (w 0x21245128e591c8e 0x23b404188eb162a 0x1b940da4031802e 0x230c30484691bd6) (w 0x10b411d85611246 0x85456582cb0e66 0x91408284f10a02 0xd3c5048bc10ed2)) (q (w 0x233c01880c111aa 0x2b340a18067066a 0x1dac50388471436 0x20a43b98741109e) (w 0x1f7432488e7099a 0x28947238d5f1cb2 0x296474f886f1092 0x23ac46d8b1510a6))) (q (q (w 0x193c00b88ed0106 0x1f72018c08311d6 0x391c72c8d5f0ba6 0x2adc46b40c19d3e) (w 0x20c32788ea8377 0x20342be809a8477 0x81c0c288d7067a 0x15ac1bb8adf028a)) (q (w 0xcd446d886f0b52 0x2124512801711da 0xd3c04188eb162a 0x8ec467815d11aa) (w 0x22204dc03111b2 0x233c04d820b159a 0xc446c8b150476 0x20c47588db10de))))) (q (q (q (q (w 0x562018c01711da 0x296451688d7011a 0x22b407e8b1510a6 0x23bc04188eb0062) (w 0x2a8c2ee884a8063 0x6640dd409b80ea 0x56600b88ed144a 0x7ac04785011bd5)) (q (w 0x13340d587651052 0x118423486330382 0x384c7238e591abe 0x23620ddc66f065e) (w 0x236c47781bb02b2 0x281c00b88ed066a 0x1dac4248a2510a6 0x20c4758b15109e))) (q (q (w 0x2343b088d882b3 0x23b40cc88d702b2 0x2c544248a25002e 0x26da0acc08311d6) (w 0x1c42103c1590062 0x2a45a988fd0852 0xeec1af88a7119e 0x235444b88e7051a)) (q (w 0x391c6af874f0cba 0x1b6c4fe86951966 0x23b419a88db10de 0x281c01888d3002e) (w 0x2c544248a2510a6 0x22b40ac808311d6 0x5e10388d9011a 0x5c46b83f511a5)))) (q (q (q (w 0x5e477803102b2 0x101a018c33d012d 0xd8c53a408389ea 0x5665d389e6812f) (w 0x1e0ac80071321 0x279c0038d1b1199 0x1c04a8bd6800f 0x2560fb8016800f)) (q (w 0x5661958239159d 0x26420fbc1e109d9 0x1b02103ce2d0b2e 0x12b211dc9630c9e) (w 0x302122c28705aa 0x1b6c01e40c1944a 0x8ec23f424786a2 0x2fc44874207840e))) (q (q (w 0x2d441bd423b840e 0x292a138c6ad0d4a 0x150c2c0807515a2 0x1584281428d8d6a) (w 0xefc321803e85ab 0x19244ee890f12c6 0xb5e11d89e7040e 0x192418ccbef017d)) (q (w 0x2774103890f12c6 0xcd632189e6863f 0x81c487828d063d 0x2fbc19a428d92c6) (w 0xcd6103890f12c6 0x264401fc3bf007d 0xa344668335011a 0x81c4878963063e)))))))) (q (q (q (q (q (q (q (w 0x3a7c5648a50851b 0x362c00b83831db6 0x1b244298a0714b2 0x2c7c4c889e70aca) (w 0x26a4454815d0262 0x258c003894900ce 0xc7e1468207121e 0xa3420882570705)) (q (w 0x81c4878bef063e 0x264212bc00712c6 0x2f544bd83f90166 0x1c6c12b801701ea) (w 0x1b244298a0714b2 0x22a45f789e70ae2 0x1c4a480671352 0xa34103890f12c6))) (q (q (w 0x5a059c31f119a 0x140c4bd82578756 0x8ec4f387a31b16 0x23446681310abe) (w 0x2cc4f482d71322 0x258c103890f051a 0x252403389a91152 0x6d442440b3800e)) (q (w 0xe342d4856b0d5e 0x252405980671352 0x1c320dac649000e 0x2f9c4a442079a2a) (w 0x27a211dc0b3000e 0x25d2146c1b50822 0x3a7c16bcd150ed2 0xe0c146899106f2)))) (q (q (q (w 0x26a4454823b002e 0x281c0da89e9069e 0x15ac364885314b2 0x1c4a480670166) (w 0xd3c16b8378836b 0x1b244298a59140e 0x6d4382423b80ce 0xb5e2bd809a851b)) (q (w 0x35a146c28d0de5 0x264410583d700ea 0x68c2088112863f 0x1c4c8831f07ae) (w 0x101400b431f80ea 0x25ec5bc8103066b 0x26c4e589270ac2 0x1c4a4834f063e))) (q (q (w 0xa341fd86430166 0x29e40da8581036a 0xa365e98643047a 0x190c141868f0045) (w 0x2b4c00b89910e46 0x26a445481ff0416 0xa344f481b50166 0x140c12b40238c2a)) (q (w 0x26a4454856113c2 0xc7e003894900ce 0x26c19fc4970c15 0x14dc4bd831f1396) (w 0x2cc4d488a90c86 0xa344f480071292 0x108c0cb8a32851b 0x39408a8b7910ba))))) (q (q (q (q (w 0x26441eb81a30aa2 0x6d4059834f051a 0x8e01180071292 0x8a0cbc1b50b01) (w 0x2f5c5e9819700ea 0x16e2b8805a8047 0x1c4a4834f1e0d 0x8e01188cd0166)) (q (w 0x279a0cbc5731131 0x2344c8802317e6 0x286c52c822e8347 0x5a0dac85b10ce) (w 0x10b42d7422f8762 0x21843b48e570e42 0x3184466428d8f82 0x1c4a484710b0a))) (q (q (w 0x1b2c01189e70166 0x27740d084a11396 0x279c48786450c96 0x2c7c46640078046) (w 0x1c01189e70346 0x8e2388cf8800f 0x1e2a059c1ff002d 0x73419641a1899a)) (q (w 0x28940aa8463173e 0x68e4298849140e 0x71a0ffc5590715 0x144a0e3c0a7050e) (w 0x4a439b849106ba 0x136c05d87cf141a 0xbec24c8d410202 0x118c70384850bde)))) (q (q (q (w 0x1fc45038a031022 0x21244288a390696 0x7842d5884710a6 0x147435d855d1566) (w 0xe3443988fb0b02 0x2ec2bd89028177 0x141c03888a68177 0x1eea094c35f051e)) (q (w 0x229c5c080110512 0x241c1f1864106aa 0xe8409481ff1c82 0x5c20b810d02ca) (w 0xdcc2ae80070176 0x16ac00b401186be 0x2ee072810d1c0e 0x23e40468d1b115d))) (q (q (w 0x22bc54386cc8253 0x242c20588f9011a 0xa1e2c2899682cb 0x22bc08c83231205) (w 0xf3c2048017050e 0x16a437788610e32 0x59448680010cde 0x4a648581291216)) (q (w 0x242c0468697115d 0x46441e88ae850f 0x1b6c37688610e32 0x5c4bb89030b6e) (w 0xf3c20483f311be 0x19bc094828711f2 0x242c0008165121a 0x11e418484e68253)))))) (q (q (q (q (q (w 0xa0430d880d0afa 0x241c245823d0b02 0x147432485390c86 0x99a0b2c6bb0ac2) (w 0x1c640b289030aee 0x30a442d88610fe2 0x243400b85b70186 0x5e40ba82948187)) (q (w 0xfa41f586ed057a 0x59636d87b110c2 0x102419c80c30251 0x23e454580070816) (w 0x59a061ca7b115e 0x2aca0b5c16b095e 0x5d61b8886114c6 0x22bc3a68b1711e9))) (q (q (w 0x15ac1b8886114c6 0x23e40ba80071206 0xfcc47b81290186 0x30e47c840b121a) (w 0x196c34f88490875 0x15bc36d85b71b86 0x240c00382f901ee 0x5d42a1849a82eb)) (q (w 0x5c47b80c30286 0xce420483f3121a 0x4a436388f90816 0x28942db8c288187) (w 0x1aec2b086c91092 0x5d40cc8e4082eb 0x1aec3648849144a 0x14120bac1290ac2)))) (q (q (q (w 0x249c0e488f50776 0x22bc003868f0e3a 0x4a42b086bb011a 0x24341ff88f70186) (w 0x281c438417582ea 0x5d4559819990a6 0x2432133c1290186 0x5c720841706e2)) (q (w 0x2acc4248a2504ce 0x27ba0bac12902ea 0xfd448688f70b6e 0x15840ba82751d92) (w 0x39ca0bac1290d76 0x14ec1af83bb0022 0x1b2458b869f11ea 0x298c38c808d115e))) (q (q (w 0xad432a88f484cf 0x218450d82670ad6 0xfd447b8ae110b6 0x234457887311f6) (w 0x30c09481751206 0x15ac00f42818b6e 0x7e04688af0aba 0x7c13388611851)) (q (w 0x24342db82810806 0x30c003812908b6 0x7e0c881751206 0x3b4c2118c8d0569) (w 0x27b447a42679206 0x99e4298a0704ce 0xa24087810900a5 0xeec0088b81154e))))) (q (q (q (q (w 0x2c5c35c88f506be 0x23445782670d92 0x160c48040539206 0x14c2b58ac70b7a) (w 0x7c13a83ff11ee 0x234457845b0252 0x30c00381751206 0xeec0088aa6803f)) (q (w 0x24345bd88f506be 0x3b247208417021a 0x5d4481801f002e 0x4a4061808d115e) (w 0x169432989708023 0x281c512842d08d2 0x7e42988490346 0xf3c029c4b511f1))) (q (q (w 0x3252061c6cd07aa 0x297c4c6417580ce 0x24bc0d689468347 0x99e7658a3e835b) (w 0x1a140c9cf000d 0x1be400342878dee 0xad62b58144852b 0x25f444382d51309)) (q (w 0x251217cc6811266 0x13ac23042fb887e 0x219c3df8793000a 0xcbc2d486ef14da) (w 0x2aea002c2390cde 0x6ac21c8deb015a 0x11a43538d0a8613 0x27dc521426784ce)))) (q (q (q (w 0x190c29288c8863f 0x7ac0478deb0a02 0x13342d487651052 0x39647238aad0382) (w 0x20bc3378d5f0dde 0x1efc23084690356 0xcbc43588bb063e 0x389c5f788b48647)) (q (w 0x14045168b7b0c86 0xbac119865705a6 0x23c6f580ad05da 0x1efc234882f0cde) (w 0x1e1c3c9832f063e 0x21ac74f8d09104a 0x219c52c8edb1176 0x1394287408f8646))) (q (q (w 0xbfc138853f05d6 0x7ac38685b70206 0x6ac417866f011e 0xc7c3df846108d2) (w 0x218438c8793065e 0x3a7c68487e50ec6 0x296476d88bb10d6 0x1a62047c32310ce)) (q (w 0xbfc181802d0a16 0xea473081eb8e1a 0x3a7c6848729011e 0x219c52c87931db6) (w 0x118423481ab0646 0x21ac18f87bf105e 0x232c337832f1176 0x1a14184408f915e))))))) (q (q (q (q (q (q (w 0x3b5c4df86f705fe 0x118452c87930846 0xc7c19187bf10ce 0x23c11c800504ce) (w 0x21ac003832f0cde 0x3a2a047c8cb1176 0x2612133c5bd0b06 0xaf41f64271899e)) (q (w 0x2112169c3e907d6 0x8a2175c48d091e 0x3944eb430984fe 0xb440bc81a08647) (w 0x95a0bcc3e907d6 0x2de45089a1016e 0xa3441c89ff01d9 0x2dc43383ab002e))) (q (q (w 0x38841a788a11342 0x2de4c686e30c2a 0x27f40d3898710cd 0xbb2076c34f084a) (w 0x13843c888c3015a 0x10ac49d86d90dae 0xf44e0879d085a 0x2f0475e832f1b7a)) (q (w 0x3b44bb80b70482 0x18544c68e21011a 0xd3c37188a11342 0x2de260898e807b) (w 0x139a0d0c4970881 0x29cc00342d18516 0xd562be8006865b 0x38421aec12f0fc1)))) (q (q (q (w 0x29da1bbc1030b6e 0x1f617682e900fa 0x15a1d8cde90d15 0x61a1d9c8c90ada) (w 0x12b4413418786e6 0x2f121dfccdb18d2 0x147403d82c50582 0xbb417486c306ae)) (q (w 0x1774115895f138e 0x209c1c580cd0e7a 0xce445089a10e5a 0x8f45968cdb079a) (w 0xf564ec83f312ee 0x2d043168493080d 0x219c3c983d504a2 0x1b6c2db86ed10b6))) (q (q (w 0xce44bb832b0cde 0x8f4371800707e6 0xb921eac64b13b2 0x1bbc43080970e32) (w 0x197424580e50b6e 0x9445a0862d0716 0x5ac2db8d7c85cb 0x1d0c35b822101ba)) (q (w 0xe2c130866f0806 0xa4c172872d104e 0x336c0c886e3000e 0x192c4ec823d165a) (w 0x5ae1ea898d0666 0x16040e48b9902d1 0x19bc02c83a919ee 0xccc11582610542))))) (q (q (q (q (w 0x8b417642e58b6e 0x6541fa8793141a 0x25dc43389550202 0x2ddc3778cf70a7e) (w 0x18ec316865d0916 0xf9c3bf871905ca 0x8f42db851d051a 0x1b0c066802b0666)) (q (w 0x1cb4413861f138e 0x336c45089a10526 0x192c4ec823d165a 0xeec4af83d5131a) (w 0x40454640cd82d6 0x146c29f876901de 0x219c04b8719140e 0x16dc3778cf7051a))) (q (q (w 0x2d04316865d0916 0x257c066821304a2 0x2634199816b0776 0x192c4ec823d07aa) (w 0xea2066c8a11342 0x1f3c380831d0cce 0x175c26d84910f96 0x29a42f7859f0202)) (q (w 0x1c6440885390a76 0x7843a5886110ca 0x1d7a077c5a90a3a 0x1d7a080c6c306ae) (w 0x5ae03386db06a2 0x16140cac64b0031 0x100c03882c6845b 0xa3c39e812f114e)))) (q (q (q (w 0x1c727825118d2 0xd7c371822d13b2 0x161400c82930776 0x27641308e4e845b) (w 0x394116828f832a 0x14740808bc912be 0x1c642ae85850b02 0x5c2080c9770db6)) (q (w 0x8262c080710412 0x9ba116c44d000d 0x43c14483bf05de 0x2764147872d0212) (w 0x122c1b442c7832a 0x2b745d9853f0aba 0x3464e380d10a3a 0x1c640688ca904d1))) (q (q (w 0x16dc0728a4710c2 0x25dc36d810d002e 0xdcc61189e51d66 0x71c12682450c22) (w 0xce44c68037000e 0x64149819513b2 0xd7c1dd828f0e5a 0xfd44bb4019858e)) (q (w 0xc4422b40d1884a 0x71e0688b52832b 0xfa448582b90611 0x219c3068a07038e) (w 0x26340688a4710b6 0x25dc1ab86db0672 0x27941d0801707ea 0xd8c13a824d0ab6)))))) (q (q (q (q (q (w 0x1602068c01912be 0x107c23281bd03c2 0x242c034846d0636 0x2b844338a0716a6) (w 0x257c21280d10e5a 0x5c41389770032 0x3441d08d7107ea 0x71e1fa868c81a3)) (q (w 0x9844858e210666 0x644af80d104a6 0x34619c898d0dc6 0x91629f851b012d) (w 0x242c1298a7f0e59 0x257c3c0863f13b2 0x26341fa89770032 0x9d44f280d10672))) (q (q (w 0x1a41798044849b 0xe2c3598cdb0c5e 0x18fc4ec890b04a6 0x25dc00c895f0f02) (w 0x34419c898d07ea 0x116126827513ca 0x1141b1803b19b5 0x3443c0890b04a6)) (q (w 0x644af8339131a 0x9d44f283f512ee 0x209c07282448077 0xc5401d8b2903fe) (w 0x276402285b70916 0x1e0448582530c7e 0x1c641d0801701a2 0x257c19c898d10c2)))) (q (q (q (w 0x27941fa89770032 0x5c4bb8ae104ea 0x9d44f283a107ea 0xfd43c089768077) (w 0x257c1e6898d150e 0x116137803b0032 0x19741fd81c713c9 0x644af8333008a)) (q (w 0xec1e6898d150e 0x27643258a868033 0x257a00cc03b0032 0x355a01dc98d16ee) (w 0x6f4063809b14a6 0x1d41e88a850c16 0x271c55184a10e5a 0xb0415e87de808b))) (q (q (w 0x1ab40ce83e900f2 0x160c0ad40698d4a 0x31e55b80068137 0x256a068c0f51c95) (w 0x250400389c30e9a 0x56e03386bb0d7a 0x39452a835b1481 0x15ec1eb837b0c86)) (q (w 0x11dc15b41c780ea 0x71c4a0825902fa 0x5f603a857b07ae 0x71e33780670c65) (w 0x25040e38b1f13b1 0x256c5f78906838f 0x362c5f3898313b2 0x72c36d897283ff))))) (q (q (q (q (w 0x256c098835f15ba 0xf444ec8643162e 0x72e0038025156a 0x193c122cd1b13b1) (w 0x25040e5824d920e 0x367c3df884903fe 0x262401285b10cb6 0x250468d80248397)) (q (w 0x83c3f041ff9c5e 0x28c4533828504b2 0x27643218b1712b6 0x241c03a8ab507a2) (w 0x2504012884903fe 0x2440198c8083ff 0x28946128d5f1cb6 0x167442040918b52))) (q (q (w 0x118437589fd0b92 0x1b6c3de885b08c6 0x94e0f18994841f 0xb2134c6f5000d) (w 0x8fc4618727058a 0x11a40ea8d7311fa 0xa3e1fe8016805b 0x11a40aa80b90d31)) (q (w 0x19bc3e08831051a 0xb1e60280068573 0x242172cdcb0639 0x18cc5018caf0cd2) (w 0x16a436488490cb6 0xb340a542ef8ad6 0xb362b582ef00ce 0xbbe1668405128d)))) (q (q (q (w 0x5c2b581990295 0xb344a382ef077a 0x24fc330802c8333 0x1c442c6859b0b4e) (w 0x39841978461084e 0x193c479402d93a2 0x27b4497825d05df 0x214c503808d1166)) (q (w 0x664498856b0296 0x75421484668297 0xd2c2a685388333 0x251c75182ee84bb) (w 0xe5a0a5c14b059a 0x21c41a42f3884a 0x276c17989611006 0x283408d8213042a))) (q (q (w 0x55c1c08ac9121a 0x23446588a5134a 0x211c50d8d8b002e 0x281c4e88a0b06a2) (w 0x212450180351d3e 0x296451680e50ad6 0x1c033843b10a6 0x5c1198382810f)) (q (w 0x296450581579b16 0x84e033843b10a6 0xe04506864f11f5 0x35540f143119d3a) (w 0x231c1c08741141a 0x84c18881310a86 0x1fc4046838d0532 0x281c4e88a2d108e))))))))) (q (q (q (q (q (q (q (q (w 0x212450180351d3e 0x19c21d885314b2 0x17841ac41e38ad6 0xe9c2b58caf129e) (w 0xd404381e31672 0x5c2b583511d3e 0x281c4238a1b1b16 0x2124501885314b2)) (q (w 0x5a043c0670876 0x84e6c581e38706 0x214c52c815706f1 0x55e033843b06a6) (w 0x19c1a78b390475 0x97433884908623 0xc0c40287d10d32 0x21fc39b87090e1e))) (q (q (w 0x178c2f08caf0622 0xcbc74f8e610372 0x19244f5871d1db6 0x281c4238a1b0ad6) (w 0x2124501885314b2 0x19c21d884f0ed6 0xb3404381570426 0x84c0a541578296)) (q (w 0x1940f689728373 0x23da032c3c5050a 0x190c03281ed880a 0x19244f584230c9e) (w 0x281c6c580170372 0x21c033843b10a6 0x1c0ab8299059a 0x28aa032c08d0296)))) (q (q (q (w 0x55e5e0897505ca 0x25e4003881b0755 0x5c166808700ca 0x10ec4298a071b16) (w 0x2bb2032c14b00ce 0xf140988b21022a 0x25844bc864f121a 0x3b6c74f823b1592)) (q (w 0x214c52c8a070ad6 0x23446580670876 0x4c2043c9a5114a 0xbcc4b08127187e) (w 0xd43a08a0d042a 0x282c1c089d11d3e 0x15ac1d5897906a2 0x1fc450d8d8b002e))) (q (q (w 0x214c52c8a07108e 0x19c21d88491406 0x2694452808d1196 0x52c0328007010e) (w 0xeac4bc41b9859a 0x21c0dc890d1346 0x214c6c58017000e 0x1940a580670876)) (q (w 0x21e16689a5114a 0x328a0abcd1502ad 0x11840f4823f05fe 0x1c0c394831d1472) (w 0x19c1bc835310aa 0x30fc09881ec8373 0x8e4381873f024e 0x15ac56481b90466))))) (q (q (q (q (w 0x211c3f88d8b002e 0xa641c68793140e 0x296474f8edb011a 0x49e033843b10a6) (w 0x23ec522840512cd 0x49c23e8ae30262 0x29646c580170ad6 0xa64033843b10a6)) (q (w 0x3144394127811a 0x12402684a30262 0x75438e404980ce 0x15ac0248127018b) (w 0x214c3c188470fe2 0x23414c80670876 0x362c00b80650706 0x6e2024c0870296))) (q (q (w 0x2f044a7887f018a 0x362c2b58edb1d3e 0x214c3c98a59140e 0x362c0f180670876) (w 0x196024814b010e 0x3160a58213010d 0x19c1a88b391591 0x134165887e824f)) (q (w 0x10144a5404b8096 0x5c2b5812702ae 0x3a7c76d8a071b16 0x286c025885314b2) (w 0x136033843b108e 0x1da44f689590dc1 0x253c1ba83290e3a 0x13426384c91236)))) (q (q (q (w 0x12403280c50096 0x286c5038a03010e 0x10ec42388531092 0x15ac166814b00ce) (w 0x30e458f88fa8093 0x13604688bb13ee 0x268402687bf1035 0x372c1bc404d800e)) (q (w 0x23fa032cedb1d3e 0x21e17482e70ce2 0x23a062c32d13d5 0x25dc69f808d080a) (w 0x1efc4fb8be7002e 0x49e02482fb018a 0x1fb4622850d1271 0x2d542ae84df02c6))) (q (q (w 0x24fc13b823f0d96 0x2b2c09381b10126 0x1c0c3878777065a 0xde403282330ea6) (w 0x2f9c76d8c391d3e 0x18343f889f71022 0x3143de87bf0f8a 0x12417d804d069e)) (q (w 0x29040fa8e6a809b 0x1d45428a911286 0x76c0ce40938a86 0x293c00340c581ee) (w 0xb8c02488c8824f 0x1a14143414b811a 0x58e0f9801682af 0x39220cec7bf1305)))))) (q (q (q (q (q (w 0x25dc00b8be7153e 0x81a0dcc3bd0706 0x19473081ed8ed2 0x1e9450d89f70f7a) (w 0x22d41a781b9009a 0x21ac45d829b0532 0x23436383731a7e 0x357c49188dc80cb)) (q (w 0x6e668a8e471cb6 0x157417b83ab116d 0x232c04782730d96 0x21ac45d845b00ca) (w 0x27dc06041f3811a 0x2fbc25a87b70183 0x22ec43581f308ea 0x194465845b000e))) (q (q (w 0x6d2032c525011a 0x2dcc02641b580ce 0x1361a7806706e6 0xa32032cd3f00c9) (w 0x2f9c4ff871508f6 0x7420f9c5b70206 0x45a0e8c2f316f6 0x27f41cc858b0cda)) (q (w 0x109436d838f167e 0x183450d834f00ce 0x2f044ff88610f2e 0x2b40048438840f) (w 0x27ac176893b085a 0x1e441a7808d065e 0x1f043b488610f3a 0x2cfa004cbc113fe)))) (q (q (q (w 0x18340e8839901a6 0x10941a780671436 0x29741cc40ad8db6 0x118c66281a90f62) (w 0x1b6c05687bd041e 0xd3c0468067084a 0x27ac18f87be815b 0x5046808b9881a7)) (q (w 0x6a61ed883c8283 0x36620e8c3dd1079 0x83e37983bd0b06 0x286200cc0010031) (w 0x8f4596421386be 0x32632380c8842b 0x49211dc10313bd 0x157c28641258d86))) (q (q (w 0x9761ab82f2847f 0x17f2062c5ab0189 0x158c0a9427386a2 0x9de2b18de282a7) (w 0x1820bfc06702fd 0x120417a40618d86 0xa6e2bc8690851b 0xf82155c2ab0679)) (q (w 0x120427842cd8002 0xb9e4e8895285cb 0x6c2050c3c10141 0x158c07c41b18992) (w 0xbb6221800681f3 0x1a179c43d000d 0x114c00342f588aa 0xc0e222800685ef))))) (q (q (q (q (w 0x5a003c447000d 0x41c00b410d821a 0xc462048016820f 0x5a18ec411002d) (w 0xfdc00b4329882e 0x7f60fe801686a7 0x5a0fdc1fb002d 0x42c00b42018402)) (q (w 0x21604280168217 0x5a0f8c1f1002d 0x16fc00b41ef83de 0xd6e2e1801686b3) (w 0x22a00bc3a1002d 0x644089408b8322 0x4460c881108227 0x17321b4c1910801))) (q (q (w 0x64455c43758322 0x9a447282948323 0x253405789848703 0x14942528a2316aa) (w 0x1474027854a8707 0x26145868c9f0242 0x288c5aa894d1d02 0x286c040856d0702)) (q (w 0x335c42d87f10c1a 0x2ff425288651022 0x32144c785250cde 0x288447c80010706) (w 0x29c20f82b08103 0xe0e1968bae8563 0x12f21d0c5170195 0x26121d3c511092a)))) (q (q (q (w 0x2d5445c894d18c2 0x2044998b1f17de 0xf1c45e43ab8a4a 0x107c1418148877f) (w 0x5261158241043a 0x42e035810b02e1 0x8763428423050d 0x14921d5c3ab07a5)) (q (w 0x24cc0c3898f17d6 0x22e41d589890102 0x14741d240819a7e 0xe960408448830f) (w 0x271c4bb84bb05f5 0xf162ad87e88757 0x29a1e9c01b102d 0x23e2181c0070606))) (q (q (w 0x10dc4b043d5874a 0xf7e1a8834f12f2 0x227a051c0a30309 0xa21f0c28306aa) (w 0xa144b08649015e 0x2be321864f121a 0x20d21f3c5291129 0x4844e483e714f2)) (q (w 0x9b411e82cb022a 0x29bc4238a1b04fe 0xf9e465828512c2 0x2bc1f38311128d) (w 0x193c486864913b6 0x2be05b88cb0c86 0xf9e18a82151069 0x614165811500a1))))))) (q (q (q (q (q (q (w 0x263c50d8a5907ae 0x1abc024884710a6 0x1d42b583e7128e 0x9fc1428961015e) (w 0x276c321826d0506 0x146327890d0c92 0x290444481071105 0x6140678735183e)) (q (w 0x21244c78a0307ae 0x251c357804907c2 0x159403a81390bb6 0x2be11e87fd1392) (w 0x484445849d1811 0x211c01f87f112c2 0x15940468ab3131e 0x12a419841078d76))) (q (q (w 0x18b405b83cb0566 0x41c46542b384b6 0x1443fe89c9015e 0x19244ed8643047a) (w 0xaca028c64f121a 0x1dd414b40af847a 0x2b541cd87cb0602 0x2c2c52c87ab0922)) (q (w 0x184604817f0ff6 0x18607e851d0242 0x54c6368ab100fe 0x1aec11e851d01fa) (w 0xfc1ef89610ad2 0x2bc4a3808d131e 0x2724327890d1196 0x19244ed823d0ffa)))) (q (q (q (w 0x286c154403f8c86 0x1a3c5bc884701ca 0x1fe1a786bd0ac2 0x222a057c33f05ad) (w 0x2cc03f81690bf6 0x211c07281030fe2 0x251c1a7868f16f2 0x258435e80510b02)) (q (w 0x27242b080750272 0x193c4868643015e 0xf9a083c64913b6 0x190c08385db04fe) (w 0x193c486864913b6 0x2dc2038338820f 0x8f412d829d0c76 0x2434083864913b6))) (q (q (w 0x18720bfc6430c9e 0x1c7c28e8b8918da 0x54401380b100c6 0x27dc1a78d3715aa) (w 0x1ea45c387a51406 0x232a058c1210596 0x5fc4a3810701fa 0x1af42b480b082a3)) (q (w 0x14a453c84868163 0x15cc2508553052f 0x251c0a880b11392 0x9fc142896102fe) (w 0x41c465803f04da 0x276c11e890d00a2 0xfe32486430c9e 0x14624e8e9502d1))))) (q (q (q (q (w 0x18ea058c355050d 0x2dec4ad4107880e 0x1af4375896082a3 0x289453186c90d36) (w 0x13fa0bfc7bf0f82 0x39e217843101ce 0x57e0af81fb1585 0x1712154c5771109)) (q (w 0x145c1b6808b09f2 0x2904157827b014e 0x82c1e88551026a 0x43401241358aee) (w 0xabe13a89da84f7 0x158400b85b71821 0x276476989c30d76 0xfd44b986db0002))) (q (q (w 0xace22d8025055e 0x241a165c41f17f5 0x219c50382cb16a6 0x108c01285b715be) (w 0xacc72e845b05ea 0xfd44b9800113b2 0xc6c6d442b3855e 0x193c2308907081e)) (q (w 0xacc4ad84250306 0x267444d83f512e6 0x94157800113b2 0xccc46e418388b6) (w 0x18cc61386d709c6 0x1af42b585a9199a 0x28947238853140e 0xd7c0a842af9092)))) (q (q (q (w 0x276c0c1836112e6 0xa2c24441518652 0xa2e1dd813f0a0e 0x25ca112c2250759) (w 0xace0c18b7b051e 0x141a165c32913b5 0x4fc22582a302be 0x37dc12487e1025e)) (q (w 0x1f8209fc3d10716 0x256a0afc2590492 0x93416582b3027e 0x9422d827b02a2) (w 0x8b41d7413f88b6 0xebc385835c82a3 0x60c6fb89eb0846 0x116c01283bb06be))) (q (q (w 0x241c19687c68493 0x1a3c4298a070492 0x9260c186bb0ac2 0x1f84087857b154d) (w 0x241c12786470512 0x9244e181311702 0x941dd835f0306 0x8444e1424988b6)) (q (w 0x1a3c21d826d022a 0x286c53183970732 0xd5c4f587bd0f82 0x9244ad86bd084a) (w 0xffc4b942118306 0x2440e542118422 0x1f84087820903fe 0x1ffc385812f0ac2)))))) (q (q (q (q (q (w 0x267411681510262 0x8444ed813f06e6 0x193c48383d106c2 0x230a048c45b004a) (w 0x28940ee81cd1dc6 0x7c0aa86d90dae 0x1a3c0bf8c111092 0x1af407185b70ac2)) (q (w 0x190c6fb82d6803f 0x193c4838361004a 0x2444ad801f1386 0x60c09f821113b6) (w 0x24622d889b133a 0x51c1cc81770965 0xd5c00f8b3f1cc6 0x2341c686bd084a))) (q (q (w 0x3ad4483401f8db6 0x944e181311da6 0x281c00f895b08b6 0x216c50d860d10ce) (w 0x2444b985b7061e 0x60c09f821113b6 0x298c347889b133a 0x16dc048830f10c2)) (q (w 0x60c09f821113b6 0x7e22d8025048a 0x24600f8ba71311 0x256a071c201014d) (w 0x49c4c4413f824e 0x256c0a8c01f028f 0x19bc2b786ce82ef 0x2444ec86bd0672)))) (q (q (q (w 0x26241f9897302ee 0x1640a74177803e 0x7c188898880b3 0x193c5448906829f) (w 0x82c04889d9079a 0x7c4c48177118a 0x26240af813482ff 0x43c08487e1003e)) (q (w 0x218438c8e071386 0x39404889d91852 0x5dc462817f0b6e 0x193c4838339029e) (w 0x2444ec801f1312 0xe7c217804e821f 0x6940b381151812 0x307c520847704da))) (q (q (w 0x13e1ab80751286 0x50209ac4770555 0x4d4051816704d6 0x19f4300804f02be) (w 0x56c4e1851d0176 0x25cc03a895b079a 0x216c3f88a1b07e6 0x20440ef88610e32)) (q (w 0xc4419c8c2910ca 0x7c4c48177118a 0x2444ec856b0b52 0x5f416b404f821e) (w 0x219c1ab8a59009e 0xce41f98c2912e6 0x193c0a8890712b6 0x231408785a90c86))))) (q (q (q (q (w 0x276400f898902ee 0x102c4ed404f8122 0x7e00f8989009e 0x2de2027c5bd0de5) (w 0x2ee1a780918ad6 0x2504081812712b6 0x13e027831d003e 0x276414a846b0d99)) (q (w 0x8cc39c404f809e 0x1a41c880e707ca 0x38c403d80790d52 0x76c02b80c5177e) (w 0x1d6c51788c50ada 0x1e745c8860d170e 0x2f9c4e187970f3e 0x40c4ce889b1bfa))) (q (q (w 0x1a600f894106a2 0x160c034809113b1 0x40c37983470b32 0xc741fc897306a2) (w 0x7c4a0804f0b46 0x171c4e1404f827e 0x14442ff88c501f2 0x160c327801f1282)) (q (w 0x1ee0a98cd880d3 0xa52048c0c712ed 0x2d5425540e78606 0xc7207cc01f1282) (w 0x250461d834f0072 0x2e444e183db107a 0x43e1a389d9003e 0x43c09acb2312b5)))) (q (q (q (w 0x43e483864f13b2 0x34120a7c52513b1 0x43c07c415198ce 0x276409a814f13b2) (w 0x2762087c9070c9e 0x1ea09ac10f17e6 0x1a42d1407b81fa 0x13c1a38435063a)) (q (w 0x4fc09a83f912e6 0x13c2b5827c809f 0x25040ae829f026a 0x7c087831d07f2) (w 0x4d402d804e80d3 0x231400f894101fa 0x256a027c13f00d2 0x34fc4ec405b97a2))) (q (q (w 0x13c4c4808d118a 0x4a087c64f00d3 0xb5c250806d16c6 0x190c2ae85611386) (w 0xef44b9835116f2 0x2314081810f120e 0x1a40f18941011a 0x4e0278989003e)) (q (w 0x1b8c046831713b1 0xba036c04f1312 0x2314167802f8166 0x43e0278989011a) (w 0x11a44e181c901d1 0x27fc5bc87c10ac2 0x2344628be70206 0x26c00f8941069e)))))))) (q (q (q (q (q (w 0x26240368013065e 0x256a009c10f009e 0x349204dc013058e 0x4c4115837913ee) (w 0x193c321890714ce 0x25cc1a8801312b6 0x234462806d0136 0x7c4a0804f1312)) (q (w 0x4c02480688027 0x4e0278989003e 0x1efa027c0c71311 0x241a034cb530f32) (w 0x226c211806903a2 0x231400989db133a 0xa5400f8941011a 0x23142ba805b009e))) (q (q (w 0x13e4ec804f011a 0x1e5c2d0860d022d 0x4145168d23042e 0x81c0d380ad0cda) (w 0x23436d835100d2 0x2d4c06087be80db 0x1b6212806c8137 0x276c4ce889b00b6)) (q (w 0x23446285750026 0x8bc4c4801f1282 0x13e4ec804f12e6 0x7c4a080891c49) (w 0x2544c4801313b6 0x1b202dc04f1312 0x4c4ed899d1136 0xde2056c01f1282)))) (q (q (q (w 0x3c42d085b305ca 0x2de46088a59020a 0x158442388530c12 0x241c098868f0a3a) (w 0x4c4ed80671136 0x7c4a0808d118a 0x1b6c056895b0c9e 0x276c12b897306a2)) (q (w 0x250402d804f0026 0x2fac462404f803e 0x2b6117898880b7 0x6e44338a59031d) (w 0x241c3cc87bf0642 0x226c1e483dd12b6 0x231400989db133a 0x3a600f8941011a))) (q (q (w 0x331403a84c3120d 0x16143068a0702e2 0x85c42d886701ca 0x25cc1a886db06e2) (w 0x226c2d480e904ae 0x13c00989db133a 0x2504056808d118a 0x337c48340e9803e)) (q (w 0x331423484c30636 0x219c115860d140e 0x16a41b8838f10b6 0x2314027899d1136) (w 0x3a40e480ad011a 0x1b6c00f894106a2 0x4c4ed825712e6 0x3a402489d881d3))))) (q (q (q (q (w 0x13e056801f009e 0x1372056c1a91311 0x2b42d481c71876 0x250400989db009e) (w 0xf5c54440ad803e 0x276415a864f120e 0x13c4ce889b015a 0x256c1a7801313b6)) (q (w 0x26240fe801f1282 0x26241a98420815b 0x39450489ff10c2 0x7c4a08013009e) (w 0x43e2d48c2881d3 0x2b64ad80e90159 0x19bc0048b091875 0x13c4ce889b0aea))) (q (q (w 0x7c4a0801313b6 0x454196883e81d3 0x15743d2807502d2 0x193c2818907063e) (w 0x226c05980e913b2 0x276c0278067133a 0x7c4a0895b0026 0x1e9402640e9815a)) (q (w 0x226c15a831f13b2 0xd3c00989db133a 0x13600f894112b6 0x10b414386850571) (w 0x226c19789eb0846 0x1f0400989db133a 0x3a40728a0913fe 0x250402780ad009a)))) (w 0x1360a1895b003e 0x21242928e9313b1 0xd3c0338c4f13ee 0x2b600f8941118a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711589932),(1,792319407653467446512659537929),(2,4612122903328927883305),(3,12953575583),(4,20771378097804237154147269260521734150),(5,14942159955973048942596),(6,1031440325292630162),(7,810740302977589293),(8,12148080680),(9,16980410468),(10,4612172455569212604445),(11,12147064860),(12,99516070953004),(13,119860458881089),(14,14631403683),(15,15302303844),(17,136902151053408),(18,125357211713636),(20,36573695829053720991342617),(21,3691323431),(22,53175204794466207999212264189394755590),(23,120956547498012),(24,1031430428882575404),(26,12545173145334084706309),(27,6752323574879898247233),(28,3579060192607648120861),(29,614076294640067977311995519024),(30,614076292537116624464803979317),(31,16912449657),(33,108312969625746),(34,614087174935749197353500590166),(35,729666712316706881),(36,98964167467073),(37,170436516552711),(38,1026920780867076124),(39,125351036813340),(40,56828878313028040641185553084786081879),(41,105564391800872),(42,3394597271413434261533),(43,84628386437720248095547414),(44,84629862177234599719125012),(45,8412399913481104269365),(48,1315882818536145523024809202304775822420361241),(49,1188972292932182020),(50,16710639669),(51,974901),(52,309504959495724693105429258246),(54,20771215912804112898323506404406820870),(61,414378998165315609),(62,3345258796717257054352151905022835399761985542),(63,4381418948600595886237146562355253),(64,16711680064),(65,138554371514413),(66,79724055724060),(67,408346816606203134717848882137094495977476),(68,58336906516547439484641324),(69,918811848412078109),(70,532505),(71,9297843596030659371032),(72,12952993850),(73,64986884008697277275111488),(74,106113677393948),(75,125908175724707),(76,136352327729177),(77,37781367125942955567030278),(80,614076596908574013246413783126),(81,7121235938905842458726),(83,11678236816),(85,2535600811264852208619538729869318),(86,1026904284635856951),(87,1031442523510480998),(88,12752117862),(89,88520954478620),(91,138551351246972),(92,237708969987889299084955287558),(93,544988884917198868),(94,136351724011640),(95,136351723749416),(96,15385147543714628182022),(97,136901345738792),(98,1279075622433529868),(99,1581243),(100,1026930124568313897),(102,614072969024152880806208282653),(103,869291496448508057),(104,11363433064927097757721),(105,37781367125942955567063046),(106,562193327265861663952377045139369488449555),(107,7969822190145161552008),(108,1139547059998621792),(111,943340838891370662472672780294),(112,14363025563),(113,869290396399943708),(115,1581200),(117,125905155678252),(118,170159130087173402502007377056232668069894),(119,20771215915286642880590417352299094022),(121,84628054184646193965113349),(124,9187505452991992569911),(125,14631403719),(127,37783396506501087670788125),(128,8539431765336132126075509011136599),(131,9298190449625474580525),(133,7969822190145161437212),(134,99516071190556),(135,208915598680109),(136,684629066775560221),(137,810729856341934109),(140,1531292598621413401),(141,119989614136321549866778630),(142,84628054247696038992486420),(143,136347495350312),(146,11437373174605322534943),(147,1581239),(148,99517077585960),(149,562982392705753117),(152,100616656592982),(156,8449433037409784758374),(157,118211594469472),(158,118760208998496),(160,1017931175745011863),(162,309521583074312634946017402886),(163,125356607307840),(164,455613017402758893362586492965),(165,1139547057247420481),(166,16711630906),(168,9187505475537550999648),(169,1535775305380569113),(170,1441187618577834029),(171,1556591),(172,11068393250537116868637),(174,106115154387097),(176,74961296842324652801376281),(177,95668316930076),(178,571695147480755868290649956702293539815430),(181,15532721513898436943925),(186,100067638714487),(188,3501383071578177821898116451357112008846884893),(189,16711360608),(194,106114550341785),(195,1531277205794644036),(196,74960300628061137415471224),(198,109413689352324),(200,864793395116482589),(201,8117405154332609020028),(202,4584299997133433996984602823254174),(203,93700089916785079177633845),(204,11806353092076055691295),(206,1873550775662485533),(207,995364245246312501),(208,1062975421308510252),(209,136352328122432),(214,9298023804345707298861),(216,52174369198478483303354660162113683460),(217,841863911329520697180749733913),(218,7727811004627348921133997612007430),(219,1576312652513886231),(221,517290348698313165346608335559787607719960),(222,7969822189595405746312),(224,1806001730732261442),(225,990912328639176863),(227,564555065811704680049866973229),(229,564558690965611339276731260948),(231,84628386437713650757304337),(232,136900540309600),(233,31240779576294896377889521364360956343180261982214),(235,36573585108045337215762461),(236,1387164214258737197),(239,12986944727638819971089),(241,16978903068),(242,4612231001814612721693),(243,940927521756982620511921029124),(245,36176269269439748493924609624036497089239648960518),(246,119695462494940364082905094),(247,88521357598748),(248,106113677910044),(249,4611978782643293757446),(251,29318849441099861742297108),(252,106114550341728),(253,88520954880028),(254,106113677860892),(257,37783396272289714905751558),(258,136903762042976),(261,106113677860960),(262,106113677795424),(263,76473265935712872613806124),(265,855784546662424678),(266,125906229174374),(267,563000534916046868),(270,909375),(271,1387138925356883993),(272,8338820134109770457190),(273,1135012671697354797),(274,7010591510958326505517),(275,9150400305012298367096),(278,12819325111),(279,12952371228),(280,968378385838825619),(282,17614319690372283231802289712321839108),(285,1878069769996247069),(286,15369789542),(287,1585320401255981088),(291,562982392571469860),(297,12618536781614682759190),(298,19042721724458782177755142),(299,12549718044),(302,11437512786194039496742),(303,10268844128),(304,125906229436460),(305,125905155432492),(306,11437247068318063779875),(307,1139532216121688150),(308,238),(311,1062975418288357420),(312,117660630319190),(313,563005482718371881),(314,16980025388),(315,4612235516961393713177),(316,10847144907794660253730),(319,92919941062758),(320,1532048),(321,96218610196582),(322,100616656707686),(323,1949886),(324,100616522457190),(325,55315034689386779667226726),(326,262474119626695481120495026180),(327,12550840348),(328,11843372711801917210653),(330,190),(331,8449626717486421713058),(332,139100503080984),(333,136903627784294),(334,1031448573240582313),(335,102266795630643),(338,114860497212369227651678228),(339,1711436585126076445),(340,968382782207369312),(343,7646777942160086103862983929438214),(344,6420228137258421829676),(346,309521583406354028272789331974),(355,1532087),(356,102262970998904),(358,450664884761013567181590528044),(359,139103052759068),(360,1071980968410472550),(361,3501383071578177821898116451357111458084290566),(362,309521584181211862107792187398),(363,968366838885941350),(364,842266049990410284),(365,98966247776308),(366,102266259726381),(367,15301812327),(368,125355601100824),(369,139098422247448),(370,2008181402939800806741027747577860),(371,119695462494940364351602694),(373,562166743273912868656479973714765562396678),(374,12953575607),(375,98967321780276),(376,139098421903384),(377,12953575611),(378,12819292319),(379,12819292335),(380,64684615709823625838723117),(381,12080578612),(385,12953575568),(386,4464508418342739353632),(387,1783494180170465346),(388,68310876614821645363994726),(389,32040076422541273087885342),(390,1076461477756739720),(392,12953493532),(393,1697925784901230612),(394,1031423831812808851),(396,100616656322600),(398,16980123676),(399,15385147543714628214790),(401,1387190605624811565),(402,980545228758551464767121391622),(404,16980025372),(406,63),(408,124258102853734),(410,16980074524),(412,12953493548),(413,972885281383448672),(414,106114751733804),(416,106114751537196),(417,11363649242107526488089),(418,105564995911725),(419,16980123692),(420,864788446912315437),(421,66526628208708),(425,12953542684),(426,16040452198),(428,121510732496924),(429,121509792972828),(436,1135009372758712349),(440,208915598680123),(442,995415378107310109),(443,229256563433501),(448,103),(449,1396163716932059161),(451,3062402729309374701572),(455,563000534916046884),(457,1062975417483051052),(458,136354744041592),(462,11806208973589176492073),(464,6493974569610130817120),(465,136350717116517),(466,12885426217),(467,972890228581769312),(468,4612172460517820334109),(469,74961296860339051311144989),(472,614076596908542483102025318502),(473,693321381008979744645200453654),(478,16980074540),(479,1121514516997546080),(482,115459929432166),(489,119860459208856),(490,12886278208),(503,12953542700),(506,12550840364),(509,139104127590444),(515,138554371571757),(518,1026926274868027437),(521,1139536611148349484),(522,1139536611953655852),(524,8707894634869057962028),(525,98966247579700),(526,1031432078149599276),(537,563016481794433069),(540,237698391407338813264566026246),(541,206716307161185),(543,16711581748),(549,7969817698090406297748),(552,1535757713060167700),(558,1531307442095808565),(559,8744788135111842758700),(566,6789194545578533494828),(569,100065759207478),(570,105565331324982),(577,108312768168068),(578,1531274456746663955),(579,116009349562500),(580,95668116070537),(584,1459221259950268420),(588,846786653761943454492775669791),(591,21878325319),(592,14430036070),(604,125905424130092),(607,544983388030222384),(609,2535541380773754532879218289917958),(613,29319661106850701928275993),(615,117657945423937),(617,10330613578273650876441),(618,120407396073604),(620,4612127424522687569973),(622,4612100379833232891940),(628,68311061118291729234288742),(631,63144820480371001205200203911025467398),(633,7010586994713040208025),(637,5030508054537882609381064693448806),(638,41209982844858729100866673924759289958),(641,309521584181216365707419557894),(649,124825944788752548711850034),(650,114912723607648),(651,14026940512),(657,37783285731457754704044102),(658,2039904),(662,119861130453138),(663,1139547058119573532),(665,20771662180297450013076752979150012437),(670,136349643374657),(676,1031424932129874068),(679,7121267459704650645606),(680,6789163015433339715680),(697,14564384864),(704,14563876960),(710,1441205211434975261),(711,1387164214527172653),(712,2029380559781438365718),(730,12544240882068874698781),(734,139103053766752),(741,1878051628054388756),(743,117657945710681),(748,1576312102422495262),(749,1031423831812915353),(750,118207768846438),(755,1697280615260121800708),(758,139103590522982),(760,2028404381750012634529708617285636),(762,120960775880800),(763,614075690251206369365896134758),(764,120960239009888),(772,15237560108916392214578),(773,968381683366830182),(774,3383611),(777,125908511146086),(783,8449577159745693040742),(793,563016481794523233),(797,129757741351014),(798,129757741686886),(813,1878069770264969236),(818,163421989087109479419942584324),(825,1711436586065633357),(830,124826203092707527279206455),(831,37783433354948289671438361),(836,16711688345),(837,7121267469050499432550),(839,25233924183),(842,933444573017611153173440290822),(843,136901345615968),(848,119860458881048),(849,1031439775671165030),(855,1693453527530020952),(856,1387210952025743396),(871,4612231018860734251067),(874,1139531116207931488),(895,4612235524110300315745),(897,14499438098204019703812),(899,855786745887121574),(902,1783450743219552262),(903,15089733908562725355524),(905,4612172460517014929433),(906,1391681010508791828),(907,1139541013222342803),(908,3449173),(909,3547417),(913,113945870481970540329541638),(914,6789163017633034084454),(919,1765436344710070278),(922,1531277205458821149),(923,19042721724462630468452358),(931,7084410014100092207265),(933,1711436584387452957),(936,3219739),(939,1783634368037142573),(940,66526762426438),(941,3514653),(942,3547421),(948,175926222970927),(949,3481969),(956,3252519),(966,3416365),(968,3481901),(969,3547437),(970,3416379),(973,29319697991322303774007304),(979,37783396389402547207905321),(983,12544457075194570924061),(986,130857052069990),(988,563016479780806685),(993,8338820134109770432614),(996,3219781),(999,3252549),(1002,3252551),(1006,1783483732595408962),(1008,1026909785281298532),(1016,3383639),(1023,7010587004609315938448),(1032,3514721),(1038,3481957),(1040,12544348973408136495124),(1043,1116981777828708472),(1053,4612172439626294001684),(1054,136901546942560),(1057,1026913082406707240),(1061,972866589752885380),(1068,2548021),(1078,855784545454309478),(1080,1441205211434950685),(1082,129757741613158),(1084,136354073247864),(1092,8449369985366539518054),(1093,125907370295398),(1098,118211594076262),(1100,93700089921350801614626869),(1103,130857252995174),(1105,97867407704196),(1109,614083549412732016268386697318),(1118,136903627571296),(1123,1540348728224448519),(1140,11400524734548804837396),(1150,1441187618846269481),(1154,120960775757920),(1179,1463728159052103746),(1183,1837526928593756226),(1192,1531274456746860563),(1196,15089873537195483340806),(1211,12483231802),(1216,3173083200348500451344),(1217,1441205211434917917),(1228,262470491963644302907209203716),(1235,4612100397975309033492),(1239,71335072983912979508928532),(1240,9150652539580336504876),(1244,29319661106850701928243220),(1246,968374535467090016),(1247,90673421260580225223573545),(1248,37782916814578032423903268),(1250,1441187617906696224),(1254,4612172457768638652436),(1256,1441205211435065375),(1257,1031424932129742981),(1258,125908175700070),(1264,563016479713697821),(1269,175926223028269),(1270,1441187618846335021),(1275,3416373),(1276,125907236061286),(1278,208915598770235),(1279,3449141),(1280,16711614560),(1281,3416405),(1282,1031433178601300070),(1283,3547457),(1284,169328482099220),(1285,169328750534692),(1286,14647012050793696116740),(1289,139104060285024),(1290,7010591510958326489190),(1293,3383607),(1294,108314177724548),(1295,120957017260121),(1296,16711590057),(1297,16711606453),(1298,3416445),(1299,3121473),(1303,3514709),(1306,50583440891923),(1309,563003285574164509),(1310,1387164214124494893),(1311,1387137825644060713),(1312,106114751733918),(1314,1387141124380270633),(1324,3547445),(1326,3449143),(1327,105564391546944),(1329,3449209),(1336,209461327560736),(1340,125909249368197),(1344,262472608100405034160608231430),(1346,119307280253014),(1347,833265447134494760),(1348,6789163015433339699296),(1351,8412440461270913384512),(1353,206716307161175),(1354,833258850064728116),(1356,833258850064269364),(1360,1396198901304172582),(1361,118208842719334),(1362,990910676015915104),(1364,1711436586065690653),(1366,208915598770205),(1367,1531271706625384468),(1370,136901345747097),(1374,37783433354926297895436300),(1378,4612172455571158704153),(1382,13909408017817864085510),(1385,95668317397088),(1387,12483076154),(1390,563017030140878868),(1395,11806208973589176516640),(1396,2398315446753187594260),(1397,88521357598816),(1399,136901479833696),(1415,12987070831177165832224),(1419,206716306915383),(1422,1711436584656273453),(1423,16711491737),(1425,16711688375),(1442,208915598639155),(1443,37782326356633139330547744),(1444,9335119980317432512564),(1446,12618104422856315822102),(1449,175926223028265),(1450,2040023),(1454,138555176222806),(1467,4612172442925231693872),(1468,544983936980631572),(1469,562985691509088301),(1475,3514649),(1476,12544182331974244278297),(1491,16711688373),(1495,11437373172956055093273),(1499,1441187619047579689),(1503,1531277205123080217),(1504,169328482099236),(1518,911234489611508778457467584558),(1520,3578907068569842032648),(1523,169328482099229),(1525,68725986730009),(1526,3394597271413300019220),(1527,16711606441),(1529,16711688361),(1534,208915598770273),(1540,12618104419557713690646),(1544,4612235524110300184664),(1545,972895730301067417),(1551,828755251310133401),(1552,1531291499445813316),(1554,1878069770264969284),(1556,208915598639149),(1564,1387138925357015081),(1565,1026913077574344741),(1566,100066833408054),(1570,1585320401054572576),(1572,11437661434118532382758),(1573,1135028616763637789),(1580,64684320575458385446764693),(1584,436896996302168089),(1588,9150616484391481917560),(1591,1026939475585179784),(1592,1531277205727543316),(1623,186923151458371),(1626,2398355982999265476637),(1636,12986944727638819987479),(1639,37783433354953237473730580),(1640,124259512262803),(1645,1116992225403764856),(1646,9150648035978226319480),(1647,1121493075581239449),(1668,983017480915911197966488092676),(1674,1441205211435032607),(1675,1135009372893569078),(1677,16711590041),(1680,1603406818917769252),(1685,1391662868298498068),(1688,3726656682437116313605),(1691,2393542227302386202213211216969736),(1695,2039961),(1697,3578961113415846068253),(1700,12618104422856315822150),(1701,4381530368342877992108847482986632),(1711,25502392427),(1721,1441205211434917905),(1733,66526963474461),(1736,4612231007312170688537),(1740,981896881436541108),(1741,9335169524312118607992),(1758,4612140932570844381229),(1780,1116993324915392632),(1781,1657385143259897873),(1782,4381530368342878032642343640907921),(1786,102262634897459),(1790,436896996167925789),(1795,1531290399934177300),(1796,37782916774040687840886804),(1797,37782658542141654044090388),(1804,11437373172956055117849),(1809,138553767297148),(1811,1116976278525091861),(1812,973123632967573395019667775494),(1815,136354743484457),(1816,10478187500625012670484),(1819,136350716960808),(1820,4612172460517820334112),(1822,1135012122008674428),(1827,25502392411),(1829,1387137825308483604),(1831,824258248618221716),(1836,25502392397),(1840,175928370536465),(1844,9150332724075624693846),(1860,169328482099225),(1870,11275280391),(1871,20669964307),(1874,83571004678233),(1876,1139547053220069404),(1885,176475307679780),(1886,3726535070953660391469),(1894,4612172455571494248473),(1900,896315288739037236),(1901,169328347815941),(1905,208915598516269),(1923,66524010659865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231405580f913b1 0x226c00f8941133a 0x134056801313b6 0x2bbc026c95b009e) (w 0x2b604688c50157 0x15844e180c91825 0x2b44ec85030aba 0x276c033899d1136)) (q (w 0x241c026804f0026 0x7c4a0808d118a 0x38bc02681511312 0xb544ec40ad920e) (w 0x226c01281310156 0x7c4a08067133a 0x134027801313b6 0x960268127015a))) (q (q (w 0x25cc00283530749 0x4c4ed85a9071e 0x250461d8907004a 0x7aa002c04f003e) (w 0x1e4c76d8d090e52 0x28d4433849914b2 0x103437789eb1cc2 0x262428e855f0cde)) (q (w 0x20bc462815d0262 0xc7c5f587bf0fe6 0x19c4ce889b0b52 0x250400989db009e) (w 0x14012804d003e 0x226c196809a800b 0x250400989db133a 0x964838989003e)))) (q (q (q (w 0x25041f7812b12e5 0x1400989db003e 0x13e4ad8025009b 0x19bc4ff88611559) (w 0x276c0278c390137 0x256c48380050026 0x39a027c01f1282 0x49c01240ab827a)) (q (w 0x226c0f94025809e 0x4c4ed801f1282 0x20f4462404f800a 0x16dc45e89c300f6) (w 0x276c027898907b2 0x1400f89410026 0xd5456940ad804a 0x7c08189408193))) (q (q (w 0x9fc3f040e7800a 0x33c03a846d01ae 0x262419e83d7151e 0x33c78388c4819f) (w 0xd3c5bc82df0aba 0x2764027802501ce 0x2b600f8941015a 0x7c00280c706d1)) (q (w 0x2b402789890026 0x2fbc012404f92b6 0x278409840ad809e 0x276400989db000a) (w 0x250404688c5015a 0x2b60278025003e 0x51a067c22d0e0d 0x256a027c04f015a))))) (q (q (q (q (w 0x72c2af813103e6 0x276c002889b0206 0x2314012804f0026 0x7c4a08989011a) (w 0x7c0e3804c800b 0x94027801313b6 0x276c00f894100b6 0x136002804f0026)) (q (w 0x1344ad815d00b5 0x276c027801f1282 0x1600280250026 0x1f5429a849f1a91) (w 0x1b5c18386ef0616 0x182443081250db2 0x123430c8a1b0fe2 0x27043cb89ff0c7e))) (q (q (w 0x19a41a780671782 0x8746f540138a3a 0x1c3419b846908c2 0x281c3b581250ed2) (w 0x216c43388631436 0xd3c74f811b03ce 0x7e12182370cd2 0x1d54078812301a9)) (q (w 0x39646af81c11332 0x286c43081251c8e 0x90c00f879713fe 0xd3c28e8013046e) (w 0x7e32480048027 0x29a012c0811319 0x192c002404d86aa 0x16e17188ca809f)))) (q (q (q (w 0x2b600286490049 0x356116822507e1 0x97c1aa82f5014d 0x12fa073c269052a) (w 0x36455240e9865a 0x16041aa8ad3014e 0x2340bd88ae81f3 0x13c71b804f11f2)) (q (w 0x7142a84117800a 0x279401e895e8247 0xbec092c1d1007b 0x2fa095c6490032) (w 0x1924149813583a2 0x7cc009413d8256 0x433482fb01da 0x21ac45d805b1192))) (q (q (w 0x133c324808d116a 0x192414983188027 0x4aa009c13d0026 0x2b400985430262) (w 0x1a82095c005022e 0xa04482835906b6 0x22d407681f312ee 0x2324102886b1176)) (q (w 0xbec046805b0cd2 0x2344648001077e 0x1408b80130c92 0x2a22009c12b015a) (w 0x154202dc0b3021a 0x2ce03a85811a96 0x89c0528349056d 0x1a5c06b80b31bda)))))) (q (q (q (q (q (w 0xa1a052c0750b02 0x2b4c2328423061a 0x281c03a80a50392 0x16c2db8b1d10ce) (w 0xcbc09282fb152a 0x16e0568005022e 0x45c02d81d113c9 0x192408b8293026a)) (q (w 0x18fc002405b800a 0xf417d8045014b 0x150c09881d1000a 0x1924009805b022e) (w 0x2884464403d800a 0x23c324808d1166 0x14009808d022e 0x17d2009c0ad007a))) (q (q (w 0x9a407c8aeb01b2 0xb8c1c0858103a2 0x2b40028649011a 0x48a009c1170026) (w 0xa5413480f915d6 0xffc4b7403d83a2 0x8bc009405b927a 0x400c88c88167)) (q (w 0x2ae2b980aa81db 0x3e617086890025 0x192c5aa83831205 0xd3c51e87971436) (w 0xbec07c80050166 0x30a059c0050746 0x1405983a30c96 0x23d41e18a008167)))) (q (q (q (w 0xe8c0598013009e 0x273404840b3800a 0x13c42185b70206 0x2cc71182fb0026) (w 0x30e34488ae8167 0xe540098ba70165 0xbcc6fa8bae8167 0x7c05940f98846)) (q (w 0x45e16282d28167 0x2cc011825f1191 0x5e2091c0130606 0x19cc10d82fd0cc6) (w 0x21841cb83e91552 0x1e5c4ff8a1b0c1a 0xbec1b48067043e 0x25dc1ab86db1342))) (q (q (w 0x386442c858e824b 0x4ae117831105f6 0x5941f485b9022d 0x1b6c3d28a5d0f2a) (w 0x4ac0928339175e 0xd5c09180ab138e 0xbcc18189770152 0x47c45089a10846)) (q (w 0xa4c00280130046 0x45e00f82950166 0x14324802313c9 0x8e00981170166) (w 0x2ce14a846b0025 0x271c17d807b12bd 0x48e3248160822f 0x7c1ca80b31401))))) (q (q (q (q (w 0xb8c31f803c824b 0x140598125003e 0x15cc2fa403d8046 0x102c366812301b2) (w 0x1414a86490846 0x8c0598127007a 0x11bc14a40238026 0x32a009c0130046)) (q (w 0x972011c0a70912 0x40c0fb402b8056 0x2ce2bd88aa807b 0x22bc065cd3f1215) (w 0x23e4046801f009e 0x337c08f4123809e 0x46c19241258526 0x46c0f6412b93a2))) (q (q (w 0x47c4d088a11782 0x29647308e9f163e 0xa4c5fe8867140e 0x4c07682fb0cd2) (w 0x46e00280ad0246 0x37e33480df17f9 0x33c4bb812b071d 0x37c45a83c7050a)) (q (w 0x281c52c8e611d3e 0x19a42d48bfd10ce 0x46c464886b1176 0x1407682fb0c7e) (w 0x192405681230026 0x2c7c46540cf800a 0x33c4f2812301bf 0x33e056808d003e)))) (q (q (q (w 0x46e000801f13c9 0x4ae0fd81ef014d 0x4c666485d71699 0x225209ac1e3019d) (w 0x32d417d413d8a4e 0x2b5c324842503c2 0x1409a8275077a 0x4d60568013019e)) (q (w 0xa4c09fcb1f023d 0x4d4324808d05e2 0x2b40678123000a 0x2406f89e4819f) (w 0x286c40e804b1a42 0xe340ec87970f3a 0x904012808d0cd6 0x7ec0b840df800a))) (q (q (w 0xd9c3ff80750b0a 0x2ba44b080e51c7a 0xa4c08f83dd1c72 0x5c452c8322826b) (w 0x2ff403a858510ce 0x51e1ee866b12c2 0xd9c116863f1429 0x19ac09a81c9028e)) (q (w 0xf740028241065e 0x47c012808d011e 0xa4c00982fb01be 0x37e06782230246) (w 0xe7c3bc860304f1 0x45438686c30202 0x59c15e82c1150a 0x75403a83e902e2))))))) (q (q (q (q (q (q (w 0x286c30681c903d2 0x1b6c42d8861168e 0x279445089fd0b52 0x25dc2128357156a) (w 0xa4c543810d051e 0xcbc33580130246 0x1406f8025019e 0x4d614789768203)) (q (w 0x23408088cb16ee 0x33c19780050cd6 0x4fc080c0df004a 0x84a0a3c1230526) (w 0x281c23084230c7e 0x11d405b8bfd10ce 0x4040a3832f0cd6 0x48c009800501be))) (q (q (w 0xe7a06fc025019e 0x192406f410184da 0xcd44bb40df800a 0x37c0a3cebd084a) (w 0x94067800505f6 0x4fe0918293027e 0x4fc14c81471169 0x33c00282fb011a)) (q (w 0x37c194802501be 0xcbc6a14025803e 0xa4c58f811f069e 0x33c091801305f6) (w 0x3aec2c640df804a 0xa64047413f88e6 0x90406f832f027e 0x4c00282fb011a)))) (q (q (q (w 0x143248025019e 0x123c11a807c81bf 0x77c62284850a26 0x14740988187047e) (w 0x18fc02286c30abe 0x1fc43c68a031022 0x11943de87bf0f8a 0xffc4bb8357084a)) (q (w 0x2ad408f89a11142 0x19ac0f082930b56 0x48c012832f000a 0x1f6067801301be) (w 0x48c03e8a210a79 0x122c0c3407d81be 0x279453882a68263 0x940f08123156a))) (q (q (w 0x14335807d01be 0x37e067832f0026 0x19ac1978e39016d 0x784067800501be) (w 0x7c03e80250026 0x176405a85e8804b 0x18e38f880100c6 0x162012c0250159)) (q (w 0x102c0124059822a 0x2b608a810080fb 0xa9205ac6891215 0x47a067ce270ada) (w 0x9206fc2fb1782 0xf6c4854101863a 0x31bc049412387ae 0x157c4e380938942))))) (q (q (q (q (w 0x1574012845b0026 0x1d4049413f80ea 0x4c01c89c7150a 0x904052802508b6) (w 0xbec1a88b1f000a 0x24e0128101016a 0x9404983f912ed 0x1c0c13281808127)) (q (w 0x1e403185e70ea2 0x28d4698811d18e2 0x15b40628e3117c2 0xd3c07a81db0b56) (w 0x1e5c50d82410996 0x2044517875b170e 0x268445083430f3e 0x1404988c90026))) (q (q (w 0x18e17d811f0202 0x23d42658b551205 0x4c00282410786 0x1b340128bf3115e) (w 0xbec049810100c6 0x28bc43080ce80c7 0x27943cf89ff0cea 0xf5c1ec80df1192)) (q (w 0xbec12080250026 0x148a03cc063000a 0xbac3eb8a85093e 0x4fc29c870f02e2) (w 0x1aa4302860700ea 0x216c43087190a66 0x1bb407280f1020a 0x19c05286db1c16)))) (q (q (q (w 0x19d445089a10482 0x16a408f834f000a 0x25da049c9e50026 0x7f404980b586a6) (w 0x1c4c4644093804a 0x4c4f286750126 0x18c00282fb0482 0x1e60128bf300f2)) (q (w 0x941ed8beb115d 0x1a2401240938026 0x31c1238976818b 0x9040128079121a) (w 0x1e6031800505f6 0x33e2d8834f1b79 0x28e0de8a410145 0x4c4f280cf023d))) (q (q (w 0xbec0318079000a 0x352067c02517e6 0x25dc47a834d02e6 0x382410f837f0336) (w 0x76c07a8a590eba 0x1d2c457809310ce 0x2434062866b0b62 0x18c03c80cf1216)) (q (w 0x1417d82410026 0x18e00f80050c96 0x18a03cc1f101c5 0xc44012409380fa) (w 0x10bc16940c580c6 0x77c2da851303a6 0x11409f86c30a3a 0x22844d08063014a)))))) (q (q (q (q (q (w 0xd5c36d85b1000a 0x1c6442d87f10c1a 0x1d2c432881110c2 0x47c4f289770026) (w 0x4a40498a2107e6 0x1160628063004a 0x128444a8059096d 0x146c28489c70916)) (q (w 0x2b1458781190a82 0x76c2d880f70ada 0x219438d87191022 0x23243a5886710c2) (w 0x4a43358a2113ca 0x4c00280c5008a 0x1160498063014a 0x16603a80a302e1))) (q (q (w 0x116027801f0089 0x92027c025045e 0x2792031c045068e 0x2ec4b040938d12) (w 0x24c081890d02ba 0x24e049864d128e 0x232c4b0807b16b9 0x16ac01289e51646)) (q (w 0x251c049801f0026 0x4c002804f00c6 0x1f408d4063804a 0x2322031c04500c6) (w 0x1ee09188af07b2 0x1bc15680ad02dd 0x1be23c84230606 0x1bc0fa863f0291)))) (q (q (q (w 0x2b74542835100ce 0x2ff442d8a1b0db6 0x19a441d822b024a 0x94065833d0206) (w 0x18c0098005008a 0x1f61f7897680df 0x1be022802500de 0x1b4c51d85791181)) (q (w 0x18c009806f1192 0x13c17d802500f6 0x9cc048406f803e 0x1bc0028063004a) (w 0x1bc002864d05f6 0x24e1e180be80df 0x1f2051c3d911e9 0x36442d88669139a))) (q (q (w 0x4c002804f01ea 0x1bc0318045004a 0x1400f82fa800b 0x1601280450672) (w 0xec2009c0f9138d 0x30c485401f80e2 0x1a24035801e804b 0x11604980a2803f)) (q (w 0x13e15f82c30cc9 0x15ec16b804100b1 0x23cc49e8a990c16 0x16630a80048083) (w 0x42031c64f1219 0x124c00240118c9e 0x1c612d800480df 0x12049c0590ca1))))) (q (q (q (q (w 0x189c00240a38c52 0x2b63128004814b 0x124205dc6790009 0x125c00240c380b2) (w 0x32e1288004818b 0x12067c24b0009 0x2d2400240d58c5a 0x38e444800481bf)) (q (w 0x39a207acd9b0009 0x31a400240f980b2 0x46666e80048203 0x1208dc5490009) (w 0x18f4002400d801a 0x47e4fc8004823b 0x12091c63b0009 0x187c00241258c26))) (q (q (w 0xa602c80288253 0x1209fc88b0009 0x21d400241478bda 0x53e11e80048293) (w 0x120a8ca050009 0x274c002415b913e 0x57e53c800482bb 0x120b0c5db0009)) (q (w 0x9bc00241398272 0x5be4d7800482cb 0x17c20b9c3150009 0x2754002417780b2) (w 0x5ee38b800482f3 0x120bec45f0009 0x1074002417f842a 0x3ae07580048303)))) (q (q (q (w 0x120c1c29d0009 0x106400241878726 0x66e4d88004831f 0x120d2c4130009) (w 0xfec00241a784c2 0x6e620a80048353 0x12018c0310009 0x98c00241bd8972)) (q (w 0x25e04b8004838b 0x3ba0e3c0590519 0x68400240ef80b2 0x41e08380048343) (w 0x1b2030c05900c1 0x1a8c002405980b2 0x2be057800480db 0x2322002c2970009))) (q (q (w 0x19421f40998132 0x72600080658102 0x56a0e5c14f0f85 0x37a427e415b8506) (w 0xf140e541cd8782 0x48a0e5c14f0662 0x7460a784a10442 0x120a0e9c0710245)) (q (w 0x9fc06a81d982fe 0x53c0b0817300e2 0x77e1b7817883bb 0x1bfc09e86a71891) (w 0x9b40c3865d02fa 0x10ec4238a1b024a 0x1e4044417d928e 0xd5401f80798476)))))))) (q (q (q (q (q (q (q (w 0x21240be814f0f6a 0x2262b581750876 0x2124512810f007d 0x22604481750876) (w 0x2f9c49880ff128d 0x5f62b5822f07de 0x196c3e780330185 0x16a43ab8ee3184a)) (q (w 0x28942b58947126a 0xd2c24581808067 0x6064a3893d0b52 0x8ba0adc35502b5) (w 0x60403c89c90e6a 0x10ec4248a0302b6 0xcc42441818ad6 0x2b32019c1750876))) (q (q (w 0x212450185a9195e 0x604019803f030f 0x10ec42387f1118e 0xce044856b02ea) (w 0x1b24424818700f1 0x21fc4b0892f0ad6 0xce0ba815b0066 0x5f203cc1c501a9)) (q (w 0x280c0258caf028a 0x214c4248a1b14b2 0x15ac2d4843b108e 0xcc177834f02ea) (w 0xddc1174089807e 0x16a436487a71092 0x2584497856b11ea 0xce0ba80330112)))) (q (q (q (w 0x1352014c4d30051 0x37c0678141025a 0x394052811f02ce 0x1d41a58e070916) (w 0x53c0af80af0082 0x6141eb829308b6 0xc742d580291166 0x280c429871b02b6)) (q (w 0xbbc0ba843b1092 0x362c18e40298066 0xa601980290113 0xcc0148089125d) (w 0x1af4319803e8053 0x22d2019c1d30cba 0xcc4b08d170cfe 0x1974752848b0622))) (q (q (w 0x1c40e981dd01aa 0xce014814f07e6 0x15ac2d48c210dfd 0x1974245803f0113) (w 0x53c0d3816501aa 0x37e21d88491406 0x222041c08301a9 0x354051848b0cba)) (q (w 0x28e18880288113 0x289406f8c29007d 0x1af42d5843b1092 0xa401980a3187a) (w 0x222014c0290816 0x6f4019c8491406 0x263c0d182b50d92 0x25f40ba856b029e))))) (q (q (q (q (w 0x2534499834f110e 0xd2a044c0290092 0x6c44c2848b127e 0x8cc057811f0e1e) (w 0xde44b288b90456 0xcd47448e9f006a 0x21243068a591406 0x15ac357884710a6)) (q (w 0x24cc1a7888712fa 0xf540d28049129a 0x24cc0448d8b0092 0x1b2201ac0290092) (w 0x11d405b86bd0066 0x762019c56b029e 0x2260b0817304fe 0xa403881dd0065))) (q (q (w 0x5c01a4033806a 0x25e44b382ae8147 0xa3c2b58b1711ee 0x214c50389ed1d3a) (w 0x68c01a856b162e 0x30f405180330052 0xfd44b240a38066 0x37e2b5898f01fe)) (q (w 0x37c74e872300c5 0x2c5c4248a03195e 0x16ac01980350ad6 0x18e35e80290146) (w 0x24344c7832703ad 0x15ac35e80630866 0x18e05180330052 0x253447a82911305)))) (q (q (q (w 0x15ac051806312c2 0xd2019c0330052 0x762031c0330652 0x146c04b817906ca) (w 0x2c5c4248a030a72 0x47c24585ab0ad6 0x2bc4ab40a380e2 0x122c1a580a308ea)) (q (w 0x28e2d58071023e 0x78418240df94be 0x30f40dc856b01be 0xd401480630146) (w 0x85c04840298066 0x9b455081668067 0x28240728c1f00ea 0x1ec4648a59030a))) (q (q (w 0x2fac433822b0f4a 0x228408784dd063e 0x56c14985a91342 0x271c05788c8806b) (w 0x8bc51d8beb00c7 0xa417d895f006a 0x1ee0ab8698806b 0xd6014803513c9)) (q (w 0x3dc43087191041 0x1b6c46486ed0ada 0x25dc0ee865d0916 0x1c40e9831101aa) (w 0x16a40a7803507e6 0x137201ac02913ca 0x85c03e40918472 0xbec2d4822f0206)))))) (q (q (q (q (q (w 0xbec048802913ca 0x242c4f285a912be 0xb2203ec029006a 0x3940888ccf04ae) (w 0x66c24582cd19a2 0x59406a8cdb0cba 0x3b400c814f02fe 0x20a00cc029034e)) (q (w 0x53c09481d10196 0x28e188807c8107 0x28c56280cd1191 0x20c4e3851d0abe) (w 0x1f400c890b0cde 0x6601489e5006a 0x13641c7821902ed 0x28d4082825712ee))) (q (q (w 0x14742af8dfd134e 0x228414980af138e 0x23244f285a91342 0xd617d834f011a) (w 0x2684450832d00d1 0x242c4c689e512be 0x257c01a80290032 0xa417d8019131a)) (q (w 0x1cbc38c8e28806b 0x137473088610466 0x269c0aa8d15021e 0xc7c3df855f0b52) (w 0x1a64d082fb1142 0x9b448581b509dd 0x1a44e380f9015e 0x228401a831f0f7e)))) (q (q (q (w 0x23446489e51342 0x257c00c898d05f6 0x157c07740358052 0xea432e81d1138e) (w 0x27944d088a1051e 0x23240ee890b064e 0x644c6808d01da 0x2eda034c0350052)) (q (w 0x1f62128371144e 0x242c03e806912ed 0x232401a80ed03ba 0x279400c898d011a) (w 0x209a00cc02912be 0x57c551800503be 0x149c0bc4035829e 0x122c695837e80d3))) (q (q (w 0x1f609181490456 0x152041c3350031 0xd44e3851d0abe 0x20c2d582fb12be) (w 0x114439a40358052 0x74409189c70456 0x257c01a80830206 0xf1202ac02905f6)) (q (w 0x271c07c81290a4e 0xd402a80f51bfa 0xbec1a780190106 0x27aa01ac02912be) (w 0x24a02ac9ff0f82 0x3b6c119800b103e 0x109402a8bc11d3e 0xa4c0d2831d131a))))) (q (q (q (q (w 0x644af89a11142 0xa401a897705f6 0x263421280548017 0x8ac18e81e30d62) (w 0xd44bb80190246 0x15601482fb12be 0x20e25085270395 0x1f0418e839d1319)) (q (w 0x1540d48a4513fe 0x644af800b1216 0xa401a897705f6 0x157c2b680628017) (w 0x2a8c06d882680ab 0x53c0af813d00d2 0x15403e80f50756 0x16ac4af834f0032))) (q (q (w 0xbec01a800b0206 0x20c00e40558052 0x2c02a83ab0252 0xa400c8147006a) (w 0x2c19480188017 0x9fc0bf8826803b 0x23466888c902c2 0x102c0e9898d01ea)) (q (w 0x2c00c8029029e 0x1562c98374806b 0x37425484a702d9 0x4641c48221070a) (w 0x23240a781230292 0xd4205898d011a 0xa40bf8cdb02f2 0xaa031c0190016)))) (q (q (q (w 0x3d404189c70d86 0x2b9c3de8a1b00c6 0xc9c0f083ff12ee 0x242c20581b9131a) (w 0x64014895f003a 0x1c92005c0350016 0x35c085884b019e 0x2541eb858100ea)) (q (w 0x24c416d86ce8033 0x21ac50f8144803b 0xa7c0cf8f071176 0x31c117866f003a) (w 0x5d422d8019007e 0x66005815b02c6 0x1a3c34a82571261 0x23445980af127a))) (q (q (w 0x6b4497887b128e 0x1409d401d9266 0x22e2002c14f0942 0xd3c12b8f07011e) (w 0x94a014c01d08ea 0x1dac0b481bb022a 0x3943f88a07144a 0x211c4298849109e)) (q (w 0xae0a186c916f2 0x108c21680b900f5 0x20bc069815508d2 0x265401ac31f0f7e) (w 0xd3c01585611126 0xcbc337814302c6 0x253c16a895680c7 0x5d417c806310fe))))))) (q (q (q (q (q (q (w 0x1d40578257007e 0x740ad80290b02 0x21ac02c88b68053 0x2dc78388b91176) (w 0x282a031c29f08ea 0x3c433e8a5905ca 0x214c2d085b3020a 0x1a3c6088b79108e)) (q (w 0x261436d851d0ac2 0x25ba034c88712ca 0x1ee449899500b2 0x4fc07287f100a1) (w 0x1a3c03f8b79108e 0xa4c034807b0ac2 0x296417286b080a3 0x3c42d085b30c12))) (q (q (w 0x30444238853020a 0x14742b0868f16f2 0x14443f8d1712ae 0x255a028c29f0526) (w 0xbe4015856100f6 0x1d4057803f00a2 0xa414f80630b02 0x56c0b18019003a)) (q (w 0x24ca00cc1750016 0x97c026401d8836 0x24f476c87b50552 0x641774029829e) (w 0x13604a85f48057 0x1e94028c1971205 0xd3c0a2831f0ac2 0x53c47d887311ea)))) (q (q (q (w 0x8bc031c03f0c9e 0x1a601580190016 0x23d402c825711ed 0x193c47c88fb10e6) (w 0xac0348063007e 0x10200cc00b0032 0xf5c1498a890f5e 0xc4a015c9330416)) (q (w 0xb6c45986c901ee 0xb6c35740318062 0x218438c8a630056 0x16dc0ba80311852) (w 0x1a3a015c00b08b6 0x74057893d0e46 0x24bc00c802b1266 0xbbc4a3887b126a))) (q (q (w 0x122c32e818e8057 0x16dc0818715155a 0x2f9a018c9ff10c2 0x1065f380310136) (w 0x278416c800512ad 0x40c018837b053e 0x255c05788b48063 0x253c43f89e10406)) (q (w 0xfc00580410062 0x2262018c02b0032 0x193c3dc89030aba 0x286c1a781e5029e) (w 0xfc61e8be70f2e 0x6600c802b0062 0x13d4015c1070671 0x74c0a7807101aa))))) (q (q (q (q (w 0x13d420380168063 0x74c0a7807101aa 0x149c04b8004802f 0x16dc1a5827107a6) (w 0x35427a848b002e 0xc40e9814f00e2 0x354044800b0032 0x4400c814f00e2)) (q (w 0x1200bc03f0032 0x286c1c140059546 0x22c03983a08033 0x1c1818a4102be) (w 0x56c0a381f9052a 0x1e18e8347029e 0x83428b86d51b31 0x51c06382950606))) (q (q (w 0x284a018c00b002e 0xcbc07440418176 0x694499805b00c7 0xb8c00c827080b7) (w 0x2b4c13385f48033 0xcd45f387970032 0x1604549815b069e 0x1e5c4fb88490032)) (q (w 0xf8c02d834f17ce 0x255a00cc005066a 0x1400c894d00c6 0x47a00cc1a502ea) (w 0x57c25884d5019e 0x70c2fc85f50a56 0x115c3a38d990b7a 0x53c0ad8019052a)))) (q (q (q (w 0x3a401440198082 0x23cc499801d0656 0x158450d80508053 0x2f9c5bc87970c9e) (w 0x30f4081814f069e 0x16f410740298052 0x52a028c1a90de6 0xa416783d5005e)) (q (w 0x5c018801900a2 0xd8c18440198016 0x5ea014c071029e 0xa40ec802f99a2) (w 0x47c0ad83ff05ba 0x53c0d2807103a6 0x9a200bc0170032 0xa62de85f50192))) (q (q (w 0x5e00c80170021 0x30a00cc35b10f1 0x1f242c88d37004e 0x127c19887d304da) (w 0x16cc5c48061093a 0x14742b1812102a6 0x19c0a789c7022e 0x389c464895f069e)) (q (w 0x2c055801705f6 0xc0c28a8878804f 0x17e40058017052a 0x1461ac85f48063) (w 0x14400b80190099 0x9c005820b0b02 0x9e00580308033 0x6408185b70065)))))) (q (q (q (q (q (w 0x6600b89e505f6 0x40401540318622 0x640a784d119a2 0xc0c0584019802e) (w 0x2c013820d03f2 0x312c27b811c804f 0x660188019004e 0x101c004822b0245)) (q (w 0x1644bb82570cde 0x257c4d088a105f6 0x644c684d113ca 0x462004c00b002e) (w 0x3b46688027880e 0x7cc004402b89a2 0x22840a7802b05f6 0x263404689e512be))) (q (q (w 0x25da004c0170032 0xbea015c28f0076 0xd2018c8a103e6 0x25dc12b866f065e) (w 0x268445082fb00b2 0x263404689e512be 0xce00580170032 0xcbc4f2866f0055)) (q (w 0x2634046803301da 0x21e2015c0170032 0x242a004c0170012 0x23240a78183019a) (w 0xac046895f0062 0x5c4f28019131a 0x160401440098012 0x1bcc4c6814b01ea)))) (q (q (q (w 0x66167831d0652 0xae0058009002e 0x286c04180130529 0x1c5f3879710f2) (w 0x1044af88c90132 0xbec015800b0012 0xa443c4007802e 0x2402080170b02)) (q (w 0x1e003800b8016 0x2634046800b1191 0x5c00480070816 0xb42004c127000f) (w 0x6ca005c14f06aa 0x21241428a03024a 0x3a9436481a31172 0x19c05b80070092))) (q (q (w 0x632009c009003a 0xbd4158401782be 0x4540de8017076a 0x231c604845d159a) (w 0x211c42487f11406 0x127413885cf0d1e 0x53c1428151000a 0x14a002c00b00ce)) (q (w 0x4c002802b8c9e 0x2400e80b7000e 0x4e03a8138800b 0x1240d1401d85de) (w 0x1d640db8c088063 0x1f7440287d5093e 0x357c7238e590382 0x211c42487f1144a))))) (q (q (q (q (w 0x23ec48185610d1e 0x19c00989bd0c9e 0x2400e8031007e 0x1600380050026) (w 0x46c1dc812518b1 0xac00ec35f050a 0xc60038005024e 0xce14482dd0451)) (q (w 0x1401880130021 0x14ac0bd4005800e 0xdac00781790246 0x121c0718228801f) (w 0x3ec16e81790a56 0xa140a8815f002e 0x78c005833507aa 0x14003814f028e))) (q (q (w 0x5e429583d28023 0x68450e80eb0086 0x53c0d481490246 0xb1c0c84017828e) (w 0x4400380170063 0x46002814b0012 0x39a00bc1370a9d 0x4400983d50092)) (q (w 0x72008c009000e 0xca400240138026 0x13a4451401d8022 0x1bcc01782dd001a) (w 0x53c02a800b07fe 0x6e4003806d06be 0x44002817f028e 0xbc006401d803a)))) (q (q (q (w 0x3201ac0a501aa 0x36727844b025e 0x3408480290a59 0x740158581137a) (w 0x4c002806d0816 0x1e2002c0070022 0x1405e400d818a 0xbb40e64011800e)) (q (w 0x25da009c005000e 0x11a40ea84c304ae 0x228419980c10f7e 0x263400380bf1342) (w 0xbec0a7800d0026 0xddc0ce401d800a 0x34009898d003a 0xbec00380bf029e))) (q (q (w 0x4400289e5000a 0x44c04280228027 0x27c04e83410a2e 0x1a2c105817101ae) (w 0x37a42c083c1003e 0x25da00ec005000e 0x228412b843911fa 0x7e0038005017e)) (q (w 0xdec38c88611689 0x40c2db87150a7e 0x145c25e848b003e 0x13cc24480a70152) (w 0x2d4c23484230356 0x2b4c19980c10f7e 0x38400e898d0016 0x53c0068de90d6e))))))))) (q (q (q (q (q (q (w 0xbec05f89a11142 0x14742c0814313ca 0x4400989bd138e 0x622006c005000e) (w 0x1c09984f310da 0xcec0534013800a 0x28200ec5810912 0x1400389c7002e)) (q (w 0xb140e3816a802f 0xba44a880b50582 0x218400a87930e32 0x43c337832b10ce) (w 0x157c17681cd0042 0x8e445080170a3a 0x16a417d8007017e 0x9541504015800a))) (q (q (w 0x35cc4e2800303aa 0xc7c3df877d08c2 0x544c68327071e 0x2684450838d0b52) (w 0xbec00380bf0472 0x27fc51f4003800a 0xba455e878f0d4e 0x1cdc01182ff00ee)) (q (w 0x8e405380a90a2e 0x21e200acad3064e 0x4c0c5806b074e 0x8b40d5801509e6) (w 0x1efc4bb8461138a 0x2b4c18f82470cde 0x26340058327068a 0x8e400185810012)))) (q (q (q (w 0x22841c68011001a 0x1c05f82931342 0xe00289e505f6 0x78c001400d868e) (w 0x157c2ee89c68023 0x6840b780eb104e 0xc0d4814f0246 0xbec081800d0132)) (q (w 0x3600280110b56 0x6a400680d90de5 0xa006c003000a 0x2602008c0050a5e) (w 0xba40d783870576 0xecc7188bbf0e6a 0x1d6c51787910cba 0x5bc02f805d170e))) (q (q (w 0x76c3cd879f0f3a 0x15b400880d10b56 0xe340a788c91c4e 0x2fc19582fb0472) (w 0x4e0068007000a 0xd440088039002d 0xc00983f912ee 0x1c05f800d0472)) (q (w 0x21a008c00505f6 0x3c40828a0d0582 0xb145408bdc8027 0x197407a89bf0b0e) (w 0x1dac3c880031342 0x20ac19381990f3a 0x23f445089c512b2 0x3452289ff0f82))))) (q (q (q (q (w 0x2fc008898d05f6 0x3e200ac007000a 0x5bc021855f0512 0xb400a8123014a) (w 0xb9c0cc88fd0026 0x27fc3c887c11cc2 0xcd44bb8a450f3a 0x2684450814f001e)) (q (w 0xa4c17d82390006 0x2fc008898d064e 0xf40068007000a 0x1c05f8011131a) (w 0x3e006800505f6 0x3c00180050031 0xc00480308007 0x271a001c00d000e))) (q (q (w 0x8c4337856d1d9a 0xbb40e685f71192 0x141db83390622 0x26001817f000e) (w 0x4ac727828b0201 0xc0028007021a 0xdc4e3855f01de 0x23446480ed0166)) (q (w 0x2284004898d0016 0xc05f82931342 0x2600289e5000e 0x271a006c3f30005) (w 0x2324118866f04ee 0x1b6c17681cd0bee 0xc4419c800d12ee 0x144f28007076e)))) (q (q (q (w 0x9a006c00302fe 0x2b4c00e828b00de 0x23446480ed006e 0xa4c006898d0016) (w 0x1c0018005017e 0xcc26a40098012 0x1bcc07a802f015a 0x51c005803500aa)) (q (w 0x5740768179029e 0xd7c1ff83731d52 0x102c4c6808d1192 0xc0048005000e) (w 0xd7c27d83ae8017 0x234464815d0776 0x14004840b131a 0x8a006c0070006))) (q (q (w 0x22c56980a70a2e 0xbdc00583450082 0x5747548037001a 0x263404688c901da) (w 0xc1b980090816 0x1c00280bf0526 0x1c64098811e8007 0x2fac430822b1182)) (q (w 0x162d48371071e 0xdf4245822b023d 0x3f40a988e9155e 0x144b088cb1392) (w 0x10fc12b814d053e 0x92002c00316aa 0x16a45f588b50122 0xc032843f0d8e)))))) (q (q (q (q (w 0x3f411c89b8800f 0x2584465890d1392 0x10fc5aa8005000e 0x16001806517e6) (w 0x1492003cd3f0005 0x160018007000a 0x4d2004cba70005 0x20405b847516f6)) (q (w 0x1400086c70012 0x60018d3f0006 0x40018b2300c9 0x600180011446) (w 0x15744d38beb1169 0x16ac00381030d96 0xa6a002c0030a4a 0x15b45f689c90a36))) (q (q (w 0x2584465834f18c2 0x40c29285ab000a 0xc21f8001000e 0x24da002c0031646) (w 0x12003c0c3009e 0x202002c003174e 0x30a44338a0710e2 0x2dc00085b70392)) (q (w 0xc00280651a36 0x429280028003 0x23041a78dfc8003 0x31844814005916a) (w 0xf3c21f86c7008a 0xba40d780068013 0x11742a08c7102b2 0x1d6c51787911c62)))) (q (q (q (w 0x73c079879f0f3a 0x2411c832b1c96 0x12c00281db00ae 0x28d432e87a50e92) (w 0x40c2d5816f0b96 0x34fc0a7831d16aa 0xd1c5f983c30a4a 0x157436683cf087e)) (q (w 0x1600180010d96 0xffc0c981bf0329 0x32c04b8593052a 0x6c371814f06c6) (w 0x194510808d0532 0x140a38d3f0102 0x11a003c0010006 0x6c668800702fe))) (q (w 0x140408065028e 0x53c00180011a7e 0x702 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h42 h52 h56 h58 h63 h64 h94 h100 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,Z798,(R u94 Z1534 94),Z2488⟩,⟨⟨(R Z270 u5 5),Z3906,(R Z270 u5 5),(R Z270 u5 5)⟩,Z948,(R u37 (R u1 Z1678 1) 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u42 Z458 42),Z3989,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1974 7) 37),Z3318⟩,⟨⟨(R Z625 u5 5),Z4068,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u100 Z2267 100),Z3512⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,(R u65 Z840 65),(R u94 Z1551 94),Z2560⟩,⟨⟨(R u71 Z327 71),Z3933,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z991 u28 28),(R u100 Z1799 100),(R u57 Z2922 57)⟩,⟨⟨Z503,Z4009,Z503,Z503⟩,Z1187,(R u57 (R u42 Z2074 42) 57),Z3353⟩,⟨⟨(R u94 Z697 94),Z4097,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1372,(R u42 Z2335 42),Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3852,(R u65 Z70 65),(R u65 Z70 65)⟩,Z882,Z1585,(R u52 Z2649 52)⟩,⟨⟨(R u71 Z366 71),Z3952,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1028,(R u37 Z1874 37),(R u57 Z3014 57)⟩,⟨⟨Z545,Z4028,Z545,Z545⟩,Z1222,(R (R u42 Z2143 42) u58 58),Z3425⟩,⟨⟨(R u71 Z742 71),Z4140,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1426,Z2365,Z3616⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3876,(R Z163 u36 36),(R Z163 u36 36)⟩,Z908,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2757 56)⟩,⟨⟨(R u65 Z431 65),Z3970,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1076,(R u37 Z1910 37),(R Z3129 u63 63)⟩,⟨⟨Z581,Z4048,Z581,Z581⟩,(R u121 Z1268 121),(R u42 Z2226 42),Z3469⟩,⟨⟨Z774,Z4160,Z774,Z774⟩,Z1445,Z2439,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,Z802,(R u94 Z1538 94),(R u57 Z2499 57)⟩,⟨⟨Z293,Z3910,Z293,Z293⟩,Z958,(R u101 (R u65 Z1704 65) 101),(R Z2832 u63 63)⟩,⟨⟨Z469,Z3994,Z469,Z469⟩,(R u71 Z1161 71),Z2011,Z3323⟩,⟨⟨Z637,Z4073,Z637,Z637⟩,(R u94 Z1331 94),(R u37 Z2284 37),Z3522⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,Z859,Z1556,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z334,(R Z3937 u63 63),Z334,Z334⟩,Z1004,(R u100 Z1848 100),(R u57 Z2926 57)⟩,⟨⟨Z515,Z4014,Z515,Z515⟩,Z1194,(R u121 Z2106 121),Z3375⟩,⟨⟨(R u7 Z710 7),(R Z4101 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1381,(R u42 Z2341 42),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z892,Z1590,(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨(R u71 Z370 71),Z3957,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1036,(R u37 Z1883 37),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨Z550,(R Z4033 u63 63),Z550,Z550⟩,(R Z1232 u120 120),Z2193,Z3433⟩,⟨⟨Z758,Z4145,Z758,Z758⟩,Z1430,Z2375,Z3620⟩⟩,⟨⟨⟨Z181,Z3881,Z181,Z181⟩,Z913,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2764 56)⟩,⟨⟨Z443,Z3975,Z443,Z443⟩,(R Z1098 u30 30),(R u37 Z1914 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z594,Z4052,Z594,Z594⟩,(R u121 Z1276 121),Z2233,Z3477⟩,⟨⟨Z778,(R Z4167 u63 63),Z778,Z778⟩,(R Z1469 u30 30),Z2457,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,Z810,(R u94 Z1542 94),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z306 7),Z3920,(R u7 Z306 7),(R u7 Z306 7)⟩,Z969,(R Z1735 u36 36),(R u56 Z2869 56)⟩,⟨⟨(R Z488 u106 106),Z3999,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u71 Z1169 71),(R u100 Z2048 100),Z3328⟩,⟨⟨Z652,(R Z4078 u63 63),Z652,Z652⟩,Z1358,(R u37 Z2296 37),Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,Z868,Z1565,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 Z339 7),Z3941,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1019 u116 116),(R u100 Z1855 100),(R u121 Z2942 121)⟩,⟨⟨Z523,Z4018,Z523,Z523⟩,Z1199,(R u42 Z2124 42),Z3385⟩,⟨⟨(R u7 Z719 7),Z4119,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1391 u123 123),Z2345,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z899,Z1595,(R u52 (R Z2671 u36 36) 52)⟩,⟨⟨(R u1 Z396 1),Z3961,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1046 u5 5),(R u101 Z1891 101),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z569 u28 28),Z4037,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1242 57),Z2205,Z3443⟩,⟨⟨Z764,Z4150,Z764,Z764⟩,Z1434,(R Z2380 u106 106),Z3641⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3898,(R u100 Z185 100),(R u100 Z185 100)⟩,Z922,Z1637,(R u56 Z2769 56)⟩,⟨⟨(R u42 Z450 42),Z3980,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u94 Z1120 94),(R u101 Z1934 101),(R u94 Z3204 94)⟩,⟨⟨Z598,Z4058,Z598,Z598⟩,Z1282,Z2242,Z3489⟩,⟨Z787,(R Z1499 u125 125),Z2472,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z821 1),(R u94 Z1546 94),(R u52 Z2544 52)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3926,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u52 Z974 52),Z1757,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z496,Z4003,Z496,Z496⟩,Z1177,(R Z2061 u120 120),Z3337⟩,⟨⟨(R Z673 u30 30),Z4089,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1364 u28 28),Z2329,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,Z875,Z1581,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u7 Z343 7),Z3945,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1023,(R (R u100 Z1868 100) u116 116),(R u57 Z3001 57)⟩,⟨⟨Z535,Z4023,Z535,Z535⟩,Z1209,(R (R u42 Z2138 42) u58 58),Z3401⟩,⟨⟨(R u7 Z725 7),Z4128,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1422,Z2349,Z3610⟩⟩,⟨⟨⟨Z141,Z3872,Z141,Z141⟩,Z904,Z1603,(R u37 Z2719 37)⟩,⟨⟨(R u65 Z424 65),Z3965,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1054,Z1905,(R u57 Z3111 57)⟩,⟨⟨Z575,Z4043,Z575,Z575⟩,(R u57 Z1250 57),(R (R Z2221 u111 111) u123 123),Z3452⟩,⟨⟨Z770,Z4155,Z770,Z770⟩,Z1438,(R Z2406 u63 63),Z3661⟩⟩,⟨⟨⟨Z261,Z3902,Z261,Z261⟩,Z940,(R Z1657 u128 128),Z2796⟩,⟨⟨Z454,Z3984,Z454,Z454⟩,(R u7 Z1135 7),(R u101 Z1940 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z609,Z4063,Z609,Z609⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u100 Z2257 100),Z3501⟩,⟨Z794,(R u94 Z1530 94),(R (R Z2484 u111 111) u128 128),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,(R u1 Z6 1),(R u1 Z6 1)⟩,Z799,(R u94 Z1535 94),(R u57 Z2490 57)⟩,⟨⟨Z284,Z3907,Z284,Z284⟩,Z950,(R u101 (R u65 Z1692 65) 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u42 Z459 42),Z3991,(R u42 Z459 42),(R u42 Z459 42)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1988 71) 101),Z3319⟩,⟨⟨Z631,Z4069,Z631,Z631⟩,Z1316,Z2268,Z3515⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z847 65),Z1553,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z328 71),Z3934,(R u71 Z328 71),(R u71 Z328 71)⟩,Z999,Z1817,(R u57 Z2923 57)⟩,⟨⟨Z509,Z4010,Z509,Z509⟩,(R u56 Z1189 56),(R u57 Z2076 57),Z3359⟩,⟨⟨Z700,Z4098,Z700,Z700⟩,Z1373,(R u42 Z2336 42),Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3853,(R u65 Z71 65),(R u65 Z71 65)⟩,Z884,Z1586,(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨(R u71 Z367 71),Z3953,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1030,(R u37 Z1879 37),(R u57 Z3015 57)⟩,⟨⟨Z546,Z4029,Z546,Z546⟩,Z1225,Z2170,Z3427⟩,⟨⟨(R u71 Z745 71),Z4141,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1427,Z2369,Z3617⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3877,(R Z164 u36 36),(R Z164 u36 36)⟩,Z909,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2758⟩,⟨⟨Z436,Z3972,Z436,Z436⟩,Z1080,(R u37 Z1911 37),Z3158⟩,⟨⟨Z583,(R Z4049 u63 63),Z583,Z583⟩,(R u121 Z1270 121),(R u42 Z2227 42),Z3471⟩,⟨⟨Z775,(R Z4161 u63 63),Z775,Z775⟩,Z1447,Z2444,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z803,(R u94 Z1539 94),(R u57 Z2503 57)⟩,⟨⟨(R Z298 u69 69),Z3913,(R Z298 u69 69),(R Z298 u69 69)⟩,Z961,Z1712,Z2850⟩,⟨⟨Z477,Z3996,Z477,Z477⟩,(R u71 Z1163 71),(R u56 Z2025 56),Z3324⟩,⟨⟨Z641,Z4074,Z641,Z641⟩,(R Z1338 u122 122),(R u37 Z2285 37),Z3524⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R u1 Z40 1),(R u1 Z40 1)⟩,Z864,Z1558,(R Z2590 u116 116)⟩,⟨⟨(R u7 Z335 7),(R Z3938 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1008,(R u100 Z1849 100),(R u57 Z2927 57)⟩,⟨⟨Z519,Z4015,Z519,Z519⟩,(R u56 Z1195 56),(R u121 Z2109 121),Z3380⟩,⟨⟨(R u7 Z713 7),(R Z4102 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1384,(R u42 Z2342 42),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z894,Z1591,(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z386,Z3958,Z386,Z386⟩,Z1038,(R u37 Z1885 37),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z551,Z4034,Z551,Z551⟩,(R Z1234 u120 120),Z2194,Z3434⟩,⟨⟨Z759,(R Z4146 u63 63),Z759,Z759⟩,Z1431,(R Z2376 u106 106),Z3632⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3895,(R u100 Z182 100),(R u100 Z182 100)⟩,Z915,(R u94 Z1633 94),(R u56 Z2766 56)⟩,⟨⟨(R u42 Z444 42),Z3977,(R u42 Z444 42),(R u42 Z444 42)⟩,(R Z1100 u30 30),(R u37 Z1915 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z595,Z4054,Z595,Z595⟩,(R u121 Z1277 121),(R u42 Z2235 42),Z3479⟩,⟨Z780,(R Z1470 u30 30),(R Z2458 u64 64),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,Z811,(R u94 Z1543 94),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z314 7),Z3923,(R u7 Z314 7),(R u7 Z314 7)⟩,Z970,(R u100 Z1750 100),(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R Z491 u106 106),Z4000,(R Z491 u106 106),(R Z491 u106 106)⟩,(R u71 Z1172 71),(R u100 Z2050 100),Z3331⟩,⟨⟨Z654,Z4083,Z654,Z654⟩,Z1360,(R u101 Z2307 101),Z3534⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,Z869,(R Z1577 u63 63),Z2594⟩,⟨⟨(R u7 Z340 7),Z3942,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1020 u116 116),(R (R u100 Z1865 100) u116 116),(R u121 Z2943 121)⟩,⟨⟨Z525,Z4019,Z525,Z525⟩,(R u56 Z1200 56),(R u42 Z2126 42),Z3386⟩,⟨⟨(R u7 Z720 7),Z4120,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1392 u123 123),(R u42 Z2346 42),Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z901,Z1597,(R u37 Z2706 37)⟩,⟨⟨(R u1 Z398 1),Z3962,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1049 u5 5),(R u101 Z1895 101),(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨(R Z570 u28 28),Z4039,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1244 57),(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨⟨Z765,Z4151,Z765,Z765⟩,Z1435,(R Z2381 u106 106),Z3644⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3899,(R u100 Z186 100),(R u100 Z186 100)⟩,Z926,(R u94 Z1643 94),Z2770⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,(R u94 Z1122 94),(R u101 Z1936 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z599,Z4059,Z599,Z599⟩,Z1288,(R u100 Z2254 100),Z3491⟩,⟨Z788,(R u94 Z1527 94),Z2476,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z823 1),(R u94 Z1547 94),(R u52 Z2553 52)⟩,⟨⟨(R u71 Z319 71),Z3927,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u52 Z977 52),(R Z1763 u106 106),(R u57 Z2919 57)⟩,⟨⟨Z497,Z4004,Z497,Z497⟩,Z1182,Z2064,Z3339⟩,⟨⟨(R Z675 u30 30),Z4090,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1365 u28 28),(R u42 Z2330 42),Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,Z878,Z1582,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u7 Z344 7),Z3946,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1024,(R (R u100 Z1869 100) u116 116),(R u57 Z3002 57)⟩,⟨⟨Z538,Z4024,Z538,Z538⟩,Z1213,(R (R u42 Z2140 42) u58 58),Z3408⟩,⟨⟨Z728,Z4129,Z728,Z728⟩,Z1423,Z2353,Z3613⟩⟩,⟨⟨⟨Z152,Z3873,Z152,Z152⟩,Z905,Z1606,Z2722⟩,⟨⟨(R u65 Z427 65),Z3966,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1072 u69 69) u117 117),(R u37 Z1906 37),(R u57 Z3112 57)⟩,⟨⟨Z576,Z4044,Z576,Z576⟩,(R u57 Z1251 57),(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨⟨Z771,Z4156,Z771,Z771⟩,Z1439,(R Z2408 u63 63),Z3663⟩⟩,⟨⟨⟨Z264,Z3903,Z264,Z264⟩,Z944,(R u37 (R u1 Z1666 1) 37),Z2797⟩,⟨⟨(R u42 Z455 42),Z3985,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z615,(R Z4064 u63 63),Z615,Z615⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u100 Z2258 100),Z3505⟩,⟨Z795,(R u94 Z1531 94),(R (R Z2485 u111 111) u128 128),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,Z800,(R u94 Z1536 94),(R u57 Z2493 57)⟩,⟨⟨Z287,Z3908,Z287,Z287⟩,Z952,(R u101 (R u65 Z1698 65) 101),Z2806⟩,⟨⟨(R u42 Z460 42),Z3992,(R u42 Z460 42),(R u42 Z460 42)⟩,Z1151,(R u101 (R u71 Z1997 71) 101),Z3321⟩,⟨⟨Z632,Z4071,Z632,Z632⟩,(R u94 Z1325 94),(R u100 Z2269 100),Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z849 65),Z1554,Z2586⟩,⟨⟨(R u71 Z330 71),Z3935,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1001,(R u100 Z1845 100),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4011,Z512,Z512⟩,(R u56 Z1191 56),(R u57 Z2080 57),Z3372⟩,⟨⟨Z705,Z4099,Z705,Z705⟩,Z1378,Z2339,Z3574⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,Z887,Z1588,(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R u71 Z368 71),Z3954,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1032,(R u37 Z1880 37),(R Z3024 u63 63)⟩,⟨⟨Z547,Z4031,Z547,Z547⟩,(R Z1230 u120 120),Z2191,Z3430⟩,⟨⟨(R u71 Z748 71),Z4142,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1428,Z2370,Z3618⟩⟩,⟨⟨⟨Z178,Z3878,Z178,Z178⟩,Z910,(R (R Z1630 u30 30) u64 64),Z2760⟩,⟨⟨Z440,Z3973,Z440,Z440⟩,Z1083,(R u37 Z1912 37),Z3166⟩,⟨⟨Z591,Z4050,Z591,Z591⟩,(R u121 Z1271 121),Z2229,Z3472⟩,⟨⟨Z776,Z4165,Z776,Z776⟩,Z1461,Z2453,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,(R u94 Z1540 94),Z2511⟩,⟨⟨(R u7 Z304 7),Z3914,(R u7 Z304 7),(R u7 Z304 7)⟩,Z964,(R u42 Z1729 42),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z478,Z3997,Z478,Z478⟩,(R u71 Z1165 71),(R u56 Z2031 56),Z3325⟩,⟨⟨(R Z646 u69 69),Z4076,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1341,(R u37 Z2287 37),Z3528⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,Z865,Z1559,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u7 Z336 7),Z3939,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1017,(R u100 Z1851 100),(R u57 Z2928 57)⟩,⟨⟨Z520,(R Z4016 u63 63),Z520,Z520⟩,Z1196,(R Z2112 u106 106),Z3382⟩,⟨⟨(R u7 Z714 7),Z4116,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1389 u123 123),Z2343,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z895,Z1592,(R u52 Z2662 52)⟩,⟨⟨Z387,(R Z3959 u63 63),Z387,Z387⟩,Z1041,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z567 u28 28),Z4035,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1235,Z2195,Z3437⟩,⟨⟨Z761,Z4147,Z761,Z761⟩,Z1432,(R Z2377 u106 106),Z3633⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3896,(R u100 Z183 100),(R u100 Z183 100)⟩,Z917,(R u94 Z1634 94),(R u56 Z2767 56)⟩,⟨⟨Z446,Z3978,Z446,Z446⟩,(R Z1102 u30 30),(R u101 Z1932 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z596,Z4055,Z596,Z596⟩,(R u121 Z1279 121),(R u42 Z2236 42),Z3483⟩,⟨Z782,(R Z1471 u30 30),(R Z2460 u64 64),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z814 1),(R u94 Z1544 94),Z2541⟩,⟨⟨(R u7 Z315 7),Z3924,(R u7 Z315 7),(R u7 Z315 7)⟩,Z971,(R u100 Z1751 100),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z493,Z4001,Z493,Z493⟩,(R u71 Z1174 71),Z2052,Z3333⟩,⟨⟨Z663,Z4087,Z663,Z663⟩,(R Z1362 u28 28),(R u101 Z2320 101),Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,Z871,(R Z1579 u63 63),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z341 7),Z3943,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1021 u116 116),(R u100 Z1866 100),(R u121 Z2944 121)⟩,⟨⟨Z526,Z4020,Z526,Z526⟩,(R u56 Z1201 56),(R u42 Z2128 42),Z3388⟩,⟨⟨(R u7 Z722 7),Z4126,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1393 u123 123),(R u42 Z2347 42),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z902,Z1598,(R u37 Z2710 37)⟩,⟨⟨Z410,Z3963,Z410,Z410⟩,Z1050,(R u101 Z1898 101),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z571 u28 28),Z4040,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1245 57),(R (R Z2219 u111 111) u123 123),Z3446⟩,⟨⟨Z768,(R Z4152 u63 63),Z768,Z768⟩,Z1436,Z2383,Z3645⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3900,(R u100 Z187 100),(R u100 Z187 100)⟩,Z928,(R u94 Z1644 94),Z2771⟩,⟨⟨Z452,Z3982,Z452,Z452⟩,Z1125,(R u101 Z1937 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z602,Z4060,Z602,Z602⟩,Z1296,Z2255,Z3498⟩,⟨Z790,(R u94 Z1528 94),(R (R Z2482 u111 111) u128 128),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z830 1),(R u94 Z1548 94),(R u52 Z2554 52)⟩,⟨⟨(R u71 Z320 71),Z3928,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u52 Z980 52),Z1765,(R u57 Z2920 57)⟩,⟨⟨Z499,Z4006,Z499,Z499⟩,Z1184,(R u57 (R u42 Z2067 42) 57),Z3351⟩,⟨⟨(R Z678 u30 30),Z4091,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1366 u28 28),Z2332,Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,Z879,Z1583,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u71 Z363 71),Z3947,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1025,(R (R u100 Z1870 100) u116 116),(R u57 Z3003 57)⟩,⟨⟨Z540,Z4026,Z540,Z540⟩,Z1219,(R (R u42 Z2141 42) u58 58),Z3422⟩,⟨⟨(R u71 Z736 71),(R Z4130 u63 63),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1424,Z2358,Z3614⟩⟩,⟨⟨⟨Z155,Z3874,Z155,Z155⟩,Z906,Z1614,Z2753⟩,⟨⟨(R u65 Z428 65),Z3967,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1073 u69 69) u117 117),(R u37 Z1908 37),(R u57 Z3123 57)⟩,⟨⟨Z577,Z4045,Z577,Z577⟩,(R u57 Z1253 57),Z2223,Z3458⟩,⟨⟨Z772,(R Z4157 u63 63),Z772,Z772⟩,Z1440,Z2435,Z3665⟩⟩,⟨⟨⟨Z267,Z3904,Z267,Z267⟩,Z945,(R u37 (R u1 Z1672 1) 37),Z2798⟩,⟨⟨(R u42 Z456 42),Z3986,(R u42 Z456 42),(R u42 Z456 42)⟩,(R u7 Z1141 7),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R Z621 u5 5),Z4065,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1312 u28 28) u58 58),Z2259,Z3509⟩,⟨Z796,(R u94 Z1532 94),(R (R Z2486 u111 111) u128 128),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,Z801,(R u94 Z1537 94),(R u57 Z2497 57)⟩,⟨⟨Z290,Z3909,Z290,Z290⟩,Z954,(R u101 (R u65 Z1703 65) 101),(R u56 Z2810 56)⟩,⟨⟨Z467,Z3993,Z467,Z467⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),Z3322⟩,⟨⟨Z635,Z4072,Z635,Z635⟩,(R u94 Z1326 94),Z2276,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z851 65),Z1555,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3936,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1002,(R u100 Z1846 100),(R u57 Z2925 57)⟩,⟨⟨Z514,Z4012,Z514,Z514⟩,Z1193,(R u121 Z2102 121),Z3373⟩,⟨⟨(R u7 Z707 7),Z4100,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1379,(R u42 Z2340 42),Z3575⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,Z891,Z1589,(R u52 Z2656 52)⟩,⟨⟨(R u71 Z369 71),Z3955,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1034,(R u37 Z1882 37),Z3052⟩,⟨⟨Z548,Z4032,Z548,Z548⟩,(R Z1231 u120 120),Z2192,Z3432⟩,⟨⟨(R Z754 u111 111),Z4144,(R Z754 u111 111),(R Z754 u111 111)⟩,Z1429,Z2371,Z3619⟩⟩,⟨⟨⟨Z179,Z3879,Z179,Z179⟩,Z911,(R (R Z1631 u28 28) u64 64),Z2762⟩,⟨⟨Z441,Z3974,Z441,Z441⟩,(R Z1097 u30 30),(R u37 Z1913 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z593,Z4051,Z593,Z593⟩,(R u121 Z1274 121),Z2230,Z3475⟩,⟨⟨Z777,(R Z4166 u63 63),Z777,Z777⟩,(R Z1468 u30 30),(R Z2456 u64 64),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,Z807,(R u94 Z1541 94),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z305 7),Z3919,(R u7 Z305 7),(R u7 Z305 7)⟩,Z966,(R u42 Z1732 42),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z480,(R Z3998 u63 63),Z480,Z480⟩,(R u71 Z1167 71),(R Z2033 u36 36),Z3327⟩,⟨⟨(R Z651 u69 69),Z4077,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1352,(R u37 Z2291 37),Z3530⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,Z866,Z1564,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z338 7),Z3940,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1018 u116 116),(R u100 Z1853 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z522,Z4017,Z522,Z522⟩,(R u56 Z1197 56),(R u42 Z2118 42),Z3384⟩,⟨⟨(R u7 Z716 7),Z4118,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1390 u123 123),Z2344,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z897,Z1594,(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R u1 Z389 1),Z3960,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1044 u5 5),(R u101 Z1889 101),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z568,Z4036,Z568,Z568⟩,(R u57 Z1239 57),Z2200,Z3439⟩,⟨⟨Z762,Z4148,Z762,Z762⟩,Z1433,(R Z2378 u106 106),Z3635⟩⟩,⟨⟨⟨Z184,Z3897,Z184,Z184⟩,Z919,(R u94 Z1635 94),(R u56 Z2768 56)⟩,⟨⟨(R u42 Z447 42),(R Z3979 u63 63),(R u42 Z447 42),(R u42 Z447 42)⟩,(R u94 Z1111 94),(R u101 Z1933 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z597,Z4057,Z597,Z597⟩,(R u121 Z1280 121),(R u42 Z2239 42),Z3488⟩,⟨Z785,(R Z1472 u30 30),(R Z2461 u64 64),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z817 1),(R u94 Z1545 94),(R u52 Z2542 52)⟩,⟨⟨(R u7 Z316 7),Z3925,(R u7 Z316 7),(R u7 Z316 7)⟩,Z973,(R u100 Z1754 100),(R u56 Z2875 56)⟩,⟨⟨Z494,Z4002,Z494,Z494⟩,(R u71 Z1175 71),(R u100 Z2055 100),Z3335⟩,⟨⟨Z667,Z4088,Z667,Z667⟩,(R Z1363 u28 28),(R (R Z2325 u111 111) u125 125),Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,Z873,Z1580,Z2639⟩,⟨⟨(R u7 Z342 7),Z3944,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1022 u116 116),(R (R u100 Z1867 100) u116 116),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z529,Z4021,Z529,Z529⟩,(R u56 Z1202 56),(R u42 Z2130 42),Z3390⟩,⟨⟨(R u7 Z723 7),Z4127,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1421,(R u42 Z2348 42),Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z903,Z1600,(R u37 Z2716 37)⟩,⟨⟨(R u65 Z415 65),Z3964,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1051,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z3110 57)⟩,⟨⟨(R Z572 u28 28),Z4042,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1248 57),(R Z2220 u123 123),Z3449⟩,⟨⟨Z769,Z4153,Z769,Z769⟩,Z1437,Z2389,Z3651⟩⟩,⟨⟨⟨Z247,Z3901,Z247,Z247⟩,Z935,(R u94 Z1646 94),Z2773⟩,⟨⟨(R u42 Z453 42),Z3983,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u7 Z1132 7),(R u101 Z1939 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z605,Z4062,Z605,Z605⟩,(R (R Z1309 u28 28) u30 30),Z2256,Z3500⟩,⟨Z791,(R u94 Z1529 94),(R Z2483 u111 111),Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3799,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z833,(R u94 Z1550 94),(R u52 Z2557 52)⟩,⟨⟨(R u71 Z321 71),Z3930,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u52 Z986 52),(R Z1788 u36 36),(R u57 Z2921 57)⟩,⟨⟨Z500,Z4007,Z500,Z500⟩,(R u56 Z1186 56),(R u57 (R u42 Z2070 42) 57),Z3352⟩,⟨⟨(R u94 Z688 94),Z4092,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1367,Z2333,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R u65 Z69 65),(R u65 Z69 65)⟩,Z881,Z1584,(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u71 Z365 71),Z3949,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1027,(R u37 Z1873 37),(R u57 Z3013 57)⟩,⟨⟨Z541,Z4027,Z541,Z541⟩,Z1220,(R (R u42 Z2142 42) u58 58),Z3424⟩,⟨⟨(R u71 Z739 71),(R Z4131 u63 63),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1425,Z2359,Z3615⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,Z907,(R (R Z1627 u28 28) u30 30),(R u56 Z2755 56)⟩,⟨⟨(R u65 Z430 65),Z3969,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1075 u69 69) u117 117),(R u37 Z1909 37),(R u57 Z3124 57)⟩,⟨⟨Z579,Z4047,Z579,Z579⟩,(R u121 Z1265 121),(R u42 Z2224 42),Z3467⟩,⟨⟨Z773,Z4159,Z773,Z773⟩,Z1441,Z2437,Z3666⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3905,(R Z269 u5 5),(R Z269 u5 5)⟩,Z947,(R u37 (R u1 Z1677 1) 37),Z2799⟩,⟨⟨Z457,Z3988,Z457,Z457⟩,(R u7 Z1143 7),(R u37 (R u7 Z1973 7) 37),Z3317⟩,⟨⟨(R Z623 u5 5),Z4066,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1313 u30 30) u58 58),(R u100 Z2266 100),Z3510⟩,⟨Z797,(R u94 Z1533 94),(R Z2487 u128 128),Z3750⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
