import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046896664) (lf 57349) (lf 57349)) (lf 106113677893785) (lf 175926222913568) (lf 7986798679)) (node (node (lf 9887797121270329483268) (lf 105565330604086) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875298467) (lf 15906513101) (lf 3293463)) (node (node (lf 29139004465157) (lf 125359358771296) (lf 29139004465157) (lf 29139004465157)) (lf 11879702695) (lf 68725987057755) (lf 3195205)) (node (lf 120409073885339) (lf 99517749035156) (lf 7986864231) (lf 3539321))) (node (node (node (lf 1597603) (lf 138548935098396) (lf 1597603) (lf 1597603)) (lf 2886000675) (lf 1859779) (lf 1711436586065690716)) (node (node (lf 9961593105864873607174) (lf 13893058618) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 96768366002312) (lf 12396644407632502292496) (lf 3244321)) (node (lf 30238247673875) (lf 3288703017) (lf 123709890977949) (lf 3424597)) (node (lf 121506572230805) (lf 855784546461073558) (lf 7315742763) (lf 11274616839))) (node (node (node (lf 10000375941) (lf 138549740404776) (lf 10000375941) (lf 10000375941)) (lf 55528894308389) (lf 14564335813) (lf 3252619)) (node (node (lf 11879456909) (lf 12885884992) (lf 11879456909) (lf 11879456909)) (lf 102816082649251) (lf 186923151409220) (lf 3326251)) (node (lf 7895918115861830975622) (lf 864788446912544912) (lf 1843297) (lf 3408225)) (node (lf 6375596059) (lf 35738356211759) (lf 139104127590573) (lf 1105999))) (node (node (node (lf 1122313) (lf 17047060524) (lf 1122313) (lf 1122313)) (lf 125905424130181) (lf 1679555) (lf 3178765)) (node (node (lf 10403111059) (lf 2080963) (lf 10403111059) (lf 10403111059)) (lf 97318390243469) (lf 118761685827734) (lf 3359035)) (node (lf 720660063086346376) (lf 12282388643) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 35736342732825) (lf 105015911309471) (lf 974931) (lf 85772107743256)))) (node (node (node (node (lf 286727) (lf 100066027552796) (lf 286727) (lf 286727)) (lf 123708011454621) (lf 12953567392) (lf 25233924214)) (node (node (lf 112710479126669) (lf 13893025846) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 14832738445) (lf 3424537)) (node (node (lf 83417800140907063963435012) (lf 17047486560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226795) (lf 6510321741) (lf 3227975)) (node (lf 837756402579759250) (lf 11437512784544503578662) (lf 127008761233574) (lf 3375485))) (node (node (node (lf 1409359877) (lf 100066832859176) (lf 1409359877) (lf 1409359877)) (lf 11476967587) (lf 11953940561512599404548) (lf 2072796)) (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 32438747504683) (lf 1008921229322190992) (lf 3178789)) (node (lf 84022336846697872777953286) (lf 4362477609) (lf 139103322218653) (lf 3408215)) (node (lf 8117288054694580748428) (lf 11585104749883086422042) (lf 1941613) (lf 12080021511))) (node (node (node (lf 13221666949) (lf 102266124582956) (lf 13221666949) (lf 13221666949)) (lf 88255274378863047984037892) (lf 118761216065672) (lf 3318163)) (node (node (lf 11879587985) (lf 14362001475) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 186923151294484) (lf 3522861)) (node (lf 13745439023113) (lf 3959857203) (lf 1585320401457348640) (lf 3342691)) (node (lf 86441664369572614550798358) (lf 11732417495893935505438) (lf 138554371571884) (lf 15033171975))) (node (node (node (lf 9740061023700435124228) (lf 12080144436) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125906229436549) (lf 119860593524930) (lf 3162383)) (node (node (lf 14161240211) (lf 983119) (lf 14161240211) (lf 14161240211)) (lf 1062946280693907596) (lf 14564384921) (lf 3277119)) (node (lf 972865490711134344) (lf 6863008549520194945170) (lf 1876069) (lf 3424627)) (node (lf 53330676293661) (lf 140200551833775) (lf 1007667) (lf 100065759117336)))) (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 1597507) (lf 8255266875)) (node (node (lf 918828891648401540) (lf 126456051843126) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288670247) (lf 778319) (lf 3244315)) (node (node (lf 86321931657349) (lf 17047519332) (lf 86321931657349) (lf 86321931657349)) (lf 16040583343) (lf 53332555702301) (lf 3244363)) (node (lf 10477894764999764770828) (lf 93696104730988573316399126) (lf 843817) (lf 3473789))) (node (node (node (lf 2483134469) (lf 13087604776) (lf 2483134469) (lf 2483134469)) (lf 8338730055520019054755) (lf 125907840311429) (lf 17114710206)) (node (node (lf 1140957193) (lf 12885450816) (lf 1140957193) (lf 1140957193)) (lf 58827026554915) (lf 679955) (lf 3227943)) (node (lf 100615582834835) (lf 106114751783085) (lf 1135030266232520860) (lf 3178845)) (node (lf 990879889489035404) (lf 104466155454634) (lf 8389501029) (lf 12482723847))) (node (node (node (lf 73735) (lf 11543371820) (lf 73735) (lf 73735)) (lf 99517413499043) (lf 876621) (lf 3449251)) (node (node (lf 1204243) (lf 15301640259) (lf 1204243) (lf 1204243)) (lf 11068532859376786292748) (lf 12618104422856248672278) (lf 3473717)) (node (lf 1261021641035644936) (lf 3691405347) (lf 123709823844512) (lf 3309929)) (node (lf 10671579287) (lf 106115691405471) (lf 131407076245678) (lf 15435874311))) (node (node (node (lf 10268778629) (lf 117659824472116) (lf 10268778629) (lf 10268778629)) (lf 30239724216359) (lf 5436448781) (lf 3293455)) (node (node (lf 1677893651) (lf 2080847) (lf 1677893651) (lf 1677893651)) (lf 3288719403) (lf 6241869851) (lf 3375425)) (node (lf 50031738724379) (lf 169328347856916) (lf 13134568224772871192612) (lf 3228023)) (node (lf 87046200935750735069642768) (lf 9371806279240076607646) (lf 13651140118577370775602) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 2617548835) (lf 811075) (lf 68727732019293)) (node (node (lf 253959) (lf 105565599039546) (lf 253959) (lf 253959)) (lf 792726454291169416) (lf 1958095) (lf 3490077)) (node (node (lf 702645114753925252) (lf 16912449656) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416622121) (lf 8389369885) (lf 3211601)) (node (lf 88521223397525) (lf 104465887019174) (lf 8120999977) (lf 10200743943))) (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 29140078338083) (lf 15503909063) (lf 3162371)) (node (node (lf 3288604689) (lf 117660629778496) (lf 3288604689) (lf 3288604689)) (lf 10994736874783114616866) (lf 14698569875) (lf 3195179)) (node (lf 118209782161559) (lf 106114751766673) (lf 53332690001951) (lf 3277151)) (node (lf 4228128799) (lf 1564735) (lf 7315497005) (lf 548871))) (node (node (node (lf 1122439) (lf 125355869110316) (lf 1122439) (lf 1122439)) (lf 95119098552453) (lf 876611) (lf 3178761)) (node (node (lf 10134659219) (lf 1597560) (lf 10134659219) (lf 10134659219)) (lf 130304007577771) (lf 119311441649815) (lf 3408183)) (node (lf 88520954929289) (lf 12550840499) (lf 7181475939) (lf 3309935)) (node (lf 1318945) (lf 140200686117047) (lf 7315529777) (lf 16912449543))) (node (node (node (lf 11342585993) (lf 12080578612) (lf 11342585993) (lf 11342585993)) (lf 127004935774371) (lf 7315628109) (lf 3162391)) (node (node (lf 1946361877) (lf 126458199326806) (lf 1946361877) (lf 1946361877)) (lf 4228243499) (lf 14698569883) (lf 3506497)) (node (lf 102815008792731) (lf 99517816152213) (lf 125909249589412) (lf 3424633)) (node (lf 106113677910169) (lf 175926223028272) (lf 15168323762) (lf 125354526933016))))) (node (node (node (node (node (lf 286725) (lf 92369446043676) (lf 286725) (lf 286725)) (lf 123705863938201) (lf 106115691323553) (lf 7986798647)) (node (node (lf 86321394720901) (lf 12214362166) (lf 86321394720901) (lf 86321394720901)) (lf 127005875364007) (lf 14832738501) (lf 3326231)) (node (node (lf 1946329093) (lf 126458870415456) (lf 1946329093) (lf 1946329093)) (lf 12819243183) (lf 53332555816989) (lf 3227973)) (node (lf 102815008776339) (lf 12148048020) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 873787397950718084) (lf 17046929436) (lf 873787397950718084) (lf 873787397950718084)) (lf 6644129827) (lf 1613893) (lf 208915598770268)) (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 96768365985928) (lf 15101206733) (lf 3277089)) (node (lf 30238650343447) (lf 35737416605713) (lf 139103053766813) (lf 3490133)) (node (lf 121506572230797) (lf 1531963) (lf 7449960491) (lf 11275395112))) (node (node (node (lf 11074117765) (lf 17047027752) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 118761216065732) (lf 3260675)) (node (node (lf 10805715081) (lf 138551351017536) (lf 10805715081) (lf 10805715081)) (lf 95669055742114) (lf 186923151409172) (lf 3391789)) (node (lf 7896026205551422750854) (lf 864788446778294416) (lf 53332690051105) (lf 3490145)) (node (lf 4228112407) (lf 35738356211743) (lf 130307497500845) (lf 1695879))) (node (node (node (lf 22541666164741) (lf 100067638165556) (lf 22541666164741) (lf 22541666164741)) (lf 99517413499013) (lf 1794253) (lf 3195149)) (node (node (lf 12013723795) (lf 14362001487) (lf 12013723795) (lf 12013723795)) (lf 792728653582860428) (lf 118211594469526) (lf 3391803)) (node (lf 7969714099905612644488) (lf 12282388627) (lf 15504023779) (lf 3482023)) (node (lf 53328528777241) (lf 140200551866551) (lf 974899) (lf 92369177608216)))) (node (node (node (node (lf 548883) (lf 102265050841116) (lf 548883) (lf 548883)) (lf 106113677861009) (lf 106115624206496) (lf 8389615723)) (node (node (lf 95118293049477) (lf 117659958689846) (lf 95118293049477) (lf 95118293049477)) (lf 26940786663461) (lf 8707854109071898083468) (lf 3490073)) (node (node (lf 86321931657363) (lf 126459138850916) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 8389402717) (lf 3342663)) (node (lf 981886983952621714) (lf 11437512784544503578646) (lf 843877) (lf 3391869))) (node (node (node (lf 2483101701) (lf 102265856147496) (lf 2483101701) (lf 2483101701)) (lf 15235063971) (lf 15369609413) (lf 16980476124)) (node (node (lf 1695903) (lf 12483231802) (lf 1695903) (lf 1695903)) (lf 32438613270563) (lf 1728595) (lf 3195173)) (node (lf 84023517438318590189256710) (lf 3288670225) (lf 139103053652125) (lf 3473751)) (node (lf 990879889489084564) (lf 105015911276699) (lf 8389501035) (lf 12080701492))) (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (lf 95119098552483) (lf 118761216049288) (lf 3326211)) (node (node (lf 14027071633) (lf 14362894422) (lf 14027071633) (lf 14027071633)) (lf 59926672416811) (lf 1761367) (lf 3375413)) (node (lf 18143619768329) (lf 3557187619) (lf 1585320401457250336) (lf 3391845)) (node (lf 10805829787) (lf 11732412989545260630046) (lf 1957999) (lf 15033491552))) (node (node (node (lf 84122371432581) (lf 13087703092) (lf 84122371432581) (lf 84122371432581)) (lf 8412490009117514285188) (lf 1679437) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 1695864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1062944631225090188) (lf 15101272217) (lf 3309887)) (node (lf 972865490711117960) (lf 1482805) (lf 7315693637) (lf 3539315)) (node (lf 35736342700049) (lf 140200551833759) (lf 811091) (lf 102264782405656)))) (node (node (node (node (lf 1204357) (lf 10469629980) (lf 1204357) (lf 1204357)) (lf 8265006124671624773784) (lf 565315) (lf 8255135803)) (node (node (lf 253969) (lf 12214796342) (lf 253969) (lf 253969)) (lf 26940786647049) (lf 909391) (lf 3277083)) (node (node (lf 99516339658901) (lf 15436021862) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 68725987057693) (lf 3260747)) (node (lf 10478164982626875818004) (lf 105015642841255) (lf 8121016361) (lf 3506557))) (node (node (node (lf 4630618117) (lf 11274936360) (lf 4630618117) (lf 4630618117)) (lf 1351717) (lf 1026932878448541828) (lf 2089150)) (node (node (lf 2214731789) (lf 13087801408) (lf 2214731789) (lf 2214731789)) (lf 58827831894059) (lf 6107619411) (lf 3408169)) (node (lf 118207768879251) (lf 106114751783081) (lf 1135028616763637916) (lf 3162463)) (node (lf 1302559) (lf 104466155454618) (lf 7315693613) (lf 12483354682))) (node (node (node (lf 188423) (lf 13892943916) (lf 188423) (lf 188423)) (lf 125905692565667) (lf 745551) (lf 3482023)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786243596) (lf 12618104419007622332438) (lf 3506485)) (node (lf 1261025489527685128) (lf 3691405331) (lf 123709823778976) (lf 3359083)) (node (lf 12819095707) (lf 140200686117051) (lf 139654017433774) (lf 15436144742))) (node (node (node (lf 11342520453) (lf 123157382692916) (lf 11342520453) (lf 11342520453)) (lf 30239724199971) (lf 6241755205) (lf 3326223)) (node (node (lf 29139004465171) (lf 2080975) (lf 29139004465171) (lf 29139004465171)) (lf 3288719399) (lf 6376087579) (lf 3408193)) (node (lf 50031738740763) (lf 1387137825643986964) (lf 129757741859012) (lf 3252619)) (node (lf 88521357631641) (lf 1581121) (lf 1859795) (lf 10201194520)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 2885984291) (lf 1614019) (lf 1711436586065690716)) (node (node (lf 385031) (lf 12482797626) (lf 385031) (lf 385031)) (lf 96768366002340) (lf 1712209) (lf 3522845)) (node (node (lf 810731505810817156) (lf 2080888) (lf 810731505810817156) (lf 810731505810817156)) (lf 3288719401) (lf 68725718491165) (lf 3244369)) (node (lf 88521223397517) (lf 104465887019158) (lf 991273) (lf 10201653272))) (node (node (node (lf 10000343173) (lf 125355600674856) (lf 10000343173) (lf 10000343173)) (lf 55528894275619) (lf 8486466157489704943750) (lf 3187075)) (node (node (lf 5436088337) (lf 123158187999296) (lf 5436088337) (lf 5436088337)) (lf 10994736881380318601250) (lf 981902380672499858) (lf 3244331)) (node (lf 118209782145171) (lf 106114751733905) (lf 105784551419033653416149022) (lf 3318163)) (node (lf 6375612447) (lf 35738356244535) (lf 68726792429613) (lf 1597447))) (node (node (node (lf 1237127) (lf 126455380754476) (lf 1237127) (lf 1237127)) (lf 125905692598437) (lf 876635) (lf 3211529)) (node (node (lf 10403094675) (lf 16912449603) (lf 10403094675) (lf 10403094675)) (lf 95119232770189) (lf 118761685926086) (lf 3424567)) (node (lf 119307817394327) (lf 12148170915) (lf 6778806307) (lf 3342703)) (node (lf 35736342749213) (lf 140200686117039) (lf 1657385143260282928) (lf 16912539772))) (node (node (node (lf 11342651529) (lf 138550545711156) (lf 11342651529) (lf 11342651529)) (lf 100617059377319) (lf 7315496973) (lf 3211543)) (node (node (lf 29138736029701) (lf 14362280022) (lf 29138736029701) (lf 29138736029701)) (lf 4228243495) (lf 120960977617050) (lf 3522881)) (node (lf 120407194837147) (lf 12148162724) (lf 1062975421309026468) (lf 3449251)) (node (lf 123705863954585) (lf 175926223028256) (lf 8121147495) (lf 126454038577176))))) (node (node (node (node (node (lf 548869) (lf 94568469331996) (lf 548869) (lf 548869)) (lf 106113677893777) (lf 106115624206496) (lf 7986667575)) (node (node (lf 95117487743109) (lf 13087719478) (lf 95117487743109) (lf 95117487743109)) (lf 6715398561535624495238) (lf 15906480325) (lf 3375385)) (node (node (lf 3557007381) (lf 15033368672) (lf 3557007381) (lf 3557007381)) (lf 16040468655) (lf 8389369947) (lf 3342661)) (node (lf 120409073901723) (lf 1499191) (lf 130857387704518) (lf 3219847))) (node (node (node (lf 1089541) (lf 94569274638376) (lf 1089541) (lf 1089541)) (lf 87650737709102135901454371) (lf 6778626117) (lf 16980476124)) (node (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 123709085556881) (lf 3326241)) (node (lf 47832447000599) (lf 4362477613) (lf 139103322218701) (lf 3539285)) (node (lf 121506572181645) (lf 11585104751532957909034) (lf 7181459499) (lf 11543085063))) (node (node (node (lf 13221601413) (lf 98967589650476) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 114362498449544) (lf 3285391)) (node (node (lf 11879456905) (lf 17047224384) (lf 11879456905) (lf 11879456905)) (lf 102266259734699) (lf 186922480205844) (lf 3440941)) (node (lf 1253401) (lf 1466419) (lf 53332689952801) (lf 3514795)) (node (lf 6375596055) (lf 34638576148527) (lf 139104127393965) (lf 14362001415))) (node (node (node (lf 22541666230281) (lf 102266661453876) (lf 22541666230281) (lf 22541666230281)) (lf 125906229502117) (lf 1794255) (lf 3244301)) (node (node (lf 14161207443) (lf 15033172047) (lf 14161207443) (lf 14161207443)) (lf 1062946280693907620) (lf 15101272279) (lf 3440955)) (node (lf 972865490711134356) (lf 12550824099) (lf 15369789603) (lf 3359091)) (node (lf 35736342732817) (lf 140200551866543) (lf 1007715) (lf 94568200896536)))) (node (node (node (node (lf 548899) (lf 105563585773596) (lf 548899) (lf 548899)) (lf 123705863905425) (lf 106115624206496) (lf 8389615707)) (node (node (lf 112710479093893) (lf 123157516910646) (lf 112710479093893) (lf 112710479093893)) (lf 22542605918217) (lf 663631) (lf 3522841)) (node (node (lf 99516071190675) (lf 15301804132) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 6510321693) (lf 3162443)) (node (lf 1286173) (lf 11437512780695877238806) (lf 8121016421) (lf 3416479))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 11476983971) (lf 13758931077) (lf 16980476124)) (node (node (lf 927837191354318982) (lf 138550948364346) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831877675) (lf 712787) (lf 3227941)) (node (lf 84023517546408279781031942) (lf 4362477585) (lf 1135030266232520908) (lf 3490135)) (node (lf 990879889489084556) (lf 105015911211163) (lf 7315742765) (lf 12214255623))) (node (node (node (lf 7231862348606289805445) (lf 11543273516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517145063587) (lf 647245) (lf 3350935)) (node (node (lf 14027202705) (lf 15033172035) (lf 14027202705) (lf 14027202705)) (lf 11068262641749675245580) (lf 12618104422856248672326) (lf 3391797)) (node (lf 10330320810210796666888) (lf 3557187603) (lf 1585320401323032608) (lf 3424613)) (node (lf 10805829783) (lf 106115691405495) (lf 13503516619794991923246) (lf 15301640199))) (node (node (node (lf 92918464454789) (lf 12080242740) (lf 92918464454789) (lf 92918464454789)) (lf 1368103) (lf 5436448837) (lf 3244303)) (node (node (lf 1220629) (lf 16912449615) (lf 1220629) (lf 1220629)) (lf 1062946280693858444) (lf 1794139) (lf 3326271)) (node (lf 1269787) (lf 29140480991253) (lf 6778560549) (lf 3162487)) (node (lf 53330676293657) (lf 7084410014100092207262) (lf 811059) (lf 105563317338136)))) (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 8265006124671490523280) (lf 581699) (lf 13946297033705294348346)) (node (node (lf 385041) (lf 138550679928886) (lf 385041) (lf 385041)) (lf 10920688686960707141640) (lf 1712335) (lf 3326235)) (node (node (lf 99516071190661) (lf 138553901154406) (lf 99516071190661) (lf 99516071190661)) (lf 1450033) (lf 8389369933) (lf 3293515)) (node (lf 10478164982626875817996) (lf 105015642841239) (lf 991333) (lf 3539325))) (node (node (node (lf 2483200005) (lf 13892911144) (lf 2483200005) (lf 2483200005)) (lf 29139809902627) (lf 1630279) (lf 17114710206)) (node (node (lf 2214731785) (lf 12885549120) (lf 2214731785) (lf 2214731785)) (lf 58827831861283) (lf 14698602707) (lf 3457321)) (node (lf 100615985504407) (lf 106114751766697) (lf 1135030266232406172) (lf 3211615)) (node (lf 2214846491) (lf 104466155389082) (lf 8389501005) (lf 12885426183))) (node (node (node (lf 319495) (lf 117659287601196) (lf 319495) (lf 319495)) (lf 125906229436579) (lf 876623) (lf 3514795)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 97318390292645) (lf 12618104422856248573974) (lf 3522869)) (node (lf 1261025489527668744) (lf 3959840803) (lf 123709555343520) (lf 3244399)) (node (lf 12819095703) (lf 106115691372719) (lf 7449747505) (lf 983047))) (node (node (node (lf 92919001391241) (lf 125356405981236) (lf 92919001391241) (lf 92919001391241)) (lf 88859811084653856798556166) (lf 7315497029) (lf 3358995)) (node (node (lf 3556941843) (lf 123159664394326) (lf 3556941843) (lf 3556941843)) (lf 4228259887) (lf 14832853203) (lf 3440961)) (node (lf 10404368998033204142098) (lf 1387137825643986964) (lf 129757741858980) (lf 3375481)) (node (lf 106113677910173) (lf 35738356162593) (lf 1859763) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 3422855203) (lf 1630403) (lf 208915598884972)) (node (node (lf 647199) (lf 13087752250) (lf 647199) (lf 647199)) (lf 792726454291169416) (lf 6510223437) (lf 3522847)) (node (node (lf 810733704834072708) (lf 17047715964) (lf 810733704834072708) (lf 810733704834072708)) (lf 4362477615) (lf 105181121531399715726917660) (lf 3375445)) (node (lf 121506840682651) (lf 100617260679318) (lf 1621361843396968488) (lf 10469212167))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 14027382981) (lf 3195139)) (node (node (lf 5436219409) (lf 125357211287616) (lf 5436219409) (lf 5436219409)) (lf 102816082665643) (lf 6241804309) (lf 3260715)) (node (lf 118209782210711) (lf 864788446912544936) (lf 12913153249393756454942) (lf 3342687)) (node (lf 2080595991) (lf 35738356244527) (lf 68726792233005) (lf 1105987))) (node (node (node (lf 1368199) (lf 11543707692) (lf 1368199) (lf 1368199)) (lf 99517145063557) (lf 12175328519692063703106) (lf 3227913)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 130303739125925) (lf 118761685926038) (lf 3506487)) (node (lf 119307280507017) (lf 12148170899) (lf 7181492323) (lf 3408241)) (node (lf 35736342749209) (lf 140200686117023) (lf 1007735) (lf 2080775))) (node (node (node (lf 1155085) (lf 17047126068) (lf 1155085) (lf 1155085)) (lf 127005338443943) (lf 14027432133) (lf 3227927)) (node (node (lf 1677893637) (lf 138552827412566) (lf 1677893637) (lf 1677893637)) (lf 7449600047) (lf 1810525) (lf 3547567)) (node (lf 102814874558611) (lf 12148162708) (lf 129757741613220) (lf 3473785)) (node (lf 123708011454623) (lf 1441187619047604256) (lf 8121147479) (lf 10201530392))))) (node (node (node (node (node (lf 155655) (lf 98966515908636) (lf 155655) (lf 155655)) (lf 123705863938193) (lf 12953567408) (lf 13798705064517816729654)) (node (node (lf 95118293082253) (lf 12214460470) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707295297670) (lf 15906611405) (lf 3408153)) (node (node (lf 3556941829) (lf 138553498501216) (lf 3556941829) (lf 3556941829)) (lf 11745452199) (lf 68725718605853) (lf 3211591)) (node (lf 120409073868947) (lf 11437260579116744491030) (lf 130857387704486) (lf 3342715))) (node (node (node (lf 872488965) (lf 98967321215016) (lf 872488965) (lf 872488965)) (lf 11208532131) (lf 6778560517) (lf 2072812)) (node (node (lf 1302663) (lf 125356808634426) (lf 1302663) (lf 1302663)) (lf 25841543503907) (lf 15101206673) (lf 3359011)) (node (lf 47832447049751) (lf 35737416572945) (lf 123709890863261) (lf 3359063)) (node (lf 720662262378037388) (lf 11585104751532957909018) (lf 109412288176133265261609002) (lf 11543830572))) (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 118760544960648) (lf 3293443)) (node (node (lf 14026940553) (lf 1597519) (lf 14026940553) (lf 14026940553)) (lf 102266259726498) (lf 1531274456344330260) (lf 3457325)) (node (lf 18143619768341) (lf 3691421747) (lf 1585320401457348688) (lf 3539297)) (node (lf 6375858207) (lf 34638576148511) (lf 130307430383788) (lf 14362402902))) (node (node (node (lf 9739988966106397196292) (lf 105565196386356) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125905692565637) (lf 1794243) (lf 3326221)) (node (node (lf 12013756563) (lf 15301640271) (lf 12013756563) (lf 12013756563)) (lf 8707655931444491223180) (lf 123709622509721) (lf 3522875)) (node (lf 972861642219094152) (lf 12550824083) (lf 15504007331) (lf 3391859)) (node (lf 53328528777233) (lf 140200551866527) (lf 1007699) (lf 98966247473176)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469531676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 12953452704) (lf 8389615675)) (node (node (lf 112711552966797) (lf 125356540198966) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663433) (lf 647239) (lf 3195163)) (node (node (lf 99516339626131) (lf 138553766936676) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 68725987057741) (lf 3195211)) (node (lf 15944730714125) (lf 11437512784544503480342) (lf 991335) (lf 3441021))) (node (node (node (lf 1409392645) (lf 11274838056) (lf 1409392645) (lf 1409392645)) (lf 12013854883) (lf 15369543813) (lf 2089198)) (node (node (lf 1187857) (lf 17047175226) (lf 1187857) (lf 1187857)) (lf 32438747488291) (lf 745555) (lf 3162407)) (node (lf 87421443301523) (lf 97318524526761) (lf 1008927827197264028) (lf 3539287)) (node (lf 990878240020267148) (lf 855786745484361882) (lf 68726792478765) (lf 12214919222))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (lf 125905424130211) (lf 630851) (lf 3416479)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068532859376786292772) (lf 12617996332616565440534) (lf 3424565)) (node (lf 1261025489527685140) (lf 3959873587) (lf 1013430876934635680) (lf 3457381)) (node (lf 12819112095) (lf 106115691405487) (lf 140203773452463) (lf 15301927012))) (node (node (node (lf 92919001325701) (lf 13893009460) (lf 92919001325701) (lf 92919001325701)) (lf 30239321546787) (lf 7315529805) (lf 3260687)) (node (node (lf 29138736029715) (lf 16913129596) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 6376104027) (lf 3350935)) (node (lf 32437673631771) (lf 169328347856932) (lf 59930162274341) (lf 3211639)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 679987) (lf 10201096216)))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 680003) (lf 2072701)) (node (node (lf 647185) (lf 17047142454) (lf 647185) (lf 647185)) (lf 97318121824393) (lf 1695943) (lf 3391773)) (node (node (lf 99516339626117) (lf 17047535718) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622125) (lf 6241755165) (lf 3342667)) (node (lf 10478164982626875768844) (lf 100617327796375) (lf 827433) (lf 3383707))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 55528088969251) (lf 12027736546106338197510) (lf 17114710206)) (node (node (lf 3288473609) (lf 13893107776) (lf 3288473609) (lf 3288473609)) (lf 10994520702001000833058) (lf 14430134419) (lf 3522857)) (node (lf 118208171548823) (lf 97318390276241) (lf 53332690034775) (lf 3244383)) (node (lf 2214846487) (lf 102816283967642) (lf 8389500973) (lf 12886007872))) (node (node (node (lf 581639) (lf 123156845821996) (lf 581639) (lf 581639)) (lf 99517413531813) (lf 745539) (lf 3547567)) (node (node (lf 82814444134824463330082835) (lf 983107) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390292621) (lf 119311441748119) (lf 3359031)) (node (lf 119307280507029) (lf 12282405043) (lf 1013430876934635680) (lf 3285391)) (node (lf 855771900802187414) (lf 106115691372703) (lf 892977) (lf 1106040))) (node (node (node (lf 10268844169) (lf 126455917625396) (lf 10268844169) (lf 10268844169)) (lf 100616656707747) (lf 5167947789) (lf 3227925)) (node (node (lf 29139004497941) (lf 125358687682646) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 14832853147) (lf 3473729)) (node (lf 10404369013426501148690) (lf 169328347742228) (lf 1062975421309026468) (lf 3408249)) (node (lf 123705863954589) (lf 1441187619047604256) (lf 1728691) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 10469965852) (lf 1597587) (lf 1597587)) (lf 6644080675) (lf 1728707) (lf 208915598884956)) (node (node (lf 647215) (lf 12482895930) (lf 647215) (lf 647215)) (lf 92919873962120) (lf 6510223377) (lf 3178785)) (node (lf 1237015) (lf 35737416605737) (lf 139103322218715) (lf 3391829)) (node (lf 86322065875085) (lf 104465886920854) (lf 7315742819) (lf 10470088732))) (node (node (node (lf 13221568645) (lf 11275272232) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 13356277897) (lf 3227907)) (node (node (lf 10805715085) (lf 126456722931776) (lf 10805715085) (lf 10805715085)) (lf 102815948431523) (lf 5570600981) (lf 3309867)) (node (lf 6715326495144419672198) (lf 797232803100295312) (lf 12913148743045081579550) (lf 3375457)) (node (lf 4228112411) (lf 35738356244511) (lf 139104127590605) (lf 1597575))) (node (node (node (lf 1630343) (lf 138550008840236) (lf 1630343) (lf 1630343)) (lf 125906229469349) (lf 1695949) (lf 3326217)) (node (node (lf 14161191059) (lf 2080835) (lf 14161191059) (lf 14161191059)) (lf 130303739125901) (lf 972895731106496662) (lf 3522871)) (node (lf 88520954912905) (lf 12550856883) (lf 6913024035) (lf 3441009)) (node (lf 53330676293663) (lf 105015911309487) (lf 974947) (lf 2080903))) (node (node (node (lf 9887797112474236461060) (lf 102266795671606) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875314855) (lf 14832771277) (lf 3277079)) (node (node (lf 3556974613) (lf 17047404630) (lf 3556974613) (lf 3556974613)) (lf 11879702699) (lf 6510321755) (lf 3178821)) (node (lf 120407060603027) (lf 99517749035156) (lf 1892455) (lf 3506553)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 8121147447) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeec48fc32507f1 0x248e2ca888e9243 0x24962ca858f1215 0x140e28185370a91) (w 0x144624e85110a99 0xb0a493c12509a5 0x7dc05649298452 0xeb4174492b840e)) (q (w 0x24be3c686cc925b 0x1e343bb49318eee 0x183c30e49338f16 0x24de32886ce926b) (w 0x117431f87730e21 0x3b41c04939801e 0x147c29284689277 0x24fe3c6871e927b))) (q (q (w 0x2506271811f0715 0xfdc4a1c6570df5 0xd1c1b843f78e4a 0x251e1a4836e928b) (w 0x18fa3a7c7630e9d 0x252600786418c82 0x28431e87850cd5 0x1dec37a494b801e)) (q (w 0xfec4a7c779129b 0x4c00e826a92a3 0x254e3cb86d684d7 0x12e42fc49558de2) (w 0x25664a9877492af 0x1bcc4adc78d0f15 0x257e1fd861f12bb 0x257a4b0c95d07f5)))) (q (q (q (w 0x8a4163495f83da 0xdc24b1c2ed05d2 0x195439149658692 0x25a649b878e92cf) (w 0x25ae1a4862106e2 0x1e024b6c24106dd 0x844056496f8cae 0x9141b7497183fa)) (q (w 0x25d611e836e92e7 0x19ce050864d0ce5 0x19624bbc08705d9 0x28403486690f06) (w 0x25ee3b285f092f3 0x187a4bec20d0159 0x259c369497f8a32 0x260e3cb87889303))) (q (q (w 0x26162f8861f0eca 0x18724c3c3d90c65 0x1e3434349898b52 0x1b524c6c6cd1317) (w 0x1484234498f8cae 0x74c27d49918a4e 0x1b6e3bd86da9327 0x161a4cac3630045)) (q (w 0x1dec3bc49978ac6 0x14340f485489333 0x1b7e32b86de9337 0x1d024cec6f30801) (w 0x15243c5899f8f1a 0x1d0e3a287429343 0x257420049a38df2 0x269e1dc8632934b))))) (q (q (q (q (w 0x5024d4c5650bf1 0x26ae1cc839d03aa 0x1c3a4d6c4870b91 0x28422e866b0f0a) (w 0x1b5c3cb8684935f 0x19e24d9c14f1363 0x97c14f46798f06 0x26de27488fa936b)) (q (w 0x26e6275820f02d1 0x1a4e34987570d79 0x1af644e87b30045 0x21623a6c77b0e99) (w 0x1704316489d84ae 0x26f649f87769377 0x1bca35cc7850d71 0x96c14e49bf925e))) (q (q (w 0x270e2e086269383 0x271619a82570531 0xdf24cfc99f0e3d 0x1b0a4e3c35d021a) (w 0x1e1434746c38f1a 0x272628684c88d1f 0x188a4e5c4390b11 0x12b426249cd8a32)) (q (w 0x111c23e8432939f 0x192434044338892 0x1a061e986328c93 0xdea4e8c35b06f5) (w 0x1e343a549d3849a 0x275619980ac8e97 0x1e44363c7630d8d 0x1a6e32b869a93af)))) (q (q (q (w 0xe724ecc27b0541 0x2b24edc27706c2 0x277e18189dd839e 0xe7a4f0c7450f25) (w 0x279613d89e387aa 0xe221e8c3d10159 0x1b4c1bb49e7868e 0x13144f4c7230caa)) (q (w 0x106c20e844693d7 0xdca4f7c02313db 0x95c15149f1868e 0x275c30e49f3866a) (w 0x160c31b49d785a6 0x27d62f3861e8b07 0x183c30f49f7898e 0x137a4fdc51913f3))) (q (q (w 0x193c4ce49fd8872 0x27fe1bb899d8d9a 0xa7a500c6331211 0x120c3124a0384fe) (w 0x158c2bc4a05890a 0x1a5e3c68696940f 0x20da504c25106f5 0x17ec2fe883d0872)) (q (w 0x9942e085749417 0x283e1288380941b 0xa7a508c5630ae5 0xc240564a13849e) (w 0xd9c1b28022942b 0x28664c08374942f 0x131250dc25b0545 0x9ec0564a1d9302)))))) (q (q (q (q (q (w 0x28861e6839a943f 0xa8a511c50b0a99 0x2b2512c2a1044e 0x1822513c3db07ba) (w 0xaf41da4a298bfa 0x17fc3044a2b815a 0x1bec4b78608945b 0x18a24b7c4010df7)) (q (w 0x168415d4a2f8a52 0x188a518c2cd05a6 0xf8c1cd4a338b76 0x28de27e8628946b) (w 0x285251cc32f0159 0x28561d983b7039e 0xccc2034a3b8396 0xf461e783d0947b))) (q (q (w 0xb8a326c64d0e2d 0x24c43044a3f865e 0x1822521c9f11483 0x80c0b14a458bc6) (w 0x292615f83b6948f 0xa62525c179076d 0x5e40564a4d8496 0x67c51f80ac949f)) (q (w 0xd844ca419f82f2 0x28fe3bb8608932b 0x18cc4624a518c9e 0x29561a48a1894a7) (w 0x231252bc5e10c11 0xf9c0564a5987c6 0x263c4f84a5b87ca 0xd241ba4a5d8e4a)))) (q (q (q (w 0x7ec0e78a0094bf 0x29862ff896e9403 0x1784327871f0989 0x193e200896f0de6) (w 0x1a62531c25f06fd 0xf7c1d846998caa 0xd3c1dd83a694cb 0x1c3e387845c94cf)) (q (w 0x138a534c5650ae9 0xaf45274a6b8872 0x299615e8a64949f 0x2b40bc83e10765) (w 0x17a430f4a6594ca 0x29be15f83b094db 0x2932523c4eb148d 0x1c8c4fb4a71866a))) (q (q (w 0x1b4c32886550f1e 0x1dec39046518d9e 0xff24fbc78f0cab 0x183c1dd861f12ba) (w 0xc3c18282a094e7 0x80410188ba94eb 0x21e4120890c94ef 0x29ee25684d094f3)) (q (w 0x84e10980a30429 0x187210ac77b0f1d 0xd241ba8a7d92d2 0x2a063c2863c94ff) (w 0x18ee31d870d08b9 0x10a438687830dfd 0x32418280ac9507 0x2a162c7881c860b))))) (q (q (q (q (w 0x2b24c1c9830dc1 0x12d426d4a87826a 0x9fc51688089513 0x206c40185630b12) (w 0x2a1654285950b36 0x207421c8a29102d 0x8a542ca850b1e 0x2b2545c26704a6)) (q (w 0x98414f4a8d8192 0x19bc3ab86e8951f 0x2a4e05083cb1523 0x103254ac35906f5) (w 0x11a254bc20b0676 0xf341d94a99890e 0x1e5c3934a9b86be 0x2a7607f83768e4f))) (q (q (w 0x1fc38687830cc1 0x1c3624e849f08ba 0xe3254fc5e50c39 0xfe2550c05300aa) (w 0x183c1dd861d12ba 0x2a9649883709547 0x2a9e19285b71545 0xe72554c5631395)) (q (w 0xec4ca4aab8272 0x4e41ce816502d2 0x7ee0fd897c932b 0x1a224bec34912e9) (w 0x10bc2bc494d929a 0x2abe3a2868a955b 0x7440c54ab18efe 0xc1c11682c683a3)))) (q (q (q (w 0x2ad604782ec9567 0x191622e86450e25 0xa62389c2770731 0x2a94304415982b2) (w 0x2ade07f84c4954b 0x245a55cc1390735 0xee41cc4abb8bf6 0x2afe1928400957b)) (q (w 0x53a070c0e103a1 0x150c0a741d183da 0x2b0e09c84de9583 0x11724c5c98b0e3d) (w 0x17fc44b47118e22 0x2b1e09d839c958b 0xe024d1c9a30a99 0x97c1bd4ac984ca))) (q (q (w 0x2b3613f83989597 0x1ad2567c2ff0589 0x26340aa46538ca6 0x19ae33580a08d6b) (w 0x1a2232bc6570d19 0x16c430e46898ef6 0x2b464f0868a931b 0x2b2569c1e30a99)) (q (w 0xe2a56ac3390662 0x26aa56bc1250c0a 0x27dc26149ab84ee 0x2b6e2f784c295b3) (w 0x1b3438f8add86e6 0x2b861a3836e95bf 0x11a2571c5e70985 0x2b5a572c4391512))))))) (q (q (q (q (q (q (w 0x142c261495592aa 0x15742af893895cf 0x157e03d84468abb 0x2ba6088810b0045) (w 0xdcc03082330531 0x3fc0aa4aeb82aa 0x2b9c4fb861e95db 0x2bbe25b80ea93ef)) (q (w 0x22ba578c9510c11 0x16544884af393f2 0x2946528878a95eb 0xe741cd830d13b9) (w 0x1d143698370861b 0x24f4314468b8d16 0x210a49ec8e111e6 0xd1c1c649dd8b36))) (q (q (w 0x1a2e345815495ef 0x2be60a9894d0801 0xe0257dc26d0741 0x3fc3454afd86b2) (w 0x2bfe38b845c8d17 0x183c580c5130c3d 0x41456d8aa49607 0x18243bb878d0e3e)) (q (w 0x2c1e4c084c2960b 0xcd42034b0986e2 0x26f64de84c09617 0xa8232ec7730cb9) (w 0x2c3e13f8b0d80f6 0x188a588c2f30711 0x1dcc3814b138a16 0x1e0c31c800e8e07)))) (q (q (q (w 0x21c0ff81b0962b 0x12cc29b84cc962f 0x2c6603c82a08967 0x8c258dc17d0355) (w 0xafc1714b1d857e 0x18ca590c24b163f 0x29445364b2387c6 0x85430f4b258bc6)) (q (w 0xdc42ee82158d9e 0x2a92593cb25154a 0x187a594c5ef0bc2 0x8541b84b2b94a2) (w 0x178c2f08b08842b 0x2cbe07f8b26965b 0x9fc5544b3189fa 0x2a3e0398a8e9667))) (q (q (w 0x14c259ac27f073d 0x103a298c53508c6 0x166c41c45358676 0x18242ee861e966f) (w 0x1e343bd87770f1e 0x25d4366c6cd0d9e 0x1b341b74b39964a 0x173c2c346cd964a)) (q (w 0x14b259dc27d164b 0x134a59ec46108ce 0x13f43664b3f895a 0x2d0e03d829e9683) (w 0x248a5a2c92504fe 0x1e343bb8b45145a 0x16dc41d86230f16 0x248e12282331672))))) (q (q (q (q (w 0x187c5a2c5e70981 0x1e343c7871f168f 0x2d263bc87770ef6 0x278639189e10c45) (w 0x13025a5c5b70c45 0x1dec3908b4d94ae 0x2d242db86230f1e 0x8cc491857d0846)) (q (w 0xb244d684fd1682 0x108c5a649238c2e 0x8cc12287f90afa 0x1c843c5878d0eee) (w 0x1fea390c78f0ef6 0x1c843664b419666 0x2cc449185b70c46 0x185c16489ad09fa))) (q (q (w 0x248e03a80ce8e43 0x26b6304893313f1 0x1dd2598ca510c45 0x289c3194b4d8e4e) (w 0x26525a8c4a7169f 0x17ec45c88bf04fe 0x26563db88b30bfa 0x15525a9c13902d1)) (q (w 0xfac0564b55894e 0xcec4ea4b5787d2 0x2d664c387ec93ab 0x200a5adc59b1059) (w 0x25d25aec8311322 0x166c4144b5f868e 0x2d465a8855496c3 0xf561eb83d50159)))) (q (q (q (w 0x2d8e241847f0885 0x2b96275843915ca 0x2d8c29684f509b5 0x4725b1c4e90872) (w 0x83c2984b65808e 0x4d450f4b678402 0x130a50fc39b0732 0x163c45f4b69895a)) (q (w 0x2b965728b6296d7 0x15de12d85630aed 0x22f45b6c25b140d 0x12b426084230b2a) (w 0x13f430b8ae51172 0x1c8442588b71166 0x1ddc3c6871f16d6 0x2b9644085ff0c12))) (q (q (w 0x22f430d85a90af9 0x8cc2b685e70846 0x3fc4f884c30992 0x1b5438f8ae50fda) (w 0x1dec37e878d0f1e 0x18243bc87810eee 0x15b644085ff09fa 0x186a572c13309b9)) (q (w 0x26f43044b6b8bce 0x256430449bd895a 0x2dbe21c84da92b3 0xe322b6c56d16b5) (w 0x13945a84b71823e 0x2dce0c6853296a3 0x1643cf8a470f35 0x21c2994a4780b6)))))) (q (q (q (q (q (w 0x22ba5bac0cf0912 0x202a5bbc7df07a2 0x69a5bcc79f07a2 0x17fc4454b7b810e) (w 0x11942964b7d8bfa 0x13dc1d94b7f88be 0x69c0458a169703 0xba25c1c4f71702)) (q (w 0x12240d38b85949e 0x2cf42988b830a5a 0x121c2964b8796fe 0x2cf42988b83170e) (w 0x2e1e1e988609707 0x179c17685a90c35 0x69456f84c30466 0x1dec3c784fd01da))) (q (q (w 0x1ddc3c6871f0ef2 0x6740fa8a2a834b 0x28ae2988b7f1706 0x16a42b7857d114d) (w 0x8cc2f384230c36 0x3fc52184c30992 0x69451587eb10fe 0x1e343c7871f13f2)) (q (w 0x18243bc87770ef6 0x28ae30b853109fa 0x18225c1c2050809 0x185c29881a5834a) (w 0x22442748b6e9713 0x2e242ff85fb16fa 0x14b427a84f7034e 0x1dc04380cf08fe)))) (q (q (q (w 0x185c2988b670672 0x1e3c4fc8b769713 0x2b1430487790ef6 0x185c5bf84fd144e) (w 0x2e361e987de9717 0x1dec3c789f90f66 0x2e2c3d78a2d0ef2 0x19ba5c5cb8909fa)) (q (w 0x2a44050466f8eae 0xc6e18d832b0792 0x2e2c195cb670815 0x69a1e4c56d0c2e) (w 0xed415f82d715d2 0x166c4154a9182f2 0x14c40568a9115d3 0x27e430b8b7f167a))) (q (q (w 0x18243bc877b0f1e 0x166c3d14a9189fa 0x2d82548ca91171f 0xcd41988a910bfe) (w 0x2d9c5c58b890792 0x20921e4c6170ada 0x2e1c2044a918b36 0x1dec3c789f91092)) (q (w 0x211c2ff86090ef2 0x15b427e8b670792 0x258a1e4c6170e42 0x13dc2968487125a) (w 0xce404381a5034e 0x185c29880a5040a 0x1ecc51388ae92c7 0x2e341e847b393f2))))) (q (q (q (q (w 0x2dfc27e89630f66 0x1de43bd878f0c2e 0xce45c147b38c12 0x1f3a4b1c6170a62) (w 0x1744e08b838b2a 0x1ecc20449c180b2 0x28ae3d98a2a970f 0x258c51589c1171d)) (q (w 0x2e3c05649c18f66 0x7d44e083350662 0x14c43d98963170e 0x1fa23d9c61716fe) (w 0x13f43d985ff165e 0x16d4541845c8f67 0xe430d856f0b56 0x130c26485e7095e))) (q (q (w 0x1dec3c6878f0e3e 0x3fc3bc87771486 0x211c3f285ff145a 0xf243d9884d10a2) (w 0xf26390856d09fa 0x1ece2758b6716a9 0x2dda4b1c4950aa9 0x13ac5b38963144e)) (q (w 0x1e3c4fc86170f66 0x13f430487790ef6 0x117c23285329383 0x27040d28a4688bf) (w 0x69627e8b05028a 0x2c140d2845f16f1 0x1de43bd878f13f2 0x185c3d984fd0c12)))) (q (q (q (w 0xf4c47983d0834b 0x1ece21c84e088cb 0x11a2355c7850d55 0x2bca3e1c7bf0f86) (w 0xd1c43f49c189fa 0x2a14082837112ca 0x1e3437e87770daa 0xf444e0878b0f2a)) (q (w 0x270630b845f144e 0x2592195c6170655 0x1ddc36a8a85020a 0x1e2c3ca878d0dfa) (w 0x694195478b93f2 0x16c02c89b8834b 0x26e62cd88368657 0x13823dfc7bf1321))) (q (q (w 0x166c5ae4a2b826e 0x69419a8963031a 0x258e30b8b6709d6 0x852195c32b1381) (w 0x18cc4ee4215820a 0xce44b1832b066a 0x22245a841a5834a 0x17fc5be8ac50f5e)) (q (w 0x185c5b381a50657 0x214c4278990834b 0x258c582880492c7 0x185c5b3832b034a) (w 0x1e3c57941a589fa 0x289c30487790ef6 0x27062cd883492c7 0xfc605280a307e1)))))))) (q (q (q (q (q (q (q (w 0x46a521c209081d 0x26440d3801f002e 0xf440bc83b505ae 0xce41988209015a) (w 0xf444b1840887a3 0x270419c820906d6 0x27043df84fd066a 0x206a1e8ca43066a)) (q (w 0x186c2d485b10afa 0x132411985e70846 0x1e3c38f8adf0986 0x1f843bd878d01fe) (w 0x182458287790eee 0xf4627e83d10f7f 0xcac10a82091011 0x13f42f185dd0bfe))) (q (q (w 0x214c4c887be8657 0x69419583d1109e 0x1c8427e856d0792 0x19a43c1869e834b) (w 0x13dc0d3432b8142 0xf4634088228793 0x17e22b6c105164d 0xf45ba469f845e)) (q (w 0x31402647bf85da 0x120c23f87bf05aa 0x68c0be852d0046 0xafc54c819d0342) (w 0xec41d98a651702 0xd7c5bf8b3d07c6 0x68615f8022833b 0x6943db819d1189)))) (q (q (q (w 0xd7c532419d8c2e 0x22fc5b187ec85ab 0x17f42fd80ff1172 0x13f430b89ad164e) (w 0xdca0cec19d1132 0x178c2f087bf960e 0x2b7c3c687770c12 0x2a624e0c0ff12c7)) (q (w 0x8cc0d382ed09ee 0x21c59386cd01da 0x2cf427e83d5040a 0x1f8a366c61716fe) (w 0x1b342034a478b36 0xe7a366c19d034a 0x16c02e87df07b2 0x1b360ce81a50d9a))) (q (q (w 0x2b41ea81f50811 0xce4198861716fe 0x6743668335171e 0x2ccc416419d834a) (w 0x22f42cd88bf1172 0x26b42ca858f0bfa 0x265427388b88d9b 0x1ec0b549958bfa)) (q (w 0x2a665ab88c49507 0x67445988b71321 0x1f7c47983d49323 0xce42048adf87b2) (w 0x290e1048a4315e7 0x264259ec13909c1 0x6760d2819d1486 0x8524c8ca590349))))) (q (q (q (q (w 0x264444c83490c1e 0x26460ce880d09fa 0x294a521cad90c3d 0x1e2c45749919322) (w 0x294e27e83d9079a 0x2b6602d805d0741 0x102a597cb2f1001 0xba415e8ad912e2)) (q (w 0x2e0429984870912 0x185c22f853106be 0x15b4405445f94a6 0x13f422f85318f16) (w 0x14ce56d837088bf 0x1bf43c686d50e3e 0x2bca529c7810eee 0x117e30b845f16ce))) (q (q (w 0x117c27e8681165d 0x4f609e839a88bf 0x6744c8845f0a61 0x75a0cec1a509fa) (w 0x261c430445f826a 0x1c840d2819d1096 0x69652d88c4833b 0x6c40c0808f08d1)) (q (w 0x193436045318356 0xbdc2d082b908ba 0xe941b7861d0436 0xeb4171464d8c1e) (w 0x21c0d243ad835a 0x7fc0d246c1875a 0x3b411989f08e43 0x6940438b17075a)))) (q (q (q (w 0x18243c086fd0daa 0x17fc3db88b7033a 0x26462858a77034b 0x1e3c36a864d0711) (w 0x1dec37e86d70dc2 0x1de43c088990f2e 0x145430489910eea 0x22d445882c90a0a)) (q (w 0x19361dc83470bfe 0x1edc45b87210349 0x6944d68898834b 0x69644085ff0c9a) (w 0x5d400786410d21 0x3540de81070c83 0xe9c4b2836f0436 0x1b8436a838b074a))) (q (q (w 0x1e043cb86fd0dae 0x86e30783470eea 0xb5c0458a17076d 0x19360e781d3035a) (w 0x2d6a390c5c308d1 0x19340568991866e 0x1edc45b88b30c9b 0x142c4d64ad98606)) (q (w 0x26b4282821a95b7 0x2b6444c85ff0c12 0x220445887b5033a 0x6960d283b9031a) (w 0x3aa56cc4230981 0x5e4085812f0972 0x285c056802308d2 0x2ad404582bd057e)))))) (q (q (q (q (q (w 0x14c2075c2ed05ca 0x21c075453181da 0x8cc58f40eb85da 0x42c08889f10046) (w 0x2bce0438b1701da 0x293e0d68a4f05c5 0xb7c58fca170761 0x3ac5278b2f8116)) (q (w 0x6745208af296a3 0x2bce2ff87b71166 0x1bf436a853106e5 0x2d4411986090f02) (w 0x22dc459819d15e6 0x14c61a385ff0f6e 0xba408581110341 0x6b20d0c087162e))) (q (q (w 0xb6c58f4af3970a 0x3ac0d08af30116 0x8c50b8a6e81d7 0x22fa0d0c10b0222) (w 0x16342fa882d1676 0x22f41d888c50b32 0x66c0be82e31516 0x7cc05682bd076a)) (q (w 0x22dc459853103fe 0x3d44a5419b8f6e 0x192c37787488a63 0x16ac2b0c00f0ac2) (w 0x18741b7821f0aba 0x1d943c786d50be2 0x12f43cb877b0dfa 0x141428a810701ea)))) (q (q (q (w 0x16543ba87790f02 0x17fc30489ad154a 0x22c445a860f068e 0x66e0cd88990f6a) (w 0xf1c2d281750751 0x141428a821b08ba 0x183c3ba87970dc2 0x1a4432586ef0e2e)) (q (w 0x87c007863f0ee6 0x3d4083834706de 0x1e0437e86d512ca 0x6860d081b08437) (w 0x15763db88b3033a 0x18fe16b808b163d 0x2b4348c32f16b5 0x18fc2ae80c903e6))) (q (q (w 0x22cc45b87b70336 0x15763cb897a8337 0x26b43ba84bd0436 0xd1c2ff8609154a) (w 0x22c43da821b8c1e 0x6940cd8899116a 0x1b020cdc18d1102 0x1bf436a89f10466)) (q (w 0x22dc0ce86090f02 0x1fb407f85ff0f6e 0xa34575882c834b 0xe2457689f104da) (w 0x1bf436b868d0daa 0x17fc3ba87810f2e 0x76451680ff068e 0x6961dc87ed034a))))) (q (q (q (q (w 0x6740d283030c99 0x6963db88b71166 0x285c181c17d0765 0xbb415f808b0046) (w 0x1204067464d85ca 0x5f408d84690076 0x293c0d881ad0302 0x142c5b58ae68d1b)) (q (w 0x1a3415e892b1176 0x19342d48b2f05c6 0x1b5438f89f10466 0x1dec37e878d0f1e) (w 0x18243bc87810eee 0x22dc459819d06d6 0x1fb407f85ff0f6e 0x20b419b819e8d83))) (q (q (w 0xb6439088bd0482 0x6043db88b71166 0x11a4066848a833f 0x67c17582bd015a) (w 0x1e0437e86d513e2 0x46c02380490c12 0x6b40bc818102fa 0x22dc459836b0362)) (q (w 0x20b20cfc5ff0f6e 0x1c8419788bd0482 0xed40e58181015a 0x1edc45b88b305b2) (w 0x15f445e46d78192 0x142c26484230b2a 0xbac15e892b1176 0x1c7c4f882330dae)))) (q (q (q (w 0x1ddc37e878d0daa 0x3fc2ff86090f02 0x22cc45b87b70c7e 0x694360863f033e) (w 0x3fc3db88b3033a 0x86c44c419f8fda 0x1ed40c6819b033e 0x66e44088b51162)) (q (w 0x22f42be825b16b5 0x19442d4856b0846 0x1dec3c785190c46 0x4141a383710d9e) (w 0x66e440819b101a 0x3ae0758b2f0341 0x3ac0cfca590335 0x1edc45b88b3033a))) (q (q (w 0x69628c856c81d7 0x3ae075821b901a 0x1edc45b81ff14c9 0x3ac0cd821b06be) (w 0x66c28586cc81d7 0x166c4ca882c8adb 0x1822366caa50d83 0x1b8c3c687770d82)) (q (w 0x3b40d4816d074e 0x226404383490d9a 0x22dc0ce8a990772 0x22ec307819b0f6e) (w 0x1b0607588990ada 0xdbc10f859f1271 0x1e3c36a85f10c3a 0x1e5c3bd86fd0eca))))))) (q (q (q (q (q (q (w 0x18243ba87790f02 0xe822cfc60f0692 0x137427085f70b06 0x22e445f813909ce) (w 0x160e2fe85fb118a 0x41c07a84bd0b3d 0x14542828349154a 0x26b445a88b10f6a)) (q (w 0x66c36085838b06 0x3ac44c856d1176 0x203428c878a8b3f 0x3ac44c859f0d83) (w 0x18e43c186a88b3f 0x1b0231cc00f0492 0x22642cf856d14ee 0x5f408d40eb81d6))) (q (q (w 0x167e0d881ad008e 0xf840568087075a 0x96c41643ad87be 0x15ac2cd82e7117a) (w 0x2adc04382a50b52 0x1c8c5ab83a50c3a 0x1d1446286e10f1e 0x1b4c2f087970ef6)) (q (w 0x259455286cb0d9e 0xeb444c83490c1e 0x1edc45b819d06d6 0x3ac3f680ff0336) (w 0x146459342e78772 0x2cbc34643ad81fe 0x6041d743e18c9a 0x167c04782db08d2)))) (q (q (q (w 0xe6a1d7c35f07c2 0x284445e43e18276 0x2adc2d484230ad6 0x22fc3c787230c3a) (w 0x17842fd877b0e8a 0x259455286cf0da6 0xebc44c83490c1e 0xdac1d6880d05ce)) (q (w 0x1edc45b88b3033a 0x3ac3f680ff0336 0x22ec1038a9885cf 0x22dc0cf88990ada) (w 0x2034173819b0f6e 0x67e07587ed075a 0x121402680c314c9 0x5f40cc84690046))) (q (q (w 0xb8c15f83b30302 0x2704119864d165e 0xb9c3db88b71166 0xeb4406819f06be) (w 0x6660cd80eb0fda 0x142c45d820714c9 0x1edc45b835f0332 0xeb440682e70336)) (q (w 0x18da0ccc0eb0fda 0x24ac46288bf0b9e 0x15b455288bb0bf6 0x67c0cc88990692) (w 0x1edc45b83ad101a 0xb9c07587ed01fe 0x23144c88b5681d7 0x3ac0cd87b7116e))))) (q (q (q (q (w 0x67e2b282308333 0x22cc0cc863f0341 0x6863db80eb033a 0x33424582d90761) (w 0x68408d804905aa 0x5f40d8835f06d6 0x18fc0d6818108d2 0x22dc0ce87b701d6)) (q (w 0x46e459819b0332 0x2a2c0d680db0361 0x15ac45e857d05c2 0x187426285a90846) (w 0x1dec3a2878f0e46 0x2a9436786d30bc2 0x160c3f680ff06e2 0x22cc0ce856d1176))) (q (q (w 0x664075819b0f6e 0x46c44c860f0692 0x3244ef411b8436 0x68606482d48333) (w 0x15b445d86911255 0x1edc45b81a11132 0x86c08d80eb0336 0x46e285896281d7)) (q (w 0x1b820cdc5951075 0x1bf437341a18f2e 0x183c528861c8437 0x3ae20780ea85b3) (w 0xb862858a510c35 0xa62173c07514e1 0xb1c17143ad80da 0x122e31e800e875f)))) (q (q (q (w 0x2522189c27d0625 0x15b61a6834b047e 0x19ea10ac5190429 0x2822c1c00f1502) (w 0x10e42af459f8cde 0x12b409284d08abf 0x18fe21c85848c7b 0xb0a326cae30c3d)) (q (w 0x107421d430b8616 0x174e24c85d28877 0xa1a25dc41f0975 0x174142428780ba) (w 0x174624c85d0850b 0x50a09fc05b027d 0x16c0a0414380b6 0x125624a84a88283))) (q (q (w 0xc12254c35b1411 0xf8c31b43058932 0x4ae029812a8cdf 0x1282096c0530259) (w 0x15c21b44a1891a 0x19e0288066886f 0x14f2034c05100d1 0x124429d453d8922)) (q (w 0x14fe248853e8a77 0x10a2249c4930b99 0x15413a44298826 0x4a6029812884eb) (w 0x25e22e6c07b1369 0x27b4219468d80a2 0x2ae0558a3a8867 0xc6a348c48d0e19)))))) (q (q (q (q (q (w 0x192c007431b8652 0x190e321800e8c97 0x282007c647001d 0x19a405046478cda) (w 0x28633880a08cd3 0x72206bc67501ad 0x1a9c11241c98d3a 0x117638a845c844b)) (q (w 0x17c22d3c7530b4d 0x1da42f8466d8ece 0x17c63b585f08ce3 0x181a33ac76f0c0d) (w 0x1dc4303469d8eda 0x18563c386148c0f 0x89206bc79701ad 0x1e5c2d342258f2e))) (q (q (w 0x1a9e3b187608b4f 0x1b8a360c7450e59 0x1e3433646cd8f1a 0x19c63bd86708cdb) (w 0x1ada364c6fd0d91 0x1bf40e446b78dfa 0x1b3e3c187328393 0x19a2357c7830d5d)) (q (w 0x1e0c34e46698f06 0x198e3c286628d3b 0x122a36ac7850e01 0x1e14387448b8f0a) (w 0x1b863b987088daf 0x19f233bc7730ced 0x1dcc356467d8ee6 0x1ac63b986b08d5b)))) (q (q (q (w 0x190a303c7730c0d 0x1cec00746438eae 0x28639d80a0801f 0x197a22ec73b08b9) (w 0x1bbc333465f8dde 0x1a0e37786828ccf 0x1a9234ac6ef0d29 0x1bbc37646a58dde)) (q (w 0x192e377864a8dc7 0x8a210c4210045 0x1184011441b8836 0x107e20f802288c3) (w 0x8a208c4110045 0x119c011441d883a 0x1b9e3dd802288cf 0x8a376c8c70045))) (q (q (w 0x20c401146ef909e 0x1c0647080228dfb 0x8a384c8d30045 0x2354011470d9022) (w 0x1c5646580228e1f 0x8a38bc86b0045 0x2214011471f9166 0x1c8e46c80228e43)) (q (w 0x8a396c7f10045 0x233c011473391ba 0x7e00f84688047 0x11a200bc01708d1) (w 0x105421b40218042 0x125c21d4437891e 0x10463de84108877 0x1b9a20ec05f0839))))) (q (q (q (q (w 0x1f04376404f809e 0x125e3d386ee88d3 0x1c02373c7a30df9 0x1f3c38446ed8fbe) (w 0x1bf63cf870c8ddf 0x1c52380c7d30e1d 0x1eac38b47098f8e 0x1c3e3db871e8e1b)) (q (w 0x1c8a38ac7af0e41 0x1e6c39647178fae 0x1c863ed87328e3f 0x18f2011c7cb0045) (w 0x29c055463d8c0a 0x2ae3078a7e814f 0xeda391c18708cd 0x1cb6233872306ce))) (q (q (w 0xeda399c3470715 0x1cb627b872d06ca 0x141c28d860b0e21 0x157239dc6230c3a) (w 0x15642ae47458ab6 0xd7c1f183b08e93 0x1c8e39183b28ea7 0x1d5e1a5834d1291)) (q (w 0x1d861b3836508cd 0xdc43b1c92f0db1 0x10323b2c3470e66 0xcdc14c4767866a) (w 0x4d41ef80ad00ea 0x92c13b839d0732 0x11a44a5476986be 0x19cc39e476b8822)))) (q (q (q (w 0xe3408f81648edb 0x16ac4d7476f84da 0x28c19f4771863a 0x1b7436084d2867f) (w 0x8400f87168ee7 0x8400f86fc8ef3 0x8400f86bc8ef7 0x1e1618f83f88f07)) (q (w 0x125a3c3c5f309b5 0x62a3c5c01f0042 0x1e360d881ad021e 0xdf23cbc49d135d) (w 0x6c23cdc35d021e 0xca41fc479f822e 0x5d434982b88f47 0x1a4e07f83708573))) (q (q (w 0x1e9e08b810f0e2d 0x24623d5c5971219 0x5c38747b78c52 0x1c323ddc021003e) (w 0x1ef6010801f002e 0x1e2a3e7c4b10985 0x124c2ed478b802e 0x12c409080d68fe3)) (q (w 0x204603e81b081af 0x1de23b1c76306e5 0x5c3c14779802e 0x191c37084368f07) (w 0x213e24d85529063 0x21ae27f850915fd 0x16142c4830f0ba5 0x22161ab837a8ba7))))))))) (q (q (q (q (q (q (q (q (w 0x15d2459c2691559 0x3942fc48c78ac6 0x3e428684c281cb 0x1a1639386849197) (w 0x8400b801f0e29 0x78440c48cf9112 0x3640a048d383da 0xe641ce81d50283)) (q (w 0x1ef643787bc91ab 0x8f44ff486f8b7e 0x23764df83fa91b3 0x542470c99d12c9) (w 0x1dea4b1c05300a2 0x26fc1fc477b802e 0x1eee45b87ba92f3 0x198245bc597111d))) (q (q (w 0xb3c03f82ad0c76 0x26fc1b7497b85a6 0x265627284da9323 0x244a4cec42b0ae5) (w 0x13fc26149ad8b22 0x261c48d49b5895e 0x1a4a4f6c89313bf 0x7c37349ff8692)) (q (w 0xe0a504c0170042 0x20d45044a1784c6 0x28263148840906b 0x28ee20b84190ab9) (w 0x12b425885830259 0x12bc27784c2949f 0x21844dd891089df 0xc641de83f894a3)))) (q (q (q (w 0x7741df83fa94b3 0x105c20984c494cb 0x130c239851c94e3 0x1ce429d84ad139e) (w 0x13bc334859f0e62 0x130c23984c489df 0x152a29dc6d70a3b 0x10a2398c48d0922)) (q (w 0x192c37f83550e8a 0x17e21aacaff0c76 0x10a23a2c41f0842 0xd5c1be4a778e06) (w 0x14c028815294ff 0x28ec1a788829503 0x43c08b871e9517 0x2bae0f483fa9533))) (q (q (w 0x5520f3c1e70a99 0x2bea579c06503d6 0x1d5c3884afb8772 0x2cbe2ff8862963f) (w 0x2d461dc863311e1 0x154253dc5fd14f5 0x7b41fd4b5589ca 0x5c00f872096bb)) (q (w 0xe6a477c8ef0042 0xf1c1c54b6387b2 0x1bfc367853e878f 0x2d9e045804c8d9f) (w 0x1844309851d15fd 0x11ec03f46138bce 0x191a5b5c2cf059a 0x166c3db4b7583d6))))) (q (q (q (q (w 0x2dde25a85f88f6f 0x20a24a7c94f07f1 0x28225bcc5ff130e 0x1f344d747b78f6e) (w 0x26ba504c8e711a2 0x214642887a5109a 0x2dfe4b18a71135d 0x1302550caa10f59)) (q (w 0x1c525c2c4170826 0x12442a34b8786ba 0x16d430d4b89891a 0x45c0114b8b8a2a) (w 0xe9a5c6c819021e 0x7ac2004b8f837a 0x26ba5c9c3271723 0x122a5cac7dd11be))) (q (q (w 0x2e663358b97846a 0x26ba5cdc26506f5 0x25225cec79d101e 0xf1a5cfc7110ab6) (w 0xe9a1e3c34f0246 0x2e861df83fb036a 0x2e8e0db81c50a91 0x1c0640e810f0e01)) (q (w 0x13225d2c50b1655 0x17e25d3c78f0caa 0x257a5d4c4b906ba 0x3b4262495f8a16) (w 0xd741ad87169757 0x2ebe1ab837e975b 0x2e9e2858ba70c35 0x27f25d8c10f0701)))) (q (q (q (w 0x1c524fec13b096e 0x1c025d9c809022e 0x125a380c81d022e 0x1b0436e481d84d2) (w 0x1a5634a8afe976b 0xe941d385a102ea 0x2ee61d380d5176f 0x16145ddc30f0509)) (q (w 0x25a44fc4bbd8b12 0x18744b4836e977f 0x2f0e2d882411783 0x188a5e2c35d06f9) (w 0xd4c24549a5934a 0xd8c20d4bc786a2 0xa0c5434bc986c2 0x2a1e1ea83990736))) (q (q (w 0x19aa5e5c0e30285 0x65c0df80810cc6 0x28741b94bcd8326 0x2e6611f8b98943b) (w 0x213a510c35f1441 0x95c54a484f89fa 0x2f4611682c2979f 0x2ed656b8bb50c79)) (q (w 0x29ba181c3670605 0xb450e4a6f86ca 0x91c1b94bd38056 0xdcc01c8ab697ab) (w 0x554343892f127e 0x2f425ebc0fb17a6 0x26fc4ff4bd1860e 0x7b43454bd987f6)))))) (q (q (q (q (q (w 0x2b9c4c0837097b7 0x70c33f812a97bb 0x2f7e1c683890c86 0xf0c5f0c1df07f5) (w 0x21fc307889497c7 0xbe017808097cb 0x1622040c25f0705 0x22843c14be78ac6)) (q (w 0x97412686bc97d3 0x2fb6241857c97d7 0x26aa5f7c1e3029d 0x262c0a749ab86b6) (w 0x1d925f8c1e10986 0xc442e84bf381fe 0x13525fac6330c5e 0x26c40a84bf78a8a))) (q (q (w 0x14ac3c149b1871a 0x14d23c1c8a10a46 0x28dc5b448a1840a 0x18cc1f485d097f3) (w 0x121c3144bfb8c5e 0x2ffe31385c717fb 0xdc24b6c34712d9 0x7a40828401137e)) (q (w 0x1e5e24f87969803 0x231a601c11306f9 0x12b42664c0584b6 0x267e4cf84c0980f) (w 0x50a602c5c11809 0x1fa604c16b01b2 0xdea605c6690cc2 0x26cc3994c0d84ae)))) (q (q (q (w 0x303e11983809367 0x30461b082810741 0xeba609c0d30251 0xa7a1d7c2590116) (w 0xa7a01fc03f0096 0x187a60ac03b008e 0x3fc57349a19342 0x142c4fb4c17895a)) (q (w 0x15b41b849f7895a 0x182c30e456d86ee 0xc743b889af1833 0x30662d58c189837) (w 0x15cc119842313d5 0x2c1a4f5c563118e 0x29b430f86930bce 0x19542994b0781fe))) (q (q (w 0x2c1c3ca878f131e 0x30762858b0781fe 0x122c3ab80ef06e1 0x1d5a077c66b0c8e) (w 0x3ee1bb836f01f6 0xe7235ac6b506ed 0x14dc4d74c1f823e 0x256c39445378a72)) (q (w 0xc9c0f784009843 0xf040f789ae9847 0x30961fc840117c6 0xa2e1c4828b06dd) (w 0x187423c85010e21 0x183430f4c278c3e 0x187a615c5011853 0x12ce30684b31842))))) (q (q (q (q (w 0x263c36f828b07f1 0x122a145c3471286 0x134a610c0f101fa 0x142c2a44c2d8bde) (w 0x1af2618c1ed185f 0x18ca35ec35b06ba 0x138425b813f03aa 0xa340a84c3389b6)) (q (w 0x9c4137894a986b 0x140428786d684df 0x30de39a853c84e3 0x1dc619685b50ee1) (w 0x24fc28589f515cd 0x7b420049f592b6 0x182c2d7861c9873 0x30f611982a29877))) (q (q (w 0x5240a588dd06e1 0x52e21c8b3c8293 0x158c5548bbb0c7d 0x30fe0fa80ac91bb) (w 0x30fa620c12f02c1 0x8ec4a44c3f840a 0x122c07983709887 0x311611d82470eae)) (q (w 0x191a623c5f709b9 0x7340b346b18d62 0x4d40b44c4982d6 0x313605b8a929897) (w 0x794627c32d0801 0x2664522837098a3 0x291637986f5125e 0x18c2582c50d1609)))) (q (q (q (w 0x30a2629c5cf07b6 0x3dc59345078a0e 0x4d41cf4c298a26 0xcec19983d5015a) (w 0x2e7e2ac8b9e98ab 0xe3262bcae30c35 0x12643174c35986a 0x1f0c1b4874498b3)) (q (w 0x316e010801f002e 0x138c26d84e7027d 0x8420f841d0e12 0x274262ec7c3003e) (w 0x179c5d249d184aa 0x18243bb893f15ce 0x72e0e58a8c95cf 0x2a3647585bf0ef1))) (q (q (w 0x1dea4cfc99f0a8d 0xd641d9477b902a 0x93c20e8588902b 0x2b1a62fc56304c2) (w 0x31414f4ac786c6 0xd8420e4c618536 0x319628c8b6898c7 0x24dc4b3878f0c99)) (q (w 0x142c30f4c678da6 0x59401d816898d3 0xd84140839c98d7 0x1c44159864698db) (w 0x1e5c2ea85a68567 0x175603c82a28b4f 0x1d342b884bf1309 0x225225fc61b0f1e))))))) (q (q (q (q (q (q (w 0xf34203474d930e 0x16402e82a098df 0xedc18482c298e3 0x31d621c844698e7) (w 0x31de45f832510b5 0xdec1be824d1765 0x206a63cc8090f36 0x130a63dc6ef021e)) (q (w 0x278607c851913c2 0x1bb24e9c35b13a5 0x125263ec24d04ba 0x9841514c7f8902) (w 0x1e41ea4c8180e6 0x31c663883990542 0xe72641c2391291 0x10bc2224c8584fe))) (q (q (w 0xd843894c8780e6 0x322612c82a28e27 0xa82036c33700da 0xe6201ec29b007a) (w 0xe72645c27b07d2 0x188a646c05b00ba 0x2d1a647c95b09fa 0x69a5a3c93f12b6)) (q (w 0x1741cf4c918106 0x1744318405b80b6 0x101c1ed8c3e9927 0x7541cc4c95881e) (w 0x5f40d74c97873a 0x326e4ad86229933 0x15e41808563050d 0xec60a80490546)))) (q (q (q (w 0xccc61f4287802a 0xe6264ec4070812 0xf7e1af827b07be 0x17d41ea813d0159) (w 0x327445083d4827b 0x17d413f8c7087ab 0x4f2450c27f1396 0x22842c4833b0666)) (q (w 0xeb209ec27f0872 0xd7c1cc43ad84b2 0x91442e48a1879a 0x175619d85d49397) (w 0x1c5a638c27f17cd 0x31fc2be4c9f86c6 0x176a63fc42f190e 0x1c8a650c0bb0172))) (q (q (w 0xd9c00e801318e6 0x24a41db4013830e 0x17642d34187879e 0x8400f86ec879f) (w 0x50c0b445a791e6 0x188a2ecc0a300ea 0x4945f7472392d2 0x1d961dd87649253)) (q (w 0x31ce08a825d06fd 0x1efe082850d0f7d 0x17c25f8c51917e1 0xe322f8cad70dbe) (w 0x1d8e1a380ff0ec6 0x169a4c5c98b1195 0x191a2d3c8f3002e 0xfe420083bd03de))))) (q (q (q (q (w 0x22c0be86ec9947 0x10ea652c1b10356 0xd6435e443b80be 0x1de647587788d7b) (w 0x2a623c5c8530f15 0x28c05348538226 0x23ae2b1899c814f 0xeb24cec35d1761)) (q (w 0xd4c06b43ad866e 0xc36646830c81af 0x2e5254cc8131739 0x14c5274b9591e2) (w 0x26ae00e89aa949f 0x31fa1d7c015075d 0x13c3b54b9d84c2 0x2ec60838bd28ed7))) (q (q (w 0x14da137c05504dd 0x12343cb45378922 0x2d3e62c8b4e8f2f 0xf3a277c49109dd) (w 0xcb460d43cf891a 0xd56209835497a7 0xcf619e80a50685 0x35a009c0190025)) (q (w 0x17f44de40d781e2 0x1da600d87688687 0x26aa4dec417149d 0x3e45f849ab8036) (w 0x17ce2f98572949f 0x2c225f8c18109f5 0x306e2868105095a 0xd942b3824b1639)))) (q (q (q (w 0xcae19581f0963b 0x252262cc4e70aa1 0x26ba63fc23f046a 0x143c3114ca78a02) (w 0x167c33f812c9953 0x2b9625b8ae48cff 0xb8a655c1810765 0x25a43104cad857a)) (q (w 0x16ec122860f14be 0x32c649f8adc995f 0x32ce49f895b18ad 0xe025c3c35b170d) (w 0x142c2644cb584aa 0x32e60c081ac996f 0x2eca657c50b195d 0x32ee1c1837b06b6))) (q (q (w 0x100c1ee818b034d 0x10240fa8304997b 0xf240d84cbf8c62 0x325465f8403197a) (w 0xde43d78889112e 0x32ec5c3804306b2 0x22da021c18d0f36 0x31e44148bb313a2)) (q (w 0x6343cd804306fa 0xde607887ce8087 0x29221e4c0ff0985 0x1d5a201c1810ec2) (w 0xd641be41018202 0x256c53683709113 0x177430e48b7925e 0x2ece5fe86269493)))))) (q (q (q (q (q (w 0x31e641d858b1079 0x32562cb85911215 0x170c0104cbd98f2 0x33062e28020997f) (w 0x82661c58b1221 0x331600d80150806 0x54201808f0041 0xd1c56b4cc78036)) (q (w 0x94c65f82ea9993 0x24342d889189997 0xafc6658cbc999b 0x331c00d80150806) (w 0x2c8419b8a38997b 0x9e458e4a398036 0x333e2cb890e963b 0x41c07a85831825))) (q (q (w 0x33462b382308b07 0x1ff2669c59b1075 0x3d42454cd581fe 0x14ac0104cd7970a) (w 0x18ac00d80150806 0x100c6658cce99b3 0x92c420801b002a 0x336466382bf05d6)) (q (w 0x249e256892699b3 0x28e266dc4870359 0xd9466788411496 0x331c6658cd91982) (w 0x5400d8403057e 0x263c32a8adc9497 0x142c30d87950f1e 0x166c48d4add81fe)))) (q (q (q (w 0x333e2cd890c9983 0x100c15f8cc71996 0x33662cb801b002a 0xe3e1c785e3070d) (w 0xafc6638ccb1929 0x325600d80150806 0x336a590cb2118f1 0x92c51c82eb02f2)) (q (w 0x29bc5908199197a 0xafc6638ccb192a 0x331400d80150806 0x28e607f87f885d7) (w 0x20fa590c1c3029d 0x336441d8c798b2a 0x2c7400a84031996 0x6c15f8cc705d6))) (q (q (w 0x325c1ef80ac857f 0x15e424285c885d7 0x2c765d985a68807 0x126624c862f11e5) (w 0x18a4479c5230041 0x23ca64ac4991766 0x8f416748f38a56 0xc8c4d74cbd863e)) (q (w 0x331e069838c998b 0x19ca665c2570705 0x99457e4cd983de 0x33761dd8aea99b7) (w 0xe7266fc23d06ed 0x8b41424ce18262 0xa162ad8224845b 0x1c42671c1150705))))) (q (q (q (q (w 0x44c53f4ce598fe 0x13be61084ee99cf 0xeca080c10106ed 0x16dc30e4187830e) (w 0x16d428d862299d3 0x33ae04581ae8a37 0x32a2676c5b50c45 0x8644a54cef8b6a)) (q (w 0x33c619a80ea9297 0x79a679c25d19c5 0x7bc62741e7893e 0x33de1af8ab899eb) (w 0x243267cc3bb07f1 0x33ee48988fb1552 0x33f62ee85e31785 0x178c4c8c9910801))) (q (q (w 0x3406217841a99ff 0x340e292851f0ef1 0x12d45f84d058c52 0x3341504bf18a42) (w 0x3fc0e840c7818e 0x341e62f829a83a3 0x34265d985230b4d 0x170c13384310af9)) (q (w 0x6c427b818a8863 0x3424314418b834e 0x1cc2168c749a17 0x31d6291878a80e7) (w 0x3436292851f0b4d 0x2b2495c4991255 0x126416a40ad8932 0x285624c8a1485ab)))) (q (q (q (w 0x7ea4b8c49912e1 0x126418641fb8932 0x287e24c8a1e861b 0x296a513c499144d) (w 0x12645ab4a5b8932 0x66624c819896af 0x1da2010c4990041 0x126456a47698932)) (q (w 0x7e24c801e95ab 0x2a1a00bc499002d 0x126461f4a878932 0xf5624c83d4987f) (w 0x317262dc49918b5 0x126464e4c5d8932 0x315624c8c54993b 0x292a0e5c4990395))) (q (q (w 0x126465f4a4b8932 0x275624c89d4997f 0xafa09ec4990279 0x126417542bf8932) (w 0x126624c88f285d7 0x13ea479c5dd1601 0xbd43464b0182fe 0xc9461c4d0f8386)) (q (w 0x2c0625a8b009a23 0x2232689c5231069 0x17744c64d15930e 0x34662cc89109a2f) (w 0x327a68dccc11085 0x30643884c9f86c2 0x14045e94d1d98fe 0x1de2287c61f0a1e)))))))) (q (q (q (q (q (q (q (w 0x207c68fc52b0a46 0xbd40e186729a43 0x1c142f181490802 0x5260e88ab70852) (w 0x19455789670dea 0x2f6c36989370a12 0x23a42b48693165a 0x7b45eb80ff0faa)) (q (w 0xf22691c5e30bc2 0xdcc3698967146e 0x307448c8d2314f2 0x20fc460890501fe) (w 0xf261b585e10bc6 0x14ac6894a798b36 0x522689c8251376 0x10045578967016e))) (q (q (w 0x2f6c52286d30a12 0x20cc2b48693165a 0x7b45eb80ff0f42 0x29e40cd85e30bc2) (w 0x2cdc1e48b5b0792 0x28dc59641498792 0xa521e4c0ff0337 0xbec214823300c6)) (q (w 0x16a433586ff0afa 0x29240dc86d70c76 0xca43d18c190802 0x2cb428285150ad2) (w 0x1e3c37a86d10ca6 0x3fc5578af3126e 0x1b4c4b38ab70846 0x23a42f085e30d26)))) (q (q (q (w 0x246441f87d511ae 0x243253cc8c10792 0x246441f8a7919fa 0xee43d14a798792) (w 0x166c53c4d238c66 0x28d61af8a349a4b 0x3fc59684fd0f6d 0x20dc50589948f6f)) (q (w 0x16a441d85f30bfa 0x2adc52484230ad6 0x1b4c49b89670f1e 0x29e469287b70d26) (w 0x5262f085e30292 0x178c0cd8bdd1231 0x17ce48280ff0bc2 0x16fc31247b78b36))) (q (q (w 0x5c0108022932b 0x14645844a0b803e 0x2f761e4891894f3 0x17f447f84390ba5) (w 0x174e5ee8abb0ac6 0x2652692c98716f9 0x39c0c44d278a4a 0x147c25a8b7709f6)) (q (w 0xf4c4488563119e 0x349431983d907ba 0x17fc2fd8a2f1a4e 0x2f742e985ff0e9a) (w 0x39c68c891a81cf 0x224a073c1490f6e 0x30ca0c4c605130e 0x139448985d38872))))) (q (q (q (q (w 0x18cc1ec88930c06 0x1d360a2818911f6 0x2b425384e50aa9 0xf741ed87af12e2) (w 0x17fc692863307b2 0x1edc0a480e70e9a 0xfcc0ce855081cf 0x17f447f84e50412)) (q (w 0x246c3db80e70292 0x17842f18a7892e3 0x29e44b8882294f3 0x1edc3a680e701fe) (w 0x522073c59b0292 0x39c41f884316f2 0x5261b18c6281cf 0x39c55d8b331589))) (q (q (w 0x1d3648d85fd11fe 0x24443dbc5951235 0xc9467f474d8e9a 0x162c4864971848a) (w 0x2cce13d80ac94f3 0x2f9a5bcc59511ed 0xe825eec27f0292 0x2402619c3e306be)) (q (w 0x62447d4c638b2a 0x162401e81488313 0x244a01ec5f504fe 0x23e2300c8fb0c02) (w 0x180630085fb0bfa 0x233a47cc5c50ef1 0x343a68cc5230a56 0x2f5c39883fb016e)))) (q (q (q (w 0x7b45ed81d10802 0x1d0c55780e70512 0x1a4c36989370dea 0x22f20e8c5e10bc6) (w 0x74445c85951552 0x17cc2fe80e704fe 0x17fc0e8888097af 0x22fa5ebcbd70be6)) (q (w 0x17cc2fd8bd703a2 0x1654554890083a3 0x240c47a888d04fe 0x17f42fd80e703a2) (w 0x261c0e8c5f30bfe 0x18a444a4bd78e9a 0x3fc59684fd0a16 0x34542f985ff17ae))) (q (q (w 0x7442f985ff0e9a 0x17ce562891a83a3 0x16223a6cabb1235 0x1e1e27284390f0e) (w 0x27aa596cd171219 0x2cb42f085dd1312 0x1a4c49b878f01fe 0x26261e489190bc6)) (q (w 0x23dc2bb85b710a9 0x292421185a90ad6 0x24dc4b3878f156e 0x178c47e86930da6) (w 0x1e1c2fe80e70bc2 0x2624073827f03a2 0x13942e940e78792 0x110c25188ce8793)))))) (q (q (q (q (q (w 0x108c27284391512 0x1a4c3698967156e 0x39c4c485ff16fa 0x39e0e885e10bc6) (w 0x224c0e8cbfb0e99 0x110e07389130c06 0x17ec2ff81d11121 0x1c5a073c0e70886)) (q (w 0xb520e8cc9f07c2 0xa0438b43e1962e 0x158c5568aa913fa 0xfe457d82948887) (w 0x66402382988aef 0x174e0378c6b02ce 0xf460a819902c1 0x1bc13f839f073a))) (q (q (w 0x1e1e0f48cfe8e9b 0xdbc49b86f51a45 0x1dc05649898bc6 0xa0c09a80ac93d7) (w 0x32345ab83990736 0x444035816a93fb 0xd407a8b9695f7 0x2cb62f1837106de)) (q (w 0x20e13080830099 0x287a509c2771425 0xa8a5cbcc8d16ae 0x2d42bb4bd7866e) (w 0x327c20d81f10262 0x10bc11982530d4a 0x2844463885d15fe 0x6e42d485b70a0a)))) (q (q (q (w 0x18745c58c190c3e 0x1bd43c787a30802 0x23a436889370ca6 0x39c3fe87d711ae) (w 0xca42ee85e3042a 0x1d1414085888aef 0x17e42a784b9087a 0x10ac3bc8c9f0a42)) (q (w 0xdbc1198579085e 0x158c3eb84eb0aee 0x85440f89050406 0x39c3fe85dd0bc6) (w 0x153e2e0857a887b 0x262411e89c310b9 0x1e544a18d228aef 0x15dc48c850b0c3e))) (q (q (w 0x129c2a945778bba 0x7ec69387790a3e 0x1f5c31983e916ae 0x15dc48280e70ffa) (w 0x262659188aa8d4b 0x15dc352843d1231 0x20fc3d58601107e 0x19a21ec8c11236)) (q (w 0x304414a8717004a 0x22ac1dc82fb0606 0x1bd465186470f46 0x77c0f7881f0ca6) (w 0x33fc3c386d1126e 0x23a407385e306de 0x110a2bbc3290faa 0x4e42bb823309d2))))) (q (q (q (q (w 0x15fc34e86590c0e 0x39c3fe83850996 0x149462c44438f56 0xfa425a81fb0ef2) (w 0x2414273863309ba 0x1ff409c87d70886 0x263c596444381ce 0x1774285861f0f2a)) (q (w 0x15fc33a87d511ae 0x15522bbc4cb070a 0x2d5c0fd8779094a 0x137425a863307d2) (w 0x24642bb890509ce 0x23043eb891b0886 0x1ff421e8139107e 0x26b441f443d81ce))) (q (q (w 0x293438b443d887a 0x2c92221c3ad066e 0x9fc5cb80ad0bea 0x11dc0198c0a8aef) (w 0x194e68f81b08c0f 0x30432987bf103d 0xe7c2e98c9e8ca7 0x287233ac7d7073a)) (q (w 0x112c0b5842301da 0x1ec15080c70192 0x4d42bb85e10bc6 0x1ff4300827f0cea) (w 0x327a34ec7d701ce 0x9fc3eb839d0e9a 0x194c15046a58c02 0x56c0ab85e10bc6)))) (q (q (q (w 0x39c3fe827f02ba 0x1a7435281350aee 0x39c3fe86010fae 0x4d4630857682b7) (w 0x576119827f0fae 0x2a3c1d689cb1219 0xe741cf8c9f16ae 0x57613f87d702ba)) (q (w 0x252429c82a70cd1 0x10d43328661099e 0x108c212844500fe 0x41407a82cf0982) (w 0x1b2432a890d020e 0x317c28589f70e4e 0x31c3c487950f1e 0x16dc4eb861d1406))) (q (q (w 0x1d4221885d064a 0x4c448c8577015e 0x1a940ad811f026a 0x235c47485e10bba) (w 0x9fc47d87d70faa 0x39c3fe860102ba 0x3054294811c82b7 0x8341b5816b0aa2)) (q (w 0x15dc03a827f0262 0x1ff430086a5026a 0x1ff427587d701ce 0x133e0ad890501ce) (w 0xdd407684eb02d5 0x16dc30e8795131e 0x1d4106844310ba 0x1a9409a81310aee))))))) (q (q (q (q (q (q (w 0x56c48284cf1232 0x178c300827f02ba 0x39c3fe87d70bba 0x57602382a282b7) (w 0xad44d744cf80f6 0xcc1598949055e 0x5bc263819708ee 0xe9c1d2850d02e2)) (q (w 0x1c5c0e880d10772 0x68434c8967099e 0x178c1ba86cb0da6 0x235c47485e10bba) (w 0x59c07682770faa 0x207c06480af03b2 0x4e403d816903fe 0x32461e80e70ffa))) (q (q (w 0x1ec0b48a351156 0x39c3fe815b0272 0x4e46238b9681a3 0x1ff40ad80d103a3) (w 0x83448240d181ce 0x74403a816901a2 0x39c3fe815b0272 0x444085871681a3)) (q (w 0xabe0ff816103a3 0x39c3fe84e902b5 0x13a433a40d181a2 0x10f40ad813901a2) (w 0x246c07387fd1182 0x56e2ee8c6881a3 0x316a159c01718b9 0x16d465342b59766)))) (q (q (q (w 0x187430f8c190782 0x7bc37a878f07f2 0xdbc67f893703be 0x1bba21ec5dd0bc6) (w 0x133e00b801f0042 0x1bd43c78be30a1d 0x178c1b7843d126e 0x7fc056443d8bba)) (q (w 0xf0418e83f88a1f 0x4dc03a80ac8aef 0x247a329c16502d6 0x7c38f4669934e) (w 0x2ddc54688c68ceb 0x2374554822f044e 0x10ac2bc469d8ac6 0x1e1e2e187788d4b))) (q (q (w 0x1efe130824f0e2d 0x17143bc84b516dd 0x272e0888b66935b 0xfec23b80331799) (w 0x259c37a8197098e 0xdc436989370d32 0x414286832d063a 0x17842f181e91802)) (q (w 0x15c42bb86068067 0x1b1c3a786f505a6 0x7bc0f486d1126e 0x25c4192836f03be) (w 0x177c2f182450b66 0x181e1dc83fa8bbf 0x10bc3bc8b0113dd 0x1ec2af8d1f140a))))) (q (q (q (q (w 0x1f5c554869d04f2 0x21741928c01103e 0x39c3fe85e31386 0x181447d86031226) (w 0x287646080d11126 0xcc526cd210c49 0x24342ef885d135a 0x23043ea88e9143a)) (q (w 0x181447d86031226 0xe1a019c0d11126 0x1e8c08f82490432 0x1e1c25a89a709ba) (w 0x254c2b4891b0592 0x263c1b880350f12 0x1aac46b843d0bc6 0x23a45f18cf50cd6))) (q (q (w 0x1e544a185770faa 0x181447d850b0c3e 0x246406888930bba 0x21721c3c8c10066) (w 0xe1c2ba45df8cd2 0x187c3ca89430bbe 0x246c2ee85630a16 0x10f411986031226)) (q (w 0xcc48c80d11126 0x23043ea88e911ae 0x2f8c2988370870f 0x250c4c78cf50aee) (w 0x345c123823b0f2a 0x10f42f18387121a 0xcc48c80d11126 0x23043ea88e911ae)))) (q (q (q (w 0x7ec6818c588067 0xe1e3eb862f0b9e 0x207a21ec62f1235 0x11fc3bc8521042a) (w 0x173c0fd855518b2 0x1f5c2ee85e3087a 0xcc48283871232 0x180c489860511f6)) (q (w 0x39c3fe80d11126 0x181447d84e91236 0x39c3fe80d11126 0x34609c8a208067) (w 0x7ee10581f90159 0xe621c3c4830a59 0x10f664f87170502 0x18fc03b830f0159))) (q (q (w 0xa82241c5631552 0x103a298c27f18aa 0x3160768161018a 0x66a2efc9df0065) (w 0x1f5c3198a27018a 0x39c3fe891b0066 0x181434e88fa818b 0x11c38b419b9126)) (q (w 0x66c4ea8a250546 0x4dc3eb803302d6 0x39c3fe80c50266 0x177c449860511f6) (w 0x2b403a819a8d3b 0x181447d80c5026e 0x39c3fe85df1126 0x1f5c48d803318a6)))))) (q (q (q (q (q (w 0x1aae68f86288337 0x8bc5f349ad903e 0x18cc2fc83d306d2 0x66c34e84d709b2) (w 0x181447d80c50266 0xcc1b585df1126 0x158c48d80e70ffa 0x66e319891a818b)) (q (w 0x314c0fd80c50f55 0x1f5c07387fd1236 0x275420740c58066 0x66c1ee80c5107e) (w 0x246c3eb8c5303f6 0x31601980e70ffa 0x8be21c842b088d 0x120c1178a890ef1))) (q (q (w 0x66c1ee87d70872 0xda6043818a845f 0x246a215c27f18a9 0x8bc0c4c0330312) (w 0xcc07387fd1236 0x132c07387fd136e 0x8cc2ea422f8312 0x194c4c780ed06ea)) (q (w 0x33f430e883f0f2a 0x1ff40c485dd0bc6 0x8bc48685b101ce 0x66c3eb8a2707b6) (w 0x31448c80331236 0x1ff40c484cb136e 0x314c0fd40c581ce 0x1f5c019891b018a)))) (q (q (q (w 0x27b2062c0e70ffa 0xcc06289130c06 0xe72062c59b0067 0x31ac27081898292) (w 0x4e4062884304fe 0x20042fe88ff158a 0x2f9a0cdc03301ce 0x13a40cd41898312)) (q (w 0x17f447f80e71002 0x1d340c4419b8066 0x142c4fc418984fe 0x7ec14189e2845f) (w 0xa6412c88608907 0x1bb4488806f12e2 0xe740cc83611a0e 0x210c13f8b35158e))) (q (q (w 0x76424188c5018a 0x1f7c47f81390336 0x17f40738ac51002 0x34644dd419b8066) (w 0x13f456c44d7908e 0x1756295801689b3 0xecc15e81790159 0x24cc0ad45df8762)) (q (w 0x148c29587ba82b7 0x8433a45e3901a 0x2240d84603802e 0x16543fc46538a56) (w 0x17f43fa8aa90ceb 0x39c06287e304fe 0x2a3c5bc469d8066 0x2cd438981310e12))))) (q (q (q (q (w 0x17f4062883704fe 0x25e44a3474d8066 0x280c1508233062a 0x52a3d5c27f00f6) (w 0x1a7634e893389d2 0x25c613f8a8f17b9 0x112423e8a89119d 0x13a421c807b0abe)) (q (w 0x39c3f480c51052 0x1d343fa447d96fa 0x1d3607380330bfa 0xee41f187ab1145) (w 0x1fd40cd88b90e9a 0x17f4062883701ce 0x10ac01e474d8066 0x1d341ec805b0732))) (q (q (w 0x39c3fa883704fe 0x3140cd80330bfa 0xcc2ff847d0d3a 0x17ec2cd883c818b) (w 0x31da0cdc0c50066 0x76447083151436 0x1ec0b3816901da 0x4e451a88a9117e)) (q (w 0x17fc448819b1576 0x31430080e70ff6 0x1fec27480330bf6 0x17ec062860101ce) (w 0x165448540e78066 0xcc2fd80c501ce 0x17fc4488abb130e 0xce01980c50bf6)))) (q (q (q (w 0x31625b813b09b9 0x1c5a073cb8f1771 0x23620cdc24d04ba 0x444390447d863e) (w 0x45438b46018216 0x4041b7469d821a 0x15c59f87c48203 0x123c418474d80a6)) (q (w 0x196403382948f57 0x2a4c0838b1505f6 0xfe41bb834b069a 0x25f418f823d12ea) (w 0xfe41a28abc8ff7 0xa84119831506de 0x263c13f807b1406 0x246c30487811286))) (q (q (w 0x2da2418cd1b10fa 0x2312454c50d020a 0x22fe67388319062 0xe6a46cc31f0801) (w 0x29fa470c3570c0e 0x208c0f488e102ae 0x23fc51487811286 0x13a445f88311236)) (q (w 0x6aa418c8c51212 0x2dec05648bf8a46 0x27aa00cc01902fa 0x15c26a405980b2) (w 0x164c48b44d580a6 0x242e421883111c3 0x210a2eac5230ba9 0x7cc0d348e191c2)))))))))) (q (q (q (q (w 0x24bc49f853292f3 0x242e485891a8a67 0x41460d85e913ed 0x27ae2918a0a93c7) (w 0x27b613482550045 0x130c50ec0ed06f9 0xd5c67388230a1a 0x16c599839e9443)) (q (w 0x2a3e52283f8944b 0x29ec55ecb4d0c11 0x143e0f9850e958b 0x2b1e03a81ff02c1) (w 0x2b1c0b081f30159 0x1dfa56cc06f0222 0x9743844b018e86 0x42c0114b25849a))) (q (q (w 0x20c5ce4b2d8222 0x9740114083885e 0x9ec14c4b33849a 0x7cc3038a24969b) (w 0x181e563816103b2 0x20e03d80831985 0x1da414c832f07dd 0x21821f7c2770496)) (q (w 0x1c4c1dc83ef123e 0x4d409880830dda 0x20e462807b0c0e 0xa6419783370159) (w 0x276c37643ef8496 0x20c0ab81110216 0x10ec48b8b051046 0x250c418890b09d2)))) (w 0x242448d86090f02 0x107 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(7,14942159955973048942596),(9,120409074008211),(11,14631403653),(12,463042169349179571497212215443),(15,14631403667),(16,14631403683),(17,1008895386771816544),(23,9887797121270665052173),(25,974901),(30,1040432131250454697),(31,108313238093957),(33,869294795788623926),(39,89070240825351),(44,95668116070537),(45,12752183431),(51,1188963496839159812),(52,1188972292932182020),(54,95119098388613),(57,8523368657784583561349),(64,125906229469332),(65,628941247809623318616521752629),(80,14942214005766452543494),(83,102816283893919),(85,4612172439626294001684),(86,95668115996806),(98,118761685704851),(99,114910307860625),(104,968380035307593881),(107,1860016884418813971),(112,119859250946199),(114,124256760553619),(115,3501383072076922303766703468608220092350824471),(117,53199119357137855168643125),(119,419240837358325359305714266051415610802180),(125,119997251088368065554096134),(128,119997251088368065554128902),(141,4612231007312170745876),(148,10256632915856673923090),(149,10256777031044749778962),(150,10256777044239291965458),(158,8523364142088851890310),(159,819742003801809042),(160,963857191877664917),(161,963870386419851410),(164,109413689352324),(165,1040450275608289433),(172,53198971810228306418278551),(173,207266331418721),(174,792726453150089349),(195,7121285483450284155034),(196,69823915515782244624154758),(197,56220954281838906400981132),(204,105015240040582),(205,815244452360765560),(206,995364245246312501),(207,8449410519962276364451),(208,3383611),(210,68727597342749),(228,130869688240410236721250326),(229,797232802361991302),(232,729669461565677688),(243,1585320401322614801),(253,869290396399902854),(265,1008911880453062808),(266,563017027187785757),(269,3547451),(274,124825206662251983023669283),(278,819750801170038951),(279,208915598680123),(309,1026915284316102803),(311,1582191373794258791636246970105860),(312,118781573940590636859768898),(314,10847144907794660253730),(322,124825317342716425280978979),(323,8449428533810895691909),(325,130870573697653067947089961),(343,48967288661164842466476152),(345,8302016730050466136150),(346,1139530564975902900),(348,17614096474918247351157474233877225490),(351,102815948365981),(362,6899906537417474179206),(364,563016481794523195),(368,4612235524110300315745),(371,58337054131054968615149713),(373,56524034377048545159151750),(385,104466155282579),(386,1076457628526428294),(389,131403183644834),(390,824256599149428880),(393,71939609518613187676946601),(397,23576378033474275484352518),(405,1947304454500553425822304321011718),(414,105564995944616),(415,797232803100295327),(417,66526628208708),(426,37726371519691933227391263385283316031883854266372),(436,460565986559529553624057397393),(444,186923150942227),(451,1135030266232520901),(455,1396149973036613654),(470,779215655408902277),(471,56221544649715656646959237),(483,11437512782895235981337),(484,9408879932815281930392),(487,4605269957576641661647759859619637851299495942),(488,106115422715932),(490,869295344739131526),(495,102816619552937),(496,544750141319921844904694808710),(503,52292277445516784579969158),(504,1144019321196298385),(507,1535763211222384672),(513,9298226492170550214820),(520,89070240825411),(525,887298196832829572),(526,109412279795844),(527,950348591616016516),(528,1022406185653944452),(532,1459221259950268420),(533,69822587350213336656715910),(536,125907840114821),(537,1026939475584942212),(539,21878325319),(541,15436792007),(542,8523251546598126157944),(545,52292277445507437858717816),(558,14942340130748496445506),(559,7010586994713040208025),(560,923326993851793540),(562,869299743993495686),(563,986377388634980484),(564,89070240825423),(574,2398315445104255696916),(577,69822587350204539489927302),(581,14499438098204019703812),(585,1648378493627318318),(586,123159329734800),(587,774708206148550700),(588,139103053308061),(592,1513262256791060496),(596,12148121763),(601,37783285731458304661184582),(605,119861130453138),(607,20771662180297450013076752979150012437),(615,125358956970084),(618,1540295950055694343),(619,9335083925677795622956),(620,186931809394770),(631,35901925262420059790039300980004502622542233731078),(641,12986944727088997072925),(643,208915598630941),(647,783714856385847430),(648,1585320400316006429),(653,208915598516253),(654,186922480279572),(664,69822587350208937536323718),(665,229254348840980),(666,106114214789265),(667,2150175607069896720337866078683142),(669,973123633484091252228661723156),(670,1576312652513886238),(671,1576312102422495262),(679,9335083949869669654692),(686,15237560108916392214578),(687,8523368657783979581593),(688,2150187987981889525463080228667396),(694,119997251088368065889599494),(699,175926222970927),(705,1338772747384774692662241008984070),(719,14794640053176776130566),(723,17047437516),(742,1031423831812915353),(744,16040902830),(745,534847829414918055874192785541),(746,139103053258885),(748,534854781218009700555769921681),(751,57430876315714305135870086),(753,1139532214645030940),(760,2474746155116667824822939088732185),(761,17047142519),(768,9297888682611179692156),(769,119860458881048),(777,123322977940647937864851476),(778,15053101678127867445306),(796,2028404381750012634529708617285636),(797,14352044320389790793794),(798,1540282755446136857),(799,130857387704535),(800,1825580282690812405835944039596036),(801,14794586003383372529668),(802,14794766178158820032578),(803,14610172612439680614406),(804,3318039),(805,15089733908562725355524),(806,1711554783766872084),(807,4464418346349722075156),(808,1391681010508791828),(809,9334975827192111595665),(810,3449173),(811,3547417),(814,3252489),(815,3350793),(817,3219725),(819,3350797),(820,175938973737005),(821,14462598659850004201478),(822,15385134061506068627506),(823,140203705983159),(824,15532708014095745040434),(825,15089787958356128956422),(826,125354527105048),(827,3252501),(828,3186967),(830,3252503),(831,1744480360882367976155257424183302),(832,17114341563),(833,3350807),(834,2810137),(836,3449113),(837,238718270189019144),(838,23575750763100529028571140),(839,3219739),(840,262472608100405034159400132612),(841,169328347856921),(842,10441334576763365851202),(843,3416349),(844,3514653),(845,3547421),(846,815240603264786552),(847,124258908168355),(850,125909249663140),(851,3481969),(853,16979828856),(854,3252517),(855,3186983),(856,10883930309550351187974),(858,1955517018993661739016),(859,3547433),(860,3219755),(862,99517815881786),(864,3514711),(865,3416365),(867,3481901),(868,3547437),(870,3416379),(871,1463722111738232862),(874,3219781),(875,14499618272979467206722),(877,3449143),(879,3547447),(880,3252551),(881,3350847),(883,756693807639068712),(886,139648849559684),(887,1026909785281298532),(893,21542936694),(894,729668911339962396),(896,8486317514509389709340),(897,3252549),(900,963859390498111574),(902,810737003167514676),(903,864780198695960640),(904,14610298737421724516418),(905,104465886945443),(906,819744202422255670),(907,89070240825464),(911,729666712316706840),(912,1134996176338190460),(913,169882935984220),(915,3383639),(918,8154447271713762754692),(920,193520556695584),(921,11437512784544503603222),(925,119697676230353639839383581),(929,3514721),(930,801729803912790148),(932,124826092412248034099478578),(933,3416421),(934,188030850613255),(935,3481957),(937,140200283398314),(939,14647012061241271173124),(944,986391134744920196),(945,35665341059191342092197910),(946,35665710021103761037115412),(947,869299193298362528),(949,3286111874179291240596150509764612),(950,12949965645805820968966),(951,6288081817707545731848874188267570),(952,2535571098588731946571302363709446),(953,11474406286437630132246),(956,14631403640),(957,119860458913820),(961,1139532214243139642),(962,1441187619047579689),(963,1067479020399337592),(965,119860459044908),(966,544759510605740353169678114956),(971,262472608100405034160608231430),(973,12147990675),(975,8117382631936224231557),(977,175926223028265),(979,815240603533222008),(981,3763455571901072670726),(985,127008090284182),(987,2080869),(989,119860459208768),(990,119860459110452),(991,1031417234474549368),(993,14631403655),(999,186923150901267),(1016,911234489611508778457467584558),(1021,239480565467430222448128157236489955974591636293419014),(1032,990879889489035277),(1034,104466155479194),(1038,69217681669002059599462444),(1048,628943363688174656190011351158),(1050,119860459012136),(1063,123705796304977),(1064,425883413369146834369548369936),(1065,815240603533221912),(1077,15053020599040051101762),(1079,9335119980317432512564),(1090,12282405028),(1092,12550840468),(1102,8412530542063915925548),(1104,106115422937254),(1108,1531277205458821149),(1113,125909249466501),(1115,1878069770264682516),(1119,9335038877586894831764),(1123,129757876101284),(1125,1531277205123080217),(1127,119860459126838),(1129,1008892082800304153),(1130,7896030720147173081237),(1132,1441187617906696224),(1134,8523427204578195865762),(1136,139653413142649),(1141,129757876101325),(1143,138553096503420),(1145,1711436585864273949),(1148,1139541012483776632),(1157,628941247809623318617528672374),(1167,175926223028269),(1168,1441187618846335021),(1169,62870636635070971071570060),(1170,15436906617),(1171,12618104419006816903193),(1172,84628386433217747979804692),(1173,1013405584475791494),(1174,71333670855769177309012108),(1175,3416373),(1176,3088693),(1177,127008022913177),(1178,208915598770235),(1179,3449141),(1180,2150158270771006118228631549427716),(1181,99517749035029),(1182,17047724257),(1183,3416405),(1184,767587811868264345315175751730),(1185,3547457),(1186,169328482099220),(1187,169328750534692),(1188,14647012050793696116740),(1189,12961311711839042777250506621497425924),(1190,2629913),(1191,207262304419888),(1192,207262304419872),(1193,3383607),(1194,11843201542577665228825),(1195,124259512238227),(1196,20871848054),(1197,3416445),(1198,3121473),(1199,4612235510912603635737),(1200,209461327675424),(1201,153933305774087),(1202,169328750534676),(1203,3514709),(1204,3121461),(1205,37783433354950488090910740),(1206,1387164214258737193),(1207,545000430460338208),(1208,1040457420286353577),(1209,1387164214124494893),(1210,1387137825644060713),(1211,8707655931444088512657),(1212,5866771765253798789260),(1213,27404360062709763976092039114932252269254893764612),(1214,1387141124380270633),(1215,208915598884893),(1216,2793781),(1217,3121467),(1218,37783433399989785114329138),(1219,17114341559),(1220,140200014446650),(1221,1265564827108220953),(1222,208915598884965),(1223,3547445),(1224,2398315447853504561184),(1225,990912328639176863),(1226,139103590645965),(1227,130857387729062),(1228,3449209),(1229,1585320401457127453),(1230,99516809453715),(1231,3579091739247664300100),(1232,4612235510914550038560),(1233,1445708812874547232),(1234,4612172457769041264672),(1235,2089023),(1236,125908175700131),(1237,7896030721796641939608),(1238,16979525660),(1239,2150158270771006118235229424582662),(1240,292170473846215003929512673288),(1241,292172589650934328110566522900),(1242,186923487027220),(1243,119307280253014),(1244,117659019452502),(1245,139103590645933),(1246,3062402729309374701572),(1247,2629941),(1248,544986136003772441),(1249,16980418733),(1250,7121258459103539544200),(1251,12147957907),(1252,1531277204183556116),(1253,59243748473242993885773957),(1254,208915598770205),(1255,186922815750164),(1256,15369412771),(1257,12148088995),(1258,869292046204256390),(1259,37783433354926297895436300),(1260,824255500577480840),(1261,100616656674966),(1262,17047027833),(1263,12953510008),(1264,563009332552376345),(1265,563003285574164509),(1266,869295345141883030),(1267,11437512784544503603238),(1268,187470289600532),(1269,9335061429123290472544),(1270,8449617691592382103648),(1271,7969723103255637049476),(1272,1387138925356941332),(1273,869294245496037512),(1274,229256563793940),(1275,563017030140878868),(1276,208915598639163),(1277,208915598368797),(1278,9408879909723054481552),(1279,169328750534681),(1280,88521357598816),(1281,1040432130579267720),(1282,16980222149),(1283,127008962543780),(1284,564532698138107373520033136656),(1285,123159933714528),(1286,1139536614974202029),(1287,815249400700100756),(1288,129757876101316),(1289,1031424931324518536),(1290,6899884012822066233478),(1291,99517413359749),(1292,1535756613347213332),(1293,1031421083302305928),(1294,12148162581),(1295,57430728741759516167766150),(1296,102768066437491172181811282),(1297,1585335794821365792),(1299,1148524020670529670),(1300,25233924183),(1301,972895730300870809),(1302,25233924151),(1303,16980385949),(1304,6085460710890110692861538700902412),(1305,1711436584656273453),(1306,140200283398294),(1307,2072669),(1308,1026904284635504661),(1309,1860053724232704050),(1310,106115624198313),(1311,27918278774),(1312,20737630326),(1313,563017029805293588),(1314,176479736864788),(1315,92369178271768),(1316,208915598860396),(1317,842268249014116476),(1318,139104059588636),(1319,4612055349332906549270),(1320,1144053408337788972),(1321,207264116285460),(1322,1535759912083423252),(1323,25233924179),(1324,1441187618846269481),(1325,1148522920890466438),(1326,1535757713060167700),(1327,1387141124380196884),(1328,544971292731113504),(1329,1031423832416919700),(1330,1441187618846138393),(1331,11585104753182225391642),(1332,129757741351075),(1333,127008023134358),(1334,208915598639155),(1335,104466155413667),(1336,22817562644),(1337,37782326356633139330547744),(1338,131403384955016),(1339,1787984032748314628),(1340,15301804135),(1341,1540297599323136022),(1342,169882936098924),(1343,12282405012),(1344,153933775577095),(1345,972870438983245972),(1346,206718655995932),(1347,69822587350213885338714246),(1348,120411020517574),(1349,15237830327094399754299),(1350,1139541013222342776),(1351,4464404833901908197396),(1352,94569275269164),(1353,193137688850243785514731831302),(1354,12550840484),(1355,869299193029795985),(1356,386269332112014665571836854288),(1357,106115422937242),(1358,169328347742233),(1359,208915598770275),(1360,1396215947962236935),(1361,4612172442925231693872),(1362,545000429655048212),(1363,562985691509088301),(1364,127008962699430),(1365,968374537145335961),(1366,125909249327237),(1367,3514649),(1368,3088665),(1369,12483649703),(1370,8707786537483153735837),(1371,1531268957846544409),(1372,968378385771675801),(1373,139653412757623),(1374,23019331702),(1375,175926222888992),(1376,84628386469267435451236372),(1377,7969961829224420925593),(1378,545000432406814742),(1379,6235706646178032681105),(1380,1031423832416952468),(1381,125906229543081),(1382,1040435979809603753),(1383,102266461061291),(1384,3121433),(1385,12986944727638283100185),(1386,869292046472691846),(1387,11437373172956055093273),(1388,52594508859882547132285061),(1389,563016481794433083),(1390,37783433354953236467187737),(1391,106115691372688),(1392,169328482099236),(1393,186925231865876),(1394,118761685459091),(1395,563016481794433044),(1396,102265856663610),(1397,1441205211435089949),(1398,1261037034869563400),(1399,7932901677101242024083),(1400,545000430460452896),(1401,10330469437794794242065),(1402,17047519353),(1403,11437512780696078565398),(1404,2398292919958219440136),(1405,7969714102104837202053),(1406,102816485245076),(1407,15053020595190753755202),(1408,3088737),(1409,1711436584387567645),(1410,545000432607862813),(1411,68725651185689),(1412,414376249252003860),(1413,106115624181929),(1414,96768366002329),(1415,1040432131049070745),(1416,93696104730988573316489263),(1417,208915598770273),(1418,14351864145614343290884),(1419,8117346601489669456017),(1420,96768366002321),(1421,8117409653533988520083),(1422,17047724250),(1423,2150158270771006118239079124484100),(1424,10330460425648139870228),(1425,17114292407),(1426,7896021708000048857174),(1427,563016480049242132),(1428,66526023950356),(1429,563017031751745628),(1430,8264871014483444801632),(1431,819754096349077556),(1432,563016481794523228),(1433,8264956589474239889504),(1434,1040435979809530006),(1435,123156577591392),(1436,4612231004563391750185),(1437,1148544913740521641),(1438,972895730301067417),(1439,1540295949585793046),(1440,69218936097140866101854232),(1441,92919873962137),(1442,186925231865924),(1443,229256563753028),(1444,207266331197508),(1445,208915598639149),(1446,6752301060730723270792),(1447,140200685731974),(1448,647231),(1449,7969961814378463568008),(1450,123709823836320),(1451,1148522920622030982),(1452,1148518520494489624),(1453,105564391546944),(1454,1441205211435089945),(1455,1387138925357015081),(1456,100066833408054),(1457,1148524020133937302),(1458,810738653106184338),(1460,186923151450132),(1461,6085386431465328322524682710548484),(1462,1040457421158719657),(1464,11437661434118532382758),(1465,1135028616763637789),(1466,980472087565787576298069237766),(1467,124259512541362),(1470,117659958976631),(1471,462830544142487053136747127508755028279312),(1472,995415926924337330),(1473,15301927033),(1474,22817767491),(1475,819754649997312054),(1476,193520556802127),(1477,208915598884941),(1478,8264956585624875040796),(1480,1441187618107891729),(1481,1441187617638129681),(1482,76770700660638330011238416),(1483,9408663734191557648528),(1484,12961311729172319095035640455412973574),(1485,125906229543085),(1487,2048768509300306193827614299308036),(1488,96725650673923516201844767),(1489,1585320401322631191),(1490,563017031751745633),(1491,4612235516962065121300),(1492,124259512262803),(1493,186926976614468),(1494,99517815881848),(1495,100617461989524),(1496,369324309858033669),(1497,2072781),(1498,3468379733113528795161),(1499,28683330126454147512456834814838538996538088325138),(1501,1076460377775333538),(1502,8523413684433464918178),(1503,169882935853115),(1504,4612235516959112183844),(1505,4612235513110821486633),(1506,12147916947),(1507,14499438109751106387972),(1508,887309743919513732),(1509,963870387829194903),(1510,25942680003083386629978382538154258800297690316804),(1511,102816485318825),(1512,11544125607),(1513,63140865323836744350787136037151031302),(1514,11363649242107861958661),(1515,779215655274684552),(1516,2398355985198288732185),(1519,3456776133339972999802994985281808532812906500),(1520,1441205211435089951),(1521,1441205211435032607),(1522,1135009372893569078),(1523,127008962560166),(1524,119860459159610),(1525,6863004039872313966650),(1526,1062975420973555876),(1527,10330613546385800347668),(1528,1013430327111540893),(1529,4353710854812477890582),(1530,2089190),(1531,846786653761938947593807863830),(1532,186933955977236),(1534,16980484301),(1535,16980410540),(1536,3578961113415846068253),(1537,99517748977817),(1538,1139537714687090857),(1539,1540295950055694406),(1540,534854781217969167059612000392),(1541,1582216129874555527191914881269764),(1542,99517749108905),(1543,99517748903973),(1544,1040435979809480854),(1545,10256632915856673923093),(1547,12544348973408069263385),(1548,25502392427),(1549,436896996167925789),(1550,68725986730009),(1551,100617260679191),(1552,14499438098204489588742),(1553,1441205211434917905),(1554,435579043897361967706576557386363226685446),(1555,980563363679120083354257047618),(1556,4612231007312170688537),(1557,208915598680155),(1558,12618104419006816870422),(1559,1585335794821480480),(1560,12987070831177568362521),(1561,1148520721598955670),(1562,51513264203524986388969750141889331220),(1563,1765463836863447070),(1564,1441205211434975257),(1565,208915598762029),(1566,96768365756453),(1567,869290396399935622),(1568,5903674260050381267080),(1569,982954919004746136508650536964),(1570,8053089726611606117099180201844742),(1572,972864940955304072),(1573,7969817686545936883848),(1574,1582183947061197104456279076708358),(1575,175926222782481),(1576,175926222757905),(1577,140203236270255),(1578,58337423101966889293914246),(1579,14021056788619290443796),(1581,981896881436541108),(1583,8523427179288354660498),(1584,92919873962129),(1585,125359358943328),(1586,1531292598621413396),(1587,169882935853076),(1589,972865490711134341),(1590,127005875265686),(1591,106115422937264),(1592,1040457421293019305),(1593,815249400431583365),(1594,9335047908976412041260),(1596,11275116584),(1597,68915450169053607925415964),(1598,1144013822497169554),(1599,119988322805682997972582406),(1600,125905893924997),(1601,982944340424173133789904551940),(1602,1040432131183288470),(1603,1031438677166071941),(1604,792728653515522181),(1605,1148518522240229545),(1606,12282380423),(1607,229263006474348),(1608,5903665253400882323589),(1609,140203169136814),(1610,16979878045),(1611,100617260679327),(1612,8117409651884117090444),(1613,229256563884124),(1614,869299193029828742),(1615,100617327509624),(1616,1657385143259897873),(1617,8032626513990533241755717719015430),(1618,628940037776913479627451900052),(1620,1711436585126076493),(1621,986392784549593245),(1622,6899875013320668119180),(1623,37782658542141654044090388),(1624,15385971716740088102932),(1625,1878069771338743828),(1626,1031423832416870548),(1627,1531292599292821524),(1628,8117553783565672751244),(1629,6715430084532582662172),(1630,90673421260580225223573545),(1631,1067479020399337635),(1632,2080809),(1633,17047519335),(1634,144294678971646624732516993322805295824902),(1635,93696104699460626340290579),(1636,11437373172956055117849),(1637,99517413531796),(1638,138553766903917),(1639,15301640233),(1640,8523197496257114570915),(1641,125355600846948),(1642,83570937208853),(1643,973123632967415758586476806148),(1644,1012664271464551554390421651462),(1645,1031427131153162388),(1646,11806353092076055748637),(1647,1387137825308483604),(1648,824256599484997779),(1649,99516809420933),(1650,17614096554156082120614530692296097798),(1652,208915598884909),(1653,8117346601489736564869),(1654,208915598639181),(1655,208915598680141),(1656,477897147441575260404673151029),(1657,99517144965253),(1658,175928370536465),(1659,968378386040152217),(1660,1441187618846335024),(1661,747663515687092310),(1664,1031432627436011654),(1665,139103322218616),(1666,16980385912),(1668,139654957080733),(1669,17047724189),(1670,139654957113565),(1672,1441205211434950681),(1673,9335083917981214146600),(1676,1139532213974704182),(1678,517249968732870609721648164368748143329286),(1679,139103053258872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55e3bb85b11935 0xa8c12f858d1221 0xd5c03d830d0192 0x245c48d808310fa) (w 0x1ec0b0890b1062 0x31f41bf46079216 0x21f41ab86070262 0xa7a303c90b0106)) (q (w 0x31f43b4c6ed04ee 0x1ec303810d022a 0x20e485808310fa 0x181e18f823d0529) (w 0x20c62fb81491585 0xc32485c1d902c5 0x4e40b381650186 0x59c038814882cb))) (q (q (w 0x289609c84e102ca 0x25ba4bcc17912f1 0x12ea5b3c32703de 0x45420e44bb89f2) (w 0x5942708c6d021a 0x1072270c3570272 0x289459e89db0222 0x32c1864b3d8272)) (q (w 0x27bc5e4813102d2 0x284c2248447085e 0x284c6804b6f80f6 0x2de63eb890d088e) (w 0x2896512810b1679 0x2cf613f8c5f1405 0x59e086813102cd 0x272e21782671395)))) (q (q (q (w 0x13f42858a511239 0x2dee470891a94a3 0x2cfc2a6811f1215 0x111c22584350936) (w 0xd0c261842301da 0x1dd43938a511217 0x1dfc3a18777127e 0x2e3e2cc84ad0c12)) (q (w 0x23645b381df0ff5 0xe140a28b8f0ff7 0x250c47888df0fba 0x18243c086b7131e) (w 0x1f7c16a4b8f91fe 0x2e6652c8b988fbf 0x22bc4e189f91239 0x24244888a510fbe))) (q (q (w 0x1ddc4ad859910c2 0x242458288230c12 0x2e3c3fd80771236 0xe140a28b7b0296) (w 0x23c446f87dd0106 0x1e0435b898f1286 0x242448d88430c12 0x12b4510414b918a)) (q (w 0x21f447084e111fe 0x18243bb893f0296 0x52e48d89090106 0x24fc3ba87271215) (w 0x18243bf87430eee 0x18a448e44e1895a 0x23fc27084fd0a16 0x24245828823144a))))) (q (q (q (q (w 0x1ec041814b1236 0xc944b744e18296 0x59c63e8bae8fbf 0x138443e814b0106) (w 0x1fec08a87688ff7 0x52c041816718fa 0x52c03d84e110fa 0x52e257853e8107)) (q (w 0x1b9a0b3c2710cd5 0xe1a138c26904aa 0x6c40d3804d09ee 0xafc38b404d8116) (w 0x13861ac85f8870f 0x2eea3b4c0bb0655 0x89e2c48585044e 0xe3a2c2c181117d))) (q (q (w 0x33623fdc05300aa 0x4144a248bf83be 0x242e2b18a0c91c3 0x33aa4e5c0711395) (w 0x4443734a0d8222 0x289613183809443 0x294612a82690e2d 0x26ea5bdc4b11611)) (q (w 0xd9c4ab4b8f8baa 0x285e08a8a1692af 0x4aa3e7c0f50f9d 0x15f25cec4ad0962) (w 0x1cb4296457d885e 0x69c0d5808f05b6 0x1d5c11c836e85b7 0x20243cd8cba8e5b)))) (q (q (q (w 0x93412e8714975f 0x2ebe4048baf0f36 0x16225dcc32f1959 0xd740cd4bbb84f2) (w 0x274c34e838306fa 0x271c679870e9793 0x41c5ea4bdb93a6 0x2f605e854c97ab)) (q (w 0x2dea5eec1ef07fe 0x26042644b7b81ea 0x41c2138bd517f7 0x305610c827497ab) (w 0x28360c085231419 0x19ac3238c450201 0x25464a88a848203 0xdfa622c9c70045))) (q (q (w 0xe0a623c35d021a 0x76c0804c599666 0x17162e2862a98bb 0x1bb450685a70a56) (w 0x2e4179894a941b 0x252e1fc83fb13ce 0x19ac0f7832314c1 0x2832634c2390916)) (q (w 0xc0c63488611496 0xee41e083bb115e 0x2b8408380f51296 0x250c4c78aa517c6) (w 0x208c3ba878112a6 0x237c3ee8b050c12 0x225c1a3861711e2 0x246c46289090106)))))) (q (q (q (q (q (w 0x292e2b38bba941b 0x6540c9846b005d 0x20545c0816d0a5e 0x19ac457866306b2) (w 0xc641dc83bb0c52 0x7a446c8a6107f6 0x2f8c68588230a1a 0x1e044a1869b16ce)) (q (w 0x21f447887dd0c12 0x225c48d8909141a 0xbe42188c50106 0x271c63e8ce30dd9) (w 0x21f4017819593a6 0x2f4335402f941a 0x1b5c61283c107ea 0x182c30684751296))) (q (q (w 0x2d1c5f18623020e 0x2dec2998ae1174a 0x23c446f87dd068e 0x250c3ba89530a16) (w 0x1ddc4ad8781131e 0x2474304877f0e86 0xc645ca40bd918a 0x182c3068475184a)) (q (w 0x2d1c5b38be30c46 0x1f740ca8843174a 0x250c28588f111be 0x18243bb895b0f02) (w 0xbc48e80bd10fa 0x231404188971212 0x25cc2dd8722805f 0x2f608983828107)))) (q (q (q (w 0x246a18cc1e9157d 0x2adc3f7402f805e 0x10a2235c4170826 0x1d5c1b7494b8daa) (w 0x28361a68b7a92e7 0x180a55fc92f1961 0x14ba5b3c52b0a46 0x148c65c4b7b9702)) (q (w 0x18a45d98b7a9777 0x12bc258817496f7 0xdc42828b1e8963 0x55258fc92f116e) (w 0x30ec6624c7780c6 0x214e4e988529937 0x1f545408ab10c11 0x104c2b888d09563))) (q (q (w 0xd5c6064ca78832 0x32c60138c0a995b 0xffa65cc35d092d 0x127e196849f1346) (w 0xafc08781170dcd 0xdf24d1c803104a 0x32ee1ab89d3171a 0x331659f868502a1)) (q (w 0xb3a4cac52b1329 0x45c3904cd9854a 0x339e15f87a699c7 0x31ea63bc0fd18ed) (w 0x31ee40d8859057e 0x207a33fc0530cfd 0x207a673c85d19ce 0x338c4104ceb8f4e))))) (q (q (q (q (w 0x33ce01c84c899c7 0x29a267ec21f0cd9 0x7ac3354a6984aa 0x98c12886e699ff) (w 0x97424b4d01904a 0x34066808257049a 0x1bf2138c25f04e1 0x20fa683c80304ba)) (q (w 0x11c20f4d0f8336 0x138454a888901be 0x345e282861e9a2b 0x2f268dc5150dad) (w 0x1a741be40bd84ae 0x1302691c4a91a43 0x1c8228bc517084a 0x94438b4d25849a))) (q (q (w 0x149c0d8425184c6 0x34a64ae897e9a4f 0x2c7e4ad8c19163d 0x7a568cad1029d) (w 0x1d5a695c5210a4e 0x12842ed4d2d8072 0x5f469581aa8943 0x22c0be870c9a5f)) (q (w 0x34c615f81b10356 0x9d2699c9a315f9 0x43c67142758442 0x7745ba4ce39042) (w 0x6ee0dd832a96eb 0x78407c8ad112fd 0x34d608b870895a3 0x34ac64c808f003d)))) (q (q (q (w 0x209469989a31a02 0x16fc3c54c999006 0x34e616485c69a6f 0xfec196831d18b9) (w 0x31764a1898f07f2 0x1d5c0778b75189d 0x313e1a3869281df 0x1ef267fc1dd19fd)) (q (w 0x22c38b4d3b8b86 0x13f41a14d3d8362 0x2f4c0f5896e9a7f 0x30643d2884d10a2) (w 0x3506304877712b6 0x2cfa693c08b1a4d 0x349c3bc4d43823e 0xc0c15e87171256))) (q (q (w 0xafc3eb8cab0762 0x3be1a580ee9a4f 0x34fa6a2c32f0159 0x3e40a74d3f8846) (w 0xe42624d4783c2 0x2a9454e85ef01de 0x24fc3c0898f1286 0x3be07f86090eee)) (q (w 0x10026a4c1e115e1 0x166c3d041e583ca 0x3d41a683709a97 0x353e437862c9a9b) (w 0x1ff26a8c0750531 0x301443b4a47948e 0x2c3c4924d5390ea 0x2c3e4298888924b))))))) (q (q (q (q (q (q (w 0x8b25c3c357170d 0xcc4f3422d860e 0x1cce0198732860f 0x26ea4f3c0331609) (w 0x15c3d54b058a46 0x2fce0198bf28f57 0x1d923b1c0330ec5 0x13a42af47658066)) (q (w 0x6e00d83ee8abf 0x2a921f7c01115b1 0xcc4d94aa58066 0xa1e13082869367) (w 0xbaa56cc2bf1949 0x442e942eb991a 0x174e20c8b9e8023 0x1da25cfc0b11961))) (q (q (w 0xcc1454769891a 0x32960198d488517 0x17c2259c5010965 0x120431545f18c0a) (w 0xd645cd447f88fe 0xbae1af82ea8c57 0x127a5cfc051173d 0x41c66b449f83de)) (q (w 0x326e18b8c9a9963 0x6ea634c24318d1 0x6ee1fd83f90172 0x21142c785951aa5) (w 0x34f60e88d3c99af 0xe0a6a4c3591805 0x34041c14beb97d6 0x300c089835d1aa7)))) (q (q (q (w 0x5c01087449807 0x3a607484ba9aab 0x1e9c25dcd0f0705 0x1e9e41f89d30f36) (w 0x2174673825715f9 0x4ec02387449aaf 0xdec1be89d300b6 0x1654468405b8736)) (q (w 0x6f406a867e8277 0x34be69782508cff 0xdfa692c25d1a49 0x2b826acc11504d2) (w 0x106a4dfc91f137e 0x30b456b404b8096 0x356e51d86ca985b 0x4944a987271859))) (q (q (w 0x207c6738d26985b 0x12bc5214d2790ba 0x16bc57f4d5d8a0a 0xd7c5654d5f8b7a) (w 0x358e2808d5e9ac3 0x1c5235ac0f70d69 0x359642382bf003e 0x273a693c3571a4d)) (q (w 0x1c5a6b3ca9d0072 0x15f65348a510afa 0x26fa6b4c2770e2d 0x2ca426249bf848a) (w 0x233e65588ce9653 0x35ae43b843910e1 0x341e4058d071529 0x341c6a4811317d5))))) (q (q (q (q (w 0x25225f5c9c713a6 0x90c1bb472d8e5a 0x35263968243820e 0x21126b6c2bf108d) (w 0x34b454e4d319a62 0x21646b088469a5b 0x345e3068d169ac3 0x216a6b7c32d12dd)) (q (w 0x332c42dc847159a 0xee46b785fb0bfe 0x354a6b7c0ed06b2 0x1baa6a9c8030606) (w 0x17f41e5812d0c92 0xc9c4b78a6115f2 0xee46b78d5300ca 0xc9e07880ed0746))) (q (q (w 0x2f4c6a08ac90275 0x4ee304877712b6 0x4ec324c51519d9 0x1ddc4ad8d1701da) (w 0x1e0432b8a810c12 0x4ee1ac896f0c12 0x2b343e685990f41 0x1e943d687d11592)) (q (w 0x4ec2fd85ff1526 0xd641d183b9064e 0x2f3c6b0413b81da 0x166c6a943278b2a) (w 0x1f4619380ed0dd7 0x1f42375c3270dd5 0x4ee1dc813b0786 0x1f5c42e85df103d)))) (q (q (q (w 0x340469945df86b2 0x19123e8c8030606 0x2d1c5c2860b08ea 0x345c49f861f0c46) (w 0x2bc2ef4af992b6 0x2e522efc3b90276 0x345c1dc8c190c66 0x33b631987dc972b)) (q (w 0x177e32485df1729 0x195c2008a810635 0xe8c2ef87951286 0xee409d8d570fa2) (w 0x241469388928637 0x29b411289388bbf 0xa3c23a82259a2e 0x54c5c282a50526))) (q (q (w 0x17943058b470762 0x1d1c32b873f1342 0x256c2858623127e 0x250c2008c2f0e82) (w 0x71c2ef8c2f0e8e 0xc6c04c83c30386 0x3f409d8d570fa2 0x2661ac83b901e2)) (q (w 0x3f668b864917a5 0x24fc4ad8a8114e2 0x18243c087770cae 0x354a09dc5ff14c2) (w 0x2f3c42d4153864e 0x2abc3bf86090bf6 0xa3e1ac80b702aa 0x256c28a8c1915fd)))))) (q (q (q (q (q (w 0x1bcc2098d5d1486 0x100432785dd0bc2 0xa3e4d1828f12de 0x43c08b82bf0ed5) (w 0x1c00487a50f3a 0x54c147859f0002 0x4ec1e586e90dc6 0x604c83a30772)) (q (w 0x1e579894d1725 0x2922000c59b0001 0x1dfc20086090bae 0x1a24557895b0dea) (w 0x40e1814f0d0e 0x19245bf40018132 0x256c3448d171832 0x100437986f5127e))) (q (q (w 0x26ba003c0070652 0x1f42004cd5d0a3a 0xee40008d57000e 0x5b440a40078132) (w 0x27d43a08c2e8277 0x1c1e181c70bbe 0x61dc80990002 0x31ec5088a690e01)) (q (w 0x45c32784230ad6 0x29242d486eb01da 0x256c4b78a850bf6 0x100437a89990de6) (w 0x182c6078224800f 0x188c5c2846f0bca 0x153463b861f06f2 0x24fc1ac85df0a16)))) (q (q (q (w 0x355c3e88ce712b6 0x1be43448743000e 0x100437886f30dea 0xbec17a82f90782) (w 0x61dc80010136 0x1e56885e7149d 0x2dc013847b1799 0x195c34d8155032e)) (q (w 0x25fc3118ae30e4a 0x1c029851901f2 0x9c23b8bcc8133 0x5540cb84c9016e) (w 0x1e3c32b869b0caa 0x146407c80990f2a 0x25fa003c00700a6 0x1bcc49f895b15c6))) (q (q (w 0x146407c80070802 0x4ec0c940078002 0x26607c85190d2e 0x1bcc00382f50801) (w 0x61dc80010132 0x2003c5fd1589 0x256c6744099864a 0x10044b786f30bba)) (q (w 0x188a04dc0010132 0x24c1e540b78b7a 0x16f44d2413b812a 0x24ec0aa41538a2a) (w 0xb441678b9f0466 0xf0c1ac83b1054a 0xee437a86890782 0x89620086f30d86))))) (q (q (q (q (w 0x199c371813b00fd 0xe8c11288d715fe 0xa9416882cf0062 0x1b0c1ac83b90762) (w 0x237a09dc4010de6 0x16dc09d42258c66 0x256c68b8c3b02a6 0x26c04c84010de6)) (q (w 0x16dc4d2409b8002 0x26c28c80010132 0x25417e84a08003 0xb4401882ce8133) (w 0x1e5406b86c91292 0x346c311409b8f12 0x26e04d8d171876 0x16041c681470991))) (q (q (w 0x11c423b85db0926 0x302c10c84510a2a 0x195435382d1059e 0x1e3c3c889530d92) (w 0x2843ac87890f2a 0x35e1a880030b6e 0x345c61d86490dad 0x5b4152809b01ae)) (q (w 0xd6411283b30762 0x2dd467f8ced0b6e 0x7840f581dd19da 0x41fa83b90782) (w 0x198c38c80988137 0x176c018847100fe 0x1b2435382d1059e 0xbf42db87950f22)))) (q (q (q (w 0xc403f40d785f2 0x262018c2d1059e 0x198401886c30eba 0x192436b863b0e32) (w 0xbe406b8d171876 0xe8c67682251526 0x78404d83b90b6e 0xfd40f681eb03ba)) (q (w 0x23c3cf409b8002 0xc0c2d386ed0a4e 0x21844118a6f1956 0xee41ac86331212) (w 0x7640f081ed0136 0x145405b40018002 0x23243e289ae8137 0x35e185866e816f))) (q (q (w 0x182455d8acd13b9 0x54e08b8a248277 0x8962fe8abd180d 0x256c4cc8a490c11) (w 0x16dc2ed875d0ebe 0x2d44000428f864a 0xaac61080088003 0x246a004c60f055a)) (q (w 0x2f4c5c84293934e 0xc6e60c8649135e 0x1ddc4a1895b1a2e 0x23c43ee83278f02) (w 0x225c1ab813b11be 0x22bc1de83bf0776 0x41dc8293134e 0x4ee3c3885c8003)))))))) (q (q (q (q (q (q (q (w 0x352c419882f064d 0x2de47180b68527 0x19543498d2d139d 0x3fc3ca878f131e) (w 0x21e460e8904864f 0xf2e68b893886f3 0x209c43a8d6b18e1 0x163c2cd859510ee)) (q (w 0x6e459043f59452 0x1bd43c7831a88df 0x1d3434289628637 0x23a418d44718996) (w 0xc6e3c78d170faa 0x2a745948039163d 0x1e043bb898f127e 0x128659386090a2a))) (q (q (w 0x233447280ff0066 0x2a922b5cc1d0f92 0x1f74250458181fe 0x3fc01988df11e2) (w 0x443e891b0943 0x7b45584001934e 0x175e3ea87c90bfe 0x7b43988b010c11)) (q (w 0x177e47488e50bfe 0xf3a327c50d0325 0xb426285e70bd6 0x29c429f854b0d1a) (w 0x167c39c89b502aa 0x152e59b8904879f 0xf3c15b800300d1 0x1afc323865d02aa)))) (q (q (q (w 0x149c48340a18142 0x7c6aa42b79042 0x2ecc29183cf8f86 0x2ecc1e746618c52) (w 0x20ec48588248ccf 0x163c2cd8595107a 0x244c485890c8cdf 0x24122c8c5910b2e)) (q (w 0x313457646859a0a 0xd2417a865708de 0xca405046bf8f02 0x291435f84008143) (w 0x3fc0198609154a 0x1b0e1a38aa48d7f 0x1b8e50285bf1421 0x269c000893d1239))) (q (q (w 0x2dec0c08b1c8dd3 0x282375c359102a 0x1f746888c3919ea 0x1d0c37a81ed11e2) (w 0x1b4c49b8aaf12ce 0xf0c1e08c4f0d96 0x1bac43e80ff1212 0x24741dd88af0dd2)) (q (w 0x269c44b83b90002 0x1ba652b88ca8143 0x23fc2cd805b1085 0x269c1dc80a106ae) (w 0x2a9202dc9a71236 0x28bc41146eb8692 0x2424000891d0e03 0x78435f4719934e))))) (q (q (q (q (w 0xe1447887dd0e32 0x246c02d887d0142 0x7b435f4719934e 0xe1447887dd0e32) (w 0x246c02d887d0142 0x3e40c9405b934e 0x343448440a183c2 0x269c685891c8d7f)) (q (w 0x31f41bd47198002 0x1cc61ab8a7f021e 0x1c664d387191045 0x2da449f87771451) (w 0x247402d862909fa 0x269c48d8001134e 0x351a000c71901f2 0x1a246a3405b823e))) (q (q (w 0x27d44824719823e 0x345c64d473f9232 0x177437d47418136 0x1d1e0f6895f07f6) (w 0x21746738d2f0701 0x176a3afc81f06b2 0x256c3538623109e 0x16dc1fc86f30dee)) (q (w 0x18bc2e5875f064a 0x1bde40f87d71256 0x1ce461881230a7d 0x254c57c87430716) (w 0x183437886f30df2 0x257c1fd85e90bba 0x24143b5c1ed0a16 0x246447480010dee)))) (q (q (q (w 0x2ad4159478787ca 0xca4149885104ae 0xc9432485771832 0xfec0f581dd17e2) (w 0x1e044a183f9062a 0x1ddc4ad8d170002 0x24b469581ac8567 0xafc0a980870e12)) (q (w 0x1f1c52d874110aa 0xd6415988e31192 0x1fec3bb895b07ce 0x7740ec877512a6) (w 0x250c1fc831507f6 0xb6a159c0010f02 0x21c4bb8b8d125a 0x296c42b82bf02a6))) (q (q (w 0x177c46687cb0e82 0x1ddc4ad83590566 0x7643ba89530ff6 0xc541fd81ed03ba) (w 0x28b43c0894307f2 0x25da159c0010f0e 0xca442f8c9904ae 0x241c52d8bf1064a)) (q (w 0x7b415987db11fa 0x250c1fc831507f6 0x43c38a2d0f02 0x203c40980fc8567) (w 0xfe40ee82b31042 0x250c4ad87fb07f6 0x1dd43c0877712a6 0xace3c38001145a)))))) (q (q (q (q (q (w 0x126c3798c8f0aa5 0xc942db828f07f2 0x54c3cd8714851f 0x172c1478847057e) (w 0x1ebc1ac892b0c5e 0x1d1c446428f9012 0x2254449828f05b7 0xace1f280010566)) (q (w 0x224a384c0010ed5 0x18ca16dc00105b6 0x77407e42b38566 0x250c4ad83fb07f2) (w 0x28b43b5c7810eee 0x226c3d8889f10fe 0x1e7e00088ad1156 0x2fc452d84a5079d))) (q (q (w 0x2dc5bf87c10aa6 0xe240a382f31532 0x14542f4860b0716 0x7640ee81eb09fa) (w 0xfe468b86230c3a 0x195c49f895b07f6 0x1e043bb89531286 0x1e1c2ff8a2d0eea)) (q (w 0x1ebe2d483590002 0xa3a37bc3e50ded 0xf9400086f70f5e 0x182c58889ae851f) (w 0x2bc0ee85150bd2 0xfe468b86230c3a 0x250c4ad8a5b07f6 0x1ddc46687cb12a6)))) (q (q (q (w 0x28b438487750f02 0x43c385df0bfe 0x16a414782db0bae 0x12042438552851f) (w 0xb6e4958bf1079e 0xb6c48381ed15e1 0x246444a88fd0bfe 0x414787db1042)) (q (w 0x18cc15983e506b2 0x11e4073428f8f3e 0xe2c68b861d0c3e 0x1ddc4a981a112b6) (w 0x3c40a742b38eea 0x187c23c8bb701ce 0x256c3448d170c3a 0x1bc437986f50342))) (q (q (w 0x3c6307800107f6 0x9445d6810f15dd 0x217417482e50116 0x19ac34784b10012) (w 0xe9c1d282a505e2 0x1e243c781a10caa 0x1f5446b88e90c1e 0x407e8315103e)) (q (w 0xb6e3ea88d711d2 0x26bc07382f7071d 0x345c30f85a10a2a 0x254c0d0895b074a) (w 0xfe455186f10de6 0x3342174c34f0c1e 0x26745d6871704f2 0xca441f8257075e))))) (q (q (q (q (w 0x12c4004885d0ba2 0xa94178866b0d1e 0x68432a83a7074a 0x16a430e87890f1e) (w 0x7ac174831505b6 0x183c1d1800101e2 0x1f5446b88e9069e 0x74c0ea881f0c5e)) (q (w 0x18bc18883ed0366 0x261d183f311f6 0x1684078c2cb0571 0x187409082f30442) (w 0xe9c1d283f91a2e 0x256c1e3838b0712 0x1ddc4a981a11286 0x17fc51687750f02))) (q (q (w 0xd3c30780010012 0x17ec1e488908013 0x3f41fc41d38c12 0x1e043bb894312b6) (w 0xc441f681b303a6 0x220c3d688870c5e 0x18cc004888b1126 0xe8c00083f3028a)) (q (w 0xacc5164009851e 0x2334472834f0bfe 0x257c004888d120a 0x2614780010c1e) (w 0x5d425884f10985 0x19cc3478613074e 0x51c17981eb19fe 0xf1c1fd83f90242)))) (q (q (q (w 0x250c49f838b0712 0x1e043bb89530342 0x17fc0008a2d0eea 0x246444a8147869e) (w 0x243ec88ed11b6 0x11540784009851e 0x187409082f70442 0xe940a383f91a2e)) (q (w 0xe2c1c483c7074e 0x2a2c4a1895b0ff6 0x1e043bb89530342 0xd3c2ff8a2d0eea) (w 0x1d7a078c60f0002 0xfe40ec81dd0e82 0x1ca44a1895b07f6 0x235c47480010e5e))) (q (q (w 0x357429e41758faa 0x33fc3398c210e7a 0xfe41a881dd05e6 0x250c56b838f07f6) (w 0x43c4879512a6 0x235c4748ce9024a 0x6ce05785410faa 0xfec1fc81dd0e81)) (q (w 0x1b644a9895b0de2 0x1d7c0d985e915ae 0x18cc1f28a5b1256 0x1f5c00081750c7a) (w 0x207c3ea88d711d2 0xfec2f4895482eb 0x6ce00081ed12be 0x6cc48281751155))))))) (q (q (q (q (q (q (w 0x14540f589ae82eb 0xfe453282f10b4a 0xe9468b861f07f6 0x254c366895b0de2) (w 0xd3c56b85f10db2 0x1f5444981750c1e 0x12b400088e911ae 0xbcc3b641758012)) (q (w 0x18f41c7848f0a7a 0x1d344a98125185a 0x3f20d9c4cb0e4e 0x7b40d98883110e) (w 0xfe468b81dd03d6 0x250c4ad874d07f6 0x1dd43c087770e4e 0x40ba85fd0c12))) (q (q (w 0x14ea0bac0090996 0x88c29e87351842 0x6ce27981c10b4a 0x7ac0f684ef19fd) (w 0xfe41a882f303ba 0x24fc56b838f07f6 0x1e043bb89531286 0x451680070eea)) (q (w 0x236c48c8895024a 0x240ba87d911da 0x21c06682ec8013 0x13f442e82650aa6) (w 0x187c2d485b7199a 0xfe4379895b0c3a 0x2d5c307892b0652 0x2c8c31988ab07d2)))) (q (q (q (w 0x440f87a70fae 0x8a406b41758012 0x3b4181838104a2 0x22ac39f875307c6) (w 0x257c1fd860f0de6 0xd5c000890503da 0x35e004881f02ea 0x22629380890f19)) (q (w 0x29fc4d5879b1a69 0x118c04441759372 0xf3c2908b548113 0xd5c5ab892b0112) (w 0x2261f183e907d6 0x18cc04483571919 0xdea044c14502ea 0x1dac54241759a02))) (q (q (w 0x224407879d1026 0x32ec41c40898002 0x75600087468383 0x754044859b0381) (w 0x214465682928113 0xc9460c8649063a 0xfe43bb895b1a2e 0x250c1fd81eb03ba)) (q (w 0x42fe86090f02 0x2406b80890b36 0x1e6c692837a8113 0x24641ab859b1082) (w 0x2600480891042 0x8c2044c9610c39 0x1bec3c240d7858a 0xe9c3a681b28383))))) (q (q (q (q (w 0x1b3449f86c1074a 0x1b6436e84910832 0xd3c1c58bb50be2 0x183c25684cb024a) (w 0x7ae1f183988367 0x14f20d9c6050365 0x24dc18d41c5838a 0x235c4498c4f0aee)) (q (w 0x21a407e422190f2 0x256c3fd8c4f10da 0x1e043bb8953131e 0x88e0008a2d0eea) (w 0x221c019831d01dd 0x88c43188830f5a 0x88e00083f90442 0x94643c8c4f1125))) (q (q (w 0x1824516803310c5 0x48c37a8220851f 0x224c1288bf3126e 0x88a110c00110f2) (w 0x1e044a183fb03ba 0x240008221051e 0x3f41938b748443 0x11c40ee88e9063a)) (q (w 0xe1a07ec03301fe 0x8744a488ab004a 0x3ec6a6869313fe 0x217418d8b75126e) (w 0xfe448f81dd063a 0x235c474800107f6 0x27fc4c440fb8faa 0x31407d86f3125e)))) (q (q (q (w 0xfe2062c8fb09ca 0x235c00083fb01fa 0x24fc6b38b1e81f7 0x145407d86f3125e) (w 0x1f5440f80c5160e 0x31607f88e911ae 0x21e41fa80010ed5 0x3ee43687a910d2)) (q (w 0x2c5435483290491 0x187419280390ade 0x2a744b18b2908d6 0x263c32b893f12b6) (w 0xd2c1a687810eee 0x160454786090bd2 0x3ec01980ff018a 0x8840048001028a))) (q (q (w 0x7542b58872818b 0x31600480c506f2 0xc741fd81dd01dd 0x1f640008a8f148a) (w 0x3fc01988db11da 0x3ee1f18c9281df 0x31443d80ef1231 0xd6433340098012)) (q (w 0x51c314880b0a3e 0x204c3ce880f1012 0x2012062c009145e 0xfe44018cad064a) (w 0x1e044a180c50b36 0x245178001150a 0x3160048a2f103e 0xfb2077c6ab0011)))))) (q (q (q (q (q (w 0x7b43ef40fd839e 0x3464505878b0bfe 0x148c26785231386 0xfec0f68a0a828f) (w 0x2ecc2ca8146839f 0x220a3c0090c52 0x3bc0a383570cc2 0x254440f40ef818a)) (q (w 0x314077800111a6 0x3be5178008818b 0x1ef20a3c5ff15e1 0x24314852b0a46) (w 0x22aa062c0c5100e 0x41fd8bd9148a 0xd2443f41d581fe 0x24c4542421d868e))) (q (q (w 0x886404881f189e 0x429986f3039d 0x14ac27e8a2f01fe 0x2411086290a46) (w 0x28dc52941cf818a 0x3bc40f80ff150a 0x752004c0c50012 0x2412077c8a503da)) (q (w 0x1bd43bb8b5d0c12 0x3bc4ff8937125e 0x18a2077c0330002 0x2c8c07741d593d6) (w 0x2600481cf018a 0x31644686c31209 0x2bc2077cd2907f5 0x8865be81cf8002)))) (q (q (q (w 0x48c090869502ed 0x256c1c580a10c92 0x183430789530d2e 0x1bcc2f485dd0c16) (w 0x14641fd80ef0de2 0x224c47488d71232 0x2252050c1e10002 0x73c2ee85ff01de)) (q (w 0x2860f080010142 0x74a0bbc0091a0a 0x73c37a85ff1332 0x40a2817707f6) (w 0x2fe20bbc00903c2 0x4946a38687127e 0x74e07c889311f6 0x78405081770442))) (q (q (w 0x177407740a18012 0x5de0f08001039e 0x8860cc80c30541 0x2464077860f1311) (w 0x3212077c1e10002 0xd5c344891500b6 0x210443d86f50bf6 0x5dc65283fb039e)) (q (w 0x78400080ef0b36 0x24050862900b7 0x24050805b1a06 0x4b406a819080b7) (w 0x197c03480930162 0x10a437f87050cf2 0x351c0aa802d0b2a 0x24fc34484c50a3a))))) (q (q (q (q (w 0x1bd42f085fd0d2e 0x166c1fd81cf0de6 0x4050838500b6 0x16e00480f903c2) (w 0x439f86f315d5 0xa12049c90501f2 0x1a41588273046e 0x2f1c36b859f0852)) (q (w 0x1ce4381865d1292 0x13cc29f87370e6a 0x2e8c28880270242 0x13246a381550a92) (w 0x1a243a1864f032e 0x1bd437c8697127e 0x127c1fd86f10de6 0x444981d30996))) (q (q (w 0x23a43ea80f903c2 0x24c482850d11ae 0xcf2050c00900b6 0x33c642883f0b22) (w 0x18424d8b5717ea 0x1f41ab8633023e 0x21e46a381550a9a 0x14cc3448743032e)) (q (w 0x1bcc37a86f90d2e 0x143404980a107f6 0x78400087d7120a 0x51402d821301f2) (w 0x24e1f98009031a 0x2664379893f0dd1 0xd5c60f40a18dea 0x240c4468d4704fe)))) (q (q (q (w 0x17fc344854b10e6 0x73c37a80a10bf6 0x16c0498ca507f6 0x2600481e10002) (w 0x73a02dc0f918c9 0xbcc1fc409383da 0x2c62bf85d08143 0x1bb2077c0091235)) (q (w 0x95c15f8153133a 0x256c1fc874110c2 0x1ddc0ee83591286 0x28b40e788af0f02) (w 0x444b85f301e2 0x208c46f88f10fba 0x1cc400480ef02ee 0x2407781771046))) (q (q (w 0x3c4250887c81e3 0x3bc4ee800901de 0x78438040f18012 0x17cc04981cf1212) (w 0x24078891d01de 0x1bd438c8c84825b 0x7840e783fb1576 0x4b41ab87311046)) (q (w 0x4b600480ef0002 0x4b4421859b01dd 0x3294380412d8012 0x2424078891d0002) (w 0x4b443e80330126 0x6aa000c00901de 0x18a2004c1af017e 0xfa41d040938a46))))))))) (q (q (q (q (q (q (q (q (w 0x43c37640ef84f6 0x91c62140f1822e 0x54e3078ce8825b 0x2b820bbc2190c71) (w 0x18346134191848a 0xc0c6aa41978e22 0xd7c1f189951956 0x60e0c18716835f)) (q (w 0x73e4fc896912c9 0x74e6308d450535 0x7760528337075d 0x3ea0f0c60f1155) (w 0x3ee1f183df159a 0x9fc56685f50b11 0xf0418b83f883db 0x105420b84d28427))) (q (q (w 0x8de2ff87de8447 0x107a123c3570731 0x1822128c26904aa 0x1bd44ad899911e6) (w 0x9dc00d42698de6 0x133409387aa8037 0x118c2e3412789a2 0xa162ca88c084e7)) (q (w 0x1ff2149c0f91251 0xd5c53142a58002 0xace0f484008563 0xfe41fd81db17a5) (w 0xc7419541db8a0e 0x15fc5fa42b9865a 0x24fc4ad864c8597 0xba606d83b285b7)))) (q (q (q (w 0xa4a178c35b141d 0x22e217bc4ad1316 0x183c2ae431b982e 0xa361468c14864f) (w 0xcb601985fd10e1 0x7921a6c21d06dd 0x141c28d89af17a6 0xf0c0ed41e59832)) (q (w 0xd462bb851b03ca 0xe341c481c30255 0x101c105846486f3 0x144c5a54387881e) (w 0x12dc09984de871f 0xac05a868c8267 0x53c23782fb186a 0x33241c6837302a2))) (q (q (w 0x1c944a9898f0cae 0x3fc1a380330e3a 0x345c3884151824a 0xf2a1b9cc3b0136) (w 0x78c35a43af9a9a 0x187c6b1861c878f 0xe9c4c1861c8793 0xa4435882748797)) (q (w 0xe945d082f30172 0x86c67c83fb0712 0xd3c2ff89430dbe 0x9d630787810776) (w 0x4c41b18ac7172d 0x9dc6a88b968523 0x2fd448b43df86c2 0x105e2868ad287eb))))) (q (q (q (q (w 0xb423686cf0851 0x26d42a484170246 0x1d0c0aa814f1392 0x1ddc3bf8657127e) (w 0x17fc07c86090f02 0x250c1a8402d8a1a 0x48e3bb895b0f02 0xea21a8cc231731)) (q (w 0x5e41d943a98692 0x102419c8464882f 0x13a45a9446f881e 0x11e6396837288e3) (w 0x41c594803906ed 0x16d42d58ce48073 0x1f3c4da8cb30236 0x18243bb893f0a16))) (q (q (w 0xca4159411b8066 0x127e12d854e8903 0xefc1de816713f1 0x1ec274816a82cf) (w 0xefc1a844a18402 0x263c3d18d4d06de 0x2512258c3491286 0x146429944c598ce)) (q (w 0x263c4ad8478899b 0x1e043bb810701ea 0x119223cc609154a 0x13461c384090676) (w 0x2512269c0010e1d 0x2f9c5c144df81da 0x163c02f805d0fa6 0x17e26f816080bb)))) (q (q (q (w 0x137e1a381051611 0xfd221dc57f0875 0x16241fa44ef8ac6 0x141e2c383f489e7) (w 0xfd213fc27f07e9 0x173c1fa45118ace 0x10e621c83f48a67 0xfd2140c28107e9)) (q (w 0x9f41fa427984f2 0xa0e14183f484fb 0xfd229dcaa907e9 0xc4c1fa453d9676) (w 0x14fe46383f48627 0xfd22a7c8eb07e9 0x2ef41fa4563950e 0x15ae50183f48acf))) (q (q (w 0xfd22b7c8dd07e9 0x28441fa457f9822 0x162631f83f48b0f 0xfd22c8cc5307e9) (w 0x2f9c1fa459f98be 0x169653583f48b43 0xfd209ec13d07e9 0x1cc1fa45ab8f66)) (q (w 0x6260c483f480e7 0xfd2298c53107e9 0x2db41fa455f8abe 0x10f621e83f48b8f) (w 0xfd2241c48307e9 0xf41fa45cf966a 0x17464b883f4807b 0xfd22ebc99707e9)))))) (q (q (q (q (q (w 0x27f41fa45dd9266 0x10ae21583f48bbf 0xfd22f0cc6d07e9 0x89c1fa45f19216) (w 0x17ce59e83f4844f 0xfd2309ca4b07e9 0x30141fa463d940e 0x193663883f48c7f)) (q (w 0xfd232ecacd07e9 0x1b8c1fa465f990a 0x7b60f683f48cc3 0x1bba02ec05d0fad) (w 0xfcc26943f58af2 0x199e07b8bee89a7 0x19e643f8d6d1011 0x1a26418813918d5))) (q (q (w 0x2b2346c50b1661 0x17423240ad80ba 0xb5602e82d488cb 0xc12347c05d1429) (w 0x17450f430580ba 0x1a5e02e8a268d2b 0x2d5a354c05d14b5 0x1740cc46ab80ba)) (q (w 0x118602e84608333 0x27ba20fc05d083d 0x17423346b180ba 0x108602e842088cf) (w 0x2b5220dc05d0835 0x1743b046b580ba 0x1b3602e87448d83 0x30fa2b1c05d0ac5)))) (q (q (q (w 0x1741ea46cf80ba 0x1b8e02e8b4e87ab 0x3152374c05d1939 0x1740e546f780ba) (w 0x1be602e89d48397 0x62209ec05d0279 0x174298418980ba 0x120e02e84828a63)) (q (w 0xf820fdc05d03f5 0x17421543e180ba 0x1c0602e8b6e8857 0x74a384c05d1a29) (w 0x17411041d380ba 0x6be02e81ae8443 0x12a1c3c05d070d 0x174287404b80ba))) (q (q (w 0x94602e82508a1f 0x1342237c05d08dd 0x7e435a405d80ba 0x2b2237c46f070e) (w 0x102418081cd0192 0xc0613e80ac839b 0x2e5c28780a306d1 0x2b21b4c2911916)) (q (w 0x1c661f784d1826a 0x75238ec27f1685 0x198c32d41d5932a 0x2412033c06700fe) (w 0x11941d9407f8b36 0x241c0ea8c628e63 0x7560828819120a 0x229239ac3e319ed))))) (q (q (q (q (w 0x3141a2834901f6 0x1fc41c81d5154a 0x17e203fc9051212 0x2422062c51106c2) (w 0x2b7c34a40fb930e 0x102419981ca83ab 0x1a5663783cd1536 0xdf41c1835d1665)) (q (w 0x46239bc07f10e6 0x2404565835d050e 0x1cdc5c6818d0b2a 0x3ec03f887313a6) (w 0x21cc08a8c4481f7 0x1cdc07d873d80fe 0x3ee03f887313a6 0x3ec45d80010fed))) (q (q (w 0x271c39e8c5881f7 0x3ec03f887313a6 0xd5c6ac407f966e 0x1cde27785f881f7) (w 0x2ffa39ec4390265 0x1fc482473f8592 0xd6c1ae802280ff 0x29023a2c2870e83)) (q (w 0x100c29f47478066 0x1654480861709de 0x100e119858f00fe 0xdba23cc03308f1) (w 0x256c30e85e90806 0x16dc30487470eee 0x100e03f88570066 0x24123a3c35f03d5)))) (q (q (q (w 0x1d415144038806 0x1d862ca89048ebf 0x1d02193c34f064d 0x97c1bf85f5155a) (w 0x1dae20188730a96 0x1dae3b587611201 0x15e23b6c2791685 0x2ddc29f8021090a)) (q (w 0x1e3c32a8c6511ea 0x3b442b85b70c46 0x44c40c85190e82 0x24042b289ed00fe) (w 0x45408680230ec2 0x163c20188730ed6 0x2b2c480476b920a 0x100c439835b0ec2))) (q (q (w 0x2e341c147618a96 0x1d863b0840310e6 0x1d042ca8aad1201 0x100c43989050bea) (w 0x14645a48a2c8e83 0x240427785790846 0x1fc482858f0b2a 0x14ec0a047618ec2)) (q (w 0x9fc32f82b1192e 0x163c2ca88391202 0x24143b0888d0b36 0x1d043b5840310e6) (w 0x240412f8b368283 0x21cc0a089050b2a 0x9341bf41418806 0x263403f42b186b6))))))) (q (q (q (q (q (q (w 0x1d061b18ce08807 0x251c49b878f0805 0x95c12d88731202 0x229430781410466) (w 0x3cc096476180fe 0x14fa079c37106de 0x15ac446476b8bf6 0x163c304827500f6)) (q (w 0x16a420189010ed6 0x1fdc47287c90c3a 0x1d84452860f0002 0x197a201c07f120a) (w 0x23d444683570272 0x17ec2fe85ff10e6 0x1fdc304861d8066 0x256c20147618002))) (q (q (w 0x100e48287610eee 0xae23b0c075172d 0x2a8c1e58089036a 0x4c451a40898c1e) (w 0x24040ab8608836b 0x2064315861d0a32 0x1fdc0a080bd120a 0x2f603f84030002)) (q (w 0x22c0268bb90a1d 0x1aa4181802300de 0x206415f8b2d162e 0x185c31189cd09fa) (w 0x922011c14100fe 0x2b8408384bd19fa 0xf844468347128a 0x1fc16484fd0c32)))) (q (q (q (w 0x50415f8b2d0066 0x55e2148342809b 0x23d41bc87351119 0xdbc49c821902ae) (w 0x100c45b8a6d020e 0xfcc00087f7005e 0x165433e87030066 0x306468b86490e22)) (q (w 0x21cc6a688e512b6 0x1f24466807f017a 0x1464026881882af 0x240412d802302ae) (w 0x192438886ad0b2a 0x263c4ad8c191a2e 0x1dd43c0877712a6 0x50447288cd0c12))) (q (q (w 0xbc03f84030512 0xcc1f980010fee 0x8e48280bd10e6 0x26004868f0355) (w 0xb8c04386971211 0xc24367840e805f 0x8c45d8141066a 0x50419a802e809b)) (q (w 0xbe02680231176 0x504017825b18c5 0x8c45d86e9120a 0x101c1e98908805f) (w 0x8c45d8141066a 0x2e6c44287448047 0x1360a0825b1996 0x13443983490429))))) (q (q (q (q (w 0x206401188a50c1e 0x2414631807f005e 0x9ec0ac89e48047 0xcbc056402f83f6) (w 0x9d4304404d866e 0x8c2a5407f8066 0x31fc08389728047 0x192468e40bd8ada)) (q (w 0x256c6a68ae11a2e 0x10d42794141925e 0x56632b892882af 0x25141b780350491) (w 0x92616588f0842b 0x23a2184c25b0a7d 0x13ca201c8e70b2a 0x1654473454b8872))) (q (q (w 0x7c00b84688adb 0x2c045c4461d8042 0x147c011868f8c12 0x187427e88e90066) (w 0x18a412484030cc2 0x1b3e2cd88e88807 0x8a374c48717d9 0x14a401142098412)) (q (w 0x81e10380228a53 0x8a101c2030045 0x149401144a38946 0x149e29380228a4b) (w 0x8a253c4a70045 0x13ac01144a5894a 0x1396272802289d7 0x8a273c4e70045)))) (q (q (q (w 0x147c011420f841e 0x148629080228a3f 0x8a0fec1fd0045 0x84401141f783ee) (w 0x83610680228423 0x8a2abc5570045 0x154c01145518aa2 0x8e2aa80228aa7)) (q (w 0x14b224ac5410929 0x1504297452d8a82 0x1506274873c8a5f 0x2faa2aac2891805) (w 0x183c5e147358512 0x1d161f98cf08e7b 0x2621e5c60f0795 0x1814093409985ea))) (q (q (w 0xb60f1802c824f 0x13bc1ae8aad08d1 0x2824565825f13a6 0x25c2cd85951066) (w 0x114c226809f013a 0x23a4201886d08aa 0x1244247822485eb 0xbd2234c8e30807)) (q (w 0xc4405842f58492 0x129c285899e8623 0x16422384490846 0x136c09b84ab015a) (w 0x23b4248848d0b56 0x4de274843905ea 0xbd4476850b0d1d 0xc3c09b42f591d2)))))) (q (q (q (q (q (w 0x4de29d84ef0b12 0x11a2187c25f188d 0x23a209bc8e9026e 0x1cc30e44038806) (w 0x136c25a84b7083e 0x221c2ff82f509ca 0x10e429d813d04f2 0x27404b8403016e)) (q (w 0x1154229844d013e 0x1fcc00088b511d2 0x1ce3678833026e 0x136a04bc3571595) (w 0x1cc2b6409d89ca 0x8a039c24911d2 0x227204fc4a70422 0x442540b784be))) (q (q (w 0x13e42fc41378fca 0x9264a78a28827b 0x1f8217ac0a9067d 0x414405433f8d26) (w 0x2a14498833e8807 0x10f2226c105067f 0x100a21ec39b0262 0x100e1b783770692)) (q (w 0x1cea229c0731525 0x1cc3b8445580e6 0x1236039864688d3 0x19aa247c0730e21) (w 0x1cc339449180e6 0x15b60398afe89f3 0x191230ec0730dad 0x1cc31d464580e6)))) (q (q (q (w 0x1176039845c8c77 0xd52323c07312f5 0x1cc4d7435580e6 0x39e03980e68cd7) (w 0x302a339c0731849 0x1cc137468f80e6 0x1a4e0398bd284df 0x328a367c07310d5)) (q (w 0x1cc19546d780e6 0x1c4603988be8657 0x31a22e9c0730ba5 0x1cc080473b80e6) (w 0x6ee03981ba8203 0x317233fc0730cfd 0x1cc49c476b80e6 0x1e1e0398d5e8ee3))) (q (q (w 0x7920edc07303b5 0x1cc1b941e580e6 0xae603982b886e7 0xeba0a8c07302a1) (w 0x1cc1a843af80e6 0x59e039816686a3 0x46a13ac07304e9 0x1cc258411b80e6)) (q (w 0x48e03981228963 0x11e21e4c0730791 0x1cc044447980e6 0x1fe039807e8113) (w 0x65a0a0c0730281 0x27a4264407380e6 0x15cc2ba84230466 0x1e360ec8550832f))))) (q (q (q (q (w 0x251a3cfc9490919 0x218a3d3c5fd1482 0x1c0c24747ab975e 0x1ec61ab85f88f5f) (w 0x2d2c457862b10c1 0xe723d9c51913f6 0x4e42d547c19a86 0x60400445ab89d6)) (q (w 0x1e3c54f85708013 0x2b8436889370e9e 0xa7603c829c8f87 0x18ca3e3c60f12d5) (w 0x84405647c98d52 0x147c31447cb83fa 0x2c6058862e8fa3 0x18ca3e9c3bf17c1))) (q (q (w 0x99429f47d78d56 0x10240fe86f88fb7 0x84420741fd880e 0x1fce1ee86970df2) (w 0x101c20480a70df1 0x149431247f786b2 0x1d7e3af80ac8c4b 0x32a23fdc4650761)) (q (w 0x81c05647878f0e 0x62409885f2840f 0xd841b186ec8313 0x1bb61e083f88be7) (w 0x752409cd4d1a91 0xeec0a341d58be6 0x31f40788382828f 0x1cc2078c79b13a6)))) (q (q (q (w 0x17ce37c833b02f2 0x246c3cdc7771459 0x2da4016851e9033 0x18a45d984fd0b4e) (w 0x1ecc48e483381f2 0x24fc4ad89111066 0x3c4411891b1032 0x225c3db81951002)) (q (w 0x3c404b8af481e3 0xcc57b40979236 0x17a450c8ae281e3 0x65628580ff15ba) (w 0x20223d9c27f1141 0x151a021c8630086 0x2c3c3f540bb8176 0x15223dbc7350fc2))) (q (q (w 0x98455640bb8176 0x37606e82e89033 0x1a174c33303f5 0x13ac5414333824a) (w 0x20e608f80f09067 0x20f628882790a95 0xf941f381ff0031 0x6608583030d52)) (q (w 0xc5e19183170919 0x8a191c4a70aad 0x1b5a011c20d094e 0x1f4c11c8949062e) (w 0x204c1b9484f928e 0x1ddc4c7881392b6 0x10ec0c448518f02 0x83450080ac90af)))))))) (q (q (q (q (q (q (q (w 0x1d401e856290b7 0x103201ec42b0a62 0x10ae03a8adf005e 0xa5e21582970ded) (w 0x330a0eac33b03a9 0xf40ea80490af2 0xa5c09a81610bea 0xf5c31986f903f2)) (q (w 0x146416d41d58df2 0xbc1c9840c8857 0xbe14b81d50532 0xbc5cb83d9152d) (w 0xbe01e858f1236 0x75603d84eb02d1 0x246a14bc58f0079 0x14c61b1813116c6))) (q (q (w 0x1efc486858b0079 0xa5c017c02f0a62 0xa5e13d80ac807b 0x2d32298c06f1911) (w 0x2b3c0cf432f865e 0x32040668c86833f 0x1ec2c781888def 0x165447d486b91f6)) (q (w 0x1c62435c86b11ee 0x13a426e486d80da 0x21ac09c8ab90bee 0x8341c9830c89bb) (w 0x137409c8c6b0022 0x5a2439c86b09ce 0x75243bc075041a 0x21cc4188877061a)))) (q (q (q (w 0xc36435813909ce 0x21ac09c807b02d1 0xe4c008883090e7 0x4626e886b0272) (w 0x57c26e819902b9 0x21ac008887302ca 0x276c572841c8023 0x576008886b0272)) (q (w 0x5745618133083d 0x21ac09c89db0022 0x4ce1ab865e8023 0x4643584e90021) (w 0x21d20aec22102c1 0x21e440c815f8b2a 0x1c320ccc39d0bea 0x6660cc874113b6))) (q (q (w 0x21f413f827b0161 0x17941d341998332 0x5bc335439d8bda 0xa5c14f416f82e2) (w 0x10ec38682610dee 0x132c03d81891426 0x57c09a81310022 0x30da0b8c19910f2)) (q (w 0x163438b41998c3a 0x28c00d806d0dde 0xa8200dc8770262 0x286c19b801b04fe) (w 0x134200dc4eb066e 0x1aac2fa839f0a7a 0x2762130c27f172e 0x312c14bc0ad009a))))) (q (q (q (q (w 0x246a00dc01b09d6 0x280414b439f8fae 0x98200dc01b041a 0x350a14bc0750b1e) (w 0x10d43e044d1886a 0x99412a849689bb 0x166442c40fb81f6 0x17b628f85528bcb)) (q (w 0x2e5a2dfc5bf003d 0x741b082770886 0x193c0b681d68887 0x4140f487250d36) (w 0x4d40b8801b1152 0x2e5c35580ad06ae 0x230448d801100da 0x1bc12c832f005e))) (q (q (w 0x1b4436881e80db 0x1c5c0378259065e 0xd843b0844280db 0x30f452f41d79236) (w 0x6c4548725131e 0x207c076810d02e2 0x1d419b82af02c2 0x4c40da8b971156)) (q (w 0x246c008806d06c6 0x1d45eb401b83ae 0x20fc48d8363172e 0x22a40828a5480db) (w 0x1b4119825702e2 0x8340da88ab0022 0x3bc287881f172e 0x6c098891b06c6)))) (q (q (q (w 0x162c130401b907e 0x246c298833700db 0x13ac218849481df 0x24345bc86f7190e) (w 0x96438e843b00de 0x4426581d70e2e 0x75c077871684c3 0x6e41f801b04c2)) (q (w 0x246a077c04902d5 0x1bc2b580a50162 0x35a058c39f107e 0x35a40f540d78a22) (w 0x75e64f891b036a 0xf7a130cc470e2d 0x327c48d8277033e 0x67e2c5890d03ae))) (q (q (w 0x12b430785191485 0x189c28f8a8c873f 0xfdc45444318c52 0x246421883f783d2) (w 0xee440f8105073e 0x4c40b8839b055e 0x24340cf871704c2 0x1d419280110b16)) (q (w 0x22ac48d8c9f172e 0x217401788c103ae 0x1d0406b8716833f 0x322c0eb819f04fe) (w 0x20fc48d80b1193e 0x260445440b18036 0x2d94082883306ea 0x22ac1a48233103e)))))) (q (q (q (q (q (w 0x176c5fb83fc81af 0x24dc39386a70dea 0x15c20cfc6cb0da2 0x1d2c1ce8647084a) (w 0x1cbc394821b0d92 0x38408384dd09da 0xdd407681a902da 0x63468f8553033e)) (q (w 0x8cc19288d701ae 0x22ac1a48033015e 0xee442e890d0b66 0x88406389db023e) (w 0x10d403a82a10182 0x141c2e5871309e6 0x445cb87bf02e2 0xbc460891b04ee))) (q (q (w 0x62c40f40d78456 0xf2c4eb80ed031e 0x35c48c860f0156 0xc9415082210182) (w 0x2e5c03a80a30466 0x16cc45581710692 0x9dc42e87bf121a 0x230448d87130772)) (q (w 0x1efc486858b005e 0x9fc110865c81af 0x38648d8b970b16 0x3d415482ab0f3d) (w 0xff41ba82cf03be 0x1cbc4a1898f0d92 0x235c063844509ba 0x2bc19280110faa)))) (q (q (q (w 0x230448d8b9700ea 0x16cc1a48033005e 0x20cc32e83b904fe 0x9402380e10b16) (w 0x243406b87170096 0x8cc68787bf02e2 0x6c42e88ab0162 0xc941fb404b907e)) (q (w 0x10c448c40c7903e 0x8340b080ed073e 0x243412f8171018e 0x9fc1dc881f0b16) (w 0x4c43a0839b055e 0x2e5c03a804b003a 0x22ac058891b0022 0x217441f802f1182))) (q (q (w 0x834419404b8036 0x722063cc9f008e 0x14dc0ef8173077e 0xab424e86910d1e) (w 0xb4c45485db0552 0x1b2449f86a7059e 0x2cfc39787290e56 0x141c2e581ed086a)) (q (w 0x443ea88d70b16 0x2bc2d98033064a 0x47c1cb802f1182 0x5c464f80250bea) (w 0x162c2e7402f86ae 0xe540ae402f805e 0x8cc063802f0726 0x243464f804700de))))) (q (q (q (q (w 0x243403683630f7e 0x22ac02583630f7e 0x6c42e883f1236 0x29e413f401b8162) (w 0xd7c0da81eb0f7e 0x20fc48d80b10036 0x22a40828a188037 0x2b7c37c8b18805f)) (q (w 0x4460404b87ae 0x6c036c7fd13be 0x147c29287788037 0x31e2cb88588163) (w 0x1e2a06bc2cb10c1 0x31d2070c51f0a4a 0x148c69b415d8a56 0x2da20b9c6270c52))) (q (q (w 0x54460b418b82a2 0x67e2ca885c831f 0x2a4442e41a990b2 0x5d64e38174836b) (w 0x5d44e380fb0bc9 0x4dc442835710ba 0x8e275802281f7 0x218207dc0fb1089)) (q (w 0x163442e417583d6 0x75e12a881c8393 0x125c13d86f70e31 0x8cc0768291053e) (w 0x279c3d38aa5100a 0x284c21d870109d6 0xd2442c807b0312 0x132c07d88611092)))) (q (q (q (w 0x217441281370022 0x9fc0ba40fb833e 0x209407d835f0392 0xbac2cf8c6082eb) (w 0x35c0e4c27f0e82 0x209407d817510b2 0x165442c40fb826e 0x7ae17d845282eb)) (q (w 0x261c42e859b01f5 0x12e13f804a81f7 0x101a07dc0fb10c1 0x2dc29f41cd839a) (w 0x836361884483db 0x2da10dc42b0eed 0x5d205bc85d0b2a 0x43c08b849713a2))) (q (q (w 0x2dc42e88050706 0x10ac3cd40b7836a 0x217407d8847016e 0x217407d8847041a) (w 0x43e6598a3e816f 0x17d41ae8819092d 0x3b412f837f0562 0x6d642e8175016e)) (q (w 0x2a42106c353198d 0x10a20dac85d036a 0xfbc24b42218f5e 0x19b430788490606) (w 0x70c08f8b9d0a7a 0xc1c07884ef0772 0x86410f867d10b2 0x1dc424782170476))))))) (q (q (q (q (w 0x1e9468b86491832 0x21741a385ff109a 0x3d408380fb108e 0x41440280ff0fca) (w 0xd1c06b836f12b6 0x1dd44a98777016e 0x17fc3048781131e 0x3ec42381b5108a)) (q (w 0x50442340b790ba 0x1ddc42687a501f6 0x209442e85ff0c12 0x211407d8847016e) (w 0x157205bc861036a 0x9441c040d7897a 0x70e1ad8cb8836b 0x1cca115c5131655))) (q (q (w 0x17fc0b0811f12b2 0x161408886c084c3 0x3ec67c884684f7 0xeec3c683fa8543) (w 0x4dc27580fb108e 0x1e9a070c0e107e6 0x252409581090432 0x1304261803701a6)) (q (w 0x123433b867d173a 0x34e0008bdd1746 0x21142aa83291049 0xe46a686388213) (w 0x424145836f0432 0xd3c42687a50ad2 0x217407d88470776 0xa2e4c783f3026e)))) (q (q (q (w 0xfec09680b90919 0xd3c6a6836f17c6 0xa2c42c81090776 0x263c49f838905e6) (w 0x1dd43c0877712a6 0x21343d281370c12 0xeec1a783f30bfe 0x38466e88050542)) (q (w 0x2e642e80fb108e 0x2e4070c0b710bd 0x3ec51688468173 0x2e437a899910ba) (w 0x15dc1e181008173 0x263c4a1876b18a2 0x32c467989f08203 0x2dda084c7cf0916))) (q (q (w 0x13bc69b88190d82 0x28a442c882510aa 0x21242ca858f0b36 0xa2e313885d0172) (w 0x1e2a150c7d11a6d 0x189c15082731766 0x49e29b81268543 0x2f4418383b90769)) (w 0x24c40242af84da 0xa2c3c0898f11c2 0x6a469b80fb108e 0x938c4e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,532505),(3,66526762426390),(4,8117553783566880710804),(7,14942159955973048942596),(8,100616656592982),(9,120409074008211),(11,14631403653),(12,9408681745840482754707),(13,12281905192),(15,14631403667),(16,14631403683),(17,10268844128),(22,36573695829053720991342617),(23,3579060192607648120861),(24,6085386449600359341903236829511696),(25,974901),(28,1531393206217252869),(30,106115154387097),(31,108313238093957),(33,869294787264938012),(37,869299743725264998),(38,97318390276254),(39,89070240825351),(44,95668116070537),(45,1531292598621413401),(46,869297543762411673),(47,93093191757563248995917877),(51,22970623698441270076710916),(52,1188972292932182020),(54,12282167416),(57,119697676230352541602906178),(63,309521583590816968709127970822),(64,125906229469332),(65,4612140932570844381229),(68,170159129985684600992166132798790010339334),(73,1139505268087234604),(75,17047134377),(76,111233572103004958306590767),(77,208915598516269),(78,118211594469472),(79,118760208998496),(80,1441187619047596071),(83,102816283893919),(85,4612172439626294001684),(86,11678236816),(88,139103052955744),(91,11543748652),(92,94562362548268),(93,1585320401457348625),(94,119997251088368065889583110),(98,115461003173990),(99,125355868651561),(104,968380035307593881),(105,2158008168975580149895968804532709289336617903211266891782),(107,124826092412243085760020501),(110,104466155217043),(112,16912842796),(114,124256760553619),(115,427414925790639929054189556803002207272983),(116,14363025563),(117,53199119357137855168643125),(119,7969880736940317278341),(120,1396146124611698710),(121,983017482207241834321506705414),(125,12282331180),(126,7084410014100092207265),(128,1072086601833347569394869575686),(132,7971828866552503143702025703014406),(135,4612231018860734283796),(141,309521583406354028272185147398),(145,113945870481970540329541638),(147,3813571725621935590526700506171718538637737990),(148,10256632915856673923090),(149,10256777031044749778962),(150,119989614136321549866778630),(153,824258248953741414),(155,105564660236332),(157,1067479020398903340),(158,124259512238235),(159,819742003801809042),(160,126035128678111334384345094),(161,963870386419851410),(163,544971292999606304),(164,109413689352324),(165,1576312102154035230),(168,1535775305380569113),(169,208915598368813),(171,124255954845767),(172,130869799033477313912315924),(173,207266331418721),(174,1139532213303615532),(175,125356406153268),(178,7969961814379671527572),(179,63140865363456567636623088149843804166),(183,2150123604822501389363800002658310),(184,824257699197952052),(185,1139536611350126636),(186,125355869282348),(187,2028404381750012643538557139468292),(193,6899811954128583688312),(195,7121285483450284155034),(196,8449433037409784758374),(197,3394592752970265468948),(199,4612122915423690072089),(200,1387164214258737197),(202,4612172460517014929433),(203,8707894651356564594708),(204,32040076422541273087885342),(205,815244452360765560),(206,995364245246312501),(207,11543552044),(208,3383611),(210,68727597342749),(212,15302230060),(215,9408979014204228296861),(217,37782474029666570345046041),(218,8449559144798098718866),(221,6490608786370463900501393728012294),(224,4464643526332030230569),(225,815249950388551724),(226,1576312652513886231),(228,8449451059505949515878),(229,97318457319579),(230,106115624132759),(231,563000534916046868),(232,729669461565677688),(233,779215655409057950),(234,761196308224720992),(235,8449424031860602847276),(237,7708107968794513469805570184945670),(238,6862968011074758123653),(240,102262970998904),(242,7708107968794144530410048858595334),(243,1585320401322614801),(245,19042721724458782177755142),(246,71335072781293328414834732),(251,88521357631584),(253,106114550341785),(254,106115624149088),(257,88521223381088),(259,783714856452989024),(260,106113677893728),(262,11437512780695071793171),(263,106113677860960),(264,106113677795424),(265,1441187618577834029),(266,6247705145132832023588402897420322),(269,207266330681364),(270,102266795630643),(272,32040223973968167576289284),(273,1540295949585768470),(274,66526762426438),(275,8338820134109770457190),(277,4612235524110300225565),(278,100067035119783),(279,208915598680123),(283,544971292731088928),(289,169328347815941),(291,104465887043750),(292,544983388030222384),(296,1031440325292630162),(304,396187059444770749425616609333),(308,1445724207983632413),(309,1026915284316102803),(311,163424709428498568361369796612),(312,1031423831544315944),(313,130307430506668),(314,933444573017611153173440290822),(316,92919941062758),(317,76472638606801127431446681),(318,96218610196582),(319,100616656707686),(320,100616522457190),(321,100617059360870),(322,12885729344),(323,1031424381568589957),(325,1693492559655477292),(326,10847144907794593128457),(327,206720401309817),(328,77075773269958246540673171),(329,10330613578273650876441),(331,9408663729242681450617),(334,792726454291169425),(336,139099764424748),(338,10201530433),(343,93698650877128283875893301),(345,1441205211434975261),(346,1139530564975902900),(347,9298154421375527026716),(348,237704134395291305010513772550),(351,102815948365981),(362,842273747243344016),(364,563016481794523195),(365,229256563752980),(368,4612235524110300315745),(371,58337054131054968615149713),(372,869292046204280985),(376,99517413482644),(378,97318323159199),(379,436896996301971481),(384,761200156850913382),(385,104466155282579),(386,131403519107230),(387,1396149973036736550),(388,1062975417752035430),(389,131403183644834),(390,824251650809790550),(391,1031423831812808851),(392,16040583271),(393,71938096822548198619160678),(395,14610114067294798987270),(396,1441205211434950685),(397,841863911329520697180749733913),(401,990910676015915104),(403,124826203092707527279206455),(405,237698391407338813264566026246),(406,117659824758903),(407,6752296556031584272520),(409,544987237797257241),(414,105564995944616),(415,5756068764664751079452),(417,66526628208708),(422,1387210952025743396),(424,435577547887050109217807182445045920972806),(426,4605269960899894192796785007392835296508821508),(436,5172475017940714187043991700316308),(441,1783634368037142573),(444,6288235307460345269194200354848786),(451,106115422879897),(455,1711436584387452957),(468,11585104749883287748634),(470,779215655408902277),(471,63144577091458477837188633433221414916),(483,3578907060873059311624),(484,123324453689205225219964973),(485,4612172441275964211226),(487,14631403698),(488,106115422715932),(490,106115154387101),(495,77075773301490041740353689),(496,66497819985342022083092628),(504,1144019321196298385),(506,68311540670582851644719204),(513,1387210950280912932),(520,89070240825411),(523,855786745484271773),(525,108312768168068),(526,109412279795844),(527,116009349562500),(528,124805442584708),(532,1459221259950268420),(537,1026939475584942212),(539,21878325319),(540,14430036070),(542,57430728741750718665261158),(550,5756068764664751079445),(553,19042721724462630468452358),(554,14611532742963090702365),(558,1824016129241743426),(559,7010586994713040208025),(560,112710814679172),(562,106115691405456),(563,120407396073604),(564,309517956370640773950334025734),(565,186927177818165),(567,106115422855321),(568,968374535937269896),(572,37783396272289715241459718),(574,2398315445104255696916),(575,16980254925),(576,1441205211434917917),(577,7121267459704650645606),(581,14499438098204019703812),(582,1783450743219552262),(583,1783483732595408962),(584,1765436344710070278),(585,1648378493627318318),(587,774708206148550700),(588,139103053308061),(591,9335083949869669654697),(592,7932969239342459592852),(593,14027432032),(594,114912723607648),(595,14026940512),(596,12148121763),(600,1072085392907527956964718223366),(601,4612217496515839189062),(605,815232906213392424),(607,20771662180297450013076752979150012437),(610,563000534647611412),(614,1878069767647240212),(615,125358956970084),(616,1540340484102078551),(617,729663412841750553),(618,1540295950055694343),(619,9335083925677795622956),(620,186931809394770),(623,414376249386246173),(624,124258908332213),(626,14564384864),(627,119311441272928),(629,14563876960),(631,15369789542),(633,124258102853734),(636,1841997538375368710),(641,12986944727088997072925),(643,130857051668582),(647,95668317429913),(648,15235047526),(651,1531279404146728989),(653,208915598516253),(654,186922480279572),(655,139103053766752),(656,121510732996704),(658,139103053652064),(659,121509793472608),(660,139103053258848),(662,1135028616763637857),(663,995415378107793505),(665,140203772993638),(666,106114214789265),(669,125908511146086),(671,129757741351014),(672,118207768846438),(677,124259243704422),(679,129757741686886),(680,120960775880800),(681,120960239009888),(683,990910679237263456),(686,15237560108916392214578),(687,968381683366830182),(688,2150187987981889525463080228667396),(689,7121267469050499432550),(691,8338820134109770432614),(694,1837526928123854914),(695,8449577159745693040742),(699,175926222970927),(702,1062975418288717944),(703,855784545454309478),(704,66524010659865),(705,1338772747384774692662241008984070),(706,9335038892430503157908),(707,129757741613158),(708,130857052069990),(712,140200685985894),(719,8449369985366539518054),(720,125907370295398),(722,118211594076262),(723,17047437516),(725,968374535467090016),(735,1139541013222342803),(738,139102986543277),(739,1031432078418583654),(742,1031423831812915353),(744,1031424931995656294),(745,30529029805961730265759748),(746,139103053258885),(747,130857252995174),(748,534854781218009700555769921681),(750,118209782161510),(751,9408663734190483832934),(752,100616253915238),(753,1139532214645030940),(758,1139531116207931488),(760,1139536611954237542),(761,7121285483450619732125),(768,9297888682611179692156),(769,119860458881048),(771,89462908966927663184003080),(777,108862993883238),(778,15053101678127867445306),(786,139104060285024),(789,125906632220845),(796,2028404381750012634529708617285636),(797,1751958535203815490),(798,125907236061286),(799,1139536611417333862),(800,1825580282690812405835944039596036),(801,14794586003383372529668),(802,1806001730732261442),(804,25502392397),(805,15089733908562725355524),(806,1031433178601300070),(807,10478187500625012670484),(808,1391681010508791828),(809,9334975827192111595665),(810,3449173),(811,3547417),(814,855784546461098086),(816,139103590522982),(817,3219725),(819,10330613559580208341014),(820,175938973737005),(821,262470491963644309505084358662),(823,1139510222802329644),(824,15532708014095745040434),(825,53171270007002193249724695823788670982),(826,125354527105048),(828,6715348961458999623708),(830,3252503),(831,3173083200348500451344),(832,17114341563),(833,3350807),(834,16979525728),(836,7969961814379738693785),(837,238718270189019144),(838,563016481794523233),(839,188180789725234124029280960516),(841,7707625161601091249870353375412230),(842,106115422937257),(843,140200686117008),(844,3514653),(845,3547421),(846,815240603264786552),(847,124258908168355),(850,125909249663140),(851,3481969),(852,140200551866512),(853,140200551833744),(854,3252517),(855,3186983),(856,972866589752885380),(858,106114751766686),(859,3547433),(860,3219755),(862,99517815881786),(863,139654957080672),(864,120409074065540),(865,66524144902164),(867,3481901),(868,3547437),(870,97867407704196),(871,1837526928593756226),(874,3219781),(875,980545228758551464768329465862),(877,3449143),(879,3547447),(880,3252551),(881,17114341520),(883,756693807639068712),(884,125908914118820),(885,66524413337620),(886,1441187618577842223),(887,1026909785281298532),(892,106114751733918),(893,21542936694),(894,729668911339962396),(896,8449581672142420123801),(897,3252549),(900,124257364779170),(902,810737003167514676),(903,864780198695960640),(904,15089873537195483340806),(905,104465886945443),(906,819744202422255670),(907,89070240825464),(908,55314776475501594624000133),(911,729666712316706840),(912,1134996176338190460),(913,169882935984220),(915,3383639),(918,983017480915911197966488092676),(920,869297544366342288),(921,1396149973036736534),(922,815244451554738204),(923,125908175700070),(925,1349327125036917482225952340681735398781763590),(926,4612140914428902522921),(927,16980410413),(928,100616455266451),(929,3514721),(930,58337054131051667529867317),(931,140200283398310),(932,124826092412248034099478578),(934,188030850613255),(935,3481957),(937,140200283398314),(939,14647012061241271173124),(943,6494037633200664330393),(945,2029380559781438365718),(946,2398342472200383283220),(947,869299193298362528),(948,237708969987889299084955287558),(949,1072086601833347573243160272902),(950,761198507919089766),(951,6288081817707545731848874188267570),(953,11474406286437630132246),(956,14631403640),(957,119860458913820),(961,1139532214243139642),(962,1441187619047579689),(963,1010273924621856611163716468781),(971,262472608100405034160608231430),(977,175926223028265),(981,819748044538282012),(984,124258908299445),(985,869297544702009446),(987,815244445179150360),(989,119860459208768),(990,119860459110452),(993,37782916814578032423903268),(995,4612172457768638652436),(996,17114292368),(997,106114550341728),(999,186923151171603),(1000,16980336736),(1001,1441205211435065375),(1005,1062975418288939110),(1007,545000430460313632),(1016,911234489611508778457467584558),(1017,1148524020670734432),(1019,869299194237984937),(1021,869297544366473360),(1032,990879889489035277),(1033,126041880452160737409081350),(1034,104466155479194),(1036,125909249368197),(1049,761196308224704608),(1050,119860459012136),(1052,1396198901304172582),(1054,118208842719334),(1063,435612606904196111780845518657596449406980),(1064,13909408017817864085510),(1065,815244451823919128),(1067,69218899275718010443341960),(1069,95668317397088),(1079,9335119980317432512564),(1090,12282405028),(1092,12550840468),(1108,1531277205458821149),(1113,125909249466501),(1125,1531277205123080217),(1127,61662227405367295362703414),(1130,7896030720147173081237),(1132,1441187617906696224),(1136,169328482099229),(1143,138553096503420),(1148,1139541012483776632),(1167,175926223028269),(1168,1441187618846335021),(1169,62870636635070971071570060),(1170,8412539553111730233465),(1171,12618104419006816903193),(1175,3416373),(1178,208915598770235),(1179,3449141),(1183,3416405),(1184,767587811868264345315175751730),(1185,3547457),(1186,169328482099220),(1187,169328750534692),(1188,14647012050793696116740),(1189,1769969634238832644),(1193,3383607),(1195,124259512311955),(1197,3416445),(1198,3121473),(1202,169328750534676),(1203,3514709),(1206,1387164214258737193),(1207,545000430460338208),(1210,1387137825644060713),(1211,8707655931444088512657),(1212,6899798442230055862412),(1214,1387141124380270633),(1218,37783433399989785114329138),(1219,17114341559),(1222,208915598884965),(1223,3547445),(1224,2398315447853504561184),(1225,990912328639176863),(1226,139103590523037),(1228,3449209),(1229,1585320401457127453),(1234,4612172457769041264672),(1235,2089023),(1236,125908175700131),(1238,16979525660),(1240,292170473846215003929512673288),(1241,18740379584583234373206036),(1243,119307280253014),(1244,117659019452502),(1245,139103590645933),(1246,3062402729309374701572),(1247,3726535070953660391469),(1248,544986136003772441),(1249,16980418733),(1250,7121258459103539544200),(1251,12147957907),(1253,1031419432960991365),(1254,208915598770205),(1255,186922815750164),(1256,15369412771),(1257,12148088995),(1259,37783433354926297895436300),(1262,17047027833),(1264,563009332552376345),(1265,563003285574164509),(1267,66526963474461),(1272,1387138925356941332),(1273,869294245496037512),(1275,563017030140878868),(1276,208915598639163),(1280,88521357598816),(1286,6174449683),(1291,99517413400709),(1294,12148162581),(1296,50780861876043571369492520),(1297,1585335794821365792),(1300,25233924183),(1301,972895730300870809),(1302,25233924151),(1304,6085460710890110692861538700902412),(1305,1711436584656273453),(1306,140200283398294),(1308,1026904284635504661),(1309,1860053724232704050),(1310,106115624198313),(1312,20737630326),(1315,11275534360),(1316,208915598860396),(1318,139104059588636),(1320,1031423831544316024),(1324,1441187618846269481),(1326,1535757713060167700),(1328,544971292731113504),(1331,11585104753182225391642),(1334,208915598639155),(1335,104466155413667),(1336,22817562644),(1337,37782326356633139330547744),(1338,131403384955016),(1339,1787984032748314628),(1341,1540297599323136022),(1342,169882936098924),(1343,12282405012),(1346,206718655995932),(1348,120411020517574),(1350,1139541013222342776),(1354,12550840484),(1360,1396215947962236935),(1361,4612172442925231693872),(1362,66524010659860),(1363,562985691509088301),(1365,968374537145335961),(1367,3514649),(1369,12483649703),(1371,1531268957846544409),(1375,1878051625705439252),(1376,84628386469267435451236372),(1380,1031423832416952468),(1381,125906229543081),(1387,11437373172956055093273),(1388,76774906955189633609343124),(1389,563016481794433083),(1392,169328482099236),(1395,563016481794433044),(1396,102265856663610),(1402,17047519353),(1405,7969714102104837202053),(1406,102816485245076),(1409,1711436584387567645),(1410,1139536614504374429),(1412,414376249252003860),(1413,106115624181929),(1414,96768366002329),(1417,208915598770273),(1418,14351864145614343290884),(1419,8117346601489669456017),(1421,8117409653533988520083),(1425,17114292407),(1426,7896021708000048857174),(1429,563017031751745628),(1431,819754096349077556),(1436,4612231004563391750185),(1439,1540295949585793046),(1440,69218936097140866101854232),(1441,92919873962137),(1442,186925231865924),(1443,229256563753028),(1444,207266331197508),(1445,208915598639149),(1452,1148518520494489624),(1453,105564391546944),(1455,1387138925357015081),(1456,100066833408054),(1459,1139532212296941592),(1460,186923151450132),(1461,6085386431465328322524682710548484),(1464,11437661434118532382758),(1465,1135028616763637789),(1467,124259512541362),(1470,117659958976631),(1472,995415926924337330),(1474,22817767491),(1475,99517815881782),(1477,208915598884941),(1479,1139536611417235589),(1485,125906229543085),(1486,1252046328155013143),(1488,96725650673923516201844767),(1489,1585320401322631191),(1490,563017031751745633),(1491,4612235516962065121300),(1492,124259512262803),(1493,186926976614468),(1494,99517815881848),(1496,369324309858033669),(1497,2072781),(1501,9335038892430503157900),(1503,169882935853115),(1504,4612235516959112183844),(1506,12147916947),(1508,99517144965240),(1509,963870387829194903),(1511,102816485318825),(1512,11544125607),(1514,454914143456477189),(1517,864790645600100416),(1519,3456776133339972999802994985281808532812906500),(1521,1441205211435032607),(1522,1135009372893569078),(1524,119860459159610),(1533,169880721063956),(1534,16980484301),(1535,16980410540),(1536,3578961113415846068253),(1540,534854781217969167059612000392),(1542,99517749108905),(1545,10256632915856673923093),(1548,25502392427),(1549,436896996167925789),(1550,68725986730009),(1553,1441205211434917905),(1556,4612231007312170688537),(1557,208915598680155),(1561,1148520721598955670),(1564,1441205211434975257),(1565,208915598762029),(1568,5903674260050381267080),(1571,99516809420947),(1572,972864940955304072),(1579,14021056788619290443796),(1581,981896881436541108),(1593,815249400431583365),(1596,11275116584),(1601,982944340424173133789904551940),(1608,5903665253400882323589),(1610,16979878045),(1611,100617260679327),(1615,100617327509624),(1616,1657385143259897873),(1619,1603406818917769252),(1621,986392784549593245),(1622,100617462063273),(1623,37782658542141654044090388),(1624,118789505977467743968075782),(1626,1031423832416870548),(1627,1531292599292821524),(1630,90673421260580225223573545),(1631,1067479020399337635),(1632,2080809),(1634,35666521727366105403654152),(1638,138553766903917),(1639,15301640233),(1641,125355600846948),(1642,83570937208853),(1643,9334863242146812952620),(1644,11068816619138860818468),(1645,1031427131153162388),(1647,1387137825308483604),(1649,9297974253752610160668),(1653,815240602996113436),(1655,208915598680141),(1658,175928370536465),(1661,747663515687092310),(1664,815242252061605928),(1667,54709870785283662161444892),(1668,139654957080733),(1669,17047724189),(1673,9335083917981214146600),(1675,25502392411),(1680,815249399961821304),(1681,815249400700018808),(1688,544750141209182833666945351724),(1691,9335119980317432447020),(1692,130307430383661),(1693,8744788135111843749940),(1694,544745909304731395811626336376),(1695,121509256306775),(1697,1540314093608165446),(1701,11275280391),(1702,20669964307),(1703,9335083946572611223604),(1704,6494015113553259995281),(1708,1031423832416788613),(1709,1391679362986172466),(1714,539803519245128170964003504172),(1717,896315288739037236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ddc2868b6910a9 0x3b40898565100a 0x35640eb8381092e 0x4c049884506b2) (w 0x24fc15081a91a6e 0x4dc313828b0eee 0x38405c884907e6 0xdec08a81c28027)) (q (w 0x83c0b540938706 0x75c06340b989d6 0x1f944e380931a02 0x31e0ae86288127) (w 0x182401681590f01 0x31c40280f9033e 0x3ec423885d0bfe 0x24e07080930542))) (q (q (w 0x2014063c1051549 0xd1c2cc885902e6 0x211c42e8093108a 0x12843f240e181f6) (w 0x3b408280ff100a 0x24c42280131096 0xd1c0708825154a 0x211c42e8093108a)) (q (w 0x38605b885f01f6 0x2dc42f817302e9 0x129c2a940b790ba 0x163c2c886e30f96) (w 0x41460d8b0909fa 0x215425680b7100a 0x4c425886101c2 0x21740498845068e)))) (q (q (q (w 0x2c32009c0fb108e 0xba402e409384fa 0xdf41ae8d0080bb 0x224a05bc2890706) (w 0x6fc32040e18036 0xab430883a9074a 0xde207dc34908b6 0x7dc10341378cf6)) (q (w 0x576428860882b3 0x12420b9c7ab1051 0x6a0bac1df03de 0xf5441180f7154a) (w 0xd2401e88010512 0x25c43e8695115e 0xf7437c419f930e 0x28f20d4c409081e))) (q (q (w 0x6a60d481fb07b6 0x2c2c4f980790d2d 0xa1c20d8578837f 0x2b2c04085f506ba) (w 0x2ffa0e1c9d304be 0x6fe4c381c3037e 0x26920e1c44d1549 0xf941d841d783d2)) (q (w 0x111c06580ee83ef 0x75a065c4490866 0x43f340ef8a26 0x81e285861a83af) (w 0x3282145c6a90c6d 0xf0c31b866b0b96 0x30ec3248d170772 0x1a9c10983f90802))))) (q (q (q (q (w 0x1ddc3be894312b6 0xa8619285b70f02 0x17fc158c60910f1 0xa8443e42cb90f2) (w 0x219c16588690f52 0xb2e2e8865c8543 0xba647785290ef5 0xade1748525056d)) (q (w 0x4a174c0010fc5 0xd2460d425b84b6 0xbce00087f485d7 0xb3c013847b00cd) (w 0x30ec0b34067859a 0x24dc363878f1462 0xa401383770da2 0xe02880050006))) (q (q (w 0x183c1a48d5b02cd 0x28c2002c033128e 0x1ae4006844f0d1e 0x1e1c339400d8922) (w 0x34013c3c90c1a 0xacc61d800508a6 0x124435c80030e22 0xfe420081df00a2)) (q (w 0x2b844a38452800b 0x14411e83f90da2 0x308c18f840103be 0x24dc3c780048053) (w 0x343ab836f000b 0x123436386b90006 0xacc11e80290922 0x10040ef8c2307f2)))) (q (q (q (w 0x19a001c051063e 0x29b2006c23d0d8e 0x1e44368836f0a16 0xacc11e82f9001a) (w 0xc7c61c8c2307f2 0x1b1c0028946801b 0xc7c00680290006 0x9a001cc23047a)) (q (w 0x14ec48840059876 0x43fc400d91fe 0x49407f8cc4804f 0x19e5df89468053) (w 0x59e2db872315c1 0x8400b801f0839 0x94e129801286a7 0x4a1b1c7db0025))) (q (q (w 0x13ac2a84377960a 0xe4e2db8bc086ff 0x12b4092877315ad 0xe5e28f84ce872b) (w 0x150403885e10d99 0x26dc23881390d12 0x17743f3439d91f6 0x17fc19688630002)) (q (w 0xac643c82b10bf6 0x182c23a80370441 0x2cac3118b4705b6 0x4a110c95b1a2e) (w 0x2d043fc439f9376 0x1fd42fd8595148e 0x99400943a98bfa 0x147c292860284cb)))))) (q (q (q (q (q (w 0xf5612f86a48793 0xb2a1e4c3c90c51 0x1fcc0fe404b8096 0xfbe4298a7e87af) (w 0x1f840f483a90fbd 0xf24656801307de 0xc7424643ef948e 0xc7667a87d30dae)) (q (w 0x4b43fc8b671375 0x213c4a38013063a 0x3d40838943131e 0x279c55287810fc2) (w 0xea43cc87ef0c12 0xfbc3f383490792 0x1f9c4f383c88753 0x6bc3f043ef87de))) (q (q (w 0xea43f5880107de 0x6be4008b590cea 0x1ff21d4c9c30025 0xd6c65a41af835e) (w 0x8fc1068bde87df 0x8361a3836f128a 0xfde0b480d902d5 0xd1c106823506dd)) (q (w 0x2e74341856c841b 0x11bc009442b895e 0xb8e17180128863 0x4a02ec05d070d) (w 0x1d1400942bd857a 0x66221dc4790867 0x8aa0ccc1bb038e 0xcec23241bb8c1e)))) (q (q (q (w 0x22115c3870fee 0x7a453040098a46 0xce619c8012870f 0x4a12bc2570025) (w 0x99c0094337866e 0x98e131801284cf 0x4a125c24b0025 0x1704009425984b2)) (q (w 0xbb617680128887 0x4a172c2e50025 0x23c00944478b86 0xb1616482c4811f) (w 0xd02161c2c90585 0xb2404843418592 0xcd619a80128123 0x4a045c08b0025))) (q (q (w 0xb242e442dd85ba 0xcc619880128893 0x4a16bc2d70025 0x21400942df85be) (w 0x21e0438012810b 0x4a226c9c50025 0x2c5c00942d585aa 0xb9e1738012889f)) (q (w 0x4a185c2c90615 0x25dc00940eb81d6 0x11be35a801288b7 0x4a238c7670025) (w 0x2f3c009447b9736 0x125e1648bd0892b 0x4a250cc0d0025 0xb2419e44af9616))))) (q (q (q (q (w 0x61e1648186867b 0x4a1d6c3ad0025 0x2b6400944bd94de 0x14a665f801289bb) (w 0x4a298cac90025 0xafc009453799b6 0xf861f08012857f 0x4a29ecb8f0025)) (q (w 0x348c00945559396 0x15ae31580128acb 0x4a2b8c63f0025 0x74c009458d9a7a) (w 0x164647c801283a7 0x4a0eec1dd0025 0xb2413542f185e2 0x127e24f801284d7))) (q (q (w 0x4a2e0c5f10025 0x171c00944a98952 0xc2618480128b87 0x4a026c04d0025) (w 0xda400945c7942e 0xbd616482f486d3 0x4a2e2c5c50025 0xcbc00940198032)) (q (w 0xabe16482ae865f 0x4a139c2c904e5 0x9ac62340139a76 0x14a629485748593) (w 0x1c7a2e4c0271179 0x7c00b84d389a6 0x271c2e386ee8b9f 0x43f445d185e2)))) (q (q (q (w 0x110c2bd45dd9102 0x15ee01085ce8887 0x20dc3f1818f1081 0x173e00087fe831f) (w 0x250c4c78351128d 0x8bc0e7879501ea 0x142c4c245e18a16 0x17961a480330c1e)) (q (w 0xada002c7110009 0x2c6c2c645f18a3e 0x18e20e8c2bf03a2 0x207a2c6c21f0ba6) (w 0x16dc34645d38b1e 0x20842f886288bf7 0xe2c2bb80d28c07 0x250c49f87430712))) (q (q (w 0x1e043bb877f12a6 0x17fc1a78a2d0eea 0x62469c83ac81a7 0x31403a87410dfa) (w 0x34c40486ab04fe 0x147c27a859b1006 0x13f431983b90ef6 0x203c3ce86291766)) (q (w 0x43f0880b103e 0x31631385d31046 0x6a40e181bf100d 0x166c1a7881f1006) (w 0x34e40f89871012 0x9420dfc6170be1 0x221453f87b101be 0x34c41140df89de))))))) (q (q (q (q (q (q (w 0x31640580c5101a 0x61a069c6110e91 0x274c24a8d0701b6 0xe8c1ac8889152a) (w 0xcfc40f40db9006 0x203406d8807068e 0x314406805d018a 0x165440f405d9006)) (q (w 0x2bc2e5828a81b7 0xf0c200848d1942 0x16a448f83250aee 0x8cc11c853f1292) (w 0xdbc6a682431046 0xd1c06d881b0ae2 0x17400087b7100e 0x174c407879d1006))) (q (q (w 0x263c4a180c50746 0x2a143be86a70f02 0x1a04406405d903e 0x2ecc27a877a830f) (w 0x2d7c40384e10c52 0x2a143c0898f018a 0x174c277805d103e 0x25020e1c81b0752)) (q (w 0x130c40b85ef0872 0xb7457e80ed16d2 0x13dc5c083b70772 0x13f4297827309ea) (w 0x18a43138bb30c06 0x31430b85d306b2 0x1ddc49f877512a6 0x15a440f85ff150a)))) (q (q (q (w 0x25b40e142518386 0x2a143c0898f00ba 0x1761288807103e 0x208a0e1cba304dd) (w 0x17440480c51646 0x31615e831280bb 0x27e401a858d01ad 0x100c30789650692)) (q (w 0x21443ba80331016 0x263c6a6879d101e 0x256c3248d170f02 0x208440f8a850eee) (w 0x186411040d780ba 0x19ac2ae84011942 0x3c41e1842b0d26 0x16342498219060e))) (q (q (w 0x2b842bb8215020e 0x7244048347128a 0xcc2e9880301ae 0x1dd44a98851028a) (w 0x1ab43be86a71286 0x165440d845d0eb2 0x345c60c8649091e 0x35343ce877712b6)) (q (w 0x203c5428781131e 0x166c02e8821103e 0x2f424740d7903e 0x353468b86491832) (w 0x726340880a817b 0x31210ac59b103d 0x202c19a86970a66 0x27e423c820b03f6))))) (q (q (q (q (w 0x203c3ce850b0876 0x256c02e88210ba6 0xd1c40f8a850eee 0x854401803d1012) (w 0x10ca062c0d7101a 0x200c062820f10a2 0x35c4068a85042a 0x208440f880f0f3a)) (q (w 0x40c340c580ba 0x1e044c789651016 0x3143f080ff150a 0x1ac2062c823103e) (w 0x35e03d883d0a82 0x20844ad81530391 0x124c650418780ba 0x1a8c3ac81f1012a))) (q (q (w 0x1a34322845d0372 0x192460c83f90802 0x16dc1928a491a2e 0x7240c3880c8393) (w 0x20842e9880f1046 0x256c3c0894300ba 0x2a143be86a70eee 0xf444064187903e)) (q (w 0x54c40581870002 0x1ddc4ad805d1042 0x206a0a9c81f150a 0x81c2d485b106c6) (w 0x54c06288070ba6 0x2a143bb895b0c1e 0x61e02e8821103e 0x61c2cd83d71005)))) (q (q (q (w 0x61e40f86811016 0x1e8c52c83bf09f1 0xd5c2ef8803015e 0x20242b6881b03da) (w 0x345c60c898d0b52 0x183c49a82751716 0x20842e9880f0f3a 0x250c062880700ba)) (q (w 0x2a143bb895b0f02 0x43f08153103e 0x206a02ec187101a 0x202c403856b01b6) (w 0x208c062815300ba 0x316242844880bb 0xb9206dc35b1351 0x14942e241538b52))) (q (q (w 0x246c04b89dc830f 0x7b6104805c812f 0x2f2103c1e908f9 0x183c1c940bd92b6) (w 0x29f41b842098692 0x1c0210ac5ef0bce 0x132c275807b10ae 0x165400d4251861a)) (q (w 0x9be4888cc1112e 0x9ba145c58f1235 0x225c660884304a2 0x402588c484a3) (w 0x9bc12888010516 0x9466608843112e 0x246c4f38d0b00b9 0x9be128809710fa)))))) (q (q (q (q (q (w 0xb5412d833708b5 0x16a42d8805d1222 0x1a344f3815d115e 0x9bc48e891b15b6) (w 0x225c660884304a2 0x21f401988df0fba 0x8843bb4251812e 0x9be1c2850b051e)) (q (w 0x21f4128803311be 0x1a32145c595012e 0x123216ac0330b62 0x238443e42dd97c6) (w 0x3542172c251012e 0x9ec15787310be6 0x1bac11988af0302 0x263c3ba895313e2))) (q (q (w 0xcc12886090f02 0x169c100809710fa 0x24742ca8911132a 0x1bc048427b8516) (w 0x10141dc83f104c2 0x6c42c2817b0df2 0x169c13d80ed0356 0xe1404b887d1a12)) (q (w 0x24444ca820104a2 0xea4145891d0b2a 0xa2c48e85951222 0x2f8c2bb873a84f7) (w 0x23141b78d4d055f 0xb9402e83a904f6 0x24741a388df0fba 0x1e044c789430516)))) (q (q (q (w 0x9442ca89110c12 0x9ee04b887d0066 0x250c1a382af06dd 0xcc3048781131e) (w 0xabe13d86be8517 0x18a2172c4e901ad 0xafc02e42af855e 0x9f4514800c861b)) (q (w 0x17446281230b1e 0x1f74101820f10b6 0x247413d825111be 0x882006c569055e) (w 0x1ddc07684dd09fa 0x1824552815d00ba 0xcc46f87dd034a 0x25c43e8251068e))) (q (q (w 0xc4e217855e8443 0x163c03f8221115d 0x25c43e82510fba 0x342b482af123a) (w 0x2e40768aa4801b 0x9441a3800d118a 0x1ec04b887d04f6 0x1602006c9dd15ea)) (q (w 0x25c43e807f868e 0x36006880104a2 0x1e544a9898f0419 0xf0c0ed40978f12) (w 0x1e3c2bb851b03ca 0x3448d40b98dea 0x76e19a840e801b 0x18a20f2c2ff0159))))) (q (q (q (q (w 0x1720c3c187072e 0x250c18c420d8406 0xba441642218f02 0x9ee0198b2e84a3) (w 0x21ea157cb5b1181 0x1f22150c8630542 0x32174c00d03fe 0x18cc00642ff8c62)) (q (w 0x1aa41d58c908633 0x444174800d0c66 0x105411288c885d3 0x14842938016867f) (w 0xe5e2748142802f 0x6a43878d4d0515 0x18243c0898f001a 0x1c5402784110066))) (q (q (w 0xd9c1ac870d06be 0x1bba1d5c36505d2 0xf4620d849f0b2a 0x1c8401982d504dd) (w 0xd7c38a85f507a2 0xba420883590e1a 0x9be1d5836706ca 0xd9c137859b0dcd)) (q (w 0x1bba137c36505d2 0x106c11982410886 0xd9c137871685ab 0x18a2137c2e906ca) (w 0x119c0c68721056e 0xebc11d83f4856f 0x2b843248c190466 0x1ddc083898f12b6)))) (q (q (q (w 0x17d43048aa50f02 0x13c208841b068a 0x1c341af87150066 0xba41b3871706b2) (w 0xd9c1b282b706ca 0x572027c26f05d2 0xcb443388b10f6a 0xade497881284df)) (q (w 0x3284249858f0ff9 0x1a8c3ac81f1012a 0x2734322845d0a16 0x306431186491a2e) (w 0x10040dc875d0b6e 0x1fbc15b86f307f2 0x3352174c3250f32 0xaec24989650b1e))) (q (q (w 0xb4c16882390b46 0x16dc04a8ca10166 0xadc37984010eba 0x1d5435d86c9064a) (w 0x1fbc3cc8d4d0e5a 0xba43ca898f0486 0xb4423b8098812b 0x41417c8215098e)) (q (w 0x2540f8848d0a32 0x10040dc875d0b6e 0xc9415b86f307f2 0x1a843c786550d92) (w 0x1e646a6872d0e36 0x1e544c782430fde 0x12742ed409585d2 0x123417c82fd0062)))))))) (q (q (q (q (q (q (q (w 0x199404a80ef19ea 0x1b241218d4d0e5a 0x6e41748795131e 0x1bcc3ae83f90802) (w 0xc943f78799056e 0x22e204ac7ff0b6e 0x4416409985e6 0xe9c154816e83e3)) (q (w 0x109c1aa416f874a 0x9e41184215884a 0x74400b87168553 0x17415f82030032) (w 0x5e3ea88d70202 0x3ca0e8c20303a1 0x17405c8455126e 0x1e5431184fd03a2))) (q (q (w 0xd1c3ea88d7002e 0xa9430b8569199a 0x1e5200bc8c1001a 0xeec49a80890ed6) (w 0x2cc16940f3868e 0x182c23986c70cd6 0xf0c1e089910c1a 0x20c1c987c30da2)) (q (w 0x91457089bf064a 0x407988ab002e 0x235c2b488c1199a 0x5e1a386170faa) (w 0x141a079c5cf1185 0x269c00641d18506 0xa0e299800c8407 0x113419a8ab305c5)))) (q (q (q (w 0x2dc01d80410577 0x148c02e403b84c6 0x4c609886ee8083 0x158a131c1050999) (w 0x199c3fe42d1993e 0x2eb44e88d2085d3 0x165c48684ef1166 0xc5c2d780ee85e7)) (q (w 0x10a437f87030c76 0x140c081853908da 0x1304261899b0a9a 0x1e3c3c986550e86) (w 0x142c25681e9071e 0x18141a786708207 0x183c1a48670865b 0x6c402e43558066))) (q (q (w 0xe961f1800c8727 0xe9e2b285c71759 0xeae4608aa31125 0x32c06b8301007d) (w 0x1ec4db855f1892 0x23ec41e84390d3a 0x32e45489b6807f 0x337a06bc6810019)) (q (w 0x6a4006430181ee 0xf46667883a8353 0x33bc039803714ed 0x142c4ad8b471832) (w 0xae4280846880e7 0xfec1fc861f126a 0xae630786f10f12 0x321ebc2231191))))) (q (q (q (q (w 0x325c02643f18c5e 0x92c1b0827707be 0x7de15e81f68497 0x19ac33182ad0061) (w 0x77c6118a5902ea 0xcbc38c40318802 0xcbe641831684ef 0xd8659f80111a95)) (q (w 0x24fc5c285b100e5 0x18243bb82db0d1a 0x56c15840738a16 0x34c2039c0730066) (w 0x340fb850f0baa 0x43f3804f0222 0x1cc2ea887a82b7 0xec4185863487bf))) (q (q (w 0xf7c0d881ff0d52 0x21ec0ad804f002a 0x43f3811100e6 0x2343de4015801a) (w 0x21ec0888009002a 0x43f3804f00e6 0x1cc64a887a8013 0x68c6a740158586)) (q (w 0x57c00a83b70302 0x1cc43d80ad010e 0x5600087e7009e 0xec418182c10e19) (w 0x13c052800d0d52 0x32046c0010fce 0x5e41d9815b8d52 0x13c04680150146)))) (q (q (q (w 0x2600480010fce 0x5605686a9082d 0x2940ad8cab0f79 0x265400087e7009e) (w 0x143c5dd87bc811b 0x240af8995011a 0x1cc43d80010fce 0x17411082b08013)) (q (w 0x1cc43d80090752 0x16b4018400982be 0xacc27f85090d9e 0xc941fc83bd09f2) (w 0x209a018c7d319ea 0x218c0b8808d8b36 0x250c00087e71242 0x2443282b10f02))) (q (q (w 0x77c1df83fe8013 0xd0c0a584c082b7 0x21ec66b808c8297 0xe22004c00900e6) (w 0x1554390415f8776 0x243c0af88950522 0x252409682170432 0xd4418e884f1082)) (q (w 0x43ff87d911b6 0x1dd44a989e700ba 0x250c3e989470692 0x1ddc49f80391a9a) (w 0x1e044c7896501da 0x5c600680330c12 0x68e1cf8d3f093d 0x1bbc03781dd04ed)))))) (q (q (q (q (q (w 0x441b485f50346 0x265441a406f8522 0x1bc689883a8347 0x85c11c823b046a) (w 0x8cc1d189e700ba 0x263c4b280ed128e 0x6bc01986090f02 0x166c41741b18002)) (q (w 0x7766a5831d1292 0x19f44a48c130445 0x44265874d063a 0xe140d781b103ba) (w 0x25943ba87270002 0xe46a689430fa6 0x1e044c78777127e 0x51a0eec0330c12))) (q (q (w 0x51e5c288830a86 0x8640af84d7111d 0x51c4278949025a 0x5c40ee8aa1063a) (w 0x251c6a68039001a 0x254c4f3805d0692 0x1e044c789430eea 0xcc3048777127e)) (q (w 0x265429e8d64828f 0x5c6447887f06ee 0x68e1bb85710345 0x143c6558653099d) (w 0x229c51c804f002a 0x163c31b85330346 0x51c4f3805d01da 0x8d411d823906e2)))) (q (q (q (w 0xdbc10c83890772 0x254c1a58781131e 0x5c401986090eea 0x1741b782390476) (w 0x18243c0898f13ce 0x5c61a581470066 0x543778111089d 0x13c45385c90032)) (q (w 0x7761cf88a70b92 0xcc1a38aa10515 0x52c2dc84288443 0xbf439c87050bb6) (w 0x1eb422986430c96 0x15142a18b850442 0xc946a68cf5038e 0x165448f87df0486))) (q (q (w 0x263c4a1877512a6 0x1a9c3bb893f0f02 0x52e01986090efa 0x1ac0b0839715f5) (w 0x22c00a850f12f2 0x6438a81f70222 0x21fc2ee8679009e 0x7dc0ee422180ba)) (q (w 0x229c2e482bf009e 0x68c26741dd873e 0x14ac291859b0b1e 0x1741f9859503ba) (w 0x520d1c00d13ce 0x68a00ac1f7089e 0x1cc0a381710296 0x7720a5c009001a))))) (q (q (q (q (w 0xfcc27e81718b2a 0x68e4f3805d001a 0x16540ee8b230f05 0x52c039814707e6) (w 0x244f3805d001a 0x14c02b83608447 0xb2c3a388a680af 0x8a4161427784fe)) (q (w 0x20ac41d87530a7e 0x166c2c785a904ee 0xbf42a282ef0bb6 0x33d41dc81c708a6) (w 0x165448f87df064a 0x1dd439380570446 0x1df435387811286 0x1cc0a380330c12))) (q (q (w 0x340a581af070a 0x1bb20a5c0010012 0x71e570873b065e 0x143c03582611129) (w 0x1c841dc86a907c6 0x6431981f70c02 0x19a4035c04f057e 0x52c3ff88ad001a)) (q (w 0x1740398001028e 0x18243c0894313ce 0x1a0a3c0090066 0x21040088a35023e) (w 0x213c44a88ad0b36 0x250c1218d4d0516 0xcc3048781131e 0x236c3ec80010ffe)))) (q (q (q (w 0x88e035800c8297 0x22540948a7b0021 0x19f44a4821902be 0xc743e98d4d0072) (w 0x88c4568349128e 0x1c9c4a989e700ba 0x1e044c789430eea 0xcc3048777127e)) (q (w 0x236c3ec80010ffe 0x240a3800d0296 0x1ac456422380e6 0x52c11188410962) (w 0x1e044f3805d001a 0x51c00480330c12 0x236c3ec80010ffe 0x2f8c0e3406b80e6))) (q (q (w 0x5d417c8b6a8297 0xc5c4b783f903de 0xd2c3ab848b0cca 0x1d4a0e3c03306de) (w 0x20ac09c8c33092e 0x4a453d8011106e 0x8e411e848b0cf6 0x1c9c4f3884f038e)) (q (w 0xe1436489430eea 0x90c000800d035e 0x18243c0898f1a9a 0x204416641298066) (w 0x308c22981d905f2 0x236418f897d047a 0x13f4008882f0f0a 0x29c45c2822501da))))))) (q (q (q (q (q (q (w 0x279c02e8129082a 0x1e04364898f1286 0xcc3048777127e 0x4a600081af070a) (w 0x135400886070f41 0x146019805100aa 0x4a40f7c1df0fbd 0x1adc3ba872700a2)) (q (w 0x6bc01986090f02 0x28841f040518002 0x90441582bf0032 0x1f4c0b8401983ba) (w 0xfcc0ef854909fa 0x1e044a189e700ba 0xcc304877f0e86 0x172094c051001a))) (q (q (w 0xfcc00689e702e2 0x25940d8858283bb 0x1e044c7800103ba 0xe1400680330c12) (w 0x160c11d806e83bb 0x77427e8b6901da 0x1c19f811f146a 0x4412584cb09aa)) (q (w 0x1dd439389e700ba 0xcc3048777127e 0x400681af070a 0x1be119812900a2) (w 0x126441a842105a9 0x148c29585d5003e 0x1bc4f3805d00a2 0x7e004814700d6)))) (q (q (q (w 0x2524417824111a1 0x15c6a68039063a 0x7c1cf80190362 0x1dd439383f300de) (w 0x24fc3c0898f1286 0x6bc01986090eee 0x51c0288001001a 0x1ac00489e700ba)) (q (w 0x251c1f981708033 0x1440068781131e 0x279c02e80330c12 0x47c14b8160803f) (w 0x20d2003c011000e 0x3b400380518b36 0x148c2a48abf03b2 0x6400f84fd0a56))) (q (q (w 0x279c02e8001035e 0x18243bf87430eee 0x1ac00681470066 0x7bc0e340078012) (w 0x353457088830f5a 0x263c4a189e70486 0xcc30487810d92 0x5602780148033)) (q (w 0x251c00c8ae10441 0x1e044c789e707e6 0x2400680330c12 0x4ac3994019800e) (w 0x226c18e83bb0cfa 0x3b427e8be3002a 0x29c45c28883044a 0x10543dc800b0fde))))) (q (q (q (q (w 0x254c4f3805d0002 0x24fc3c089430eea 0x3401986090eee 0x8640af888e8017) (w 0x2a8418e8949025a 0x254c1a48d4d0072 0x1e044c789430eea 0xcc3048777127e)) (q (w 0x13f41cf81a3002b 0x1ac00380190016 0x28200fc009028e 0x86408481750782) (w 0x263c3bb893f1286 0x15e01986090f02 0xde41a1846d0851 0x123436a867d025a))) (q (q (w 0x15c18383c102ea 0x41a38aa10072 0x1e044c7877512a6 0x24fc3e785470176) (w 0x1d0c2a481df0eee 0x15e01986090efe 0x223c1bb899518b5 0x1bc2b4801480df)) (q (w 0x7c02b82210746 0x279c02e83f30016 0x24035800d028e 0x213a005c019000e) (w 0x5601983491542 0x14c02a80f10f59 0x247c1dc88ce803f 0x223c43f804f132a)))) (q (q (q (w 0xfcc00a814b0bba 0x90c4a189e700ba 0x1e044c78d4d048a 0x18243ba8953003e) (w 0x1c4430a40158066 0x28ec3ef85771242 0x1164538888306da 0x2c00f801508ae)) (q (w 0x24fc03580070032 0x1e043bb89531286 0x2401986090eea 0x320c1b7400780e6) (w 0x1a3a004c2431a9a 0x2e16782cd0b72 0xe6a00ac9870019 0x661ab8247039a))) (q (q (w 0x2b4027c1f70019 0xf2400387fc80a7 0x172c17f40558002 0x1ae0ac805c80af) (w 0xb72037c6f30901 0x1a4c33940738aee 0x2f8c68b8cef1832 0x2ee49780bc8143)) (q (w 0x2e204bc033012d 0x238449b86510826 0x5da05cc519020a 0x39a05ec15f154e) (w 0x24d41c584f10b6a 0xeec307806714ce 0x6844a983470066 0x2b8449b878f0d96)))))) (q (q (q (q (q (w 0x2cc002832a8253 0x247c16989910786 0x1b1c1a38001064a 0x1bd42bb878f0da2) (w 0x299a002cae1126e 0x68405e838b01aa 0xeec1a3803312a6 0x1b6c1c540b38c1e)) (q (w 0xfec5d081b70dca 0x183c05986f10572 0xd1c00080330776 0x247c15b86f28167) (w 0x50c5e580e4817b 0x39627788b281ab 0x14a2095c5f70369 0xd2439e414384a6))) (q (q (w 0xa60198028828f 0x15820a5c6050729 0x10642c641598832 0x5c63e986d682bf) (w 0x3207dc45901f5 0xf4c006417587b2 0x68e1f5800c82ef 0x320d7c3e90019)) (q (w 0xf7400641b187b6 0x6de1f3800c836b 0x172006c3e50019 0x5fc02e417d82fa) (w 0x5e60bc805c82ff 0x1720bdc17b00b9 0x23c02e41818302 0x44e089805c811f)))) (q (q (q (w 0x172085c10b00b9 0x7fc02e41c78402 0x776102805c839b 0x17208bc11700b9) (w 0x22c02e41118222 0x21e043805c8117 0x1720f7c1f500b9 0x148402e41f383e6)) (q (w 0x7de293805c83eb 0x1720d5c1ab00b9 0x69c02e41ad835a 0x4760c6811c80bb) (w 0x14ba08cc18d0231 0x249c45c418d831a 0xc620d3c4350872 0xa720ffc3f10622))) (q (q (w 0x112a100c0ad009a 0x33a102c4a3085a 0x1e603c84a7010e 0x74c026827d0ebd) (w 0x5aa0e9c233048a 0xeca110c0710222 0x1302111c5f901d2 0xb5c1da4229895a)) (q (w 0x21c0d64241835a 0x22ac1758878848f 0x144434f424b91f6 0x9ac023811884ef) (w 0x1eea023c37b06fa 0x6c4056426b8af6 0x7b4207428b836a 0xa5e03a828a8523))))) (q (q (q (q (w 0xd1c45687b31129 0x24c0fd429d8692 0x9f414185d68127 0x165417b802c8563) (w 0x166c420827f112a 0x5f41d942b38b1e 0x12dc2d242b986ce 0xafc40c8720857f)) (q (w 0x3c408f812511fa 0x254c13c826d09de 0x9fc44a8a2d0eea 0x338c04042bf8ffe) (w 0x243c15982bf10f6 0x166c42082790b2a 0x1c82159c7ff0b1e 0x1c8215fc30f01ca))) (q (q (w 0x47c02f42c18216 0x254c4c781fb01e2 0x1c3ba87811186 0x1ec15f887b051e) (w 0x9e413f88950566 0x243c2c7826d04fa 0x17e2cd88410b2a 0x1be42cf810b1881)) (q (w 0x7ec58688a91686 0xac43bb88c3127e 0x173443d828f000e 0x152c47e807b0312) (w 0x10d459f42b189de 0x1c9c44a81250b42 0x28a446187750096 0x13ca159c5fd0002)))) (q (q (q (w 0x97c2bc829f087e 0xac415987fe853f 0x13bc02f854b11fa 0x21042ca890f0b1e) (w 0x13bc14f405f8b36 0xbec357828c853f 0x10a44f8838d0dfe 0x1cbc5d8898f0dbe)) (q (w 0x4940a58b3f0052 0x55c014c0ff095a 0x3fc0a8851d139e 0x22542fe84ef095a) (w 0x4461804b053a 0x21043ff829f10f6 0x13bc2a588fd0b36 0x12e2c78595121e))) (q (q (w 0x1dd407689530edd 0xd1c2ff8a29154a 0x55e18982e48297 0x52c0b184d10b41) (w 0x3b40828727041a 0xd1c5148aa50eea 0x17fc02f84eb10f6 0x23f403d8189112a)) (q (w 0x166c420858f02ae 0xafa146c595121e 0x163c14685cd04f2 0x166c4208595121e) (w 0xd74224847a851b 0xf54072853f0e42 0x165448784ef04be 0x2104146804b04f2))))))))) (q (q (q (q (q (q (q (q (w 0x252a14ec58f0b36 0x196c2568ab70a3a 0x53c01580b500d2 0x24bc1a389b113e2) (w 0x1b7455786d9127e 0x1ffa05ac12501e2 0xa7443d828d01fe 0x2d62ff80b481e3)) (q (w 0xa7e25b8819083d 0x23f4272843909b6 0xa7443d80f1016a 0x9b413c827f112a) (w 0x17c14687ff0096 0x166c48784ef1082 0x58a025c5950b1e 0xbfa02fc4351a86))) (q (q (w 0x112429f40b58506 0xd9c1b2870c81e3 0xa762738a2a851b 0x133a158c1790765) (w 0xace3148bb30082 0x1bba013c5d1004d 0x172408a810d0952 0xac2013c3f3004e)) (q (w 0xca4339410d836e 0x1a345a4860b08ea 0x250c2ff850b174a 0x1ddc4ad8d170f02) (w 0xec424b83988563 0x97412686ee857f 0xe6c3898130849b 0x9c639891f0772)))) (q (q (q (w 0x4c61f985c906ae 0x4c441d82030381 0x17f451487811286 0x13a40b24131804e) (w 0x164c14086ef022a 0x44555883b0592 0xd5c013813111ee 0x247a08ac3f30b92)) (q (w 0x223c2ff83bb0df6 0x932013c027022a 0x229c6698a95138e 0x24341f985c9004e) (w 0x2ecc13984ce804f 0xbfa098c627022b 0x101c20482f5060a 0xa2c108853482cb))) (q (q (w 0x334c01388bd0383 0x7f40b2425d921a 0x59601388bd04ba 0x101c20483310f95) (w 0x22f40d887ca83fb 0xce414541b1804e 0x7f40d8840f04bb 0x59601388bd02ca)) (q (w 0x620d8c1dd0159 0x2054453401982ea 0x11bc0e581ef1606 0x22f420384090662) (w 0x77420741cb804e 0xa2c45383390376 0x1ddc4ad81cb02ee 0x6444785ff145a))))) (q (q (q (q (w 0x24340b28027117a 0xe2c2de80e68397 0xd3c0dd82d91856 0xee40bb88a70c1e) (w 0x17fc01388bd11a2 0x16dc16c41fd921a 0x29c0f287fa84e7 0x32413988a706b2)) (q (w 0x256c0fe84070812 0x1dd43bb89530342 0x6444785ff145a 0x24340b28027117a) (w 0x5444740198396 0x3260be805c814f 0x5320b2c08b0ddd 0x7dc267414d80c2))) (q (q (w 0x6a466941cb83ea 0x7964868027117a 0x13f400c8629121d 0xd5c0cf804683fb) (w 0x3e45b4802d111e 0x22f40fe81e50ff2 0x243a023c90d004e 0x4ca098c0190262)) (q (w 0x221412680d90b1e 0x223a06cc90d14fe 0x1ddc1e880d9145a 0x11e4868047127e) (w 0x12841ae803b0231 0x22f40d480b7092a 0x64487866f004e 0x243a013c047121a)))) (q (q (q (w 0x61c01380190566 0x660988019121e 0xc62013c0d71155 0x3fc0c540478516) (w 0x189c08a8186816f 0x4560d483d081b3 0x49405b8ac10665 0x3fc361890c8263)) (q (w 0x4543fc801910ea 0x8341bf40a7814e 0x4ce003890c822b 0x29c45e801901b2) (w 0x1e8c0a086f2814f 0x14140d080e681b3 0x25943b281cf0d96 0x22405985b5020e))) (q (q (w 0x183c1a480d90252 0x334a044c3bb0002 0x22f40bb840b066a 0x21d42198cd28167) (w 0x22f4053890f0032 0x39e48688bd03da 0xcdc094c4a71245 0x2b4043859b1076)) (q (w 0x83448681b7001a 0x2220a0c0010ff2 0x29c48788d10f9a 0x24920c3c01910ea) (w 0x1fe42cd883b066e 0x68c0d780ad0002 0x5044538187111e 0x5f40b24141921a)))))) (q (q (q (q (q (w 0x1bba0b2c1ab0726 0x59206ec0dd0222 0x83425e80dd0396 0x14540af836e81bb) (w 0x263c08380f50a0a 0x1e042ae8aa51656 0x4451484ad0eea 0x243c01987cd1076)) (q (w 0x21d400087f9014e 0x61c447859b0032 0x37445383490c1e 0x2434053890f0282) (w 0x21d407380010ff2 0x5e412040dd8032 0x50612e840881cf 0x43c15e823302a5))) (q (q (w 0x28e423780ad1382 0x71c0ee81ef0ff2 0x6443a80330166 0x243c45e890d0a16) (w 0x229a059c0dd014e 0x21d401980b315b6 0x374053890f0032 0x1b0429640b3921a)) (q (w 0x1741d984890116 0x6409980dc821f 0x142c5a540b38166 0x1f340ae890c81bb) (w 0x243c059803311a2 0x2ce00c8875014e 0x11a099c1770761 0x694059409f813e)))) (q (q (q (w 0x21d448680a7121e 0x29e2ca80198032 0x62059c2830159 0x6fc31441538b2e) (w 0x61e142801882cb 0x8c14181a30159 0x9220c5c3f10632 0x2c4191419f8406)) (q (w 0x13ac141885b015a 0x640a98c788353 0x246400b8892835f 0x6de1d38879002f) (w 0x13405680870251 0x136106810d009e 0x6da027c10d00a5 0xa2400d40538b2a))) (q (q (w 0xa92029c0530b2a 0x61c029810d8b2a 0x20ca029c019035e 0x752094c20d0226) (w 0x6de03d84eb1812 0x66c05483410545 0x13ac1fb81b70bb2 0x29d417f40a980f6)) (q (w 0x76442d83fd0772 0x1e544a1807b0152 0x21e409485191466 0x640d78325002e) (w 0xa2400d8919030e 0x2a600c8595035e 0xfc094c58b0031 0x4400c801710f2))))) (q (q (q (q (w 0x14c05481af0996 0x62008c0190b2a 0x460c38011021a 0x6a450080b10aa1) (w 0xf240ff84eb07e2 0x61c00c85950002 0x271c59240118022 0x5e43888a3152a)) (q (w 0x27a029c3a70ff9 0x7b4205409f89ca 0x6bc0e080108153 0xcd405440118632) (w 0x21e405b88928153 0x16406740b191f6 0x41410340b7815a 0x43614480e0819f))) (q (q (w 0x1f54570812d00e5 0x33d46a680e111ae 0x2c4c3ca8943131e 0x14c43c85b10512) (w 0x640c381af0022 0x29c48c80190b2a 0x2b2039c1870002 0x1c5a096c1cd03e6)) (q (w 0x6aa085c1110216 0x1ca088c1f302f6 0x12d42d2419b935a 0x642ca819a8353) (w 0x2a242c882ec8337 0x10e42af8259008a 0x32c47d831505ca 0xe9c43c88a91802)))) (q (q (q (w 0x235c3ea81010e4a 0x66c03981af0032 0x21e41a381870022 0xa9400c858b074e) (w 0x11600c8595030e 0x6402285950219 0x1448c4045835e 0x254c3a7801f194e)) (q (w 0xe140c886cb0da2 0x6412288c10b66 0x6bc0228879021a 0x76403e805c80e7) (w 0xf2c53989d702da 0xd3c48c850b0c1e 0x8cc44488ab0776 0xc942d980110706))) (q (q (w 0x230403981130032 0x230400087fd008a 0x1ce0d7828901c2 0x361db800d0585) (w 0x1ca065c26d0721 0x112039c0190b2a 0x3002039c0730e7e 0xa240708347064a)) (q (w 0x1140d7801110f2 0x11600c859500e6 0xa940228bc9035d 0x532022c187014e) (w 0x47c0654073823e 0x103c0ee828a8197 0x5dc3fb4101880e 0xa2c0f78408829b))))))) (q (q (q (q (q (q (w 0x20fc080833b0df2 0x26dc21b84b2830f 0x192c0b582150e16 0x15642ad807b0982) (w 0x1e3c32a84bf0bd6 0x3b407a81070f12 0x4a43078caf0c42 0x1f5446b82450066)) (q (w 0x3841a380190b76 0x64648c80110a16 0x5e43648cd90769 0x188c18a86f90f2a) (w 0x6444558177080a 0x16ec12280110a16 0x1140e389190032 0x5e40ca87fc82f3))) (q (q (w 0x91400889190b76 0x5e639f801910f2 0x210406b82091155 0x21e4122804502f2) (w 0x20a0bcc73f0032 0x24a041c513068e 0x382049cc490df2 0x6400889190106)) (q (w 0x165c43c873f02f2 0x6c2041c0a70032 0x61c022417983de 0x49c1e2816e830f) (w 0x12b40f3851701a6 0x20c094803f0c0a 0x144c00c87d511ae 0x1c9c0d0834f0c1e)))) (q (q (q (w 0x1d0c3c786550f12 0x22ac008838f0f26 0x1cfc11580e11232 0x61c0418045107e) (w 0x16940398444807f 0x126c47d84230872 0x288c02d84c90956 0x78c28980f913c2)) (q (w 0x1e4c32b86550e86 0x1ff41c787950f1e 0x61c01f85b31232 0x1cfc09480110032) (w 0x1ec049816a807f 0x54c053803e80b7 0x1ce4d68918807f 0xc1c39980af0385))) (q (q (w 0xb02041c3b90516 0x9b413082e7075a 0xee4145830700ea 0x21ec01e8471112a) (w 0x1654039403d838e 0x82c14540738032 0x20fc049c1db095e 0x642cb803f008a)) (q (w 0x11fc3bc40d3814e 0x108c21c81a9088a 0x53c2648061023e 0x1b4c343896702aa) (w 0x14340f189f1157e 0x1a2c32c806880c3 0x26cc0578121162a 0x2f540f183b90516))))) (q (q (q (q (w 0x8ec18c83470a1a 0x1f543fe80b100c2 0x143443c810511ae 0x165c0ff80151126) (w 0x11403980110032 0x2462030c0a701a6 0x2eb2030c061014e 0x95c2508a950076)) (q (w 0x114053803b907e 0xaea034c153007e 0x5dc14580bf0186 0x95c19a84af081e) (w 0x4040e3814080e7 0x1860348060817f 0x2fc08083350fc5 0x5a2034c03f008a))) (q (q (w 0xa2c03a82990196 0x74a03ac40d0772 0xcc03a81f90b16 0x183c4fb89b70692) (w 0x434589878912a6 0x4142d880ab0466 0xfc022883f066a 0x1d603080110032)) (q (w 0x11403a84311155 0x1a443c87fd007e 0x51c0134069814e 0x1a400c8061008a) (w 0x1a400c859910f2 0x6d4237810080d3 0x7bc237840680eb 0x11403ac0750812)))) (q (q (q (w 0x5dc1d940ab807e 0x1f1c1b888ab068a 0x263c34d819302da 0x144c2d886230f2a) (w 0x2ac07b8c2903c6 0x18402280110032 0x29c43c401180d2 0x11401f803b0022)) (q (w 0x4600c8597014e 0x66038807705a1 0x274c6758bc50975 0x12402d403b907e) (w 0xfe2af84e905ca 0xe4c0be808b09a5 0x6043bc40458356 0x1261c981ab011e))) (q (q (w 0x12202dc0e708dd 0xad2030c30d0216 0x21c2034c6290082 0x119201fc827007e) (w 0x15a40084077810e 0x2ae2cd8840814f 0x167205fc25f0021 0x15d400840c3814e)) (q (w 0x34e2b980108197 0x10a2070c4470021 0x10bc00840e7814e 0x40612a801081ef) (w 0x42086c24f0021 0x2b2c00841218af2 0x4a64378010824f 0x42040c0810021)))))) (q (q (q (q (q (w 0x167c0084141850e 0x53e5468010828f 0x420a9c9d10021 0x29c67d41558a6e) (w 0x5b6138801082d3 0x420b7ca510021 0x153c00841878afa 0x64e31e80108323)) (q (w 0x420cac53f0021 0x15bc008419b8a76 0xb6053802c835f 0x420d8c5a10021) (w 0x161c00841b78cc2 0x70e27780108383 0x420e5c64d0021 0x1ba400841cd8bae))) (q (q (w 0x75640c801083a7 0x420ecc5cd0021 0xd8c00841898312 0x65e0cb801083b7) (w 0x18e20eec30f0021 0x1cdc00841e5814e 0x4ae095801083cf 0x420f7c5bf0021)) (q (w 0x39400840138026 0x7ce2e1801081cb 0x420fcc2530021 0xf5400841438286) (w 0x81e184801083fb 0x4209dc13b0021 0x15c4008420b8752 0x8ae1328010842b)))) (q (q (q (w 0x4211dc5c10021 0x96c00842418a62 0x9261338010848b 0x56206dc0db0021) (w 0x37c0084159814e 0x9361f7801081bf 0x42081c0a70205 0x29c01440f181e2)) (q (w 0x22605380888053 0x42053c1570021 0x22c1c94011853e 0x4f416f81ac82af) (w 0x2ff41e7424f8462 0x9560e1856684a7 0x10f20e6c27d0399 0x9dc12a4257993e))) (q (q (w 0x18b212cc1c309e6 0x89c0ca425b84a6 0x65212ec1c30872 0x39420d425f817e) (w 0x2fc13c812104c3 0x9960e181d903ba 0x244056817b0359 0x50420d81928123)) (q (w 0x274c04080bf06ba 0xd9c0f34081824e 0x6a42f48b70824f 0x81c2d4801305c2) (w 0x1dd44a9819b04da 0x10ca009c87b0c12 0x12c0a0c26302f2 0x4c0e185890506))))) (q (q (q (q (w 0x4e13d86090eee 0x1ddc4ad80dd0095 0x4e009827b0c12 0xb6c381803701cd) (w 0x142c1b9809b168e 0xde4ad887b10d2 0x142c1a1842303e5 0x73204dc87b10e2)) (q (w 0x3fc09841798506 0x23f4454803d0ffe 0x254c0bc809b0282 0x1ddc49f87810cae) (w 0x1dda01ec6090eea 0xde13d8609006e 0x24fc2858b8510a1 0xdc025809b8eee))) (q (q (w 0x1dd4393874d007a 0x4e009827b0c12 0x91423882970545 0x26c0a04037866a) (w 0x225443186090eee 0x9ec0bc80130f5a 0x71c02d80ea8027 0xc340d7818f007b)) (q (w 0xfcc0ce882b02ee 0x9b408481368137 0x132c0d7819b042e 0x4263e7801f068e) (w 0x1c7c098c2490241 0xc341a184230572 0x4de0e187eb0fea 0x16c047811117d1)))) (q (q (q (w 0x71c075839308de 0x3fc0418109026e 0x26c08d80ed020e 0x1e044c783f3033a) (w 0x24fc3e7877f0e86 0x1dd44a9801f08f2 0x142c4ad89f9068e 0x2e14304877704c6)) (q (w 0x142c3048777127e 0x12c009808d04f6 0x5dc01e87e8803f 0x27e408d887f01fe) (w 0x2ce43bb895b04c6 0x20a4285819d0c12 0x1eb4441889510c6 0x9ec1f98013003e))) (q (q (w 0x18a402087bc8027 0xb6149802c803f 0x43406a812f08cd 0x34c0c981610252) (w 0xd0c5b4842301da 0x754053803f00f6 0x1f9c0fd82890386 0x6dc00f850d005a)) (q (w 0x24fc3c0865702f2 0x23413d86090eee 0x35c034401f8026 0x95201ec0c7005b) (w 0x18a402083530042 0xd1c01e403f836e 0xb200fc013003e 0x4c00f886313ce)))))))) (q (q (q (q (q (q (w 0xb8200fc0810027 0x12c01ec50b168a 0x76c09085a90846 0x1ddc49f81c30456) (w 0x1af450e405b8c12 0x142c2db822f18ae 0x18243bb895b127e 0x31409040698bfe)) (q (w 0x26e0e180cb0107 0x2cfc4e381250ffd 0x6bc390843511fa 0x1a404d8101044e) (w 0x18243ba872700b6 0x1a62ff81c301ca 0x32c21185a90079 0x1a4021403d8242))) (q (q (w 0x10e00f801306d6 0x256c02d8b4b0095 0x17fc28686090eee 0x4c00f804316c2) (w 0x36c0728466803f 0xfc0c68ba909ea 0x7c04086291766 0xf2009c1c30026)) (q (w 0x91400fc777127e 0x230c15784790c12 0x1ed4458827b0386 0x1c4408867068e) (w 0xee415c403d8026 0x9b413c83070e1e 0x69c37581b11132 0x30414d404381fe)))) (q (q (q (w 0x1b340d6810d04f2 0x70c4ab81810d82 0x123c11c80fa80d3 0x246a68039069a) (w 0x1eec04880691132 0x22c427e84ff0a12 0x85444083470f6a 0x5fc0d54009825a)) (q (w 0x4342f187bb0e1e 0xd0c07684230326 0x29c45c800916d2 0x220402187ed025a) (w 0x24fc0e181d5036e 0x254c0d08727131e 0xa3c3ba87810eee 0x5e4003886704f6))) (q (q (w 0xf44f38007055e 0x26009800710ce 0x3cc2ff801f0c11 0x98200fc1c30bba) (w 0xf60ec81dd04f2 0x4c05f8265003d 0x2e1c12040438012 0x16c00f85ff0226)) (q (w 0x28200fc22b01ca 0x16e00080f30fde 0x7e009801f0011 0x20ac456889b0561) (w 0x341114069945a 0x93409584b702fa 0x16c006c1130bf2 0x24846a586bd00d2))))) (q (q (q (q (w 0x1e044a181c301ca 0x24516877712b6 0x7c0218013055e 0x55200fc04316c2) (w 0x6ec573889901da 0x48c055405b9186 0x24fc5c2805b1a96 0x10c0048a2d0eee)) (q (w 0x17fc009801f0a1a 0x230c18f838680b7 0x17fc02d85fb1082 0x16e00f80430026) (w 0x220441482690901 0x4c00f805b112a 0x184c387401f8086 0x1fb45d480e5034e))) (q (q (w 0x10e0e18bdb0f76 0x13841c084ab1755 0x248439a87eb06b2 0x250c49f80430002) (w 0x1dd43c087770e4e 0x2ff410a85ff145a 0x2fc090842304be 0xdac14481730386)) (q (w 0x2400f8b5b0087 0x54c384405b8026 0x13640e040698fd6 0x4ac5d481ef04b6) (w 0x39435e81e70956 0x248403481130386 0x1e043bb8943127e 0x70c02d8001145a)))) (q (q (q (w 0x2d8400f80090476 0x7c00480130086 0x79c1ae82608087 0x24fc26084ab01b6) (w 0x108c2868a2d0eee 0x222a02dc0bf0326 0xd0c02d85dd014e 0x143405f81930846)) (q (w 0x8da034cb5b00b7 0x2d8411d806903d2 0x24009804300b6 0x73c0134009803e) (w 0x7e43c8cd50027 0x142c00f81fb006d 0x58200fc1790012 0x2d0c03d826d1072))) (q (q (w 0x263c0fd894501da 0x1e5411986d90ffa 0x3740b382b7183a 0x5e428588d70faa) (w 0x2443c8893003e 0x9e0e9852c803f 0x246201bc0570bb5 0x32da00fc009003e)) (q (w 0x188407c878f0caa 0x16a4211860f0ffa 0xec09088ab04ca 0x7c0a680bf04be) (w 0x246428581c30512 0xc340d7401f8012 0x43c03b805c8077 0x32423040438302)))))) (q (q (q (q (w 0x14b40fc8249011e 0x10e0248043004e 0x15e0048c1d0ff9 0x21e202dc23d02cd) (w 0x10a02bc00900ae 0x10e0e3830d0216 0x132c0cd826d012d 0x56422880e680d3)) (q (w 0x23ec256832d0452 0x192c32a870500d2 0x8fc11a878f01ea 0x183c03389f9039e) (w 0x235c3ea80431156 0x10e48c81450a16 0x22ac0bb84bd035d 0x4144f181cf11f6))) (q (q (w 0x224c43c850b0086 0x246400f8057107e 0x224c43c805b0012 0x7c41f89190a16) (w 0xc340f040438012 0x3b438b8119174e 0x4ec21183811752 0x76c0908bad0b52)) (q (w 0x8ac1d381c301ca 0x8b40cd40578012 0x70c0bb81330446 0x974080808280b7) (w 0x27da034c1c3035e 0x16c455860f143a 0x1a447d80e5175a 0x7c021891900ae)))) (q (q (q (w 0x1b04027401f8012 0x13dc02e808b010e 0x792013c049004e 0x22ac2f28067043e) (w 0x4b40768107004e 0x12b460d84c5141a 0x5e4053824511f6 0x142c46b87d50512)) (q (w 0xd1c00087fd1232 0x80c06c402790f2 0x246444988d70faa 0x2400f883f1182) (w 0x7c4608893004e 0x32c2013c00910f2 0x1e3c11c84910caa 0x2f8c06e816719ea))) (q (q (w 0x1bcc28584c50426 0x235c43c87d5056e 0x7c4608919004e 0x32013c0091126) (w 0x40c47d400d8386 0x3407785a904ba 0xc7c48c88d70faa 0x14c3fe8265107e)) (w 0x2eb400f88c10002 0x10e013800901ca 0xeec117895d0f09 0x93)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,532505),(1,792319407653467446512659537929),(2,20771378097804237154147269260521734150),(3,98964167467073),(4,100063679135841),(5,408346816606203134717848882137094495977476),(6,56523960590063449932144668),(7,14942159955973048942596),(8,1017931727447072930),(9,7121006228382180352020),(10,1581239),(11,7895967656003125067828),(12,7121267455305530146918),(13,12281905192),(15,1135013221184094305),(16,14631403683),(17,10268844128),(19,1135007173735923809),(20,19608181959031620604798191479286022169),(22,1139516820812103708),(23,3579060192607648120861),(24,53175204794466207999212264189394755590),(25,974901),(27,1657429123725393968),(28,1531393206217252869),(29,64986662706317383516389404),(30,887308643736952934),(31,1139510772557987868),(32,139103053766684),(33,1135009922649210977),(34,4462593151345459562615787770707996),(35,1581200),(36,37782510824073876426039337),(37,16912449657),(38,56523849869066610625839132),(39,842270996517191708),(40,119860459012217),(41,99513855737880),(42,139100301754433),(44,95668116070537),(45,7121285485649710088294),(47,6937118934695805742332220835545175),(48,66497819881748233053372444),(51,563000534916046884),(52,76170259555427982372552749),(53,95668316930076),(54,12282167416),(55,1873550775662485533),(57,106115020169260),(58,12952371228),(60,53198971783196258930622492),(63,66524144902169),(66,79724056453164),(67,79724055724060),(68,2535538904893675962119768808587270),(70,98967321780276),(73,106114214731820),(74,9297843596030659371032),(76,117660630319190),(78,118211594469472),(79,14429986912),(83,118208842637414),(84,7121298989296262676508),(86,11678236816),(88,7896026217643969839129),(89,131402243899494),(90,12752117862),(91,62870636657588969544032396),(92,4611978782643293757446),(93,15385147543714628182022),(94,37781367125942955567063046),(95,12148088997),(97,197920146898984),(103,3578961113415510466589),(104,968380035307593881),(107,1581243),(109,14094344355),(110,208915598680109),(111,12282404966),(112,15906480172),(114,12147794022),(115,178125984538628),(116,14363025563),(120,1135019267290087469),(121,138551351246972),(123,1613957),(126,7084410014100092207265),(134,11342749859),(137,99516071190556),(138,120956547498012),(139,99515802624028),(140,684629066775560221),(142,810729856341934109),(144,15168209060),(145,113945870481970540329541638),(147,115461271478374),(152,124257968365612),(158,124259512238235),(159,819742003801809042),(161,124259445006380),(163,761199607564877926),(164,109413689352324),(165,534840575527900410380802252853),(167,139104127500408),(168,1535775305380569113),(171,8117288049745368285212),(172,32040297801453765893603332),(173,11806353092076055691295),(174,37783396506484042891632646),(175,2008181402939800806741027747577860),(178,16979329052),(180,91267519004758),(182,99516876472360),(183,99516876472440),(184,119695462494940364351602694),(186,12953575607),(187,12953575611),(188,11745435750),(192,120409073868828),(193,6899811954128583688312),(195,129754519978104),(196,824251650810118246),(197,100615582433376),(200,15839371366),(201,13154680934),(202,15839035494),(203,1062973763047825428),(204,3568263527441137181737739875197353055163187206),(205,14429765734),(207,66526292484144),(209,12819292319),(210,68727597342749),(212,120410952876134),(215,968373986718400614),(216,13288915046),(217,37782474029666570345046041),(218,12953575583),(219,16980222054),(223,139103052759068),(224,15839297638),(225,1859686),(226,1576312652513886231),(228,517290348698313165346608335559787607719960),(229,108863933456486),(232,1071980968410472550),(234,15167987845),(235,98966247579700),(237,129754519617580),(243,14094319718),(245,19042721724458782177755142),(246,106113677393948),(247,139104127500435),(248,105564390883353),(250,121510732496924),(251,121509792972828),(254,124258572738729),(255,103),(256,6420228137258421829676),(258,972890228581769312),(260,562982392571469860),(261,2072620),(262,88520954478620),(263,106113677860960),(264,106113677795424),(265,1441187618577834029),(266,139099563147308),(269,207266330681364),(270,102266795630643),(272,972865490710994972),(273,1017931176282120370),(274,66526762426438),(277,12148056108),(289,169328347815941),(290,11342749740),(291,8117288053044708474908),(293,7896044232042479362077),(294,12148039828),(295,322625238994602971580587180786999953293340),(296,105564391800872),(297,139104127500466),(298,891812793053102182),(299,7010586990862937292902),(300,945864785614143590),(302,1062967721774612582),(303,129754520166502),(304,887308643267133542),(305,229256563433501),(306,99517144965222),(309,119860459208856),(311,64684615709823625838723117),(314,933444573017611153173440290822),(315,115459929432166),(316,92919941062758),(317,100067638714487),(319,100616656707686),(321,16040452198),(325,12953575568),(326,842272098378350644),(327,206720401309817),(328,106114684026908),(334,968382782207369312),(336,9298023804345707298861),(340,68310876614821645363994726),(343,12886278208),(347,15385147543714628214790),(351,855786745819971629),(354,102266259726381),(364,563016481794523195),(369,792727003912568876),(372,84630415723707735088537622),(376,99516742271020),(377,815235653247483945),(384,11363433064927097757721),(390,102815276302364),(396,190),(397,841863911329520697180749733913),(403,124826203092707527279206455),(405,237698391407338813264566026246),(410,106114751733804),(412,106114751537196),(414,105564995911725),(417,66526628208708),(422,1387210952025743396),(425,14631403719),(426,15532721513898436943925),(444,6288235307460345269194200354848786),(462,6752228991038768595030),(466,12819325111),(469,58035154519360962029903920),(471,63144577091458477837188633433221414916),(483,3578907060873059311624),(491,1540348728224276502),(504,238),(507,972865490711109768),(525,108312768168068),(526,109412279795844),(527,116009349562500),(539,21878325319),(540,14430036070),(548,138554371571757),(553,19042721724462630468452358),(559,7010586994713040208025),(563,120407396073604),(565,186927177818165),(567,106114751643692),(572,37783396272289715241459718),(577,7121267459704650645606),(583,1783483732595408962),(587,11476983853),(594,114912723607648),(595,14026940512),(623,414376249386246173),(629,14563876960),(633,124258102853734),(655,139103053766752),(680,120960775880800),(681,120960239009888),(683,990910679237263456),(686,15237560108916392214578),(689,7121267469050499432550),(699,175926222970927),(703,855784545454309478),(704,66524010659865),(708,130857052069990),(725,968374535467090016),(750,105565331324982),(752,2535541380773754532879218289917958),(758,1139531116207931488),(786,139104060285024),(797,1751958535203815490),(802,1806001730732261442),(804,25502392397),(807,10478187500625012670484),(808,1391681010508791828),(810,3449173),(830,3252503),(831,3173083200348500451344),(834,16979525728),(844,3514653),(851,3481969),(856,972866589752885380),(862,99517815881786),(865,66524144902164),(867,3481901),(868,3547437),(874,3219781),(880,3252551),(904,15089873537195483340806),(907,89070240825464),(915,3383639),(934,188030850613255),(945,2029380559781438365718),(948,237708969987889299084955287558),(950,761198507919089766),(956,14631403640),(971,262472608100405034160608231430),(977,175926223028265),(997,106114550341728),(999,186923151171603),(1000,16980336736),(1016,911234489611508778457467584558),(1054,118208842719334),(1064,13909408017817864085510),(1069,95668317397088),(1108,1531277205458821149),(1125,1531277205123080217),(1130,7896030720147173081237),(1132,1441187617906696224),(1136,169328482099229),(1167,175926223028269),(1179,3449141),(1183,3416405),(1185,3547457),(1186,169328482099220),(1187,169328750534692),(1188,14647012050793696116740),(1193,3383607),(1197,3416445),(1203,3514709),(1210,1387137825644060713),(1214,1387141124380270633),(1223,3547445),(1225,990912328639176863),(1228,3449209),(1238,16979525660),(1240,292170473846215003929512673288),(1244,117659019452502),(1246,3062402729309374701572),(1251,12147957907),(1259,37783433354926297895436300),(1300,25233924183),(1312,20737630326),(1318,139104059588636),(1324,1441187618846269481),(1326,1535757713060167700),(1334,208915598639155),(1343,12282405012),(1362,66524010659860),(1367,3514649),(1371,1531268957846544409),(1392,169328482099236),(1396,102265856663610),(1429,563017031751745628),(1439,1540295949585793046),(1445,208915598639149),(1456,100066833408054),(1465,1135028616763637789),(1470,117659958976631),(1492,124259512262803),(1522,1135009372893569078),(1533,169880721063956),(1534,16980484301),(1548,25502392427),(1549,436896996167925789),(1553,1441205211434917905),(1581,981896881436541108),(1615,100617327509624),(1630,90673421260580225223573545),(1642,83570937208853),(1658,175928370536465),(1675,25502392411),(1702,20669964307),(1717,896315288739037236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x20fc02480431155 0x1ff4013805304ca 0x246400f88c10002 0x1c5a00fc0091126) (w 0x75441e8011024e 0x12d40f340278386 0x108c5fd83748087 0x1260ca81c10466)) (q (w 0x15e00f80091499 0x15c0a780410c51 0x137a020c009003e 0x224c01388fb095a) (w 0x24020850d10f2 0x8cc52e88a8804f 0x41412e819511f6 0x21e444980270082))) (q (q (w 0x12d413b40578012 0x306c47d8169035e 0x1040138057029e 0x224c43c8347003e) (w 0x1bd448f40278012 0x1d440614041926e 0x35341218239001e 0x23041dd804115c2)) (q (w 0x1f541448215005a 0x21e400f889311ae 0x3e00480271156 0xb621c84b504b1) (w 0x3e00f800f007d 0x10c41e80e30e2d 0x92c0e181d50352 0xd1c00f8049029e)))) (q (q (q (w 0x3c082850d1126 0xfe0048879004e 0x92c0d7802d0041 0x6dc013800f007e) (w 0x1c5a007c009003e 0x13d45d480db01ca 0x70c3138629029e 0x2600f800f0012)) (q (w 0x884358810d0ed9 0x7b4275807b07ee 0x2a403c828a801f 0xb64432401f866a) (w 0x1fbc3cc84788043 0x16dc010821d0b02 0x3c02580d7003e 0x240bc806b04f6))) (q (q (w 0x1340ea828c801f 0x21c4514827510ca 0x21ec00087e7014e 0x219c15088630f52) (w 0x4404e401f8386 0x39a008c1c30872 0x13f431d83430dfe 0x3b402286491832)) (q (w 0x1fd45528d170072 0x256c235807f0fda 0x1e043bb898f127e 0x5e4035827b0c12) (w 0x7c2ee834701e6 0x1fb2010c30d0022 0xd1c0108581012a 0x1ac2010c01f0bba))))) (q (q (q (q (w 0xc34026836703aa 0xf5a013c07b09d6 0x1a9c0b181c9023e 0x3b4393894312b6) (w 0x1dd43c087770efa 0xe60a28609154a 0xee41e18769006d 0x1d7405e82130802)) (q (w 0xe201bc2b70de6 0x57201fc06b068e 0x9bc01f87ad1106 0x29c013804b04f6) (w 0x70c01084eb00f6 0x1faa010c01f02f2 0x1fb43f787990112 0x8742ee80f30b02))) (q (q (w 0x263c0af8946804f 0x145408380f5064e 0x2a943ba87810a0a 0x183c2568a291656) (w 0xfe3da88991172 0x1f1446480891145 0x3b4393805e8083 0x52c55287750362)) (q (w 0xa2401f80411452 0x263c0af834c807f 0x3d428285150aba 0x2cac3ba8781020e) (w 0x222c2568a29154a 0xa2401f87ad17ca 0xe4137403f843a 0x1ec053804b007e)))) (q (q (q (w 0x8410e802709d6 0x5e4035800f003e 0x219a007c27b0012 0x8941bc401f83ae) (w 0x1b8433e8219086e 0x66401a848f075e 0x25143248d171832 0x256c2bb8ae11a9a)) (q (w 0x1ddc4a98943131e 0x861a387750f02 0x9e25b830d083d 0x162414e80230165) (w 0xd60e188711ad6 0x154201cc00f0119 0xd1c23c403f83da 0x166c41787a11052))) (q (q (w 0x3c03a80418096 0xec41b40438072 0x224010882b1452 0x20b441787a11052) (w 0x12c2cd827b03e2 0x3c01c80430082 0x3e410d400f8012 0x8604987e70c12)) (q (w 0x2d2c3c78999051d 0x8628c827b0042 0x29c43881231451 0x3c0108867003e) (w 0x21ec3d4886910c6 0x6940254021811a 0x1ca007c021001e 0x2fc090848501e2)))))) (q (q (q (q (q (w 0x93a010c25f0386 0x2fc0e1835b04f2 0x45c0ab403984be 0x7d45d4803908ce) (w 0x2fc090848504d6 0x5e4035825f0386 0x2fc09084850892 0xe6010825f0386)) (q (w 0x9ac25a80db0021 0xe428c83430132 0x2fc09084850846 0x3c010825f0386) (w 0x2fc090803d0012 0xd4a010c00f0386 0x39412a841b1752 0x3840e1822b0242))) (q (q (w 0x91c023403983b6 0xd6c0a1813d03ea 0xee0f681c30072 0xb6435e805b15d1) (w 0xec2db806916fa 0x464178403b81ca 0x760728039003a 0x26640348b7d0c11)) (q (w 0x7401ecb4b0f1e 0x94200ec03b0a32 0x2400e803b8b36 0x107200ec021001e) (w 0x44c1268255138e 0x3c010801d01ca 0x361ac800c803b 0xb428c83431371)))) (q (q (q (w 0xe409081430846 0x8ac00e80210386 0x7428c803d001e 0x3e025800f0042) (w 0x316a008c83d0021 0xa2c10884a70bda 0x3c0db80d70632 0x2ff4312401d8012)) (q (w 0xb6192819e8043 0x854433801f002e 0x5c52088e0802f 0x5e00881650746) (w 0x5c440802d1115 0x5e10a827b0022 0x1104233810d0325 0x154c2a884b903aa))) (q (q (w 0x3f462d851f1326 0x5e400b831907da 0xd200bc0210386 0x219c00f8321033e) (w 0x414361402d904e 0x152016c02d16c2 0xb40df82af022a 0x3c00e80170416)) (q (w 0x147c12940178012 0xaa200ec3590c52 0xb605f81c306b6 0xb41308ba903dd) (w 0x64c0bc801d058a 0x70c10a80bf04be 0x5e004800f002e 0x5c01087d100a1))))) (q (q (q (q (w 0x1de2007c009001e 0xac073401783ee 0x9b436a87631362 0x10d421b84f30e0e) (w 0x54428a8ab70052 0x23ec05884ad024a 0x224c1a380330386 0x3c43c8cd50ffa)) (q (w 0x1de200ec009013e 0x3c18c828b094a 0x1542010c5530012 0x5c01f402983ea) (w 0x83c2758029001e 0x8200ec01d0012 0x8c02340218012 0x41428c80128047))) (q (q (w 0x3c48c8879003a 0xa2c06682908027 0x7b40fa83190aa6 0x740f68020803b) (w 0x2400e80170012 0x11bc1714017801e 0xb1c20e80f1010a 0x23ec25a84e301b6)) (q (w 0xa2c455813f0366 0xa0c1dc8177036a 0x2ea41f8831902de 0x1ff448c81c308c6) (w 0x3c00480131126 0x1f2c14580b48027 0x7600480210422 0x745b984870321)))) (q (q (q (w 0x8a009c0170026 0x652009c0130012 0x16dc22480050466 0x60427d85f7009e) (w 0x1f5443c80891156 0x118c48c889311ae 0x8340fa8557094e 0x230400087fd09d6)) (q (w 0x16004800f0026 0x14c5d48449030d 0x2e4002401788c6 0x1f540e1801710f2) (w 0x230400089191126 0x22aa002c00f0026 0x21e2006c00d0756 0xda00bc7d50172))) (q (q (w 0x7dc03085b7064a 0x21e404488ab0ef2 0x246444988d70faa 0x43fe820d000a) (w 0x2400780131182 0x16dc00687fc803b 0x7402983251232 0x3c00988c10002)) (q (w 0x3c0028778801b 0x7f4179883e800b 0x224c00b87fd0386 0x4c460800d0002) (w 0x1a14002800f1232 0x54000c009001e 0x70c14181d0800b 0x24fc0cd831a8013))))))) (q (q (q (q (q (q (w 0xabc3f6877704fe 0x3cc00080070c12 0x36002801f0066 0x802007c1d50291) (w 0x91400783a10346 0x2cfc2358851023e 0x1ddc393893f0e9a 0x10d404c8a290eea)) (q (w 0x70c13f81cb0022 0x3401d80090066 0x1400f80f30002 0x5d41af82be801b) (w 0x4e03d81888023 0x1c1574017811a 0x8940e28b3e803b 0x123c39c86e1086e))) (q (q (w 0x306468b86490c8a 0x1dd43bb872712b6 0x166c41788371452 0x12c01980130b56) (w 0x4c0028017003a 0x2352006c001001a 0xd5c13f8a7f0336 0x400680150076)) (q (w 0x271c0b6837a802b 0x341ab80150b36 0x125c0cd400d8002 0xd7c1d282230762) (w 0x51c11840158386 0xb140f384b9083e 0x72c0ea800f06a6 0x2400a82af04fe)))) (q (q (q (w 0x40e181b70416 0x3402a8005001a 0x3441e68222801b 0x120a007c1c306be) (w 0x1c0c540178272 0x40068013055e 0x1e00080df000a 0x1b2006c0f70261)) (q (w 0x95a009c001000e 0x76003800102ea 0x178445580270445 0x1e8c20083b903be) (w 0x1f5419480bb0de6 0x6c64f85f911ae 0x3400e88c10002 0x7e00388790386))) (q (q (w 0x230400f826300dd 0x6c0e1800d003a 0x246400388790002 0x2da00ec013000e) (w 0xce4253811d010e 0x5ac1fb80a50146 0x13ac00c8563041e 0x660038001193e)) (q (w 0x22aa00fc1c30445 0x1f5400f832b14b2 0x7e00080070036 0xdc432a878f14d9) (w 0x41428c8651098e 0x129c2258423003e 0x117c02c80ad015e 0x1e8c20083b90372))))) (q (q (q (q (w 0x216c19480bb0de6 0x3a400c88c10012 0x70c0068c9f0bf2 0x21e400d88d70faa) (w 0x12b427581451232 0x4c00e85ab11f6 0x60a006c0070002 0x409a845f0afe)) (q (w 0x5c1ce4019800e 0x5e003800111f6 0xaac156815906a9 0x7400888aa803b) (w 0x1b2432a82cf0f9e 0x16dc19087950f1e 0x5d412b802501ba 0x8f43ea8017095a))) (q (q (w 0x142c43c80010036 0x7ac14a4011800e 0x308c46c800303be 0xadc37986b307f2) (w 0x44460831f00ce 0x235c3ea83850a16 0x21e4000801b047a 0x24dc4ba4003800e)) (q (w 0xb3c4eb86c50bd2 0x114c05b82f900fa 0x8f405680af094e 0x1de2008c85b063e) (w 0x640c28071040a 0xe940dc801108be 0x1bcc45583f911b2 0x216c15b82090b6e)))) (q (q (q (w 0x2304004831f067a 0x8f400184eb000a 0x1f541c28013001a 0x400d828911ae) (w 0xe003891910f2 0x26b400140058416 0xa9c33f4009800e 0x22a416781bd137a)) (q (w 0x16a4174864f1196 0x2abc34c89670d8e 0x1b440cb806500c6 0x14340f183c70da6) (w 0x1ff466a80090602 0x21e411e83850386 0x4003801b0642 0xbc00b400d800a))) (q (q (w 0x3c45583490012 0x6c002823d001a 0x2600388790002 0x41c4a482ab0015) (w 0x1e5c3f8400b81ea 0x53c65e84ed055a 0x1b1c00188d70b52 0xc7c0ad86d10d4e)) (q (w 0x1f5446c87110eb6 0x25f449b86f514b2 0x244608879000a 0x65c00080070036) (w 0x56c52c800b0062 0x1b1c37a8cf502e2 0x22ac4be86d1126e 0x235c3ea81c3002a)))))) (q (w 0x230418f8879047a 0x4003801b0012 0x2446080cf000a 0x1c43c80010036) (w 0x1c3424005800a 0x2001c0050006 0xff800301be 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h28 h30 h42 h44 h52 h56 h58 h63 h64 h92 h94 h100 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u124 := (R (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3959 u63 63),(R u1 Z3 1),(R u1 Z3 1)⟩,Z796,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3013 57)⟩,⟨⟨(R Z270 u5 5),Z4035,(R Z270 u5 5),(R Z270 u5 5)⟩,Z958,(R u101 Z1934 101),Z3428⟩,⟨⟨Z457,Z4147,Z457,Z457⟩,(R u71 Z1161 71),Z2332,Z3633⟩,⟨Z635,(R (R Z1339 u94 94) u122 122),(R u52 Z2599 52),Z3864⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3978,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z823 1),(R u101 (R u65 Z1704 65) 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4055,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1021 u92 92) u116 116),(R Z2033 u36 36),Z3471⟩,⟨Z496,(R u56 Z1195 56),Z2359,Z3710⟩,⟨Z685,(R Z1393 u123 123),(R u37 Z2710 37),Z3899⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3997,(R u65 Z66 65),(R u65 Z66 65)⟩,Z879,(R u100 Z1855 100),Z3322⟩,⟨⟨(R u71 Z363 71),(R Z4076 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1060,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3525⟩,⟨Z541,(R Z1232 u120 120),Z2435,Z3759⟩,⟨(R u7 Z720 7),Z1558,Z2797,Z3919⟩⟩,⟨⟨⟨Z141,(R Z4016 u63 63),Z141,Z141⟩,Z906,(R u101 Z1890 101),Z3372⟩,⟨⟨(R u65 Z424 65),(R Z4102 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1114,(R (R Z2221 u111 111) u123 123),Z3589⟩,⟨(R Z593 u92 92),(R u121 Z1276 121),Z2511,Z3829⟩,⟨Z770,Z1591,(R u57 Z2921 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3963,(R u1 Z10 1),(R u1 Z10 1)⟩,Z800,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z288,Z4040,Z288,Z288⟩,Z970,(R u101 Z1940 101),Z3434⟩,⟨⟨Z461,(R Z4152 u63 63),Z461,Z461⟩,(R u71 Z1169 71),(R u42 Z2340 42),Z3645⟩,⟨(R Z646 u69 69),(R Z1363 u28 28),(R (R Z2644 u116 116) u123 123),Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z843 65),(R Z1735 u36 36),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4060,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1025,(R Z2061 u120 120),Z3488⟩,⟨Z514,(R u56 Z1200 56),Z2371,Z3718⟩,⟨Z700,(R Z1472 u30 30),Z2753,Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,Z887,(R (R u100 Z1869 100) u116 116),Z3326⟩,⟨⟨(R u71 Z368 71),Z4087,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3534⟩,⟨Z548,(R u57 Z1242 57),(R (R Z2458 u44 44) u64 64),Z3774⟩,⟨Z728,(R Z1577 u63 63),(R (R Z2803 u117 117) u120 120),Z3925⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4020,(R Z164 u36 36),(R Z164 u36 36)⟩,Z910,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3382⟩,⟨⟨(R u65 Z431 65),(R Z4126 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1126 u94 94),(R u100 Z2258 100),Z3610⟩,⟨(R Z597 u92 92),Z1282,Z2541,Z3837⟩,⟨Z774,Z1597,(R u57 Z2925 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,Z1659,(R u57 Z3123 57)⟩,⟨⟨(R Z296 u69 69),Z4045,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u52 Z977 52),(R u37 (R u7 Z1973 7) 37),Z3445⟩,⟨⟨Z477,(R Z4157 u63 63),Z477,Z477⟩,(R u71 Z1175 71),Z2344,Z3665⟩,⟨(R Z673 u30 30),Z1367,(R u56 (R u52 Z2654 52) 56),Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3986,(R u1 Z41 1),(R u1 Z41 1)⟩,Z859,Z1757,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4065,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1036,(R u57 (R u42 Z2074 42) 57),Z3501⟩,⟨Z522,Z1210,(R Z2378 u106 106),Z3742⟩,⟨(R Z704 u94 94),(R (R Z1495 u94 94) u125 125),(R u56 Z2764 56),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z895,(R u37 Z1876 37),Z3333⟩,⟨⟨Z387,Z4091,Z387,Z387⟩,(R Z1100 u30 30),(R Z2193 u44 44),Z3568⟩,⟨(R (R Z570 u28 28) u44 44),(R u57 Z1250 57),(R (R Z2484 u111 111) u128 128),Z3799⟩,⟨(R u71 Z742 71),Z1582,(R (R Z2855 u117 117) u120 120),Z3929⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4026,(R u100 Z182 100),(R u100 Z182 100)⟩,Z922,(R u37 Z1909 37),Z3388⟩,⟨⟨(R u42 Z444 42),(R Z4130 u63 63),(R u42 Z444 42),(R u42 Z444 42)⟩,(R u7 Z1132 7),(R u37 Z2285 37),Z3614⟩,⟨Z609,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2566 u58 58),Z3853⟩,⟨Z780,Z1605,(R (R u57 Z2929 57) u58 58),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z3166⟩,⟨⟨(R u7 Z311 7),Z4050,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1017 u92 92),(R u101 (R u71 Z2000 71) 101),Z3456⟩,⟨⟨(R Z488 u106 106),(R Z4165 u124 124),(R Z488 u106 106),(R Z488 u106 106)⟩,Z1187,(R u42 Z2348 42),Z3690⟩,⟨Z679,(R (R Z1389 u92 92) u123 123),(R u52 Z2662 52),Z3895⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,Z869,(R u100 Z1799 100),Z3317⟩,⟨⟨(R u7 Z342 7),Z4071,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1046 u5 5),(R u121 Z2109 121),Z3519⟩,⟨Z529,Z1222,Z2389,Z3754⟩,⟨(R u7 Z713 7),Z1553,(R u56 Z2769 56),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4011,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z902,(R u37 Z1883 37),Z3351⟩,⟨⟨(R u65 Z415 65),(R Z4098 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1106,Z2205,Z3574⟩,⟨Z577,(R u121 Z1268 121),(R u57 Z2493 57),Z3824⟩,⟨Z758,Z1586,(R u56 Z2875 56),Z3935⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4031 u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,Z947,(R u37 Z1913 37),Z3422⟩,⟨⟨(R u42 Z453 42),Z4142,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u7 Z1143 7),(R u101 Z2320 101),Z3618⟩,⟨Z628,Z1322,(R (R Z2591 u116 116) u122 122),Z3860⟩,⟨Z790,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3960,(R u1 Z6 1),(R u1 Z6 1)⟩,Z797,Z1640,(R u57 Z3014 57)⟩,⟨⟨Z284,Z4036,Z284,Z284⟩,Z961,(R u101 Z1936 101),Z3430⟩,⟨⟨(R u42 Z458 42),Z4148,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u71 Z1163 71),Z2333,Z3635⟩,⟨Z637,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2639,Z3866⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3979 u63 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z830 1),Z1712,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4057,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1022 u92 92) u116 116),(R u100 Z2048 100),Z3472⟩,⟨Z499,Z1196,Z2365,Z3713⟩,⟨Z687,Z1447,(R u37 Z2716 37),Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3998 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,Z881,(R (R u100 Z1865 100) u116 116),Z3323⟩,⟨⟨(R u71 Z365 71),Z4077,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1072 u69 69) u117 117),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3528⟩,⟨Z545,(R Z1234 u120 120),Z2439,Z3762⟩,⟨(R u7 Z722 7),Z1559,Z2798,Z3920⟩⟩,⟨⟨⟨Z155,Z4017,Z155,Z155⟩,Z907,(R u101 Z1891 101),Z3373⟩,⟨⟨(R u65 Z427 65),Z4116,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1123 u94 94),(R (R Z2222 u111 111) u123 123),Z3591⟩,⟨Z594,(R u121 Z1277 121),(R u121 Z2516 121),Z3830⟩,⟨Z771,Z1592,(R u57 Z2922 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3964,(R u1 Z16 1),(R u1 Z16 1)⟩,Z801,(R (R Z1656 u94 94) u128 128),(R u57 Z3110 57)⟩,⟨⟨Z290,Z4042,Z290,Z290⟩,Z971,Z1957,Z3437⟩,⟨⟨Z467,Z4153,Z467,Z467⟩,(R u71 Z1171 71),(R u42 Z2341 42),Z3651⟩,⟨(R Z651 u69 69),(R Z1364 u28 28),(R u56 (R u52 Z2648 52) 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z847 65),(R u100 Z1750 100),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z4062 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1028,Z2064,Z3489⟩,⟨Z515,(R u56 Z1201 56),Z2375,Z3721⟩,⟨(R Z701 u94 94),Z1485,(R u56 Z2755 56),Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,Z891,(R (R u100 Z1870 100) u116 116),Z3327⟩,⟨⟨(R u71 Z369 71),Z4088,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1080,Z2170,Z3563⟩,⟨Z551,(R u57 Z1244 57),(R (R Z2460 u44 44) u64 64),Z3776⟩,⟨(R u71 Z733 71),(R Z1579 u63 63),Z2806,Z3926⟩⟩,⟨⟨⟨Z178,Z4021,Z178,Z178⟩,Z913,Z1905,Z3384⟩,⟨⟨Z436,(R Z4127 u124 124),Z436,Z436⟩,(R Z1127 u94 94),(R u100 Z2267 100),Z3611⟩,⟨(R Z598 u92 92),Z1288,(R u52 Z2553 52),Z3841⟩,⟨Z775,Z1598,(R u57 Z2926 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3969,(R u65 Z21 65),(R u65 Z21 65)⟩,Z807,(R u37 (R u1 Z1666 1) 37),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z304 7),(R Z4047 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,Z982,(R u37 (R u7 Z1974 7) 37),Z3446⟩,⟨⟨Z478,(R Z4159 u124 124),Z478,Z478⟩,Z1177,Z2345,Z3666⟩,⟨(R Z675 u30 30),Z1378,(R u52 Z2656 52),Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3988,(R u1 Z42 1),(R u1 Z42 1)⟩,Z864,(R Z1763 u106 106),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z336 7),Z4066,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1038,(R u57 Z2076 57),Z3509⟩,⟨Z523,Z1213,(R Z2380 u106 106),Z3750⟩,⟨Z705,(R (R Z1496 u94 94) u125 125),(R u56 Z2766 56),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4007,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z897,(R u37 Z1879 37),Z3335⟩,⟨⟨(R u1 Z389 1),Z4092,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1102 u30 30),(R Z2194 u44 44),Z3569⟩,⟨(R (R Z571 u28 28) u44 44),(R u57 Z1251 57),(R (R Z2485 u111 111) u128 128),Z3801⟩,⟨(R u71 Z745 71),Z1583,(R (R Z2856 u117 117) u120 120),Z3930⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4027,(R u100 Z183 100),(R u100 Z183 100)⟩,Z928,(R u37 Z1910 37),Z3390⟩,⟨⟨Z446,(R Z4131 u63 63),Z446,Z446⟩,(R u7 Z1135 7),(R u37 Z2291 37),Z3615⟩,⟨Z615,(R (R Z1312 u28 28) u58 58),(R (R Z2588 u116 116) u122 122),Z3854⟩,⟨Z785,Z1606,(R u121 Z2942 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z312 7),Z4051,(R u7 Z312 7),(R u7 Z312 7)⟩,(R (R Z1018 u92 92) u116 116),Z2011,Z3458⟩,⟨⟨(R Z490 u106 106),(R (R Z4166 u63 63) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u56 Z1189 56),Z2349,Z3691⟩,⟨Z680,(R (R Z1390 u92 92) u123 123),(R u56 (R u52 Z2665 52) 56),Z3896⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3993,(R u65 Z63 65),(R u65 Z63 65)⟩,Z873,Z1817,Z3318⟩,⟨⟨(R u7 Z343 7),Z4072,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1049 u5 5),(R Z2112 u106 106),Z3521⟩,⟨Z535,Z1225,Z2404,Z3756⟩,⟨(R u7 Z714 7),Z1554,Z2771,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4012,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z903,(R u37 Z1885 37),Z3352⟩,⟨⟨(R u65 Z418 65),Z4099,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1108,(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨Z579,(R u121 Z1270 121),(R u57 Z2497 57),Z3825⟩,⟨Z761,Z1588,(R (R u56 Z2883 56) u64 64),Z3936⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4032,(R u100 Z187 100),(R u100 Z187 100)⟩,Z948,(R u37 Z1915 37),Z3424⟩,⟨⟨Z454,(R Z4144 u124 124),Z454,Z454⟩,(R u7 Z1146 7),(R (R Z2325 u111 111) u125 125),Z3619⟩,⟨Z629,(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2592 u122 122),Z3861⟩,⟨Z791,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3001 57),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3961,(R u1 Z7 1),(R u1 Z7 1)⟩,Z798,(R (R Z1653 u92 92) u94 94),(R u57 Z3015 57)⟩,⟨⟨Z285,Z4037,Z285,Z285⟩,Z964,(R u101 Z1937 101),Z3432⟩,⟨⟨(R u42 Z459 42),(R Z4150 u124 124),(R u42 Z459 42),(R u42 Z459 42)⟩,(R u71 Z1165 71),(R u42 Z2335 42),Z3641⟩,⟨Z641,Z1341,(R (R Z2641 u116 116) u123 123),Z3868⟩⟩,⟨⟨⟨Z35,Z3980,Z35,Z35⟩,Z833,(R u42 Z1729 42),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z321 71),Z4058,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,Z2052,Z3475⟩,⟨Z503,(R u56 Z1197 56),Z2369,Z3715⟩,⟨Z696,(R Z1469 u30 30),(R u37 Z2719 37),Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,Z882,(R (R u100 Z1867 100) u116 116),Z3324⟩,⟨⟨(R u71 Z366 71),(R Z4078 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1073 u69 69) u117 117),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3530⟩,⟨Z546,Z1235,Z2444,Z3763⟩,⟨(R u7 Z723 7),Z1564,Z2799,Z3923⟩⟩,⟨⟨⟨Z158,Z4018,Z158,Z158⟩,Z908,(R u101 Z1895 101),Z3375⟩,⟨⟨(R u65 Z428 65),Z4118,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1124 u94 94),(R u100 Z2254 100),Z3593⟩,⟨(R Z595 u92 92),(R u121 Z1279 121),(R u121 Z2523 121),Z3833⟩,⟨Z772,Z1594,(R u57 Z2923 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3965,(R u1 Z17 1),(R u1 Z17 1)⟩,Z802,(R (R Z1657 u92 92) u128 128),(R u57 Z3111 57)⟩,⟨⟨Z291,Z4043,Z291,Z291⟩,Z973,(R u37 (R u7 Z1962 7) 37),Z3439⟩,⟨⟨Z469,(R Z4155 u124 124),Z469,Z469⟩,(R u71 Z1172 71),(R u42 Z2342 42),Z3661⟩,⟨Z652,(R Z1365 u28 28),(R u52 Z2649 52),Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z849 65),(R u100 Z1751 100),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4063,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1032,(R u57 (R u42 Z2067 42) 57),Z3491⟩,⟨Z519,(R u56 Z1202 56),(R Z2376 u106 106),Z3722⟩,⟨(R Z702 u94 94),Z1487,(R u56 Z2757 56),Z3905⟩⟩,⟨⟨⟨Z87,Z4003,Z87,Z87⟩,Z892,(R u37 Z1873 37),Z3328⟩,⟨⟨(R u71 Z370 71),Z4089,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1097 u30 30),(R Z2191 u44 44),Z3564⟩,⟨(R Z568 u44 44),(R u57 Z1245 57),(R (R Z2461 u44 44) u64 64),Z3778⟩,⟨(R u71 Z736 71),Z1580,(R Z2832 u63 63),Z3927⟩⟩,⟨⟨⟨Z179,Z4023,Z179,Z179⟩,Z917,(R u37 Z1906 37),Z3385⟩,⟨⟨Z440,Z4128,Z440,Z440⟩,(R Z1128 u94 94),Z2276,Z3612⟩,⟨Z599,Z1296,(R u52 Z2557 52),Z3850⟩,⟨Z777,Z1600,(R u57 Z2927 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,Z810,(R u37 (R u1 Z1672 1) 37),(R Z3129 u63 63)⟩,⟨⟨(R u7 Z305 7),Z4048,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z991 u28 28),(R u101 (R u71 Z1988 71) 101),Z3449⟩,⟨⟨Z480,Z4160,Z480,Z480⟩,Z1182,(R u42 Z2346 42),Z3668⟩,⟨(R Z676 u30 30),Z1379,(R u56 (R u52 Z2658 52) 56),Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3989,(R u1 Z43 1),(R u1 Z43 1)⟩,Z866,Z1765,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u7 Z339 7),Z4068,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1041,(R u121 Z2102 121),Z3512⟩,⟨Z525,Z1219,(R Z2381 u106 106),Z3752⟩,⟨(R u7 Z707 7),(R (R Z1497 u94 94) u125 125),(R u56 Z2767 56),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z899,(R u37 Z1880 37),Z3337⟩,⟨⟨(R u1 Z398 1),Z4094,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1103,(R Z2195 u44 44),Z3570⟩,⟨(R (R Z572 u28 28) u44 44),(R u57 Z1253 57),(R (R Z2486 u111 111) u128 128),Z3821⟩,⟨(R u71 Z748 71),Z1584,(R u56 Z2869 56),(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z184,Z4028,Z184,Z184⟩,Z940,(R u37 Z1911 37),Z3401⟩,⟨⟨(R u42 Z450 42),Z4140,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u7 Z1137 7),(R u101 Z2307 101),Z3616⟩,⟨(R Z621 u5 5),(R (R Z1313 u30 30) u58 58),(R (R Z2589 u116 116) u122 122),Z3858⟩,⟨Z787,Z1614,(R u121 Z2943 121),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z819 1),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4052,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1019 u116 116),(R u56 Z2025 56),Z3467⟩,⟨⟨(R Z491 u106 106),(R Z4167 u63 63),(R Z491 u106 106),(R Z491 u106 106)⟩,(R u56 Z1191 56),Z2353,Z3707⟩,⟨Z682,(R (R Z1391 u92 92) u123 123),(R u52 (R Z2671 u36 36) 52),Z3897⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,Z875,(R u100 Z1845 100),Z3319⟩,⟨⟨(R u7 Z344 7),Z4073,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1051,(R u42 Z2124 42),Z3522⟩,⟨Z538,(R Z1230 u120 120),(R Z2406 u63 63),Z3757⟩,⟨(R u7 Z716 7),Z1555,Z2773,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z904,(R u37 (R Z1888 u5 5) 37),Z3353⟩,⟨⟨(R u65 Z421 65),Z4100,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1109,(R (R Z2219 u111 111) u123 123),Z3578⟩,⟨Z581,(R u121 Z1271 121),(R u57 Z2499 57),Z3827⟩,⟨Z764,Z1589,(R u57 Z2919 57),(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z247,(R Z4033 u63 63),Z247,Z247⟩,Z950,(R u101 Z1932 101),Z3425⟩,⟨⟨(R u42 Z455 42),Z4145,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u7 Z1149 7),Z2329,Z3620⟩,⟨Z631,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2593 u116 116) u122 122),Z3862⟩,⟨Z794,(R (R Z1630 u30 30) u64 64),(R u57 Z3002 57),(R Z3957 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3962,(R u1 Z9 1),(R u1 Z9 1)⟩,Z799,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z3024 u63 63)⟩,⟨⟨Z287,Z4039,Z287,Z287⟩,Z969,(R u101 Z1939 101),Z3433⟩,⟨⟨(R u42 Z460 42),Z4151,(R u42 Z460 42),(R u42 Z460 42)⟩,(R u71 Z1167 71),Z2339,Z3644⟩,⟨Z644,(R Z1362 u28 28),(R (R Z2642 u116 116) u123 123),Z3872⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3981,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z840 65),(R u42 Z1732 42),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4059,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1024,(R u100 Z2055 100),Z3477⟩,⟨Z512,Z1199,Z2370,Z3716⟩,⟨(R Z699 u94 94),(R Z1470 u30 30),Z2722,Z3902⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,Z884,(R (R u100 Z1868 100) u116 116),Z3325⟩,⟨⟨(R u71 Z367 71),Z4083,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1075 u69 69) u117 117),(R (R u42 Z2142 42) u58 58),Z3531⟩,⟨Z547,(R u57 Z1239 57),(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨(R u7 Z725 7),Z1565,(R (R Z2802 u117 117) u120 120),Z3924⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4019,(R Z163 u36 36),(R Z163 u36 36)⟩,Z909,(R u101 Z1898 101),Z3380⟩,⟨⟨(R u65 Z430 65),Z4120,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1125,Z2256,Z3596⟩,⟨(R Z596 u92 92),(R u121 Z1280 121),(R u121 Z2529 121),Z3835⟩,⟨Z773,Z1595,(R u57 Z2924 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z803,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u57 Z3112 57)⟩,⟨⟨Z293,Z4044,Z293,Z293⟩,Z976,(R u37 (R u7 Z1971 7) 37),Z3443⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,(R u71 Z1174 71),Z2343,Z3663⟩,⟨Z657,(R Z1366 u28 28),(R u56 (R u52 Z2652 52) 56),Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3985,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z851 65),(R u100 Z1754 100),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z334,(R Z4064 u63 63),Z334,Z334⟩,Z1034,(R u57 (R u42 Z2070 42) 57),Z3498⟩,⟨Z520,Z1209,(R Z2377 u106 106),Z3724⟩,⟨(R Z703 u94 94),(R Z1494 u94 94),Z2762,Z3906⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,Z894,(R u37 Z1874 37),Z3331⟩,⟨⟨Z386,Z4090,Z386,Z386⟩,(R Z1098 u30 30),(R Z2192 u44 44),Z3566⟩,⟨(R (R Z569 u28 28) u44 44),(R u57 Z1248 57),(R Z2483 u111 111),Z3780⟩,⟨(R u71 Z739 71),Z1581,Z2850,Z3928⟩⟩,⟨⟨⟨Z181,Z4024,Z181,Z181⟩,Z919,(R u37 Z1908 37),Z3386⟩,⟨⟨Z443,Z4129,Z443,Z443⟩,Z1129,(R u37 Z2278 37),Z3613⟩,⟨Z602,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2560,Z3852⟩,⟨Z778,Z1603,(R u57 Z2928 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3972,(R u65 Z23 65),(R u65 Z23 65)⟩,Z811,(R u37 (R u1 Z1677 1) 37),Z3158⟩,⟨⟨(R u7 Z306 7),(R Z4049 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1002,(R u101 (R u71 Z1997 71) 101),Z3452⟩,⟨⟨Z483,(R Z4161 u63 63),Z483,Z483⟩,Z1184,(R u42 Z2347 42),Z3670⟩,⟨(R Z678 u30 30),Z1381,(R u56 (R u52 Z2660 52) 56),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3991,(R u1 Z44 1),(R u1 Z44 1)⟩,Z868,(R Z1788 u36 36),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4069,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1044 u5 5),(R u121 Z2106 121),Z3515⟩,⟨Z526,Z1220,Z2383,Z3753⟩,⟨(R u7 Z710 7),(R (R Z1498 u94 94) u125 125),(R u56 Z2768 56),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z901,(R u37 Z1882 37),Z3339⟩,⟨⟨Z410,(R Z4097 u124 124),Z410,Z410⟩,Z1105,Z2200,Z3572⟩,⟨Z576,(R u121 Z1265 121),(R Z2487 u128 128),Z3823⟩,⟨(R Z754 u111 111),Z1585,(R u56 (R u52 Z2872 52) 56),(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4029,(R u100 Z185 100),(R u100 Z185 100)⟩,Z945,(R u37 Z1912 37),Z3415⟩,⟨⟨Z452,Z4141,Z452,Z452⟩,(R u7 Z1141 7),(R u101 Z2311 101),Z3617⟩,⟨(R Z625 u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2590 u116 116),Z3859⟩,⟨Z788,(R (R Z1627 u28 28) u30 30),(R u121 Z2944 121),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3977 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z821 1),(R u101 (R u65 Z1703 65) 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4054,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1020 u92 92) u116 116),(R u56 Z2031 56),Z3469⟩,⟨Z493,Z1193,Z2358,Z3708⟩,⟨Z683,(R (R Z1392 u92 92) u123 123),(R u37 Z2706 37),Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3996 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z878,(R u100 Z1848 100),Z3321⟩,⟨⟨(R u71 Z362 71),Z4074,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1054,(R u42 Z2126 42),Z3524⟩,⟨Z540,(R Z1231 u120 120),(R Z2408 u63 63),Z3758⟩,⟨(R u7 Z719 7),Z1556,Z2796,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4015,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z905,(R u101 Z1889 101),Z3359⟩,⟨⟨(R u65 Z422 65),(R Z4101 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1112,(R Z2220 u123 123),Z3579⟩,⟨Z583,(R u121 Z1274 121),(R u57 Z2503 57),Z3828⟩,⟨Z768,Z1590,(R u57 Z2920 57),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4034,(R Z269 u5 5),(R Z269 u5 5)⟩,Z952,(R u101 Z1933 101),Z3427⟩,⟨⟨(R u42 Z456 42),(R Z4146 u63 63),(R u42 Z456 42),(R u42 Z456 42)⟩,(R u71 Z1158 71),(R u42 Z2330 42),Z3632⟩,⟨Z632,(R (R Z1338 u92 92) u122 122),Z2594,Z3863⟩,⟨Z795,(R (R Z1631 u28 28) u64 64),(R u57 Z3003 57),Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
