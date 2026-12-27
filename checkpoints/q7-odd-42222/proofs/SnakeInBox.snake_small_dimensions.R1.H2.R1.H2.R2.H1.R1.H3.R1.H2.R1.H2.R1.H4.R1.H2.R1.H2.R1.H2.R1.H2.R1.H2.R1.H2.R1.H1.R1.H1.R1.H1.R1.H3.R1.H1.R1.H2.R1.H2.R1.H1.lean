import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (lf 286727) (lf 10994736881380318609451) (lf 990910679573217476) (lf 3309863)) (node (lf 11879587985) (lf 3557187619) (lf 139103322218653) (lf 917511)) (node (lf 1270064574955216914) (lf 106115691372719) (lf 1044962122311188646) (lf 116559775957036)) (node (lf 6644097059) (lf 7969930299079227113608) (lf 1859763) (lf 16913006656))) (node (node (lf 319495) (lf 1433647) (lf 123709622509781) (lf 3227973)) (node (lf 12147957909) (lf 99517749035156) (lf 53332622934048) (lf 10201464856)) (node (lf 990879889489035404) (lf 4362592289) (lf 7449976939) (lf 116560312827956)) (node (lf 11611218085) (lf 7315628109) (lf 8255266875) (lf 14228774996))) (node (node (lf 110512261177481) (lf 16040452263) (lf 136904298930377) (lf 3244381)) (node (lf 47832446984211) (lf 1531963) (lf 106993846205060452603936802) (lf 15033663584)) (node (lf 1318945) (lf 55531042054213) (lf 130307497500845) (lf 117659958689846)) (node (lf 30239724199971) (lf 62128917192781) (lf 3219847) (lf 123159664394326))) (node (node (lf 1433759) (lf 62126769446929) (lf 1810525) (lf 3309935)) (node (lf 17593863946260) (lf 173726729928748) (lf 1044961022799544484) (lf 117659019165736)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 62129789829200) (lf 125356808634426)) (node (lf 26391030841380) (lf 6107619411) (lf 3293455) (lf 16913301604)))) (node (node (node (lf 1220745) (lf 1417261) (lf 990910679573102740) (lf 3309873)) (node (lf 1543675923) (lf 3691405331) (lf 139103053652125) (lf 92369177608216)) (node (lf 120409073885339) (lf 140200686117023) (lf 128108608659657) (lf 126455380754476)) (node (lf 29139809902627) (lf 8560262142083443753096) (lf 8121147479) (lf 15301640259))) (node (node (lf 40134926016521) (lf 4228243499) (lf 123709622509769) (lf 3260743)) (node (lf 14295474325) (lf 34638307581975) (lf 123709823844560) (lf 11275567144)) (node (lf 2080595991) (lf 106115624206496) (lf 8255299691) (lf 126455917625396)) (node (lf 15369314469) (lf 14832738501) (lf 2072812) (lf 16644694136))) (node (node (lf 11611021453) (lf 35737416622125) (lf 9150593986187843240136) (lf 3277151)) (node (lf 100615985504407) (lf 105015911276699) (lf 59930162520133) (lf 16644276344)) (node (lf 35736342700049) (lf 11953940565911115702338) (lf 138554371571884) (lf 12214730806)) (node (lf 88859811084653856798556166) (lf 62128917192721) (lf 3285391) (lf 136353804124246))) (node (node (lf 2214731785) (lf 97318524526761) (lf 1567303803656110156) (lf 3219847)) (node (lf 88520954929301) (lf 35738356244527) (lf 61029808365607) (lf 11275206696)) (node (lf 123705863938193) (lf 126457663258823) (lf 62129655382064) (lf 16912957498)) (node (lf 92919941079177) (lf 14698602707) (lf 3277077) (lf 16913317990)))) (node (node (node (lf 1351821) (lf 97318390292645) (lf 531476438915366982) (lf 3277117)) (node (lf 29138736029715) (lf 12550840499) (lf 53332690001951) (lf 102264782405656)) (node (lf 88521223397525) (lf 140200551866543) (lf 128108608430249) (lf 17047060524)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 7986667575) (lf 116561655005256))) (node (node (lf 9740205152083120300038) (lf 11879702699) (lf 119311441666201) (lf 3244363)) (node (lf 17044108140563) (lf 531454995955236886) (lf 1013430876934635680) (lf 12483526714)) (node (lf 6375858207) (lf 106115624206496) (lf 62129722712109) (lf 17047126068)) (node (lf 15369412773) (lf 663631) (lf 2089198) (lf 117661971955796))) (node (node (lf 13758603405) (lf 35737416605737) (lf 1794139) (lf 3178861)) (node (lf 100066162573463) (lf 104466155454618) (lf 59380406698020) (lf 98967321215016)) (node (lf 10625612834976808763408) (lf 14295834821) (lf 62129856897071) (lf 105565599039546)) (node (lf 127005875314855) (lf 123709085556881) (lf 3178761) (lf 126458870415456))) (node (node (lf 5436088337) (lf 97318390276241) (lf 139103053766869) (lf 11274616839)) (node (lf 720660063086346376) (lf 34638576148527) (lf 531485236082032678) (lf 98967589650476)) (node (lf 123708011454617) (lf 44535120453641) (lf 974899) (lf 13893107776)) (node (lf 1044931881915957412) (lf 51132995624981) (lf 3326231) (lf 2080880)))) (node (node (node (lf 1613989) (lf 792728653582860428) (lf 118761685926038) (lf 3309887)) (node (lf 1243022086067363858) (lf 3557072917) (lf 53332690051105) (lf 116558433779736)) (node (lf 8117288054694580748428) (lf 7084410014100092207262) (lf 136904835670185) (lf 12080144436)) (node (lf 10773132750418941878306) (lf 6241787981) (lf 2040024) (lf 13422690376))) (node (node (lf 11342651529) (lf 11745452199) (lf 123709622493337) (lf 3211601)) (node (lf 47830836387863) (lf 104465887019158) (lf 6778806307) (lf 1278031)) (node (lf 10671579287) (lf 680003) (lf 62129722466349) (lf 109963377180726)) (node (lf 56627600613411) (lf 1712335) (lf 17114710206) (lf 14227996756))) (node (node (lf 385055) (lf 62125695672337) (lf 14832853203) (lf 3342701)) (node (lf 18143619768341) (lf 4362559533) (lf 130307766132933) (lf 11274838056)) (node (lf 123705863954589) (lf 15369674949) (lf 139654017433774) (lf 13893058618)) (node (lf 126456052433063) (lf 1728595) (lf 3162383) (lf 17047486560))) (node (node (lf 11879456909) (lf 864788446912512144) (lf 139103322218709) (lf 12482723847)) (node (lf 972865490711134344) (lf 106115691405495) (lf 127008828350631) (lf 11543273516)) (node (lf 2617548835) (lf 43985364631560) (lf 811059) (lf 125357211287616)) (node (lf 1044931881915941000) (lf 50583239802900) (lf 3309861) (lf 1044931881915941000))))) (node (node (node (node (lf 286739) (lf 102816082665643) (lf 990910679573217428) (lf 3326247)) (node (lf 14027071633) (lf 3557187603) (lf 139103053717709) (lf 2064391)) (node (lf 1270064576834289691) (lf 106115691372703) (lf 1071984270166769830) (lf 117659287601196)) (node (lf 3615787041520735256611) (lf 8560226109437932765320) (lf 1728691) (lf 17047224384))) (node (node (lf 581639) (lf 3288719399) (lf 119311441764553) (lf 3342661)) (node (lf 14295441557) (lf 99517749035156) (lf 53332622835744) (lf 136349643374616)) (node (lf 1302559) (lf 35738356162593) (lf 7315742819) (lf 117659824472116)) (node (lf 125905692598437) (lf 14027432133) (lf 8255135803) (lf 15033172047))) (node (node (lf 110512261243017) (lf 16040583343) (lf 123709622395033) (lf 3277149)) (node (lf 47832447049751) (lf 4228341811) (lf 15504023779) (lf 15302099044)) (node (lf 35736342749209) (lf 55531042086981) (lf 139104127393965) (lf 123157516910646)) (node (lf 56628540137507) (lf 62128917192777) (lf 3227907) (lf 125358687682646))) (node (node (lf 1695903) (lf 91880723694654925561987088) (lf 53332555817045) (lf 3342703)) (node (lf 13745371906056) (lf 173727132581932) (lf 1062975421309026468) (lf 123156577386536)) (node (lf 106113677893785) (lf 98531217821735768159698950) (lf 62129789829168) (lf 126456320278586)) (node (lf 22542538801160) (lf 5839151123) (lf 3326223) (lf 17047519332)))) (node (node (node (lf 1351817) (lf 3288703013) (lf 1761367) (lf 3178813)) (node (lf 1812111379) (lf 3959840803) (lf 9298167940976811344076) (lf 94568200896536)) (node (lf 102265185861787) (lf 105015911309487) (lf 128108608659625) (lf 11543642156)) (node (lf 55528088969251) (lf 745549) (lf 8121147447) (lf 917571))) (node (node (lf 40134926082057) (lf 7449468971) (lf 136904298930391) (lf 3342663)) (node (lf 117110136348821) (lf 279253416822489110) (lf 123709823844512) (lf 11544002604)) (node (lf 6375596059) (lf 12953567408) (lf 4501501009324950700074) (lf 12080513076)) (node (lf 12148121765) (lf 15906480325) (lf 2072796) (lf 2064463))) (node (node (lf 95118293082253) (lf 62125695688749) (lf 8265118743802991411352) (lf 3318163)) (node (lf 118208171548823) (lf 105015911211163) (lf 55531981545509) (lf 2064540)) (node (lf 53328528744465) (lf 125907840344261) (lf 1957999) (lf 136351656640566)) (node (lf 88859811120685952352403462) (lf 101553310987325458780586000) (lf 3293443) (lf 16913186902))) (node (node (lf 3288473609) (lf 106114751783085) (lf 123709890978005) (lf 3277179)) (node (lf 88520954929289) (lf 35738356244511) (lf 531485236082262086) (lf 136350717116456)) (node (lf 123708011454621) (lf 126458200178887) (lf 1007735) (lf 17047175226)) (node (lf 97318121808009) (lf 119861130461395) (lf 3211543) (lf 17047535718)))) (node (node (node (lf 1613965) (lf 130304007577771) (lf 531476438915366934) (lf 3309885)) (node (lf 46730922074131) (lf 12550856883) (lf 12913148743045081579550) (lf 105563317338136)) (node (lf 121506840682651) (lf 140200551866527) (lf 136904835899593) (lf 100067638165556)) (node (lf 55528357437477) (lf 1794253) (lf 2039929) (lf 117661166649416))) (node (node (lf 10268844169) (lf 11879702695) (lf 136903762043033) (lf 3260747)) (node (lf 30238247673875) (lf 531458844581478422) (lf 1859683) (lf 12886179904)) (node (lf 10805829787) (lf 12953452704) (lf 59930565189677) (lf 102266795671606)) (node (lf 1368103) (lf 647239) (lf 17114710206) (lf 123159530176596))) (node (node (lf 112711552966797) (lf 26941055115281) (lf 6376104027) (lf 3195245)) (node (lf 117658348617879) (lf 104466155389082) (lf 55531914428452) (lf 100066832859176)) (node (lf 10625756967207516225552) (lf 15369576645) (lf 13503516619794991923246) (lf 12482797626)) (node (lf 127005875364007) (lf 123709085524113) (lf 3211529) (lf 15033303136))) (node (node (lf 5436219409) (lf 106114751766673) (lf 121510733455517) (lf 11543085063)) (node (lf 7969714099905612644488) (lf 34638576148511) (lf 128108608643239) (lf 100067101294636)) (node (lf 123708011454609) (lf 44535120437257) (lf 1007715) (lf 116561118134336)) (node (lf 8560081976655523119240) (lf 46734814781461) (lf 3195163) (lf 16913465464)))) (node (node (node (lf 882795696851353736) (lf 1062946280693907596) (lf 972895731106496662) (lf 3350935)) (node (lf 10537345173) (lf 29140413874196) (lf 53332689952801) (lf 117657945423896)) (node (lf 990879889489084564) (lf 9371806279240076607646) (lf 1117020816129425608) (lf 109963242962996)) (node (lf 10773348923201055662114) (lf 7315529805) (lf 16712007896) (lf 136352864600136))) (node (node (lf 13490135177) (lf 12819226795) (lf 136903762026697) (lf 3244369)) (node (lf 47832447000599) (lf 100617260679318) (lf 7181492323) (lf 1695900)) (node (lf 12819095707) (lf 811075) (lf 13429720636300764741676) (lf 12214460470)) (node (lf 30239724216359) (lf 1695943) (lf 3162371) (lf 136353669906516))) (node (node (lf 9961593105864873607174) (lf 35737416572945) (lf 14832853147) (lf 3162479)) (node (lf 13745439023113) (lf 3959857197) (lf 1062977070778040516) (lf 109962437656616)) (node (lf 106113677910169) (lf 1630279) (lf 62129856946225) (lf 116560715481146)) (node (lf 1384489) (lf 5839167571) (lf 3211535) (lf 126459138850916))) (node (node (lf 10805715081) (lf 1466419) (lf 123709890928797) (lf 12885426183)) (node (lf 972865490711117960) (lf 106115691405487) (lf 131407143297191) (lf 109962706092076)) (node (lf 2885984291) (lf 43985364615176) (lf 679987) (lf 126456722931776)) (node (lf 1400875) (lf 46734747664404) (lf 3326245) (lf 1400875))))) (node (node (node (node (lf 548899) (lf 11678351531) (lf 972894631594852500) (lf 3195179)) (node (lf 14027202705) (lf 3959873587) (lf 121510330736797) (lf 2080775)) (node (lf 102815008792731) (lf 140200686117047) (lf 1071983720075411622) (lf 123156845821996)) (node (lf 1351717) (lf 8560262138234951729288) (lf 15168323762) (lf 14227767363))) (node (node (lf 1122313) (lf 4228259887) (lf 136903762043093) (lf 3211591)) (node (lf 117110136316053) (lf 12148048020) (lf 53332488618016) (lf 16912678936)) (node (lf 2214846487) (lf 4362477601) (lf 8255283307) (lf 123157382692916)) (node (lf 12148088997) (lf 14832771277) (lf 1702428286225432634) (lf 917583))) (node (node (lf 1155085) (lf 1450033) (lf 136904298930329) (lf 3211615)) (node (lf 84023517438318590189256710) (lf 8254906427) (lf 15436906723) (lf 15436316774)) (node (lf 53328528793625) (lf 11953868503918762827842) (lf 138554371768524) (lf 125356540198966)) (node (lf 56628540203047) (lf 53331750363153) (lf 3252619) (lf 126458199326806))) (node (node (lf 113261375897744) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3252619)) (node (lf 17593863946248) (lf 1564735) (lf 1062977070777794724) (lf 125355600674856)) (node (lf 123705863938201) (lf 127008023060679) (lf 508967238280806448) (lf 12483166266)) (node (lf 26391030841352) (lf 14430150867) (lf 3195157) (lf 15435956326)))) (node (node (node (lf 1613961) (lf 7315267629) (lf 52232641372183) (lf 3195197)) (node (lf 3025491222364862709779) (lf 3959840787) (lf 8265136760400524181660) (lf 98966247473176)) (node (lf 119857371906203) (lf 105015911309471) (lf 136904835915977) (lf 136350985551916)) (node (lf 55528357404707) (lf 876621) (lf 7986798679) (lf 2064451))) (node (node (lf 9740061028098951421958) (lf 7449468967) (lf 123709622509721) (lf 3162443)) (node (lf 14295670933) (lf 531458844581576742) (lf 123709823778976) (lf 12080873524)) (node (lf 4228112407) (lf 12953567392) (lf 1941613) (lf 136351522422836)) (node (lf 125906229502117) (lf 15906611405) (lf 16980476124) (lf 2064591))) (node (node (lf 112711552868493) (lf 62125695688745) (lf 9150593986187843141784) (lf 3342687)) (node (lf 118209782161559) (lf 102816351084699) (lf 59930162274341) (lf 2080924)) (node (lf 53330676293657) (lf 13758963909) (lf 62129856929895) (lf 16912924726)) (node (lf 100617059377319) (lf 101553901283135817486237712) (lf 3326211) (lf 17047404630))) (node (node (lf 5435957257) (lf 106114751783081) (lf 139103322218715) (lf 10200743943)) (node (lf 119307817394327) (lf 35738356211759) (lf 531485236082262054) (lf 16912810024)) (node (lf 106113677861009) (lf 1646665) (lf 974947) (lf 12885450816)) (node (lf 128104447385737) (lf 1744981) (lf 3227927) (lf 16643981424)))) (node (node (node (lf 1351829) (lf 130303739125925) (lf 531472590289027094) (lf 3326269)) (node (lf 46732801122323) (lf 1482805) (lf 1843297) (lf 10201096216)) (node (lf 86322065875085) (lf 140200551833775) (lf 136904835899561) (lf 102266661453876)) (node (lf 55528894308389) (lf 14631420108) (lf 16712007896) (lf 123158724870216))) (node (node (lf 11342585993) (lf 12819243183) (lf 123709622493385) (lf 3342667)) (node (lf 47830433718291) (lf 105015642742935) (lf 6913040483) (lf 1278019)) (node (lf 10805829783) (lf 565315) (lf 62129722662989) (lf 105565330604086)) (node (lf 25841275035683) (lf 778319) (lf 2089150) (lf 125358553464916))) (node (node (lf 253969) (lf 62125695672361) (lf 8255168603) (lf 3244397)) (node (lf 117659959279767) (lf 102816283967642) (lf 59380406452260) (lf 102265856147496)) (node (lf 88521357631641) (lf 14295867589) (lf 140203773452463) (lf 109963645616186)) (node (lf 100067236446375) (lf 1008921229322191048) (lf 3227913) (lf 136354475212896))) (node (node (lf 2951695242168969035784) (lf 106114751733905) (lf 139103053766813) (lf 12080021511)) (node (lf 972865490711134356) (lf 11732417495893935505438) (lf 131407277777095) (lf 102266124582956)) (node (lf 8264866511433774596240) (lf 43985364631620) (lf 1007699) (lf 117660629778496)) (node (lf 1044928033423917192) (lf 51132995510293) (lf 3178785) (lf 17047683192)))) (node (node (node (lf 73735) (lf 1062944631225090188) (lf 118761685827734) (lf 3178821)) (node (lf 99516339658901) (lf 12148162724) (lf 53332555735073) (lf 125354526933016)) (node (lf 990879889489084556) (lf 1581121) (lf 1049465172316979368) (lf 12080242740)) (node (lf 10773348927599370608674) (lf 6241755205) (lf 16712007896) (lf 16913072200))) (node (node (lf 13490266249) (lf 16040452267) (lf 119311307448473) (lf 3342673)) (node (lf 30238650327059) (lf 104465886920854) (lf 6913024035) (lf 14228357204)) (node (lf 12819095703) (lf 1613893) (lf 139104127590605) (lf 13893025846)) (node (lf 56628003282983) (lf 1958095) (lf 3187075) (lf 16913170516))) (node (node (lf 1302673) (lf 62126769446953) (lf 14698569883) (lf 3244399)) (node (lf 18143619768329) (lf 4362510381) (lf 1062977070778040484) (lf 13892911144)) (node (lf 123705863954585) (lf 56630687899719) (lf 62129856716849) (lf 117660227125306)) (node (lf 26940786663461) (lf 6107603027) (lf 3244303) (lf 15301738596))) (node (node (lf 11879456905) (lf 3691421747) (lf 139103322218701) (lf 13422362631)) (node (lf 1269787) (lf 106115691405471) (lf 1071984270166999238) (lf 11543371820)) (node (lf 6644080675) (lf 128107668906183) (lf 549504032302579762) (lf 12885819456)) (node (lf 32438613270563) (lf 50583239688212) (lf 3211559) (lf 32438613270563))))) (node (node (node (node (lf 1161964990027153414) (lf 12483674283) (lf 990909030104334484) (lf 3178801)) (node (lf 7674638256168252833928) (lf 3691405347) (lf 139103053717661) (lf 10470227992)) (node (lf 120407194837147) (lf 140200686117039) (lf 136904835916005) (lf 125355869110316)) (node (lf 24741763391523) (lf 8560262142083443769480) (lf 8121147495) (lf 15033172035))) (node (node (lf 22541666230281) (lf 7449485359) (lf 119311441764505) (lf 3227975)) (node (lf 12147990677) (lf 1499191) (lf 123709890961617) (lf 17046896664)) (node (lf 4228128799) (lf 35738289045536) (lf 7449960547) (lf 125356405981236)) (node (lf 125906229469349) (lf 15906513101) (lf 16980476124) (lf 1695856))) (node (node (lf 10537279629) (lf 26941189365801) (lf 136903761928345) (lf 3244383)) (node (lf 84023517546408279781031942) (lf 4501284809600976371738) (lf 1876069) (lf 1278064)) (node (lf 53330676293663) (lf 11953940561512800755778) (lf 130307430383788) (lf 126456051843126)) (node (lf 88858040197222780681601030) (lf 62127843385361) (lf 3260675) (lf 14362214486))) (node (node (lf 1187857) (lf 91882494649641645491191824) (lf 1567305453124927564) (lf 3187075)) (node (lf 17593863929864) (lf 35738356244535) (lf 1892455) (lf 126455112319016)) (node (lf 106113677893777) (lf 117661570236615) (lf 62129789599792) (lf 136351925076026)) (node (lf 26391030824968) (lf 14698586323) (lf 3227925) (lf 136354877866086)))) (node (node (node (lf 1220749) (lf 7315234853) (lf 65427317907479) (lf 3244349)) (node (lf 1220629) (lf 12282405043) (lf 53332690034775) (lf 100065759117336)) (node (lf 119859250970779) (lf 140200551866551) (lf 136904835915945) (lf 16912842796)) (node (lf 55528894275619) (lf 876635) (lf 7986798647) (lf 2080835))) (node (node (lf 9740205143287027277830) (lf 7449600047) (lf 136903762043081) (lf 3195211)) (node (lf 1237015) (lf 531458844581576726) (lf 123709555343520) (lf 12215091254)) (node (lf 6375596055) (lf 106115624206496) (lf 62129722712165) (lf 16912908340)) (node (lf 15369347237) (lf 8707854109071898083468) (lf 16980476124) (lf 2080975))) (node (node (lf 11611119757) (lf 62126769446959) (lf 9150593986187708924056) (lf 3228003)) (node (lf 118209782210711) (lf 104466155454634) (lf 59380406698052) (lf 94569274638376)) (node (lf 53330676293649) (lf 125908377215173) (lf 62129856929839) (lf 17047142454)) (node (lf 127005338443943) (lf 114912724066449) (lf 3350935) (lf 125359358771296))) (node (node (lf 3288604689) (lf 106114751766697) (lf 123709890977949) (lf 1277959)) (node (lf 119307280507017) (lf 35738356211743) (lf 531481387455791142) (lf 17047027752)) (node (lf 123705863905425) (lf 44535120453701) (lf 974931) (lf 109964048269376)) (node (lf 792726454291169416) (lf 51132995625029) (lf 3277079) (lf 2064496)))) (node (node (node (lf 1613973) (lf 130303739076749) (lf 118761685926086) (lf 3277119)) (node (lf 46732801155093) (lf 3557187605) (lf 53332690051153) (lf 109961363914776)) (node (lf 720662262378037388) (lf 140200551833759) (lf 128108474212521) (lf 105565196386356)) (node (lf 55528894341157) (lf 5436448837) (lf 2040040) (lf 125357748158536))) (node (node (lf 13490069641) (lf 16040468655) (lf 136904298930389) (lf 3178833)) (node (lf 30238650343447) (lf 104465887019174) (lf 7181475939) (lf 13423050824)) (node (lf 12819112095) (lf 581699) (lf 62129722662957) (lf 12214362166)) (node (lf 30239321546787) (lf 909391) (lf 17114710206) (lf 126458065109076))) (node (node (lf 253959) (lf 62126769446957) (lf 4501428942933745877018) (lf 3260781)) (node (lf 1253401) (lf 4362559541) (lf 130307497681093) (lf 105564391079976)) (node (lf 106113677910173) (lf 15369609413) (lf 131407076245678) (lf 12482895930)) (node (lf 126455515512999) (lf 941365585509941392) (lf 3326217) (lf 16913268832))) (node (node (lf 10805715085) (lf 797232803100295312) (lf 123709890928845) (lf 12214255623)) (node (lf 972861642219094152) (lf 11732417495893667069982) (lf 131407277777063) (lf 105564659515436)) (node (lf 8265006124671624741008) (lf 40136872591368) (lf 811091) (lf 123158187999296)) (node (lf 1044931881915957384) (lf 50583239802948) (lf 3178789) (lf 2081020)))) (node (node (node (lf 188423) (lf 1062946280693858444) (lf 118211594469526) (lf 3195205)) (node (lf 117108525703317) (lf 12148162708) (lf 53332622934096) (lf 126454038577176)) (node (lf 990878240020267148) (lf 4362592305) (lf 1117020816129196200) (lf 13893009460)) (node (lf 99517413531813) (lf 7315497029) (lf 16712007896) (lf 17047289928))) (node (node (lf 92919001391241) (lf 12819226791) (lf 136903762026649) (lf 3195229)) (node (lf 47830836371475) (lf 855784546461073558) (lf 7181459491) (lf 14362574934)) (node (lf 855771900802187414) (lf 46734412161093) (lf 139104127590573) (lf 116560447045686)) (node (lf 56628540153895) (lf 1712209) (lf 3195139) (lf 17047388244))) (node (node (lf 1433745) (lf 62125695639569) (lf 120960977617050) (lf 3285391)) (node (lf 18143619751945) (lf 173727132631084) (lf 8707908163813707907236) (lf 116559507521576)) (node (lf 123708011454623) (lf 98530627489893313900199942) (lf 62129722499121) (lf 123157785346106)) (node (lf 26940786647049) (lf 5704933395) (lf 3260687) (lf 136354743648356))) (node (node (lf 14026940553) (lf 3959857203) (lf 123709890863261) (lf 15033171975)) (node (lf 50031738707987) (lf 140200686117051) (lf 1071984270166999206) (lf 13892943916)) (node (lf 2886000675) (lf 128107668971721) (lf 1859795) (lf 136352327729216)) (node (lf 58827831861283) (lf 121510599237781) (lf 3227943) (lf 58827831861283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaba3fcc34f0801 0x124417784130af6 0x154427647fb8186 0x12241ca47fd838a) (w 0x2ec20a47ff88ea 0x200e1a083f69003 0x20160b4815900c9 0x181e2ec86670c0d)) (q (w 0x18c2403c4790b4d 0x1c1c885c30cca 0x17402f83189013 0x11b423e83949017) (w 0x107c05782ae901b 0x11c42418394901f 0x204e1f4841e9023 0x170e00385c50b85))) (q (q (w 0x16c2df86690bb5 0x10fc2cc45c5800e 0x57c0b98064902b 0x16c2e785e2902f) (w 0x87a2f1c62b0b9f 0x15e415848198096 0xb4240dc58f09da 0x199c2e8481d820a)) (q (w 0x207e02d80310bb2 0x16d2410c16f00c9 0xf9420b4823860a 0x209e0df84ec904b) (w 0x1062414c52d0b51 0x142c27f482b87ca 0xa3c15c482d8986 0x20c62838596905f)))) (q (q (q (w 0x16aa419c2e50b69 0x20442d54835890e 0xaec09e80d29023 0xeb42a44837856e) (w 0x176c334862e8a93 0x153441cc05b0722 0xffc2d5483b8aa2 0x20f6212859887ff)) (q (w 0x1f2241fc5070b29 0x167a420c4470862 0x111c2cf48438a26 0x211e29f85ae908b) (w 0x16a2302c6690c09 0x67c0f748498a7e 0x19a42f9484b84de 0x213623085ac8be7))) (q (q (w 0x16d2427c3db07f5 0xbfc168485185fe 0x2156136806490a7 0x73442bc3010579) (w 0xbf617e806490b3 0xa6a42dc27d0559 0x10ec2cf485d84fa 0x9bc0cf81f88b3f)) (q (w 0x218627d85b890bf 0x18a220dc3650835 0x7440fa46298cbe 0x219618b82b890c7) (w 0x1382426c52d1099 0xd9437048678986 0x21a62c385890dce 0x136a435c53f09b9))))) (q (q (q (q (w 0x8ec032486d8986 0x21c617282d090df 0x192439c2dd0e1d 0xbe415c4875839a) (w 0xc1c184806490ef 0x1bd243dc32d10f3 0x1b2a43ec2dd05ae 0xb9415c48119022)) (q (w 0x220624085aa90ff 0x16aa441c30f0571 0x4dc437488588c2 0x4cc437c2d105aa) (w 0x2226136832a910f 0xae217dc2fb05f9 0x100a17ec293061a 0x222e04f848707ca))) (q (q (w 0x2236188831300c9 0x223e39982db0de5 0x165a448c2d90ed1 0xc2c16748938a32) (w 0x18be3178390912b 0x16ba44bc365083d 0xd3c26d48998a5a 0x22561018894869f)) (q (w 0x226e082830d05a1 0x1f7a44ec89500ca 0x104a44fc72d032a 0x1a419348a187b6) (w 0x14441b348a380d6 0xf242b448a586d6 0x16fa454c261114f 0x12d426848ab8cd2)))) (q (q (q (w 0x106e066841a915b 0x16f62de862d0721 0x18b6040823700c9 0x192457c3651049) (w 0xfa420b48b18192 0x6a41ac84e09167 0x22de28484e0916b 0x19245cc3e7080d)) (q (w 0x197c30b48bb8102 0xa4414e46178bbe 0x5b413a8330917b 0x23061d68394917f) (w 0x230e14982f905a1 0x78a45cc4711171 0x6fc0f048c5837e 0x7c01082b0918f))) (q (q (w 0x163c0df82ac9193 0xd9428485009197 0x33415d48cd8986 0x23461e18378919f) (w 0x13820aec15d1041 0x20860d481f5001a 0x38a1a9c35309c1 0x4e408748d38056)) (q (w 0x6ec17882ac91ab 0x17042ed805b05e3 0x2dc2c580070b7e 0x87a2e0c2850166) (w 0x172431948d780a6 0x3ac0f745c98722 0x236604b83fa8c67 0xae246dc50b09b9)))))) (q (q (q (q (q (w 0x161c3f548dd819a 0x238601580e691bf 0xff2471c4330b31 0xd0442748e58682) (w 0x134c2bb83fa909f 0x12d429b84d091cf 0x23ae0a680e091d3 0x382476c34109a9)) (q (w 0x12d426748ef8932 0x18c6318839091e3 0x1292479c58b0e9d 0xf0c1bd48f58786) (w 0x23e60d682a291ef 0xcb247dc1a70539 0xf6c1fc48fd85ca 0x38401385c091ff))) (q (q (w 0x74415b490181ce 0x24162a188d69207 0x16c31b86670bb1 0x24262238598920f) (w 0x1652485c0530439 0x12d4275490d8a1a 0x176e2ed805a921f 0x98c303c60700b5)) (q (w 0x9cc135806484c7 0x244e1ae84ee9223 0x245605d8591055d 0xfe248bc42b0b31) (w 0x23c248cc29b0af6 0x65442e48f18682 0x2dc05985c49237 0x199c2fa8152923b)))) (q (q (q (w 0x16720a9c05b0bb2 0x10c1c2491f8882 0x248e1a083fa9243 0x16aa492c09701cd) (w 0x249e3d786cd0ffe 0x16aa494c3c506f1 0xac2495c7af101a 0x6540f3492d84fa)) (q (w 0x24c614882a2925f 0xaf21c8c6350721 0xf94226463583a2 0x121c226c4070812) (w 0x24d6137832a9267 0x16ac2d484591181 0x175633285d49183 0x16d249bc0b301c5))) (q (q (w 0x199431049398626 0x199c2dd80068c43 0x12c0b081209277 0xf842478410927b) (w 0x24fe1a088e687c3 0x15a24a0c30f0b69 0xf6c20a49438786 0x251e43c85b4928b)) (q (w 0x1924a4c0cd01f1 0xaea4a5c315062e 0x21524a6c4190b06 0x208c349485584ea) (w 0xc0c1808064929f 0xadc064887492a3 0x130c26f48758572 0xa641fc44df8346))))) (q (q (q (q (w 0x15dc1f984d292a7 0x25561ed83f687e7 0xcba4abc09711fd 0x9ae43c806504d6) (w 0x1d024acc2e5065d 0xb424adc5890b16 0x9f4465495d88b6 0xf2412f856692bf)) (q (w 0x177e32f85de92c3 0xbd617a861700b5 0xbea30bc09707f1 0x107217dc2ff0f5e) (w 0x152c2b3496386ca 0x17418d4965877e 0x13c10f431b80be 0x176433385f492cf))) (q (q (w 0x10420a8c05b02a2 0x16e22fac49f06de 0x25ae2b389698a96 0xd6c468496d8786) (w 0x25c61f983f692df 0x22724b9c2ff0b6d 0x6543ee489d8526 0x25de04b891892eb)) (q (w 0x25e634481950d39 0x1924bdc04301f5 0x1ebc4a8497d8eb2 0x33420e497f860a) (w 0x218643082be9303 0x66c2dd86670bed 0xd40f7419b800e 0x260e10382188b77)))) (q (q (q (w 0x17aa2dfc5bf000d 0x16a455c0071156 0x26162f785df8bbe 0x104a490c3651241) (w 0x13f24c3c3db0176 0xc14198498986ca 0x263625a84ec9317 0x21e42db89650959)) (q (w 0x263e11e820492cb 0x155a2acc3bd0ab1 0xee41ea4557877a 0xee61dc83d687ab) (w 0x16e21ebc3bd0c59 0x7c062462d861e 0x31e00f80c6818b 0xd7a1e5c3b10795))) (q (q (w 0x8c1b0435f8046 0xd8e011836286c3 0xba016c01d0059 0x74018402f803a) (w 0xd1619a83448063 0x124a1a4c3350691 0xedc2a94493876a 0xd1e19a83468aa7)) (q (w 0x13021e6c3b10799 0x840e444c18676 0x71e01081c68393 0x22520e5c0210395) (w 0x142c26f48958526 0x1ff62c787fc89bf 0x16d24c8c2930571 0x7440f4993862e))))))) (q (q (q (q (q (q (w 0x18e0318886903f 0x24723fdc5910ff5 0x17340034887803e 0x171e2e380068b9b) (w 0x16a003c5cb000d 0x176402d45cb8bba 0x16e2f0805a8bb3 0x1692260c64f0981)) (q (w 0x199c32d45a58cd6 0x176633385d88bbb 0x18322f0c6690bc9 0x19a430f45e58cd2) (w 0x187e334863e8c1b 0x16fa31fc6690ca5 0x19a431745bf8cd2 0x189e33286268c5f))) (q (q (w 0x17b22f3c6650bcd 0x19942ff45ed8cca 0x130633284c08bff 0x171a327c65f0cad) (w 0x192c00345c78cbe 0x16e325805a800f 0x17c22ebc61b0bad 0x186c2fd45f18c36)) (q (w 0x180e30d86028bf7 0x173230ac61b0c29 0xcdc1af45cd8c36 0xd8619b836086bf) (w 0xd7a1b1c33706c5 0xecc1b0435f8766 0xd8e1d9836286c3 0xd9a1b4c3bb06d1)))) (q (q (q (w 0xeec1b543678776 0xeee1dd88a486d7 0x204230dc591130d 0x7c2e0464b8d76) (w 0x194e3b883948b83 0xaba32bc7a10729 0x654361465b84fa 0x160c203465f8d52)) (q (w 0x199e25c857c8ccb 0x21a334c4b70af9 0xc3c167466b806a 0xa0c2e147718526) (w 0x42446147a18502 0x642a2821e9023 0x9bc198454586b2 0x9c41348064914b))) (q (q (w 0x261e16c86b0923b 0x14b426849958d56 0x266612b8568932f 0xd8a4cdc19311d1) (w 0x78a2f1c3b30bc6 0x15a24cec1b7030e 0x64c463499f84aa 0x268e0db88869343)) (q (w 0x1b2a4d2c5b50e61 0x6ec4d149a78b56 0x26a601588d09347 0x16ac3f4850d0f39) (w 0xd941c049ab8b2a 0x26be4d182ac935b 0x12924d8c52d0ad1 0xf0c470837b07ea))))) (q (q (q (q (w 0xd6c20e49b38056 0x26de1e08838936b 0xd0447b84ab0fad 0xac41f87e10fde) (w 0x1a9446589ab0fd2 0x219a4d5c2e7050a 0xd043f08507035a 0xac47b4867867a)) (q (w 0x1f5c43387ef1373 0x1fa4217842b0f3a 0x26ac48a88cb0f96 0x1ef417382850d4a) (w 0x26ae29b88ec90cf 0x219c4ddc2d90e1d 0x219e2d587690e5e 0x219c2d582d70ed1))) (q (q (w 0x48410b85ae90cf 0x1cb44d380a7054a 0x1c3210bc8670fe6 0x219c3b3821705b2) (w 0x85e433876705ae 0xa6a2f2c5e50bb5 0xf7c1fc4767832a 0x26f621584aa90cf)) (q (w 0x39a4dfc02b03cd 0x21ea4e0c0270296 0x48243dc33304e6 0x21e403c89a7014e) (w 0x1fdc3d68333065a 0x26e24d3c7810e5e 0x10bc270879d067a 0x26e6283883f0986)))) (q (q (q (w 0x26e24e1c0970535 0x1d9c3f089c3030a 0x245446587cb0fd2 0x1ef41428833012e) (w 0x26e63b487ef0d4a 0x27162e5862706c1 0x141c22083670a01 0x6fc3f4883f0986)) (q (w 0x6543f082b10366 0x1f2c2c880bb0536 0x1fdc4dc87d7137a 0x1fcc14289a7012e) (w 0x16ac3de86a50ed2 0xd6c1ba4217842e 0x136c27e833d134f 0x15a42b3852d0a96))) (q (q (w 0xefc25644db8986 0x118c23283909373 0x271e1a084d2937b 0x250a4e4c2370aad) (w 0x20224e5c2550a6e 0x9042ac49cd812a 0xd9426188cd09fa 0x2746147829c939f)) (q (w 0xc9a4e9c3c30acd 0x275e12e89d5829a 0x1b0239ec73d0729 0x152c2d849d9829a) (w 0x27760c984d093b7 0x14f438fc71f0729 0x27860c889be93bf 0x38a4f1c02b125d)))))) (q (q (q (q (q (w 0x1d924f2c01f003a 0x226426849e785ae 0x27ae05782be93d3 0xccc19683031221) (w 0x27be172896893db 0x27c61ee846307f1 0x27ce29784b709a1 0x27d63a588230fe9)) (q (w 0x210a4fbc8230fed 0xb5c3c048438882 0x1da439789f713f3 0x6ac38749f78e9a) (w 0x27f616c89d113f7 0xcb24ffc2450665 0x280e3fb8a01860a 0x27dc50189fd0f01))) (q (q (w 0x85c2d5874d0ed2 0x27de29a8630842f 0xe524fec1ab0549 0x16ac37646dd8dba) (w 0xd0c3174217842e 0x28164f984d51407 0xf7c2be84cb07f5 0x239a503c18b0b7e)) (q (w 0x280e50389f31406 0x280c145828d0b7d 0x12e41f9857c9407 0x1d2504c28b0316) (w 0x1d6013825f0792 0x282e19c833b0af9 0xd1a506c4bb0c5d 0xf7c1fc83fb073a)))) (q (q (q (w 0x17642ed861d0b7e 0xf7c45580c6941f 0x61c17148ab87b6 0x1d60a580749423) (w 0x16fa509c9f11405 0x285650980931412 0x285e0a1812f01c1 0x286612d8149064d)) (q (w 0xcfc1b18a0d0af9 0xdec1bc83df016a 0x189c01588d30786 0x176c2e58a0f0b7e) (w 0x2d64f88a0b13ca 0xcfe38888470fc5 0x27942ec861d068d 0x283612281e09417))) (q (q (w 0xfea4e7c509139d 0xfea507c339066a 0x2d250dc3f9073a 0xb8a50ec003051a) (w 0x149c291856304aa 0x283c2be8a1b0c5e 0x119424f4a1f93e2 0x6dc17b4a218782)) (q (w 0x40450882c70306 0x27c450785bf03fe 0x288431785f313ca 0x287c2bb83db0926) (w 0x16fa0ffca0f13e2 0x284c50e81ff0516 0x18642ec860b141e 0x177c32485db00b6))))) (q (q (q (q (w 0x286c31741ff93ca 0x176c0ff85750b42 0x7fe4f289f1141e 0x8b426084cb03c1) (w 0xd1a17bc24d0aa2 0x159c2b183c30992 0x16f4318861d05ee 0x148c2b142f7849a)) (q (w 0x15f417bc2f70a4e 0x13061268003051a 0xbdc0da817d03c1 0x14bc1a342f7849a) (w 0x153c2b385630786 0x170c49d86310c3a 0x130417b857d0516 0x27c450783fb1436))) (q (q (w 0x78217bc24d13ca 0x283c2e681b51422 0x27c450783910c2a 0xf6c1ef84931442) (w 0x9344f289f105ee 0x64c17144c18c8a 0xe4430a822d03c2 0x18741fd824d068e)) (q (w 0x27c45078a1b0b7a 0x158c29b82e28a47 0x9341fd83470a46 0x16f430e83910c2a) (w 0xb8e4f88a0f1436 0x794291c22d0acd 0x182e126802b0786 0x182c260857505c5)))) (q (q (q (w 0x15a41cf83fc85c7 0x26ba260c3c108ca 0xf6c1ef80c705ce 0xed425140c78af6) (w 0xba419346158762 0x8b426681e08c33 0x284612685670ad2 0x1f72509c25d064d)) (q (w 0x153c2e44a1d8a7e 0x190e23386430bbe 0x31a50fc6610aa5 0x38450982e9130a) (w 0xe5c1fe40c793ca 0x27962b489858732 0x288e17581431425 0x28961d883b70acd))) (q (q (w 0x392513c28f053d 0x13ba514c01f003a 0x37c1934a2b897a 0x153c31840df83ce) (w 0x28b62df85c30bb6 0x28be013814901cd 0x792518c18b09a1 0x6dc14382b101b6)) (q (w 0x95412e86f69467 0x28de2c58712946b 0x228251cc0790665 0x10a425548a18b12) (w 0x1e9e3d383949477 0x150c3d34a3d8a7a 0x290612981e6947f 0x21e251eca3d0fb9)))))))) (q (q (q (q (q (q (q (w 0x208c39f4a438096 0x291e3d68394948b 0x261432188671459 0x176a321c5630ad2) (w 0x29262b18a05045a 0x18e42ed83cb0a45 0x148e52485350c5e 0x15a411689070795)) (q (w 0xa342e149078ac6 0x13a40dc857d1497 0x172c33085530b0e 0x2320dcc22d00b6) (w 0x170c06e828d01fe 0xba40da832701be 0xf2c31d86370bb2 0x79c01381b90ace))) (q (q (w 0xe2c12e89bf03c2 0xfea06fc5a3071e 0xe442e683df0126 0x13a629a852f099a) (w 0xba4115c22b058d 0x170c2ec828d01fe 0x9c1e5863b0c6e 0x3fe2d1838b0056)) (q (w 0x148c06fc3dd01bd 0xa3c18282b88a47 0x3843a680af149b 0x24c1fc849d1202) (w 0x15a41e08a2d07be 0x1eac3c686830ac6 0x62c27485690792 0x24063d5878d0d06)))) (q (q (q (w 0x1d341478305056d 0x14d431785db0376 0x79c0d980271492 0x1a0c48089f303c2) (w 0x382480c7ab0f1a 0x18ba516c0930162 0x28164f98a050a6a 0x2bc05b8a4d0e99)) (q (w 0x293617982ae9493 0x280c0498a090b85 0x26a2504c5cb0bb6 0x286c1fd8a0b0bc6) (w 0x7fc2b785890b0e 0x130c45b41ff9382 0x161c1fd87e9067a 0x206403248b78ade))) (q (q (w 0x14b422f81071222 0x153c17b856307b2 0x8843d687ab0b42 0x18bc1714a4f8d96) (w 0x1fa40de84ec85c7 0x14b41a584e30986 0xbdc2b18a470aee 0xb8c2d0854f149e)) (q (w 0x182c3ce88b70982 0x1eac3c6868303fe 0x279217bc7e10f02 0x285448345398a72) (w 0x15b42b983430bb6 0x134426a822d004e 0x158c4df81e103ce 0x22de12a85370326))))) (q (q (q (q (w 0x172c2e081bb0561 0xe422e0c2850b16 0x27962e780b50b42 0xefc1a58053075d) (w 0x158c2b38a470a5a 0x1e743f0854f149e 0xd1c46c434b8c16 0x16f42e6861d07be)) (q (w 0x2794305834b0722 0x62c5258a068697 0x18660a6861893cb 0x281e0f3817903c9) (w 0x29c50ac04f0035 0x282c5028025030a 0x18644f880e70bb6 0x1b2c511814d1366))) (q (q (w 0xcf450d8a2f04ba 0xb64387856f07f6 0x1e343d582d70e5e 0x6e40f24a0b8d06) (w 0x15a43ce85210056 0x12ac1df84290ace 0x1f2c50587d7095a 0x1a0c2b5856f0b12)) (q (w 0x97451187ab0f1a 0x12fc05a41b9945e 0xb142be83911406 0x31c16185cf0bb6) (w 0x53430c89f11426 0x28bc12e8a230982 0x28244f280de816b 0x288c2ed85cb016a)))) (q (q (q (w 0x286c1c840c7945e 0x37e2ba85a10b46 0x28bc51185cf018e 0xb0e2748642818f) (w 0x158c48380ff03c9 0xf741fd8a11099a 0x9740c582c30716 0x27cc29181e081ff)) (q (w 0x28bc12e8a2301fe 0xfec0dd88aa81ff 0x26fc1a081e50316 0x288c07f802b11a6) (w 0x2d605a80c704ba 0x1c3c0d680a70549 0x6e405a87e105b2 0x1cbc3d5878d0d06))) (q (q (w 0x1da43f786cb05ae 0x13c38740b58d4a 0x1eac3c68683116e 0x31e3f786cb1446) (w 0x23c15281ad1375 0x6e60c282a481ff 0x48407f80c70fc1 0xb5c39780b5011e)) (q (w 0x1ef435287690d96 0x1d3205ac2170b56 0xbda063c58b1402 0x158c298870f035a) (w 0x7fc3f082e30a9e 0x1e3434182951202 0x13043fb87810f56 0xd2c36540ff93e2)))))) (q (q (q (q (q (w 0x1c3c0c28189032a 0x1cbc13f82db0536 0x13044f889c101fe 0x1e043d5878d0d06) (w 0x7fe4d782ae81ff 0xb94182874d050a 0x25940338273065e 0x1a0c45b870f0587)) (q (w 0xb8e3d687ab0f1a 0x1eb43d5878d0585 0xfec1ee862e8587 0xf2c2b483470a62) (w 0x18dc0a9853911c2 0x172c2ed85d90c42 0x1eb4033896482a7 0x23f40dd82ac85ef))) (q (q (w 0x1d3414282f702a6 0x1ef4161870f1402 0x1a943d5878d0d06 0x1ef417187d70f02) (w 0x1f5c3f787810d4a 0x1fbc3fb80c701fe 0x27fc3de86a50f02 0xa1415740ff8f02)) (q (w 0x3843a6812702a7 0xcca161ca491402 0x1cbc16d870f1222 0x1eb407f81230586) (w 0x1a943c087f7018e 0x1d44b287d681ff 0x28cc2e185c100ce 0x1eb43d5878d0d06)))) (q (q (q (w 0x11404987ef018e 0x28043a6808f0242 0x290c38740458d96 0x1eb41228255065e) (w 0x1145248a4c80eb 0x28043a6828500ea 0x25c39786cb0242 0x1fdc06380ff011e)) (q (w 0x1fbc3c086a50f7a 0x61c0db81e0808b 0x1da405a804480eb 0x1b42022c2170b56) (w 0x1b4a05ac6d505ae 0x28c2063c58b1046 0x232433b40ff8972 0x4b409482c68247))) (q (q (w 0xce419a83f68253 0x85e0278120830f 0x792161c0a70d81 0x392171c24d0376) (w 0x158a17bc145016e 0x1824133434b848a 0x12fe14288ca84cf 0x792260c1ad0539)) (q (w 0x12e42e142a98552 0x15dc27745238c62 0xa1405b8a4c8a73 0xbc614282f08b83) (w 0x782304c4b7099d 0x15f2113c22d044e 0x1aba146c28d07be 0xa2c3334619814e))))) (q (q (q (q (w 0x49409784a08c87 0x22ae1b18378824b 0xfea45bc4b713b9 0x23c1fd48fd87be) (w 0x1c6c28687289203 0x274400a829e92cb 0xf0441d49af851e 0x20ee2b485630792)) (q (w 0xa92293c5270af9 0x15dc1fb49bb8362 0x27fe1a089e5899e 0x752501c42b0b29) (w 0x140427e82418482 0x282e0df81e49413 0x28461a2860d0ba5 0x288e14382890b7d))) (q (q (w 0x28c60c98255118d 0x22c245bc533116d 0x254415b82b903a6 0x141428881d49163) (w 0x100a0eac58109fa 0x4d40684a33802e 0x29260ca84d29487 0x65452485790535)) (q (w 0x21de14988769497 0x812527c4251049 0x18941af4a518472 0xf7c2778a538b7e) (w 0x16aa52ac56f07b6 0x69c1524a5788f2 0x296e2c1840294b3 0xe5252ec4c30a01)))) (q (q (q (w 0x9744df4a5f8eb2 0x145628a859694c3 0x1662531c7fd110d 0x25c5254a65886e) (w 0x16ac3ac880c9497 0x268612889a0901b 0x16d42d882430aad 0x292e1a08a4a94cf)) (q (w 0x246a534c0bb11a5 0x10942ca4a6b812e 0x1d663ac87fe8b2b 0xcca3ffc6b10b56) (w 0x29be0b38a6d84ea 0x16d42d883070aad 0x29ce273851c94e3 0x16aa53ac0a10549))) (q (q (w 0x16a42a38a77875a 0x29ee21d890c94f3 0x165a53ec5370ac5 0xda45274a7f8a1e) (w 0x11944e64a4f8a1e 0xf244db49cd88c6 0x101400680f6936f 0x9140f7400d8146)) (q (w 0x14bc4fb40a3804a 0x27de1ed841081ef 0x79a540c19f0539 0x126c2b34a838322) (w 0x2a1e1a08760950b 0x260a544c3c30945 0x7d24c1c1a1009e 0x167a545c009002a))))))) (q (q (q (q (q (q (w 0x15442b3459f8a32 0x2a3e0ca81e0951b 0x123c41c4a9184ba 0x5040784a938922) (w 0x2a5e1a08374952b 0x2a6628384c31411 0x16fa154c2a901c9 0x2a760718a9b8126)) (q (w 0x105254fc35d1289 0x16d2550c2b10af6 0x34620e80d1027a 0x163c05d835d1541) (w 0x2a860c284e0827b 0x2a8e0dd81b70b89 0x2ec07281271229 0x2a9e0a280e4954b))) (q (q (w 0x1da2554c1a50549 0x7640f747ff8ffe 0xa941958009060e 0x2aae53f826f033e) (w 0x232c0df857909d9 0x14e629c8410955b 0x2abe03680690945 0x15a24c0c3651301)) (q (w 0xc4558c06b00da 0x233412089889567 0x55c03242418986 0x65426a498982ce) (w 0x2ade0c785c2956b 0x16ca2ffc5ff0b95 0x2aee2aa8ab9860e 0x24ec55ec61d0689)))) (q (q (q (w 0x2b0606482bc957f 0x9d4136895100ca 0x148e25b85229587 0xfea562c57909a1) (w 0x13a626684e907ba 0x2b1e1fd8577099d 0x65414180910535 0x2b2e182832a9593)) (q (w 0x140a566c3bd0b61 0x22ea281c51106ca 0x14f41ca48bb8266 0x1aec1ca4acf8f52) (w 0x3d400480f88d77 0x3e609c80d281eb 0x14aa568c14d11c1 0x1d32295c9b70aba))) (q (q (w 0xbe41954ad39046 0x2b5e41186cc95ab 0x2b663ba82570e05 0x2aa256dc6370799) (w 0x146448f4add814e 0x1cbc16d870e95bf 0xd40d081f895c3 0x2c0fb4ae384e2)) (q (w 0x11c08b41f183e2 0x2b9e27a85b095cb 0x16ca574c8230e89 0xc1c4c44aeb8aae) (w 0x1b0a576c3330656 0x12d44894aef814e 0xf140a784a495e3 0x8cc26181d895e7))))) (q (q (q (q (w 0x2a2c00b81f909c2 0x9b44c441d98012 0x1652545c32b065a 0x65c4744595949e) (w 0x73418582b6949f 0x63c274430b8526 0x29762858a5c89d3 0x25465458a6f12a1)) (q (w 0x158a537c0a91265 0x1062125c5370496 0x16ea1bec41f06fa 0xf9422745bb8342) (w 0x297257ac41f083a 0x44c0864a5d83a2 0x8541688087075e 0x12400c800b0422))) (q (q (w 0x1eec1f287c8821b 0x8462af852a8227 0xa8209ec1bf0279 0x12d44e3452b834a) (w 0x2be612e81e095ef 0xcfe16e833f0fed 0xe5257dc7af0729 0x1bfc1ca47a98f52)) (q (w 0x287650e870a8dff 0x1c2a031c05d00c5 0x8c2f14afd947e 0x16ee13885ba8bc7) (w 0x2a32120c5090481 0x10c420d4a8d849a 0x1160ed80448837 0x2ab255fc335157d)))) (q (q (q (w 0x845514aad8b1e 0x2a4e1da8a929547 0x15124dbc3b1136d 0x2b344a345458026) (w 0x29562bb8a54928f 0x241a41dca251075 0xec41084907944a 0x15161aa85448423)) (q (w 0x155a512c33914a9 0x844834a5580be 0x2b3601f80f0920f 0x47a57fc10908bd) (w 0x16e43fb4b018212 0x275c4e982e50a96 0xeba581c7ef04ba 0xe5423f854107a2))) (q (q (w 0x2274168804b0212 0xe52582c2930f5a 0x1eb4168810906ae 0x2c0c3eb8293160a) (w 0x1cbc0d589d08f5b 0x1eb63d687e11496 0x12c623d84350961 0x18aa581c42d0955)) (q (w 0x12d44ee4b058bae 0x2c2608482d0960f 0x2b1a585c2030431 0x8ec10c4b0d8682) (w 0x2c461ac8664961f 0x6e230cc6190549 0x17f40e541b9811e 0x22b407f824d0b7e)))))) (q (q (q (q (q (w 0x2c4e01589bf03c6 0xa6a58ac09310cd 0xa6a274c09709d2 0x12c1354b17958a) (w 0x120c39e426b823a 0xa4414f4b1988e2 0x24a601489289637 0x1a9253bca770b51)) (q (w 0x9f448a4b1d829a 0x2c7658e8326963f 0x2c86371825d0fa5 0x2c8e395825d0da1) (w 0x1caa1d7c485075d 0x13424bac6e912ea 0x86c10c852d030a 0x2c9649d85d08437))) (q (q (w 0x2c9e0c380950b7d 0xab24d6c42f1359 0x2002594c5790ada 0x15c4155480187b6) (w 0x65439442ab8566 0x27415242b38fb6 0x2cb61e185609657 0xef61de85b10f5d)) (q (w 0x8462b182110ac1 0xac23d7c57f083d 0xac2597c2890166 0x6540f14b318112) (w 0x2cd611181e29667 0x259a59bc19f0549 0x6fc15549678342 0x2ce60a785ce8557)))) (q (q (q (w 0x172a59dc1ad1261 0x60a59ec02f0baa 0x5345444b3f8972 0x17fe2ff81ca9683) (w 0xca25a1c195162d 0x17440174b4582c6 0x79c49d83c30792 0xac25a3c0750ad2)) (q (w 0x13c08f4b499546 0x1c2fc81989697 0x2d3604885cc8bf3 0x18aa5a7c1a514e9) (w 0x1b42b34b518b9a 0x237614988dc96a7 0x1b225aac34111b1 0x2d663f98b57906a))) (q (q (w 0x236414d833d1541 0x2a862b78571012e 0xd945adc4231049 0x2d7e14982ba96bb) (w 0xef444e81a11031 0x11c424186ba96c3 0x11cc5234b63890e 0x1ef45b2c6cb090a)) (q (w 0x12841cc84a296cf 0x1b2424387f28733 0x14fc3814b698f76 0x211c3da4b6b8f86) (w 0x2c6439f4b6d8e02 0x28743f74b6f8e9a 0x2dce52587b896e3 0x1fcc3eb842b0f95))))) (q (q (q (q (w 0xb74423870c96eb 0x11f423687a896ef 0x2dcc3cc4b798b56 0x292c3e14b738fba) (w 0x270a5bdc7930f62 0x2bfa5bec1950ae2 0x2df43f04b7f87d2 0x2e0e2b887669703)) (q (w 0xa6a3fcc4230ff1 0x100e2b88403011e 0x2e16287850d0db5 0x2e1e28785070dc9) (w 0x1b7c36d8b550dc9 0x15bc30b4b898ade 0x2e3626188209717 0x1ea2200ca330801))) (q (q (w 0x24ca519c4710906 0x142c5c64b8f867a 0x23ae04b88ea971b 0x29dc5c8c3bd0729) (w 0x2e562d5895d1727 0x1ffc14982d70ffe 0x11d43594b9785ae 0x2e6653b85ab0ca6)) (q (w 0x22045cdc46d0d75 0xe525cec5ab14ee 0x13921cac3bd12ba 0x1e721abc1af06ae) (w 0x1eb637687bd0f5a 0x1ffa5cfc54106ad 0x21cc3c049f993f2 0x1d342c887ca9743)))) (q (q (q (w 0x1abc2c886be9747 0x1d145be873e974b 0x116c0874ba78da6 0x1fda5d4c1170242) (w 0x11d437f4927924e 0x11b457d4bab8d56 0xef44024bad88fa 0x1961de8064900b)) (q (w 0x21ba44ec3bd1139 0xef440b486f877a 0x5761de815c902f 0x21d2460c3bd1181) (w 0xef443c4875877a 0x22361de888c90f3 0x24724a5c3bd1295 0xef4488491d877a))) (q (q (w 0x27b61de89ec9223 0x21ea458c3bd1161 0xef44c4487b877a 0x25461de89509313) (w 0x2b0a545c3bd1515 0xef445d4ac3877a 0x9ae1de826a9177 0x2152576c3bd15d9)) (q (w 0xf943fc43bd877a 0x114c249447b88f6 0x16343f44855894a 0x2ec62c68740975f) (w 0x2ece381858d0e11 0x1f125d7cbaf0f95 0x2ec25dac7470b22 0x16343ed4bb18b1e))))))))) (q (q (q (q (q (q (q (q (w 0x163437047db8f86 0x16443e146e78dce 0x16443c94bb78e8a 0x16343624bb98e72) (w 0x20d43f04bbb8d7e 0x13425dec1950cbe 0x16343bd4bbf9052 0x2ec45da4bc18eea)) (q (w 0x1ef442487009763 0x1cfc2c787b6976b 0x1fa42c7874c9787 0x1edc2c687b0978b) (w 0x26c64d885ae978f 0x103e015840f01c9 0x1fc25e4c58d0f99 0x1faa5e5c35b1352))) (q (q (w 0x29fc2ca8bcd9792 0x4b407245958b3e 0x1efc21287cc8b3f 0x1f8c5a08a4b081e) (w 0x534377879f0fe2 0xadc27b85b2881f 0xb5c3ff8293061e 0x2dce5b986e89683)) (q (w 0x20c42868b41081d 0x2f3e2cc85970a1e 0x10945d188351749 0x1e5a5e8cbcf0b32) (w 0x1b6c3c8873914d6 0x16c42a589d294d7 0x1b725eac25d17a7 0x2f545c44bd788ea)))) (q (q (q (w 0x20c4286840f14d6 0x2f3c2cc85970a1e 0x14345e88b7317a2 0x103e2cb850f1062) (w 0x1fdc535c8490e21 0x212437d4b7385ba 0x21243674bcf8f3a 0xb745e78bd50dda)) (q (w 0xb74424870a979f 0x144c5b98bcf0fde 0x25c3b34b738b2e 0x10ec5e386e70fb6) (w 0x2dcc2cc8571085e 0x20d45d746e7881e 0x2dcc373851c8ecf 0x1efa373c40f0b2e))) (q (q (w 0x1f8c3cf859516aa 0x1b9c28c85150ade 0x1d9c5dd45958b2e 0x1b9e2078599084a) (w 0x2f0c3b3c30f172d 0x118430b82d70ffe 0x1b9c207856f0b56 0x25045e246e78b2a)) (q (w 0x103c16b87ff0dce 0x11d432b440f8b2a 0x1b9e53b85ab0b2b 0x20d43eb47db8d7a) (w 0x1f625b9ca650c96 0x120435e4b97975a 0x11d45c84bad8f66 0x118430b8bac9787))))) (q (q (q (q (w 0x103c5b9856f0b56 0x2ebc5a08ba2978f 0x2f1c3fb8b750816 0x103c2cc85970b26) (w 0x1fac2158bc8881f 0x20d43ce4b758fb2 0xcac4c9808102ea 0x10945dc83051402)) (q (w 0x103c3b7859901ae 0x270c3c84a018f3e 0x2e143cb81951402 0x165c28688310ae2) (w 0x2e160ca84d09403 0x1b0c5e3c6dd0ada 0x16ac41a852d08e2 0x2e8a5e7c5a914ee))) (q (q (w 0x2f3c3fb87811046 0x143c4188599084a 0x1efa5e8c597081e 0x2f5637787e31496) (w 0x185c2b68b850f69 0x14b44188bd10ade 0x2e162d584610b52 0x15bc5c38b550dbd)) (q (w 0x28042cb8b850a1e 0x1ef2500cbd1092a 0x2f445008b891702 0x165c28688310a1e) (w 0x1de44118bb69403 0xa4c18783949703 0x109441a8bba970b 0x2e2c3df4b878b32)))) (q (q (q (w 0x16ac2308a711777 0x103c5008b99170e 0x1e044118bc4970f 0x28042078b870fee) (w 0x1e7c5328bd49403 0x143c5e74b878fb2 0x2f1a5e2c5971062 0x14b45e2844b08da)) (q (w 0x16642d48a770b56 0x143c2868b871702 0x165c20788311402 0x29943eb4b8181ae) (w 0x2df43bc4a659402 0x292c3de4b7d8ee6 0x208c5d34bc58fc2 0x2e245bd859116fa))) (q (q (w 0x2e1c2078b8114ca 0x165c28788310a1a 0x292c3d94a659402 0x20f437187cf0f2a) (w 0x20c42868a65122e 0x299650085970a1e 0x2f045bdc8231761 0x28045328b75081e)) (q (w 0x208c3a14b7d8b32 0x245c3bb87d10b1e 0x28045328b7516fa 0x1cfa207c599081e) (w 0x12aa500c7b10b22 0x29540324a65900a 0x1f3445788de94ab 0x22be20787f50b12)))))) (q (q (q (q (q (w 0x22bc3df809701c1 0x237c1b2841d015e 0x103c3fa85890f9a 0x22be3c187d9029a) (w 0x3940578bcb0839 0x1f34457879f0056 0x53420787f50b12 0x2a82457c7830fb2)) (q (w 0x1f8c2848b758986 0x108c3df80971706 0x1fd42c487cd11be 0xd6c57a4b7d881e) (w 0x2bc499833d06ee 0x39404786cd0fee 0x1e7c227802b15a2 0x1f640a688af16fa))) (q (q (w 0x16243e6878301ae 0xcfa227c40f0fea 0xcfe04b8b83172e 0x10841f284790801) (w 0x103c3fa85890f9a 0x1fda210c44f0fee 0x125421087bf067e 0xcfe3c186ef089e)) (q (w 0x100c2a183e70f51 0xb745b485af0e1a 0x1ea2210c3ed081e 0x150c149830f1612) (w 0xb5c2d7870d0ffe 0x103c3648b6905ba 0x1f242c8844f8e96 0x11e61f6840f0efe)))) (q (q (q (w 0x130c1a782dd16d5 0x27a2457c4c70a12 0x1f0c0ca86bf090e 0x16243e28775115e) (w 0x11e62b684790b0e 0x22be1f28a330ff1 0x1dfc457889f0841 0x11e4211840f052a)) (q (w 0x2d7423c4421867e 0x121c36248af867e 0x2bd61f287f913d3 0x2bd415989e90805) (w 0x108c2108587115e 0xcfc14a847907ca 0x21a45ad86e08567 0x103c15986eb0b12))) (q (q (w 0x100e5b48b768567 0x1fb412e83c31361 0x1dfc3ea879b16d2 0x2b42210c3ed081e) (w 0x1f1c12e89bf0532 0x250c37d44798f26 0x1e4e2d788470a5a 0x118424388f50d6d)) (q (w 0x53412e82dd0f26 0x1b1c1ac89328fab 0x1f543cc8ad1011e 0x1aca3f6c0d7081e) (w 0x103c3f6835914de 0xb5c3af47ed81ae 0x1f041f285850526 0x130c3f687770e86))))) (q (q (q (q (w 0x1fb6210858b0b12 0x134c35b808f171d 0x15b43cb81951706 0x29823cbc0d7081e) (w 0x2e3c26948698532 0x21a43ee89750d8e 0x15b43cb8ad1011e 0x1e5e06b840f052a)) (q (w 0x1ce418782d70ea9 0x2c4c243889890d3 0x162c5c180910d66 0x1df40ca867b0eda) (w 0x10843cb87790ede 0x26fa210c2b30fda 0x1ddc3ca81951642 0xacc3f684210f9e))) (q (q (w 0x103c201877e8843 0x1f443ea87e48807 0xfb420185870ef6 0x113a201c4210566) (w 0x103c3bf87e70b1e 0x1e5c3e8444f87da 0x100c22785870ef6 0x100e159833f0842)) (q (w 0x1b72210c2d70da9 0x1b3c36a854315fe 0x1aa416e82d70b5e 0x1ba40a688f508c2) (w 0x1b6c2c486e107ca 0x100c36b86eb0dc6 0x1fca159c40f0566 0x1fe2201c2b3081e)))) (q (q (q (w 0x1da42a083e5170a 0xb5c439874d0f96 0x1fa42618509069e 0xd3e2c585890b0e) (w 0x1da4227c2930b09 0xf943cac2d70e9a 0x162c2c484c308f2 0x1e042c387e9069e)) (q (w 0x100c15987d7067e 0x11e61a88408869f 0x2e0c211808f16ce 0x16241f687e10f96) (w 0xae405780e48847 0x1da40158293061e 0x162c16b874d0f3a 0x1f5c19f814d0846))) (q (q (w 0x1e041a784030566 0xace15986ed0566 0xd3e24484750f51 0x1e5e5bb84038d92) (w 0x1f5620787d18fe6 0x1f543f2c89f0535 0x1bac3bf87bb012e 0xacc20782950ae2)) (q (w 0x131c5508b6c8fab 0x1af424485948fdb 0x14243f68aa10b2b 0x12245e147ed8986) (w 0x1c2444fc8470ff3 0x26cc50e48af8d8a 0x2db442385af0df6 0x16524d9c4c7029a))))))) (q (q (q (q (q (q (w 0x1fb44d984610c2e 0x161c2b782dd115e 0x22be0d98a908fdb 0xa4c18782b70f72) (w 0x26ce3da873f0eb6 0xc3c4c880af01c1 0x2e0c3a287611323 0x162c15989b3012e)) (q (w 0x1fb416b833f0faa 0x1fb60a687d50566 0x1ef43b480971321 0xacc19f82d70e9a) (w 0x1fb40a687d50b16 0x25c4c884208fdb 0x5343f686df0da6 0x1f542c582b3067e))) (q (q (w 0x118442386f68fdb 0x15c414d86170322 0x1de24c8c0970ade 0x1e0404b89911706) (w 0xacc3f687730dae 0xc3c24483948fdb 0x1d7c1cac8470526 0xb7416b86c10e0a)) (q (w 0x27a62c587431323 0x1b8c4f48b830f9d 0x1ddc3eb87b3012e 0xcfc15987d50fda) (w 0x1ece2078b788567 0x1f5620787f30566 0x1ef43e5847b0d95 0x1ec441a86be8fdb)))) (q (q (q (w 0x233415a80d093d3 0x10a42da836512c6 0x11ec36249e993d2 0x1fb44f487b70f8a) (w 0x108e21187bc88f7 0x1f0c4038bbd132d 0x29923f6c56d0f62 0x34418a86bd175a)) (q (w 0x10a424a8365104a 0xefc25848078b6a 0x159c0a087b70d8a 0xb942a58a13100e) (w 0x108c3f685b50b62 0xacc19f80d708f6 0x1f5412e85890b0e 0xf942618794877f))) (q (q (w 0x161c3de87e90f96 0x192a211c58b0b12 0xb745da847b906a 0x278c3ce44238846) (w 0x20d44d944b18fc2 0x21a44df82d70cbe 0xefc21184b10b6a 0x1f5412e858b067e)) (q (w 0x1fbc52b87b8877f 0x14ea1dfc3bf0566 0xf2c2338569071e 0x188431c86410caa) (w 0x1bca211c3470c1a 0x2d7c3a68745108e 0x50405781b3008a 0xac47088d303ca))))) (q (q (q (q (w 0x236450d84610846 0x2e0c16e8a2f0c2e 0x162c06b856f04ba 0x279a211c09707da) (w 0x162c3a485b5061e 0x1f541df8423067e 0x1aca1dfc2b3092a 0xa4c44144239102)) (q (w 0xefc211878088cf 0xc3c21042b38566 0x1b4c36b85b5077f 0x1f54159833f0b16) (w 0x1fcc2078b568567 0x103c3dd833f881e 0x2b3c23a86c88843 0x1fcc258c5ab0b52))) (q (q (w 0x15c43f2860d881e 0x108404b840f052a 0x190624388468843 0x16ac53b847115f5) (w 0x5142f146558fee 0x1efa3dbc9c111c2 0x2d9c20346558caa 0xf941ac80a90fab)) (q (w 0x1f962c488350f96 0x192a29ec53d0b4d 0x1d1a3f2c4210fca 0x2efc36147ed9046) (w 0x201e41a856d177a 0x23c269833d0fa9 0x1f2c1f2856d1706 0x201c3f081950b12)))) (q (q (q (w 0x26a23eac4210fca 0x2912305c60b0f6e 0x10843ea82b30b16 0x11845dd46558caa) (w 0x1fdc32a83ed0b56 0x1f563fc85aa8f6f 0x1142a08811148d 0x118419e84e50e1e)) (q (w 0x185c46c81850322 0x23340e989890536 0x14243ea874d0f96 0xacc06b856f0ae2) (w 0x25c1f6858b0b12 0x25da272c4210caa 0x16ac38484610322 0x1f962c387e91092))) (q (q (w 0x1f543ce860b0fdd 0x16242c387e509ca 0x13962108655012e 0x182e2d584611715) (w 0x139632a84e50fae 0x25c2c58b8315d1 0x1edc15984210caa 0x182c365442189ca)) (q (w 0x1fda210c4210caa 0x208c4ad44e59256 0x195623e853c8c17 0x11b41f4810b08bd) (w 0xc1418482ff0e7a 0x220432a860b0b6a 0x13942c58ad30b16 0x208c3a544e58c1a)))))) (q (q (q (q (q (w 0x34232ac40f0b22 0x163c21487e706ca 0xc14525874b0f36 0x1f2452b85b50f76) (w 0x35c3f987df0caa 0x12ba32ac4e5081e 0x19439c83d30852 0x1d1439f8a4b102e)) (q (w 0x16d41828309060e 0x2b4c2c5860b14ae 0x13943db86550b16 0xaca210c4210566) (w 0x108437586ef018e 0x142c45a40c7881e 0x1fd446f84c3018e 0x2a843df42b3881e))) (q (q (w 0x237c28584c30566 0xace20787f5018e 0x16ac23088f50fe1 0x1f3446f8b5d0f3e) (w 0x1fd43c1814d0b12 0x10863fb87d9081e 0x1e7c138851103e5 0x2d5444e8185004a)) (q (w 0x1b343b5829b124a 0x15c416e871105ae 0x237c47981d10ade 0x25c063840f0fea) (w 0x139623a85aa8853 0x1f8c21084290f7d 0x1e0c3ec814d0566 0x10864a886cc8567)))) (q (q (q (w 0x1fd447980c70566 0x3e415f42b3881e 0x10a6187829305a2 0x1d2c0e882d70ffe) (w 0x31c06b87c90b22 0x182e207877f0566 0x16bc2a18aff0f51 0x1b245b4870d0ffe)) (q (w 0x19563f982dd05ae 0x1dfc1f6860b07ca 0x44c32a460b881e 0x103c1f687e70b1a) (w 0x44e207877f0c16 0x74416b84290eb9 0x35c214c95b0f8a 0x16242c382b3018e))) (q (q (w 0x1314227460b8226 0x1fa43a3876315ea 0xb5c1f2858b0b0e 0xfb45b18b668cab) (w 0x19565ae86548dd7 0x1ede28584c31169 0xc3c14989eb01c1 0xafa403c7650fcb)) (q (w 0xdd2408c30f0526 0xd6c30f8469073a 0x114c249841f0c8a 0xf0c47a8a89142e) (w 0x38405788110eaa 0xe760a681d1100e 0x16bc2a18aff0e79 0x1ccc3578b6f0de6))))) (q (q (q (q (w 0x11a61f283ed0e9a 0x16bc1d58aff1721 0x1b0c3b084871266 0x1adc23088f48c3f) (w 0x134c19e8933089a 0x1da230fc56d0c3e 0x28fa30fc61f1282 0x1d9424385af15fe)) (q (w 0x187c3f786c70e16 0x1edc1ce808f0532 0xfb4063840f01ae 0xb5c23483e50b12) (w 0x19540a6858b05ba 0xe7615981130c16 0x121c22788470989 0x1fa436287090ec6))) (q (q (w 0x150c0848b90898b 0xc3c14985af05a2 0x192c382875f090e 0x11a4262839d0fae) (w 0x161c15982dd05ae 0x182c1f281130b16 0x16242c38428873b 0x131624386b28853)) (q (w 0x45416381fb0431 0x4ec08582e50ea2 0x117c2dc862d01fa 0x113437b85430ca6) (w 0xcf42a581850416 0x133c2b084d1048a 0x13142d7852d0ad2 0x15c45ae876f0786)))) (q (q (q (w 0x1de406b856d0ad6 0x16243ba83e50f6e 0x161c3bd858b0e6a 0xacc3c0840f0eee) (w 0x1df41ce80c70226 0x7440f8410b873a 0x45631588aa8227 0x42e15988230215)) (q (w 0xe763a68b190b55 0x42e19f858b0216 0xcfe3e4858d0fcd 0xcfc2c385890f89) (w 0x4242a187a8867f 0x2274168827116c2 0x1c343ff830f0526 0x31c16e82d70d92))) (q (q (w 0x84c2d7444d8fe6 0x8cc032810505a6 0xf457181f903ea 0x26d201ec1a10a22) (w 0x2d543cd41f5815e 0x1eec1a7803d03f3 0x1c3416b87ff0d92 0x1444571421385ba)) (q (w 0x84c0fc8233911a 0xb7416b870d0ffe 0x18343ef80c70ade 0x42c3dd877f0fe6) (w 0x1c320fcc40f0566 0x1ffc16d86c91306 0x16d418482ff077a 0x31c15981f91576)))))))) (q (q (q (q (q (q (q (w 0x150c40c41f9881e 0x1d2c22682b28427 0x103c0fc87e70b1e 0xb4c411877e85a7) (w 0x7e43f3858f0e96 0x84a0fcc2b3081e 0x22740d0865704e2 0x1d6c14982d10212)) (q (w 0xb7416b86bd0e02 0x10a43ba42138ee6 0x61414d42d38b12 0x25c063857103e6) (w 0x1dc400b8ba88853 0x20404282050706 0xd4023842904e2 0x160415f80cf00ca))) (q (q (w 0xd9428185010aaa 0x31c0e882b30a22 0x2162858b74808f 0x2a1c3aa444d818e) (w 0x384057881111b2 0x15bc0a682d7089a 0x25c06381d10566 0x2d540428778889b)) (q (w 0x31c2b7844d0ede 0x1dc443e86b2810b 0xd42148271040a 0x140c2aa804700ca) (w 0x160415f80cf0566 0x74428883650a02 0x42c1098085018e 0x35c06381f905a6)))) (q (q (q (w 0x122439e40478566 0x2d5439c40cf88ea 0x33c423803d0e8a 0xb5c35786f30e66) (w 0x11c39a873f05ba 0x162c08580c70ade 0xb5c3ad403d83f2 0x9c421440478ee6)) (q (w 0x10453b85a90a8e 0x31c0e88511119a 0xb4c04282b31296 0x11c06380d703f2) (w 0x42c159803d061e 0x142c5aa8744810b 0x2234119873915c6 0xb7416b86f30e66))) (q (q (w 0xf404287350e7e 0x42c15980c70ade 0x1da201ec1f90b16 0x25c0a682d70fca) (w 0x162c3a682b30f02 0x74408587bd03f2 0x162c063803d0e9a 0x24145c8403d83f2)) (q (w 0x227408481a104e2 0xc3c042c29305a2 0x1b143848763040b 0x1d1c3f482dd05ae) (w 0xacc063803d0ef6 0xf60fc858b0b0e 0x1f5c38282050ebd 0x1ddc16e82d70d82))))) (q (q (q (q (w 0xacc063803d0e86 0xb1a01ec1f90b16 0x11840fd826b01fa 0x262402586170436) (w 0x223c42486af0e8a 0xbfc43c83bd0e66 0x2aec2da82e50612 0x15bc2b6856b0ae2)) (q (w 0xacc01e88230e7e 0x42c0fc858b018e 0x162c15988230e9a 0xf43f681f9007a) (w 0xacc0fc85870b16 0x19ac1e88afa807b 0x9c4025811d0212 0x1c443b5889d02d2))) (q (q (w 0xb7416b86cd172e 0x1ac207ec4950f06 0x476359810b85ae 0x3f42da830f1102) (w 0x27e207ec03d018e 0x3f607e87f71282 0x162c0fcc8810d5d 0x7ee07e803d0f66)) (q (w 0x7ec3a6858b0fe5 0x13fa07ec40f01fa 0x1fca0fdc5050776 0x81601e840f16f2) (w 0x3f4063842111e5 0x208c0fc40c7840a 0x8142c588230e9a 0xf607e803d018e)))) (q (q (q (w 0x2272063c93d1139 0x3f6388876b02c2 0xda20fcc7d50d0d 0x15b44e3420586fa) (w 0x143c28c83688427 0x10cc066841d0b3a 0x8ce00a81ee8437 0x200a135c50b1041)) (q (w 0xf435242b38ade 0xdf6064806485a7 0xeee04d803301f5 0x1e62207c03d03f1) (w 0x10a63dc87dd0426 0x11362cb8b41124d 0x11362268b990f01 0xb4a207c8e3081d))) (q (q (w 0x163434f445f91c6 0x21245d945038d36 0x165c223851d05ba 0x2ebc01e85030b32) (w 0x103e20785039782 0x1134207845f0a05 0x11364a58874881f 0x117e16b87670ffd)) (q (w 0x2eba281c9ef0acd 0x117e53f8bc108be 0x147601e81f90d49 0x249c207845f0436) (w 0x1c3406387fe8437 0xd3c04d82dd05ae 0x1fcc01e86a30d92 0x117e2aa81fa881f)))))) (q (q (q (q (q (w 0x74422680650b02 0x86c207877e8ad7 0x25e4109869c8437 0x1a6434b803d1062) (w 0x1a6c2cc8425085e 0x1a3c2c785910d3e 0x1644370440f807a 0x1f545d245718da6)) (q (w 0x2f5c354459d9746 0x18360ca82128c17 0x103e20788e30b39 0x103a2cec46f148d) (w 0x1c330440f8436 0xa6426946178aa6 0x187e2b7856d07f6 0x1a6a207ca7f081d))) (q (q (w 0x19232ac68f0b22 0x163c34f465782c2 0x2ec4471875b8d1e 0x103e10d803d081e) (w 0x133a0d1c1a310d5 0x105c1b2879b0682 0x14b42a187a907d2 0x26c50a47678ada)) (q (w 0x1d9e3b385a88f53 0x1c343dd87970fbe 0x1dfc16e8b590fe6 0x16443e4858f0fce) (w 0x1e5e207821b0e96 0x10061f28a330801 0x1ece20787d10efd 0x1f7c30fc3410c3d)))) (q (q (q (w 0x10c43dd879b0f66 0x16443e48797084e 0x86c20786a30e96 0xd04524421b807a) (w 0x1f8c3cf87bf0dde 0x165c53f850d0ada 0xf435388151062 0x103c4118654881f)) (q (w 0x84c34b4655807a 0x165c287850d12f2 0x1a7432a883d0d32 0x280232ac831007a) (w 0x2edc5dc85710c1a 0x165c53f850d1046 0x195420788151062 0x2f32207c65511c6))) (q (q (w 0x208c2b8c6a711c6 0x195601e840f0eb6 0x10cc01e8b7b0ae1 0x86c2cc840f0caa) (w 0x5b40ad8064881f 0x9404780f08ae3 0x19562b7837b07f6 0x7da34cc1af09c5)) (q (w 0x1fd23adc1d11586 0x86c4118797881e 0x12c620784b08f67 0xd3e364834f0b55) (w 0x1d2c2c884010f91 0x1e5a3dbc40f0f66 0x1d9c38647c58b6a 0x16443e487df05b6))))) (q (q (q (q (w 0x1eec25887b30e96 0xbfc3ff840f0f6e 0x1c3610d87970f8a 0x1f243dd84270801) (w 0x1d9e1de83328803 0x2ea23dbc56f07f5 0x1edc04786c91472 0x1f1418482ff10f2)) (q (w 0x1c34420879b0682 0x1ecc3a585910802 0x2aec2b884b10fbe 0x103c351821b0f2e) (w 0x100620787f3007a 0x2192258c1d11585 0x26e42b2470d8192 0x1f9c2c789f48e97))) (q (q (w 0x86e10d840f0802 0x10061e188290ad1 0x3d2207c0cd1055 0x16243e688f3019a) (w 0x3d610d803d0d4e 0xd04159884d099d 0xb743fb8a6b0fc6 0x109c21887bf0f3e)) (q (w 0xf4353856d01ea 0x86c3c185890f9a 0x1fdc29f86988567 0x195416d833d0e22) (w 0x1f3447980cd0786 0x1f6401e86a70b12 0x10b426187f10436 0x109c3df84310f3e)))) (q (q (q (w 0xacc43b876b01ea 0x16243e688f3019a 0x195610d803d0d4e 0x1efc32a860d0fc5) (w 0x3d4218879f084e 0xf435385890f9a 0x8cc56640f58436 0x12c431a897f007e)) (q (w 0xacc07a86ef03a2 0x16243e688f3019a 0x3d610d803d0d4e 0x1b3416e82d701f9) (w 0x3d401e86a711e6 0x215a07ec21b0f06 0x3d407e857103a6 0x1a9c2c487cd019a))) (q (q (w 0x3d610d88f3007a 0x1a8207ec2d70d21 0xc3c14982b7115e 0x1a4c07a82d70d22) (w 0xf410d858b0d1e 0x1afc32087028467 0x86c2c482dd0f96 0xace10d85890f62)) (q (w 0x11a444582930215 0xb7416b87950b0a 0x147410d858b07ca 0x16545b646418986) (w 0x190432ac2dd0f7a 0x1dca159c4c70566 0xacc3ba8735081e 0x147410d858b0b12))))))) (q (q (q (q (q (q (w 0x19062448b908567 0x1afc38183950eb9 0x1dd416e82d70f96 0x3d42c4895b072b) (w 0x29dc37f46998436 0x1bfe20d83e91092 0x3cc3aa814111e9 0x79c0d980251022)) (q (w 0xfe4047829903c2 0x15bc12e879308c2 0x16a23cac2d705ba 0x1bfc3ca879796e2) (w 0x33426380f51322 0x58407946ff85ba 0x1e5644e809b0066 0x1ece4fc86cb1742))) (q (q (w 0xacc34c80cd0dfe 0x842ff46ff8a3a 0x1bcc06788468bff 0x1ede16e874d0d5e) (w 0x1bfe10d858b0dfe 0x14b429f8a350ad1 0x1074012896e8f8b 0x23d4047814101e6)) (q (w 0x1f142d7846107f2 0x3343be856f0786 0x1dbc3c0858b0e6a 0x14742c587351302) (w 0x1a6437f87770436 0x42432040f38566 0xc3c14982d1018e 0xb743ae87cb0e06)))) (q (q (q (w 0x2e0c04786bf05ae 0x3d42c4895b0f86 0xace079851d0436 0x1c045c1808f018d) (w 0x222c3da8595008e 0x2a3c0d988108b2b 0x9742ca86c30216 0x3d428e82dd019a)) (q (w 0x19042ca86c68c83 0x1cfa2cac51d05ba 0xb7416b859508d2 0xacc079821b0b16) (w 0x27c5b380c688d3 0x1d3436589f91742 0x86c2c584690f7a 0x1e543b044698a3a))) (q (q (w 0x2be43cc45958e0e 0x84c3aa88110366 0x3d44c08595032a 0x165616b82dd019a) (w 0x20440d98af90d8d 0x16540ed810b0cbe 0x16ba2cac0cd01ea 0x1abc268852d019e)) (q (w 0x15b42ca8745032a 0x3cc28e821b0b16 0x1eca234c4690566 0xacc28e8595819a) (w 0x162c234874d08d2 0x103c39a42b38436 0x86c2c487750b16 0x162c4c08734881f))))) (q (q (q (q (w 0xacc28e85890eea 0x18343b744698436 0x1474207877308d2 0x3ce07982b30ef2) (w 0x16244ad89410eb9 0xb5c187880c8567 0x574255440f8b6a 0x155420786af019e)) (q (w 0x3d410d858b0b62 0x11a628e80f3081f 0x574581847d1721 0x1f2a0aec41907d2) (w 0x1d32320c21b0b12 0xc542dc45958b2a 0x1654320465f8aaa 0x147410d858b08d2))) (q (q (w 0xc3c21189f888d3 0x106420e858310c2 0x11a43ba8735019a 0x162c2c4851d01e6) (w 0x24f2079c21b01ea 0x22745c884238912 0xb445c18109011e 0x1d743e1830f0526)) (q (w 0xb5c1ca86bf0e06 0x1a6c3ba895b05ba 0x3d401e821b0b12 0xe5610d85890f96) (w 0xace10d82d70565 0x150c1ab82330d39 0x4243168b9109ee 0xc3c14982d1056e)))) (q (q (q (w 0x1a94343868b0d22 0x162c07a803d0d1e 0x8ce16b82dd0436 0x6cc40887590239) (w 0xb7412e879303c2 0x11844a9435785ae 0x1e5c12e879306ae 0x1edc32a80cd1322)) (q (w 0x162c07a856f098e 0x10c421382dd0436 0xd5e1ca80f30466 0x11c3aa82130ec1) (w 0x9740f081b31022 0x10c421382d701ea 0x8cc1ca80cd01e6 0x10c41ab84270852))) (q (q (w 0x11e1ca80f30466 0x11c0ca84670ec1 0xd5c16b80f5019a 0x1ce2023c3950466) (w 0x11c3a2873f0c1a 0x86c1ab84270b16 0xe5407982330862 0xea4086801a808f)) (q (w 0x26c5c8893d074a 0x4140848033009e 0xa4c3b882d1113a 0x2e84365874d061e) (w 0x162c119804713f2 0x194a023c0f50436 0x16bc35984750912 0x1df41e187c50427)))))) (q (q (q (q (w 0x1a4c218876f0eee 0x11c1ca80f3007a 0x8cc30687788467 0x10c43b784270ee6) (w 0xe54079803d0d26 0x11e0238781008e 0x16d407ec30f01f9 0x10b4349868f0467)) (q (w 0xf40798395008e 0x11e10d80f50b16 0x208c2d580cf0d5d 0x3d4023821b0b16) (w 0x3d44118046819f 0x3ce00b84e0808f 0x86c2c580470e99 0x2143484047819e))) (q (q (w 0xb7416b86870d16 0xd8c582802c810b 0x1a22067c37506f6 0x3f401e8047010a) (w 0xf44a7803d01ea 0x65c268408581ea 0x16ec3e187030a6e 0x3242c0856b04d6)) (q (w 0x3d42b68635056e 0x162402386e103a2 0xb5c3ae40fd8436 0x1dd43e380fd061e) (w 0x21407a821b0b12 0xd5e218898081fb 0x227404d84230db9 0x1b5414982d10212)))) (q (q (q (w 0xb7416b86a90d9e 0x33402386350dae 0x3d21cac08501fa 0x11c36b8047077e) (w 0x74413543bf872a 0x109c006426b8b02 0x16ec4be400d819a 0xc5c16e82d70dea)) (q (w 0x74407a8315061e 0x1df41e180ce8847 0x1de41a0894b00ce 0x108c3b987770ede) (w 0x160c20d826b001a 0xe541df81d10576 0x161c01e80fd019a 0x11c07a821b0b12))) (w 0x3607a8823010a 0xe1c1d188b30e79 0xd9402185111242 0x858862)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1823994135250616326),(6,9335092955968539910197),(22,1188972293469110281),(23,1188989885655154697),(24,1188989886728896521),(30,7986389017),(34,8117522257818525302825),(35,127001579397161),(45,14942214005766452543494),(49,102816283893919),(50,11678236816),(58,247724370804678691),(66,69823399088020121948725302),(81,761199607496974345),(90,837768498012233768),(98,10256777031044749778962),(99,66497819985342022083092628),(104,9408812373322172383384),(111,123314971882583162079371284),(121,1044961022799282325),(122,139653479850037),(123,119687825596956837415600194),(124,117658147291287),(127,59380406231075),(133,102265050898485),(134,296760788041313190440128925168626721603729),(137,1044962119425327273),(138,15053002578593355210760),(142,105565599793205),(145,100063477383175),(146,53332488216599),(148,4501271293853754974231),(158,3800421132487614603289),(168,193137990638882247014325813254),(169,531458844850053142),(174,76472860098354193288601750),(195,6174711875),(205,247607956756593339175989821446),(209,9335097462319832473769),(220,12147007509),(227,10846928735012546469922),(228,10847144907794660253730),(229,10847144912193109418018),(234,71939609568164878675763374),(236,8560320674582800662677),(248,127555161366694),(250,118761684787223),(252,16979787800),(253,8781690634858845773990),(255,2393517471826589296980651329921040),(258,8597218684474540744854),(264,1360499283019291960764519364558627365516984326),(265,139104060178496),(267,990887036516016276),(269,8054038581),(275,61026049794084),(277,36876332954686169194815514),(281,9408663719890926346264),(288,8523427204579471048872),(293,508967237810774061),(305,1582186420220897410657437207363590),(307,122105640140007374858846224),(326,4501537032622934810643),(340,19042611016973841802141704),(341,463904850170945558),(345,1148535560710135861),(353,123157450236000),(361,138548666622005),(369,508936997617082376),(376,531457195314110505),(378,193137991266184144307630505990),(379,436879402505281544),(381,106115691405456),(382,102816619421846),(389,102816619552937),(397,1144019321196298385),(415,136354878636151),(418,1459212463857270853),(419,1459221259950293061),(420,1459221260487196741),(421,97314363261036),(423,16980574328),(425,1044961022799585444),(427,1040449724912951449),(431,179226167279687),(432,179227241021511),(433,179227241136199),(435,14362935495),(436,15436677319),(437,15436792007),(446,824254399589310608),(456,15053020595190753755202),(460,53332622811168),(462,14295679030),(471,71334482607099957166186636),(476,114912656949392),(477,972865490979594385),(478,106114751733918),(485,12396644407632368042000),(486,12396716465226405969936),(490,123159329734856),(491,131403519107230),(496,531478088451285062),(505,454910297178931221),(511,139102785282197),(512,1139472834641862704),(513,139104865722488),(519,626467483646492858743232405557),(528,139650930237609),(529,69822513563232640415834165),(550,9408663734191557648528),(551,124258908332215),(559,77077544414125838975705254),(563,140200283398294),(572,990910679573143700),(573,2072789),(585,1576312102422495262),(600,8523265057399088947353),(607,463904850439495721),(608,125906229543085),(610,1139532216055365696),(621,70126220964796988389924912),(623,8707903660212067082409),(626,16980336797),(628,18777556473198315224145453590945931270),(641,1148480032755671088),(650,16711983273),(657,250093812170447533426222448646),(659,4501537039771236974642),(661,99517749076116),(668,4353895523839958892582),(670,139103590645965),(674,1135024217307611309),(676,138554371711148),(681,1648378493627318318),(683,16040902830),(684,17047609518),(693,631419243397657400232226529424),(696,106114550341785),(714,76170296597540963801808949),(718,1135030815988220061),(719,283744370790965256),(722,1801507478027583546),(733,95119098560657),(734,14352044320389790793794),(735,1769950939722170374),(736,531457195313979417),(737,1787965338231652358),(738,193138595101796557928137883654),(739,1805979736741134342),(740,14794766178158820032578),(741,14610172612439680614406),(742,1842008533760098310),(743,15089787958356128956422),(746,3252489),(747,3350793),(748,14351918195407746891782),(749,14462598659850004201478),(750,3187055),(751,14794640053176776130566),(752,3219733),(753,3763523139640452431888),(754,11695587048793571459078),(755,3252501),(758,3252503),(760,3350807),(761,3219739),(762,292183169190877664491053064261),(764,163423802844818829280737902598),(765,3350821),(767,252563344060155608334577418256),(769,3350823),(770,3219755),(771,11252865191024542220294),(772,59380809375812),(773,1139532215451189288),(778,6510207008),(779,274854729019007262603939561478),(780,100067706175542),(781,423386199433338905),(783,535983886699143221),(784,3252549),(787,3252551),(788,3285319),(790,140203705983159),(791,14499618272979467206722),(792,14610298737421724516418),(793,53198971810228306418278551),(794,1040435979809530006),(799,3219821),(801,4501537034272000925731),(805,1745052),(807,3285357),(809,119860459208768),(811,783714856452989081),(813,531458844581601302),(815,140203236188335),(818,990909029164671124),(819,4501537034272000852003),(820,4501537037571811065906),(821,7674638261117061832844),(861,14631403676),(878,119860459012136),(883,139102449279060),(885,1810645),(902,1148518522240098457),(911,119860459110452),(926,119860459126838),(933,68010194641353393449041968),(940,1139532214243139642),(941,70126220802705890684903560),(947,106114214789278),(952,140200283398314),(976,1787965339506991110),(979,14631403632),(980,7231902889800170152072),(982,343039854455146665911010439002228372545561),(983,124808999780502),(1002,2072733),(1005,16980279380),(1020,16980353181),(1021,436896996973273119),(1022,508963389318815791),(1023,1523770),(1024,4353823461296977666073),(1026,123706736386205),(1028,262470492037476332791580999686),(1029,864796144299327633),(1031,64987511328574877718732850),(1032,1148520721598955670),(1033,120410953269398),(1034,16711852185),(1037,495452587550883862),(1038,855786745484271773),(1039,23576710020819458187198473),(1041,17114341559),(1043,4353927053985890885673),(1044,2072685),(1046,1071983720276500646),(1047,104465887043734),(1048,16711999717),(1049,2089023),(1050,16980287645),(1051,963870937517965464),(1052,2150158270771006118235229424582662),(1053,2292179711394543328832672076382214),(1054,16711868629),(1055,136904701681880),(1057,136904567431369),(1058,136904768561305),(1059,139103590645933),(1060,16980418733),(1061,7121258459103539544200),(1062,16979435613),(1063,454911396825079828),(1064,17114341563),(1065,1148524020402372762),(1066,105784588312519601408966686),(1068,869295345141883030),(1069,531458844581601318),(1070,30240126828564),(1071,8560158544446727987336),(1072,77077544292515455434113174),(1073,8560329682331811217544),(1075,50583239294995),(1078,1062977070912282820),(1079,842270997658943632),(1080,102816283836479),(1081,138550008356917),(1082,7010587004609315938448),(1084,140200686117008),(1085,140200685969568),(1086,102266124640309),(1087,100617260548159),(1088,16980385949),(1090,2072669),(1091,193138595433891996649931333648),(1092,106115624198313),(1093,9335025397028340605081),(1094,140200551866512),(1096,138550947881005),(1097,16711753897),(1098,102816619552941),(1099,1040449725517078678),(1100,16980344941),(1101,842273747578904733),(1102,842273747243344016),(1103,139103590260893),(1104,544987237797502998),(1105,35738288791561),(1106,869299193298362528),(1107,508966138030718993),(1108,508966138030858257),(1110,59380540940324),(1112,8523265057399155925136),(1113,120411020517574),(1115,58830650449961),(1116,1139531116543770772),(1117,97318457319579),(1118,12550840484),(1119,869299193029795985),(1120,2072787),(1121,106115422937242),(1122,463901000940683272),(1123,463901001410486308),(1124,64874877435911),(1125,463904850171019305),(1126,1040457422434017446),(1127,968374537145335961),(1128,508960089106333704),(1130,119859250946199),(1131,8707786537483153735837),(1132,382851052867067929),(1133,8707903660214080315556),(1134,968378386040152217),(1135,139653412757623),(1136,328785314934104084),(1137,16711868569),(1138,454914145604149268),(1139,454910296172298260),(1140,508963389520060452),(1141,3579051192005664382998),(1142,486444290798067748),(1143,3579096243393221804052),(1144,486445391383535689),(1145,139650191532151),(1146,508960090381426720),(1147,508960089106317320),(1148,1031423832416952468),(1149,125906229543081),(1150,46733807747091),(1151,50583374045204),(1152,81919321194564),(1153,1040435979809603753),(1155,2292179709278148300181285718179856),(1156,16711753881),(1157,8707786535833684967581),(1158,136904701575369),(1159,531485236082286662),(1160,106114751766686),(1161,4353895526038982172710),(1162,391847256133091353),(1163,16711950551),(1164,414377898519330836),(1165,454893802491289620),(1166,97318390276254),(1167,136904768757961),(1168,574474001664461016664517189785),(1169,454910297112125460),(1170,382835107532316680),(1171,254),(1172,436889300727308305),(1174,531454996156563478),(1175,454892702644117512),(1176,102816485245076),(1178,106115624181929),(1179,247711724743057416),(1180,17114292383),(1181,1751936541212688390),(1182,8117346601489669456017),(1183,454910296507842580),(1184,17114292407),(1185,508966138030923824),(1186,531472590490353686),(1187,17114341520),(1188,7969961814378463568008),(1189,140200551833744),(1190,972895729294295190),(1194,50583374045252),(1195,414379000178581529),(1196,106114684551231),(1197,117659958976631),(1198,995415926924337330),(1199,463904850171043881),(1200,508967237542289425),(1201,1040450275608436886),(1202,9187527986383426224180),(1203,1062946280693899421),(1204,17114316911),(1205,1148522366168072240),(1206,9408695223649988845616),(1208,3726656680788855390229),(1209,140203706032315),(1210,1026919682362179621),(1211,414377898519330841),(1213,7969898756287098986644),(1215,106115691372688),(1216,8523368657784315240601),(1217,6862981524623493243037),(1218,46734680629268),(1219,102265050898477),(1220,106114550341789),(1221,1148524020133920928),(1222,531485236082286630),(1223,16040427691),(1225,17114259615),(1226,102266125385793),(1228,508966136890007597),(1229,508963389520060457),(1230,247722721268752392),(1231,508966136889843753),(1232,3800484178484351311913),(1233,193138595433869481400573550608),(1234,12752158772),(1235,109406776270916),(1236,4169401049959085973529),(1237,4169419070954866581540),(1238,75264155635161002522738824),(1239,1499317),(1240,1139531659587747888),(1243,2292174757820739162940200003551238),(1245,15369412756),(1246,123314344747336099095494722),(1247,328789163828871193),(1249,382835108740366361),(1250,252563344724350988826827685894),(1252,16040902833),(1253,4169419077551936348201),(1254,17614238568164229386743450646725435398),(1255,1144041314314805449),(1256,12282405028),(1257,508967237542551600),(1258,436884902143983641),(1259,4169401045560502591513),(1260,1008892082800304153),(1261,2089071),(1262,486444291670253609),(1263,9335119980317432512564),(1264,2693463351933144473625),(1266,486444291267928132),(1267,102262098108469),(1270,106115154419872),(1272,53332421550100),(1273,62129588445220),(1275,531476438915391558),(1276,138551351525429),(1277,138550613155884),(1278,12148121748),(1279,486444291267928137),(1281,136904768757975),(1282,973055026759360682935169073188),(1283,26391030816776),(1284,8560329705973257519272),(1285,463901001410486280),(1286,97309530832932),(1287,5704802324),(1288,1193500085842411589),(1289,508942496181854240),(1292,292768063391211537),(1295,1819515279467397166),(1296,508960090515742797),(1297,1769950941131726854),(1298,31132976175407585913225222),(1299,12282405012),(1300,2147688455),(1301,531481385576480803),(1302,382823562593116179),(1304,4169428086949006385193),(1306,864785694038827049),(1307,819754096349077556),(1309,1013430876867469472),(1310,1139541012483276900),(1312,202684525636100104),(1313,100066363900055),(1315,16913219788),(1317,3726625148993387438105),(1318,4353697344013394501654),(1319,508963389520125997),(1320,11544125607),(1321,25994561772653001140486150),(1322,131407075983518),(1324,125906229469332),(1325,990910679572963476),(1326,1040457421293019305),(1327,119860459159610),(1328,4169292959168036372505),(1329,18777434771310937015454894845019217936),(1331,2089190),(1332,3210062261837581459476),(1333,139654957146156),(1334,106114214789265),(1336,17114644673),(1337,1049464070926041191),(1338,12148048025),(1339,2072781),(1340,16980410540),(1341,136904701550793),(1342,508967237810782253),(1343,16711999657),(1344,99517749108905),(1345,238717171549937672),(1346,4169459609950059102241),(1348,508960090515644448),(1349,106115624149149),(1350,508963388110790697),(1351,454892702644117542),(1353,2150175607069896720337866078683142),(1354,689133216292995105),(1355,454910296977907782),(1356,9187519006128649715880),(1357,118780098020886115820675078),(1358,973046562987099060803037364230),(1359,4353895519991534002198),(1361,193138595433869481400909053968),(1362,3209981194294838632456),(1363,436866207963070472),(1364,12148088980),(1365,77078208348276113032978601),(1366,495452588020785193),(1367,53332622319625),(1368,62129654865929),(1369,9740389837054996185097),(1370,486444289657053225),(1371,119989614136321549866778630),(1372,140203706032303),(1373,140203236270255),(1374,1747442840008982597),(1375,25390246441303525124358150),(1376,855784545655709849),(1378,59380406312996),(1379,486444290798026772),(1380,454892702174224403),(1381,140200686051504),(1383,9335169524312118607992),(1386,106115422937264),(1387,12953510044),(1388,7896071249241727221809),(1389,14315177848892199338000),(1390,12148088989),(1391,136904298799273),(1392,138550546104379),(1394,720662262378037393),(1395,140203370799303),(1397,140203169136814),(1398,140200685994141),(1399,125356473491556),(1400,4353895527688249614374),(1401,436899746289295377),(1403,463926292661215268),(1404,508942494772543524),(1405,17047437516),(1406,1139541012483276844),(1408,8117553783565471350924),(1411,486445391383207977),(1412,986392784549593245),(1413,6899875013320668119180),(1414,486444290798067732),(1415,7047448965910344532108),(1416,1031445275242553492),(1418,50583239335955),(1419,486444288650280980),(1421,12550840468),(1422,9297843613623650861104),(1423,391847256133115929),(1425,810740296265924657),(1426,1193490187418746886),(1427,118780356360881986638880774),(1428,54429986775078),(1429,99516809453721),(1430,508967238280945737),(1431,531454995149824019),(1432,4353679326865300561939),(1433,454892702174330888),(1434,220702223016165384),(1435,99517413531796),(1436,1012664271464551554390421651462),(1437,1031427131153162388),(1438,193140408490507962174721302534),(1439,3726467505962992566307),(1441,486444288650321940),(1442,869299193499590809),(1443,1260139121817718277026843321060523873841332230),(1444,19607695129201303716173190912400310288),(1445,990887036314665108),(1446,123615100264523036400721926),(1447,12148088985),(1448,1472713364315717638),(1449,508967234253758473),(1451,139104865656952),(1457,16980353237),(1458,16913244373),(1459,16913244244),(1461,9335119972063175688236),(1465,16711852128),(1471,990912328974688413),(1478,127008962322598),(1480,1786060),(1481,2072794),(1482,139100973129906),(1483,139654957080672),(1484,16980115520),(1485,1139534415615590556),(1486,2072801),(1487,127558718431405),(1488,138551351410741),(1492,6862909458232288379020),(1493,1139532215451222060),(1503,139094999711780),(1505,139103053643933),(1506,76170739305822506296090649),(1508,139652338999399),(1513,1148480033896603696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33e213888b0d5d 0x33e067861f0e7d 0x142c0d182dd0de5 0x33c4ad40fd8986) (w 0x86c01e858b0d1e 0x33c07e8744819f 0xf434780850e72 0x162c4ad80470da6)) (q (w 0x1d9a067c00d0436 0x15c407ec5b50612 0x1b4c06787351576 0x3d401e868f008e) (w 0x3610d858b001a 0x33e10d85890f96 0x9ae00680470dd9 0x1e0215dc00d05a5))) (q (q (w 0xaec06686350846 0xaee13580cf001a 0xc1415e80cd0d49 0xf413581d10576) (w 0x33e067800d01ea 0x162c067800d0e99 0xc142ca400d8436 0x160c32f886102ba)) (q (w 0x334216841d0832 0x162401e86890dc2 0x11c07a821b0b16 0xacc3ba40cf801a) (w 0x57607a821b0b12 0x18d445f80c90ad5 0xf434d815d060a 0x33c07a821b0b12)))) (q (q (q (w 0xf411980f482bb 0x3d4411803d0d26 0x334216894c81eb 0x33c0e8815d01ea) (w 0x103c3a640cf801a 0xf4347800d085a 0x162c067873512b6 0x29b41dc40f58436)) (q (w 0x5c425584af074a 0x1b4c216808501ea 0x34067895b0d1e 0x86c2c5803d008e) (w 0x1d8c16b877a801b 0x1d1c46f80cd08ce 0xcfc01e869f0b16 0x86c2c3800d0b26))) (q (q (w 0x162c3a388df1046 0x3610d800d0b0e 0x239201ec9f90e5d 0x2732023c34112e2) (w 0x11c49f84b70972 0x144090408589a6 0xb6437840cf8912 0x1cba07ac87d0e2a)) (q (w 0x654042415d90e6 0xecc4e240858682 0x8ce0508a268437 0xb3c11cc23903ad) (w 0x4ec08b426b857e 0x55408b413b9752 0xb3c11c82b68567 0x55432b42398526))))) (q (q (q (q (w 0xfc0b080f08577 0x3c40aa806485a7 0xcfe01c809b05a6 0x71e2df85fd038d) (w 0x6841cac1cd03dd 0xece01c833f04d2 0xb5c35643bf81ea 0xd1e1a383f6881f)) (q (w 0x128a135c29304d5 0xe7c55f441980e6 0xace08282b28837 0x104a20ec45d07d5) (w 0x6a44314423825a 0x6bc3d444278a16 0x11761ee84928853 0x1062234c1b10545))) (q (q (w 0xa442c2441980de 0x25541d084d489ef 0x14b455a43a18686 0x2d441b0451d8b52) (w 0x15b60a38b388ad7 0xa442b7c0a1053d 0x183604d8b4a8b2b 0xab230fca130fdd)) (q (w 0x6ac1514641845a 0x195e00c83848cab 0x206a32fc1bf1319 0x7d60df84f103ea) (w 0x2a62345c09d1635 0x1434422469986ce 0x1bfe05089fc8d3f 0x3123a3c09510cd)))) (q (q (q (w 0x14e23b1c3db07be 0x69430c453986ba 0x1dde1348b0a8ecf 0x23f23bdc1a103e5) (w 0x1cc2524793812a 0x1832039c14f064e 0x2662306c10908ea 0x2caa3cac5370786)) (q (w 0x23c1524797833e 0x1ece28584e08f53 0x12243dbc5430b59 0x1dac3068afb0f87) (w 0x1e0c16e82d70e22 0xb6438847c58d9a 0x1a2c152876b0356 0x2844dd47d1813a))) (q (q (w 0x1cc43e886cc8fb3 0x1f163fb87830f8a 0xcd43c288d90d29 0x28c19343398672) (w 0x2c459240a381ce 0xf0425247858062 0x181c13247d188ca 0x181e230891884cb)) (q (w 0x1f961ee83df0201 0x18f23f3c5bd0ba1 0x150c329463d8bae 0x1fb623a8b7e8ca7) (w 0x7fa401c28f1501 0x98419348079446 0x205e1118264901b 0x166229ec4890a79)))))) (q (q (q (q (q (w 0x29c365442f885e 0x6a410c2a51033 0x61445e43ab8756 0x6940d586ce904b) (w 0x21060d286a89057 0x211619b833b09d5 0x1f8242bc25714f9 0x12c4374861909e)) (q (w 0x80c13c48638236 0x219e5848a4690cb 0x1fa2434c02b03c9 0x10ac41f486b827a) (w 0x150c39e483f8d32 0x21de23e87b690e7 0x21de43b8b9b0b55 0x18f41e5487d932a))) (q (q (w 0x8242a34883805e 0x12e404985f89117 0xd0447684cf158e 0x18bc2fe81c8911f) (w 0x133c30484b91652 0x133c04985229157 0x2552457c341158e 0x52440648b588c2)) (q (w 0x22d619e88b4901b 0x158c2b3839b0795 0x19c412e81e491a7 0x16ba00ec01d0042) (w 0x130c0d148d993be 0x237e0538b1a8347 0x216a01ec31d0079 0x3432d485b801a)))) (q (q (q (w 0x23f623a88468cb7 0x226a482c58d15e1 0x8c10d489b8526 0x1ece26187b28437) (w 0x2482495c00d1259 0xeb430549218862 0x7660d481d88c17 0x2a9a291c33b0a45)) (q (w 0x163429c492d8172 0x43602e810c8a73 0x197a2c6c5111241 0x163c0fa465f8b1e) (w 0x4361c9810c83eb 0x1c8c39489810e35 0x68e28581a29243 0x1ab2499c1790bf1))) (q (q (w 0x68c361493f823a 0x27441582a4929b 0xcec2698788929f 0x74415f4335866a) (w 0x180e3018662857f 0x1e26011802109dd 0x2c92234c0a108d1 0x13aa4a8c02d031e)) (q (w 0x4f436249538976 0x24524adc6bf0d5e 0xffc58d496f850a 0x25c612b86e887ff) (w 0x18411f80d3105d 0x128a030c28f106e 0x221a11fc39915b6 0xab415781c50386))))) (q (q (q (q (w 0x25e614c8ac6905f 0x25f639483650e45 0x1ac44c0c8411179 0x263404e8aa8931b) (w 0x26460538686931b 0x47a4cbc8910e1d 0x148c269486390c6 0x26d610b86f09367)) (q (w 0x1952100c201167d 0x16244fb4655814e 0x34621580d09373 0x24740d083ab11ad) (w 0x19aa1d5c04b006a 0x13448e8967074e 0x19fc0a68a28809b 0x1e8c0a6861492cf))) (q (q (w 0x124c544881e9377 0x177c32489f101ce 0x1b2c23f87d69383 0x271e0c981e0938b) (w 0x1c7a4e6c7c31721 0xf2425249df8912 0xf44138866a93c7 0x1454430879c93d3)) (q (w 0x4441d5486195be 0x26b4575404d809a 0xeae41989268223 0x29524d6c0a7144d) (w 0xc4c18885b109ea 0x13d62da8a0301a2 0x26fa030c06103ad 0xfec04782a3030a)))) (q (q (q (w 0x1fa441f87e10682 0x1bb412e879d027a 0x1c3a0ebc74d07b6 0x1f843f48a310caa) (w 0x75c48f88430a1a 0x35c14884f50f96 0x1d3456e87ef0dda 0x232c57387e883af)) (q (w 0x1d3406b8a0301a2 0x21843e540d18dda 0x29fc53343fb922e 0x20fe09b83188fd3) (w 0x1e542308899111d 0xee2421c14d11ea 0xee6256880b074e 0xc542a588050e95))) (q (q (w 0x12b624085b50b62 0xee23a5c4750e3d 0x1cca1dcc5b51476 0xc62430c27d04fe) (w 0xee409b85b10486 0x81420f43198b6a 0xee62738556840b 0x107e0a683ab064d)) (q (w 0x155e01a81a10035 0x1b2a0ebc1d70d95 0x275c376488f95ba 0xeac0eb87d7111e) (w 0x67c41041d78fde 0x3444eb87d6911f 0x3463f786ed0756 0x223c06889150f95))))))) (q (q (q (q (q (q (w 0x75c4cb87ff050a 0x26bc3f983ab0e9a 0x23d644685b483af 0xfee397809707f5) (w 0x221c42e817910b5 0x1e343d5824f04c2 0x2c7404b83ab0cb6 0xfec3eb872f01ae)) (q (w 0x13452343fb8756 0x227444d8b0905a2 0x1d32026c293061e 0x1b2c3f7804d07f6) (w 0x13d2026c15d007a 0x2a6443543fb9282 0x1eb227ac79d0e9a 0x1f2c1b384f5061e))) (q (q (w 0x2f144eb87d707f6 0xeac1f680d70f3a 0x9f406843fb8fde 0xd3408840d18e9a) (w 0x2c245238037079e 0xa4c1878895113a 0x2c7c3a640d181a2 0x13e41c141118e5e)) (q (w 0x113c1e7834d09e6 0x291c01b881104d6 0x2c2416880f9083a 0x444149830f113a) (w 0x1bb41fd80d10f96 0x1fcc39786cb009a 0x35c0eb803d02ba 0xd3c01bc3ab07da)))) (q (q (q (w 0x1f5401b404d8fd2 0x1b1c12e841e81a3 0x1b04068804d0d52 0xde0688037173a) (w 0x46a026c9650b2d 0x1cba03bc11f00ee 0x288c31c40d191be 0x44648383cb055a)) (q (w 0x223442d81b30b75 0x2e841d5874d0b6a 0x27a20ebc0d1063a 0x2c244028b910096) (w 0xa4c1878895113a 0x34418e8ba103ae 0x6cc0c280a283af 0x1d34051c85b10ba))) (q (q (w 0x2baa1a6c0970756 0xa4c1878895057e 0x53447580af069a 0xc745d081d70fae) (w 0x28640ff41d781a2 0xafe13e800d0756 0x1bb43c687ab0e9a 0x3464a080d103ae)) (q (w 0x75e0278b0f1305 0x162c58689850221 0x29c09d41118ad2 0x75c2da434d809e) (w 0x67c1d58327048a 0xd3e0688997007a 0xd3c0a0834d0b69 0xd36068803d132e))))) (q (q (q (q (w 0x5fc08085a1058d 0x19142e185f30c5e 0x119423184930c8e 0xeac19380730832) (w 0x24544e04101829a 0xa1415682230b82 0x11fc2ce417f8b16 0x1fbc5098141008a)) (q (w 0xfb406b834d0dda 0x26ca022c0d10756 0xd36232846307ea 0x534447861f0dd9) (w 0x265c1d580450fae 0x11636580d1007a 0xf342d78b0d1479 0x1284251839908c2))) (q (q (w 0x176432486370926 0x9243f689f10bbe 0x1c2c3e387d3041a 0x38445180b70176) (w 0xeac4b389bb01ce 0x170a068c0451102 0xabc1448249850e 0x18442c585df016e)) (q (w 0x1bf417086f30c1e 0x93c13086730df2 0xeac19383ab04ae 0xd3e14a82c1006e) (w 0x2c6c04780d1064d 0x19541d5834f0e92 0xb7438540d18522 0xb74389434f8e56)))) (q (q (q (w 0x3441a743838de6 0x2dc4518816869f 0x196c492885b057e 0x1cac3a4878b0f4a) (w 0xeac193834f0412 0x28a15fc0d11452 0xe0c36786f1012e 0x92415740a38756)) (q (w 0x18442ef80b7145a 0x28a438c82e10c1e 0x9264dd858b0756 0x2dc05981790b89) (w 0x196c42d885d0672 0x35c4dd8249012e 0x92651483ab07da 0xdc16080451102))) (q (q (w 0x1d1445780308673 0x17442d4852d0a7e 0x1cec39b8a290bb2 0x1cf21a7c9f10fa2) (w 0xd3c05c87410fda 0x38444087c30e86 0x174442780308173 0xd3e51485d91382)) (q (w 0x1c4c04b80b91249 0x95c12780a30672 0xc9c15f8a13101a 0x28e06880450756) (w 0x2e644082c31635 0x442068c8810089 0x14f43e787d309d2 0x9f43e087ed1722)))))) (q (q (q (q (q (w 0x1e8c33f8097163e 0x3443a187250f0e 0x5240a683250172 0xdc1d580a30286) (w 0x2e7402240a3808a 0x34605186c68173 0x1b0215fc257064d 0x2702161c0a30172)) (q (w 0x26ec07080b70176 0x93c1d58a1312ce 0x23c16186af04c2 0x28c05c80d11636) (w 0x1ab205cc3ab064e 0xce635582c385ba 0x2e4051804510ee 0xb0c12486ae8707))) (q (q (w 0xeac193824f101a 0xdc05c838301a2 0x276205cc0a30582 0x11405180b9173a) (w 0x1aa440186aa8147 0x28e4a080a28173 0x3462d684890f4d 0x88c08089a304c9)) (q (w 0x245415782ad0166 0x1e2c16c82850b82 0x28a44dd83270eca 0xeac3a487d30b16) (w 0x11444080a3006e 0xfcc2d186428203 0xddc37d4265940a 0x69c3d988cd067a)))) (q (q (q (w 0xd8c38482650e0e 0x2a6c313882f02f2 0x5fc2ed85cb01b6 0x203456c81b30446) (w 0x245415782ad064e 0x1bd42c582850b82 0x19cc37c86fd0d9e 0x284c18e86f30e0a)) (q (w 0x1954161c3ab057e 0xabc05b85e486ef 0xb8639982e10b16 0x75e371819f03ad) (w 0x20ac30c87a902fd 0xddc30a827b05c2 0x91412785b503ae 0xb0c193880d1452))) (q (q (w 0xeac0808a13057e 0x220414a80a3006e 0x4443e74101808a 0x1e1c2d788470a5a) (w 0xabc06c8bc30cfe 0x162c14287050f86 0x1d7c3a187d305b2 0x50c0a4814d064a)) (q (w 0xdc1d588810202 0x1caa080c0a3008a 0x28c3b2411193ce 0x50c16b872a8287) (w 0x1c920a4c1010287 0x24520ebc75f05ae 0x1c54399875d10c2 0x1c4c4b78722857f))))) (q (q (q (q (w 0xafe1d582bf05ae 0xb0e24083190b59 0x3d410482490e65 0xeac193824f101a) (w 0x68c13287268493 0x20bc443872902f2 0x170415782ad0bb6 0x1c940bf858b050a)) (q (w 0xb5c38e87190e26 0x93c15f82c30492 0x2d4193880d1452 0xeac18e81491426) (w 0x40407a8045006e 0xb0c0eb41498146 0x4040a4814d057e 0x4060518045063a))) (q (q (w 0x200c36a4149935a 0x5240a142498dea 0xd3c0c787848287 0x14b43b088af162e) (w 0x284c3ac85af108e 0x3843ab87530cf2 0x25c4f88925101a 0xeac193824f0fa2)) (q (w 0xafe07a87150ebe 0xb0e47e89df108d 0x37c145817b0251 0x175c05885bf140a) (w 0x39c018881f0ba6 0x168441c40b181c2 0x16843f340e78422 0x4ac07282c70062)))) (q (q (q (w 0x5ec2ae80e7024a 0x17e425084a50516 0x148c26784d107ea 0x1c7c22880b10126) (w 0x1c7433a82090a5a 0x16ba058c7d10e32 0x1f0c42180b10e96 0x203438c86751426)) (q (w 0xeac16b8327049e 0xb5c39282c30e4e 0x1140a18881057e 0x2c6051814901ea) (w 0x4442d6852d0959 0x5340eb83250902 0x11408081490162 0x9944a640b18146))) (q (q (w 0x221c0e181790d8a 0x170415782ad0bb6 0x93c0bf858b050a 0x1aa4193880d0d5e) (w 0x1b1c3608a130172 0x1ac435a866f0d72 0x27644ca82090756 0x2c4022803710fa)) (q (w 0x28c058893f0146 0x16b201bc927063a 0x2b740ae40458c0e 0x2b7436f40a38dda) (w 0x1c82058c5ab090e 0x28c05882dd106a 0x20d438040b1806e 0x28e01b80a30162)))))))) (q (q (q (q (q (q (q (w 0x28c36540b18d92 0xce41ff859881cf 0x28c01b86bd132a 0x260a051c0e70162) (w 0x1ef2058c05f04e2 0x223c39740e7806e 0x151400d41018146 0x11cc5804111809e)) (q (w 0x48403180648253 0xd5424285570cca 0x2e440d0804f0eee 0x28c054804f0252) (w 0xc744fc86cb01ce 0x1f6a031c6ed0202 0x11c45c840a3806e 0x11ec05141018b56))) (q (q (w 0x167a031c0630147 0x1624489412b824e 0x5262b887c48287 0x34a0bdc12f0cb5) (w 0x9444b840d3826a 0x43e099810e82ff 0x12fa07cc0f90231 0x73c22f411985ce)) (q (w 0x1bdc0c986d683af 0xd3402342118ef2 0x9961a088e7012a 0x86a145c255138d) (w 0xafe20984110186 0x228420880c10ad5 0x17742a942c387b6 0x151a163c3450c3a)))) (q (q (q (w 0x13142d542e18726 0xd3e2ad88c68633 0xdde3df80370d4d 0x1861478061106d) (w 0x27821c1c83114cd 0x254a1c9c6f7146a 0x139c53343cd8a9a 0xfee310863a879f)) (q (w 0xffe14285c11691 0xd840138a9d0c49 0x6fc0dd81310436 0x186c1588915036e) (w 0x86e05d83db082a 0x15dc268841b09a5 0x16fc3128361082a 0x24415881b7037e))) (q (q (w 0x2ec2c581951236 0x10560c881e08823 0x1bda20dc25f03c9 0x3a4521441f8ca6) (w 0xab409680c4889f 0x5b417d445f8562 0x1712238c3330656 0x130c46d44739252)) (q (w 0x8c6118820688ff 0x11ca10bc0a9042d 0x2ca4158822f0182 0x13c42488579097a) (w 0x6fc1ae85390286 0x250439a41438b12 0x299c3f544738f06 0xcb418183bc890b))))) (q (q (q (q (w 0x2b415244ad8666 0x6dc0fe8182897f 0xa4447d41fd8972 0xa742c080f2898b) (w 0x2c04340f3854a 0x13d62eb866289e7 0x27ca27cc4311291 0x3b442c4539956e)) (q (w 0x14e441c40ed8ae2 0x21642b845398b96 0x13e602180cd09f2 0xbea2a2c6030aa5) (w 0xbee238832d04ea 0x38201ac0350ef5 0x23120a2c0b7028a 0x1ac0f145578056))) (q (q (w 0xa44429455b83c2 0x162641884848ad7 0xda228fc4e70a3d 0x139c28d436989ce) (w 0xdae273836a8a37 0x1212261c4c30909 0x140424244fd89fa 0x13fe27f84848a03)) (q (w 0x1212282c5050909 0x143424245098a12 0x144628884848a1b 0x1212287c50f0909) (w 0x141c242450b8a16 0x7460e884848a0f 0x12122aac5550909 0x13ec242436586ca)))) (q (q (q (w 0x73e0e7848489f7 0x12120e9c1d30909 0x137c242459d919a 0x167e4e7848489bf) (w 0x121226dc4db0909 0x75424245c19162 0x1716504848483ab 0x12122eeca7f0909)) (q (w 0x90424245e594f6 0x17e643684848483 0x1212301c4e714e1 0x225c24246079576) (w 0x18565c684848c23 0x121230cc9630909 0x1d6c24241fb83f6 0x16362c684848c37))) (q (q (w 0x121230fc6350909 0x20b424241138226 0xd5e1ab84848c5f 0x1212258c4b10909) (w 0x139c13546358d32 0x109e213848484d7 0x121211cc4e70471 0x68c24246378f66)) (q (w 0x18e652e84848347 0x121231dc9030909 0x139c4ad4643921a 0x81627382048cab) (w 0x1212030c4e700c1 0x1a7c242447f88fe 0x75e0eb84848ce7 0x1592242c4e71391)))))) (q (q (q (q (q (w 0x139e2d4852d13b6 0x28aa1d7c355075d 0x64c476467986be 0x1a6604b885c8cff) (w 0x2ccc112806b1679 0xac44af812d118e 0x1ae0df827d001a 0x131c4ba87a50d02)) (q (w 0x25d457b86e9052a 0x25d434c8295098e 0x1fc2340c295098e 0x1e4c29146999046) (w 0x16ac23083fc8d3f 0x1aae301858887fb 0x158a1bec37d067d 0x1052105c20f0416))) (q (q (w 0x25fc198441584aa 0x5b418088748663 0x22ea180c5830ae2 0xbe4461832d04da) (w 0xbb419346c595aa 0x12cc2c246cf849e 0x1bc62d587d68dc7 0x1f5a379c20914f1)) (q (w 0x1b0636086f10ff2 0xa7a031c1db00c5 0x1bd614786f1815a 0x1be628880430c35) (w 0xd4a37dc16d10f1 0x41403245178a2e 0xd141fd83ca8dfb 0x21bc08d43cb872e)))) (q (q (q (w 0x13c09d407780ee 0x18cc42c413b8136 0xcc21fdc571039a 0x220435c4633807e) (w 0xac1bc46b98f56 0x110622086c086f3 0x1e942b0884d093d 0x1eac1da83b70762)) (q (w 0xec435c86c08763 0xed621a86c08763 0x1b020b5c16b0d81 0x10ac36043b7886e) (w 0x10d622286c08857 0x1b0221bc4390d81 0x5a436044398902 0x5960b286c082d3))) (q (q (w 0x1b02222c47d0d81 0xf4c360447788ee 0xf461e886c087a7 0x1b0223ec4a70d81) (w 0x10b436044438886 0x5c60b886c0885b 0x1b02235c46b0d81 0x11bc360446d88da)) (q (w 0x57e0af86c088df 0x1b020acc1590d81 0x5bc360417382e6 0x120625486c082df) (w 0x1b02253c4ab0d81 0x12541ea44a9895e 0x112e24a844a87ab 0x1232245c4950915))))) (q (q (q (q (w 0x12540bb448d892a 0x5d624a817482ef 0x522224c4950891 0x76c4a7414980be) (w 0x12ae0ed898c892b 0x7f20e3c021038d 0xec404241fd831a 0x9961d88264810b)) (q (w 0x20ba15fc591057d 0x164416144af8b1e 0x11142368b908587 0x165a360c5ab0d73) (w 0x10d42cc47018a1a 0x10ae21585988e0b 0x1202383c2430771 0x2e42240c4a70106))) (q (q (w 0x16da384c47708d6 0x1c76195826d0772 0x207a392c171094d 0xec444347298762) (w 0x172e1d885ca8e77 0x268a318c3b10c61 0xec42ec473d8762 0x16e1d8805a8bb3)) (q (w 0x177a2edc3b10bb5 0xec42e745df8762 0xe461d883908b9f 0x16f22e4c3b10b91) (w 0xec450245bd8762 0x1d0e1d888388e83 0x37a0ffc3b103fd 0xec453140df8762)))) (q (q (q (w 0xbd61d882f48e97 0x26f23abc3b11545 0xec4131475b8762 0x13a61d884e884c7) (w 0x15b20a8c3b102a1 0xec4291456d8762 0x1d7e1d888068a47 0x12ba3bdc3b11155)) (q (w 0xec440444af8762 0xd361d8834c8f0b 0x3da1ffc3b107fd 0xec42ff40f78762) (w 0x50e1d881428bff 0x1aa29cc3b10a71 0xec434f406b8762 0x1a7e2a584fc8763))) (q (q (w 0x1dca3c3c5c30b95 0x1d9c38943198632 0x1dce50880308ecf 0x19223d1c25f0ead) (w 0x42403b46298c52 0x111c286838880ef 0x10602081f28713 0x267412382530e75)) (q (w 0x91e0df802b10d2 0x94e0af817300c9 0xee23d2c3b90b61 0xee62da85b1062a) (w 0x2aaa3d4c7db0f79 0x244419547ab9006 0xcaa3d6c3051326 0x57c0b9891110f2))))))) (q (q (q (q (q (q (w 0x130c00984e28f67 0x1f0e04081748f83 0x15a455883730795 0x64c12a81e709aa) (w 0xf0416343738a6e 0x89c45b84d50786 0x14dc1b985690ac6 0xb1e51882550326)) (q (w 0x14121e5c28f0e19 0x5a4032470d8966 0xe1c1d1838482d3 0x5d618d8174870b) (w 0x16aa18dcadd0d99 0x8342b04387972e 0x9c20d43a38ace 0x1f161a187848837))) (q (q (w 0x1a142ed82f50ebd 0xf1c1bc475f8f1e 0x1674315879f06c6 0x281c0d981bf0b9a) (w 0x1a14013825f0836 0x2ec3e680b30f1e 0x79412a8a6a86f3 0x1bbc2cf879f0056)) (q (w 0x19e21e3c7cd0636 0x2dc2e5873b0c4e 0x154c2b2459f8176 0xdec1a4838d073e) (w 0x1974311825f00e2 0x6dc2e185cd0eae 0x39449580910376 0x1a1405d8aa501c6)))) (q (q (q (w 0xd2613e802b0f1e 0x1d5c5a680710229 0x24ac0488127036e 0xac07180e50cb6) (w 0x624126873a822b 0x1cf40f181e50313 0x1e3c342811506f2 0x2cca1bcc79f0056)) (q (w 0x2dc059892f0f46 0x1a141bc81150fc6 0x4563cf802b0f1e 0x1d5c1a4825f125d) (w 0x38c4958091012e 0x1e3c08a80bb154a 0x45613e879f0056 0x21a4495841b0311))) (q (q (w 0x1e3c08a81bf0aae 0x1ebc27041158f3e 0x13b42ae837b067a 0xac0c2818b0fc6) (w 0x93439d8557097a 0x147c1b481bf0f1e 0x4f43e681db0b26 0x1d7a0c4c0af0f3e)) (q (w 0x2cbc1ff82ab024e 0x62407281bf0f1e 0x21a420d824d04ba 0x3963cf802b037e) (w 0x62c3f183c70fed 0x93412f873b03c6 0x1cc43cf802b0f1e 0x2ec47980e5022a))))) (q (q (q (q (w 0xd7454b40e58e9e 0x49e0d584be822b 0x127a0c4c25b1415 0x237c348407180e2) (w 0xd2625582ab8d0e 0x145a038c0710941 0x17d415f435d8352 0xda603883db07ee)) (q (w 0x127a136c26d0ae1 0xdbe4dc895506de 0x104a1bcc0bb1141 0x25521e3c3e30182) (w 0xf8e1a088ed109a 0x29d2209c44312f5 0x10dc25345179082 0x111423687a68acb))) (q (q (w 0x1ee441a86c68beb 0x19e638385b48c47 0x1a843068afd01a1 0x1c2c41a87b9006e) (w 0x1fbc16b87650d8e 0x235c03f886481a3 0x2e442a083af1216 0xd64027801b0252)) (q (w 0x5bc1e984a880ff 0x2234121883e82df 0x129c2d885b51296 0xb7406842438902) (w 0x90e216824281a3 0x18ca067c0cf1721 0x1b320f7c1ef07f6 0x1940eb84b1168a)))) (q (q (q (w 0x160430f80c9019a 0x22fc0ebc5c112fe 0xebc1828558875f 0x75c02f81d103f6) (w 0x5407843af8b02 0x5b41d780cd07a7 0x101c22443af83ae 0xf462bf83a507a2)) (q (w 0xf5423e85a70fed 0x1be40fd83d10a8e 0x186c287842703a2 0x19ac2ac816d01f6) (w 0x6400a80110342 0x75c0b6805f0962 0xebc467863b060a 0x7b4089416d83a2))) (q (q (w 0x12c40f784b102da 0x9b41fd411383a2 0x25fc15e416d895a 0x75e0b681e9007e) (w 0x7a642c857107a6 0x2bdc3dd41ef82da 0x640d484050fbe 0xc040b681850226)) (q (w 0x166425681ef01d2 0xef44c587cc81d3 0x3a407681ef0192 0x7ec54f87be83f7) (w 0x262c5e4843f015e 0x3a40768113077a 0x2412074c1ef0192 0x44c28d81f10366)))))) (q (q (q (q (q (w 0x1f2406483bd06da 0x7bc0b681a90fbe 0x3340f440e981d2 0x3c2074c16d01d2) (w 0x1fd20f4c8590ae2 0x3241de8b45060a 0x3a43cd804303d2 0x7be364809b0d92)) (q (w 0x1464223836b0cad 0x5b4089804309f2 0x3a4565879e83e3 0x3241de81ef03e2) (w 0x3a60b6801503d2 0x7b40eb80ef0b35 0x3a60f780e902da 0x12b2077c3031581))) (q (q (w 0x19aa0f4c1cd0ae2 0xdfc28d41ed8022 0x5b419881a903da 0x7dc07481130b26) (w 0x3b40f480ef077a 0x3ec0b18ad681d3 0x560b6801501d2 0x7ac0eb80eb0c65)) (q (w 0xe5200ac16d002a 0x1e5c38140e984d2 0xb5c16c87230d7e 0x31c1d68b9081d7) (w 0x1afc10f809b1612 0x1c0c48e80490342 0x324149844d061e 0x1dd4075875d08ce)))) (q (q (q (w 0x1c8a076c7cd002a 0x1d7407682dd0b2a 0x3b600a877501d6 0xbf404d82d300c9) (w 0x3be07a83390616 0x44e06682090956 0x524078809b0d99 0xc2c032803f08ce)) (q (w 0x52606688dd061a 0x1c5407a83b30215 0x922085c0cd0292 0x44c085831b08ce) (w 0x2e2085c0cd03b6 0x103a05cc1db092a 0xb0416c80b9077e 0x1bda05cc0cd0216))) (q (q (w 0xb0416d811d0766 0x42e05c80cd002a 0x42c3a884670f05 0x2e406680150e2e) (w 0x2a5425040b9969e 0x2e605c80ec8217 0x17c2dd833f0671 0x103c186871481db)) (q (w 0x684074833f00ca 0x3b601c80ed01de 0x1cc40e881cd0f49 0xe407840ed81da) (w 0x73419f86ac81df 0x2692076c0ed057a 0x3d2089c7311296 0xad42dd8731061e))))) (q (q (q (q (w 0x3b60768113134a 0x1dac16c86ff0e21 0xa3c15c83cb061a 0x2fc45040c98192) (w 0xb6c3ff40bf8922 0x16ac53b8baa8227 0xdb409e8634823b 0x5ba09ec1db0816)) (q (w 0xc3c13541498886 0x6a605682a082db 0xe6c1bd41a5834a 0x176455e41cd873e) (w 0x4d609a806483af 0xac20f4c58b104d 0x7742ed845f0186 0x2cc2061c5eb04be))) (q (q (w 0x12d42a941eb8512 0x15820f6c4cf0c12 0x14b426c84d70d3e 0x3c4057865a83df) (w 0xfe404480c483e3 0x1d8c24e849b06d2 0x22416b809883f7 0x179c2f6876307f2)) (q (w 0xdc03981250b96 0x92601781e480e7 0x802134c14f13c5 0x172c30285bf156e) (w 0x24ac42d812d0bb6 0xbbc157420184fa 0xbb4594426b824a 0x16fa144c7fd038a)))) (q (q (q (w 0x22344b542a18e8e 0xad603382610792 0xafa15ec54b0695 0xa1c16142bf9526) (w 0x15a4116849b055a 0x1b3c176824f0ac6 0x22a42c58343057e 0xbbc193428787b6)) (q (w 0xbb432042d3828e 0xc06294852685fb 0x2232181c29108d1 0x97c100416f82de) (w 0xbea100ca8f03d6 0x105a136c47104da 0x1c92185c3651182 0x123c161430d8886))) (q (q (w 0x47608e870e8663 0xce627480971619 0x1b9a19fc19709a9 0x2c1c368434b906a) (w 0x96612c88a686d3 0x1e120acc15902d1 0x5a61fb83df07ba 0xfda1b5c7670da5)) (q (w 0x53c2ed437f88c6 0x114c2514395828e 0x10821d7caf3078a 0x1bec19943b39046) (w 0xb6c08e826f126a 0xefe0ed85170d5a 0x19bc19c847b0d79 0x174c55943c58d6a))))))))) (q (q (q (q (q (q (q (q (w 0x249407080b30b7e 0x19bc35a84e9078a 0xf164e1818f012e 0x6cc25785110081) (w 0xb9443c82ad00ce 0xce40a086b7065e 0x1af44e18185078a 0xb6c08e826f08f6)) (q (w 0xa142c586b50cde 0x1abc36683bf0d0e 0x57a020c1db15ae 0x9bc1de82e1091a) (w 0x123442582e0877f 0xab40b9807b0366 0xefc19582e510f2 0x210425f43bf81fa))) (q (q (w 0x16ac2d48a77077e 0x162c36680410d5a 0x1b0c56b86af050a 0x1b32020c6cb03b6) (w 0x1b241dfc5dd0c06 0x224c35b40418082 0x15c41838888878b 0x2442f43cb81fa)) (q (w 0x76452c4009966e 0x7640048a7883b3 0x189c2e540099046 0x5be0b785b483b3) (w 0x1cc2188c311059d 0xf4639886790b62 0x190a1e9c1ed0ac5 0x1c7a1e8c71b07a2)))) (q (q (q (w 0x16ac397844508da 0x2c8c5e943d58e5e 0xdc34643fb8e56 0x109421984058e42) (w 0x10ec1fd871a8843 0x18c3908599076e 0xfee2c98717006e 0x1cac1e184e70e5d)) (q (w 0x112630183fa884b 0x209c40d84bd0e75 0x2bb2226c1bf0b1e 0xfec3568425048a) (w 0xfec224804c87f7 0x21ec08e404d87aa 0x1cbc44283f687ab 0x1c8c1a083db07f7))) (q (q (w 0x166422384330e36 0x1a3440a87210e4e 0xf42212c6ab009a 0xfea1e8c71b088e) (w 0xf6c2c487270682 0x108421f87230e42 0x109438b83cf0b32 0x1cc4026868d07a2)) (q (w 0xf460e88614809b 0x10121fdc9ed0239 0x108a202c443076a 0x10e435d44218922) (w 0x11144e24423948e 0xdc3d844238846 0xdc34e44258d36 0x10e61e485da8867))))) (q (q (q (q (w 0x108a21fc8fd0239 0x3b4389442388de 0x11262c3890e888b 0x85a229c8470239) (w 0x1cc1574469890e 0x6c4284835288e3 0x6b60d6811c86a7 0x267a23ec3650e19)) (q (w 0x2cd449744818a6e 0x121e2e9802f0bb6 0x472247c25514f9 0x29dc24644959092) (w 0x180c35344a98b56 0xd4c5968696895b 0x180c2d884c30a96 0x1b042d486a10a5a))) (q (q (w 0x15ac35344af8d4e 0x12410c44b188b6 0x21e413982070356 0x1a9c2da860705c2) (w 0x12c42d484af095a 0x472256cb930b56 0x12b435244af84aa 0x2be44128690895b)) (q (w 0x1a4c35081bf0232 0xb6c24a44ad895a 0x1f5449c87c28963 0x1a9c360832d0656) (w 0x9f446582e50d26 0x197c34e84b10d22 0x1a1a26bc4ad0d1a 0x135c16e811d113e)))) (q (q (q (w 0x12b4346865f0d3a 0x89439d44ad8d4a 0x36606d80d90552 0x1f8a06dc86914a5) (w 0x7a42bc88cb1066 0x93422644d78cbe 0x2dc12681d8889b 0x12f401180db06be)) (q (w 0x21140f484f11036 0x6fc20d858b165e 0x2114226886883b3 0x6fc20d858b03b2) (w 0x99e02d826683b3 0x24ec2fb82990339 0x23820cec06f11c2 0x67406c82670646))) (q (q (w 0x2dc00f8557048e 0x7c06d8a53044a 0x13c455684bd037e 0x2cbc40d884503d2) (w 0x135c26381bf0b16 0x206a05bc4ad03b2 0x12b405b81bf0176 0x56c1eb8ab8816f)) (q (w 0x366196832b0ae2 0xb9c3b082911729 0x197c05b80d90ef2 0x197c3f18aad05ca) (w 0x14ec31f85d281b3 0x159c036839b0492 0x36e4e981e50ac6 0x91419781630d85)))))) (q (q (q (q (q (w 0x1f7420a80db05ca 0x7a425d80b701ae 0x3643938aad037e 0x97406d415b8cbe) (w 0x56c3bc82dd0fba 0x2dc06b80d90e4e 0x7a425d81bf0cbe 0x283206cc65f0fc2)) (q (w 0x56e5958b45030a 0x14b429f84af0ac5 0x1cbc39585a9033b 0x36405b87d901b2) (w 0x36c11280c283b3 0x21243f740db8b16 0x16fc06d4247823a 0x197c42280b701ae))) (q (q (w 0x6fc40d801f0b16 0x12ec25e8579155a 0x175c12440db83d2 0x159c1af83c90c56) (w 0x73429d426793a6 0x19641af83c30ac2 0x97c0ef85cf0c56 0x36c0608267044a)) (q (w 0x13c432f80b701ae 0x206c096801f0b16 0x7a425d8aad037e 0x158429684dc81b7) (w 0xd7c1b683c30a3e 0x89412f85cf0c56 0x7360ed859304ce 0x77e112825f0f0d)))) (q (q (q (w 0x3040ef80db03c1 0x2dc06b8247039a 0x7c2c584f1108a 0x2ab40df881b025a) (w 0x3640f484bd0966 0x36606c811d035e 0x36e06c819103b1 0x7c17a82db03b1)) (q (w 0x156c06c881b025a 0x6fc06d81e1044a 0x215425140d9955a 0x36c314835e81b7) (w 0xa60c4806d0052 0xd7c1b8831f03c9 0x173c324862b01b6 0x6fc19080290bbe))) (q (q (w 0x13c4176812d003e 0x3640df881b0b16 0x2abc2e54029955a 0x8fa036c1e50b86) (w 0x97412d83230bb2 0x50c060840d00da 0x12f406c82ed0052 0x13c4556801f025a)) (q (w 0x162c40d884503d2 0x17d42d54029837e 0x3663f7802900db 0x16a20a1c25f16a5) (w 0x2ab20c4c7cb16d6 0xa40b8824512b2 0x21243bc41cd816e 0x95408e81cd0f02))))) (q (q (q (q (w 0x73632f80d904ba 0xdc4124863d11a5 0x73427881430ace 0x2dc06b81bf0b16) (w 0x30a0e6c0d90052 0x12f401180c10b7e 0x7a4278881b0af2 0x2dc06b858b108a)) (q (w 0x9540c4824d03c6 0x3640df81cd03ca 0x11b432940c38cbe 0x291a06cc5a90b56) (w 0x10b40fa4189874a 0xa605b80290186 0xe4205bc2e70f05 0x30e1ee87630be2))) (q (q (w 0x232c17289690051 0xe1c3fb41cd850a 0xb94014854b0b6e 0x13ba0ecc2851196) (w 0x7920efc3370676 0x1be0a8806900de 0x106c0ef83c30b3d 0xdb42cf4151837e)) (q (w 0x36c06e81e501ca 0x106c2ef864902a2 0xa9c09182f10fe2 0x2ec0ef88cb05e6) (w 0x1a9c2c582850562 0x3760ec81bf039a 0x4740b184690f7d 0x10e2072c7f1082a)))) (q (q (q (w 0x211c23084a50542 0x15f425a84bd0fc6 0x3943e880c3058a 0x1fc420a854d023a) (w 0xa40ad806f0e62 0x48c15882f10232 0x76417982e5054e 0x37406b858b03be)) (q (w 0x1fdc14288cb016e 0x1be0e686cd037e 0x5ea05bc2190239 0x8bc42d40dd8262) (w 0x80c08e40e5845a 0x546419885a8233 0x1caa0adc6990ef9 0x1caa0bdc0d11552))) (q (q (w 0x7663be81cd81a2 0x77e3be83cb0fe1 0x3440ef417b82f6 0x3460bd809d0e56) (w 0x1ee40bdc8350fdd 0x77e06886a1006e 0x1df44c483071515 0x3f43be41df83be)) (q (w 0x1a840bd87b9006e 0x1b1c3f881df01a2 0x3f6049893681a3 0x94a0bdc0a70d8d) (w 0xdc0ad41df83a6 0x9e0138a4082b7 0x1cec1ff88851629 0x6ac08e81fd004e))))))) (q (q (q (q (q (q (w 0x1d940c2827b05e2 0x5ec58d82a5053e 0x344374878b0fba 0x1fbc0ad87490b16) (w 0x5ec15240278f72 0x1fc2013c0270362 0x16c43f8415b8772 0x34437480290a96)) (q (w 0x1de23a807682f7 0x56e0ad817b0e91 0x1a8418182d90ec9 0xe020bdc11d004e) (w 0x10c41b28547074e 0xb643b284f707d6 0x12cc19e83410f32 0x79c4ee84d5004a))) (q (q (w 0x5ec3ee82e10326 0x1a8406886e902fe 0x14b43dc815b004e 0x12a40364025823a) (w 0x45c46a80f080db 0x58c59580110016 0xb842ca806d013a 0x1a84012877d0fb2)) (q (w 0x9c35086ff004e 0x1bfc08e40258b52 0x9601287ee804f 0x472036c2730239) (w 0x9c408e415b833e 0x67e0d7811c82f7 0x4720d5c1ab0239 0x14fc08e41a18342)))) (q (q (q (w 0x78e10f811c835f 0x4720f2c5430239 0x87408e405380a6 0x7d6104827683d3) (w 0x4720fec26f0239 0x85408e404f809e 0x126024811c8407 0x472025c04b0239)) (q (w 0x24f408e4215913a 0x876104898e8433 0x47210fc9110239 0x82451a423f914a) (w 0x936260811c848f 0x472129c20914a1 0x43408e425b8b76 0x99e5cf811c821b))) (q (q (w 0x472137c8f90239 0x31c08e42719676 0x9ce214811c818f 0x57213bc89f0239) (w 0x82407a415d8412 0x9ee401811c81eb 0x472162c60d0239 0x218c08e41a38346)) (q (w 0xbce4e6811c85db 0x472058c0b10239 0x44408e43038eee 0x84610482108223) (w 0x1522191c2090725 0x85c08e43378412 0xd601a811c842f 0x47219dc4df0239))))) (q (q (q (q (w 0x247408e413b8276 0x1fe03f811c86e3 0x472093c1270239 0x1eac08e43818f6e) (w 0xe46439811c870f 0x4721c9c20915c1 0x1ecc08e43a78f5a 0x3a6074811c8773)) (q (w 0x472104c20905c1 0xe0c10440d981b2 0x16ac53b85a9091a 0xb861b28774823b) (w 0x2dcc2cc843506ed 0xe0e0d582a486ef 0x1d3c09e89230fc5 0x77c41b413d87b6))) (q (q (w 0x4f414783fb00c2 0x1f343538383011e 0x166421587bf086a 0x1e0c377879f16e6) (w 0x1662030c3770636 0xf52030c0610882 0x1de209ec0610772 0x8d405b41df8866)) (q (w 0x8f405b42358476 0x8de11a85b3046e 0x2dc13c84850bb9 0x16d42d8880b040e) (w 0x3c11b829113a2 0x18414e82a5027a 0x6ac151400f8356 0xa9209ec66500c3)))) (q (q (q (w 0x4f609e82378032 0x14d41a684b902d1 0x27cc26a88e709a6 0x77e0ef87b48477) (w 0x1cd439f80370d1d 0xe0c0508686847b 0x26441c1429d806e 0x9c09387a9006e)) (q (w 0xdde1c180a70d66 0x23c09388e50f51 0x29c35b43b98706 0xee621783830772) (w 0xc6e1bb83870635 0x14321c3c0a70d99 0x112c1c385970c06 0xe0c00780d70b32))) (q (q (w 0x20621f5c377024e 0x5d21fdc4610b56 0xee209bc137014e 0x5d61f5838307f6) (w 0x8121dcc51315dd 0x113c539824d0b06 0xf541d383b90896 0xe0c2cb831b02ea)) (q (w 0x35c09383770b32 0x141c577400f801e 0x5d42cb8383001e 0xe0c4c88383070e) (w 0x138a007c3830142 0x29320bac1ad035e 0x1ba20d6c285024a 0xdc3c8420581a2)))))) (q (q (q (q (q (w 0x39c352424d8d2e 0x5f4291819a81cf 0x18c382868682fb 0x66e1df86b30b26) (w 0xf0c47181150d7d 0x1a1c35e83c50d8e 0x1acc0cd859300c6 0x45628a86c3077e)) (q (w 0x45403188150d0d 0x17742c983bf0d66 0xd8c496875680c7 0xac49788d104be) (w 0x2b240db85cd0c56 0x66e4a0893e822b 0x20f432a81151665 0xac52586bd16e6))) (q (q (w 0x1a1c36386b50cde 0x45635780630d52 0x162436586f3001d 0x454411819a84bf) (w 0x1b0c40a85e50d6e 0x1b3412f804d0b12 0x97c28e804c822b 0x143435e86b70682)) (q (w 0x16242cb86c3022a 0xf3c36580630d52 0xd3c45640638d9a 0x7ac1fc41158052) (w 0x28941a184510f0a 0x118447884cf0d76 0x16a42d5852d03ca 0x28c42a681150316)))) (q (q (q (w 0x2b5c35781bf0052 0x1b242c386b50cde 0xa636184b500c6 0x4562a589730d99) (w 0x1b3435882ff0e39 0xa435480410d52 0xbe44af86ae8053 0xa4363418b85ca)) (q (w 0x45410589c28053 0x1b1c24a826d0d0e 0x1b14357827d0052 0x45601484c50d5a) (w 0x25740df82930d5d 0x29dc36386bb082a 0xa40c584950b56 0x1b3208ac1150d52))) (q (q (w 0x29dc35d895d05fe 0x45435682910b56 0xcac3018136822b 0x20ec52c82450666) (w 0x1bc0d686a90a2e 0x11442368ad70d5e 0x1b1c23086bb0a5a 0x19bc2d585a914ee)) (q (w 0x18c36485870d6a 0x1be08a86b10052 0x1bc35684b10051 0xa636581150d62) (w 0x1b32037c6c10d95 0x17c3d2411591ea 0x24fa02fc6cd022a 0x1a1c02f8987004e))))) (q (q (q (q (w 0xa601486b3006e 0xc744c3829d127d 0x2600486ac80bf 0x176c0ee87410d85) (w 0xbc40d68563033a 0x14b435a866f055a 0xa1403186c90b16 0x142c16d8008822b)) (q (w 0x4543548041092a 0x16c417286af0a96 0x251c2da80671046 0x118435c848d08a2) (w 0x16a42d58a770d8e 0x1acc366802907da 0x134a004c6b100be 0x1062b985a30f8a))) (q (q (w 0xff202fc5a10cd1 0x6140148637067a 0x3840348030822b 0x175455b80b301fa) (w 0x65c19c82df0c1e 0x1ad433781150d86 0x25c14d86a90582 0x2604356827d0d0e)) (q (w 0x1acc13686c70012 0x1aea034c6a90012 0x10c41b288b3070a 0xdea059c5110086) (w 0xad41e1826512a2 0x90a070c341006e 0xd043c980e10d72 0x1ad433780b30d6e)))) (q (q (q (w 0x1a1c1a486ad063a 0xdc35480090582 0x2552059c0290d9a 0x2cc35f8341110a) (w 0x110c0b740b38d8e 0x93c54286ce81c3 0x22340bd803481fb 0x242d885b509f6)) (q (w 0x12cc5df40358052 0x6cc0f98501030a 0xb94446885b02f6 0x144436680350b6a) (w 0x2cc35b80430052 0xb041a486ad05ba 0xdc34386a90012 0xb740d1403580d2))) (q (q (w 0xd2435680350d86 0xa43548069006e 0x1aca01ac0090582 0x1aea034c2dd10a2) (w 0x13dc2d58a7708b2 0x130c00480690d5a 0x16c50f40b38052 0x1b0c0598494822b)) (q (w 0xd9440740b38d9a 0x23fc1fc86bf0af6 0xb941018931011e 0x116c4ae86b705aa) (w 0x12344ff820908b2 0x20a453b806f08c2 0xfb414885ab0b52 0x1b242c580090052)))))))) (q (q (q (q (q (q (q (w 0x1be05984c700c6 0x1adc1b28431082d 0x654014866f04ca 0x4de48d80970d0e) (w 0xfda0b7c42d0615 0x1adc1a088ed109a 0xa4460813702de 0x25c343819507e6)) (q (w 0x1ab401a80b31236 0xcc43c2413780de 0x60c114820082df 0x9f425c81b710b6) (w 0x5bc0704183832a 0x60c1d083e30d6e 0x4dc35f86cd00d2 0xb0401486b50cde))) (q (q (w 0x27cc04a858b0012 0x246c04b8687032a 0x18c36480350166 0x1d5a014c06f0d5a) (w 0xa43634035824a 0x244a086cc8053 0x2636580290d5e 0xa647681b91619)) (q (w 0x1af2031c34503d9 0x1932004c0090c96 0x269c0f740698b9e 0x89442d406f867a) (w 0x2ce07285630446 0x22dc07f85450395 0x14dc0c9828b044e 0x2ea409c80f081c3)))) (q (q (q (w 0x2cac008800b022e 0x243458163013a 0x460b580088017 0x2ca055c0ab0011) (w 0xd2c0044125899a 0xebc07b88a8826f 0x16fc2e9802d029e 0x23dc3c9818f156e)) (q (w 0x5a2016c34104ca 0x25e429785350eb6 0x1e4c11d818f0b9a 0xd7c1e681c88273) (w 0x9ac3fd885b0eb6 0x172c31585fd05de 0x3455b85cd0b7e 0x25820a7c18f04fa))) (q (q (w 0x5a632e85cb0aa6 0x5ae0a58ab11249 0x442071c72901c5 0x27c00441118152) (w 0x5960b28008813f 0x1bb20c1c1b1097d 0x60e00781830de6 0x1b720c5c46d0db9)) (q (w 0x16ac0c5811d09ca 0x3c49386ed14ee 0x6411a411d8306 0x60e08c8409059e) (w 0x28da0c5c1a10605 0x58447a419b801a 0x68405b419d924e 0x16cc49341b786e2))))) (q (q (q (q (w 0x6fe2da89268373 0x1b9436d802d0dbd 0x72e36c8671040a 0x77644682c915c9) (w 0x7ae12882470ef9 0x67449381dd0b69 0x2a0c376419d8136 0x10c406a41dd8e5e)) (q (w 0xd04092814e81ab 0x136026872c824b 0x1b7a0a7c24d0edd 0x4da0f6c6d7006e) (w 0x13420f7cac51386 0x4d20f9c4b70a66 0x4d615b82b903a6 0x1e02069c0d301f1))) (q (q (w 0x155449340f981ce 0x806211800883a7 0x22012c02503b1 0x484004420388ea) (w 0x89618789268417 0x22114c23103c5 0x296c03042319612 0x8d6428892680c3)) (q (w 0x79a11dc3cb124d 0x104448a802b063e 0x1d343e5819504fa 0x1e343f0872f0dda) (w 0x1352121c0370d06 0x18a122c3970736 0x17642e7861d0cc6 0x250c17582e90782)))) (q (q (q (w 0x9744ea85690ac6 0x16c449340639152 0x46608c8310848f 0x1874330834507a5) (w 0xdf2126c5d900b6 0x250449340e981d2 0xaec3fc89b484bf 0x67404d89270232)) (q (w 0x9b63d480370d1a 0x16da14ec7f90e5d 0x58444682cf043a 0x9b40ce829d0242) (w 0xdc346809b0e5e 0x1c7a10ec9270f52 0x26c03b821d00a2 0xdc346819d0e5e))) (q (q (w 0x223440e40518f52 0x6840f1407780ca 0x17602e83710092 0x3d4028c0510011) (w 0x15a41cf895481eb 0x97451083c10926 0x26210ec4650716 0x168c4f884570116)) (q (w 0x14f438f426d87ba 0x14842b4429d887e 0xad624e875b0ace 0x1c9a15cc49b12d5) (w 0xb06297829d853a 0xd7c21884491241 0xb0429d8a930e46 0x25b42a5871b0ac6)))))) (q (q (q (q (q (w 0x1cbc33a87190b72 0xa1417384708593 0x189c164819b0e26 0x19d42ec85cb0ca2) (w 0x249c13480370d1a 0xba415c8a128593 0x51c17583268573 0x177c324821c85ab)) (q (w 0xb5433a82b90592 0x8aa15cc92704d2 0x177c2bd85750fca 0x191432483f70be6) (w 0x876134821d073e 0x14ec1ee84cd07ed 0xfda115c64f0b92 0x138a164c95508ba))) (q (q (w 0xcf426687270986 0x61411586490592 0x14b438c8a8d044e 0x161c146422b8a42) (w 0x14ec2a980990992 0x198c2d189f10592 0x1d0c32485e90ca2 0x8ac2ef85d90b9e)) (q (w 0x159c2b48521043a 0xae41728a130936 0x19d438c803704d2 0x1ea418e802505aa) (w 0x1c5420786d101ea 0x284a04ccb2300a2 0x94591821d8a06 0x26424c8497124e)))) (q (q (q (w 0x92204cc6d1063a 0x174407f883b0bfe 0xf244db85d90a5e 0xb9c19084a31512) (w 0x12744d8422b85d2 0x114c393822b1426 0x1c6401b846108c6 0x8ae16a86d10cea)) (q (w 0x1c4c066881305e5 0x26e40dd872312fa 0x189c2ea83610492 0x782146c71b0d1a) (w 0x133404585c7036a 0x9b41fb84570bd2 0x22e1ee85a313e2 0x175414681bd0491))) (q (q (w 0x19d438c808b01ee 0x6f62f0826c8117 0xb0404583950e86 0xb5433a8719006e) (w 0xf0c03884a11442 0x162c0a9408b893e 0x92441d80730bfe 0x17642f085d104da)) (q (w 0x128416a8037072a 0x54e24f83c300e2 0x92431881bd0ba5 0x15442a7822d051a) (w 0x22c07f856302a6 0x288433a8719006e 0xa7424f83c300e2 0x103c11584a10642))))) (q (q (q (q (w 0x94591872f0da2 0x1c543d4831d0132 0x15f2045c0f500a2 0x22426484cd0082) (w 0x1c9c06183f907ee 0x158c0d1849d0582 0xbf414481c10ace 0xab415786750e32)) (q (w 0xb54004819b050a 0x3b438982e7064e 0x1ca020c0370d1a 0x104044c56d056a) (w 0xabc33a87191442 0xb9c193819b050a 0xdc34680ed0e26 0x17ec06f857c8083))) (q (q (w 0x133c0cc83f507de 0xc94251855f115a 0xa1415684b50386 0xafc075409985ce) (w 0xcf41f7858d00be 0x2a242af871b0ef6 0x106451081db0946 0xabc127807308c6)) (q (w 0xb9c0cd82850e32 0xdc34680ed0e26 0x1c9c04c83250cea 0x93c039846108a6) (w 0x1c6418e80250082 0xa1415781db0cea 0x3b438982e70336 0x1ea401b868d0116)))) (q (q (q (w 0x3d439780510e2a 0x17bc3b1805e8083 0x1c9c13085df0e86 0x119424c8453064e) (w 0xdc039846108c6 0x1ce09786750e32 0x88c36782fd1509 0xa1415682af00e6)) (q (w 0x3b438982e70336 0x10401280370d1a 0x14438a80f50116 0x1063d4831d0e5e) (w 0xab2028c9450171 0x2c4074407385ce 0x9dc3a240398072 0x1dc04d82188117))) (q (q (w 0x77c0ce876103be 0x33a04cc4530ec2 0x46415d809b058a 0x544399823d033a) (w 0xc7400482dd05ae 0x11542e485a48163 0x27cc1f983430afa 0x1d0a061c08b09a6)) (q (w 0xd0c134857d08aa 0x4e44f9834d07e6 0xc0028001001a 0x119413440038502) (w 0x11542d285df0b92 0x1a2067c0050002 0xf6c1f8849304d2 0x18841a3406987ba))))))) (q (q (q (q (q (w 0x15842e584970786 0x149400080031152 0x15f4067838d0a52 0x30c06e81c100d2) (w 0x2c40bc81810536 0x2418e82dd004a 0x43d482d7001a 0x1ce2000c281000a)) (q (w 0x21407883bb01aa 0xe4402e80330da6 0xb1403b82bb0566 0x67408c809b009e) (w 0x1ccc11e86770116 0x3f2001c0090e6e 0x304046400581ca 0x25423184930206))) (q (q (w 0x17cc150864907be 0x172c2ed85df0b86 0x133442e405d84fa 0x17413488a907ea) (w 0x17606e8139000a 0x77c0ce81190131 0x176a034c4530ec2 0x118413482a1000a)) (q (w 0x2418e805d00d2 0x163d480dd124e 0x17608c821900ed 0x1d4c0ce808f08c2) (w 0x1434a8a0f030e 0xb74001827d0246 0xdc18e8001004a 0x249c16b800d0012)))) (q (q (q (w 0x31a000c7a90082 0x61c3a9808f08c2 0x26c0634005941e 0x21612e821c80ef) (w 0x1582045c503064d 0x14e429782830602 0x22c12782611526 0x1b5405c83db0922)) (q (w 0x125c0348077010a 0x118423184650932 0xdc0fc8005063a 0x1ea4004800d124e) (w 0xf7422a8666810b 0x22e2ed87430b7e 0x152c316813b0b71 0x12940a083250ace))) (q (q (w 0xe3c045408d8012 0x1862045c00d0a72 0x2d4066843102da 0x2e450981cb0dc2) (w 0x40fc84910262 0x1ea401b8041124e 0x93c41983268133 0x9a400280990116)) (q (w 0xf0424d84c70e8e 0x7e40048085011a 0xb5c4938001006e 0xfe2045c7a90082) (w 0x1ea4045857b052e 0x10416b8001010a 0x1a44a08758810b 0x416b831d010a))))) (q (q (q (q (w 0x2160208009124e 0x7c01180510039 0x8c16e80848047 0x10400081f9001a) (w 0xc7401287a9006e 0xcc0f8874c8003 0xb94446830f0576 0x6742da81190136)) (q (w 0x1da449382dd00a3 0xdc16b80010d4a 0x63d480410012 0x2401e8051124d) (w 0x10416e80370d4a 0x1dc36a40518f52 0xc9c2af88ac80ef 0xf6c4fb842106c2))) (q (q (w 0x2160a38a890946 0x1dc12e802f125d 0x18942e980850172 0xb5c19a80690e82) (w 0x118c02a803703f2 0x11840128a8908a6 0xb7449380090942 0x51c3d4800d063a)) (q (w 0x1a40ca807680ab 0x15742768360810b 0x71c0be83270c4a 0x27dc05f84210b7e) (w 0x63c0ca80b907b6 0xb5c0028069010a 0x118c0128a8900aa 0x12841cc84a308c2)))) (w 0xc7402b8059028e 0x7e4153800d0012 0xb743d48037124e 0xab))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7822230201712740393025),(1,347130055395070190656066242034848368074796),(2,55314149214105906270650412),(3,1823994135250616326),(4,156),(5,12953493657),(6,974901),(7,16711589932),(8,12953329760),(10,106115154387097),(14,92366560567303),(17,55314001482542724007075847),(18,116561118437488),(19,12147957804),(20,815210912960651337),(22,153824413319315173474562749840739117760518),(23,1188989885655154697),(24,1188989886728896521),(26,1967621532470745891251980989513744),(27,5704785945),(28,56221802881609741836165164),(30,138550948823105),(32,7822230201712740147252),(34,9335115397541893799956),(35,454914145604149284),(36,9731940396),(37,86321394720812),(38,12080578612),(39,10537246764),(40,9298113875234784026689),(41,112710479093804),(42,5131974571613350414831179522285599),(45,1823983139865886726),(46,631415917855506755426138095660),(47,4353913542086423437362),(48,8117540287061851013164),(49,18777536190792338571290302114036916230),(50,11678236816),(52,5172640913089796723594952322793516),(53,2089338274826751834106852356063238),(54,106114751537196),(55,71637304308223793420697673),(56,53332622934033),(57,4353724367810517680166),(58,247724370804678691),(59,544748931840627848264796176424),(63,4645199219728307279561703218642988),(66,23295503688712590709688560144355417185238231908389),(68,1260124147399731786820109665838707745134665734),(79,14295441557),(81,16979075097),(85,14295670933),(89,508966135212187695),(91,792727003912568876),(92,100616656592982),(98,10256777031044749778962),(99,66497819985333225721593900),(100,824258248282677313),(104,1384560),(105,66498815992416866812461196),(108,1139516265283977260),(109,12913157748044910034974),(110,52230493741087),(112,34156250040720328659148841),(113,178277269779894975451940159504),(115,138552693424193),(119,761196308224721044),(121,127558718234788),(123,14610330273066020192322),(124,138552693751960),(127,59380406231075),(128,16980287692),(133,46246947290089196949848156),(134,4219248810406530769806943069544492),(135,119859250995355),(136,76170185741420743183368236),(137,12482682925),(138,33551602663442038795665414),(140,1148520721263484972),(142,136901345738792),(145,100063477383175),(146,84565865540204220159682155511769882209236987534245894),(147,14295670828),(148,8080633273820288024716),(149,34636696854536),(154,7010587004608778993766),(155,2072660),(156,279804977834492405169667874822),(158,990909028157784108),(161,508967233783996425),(162,436879402505281556),(164,110511187435616),(167,954873085051469896),(172,95668317429856),(173,99517145063468),(174,138550545227821),(175,106113677910112),(178,10805780576),(180,8032114009535237776278403963666438),(181,34156139337729092104691729),(183,11053788210661799799913761435122181814601602187270),(184,106113677860960),(185,106113677795424),(186,9335083949869669720108),(187,7084274890716094791777),(189,97318121644076),(191,92363339210797),(193,4462664967282538556046673502634028),(195,6174711875),(196,138553297944785),(197,842269348928258092),(205,100067638714487),(206,102816350970009),(207,15369281580),(208,11342749740),(209,1139536611148349484),(210,117110136520873),(212,117110136520868),(213,12148056108),(214,4353868501140803870751),(215,139104127590444),(219,765704855989878828),(220,1949886),(223,190),(228,10847144907794660253730),(230,12080513089),(231,96218610196582),(232,100616656707686),(233,16040452198),(234,71938502750000860926165094),(235,207996898847158484416617119750),(236,12886376560),(238,9297969753444739031048),(241,1062946280089681964),(242,139104127393836),(244,1062942981554798636),(245,105556404969513),(246,954868685393428505),(247,9334538945585683398681),(249,58830650449956),(250,797232802831663149),(252,16979787800),(253,3099964212822567850091740599978367754380181527),(254,106114751733804),(255,292173798835017376867608109072),(256,1810528),(257,16980353243),(258,917544),(260,130307430506541),(261,120957017686156),(264,8412580081103282741285),(265,139104060178496),(266,842273746169495596),(267,990909026748571692),(268,8117274541696272703532),(269,19607877717934596599143690807701348358),(271,106114751643692),(274,12819325111),(275,61026049794084),(276,8707700966340850450476),(280,120409275457714),(281,12282405017),(282,1581243),(283,13221929108),(284,855786745819889767),(285,12953395353),(287,869299193029853228),(288,8449577170191993077862),(289,5111731785462381855205852472418329),(290,55530773651492),(291,238),(293,508967237810774061),(294,153825576474938648717395300681969838456838),(297,11476983853),(300,508966138030694417),(301,92919873806380),(303,1532087),(305,158471136067117589551607054342),(306,30528955996465790372315142),(307,127558718431276),(309,35666890761348763844231199),(311,1031423832416747564),(312,1031427131152957484),(313,8449491577607870808108),(317,100617462030380),(323,741812408284137754495781549230641761375462123767396229126),(324,508963387104223279),(325,508962286250303526),(336,118780356360889134739636230),(340,19042611016973841802141704),(341,99516003336216),(345,6899798442230055862412),(349,95668317429913),(350,131403518713964),(351,1182078346846480990967247469579196805022875654),(353,20106642474785449706552222263326031878),(355,4169419070403902808105),(361,436884901674221599),(368,7416487439517048553536),(369,508936997617082376),(374,66497819962815227651850284),(376,531457195314110505),(378,19345137664821423367127046),(379,436879402505281544),(381,869297543762411673),(382,4353931536691911606319),(384,531485786106380338),(390,990902431893364832),(396,139101106503744),(401,475403129933503033113273770009),(411,138554371711021),(413,8707894634869057962028),(415,486444289657053229),(420,99517144186904),(422,250093207818249693758031544326),(425,1031448572972146790),(427,968384433085423718),(430,125909249630377),(431,179226167279687),(432,179227241021511),(433,179227241136199),(434,118210990497894),(435,14362935495),(436,54407860475112470654386221),(437,100059182432296),(439,36573585135081780534747209),(441,4169419077002918731817),(444,4464535452037144829977),(447,436899197338927172),(448,139102986543148),(449,12147916844),(452,75263307021876616808693862),(457,138550545178669),(458,14462684238689358585862),(462,14295679030),(465,62129789599789),(469,63),(472,250093812170479058623748546566),(473,12953510057),(474,119311307448416),(475,136903762026592),(478,106114751733918),(483,531476438915145747),(488,125906363687014),(489,110620881945343517501292590),(491,131403519107230),(496,531478088451285062),(505,454910297178931221),(512,1139472834641862704),(513,139104865722488),(514,8006792250477536354356),(521,7416352313939464454240),(522,508935897971236902),(526,117661972979867),(527,9335119974268372779052),(529,14832345184),(530,963886878691082305),(531,1031424931324297318),(539,119311307055200),(544,136903761928288),(546,6641589058989466239028),(553,139103590645804),(559,688330328327437770552456183826),(563,140200283398294),(565,121510733455456),(567,121510732996704),(569,105565666148406),(571,121510330736736),(572,990910679573143700),(573,2072789),(574,8781618563517690724451),(575,1062975417483559014),(576,508962288599146537),(579,65134220495110232027999178173209247750),(581,9298154428528259072097),(583,508967237810757673),(586,16980418604),(595,120960775880800),(597,99517144965178),(609,15369789542),(621,70126146655397089462788144),(633,7674638258918038577292),(634,3006729),(635,124258908332213),(638,1071984269831225446),(639,1071984269830963302),(640,1044959371652808806),(642,1071980969417031782),(644,128108474212454),(645,128108473950310),(648,128106594902118),(654,1139466235625775145),(661,99517749076116),(690,990909026748538976),(695,12148162713),(708,16711983206),(710,7933005282983690838118),(714,12550840473),(718,1031442525658071142),(734,1751958535203815490),(735,1769950939722170374),(737,1787965338231652358),(738,8560307172580884021350),(741,1783450743219552262),(743,1841997538375368710),(747,3350793),(748,1751925545827958790),(749,1765436344710070278),(750,16711491686),(753,3763523139640452431888),(758,3252503),(764,1062977070777794662),(772,59380809375812),(773,1139541012685062184),(776,968389382095683686),(779,274854729019007262603939561478),(785,16979460180),(787,3252551),(791,1071982616738316390),(792,1783483732595408962),(796,1031433178601300070),(813,34088551882774),(818,990909029164671124),(825,136902687793254),(831,3984951630217771065385),(832,50779016958413228938289205),(860,16980353120),(864,2072672),(866,106115422937257),(871,508942495712141344),(878,119860459012136),(881,14094319715),(885,1810645),(888,14295670962),(889,16980410413),(890,14295687349),(894,842268798367260816),(896,16711753830),(899,16040583271),(900,14832803936),(911,119860459110452),(925,19949305372673765667954704),(928,118781131196211020866011172),(929,262470491963644309505084358662),(931,50583239565331),(933,2292167330481849344735485936984080),(941,15053020599040051159106),(945,10256772556582583205911),(952,140200283398314),(953,25390246441303525526994953),(962,32039854976030798694727686),(964,64878099054599),(970,4169419077551936512045),(976,1787965339506991110),(980,1736788),(992,1062975417147826278),(1020,16980353181),(1022,508963389318815791),(1024,4353823461296977666073),(1040,16912916644),(1041,17114341559),(1044,2072685),(1067,508967237810921517),(1069,34088551882790),(1070,30240126828564),(1075,9298077851939753050269),(1080,102816283836479),(1087,100617260548159),(1089,29017208385604196849811465),(1093,130307430383661),(1094,140200551866512),(1096,138550947881005),(1100,16980344941),(1104,544987237797502998),(1108,508966138030858257),(1110,59380540940324),(1114,121509256028245),(1115,58830650449961),(1116,1139531116543770772),(1118,12550840484),(1123,463901001410486308),(1124,64874877435911),(1125,463904850171019305),(1132,9335083946572611223604),(1140,508963389520060452),(1142,486444290798067748),(1143,3579096243393221804052),(1144,486445391383535689),(1151,50583374045204),(1152,81919321194564),(1156,16711753881),(1164,414377898519330836),(1165,454893802491289620),(1171,254),(1173,30240126844950),(1175,454892702644117512),(1177,163423802844818830380450856966),(1181,1751936541212688390),(1185,508966138030923824),(1186,531472590490353686),(1194,50583374045252),(1195,414379000178581529),(1211,414377898519330841),(1228,508966136890007597),(1229,508963389520060457),(1232,3800484178484351311913),(1236,4169401049959085973529),(1237,4169419070954866581540),(1239,1499317),(1249,382835108740366361),(1253,4169419077551936348201),(1256,12282405028),(1262,486444291670253609),(1266,486444291267928132),(1272,53332421550100),(1273,62129588445220),(1276,138551351525429),(1277,138550613155884),(1287,5704802324),(1289,508942496181854240),(1296,508960090515742797),(1299,12282405012),(1304,4169428086949006385193),(1315,16913219788),(1319,508963389520125997),(1325,990910679572963476),(1327,119860459159610),(1328,4169292959168036372505),(1332,3210062261837581459476),(1334,106114214789265),(1338,12148048025),(1339,2072781),(1357,118780098020886115820675078),(1364,12148088980),(1367,53332622319625),(1368,62129654865929),(1378,59380406312996),(1383,9335169524312118607992),(1414,486444290798067732),(1416,1031445275242553492),(1419,486444288650280980),(1425,810740296265924657),(1427,118780356360881986638880774),(1441,486444288650321940),(1443,1260139121817718277026843321060523873841332230),(1447,12148088985),(1451,139104865656952),(1457,16980353237),(1458,16913244373),(1459,16913244244),(1480,1786060),(1484,16980115520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x228405784670071 0x249c0fc80090172 0x61416e87a9006e 0x15e3fc80088073) (w 0xb5c042405980a2 0x7e418e803900b2 0x416e8037124e 0x1443d480410012)) (q (w 0x27c40da8b268073 0x175c3a085d90eb6 0x2abc01784870ba2 0xdc12e81e1125e) (w 0x1e84318405993e6 0x42a042c9f10536 0x2140478095069a 0x2bc23387550086))) (q (q (w 0x16403b80b91142 0x288401189f304ca 0x15418e8069004a 0xdc0fc82d7000a) (w 0x2400682dd124e 0x2bc07740598f52 0x176203bc0b91142 0x174c2e885bf036a)) (q (w 0x9740f081e7005e 0x9401b80230786 0x50404780770dba 0x1c424f87471232) (w 0x118424484750942 0xe416b800500b2 0xc740fc82dd00aa 0x40068009006e)))) (q (q (q (w 0x163d4804100a2 0xfd403481390049 0x249c004831d08c2 0x17b40fd40238f52) (w 0xe60e081c30b96 0x3140e2836f0585 0xe415085eb072a 0x9ac190885b0cb6)) (q (w 0x8c2508071093e 0x25413e800d006e 0x67402e40238f52 0x61c3a984610d2a) (w 0x2174091808f0046 0xb5c16e800304fa 0x340048037063a 0x10402889270002))) (q (q (w 0x283a011c0050f52 0x1d0a01cc7a90532 0xc7c17785630602 0xd7c27581c880ab) (w 0x1d0c31586010602 0x196c05e85cf00b6 0x4941e3805510b6 0x132c1f788a90166)) (q (w 0x48c0168139099a 0x1a413e818f032a 0x119401282d70006 0xdc18e846108c6) (w 0x1ea40048927001a 0x14400280230072 0x17aa016c0410002 0x196c3b181790542))))) (q (q (q (q (w 0xa6419083f910b6 0x51c13e8123006e 0xa02ac00d0942 0xe4016805505ae) (w 0x1444938001063a 0x8c00287a90082 0x8449586768003 0xb740004003803e)) (q (w 0xb7402640018082 0x7e4118926800b 0x39a010c07d04f1 0x29843ce402396ca) (w 0x101c1aa8b90805b 0x13c09483e50046 0x27e416e80e70152 0x1fca011c009063a))) (q (q (w 0x8540bb8243076e 0x284a01cc0e7063a 0x10ec3f9824310fe 0x34c3528a610f3a) (w 0x85c0a0804f0046 0x1bb40cf8665030a 0x6420482950342 0x2416e80e70152)) (q (w 0x1060cf807e8033 0x10401c8a5b0305 0x4cc18e80650316 0x2a4027811f042e) (w 0x643f7403981ce 0xe4040804f016e 0x85c14a86a50046 0xb7418e89f901ce)))) (q (q (q (w 0x43408840198012 0x4a416682cb148e 0x20400c80a9009e 0x47c01c807b0106) (w 0x13c3528295042e 0xc744fc80e70152 0x2d9c01182dd0012 0x6a00cc0e707da)) (q (w 0x8e1d2810d0752 0x1dc4187803310ce 0x6744938215018e 0xe6004809b009e) (w 0x232c1c480470f39 0x9cc00d87e1030a 0xcc52383a50752 0xacc08b80650212))) (q (q (w 0x1fcc08c82bb009e 0x1bac2118001124e 0x67404d846116ce 0xe43a6827d0012) (w 0xb7418e89f90032 0x249a01cc2950dda 0x41403280418232 0x26c01c821905da)) (q (w 0x2400c819d05ba 0x8a01cc31d13f2 0xaec03281210066 0x4140298119059e) (w 0xb944388867124e 0x622011c19d0136 0x5ec08b80870212 0x12c01f821902c2)))))) (q (q (q (q (q (w 0x1bf416840338136 0x674493888d0232 0x6401180390066 0x2416e831d13f2) (w 0x643fc85ab0033 0x435140198012 0x8e3d480370d82 0x291a019c4830701)) (q (w 0x2201cc47708d6 0xf0c3ce403f82b2 0x102c1b340478ace 0xd4a025c0b90c72) (w 0x34434040558986 0x16e29b833e80b3 0x1ca02ec3dd06fd 0x641914069850a))) (q (q (w 0x1ce2c8821a80e3 0x249a035c19500d5 0xbfc4934077860a 0x1f618b892680f7) (w 0x249a03fc315124d 0xc244934081860e 0x21e18989268107 0x22045c1050011)) (q (w 0x424004408d820e 0x2c624480088133 0x22029c0530011 0x58c004409d813a) (w 0x2de0b08008816b 0x2205cc1670011 0x2a400440a7814e 0x26e04d80088153)))) (q (q (q (w 0x22027c04f0011 0x55400440bd82ae 0x30e2378008817f 0x22062c11b0011) (w 0x45c00440c7823e 0x3362a582468013 0x1dd2067c08b027d 0x34e1ad83651002)) (q (w 0x3561238707037d 0x14dc47687010edd 0x1df40c281b10ef2 0x29c15280d5001e) (w 0x3962c4877881bf 0x1e02074c0d50bb9 0x11cc3a840d981b2 0x37c38b827f04fa))) (q (q (w 0x1b5c04b81950536 0x3ae06f871701d2 0x1c5c33d806b0e69 0xec04d80fa80d7) (w 0xd0428e87808077 0x1b5c06f87170ede 0x3ac349890901d2 0x161420e82d081bf)) (q (w 0x35406f80e481d7 0x31a06fc7810632 0x16b2072c013002e 0x80c2d640ed8162) (w 0x20c040806481df 0x1f8433f879c8103 0x130c1ae40f18dda 0x3ee00c878081eb))))) (q (q (q (q (w 0x1bb43ce80f50fc1 0x3f600c872e81eb 0x26e027809b0415 0x123a081c1d30371) (w 0x13cc0f1410581c2 0x41e02483ad074a 0x2c8c01582a91425 0xd440db871b0da2)) (q (w 0x19940a08133059a 0x1ea4054820b018e 0x1c4c0ae804f006e 0xc740ec803d0526) (w 0xdc3d486eb0032 0xd44332403d8146 0x8dc33240c78152 0xf401b87a9015a))) (q (q (w 0xdc5b187a88213 0xcdc27141098212 0xdc09387a88217 0x424448410d807a) (w 0xf601e8291021a 0x192084c5371619 0x22c168410d8092 0x15e02b85aa8117)) (q (w 0xcc08041118fc2 0x21e043808a8203 0x2dc032807f0269 0x2040b98a6c80ff) (w 0x10614880408117 0x2de07780ed1721 0x25c13e8a6900e5 0x4410f833281db)))) (q (q (q (w 0x45e12a8b4681df 0x6da03bc0770659 0x23bc1bc4119840e 0x2ee04b80bb12ae) (w 0x46e1db8709094d 0x122a08fc7090ac9 0x82c0048099020e 0x1ec19641078092)) (q (w 0x643bf41218022 0x13e027820a824b 0x21e020808700c9 0xec42de85f70331) (w 0x135426786090972 0x37c3bf41278682 0x4a600c804c81bf 0x13a06cc01901b1))) (q (q (w 0x13e04e81650402 0x79c2b48ab11105 0x4be12e84d50686 0x364360804f0e5d) (w 0x36636086ec809f 0x4c6088853701e1 0x35c098836d025d 0xdcc08885370326)) (q (w 0x44402787810fde 0x1e02027c0d90d82 0x1b0407c40d98d82 0x1b04352412f87da) (w 0xed40c2802c8263 0x1cbc0558061054a 0x4c43d487090fde 0x4bc3d4847b0032))))))) (q (q (q (q (q (q (w 0x1fba016c04f01b2 0xdc3d4847b06e6 0x13c088802d0262 0xf414f402d81b2) (w 0x6436881ed0156 0xb436b804f0d12 0x1142968b42805b 0x1f40324045832a)) (q (w 0x91c0df814903a6 0x1860538aa8809f 0x47a03ec291010d 0x56c53a408782ca) (w 0x4c2097c0fd023f 0x4bc099c7a9006e 0xa209ac02d01b2 0x104a014c0d10a6e))) (q (q (w 0x284014879d02ca 0x44406c802d02ba 0x36409981350f52 0xb604380298d82) (w 0x1a92043c0190889 0x1bc4014402d805a 0xb400c872f007a 0xa6014847b01b2)) (q (w 0xb600780270d45 0x6fc014808301dd 0xa409081128143 0x1e7206cc04d0142) (w 0x166429b844111da 0x1ea408e87ef0326 0x28408880d90fe6 0x1fcc01480110236)))) (q (q (q (w 0x10dc01c84a681b3 0x80418680f10f7a 0x44401481710a6e 0xe605081310fde) (w 0x7fa050c011065d 0x2043b48067050a 0x162c3c682e500f6 0x1bb4014874d037e)) (q (w 0xa400f803901b2 0xcac0af83d68073 0xb6c3b440d9865a 0xa4045803881df) (w 0x3640dc4039837e 0x29dc445806c8117 0x2040b985a90666 0xa601c80290116))) (q (q (w 0x3ec38b80510099 0x24243ce40398052 0x3c3f789cb01f2 0x27ec00d408b823a) (w 0x8404c848b0752 0x12408380090416 0x3e404e804100fa 0xbc404482ae8037)) (q (w 0x284c00d8769050a 0x162c3c6868304ba 0x6e3a683ab0f52 0x7cc45482270229) (w 0x14dc42b81931342 0x1d343f982d30036 0x1e04045825d0d06 0x44401480390dda))))) (q (q (q (q (w 0x28c433940218fde 0x272c3ce80f90e9a 0xe608e800f0fde 0x272c3ce84470075) (w 0xb407c87f30fde 0xa408880fb009a 0x1064fd8a748077 0x224203ec00101f2)) (q (w 0x7840d982b7044a 0x3e402082510326 0x44401d8001051e 0x1bb401087810052) (w 0x152c24787ee8043 0x10602881288077 0x50401283ab1425 0x10401c80518fe6))) (q (q (w 0x8408880290f02 0x10602080288073 0x272c3ce88e90ce5 0xb43f981930fde) (w 0x1fc17282388113 0x1f412883271122 0x10414780c90112 0x504014811101f2)) (q (w 0x1bb401c87810042 0x9c16387ee8043 0x289c088874d07da 0x8435280fd014a) (w 0x3e2010c6ed0f02 0x1cbc01e80d70de2 0x8401cc7810032 0x6b40b4877c8043)))) (q (q (q (w 0x5bc22f82df0376 0x170c25b85eb0c26 0x3fc26882a1000e 0x994035800d0eda) (w 0xfcc1fb834304fa 0x1cd448d8095069a 0x37c38b867b032a 0x1ae29682128083)) (q (w 0xd5c3ba40418082 0x1e14312836107c2 0xfd425b8095164e 0x13542688b430686) (w 0x343b688ad01fe 0x19ec0ca82650ede 0x10434988290e2e 0xa40888027026e))) (q (q (w 0x1df2006c6930042 0x1ac3b6867b022e 0x1c5c39a891b012a 0x1c5c16d875104be) (w 0xb842824027826e 0x6ec1e4854b057e 0xa2c240848f0366 0x1dbc45b876d0cf6)) (q (w 0x277412284b30aee 0x14dc240899b1356 0x1cd43be8041858e 0x844013809d144e) (w 0x840148111001a 0x4094400d8d26 0x36014800d07da 0x3600680a70705)))))) (q (q (q (q (q (w 0x9e5b180ab0279 0x8400681010f51 0x452006c0210de6 0x232416982fd13e6) (w 0x94456280e10b16 0x22a40c988ad10ae 0x3c5ab407d8a6e 0x1ea400c804d0de6)) (q (w 0x3401080df006e 0x27cc2328084801f 0x1fe0ca8977012e 0x16ac2d48203083d) (w 0x1c52044c021010b 0x14b4031871f0462 0x640138b630b5e 0x284c172801d007a))) (q (q (w 0xa4088814d0066 0x3404480370f52 0x1bc40e6401d8042 0x1df401b803d0f52) (w 0x38200ec00d003a 0x266c29b85630082 0x9e0c9825500fa 0x1df2020c0970089)) (q (w 0x3c00e80270146 0x840148111001a 0x16a430585aa801b 0x452006c00d0042) (w 0x4bc352400f85fa 0x7601c8781001a 0x72010c0a70549 0x23406240279732)))) (q (q (q (w 0x640134039817e 0x49a016c02d009a 0xd0402e89e508ca 0x11844aa8362808b) (w 0x14b407b85af0c4e 0xf0c02e8375008a 0xfa430840458682 0xa1c49984d480c7)) (q (w 0x10941ed80c100be 0x14b40f28b9100c6 0x1a400082950f52 0xa1417382af015e) (w 0x11434b80b70b16 0x1a5433688bd0d22 0xb4000815b023e 0x76c01481110f52))) (q (q (w 0x11ec00e8027001a 0x22e2016c0d5003a 0x1b8c267833d0152 0x16bc2968b9107ce) (w 0xf43d48b630066 0x74088802d006e 0x47c043402d804e 0x11623d80228067)) (q (w 0x11414a827b06d5 0x340ed80e90066 0x3440168027003a 0x2d3c397401d801a) (w 0x74006878105ba 0x39c01e81a4804f 0x9c3c0815d0d4a 0x72013c01d001a))))) (q (q (q (q (w 0x3403080df000a 0x1c6c21e8478800b 0x27c10282dd0f2a 0x76c088800116c6) (w 0xa4013801d001a 0xb64255402d800a 0xb600e800d005a 0xce42e809502dd)) (q (w 0x7440fb82bd09fd 0x16343ba80330e6a 0xcf41a184b30972 0x16c4f984d10a22) (w 0x26ac3b78043149e 0xa43d4877d0a6e 0x343b6867b000a 0x740168717032e))) (q (q (w 0x2d3c013847b0222 0x13d4018402d801a 0x934095877307a6 0xf041938857045e) (w 0x5344cc83c30792 0xb7412b868d0cea 0x41f682050a6e 0x44400e800d03b6)) (q (w 0xce0028029005a 0x1ea401b82d90691 0x1e240eb84ce807b 0x1162c584b50512) (w 0x2b144f98123001d 0x31c151400f8b16 0x3e055800f030a 0x19f40a686cf0499)))) (q (q (q (w 0xf04022800f0d2e 0x1e5442b88a90ad2 0xfb412b853705a6 0xf45b186f506d6) (w 0xa40198295040a 0x9c00e800d03b6 0x3e0168111000a 0x65c3be853703dd)) (q (w 0x1a4c013801d0222 0x38a019c02d001e 0xc417b403d828a 0xf454d85d30bb6) (w 0xf63fe874b0063 0x63412c89d10e6a 0x12d426888f1030a 0x1a4c3b6867b03b6))) (q (q (w 0x92c39d40458a6e 0x13f40d9854b0562 0x12e428880d30a02 0x26ac268876f0966) (w 0x162c29b876d158a 0x75405382a280b7 0x17e110824b0a96 0x34c02f873b0061)) (q (w 0x1db433d81db0ede 0x14dc12c858b054e 0x24c23287848063 0x42402e89e50c12) (w 0x6140c680310682 0x1db433d825900b6 0x26bc39a40318a6e 0xa408880450062)))))))) (q (q (q (q (q (q (q (w 0x1a4c002801d001a 0xcc38b877d005a 0x19942954005801e 0x394087820a805b) (w 0x61415182910026 0x824016833d09aa 0x1ea45b180ab0b5e 0x1c5c3be8537000a)) (q (w 0x444013800f0066 0x8ec002c01d001a 0x1bb4463874c801b 0x3e0cb88ad041a) (w 0x1d2400780590c45 0x34088872b00ee 0xda2007c005016a 0x4440078537149e))) (q (q (w 0x614456400d801a 0x14dc006811114ea 0x1fba006c2050222 0x1bcc006800f9336) (w 0x293c102400d8222 0x1ea4478803c803b 0x22b412c818d08f6 0xecc38982050a6e)) (q (w 0x19d438c868d0da2 0x3401484b5003a 0x1a8200ec0050222 0x360888a4f001a) (w 0x4440068041026d 0x344cd872a801b 0x1fba006c111003a 0x444006872f149e)))) (q (q (q (w 0xccc05c8080801b 0x2f4196401d8656 0x9d41de80278102 0x614410402d803a) (w 0x1bcc1028537115a 0x1bcc0078111001a 0xbec3b4400d8222 0x2d437983930dda)) (q (w 0x724495400f800a 0x2cc003873b0c02 0x9643a680910972 0x1da43628b1709a2) (w 0x1e3437686a50726 0xa410285370d06 0x4440cb800d000a 0x45a003c00f0de6))) (q (q (w 0x41442e82c7012a 0x65c06b87ef0a6e 0xb1a007c78d0d06 0x1a943f7810500fe) (w 0x1c341878d001e 0x1bcc088800d0052 0x1c379872e800f 0x1bb40168004800f)) (q (w 0x1bcc3f7400f8de6 0x1c0058004805b 0x1f2c23e84d08017 0x78403981b30076) (w 0x1ef4352874d158a 0x14dc0c986830f1a 0x412018c36d04aa 0x2c3798031054e))))) (q (q (q (q (w 0xb4088800f001a 0x1bcc4e5879c8017 0xb400781110016 0x289c1ce400b8052) (w 0x2c1f680ab058e 0xb400780070222 0x1b4013821e800f 0x1c002800b803a)) (q (w 0x196c0338034800b 0x1e172808110b6 0x6cc12d400d837e 0x1d34172808110b6) (w 0x2d43978015047e 0xa0c04a829a801f 0x762638004802b 0x189c0a5864701b5))) (q (q (w 0x2c42013c3630bc6 0x2d9c58840298216 0x141f680ab04de 0x2b4014402d8e5e) (w 0x1426181a906b2 0x14397802d0362 0xb60d380048053 0x12018c1b10009)) (q (w 0x136c002403389c2 0xee5678004806b 0x1201ec2670009 0x2364002404184e2) (w 0x1662ce8004808b 0x1202dc2410009 0x3cc002405d8a12 0x1862fc800480bf)))) (q (q (q (w 0x12031c4c30009 0x18bc002406788fe 0x1b6285800480d3 0x12039c5890009) (w 0x109c002407786ba 0x1fe24a800480fb 0x12043c7c10009 0xf44002405580aa)) (q (w 0x22e22980048113 0x12046c33b0009 0x6bc00240918346 0x2560ba80048127) (w 0x12037c06f0009 0x7407a40058096 0x19c0378032803b 0x1e02025c06d00c6))) (q (q (w 0x1da2033c0190016 0x1e0403382db046a 0x12a00cc0290032 0x11ec00c40298786) (w 0x12e00f81248033 0x1a2033c0630b89 0x4c0f1406f839e 0x4e0d081fd011a)) (q (w 0x98a046c0190f79 0x5ac0598569028a 0x7435283c3012e 0x3440ed831d001e) (w 0x1cbc00180130a5a 0x1de03180768027 0x25e13e820f1385 0xca41de80cb019d)))))) (q (q (q (q (q (w 0x1a9407780b500f6 0xb6c17a4097812e 0x6cc15682b1025a 0x9642b0854b00d2) (w 0x25c034c27d0166 0xc068801d0786 0x76c0cd831d0e5e 0x74c03740038026)) (q (w 0x3c05d86a48027 0x72007c72f0f96 0xf0c1d1401d83b6 0xd9c27e854b01a2) (w 0x18c007801d06da 0x1d34046800300da 0x3e01c80648007 0x122a00ec0b50135))) (q (q (w 0x9a01cc45b007a 0xac4d482f705c6 0x118404d40278786 0x74c0078a468057) (w 0x14c02480810372 0xaa007c0b50416 0x1f2c07686a5016a 0x1e3434180190f7a)) (q (w 0x2409f810c8057 0xd6c4a280af0072 0x74c00c87bd00ce 0x23c003800f0372) (w 0x2d4015874711fe 0x1f2c07686a500ba 0x1bb400c87bd00b6 0xba003c78d0d06)))) (q (q (q (w 0x13fc2e8854b0286 0x77403a81b31276 0x95420a80151386 0x1743f780070322) (w 0x9f40cd806306da 0x1a0c00c87bd0e5e 0x1a92003c6ed0f1a 0x1fbc0138009803a)) (q (w 0x3b4004400f88c2 0x1e343418461001e 0x32004c0190f7a 0x1ef43c680090e8e) (w 0x14c430b40098032 0xe8c03a800d8376 0xf0c12a8415022e 0x64400a89c30fde))) (q (q (w 0x1bb4003879d0012 0x9f43de86830f1a 0x1d3400180190e5e 0xc4010400380ae) (w 0x1e02001c003000f 0x2600180190002 0x1a2007c2db0ea1 0x941e18035041a)) (q (w 0x24403680770ede 0x1c5c33d87350336 0x18200ec0190002 0x86049808b116a) (w 0x45c06e853102d1 0x1d40dd85c30586 0x6440f58415002a 0x16c3ba80ed0042))))) (q (q (q (q (w 0x1cd43d4836d00ba 0x64012867b0eda 0x342b440218dae 0x10541d1801500ea) (w 0xf0c042819103d6 0x1b5c01280210ede 0x1db439a87a9003a 0x6400087170cf6)) (q (w 0x17a004c0030012 0x36004806d005a 0x1bb401280510035 0xc3c080190012) (w 0x3340234015801a 0x6402a802502fe 0x3400187810012 0x1543b7400d802a))) (q (q (w 0xa8c1ec8900802b 0x12ac348829109ee 0xa400a803705b2 0xcc19e80910f52) (w 0x18c012802d00da 0x10411440158032 0x254043801703d2 0x5e03180930356)) (q (w 0x1dbc1e1806b0ad1 0x1b5c00b81eb00aa 0x2400680150efa 0x80c52f401b8006) (w 0x1d544a188990162 0xb6415580550b2a 0x1ea400d803702fe 0x240128015002e)))) (q (q (q (w 0xe00c8003001a 0x100c2d740098fe6 0x16aa006c0090006 0x24006803b0406) (w 0x12408c40038006 0xfc19680830102 0x2600182350026 0x8d400480ef0e5d)) (q (w 0x3600c80f88013 0x24009c0fb0e5d 0x82c03c81f48013 0x284100808f0206) (w 0xe4c3b4885d00f6 0x2c3a686ed0322 0x1cbc00480030022 0x15c003872f01f6))) (q (q (w 0x1e06184a68007 0x34004c01f0005 0x14021807c8017 0x360048012800b) (w 0xc00682330015 0xb3c12980588017 0x18c149822501d6 0x1fc006c00f0032)) (q (w 0x1b5a007c00b0006 0x9404280710112 0x7e400c800f029e 0x2438b80030016) (w 0x3e00c800b0046 0x112008c07f0015 0x10140b286b9000e 0x32003c7170002))))))) (q (q (w 0x1c00880030002 0x64005800f0012 0x1e001800f009e 0x1b5c3b781eb0801) (w 0x2401280110002 0x14003800b0032 0x2c3608003001e 0x132000c003135e)) (q (w 0x1600180010096 0x1dfc01b856f0d45 0x6400087bb0012 0x1cc0018005051e) (w 0x1aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h44 h52 h58 h62 h63 h64 h66 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z1047 u5 5),(R Z2164 u122 122),Z3505⟩,⟨(R u71 Z368 71),(R u57 Z1244 57),Z2371,(R Z3931 u120 120)⟩,⟨(R (R Z621 u5 5) u14 14),Z1584,(R Z2644 u123 123),Z4008⟩,⟨(R u1 Z827 1),Z1866,(R u121 Z2943 121),(R Z4077 u62 62)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1129,Z2250,Z3635⟩,⟨(R u66 Z480 66),(R (R Z1338 u92 92) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3956 u120 120)⟩,⟨(R Z704 u94 94),(R u30 Z1609 30),(R u37 Z2703 37),Z4025⟩,⟨(R u66 Z902 66),(R u37 Z1913 37),(R u57 Z3123 57),Z4115⟩⟩,⟨⟨Z186,(R u71 Z1174 71),Z2266,Z3745⟩,⟨Z509,Z1447,Z2511,(R Z3973 u14 14)⟩,⟨Z758,Z1726,Z2798,Z4042⟩,⟨Z928,Z2025,Z3320,Z4140⟩⟩,⟨⟨(R u71 Z330 71),Z1202,Z2329,Z3824⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R u30 (R Z1525 u14 14) 30) u62 62),(R Z2591 u122 122),Z3991⟩,⟨Z795,Z1788,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4059⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u57 Z2076 57),Z3388,(R Z4156 u62 62)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1076,(R Z2169 u122 122),Z3550⟩,⟨(R u1 Z389 1),(R u57 Z1251 57),Z2375,Z3940⟩,⟨Z635,Z1589,Z2676,Z4012⟩,⟨Z866,Z1870,(R u57 Z3002 57),Z4091⟩⟩,⟨⟨Z160,(R u7 Z1143 7),Z2254,Z3647⟩,⟨(R u66 Z484 66),Z1358,(R (R Z2482 u111 111) u128 128),(R Z3960 u14 14)⟩,⟨(R u7 Z716 7),(R (R Z1653 u92 92) u94 94),(R u37 Z2714 37),Z4029⟩,⟨(R u66 Z906 66),(R u101 Z1936 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4127⟩⟩,⟨⟨(R u66 Z285 66),Z1184,Z2270,Z3754⟩,⟨Z525,Z1485,Z2547,(R Z3977 u14 14)⟩,⟨Z775,(R Z1737 u2 2),(R (R Z2803 u117 117) u120 120),(R Z4046 u120 120)⟩,⟨Z940,Z2031,Z3324,Z4144⟩⟩,⟨⟨(R u7 Z339 7),Z1209,(R (R Z2354 u14 14) u62 62),Z3868⟩,⟨Z573,Z1555,Z2607,(R Z3995 u120 120)⟩,⟨Z799,(R (R Z1814 u67 67) u97 97),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4063 u62 62)⟩,⟨Z999,(R u121 Z2102 121),Z3417,(R Z4160 u62 62)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1103,(R (R Z2191 u44 44) u171 171),Z3602⟩,⟨Z443,(R u121 Z1268 121),Z2389,Z3944⟩,⟨Z679,Z1594,Z2683,(R Z4016 u63 63)⟩,⟨Z875,(R u37 (R Z1888 u5 5) 37),(R u57 Z3015 57),Z4105⟩⟩,⟨⟨(R Z164 u2 2),(R u71 Z1158 71),Z2258,Z3665⟩,⟨Z494,(R (R Z1365 u28 28) u155 155),(R Z2487 u128 128),(R Z3964 u14 14)⟩,⟨(R u7 Z725 7),(R (R Z1657 u92 92) u128 128),Z2757,(R Z4033 u63 63)⟩,⟨(R u66 Z910 66),(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4132⟩⟩,⟨⟨(R u66 Z291 66),Z1193,Z2276,Z3810⟩,⟨(R (R Z540 u67 67) u73 73),(R (R Z1496 u94 94) u125 125),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3981⟩,⟨(R Z779 u14 14),(R u66 Z1753 66),Z2813,Z4050⟩,⟨Z952,Z2052,Z3351,Z4148⟩⟩,⟨⟨(R u7 Z343 7),Z1220,Z2361,Z3899⟩,⟨(R Z593 u92 92),Z1564,(R (R Z2619 u52 52) u179 179),Z3999⟩,⟨Z803,Z1825,(R u57 Z2922 57),Z4069⟩,⟨(R Z1018 u92 92),Z2124,Z3430,(R (R Z4164 u63 63) u120 120)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z1123 u94 94),(R (R Z2219 u111 111) u123 123),Z3611⟩,⟨(R (R Z461 u2 2) u14 14),(R u30 Z1305 30),Z2439,Z3951⟩,⟨Z700,Z1600,Z2693,Z4020⟩,⟨(R Z885 u2 2),(R u37 Z1907 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4110 u120 120)⟩⟩,⟨⟨(R u66 Z181 66),(R u71 Z1167 71),Z2262,Z3690⟩,⟨Z500,(R (R Z1390 u92 92) u123 123),(R u57 Z2497 57),(R Z3969 u14 14)⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1677 1) 37),Z2769,Z4038⟩,⟨Z921,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4136 u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z1198,(R u101 Z2307 101),Z3817⟩,⟨Z547,(R u30 Z1502 30),Z2579,Z3985⟩,⟨Z788,(R u66 Z1758 66),(R (R Z2856 u117 117) u120 120),Z4055⟩,⟨(R (R Z969 u67 67) u81 81),Z2064,Z3382,(R Z4152 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1233 u120 120),Z2367,Z3907⟩,⟨(R Z597 u92 92),Z1580,Z2636,Z4003⟩,⟨(R u1 Z814 1),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2927 57),Z4073⟩,⟨(R Z1022 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3495,(R Z1022 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1051,(R Z2166 u122 122),Z3506⟩,⟨(R u71 Z369 71),(R u57 Z1245 57),Z2372,(R Z3935 u62 62)⟩,⟨(R (R Z623 u5 5) u14 14),Z1585,(R Z2645 u123 123),Z4009⟩,⟨(R Z833 u145 145),Z1867,(R u121 Z2944 121),(R Z4078 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1135 7),Z2251,Z3641⟩,⟨(R u66 Z481 66),(R (R Z1339 u94 94) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3957⟩,⟨Z705,Z1614,(R u37 Z2706 37),Z4026⟩,⟨Z903,(R u101 Z1932 101),(R u57 Z3124 57),Z4118⟩⟩,⟨⟨Z187,(R u71 Z1175 71),Z2267,Z3746⟩,⟨Z512,(R u30 Z1448 30),(R u121 Z2516 121),(R Z3974 u14 14)⟩,⟨Z764,Z1729,Z2799,Z4043⟩,⟨Z932,Z2028,Z3321,Z4141⟩⟩,⟨⟨(R u71 Z331 71),Z1203,Z2330,Z3825⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R u30 (R Z1526 u14 14) 30) u62 62),(R Z2592 u122 122),Z3992⟩,⟨Z796,Z1791,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4060⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u57 Z2080 57),Z3390,(R Z4157 u63 63)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u30 Z1087 30),Z2170,Z3598⟩,⟨(R u1 Z392 1),(R u57 Z1253 57),Z2376,Z3941⟩,⟨(R (R Z646 u69 69) u73 73),Z1590,Z2677,(R Z4013 u120 120)⟩,⟨Z868,(R u37 Z1875 37),(R u57 Z3003 57),(R Z4095 u120 120)⟩⟩,⟨⟨Z161,(R u7 Z1145 7),Z2255,Z3651⟩,⟨Z485,(R (R Z1362 u28 28) u155 155),(R (R Z2484 u111 111) u128 128),(R Z3961 u14 14)⟩,⟨(R u7 Z720 7),(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2722 u181 181),(R Z4030 u120 120)⟩,⟨(R u66 Z907 66),(R u101 Z1937 101),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),(R Z4128 u62 62)⟩⟩,⟨⟨Z287,Z1186,Z2271,Z3756⟩,⟨Z526,Z1487,Z2551,(R (R Z3978 u14 14) u62 62)⟩,⟨Z776,Z1750,Z2806,Z4047⟩,⟨Z943,Z2033,Z3325,(R Z4145 u62 62)⟩⟩,⟨⟨(R u7 Z340 7),Z1210,Z2356,Z3870⟩,⟨Z577,Z1556,(R (R Z2615 u52 52) u179 179),Z3996⟩,⟨Z800,(R (R Z1817 u67 67) u97 97),(R u57 Z2919 57),(R Z4064 u63 63)⟩,⟨Z1008,(R (R Z2112 u73 73) u97 97),Z3424,(R Z4161 u63 63)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1106,(R (R Z2193 u44 44) u171 171),Z3603⟩,⟨Z444,(R u121 Z1274 121),(R Z2408 u63 63),Z3945⟩,⟨Z682,Z1595,Z2687,Z4017⟩,⟨Z877,(R u101 Z1891 101),Z3052,Z4106⟩⟩,⟨⟨(R u66 Z178 66),(R u71 Z1161 71),Z2259,Z3666⟩,⟨Z496,(R (R Z1366 u28 28) u155 155),Z2488,(R Z3965 u14 14)⟩,⟨(R u71 Z733 71),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2760,Z4034⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4133⟩⟩,⟨⟨Z293,Z1194,(R u37 Z2278 37),Z3811⟩,⟨(R (R Z541 u67 67) u73 73),(R (R Z1497 u94 94) u125 125),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3982⟩,⟨(R Z782 u14 14),(R u66 Z1754 66),(R Z2832 u63 63),Z4051⟩,⟨Z961,Z2055,Z3352,(R Z4149 u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z1222,Z2362,Z3901⟩,⟨Z594,Z1565,Z2624,Z4000⟩,⟨Z804,Z1831,(R u57 Z2923 57),Z4070⟩,⟨Z1019,Z2126,Z3443,(R Z4165 u62 62)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R Z1126 u94 94),(R Z2220 u123 123),Z3613⟩,⟨(R u66 Z477 66),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2444,Z3952⟩,⟨(R Z701 u94 94),Z1605,(R Z2694 u120 120),Z4022⟩,⟨(R Z887 u2 2),(R u37 Z1908 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4111⟩⟩,⟨⟨(R u66 Z182 66),(R u71 Z1169 71),Z2263,Z3691⟩,⟨Z503,(R (R Z1391 u92 92) u123 123),(R u57 Z2499 57),(R Z3970 u14 14)⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1678 1) 37),(R Z2778 u62 62),Z4039⟩,⟨Z922,(R u101 (R u71 Z1997 71) 101),Z3317,Z4137⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1199,(R u101 Z2311 101),Z3818⟩,⟨Z548,(R u30 Z1505 30),(R Z2588 u122 122),Z3987⟩,⟨Z790,Z1765,Z2863,Z4056⟩,⟨Z970,(R u57 Z2067 57),Z3384,Z4153⟩⟩,⟨⟨(R u71 Z365 71),Z1235,Z2368,Z3909⟩,⟨(R Z598 u92 92),Z1581,Z2639,Z4005⟩,⟨(R u1 Z817 1),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2928 57),Z4074⟩,⟨Z1023,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3496,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z1072 u69 69) u81 81) u117 117),(R Z2167 u122 122),Z3519⟩,⟨(R u71 Z370 71),(R u57 Z1248 57),Z2373,(R Z3937 u63 63)⟩,⟨Z628,Z1586,(R Z2646 u123 123),Z4010⟩,⟨Z864,Z1868,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4085⟩⟩,⟨⟨Z141,(R u7 Z1137 7),Z2252,Z3644⟩,⟨Z482,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3958 u62 62)⟩,⟨(R u7 Z710 7),(R u30 Z1620 30),(R u37 Z2708 37),Z4027⟩,⟨(R u66 Z904 66),(R u101 Z1933 101),(R (R Z3129 u62 62) u63 63),(R Z4124 u120 120)⟩⟩,⟨⟨Z247,Z1182,Z2268,Z3752⟩,⟨Z515,(R u30 Z1451 30),(R (R (R Z2537 u81 81) u97 97) u117 117),(R Z3975 u14 14)⟩,⟨Z765,(R Z1734 u2 2),(R (R Z2800 u117 117) u120 120),Z4044⟩,⟨Z935,Z2029,Z3322,Z4142⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1205,Z2340,Z3854⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1553,(R Z2593 u122 122),Z3993⟩,⟨Z797,Z1799,(R (R Z2882 u52 52) u184 184),(R Z4061 u120 120)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 Z2093 121),Z3413,(R Z4158 u120 120)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u30 Z1091 30),Z2188,Z3599⟩,⟨(R Z410 u137 137),(R u57 Z1254 57),Z2377,Z3942⟩,⟨(R (R Z647 u69 69) u73 73),Z1591,Z2681,Z4014⟩,⟨Z871,(R u37 Z1876 37),(R u57 Z3013 57),(R Z4099 u62 62)⟩⟩,⟨⟨(R Z162 u2 2),(R u7 Z1148 7),Z2256,Z3661⟩,⟨(R u66 Z486 66),(R (R Z1363 u28 28) u155 155),(R (R Z2485 u111 111) u128 128),(R Z3962 u14 14)⟩,⟨(R u7 Z722 7),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2753,Z4031⟩,⟨Z908,(R u101 Z1939 101),(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z4129 u62 62)⟩⟩,⟨⟨Z289,Z1189,Z2274,Z3757⟩,⟨Z529,Z1490,Z2560,(R (R Z3979 u14 14) u63 63)⟩,⟨Z777,(R u66 Z1751 66),Z2807,(R Z4048 u62 62)⟩,⟨Z948,Z2034,Z3327,(R Z4146 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),Z1213,Z2358,Z3895⟩,⟨Z579,Z1558,(R (R Z2616 u52 52) u179 179),(R Z3997 u62 62)⟩,⟨Z801,Z1818,(R u57 Z2920 57),Z4065⟩,⟨Z1012,Z2117,Z3425,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1109,(R (R Z2194 u44 44) u171 171),Z3604⟩,⟨Z450,Z1288,Z2435,Z3946⟩,⟨Z683,Z1597,Z2688,Z4018⟩,⟨Z879,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4107⟩⟩,⟨⟨(R u66 Z179 66),(R u71 Z1163 71),Z2260,Z3670⟩,⟨Z497,Z1384,(R u57 Z2490 57),(R Z3966 u14 14)⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),Z2765,Z4035⟩,⟨Z918,(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4134⟩⟩,⟨⟨(R u7 Z304 7),Z1195,(R u37 Z2290 37),Z3813⟩,⟨(R (R Z545 u67 67) u73 73),(R (R Z1498 u94 94) u125 125),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3983⟩,⟨Z785,(R u66 Z1756 66),Z2850,Z4053⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2058 u120 120),Z3353,Z4150⟩⟩,⟨⟨(R Z360 u136 136),Z1225,Z2365,Z3903⟩,⟨(R Z595 u92 92),(R Z1577 u63 63),Z2626,Z4001⟩,⟨Z806,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2924 57),Z4071⟩,⟨(R Z1020 u92 92),Z2135,Z3469,(R Z4166 u63 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1127 u94 94),(R (R Z2221 u111 111) u123 123),Z3632⟩,⟨Z478,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2450,Z3954⟩,⟨(R Z702 u94 94),Z1606,(R Z2696 u120 120),Z4023⟩,⟨(R Z889 u2 2),(R u37 Z1910 37),(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z4112 u62 62)⟩⟩,⟨⟨(R u66 Z183 66),(R u71 Z1171 71),Z2264,Z3696⟩,⟨Z505,(R (R Z1392 u92 92) u123 123),(R u57 Z2503 57),(R Z3971 u14 14)⟩,⟨(R u71 Z748 71),Z1712,Z2796,Z4040⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),Z3318,(R Z4138 u62 62)⟩⟩,⟨⟨(R u71 Z320 71),Z1200,(R u101 Z2320 101),Z3821⟩,⟨Z551,(R u30 Z1511 30),(R Z2589 u122 122),Z3989⟩,⟨Z791,Z1773,Z2869,Z4057⟩,⟨Z971,(R u57 Z2070 57),Z3385,(R Z4154 u120 120)⟩⟩,⟨⟨(R u71 Z366 71),(R u57 Z1239 57),Z2369,Z3915⟩,⟨Z599,Z1582,(R Z2641 u123 123),Z4006⟩,⟨(R u1 Z821 1),Z1852,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4075 u120 120)⟩,⟨Z1028,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3500,Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R Z1075 u69 69) u81 81) u117 117),(R Z2168 u122 122),Z3545⟩,⟨Z386,(R u57 Z1250 57),Z2374,(R Z3939 u14 14)⟩,⟨Z629,Z1588,Z2675,Z4011⟩,⟨Z865,Z1869,(R u57 Z3001 57),Z4089⟩⟩,⟨⟨Z158,(R u7 Z1139 7),Z2253,Z3645⟩,⟨(R u66 Z483 66),Z1341,Z2472,(R Z3959 u63 63)⟩,⟨(R u7 Z713 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2712 37),Z4028⟩,⟨Z905,(R u101 Z1934 101),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4125 u120 120)⟩⟩,⟨⟨(R u66 Z284 66),Z1183,Z2269,Z3753⟩,⟨Z519,(R Z1473 u157 157),Z2541,(R (R Z3976 u14 14) u120 120)⟩,⟨Z768,(R Z1735 u2 2),(R (R Z2802 u117 117) u120 120),Z4045⟩,⟨Z938,Z2030,Z3323,(R Z4143 u120 120)⟩⟩,⟨⟨Z334,Z1206,(R (R Z2353 u14 14) u62 62),Z3866⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1554,Z2594,Z3994⟩,⟨Z798,(R (R Z1813 u67 67) u97 97),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4062⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u121 Z2096 121),Z3415,Z4159⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u30 Z1094 30),Z2189,Z3601⟩,⟨Z440,(R u121 Z1265 121),Z2383,Z3943⟩,⟨(R (R Z651 u69 69) u73 73),Z1592,Z2682,(R Z4015 u62 62)⟩,⟨Z873,(R u37 Z1885 37),(R u57 Z3014 57),(R Z4101 u63 63)⟩⟩,⟨⟨(R Z163 u2 2),(R u7 Z1149 7),Z2257,Z3663⟩,⟨Z493,(R (R Z1364 u28 28) u155 155),(R (R Z2486 u111 111) u128 128),(R Z3963 u14 14)⟩,⟨(R u7 Z723 7),(R (R Z1656 u94 94) u128 128),Z2754,(R Z4032 u62 62)⟩,⟨(R u66 Z909 66),Z1957,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4131 u63 63)⟩⟩,⟨⟨(R u66 Z290 66),Z1191,Z2275,Z3769⟩,⟨Z538,(R (R Z1495 u94 94) u125 125),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3980⟩,⟨Z778,Z1752,Z2810,(R Z4049 u63 63)⟩,⟨Z950,Z2050,Z3328,Z4147⟩⟩,⟨⟨(R u7 Z342 7),Z1219,Z2359,(R Z3897 u14 14)⟩,⟨Z581,Z1559,(R (R Z2618 u52 52) u179 179),(R Z3998 u63 63)⟩,⟨Z802,Z1819,(R u57 Z2921 57),Z4067⟩,⟨(R Z1017 u92 92),Z2122,Z3427,(R (R Z4163 u62 62) u120 120)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1121,(R (R Z2217 u111 111) u123 123),Z3610⟩,⟨Z456,(R u30 Z1294 30),Z2437,Z3948⟩,⟨(R Z699 u94 94),Z1598,Z2689,Z4019⟩,⟨Z882,(R u37 Z1906 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4108⟩⟩,⟨⟨(R u66 Z180 66),(R u71 Z1165 71),Z2261,Z3689⟩,⟨Z499,(R (R Z1389 u92 92) u123 123),(R u57 Z2493 57),(R Z3968 u14 14)⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),Z2766,Z4036⟩,⟨Z919,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4135⟩⟩,⟨⟨(R u7 Z311 7),Z1197,(R Z2299 u173 173),Z3814⟩,⟨Z546,(R u30 Z1501 30),Z2573,Z3984⟩,⟨Z787,(R u66 Z1757 66),(R (R Z2855 u117 117) u120 120),Z4054⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2060 u120 120),Z3359,(R Z4151 u62 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1231 u120 120),Z2366,Z3905⟩,⟨(R Z596 u92 92),(R Z1578 u63 63),Z2627,Z4002⟩,⟨Z809,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2926 57),Z4072⟩,⟨(R Z1021 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3488,(R (R Z4167 u62 62) u63 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1128 u94 94),(R (R Z2222 u111 111) u123 123),Z3633⟩,⟨Z479,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3955⟩,⟨(R Z703 u94 94),(R u30 Z1608 30),(R Z2698 u120 120),Z4024⟩,⟨Z901,(R u37 Z1911 37),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4113 u63 63)⟩⟩,⟨⟨Z184,(R u71 Z1172 71),Z2265,Z3743⟩,⟨Z506,(R Z1393 u123 123),(R u57 Z2506 57),(R Z3972 u14 14)⟩,⟨(R Z754 u111 111),Z1723,Z2797,Z4041⟩,⟨Z926,Z2011,Z3319,(R Z4139 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z1201,(R (R Z2325 u111 111) u125 125),Z3823⟩,⟨Z557,(R (R u30 (R Z1524 u14 14) 30) u62 62),Z2590,Z3990⟩,⟨Z794,Z1787,Z2875,Z4058⟩,⟨Z982,(R u57 Z2074 57),Z3386,Z4155⟩⟩,⟨⟨(R u71 Z367 71),(R u57 Z1242 57),Z2370,Z3925⟩,⟨Z618,Z1583,(R Z2642 u123 123),Z4007⟩,⟨(R u1 Z823 1),Z1861,(R u121 Z2942 121),Z4076⟩,⟨Z1041,Z2156,Z3501,Z1041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
