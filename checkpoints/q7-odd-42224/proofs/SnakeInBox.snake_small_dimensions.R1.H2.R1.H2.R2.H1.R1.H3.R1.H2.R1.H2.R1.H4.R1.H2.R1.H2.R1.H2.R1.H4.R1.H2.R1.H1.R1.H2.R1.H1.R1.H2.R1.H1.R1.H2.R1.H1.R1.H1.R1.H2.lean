import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (lf 55528357404677) (lf 1646665) (lf 495452590436827174)) (node (node (lf 1433745) (lf 13087637548) (lf 1433745) (lf 1433745)) (lf 11611185293) (lf 132506252353681) (lf 9372026984762366017742)) (node (node (lf 7822230220957683957892) (lf 117661166649416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416622741) (lf 6376104027) (lf 17114816731)) (node (lf 4228128799) (lf 8523341855) (lf 9371950412022486253726) (lf 3211535))) (node (node (node (lf 4630585349) (lf 1597575) (lf 4630585349) (lf 4630585349)) (lf 8412526040113556504708) (lf 1486246157188972620) (lf 7315742819)) (node (node (lf 10805715085) (lf 12080242740) (lf 10805715085) (lf 10805715085)) (lf 12819226795) (lf 1744981) (lf 1007667)) (node (node (lf 118209782161559) (lf 15436734566) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925158) (lf 68725718605909) (lf 69827176546366)) (node (lf 14966841503) (lf 4362584112) (lf 123709890961617) (lf 3178785))) (node (node (node (lf 1630343) (lf 105563317338136) (lf 1630343) (lf 1630343)) (lf 11208532105) (lf 7315497029) (lf 59930565189677)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 16174686381) (lf 9003002018649834406036) (lf 2056371)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 67074370453546) (lf 123709890928797) (lf 9445881518900173848766)) (node (lf 88521223381137) (lf 46734412161093) (lf 6913024035) (lf 3244351))) (node (node (node (lf 86321394720901) (lf 12886179904) (lf 86321394720901) (lf 86321394720901)) (lf 96218878664867) (lf 1712335) (lf 132507057627309)) (node (node (lf 99516071190675) (lf 16107700288) (lf 99516071190675) (lf 99516071190675)) (lf 417827) (lf 9076798001593970114710) (lf 16577781943)) (node (node (lf 120407194820755) (lf 16913399932) (lf 120407194820755) (lf 120407194820755)) (lf 138551351410844) (lf 69825364451415) (lf 3187075)) (node (lf 2886000675) (lf 125907840311429) (lf 59380406698020) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 11611185315) (lf 43985364631620) (lf 16175128805)) (node (node (lf 927837191354318982) (lf 116559775957036) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 5839167571) (lf 16175194349)) (node (node (lf 30238650343447) (lf 16107765832) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 6376087635) (lf 8389607532)) (node (lf 6375596059) (lf 106115691372719) (lf 53332689952801) (lf 3326223))) (node (node (node (lf 4630814725) (lf 14228185172) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 1925325) (lf 7449960491)) (node (node (lf 11879587985) (lf 123157382692916) (lf 11879587985) (lf 11879587985)) (lf 8781505959783715651750) (lf 51132995510293) (lf 67076786634802)) (node (node (lf 6715326495144419672198) (lf 16913129596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653868811560468630) (lf 68725718556749) (lf 141304358756543)) (node (lf 53330676293663) (lf 4362469408) (lf 123709622460577) (lf 3211559))) (node (node (node (lf 1188963496839159812) (lf 13892780056) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1515687) (lf 14832738501) (lf 59930162339885)) (node (node (lf 1220629) (lf 16107618358) (lf 1220629) (lf 1220629)) (lf 16174817457) (lf 1761367) (lf 9224480056518695862450)) (node (node (lf 119307280507017) (lf 125359358771296) (lf 119307280507017) (lf 119307280507017)) (lf 12953493677) (lf 139103053717709) (lf 141304359002305)) (node (lf 123705863938193) (lf 55530236715013) (lf 15772459235) (lf 3342661))) (node (node (node (lf 112710479126669) (lf 1695900) (lf 112710479126669) (lf 112710479126669)) (lf 128654538801323) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 117110136283283) (lf 1597519) (lf 117110136283283) (lf 117110136283283)) (lf 12148170899) (lf 123709622509769) (lf 8389615723)) (node (lf 10805813403) (lf 4362592303) (lf 105785658228184424664121374) (lf 3252619)) (node (lf 12013838499) (lf 8412634141899923931268) (lf 130307497681093) (lf 3293523)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 12148121765) (lf 114912455614661) (lf 1892553)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (lf 7449468971) (lf 5839151123) (lf 16175194289)) (node (node (lf 47832447049751) (lf 14228774996) (lf 47832447049751) (lf 47832447049751)) (lf 34088551759894) (lf 16846135515) (lf 17249050861)) (node (lf 10805829787) (lf 140200686117023) (lf 53332488618016) (lf 3277077))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (lf 12282290339) (lf 1925315) (lf 15906726115)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 1369121227842879504) (lf 50583239688212) (lf 2007251)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 12953526455) (lf 123709890978005) (lf 140204310388959)) (node (lf 53330676293649) (lf 141300197744817) (lf 9445746397716005126304) (lf 3195179))) (node (node (node (lf 10268778629) (lf 125354526933016) (lf 10268778629) (lf 10268778629)) (lf 1515697) (lf 14832738445) (lf 139104396091627)) (node (node (lf 29138736029701) (lf 109964048269376) (lf 29138736029701) (lf 29138736029701)) (lf 1466419) (lf 51682885648406) (lf 16443547861)) (node (node (lf 7969822190145161576596) (lf 139653010145376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16980123821) (lf 9298167940976811278492) (lf 141304224686305)) (node (lf 123708011454617) (lf 11953940561512800755716) (lf 15772442787) (lf 3162443))) (node (node (node (lf 918820095555379332) (lf 15302099044) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941055131685) (lf 12396576851988690042896) (lf 13503516619794991923246)) (node (node (lf 99516071190661) (lf 15302418532) (lf 99516071190661) (lf 99516071190661)) (lf 1482805) (lf 123709622493337) (lf 8523833435)) (node (lf 10537312397) (lf 35738356211743) (lf 140202833862871) (lf 3326211)) (node (lf 15235113123) (lf 56630687899719) (lf 9003074083391570215076) (lf 3277149)))) (node (node (node (node (lf 873787397950718084) (lf 11543830572) (lf 873787397950718084) (lf 873787397950718084)) (lf 15369412773) (lf 14564335817) (lf 1974473)) (node (node (lf 5436088337) (lf 100067638165556) (lf 5436088337) (lf 5436088337)) (lf 11879702699) (lf 14698586323) (lf 17248952497)) (node (node (lf 100615582834835) (lf 15034081376) (lf 100615582834835) (lf 100615582834835)) (lf 135802505322663) (lf 9224371956933029675162) (lf 2089087)) (node (lf 10671579287) (lf 1144019871287591070) (lf 123710025212065) (lf 3195163))) (node (node (node (lf 7231862348606289805445) (lf 10470227992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 5436448837) (lf 15772442795)) (node (node (lf 1812127763) (lf 109963377180726) (lf 1812127763) (lf 1812127763)) (lf 16174686383) (lf 119311307415701) (lf 2023635)) (node (node (lf 17593863946248) (lf 138552693194836) (lf 17593863946248) (lf 17593863946248)) (lf 106115288703129) (lf 121510733455517) (lf 9445881521099734106334)) (node (lf 123705863954589) (lf 1630403) (lf 6913040483) (lf 3178801))) (node (node (node (lf 13490069641) (lf 139648178307096) (lf 13490069641) (lf 13490069641)) (lf 3020251171) (lf 663631) (lf 139104396091621)) (node (node (lf 10182836929063844724740) (lf 117660629778496) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3557187603) (lf 8191327264458147414166) (lf 17114783975)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 16980025501) (lf 53332690034719) (lf 1157564759124345056)) (node (lf 1335331) (lf 125908377215173) (lf 59930162520101) (lf 3293515))) (node (node (node (lf 385055) (lf 17046929534) (lf 385055) (lf 385055)) (lf 59926672416805) (lf 132505178579089) (lf 140203907735727)) (node (node (lf 117108525670533) (lf 17047249022) (lf 117108525670533) (lf 117108525670533)) (lf 29140413874196) (lf 977398781112287384) (lf 17114833147)) (node (lf 8117288054694580748428) (lf 4228309039) (lf 140202699612319) (lf 3227913)) (node (lf 55528357404707) (lf 127008023060679) (lf 60480052543558) (lf 3277151))))) (node (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (lf 55528894275589) (lf 44535120453701) (lf 15503777959)) (node (node (lf 1302663) (lf 109962706092076) (lf 1302663) (lf 1302663)) (lf 8707655931444491223180) (lf 8265082710607389065360) (lf 8855513644349823500462)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 9002839869819446395028) (lf 6241869907) (lf 2072701)) (node (lf 6375612447) (lf 69823216672815) (lf 1843297) (lf 3244303))) (node (node (node (lf 2483134469) (lf 13422878792) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 1695949) (lf 7315742763)) (node (node (lf 14026940557) (lf 13893009460) (lf 14026940557) (lf 14026940557)) (lf 12819226791) (lf 51132995625029) (lf 811091)) (node (node (lf 100615985488019) (lf 1966159) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651925142) (lf 53332555767885) (lf 69827176415294)) (node (lf 1318945) (lf 4362584096) (lf 123709890961569) (lf 3244321))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (lf 1368229) (lf 7315628109) (lf 68726792478765)) (node (node (lf 12013723795) (lf 123157516910646) (lf 12013723795) (lf 12013723795)) (lf 132504104607917) (lf 9002984002601856041108) (lf 1859795)) (node (node (lf 88520954929289) (lf 16107880534) (lf 88520954929289) (lf 88520954929289)) (lf 67074370453530) (lf 139103322218701) (lf 9408965512754617893054)) (node (lf 106113677893785) (lf 55530505183301) (lf 7181459491) (lf 3350935))) (node (node (node (lf 95117487743109) (lf 1597596) (lf 95117487743109) (lf 95117487743109)) (lf 129204361732267) (lf 1695943) (lf 139104127590605)) (node (node (lf 117108257235091) (lf 138551351017536) (lf 117108257235091) (lf 117108257235091)) (lf 417811) (lf 123709622509781) (lf 16577650871)) (node (node (lf 86871888846994) (lf 17047617662) (lf 86871888846994) (lf 86871888846994)) (lf 138550546104476) (lf 52232909938719) (lf 3195139)) (node (lf 3422871587) (lf 125908377182341) (lf 55531914428452) (lf 3162451)))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 12148056227) (lf 40136872591368) (lf 1892581)) (node (node (lf 1187857) (lf 117659287601196) (lf 1187857) (lf 1187857)) (lf 4228259887) (lf 6107603027) (lf 132507192107217)) (node (node (lf 47830836387863) (lf 138551887888456) (lf 47830836387863) (lf 47830836387863)) (lf 34088551858214) (lf 8255168603) (lf 8389607516)) (node (lf 4228112407) (lf 106115691372703) (lf 53332622934096) (lf 3178773))) (node (node (node (lf 10000343173) (lf 14362402902) (lf 10000343173) (lf 10000343173)) (lf 1324087980348203042) (lf 1794255) (lf 7181459499)) (node (node (lf 14027071633) (lf 125356405981236) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 50583239802948) (lf 2023669)) (node (node (lf 7895918115861830975622) (lf 17046683727) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719541) (lf 12839366271999406669900) (lf 140204578824415)) (node (lf 35736342700049) (lf 12953575601) (lf 9445746397716005191888) (lf 3227943))) (node (node (node (lf 1188989885118226436) (lf 116558433779736) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1368201) (lf 15906480325) (lf 68726792233005)) (node (node (lf 29138736029715) (lf 138550679928886) (lf 29138736029715) (lf 29138736029715)) (lf 16174686353) (lf 52232641470487) (lf 16980549861)) (node (node (lf 88520954912905) (lf 126458870415456) (lf 88520954912905) (lf 88520954912905)) (lf 12953493661) (lf 121510330736797) (lf 141304358904033)) (node (lf 123708011454621) (lf 55531042086981) (lf 15369789603) (lf 3211591))) (node (node (node (lf 112711552868493) (lf 14228357204) (lf 112711552868493) (lf 112711552868493)) (lf 128654404575394) (lf 53331750395977) (lf 1957999)) (node (node (lf 86321931657349) (lf 14228676692) (lf 86321931657349) (lf 86321931657349)) (lf 12282388643) (lf 123709622509721) (lf 8389615707)) (node (lf 14832345243) (lf 4362592287) (lf 105785658223678075989245982) (lf 3260675)) (node (lf 15235063971) (lf 8412670170696942895236) (lf 125909316706469) (lf 3178845)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 11611185285) (lf 13490512009) (lf 16175112393)) (node (node (lf 3288473609) (lf 16107536428) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 6107586579) (lf 17248952557)) (node (node (lf 10256632915856673923090) (lf 14362001487) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 105015642841255) (lf 14967070931) (lf 17249050845)) (node (lf 10805829783) (lf 140200551833775) (lf 123710025212121) (lf 3211543))) (node (node (node (lf 11074183301) (lf 1966215) (lf 11074183301) (lf 11074183301)) (lf 12282355879) (lf 1925339) (lf 16040943843)) (node (node (lf 1812111379) (lf 139650057355316) (lf 1812111379) (lf 1812111379)) (lf 11879702701) (lf 121510599237843) (lf 2007219)) (node (node (lf 18143619751945) (lf 125358553464916) (lf 18143619751945) (lf 18143619751945)) (lf 106115288719513) (lf 139103322218715) (lf 140204310388927)) (node (lf 10625756950164884619280) (lf 17248559281) (lf 9445746397715736690848) (lf 3260715))) (node (node (node (lf 110511187370117) (lf 126454038577176) (lf 110511187370117) (lf 110511187370117)) (lf 1450121) (lf 15906480269) (lf 132507057873069)) (node (node (lf 46730922074117) (lf 12885549120) (lf 46730922074117) (lf 46730922074117)) (lf 3691421747) (lf 47834259308566) (lf 16443547829)) (node (node (lf 7969822186296669536392) (lf 126459138850916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980123805) (lf 1826911) (lf 141304224686273)) (node (lf 123708011454609) (lf 11953940565911115702276) (lf 8634112179769926238370) (lf 3195211))) (node (node (node (lf 918828891648401540) (lf 15436316774) (lf 918828891648401540) (lf 918828891648401540)) (lf 59926672416811) (lf 12396644407632502292496) (lf 13503584176538449985582)) (node (node (lf 117108257235077) (lf 15436636262) (lf 117108257235077) (lf 117108257235077)) (lf 29140480991253) (lf 119311307448473) (lf 1040507)) (node (lf 121506572181645) (lf 69823350956087) (lf 123710025162911) (lf 3350935)) (node (lf 8338730055520019054755) (lf 1468220762757857351) (lf 1892455) (lf 3342685)))) (node (node (node (node (lf 1089541) (lf 12080701492) (lf 1089541) (lf 1089541)) (lf 15369281669) (lf 7969930299079227113608) (lf 131956832239816)) (node (node (lf 5436219409) (lf 105565196386356) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 14295916691) (lf 9445818464107209818288)) (node (node (lf 118207768879251) (lf 15301640271) (lf 118207768879251) (lf 118207768879251)) (lf 135802505322647) (lf 1810525) (lf 69827243663423)) (node (lf 12819095707) (lf 1581121) (lf 123710025179345) (lf 3244315))) (node (node (node (lf 1122439) (lf 94568200896536) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 6241787981) (lf 9224444023324234498218)) (node (node (lf 3422740499) (lf 12214460470) (lf 3422740499) (lf 3422740499)) (lf 132504104607919) (lf 121510330671253) (lf 2023603)) (node (node (lf 17593863929864) (lf 139652204838996) (lf 17593863929864) (lf 17593863929864)) (lf 12416622745) (lf 139103053766813) (lf 9445881521099734106302)) (node (lf 106113677910169) (lf 1728707) (lf 7181475939) (lf 3244337))) (node (node (node (lf 13490135177) (lf 11544002604) (lf 13490135177) (lf 13490135177)) (lf 7181017131) (lf 647239) (lf 132507057823949)) (node (node (lf 10182981044251920580612) (lf 123158187999296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 450611) (lf 9076798002144061571222) (lf 17114783959)) (node (node (lf 6107127827) (lf 16108011622) (lf 6107127827) (lf 6107127827)) (lf 16979959965) (lf 69825498701911) (lf 1157564758318907584)) (node (lf 2617548835) (lf 117111478853765) (lf 55531981545509) (lf 3342667))) (node (node (node (lf 1216014783430770704) (lf 98967589650476) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 486415151055323172) (lf 132506252353737) (lf 140203773485287)) (node (node (lf 117110136348821) (lf 13422420040) (lf 117110136348821) (lf 117110136348821)) (lf 29140413874196) (lf 1008925627905540248) (lf 16980599019)) (node (lf 1302559) (lf 4228309023) (lf 140202699579551) (lf 3178765)) (node (lf 55528894275619) (lf 7896134315035445444742) (lf 60480052543526) (lf 3318163))))) (node (node (node (node (node (lf 141839281831940) (lf 3211631) (lf 141839281831940) (lf 141839281831940)) (lf 10773132750418740527108) (lf 40136939708425) (lf 131407143297191)) (node (node (lf 1433735) (lf 11543371820) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 8855446076609906966672) (lf 9372026984762365821102)) (node (node (lf 30238247673875) (lf 125357748158536) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 8255152219) (lf 68727732019293)) (node (lf 2080595991) (lf 69823216672799) (lf 53332690051153) (lf 3260687))) (node (node (node (lf 2483200005) (lf 1105999) (lf 2483200005) (lf 2483200005)) (lf 30239724199971) (lf 1679555) (lf 7449960547)) (node (node (lf 10805715081) (lf 116560312827956) (lf 10805715081) (lf 10805715081)) (lf 16040452263) (lf 51132995624981) (lf 811059)) (node (node (lf 118209782145171) (lf 1966287) (lf 118209782145171) (lf 118209782145171)) (lf 9076626847213796245654) (lf 68725987057749) (lf 69826371108926)) (node (lf 35736342749209) (lf 35738289045536) (lf 141302345474257) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 109961363914776) (lf 40133852209157) (lf 40133852209157)) (lf 11879637129) (lf 14027432133) (lf 68726792429645)) (node (node (lf 14161207443) (lf 125356540198966) (lf 14161207443) (lf 14161207443)) (lf 132503030833297) (lf 9003002017000365523092) (lf 1859763)) (node (node (lf 101715631349911) (lf 138552827412566) (lf 101715631349911) (lf 101715631349911)) (lf 67074370387994) (lf 123709890863261) (lf 141304359002353)) (node (lf 123705863938201) (lf 55531042054213) (lf 13060772241828668530722) (lf 3178821))) (node (node (node (lf 112709673787525) (lf 13423050824) (lf 112709673787525) (lf 112709673787525)) (lf 129204361715875) (lf 1827023) (lf 139104127590573)) (node (node (lf 99516339626131) (lf 139650862661696) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 119311441764553) (lf 2056315)) (node (node (lf 119857371906203) (lf 139654889193596) (lf 119857371906203) (lf 119857371906203)) (lf 1564735) (lf 69825364418591) (lf 3219847)) (node (lf 6644129827) (lf 8412670172896167502018) (lf 59380406452260) (lf 3195219)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 15369281699) (lf 43985364631560) (lf 16175128777)) (node (node (lf 2214731789) (lf 123156845821996) (lf 2214731789) (lf 2214731789)) (lf 7449485359) (lf 5704933395) (lf 17248952559)) (node (node (lf 47832447000599) (lf 139651399532616) (lf 47832447000599) (lf 47832447000599)) (lf 34088551858198) (lf 6376087579) (lf 68727664902236)) (node (lf 6375596055) (lf 140200686117047) (lf 53332622934048) (lf 3195157))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (lf 1324114368627269666) (lf 1925327) (lf 4501501009324950700074)) (node (node (lf 7674638256168252833928) (lf 126455917625396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 50583239802900) (lf 2056437)) (node (node (lf 7896026205551422750854) (lf 17047347326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639157) (lf 12839492374438441861196) (lf 140204578824383)) (node (lf 53328528744465) (lf 12953575585) (lf 8302034753247350751392) (lf 3309863))) (node (node (node (lf 84122371432581) (lf 117657945423896) (lf 84122371432581) (lf 84122371432581)) (lf 1450149) (lf 13758931085) (lf 13429720636300764741676)) (node (node (lf 46730922074131) (lf 139650191573046) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607889) (lf 52232641372183) (lf 16980549845)) (node (node (lf 6789122479188201341064) (lf 16107962464) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16980123829) (lf 139103053717661) (lf 141304358904001)) (node (lf 106113677861009) (lf 55531042021381) (lf 15772475619) (lf 3227975))) (node (node (node (lf 95118293049477) (lf 14362574934) (lf 95118293049477) (lf 95118293049477)) (lf 128654538793122) (lf 53331750395921) (lf 69826438324327)) (node (node (lf 99516339658901) (lf 14362894422) (lf 99516339658901) (lf 99516339658901)) (lf 12282388627) (lf 119311441666201) (lf 1024123)) (node (lf 10805813397) (lf 8523358271) (lf 123710025195735) (lf 3285391)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 16443613413) (lf 3195229)))) (node (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (lf 15369347237) (lf 14027399365) (lf 1974501)) (node (node (lf 5435957257) (lf 138550008840236) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 12470404365078758055954) (lf 16175177937)) (node (node (lf 10256777031044749778962) (lf 14362992726) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 100617327796375) (lf 16846151899) (lf 16980484317)) (node (lf 12819112095) (lf 140200551833759) (lf 123710025212113) (lf 3227927))) (node (node (node (lf 13221666949) (lf 16912539772) (lf 13221666949) (lf 13221666949)) (lf 15503581351) (lf 1053962173398220994) (lf 16846282987)) (node (node (lf 3422724115) (lf 105565330604086) (lf 3422724115) (lf 3422724115)) (lf 132503030849709) (lf 121510330785941) (lf 2056439)) (node (node (lf 17593863946260) (lf 126458065109076) (lf 17593863946260) (lf 17593863946260)) (lf 12416639129) (lf 123709890977949) (lf 140204310257855)) (node (lf 88521357631641) (lf 9445602264933327044768) (lf 9445746396616225063072) (lf 3309867))) (node (node (node (lf 10268844169) (lf 16107372568) (lf 10268844169) (lf 10268844169)) (lf 828759099600830600) (lf 8707854109071898083468) (lf 139104127639781)) (node (node (lf 46732801155093) (lf 13893107776) (lf 46732801155093) (lf 46732801155093)) (lf 434227) (lf 51682885550102) (lf 16443416757)) (node (node (lf 7969822190145161576584) (lf 16107995236) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148121757) (lf 53332690034775) (lf 141304224555201)) (node (lf 7084274890716363292816) (lf 117111747322053) (lf 1876069) (lf 3244363))) (node (node (node (lf 918828892453707908) (lf 1966236) (lf 918828892453707908) (lf 918828892453707908)) (lf 24741897609229) (lf 123709085556937) (lf 140203907735787)) (node (node (lf 117110136316053) (lf 1966275) (lf 117110136316053) (lf 117110136316053)) (lf 3557179428) (lf 123709622395033) (lf 1007723)) (node (lf 14832345237) (lf 69823350956079) (lf 140202833862815) (lf 3178761)) (node (lf 1351717) (lf 1468229558850879559) (lf 61029808365639) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 12214919222) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 876623) (lf 1925227)) (node (node (lf 2951695242168969035784) (lf 13087703092) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040468655) (lf 14698602707) (lf 1007715)) (node (node (lf 100615985504407) (lf 15302516836) (lf 100615985504407) (lf 100615985504407)) (lf 135801968320663) (lf 53332555817045) (lf 69826438225983)) (node (lf 14966579355) (lf 35738356162593) (lf 123710025179297) (lf 3277083))) (node (node (node (lf 1237127) (lf 98966247473176) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 7315529805) (lf 1941613)) (node (node (lf 5570224147) (lf 13893025846) (lf 5570224147) (lf 5570224147)) (lf 12953460909) (lf 9003002018649834406084) (lf 2056419)) (node (node (lf 88520954929301) (lf 123159664394326) (lf 88520954929301) (lf 88520954929301)) (lf 12953526425) (lf 123709890928845) (lf 9445881521099733975230)) (node (lf 123705863954585) (lf 1859779) (lf 6778806307) (lf 3309873))) (node (node (node (lf 7379382255801213173892) (lf 12080873524) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7181000739) (lf 778319) (lf 139104396091597)) (node (node (lf 10182981059645083369476) (lf 125357211287616) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 3691405347) (lf 9076770979996205891734) (lf 17114783927)) (node (node (lf 1270064574955216914) (lf 138553901154406) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 105565197271196) (lf 53332690001951) (lf 1157563658807279808)) (node (lf 2885984291) (lf 125908377247941) (lf 59930162274341) (lf 3178833))) (node (node (node (lf 1187975) (lf 100067101294636) (lf 1187975) (lf 1187975)) (lf 486415151055323148) (lf 123709085524113) (lf 140203773485231)) (node (node (lf 117110136283269) (lf 13893173320) (lf 117110136283269) (lf 117110136283269)) (lf 3557064724) (lf 1008925627771322520) (lf 16980599003)) (node (lf 2214846491) (lf 8523341879) (lf 8265145767599913156766) (lf 3195149)) (node (lf 29140078338053) (lf 8486430125394151096454) (lf 56631426072614) (lf 3342687))))) (node (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 10773348923200854310916) (lf 44535120437257) (lf 9076870067985174806694)) (node (node (lf 1433759) (lf 13892943916) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 1728595) (lf 9372022478413690945710)) (node (node (lf 47830433718291) (lf 126457259802696) (lf 47830433718291) (lf 47830433718291)) (lf 30239992635415) (lf 6241869851) (lf 68727664902236)) (node (lf 4228112411) (lf 96114251527134608588390430) (lf 53332690051105) (lf 3293455))) (node (node (node (lf 4630683653) (lf 1695879) (lf 4630683653) (lf 4630683653)) (lf 56628540137507) (lf 1794253) (lf 8255299691)) (node (node (lf 14026940553) (lf 117659824472116) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 46734814781461) (lf 679987)) (node (node (lf 118209782210711) (lf 16912449615) (lf 118209782210711) (lf 118209782210711)) (lf 9076653869361651826838) (lf 68725987057741) (lf 141304358985919)) (node (lf 53328528793625) (lf 35738289045536) (lf 141302345474209) (lf 3309861))) (node (node (node (lf 40133852274697) (lf 10201194520) (lf 40133852274697) (lf 40133852274697)) (lf 1450151) (lf 14832771277) (lf 68726792429613)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460881) (lf 9003002018649834291348) (lf 1728691)) (node (node (lf 119307817394327) (lf 139652339056726) (lf 119307817394327) (lf 119307817394327)) (lf 67073565081626) (lf 139103322218653) (lf 141304359002337)) (node (lf 106113677893777) (lf 46734143692805) (lf 15504023779) (lf 3227973))) (node (node (node (lf 95118293082253) (lf 1278031) (lf 95118293082253) (lf 95118293082253)) (lf 95669055742114) (lf 1958095) (lf 139104127393965)) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (lf 12148170915) (lf 119311441764505) (lf 8523849851)) (node (lf 119857371898002) (lf 4362592311) (lf 105784551419033653416149022) (lf 3227907)) (node (lf 11476967587) (lf 7822338331541218279556) (lf 15906676963) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 125906229436579) (lf 43985364615176) (lf 1974503)) (node (node (lf 5435957261) (lf 125355869110316) (lf 5435957261) (lf 5435957261)) (lf 3154468903) (lf 6107619411) (lf 16175194321)) (node (node (lf 47832446984211) (lf 14227767375) (lf 47832446984211) (lf 47832446984211)) (lf 30239925518358) (lf 14967087323) (lf 8389492828)) (node (lf 6375858207) (lf 140200686117039) (lf 53332622835744) (lf 3227925))) (node (node (node (lf 11074117765) (lf 15301927012) (lf 11074117765) (lf 11074117765)) (lf 11745419427) (lf 1794243) (lf 16040960235)) (node (node (lf 1204243) (lf 16107601972) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 46734747664404) (lf 2007267)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 12839492372788973043788) (lf 140204578693311)) (node (lf 53330676293657) (lf 17248559295) (lf 9445746397716005191840) (lf 3326247))) (node (node (node (lf 9731907717) (lf 123155503644696) (lf 9731907717) (lf 9731907717)) (lf 1351817) (lf 15906611405) (lf 132507057873125)) (node (node (lf 46732801122323) (lf 13087801408) (lf 46732801122323) (lf 46732801122323)) (lf 8855301943827497320592) (lf 51682885648454) (lf 16980549813)) (node (node (lf 7969714099905612644488) (lf 138553498501216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953428125) (lf 139103053652125) (lf 141304358772929)) (node (lf 123705863905425) (lf 11953868503918762827780) (lf 15504007331) (lf 3342663))) (node (node (node (lf 112711552966797) (lf 15033663584) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 53331750363153) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 15033983072) (lf 117108525703317) (lf 117108525703317)) (lf 819754100241744018) (lf 123709622493385) (lf 8523833451)) (node (lf 14832378013) (lf 35738356211759) (lf 140202833862875) (lf 3293443)) (node (lf 15235080355) (lf 1630279) (lf 15369543845) (lf 3244381)))) (node (node (node (node (lf 1597603) (lf 1278087) (lf 1597603) (lf 1597603)) (lf 12148056197) (lf 14564270277) (lf 1876169)) (node (node (lf 3288604689) (lf 139649520484396) (lf 3288604689) (lf 3288604689)) (lf 7449600047) (lf 14430150867) (lf 17248952529)) (node (node (lf 10256777044239291965458) (lf 15033172047) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 105015642742935) (lf 14967070875) (lf 9445872513900345131228)) (node (lf 14966595743) (lf 864796144030826654) (lf 141302345490653) (lf 3277079))) (node (node (node (lf 13221798021) (lf 17046757502) (lf 13221798021) (lf 13221798021)) (lf 15503646887) (lf 1679437) (lf 16040943787)) (node (node (lf 5570207763) (lf 13087719478) (lf 5570207763) (lf 5570207763)) (lf 12953460911) (lf 121510599237829) (lf 2023651)) (node (node (lf 13745371906056) (lf 16107864148) (lf 13745371906056) (lf 13745371906056)) (lf 12953526453) (lf 139103053766869) (lf 140203773386943)) (node (lf 106113677910173) (lf 1614019) (lf 1859683) (lf 3326251))) (node (node (node (lf 110511187435657) (lf 138548666662936) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 1695823) (lf 139104127639725)) (node (node (lf 46732801122309) (lf 116561118134336) (lf 46732801122309) (lf 46732801122309)) (lf 3557187619) (lf 9076798002144061571270) (lf 1135041811574325428)) (node (node (lf 7969822190145161560200) (lf 138553766936676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980025517) (lf 69825498701915) (lf 141303419248833)) (node (lf 8265006124671624773776) (lf 125907840344261) (lf 59930162520133) (lf 3260747))) (node (node (node (lf 253969) (lf 16912711804) (lf 253969) (lf 253969)) (lf 59926403964965) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (lf 3557179412) (lf 1008925627905638600) (lf 1007707)) (node (lf 14832345229) (lf 69823350956063) (lf 140202699612375) (lf 3211529)) (node (lf 29140078338083) (lf 1468229559387799623) (lf 61029808136231) (lf 3244383)))) (node (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 876635) (lf 7449976939)) (node (node (lf 9731940489) (lf 109963242962996) (lf 9731940489) (lf 9731940489)) (lf 11745452199) (lf 14430134419) (lf 1007699)) (node (node (lf 118208171548823) (lf 15435874383) (lf 118208171548823) (lf 118208171548823)) (lf 7010591510958326464662) (lf 68725987057755) (lf 69827176546398)) (node (lf 12819095703) (lf 35738289045536) (lf 123710025113761) (lf 3326235))) (node (node (node (lf 1368199) (lf 100065759117336) (lf 1368199) (lf 1368199)) (lf 11879637157) (lf 6241755205) (lf 68726792478821)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (lf 11879686289) (lf 8117540287063797563540) (lf 2056403)) (node (node (lf 84122774184073) (lf 125358687682646) (lf 84122774184073) (lf 84122774184073)) (lf 34088216248346) (lf 139103322218709) (lf 9445881521099197104318)) (node (lf 123708011454623) (lf 1613893) (lf 7181492323) (lf 3326257))) (node (node (node (lf 1207006482650996740) (lf 12215091254) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 10994736874783114616866) (lf 909391) (lf 139104396091565)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 9076798002144061472918) (lf 16577781975)) (node (node (lf 87421711769747) (lf 139653412798566) (lf 87421711769747) (lf 87421711769747)) (lf 138551351476396) (lf 69825498701855) (lf 3162371)) (node (lf 6644080675) (lf 117111747289221) (lf 59380406698052) (lf 3211601))) (node (node (node (lf 1302673) (lf 105564659515436) (lf 1302673) (lf 1302673)) (lf 11879686315) (lf 132505178546321) (lf 140203773452463)) (node (node (lf 6641530511650192507012) (lf 116561655005256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416622757) (lf 1794139) (lf 17114816747)) (node (lf 2214846487) (lf 8523341871) (lf 9371954918371161129118) (lf 3162383)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 60480052314150) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc92502c2330111280e31e851b0e2d280636e8395064527fe22584490e2d27f637c871693f719dc39d49f98df21b2c38b49f78c3220ca4fac6e713e7191c38449f18dda1c2a4f7c69f0e151816302874293db277c46849eb84620bac19249e9846209524f3c38d0dba1cea4f2c2d305f1276611989d90712278e35d832693c308c4175831e93bf186447049dd8536276e0ca808893b30e2418f49d78c32224a4eac2b70111274e24c84c093771b4436185cb1376130a4e8c489095d273e36d84da939b1e4c3ccc8130f31272e4e582bd058223824e5c87f0592224a4e4c9c11121271e27980e302a51ec640987b0938b084444749c386760cf444d48eb91d600624e0c5b90bc526fe4148911011126ee07180189373126c063496f91ce208c4b747b38c3224da3cec79d10121eca4dbc8450c3221524dac619115d26ce4558613115d26c607a84f302a526be4bd8904934b0df4391499f80f610843c088130fa5265e1908325033e04aa4c1c5410981260624b84dc92f71854484496d8332030409448fb892e135a3b2c0e3093613020bdc9af12da242c0bd8677132e22e433a86790cd6260439e86db120e22e4480882311fa23ec3b280891306211419d899f11a21bb416d836706821c244d2897a933f0b240dd83b49307241c08689b50446260c46882c9066e0ed44d981a3008604e23bac07b00961dfc408877493070b6c4dd4765920e22e448082cb136223444db8983108a04344da8901021a022c47e88e711f608a411389bf0d4e0b7c2688765137204d409b81af0042240c2578999133e23fa3b2c0050ebe1d8c3b087650eea1e04025807b030604e24c1c2cb00aa0cec4c149bf920226f608689bb86ce0c324dcc8fd11ce0074069813911fe06bc481899f133126de165808b120e22e447d81a3014a260c19d8845021a04e409a801d00961dd43b0875f0efe26d4114822700f600141b880b5061926d62fd86a5061d260e48389b3044617ec2dc898293630cdc1da80a5039a26cc4228223021a0b6c18749818cee241c41188fd11ce0ff433c88fb06ca1ccc4c088d10722022404582cd0dda0b6c186830b0206088c1148227066e0d041a182570172061403d87810eca1d8c002801b13660154422810d0692240444184e113621b0c363849f03e600624d9c90704aa084444189b183ea086448289a38b72268a4c0c66b0cee241c30a89050b7217e42fd822905b60d9447d830d136226041d183a107e605fc04b87cf0f1301ec3b9878893630d9447d897b861a0e8c0bf897a935f05ec4cb88b9113e0b4c4b6890b0cee241c47d86ed05ea26bc46883670e120c341a083a302fe09dc4bd49af85a6185448289a9135b220c1a78864935707d417a49a983fe0bd211ec1ed0479269e1a08709134b09cc1d0499792da242c0bd86790dba265c39e49a38c8e17824d0c2d505ed267e298853d086926760d783a2932f265c4c1499b84320c0a4ccc4810b61265e1c688d10dda23f441183950112265c44f87090c8e220c1aa8864932f1bb41b282d506820bd438483a104ae07d40ff863d0556220c4328067050525b64b686cb0d9e24144cac89f05aa0bd40ff888306b621924b6c17b12da1a2438b496d91ce23f433a896c932707ac2e9498f800a01ec3b188130f01261e00287698ed21d9a4b6c96d10c9261616a82f492e70b4c17b44838a66150c21a417b930a242c0bd88830e721b6448386dd11721cfc1b286db0d721aac4c38973131e23441b288fd0e2e0e84155869b088e120c4c8c07f01020e5a4c7c90111fa239c31e86590ca2197448284350b7217842ef81ff077e227c4c888ff0e2a13fc47d851902b2263a4c8c537097a131407a84fa92e71ce436e88b9130a242c0bd88830db2241c36d89010e7e0d9435c86ab11fa239c47d89730c7a1964328865d120a10d42dc84ff0a6614640ac82db131e23fc18685e10bbe04340ff83bf108a227c07a84c4931f0b6c2dc830b061a0d0c2f085df044e043c37a82010796263600284210ece203c3ea49738e721aac4c2890b0dba22e44c3817b0db6240439f83650d7623f447387170a36151c29f85330a8623fc21a848912e60a841ae826705b6079c18684ad021a0324422898b86760c0a4c4c53f0e2d261e4c2890b0e721b7445c86db12021cfc1b2882311fa0e441c7808905b60c34081810d108a0cf40e68055029a03241a682f7113d261647d87390e7e0d9436d89010dba22e436c890702f6220c4c089838c2a24124c0c6470b7217842ef87090e1e08040fc86a10dd21bac21f830d0842043c3ed897f800a1dcc3b8417b82f6197c485897d8c7a25d6376870882f71ce436e88b904de1b6448386db12021cfc1b288fb02f60e3c46882db12f60444186417b8e721b6448386ab0dba22e4137873f06ca1b6c35c882311fa0b6c4ba808902f60e4446888fb12f70c2c1d083a3045225e604b897780f60ac43bf88110f7125d645c890106ca01fc04582c50d3611a423c8481120625dc48586ed12e925de1a8839692eb239c47d830b061a08a4113810d021e044403d88450c2a1e0448287650b721d8c35480050912132c00d88ff0b160fa428d84c501de21924b9c6750c761adc39c4971839206e4044496f8416085c00c4431886200624b6c53b0a9e10d24b5c1110aba0dc44b4c4d10d4e0c324b3c3d90979) (ReplayFast.packedGroup 6 0x1df6409877c8fb320443ec477f90221dfa3f1c811100517163ff85c4892b1fa424a47d98fc612523c3c7e709291e0e3f2849488431f64210407b8f0e01ea3bfc77f00f51dbe3c1807a800b1dbc002476b8ed60012502c33514091ede22f87b693770ef44dd4483877a120a52dc4991591290e1dc8a42945f0b6c517467388be19ca238c45908e119c622f86708ad711742b5456788ba159a2b4c45d0ad111ce22c84728fa3119c3e84a3d88ca2972242c6cd14b50f9e1db83e680bb00ec02e429f88c21212095c03d025504b601e812c825300f4094423d853e08f2341c4670d0515fe232857e87cb0edc1f243e9876e0fa21f5c3b707d51a0623386808d0b119c3424993877a264a2e9c3bd0ba5160623285808afb11942be43ff87720ffa1fdc3b907f51a1e233868687fb0ee41fe414b8076052a4b6c46514791f4e01e896c858b1f4c5a382c4969f0e343a683b4969b2adc38547718ae216ba162c86713e20b143b8852510be21e4437838d13421d3c1da80d5066620e25a5c489021a13425a4c61510e11e163c2807a948b00145228792968f0d3c3e94b458d6e1aac2f84b4381aa26823b1c76300092d060278254967f154c3a149dd8152277259ec0d505ed1dc63b88ae896771a942f04b398dce1c1a3edc12506451d7e00282070ebe20443d247d393e2234c3b8c5290a420b5417b80d7019e12943b846058c0a0ca23b8c6ed05aa1aa438482f503be18844c647678ae211ec27485aa858b1bb416982f713e212943b386a8856b0b1415a80888ecf268406780d705a60bd40ef80050ece203c3cd87710f861f6c37685210a521f4c210837b0c5605741a34b378a4a27c23e9c6ed05a60c341a0834313420bd40ee80b9030a035c3b4c15d000a1da43cd47b7884219c43e9881310091dce12f84210ee61eda59ac0550e82055c228802d00e92cce371812706451446288850f0e792cc601e803f106e1b7419446358c6a1cf411986c106412cbe33c869a965b048426c4b2b80b6055a594c6750e752c9e02a814c964b21c4591c61510e92c8606a8ae4963f299c0a74b1d8aca15844cf44a7894e12aa3d0c88f0c2a224a26fc07b0efe20443d044d989b21ae426f478590121e1258dc30909a50fb61db83ec963301640564b178cea194c34d4a1d8db615c42748a1d0e790fe61fc84d6962b12242554b138d3e1c1a253c6a3094e178a588c11b09b52c3e28d8ae8940b0c8c190811d14092c3608c814c961708cc190410180660402584c10309a12c1e1c583890111275616389d48c6b1b7439f873d08ce1b0431a8321046e1a0a582c393072a0222581c12102a92c0624483f109a52bfe47a84348e830154056473f8e821ad439f4afd8c3213e257dc61911a12be630a88dc95ef191c3874af58a3627c2579c70b15e31a7c2554aef8912134a576c64712a92bae30a894895d31b9c3854ae78c2a2382572ca2d05ed2b8e081855309b52b862478555099d2b7e373872295bb20443af80048f8f203c3e34adb8206134a3bcc80f0ef12b6635a86ab0cba1c5a4ecc33113b12b5e26e84df093a15fa0a5c0a50056052c02e407188a201c256ac36707452b4e26284bf092e13ea568c7db08412b3e169830e959b1ae425e4acb8a9a1302564c5370a312b1e2a084ef097d276e19283230546276a562c31f0646090435583029587191c5394ac18daa0c0c36384c2898f035409d44bf897e1ac42634abf8d6a0c8255ec3c5095d2aee2df85c113192ae629284ac956f1a7c2564ab585a60bd2544c3c515112ace1188996956304341864aaf87e217f23c0c78100f52ab654888b2955716e42fc4aa981920bda553c36507692a960ff8984833b06740b34aa3853209a2550c23706412a7e1218324953b12242564a9b8ea6258a54cc44d0be12a5e5378958952b04941924a938336059253ac6f914ea2a461ac88788fab1f542104a8f92be2a3630789629517095c1a04a898b72177a543c12109b92a162c38134950706bc09a4a678182299a540c5e30d4612ba53fc3c513a129f61e284b094f704841914a7786b6225a53ac6f914ee22cc16a8a7494f303542574a778df221e253ac35b112e258c17a81ff14e718544ac4a718df229be30a896294db050c12a4a6b94322432534c23106411f5e3f8876d88421db43eb41ed853e07b41364a678332059a241c6cb0d7a1724241871694cb04841924a638dce2842530c5e10d3a1c2252dc53714b5297e06a82fc949307341638a4894bb065c05480888f17001406d875f10221e2a52dc4990989296608e808894af1d5c0e885b494ab068c1d14a5386e60e82528c2b90111293e07984c2949b1af439d49fb8df227ea525c61910c90b3616682bb0111292619e83b48fa302a414e80888ec31d843e88420948f16e42f04a4590261d8a521c3ff0c220fea520c6e70e1128fe30f86250bbd28f60ce85170afd28ee24484d09473102c04a8408946f035451ac2f70d4e12ba519c6f3068128c63508722945f0df41864a2d8d421c2a515c6e3064528a63e98420944f0b6c1b38342944b1b741914a238c322532510c747143f15c436d873c943b1afc26d4a1b8a4a12c250cc61912c5285e077854d0d9a125c2604a15838a053a3b9c7730fb5284e16a82fa9423156c3914a0f8d861302506c8651417186443a4a09871e0e440444a078462)) (q (ReplayFast.packedGroup 6 0x31ee064851b098131e617e82f518ef034447a4c758f021dbc3b188f501960bda639cb3b05e931c663285de98df0dd41bb899e98db0efc2624c6b844617fa634c0b102251ca60908a8709b21b1c394832298cf146c3854c658d3a1c1a560c0f51581293636c86770e9629343034ad789b2137456b86c703422cca3bdc77f0ef6017a62dc6ef18b5318e24484ce98c328c41854c5f879223d262ec4970979316e378899e98b3010c2064c578556095262ac6a30bf1314e2e686c898a314dc2604a4f87b6293a627c3f10bf13136335873898970a9c3414c49832e1602623c2e7065a2aca622c2170861304e6098738987b0c0c56082e905ce30f2621c1030aa61b7a620c6c7098130fe53a8bc6987b0f8c1db4c3b8dda232a61cc371186f06a41d142f984060be2528c2cb14a130d61698373061930ce3e687d49863076c2fd4c2f832604a2616c4c1185700d41f440c3818604b2614c5310ade16ba52cc6a10e4108ee1998b0706420c8c11d8a58984f0b941978324984b123c248898c98470bac17683b698431f542b1876e983f042c083898e983b0b7416f8762983715c447d4c198d5e1b0c2614c178cfa1cea60ac3730e45304e33585f89823156c38f4c0f8bbe1a8c2554c0d868602e4605c3410686188c0ae879f15a13026290870a980f21741a7887a8c4b18943544c0586fa2dda601c5250e15300624684ae97ff0b7c3544bfd8aa62b7a5fdc17f031a16320bec36b02fa0e8a5fcc0f701ca205a476c2e111d92fde171848d0d5105f60be834297eb0a343db4bf38b76177a5e7c2db02122f3a5f8c6a30bf92fbe33a86ff0e712fb63ea85bd130d2fae170834685870b0c162480186fa1c82326c64d084220025f4c48b09552f9e0d583a897cb21d41aa889297c721bc1aa888c97c325544a4874b12b11f5e3eb852a944b0e345124bdf86960d2442d4bdd830a0d0a22cc45908ba162a5edc2e910512f660d5876e97af172c2f84bd58c260f9a5e9c69f0dea1bdc5d08ad097a31b4c4ab406f80de11525e7c37b06192f364948017001a00544314bcb8aa61c8a45bc911116d2d4e37e86fb109200345a94bc9877e17c25e3c6cb0cb21c5a5b4cbc116d12f165b1865d11c12f0e23b85b08ccf197c3338afe978319643318aff924a2bfa5b4c955123a197400b800d16d12efe457865911552ef623d85b0977721d432c887097731bec37e8b64870b0e141c18780976f23d43ea4bb5831604d25a9c8490df61bf45a94bb385aa0d0a296cba10a592ec607280f710852ebe1a6835910c12eb65d589630ea225425d5c7470e8a25325d4c35706b2216a5d3c3bb077a1b225d2c45908ba163a5d1c44109612e86256843f095d14b63b687f10a592e7e5cc877f0f0a1fac3fc856709122744256843f0a591d563aa875312992e760d2836b07452e6e54d88e50e8a238254dc74915352e66245850109592e5e2ad8116972b291408b4b938302060c3914b9188be117438f4b8d8de6157c5c64b8f86da1c8a5c6c3810e452e2e0ac85530a3122de00688b69713154c2684b878446040c1944b6391aa2d8a5a8c00d16a12e162af811697070dd41bb876e97031bcc1b68a1096cb228c5b2462f8c5e1a0a5bfc321064a067c05f812a96fb06bc4374b7b917a005c006801510512de606286c896ef1bcc5084b7586b221ca5b9ca1111810a7614e868296e314742918ad096df1f341fa4b6d8b7217f25b5c887112619745aac00d16a92da600a87fe96cf12342564b65802e0054006881096c7005c00a800d10252d86286815c8f3b05743ce825e96bf1af439c4b5d80f6202c3384b5b85ce218a5acc103145d2d5e31487b5800a1ed412f4b55802a005c3f64b53802e00544214b51802e005440148b7802e22da5a3c5530e792b260cc80c10259297635686bf0981296e240874b0b69290e3738adf07460e8438581830a02159c04b8a298f121ff2507c7c3131d259e3578a0e8dbf136426d86df07f923e636885c90d9123de368896691eb0b5c16c898691e7113c22584c491e3013c05648ef8b761aa23c3c5570ab62b443b6878712fe23b62de86a891d71b442f848e98d661b1c26248e785a60c32467c2d3061522de00a8816913b0edc262420795ba261c3d287d50c8a081a00cc83300312206416889c90c720d44404843902a210a414c81d10c5204e40f88129023206c4084817905223aa407c82b101d202641888089007205c40147ff905e1ffa3fdc8370ff51fb640c87ec8fd3208c3f448278dfa296a410c463148510d641384348f8720943e143b980820ee211ec03f04790ffe23183fe87f7118c1fd43fd88c60ff21fbc45b07ed0fd622d83f487e7116c1f94435904210d200bc017086900360068434802b005421a401991ea006244ec8ef0031220647b80189087210c00c4863916e0062409c8cf0031204644e8018901f23b400c480991e60062401c86300311ffe47880188ff723e400c47ed910200623f4c8e700311f0e4748018885f10bc00c43b9877200621ddc3bb003110962128018876f0edc00c43bd877a00623dfc7c30f7d1ebe3e187ae8f3f1f0c3cf44958ff61252210c7fb084101ee3fd807a800b1fec002476b90121daa3d5c80f0f551e5640787948f1f203c3c747cd901e1f323c1c8130f051f9e4098a288ec7204c3b147e590261fb23c6c8130f19) (ReplayFast.packedGroup 6 0x14844348849038a16b427589151b1a1f5432688f5193a261a3ecc467125a29046c788bd0b061f646bfc50112430db456f47d988861b9c49284570fb20bd447a87f70acf1f5430f8d8d0e421c7c1bb85668fb31284221892508c6115c17987d910921fae66689151b1a1f5a3ecc44308ae032c29587d70fd618846c687d90d5124663768d831146249448c89f10c2a183c30c891d124223f42dc8d231afe36026c7c45708ce24b4373837314a61c8c3908a4115d20e8c30f828d088614045c98097133d3636310861f0c7e2474309860911fa313c490497d834616c2233c97d124a118423284670e961a6c39f8d8b85560d941d04d8983621e222f7c4c5098217bc01b841707d1360e49286151b0624726c3c5251b0b0f145794d83885610b421186ed0e1221a43238355110d23564be892508c2119c46a86150592247434d874d0ea624b4494842b085a108c4fa8887069e21a26c0c4571a1a23d417b4d7f8a3e16e422b8cc91a46343466b870911ea0bd435481fb016e081a6bec4e711f535ae1e285e4992b1b6c64a497d924a35ac215865712fa34fa6bdc6e311f535e6058830e9aef0abc4cf4d6b924a35ac6bac615123935ae443863d085a108c2ea86691ae6228c0ff8a471ad535ce215842d08460d644344d7185a60dcc1854d6f8fce0ab415787809adb07fc5234d6b8c1e24826b3c2db1acd1e8e49980d510a106ce3d181b295c72b8c3914a4581ae033c5228c689ad30b4c5584b7396e6230a6b3c37d0615359606a84ac9ac7121c2564d61888a12fa6afc63d0e1135763608ce09ab70f8c4744d5987fa13826abc2d5068e0bd413b87089aab193c33a869a99a70f146694d5383fe0bf25edc2e717b5354639182970e3d353e03d880a96531bfc5944bd58be211245ea4d4d816204e2588c49f1621352e09c813b0162045a6a4c6450a4e1c3a6a3c6e719ae290438586450a3e267a63bc2fd05ea31dc6864d459a0a0c840f982a10731350e32d864f1799137e26f81b29a831bfc39d4d3f8cc2194c5e64d3d94ea1b3429b87169a7707fc44b4d39867a2c9a623c011188d34de2928ae88f0f11743c34b9f88ba2e7a65dcba51975329e3a58ca698ff117463f4c2188ba308258ec45d1639338e36a8ce2988f004c6234c3d8da230f268dc923133d276e67a89da956700445594c098dd630225a0c2bf1681344e35d8d1a99c31d346704cf18dba33c2657c6db195d2a1e3718a8696d7195c5b549e38dc6278a603c6e31a252fe65ef8c06976303ec5fc466781da2ec232bc6570ccd2f0632a8bc096ab221c5aa4b51807e2d42410c04110410ffe02083fe87fb01041fe4d358d6a1adc15082a70c7534ce1d083a906d206c43b74d318c7a2a22697c5b9078a178a696c0c902a534ae0788d29842e0c0a693ccbf02593496298853d002d348e1e482030bc534862928b2098ab31542694b4184262d0268fc2eb05da204268ec0f901ce204268dc6c7062a13824cbccf5132d0fee02083fa9a332c1c59980889a2f1b1c26b4ab380262aca68ac25b0c59344e24f812509c1344623781b10b21343e2dc8aae9a1b335c6434d0b88de103a684c3c307922632683c55b14221a7c2674d05864a067c1904d0383421382680c6e70e3d33fe29a851898af07d462b4cfd893633ec363830299f7082c10b83ba99f3146c3874cf78986130422483e899eb00f401f832499e70ba4072830299e308cc1c9832099df18cc3644ab385d62aca534c2eb14d11b0e36184c499db2fc42694199846e0c92060c0c1033133ae1ba866f0e4133a610582170ff5339e1ac885e99cb0bac176881299c7130425e80e9076d33861c786790e750e161c287810abe1c8a66fc1b1073a0d040ee8287131d06660cc812a99bb03bc27984be808b0344022813a99b715bc380873c84730bac11c832480570544015815496a3180c1fe4a9585d60ee24f1c2ed152921a64348b50863f278c18f4a9985420a8c0f9445388a62a6266cc435002a005c1dd83b9101e15c436d84e109ae13ac0944cd78dd218fc3844cd583fe31ca669c4af0d46177a668c2d313512fb62dd8bec864f0cf416382b7160e022408e8326999f04644e34ccd82421b8c27389809997032417d4cc983fe191c663c2f50d421c2211dc6e10475331633a89e699872b743e283ce99830cd408e8154997f055c0c98152997b032417e4cbb851616442c6809b031e1dba65cc3c5146926263668988996f0a3414485fa93f71d1436c89fa996b0bd435285e2996707ec4c341c783fe0ac20dbc1c7036e0222658c1a3026931f663e8708995f15c43a58738995b19dc36c873903421cea655c0950122163a654cbf1099d329e34d873f090215d40444b13962612aa51bc3c5146d32960fb8c749943076c17a47b986de0dc43c4877f0f72328428f852715a20ac4651c6e90c861c22650c77f0f721c2c38786e90dd6267c32582b0993f06bc1d449ef8a4a27bc55c4c9d83f60bd264dc3f109a932663fa8568992f147c29387e698f70bdc63d870a992b15c426b84d90d7e127c094819f0e79324e35384d299230434580498381f6260a647c0cd01a61d8a646c439133d322e35c84c29913147c375870a990f1c2c38484430a3e1f52642c3a1075230e41b781b1133d320e0d883a89903068c0a64c7f8aba15544cf4c138aa6304a63ec69d0bbd))) (q (q (ReplayFast.packedGroup 6 0x38d42ad89429b6336346d8831e9c6b1bcc3914e31894213dc09086e3188a38c471a80c906da0ff45e584ad10ba0bdc1d1858714612f2e243869f1796138271acc451c62128427b8121066a38d417682eb100638de028836d1c6538d619a84a109ee04843718323064a08c41b28c4507fa25b4718880300a238ce52a814c9c63128427b8121066a38c453ec0c901be03ac71982eb14f938ce3718325046229f2718c4a109ee048437183fd05461b1c2708553181938be2dc82730bc1340e0038051029a068c0e081b5011208cc6f4831e981b1bcc5c742a382421b8c19a8cf506460c94606896d04620a8c0a6805100aa0eec68180889c5b161c1d14e2b87e22192705c2af0751015e01d80569b6b19745b24c458dc236d4172832f19ea08dc6138321024204640a0860f1c56329c15386851c16082c6224e0b8dc208dc613814102420cbc1728e0a9c571abc2e78d29077938a61de82a7194d388e07080f1102538467098e1113ea2e0449f4e2191b21bcc7124db59b6a24a47118e211519389e07588109c47183c4574e218c2204bc71084f70942182c5c08e229c4b156c11b86e114221c7c1b2866b06421b146534e23927e0b54379836d130a26841a181fb1bbf00946ef4e21866a08dc370812113c637bc192823906ca0b441d182f7034603240a6860f1c3f014400c4e1d8742025c26f4e1b8b1a247428e87e69c330ddc61b4e1798d2044c05d82f69a0f156c6314c338ab628446838b150b161bbc37883f5087230ca70acb8110d9384e5c089449c232e044454e0f81de381253ec9a1102108e63708238894f0f142538a7c9c1b06a42c64e0b8606184436a84f6981b051c6064e0981be03ac4314e0781be03ac4074e0581be03ac40b4c0d8382276a4b6c49f024a031c4b68c0697bb2f746064e038daa0c0c10b8cf69a8b0cb411b82e50b9e082c6a24e0181d203f45d34a07866a04842738ccd07fa016c4e3815301e62a5450388089bff0d6c4484dfd8c1e21526fdc40b147201226fcc1ff111937de44a834f10ed37d609084e7199a00ac54a4de5801a005c6f24df38dfe1c0400b404d81d601340e0814e9bdf0cd46f74df1846e0c9a6f7c237063d37b602a8154837707340dd80889bd71c042bb87389bd30d941d14de789ce285a6f2c0151085378e0a88157023e01540444de1838202226efc0b30f1537760068015002e1ffa6edc11f072d32760068c9c9bb314d45e64dd78cfe329a332c6650be1375638083dc9ba702245828b329ba333d45828a049b9f02040eb4dcd86ca19ac6e5c5530e7d337e0d48cde80af015c0444dc980a200ac0a989dd006609526e3c24b02a92fd630f8bf49b8b1be43a387389b8704bc3d1c7a305ed329e41086068cf714c465345cd8cf6173430349298c1e25320c2c1851251370630a895a9b7f19542f84dbd8c1e23226ddc61512a523e637f88f89b73183c4a14db791be36d630788e09b5315246d44db3887e102248cc4a1122a24626d8c23301112a561768a94994f14f42718ca7001a00541dc88fa9ac335842da4daf802a00626d6c4e90b65368636585431b4136ae0068015002e203a6d4c015001a005c44043dd87c60f7421a8da7802a005c1db4da5802a005c00688089b471b442a48da18cc627f26cfc677195d0fe627483f89b3b1d1c3a5896081ff02fc07f4d9b87b612fa6ccc0170fd12f1647086511789365e3a28bc69b2b00f402084dc9b272c1439e873b0af6364633c80889b1f25c42d74d8d807a00fc18f4d839262151c4354d81819204d26bac28b18e935ce1118d2586ca0c7a68cc6ff179933660d7813893ab1ff42b5492d892e24b2211c42313a9329e2118d24864f108c1934c9d88463362641c4231a312b5e2118ad69857108c65341b7884606da11dc423047529462118a50801b108c00640158846005200bc423002d2c1e2118b0693bb108c4ee4b0588462c12504c423141128162118a04856b108c15a49db8846276a166c4230599120e21184828113108c0444971884625c2541c1fb040d29ee06a8a8293ff12f401a84c0939b12f426089ff1855263e28a86c892fb032c4bf492d89ca23da494c0b902ba273408b492587b212fa48ec58d0876163a48cc93910ee152c29c8bcc922b153429b854910d124461b683a291fb0f1453c48d586ce0e8245ec0cb01a225fa15ec2bd05891e9e00287a70409228e1f884ce910f076c4c748498ab628ea3f5c49b07751f6628d897c8acf040c26a4467991e1e02231c2e5065e0c0a22bc119064910b63718a7a88570db41d0442388ae24a4231842b085a108c1ad886884930ca4124832288cb0b545c6898513420db43798343004a0e841d180b319bd118e22b8929124a221c2318d731145118e30a8aa5123911861578c8288af360c4518457110e24946648d7488af23546c188a3124a118c22b89f11232160c2338d8f125a22f452084430fb211842b3846505fa31e406b88490fd62442232c2031ae91186373851b08ae10ac216846108ca108c20f85030a0214844348adf1aa21c7c4888377193a24546c085ad09e213bc267884911fa0fc402286710356353a6c0c1a3038a2124068813b003e0bf264ec46308ca138c6bd47d98fb226822b3c7f70dce115c2b347d988ce24b452084430a3609bc4928457085610b4230846508461f6448880cf01aa) (ReplayFast.packedGroup 6 0x2422696c0e10232054a511c3350c2a288c4a98941126a241c2ad83c5147627440818d2c9447185419a8a2318d636e443283351bf20384702811d1a1e29446ef4e059c8e309a6fcc335197e054c52881191a1e377e111825503ea34bc72d4db9866a03b47388e5c98d721b4172833501da0d647388e10944739bc49f492981c603cc00c41b39b7224a46dc886f1b7222a446d8ddf054638c46dc893d129622a40d98a230c2e2522511c05b1cd6047441683351446032470282fd046229f46fc4a2391b6016c19a8e4902ad06ce1518db911b622a44988a230aca122419a8305025e240c1f884d3020631ac7358043081a0e8c70b80990f2a06ca735c3351c6e054a511c3351ae6288c4814e318dc639aa4e3c9c701e60ee26dcc335054636e440f8d251cea3882692c8df1a4a38c446c4e7d81e6204a718c3350ab635cc4f64acb8d9a2b2a692c8df066a0a8c3718ad71cd60ff419a86e302420a8c02d81551a4a088c56b83ef0c2e2db446e4e258ab6134434f8e249b730a8c71883351ce639d45c08db89ceb08dc370833502422b5c4f18def13d637241dc4e6b866a2a5406f8e749c6338c45c08e6a9cf3032454e4e6b8dc638ec7354e778076054a735cb810dc60cd47358e78959703bc5654e319cee38c45054d259a4a0c7a718ce7700b60cd41518e711cea38c273dc3bf0bc939de19a82a307fa2b5c19a8e771cf322b444f8e6d114d39de5c08e6a9ceb0cd40908a9515ae27ac07583b89ce7020c04283991b1939c608c80df02a539be4828e6d8ab635ce1f88d729cd7244c2324d738ace35ca56bc12115ad39a619782e50dc204846618ad704720384732c0f107712a56371812115ae330c0a983fd00a62a52661c6e3024202960a98151014a276a622c2d7152711046614a198136163a4d5c6c7152a2a1a151ca93066a31144af88e5054626ac45982e51432251c4a8892b121a13dc1f886d501ea0c0c0fa82110432225c4ac85b915c2343c2fc85e3148e0a541e186410fce398e402867293572a4c4728951188a0a8c4a3895f1cc624ec279890d135610e407788789357257c49d84f3121a0fc419a8103023a052426986a70d4617f411189ab106e0954528896288730fc4570887907e224ac097896d0086102c2068985134210e40148e651ccf124405884d29ccb2aec3c581db0bf9398e54988e5188a0a8c2508a1909ed29f6104825505660afc044496d866a390c0a681a3036a398a151c4ed07fa25b4151887892db048419a887914fa0cd4371812113d620dc4b68e430ff6014471f814d010e068c731cde91b61373e08c8243184d34960ca8dcf073132a6119825495270cd46548d2505ca2a4c09081190282397c18186d5144613da549cca9188a34945118a929cbf082c10b888095270b944a5833507fa240c72f893d09ee0fc436a80f5060607d41058211042e08644468881129226e45b689c113ea088c1df894f063e0d642428a929cbf0a8c4374e1d81e22202692cca911b631144a58335115234940818121023a052449e8e5f09e624c451d856511b6245c09786f306da24446758e1c9cc30e8c1d08097055a137a72fc93d115220b448183f109a61a9c35185fd129a088c52889ab04a934966928a231cbd38160758e049cab390c72a4e5f9bbe13da635c3650e3a31ac18f4e578ec61ea41154ddf894204bc379836d05aa26141a189a1068207746ef4d2589da0ff46928e3781922682702c0df1101349619a86e313d625b471b888099530cd465482e51c0a349408181210232050446c855b1cae235c36a83031c9b082c10b88129a4b381462288df1952397c46c855b1a4a393407688609c9b156c430833500b6053472181b51c99349646c82e5066a234427b83f10daa03d4181821911ba133c5b6869f044634943914e5f988a13b41fe82a310c138f610c86d3060538166548e050206048408c81411c7a13cc72e886d109221aa72ec2e5066a0d645c08e109cb7082c10b88169c23396418186d306aa384272cc20b042e203a71ec2e5066a13dc36a83030416084410b82191c7a200a702cca91cb2381471c4e5999523814172833509ee1b5407a83030422086471e8e149c8f088c6874e3d86b23842702c2e5066a311437184ed13d633d419183fd1c8e154c2708c070d6233ec1dd80f106050a8e17280ed054532a619a8c451c0a207c65485530ab62364371812109da27ac1fe84e1180e1b1c1dd8e3d10c132a67028c4511be32a4081812111b2395c46b84f31936234272bca3b11b135ce267869f0d461c8c6b985fc9953381462288df066a395c46b84e709e6236446883f116ee0d9418f82231951395e70284a11cae277c27b4e57866a1b8c4f58e3506ca363418f832304660bb440988611c7f01440758e3e9cab06d40444e059c0a04847184e539156393e30a88ae9c63303422e855b1ca538167188e0509e61eca702ce31181a38142ad8e4f10d93816606855b08ba154c62283fd1c623814729c465114d381619a86e309ce13844f586c71c0a0a8a728ca3105ed393e273886a9c9b391c6d84e4b9702229a724c1a31221391e1b28e349c8b0fc4205489d87762272721c05503820532720c103147538fe0a68de1836a378271ec0eb054525b6176896c9c730db471c45ff87e617fa718c36d1c6138ee30c89429c6338c42768e398c32)) (q (ReplayFast.packedGroup 6 0xdf4531430986120df446c849711c61b9c3f586ab15c51fae47188d9092e389457a84c08613238c27384f311b223442ad830914c51e36366849918a10c261848db68c0708940d988b50c0623641698115094204bc17b82f506fa1e32184c3f109aa133c1848bf08f1b009446788e703b6043c3c54603822a139c1128a1710c1089608a81b30f1a089408d86031c3a384a301c8cb0dce0db45b944498daa33f208dc33b0daa03d427384970986130408d844902de15442878b67182a1aec1738d1709b60d841dc811f149e075c1fe8603168108960d9878d044a22c470e88988f9718644b0479781ea1fac54a849b0f6d1e363cb81150f1a02a41ac8e1481530cec07a86cd092e285c26184c10a6e046c3e58b67182a1aec1738d1709b636541db8143042e293c0548b5104a9305619d87eb15292d9e0078e388f97065c2bf47b786060864701411b867603d40ab8151007601443f5811b0f6d1e5e112885d044a04543c68a171c951e3608a84e71c2a0d6408a822509ce392a2c2cc2d18b9089609781150942089416982f71ae230d455a80b1192d157e6de88c6844b06cc71641158366045411288bf11ae387449c4225822a06cc1128d3711c502a60ab8cbf0152075a1c2c0b302b9089609783851a6e232c1b98224870b34dc4938464822b045446b8e5d121e11944524115822a2bc408a88d31c6204bc16982f705ea218406b80cf06b621fc0fb837d145e2ddc1c241159c620dcc0978115044b0e8c11281a903621bcc16d8c150b0e157a08ace31025e04542918373074606a40d88587182a35c472a8725052a316a08ac22505a60bdc06b8114844b0dcc2ad822518c1157e185878d061911b62af8e0c844b0dcc72a855b08da1f2c4b58d070e4a06c41f882950b0904561b98e551ae230d45b38bfb022a0e143cb82250f0a39a60d883a71ccb026c2c84e5f81ae0be272ec35910d52bc65d7889a9463229c1ac886c8f970dcc2ad87cb1a0e1c9451885f706151e3672a878d095a1a7c70887210f2e0a543c2478d9caa02c408a87930f2e1e343c280d9052a009c5784e5b921e1192600c0cf18010e164bf876b0ec61e5c08a807900ee2fec1c286ef16e1395622f845d0e49392630a860b12b5221644284649c8f224430788929c730cec070849f0236054c02d86de9c6306cc7188ce7113138c645a8e2d91761192714c8f503ee0bd2712c0c912e538860718e7c95c72b8c4734c4398861c8a3dbc2e7076d11b62ad8373182a1a8434f86ef0de20c2c4b584cf0e4a163c14a85f70ce21edc406846d0f113876373837315d238b460a4e1783460e92708c489091a04525b3c0cf16cd381608f84d89bf3194445b4db986b236a61ad887a9b130a241468a590615345e35d8d169a8b14dc6d44d2d83523622578caf10e41349635f86fd07ba1312674c03107d130ce221850117d92d763b5879101b12a3622185e49433025c50c47cb9a0e284422d83f50dde1bc461987cb0a461f9a2c2cc150e4a1bbc22f8b5c8873223c1e28882854733dc01b84c2836706cc43c81b311ca0a8c2c28a8d01de288c45989510942257c718894714d604bc1f884390206134c35386a309220bdc17a85fd192f00940ed878a98d7328c3858c69992e1e0256bc2d705b21e2a2c2c1b30b0a24ea209c41307f925b669789588b0b06cc4a882a30b0a21e445982e5066a0c1409780ed06b2330c4b289470a4a25b4028805b121a31a44af86e1046e309c6a28ad698d312241f884d3099e12b4255818d0162009c63480d90f1a1e4a4b6c0ed05ca0cd441b8d2d02ae32fc67481c101120c0c11986ab04aa277419045858b0a06cc54645858366254443c8335106e24ac1518305025e257c7188947091225b4021805b121a0fc42678aef081a1574081858508de12b40648c6902a21e5c72a82850f0925b60d982a311ca21e471889470912257c71b896d0206134c1f88a6a95af04643fd4a2385ca0cd43f58d2d152906ce51188db066a06cc1518ad71cd2388256bca231a4a236a511c1b305ca0cd41518a230076014402a87eb15ae1b847348237140a309c68281190112351471447eb80b6014401d80f50daa0c0c10582190fd633da56bca2300aa06cc172833505462b5c35c8c6b01c204640638151032205a40eb4c6b8dc61aac02d80431b72384419a82e51702396463583029b731b8c355805b05ca0cd410c8615060603b44a689431b7221ca56bca2300aa06cc172833505462b5c070811913b6054256bc2a3066a288c02d83fd15ae010c0d98df91c0a38464a58931120624f44a483f1078a102a702c055007638141728a0506ca2dda702c051066a203c4f5813f1cba21b26fcc2e5066a08643698303027e092c6134a2383660b9419a82a31a5a2a545118e730c1e253419a82e50dc208dc7348c2702060c846968e251cb209544ee815718d703b44364a9581ea1b540a983031a5600f41058cfb076e130a511ca23152a1b8c6354a9594460a8c19a81b31a5a2a54635c6191c72253254ac33502422a5456b89eb1cc9288e1518335036634b41728a230d5631ac72f830301da21ba6dcc3351b7131ae5c08c6a9bbf156c19a8d7298d71b8c6354a2387fa0a8c19a81b31a5a2b5c511894b1262240c49e83f115de040c0a989eb1c39288e151833507fa2b5c73981b3144631ac4ad8db99cda) (ReplayFast.packedGroup 6 0x25c2338b910096160c37987210e460a347678b6717e2033406989870f320b845b083429b530db41d181a50742025c2338b910dce2ba452087210a4214a4146861f133d2e465c886e7124d14b65f685e288cf012c2c187031da20db43798b43173a39541d083a30e4236a404b828d0a5a09642334ed186da0e8402583a3012e06942c18ba9055a39543818bf11d9e323c12cc2e104b228ca767ce550a593b365c18b671c1514b62968b9f0e453b2e12a861900b93b260fa8a469d8f07d44e04ec58dfa14cc7454ec39d7e3b0606b81fd05f93afe71489869c5f09c47174da99b52217275ece5507462e4c7304ebb8c92177a75cc5df088612aa5f4c52117d13ade08181989d5f2a2413c8d2e8c070db475785831caa0e8437986030e413ad630c890a9d67003c00388429d63186445c4eaf8e320e6c054804b10953ab60ff8cb49d570b94197842c9d5314a43264ea789360062741c6bf0df61bf47414ea585b62ac2751c1f505f91f4e27087d30a312fd65208ae9088614045fa4ea18a3e3a6a74fca4115d2328c74ec4430fad3a6e325864315a1027e04f81788eff1dfc3ee8472992704346494e959d2a130274cca1912ed310e3798c43145d324e6498ab09d2f27fc6714e95897a27fc07383b69d2703f407480189d231404267c48f099d01be23b866100dd3a3e22683e908960a0a746c1bd1981366e0798d9a9d171d445e34e8987c603cc25f4e87806e0eda742c1f713193a0e1ee84bc9d032b240bc4cbd83ea32f267bc05b00a233da73fc0fd01d2210a73ec4431815087e078821f060535be10b8d6e9ceb34bc4854e7385b6359c5198721052a18a46fe86710f5e2032735c6450bbd396e4a2812110ad18e61968aa083330cb4370819883e318e40f885d294570cb45154a5994b22ac271fc4e907f938e60068017174d015e02b841a9c631b2c36788aa972705fc5c986a1061937f616d86f31bfa359a716c0eb1011137e1d183a1012e137a230c1fd08c130ce22e8c329aaf1bb46ab47978daa1e5a6e8c6dd1ba114b6373852c9c372e9470d4add99ea2b723dbc6d50f6d181636e8604939b1b344e6479786761e5a6e4c0071b91364e36e8d929c031b5470047298dc61ca26f8c0071c7d29f60088a7c9ba30cd46e84deb8dc237c26b0c53d1ac1281e3718a0682470bb40914a4f89e6293a695c33b1a5534e60e68d389b6f03b46db4d458a7e3512112c6cb044936863a38da09a871b6c6f545cd8db2173269fc65f1a7d33a632c8d42889b11346744bdb85ca2f6a713c05504a938760678e1585b20bda521c03d024e02224bccc1d061923f64b0892306da1b9c390804b0b0623f41d0828d148523f657485210a521b9c56f872107420e8c2b2828d11fa25e2296c6ef0de21a7c2964a658dc62992709c6310ba52fc60d28bf09c1b0b4c59e4e038cc62d526ccc015001a36625ecc53310d1137e0c184de96cf06945ec40e590ee03945b34dfd8682078411641238246057c0634dbf838a03b40ab4dbd80aa055a6dbc0df1c4d35de4838d718c32256a6b7c20b10c5358e3e5890a9a0f1adc31d4cfd8c2a250a64bc4eb1659318624488a298b737f44294c518c3221125dbc21710052a863708aa0970b084410582170fd9012e5c287190736128402588a9176e253c054884f06b20db46164bb7970a0e6c38c80a9109e128402588a906da2edc446891715d214a429083a1173a30d615688fc985b2df41d14c158da625225f8c1ab0f012ede1aa886e970b1c641cd84a1009602a45c28b97952a20f25c2c36d133a34dc38c839b015229e653c885696cf2d9c43b4b73865a232a5b3c0f710c52d4631f87068a5b14b455b4ae3842e082c00c4add9a0a294412a4aad81ca03dc00c4a95835e2442546c619113d29ee41e8a7986b220e2529c2930bf5012e0258a178152235c5a1884091fb328c6bb44c799462b9417b8521176d1166245848d02b90f46364851b1ac5012e054804b109e2d0c498404b88b2396c29188fd035e131c4ce8b3d14f60dcc02583d091fb02a4423846488b31164232440791ea0bd21e8c6a705ae0b6453c80210ec62b743c987c507a2101c202858f1a0e2e12025c6a705ae0b6447e8a79079a1d8c3bb8793009601dc5cb8caa92a31bc42ab87228fd710fc54641b3987235bc64240a98152254447287eb12ca06cc4668a1711662a54293851f10f224ac1aa889714a6235254ac0a90fd627c44b24a53855a221a50bc0a911ca06cc466895105a624ac46dc2f718722ad41b38114910f30e46518d771909045601288e7016204523f5c0a9155a02a443c80a90fd624ec0d988cd11ca0d9c4a882d31256236c50b888691b70b4c49584e7110f0bdc4a388e712d62ad4087802502291fae05488e512a206cc46682d312560bdc61c8ab501ae033c1b3811488c307dc3b184610f0104561d083a3119e025c1448886815302a408a88db0366230c4a786e706e6245c097872114a6180e1d18097051a2e4c26f41158152045408dc11b115104560d980a91186236c1b98917025e239c08a8d7086130ba40708302844b17246df411b86b221ba08ac3a107460a2404b817f09bd02a60d98115044a22d418480a911c6046c3f588d8815304541848225036622d41be8a950152180a54ac4e70c072ddc46c4309822a089444d81b3116a180c47183090fd7)))) (q (q (q (ReplayFast.packedGroup 6 0x116c2b4828914510416376806505b60c341858bcf06860d0422c83a118121c24082828f03c210743ce47998f3215c436d88350e720a9c33a839712e2066c2a28c6717991e6636d8a1f19b63b7c68c445985b60194186830b179e0e8c1d0810502620a240d58bf10f121e645e9834302ba116428384ac991b151423b89dd0d35319e24e8cfe8f3b09cc3ce4beb933a253a5f3c06513392f0e604805f19460ab468d4bbf8e7219d434685458a8a2f0a5dac971133214d46ac867519392cfe3a588c8952339541d04a21981230d2050ca9112c90196032804b08ba0194025887900ca012c050835912c9184e2a3835c8b771974434406596860192238c367118509763358b3e8493174c36440658096019412e8a2106ce11c445481af07522174518828b0c26226436e88a114ea0d9439e873b0aa619ac51d8a190b1a040c3c0851b1c36092437a87171b7218f412d8bbf0b7618b2238c06504ba28841b388990dba012c53a848906ca1d1c66d873d0e76154c2688103115e11c4124c6b3049111c63a3867508e22d922a7c65d0a9e27f258cc0930ee928c63a288ae944328841ac86dd009629d41b28a310e7a154c72082e516312e7e28986c894631d1443a4a2186b20d9c42f468d886a2ed212ec0650142097445845558f021e245cf8c8f0ffa0b842b486f70a1a1aa40f2834684bb028443b868d0dfe02843808bcd086e0dac1b486e514421b7449383651462253c0d783a917ce28ec09a81390aaa0334049899f0f021e6412e4a318dfe1c045e689610dba20d46ce8beb0aa63904172830514611a36050896114421b741b28be71476154c3464c3f87e2242a5f3c2e5060a02841b2810314632dcc1914a21814211561b388ca80cb019422a8a3088e319742a189fc88ab019422a8365009629d451088a9035e0d9c44c88a110361b6c1b58369115e1d144fd8d930e7a1cec456808b0aa615dc33a878916ca1f8421b83a90b1e163442e84710a360d6c61f887b1d5e22aa5bec48b095911561b2804b14ea288422a835916f911561b2836708aa339a5dac0151c711156172804b16621b3c53a86db14560cb45348103024a2e9c10b8d810605019605088b1128a1154050836711961c0437f8bcd06d60da41b2806488f321dc2a2894e80cb258417286db106a28ac1968a6919e22ed4093812510c6290c0d18a5100ca013c23c80ac88ab0284458836906d60d9c22a81af0142232c4a28365176b25841728927145618e41968cf11486257404586190752242c4bb86151d5e255a22ac0a1128a0d944a78d9d143d028602580a108aa11765a188b288ab2d0c0508455166e22a222acb4308a90f5e22e83d6898f06045da44558142131c1b2845510ba22bc38086ff16ca1b0440d86dd0e963b7c5f588a70aa628ec081824888ab028422a88ae8c27062c0c78a3a88ab028440d84c70dba0d943a58d9119b6287c39e873b00fe120445385530cee19d46318a3b115a2d940c583f1113e184c1d481a308aa2172309c08b0516184c5f34ae598122632263c0a1098e30ac1b783711c1a228464688a8898f02841b28367113222ec06a82f715ca1a8416b82d90a361484294885f14be28d438481f500520efc2ee863d098e263446288c910fa18745a2874b00de336c5bd4c2b913234844614be791422d8445540a19db202841b4836b1db502860508ed71856248c1b4836b18ce10dc6048be717c9319e37f8701001a37cc6d74c2b81420d94633872b8e961b040258b310dfe1c0437284a1025e0cb4678870b0e12146c31e872b185611dc23d886909f2363a615c74b15fa16aa395c5750e5629446154c678d82012c5988a1d8e9615c439f86790cee28745218481024a049c37f87010dca1ad41968a6914a232c44348c671db932c6240874b0ae21cfc33b8a1d02061ab43608edf084a2edc032830311e203246584ed79dae028437f87010dca0d943a5836906d60d9c5bd88bb103a10dc23b885f18121c245f58be70c7a15d4395887d056a1a6a770c6ff0e022dec42f8edf8e9615c439f8beb0cee00f450e4beb88ee151476e425d991e057412e8bea9dbb1cfc2d8867912e135664b88545133128762b886b50d7e28746ac40a181423b661b4836b00961bb44958c090e1621e42948be706aa225a050c3651db20da41b580a11db71bb4604870b0a4a14a448b8be717c5028676d81ab01421bb4491878918121c2474d8be49db70ea405086ed0e1614a44918c09186a2f92050c6ed0dba0b940258b31025e1d2c6c88a1f0e7a1cec66d85530cee19d438587090a3618f41eb80a088ab01a413d43d788b6318c48940a18902022c2508edb03920284436887310d22d84630845510e20f5c4324edb95fa296a6c8c74b0e7a1cec2ba8d908d1b1cf43468742991b06bc2928591193e30243858af301361ba46464ed98dda0da41b5836718121c2c45d885f0a522f9c1aa887c97cf328c61a8be7133d3b5e1b388c896330cb4191427b94a22c6202fc5291da1008e13e827b0046017a76ac6dd14d13b4e2b487f50ff21f9c2948b909da3192c3874ecf8e9632bc39d86dd118139566048e5515e61c3c2208c349cab14a461a4b619812335c5b0899e9b530ea4049813a97233024385870f15e61ba4220876c96c314a41e58af288cf21e4437887510e6367c436404b9b520db41d181a50742) (ReplayFast.packedGroup 6 0x6ac36983d7074230243e981e1118a03942af47d387f224fc072894307ef25041fb860d12011e6635686ab0e7a1cec2a9866b0d561acc2688b870bf51cb653f8eb087f31cb41fc8b43115d1cb63e98be70f320314396894f0d96252452f81ff111a0d6c43747d38f320fe43e947998e5a0fe406286ad0d5615c43a58d9f195e1cf43cc8679033e00f40448b430fb1219e46586cb11891f66458885d12e2151c4cc472d87f2031403284a10e061b5c2ea87d9115e035459e83a104d20b5c16c81a503562f0c52f872d14691f661fc806f0fb218e23ccc6b10d56219a1fcc0c50d9e0fe44b080c50d9e0fe43cc86ad0d5601945f588350e9615c46578a0317de19e42408877039235646ec85b087f328c41fc8be712990fe60628a310da613242b8895514aa256c1fc892307ee242252ac92301c928c606286d3099228c45f38917129203944a583f70c1a240a1fbcbe700ca0f146048af30a520e8c66b81ab0faa1d843e687dd07ee11cc20440e580ca0392518c7990fb3031435886ad0d5615c46cf8867018a1ab43a58caf0cf215c4521826903462bd44cc47998f32031436789610f32319a1fcc6b10d560fe23ccc0c50d9e2f9c3698799129e183c3ec4799818a1ab403286ab0d621b3c3698d9f0f311f665f38a3100ca245c4a480e58b7203941d0479987361d2c6578a1f0fb21e6443b47d98fb2295445047d98cf215c43a584c907fa138401e819f01122ed4240887110ca0f141d187d915e512c646184b1115128c65f3894a94431b742bb85131566384c3644a1d8dba29a439e8e13173d280e36e8b051b21274665b839e90cf219c27049938c1e0ff2433ce3f09b503165a180c4896335a449e4105820a23221e8c9731191031606283d114620f4425887d397ce22a23d3c49d0aee1f4a258c3d110ba03143d386dd115e151c4fe881b0a9e19445b2856f096237123d3c3d1018a2174032889905b6151c4fe881b115e153c3288b650ade12c46a18ab1114d12c633c868b12e216c21e8c3d10962019461644b186b20312241cbc116d219444aa4467832a0e5a1e8c0c506b21e9c43a80c506b20f440648a4b0dba012c3a3835914ea119c24482e5065a1854181887103ea0f146b58a030955119e3a3858314ea21b4233857117de27444388a890c7a120c38b43d185ca1b74025874706b229d41e884b11495120e2a18bd887a32eec438871709060f423d3c0c506b221d402580c50e8e0d6442f88670b0629d4032812f0bba21b423386db0ae232bc5f7866b13a221c42dc89930bf217ec06680d307de08a41138c95191e13a45f88865073e34bc75787a693a33684762886893271d1c25885b910ca17e427483ef192917760328ea489630f146698a030961031606285dd168622c231ccbe7168622a22eec0c500ca18e445780d5167a0e8435082d705b20e8c0d281ab14be28d43848bc3005217743af46398c1e18e23b3c74b0ecd22863a5847b0ae236b2396c0290ebd18e65a186388e5719d4346463980ca228445683a3074215560d28e5508b2039665b80e488b3302434e85b90b7e1c2c754870887cf1fe42b441059ad2250a037c10508b201bc1f3410597ce18e2037c55500ca11ec3a583a30742068c0d282ab020a226445d80d5164228d472a851b077e21f45de806f162e15bc5bd46399152383461544599192383445743e78b060194025874b0c720f9c22c860907460e8460481a50356078444c88b9146e231231cc72d0aab2174706885e88b30194250812f09f20f9c13481a308b2155444f8d691171155624483f118c6154c64985af1132146c6b24459915a35a446343e7914e0b8e70688c084d301941d140f79a6224fa072c06507460e840d281ab1caa25da062c45905ca03141828b730dba04bc032887706aa225407b84c9188e03941818489124e012c1d183a1173a06ac0d782ad0aaa28ec0818a9e81ef258441a8cf1128a374c36e8beb106a25c42b8874b133215145df85351a3103161728065018a219c1d183a1181206940d58e5510ea216c3768977065a0844143830306820d1406486a705c60b842578769078e292a062c3550dba019409780c509920e8c1d08c09034a06ac376870b0a520f5c07b832d188e09a44bb828706820d1417182e10ed109a600d80d30fda274467983cd0432223a07bc4c907ae069451040c586aa03145f286ed05ca12841968cf10e1218f45768219060603dc55682310b96185c2f881f307ce10a413440c597ce1bb40628be317ce1bb4384864715d5031636e8c9d0e9603141ca8bc9160a1cdc2408a511abe1a6a062c74b05ca1b74182812f143a1cac19686391d9e1cf419186750aea04ac0628cf30d9208644c94a1d8e961b7464e8a1d143d1166646892708b2232a646cc8d020a217a646cbe700ca012c1aa8c8d07460e8460481a50356078445d8e5510f932366468c670e5a339a646cbe7020a230a396c74b0e59319e08288c88e5b15c46588c670dca1c0437f872d020a20745bd8d5f1919319e6588571073632bc08286750cf220741cb8971033615146338b7a99cf244c22c88c09963287c0828ee0977f2efc29a8998993b0b945e74bd3865a0c825e4c2e50dba2f245e7c32d19e92f261c986dd160a25c44cc851b0a6a2efc514c6e50e151e762e58bc8883b2ef427c85ae83c304346498b4b0622)) (q (ReplayFast.packedGroup 6 0x92423f4609860a2dca272c2e5060a07d4304447f8a721504395427b872a0b9407d86d5001e126c58284c5098609ec23f812502d626e223fc2e50a8203ec0b589b9023213ea13dc0fb0daa126c262854b0a72005436e82e50dfe1b2431985410a9a130c007834b0a2a13942be87390eba11fc0bb827a8e571d0c39e854d0a961cac3ae4931832604aa495c3a3124f238c43f88dd1227191c4ba490f92ae27044ae48ed8dfe314a28ac0fb0dba0b9436a832d19e23274181816902de37844b88449042e082c26084c5113a26e4092841709f50bfe3808518849315f428a8433049108fe36e82e502f2299c17f8323064a33d4582823f048202b245dc6ed0e120d041a1870b0c46141c74e42738dda0d040be83a10e120a1c13989768fef073c0dd80a88c132dcc18141a5834a182443e8b3f0fed18260d287db0c121d2c4494867887e177a2b4c45f1a9e19ca0d2c1a510ce232c2b4894e90cf0694433887d0fef230c64f82ad055e22ec61d87f6914306ac7054867834a1f6c304c88d0ad30d9c4ce4545816e1aa222ec61512ad06961fc8569124e2254465845d11620b4c2a289450c1206940d582f701a235a455a836f194915162a2896088bb15a4465889507f20e6c097845d128a04344938609034621dc2a083670742324c558831112d20ab416e855316ce16bc3d584ef187e08b2304c945021a249c1d48139026a0e8c4b082af055a00741b283710ede1e0458c8c1d08020c3c1fd8223149a25741f8822709a612444c3456987f215a430488930fb62322304c60910fa222c406c2db137918262c1804b0dda1f6c45d88c10c3222e4651870b0e12191c32588c50fae182474883f1118d1f6e37682db06ce269a3b3c36f0cf70ab41d045698a8a15a456a88c88ad3068c2b4854110e911762718571092e273c36d8d950daa260c22e867b0dfe287c39c8991033e0a9c044445d89c615c424b89cf0ad216ac0c9845c8a8b15c436d80e517de19ec3b3899287f3012c1cd88890a8a1f6c1fc875c87eb06bc1d482af055a267465183f50ede0b8e17180d113410fd60d7818f098e24742c683f501a2032c28f8e8487f3012c49c86ed07f21c223edc04b0e9624da2a2c04b12721514452804b0fb622223b8c615126d151602589390a8a1b7464e880d0ee224c2406c04b1112243c4ce8c9f05160abc37687f7973a31aa3edc9371992185449947718ee224da1fcc61507f11dc6172832d0dba012c49c8889073604bc3b88c4710d62ec437687091c7a0fe23b8c2e5065a33c436e85711ba62fbc1b081c91ab21dc44cc4545809624e4444890f117e1f6c0258931117e04bc49b82db06ce2ac449786db0ae2183c5f783a310d6068c2a288a1116e0ff438085350f4d1f6e0d783a9055e1ee44ce47d9808e02723e9c179033a16ba3ccc6c10e851dc629a88b68e5b0bb43ed46578136045c50c85910f2a14043fb856a8c7307742eec5070ed115a627187708abf0f742f845558206154c26a445d815607521fcc9390c8e24ca1fbc7d50dd6321a171c8f505c50fd617a8c790d421f5428f870a87af1be46cb42e385ee032c75f426983b61d7a082c6471ad903962718c1a81a7080c65940c590e6183c43a406f8a461474254852c80cb195c5b586511125013e02782130071012e025806f08ba012c03780a100de012c22e806f009621e41aa8897009601bc495806504d20694548406f968603141fc810500de034c3e98be70096295413481a507ae302466b80e502623b4c51d40e589122e8453f87d50fce1f343fa83f50ad2318a069c8af0da62552037cbe700de0fe406286ab0d5e0b8c06988a9122e1b3c4a780e5129619dc11b8ca681a70b8c082848900de0fe406286ad0d561284097874b07ee034c20e86770e760e4c2aa881b11622174501854712e2296c30684f88aab1d2c35586ad0cee1ce43598eb7171110764ae86cf1159034e3a582e3020a122403783f9018a1ab4032804b094204bc2dc879907ae0e4c2aa80d30bba1b3c40d885d1406151c4b8808b083a154c2af8a3a8bbb034c03780c50e9612242dc879907260fe41eb83f70d5a1aac032804b094204bc41a88771406022c2ee8b890abf04c44e8855e8bbb20d44b8874b17de10746ac8dd88abf16e4244810b183e1e243c088ed101a1bd437b87e70ce60f2c2fd81db13811556062810505c629fc2aa86cf1519155653f874b07f23ad41fbcbe70912012c0978269034606941eb8c0919ae0fdc51d8c6302622e8453f80e516de1f52171cbe7018a0b8c60a863885c70fe408280c50abe0f5c13481a503462f9c03786ad00961284097874b07ee28ec0988a9d0a360b8c25886090c1a20bc27c8a5b140512c64a986d311590b8e06282e30abd0fde60484a10aa615a420e87f90a362e42171c06507420fe41eb855504d104161fc80c5114e0784369893f12860fe448980e507ed01be1fc80c500ca12c42ee810507f20314258806f00ca17741718d6910ce035439642e3818a0fe425882e30bb912c65f38065096224f448b88c30d9e1b4c086894f129209a40d281ab16c20c4414483a08bbb0fe4062806f0bba1f4e4b086cf115d17760f084890d5617743678899021a1f4c4568677171237123e9cc91151917762ee88ca8abf38c45e888b083c3229c367894480df0fe45f380c500ca012c134806f034a) (ReplayFast.packedGroup 6 0x153c28d853b095636941df82249713058c45689851442231c36e891f07460d94145836b0c4624d470e8b3712ba1be43a2873d0aa6163450c851b0ede2f1c06989528c47058c45689a1130a009416a8873025e247c2508b8712ba1bb438587090a8a149c28f82790c9a188431186a9068e02dc0ae80db0f1e1e6a5c3c163115a1be43a2854d06b62f1c5bac89103fe254a5a8c2f705ae0bf40d7813502760e8c1d4818b0126007c6ba4b19954a254a510c163115a0b4c48f88da93e72c644a549c98a4a1c3a2e9c74513f9058e2e988df02c6231c59f89c8934b1bac28f8706898f1bcc4d24109821204d4263818312d1174e4ad8dbb069a2574376834913e6224220ec6fd0df636920b1c5d3083a058a2e9c6ed02c60d2444887090c8e12c66e08952883b0d344ae416391be0bc45a8841d0962288449a804b10a6058c4a585d309ea241c1e2887306aa22445b7c64718f9174e510893511be012c429832f0ba6058c4a582e51ba201546df8872961b03845864b5191be288449a804b10a60cbc2e982e510e603b45c3830294432e242e94a1d898a23cc1f449cf8096180a2e9c5d313932dd44ae48bb8c7a39ea2e9c8df1176257a0b1c8df02c62dd445d895c82c7237c4af86dd16a22e7c3678163065e174c6e783088ba70b946e880550d9e34ac19786dd16de20241188add12b5058e4ad895f14ea214c0258935024a0cb40d786cf0dba0b944e4865d0ca219646d28499143a28843648395104e174c0098162939329d4367895f10621c5c69e8549139e36946f489c8973f25744398125166e24d25a8cb51126a2e26092887296a32cdc5a84b8781da2d84105821710112dbe695820b10112dae19a82eb0462389c6e84b61866a04641768e431ba12d7e1b38b57987204525a8c95b0e8a257259fc91f16431bb41b382db061a0d0c0be87090e1602e42838e7c96331d444ad4aad93420b54385844314be12945564b1787b2153466e4ae58e163a843844acd81a631e2563c6e71a1a034c63b48ed87e223b220bc4c1082e1312556c6210d512a461ec8ac694ff032c70a4a5f9c3a2b9252dc2d5167a295637682d513e2335c38484430fae1764526c5030d51271e02d84e7066a1b8c0908ccd13d6271c0a94a319946017c60487d4833b145c0ce4a2985aa1bcc3544a1f8d52348c248848f184a342473547b58522009451983430e4218a40ee80b30f69280e148802506fa28bc6b38a330e4202c40ed8b56841f002c1078bd493a30ba407487b6939f12d422449c98dfe33bc39d49bd8d562b3205fc13d017e30ba4d3c3db07aa369a4cdc6ff182d26661ec8ea30be1264e21a8017001a00541db83bb09791a3635c868c9307009463a49718d8e121c56d8324927b0df462148018de62002495c73b054218ea48ec35510fd243e37686a891f3154c64d48ed821a324c62a8dcd09a9230e3748b5091770db41c0c6e715be1c845fa83a083130e041a181890e451b0e3618c4b19b5213e651875d8e1e1cae29387d48d8715bc6e2467f90aa3a2c42746338d8623aa304c2e5065a266a2a2c2d50dda2cdc4c289a10e12080c0fd878b0bb215122b3c2a104cd0dfe2b38cbd11350a461bf834105221c822f7c4e318b917ae21384330cd1159e0748e4c8a97328c6434515846229f2272c6dd0e761b042b3832888ff04d409c801d01ba02dc05a86a888e306bc2c6818f174a1644387870b087a1ba44cf42cf878a2a0406780d700de129a152c64714c1057e07d86d502be1304363879684f7349c0a94235807a39da0afc6d501f6057c181830905ce23a411a83e3076e08fe30a8832846b03ec36a815f060623a41df82e70612139c2788125089a08d411f84e50346051c1ac83550696249c07d83590daa0c0c1738355061209ec3f687ff1226218a13dc355069637c409280fb06b21b5418186c10d7612841d4892b05560d942388255174a0a943a18553123a286413d82cf12ea09e43dc887c859f049422a423f8076014444e423581f61b540af830311d2113427380fb0daa0c0c17386bb0d8a0d54184834b024a08d411f803b007e01f412a8ca70d220b3a11fc89d1bc23a046f84235846a375a0afc4e709e21b5409280fb094208fc1df8037043211341f48427086e0d641a58355041611fc36c85150c1e1d74419815f010e19fc2be8b5f194d057e44e8de102f22b240af8e430111145601f8241046a3784272c1791592053223fc1f504f709ec4e4888e84f7249c13d88c3122e253c23882db117509ee48789f10dda1c24124851f0c8e231448d81b2847f03ec36a84c506b2086424d84491ade2e14489882e824b03ec36a82e50dba04941968cf5047e1124262423f8dba0b941968cf501f61b541818125047e083c2f58e87093609ea11fc0fb05ca1b5419683030dba33d4092823f07aa11242f7423f81f60b9436a832d060600dc092844d07d2109c2228515047d09ee26288f91baa1b22124ccd71946223a092c32d0dba0b9409280fb19ea1122092c54b0a72146c36e82e50daa049447c868d145224620b5c2e5065a34a2092c6d505ca1b7428d812511da27c448c41258a9a1b5407d851b024a130c4f883bf12ae257427289c0824b153436a80fb05ca1b7428d85390a9612dc4f88bcd0dfe1b242e88609060635bc0b585410dba0d2c17280fb0daa048c4dc827b024a))) (q (q (ReplayFast.packedGroup 6 0x1c40b80d7019e2094417852d0022001c00781ff0869184e0b1841d0c2510d61ad87ec883b00440078007007600f420e8339086a055220ec2f10022003c003803b007a10740a78db71005107600882f1010601f40eb8db7083908d62fa816310360b4c17b803b007a03240a78235010601f431c833d03ad18e60b1881b05a60bd401d803d0192053c0088007001e220441281c30c572d7c409461392e6206a2fac0f5083b0cec11a423f8c2a20ba0c4c23f105d058e40e808502c61b7404181890732363420e832d1035107640e81630dba20dc008800f000e062440981e585aa07920c4c81d02c61b7441b86f30dc620ac37080db007e209401e81890c2620d420e831f06ca2b7c3908a110ac20d3c1a5870915d2206440d84431d3e0b542448bdd0d5217d45774189800e003c008880282c706240b186138022001c007860b86a6200a21ac1c31005062640e8085010600fc0088007007a003c40981890e320e6419482d105ca206c0f2c36d0de60bdc51983a1130a09c43da41898022003c0038813103a00fc01d803d03120c9418f82e506ca206c1d08c57130906260088007001e204c40e843503ca20b40b18011000e003c3fd86f90e8e262440e8c9d1036200c1ad8985103207fc417860b1b4218540c44435902e012c30941e58022003c003881302c620744128c9d066a206c75982d505ee06bc06883a910060d6c5ce83a3130a20641b481f7055e31d20c4c6550d8610d20b1c83510e6207c448881b02c6207401f803d083a0c7c1b2838d106e20ac376803b0022001c01e800f031218e40a681550192298c41684f1102e1224604870b0a520b54376882514520d0414881e50c56284c38482770ee518e60088007001e0744429418985aa1bb40088eb305ee2ba406880cb06820d0c0c486391309224640e800717b60cac67a487382c620d440e800710e6224440d8bdb179d2246376882b00223acc00780070e161c2403e80850106012c4df881d104a0b5417b8a7f130a03240688891110211944ce8365166220cc35986c70c3213ec63d4891800e003c0088803088601f40428083137e20942c18a5b105e182c54880db10460fc474887d71576187c2fc4873807e207401e8c27103600ec4c281f5066a09546c5831e82c720d4376881d00820044003800f1122205c0b188130096205430187fb180620b42b88c9682c72074020803f007a21cc40a8333064a0c7c3638365071a058c27048738022003c0038891102e21cc5a1881a912321cc40d86ed103a01044128011000e00f40078981199a125c2718eb309c222042a988030a761fb4448834f103d224637688250a760b540be899d193e0da474c4873903a0214041807d007e0044003803d001e2f6c613832919ea3acc19588130732012c4df81251005214e53188809013273c40b4613866a2052258c0c916a11076198881c82c72ff441b40db883a237c404895b10a6036c4a5841d11be07443ab861302c6295c240895d10620cf416483b506ca1bb45838a090962231a309c51b13e22572258ce7312bd058e2588163115a107446f80db1296214c278893503a22dd44ae82bd0c2512c60b188ad083a237c06d894b10a613c449a81d116ea257415e8891054a12c2404c35310e5184e44881ff096110762588d71120e184c20e895d0dda058c45682d510a6247c59f88c70e12281c31f8941130a07ec2ec8a1e8c27184c448841d12ba058c4568853025e036c4a5891f126a180c4af8873167e231c4f9890709ea036c4a58853038a0cd44048e711d1a055c28a8e2c93e71bb416a8cb90e12035c17a81fb1559254e17b80d7019e2c0a309cdc1083a25740b188ad1992254a20ec41d01b627ca20ecbc302c622b45e08b1910a604bc06d894b0d96184c53a841d0c06150c2788e828c272f0413781630736214c09780db1296184c4c4860312bd2f0e5e1895a8d8710cc3614bc382c622b45e086591631184e30989fc978322441ad8872977f0b5452a82f490a7256c5ba895d02c622b442980db0942247c4c28a551b752dd64ad8163115a2614439835b0c2a2dd25dec36d0975214e49a8dc112a6214c0b188ad146e35da311c05b0242188c4ec81ba976b1b7437c838d0e921cf2501c6f3140512ee37987b4896f12dc25d8156973f0244206480980aa20241768dd097130f4c013802905f519961b5836918d227c210ac2150cc927a610689e8970f06ec0a389d890131b7419a883100a201544048b0514d128d606b8a3500520bf2581cebf1461288606987d48c4713b458140db92b6036c46f8dbb10e6058c456834f154a22422e2c33105921d345a786dd149206ec6ae8dd08a9f125c27384c08a970b541a3453b85c6152a06dc0db0b060e6c38c80a9152a214a06dca2102c622b448f895f01b6214c02581af14fe2d4449a83a307520344145887305aa2e744c28b8712ba1bb41fa89f10e12149c28f89771432024c09c865709961aa43108c330c99036e439812f02c622b448f82d513422614012853b07520e840d481b106d234cc03d878f0a9e24d406d8b87000602dc4ae86ed0e12151435486210b89153e0b188ad134226140128e1d166e261c4ae81f71bfd14ee0b188ad1342261401281f505aa21cc48f8b890352188c49a8e1d166e337c4ae86e50d3e14ec4a989a91bfd14ee3a286cb178e) (ReplayFast.packedGroup 6 0x1f0c1f885b90bf219b44018541113a03246a987ed06b6218c3738a410e16191474887d6886b372c272441d8dce14ea209c679071e1cfa14ec5f3053907c62f981f087ff17cc31741998be6384a06dc19901b50ff655080da867317cc20942398472036a187cdeb01b50b766f780da847f181406d423d994e036a11dc9fb01b508de65680da846b08ec06d41a78b9e036a0c4c23701b5058e36c80da826f184406d41358dc2036a08ac60d01b502462f9823c810b17cc34140838c0e036a03ec5f30d0101ce33b80da808317cc1ff403f8be61a1a01ec5f30c35007e2f983fc8023183c06d400f8a422df2003c011000e003c01e881f003e200a01ec1630106206c4128367007726144d0811511ce05fc1d1401f8082007c0e58011001e001c01f881702c6020c40d803b007a38340c488148083058c0418e25103500fe0b18083103600fc7128072807f001c0078011100612840b180831036007c2c18041007e209427884ef09c63acc411882b021a20346b48a2f103e0d943fd83530e9e20d447686ed130a20c438481f514aa173436c863d105e336c36885c70abd01ce00f8007001e0044401854102c601f420e882b010a3acc086880d145e207c3fd81cb0e9e358461487d3069e01ca042c03b007a2852041c07d010a020c09b89bf003e024440a84f10be902460b1813501222034415409180fa02140418137137e007c0b18041007a125c2718d9509b21b6c2a98090826f0044003800f026e10d440f4137803e00ec0088007007a003c02588151006199c0e2833b0299007e0d38011000e003c440801f102e08d441a852502c62094409813706de0dc411f8c0318121c3c3748441190a267c1ce8e64847f0044003800f08c2220209bc1630022001c0078881046a20d400f88170a4a04dc097823f05ba0c34243830f004e0ce2243c011000e003c4408235106a118600f88170a4a2bca19ccb4d10690c3e41a8525169a20d40978825016203645c8879085bb058c35382dd05be12b4255802716b908fe0b18011001e001c409882505a60bdc5ab82f4846b001c0078011100604dc11a80c91b6e25cc0b1423582c6069c0088007001e204c401823503462b5211ac137007600f40a681630022001c00788811026007c40b88250676206c169835b10320bdc70e82f5187204541b78460834f001c0078011100604dc19e813702c608d40e1803f007600f40a680c913ca07d40d34235838600ec008803d103636dc19c814c83130cf40a6401f82c6007c40d82d305ea07d40c48137007e00ec19e81a68313058c00f881b05a60044003800f1102209446d881282bf183c11a401f895204dc054801f09e60cec07a808300fa00ec01e814d03ae05bc0af413782c60b6c09b830f003d04de09b81891056058c0088eb3000e003c4408825092e121c40d82f705ea200c296883509fa08fc382853b0fda0d3c315452d82c620940088007001e0d4c31544fd80820044003803d001e163457485530ff61b6c270423f94fe20944d287090e1e1ba429388330faa034c11f4487895200440078007102604dc56a8162874f1b6c3d341a7834e095209bc137103600447598007001e0e9a187c9f709f9069e1648832826f058c0088eb3026e04c44b9413780223acc0b18487103604dc0998972826f0044003800f11023acc0b1830d061e0a4c243881b034e06b409b80d1019632845074487800e003c00883a7874e22020c4c01f099227dc27d4109948e00a42ef40959762200a00fc01f02c600440c48eb3008200f404a882b09b2154c296881b021201040088007007a003c4c084dd102e121c6b2452d800e003c008888103123acc00f8041007a13642a9858d074f06bc09ac4a9103d025600f8163002206247598007001e2204412810d0a5a06bc4b581350272164400e80950c260c444bc83a705121e02309c36702c514b6008801f000e003c40f880306a627c441a42f981a20be2254c011000e003c21ac34b100508d61f880da803f00440c48eb3000e003c440851b046a20ac00f80c9086a184c31c84a90d721304296463990563a940b146138a36058c0088007001e297440b8525169620d42ad8a7489530044003800f110206247598235105610d400f80c90a3612a44e9852d902e0354292880310360d6441a44a9802206247598163046a20ac08680830afa0d940b18011000e003c1b38a2f103e1fec2548832886b058c00f80c9021a146c042808300fa209421a89bf0daa1b3436884bf103620d441783bf05a6034406585270a3e26a45f6830f0a5a177c0ed863f040d12a63a6873c886b0354292881b0d9e20d211ac011000e003c4408235102e012c292881f10060d4c41a4235808200f426c855302c62604084c6db0123131c41b401f8a36058c042808300fa20940088007001e04340848235026e04d440189bf0122161c2688969090e1a9c248830f05261dbc21a84c11762206c4f2801f03b6283a21ac1630daa1b4440d882f01a6279220ec041007a125c4c086ab098108d65a5810d1509062601d803d0312053c0648612831300440078007046a205c4408041007600f40d1841d0b1a16442a9846909b220ac58a83bf0836208c1e28188883b107440d8011001e001c11a88171102146c29185250a3a200c41a81c30152184c254843507ae20ca21ac011001e)) (q (ReplayFast.packedGroup 6 0x14ee3a5811a89e3150408d41c5838a046a0e4c1c9023513be2a3811a89cb164c08d44cd8eae046a254c4f1023511c629f811a88bf1d4408d445b8e9e046a0e5c1cb02351086277811a81531d143a880a88563248c00882b10b72246c30a89228563116c22f85f880ef06bc5d283a9133a01dc387870b0b2232ec25486eb087a0b8c3264077835e2e945a880d114fe0ea44ce828b0a4e147c1fb876d0842263455d82e318f21fe43de880b03b60ac43398077012628643008139099a15aa235c6eb08e10fd64c2890f12e90f66491853a84eb335c3ae41ad88d6149c2c840a98152046c3c1884111ca285c1fa88e30d9a234c53f88610a9a268406480d105aa0bd45c686f305220d6c43f81ff03ee237463a84e5035a1c4c32a86150eb61c5a0d6c1ad09fe12143b483d9068e2344138827508de1f62389c6cd07ba1c4a272c6fb09c91e0e442887902362a543c1488587ea221408d8783035e24444b24885910a29dc3c1811b035e2e94243488582361e0c0d78ba5110a38644ce83a90516211c766488586b6221408d4847835e0ea41578ba516a203447148c748f07046c054884708ca21621fac0a9122e0fd442c884708ca046a32bcae90a3e149c70c8c3487eb046c48b81af174a29fc1d4899d0516012c5a880d107ea1b9c574837306ee10745208ac70a3e149c4bb864d1432024c310855b02722e5408b82d70f261e0c35443f58236245c0d78ba507ea247c08d8917035e2e9453f83a9133a0a2c4bb8a190126026c09c85910a3e149c37682d5130a0d9c4ba890f0cae188426586a8923f046c48b836b1339245e05488e511a6046c42086e70a7629fc5748a410a3e110c4c288e1121e335c57c490f9442193227ec3d909e613f2481c6ab191522a615f82b3011121be1768119153d20260dd823314da276208dc94d0236202448b886f06aa22a430c890315d6241e4f98bbe91bf1b5407a830291b707b4141445785da115a463ca5b130922b6381812503492286172832d060522361b9838090e7135c39f801f00e52026446811b101225243238872913b1b5422484c091230b6c4874881839a36f2439c11b0e121bb408d485383ea209241bc5b9002120d637382db06fa28bc5208c0900be2f72419c2e5065e276469c81bb0be62b140a643d385ca036a199c3d31bf5001e199800690630a5c339482f867a070c1da482d99c20222415c16300e61cea10fc32f05ca087a40ac4e7198517de0398738862304341b98c9314b20c442fb80108237253c40a811a90531c5c31e8825948e0042389c61715a512d638983b489670cf436386b9096612d440f815700aa208e2f985c6903f1ae436381bb039a0e242e3481d8376055240dc1a7026a0bac3644819938e007c6664815929e21bc1ad888d154a2524404c61512991fde2f983b48b8b0e342e247d386662d3a1d8c33d0762108c3e8c11d063d1f0e19a83fc8f6b37c43d3c11d01111dce0868a2e8e8f300406b8bec8e5703d42a746e1858e1d0236fc61712111b6628d8b388c4707fc2f24007800e188a361c007170d171600385c48d0f001c3fb4683800e269a340c0071bc119ee003893c8cef001c7434667800e3a5231cc0071d2d112600384488c5f001c44e430f800e0c3a0ddc007037518ae0038de28c37001c7004327800e0c9a309c00719f518460038ce28c1f001c64141b7800e06da306c007184508d600382348c17001c5284607800e30f2302c007174d0ede00383b6877b001c1de442f800e10ba218c00708610eee00383ba884b001c21245f5800e1b7a2f9c007160d17be00389dc8b9f001c58245cd800e28222e3c00714090ad600382b48abf001c3e842cd800e0b32296c007147913f600389ba8113001c0444423800e108a272c6cd1a49121e450848689b30fc4724422592aa24dc1df83d3090a089421b8afe89631bb438489f11aae141c74d448785aa0bd40fb82f7173a260c1b4867a846f025442187030d9a08da230c00710522f6c36e8ba6846f001c250843110062464707889c81cb001c04a88430736109421784310e3202a440486cd09c9025604a848710c50256072881100960254003804b102e039440886d515ea2272072c9f1000e146c0258817076e0ee423087fb1c6e227425f86ab0d5a1b443ff8cc90fda12c4375851f0e12220431e801901ca13bc3a5880f0fd23a441f88073046e1ce415a859b0d3512c60038a7f0096205c28d8e37113a1b443ff8acd19ae1f0c39580070096205c28d8e37113a1b443ff8cd7076e12fc3e1888109de1fa43eb83c30c8a31f2254ccd714fe3324516870b0e1e0bd417c86eb1505121e00384310096205c48a804b102e1b342544461800e0e6c230804b102e1b3424384310962245444e44b180960252230c04b102e1f0c43184610daa1b4440887ff1482335c3228ae914fe2b1c6bf87d688c3001c431804b102e1f0c1db8461101e13644088ae90a3617bc44e84b11101136600384d910c51186003846110221366025881715d2146c26c4461800e012c40b83bd084a1f0c1db842f0862290431e8ae90a36264c44e80c916a20bf444081f509de23ac3f487ff0032118400844e58b0613c46a289928953001c254834d1026012c40b84d9812a2272254c60b090f204438188130096205c4d080070862032448c889c88c3001c2c1804b102e) (ReplayFast.packedGroup 6 0x2432563c6e90e122b0e310861f189d29be1f88e670f150d2636a8009002603a431c84c508420fa2050c0a1069208644ac82111226225a1a4c349158629bc42c804b12761b5445080fb10f12b0e56388e48c1f1b8c2f98b0b0c1d283e2668a0e86932b9c56a8ae70692225c4b18ac312e92b9e47280a1137e2332572cb9b12c92b561a68964951f0fc42dc83c518c22bbc68785f91472063414a8a3f0ad1296e0768a5a94df29ac0508a8f127629bc4ac83c510f20d545b7889695a70a542b44ad18faa398a547ca6f12b22a3c108889703ea0a940504ac7869621e2547c0a1151e29bc4ac833b01ea1b54181830905ce1fec02885b9158e0efc43c8355112e191c2ef4ac781ea1b54181830905ce1fec474803902ee21e2562ca8900212aee070811910652a5608c80df1c86048c0444823952a208a014c029004e0bf23acc6d306761d624c7c98f1c3a3b0a556c0eb01be1fea550ce1d18121c2c579870f145a1ba422082f512a6243a54fc6cd08e21c5a54ac2eb05da1fea528c07714a12a4616a834107420e8c4c289a114fe0a1c0ee895d004a261a541c60b0d3501de49b8a55114a0b5430a89330b720bdc4c28aa5004a07ec444861911fe2a4403b8bbd127501de52a88a50c2a24cc55288890e322a0c4838cd700ed2a464358a55114a0b543c580b70d521bb41ad8938950b0d9c01d4a8392720d6c4354a778392022252aca55126d29c6293851f110d0516274814494ab185452a4a5b838a055a3adc2cd07561d6a3aec5330a7e22da0a2c47b0a860514209875d0235266e14d82991a0e266a52ac93314aa22244898a5a94db08041e485e292470fc42dc86470bbe1c2466b869f0dd6248c52fc10f09a5296e72e893894b329d439d4a5786d630da52ac35510d529460088936947b150c26b4a31856a1a6a510c1bf03a6022250fc0e7178d285e32e8df8942b120408d4a0f890216543fb4a0989021a6a503c6610ca622da502c6db0a861cf20c2c4cb030927ee06985d905b21aa405b82f68ce3201c33849f78886187c32649f38a6614fc07249e582a204742c048f7893214c447b45f782c617da4eec3cf0f8e1dc24e3c54f0eca09ea1fac081007e1a6a158c2b107e909d6158827487ef0ac41fb46578562195a487c2b1121d00ee158803a920f0ac448348c78562231a41ac2b11069254e15889528e8f0ac43a349c585622b924dfc2b1164126ee1588aac89630ac4258441d85621072243c2b1090d19961588664934f0ac45a8499f8562297a427c2b1109d263e1588a30931b0ac450f4273856209ca22cc2b108b101be158806e93130ac474d4983856226323bfc2b10efd25de1588c6e92bf0ac45f8495d85622d9a26fc2b109bd256e1588c34929f0ac44bb41b3856206ca443c2b1110d25361588e6092970ac45f64949856234b2232c2b108c925061588d32927b0ac46a3493585623432491c2b11a11247e1588b70923b0ac4643491b856231d23bdc2b10ef5245e1588c848f730ac43dc491585622f72475c2b11849234e1588c0a91030ac45c147e78562267a326c2b10c991f5e15887d68ec30ac43b0476d85621db23eac2b10fcd1e261588ad08f0b0ac43c4478185621e123bac2b10f0101ee158807a8ee30ac43ea476f85621dba103c2b1040d1ad61588aba88a70ac43ba43e188ee168a073c7710c2a22bc073825783ea2612073c7711c9e1bf437d86bd0d9617540738015002e00341db8b690be1039e4d082d50d7a1b2c33185f107c21114229888101ce29c41a980c90dca1afc36086bd110a16cc35a825710bd1ad635a86c11045095e517837d1ace040c1a183410446056412b81f3018e1092442c86b167a20e2440c61511c218540738a71139e24da3b8c0e70ee20d340738a71139e2b9a405c6fd0df61afc019800d0a921312072cb63002a005c00680e481cf1b2c37d86fd07ba1afc48a84c50d7a17545b488eb00661854106887515fe039c21243078d4a0c1c55748098a26263a3fcc83b009621fa3ecc0ed06aa2474025883a8f7b08644e24783819227bc4b0475d837e02220a2c47d03a6046a05fc145017e0c0a3adc56f0e7d1d6610c83088eaf07440a84585892e16123a8c4770a7a16923a7c4810b9902ae2d380ab0b491d2e36d854317dd1c4e23885a508f6196434589cd0d721ce2370c5430e711a1e1be8dfc85870e6c16142918de60a42167c2b1059d0af61cd82bc830306045c94601867a20222dac33d110116ce0e686e088271d3420945b181021a1a2d7c4f31b3516b62388d8281531d4c05445838b061d6227bc58309ed075e2c181d68aa3160c2a844fb8b0613ea14fc583053d15fe2c1857e8afb160c2be411b8b66046a2d5c5ad023516a62d8811a8b4f16bc08d45a58b56046a2d1c5b50235073e0e7811a83a7074c08d41b98372046a0dec1bd023506fe0df811a8adb15b408d45358a6a046a299c533023516862d3811a8a6314c408d459f8b46046a0e8c1d1023516762ce811a89c7138c08d44eb89d6046a274c4e9023513d627a811a8b37169408d45998b36046a2cbc5a1023516562d4811a8903120408d45938b3e046a23ec47d023511ee23d811a8aeb166408d45738b2a046a2b8c573023515be2ba811a8a8f15bc08d45438ae2046a2a0c597023511de23b811a8a7b14f408d453f8a86046a23ac4750235))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224a2ffc2eb05da17fa333c93901e6218a306cb0709ea00f22ffce0f100603cc4354589809a1d3422d8749007a13cc27e8e0f10d513f606489ef081f382443b43278d76091c19343d9806a1832187c6bb061e0914193430f85ca0bb41758051102201542f9805b0fd2013435d83350c020ed418780a90fa62c1c43188231cda1bb4407870b1032149440b430f85da0bac70f423d942622aa026c011009908d619a82550c0201543fb404d866a04d40c4830f009a250c1ec87c3046a0c941b2838d00aa04644b182550de62ddc5718721115e19ac16a823d0b6e07ac35483bd091200cc49b84a90b690f667248955061e062419a82ed05d60064028825503ea084c44982a512c20cce1a98874809b062419a8a650242278c17589d9003237c443a401d809a24dc00e89610d9a089423883d905aa2a14464833310aa12a459c840f128613f448482f7019213044d489551d1225c400c44fd803a2584112804d126e0ccc42a83d909fa2a944aa44fd88e216bc25486cd0baa249447b84fd090603244cc440f844a013449b833310aa0b5400e896108e21b34554854e8667121c1ec4225803a25841128333112508962c48855044a103c43a4225809a24dc2c488550bfe392430b89090cce00744b08b490dbe20644a1887501de08944c246df809a24dc2c488550bfe392430b89090cce2d2400e896111920f4455a80c9044a250c6f388748ccf30e40d488c9074620640c5818f1936250a2c4c01d12c206bc1d183a9051621d452b835b1126211c5a442258ef21f1c2ea81f503fa089426c8dfa881f00744b085ff009a24dc1ad88931bce250c58b890901de04bc2ea83a9035206c44c289410ef21f1c0fa81f703fa261c47a82250092124417b840f0162162426845ff92aa2a941ecc893003a2584199c35b10e904ce2fe8136803b1bb4099801d12aa011402689350e161c243e38527066627ec65a433380520f3a022c70b0a4e1c2431f8af913f6247200ec04d126e1b4419985ff0d420b5c16c861712121c2c28d82fd0192392402288550f16153c013801d0b85011630b8909026617fc350870b0e12392428f82d905ae0b4c35285d5133a06bc0228c9f07b20a2c4fb8e570bf517fe17a83338dda1b7c43a804d126e1b442ea81330e16146c28f85270e1239242ff885501de153c4a18ac707e2247432687c70ef207f419945ff8e1204cc38585270a3e0f644d38a7f01a227dc3af86b51861170e72289428267170c3b2804d126e04cc3848a410dd61ba44b1870f0fae10ec21f86171212007c20483f1128608fe27184970db628f2099c63d009a24dc2e186d10baa1d9443a84f1047e215453f82d505ee0bd406480d107c617fc3af864b026517fe27881d90b82076c33385fd0842138c48483f1128504ce11f8855009a1d942e18a7f05aa0bdc06882f50baa22f43af89870f9e1f243f0898904f22e2437583a907421c2c0d5895d026204cc281850108e60a5c14984d1081e17fa1f1c6d104360f8c31945c3847e170c42a46679d4e199a3b2c23f10aa39242e1c8c712a910f6220843d081108fe02689370b8608fc07788748b87013449b84f110e908fe02689370b861b4411f890909523a243b284c10a9e18bc4a18971137e23224ddc1cf037a02224b8c6b9066a392411883f112e1170e11f8909120e255211fc04d126e21d40e280ef16560cd45af40a389360eea026c0a312c2263c02640538a4a2a82026c0a311fa258c54288c90dba25840258855166e170c4a184eb0a86048426d86bf0096215454288c90b86250c09080a311fa258c36e8961166e13ac2a184db0d8e2cb45ba8875038a2d7400c80eb029e013402985cf003e08fa2e1c0a312c21bb416a82b189120bdc55089bb019e14a429086a90b860ac25bac0a310ea23f44b1804b10aa037c5b04b5d814625840ec89bb8dda0b5417b80d7137625d2051cb71014627e45ae8bac96e3012c250860314e9028e4fc80a316bb21d45ae8ec11c3a2d9e4c28a5703ee261c5a4894096bb0d6c44949f98942273a051c96316ba028c2a389f910ea0d6c552889293f3255424189f881472d744b180a30e7a1b745afca851191028e1b283a30742068c2d48a851192173c05182d513422614064887506b605e4449815904e20cfa5aec4ef10e92d5e137835c96a31aac5a7c7390e7a173c1538466969b11f42d148bb91761c5a5a4c2af055a1dba5a1c19501112cfe2d485a708f613e259ec5810b512cc6210847b0b452c8621384770b5206842c04915922a1dcc41c4915980a2c8442e8915166221841b9812f1d7a2ea259cc4a908e21d92598cb2110ba0d3448a4b2b89ea2caa48ac8770dce2ba4520844306fa0b6c51784c70ac22452590cb2110ee0b4c1be8985134225d4519827709752c86097887516420d4442d8aa516912c861698c0510c20dcc14884df098d259e26089670d56020a15bc2b703752c66297858c9617016c2798156811f25841ac88ae811b0234047858e960f13340e883b48ab7156c50c4b0586e600ea581c0e901fa109257cccc70c7e0bd465a8c5f07ed29ae53580a915d702844594a6b86b222cc1ad889705aa29ac36589a912b129ae1ad889706b222cc5758a750e2e146c2a6893b14d629ca575c3591166196432f8959154a225a573c47b038a13d42d14a6b83fe129c5354ad580b6) (ReplayFast.packedGroup 6 0x2ddc25442b780e2013401e85c5121a2414109888313ea242c1a988648503276440e4245866a27640dd814c846b093c03841498be60b1c03889d903760cd40a4814d006613345078741050205c425a414980e20cd412080550be60c7a038c071063a05244a1416181c603cc4074149809a01c415b8333066a09140a680c902aa08d4118881909d624dc4f783d880e30c7415b8333066a09140a680c902aa0524026861500e2251c05088b312b2206427582d5127627bc4b282fb06a234ea038c335009a052403882b7046a08c4199824502aa05341648619076a185418c83650192103c0b083ab11fe27bc1878864881f0cd415b823504620ccc1228155029a0c742758e0710d90eae00f80c902c213dc1d5893313de0c3c43843ab8b722f2c55e8a551452229218ec3ab066a0adc199831d0762103c25c8908881f0eac19a82b7009a08d4199831d0762088c2078d0f10c9103e30a8871075701c415b8335046a0ccc122814d02aa0c7420783ab0be608c41198df102e2037c2d98a0f003112e611a8223009a343c59244b580ea11462288b20881f091c1da4245846a0adc038833500aa09143fb43b180b613d40aa431d866608d41188071056e052419a831d00b605540a684f307620ed41648963126e34dc1ecc30f10e90ec61b28619075f2ddc4b1431d89920ccc15b8335063a0ebc2f9805509ee05521d7c333046a0adc038833514920ed46d8824509ee330218ec31d04690cce11a823300e20cca11ac071066a08d421183ab0fa10c7603882b70292013419a82330462058418e8051029a0cce08e83171492022218ec4c906660adc0a48071009a0cd4736831d121204641648d390fed0cce15b814900e2013419a8963059208d41da82310be60c5c02a8d3902aa13dc0b0c0f302c10c3e1a98e08856f0adc3004085866a02141da414980e20c3c6e8838d14910216660842280e301341878071010a08cc0dd83b100820ccc0a483af128d0ec619a81211bda183a1d7c3350e9a1ca44a14149866601c40428233064e03240dd8231061e0ebc1d8811902921fa448680f308b61d2447f89ef12150526038808504660c9c18781bb06660ebc1d8813f023a022408c804d046218640a4845b0e9224a427e89368293132402081490ff50ec619a8a2515aa05521d7c04d00e2021411981bb04460cd41ff81031b8d0cce026808504460ccc1d7810307fe021411983af00e20c9c08c8231076603cc1d843b3886210bc21287e90c322bfa1d8c071010a08cc19383af027e04740dd80890232013419984c900821c641188223076223fc40b8619029300d420d814908f90ec608c8103019233b451d8849153a154c28d85ab08fa1fa40758e2a875f01c4042823303760cd46e3433380e2021411981bb066a371c038808504660c9c0dd82310232047409084230112203c01688f10d2e250a193c1bb066a16d43d38150810b0c3c0268335025e0c141d88a6504aa016c02880551ba217cc2e3831f0d6e040c08c811d01120c9c1998085101e07cc130888b13ea33f449f4085860a0134187833514ca0ec412a805b00a201546e885f30b8e1adc18f8103023204fc355811d011204bc038832706661ae404287e903e6098444189f5135d0216373804d066a39b438584cd0a360214260893686670a144a3890d0ff60fc40ec81f304c21bb444b8ced0e16135411589750a021ebc4c4432787362b941368e5b06a61d4c43a426d84da242c3a9890884db09b473684cd12c109b6736875482c3007c666816080e31b0c1878335076601c402d84f50832186412a8231029237445128741023221d4030801882930ccc2c14071861e0cd41d7842d076601c425084f7160e2424042c335085a250c026833507e22bbc43a810313b20c8c4f08df10d722a5400c4071861e0cd41d7842d07660134361812f010a01c408c811d0292095411182330462183401e80890fa61d4c34b8741063a0184031840f10da09b4482890d13ea220a136cd0f1cda2562038c085061e0cd41d7842d07660f6403884f7160e1d541934071861e0cd451283af13c210b402684a900e203cc0b0c0e3063901c625483af066a0c7c18783230d721aac51289e113b210b41d9804d0d8620cc0a68d390086014418e8071096a1d4c26283bf0b862422038c335152a0d8c03884c507d23a3c214826c80e30cd454a808902c201c421488da87b30c3c19a87110d260c9a18ec80f0fd239b43fd4161866a2a5406381610aa102161878335075e10b4361861507b20214191831f064e2d141258755029a12e427b408587b218541878335075e10b41d986c3009a046408e8149028209544f48233063a24dc25486d107c612dc2f88589096a1af42e48583010a1d0a2c4c50f0af90f8e36883e30c5d103e0818e5b12160ffe1f88aaf0d46134a1ecc615061e0cd41d7842d0766013431e87110bda179c193811d0292050412a8233063a0ffc49b84a90b060f6435f86e50dfe1c04479870917990f663648743093215f2193ca250b0612a449b430f866a1b1435982ed05d60c3c19382550c020c5418983b502aa05341ec840f0c2a17c431e87110b1225d433345898e2218f42c4845b12c2290455688788b131c443c1440f809a0cd430682e505d6162406482d10bfe27bc36f8753081d1b7e2c1835106a622bc17d887103fe)) (q (ReplayFast.packedGroup 6 0x234419a812f06061aac35686d515ba23fc301822301423744019810302420c5c4808a3b04ba17ea019c3351c862192017c2e5000e234419a812f00aa093c6e8890d11be180a003c23500e2013419a8281037600bc00381210dc629944f1801f048a073418f89eb0d8e138401984eb071a10bc2bf402f85020cd40dd8423006e01c401781cd0206046403a808500820324019842f101e12244248ab90ff6218c3a483ac8083021401781cd02320cd403881570386010410d8802808300bc19a8157038600dc03a81cd0206013403881f5008218642e28100808300bc2da833502ae070c0d1832700e2073408c80850cee00dc03a804d00820a040dd8423007a106c234829f084e10a4212821300fa0eb43a485910a4a21da03ec38900fa09ac154408580ea00bc026804105020cd40dd8423006e1284038800b03ce07a410680850c32052419385b5071233c4154807d08520fb414f841a82930a0419a81bb0846021430c8071041a082401b8075005e073408181f5027a0a941c689631092250a042c33500e20834026803d0b8a00dc03a802f039a046408181f5010a055c0e1810190da0404736896c8203212448640858416083425081f5019204044f783531cea255a03ac02f05020cd40dd842300e201340e88075041a021401e85c507b22c1c26685810a1e17cc24085a2810b0cd4038802f03a2055c0e68119006e128403a820b0202186404281491285021619a81d102ae02142f981751699052601b8489066a186403881d102ae082c10680c9009a07d422d823d0b72258c51488ae80eb01c4017833503a2055c01981cd0232013401b81f5101e01d43ff8d2f076501d601b807100660464081804d0c2e2c043f4402f829201d40178119048a032455d8318829301d401782ed066a04645128281063e00dc250826c80eb1b0c14083350376108c01b84a100e2013400581e90412083410581eb056e18642e284f70c1a283c0a484cd0be60c6c3a0845100ea0d4c0bb86d70b5220242c042b780e2083410486c305020cd40dd8423006e01340fa803d09ea0a941b2838d075e250a152c31f076a040c152402f8d860a0419a81bb084600dc250804d00e207d415b821b0066084c1228103005e17cc30683b509ee1864152c89312862554152884915362582017c21b005e106427b830f890200f215bc80f050200dc02682b702062bbc1f883b2856f203c19a831f06ca0e343fd8b7702920062017c02f11e109b6136861909ed0a06121807084db13ac0a441bb87161f4201bc04d00e20cd4121826d000e18640208037056e13cc66781bb08360a0418785b50192288c18cc07103ea284c457430f8be60a7c2128447137a29a2140c04d000e0104279841b066a333c0e8847d08ea17cc042859b137a29a41908431085e1acc4c941cd866a0a020ddc335199e13cc30b8619000e01c4121824d077e19dc20a83d503ce082418781bb071a3b520ddc007009a01c40fa8319039a06ec2f982a90cd627044ac893f0de6304218cc4f31446013403881f5066a2c2c06489c104790c3e026833503a20c3c66084b701de168c2d5807508b616042d984330be6022403e82a8856f1ecc1364037808200dc019893709e616bc18785b50836111c14f426d80e2090c126804d066a09b415b83190666086c019802f007a09142e28121127624bc73681d1160e055c2f98a0f0e810cce0388243049a013419a881703d208241068a65111224cc01e892f0b8a24ec73689f503a22c1c26689390be60d4c24084b50b650c66026833505da04644f189d9063e289449781bb127605547368149126d0ade13682b706320ccc1c387fb0b8a00621d6c6dd071a171419a8635076a15f40e84387809a007c66682b7075a01c41cd830503b20824106820b007a171444b895911660b542dc83f11a1e17e414a822b0f561f0440386730dea096c1a0854b030e0e1a1d6c071009a203c4a3820d0b8a00f2199c319056e013400f8ccd04da01c4199880f04120834445893f13ea25141a9886c86671c6415b804d003e3334038824d066a0ccc0e884a9061e330407783ad085e160400c83d983a22c1c2668a150be50eb60e88071049a013419a8209041a00f458384cd0be612041d5cb350b450cce6ef804c8633013400f8ccd04da01c419a8217043600cc01e82450b8a0c3c18c88a71cda22ca18cc04d003e040c038821b007a17141098033006e333412183350632251c4ac889707560ccc40f86c3075a0a8c48186b306410eae54d810512c90cce02685c500e2086c4ac85b907e2084c44b802f0036093419a812f076a0d942f9808b11e211a416a833307560f6437a825b06810f661f887710ef2012420643ab87863aea199c48f09a50c766768ad318a90c660268071043600f41098033006e006c00f8ccd049a07d419a812f1cda24fc44585b913ea396c4e08a470d9a1d4c40583c30c7a190438b82d50de628a425982fb016e0a8c3c386c3154e1c8a187c1d10952055a136c07111fe0adc18787e9042e086c136430f80e20834105826d84da227a15bc11901c60912136c04d003e33344808071049a0cd4482803d0b8a243415b86ab0d7232f412282a306361b0c1da826d13ea26b215bc04d007a1714486801f199a2404038824303ea0cd416a8457056e1fa453483650be60b1c66585b4858f) (ReplayFast.packedGroup 6 0xc7c11986e30e5a3aac4f5804f102237c442e404f809e00c409082dd0b720cd418f8223008220642fd842d0d8e17f41f78a8709da00bc03083c5147e34bc6898553025e180c371872d015e348c60081fb197215ec4bf80c91b62247c02a8c810b190186018833502420b7418f881904661b8c39689eb00c1013e020803102420b747558819066a0c7c119842d0d661b14371872d13d6013c030c8171be221aa027c04f1be220441db8431085e10943ff8b371c3a28d45e68b67042a1fb2027c85d037621c2020c00700620cd4371812113d6013c409804101d62182027c0070062010406f886080830cd4371812113d6001c020881305da278c3968cc304660624276801f00710106003804111361b8c0908335003601440a6815309d613b427388d111ae013c04080870466276c6d882d1053609540fa821b11ba0f1425382fb180201ba027c007066a04846f8886080830cd4371812113d6001c17280db184e28ac71188190466330c46b84eb09da007c4688039102601d40b088dd1b0e238a01cc3350242127c54a80c7180e066c28b8164806b21746db8e42806305dc36e83350062004c17582310082250c1068adc806300e40bb86dd066a00c422b80410cee250c12a86dd05962b7434886990b9e1b0439d4031809e07ac49f803105ca2a944534031807201b41db8031006a006c0bb8189009e09bc0f580071ba238ec1238061114e00dc1f2844502c223c40e0836080c307ac030893e82c31b3c695406d807207ac0bb833500120bb408c81f11ba2280402a8161084e05940368e3b07d501b607189b8809f00e40f581770dba0cd4445804f05da115c6e88055057e0584121806c82c300241f48ccf07d901b6214844b00d6236a027c0390cee0edc44581770082250c01c8031077e07ac49f8177066a0b0400882550b72088c2fd85df0cd618f443682c105060cd412a80710dba1a040f48df1015a0c5c0f686971a8100e60bb86dd066a250c00886190072222c0b0804f0486084c22b880e809f05dc0b0804f114e0d54436404f82ee1c6400388d9066a0214020880f10da01c4703806d009e07a20b0c20900f900e64a18619120200440f5893f007209140b0892f1a5e07d40f04161866a05dc36e81eb127e250c00886190072115c122880f02c208f2122c33502ee1b7422b807d041b07d472c820c847b07ac49f89430022186400d8037114e01860ff823c807324040bb8719000e236411982310496090c0f0892f02c208d44538085101e21b401c806103d108d636a88a083c305dc19a8305151234bc32381ff128a078445386f90612228411a846083e307c40bb423d83d624fc480812f1aa60bd46978ad6846b03240788d53114d07ae30b81ea841b261445341eb82ee1b7419a81eb00260bac118820d00822b744a141eb9c9205dc38c800711b207ac4078759010a229a0f8ce0716c107ae03a88a7000e06ec46c41e9866a1ed20bbc00711b2251c0978177114e073616a836d0de61194391829109bd05de436894706aa05dc1ac888b127e27d44a24177800e2364369860901ea05da0ddc615003905de4e7892e8083014402a8041101d02be19a8879015e251c09086e313d61fec5568d02815f04bc18283f1015e26844c28e67004a07dc3b1878b0f263184577818d0225040614a8e56815f04bc1f889a1130a399c0128176810b00bc09780af05da02146e8810113422614012887902ea251c0bbc16b03b61d7c547878a82eb0bb419a8a65093e08cc54a416b955e343c2e0875e82030bb40428dd1154a2a5a042c05502320cd404285b1029a037c43c408580aa38dc019c11905da0cd436e8175064500be01780851106001c4688033113e046417683350202038c0b5890d0dba3744191805502eb0d94719416b85da038c08c89b902b2001c46881498de60db45d94101800e234409781010c062432080c101134100ce08c82ed066a038410883090d561ac422b8323018e08cc0cd80330111021601782ed000e2344097808500aa37444868149113e180c40c8a2312022e042544149954a26ba042c02f000e23444bd812f0292180c4868905154a227c0708084829300bc08c82ed000e0cd407189b9029a054c0c884a902d200cc0eb4101819202165b0886480eb03c4369816a80e30acc654404185d63742017c02f121100de36a816a805f001c468812f135e00bc44f803700821fa403e890d00ea01c203ec2eb16d60b2c6e8407583fe180c6a989c10942009c03a4041806e001c468802f113e26bc30a812f003601044868603094201c403ac1ff1aa626a47568a47016a3112038c2d506da01364c284bb1341010600388d1066a0144552888305820954119804d1202088c2dc85fb0cd61b7438c812f008223fc079807102a6053425481a30a8a0e8c485836501522962038c0f3120219ac44186dd003616e4081811d062a0c5c044806300720efc1ef8cb50bbe28fc0fd863d050607c4038855309a2124403a848f040e00342be890b0dfe14ec54f407589fe20243668207121501c636e87430dfe07b2020c2330dba1c640208103062e28ec2a987430e7e1b9453a853b1806242a020c3350081013619a8121008337c44324037805e095c44f402f92de00bc17289af0b72001c4688335025e00dc07a80f10c061fa405082310dba2b7201bc2e5000e))) (q (q (ReplayFast.packedGroup 6 0xd7407780eb038a1e344f2409f8d9a2ce42548471066a2eac1ae80ef159603ac0e286c7033a055c04f8dd081cf0554092887f02ee039c4c281fb00ea0d941b688970dba1be45d58a9f0e7a151c0324075973a0b5417b80cb01a22a4437b83a3074206ac48d876900e9039e0aa817708e2049443f888f01ce223c16a82f7130a12ec44b83d71125039e073836506da225c36e8bab153e1cf42a3814082ef0554092887f035e11941d488970dba2e741d1836506d21be4449894f01522d1c50c4155824a0bc41af412590fe05540c48895024a20ec0bb86e715d22904221836d15be1c844ce85010c3e1f5a0dec449098905de0aa888910f605dc44b412590fe062444a887b02aa22240de8897024a0d820dec88910f60b9419780f50daa0c0c3de86e7111221ec172832f01ea205444586d5060607d42ea870b0fd609241b68b8115be15843eb41998d7e125c24d86b90daa0b941968613060603d4559861a83132ea443d401385ca1b5436e86c908e22eac54f80130c3606642f484c480271b5417280130016172c0f78997060228720bbc12510b505d629d8a0482e713cc511415593ae21ec441887f13f21fe4015815502cb2a3c7234155911e1ef436988a10fb2216a0a9c49b1709050632a8e02824714dc37e8499139903fe003883a81e312a43ab40eb838a12a427885a681c3133451083b481bf138c4c040ad8c7e191448740a593fe03fc260407f86620c7c1da893103a6002400982211d9501b61da81cb06c5018e2d4811b08e213e2021c4850bd501062a385330b5100f65d48876806b16c40eb4031865e0b94052402d866a00c472780df008600b401a806c805b037c03f8043115200c40e780551c9e04bc01e860311661b74455833509ea227c01a814d115e0044240802d015900d602a833500fe145445481cf023200d4408818900c6010405640438062037c0e7805500fe010c727812f007a180c45986dd0056229424488ab066a22bc008860b090202b430c889f07e203840168adb029900b60158335028200b468789eb1022088c22b40e1839e01540568157075605cc2d140df808604bc01e860311661b740188dd10b9e1b0439d873d0ade022433c88ae808704bc01e8603116600c429d88ae808311f4187403d80860cd401e80f301c62044020811d0a2a03bc06f4041808600f407980e3102203bc01884a9000e0cd40aa81bd0081010e01e80f301c6204417581d91c9e22ac0158335060a010c02d8055027e227c6e88239116616e41f88d730ac22db42fc840b0cde19b41e1822b0f5e1e2201ec03109520cd401e805501c2022408e81bd02a1038601e805100b600c42548e4f066a08cc07080df01d6204424d84570d5633da075c087115208cc175820904c207cc7478c1881c3014402d84a9066a07142788151097e11341f48179084e299a06fc00706b900f601884a9000e0cd40a98cbf02ae04640e2803d1022010628a835c807b0cd401884a902a6046472788ab001600f433b8213097e21ec28d847115ee22c201ec335006212a465f8157039e02241198e4f115600ac264807104aa21ec410860b0bde157c06d803d08e215d4458804113ea22ca01ec5af007a259a06dc6c70d72171a057cba1173200e63ea8c988063393c0158039136a00ac38c88ab006204740818335113e22bc008860b1a1e0fc41118c5509aa19ac2a9855d0082022c02a831d04aa187c76440418dba173c3cc8dd0806b047408c833500aa2d0428a881080630cd401889e1063e08cc42e80350d0236dc19a802b0992010201ac33510ba00d46f88d1d0112204424d8122808305440a6805b09ed00c60188231066a010401a85ce80eb0a1c037c33f0d420d12018c02b00620e4c01c40318062001c19a806f10220bb422b86dd018e038c4dc819b073101be19a89eb0dba01060158039970222ca018c335005600c436e8395064a1acc36086c71b92132401c89b509ed00e60058dc900a2002426484f301e6227c0a685ef04aa086c33b88ab098a146c2c488af13e2004445883f10b7217e43a28c4c80630cd46e483650056031c16388b2805700c409086e3005613b401c801f0312309c19a89eb13c60ee40088041009e0d9453282d100a222bc17b80c91c6500e6018802b09ce01d402782ed066a278c119803901c203240c481210dc601bc270855309da0d9402080af018e394404240c7914a273c45940af80ea00c402782ed066a278c119803901c206240ba802b09da010438c808510b901d6027803102421b8c03784e10342018419a89eb00ea10bc2bf88030b9e390c06489a11b6d01d60188121066a01440578df100ea068c0a680c901e2268442e40af80620484371802b09ce13b40278041066a04bc1198393054e299461386c50106180c01780af116501d60208de9009d01be01886c70d62127c3718335024227ac35f86051a5629941198df100a2013c1b280410746068c0a68e3710b900ae027802b034637a4020402b809e00c4090833502aa00ac02d805513562994119818900de0222030c04f00621b8c090833509d601844d58a650466062403689db01120ec4037c1a1003e2cb2036c055039e0552030c03109d6013c3718121066a00ac6e481cf0626276a027c0310dc6048419a842d0d8e013c27589ab09b600ac2b881cf1b61013e0188121066a) (ReplayFast.packedGroup 6 0x7d40ff820103f209e432386410c92090c0d7825d0faa1d8c2498257049e0fc457042578a3a12aa127c257049e098446a885e84c3098449c83591149098613088d5119509866f38359114d09760d881a90eea096612283a084af00ac425883d107203ec11a424f94f6215a125c4ab091a122c4c14245852e294a121c5b90bbe178c11ec27907510886149822a84371b7436d88c081bf19d406f8bee842b138c33d4213909e1c2475f86a103fa0bd2106c1b914ed0136026820c81731bcc1698a2f068609643918b8d05ea02e428681fd0ed108361a988d6809b0134007418785aa107c12d86f50a960d040c38768809b0d4c1ac889b05aa153402689a911b9013602688e081d7131407584be84132a9400740eb892e13ea06ac2db06fa1bcc1a18b8b098d003e007887b01aa03aa0c4c49b092e04b2019c6d507b603f4261400f91261864019887d12e6062444a8209112e035443f88930e9a003c28d818913e22252104c03310fa0b4c17a897305a6280a0f8c2d303df1b9c520863f0c8a0bd457489fb0bb229343b841ed892e138c26041eb8a761d2a0f4c6270c4907861b8830c80430f3c0138021027503560c480d51129075e07a833b161506de23d811a82cf00240b34101809639a45fd876f0f1e1e5470884ab095a009c0588987020203620a6c14d0206239a0d6c8c30e0e19143c44189831200cc43e885b150a0d4c43f40ff8d66310206fc73b034215f2007c00f10b501360548a1e801f0044441803310fa0b4c17a80df004a03240078889003e06dc44586db009a03fc11481ad10761e2c2a784e7016202dc36884bf130223ec473888f04920efc08f855306ca182c417887f0b721aa437585df0c8a1c143c489490b1906b601280cb0ebe04c6376804481ff0b4c17a802501fe2b3c3c58987026206b408a83f70e1216fc30f85fa809b07ec02641b7804a00cc43e88ed07e2399c3c581db02d5037e012803310fa003c44484f10a7600440eb8883003e06dc1b288cf11ce076c08180b101be1e2c476888a836f0094064888903c207a452e81db03be28140db41d78a7613c4381803303ae2b9c43f81a5107507a60648889006621f40f08a5d140a222c4768a6e83c300cc43e84e30952222c476883a836f2abc44540df8db6037a099c4a50d51003e0db887b1542003c25281b710f6033c019887d05a60bd429085290dda25d43548621121d045637486eb0ee103fe16f8d7881ab00cc4df887c801f003c4ba404d8c2a223a007c0d51126186408a84a101fe003c026864d0baa180c43f888308722af4540848d121e2fe208ac1150a4a003c0268a1b15722a743b8864d078a0f342eb848d0f9a220c4c383f3026600cc43e8227026d045608a8705156d045644b800f009a1dc432685d5022a220c21c81b7157a2a0443d848d01a50456019887d05b6224c29d81150b7226fc43f81450d52122444541b7806621f44df80eb81d621fa07fc0d5001e224c026864d025e1fe430c8883146e2fe206ac63f0f4101362948ba2806700cc5fc89a10066013406a80fe80cb0b9459b8064809b00cc026887b01d70d2c42d407f877e3b1a032ccf101c10136032807f112e0d9416a804c80ff01fc44a803306a6216a03fc89300ca225c01982f111120e6c37380eb0c7a001c4e583310022275c44181e111160fc40db8e6d16da1754266822300fd078601983310e060bc4371872d14d20784266806c83c31fb442d80f913e2011428d83e3111d075e26681cb09e22cc20dbc3f1158610f43268561099d03ae0328a41112d0196449888901d601920aac74d082628842d440658066075c5aa81b700ca22540aa888f07ba196c4c289a113e207d4064851b0c6505560aa801083af1d3437f8cc482ab16e40328895086e05520dbc06500661d341c686ad0da2279c447867516aa10dc3a6882b0b7222540aac6ed05aa0bdc384863f0d5202dc4c289f10a06243a075c88900661d3436e838d0e021cf441589e70aee19ac44580eb0da2223c2dc815481d71b74019838d0e9a1c0439e85470aee019444a8579059a3384288849905aa1bb44d0885b18f603240db84170fa613ea032c0330e9a0e3438c86f9176a08ec4f3866b0cea03ac44785b900ca15dc4458155989e0552032c6cd00ca2d542a48716833b16e42fd8cb705260e820b2c1650ce505de2718c5c82cb0a5c14683a0828317e40a085fc82ab18644414141852a08aa092ca7f1cae040616b8ca081d7225c05486591b4634f45aa40e785ea32d463982d705b200a4549409f9a1e0404627403390fe00cc44489cf0ff200ac04f80e702ca220a073c7f90056049416a84891cbe0bd40fd81371c3a16e44bf86a90dee1bd43c483cb1d71027e4478617111e00cc44487f90056049416a88831c920bd44d08e1d01ae027a019c12505aa039c41d802b006622540a0888f0c2e220c72482f707e20bd401280ea828304940a089d7110505063768045120d00ce073883b024a0b544c282f700660094015888f0c2e392444183f101d7399c04fc26902d500ce43f81251076027c232889705aa0bdc06486cd0282220c02d84f3006603ac36382eb149e1fb20a0c125107600ac4c281fb05aa0bdc01284a10f16399c1f88e4681d70cd46e88cf100aa055c340885a813f0494178883b0056132419a809f01d602a444940eb8952)) (q (ReplayFast.packedGroup 6 0x1aac2fb873d06ca0e841d1861912b6227c0c188a284d3226c10d86b10d5a1aac182891311561b4445280c70096150c29d883d140a1ce427586791bb6136a10dc261114a1b4445586470ece269410d870e84c327243258643191206ca12ccc890ece221c2938ed0849f22bc35686ab0aa6150c29d88a710561cec3358619113e313c35188a28437149c443421585b60df451942098d9a11c462e86db0a862eac47d84110b4907a61f88c1318c10336066852912950766452804b107906f62e7873c831f19446da410b85361cea083c351001d02f65d780bb86a2082442e409f892e085203dc5b914da16e42f183f11472343c1f885b90bf20a540fc802307e216e42fc85df081228fc32488eb04d21dfa024c0230b720ab404f820103f209e42ef85b91a1e0fc41e1807b009210343bf80bb08e6063c0c689790fbd01262dc8d0f00f60fc42fc8049017602f40f4830709a502f635384910996261c18683710edd02ee1f888a309aa12444c381110edd01261e183f111d6012461088a280931de44c38049020e134a04fc9c1013e0f241e182ad07e216e42fc8a47081a190405e804902162c740b28569100a158c05d410b87e2228c26a848f02161f9a05ec64107861ddc3bc80bb1842123c451409f80460f0c23987dd0fc61f7c15683f10b7217e4523877f0c8202ec33985630de20ddc39140778b7202f45368d0f07520abc03b81f900f501de1d482af05560e8c04f808b017a078c03b8d0f044616e453683f10bf2008c1cd8a471346270431e83bf00f607640de82590a76117c4b288cb16e6093a0dec0bd03c601dc04f808b0daa008c10d88c91d2611c419681bc84b30d9433583f10d3611dc12188cb16e610d4050824f8e3a35ca121ca9f0df61bf40728a74813f16e405e8a6d1a1e07fc55a82f507520b5c157807a811702f40f1807707e216e42fc866b14da343c011808b115e0ea415582af00f607e452389a30c7a027c23886cd08be1c5c34d84771771022e01183a3048622bc29d80bd03c601dc1f885b90bf219ac5368d0f0046244c04f84710d9a1be44fe863d1ada291c2ef81f9077e022c47683a3107a0d9425489bd0e75022e1f885f90cd6088c44c807b086a022c2e7409f8b7222c40ff8ab505ea0b6416b809e843702f42dc8a6d1a1e0ea415789610c8e29840fc892300f5078e25089cf151d02f605e8eaf0751041604e8898817b008c2dc840114da0ea41d182af017a078c4a1892f020a0db44a3410586ca008c127810506ce086a082c53b0b721cf439d85470cd619d46d585fb0446041432e8a9e820b09bc4a28105034a229c1728bd2849f1be4489894483c70d940118401003e09bc0f186db0a86092449b83f90a761be4502424989c623ea0f1c36d01422a9445940bd803e078c05e83650492093c1b388c0849f13ac36d854311f6135c49b86bf02e90926121836d1199090e668837315d502f61b2883f1096213405e885506e6125c42c86db0a8614ec43941e386ca0184425884d017a1b8c24b88fb0a86078c42c883d110207fc20341e3865a0b945348e7f0f6d02f642584e3109902ee32086490fa902de2dc876f0f561e143fe87e70c82291c0fc822b1a1e17ec336856a813b00b441e402380460ab42dc82588047090c1e183c50b72008c2fc85fb080602743d4808d0b22092405b852f0fe21db43208a4703f208ac04683a918720abc3ba40b78c8e298444381f90455027612185b9004617e420284030bf609841e483c3078a027413587ad0f561ebc05b86a903c61d8c16c80bb017a1e2412481a903621dba124c2490b2102f62dc8641049e18b205bc5b904da12543ea80b7017a19043168d53049f291c13881f519463364127426b8b72090c1e283c304c2008c2fc8403013a17ec1e4826b0d5209b43ea86410c5a35b4523827103ea328c64f824e813b1f9404e87d50dd21bbc29785910b1606a44a489d484db1424281858a84d7078c60e822a813b142c282858a8047008c20f809d035206c42b4825d8aae1bc45c7409d84860e8c12e841f0b7209ac3d5809d0ad21c7438d83730b1a163c28184030d522db40f18140813b16e42ac809d0b1a163c282850308061aa40f18b6c84d7201c440867284bb344423782498a02163a04ec18f06e2163c2018140811b06a40d887748047090c1e18249078a097432085b904860f141e1824904ba18a433682610792291c0fc808d0efa1f942978d11004602740d4826b0b19027668887630cda1e143b787fd0f5615ac2c6858b073a100c0a08c1d12f202f40f4408d8f521fd4136856b0eea023415781b108de32ac04e426d835230e40a084030b1e09ae0c783a284bb1f543b6825d100a1fc415786730a5e11b43f3424984de175432389f5134a0924568426184860f0c2dc83f11a1e17e4570829504c2191c4438a4704ea07e43d5814084c3343c2dc83f10bf20a54570824307920f0c1e28261055e09ac0ed8a470c821db43c48c7f0fe2252458c426b87e217e414a8ae100f625ac0d987750ec6307424881e880f70fc42fc82950282395c3d6849100f609a6269818d1145098668785b907e217e414a8ae104860f241e183c504ba19043148a4704fa07e41308e57092207a405d84d284c325ac1d481b10ef509763ea876d0f1220143f889490ce614bc1d28d1112ed090e2dc85e30bbe) (ReplayFast.packedGroup 6 0x21d205dcb2310e20d3405d437195d60dc41bc896506c629ca1bcca6b10f10dc61b88a7286eb01dc008437190f229ac463896486c729fc56681e086c312f44ff83e9084e11dc3a88c490b45078649a8d490229044608881e085031c6469e828106a9088642b804b1271071e37c8277153d0676422804b11fd04962dc812482cb07ec10185b905b223d43b187bb100e1ea405a812587420e8c65b8097038d02d641882210bf500a666b85b9156a291c4e082fd05ea191401482d7016a23d44cf88070f1605940ce81250bf50d5600b835484372194436885f0b720b4c10d898c86bf1b2c331853f13f90d762998b6286b722d445f804b107d0d5e136893286ab00540068351812a210a137c5b903d109b613688dc80e3112c22784bc809b09bc026406d84de01b2007c071001d0d3e518800e867f281c00742c38586003a199c515001d0c9e1378926863b29f4007431b9a7e003a162c2c5001d0ad615a800e863309bc551406780ce003a131c263001d09fe13f800e862b09bc334431386b6003a133c26f04cd0a0e141800e80d701ac00742c18ca6003a15ec661001d09de32f800e84e70b0400742118422003a129c355001d089636d86e08033006443a408f9cf20c0a00cc01910aa09cc470801d009622bc49b86d501f6023c5f2825311921824112427386a62584188834b00322154457826585aa0992109c2d305ea322417b81f7019622f44c4821284cb0bd44d084b103ee07f44be426189c6150c2d34253803a22bc00c8855009624dc047835517ca22b413989628033006419d833d043322bc00e88e08033006407680ef115e24dc00e88e10386001c46482d304c2094a00cc21911c20064129c35312c102e61be80b88033086447083110432238400388c904a622bc1698019025e254c1e8893709e6139c4d482f51212250c4aa81fd03ee1e2c26c8e6684a708641a588e0843300744578355001e023c129821904b2232210cc01d011e22bc1aa800f04ca0864571895516c227d44b1426584a60074457808f046a2cdc49b4253803a023c38188af06aa003c00c84a9126e26fc47e88c912c62d8457188a10da608965768974803308944aa8253115e1d6410c86d30c0e0c0c49b82e7011e1bb400c8c0300a2296a129c01d11c2070c0a8825302ad09864a982bd001d094e00e88e102060d4c1a7896104a6003a059c2f503ee07f417b86ed06820d0c12d827701661c343c58ebf0a4214a43b84253803a238400388c911ce28bc1b2837b12c60984129817e84c30f4464484b11aae1e7c1c24225844a0074470800704c9089611281c502ae015402888af011e098449b834b11c2273c4df896311922f6c6e8426189e22272112c5d504c224dc11288af0daa112426184c119ee05bc25b422584c224dc112826591920074470834f19a2003a112c0071446238411288ae84c309840ab805b12120f14132801d11c20b3c0ff8311869e003a132c8af06aa003c04785250c8e31c2130c4a103861a044708225139e22bc4b18355001e09944648261011d09961728cf0845f1744117826503e50c3e1db84c2860300ac45a42fb892e138c36d854309b50b7e41c810d10d90a6657a886115ce2342107c5c908be29d433a863b0d960d5c10782670ace0a6439f85731aa90b7652a88a4859724cc49f89571bce21c215bc1cd1081010e42a845f054a21640218841056e0d3441e8351001e287c5528850854b1be422f82b7054a194433a89fd0d5e1aac31d8bef0e760a842b782b38112182c50442a5856e0a9435586dd0ba60acc41f42a588be1be415b82cb0e7219e434782a50b510b2e22f85530a86151c2b7884d1bca1974140884b09120afc03986191146211215fc47715050ade27788388567215432c88510cbe003c6688a7a8553008c0ff80e6854f332441e42a5841a20e214fc3f11555087610e800e82030c2c080830c839b073441e8a790dce010c644870b14820a7c488839d0b0e1c8a14fc52707420ea40d8858712ee187c680429b852e1b9c32b89c512920ea2021c04310ae1b9c14b836d09be1c8a14bc6e719d60dd41c0427386da235416d82af04e5010e0218b53052e197442a42978086180c1b686e50e4219ac391855316a611c442a845f08ee1a6c2d482ab1c2d010e3018471008619fc428429388be2f1a021cc5b10aa16e42ea86030736117c54f863d0ca2197c32e85df001e03941df8d6d008620f407d883885230de4467828f00dd0a1e016889885031b342a485d284fb16140f68477027a16aa13cc53504d109d600b800d002a0ee2136c04b10a1069e0d383bc84d72134025892e84d309a429f847884d32f342778868834b0cf40bfc1d108b60ed202fc30504de1c0c44d805f04b222bc13483a302fe25340d28311116505fe0c1817f12d109a61b3889a813302645cf421b87e21a7434f8b1b155d076627a842103b1017e44d88a70ece017c10d8a710436146c2748269148222cc2a188af049f11ec127426989d2191c45588af125a11ec0638543049f14ec2d2421b8e1e191c4d9405f913e394c44d8ca3114e017c32387090e1e1a74375851b0bbe0efc1e183c5036605dc452405f915e226c134805f0da2244c455405f914e086c45280c71812017c1358553049e28ec1b2811112b60e82135c8a5043622bc063853b00be302445384890d5a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ea04dc861006a327c41c407f90c200d441c81af00522c8c43880c50046006c324807f004208f44e0407f964621c401486410c92218401e88790f8a09743b04035964621c406288610052006c011886505522174435803d01ea13cc19d81d700b632fc01a403d80522c8c43880c510c200f40118a0c807b00f40148b2310e203142dc8861003621ac57b88770b5a02a404d80cf10da35b42f085df10ca21740fa83bf084212fc03f80f510be203441c40cf964621c4062801b10d6100400f823f10da343c111802910c201ec1df85b9013635b42f0885d03ea07e4067885f124621dc5d588ed107212a419d8ac0819f1b7403f82e5065a08d42548b7e807b146c01e809b01ce146c0148b2310e203142dc801b10d635b442e86d50bc2177c08481f9077e10fc06781770fae14ac200886d0fde38ac62787ab130e0504313849117fd039e0148b2310e203142dc88610036008c2f085df0402033e21f83cf13ba1f1c3f78ca30a5d01fe36a82e50dba01fc1968303188e025204dc09b10e901fe36a80f508c601fc25f403d807a21d2054c23f09c6082400f403d8a0a13fc28d809b007a1c2443b403d8e8a00f204dc029164621c400d886b0c7a191c43b86cd0ba500f600d886b0d9a27f432885ba80532c8c43880c50b72218400d886b005200f404d887719ae25d44df86ed0c7a191442f870b10ea0b9428d87d70a02140c27f8b8f10f214ec36e80cf03460e8c1d4836505562ca443484770d3619ac55585fb07de088c11f80a8819f14ec00d886b04c22cc40bf886c815321b4584832881372ea4014403d805200f46448029003621ac36a8b2310e203144f8851b013620e407a80a903ea054c63689c0815300a400d886b01ea1b544308463019d026e4f88527164621c4430802919ae1e243cf89750e0a07843c7801b10d60bc406285b9035e267464f847f048a062c4a78093042204ec06480b1046a0574513885e809f03d4108823480532c8c43880c50b72218442e8e370152335c01481e1191235243d587890faa1efc402804f15d228b417a81fb024a091405a8949122e164404d87b8809f2c8c43883631072352464481e10036146c0278705008a03664fd80e6809f2c8c4388cd7009e03142dc801b10d6178408485df0e12034c1df89dd0d3e02c425f840109ce07a44364029964621c442e80a919ae38dc06285b90036036401481138bbe1c3c06fc43f0fad00a642e8e3701520364591887110c2335c06285b90036191443a87d70f121f54574870b0f5e1efc402887900521b94092853b03f60d9405a8a050c320c1410d40d9809e2c8c43880c50b72006c43586eb0e16146c28085030d520bcc4e080e7077e228c25f84e310d902a642e88750226217c00d886b10ee1b3443080c504ee02a40f288791a7a29d42e981330dba246459480df06ca206406c83a282272a14430404f90c22c8c43880c512e60bdc17e8cd710be1a9c16b82d90406034c3b1887502ca1eec3c9812506ca0ddc0f588390226013c30c81e883d70314591887110c225cc17e82f719ae059416c80d30f760494440829712ba36a20f4ce2b09a500e601c84d2831b3a443eb843b1b6505fe451886482c30b8c3b7413397562a7a06cc1af1071025607a80e901fa025473f407d88ee0d3a03cc2d506ce0c2c116807905220a3c0ae86f70681019637a88ee8037031400d806510c20d9c03e401b80ca218403e83a30742006c16d830a80370194430801b036221d403e8c390452253c30c861510ca3abc438401b90ea036431e806510c212844e78879003621dc02588390ca219745dd8869151214cc2a3886509ea093a06cc01b10ee04cc42e86cf00ca218425089cf10f22eac5b887170a6614fc4348875041e07ac06c8870826701944308a8500f90366436861903c62192057c32f161901f642f806510c2012c41c80af10ba0cbc25089cf10f21b7403e820b10de2eda03ec06510c2012c41c885f015e217417284a1139e21e400d887702c20cbc3678b710612118403e8874815f282c00d887706f2217c0328861009620e40158865015e019443084a1139e21e442f86dd003621dc5b8804b091238ac45181e915de157435285c1148a0bda057c06510c212844e78a0b00ca2184025883910be00ac244801b10ee21e45d586dd16e2219471588a303d22bbc0c685c10b7e2914057401b803625d2067c9bf10bd006e4f8817f003500e60c680388037116403288610e0a02ec42e85210a5218f4025883917ee033c16886a705c20b6c42f832f01b2006c25780c9004a270443886d3043a0c0a00dc01b077e0f3443886d3043a17c41848bd70779036642e8839065e1484294863d13061dac31f879110e20364369821d043e12bc184879d1005033e0328861009620e40be86a911a612241b2836710da3aac42f40bb8a4214a416a82f7019e035c35a813280cb0b0c05d887714820192161c2c310ba02ec43b817f17bd019605d887710f22cdc032417f8c8e2c92032c8750586217405d887700ca0e3442f86ed17be0b6c30a837b10e10196161885d017621dc0bf806510bd05fe19582c902fe038441c84130aa6150c5a5886c86570b0c19b885c80cb0e3419582c900c90dee2dc86470bbe1aa4251870c858702ec43b84a10dda0b544428c0303a20dec161887486f7263c43b43798152) (ReplayFast.packedGroup 6 0x36ac1aa84f50952366450b818b002101ae37c80130a8604cc57e801108be004c27285d30d9e1be40998bc70b3216742a3856f0a8600a40c1810f127e36ac07b88a70cf20b5417a808903fe01ac15a8740821f117c37c8133030613d400984e5178e154c244810f11462412087c6f90266060c00984f509ca174c367855318c22652031c2d502b5004e01486f908be17dc009846908ee120423d8597178e069403184a909d605ec0de818300de1ce4335868b0cf2174c04486b1033614646d5829f1bb901be1b2845f0df22f1c2fb80290d561ae439989fd01ee18f413b8a89118a237416d83f1031613fc17f8159061a0c2c0378409021e089c12d83c70782260a0c5c18b1bb906f637c873d0e7e1aac34589fc834b1b740de406388be1be400985970b2a0694335822500c5069622f86f90026165c5e385f708f6007c23b8029034a23745b188d10b72313c1d388d8834b1be422f85f7002611ec00f859708ee00a41aa83a70026117c37c85970b2a018e59f86950265004e22f80290e06069437c801308be1cf439f86ab0b3e1a244fe401388be00a403180810026023c0e2c5a9036f083400d401380c6117c01487030026012c02181cf034b16a40208268815309bc30a8ddc8027018c014845f002612a40e7875d0b51004e014845f00260a040c1401380c6020437c845f0bee00a432e827706aa010410686f91322060c05484210932004c5ab406380521be422f8063030611c409984a9038e16a432e819503aa05a4026882706a9018e014870300c60446299826880c71be422f85f700c6012c02184f502f6173c1b280290e322f1c2d481a3169e17bc233873315b21a6c14280f704ee12240c588c505b6228c088839f055e37743c084ff07cd018e2e783650df2117c2fb8029116a0b6c03188dd011e16a45a785ef0db61ccc34d88d90c7a2ac402184f515122342047c5330a7e2d8a031c0290df2117c149835f06b900a637c845f0cea1944099808f0e721aac4fe80290b2e1a6c3ad818300c618640bd40c9833a2342014c67508be023c39f80c9005217320c5c3c500f5032637c845f011e17dc33a865102661cfc39c818301ee34d436e8467023611ec0c5817b07e211a41cb819f0d5627f428d8a9d019231640a7418b8cea117c37c86510266023c39c818301ee1b742fb82a506b6012c47688d08307294446b408f8ca219d422f856f150615bc32886f908be15cc24085d301121abc355892a80c71be422f86510d36266c07b8401044a1ce439f86b70d761aac2f7875b0c7627f4031827f04ce146c27781e716ae0cec04740f788be1be41128619120203dc2a3856f08be1be411281831b56197415f418388be1be42b786510306174c35786ab0c761cec15082b28307194422f856f0ae62a0a07bc45f0df208942fb87390d5603dc277801a81ef1be45e380f70ba505fe299853f1b5505de22f865d0a7e1a6c1f08ad9021614b20b2c29911c1050612c895681f7226402f88b081df03ec00d40c580c212844e780c511a212844e789de818b0f140ff8c011a5e188c54085e30c82192406b87470d3a16f41258501130e1c7c6a88670817b03bc00d40b38622006a030c0c500c202f400c84cd02ed028630c801880c3006405088b302822594097806105a6006c0b288e5059220bc1b280b3062105de4728165814222cc5428060817b02f454b414d80aa053205ec0bd12ca018405088b305a6056e4d481538626006a05ec0a111662a5c00d8053127603bc05e88e5067a070c5858152817b26fc030ca97014222cc030814112ca02f40a9c131121902f605e80a1116605044b280610c2e15144ac4151802200620a2c353003501860308141803629ac00c4061818a018405089a111650186064806081cf130405dc4f1003502160e2801a80c3233419a896501ce256430b8965119a0cd400388e501ce256437680a1116601844868e490e16146c05d8709127618f425486d1098202144b883e281cf0284459801b120e0714595890c81c326ec0ab815100aa1e9a062c859017b0dc400c40b78396006a04dc8571d4a251200dc01b10e900a60e98a1480372c8c43880290736006c05e887680372c8c438801b10f201fc01489f517f101fe16a81ee807b2614376870913f6078200dca4b164621c4014801b154a21741a6891310ed006e00d8029164621c45ef810710ba04c443b401b8052006c435807f10be00f41b2838f0b9a288416d830d0206026c17d82de813712a419e8dec807b00a4164807f10be069401e85530a8621b416f84d50c3238ac008403d80521d345918871003621ac209873f144219ac0398aab007a21b47158421036d01fe014807f0dba0e3419880e11aba33c203fc2c9005100f611f8145003d00d64c289f10962355c0fe81f70fae056c4bf4029807a21e404d8e35018a00f443c80e70cde00d403f81a310c22c8c438802913ea21dc43a845f003616b44358b3110ca154c0c185a709c612a44368839122a01ec2b081ab078602da073c03500fe068c5918871007a21e401489f510ee031443a845f003616b44358b3110ca026c2dc8725189e154c43684e30b4d026e430803d06da21e203fc861007a244443c403590c200f443c8029164621c406285b9004600d441c81af00fe178408481f901360ab41578e190eea114c3b180cf9a9a)) (q (ReplayFast.packedGroup 6 0x77c0498a19068e1aa40c28138803b0b540a9811305ee03440658b9d130a07ec3b180750f261ea41b383690456257c48d83a90126007409c81170c32242c0b58010800b00640298a5100ca26144d08a571c3a28d4002407980a6019452889a1146a387452b898500320274002c45d009607ec06980050f361eec3d680c711960d9c0928078818f215c182802b148a004430c8489187e134a04eca351c3a006c5b3831280cb014c45880651b72006a032ca5114ae031c02988b1009620f400c809d0a36147429183d7115600b444c88d505b60d9c0d98b49061a01943ca8e10813b012c41e802d1132235416d8367055a0402029ca5100a62944292870b0dd232244e48af308821e24082809d113230e41b78917129239943c2409d94a2012c04e41058a4a1c2c64489c915e61a84374844107460e843ea814f0096014c082414f86160a24046414984a6006a09ec013003104ce29d8060824705844a7411386c60b5466b8cc914fe012c17a82f902421a74375811303f6081a090ccd70e161c2432285d9149a1f5a088c54300c1043e3608abe8217015c085814512ad042e16a87a31266015c08580071189042e00d8835062103de564814e81cb190468a40d5890633a44b040c993ee2902062c279003502a63738c10814b14e400d406f84c618ea020c8a3002100fe49f87731189004e0a2803f0a661bf40098061009a01040378499014a035444c40a58026018401f845f00de109c1218277008214cc50f80a5154a2312052c6fd093214cc06a406f88be00fc2998a1f002601840268057011e226c03788d6811f273c5284041802601840528041011e02a4301812f15f902a60a9808f11ae013444d801300c2117c01f8533143e031402b408f88be00fc2998a1f009a109c121863d04ee023c0098061007e1bf422f8427048609dc31e84990a66287c026836d0de630341d085530a3205641a28149068609c459d88aa8117227c04588aa8083117c01f8533143e013421380410d9a090c09189d304ee2cc40b68b56811f02a446e404180820134009806108be00fc2998a1f00ae186404740a999aa226a020c04d0026117c01f8533143e010c054851300360c4c565804100c102a6021845f007e14cc04285a6814b00fc2b6849d0dc60294021812109d6136a052c03f0a660134009845f143e029405484e3019102a601f85330ada1bf424e851908be05a42d340a5825e00fc299856d0dfa127428c845f0152169c0c880a48153004c030845f007e14cc50f80a90d9a015c02684e9011d0326274806100ae023e0478183139e28dc46840a9807e14cc37e804d08be1c5c5ab8276814b169c05581d4811f031c44d404d86b2006a020c0570c06226c06288d6807f004430a8619002601840a2845f0152039432e8477011e060c54f86e500820c4c02680a5007e1a6c155842a814b004c030845f0cba11dc15c869b0cd60db4390404188be007c0a2801300c202a407289f315b2197404781830d9a2a7c35f8041014a11dc5ab82730d3600fc04080870215029627181ed13020f840b6813d014901060a2801300c202a4072865d08be023c0c18a9f0d7e1af4366847713e601045d4835901ee1a6c01f8081010e042c39584e30191042e36681450026117c1b084a903aa2cf207bc251049a091c18c830303e62c0a047c1450026018425089cf011e015a064c4770cba004c03089f308be0f842d281970c160fd40ea40a98026018422f84290ca2090c02b8183139e023e578801300df03140a9406b937613ac315405791ba273c49940418d661b0438b4029867a2c1a009c0290026010431e8277069a015c2a38b6919aa063a02bc0570026117c0aa874f0379015e38a804180521c0c020811100dd0106009806b03a200a422f804100ae14fc1a68b65000e18545bd810719a2377202bc45f0026015c03581550ade0b34044869b0e6e2922035c0130df204cc22f82a5011e015c51080a90c3201aa054c2a5011e117c00980571442010401480f6811f1be4009802908be11dc240847b0b9a08ec0ba806f0ae614cc0bf8bb51b3223b45bd406f802612042e686f908be174c0de86ab0ade20b2035c1550b46150c27c405785762cba009c6f908be004c035813300ae14fc1af847715b20f8403781770216150c3358073137618641ab80c90b721c6404788d7151e2362047cc4f04d5015e04786f900d604cc009802908be2d8c00b800d002a0d5445b83b70772043c2a985430ade36ac05485d30d56015c6cc8c610021015e23d810b00ad02a60088029011e004c5b18355002a005c00683b70772043c2b7857308be1be4035815b0216015c6cc8133116e150c0548daa821719e4085869a82b7043c2b9806b0ade117c3988a82821f00a4047806f01ef1c0c134406f80d6004c37c845f00dd023e03580130df2117c2a3853300df169c0558b510ba501ae00980290df2117c32e806f011e2d8c2a38713049e16942d380ab11ae2344234806b037901be008806f04ee197432c863d002600a407b81ff0c32043c00b800d002a366411b8a89102d043e37c845f0a8e048c16e8a8902f503de008863d148e01be32e8659002600a437c845f1bba151c2998713049e16942d380ab037a24cc482846900d706940378b4e802700a437c845f0026150c2a384e5178e01ac32e8277178a) (ReplayFast.packedGroup 6 0x18442b8221003a22c4108845502460cb411a8a69012901862ea804906ca044c68783f104462aac335845502460cd4087831f0aaa0182089c02b08a9022e1748b5a808f011c17281130a3606940c0808b033e0ea41d182af055a1154235870a834b0e6c0258183035e02ea0cfc39b009602ec0c1415982b2255a089c113030305240234159937e2312089c08b008e0e6c09782e705d20d440258183012a23a41df86c70d6627fc6ad82e505a2044c465836707462ac40d784e31289044e5b780f98fb62312045c04d008f011c0a9801d008e0e6c02581830d821aec10c8013035e0e8c1b2836706da22640a782ed05d6065c11b807301f207544748d5b07b6022a023c01d1162011c4df8d1f1131011e00e88b102260e6c025818306d22e744ba86ed0e16146c2218159191203e46ad88e911560efc1ed8cd7113e1f9c0238d0a82b30e6c025801d1162044c1b68365030622c4376870b0a361b0435d82d101f2356c47488ab077e048410c89c1026604a60398196822700741cd804b03061b1c35982d10746267407c81a30176356c4ff88e903b2113400d81590dda0d0a061c8d9003a229a04dc09b06ce238a060c16d03160ed204bc9570092238c55280c28093012404b81e51161025e024808f03ca025c0098e4b0182004a065c0230021030636681d503de2e5a04bc39b04310126026842b06da255c04783a3012e012406088cb022606043b787750f561ec46b3821510021a1c11386291c5e097a060ca23058e00aa024c08f12ae1f2c1d181a312161b5442b899d017603bc06581ed098a2514226801b0182052404d804907a6232a010c6490041032e0cc849711960dcc04d40b1804e046c34d850f03760572013c6190026077401380cb0c7a146c05d81a4804f005c31e86d8802f186400b4015802a09d4088812509ae13842758191033e08240b68128802f005c327844f03ba004c1068bcc802f1a2422780b103e6005c49989050026146c31e81a5026618f428d8039127e2a742448b15004e0f040088c6107e2154c2698e67032206f41b288c5060e0c2c1138987022a1c1a058c013002e113c11282c10c3a076c099821f0d1200e4480851b11fe2c5454e863d034a20941e58027026600e448084890bb607e4114855309a202c44c186eb0e1908a60de8891117108960ed844f03ba366210fc12d024e36620edc0130a3618f400b81a50c7a076c1e282dd043e17840ff81dd067d087e31e851b18c9076e31e851b18e10696485895712720f146074039822204940d240178a62113c31e851b03b60b0418d8ddd04ea003400b80151b320874407870d0d3a1a7c37486eb0bbe00e400841db802618f428d81db0e1e255a0edc013089e0c5430e820d03b500e61f883c30072228a0edc63d0026242c008801f0b7208744a28d0f07e2313c52381db052a19cc10088070f56261c115849114bd087608881250491086e29884a901ea1b540068017002a0eec187420f81ea1b5422482a3158105ee0bf817b011106f609981bc841b18f467c420986aa2d8a0f9c12d024e37720dec1230349069e091816d033504fe41a89568217042c45540f38d9a14dc45d848480bb0bac118800b065a09541908d0500ba02040e3408386fe0c1407a8301066a03cc710889b19ca08c40418209041a23441928239024639b410780e391c2004c471408393da388411880f319ca0c1418084c901c60cd41bf840107f604fc10d813507fa069c04181f300222a6431b81bc827f388411880f319ca0cd41bf812313d604fc56e88e084370c141808e6d11c2004c30a88e313ea2372107ce21046203cc672837f0dda0b54106831f064a0d9435b8a8b03e5083608e813f0665082611884f300b60c7412a811d198217bc18f420782be324a073c4a9017a039a0f7c0bd0a9d029605289d283d702f405d84be81af0bf417a80d705ae260a0c2c185034907a635586b30b8e05dc04440ab8b4e02ac0dc808883cf0b041a741df8cd60a7c03941798d5a1aac0d280ab0336169c0b18b42803705e400d41b98372006a0e4c1c90035077629a801a836b06d400d406780ce006a0b7c16f003503e607c801a82e305c400d41c18382006a0e1c1c3003507562a6801a83970d2c00d40ed81da006a034c0690035071e38c8398837b1c6434241bb8e321602030c74300c1069639c806083371cf403041978e7601820c8c73f00c1063e2b780608317116c03041858cfa01820bfc39100c105ee1c7806082ef0e4c0304175872a01820b6c38d00c105ae39a806082d31cbc03041638cf201820b0c67500c101ce039806082bb1cdc030415b8e9a01820aac72700c1053e3a280608273058c030412d8e020182093c6ff00c1049636d806082471b740304117895209f2084c5b90211044e1c18d8880930abc02440e58dea0392070c33501c1041624582568203126c1a440fd8dce1c8206ac49b13a1034636a86388147028c30840cb8baa0352063c6d50e5500de07e80368187041c6fb409d825a030c5bc40758d561aec4c5401d83760072032c54700c10076243801c80a71b8c093857109b500760258153003a255c0298a7f0dda0b545ce89a1130a27c44ba80d10ebe110c0ee83470a0e14ac0ae879f0fe5014e0a9801d12ae269c0688a7f035e0ea44ce828b19121bb452b82d5130a0d9c3af812303ba))) (q (q (ReplayFast.packedGroup 6 0x48c19a808301c20204043823302ee07a408785c701b633dc07f81570aea16840cd404393be22d403a84a9004a004c668889b1386035403a8e4d008501d6030818301c600940b280130c8e2b144704025804a038a021c6d5095203d41848a2300ea11241818cf709821b0413d81570086044403585a1030901c601b82350246311c0748812804b0524012406d846602fa012c02511361284032c0650025019e47c801080cb0b543768121130900c60188018807304cc035830302c61b0401c4025804a01860998018804b004c0a488e10306226c012884100ab28dc57d402591c20a641e28c0117d232d405683c517d200942948b12808714f410d4015808613ac088812500721afc09684db0636005408f807c8087049c0b0803880830af4104403f8086215a01ac51b018a2c540938039128900c625481eb017a02ec042813316620f842d3844d07d2063c0328167003500961e28cd30bca177c5f980250b7a1d1c3b087a50409001e0b6818b0662001c09181bf144208cc4ec8321021e0bb40d381110255004e01f8041006222ac009895700aa00d403388dd000e0182033c03500aa0104009829b12ad00d602080311156004c4ab898f0069018620e885080ab00fc020801312ae00c44558055000e0994428405580aa24cc01f80311156004c4ab804111ba0074428802b066a02f44aa801100c22c2c48283f113e20b54376817d134226146ab8e6703fa07dc2ee40618026255c020806111ba328c0d183a907460abc3324061807e048c01888ab00ae2374030801d0176214404280bd095203fc070817700cd015e091818b016e05b419883b50592108c0c7819b032201463608127053a0ff201fc041118a014401f8031017222aa01fc051118a00c4455801312ae01040368851003a237405b8057017625542668b31007d01b602888c500da0cf402b80bd16b203c202bc05700a101b601888ab160a2372028c8c5006222ac0098957008201444288213006222ac428801d11ba0b4c020818b016e01b405d89551662241455a81fd03ee29fc75f81870022201c00f8071043a24fa038c10d15620fc44188c54806b25d43258643006901b601888ab10a20b4c6e14051918a0104030806d11ba014446280130281014603080bd010a12a405d81eb12aa2f8459883e10b4e11341f481110036014407b406d817a00c445581c312aa056c19e82c9076a0d940a6817a80c324cc02ac0311156004c4ab898f008300c44558041003a214402a801312ae018458288c500561b9c054870b19120322030c06d006222ac020801d10a201c40e081b5011201840bb898503ea36c40a1800e80e300c44558041003a214402a8079017a01b40308071008200c402a807912aa01b400989570dda22ac00e8851017a1c2c6448527161600444ba890515861932038c93f1bea2052036c0311156010400e8851066a0186009815880ab00c4455805503ca2f840304067866a36f42e3405580aa018601888ab00820074428808500c202ec25480bd03d6169c2d18a5d088a019c03688c503ca01946ee8123032e05844aa4067806222ac020801d10a2021403080bb017a12a42d385a300da23140f281a1010a01940bb808900ce029c58f801a80db004c4ab89bf0081018601888ab0082004c4ab8a5105aa1bb403088c5006222ac00e88510026255c158802a80c3004c4df8956808302cc46e401392aa051446e8031002601e436684a102a61c0c02488ab003a214416581d5017a01044d080a5130a13cc0fe8b67120a057c73340578062042a009c01312a9000e05885a28003000400180dc80ab23742668954807f0c14381813f1266027c01f40318062072c46e404194ea2554241814f0e2d00c6018813510a2052402081af133a25d464483a905160dac321864b055e1f9a020c39b006201b402a813506ae1b54376823500c206641368149017607b408084c5127e10dc1ea890512aa1c2c4ba86430fae1404281804080ab23140a487db026900c6038839b00da0524073813500621b5405780f880630e6c0368071067604d402b8a5101ce03f4462802b015e00c4081811d023207a40e0805500c2051c1fe832104460ffc4828b371655051e18b8add12a9018610b820b0ffd00c619d8323006205d40308b2703d102be19d83031a56082c3ff811908ae00c41208061015d04d6026895681fb1f6c0a440e787360524026895701ce015c09180f881cf1aac02689570d72052407380fd0246096446240fd8d561ae4073804d12ae052407c833b02e600ac7378134817f05dc1904071809a255c0a482e501f101b607680ef06ad00a65468191031e0b3408888a700ca154c00980290d5a1afc0938b6508ee1a6c03882bd095201b400883f1066203f2014c1910222229c0c782cd0aa6065c05f813907e200a407ec899107a043426a40a186ca05ec0b68481113216a42d182db022212a44538ab1107902660a380191162028444f83f114c603f4391866d0cde154c30a88ab0b72044c51c8099078a229425483a3113607442668b0f0b4d051e508813c822715942b08b1d0f0a191443381ac817f05b40918196811713ac0c78e0480c3051c0e089da80670cec02d817303ae185c4d884f30daa03d40c989570312130c01983bf011627040fa80be8043291c01089c08047175402483650046) (ReplayFast.packedGroup 6 0xe8c15682af16920d941b38015021201dc3e3802103f2114c0678986800f0014026800711c2001c002800b0d9a075444d8001017a004c0ff8a75029e1c5c0798bc48017001c470818300260004003889b03fe18644688d2f002100260ff82cf15f5001e002804d0032001400180790d9a075405e801314ea00040a787170c7a19743288017077e00741f480090016003424c80070c460a1a003c013060a0bbc00385de803b02f427980a50d05001600080030026006401c8023000a032c6b140058c8e001400e84010062128400886470065007600e86d501de007457b8b6f0a360efc075401d8306010c0ce40058c8e0014250801d080200b4019c5b913461c2438782010dd61ba42938044805b04dc00ec02d054e00740d78375113d00b6668805e8047000c01c80190002004c011802d006a00ec01980108077032c4854035805a004c0018001003200e40c18035119600ac03a8eb4806b3ad41e28105006a192432081b2806b0f140828c0f17e6148c0d9402d8026000c000803900460cec076803503061b54224802d007a004c0018001003200e4065803a807b004c00180010072008c076833b006a060c36a8305007a016c0eb84f302de271a01ec3050026000c00080190072032c043403b80e222e2011caa5004500e61938000806b191c4e4402d83ae13cc0b784c0804700b407d40178d9a1214474868d098900060a980170046007403080170046012c00181af003a004c00c89bf002216e464f83a319ae32240f08b9d196e1e3c3d58d490faa1f9c4028093016a000409d4023802e000c009803510ae006401c88cb0056004475a85b90046313c1d183a1051a06c40d4894e807300640a488b1002200ec0118eb4806b005c0018013007e006401e8c51003200f401c84a1029200d44f88705008f03640f0403998a2128401c8cc70e1e1c2410185270a3e1a74374804593ba177a01ec045026220f4108803c808b05244ba8035005227c201fc149000900f6077823500cd00e60a48035937e0a1a018c9c90305005e0018017002500a63828044804b052444d40178292226c01e88e2802b04e409440078b6e16e409c86c8800704f400a818b000605b4198800701820b24211818f032201440d340038026005400188cb039622c466880b28007005402b8003002a062c00c82c9002e02dc1da40178026005400c8003002e191c19b80110b72062c52381ff1132177c37682db11221c341bd843f0a060b743eb80290cd60392001c003002a05ec0e9818b0026005c00c84810b52146c57b401781660052001c01502f6062c088817f0026072c0598017000602ec323817b03a6062c00c80111ada0282001c12f03a6108c00c84810c3213e40014017802a05ec0c580b302fe108c0e5816902ba05ac08881d302da004c00c84810c321a6c0018017004a12a40508cd1107d009605984230dae13e43a0806902e20c5469c86310139006e29e83e0802b04f400a8025006200740238035007e22c44658b7300da066401b86d5002602ec0778149007206dc0f684c5084225141df844d07d2242c03d801b084e299c1e9403f802a1284009803f004a00c400e8013002a12840a489750c7e006430c8011113e007c10e88a707e206344f84035804a0054018812f006a007445880bb0daa03bc0f6809a80c30524458403f8c8e1c243758af71946037c5b740398daa02ec07784c0806300c401c883f10ae00940098015007e01664898012807f048c01f883d0daa084419682e5033208d40368095046229a44f58c471a0a044410e84e314860c7402c814b014e0ce408d8155103500fe48389b6807300c442b8035937e0092018c031002b04f401280350026060c00a804b007e010c04f4035802a060c009807d00c2358c264802b024a13ac0888b11078a01cc19d8d6f01da01ac00c81330072058c01a817880fb004c01280611ac6251403ac3c500f60542039c8cb19a203ea030c02500260184021807480c3006430c80430fb622e2021c3c516dd005601281830096004c0218111002a00fc03080190266028c172832d010201b430c8089033a12046c2851b0389018603e8182802b004c01280430152018427581110032186400a80ab02c601cc044801f011502a602180610306044427580850152169c28d8d848157073c50a40a9803213240158619010f26fc45c40438306010c135801900222a3c04340a3809620f455085210a52387451a8cd701ae07ec4c1409f8032021e30c819c80fb012c01f8067937e20fa021c18300ce010a03ac0190c3201c6017801080cf006430c802b00320044547802e8087010c4a280190c32242c0f180108087052402189bf1131010e00c8e1d19ae302402186450c3200440388a8f00ce22e2038c8c100cf243c55a40439c3a31cc387870901a614a408a402580c204f403a80bb00ce009408884e3015605dc0c8816300310096009802511c6191c03a80670086238403e889b10a601c2040c175166501b6091806c80cf018409e80750176010c45a8841004a004c470807d11361b5407781ed00ce108459889d3098212fc07f81b90392126c30983db0d06022411780a280cf236408688d103be019c0c88365040d01f666488e280eb004c01280431082060c4f680e3078a191c5f48d6b19a6303c2ef82010199010e03a84a90086)) (q (ReplayFast.packedGroup 5 0x340078001002a002c57440158002003400780130c8a18fc0a886e700120014008814911320dcc4a88ceb0faa02341d14011801a0014012400f80020124471400b8012149c28f80010dce000c009863f005203643b840038942000c004c009001600340c1400b800200540058009011e003444d8005002600644e582c5010a015415b400b800a0522004c0190c32003c00584a9000a00641398015002e006c36a80f504220cec1078009089213042268255004e0a0c04880108037006c00880010dce007c14388a706e6026200dc01b003a007e000807f00250076000888d050d006e000801f161e006c2a989208037125c2548d7d0bea1aac08b4017803200440098001001a234400788b5001612a400a86e70b72007c00b88d907e2343c2fc82270cda006c4e1889b01aa1b5407a800904f5006e169898c802f003400788b5001612a400a80170daa0cec3cb80c7041e002468b8575096d005e000801303e2226a007c0190c32002c0068019002a004c41b800f00220cd4015812f0002004c0178d731a1e313c14a871d09bd003e009802b106e0cd425488d10106038414280110002004c25486e707e235cc2fc866d022628e41df81ea8017006430c800d002a002c00281490942019444c89bf1135002e0068015000a0064139800b0022005c000801f0942138c24b86e31af6154c2a08adf00360004032800e80370014000821100ba0342007c36d1135002e00c8015001a004400086e7003e003c005801780020adc250800500ca052400985b900021b9c0618021113606ac6758c0d19ae044a005c001000a138c24b86e30036014c26e84d70aa615b438f82090cd60b040f384810ae6002c52186af0d5a01ba007c001003e001413986e7002e068c00084a1000a019401086d504220cb400e88a1032a052c00781c68043244444d401d8daa08441968037114203a449889e1012a204a00bc0050002138c24b86e300a6135c2a985930ada1c7c335869b03ce010200ac0010092038c006c0050165000e001852515d20002001c001011e000c002800d020e2f7c458400d91c62ea444d4003800a000404780b30006004a005cc5d088a1612004c0f5089233da002c059000a072c002800100920134471400794820002002c059000a0004024889b028a22c2002c059000200140a28096800b000400980490007018c4714001800202cc00181cb0001000e0098003154a244c4584003828a0006002800715e2000c00380050002004c47081ff14ea053c00481830d9a07544144007800a0134001800700260014000801900f2075436684a114ea053c38b863d154a20f40d78b9d0752) (ReplayFast.packedGroup 2 0xc8615000a054c003800d001e002c0098009000600043738ae90052011a005c011001a002c18280030306001400a800d001e054400880010dce002c18281cd19d62ba40098009000206bc322863f0a3e1dc464f8e19127a1e54049855b1a9500560278286801700140a9800b000f0034003800e8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h28 h29 h33 h44 h56 h58 h59 h60 h64 h84 h94 h116
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,Z883,Z1818,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z321 71),Z4004,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1119 94),Z2057,Z2853⟩,⟨⟨Z491,Z4106,Z491,Z491⟩,(R u94 Z1326 94),(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨(R u7 Z713 7),(R u29 Z1569 29),Z2434,Z3384⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,Z915,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z362 71),Z4023,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1169 71),Z2117,(R u57 Z2925 57)⟩,⟨⟨Z529,Z4123,Z529,Z529⟩,Z1389,Z2335,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z751 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2472,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3945,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z999 84),(R u37 Z1911 37),Z2760⟩,⟨⟨(R u65 Z424 65),Z4042,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1221 84),Z2166,(R u121 Z2941 121)⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,(R (R (R u29 Z1469 29) u30 30) u157 157),Z2368,Z3262⟩,⟨Z795,Z1723,(R u57 Z2503 57),Z3609⟩⟩,⟨⟨⟨Z284,(R Z3965 u14 14),Z284,Z284⟩,Z1050,(R u101 (R u71 Z1988 71) 101),Z2795⟩,⟨⟨Z469,(R Z4075 u56 56),Z469,Z469⟩,(R u57 (R u29 Z1253 29) 57),Z2222,(R u121 Z3040 121)⟩,⟨⟨Z638,(R Z4163 u56 56),Z638,Z638⟩,(R u94 (R Z1550 u93 93) 94),Z2394,Z3318⟩,⟨(R u1 Z823 1),Z1757,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z891 84),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u116 Z2674 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4008,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R u116 Z2886 116)⟩,⟨⟨Z499,(R Z4110 u56 56),Z499,Z499⟩,Z1358,(R u37 Z2287 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z720 7),Z1584,Z2444,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3922,(R u1 Z45 1),(R u1 Z45 1)⟩,Z935,(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z368 71),Z4027,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1177,Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z540,Z4129,Z540,Z540⟩,Z1393,Z2346,Z3247⟩,⟨Z768,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2479,Z3500⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3950,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u116 (R u84 Z1005 84) 116),(R u101 Z1936 101),Z2772⟩,⟨⟨Z440,(R Z4046 u56 56),Z440,Z440⟩,(R u84 Z1226 84),Z2170,(R u121 Z2945 121)⟩,⟨⟨Z581,Z4147,Z581,Z581⟩,(R u94 Z1537 94),Z2372,Z3294⟩,⟨Z799,Z1728,(R u121 Z2519 121),Z3641⟩⟩,⟨⟨⟨Z288,(R Z3970 u14 14),Z288,Z288⟩,(R (R Z1073 u69 69) u93 93),Z2011,Z2804⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,(R u121 Z1271 121),Z2254,(R u57 Z3110 57)⟩,⟨(R u94 Z681 94),(R u29 Z1555 29),Z2406,Z3322⟩,⟨(R u65 Z845 65),Z1761,Z2573,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z901 84),Z1845,(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨(R u7 Z339 7),Z4012,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1145 7),(R u57 Z2080 57),(R u116 Z2892 116)⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2310 101),(R u94 Z3199 94)⟩,⟨(R u71 Z733 71),Z1589,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z945 84),(R u101 Z1899 101),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z389 1),Z4032,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1205 u20 20) u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨⟨Z547,Z4133,Z547,Z547⟩,(R u84 Z1425 84),Z2356,Z3254⟩,⟨Z778,Z1641,Z2485,Z3519⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3954,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u116 (R u84 Z1014 84) 116),(R u101 Z1940 101),Z2781⟩,⟨⟨Z454,Z4067,Z454,Z454⟩,Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨⟨Z595,Z4152,Z595,Z595⟩,(R u94 Z1541 94),Z2379,Z3304⟩,⟨Z803,(R Z1735 u33 33),(R u121 Z2532 121),Z3661⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3974 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1077,(R Z2034 u56 56),(R Z2829 u56 56)⟩,⟨⟨Z480,Z4092,Z480,Z480⟩,Z1288,Z2262,(R u57 Z3117 57)⟩,⟨(R u94 Z695 94),Z1559,Z2414,Z3327⟩,⟨(R u65 Z856 65),Z1773,Z2592,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z905 84),(R u116 Z1861 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨(R u7 Z343 7),Z4017,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1158 71),(R u121 Z2096 121),(R u116 Z2903 116)⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,Z1385,Z2325,Z3211⟩,⟨(R u71 Z742 71),(R Z1603 u93 93),Z2465,Z3443⟩⟩,⟨⟨⟨Z87,(R Z3939 u14 14),Z87,Z87⟩,Z958,(R u37 Z1906 37),(R u101 Z2745 101)⟩,⟨⟨(R u1 Z398 1),Z4038,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1215 84),Z2158,(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4138,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1432,Z2362,Z3258⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3545⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3959,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u29 Z1028 29),(R u37 (R u7 Z1962 7) 37),Z2790⟩,⟨⟨(R Z461 u14 14),Z4071,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u57 Z1245 57),Z2218,(R u121 Z3036 121)⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,(R u94 Z1545 94),Z2386,(R Z3311 u124 124)⟩,⟨Z811,Z1752,Z2548,Z3668⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3979 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1089,Z2053,Z2841⟩,⟨⟨Z484,Z4102,Z484,Z484⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2273 u124 124),(R u121 Z3132 121)⟩,⟨Z700,(R u29 Z1564 29),Z2424,Z3353⟩,⟨Z871,Z1799,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,Z1819,(R u116 Z2630 116)⟩,⟨⟨(R u71 Z327 71),Z4005,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1125,Z2059,Z2855⟩,⟨⟨Z493,Z4107,Z493,Z493⟩,Z1338,(R u37 Z2281 37),Z3158⟩,⟨(R u7 Z714 7),Z1571,Z2435,Z3385⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3916,(R u1 Z41 1),(R u1 Z41 1)⟩,Z917,(R u101 Z1889 101),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z364 71),Z4024,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1172 71),Z2122,(R u57 Z2926 57)⟩,⟨⟨Z531,(R Z4124 u56 56),Z531,Z531⟩,Z1390,Z2340,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z758,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2474,Z3471⟩⟩,⟨⟨⟨Z141,Z3947,Z141,Z141⟩,(R u116 (R u84 Z1000 84) 116),(R u37 Z1913 37),Z2762⟩,⟨⟨(R u65 Z427 65),Z4043,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1223,Z2167,(R u121 Z2942 121)⟩,⟨⟨Z577,(R Z4143 u56 56),Z577,Z577⟩,(R (R (R u29 Z1470 29) u30 30) u157 157),Z2369,Z3263⟩,⟨Z796,Z1724,(R u57 Z2506 57),Z3613⟩⟩,⟨⟨⟨Z285,(R Z3967 u14 14),Z285,Z285⟩,Z1053,(R u101 (R u71 Z1997 71) 101),Z2796⟩,⟨⟨Z470,Z4077,Z470,Z470⟩,(R u57 (R u29 Z1254 29) 57),Z2250,(R u121 Z3041 121)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z4164 u56 56),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u94 (R Z1551 u93 93) 94),Z2395,Z3319⟩,⟨(R u1 Z825 1),Z1758,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z892 84),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨Z334,Z4009,Z334,Z334⟩,(R u7 Z1137 7),(R u57 Z2070 57),Z2888⟩,⟨⟨Z500,Z4112,Z500,Z500⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2290 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z722 7),Z1585,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3924,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1895 101),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z369 71),Z4028,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,Z1421,(R Z2351 u14 14),Z3251⟩,⟨Z775,(R u94 Z1634 94),Z2482,Z3501⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3951,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u116 (R u84 Z1006 84) 116),(R u101 Z1937 101),Z2773⟩,⟨⟨Z443,Z4048,Z443,Z443⟩,(R u84 Z1227 84),Z2183,(R u121 Z2977 121)⟩,⟨⟨Z583,Z4148,Z583,Z583⟩,(R u94 Z1538 94),Z2373,Z3298⟩,⟨Z800,Z1729,(R u121 Z2523 121),Z3644⟩⟩,⟨⟨⟨Z289,(R Z3971 u14 14),Z289,Z289⟩,(R (R Z1074 u69 69) u93 93),Z2022,Z2806⟩,⟨⟨Z477,Z4086,Z477,Z477⟩,(R u121 Z1276 121),Z2256,(R u57 Z3111 57)⟩,⟨(R u94 Z688 94),(R u29 Z1556 29),Z2408,Z3323⟩,⟨(R u65 Z847 65),Z1762,Z2577,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z902 84),(R u116 Z1854 116),(R u116 Z2685 116)⟩,⟨⟨(R u7 Z340 7),(R Z4013 u56 56),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),(R u57 Z2083 57),(R u116 Z2896 116)⟩,⟨⟨(R Z514 u3 3),Z4116,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1378,(R u101 Z2313 101),(R u94 Z3200 94)⟩,⟨(R u71 Z736 71),Z1597,Z2462,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3932 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z948 84),(R u101 Z1901 101),(R u101 Z2738 101)⟩,⟨⟨(R u1 Z392 1),Z4033,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1209 84),Z2144,(R u121 Z2934 121)⟩,⟨⟨Z557,Z4134,Z557,Z557⟩,Z1426,Z2358,Z3255⟩,⟨(R Z780 u14 14),(R u94 Z1647 94),Z2486,Z3522⟩⟩,⟨⟨⟨Z182,Z3955,Z182,Z182⟩,(R u116 (R u84 Z1015 84) 116),(R u101 Z1941 101),Z2783⟩,⟨⟨Z455,Z4068,Z455,Z455⟩,(R u57 Z1239 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,(R u94 Z1542 94),Z2382,Z3305⟩,⟨Z804,(R Z1737 u33 33),Z2537,Z3663⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3975 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1080,(R Z2035 u56 56),(R Z2830 u56 56)⟩,⟨⟨Z481,Z4094,Z481,Z481⟩,Z1296,Z2264,(R u57 (R u29 Z3118 29) 57)⟩,⟨Z696,Z1560,Z2415,Z3328⟩,⟨Z859,(R (R Z1787 u3 3) u33 33),Z2594,Z3749⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,(R u84 Z906 84),Z1866,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u7 Z344 7),Z4019,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),(R u121 Z2100 121),Z2909⟩,⟨⟨Z523,Z4120,Z523,Z523⟩,Z1386,Z2329,Z3226⟩,⟨(R u71 Z745 71),Z1606,Z2466,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,(R u37 Z1907 37),Z2748⟩,⟨⟨(R u1 Z401 1),Z4039,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1217,Z2161,(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4139,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u84 Z1434 84),Z2365,Z3259⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),(R u57 Z2493 57),Z3547⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3961 u14 14),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u29 Z1032 29),(R u37 (R u7 Z1971 7) 37),Z2791⟩,⟨⟨(R Z462 u14 14),Z4072,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u57 (R u29 Z1248 29) 57),Z2219,(R u121 Z3037 121)⟩,⟨⟨(R u29 Z618 29),(R Z4158 u56 56),(R u29 Z618 29),(R u29 Z618 29)⟩,(R u94 Z1546 94),Z2388,(R Z3315 u124 124)⟩,⟨(R u1 Z814 1),Z1753,Z2551,Z3670⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3999,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1098 u30 30) u150 150),Z2054,Z2843⟩,⟨⟨Z485,Z4103,Z485,Z485⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2274 u124 124),(R u121 Z3136 121)⟩,⟨Z705,(R u29 Z1565 29),Z2427,Z3372⟩,⟨Z873,Z1813,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3820,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z885 u20 20),Z1822,Z2639⟩,⟨⟨(R u71 Z328 71),Z4006,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1129,Z2061,Z2856⟩,⟨⟨Z496,Z4108,Z496,Z496⟩,Z1341,(R u37 Z2284 37),Z3166⟩,⟨(R u7 Z716 7),Z1572,Z2437,Z3386⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,Z928,(R u101 Z1890 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z365 71),Z4025,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1174 71),Z2124,(R u57 Z2927 57)⟩,⟨⟨Z535,(R Z4125 u56 56),Z535,Z535⟩,Z1391,Z2341,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z764,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2475,Z3488⟩⟩,⟨⟨⟨Z156,Z3948,Z156,Z156⟩,(R u84 Z1002 84),(R u101 Z1932 101),Z2770⟩,⟨⟨(R u65 Z428 65),Z4044,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1224,Z2168,(R u121 Z2943 121)⟩,⟨⟨Z578,Z4145,Z578,Z578⟩,(R (R (R u29 Z1471 29) u30 30) u157 157),Z2370,Z3292⟩,⟨Z797,Z1726,(R Z2511 u33 33),Z3632⟩⟩,⟨⟨⟨Z286,(R Z3968 u14 14),Z286,Z286⟩,Z1062,(R u101 (R u71 Z1999 71) 101),Z2797⟩,⟨⟨Z472,Z4078,Z472,Z472⟩,(R u121 Z1265 121),Z2251,Z3105⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4167,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1553,Z2401,Z3320⟩,⟨(R u1 Z830 1),Z1759,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z894 84),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u116 Z2679 116)⟩,⟨⟨(R u7 Z336 7),Z4010,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1139 7),(R u57 Z2074 57),(R u116 Z2890 116)⟩,⟨⟨Z503,Z4113,Z503,Z503⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2291 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z723 7),Z1586,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1896 101),(R Z2722 u181 181)⟩,⟨⟨Z386,Z4029,Z386,Z386⟩,Z1184,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨Z545,Z4131,Z545,Z545⟩,(R u84 Z1422 84),(R Z2353 u14 14),Z3252⟩,⟨Z776,(R u94 Z1635 94),Z2483,Z3505⟩⟩,⟨⟨⟨Z178,Z3952,Z178,Z178⟩,(R u116 (R u84 Z1009 84) 116),(R u101 Z1938 101),(R Z2776 u56 56)⟩,⟨⟨Z444,Z4049,Z444,Z444⟩,Z1228,Z2188,(R u121 Z2978 121)⟩,⟨⟨Z593,(R Z4149 u56 56),Z593,Z593⟩,(R u94 Z1539 94),Z2374,Z3299⟩,⟨Z801,Z1732,(R u121 Z2525 121),Z3645⟩⟩,⟨⟨⟨Z290,(R Z3972 u14 14),Z290,Z290⟩,(R (R Z1075 u69 69) u93 93),Z2026,Z2817⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,(R u121 Z1277 121),Z2258,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u94 Z690 94),(R u29 Z1557 29),Z2409,Z3324⟩,⟨(R u65 Z849 65),Z1763,(R u116 Z2578 116),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z903 84),(R u116 Z1856 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨(R u7 Z341 7),Z4015,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),(R Z2086 u33 33),(R u116 Z2897 116)⟩,⟨⟨(R Z515 u3 3),Z4117,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1381,(R u101 Z2316 101),(R u94 Z3204 94)⟩,⟨(R u71 Z739 71),Z1598,Z2463,Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3936,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z950 84),(R u101 (R Z1904 u69 69) 101),(R u101 Z2740 101)⟩,⟨⟨(R u1 Z395 1),Z4035,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1212,Z2150,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4135,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u84 Z1428 84),Z2359,Z3256⟩,⟨Z785,Z1657,Z2487,Z3524⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3956 u56 56),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1017 84),Z1957,Z2784⟩,⟨⟨Z456,Z4069,Z456,Z456⟩,(R u57 (R u29 Z1242 29) 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2982 121)⟩,⟨⟨Z597,(R Z4154 u56 56),Z597,Z597⟩,(R u94 Z1543 94),Z2383,Z3306⟩,⟨Z805,Z1749,Z2541,Z3665⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z3976 u14 14) u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1082,Z2048,Z2834⟩,⟨⟨Z482,(R Z4096 u56 56),Z482,Z482⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2267,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u94 Z697 94),Z1562,Z2418,Z3351⟩,⟨Z864,(R (R Z1788 u3 3) u33 33),Z2606,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,Z908,(R u37 Z1880 37),Z2700⟩,⟨⟨(R Z360 u136 136),Z4021,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1165 71),(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z525,Z4121,Z525,Z525⟩,Z1387,Z2330,Z3231⟩,⟨(R u71 Z746 71),Z1614,Z2468,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3942,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R u37 Z1908 37),Z2753⟩,⟨⟨(R u1 Z402 1),Z4040,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u84 Z1219 84),Z2164,(R u121 Z2939 121)⟩,⟨⟨Z573,Z4140,Z573,Z573⟩,(R u84 Z1437 84),Z2366,Z3260⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),(R u57 Z2497 57),Z3550⟩⟩,⟨⟨⟨Z189,(R Z3962 u14 14),Z189,Z189⟩,(R u29 Z1041 29),(R u37 (R u7 Z1973 7) 37),Z2793⟩,⟨⟨(R Z465 u14 14),Z4073,(R Z465 u14 14),(R Z465 u14 14)⟩,(R u57 Z1250 57),Z2220,(R u121 Z3038 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4160,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u94 (R Z1547 u93 93) 94),Z2389,(R Z3316 u124 124)⟩,⟨(R u1 Z817 1),Z1755,Z2560,Z3689⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4000,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1100 u30 30) u150 150),Z2055,Z2847⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2275 u124 124),(R u121 Z3137 121)⟩,⟨(R u7 Z707 7),(R u29 Z1566 29),Z2430,Z3373⟩,⟨Z881,Z1814,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z887 u20 20),Z1831,Z2646⟩,⟨⟨(R u71 Z330 71),Z4007,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1132 7),Z2064,Z2858⟩,⟨⟨Z497,Z4109,Z497,Z497⟩,Z1355,(R u37 Z2285 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z719 7),Z1578,Z2439,Z3388⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,Z932,(R u101 Z1891 101),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z367 71),Z4026,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),Z2126,(R u57 Z2928 57)⟩,⟨⟨Z538,Z4128,Z538,Z538⟩,Z1392,Z2343,Z3241⟩,⟨Z765,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2477,Z3495⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1933 101),Z2771⟩,⟨⟨Z436,Z4045,Z436,Z436⟩,(R u84 Z1225 84),Z2169,(R u121 Z2944 121)⟩,⟨⟨Z579,Z4146,Z579,Z579⟩,(R (R (R u29 Z1472 29) u30 30) u157 157),Z2371,Z3293⟩,⟨Z798,Z1727,(R u121 Z2516 121),Z3635⟩⟩,⟨⟨⟨Z287,(R Z3969 u14 14),Z287,Z287⟩,(R (R Z1070 u69 69) u93 93),(R u101 (R u71 Z2000 71) 101),Z2799⟩,⟨⟨Z473,Z4080,Z473,Z473⟩,(R u121 Z1270 121),Z2253,(R u57 Z3106 57)⟩,⟨(R (R Z651 u69 69) u93 93),(R u29 Z1554 29),Z2404,Z3321⟩,⟨(R u65 Z843 65),Z1760,(R u116 Z2568 116),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z899,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨(R u7 Z338 7),Z4011,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1141 7),(R u57 Z2076 57),(R u116 Z2891 116)⟩,⟨⟨Z509,Z4114,Z509,Z509⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z725 7),Z1588,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3928,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z944 84),(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨Z387,(R Z4030 u56 56),Z387,Z387⟩,Z1196,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨⟨Z546,Z4132,Z546,Z546⟩,Z1423,(R Z2354 u14 14),Z3253⟩,⟨Z777,(R u94 Z1636 94),Z2484,Z3506⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3953,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 Z1939 101),Z2780⟩,⟨⟨Z450,Z4066,Z450,Z450⟩,Z1232,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨⟨Z594,Z4151,Z594,Z594⟩,(R u94 Z1540 94),Z2375,Z3300⟩,⟨Z802,(R Z1734 u33 33),(R u121 Z2529 121),Z3651⟩⟩,⟨⟨⟨Z293,(R Z3973 u14 14),Z293,Z293⟩,Z1076,Z2029,Z2824⟩,⟨⟨Z479,Z4090,Z479,Z479⟩,(R Z1282 u93 93),Z2260,(R u57 Z3116 57)⟩,⟨(R u94 Z694 94),Z1558,Z2411,Z3325⟩,⟨(R u65 Z853 65),Z1765,(R u116 Z2583 116),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3898 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z904 84),(R u116 Z1858 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨(R u7 Z342 7),Z4016,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1149 7),(R u121 Z2093 121),(R u116 Z2902 116)⟩,⟨⟨(R Z519 u3 3),Z4118,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1384,(R u101 Z2317 101),Z3205⟩,⟨(R u71 Z740 71),(R Z1600 u93 93),Z2464,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z952 84),Z1905,(R u101 Z2742 101)⟩,⟨⟨(R u1 Z396 1),Z4037,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1213 84),Z2154,(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4136 u56 56),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u84 Z1431 84),Z2361,Z3257⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2488,Z3525⟩⟩,⟨⟨⟨Z185,Z3958,Z185,Z185⟩,Z1023,Z1958,Z2788⟩,⟨⟨Z460,Z4070,Z460,Z460⟩,(R u57 Z1244 57),Z2217,(R Z2998 u124 124)⟩,⟨⟨Z598,Z4156,Z598,Z598⟩,(R u94 Z1544 94),Z2385,Z3310⟩,⟨Z808,Z1750,Z2547,Z3666⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3978 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1083,Z2051,Z2837⟩,⟨⟨Z483,Z4100,Z483,Z483⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2270 u124 124),(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u94 Z698 94),Z1563,Z2420,Z3352⟩,⟨Z869,(R (R Z1791 u3 3) u33 33),Z2613,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,Z910,(R u37 Z1885 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z361 71),Z4022,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1167 71),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z526,Z4122,Z526,Z526⟩,Z1388,Z2332,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z748 71),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2470,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3943,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z997 84),(R u37 Z1910 37),Z2758⟩,⟨⟨(R u65 Z415 65),Z4041,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1220 84),Z2165,(R u121 Z2940 121)⟩,⟨⟨Z574,Z4141,Z574,Z574⟩,(R (R (R u29 Z1468 29) u30 30) u157 157),Z2367,Z3261⟩,⟨Z794,Z1712,(R u57 Z2499 57),Z3551⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3963 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),Z2794⟩,⟨⟨Z467,Z4074,Z467,Z467⟩,(R u57 Z1251 57),Z2221,(R u121 Z3039 121)⟩,⟨⟨Z626,Z4161,Z626,Z626⟩,(R u94 (R Z1548 u93 93) 94),Z2392,Z3317⟩,⟨(R u1 Z821 1),Z1756,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4002,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1104 94),Z2056,Z2850⟩,⟨⟨Z487,Z4105,Z487,Z487⟩,(R u94 Z1325 94),Z2276,(R u121 Z3142 121)⟩,⟨(R u7 Z710 7),(R u29 Z1568 29),Z2432,Z3382⟩,⟨Z882,Z1817,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
