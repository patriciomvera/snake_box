import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2400988 : Store4 := (node (node (node (node (node (lf 155653) (lf 990910679573102740) (lf 3375485) (lf 155653)) (node (lf 1253401) (lf 123710025195735) (lf 1253401) (lf 1253401)) (node (lf 102815948431523) (lf 1859763) (lf 102815948431523) (lf 102815948431523)) (node (lf 68723570810909) (lf 3178785) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 83572548509828) (lf 14564384921) (lf 1474612) (lf 83572548509828)) (node (lf 720662262378037388) (lf 876643) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16040452267) (lf 17114816699) (lf 16040452267) (lf 16040452267)) (node (lf 1450145) (lf 3506487) (lf 1450145) (lf 1450145))) (node (node (lf 12013707411) (lf 68725987057749) (lf 12013707411) (lf 12013707411)) (node (lf 53328528744465) (lf 8389501005) (lf 53328528744465) (lf 53328528744465)) (node (lf 12550840499) (lf 1148555360443678942) (lf 12550840499) (lf 12550840499)) (node (lf 1712265) (lf 3490133) (lf 1712265) (lf 1712265))) (node (node (lf 117110136283283) (lf 139103322218701) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557072931) (lf 1657395038999380016) (lf 3557072931) (lf 3557072931)) (node (lf 1531963) (lf 3514795) (lf 1531963) (lf 1531963)) (node (lf 15101206673) (lf 3359079) (lf 15101206673) (lf 15101206673)))) (node (node (node (lf 10872832132) (lf 12617996333166656897046) (lf 3506557) (lf 10872832132)) (node (lf 10330573015638421438472) (lf 140202833862815) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1417261) (lf 17047675094) (lf 1417261) (lf 1417261)) (node (lf 4228341791) (lf 3506473) (lf 4228341791) (lf 4228341791))) (node (node (lf 95118293049477) (lf 6376104027) (lf 1835104) (lf 95118293049477)) (node (lf 4228128799) (lf 129757540286628) (lf 4228128799) (lf 4228128799)) (node (lf 401455) (lf 14020102025499227553852) (lf 401455) (lf 401455)) (node (lf 1679557) (lf 3277119) (lf 1679557) (lf 1679557))) (node (node (lf 46732801122323) (lf 68725987057693) (lf 46732801122323) (lf 46732801122323)) (node (lf 15100813471) (lf 16980484301) (lf 15100813471) (lf 15100813471)) (node (lf 12550824083) (lf 1148553160883421374) (lf 12550824083) (lf 12550824083)) (node (lf 1925339) (lf 3490135) (lf 1925339) (lf 1925339))) (node (node (lf 99516339626117) (lf 139103053717661) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517413499043) (lf 1007667) (lf 99517413499043) (lf 99517413499043)) (node (lf 855786745484361882) (lf 3162383) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14430150867) (lf 3539303) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 11074084997) (lf 9076770979996205891734) (lf 3441023) (lf 11074084997)) (node (lf 120409073885339) (lf 106390194929471084095471648) (lf 120409073885339) (lf 120409073885339)) (node (lf 97318390292621) (lf 8389615675) (lf 97318390292621) (lf 97318390292621)) (node (lf 11732696719070832476190) (lf 3424565) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 11678236816) (lf 14832853147) (lf 11678236816) (lf 11678236816)) (node (lf 6375596055) (lf 196819964149830) (lf 6375596055) (lf 6375596055)) (node (lf 11879686289) (lf 16980590828) (lf 11879686289) (lf 11879686289)) (node (lf 117111747289221) (lf 3211591) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 46730922074117) (lf 123709890978005) (lf 46730922074117) (lf 46730922074117)) (node (lf 123705863905425) (lf 1957999) (lf 123705863905425) (lf 123705863905425)) (node (lf 1387141674136010772) (lf 8658067553) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 7315497029) (lf 3244383) (lf 7315497029) (lf 7315497029))) (node (node (lf 1237015) (lf 9298154428528259072156) (lf 1237015) (lf 1237015)) (node (lf 12148121765) (lf 1666398938913718322) (lf 12148121765) (lf 12148121765)) (node (lf 1126002723126591642) (lf 3227927) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12544200349672429731860) (lf 3482023) (lf 12544200349672429731860) (lf 12544200349672429731860)))) (node (node (node (lf 1677860873) (lf 53332287348761) (lf 116558702215196) (lf 1677860873)) (node (lf 1286173) (lf 1013431976714764448) (lf 1286173) (lf 1286173)) (node (lf 1062944631225090188) (lf 16980599003) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 17114325167) (lf 3359031) (lf 17114325167) (lf 17114325167))) (node (node (lf 10805715081) (lf 53332555816989) (lf 10805715081) (lf 10805715081)) (node (lf 14966579351) (lf 16040943787) (lf 14966579351) (lf 14966579351)) (node (lf 3557187603) (lf 2089087) (lf 3557187603) (lf 3557187603)) (node (lf 1753287) (lf 3342667) (lf 1753287) (lf 1753287))) (node (node (lf 46732801122309) (lf 121510733455517) (lf 46732801122309) (lf 46732801122309)) (node (lf 6644129827) (lf 8523735087) (lf 6644129827) (lf 6644129827)) (node (lf 20804157462) (lf 3252619) (lf 20804157462) (lf 20804157462)) (node (lf 1712209) (lf 3440993) (lf 1712209) (lf 1712209))) (node (node (lf 5838659603) (lf 69825498701911) (lf 5838659603) (lf 5838659603)) (node (lf 19864616996) (lf 2056419) (lf 19864616996) (lf 19864616996)) (node (lf 68723570860077) (lf 3424537) (lf 68723570860077) (lf 68723570860077)) (node (lf 990910679573217476) (lf 3252619) (lf 990910679573217476) (lf 990910679573217476))))) (node (node (node (node (lf 141839281831940) (lf 1761367) (lf 3391869) (lf 141839281831940)) (node (lf 10330573015638421454868) (lf 140202833862875) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 129204227498147) (lf 1728691) (lf 129204227498147) (lf 129204227498147)) (node (lf 68723570745373) (lf 3375401) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 9887797121270329483268) (lf 15101272277) (lf 1523770) (lf 9887797121270329483268)) (node (lf 990879889489084564) (lf 811043) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819226791) (lf 16846250171) (lf 12819226791) (lf 12819226791)) (node (lf 12752126112) (lf 3522871) (lf 12752126112) (lf 12752126112))) (node (node (lf 1220629) (lf 53332555767837) (lf 1220629) (lf 1220629)) (node (lf 10625473221738958618640) (lf 8389500973) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12148170915) (lf 1148555360443678910) (lf 12148170915) (lf 12148170915)) (node (lf 1777801) (lf 3539285) (lf 1777801) (lf 1777801))) (node (node (lf 86321931657349) (lf 123709890863261) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557138469) (lf 1657395038999150640) (lf 3557138469) (lf 3557138469)) (node (lf 94905178124558541550665770) (lf 3547567) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728595) (lf 3408231) (lf 1728595) (lf 1728595)))) (node (node (node (lf 872488965) (lf 9076798002144061571270) (lf 3539325) (lf 872488965)) (node (lf 7969714099905612644488) (lf 1008928926708973726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 59926672416811) (lf 8523849851) (lf 59926672416811) (lf 59926672416811)) (node (lf 8523341883) (lf 3522857) (lf 8523341883) (lf 8523341883))) (node (node (lf 112711552966797) (lf 6376087579) (lf 2064508) (lf 112711552966797)) (node (lf 6375612447) (lf 24025874530) (lf 6375612447) (lf 6375612447)) (node (lf 401453) (lf 14020102025499227422780) (lf 401453) (lf 401453)) (node (lf 1745093) (lf 3350935) (lf 1745093) (lf 1745093))) (node (node (lf 15944596496389) (lf 68725718556749) (lf 15944596496389) (lf 15944596496389)) (node (lf 10805813401) (lf 16980484269) (lf 10805813401) (lf 10805813401)) (node (lf 1387141674136125476) (lf 8658083965) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 15705260236) (lf 3539287) (lf 15705260236) (lf 15705260236))) (node (node (lf 117110136348821) (lf 139103053652125) (lf 117110136348821) (lf 117110136348821)) (node (lf 11611185315) (lf 811091) (lf 11611185315) (lf 11611185315)) (node (lf 1126004372998078634) (lf 3211535) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14698586323) (lf 3285391) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 11074183301) (lf 9076798002144061472918) (lf 85772107743256) (lf 11074183301)) (node (lf 102815008776339) (lf 106390194929469984315408416) (lf 102815008776339) (lf 102815008776339)) (node (lf 130303739125901) (lf 8523833403) (lf 130303739125901) (lf 130303739125901)) (node (lf 12819325103) (lf 3473717) (lf 12819325103) (lf 12819325103))) (node (node (lf 1140957193) (lf 14967070875) (lf 1140957193) (lf 1140957193)) (node (lf 6375858207) (lf 7181459499) (lf 6375858207) (lf 6375858207)) (node (lf 434227) (lf 16980590812) (lf 434227) (lf 434227)) (node (lf 14295801989) (lf 3227975) (lf 14295801989) (lf 14295801989))) (node (node (lf 46732801155093) (lf 139103322218715) (lf 46732801155093) (lf 46732801155093)) (node (lf 15100813465) (lf 909419) (lf 15100813465) (lf 15100813465)) (node (lf 99517749035156) (lf 3162371) (lf 99517749035156) (lf 99517749035156)) (node (lf 14832771277) (lf 3277151) (lf 14832771277) (lf 14832771277))) (node (node (lf 1677910035) (lf 1826911) (lf 1677910035) (lf 1677910035)) (node (lf 11611185285) (lf 2056439) (lf 11611185285) (lf 11611185285)) (node (lf 33539064504365) (lf 3277079) (lf 33539064504365) (lf 33539064504365)) (node (lf 12544182333624451366932) (lf 3539313) (lf 12544182333624451366932) (lf 12544182333624451366932)))) (node (node (node (lf 1188963496839159812) (lf 53332287332377) (lf 1277980) (lf 1188963496839159812)) (node (lf 85837127663781805736280084) (lf 1013431976714698912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1062946280693858444) (lf 16980598971) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 17114325151) (lf 3408183) (lf 17114325151) (lf 17114325151))) (node (node (lf 7674638256168252833928) (lf 68725718605909) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 18144022470681) (lf 1941613) (lf 18144022470681) (lf 18144022470681)) (node (lf 483379) (lf 69826438225983) (lf 483379) (lf 483379)) (node (lf 1630345) (lf 3375445) (lf 1630345) (lf 1630345))) (node (node (lf 86321931657363) (lf 139103053766813) (lf 86321931657363) (lf 86321931657363)) (node (lf 8338730055520019054755) (lf 16040935598) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 20804255766) (lf 3260675) (lf 20804255766) (lf 20804255766)) (node (lf 6510223437) (lf 3490145) (lf 6510223437) (lf 6510223437))) (node (node (lf 10256777031044749778962) (lf 69825498701855) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 19864616968) (lf 2056403) (lf 19864616968) (lf 19864616968)) (node (lf 68723570860061) (lf 3490073) (lf 68723570860061) (lf 68723570860061)) (node (lf 990910679573217428) (lf 3449251) (lf 990910679573217428) (lf 990910679573217428))))) (node (node (node (node (lf 1335429) (lf 52232775720983) (lf 3416479) (lf 1335429)) (node (lf 10330573011789929414664) (lf 140202833862871) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 129205167038635) (lf 1126035161941164210) (lf 129205167038635) (lf 129205167038635)) (node (lf 1564735) (lf 3408169) (lf 1564735) (lf 1564735))) (node (node (lf 95117487743109) (lf 14564368537) (lf 1736788) (lf 95117487743109)) (node (lf 990879889489084556) (lf 1925347) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16040583343) (lf 16846119099) (lf 16040583343) (lf 16040583343)) (node (lf 1613893) (lf 3391803) (lf 1613893) (lf 1613893))) (node (node (lf 46730922074131) (lf 68725987057741) (lf 46730922074131) (lf 46730922074131)) (node (lf 10625756950164884652048) (lf 16980484331) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12148170899) (lf 1148555360443547838) (lf 12148170899) (lf 12148170899)) (node (lf 972891882010476680) (lf 3359063) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 117108525703317) (lf 139103053717709) (lf 117108525703317) (lf 117108525703317)) (node (lf 3020201989) (lf 1007715) (lf 3020201989) (lf 3020201989)) (node (lf 94905178124558541550665754) (lf 3178761) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5839167571) (lf 3424615) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 2483101701) (lf 8191327264458147414166) (lf 3359103) (lf 2483101701)) (node (lf 102815008792731) (lf 1843297) (lf 102815008792731) (lf 102815008792731)) (node (lf 59926403964965) (lf 8389615723) (lf 59926403964965) (lf 59926403964965)) (node (lf 8523341871) (lf 3375413) (lf 8523341871) (lf 8523341871))) (node (node (lf 148437157003280) (lf 14967087323) (lf 2080894) (lf 148437157003280)) (node (lf 6375596059) (lf 24025776198) (lf 6375596059) (lf 6375596059)) (node (lf 401425) (lf 14020088513050138345532) (lf 401425) (lf 401425)) (node (lf 14295801989) (lf 3547567) (lf 14295801989) (lf 14295801989))) (node (node (lf 29139004497941) (lf 68725718556701) (lf 29139004497941) (lf 29139004497941)) (node (lf 10805813393) (lf 15906480301) (lf 10805813393) (lf 10805813393)) (node (lf 1387141674136125460) (lf 70927023841377) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 5436448781) (lf 3162463) (lf 5436448781) (lf 5436448781))) (node (node (lf 117110136283269) (lf 9298167940976811344076) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148056227) (lf 811059) (lf 12148056227) (lf 12148056227)) (node (lf 1126004372998078618) (lf 3244303) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14295916691) (lf 3375473) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 7231862348606289805445) (lf 53332287348821) (lf 116558433779736) (lf 7231862348606289805445)) (node (lf 981871590655615122) (lf 123710025212113) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1062946280693907620) (lf 17114833147) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12819325087) (lf 3506485) (lf 12819325087) (lf 12819325087))) (node (node (lf 2214731785) (lf 1810525) (lf 2214731785) (lf 2214731785)) (node (lf 12819095707) (lf 16040960235) (lf 12819095707) (lf 12819095707)) (node (lf 3959857203) (lf 139105000063196) (lf 3959857203) (lf 3959857203)) (node (lf 1630279) (lf 3195211) (lf 1630279) (lf 1630279))) (node (node (lf 29139004465157) (lf 123709890977949) (lf 29139004465157) (lf 29139004465157)) (node (lf 15100813457) (lf 1040495) (lf 15100813457) (lf 15100813457)) (node (lf 20804255794) (lf 3195139) (lf 20804255794) (lf 20804255794)) (node (lf 15906611405) (lf 3375457) (lf 15906611405) (lf 15906611405))) (node (node (lf 2080579607) (lf 53332690034775) (lf 2080579607) (lf 2080579607)) (node (lf 12148056197) (lf 2023635) (lf 12148056197) (lf 12148056197)) (node (lf 33539064504349) (lf 3375385) (lf 33539064504349) (lf 33539064504349)) (node (lf 12544200348022960848916) (lf 3359091) (lf 12544200348022960848916) (lf 12544200348022960848916)))) (node (node (node (lf 10268778629) (lf 14564384981) (lf 1409068) (lf 10268778629)) (node (lf 85837127663781805736230924) (lf 1013431976446263456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7449600047) (lf 17114816747) (lf 7449600047) (lf 7449600047)) (node (lf 140200551866543) (lf 3424567) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 1543675923) (lf 68725718605853) (lf 1543675923) (lf 1543675923)) (node (lf 53328528777241) (lf 8389501035) (lf 53328528777241) (lf 53328528777241)) (node (lf 417827) (lf 14093889002893577404510) (lf 417827) (lf 417827)) (node (lf 1712325) (lf 3391829) (lf 1712325) (lf 1712325))) (node (node (lf 117108257235091) (lf 123709890928845) (lf 117108257235091) (lf 117108257235091)) (node (lf 1351717) (lf 8657952877) (lf 1351717) (lf 1351717)) (node (lf 1482905) (lf 3449251) (lf 1482905) (lf 1482905)) (node (lf 6510223377) (lf 3514795) (lf 6510223377) (lf 6510223377))) (node (node (lf 87421443301523) (lf 12913288357932669026334) (lf 87421443301523) (lf 87421443301523)) (node (lf 162730942431240) (lf 2056371) (lf 162730942431240) (lf 162730942431240)) (node (lf 33538661785629) (lf 3522841) (lf 33538661785629) (lf 33538661785629)) (node (lf 972894631594852500) (lf 3187075) (lf 972894631594852500) (lf 972894631594852500))))) (node (node (node (node (lf 1335443) (lf 48934106488855) (lf 3441021) (lf 1335443)) (node (lf 10330573015638421454856) (lf 123710025162911) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 129205167022243) (lf 17114783959) (lf 129205167022243) (lf 129205167022243)) (node (lf 4228341807) (lf 3457321) (lf 4228341807) (lf 4228341807))) (node (node (lf 95118293082253) (lf 15101272217) (lf 1753174) (lf 95118293082253)) (node (lf 990879889489035404) (lf 1859747) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1450033) (lf 14020102025499227553884) (lf 1450033) (lf 1450033)) (node (lf 178125984538628) (lf 3211583) (lf 178125984538628) (lf 178125984538628))) (node (node (lf 29139004465171) (lf 53332555702301) (lf 29139004465171) (lf 29139004465171)) (node (lf 10805829789) (lf 15906726061) (lf 10805829789) (lf 10805829789)) (node (lf 12550824099) (lf 1148555359906676926) (lf 12550824099) (lf 12550824099)) (node (lf 181426532859980) (lf 3473751) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 117108257235077) (lf 121510330736797) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557072901) (lf 1007699) (lf 3557072901) (lf 3557072901)) (node (lf 138001260044443) (lf 3326221) (lf 138001260044443) (lf 138001260044443)) (node (lf 6107603027) (lf 3457383) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 10000343173) (lf 9076798002144061571222) (lf 3383707) (lf 10000343173)) (node (lf 102814874558611) (lf 106390194929471084095537184) (lf 102814874558611) (lf 102814874558611)) (node (lf 97318390292645) (lf 8389615707) (lf 97318390292645) (lf 97318390292645)) (node (lf 8523341855) (lf 3391797) (lf 8523341855) (lf 8523341855))) (node (node (lf 1433745) (lf 16846135515) (lf 1433745) (lf 1433745)) (node (lf 4228112407) (lf 24025874502) (lf 4228112407) (lf 4228112407)) (node (lf 11879702701) (lf 14020102025498287898684) (lf 11879702701) (lf 11879702701)) (node (lf 1613957) (lf 3227973) (lf 1613957) (lf 1613957))) (node (node (lf 46731190542357) (lf 68725718491165) (lf 46731190542357) (lf 46731190542357)) (node (lf 15100813469) (lf 1135037413930401964) (lf 15100813469) (lf 15100813469)) (node (lf 1387137825643986964) (lf 8658083937) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6241755205) (lf 3211615) (lf 6241755205) (lf 6241755205))) (node (node (lf 6641530511650192507012) (lf 9298167940976811278492) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517413499013) (lf 679987) (lf 99517413499013) (lf 99517413499013)) (node (lf 1126004372998013082) (lf 3260687) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12544200349672429731908) (lf 3408241) (lf 12544200349672429731908) (lf 12544200349672429731908)))) (node (node (node (lf 1677795333) (lf 48934106603545) (lf 1245208) (lf 1677795333)) (node (lf 981886983952621714) (lf 123710025212065) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1062946280693907596) (lf 16980599019) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 17114325179) (lf 3522869) (lf 17114325179) (lf 17114325179))) (node (node (lf 3288604689) (lf 53332555817045) (lf 3288604689) (lf 3288604689)) (node (lf 14966579355) (lf 15906726059) (lf 14966579355) (lf 14966579355)) (node (lf 3557187619) (lf 16980476124) (lf 3557187619) (lf 3557187619)) (node (lf 21878194247) (lf 3244363) (lf 21878194247) (lf 21878194247))) (node (node (lf 46732801187861) (lf 139103053766869) (lf 46732801187861) (lf 46732801187861)) (node (lf 1335331) (lf 909359) (lf 1335331) (lf 1335331)) (node (lf 170428463464470) (lf 3227907) (lf 170428463464470) (lf 170428463464470)) (node (lf 14832738445) (lf 3408225) (lf 14832738445) (lf 14832738445))) (node (node (lf 5838675991) (lf 69825498701915) (lf 5838675991) (lf 5838675991)) (node (lf 1425575) (lf 2023603) (lf 1425575) (lf 1425575)) (node (lf 68723570860085) (lf 3408153) (lf 68723570860085) (lf 68723570860085)) (node (lf 12544200349672429617172) (lf 3539315) (lf 12544200349672429617172) (lf 12544200349672429617172)))) (node (node (node (lf 10268844169) (lf 15101272279) (lf 116560312827956) (lf 10268844169)) (node (lf 121506572181645) (lf 1013430876934635680) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226795) (lf 17114816731) (lf 12819226795) (lf 12819226795)) (node (lf 1564849) (lf 3473719) (lf 1564849) (lf 1564849))) (node (node (lf 10403094675) (lf 53332555767885) (lf 10403094675) (lf 10403094675)) (node (lf 53328528777233) (lf 7315742765) (lf 53328528777233) (lf 53328528777233)) (node (lf 417811) (lf 14093889002893577404478) (lf 417811) (lf 417811)) (node (lf 1777873) (lf 3424597) (lf 1777873) (lf 1777873))) (node (node (lf 99516339626131) (lf 123709890928797) (lf 99516339626131) (lf 99516339626131)) (node (lf 3020202019) (lf 7449976881) (lf 3020202019) (lf 3020202019)) (node (lf 1474712) (lf 3482023) (lf 1474712) (lf 1474712)) (node (lf 15101206733) (lf 3539297) (lf 15101206733) (lf 15101206733))) (node (node (lf 86871620378770) (lf 12913288357382577635358) (lf 86871620378770) (lf 86871620378770)) (node (lf 102816082665643) (lf 1859795) (lf 102816082665643) (lf 102816082665643)) (node (lf 68723570810925) (lf 3490077) (lf 68723570810925) (lf 68723570810925)) (node (lf 990909030104334484) (lf 3219847) (lf 990909030104334484) (lf 990909030104334484))))))
set_option maxRecDepth 524288 in
private def p2400988 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3b607680f5001101ee02b843a8003000403d433d87c2103415582e5067901560338008808f015409c804680ab0fec02a814a89270b1c15441b3836603ce07982a8841b01c4106426b84b609ac0e54257854e0c12105c3330926095c0e5407f80fe082a24ac1e9043a10ba01cc03900410ed60d5820084d3109420d8269085507ce0ee81f2857b0af41da42c185820cba127c2c1049e0cba194c2c30651015602a8150818b03141de43dd81da03d41c7c1ed00110d96078840e807b00f40ac4335827e01cc0ac42c984d60b2419a4195815e020a002c10107ba00140ca849686a70e3c041401b80360d4c1b243dd800a0654015849507b9125e0758119059b0b1c1664495804e064a166c2cd0395124e19881d50665015602a8136832b024419283c9032911ce0d983aa83ef09040fb43fd81da054a060c0c10032021a173c43908060b9a177c43905dd0fee07380e106ad0efe1a583be87bb051c1ee43a382f611ca00bc019002e0ff2178c3fb07460bc2248c10502e10e7603b8219073911f60a6814b00aa11f2240c1ab03f909de13c827709010b1618b82c50661123e1358336891b07ec244c0610011105612683488773015c026841482470c2c1dc411f823e048c06d42e785ce0c9a11cc23904ee0a3a11ec2d5055502e611e8488808f011c0a6407f817201fa0dac43d07c205641568071036a08421fec3ef06d50cfe1fe833e80a30114028835489170fbc0ac4489861e0caa243c2bd061a0ca223cc15108f20532223c0bd088d0f060d683c0873b02f404140c5873a0312242c0eb01e60022241c46302b10dce11281fc800705640aa8003015e0dcc03d4361809e09341b0844c88eb051c23a436d87f60db41044481836e0ecc1db447f85d60c4a233c01700960222174c2e9067d0fbe09e813f06a90efe1df83d987de0b821bcc37907b10e86221845c86db0db41d0445f828a050c0044349842e0d22229c21b03ba030422f42298276062c0aa839d0451021600b8084889b0c440bd844c888b04ec2334405827601d422243b5876a08dc202845288fb03841aa445585820c9a072c0df06ae005c07240df81be03e2228c2a7055111160c48156846f063c0c6836a83e702fc149400d81f2003407d41f1846e0a3a0e7c3b503e2073c0f9440585b20cfa19ec2d506790ffe0f3823703e10ff622882e0875b0b241c0c2c503950c4e10d804f048607c2114c313018b0b5419f40ab80ee079410b839b074210e41bd836d03e2021404182090452006405580c504fa0eb41c0427b84ee09ec22943f98032030404443f78112020c00c835887e301a402f8008841b09cc0da820c87d7055422a80f887cf062c09d815487bb040422281ca86d305241b481ca879b0a9418243c98292051c0044137826e04e41ab43ab860607fa1b3c3ab06cd000e1f5800286e30fe41b843b387f20eca1dac3ff07690d561ff8354875b0ff41e6438b875a0e2a1d2c40507490db61ee83c886b70fc41f342f187ee0bc2016c36d0059000e1ad80028413085c104447b85ce0caa104c1e500ee08220b7c16f00590bd612682f488f304e409b80e706ad0d561aa800288ef0a9c06d4475820205aa222c32302d5045e0ea81d7022d0e461b0832a86d30c8c082816a818700b4061836907fa0e0217ac18100ae0e42109c2d5055d083610682f504250ea6185832a86df04a409682fd83220ea4016416f87d60dba0b4c16f05fa05a21dec13302a90e56099839084e302641384387870e03e21a4c1e503e10d1e099844485e70d241798346872305341c8839506550d4e1fe835300050ebe1fc83ae83df10140d283bd03dd11060a6844103e111ce18883b984920caa0e3c3b9038d103e0a081528733103c1cc815888e304cc0ac41f985ea07e222ec17708b911be0fe830302a511b615082a3086d11ae12081f085cf0b9c0f8443f826611921acc07500e60d620a7c133029d0e4e0bb843e85df053c17781f0870f0e4c1c3436186c207c21fdc07702ad0df6098812f00610de61fd837886c70d8c1be436b86d600b204bc0b7012d0d7e1af838688d303c40a94315862a10b21dbc3b7038d03f606580a681cb039407e4467830e05521bdc3dd06f505ce0b9813508890f1620783c488cb05fc0a543a986de0fac1d44463887a10021e0c06703f90efe1858328872b0fec2034361880e0d761fd83be83eb0e441ca835d06c2101c1e081f4876b0ed40e3437f86c20dfa0cac10102e1064e0c9819488c30c5c18c81ca88bf0d44120829281d303a40a9445d86220caa0fac1f505ce0caa0cac19500610e4e1af839288b707ac0fd445785fe0a9c22b81fc88b30604126832c85970b2c198445780ba002222ac43d0705114e01681c706d60ffc1da43db87ba0f6a1f7c40307dd114620683ec87cb0fec1f243a386c60e8a206c40f0819113e13c828e873b10441fd839c872f0d8c1cb438f871e10141bb43f585e20cac1fa840f080111062208394889b0934195444b85560bb40ac444980ee04ec0ac444784920a3a222c0e30295110e21a840688830d841e0443f826a0532201c40508050f8620783e0887b103c1cc4359800600b41aa83ff06d50d5e001835906ad10ee099814c887310141de44378006071c1ab83f9076d10d61ae8390886710141c7443185ae0aaa123c1db048e0a4a217c1ab03f1) (ReplayFast.packedGroup 6 0x86403b81cd088e012c1ea83df087a0d8c0604195823206520bcc1790845094612c841a81e706bc079424b809a105a11ec04f009a107a035c06b083508ae0f4821d090105f60d58023008d02760be809c80cb019420d40038802102c21e8397000505f60be82018402106a09ec25f083504de2018136807b0604219803c819f033c20d4103820604f20a1c14304ad04e61c78372826f04e41e0824b090e04dc1db41f184ea07c2023c0eb008d07ee0a2806102c502c6058827e83bb00dc08641358432013409a40e9875603a40ff41cd817a0b641bc839c81d303a40e6815280cf019c0fd41cd81660e3a0d9c34b0451042e085841c832b06cc20e4191865e1072002c00508390426084819481d303a420e418f872210720c6c3650839058e234841c82ab11d420e413d892e1072098c485083904be1b4841c824b0df420e4117822e1072013c02708390096012841c8227044c20e410f821e1072088c1110839046e097841c820b041420e41038206107208cc2c7083900a6014841c8203040420e411582321072015c02b0839043608a841c81df046c20e40b381de1072042c1310839014619a8159027a02cc028808506a902ce08e83a707620bb409d82ad036e082419d80b303210306060818f02b503fe09282da818708f420e403781fe107201ac0c3006a00dc07d410b86fa068a073c179062204ec0aa839b073e0e94201835f02c60cb4086810b01f1000e099800301c2052a001c133029610ec0738002829b0bfc0a6833e808f0b3420e403d8806011a001c03d000503c60a183fc813b048c1c28433068d026e15d82c30552025e078841c8113088c2174033812e1072005c0bd06f60dfc1ed8089013a026c14782930066002c0e6822b0319076e1a783e1067a0b540ee81db05560a8413d82770799059607e816481d703ac20e424f87420ca2122c12b093908f607e82ca846f091422a4233854608f2079c0f30839071e1208326831f122c11b418d86ce071a0bac2d5058604ac0ba82e1031a063c1f683f3087a0e2c19a80e4840303f410082c90662096c1c041078646051c08340bf83ba02fc14841fd88ce0fda0d6c1ad00da07f205bc233016e0a2a011c223004504fe0768152807b04fc01e420181fa0cca023c24f030202e40238487076d019e033820084230fe41bc845283d70934178418b84ba10ba068c0d103c20a72033c1ed035a002200ec067003a022a020c04106d905261f78154812705241088093006104b60c981a2802f02cc00b4019803204b203fc303028a01fa054c0a905f903260648287053905ce14c81d3053905961298332829f10f41f0844a81ab032406a8030826b06040b2402383d60944217400b8016073401140fd88c20994214831901ba0c5418d8261031603f424781350772104c0298418826b108c21284170836086c12182ef07360f9a07ec18b062a0c6406e83170636108c1f3839b0866053c0b981350086107420d802b04d603f20c5c421063203c406e83150636108c20e812b0276062c1f5431986320be41d6846103520aa2132c42908c2099419b442986320eb2037c09900dd103e0f081c48627078406a829c84c3098419b428d83020c4a137c28d04dd09b6146826c85170a34145429d853a10a214dc29b08510a6614c8428853f0a7c21440d181a210a206ac0d508510326064842885030a04214425584aa10a2129c25308510946128842881a7034c214421f843e10a2113c227085107860f08428852f0a5c2144295852a10a2143c28708510a26144842885070a0c2144285850a10a212ec25d0851098e131842884c3098421441df83be10a212fc25f0851033e06784288447088c214439980ee0e6219fc1ab044a115a197c06d081d04de23c83fb00b204da072c0e501f60064016431380ae0934220430f854e0022174c181049a0cba0bac30b058604ac16a834b067d04d609a8175029508460c9816c824704ac18940078302048a002c00702020014174407f80fe0842167c12b059d025e07882a5092500fe01f809681770c4405d405d861e0172194c13502ee052a07ac18d01e90046008803a817705e4194407580ea02ec04142cd859a1142071c0e3087d025e1198096888701dc0998399077510561de846308b9103615a81ca879b0b5c157412d825a03ea189c0e301f10ae60f282b906ee10e41894387879a0eea0abc157057103a60a180e886db00fc0b643538586060c19742f18872100c23d42cf81c604cc1c384648573013c1ce4107820e05aa159c3e1087a0b54225427d82660bd20e7c45d08860e4a0cac1d5059d05961a9843a82af0ddc21c80d9809e1052056c311042e079403b813b02ae0db4178839b074a10e40b18165045602b415980d904fa0f3c02881ce82430ae409082da815302a40ca435380ee0d4a1e6c3c504110b06166841c8497092c16043c1861e127a1c8c32309210b6610c844e847701b424441e786460f3202ec23b03ce0e4202ac05d00a903d6206843d05b203d2091c34d0245053611283c08273012409c814c881f03bc207449f84760caa24ec2c3077f0b541df43f187e2106a24dc41d083600141f8446f828205aa11fc23f03b60a4a177c43305dd04de09b814a87bb06ac23783dd03f91266221843a85d305ac1748170867b0b5419e42e9816a025207ac2e902a9)) (q (ReplayFast.packedGroup 6 0xac2005c2610016108c0a0818d032e097c0ce8041012a0b6c147400b809e086c124817b089a0d840f5840905d60f8c00582d305550066002804f043602f40a382d5003208cc15580a308fd0066185804f043609241f483e307ca0d8c21c840305ce104403a83ff046e0af200ac15f000a06ac0f48495045608740d68061061e08ec22f80ed08a207541a88099039208c41178109060a098411482530845004624c8420800b00540ae8011002a10ac2108005059e033c00f819b033e006200fc227003e024c06780a104c6072c01482a502160a4414e8027024900a602d809f0205009e16080f3037a0704023807d0115007e06781970226097c07f8290800b00140bf82448033009c00f803a800b0d2c18580cf036603142118185000a098c12a81cb058204bc1918107020a04c402d80b4800b001401882c0802b00440af8029084a10ac20b8015025600ac0c7842700ee085c028801901f2037401a842302f204ec05681590312061c055804501c900d610b807702c205040cb816b02a609cc021820901560f2c1e3815902b60d8c1ad82ed015100ae1a58174802b00a421280970122019c211813b0366063c00a8427046a095403b81e5042e0b040ac82a903de0e6a014c223027a01ac1da4015819e00fc04981bf0535004600a815d085610841678421085600540408029084a090409983510056004421181770622117420a80c7026e000c0c38189009201641c283d703ca085401a83f5047e07c4236402b88560d4406582290616031421181850346049404681690202043c02d802a8053032c0d5822500ca05342408265050207b409880e8802b02cc0af842b082e090400a835102ea017c21181410051017e09580bb01ce1004205818907160a22014c19704be09fc0b68121016d005620b80970122017c0338423062204ec1a880cd01e2054c00481af0052005404d81bb0386071c03f84010732109a066c3510122108c114813b0622090402183f1028e035c06683bb07860d7421e83e10716101c222840502b20c9c016807706b20ecc00681b705be0aba066c21b048207dc2358349034a078c213804704c209ac0a1406780be0c041538067001102ce21281ab02be01ac11580cd03fe08d4133825104d2072c20b80b3084e01dc068842302f20c4409d81590736100c070c3510655034603580cd0282079c1918153050603b40cb828a819b07b409f40c78482073a053c27304ae109c1c380d8814b09ac12c80d10541028612c82550531021607e8165075a0cc2002c005010a016c08080eb0219017e0a2805f02c5024e0678299007f033c13a803f024a066c148408f81c203e2042c0850326023a048c49b03190046065825f032e044c02d8093000a00440b8402b800a0244160826d0056045407780a102ce04040494091864a02440b880a7014101f603e80088023004408b40318122029406680c7032600c208dc0dd0551044607e82c5041503a61548119039502d6049810c816701ac07881fb02c600240ca847301d209440e540a7804e064a051c3bb07860d8c137408f816a0492002c0a7014600ac014808f0122072c002800880d3087c14c829f050e0784092812c80cf02cc0348152806f096c0368066800b0c8c0024031806200dc0b440e980d6099c0d880e881ff016c049c085024a046c046809302220282031c0ff05720984213405b80c6016c004411180520022029c4270842014c212410b84ea0a5c085402584c2009201fc027022200fc0534291819e068a13fc25f08dd084612f8290831f095c13080cf043e0c4c14e82990336077c12a818f04fd044e12f8112836b0b940da4171814205b401483c8822f0244046826d006200dc08b414784360842008c027014e0284048808f04da045c0088101001102d604680b48227051c0b840a5812204440528193022605a2147c19704f5014e029828e8543066c13f4291832e09fa147c443069105ae12f8277024205aa05bc25f04ee09ec13080b684cb099c01580a6833b097c0ce828e83a7099413f402584ae09fa008c02503aa074c00880ee851f00dc0b5428b811e05b20cdc19b033200c2144c43d066a1114072428584d6063e13281ca82f305e42154111804e029205ac0a5022205a204ac1050392063c0b580b501290a06128845a82e30404002809102e109f61a5827c815310c4054403b83c200ea137c0f503f901461c18389087a0f141f0837b02b6014422540ff850203fc13f4099813209ba04ac09901290286050841a814b029420d426384c6106a12ac2550835031e063841a804f009c20d409f813e106a014c0290835018e031841a80d301a420d40cd819a106a065c0cb0835016e02d841a80bf017c20d402b8056106a133c26708350246048841a811b023420d408f811e106a141c33906110a061a0842c84ff0d14216427b868610b213bc2f3085909d6144842c833b0674216419b833610b20ccc1990859065e0cb842c84d70c7c2164265863a10b2130c3070859097e190842c83e308540f8423786a208da09fc303027d01fe17b807e820707240814005828e001200ec2250039034611380d084b70e3c2464195854a065209bc433026d0966141842c84af0a142164253820205c2053c0a70835073622f80ed08ee0022051c0a30835030610f82810539012e124834d04f2) (ReplayFast.packedGroup 5 0xc2c10f800907da100419382bb001a049c09282e303b20322006c097001a01a408681a301de04140c981d703c203040e5400d81aa06840ee400987c20acc19e820d0425000e0038001000a000c20b8425047a09342108053043e095c13082110626108c0cd8393004a0e3417d843d041e01c42384003800e0014004834b082e108411e8181000500260038005049a1092003c0010356008c111800703720024006800f04ba072c15283dd00da018411d845f01da0aa415b82b5039a03dc017811f004209dc14a81c4801f088c01181ab011207e41da803705fe0c0c17d81ed01da01b4228800f0022077c0e54011838a00e414f400f856e0ad406d827b033203da006c0010012008c0d580050696003c11a825d05aa00341618010801f0004111800903560014044803705fe05f404d818302560efa004c0070372000401181ab000a0024007825d0842060420b81cb084e0134152801305520b3c08c401381ba05441c6843d00ee11c2007c0010446008c0d58005011207e41da82ff05f607b4037800f0026103c0e282a90336077c206827a8013001c0dc8001000a0c2c1a58015046a10841258008802b088c01181ab01120ed40f6806f001e07140ef81cb032a002e0c18244800f00041118023035600140f484950456062c11a80070696002c0d68061061e0b5404d800d00230d4c09583d8801b00cc0e5400b86960c2c1158043092a08d4210800983020e52003c22303d2062c011825704c20c4c0e5819b03a5000e00883a8800310ac00480050002109c0ae842103020924040800306a204cc0c08249007a001c1cd83e307ae11c41de80af00f2081410383cd055a0b94195840b072e11f405f836a800f092401e839b070a0f5c23883bd03e602bc03c800702520dbc01683fb049d001e047800d003603ea001c34d075209e419e8400800310ac004815d000a00242108007084a015c0c082490406020421d8003071a10f423883bd015e0d4402b818105d20cac05c81f5061a07441db83af06e200040d34007844202040ae8421030208ac02181e90492080c00181330876001c070838d04c206d2004c42b001600140048417084a055c2134009802a002c0028417084e0d4402580770432002400c8422801302f4124825f032e00241a984010816102421e83e106c60f6c225815b02b2021c22382d7002d00260fd819102aa002200cc3a30276120a00ac42b000a002c20b8421084e02f409a400b8856057c00a841706a20014212804f043602f410180190016060c0f5805d07360f8c1bb83d7066a0fe4233808300ea111c05883d1079e0f4c1d98357029205bc0db82a3023a))) (q (q (ReplayFast.packedGroup 3 0x10840c0800101a606ac011814d0266002c21980e302960b0408d400b83560e6c1c28471024601c40be801d00aa04e2004c00101a6089c002825704c20a640b980a504e1001e0008003000a0c2c2108181000e09f421240078356008c0a6824502fa0b0402a80f30271000e0008005000e000c0048425082e0034211800b084e03641dd843d089100360a08197014e05aa005c007000600240028001084a093410f825704c20c4c108819b0846009413b817b06220be417d828505a2083c0d4807101360cb40a784008013000c0038005082e10940058005049a0004004842701b201dc15983ba801306cc211834b05aa) (ReplayFast.packedGroup 2 0xc095837507060f541f684670106037c11c824705c201cc15f8436800f030c000400582220002001c0bd069e0f840ed80f504660a4c1bc81fc800310ac001815d0006001c00084250012109c0f2800508420604099807b051a0e3421a843d07c2101c2388207055e0ab417282f505ba1162000c0050006)) (q (ReplayFast.packedGroup 1 0x2740614003800602140004003800203f420b8005084a000c100833106660b141d6822d00c5000e000834f05aa0014212821b040202f4121804f000e) (ReplayFast.packedGroup 0 0xc0ae84210002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2400988 : (runProg 5 (evenMask 217) (s2400988,get4 s2400988 0) p2400988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h32 h50 h58 h60 h92 h94 h100 h114 h116 h122 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u114 (R u100 Z2676 100) 114) 116)
  have u120 := (R u116 (R u114 (R u100 Z2685 100) 114) 116)
  have u124 := (R u116 (R u114 (R u100 Z2687 100) 114) 116)
  have u84 := (R u116 (R u114 (R u100 Z2689 100) 114) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have u56 := (R (R (R Z4162 u60 60) u120 120) u124 124)
  have u19 := (R u51 (R u27 (R u20 Z926 20) 27) 51)
  have u59 := (R u57 (R u51 (R u27 Z3014 27) 51) 57)
  have good : Claims4 f s2400988 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2169 u122 122),Z3873,(R u1 Z5 1)⟩,⟨Z546,Z2409,Z546,Z546⟩,⟨Z1054,(R u121 Z2943 121),Z1054,Z1054⟩,⟨Z1519,Z3469,Z1519,Z1519⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R u100 Z2258 100),(R (R Z4031 u60 60) u124 124),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z699 u94 94),(R u57 (R u51 Z2499 51) 57),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u71 Z1171 71),(R u121 Z3144 121),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z3578,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩⟩,⟨⟨(R u65 Z421 65),Z2341,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z776,(R u56 Z2767 56),Z776,Z776⟩,⟨(R u121 Z1268 121),(R Z3258 u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z3713,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩⟩,⟨⟨Z476,Z2369,Z476,Z476⟩,⟨(R u20 Z866 20),(R u56 (R Z2881 u52 52) 56),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1447,Z3337,Z1447,Z1447⟩,⟨(R u100 Z2055 100),Z3784,(R u100 Z2055 100),(R u100 Z2055 100)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z2193 u59 59),Z3878,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z572 u28 28),Z2418,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1076,(R (R (R Z3050 u91 91) u115 115) u124 124),Z1076,Z1076⟩,⟨(R u27 Z1565 27),Z3514,(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩,⟨⟨Z290,(R u37 Z2278 37),(R (R Z4150 u60 60) u124 124),Z290⟩,⟨(R u7 Z713 7),(R (R u114 Z2592 114) u122 122),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z3180 u58 58),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z3610,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩⟩,⟨⟨Z450,Z2345,Z450,Z450⟩,⟨(R u96 Z794 96),(R u114 Z2796 114),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u121 Z1280 121),(R Z3262 u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u101 Z1901 101),Z3722,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z483,Z2374,Z483,Z483⟩,⟨Z895,(R u57 Z2925 57),Z895,Z895⟩,⟨(R Z1494 u94 94),Z3382,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u121 Z2093 121),Z3792,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2220,Z3883,(R u65 Z64 65)⟩,⟨Z635,Z2459,Z635,Z635⟩,⟨Z1105,(R u57 Z3112 57),Z1105,Z1105⟩,⟨(R Z1577 u32 32),Z3566,(R Z1577 u32 32),(R Z1577 u32 32)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z2311 101),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z723 7),(R (R u51 (R Z2620 u19 19) 51) u59 59),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1222 96),(R (R (R Z3206 u94 94) u122 122) u128 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1756,Z3644,Z1756,Z1756⟩⟩,⟨⟨Z455,Z2356,Z455,Z455⟩,⟨Z802,Z2806,Z802,Z802⟩,⟨(R (R Z1314 u28 28) u58 58),(R u56 Z3278 56),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u37 Z1911 37),Z3753,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z493,Z2380,Z493,Z493⟩,⟨(R u114 Z908 114),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1498 u94 94),Z3425,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2140 u58 58),Z3830,(R Z2140 u58 58),(R Z2140 u58 58)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z2230,Z3971,(R u20 Z158 20)⟩,⟨Z652,(R Z2484 u128 128),Z652,Z652⟩,⟨(R Z1127 u94 94),(R u121 Z3137 121),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u96 Z1588 96),Z3572,(R u96 Z1588 96),(R u96 Z1588 96)⟩⟩,⟨⟨(R u71 Z365 71),Z2333,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z749 71),(R u101 Z2742 101),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z1245 57),Z3211,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3670,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩⟩,⟨⟨Z460,Z2362,Z460,Z460⟩,⟨(R u1 Z830 1),(R u56 Z2815 56),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R u27 (R Z1365 u19 19) 27) u28 28) u59 59),Z3322,(R (R (R u27 (R Z1365 u19 19) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u19 19) 27) u28 28) u59 59)⟩,⟨Z2011,Z3760,Z2011,Z2011⟩⟩,⟨⟨(R u27 Z509 27),Z2388,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R (R (R u20 (R Z992 u19 19) 20) u28 28) u52 52),(R u121 Z2939 121),(R (R (R u20 (R Z992 u19 19) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u19 19) 20) u28 28) u52 52)⟩,⟨Z1509,Z3434,Z1509,Z1509⟩,⟨(R Z2164 u122 122),Z3854,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2170,Z3874,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z569 u28 28),Z2411,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1056,(R u121 Z2944 121),Z1056,Z1056⟩,⟨Z1520,Z3508,Z1520,Z1520⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z2260 100),(R (R Z4062 u60 60) u124 124),(R Z270 u5 5)⟩,⟨(R Z701 u94 94),(R u57 (R u51 Z2503 51) 57),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u71 Z1172 71),(R u121 Z3149 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z3579,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩⟩,⟨⟨Z440,Z2342,Z440,Z440⟩,⟨(R Z779 u32 32),(R u56 Z2768 56),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u121 Z1270 121),(R Z3259 u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z3715,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩⟩,⟨⟨Z477,Z2370,Z477,Z477⟩,⟨(R u20 Z875 20),(R u56 (R Z2884 u52 52) 56),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1469,Z3339,Z1469,Z1469⟩,⟨Z2064,Z3786,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2217,Z3879,(R u1 Z36 1)⟩,⟨Z594,(R Z2430 u103 103),Z594,Z594⟩,⟨Z1080,(R u57 Z3106 57),Z1080,Z1080⟩,⟨(R u27 Z1566 27),Z3515,(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩,⟨⟨Z293,(R u37 Z2291 37),(R (R Z4165 u60 60) u124 124),Z293⟩,⟨(R u7 Z714 7),(R (R (R u51 (R Z2616 u19 19) 51) u52 52) u59 59),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z3181 u58 58),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z3613,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩⟩,⟨⟨Z451,Z2346,Z451,Z451⟩,⟨(R u96 Z796 96),(R u114 Z2797 114),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u56 Z3266 56),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3724,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z485,Z2375,Z485,Z485⟩,⟨(R u114 Z897 114),(R u57 Z2926 57),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1495 u94 94),Z3384,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2096 121),Z3823,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2221,Z3939,(R u65 Z69 65)⟩,⟨Z637,Z2461,Z637,Z637⟩,⟨Z1112,(R u57 Z3118 57),Z1112,Z1112⟩,⟨(R u96 Z1581 96),Z3568,(R u96 Z1581 96),(R u96 Z1581 96)⟩⟩,⟨⟨(R u7 Z335 7),(R u101 Z2317 101),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z725 7),(R u37 Z2719 37),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z3207 u94 94) u122 122) u128 128),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u114 Z1758 114),Z3645,(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩,⟨⟨Z456,Z2358,Z456,Z456⟩,⟨(R u96 Z803 96),(R u56 (R u51 Z2807 51) 56),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1339 u94 94) u122 122),Z3317,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u101 Z1933 101),Z3754,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u27 Z496 27),Z2382,(R u27 Z496 27),(R u27 Z496 27)⟩,⟨(R u114 Z909 114),(R u121 Z2935 121),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1505,Z3427,Z1505,Z1505⟩,⟨(R Z2141 u58 58),Z3832,(R Z2141 u58 58),(R Z2141 u58 58)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z2236,(R (R Z3977 u60 60) u124 124),(R (R Z163 u3 3) u36 36)⟩,⟨Z675,(R Z2485 u128 128),Z675,Z675⟩,⟨(R Z1128 u94 94),(R u121 Z3138 121),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u96 Z1589 96),Z3574,(R u96 Z1589 96),(R u96 Z1589 96)⟩⟩,⟨⟨Z386,Z2335,Z386,Z386⟩,⟨Z759,Z2753,Z759,Z759⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3231,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z3707,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩⟩,⟨⟨Z467,Z2365,Z467,Z467⟩,⟨Z859,(R (R (R Z2855 u103 103) u115 115) u120 120),Z859,Z859⟩,⟨(R (R (R u27 (R Z1366 u19 19) 27) u28 28) u59 59),Z3323,(R (R (R u27 (R Z1366 u19 19) 27) u28 28) u59 59),(R (R (R u27 (R Z1366 u19 19) 27) u28 28) u59 59)⟩,⟨(R u56 Z2025 56),Z3762,(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩,⟨⟨(R Z515 u3 3),Z2392,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R (R u20 (R Z995 u19 19) 20) u28 28) u52 52),(R u121 Z2940 121),(R (R (R u20 (R Z995 u19 19) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u19 19) 20) u28 28) u52 52)⟩,⟨Z1510,Z3437,Z1510,Z1510⟩,⟨(R Z2166 u122 122),Z3861,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2177,Z3875,(R u65 Z22 65)⟩,⟨(R Z570 u28 28),Z2414,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1058,(R (R u121 Z2945 121) u122 122),Z1058,Z1058⟩,⟨Z1553,Z3509,Z1553,Z1553⟩⟩,⟨⟨Z285,(R u100 Z2264 100),(R (R Z4137 u60 60) u124 124),Z285⟩,⟨(R Z702 u94 94),(R u121 (R u114 Z2519 114) 121),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u71 Z1175 71),(R u121 Z3150 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1712,Z3591,Z1712,Z1712⟩⟩,⟨⟨Z444,Z2343,Z444,Z444⟩,⟨(R Z782 u32 32),(R u114 Z2784 114),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u121 Z1271 121),(R Z3260 u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z1866 100),Z3716,(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨Z479,Z2372,Z479,Z479⟩,⟨(R u20 Z876 20),(R u57 Z2923 57),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1470,Z3351,Z1470,Z1470⟩,⟨(R u57 Z2067 57),Z3787,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2218,Z3880,(R u1 Z38 1)⟩,⟨Z628,Z2435,Z628,Z628⟩,⟨Z1083,(R u57 Z3110 57),Z1083,Z1083⟩,⟨(R u27 Z1571 27),Z3563,(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u101 Z2304 101),(R (R Z4166 u60 60) u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z720 7),(R (R (R u51 (R Z2618 u19 19) 51) u52 52) u59 59),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z3183 u58 58),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u100 Z1753 100),Z3620,(R u100 Z1753 100),(R u100 Z1753 100)⟩⟩,⟨⟨Z452,Z2348,Z452,Z452⟩,⟨(R u96 Z798 96),(R u114 Z2798 114),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R Z1311 u28 28) u58 58),Z3267,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u37 Z1909 37),Z3750,(R u37 Z1909 37),(R u37 Z1909 37)⟩⟩,⟨⟨Z486,Z2376,Z486,Z486⟩,⟨(R u114 Z899 114),(R u57 Z2927 57),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1496 u94 94),Z3385,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2100 121),Z3826,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩,⟨⟨⟨Z87,Z2224,Z3951,Z87⟩,⟨(R Z647 u69 69),Z2463,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1124 u94 94),(R u121 Z3132 121),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u96 Z1582 96),Z3569,(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩,⟨⟨(R u7 Z339 7),Z2329,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z745 71),(R u101 Z2729 101),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z1242 57),(R (R Z3209 u94 94) u122 122),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1765,Z3663,Z1765,Z1765⟩⟩,⟨⟨Z457,Z2359,Z457,Z457⟩,⟨(R u96 Z804 96),(R u56 (R u51 Z2811 51) 56),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R (R u27 (R Z1363 u19 19) 27) u28 28) u59 59),Z3319,(R (R (R u27 (R Z1363 u19 19) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u19 19) 27) u28 28) u59 59)⟩,⟨(R u101 Z1939 101),Z3758,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u27 Z499 27),Z2383,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u114 Z910 114),(R u121 Z2937 121),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1506,Z3432,Z1506,Z1506⟩,⟨(R Z2142 u58 58),Z3833,(R Z2142 u58 58),(R Z2142 u58 58)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R u100 Z2251 100),(R (R Z4014 u60 60) u124 124),(R u100 Z182 100)⟩,⟨Z678,(R Z2486 u128 128),Z678,Z678⟩,⟨(R u7 Z1149 7),(R u121 Z3142 121),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1594,Z3575,Z1594,Z1594⟩⟩,⟨⟨(R u1 Z389 1),Z2339,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z771,(R u56 Z2755 56),Z771,Z771⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z3232 u59 59),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z3708,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩⟩,⟨⟨Z470,Z2366,Z470,Z470⟩,⟨Z864,(R u56 Z2861 56),Z864,Z864⟩,⟨(R u96 (R u92 Z1432 92) 96),Z3333,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨(R u56 Z2031 56),Z3763,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩,⟨⟨Z520,(R Z2406 u39 39),Z520,Z520⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R u121 Z2941 121),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1517,Z3439,Z1517,Z1517⟩,⟨(R Z2167 u122 122),Z3866,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2179,Z3876,(R u65 Z31 65)⟩,⟨(R Z571 u28 28),Z2415,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1067,(R u121 Z3037 121),Z1067,Z1067⟩,⟨(R u27 Z1564 27),Z3512,(R u27 Z1564 27),(R u27 Z1564 27)⟩⟩,⟨⟨Z287,(R u100 Z2267 100),(R (R Z4144 u60 60) u124 124),Z287⟩,⟨(R Z704 u94 94),(R u121 (R u114 Z2523 114) 121),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1182,(R Z3179 u58 58),Z1182,Z1182⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),Z3608,(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩⟩,⟨⟨Z446,Z2344,Z446,Z446⟩,⟨(R u96 Z787 96),(R u114 Z2786 114),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u121 Z1279 121),(R Z3261 u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3721,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z481,Z2373,Z481,Z481⟩,⟨(R u20 Z878 20),(R u57 Z2924 57),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1493,Z3380,Z1493,Z1493⟩,⟨(R u57 Z2070 57),Z3789,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2219,Z3881,(R u65 Z63 65)⟩,⟨Z631,Z2458,Z631,Z631⟩,⟨Z1103,(R u57 Z3111 57),Z1103,Z1103⟩,⟨(R u27 Z1572 27),Z3564,(R u27 Z1572 27),(R u27 Z1572 27)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z2310 101),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z722 7),(R (R (R u51 (R Z2619 u19 19) 51) u52 52) u59 59),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1210 96),(R Z3184 u58 58),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z3635,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩⟩,⟨⟨Z453,Z2349,Z453,Z453⟩,⟨(R u96 Z800 96),(R Z2803 u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u56 Z3272 56),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u37 Z1910 37),Z3752,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z487,Z2379,Z487,Z487⟩,⟨Z907,(R u57 Z2928 57),Z907,Z907⟩,⟨(R Z1497 u94 94),Z3386,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2138 u58 58),Z3827,(R Z2138 u58 58),(R Z2138 u58 58)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z2227,(R (R Z3957 u60 60) u124 124),(R u20 Z155 20)⟩,⟨(R Z651 u69 69),Z2465,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1126 u94 94),(R u121 Z3136 121),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u96 Z1583 96),Z3570,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨(R u7 Z342 7),Z2330,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z746 71),(R u101 Z2736 101),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z3210 u94 94) u122 122) u128 128),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z3665,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39)⟩⟩,⟨⟨Z459,Z2361,Z459,Z459⟩,⟨Z811,(R u56 (R u51 Z2813 51) 56),Z811,Z811⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z3321,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u101 Z1940 101),Z3759,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨(R u27 Z503 27),Z2385,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R (R (R (R Z968 u67 67) u84 84) u91 91) u115 115),(R u121 Z2938 121),(R (R (R (R Z968 u67 67) u84 84) u91 91) u115 115),(R (R (R (R Z968 u67 67) u84 84) u91 91) u115 115)⟩,⟨Z1507,Z3433,Z1507,Z1507⟩,⟨(R Z2143 u58 58),Z3841,(R Z2143 u58 58),(R Z2143 u58 58)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R u100 Z2254 100),Z4025,(R u100 Z185 100)⟩,⟨Z696,(R Z2487 u128 128),Z696,Z696⟩,⟨(R u71 Z1169 71),(R u121 Z3143 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z3577,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩⟩,⟨⟨(R u65 Z418 65),Z2340,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z773,(R u56 Z2757 56),Z773,Z773⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z3233 u59 59),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z3710,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩⟩,⟨⟨Z472,Z2368,Z472,Z472⟩,⟨(R u20 Z865 20),(R u56 Z2863 56),(R u20 Z865 20),(R u20 Z865 20)⟩,⟨(R (R u92 (R (R Z1444 u84 84) u91 91) 92) u124 124),Z3335,(R (R u92 (R (R Z1444 u84 84) u91 91) 92) u124 124),(R (R u92 (R (R Z1444 u84 84) u91 91) 92) u124 124)⟩,⟨(R u100 Z2048 100),Z3764,(R u100 Z2048 100),(R u100 Z2048 100)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z2408 u39 39),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1051,(R u121 Z2942 121),Z1051,Z1051⟩,⟨Z1518,Z3456,Z1518,Z1518⟩,⟨(R Z2168 u122 122),Z3868,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2400988 ok2400988)
