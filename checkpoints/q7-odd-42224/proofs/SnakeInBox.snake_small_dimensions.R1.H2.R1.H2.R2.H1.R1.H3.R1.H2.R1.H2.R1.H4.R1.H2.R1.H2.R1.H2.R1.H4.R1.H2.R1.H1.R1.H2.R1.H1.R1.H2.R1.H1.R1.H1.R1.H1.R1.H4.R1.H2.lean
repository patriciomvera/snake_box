import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 105564659515436) (lf 286739) (lf 286739)) (lf 8412526040113556504708) (lf 1630279) (lf 13503584176538449985582)) (node (node (lf 385041) (lf 15302418532) (lf 385041) (lf 385041)) (lf 16040452267) (lf 8855446076609906966728) (lf 17114816731)) (node (lf 118209782145171) (lf 279253966913945622) (lf 14967070875) (lf 3195163)) (node (lf 53328528793625) (lf 12953575583) (lf 59930162274341) (lf 12080021511))) (node (node (node (lf 2483134469) (lf 13087703092) (lf 2483134469) (lf 2483134469)) (lf 11879637129) (lf 43985364631560) (lf 16175194289)) (node (node (lf 3288473609) (lf 14362001487) (lf 3288473609) (lf 3288473609)) (lf 11879686289) (lf 1744981) (lf 69827176415294)) (node (lf 119307280507017) (lf 31339772813337) (lf 53332690001951) (lf 3260721)) (node (lf 106113677893785) (lf 35738356260921) (lf 15503777959) (lf 14228185172))) (node (node (node (lf 1122439) (lf 13893025846) (lf 1122439) (lf 1122439)) (lf 11745452195) (lf 1925339) (lf 2056437)) (node (node (lf 3422740499) (lf 16107864148) (lf 3422740499) (lf 3422740499)) (lf 12282405043) (lf 122610110882003) (lf 141304291655872)) (node (lf 10671579283) (lf 106115288703129) (lf 53332689952801) (lf 3342663)) (node (lf 3615787041520735256611) (lf 1153027620231119008) (lf 7315742763) (lf 100065759117336))) (node (node (node (lf 13490135177) (lf 125357211287616) (lf 13490135177) (lf 13490135177)) (lf 1062946280693907596) (lf 909391) (lf 16443547829)) (node (node (lf 1237015) (lf 17047617662) (lf 1237015) (lf 1237015)) (lf 270246767524986900) (lf 123709622493385) (lf 3326221)) (node (lf 6375596055) (lf 4362575917) (lf 9445746397715736690848) (lf 3342687)) (node (lf 10773348923200854310916) (lf 55531042054213) (lf 7315497005) (lf 12215091254)))) (node (node (node (node (lf 1335429) (lf 11543371820) (lf 1335429) (lf 1335429)) (lf 10846928735012479320070) (lf 98531217821735768159698950) (lf 140203907735783)) (node (node (lf 9961593105864873607174) (lf 1966275) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 5839167571) (lf 8255283261)) (node (lf 7896026205551489900678) (lf 135802505339063) (lf 15101239501) (lf 3178789)) (node (lf 53330676293657) (lf 140200686117047) (lf 486444291670442020) (lf 12885426183))) (node (node (node (lf 9463472261) (lf 116560312827956) (lf 9463472261) (lf 9463472261)) (lf 1450149) (lf 119310502125705) (lf 17248952529)) (node (node (lf 5436219409) (lf 15301640271) (lf 5436219409) (lf 5436219409)) (lf 132503030833297) (lf 46734747664404) (lf 140203773386943)) (node (lf 972865490711134344) (lf 3825655833) (lf 105784551419033653416149022) (lf 3277117)) (node (lf 123708011454621) (lf 292768064666533936) (lf 1892581) (lf 15033491552))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 7315529805) (lf 2056439)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 1499315) (lf 9076798002144061571270) (lf 3195139)) (node (lf 88521223397517) (lf 12819259547) (lf 6510215200) (lf 3260747)) (node (lf 15235063971) (lf 1597507) (lf 16846266603) (lf 109961363914776))) (node (node (node (lf 95117487743109) (lf 13422362691) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 1958095) (lf 17114783959)) (node (lf 47832446984211) (lf 1098979476296319140) (lf 1008925627905638600) (lf 3260687)) (node (lf 10805829783) (lf 35738356211759) (lf 6778806307) (lf 3285391)) (node (lf 99517413499043) (lf 55531042021381) (lf 130307900350637) (lf 13423050824)))) (node (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (lf 15503515811) (lf 8486466157489704943750) (lf 140203773485231)) (node (node (lf 1695889) (lf 116561655005256) (lf 1695889) (lf 1695889)) (lf 1369121227842879504) (lf 5839151123) (lf 884796)) (node (lf 18143619768329) (lf 7010591510958326464662) (lf 123159933780172) (lf 3260711)) (node (lf 10625756967207516225552) (lf 12819292319) (lf 1892455) (lf 1105987))) (node (node (node (lf 13221601413) (lf 126455917625396) (lf 13221601413) (lf 13221601413)) (lf 1515657) (lf 1695949) (lf 1007715)) (node (node (lf 11879456905) (lf 1966159) (lf 11879456905) (lf 11879456905)) (lf 132504104607889) (lf 1098997070630109380) (lf 9445881521099197104318)) (node (lf 972878685320454280) (lf 4362543129) (lf 123710025195679) (lf 3277119)) (node (lf 123708011454609) (lf 106115691389105) (lf 16175112393) (lf 15436144742))) (node (node (node (lf 9740205138888510980100) (lf 12885450816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3984766962290204688396) (lf 15906480325) (lf 2056419)) (node (node (lf 46732801122323) (lf 126458870415456) (lf 46732801122323) (lf 46732801122323)) (lf 1466515) (lf 9076798002144061472918) (lf 3285391)) (node (lf 87971467575436) (lf 104465551409306) (lf 15101321377) (lf 3211601)) (node (lf 1351717) (lf 811075) (lf 15772442795) (lf 117657945423896))) (node (node (node (lf 95118293049477) (lf 1695939) (lf 95118293049477) (lf 95118293049477)) (lf 4228243495) (lf 53331750363153) (lf 16577650871)) (node (lf 84023517546408279781031942) (lf 134152768102564) (lf 1794139) (lf 3195157)) (node (lf 12819095707) (lf 69823350956063) (lf 15772459235) (lf 3187075)) (node (lf 11611185285) (lf 125908377215173) (lf 130307497500845) (lf 14362574934)))) (node (node (node (node (lf 1089541) (lf 139649520484396) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 44535120453641) (lf 9372022478413690945710)) (node (node (lf 1695903) (lf 126457259802696) (lf 1695903) (lf 1695903)) (lf 12953460911) (lf 14295916691) (lf 69827243532351)) (node (lf 252219172996694024) (lf 9076653869361651826838) (lf 1826911) (lf 3326251)) (node (lf 106113677910169) (lf 140200551833775) (lf 60480052543526) (lf 1695751))) (node (node (node (lf 73735) (lf 12214362166) (lf 73735) (lf 73735)) (lf 96218878664867) (lf 1794255) (lf 811059)) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 51682885648454) (lf 141304358904001)) (node (lf 87421711769747) (lf 12953526455) (lf 140202699579551) (lf 3227973)) (node (lf 1335331) (lf 141300197695665) (lf 131956832239816) (lf 17046757502))) (node (node (node (lf 110511187370117) (lf 13893107776) (lf 110511187370117) (lf 110511187370117)) (lf 130303739076749) (lf 1695823) (lf 1859763)) (node (node (lf 46732801122309) (lf 16107995236) (lf 46732801122309) (lf 46732801122309)) (lf 29140480991253) (lf 119311441764505) (lf 3211529)) (node (lf 6375612447) (lf 137450900242586) (lf 17248821457) (lf 3342675)) (node (lf 29140078338053) (lf 1859779) (lf 59930565189677) (lf 16107372568))) (node (node (node (lf 918828891648401540) (lf 14362894422) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 132506252353737) (lf 1007707)) (node (lf 100615985504407) (lf 34638307680279) (lf 1794259) (lf 3211543)) (node (lf 14966841503) (lf 11732696719620923834398) (lf 8634112179769926238370) (lf 1277959)) (node (lf 99517413499013) (lf 8412670172896167502018) (lf 1957999) (lf 1966236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543273516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 56630687899719) (lf 132507192090855)) (node (node (lf 253959) (lf 15435874371) (lf 253959) (lf 253959)) (lf 12819226791) (lf 8265082710607389065360) (lf 2089211)) (node (lf 118209782210711) (lf 252231819058266134) (lf 15101288661) (lf 3277083)) (node (lf 53330676293663) (lf 17114341567) (lf 59380406698052) (lf 12080701492))) (node (node (node (lf 2483200005) (lf 109963242962996) (lf 2483200005) (lf 2483200005)) (lf 1450151) (lf 43985364615176) (lf 141303419363505)) (node (node (lf 5435957257) (lf 14362992726) (lf 5435957257) (lf 5435957257)) (lf 16174686381) (lf 46734814781461) (lf 69826371108926)) (node (lf 119309428007063) (lf 3825655861) (lf 69825498701855) (lf 3326257)) (node (lf 123705863938201) (lf 35738356260913) (lf 9076870067985174806694) (lf 14362001415))) (node (node (node (lf 1237127) (lf 116560447045686) (lf 1237127) (lf 1237127)) (lf 15772016811) (lf 1053962173398220994) (lf 2007267)) (node (node (lf 5570224147) (lf 139652204838996) (lf 5570224147) (lf 5570224147)) (lf 1482931) (lf 122610110881991) (lf 141303352131776)) (node (lf 14698143899) (lf 12416622745) (lf 6510329936) (lf 3162443)) (node (lf 11208532131) (lf 1153027620231053472) (lf 7449960547) (lf 105563317338136))) (node (node (node (lf 7379382255801213173892) (lf 126456722931776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062944631225090188) (lf 1712335) (lf 16443416757)) (node (lf 30238247673875) (lf 252230719546621972) (lf 123709622493337) (lf 3162383)) (node (lf 6375858207) (lf 4094074925) (lf 1859683) (lf 3309933)) (node (lf 11611185315) (lf 46734143692805) (lf 13429720636300764741676) (lf 12886179904)))) (node (node (node (node (lf 1597573) (lf 13892943916) (lf 1597573) (lf 1597573)) (lf 10847144907794593103878) (lf 127008023060679) (lf 132507192058031)) (node (node (lf 1187975) (lf 17046683715) (lf 1187975) (lf 1187975)) (lf 1450033) (lf 6107603027) (lf 999532)) (node (lf 7896026205551422750854) (lf 105015642742935) (lf 15101239453) (lf 3309861)) (node (lf 53330676293649) (lf 140200686117039) (lf 59380406452260) (lf 12886007872))) (node (node (node (lf 11074084997) (lf 117659824472116) (lf 11074084997) (lf 11074084997)) (lf 1515685) (lf 7969930299079227113608) (lf 17248952497)) (node (node (lf 10805715085) (lf 15302516836) (lf 10805715085) (lf 10805715085)) (lf 12953460881) (lf 5704810516) (lf 9445881521099734106334)) (node (lf 972878685320454294) (lf 35737953542169) (lf 105785658228184424664121374) (lf 3326269)) (node (lf 106113677861009) (lf 292768064666533920) (lf 16175128777) (lf 15301640199))) (node (node (node (lf 40133852209157) (lf 126456051843126) (lf 40133852209157) (lf 40133852209157)) (lf 59926672416811) (lf 7315497029) (lf 2023651)) (node (node (lf 945853788618670227) (lf 16107880534) (lf 945853788618670227) (lf 945853788618670227)) (lf 12282388643) (lf 8191327264458147414166) (lf 3227907)) (node (lf 10805813403) (lf 12819194011) (lf 15101321433) (lf 3293515)) (node (lf 11476983971) (lf 565315) (lf 15906726059) (lf 10201194520))) (node (node (node (lf 95118293082253) (lf 13423370312) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 1712209) (lf 17114783927)) (node (lf 47832447049751) (lf 134152768102578) (lf 1008925627905638552) (lf 3293455)) (node (lf 12819112095) (lf 35738356211743) (lf 7181492323) (lf 3309935)) (node (lf 125905692565667) (lf 97926090784102505085681668) (lf 132507057823949) (lf 1278031)))) (node (node (node (node (lf 1597587) (lf 125355869110316) (lf 1597587) (lf 1597587)) (lf 12282355879) (lf 1646665) (lf 9372026984762366017742)) (node (node (lf 1302663) (lf 117661166649416) (lf 1302663) (lf 1302663)) (lf 11879702701) (lf 6107586579) (lf 2089087)) (node (lf 18143619751945) (lf 9076653869361651925158) (lf 123159933780124) (lf 3309863)) (node (lf 88521357631641) (lf 17114325175) (lf 61029808365639) (lf 1597575))) (node (node (node (lf 13221798021) (lf 16107601972) (lf 13221798021) (lf 13221798021)) (lf 828759099600830600) (lf 1679555) (lf 1007699)) (node (node (lf 11879587985) (lf 1966287) (lf 11879587985) (lf 11879587985)) (lf 8855301943827497320592) (lf 1761367) (lf 9445881518900173848766)) (node (lf 1269787) (lf 106115288719541) (lf 140202833862871) (lf 3350935)) (node (lf 8264866511433774596240) (lf 141300197744825) (lf 1974501) (lf 1966087))) (node (node (node (lf 84122371432581) (lf 13087801408) (lf 84122371432581) (lf 84122371432581)) (lf 97318390292645) (lf 13758931085) (lf 2056403)) (node (node (lf 29138736029701) (lf 16107962464) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 9076798001593970114710) (lf 3293443)) (node (lf 1302559) (lf 137451705614506) (lf 141302345490649) (lf 3342673)) (node (lf 29140078338083) (lf 1614019) (lf 9224444023324234498218) (lf 123155503644696))) (node (node (node (lf 112711552835717) (lf 14227767363) (lf 112711552835717) (lf 112711552835717)) (lf 7449468967) (lf 12396576851988690042896) (lf 2056315)) (node (lf 87421443301523) (lf 1499191) (lf 6376087635) (lf 3227925)) (node (lf 14966579355) (lf 69823216672815) (lf 15772475619) (lf 3219847)) (node (lf 12148056197) (lf 117111478853765) (lf 1080994218402152652) (lf 15033663584)))) (node (node (node (node (lf 1409359877) (lf 100067638165556) (lf 1409359877) (lf 1409359877)) (lf 11879637157) (lf 44535120437257) (lf 16175194349)) (node (node (lf 927837191354318982) (lf 16107765832) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686383) (lf 14698602707) (lf 69826438225983)) (node (lf 252219172996677640) (lf 9076653868811560468630) (lf 53332690034775) (lf 3178801)) (node (lf 123705863954585) (lf 140200551833759) (lf 56631426072614) (lf 1105999))) (node (node (node (lf 188423) (lf 13087719478) (lf 188423) (lf 188423)) (lf 11745468587) (lf 1925327) (lf 679987)) (node (node (lf 1543675923) (lf 123159530176596) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 51682885648406) (lf 141304358772929)) (node (lf 10671595675) (lf 106115288719513) (lf 8265145767599913156766) (lf 3211591)) (node (lf 2617548835) (lf 141300197630113) (lf 1925227) (lf 10470227992))) (node (node (node (lf 10268844169) (lf 116561118134336) (lf 10268844169) (lf 10268844169)) (lf 792728653582860428) (lf 663631) (lf 1728691)) (node (node (lf 10182836929063844724740) (lf 139653278580836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 31339638464533) (lf 123709622509769) (lf 3227913)) (node (lf 2080595991) (lf 1126004372394033306) (lf 17248821409) (lf 3211615)) (node (lf 55528894341157) (lf 1613893) (lf 7315742765) (lf 139648178307096))) (node (node (node (lf 918828892453707908) (lf 15033172035) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 123709085524113) (lf 8523833451)) (node (lf 118208171548823) (lf 30239992635415) (lf 2056411) (lf 3227927)) (node (lf 8191210140627843104918) (lf 11732696719070564040734) (lf 1876069) (lf 1278087)) (node (lf 125906229502117) (lf 7822338331541218279556) (lf 69826438324327) (lf 17046929534))))) (node (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (lf 56628540137507) (lf 98530627489893313900199942) (lf 140203907735787)) (node (node (lf 385031) (lf 15436636262) (lf 385031) (lf 385031)) (lf 16040452263) (lf 8855446076609906966672) (lf 2056427)) (node (lf 6715326495144419672198) (lf 279253966913847318) (lf 15101288605) (lf 3178785)) (node (lf 35736342700049) (lf 106115691372719) (lf 59380406698020) (lf 12214255623))) (node (node (node (lf 4630683653) (lf 12080242740) (lf 4630683653) (lf 4630683653)) (lf 1368201) (lf 119310502125765) (lf 17248952557)) (node (node (lf 3288604689) (lf 15033172047) (lf 3288604689) (lf 3288604689)) (lf 106114751766673) (lf 5704925252) (lf 141304358756543)) (node (lf 119309428072601) (lf 35737953558553) (lf 69825364451415) (lf 3195197)) (node (lf 106113677893777) (lf 35738356260897) (lf 16175128805) (lf 14362402902))) (node (node (node (lf 1368199) (lf 117659958689846) (lf 1368199) (lf 1368199)) (lf 15771984035) (lf 1679437) (lf 2007251)) (node (node (lf 3025491222364862709779) (lf 123159664394326) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12148170915) (lf 122610110881943) (lf 3162371)) (node (lf 14698111123) (lf 12953526425) (lf 6510329888) (lf 3195211)) (node (lf 11476967587) (lf 9445602264933327044768) (lf 8255299691) (lf 10201096216))) (node (node (node (lf 1207006482650996740) (lf 16107700288) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1062946280693858444) (lf 1695943) (lf 134705476960436)) (node (lf 30238650343447) (lf 270246767524872212) (lf 119311307448473) (lf 3211535)) (node (lf 3468267126628559306774) (lf 1423172670715232300) (lf 6913040483) (lf 3211631)) (node (lf 12148056227) (lf 55530236715013) (lf 132507057873125) (lf 1278019)))) (node (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (lf 10847144912193109417990) (lf 7896134315035445444742) (lf 140203907735727)) (node (node (lf 1302673) (lf 17047249022) (lf 1302673) (lf 1302673)) (lf 35737416622125) (lf 5704933395) (lf 8188166204)) (node (lf 1253401) (lf 135802505322647) (lf 15101173917) (lf 3211559)) (node (lf 10625612834976808763408) (lf 140200686117023) (lf 15906676933) (lf 548871))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 1351817) (lf 745539) (lf 16174948529)) (node (node (lf 11879456909) (lf 15435874383) (lf 11879456909) (lf 11879456909)) (lf 16174817457) (lf 14564368581) (lf 9445881521099734106302)) (node (lf 972878684850667656) (lf 4362543157) (lf 105785658223678075989245982) (lf 3211583)) (node (lf 123705863905425) (lf 292768064398032928) (lf 1974503) (lf 15301927012))) (node (node (node (lf 40133852274697) (lf 16107618358) (lf 40133852274697) (lf 40133852274697)) (lf 59926672416805) (lf 1712333) (lf 2023635)) (node (node (lf 29138736029715) (lf 139652339056726) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 9076798002144061571222) (lf 3252619)) (node (lf 10537361549) (lf 12013887643) (lf 15101321425) (lf 3342667)) (node (lf 15235113123) (lf 581699) (lf 16846282987) (lf 13892780056))) (node (node (node (lf 112710479126669) (lf 1695811) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 53331750395977) (lf 16577781975)) (node (lf 84022336846697872777953286) (lf 1098979476296319140) (lf 1008925627905540248) (lf 3326223)) (node (lf 14966595743) (lf 69823350956087) (lf 6913024035) (lf 3342703)) (node (lf 125906229436579) (lf 97926681079912863791333380) (lf 132507057823917) (lf 1695900)))) (node (node (node (node (lf 1597603) (lf 126455380754476) (lf 1597603) (lf 1597603)) (lf 15503646887) (lf 44535120453701) (lf 8855513644349823500462)) (node (node (lf 1433735) (lf 123158724870216) (lf 1433735) (lf 1433735)) (lf 106114751783085) (lf 102157552558725185994768402) (lf 69827243663455)) (node (lf 252219172996694036) (lf 9076653869361651925142) (lf 119860996178076) (lf 3326247)) (node (lf 106113677910173) (lf 17114325167) (lf 61029808136231) (lf 13422362631))) (node (node (node (lf 882795696314450053) (lf 139650057355316) (lf 882795696314450053) (lf 882795696314450053)) (lf 1400875) (lf 1794253) (lf 1007667)) (node (node (lf 14027071633) (lf 17046683727) (lf 14027071633) (lf 14027071633)) (lf 1466419) (lf 47834326425623) (lf 9408965512754617893054)) (node (lf 155033153003538) (lf 12416639157) (lf 140202833862815) (lf 3178821)) (node (lf 8265006124671624773776) (lf 141300197744817) (lf 1876169) (lf 1966215))) (node (node (node (lf 9731907717) (lf 109964048269376) (lf 9731907717) (lf 9731907717)) (lf 97318390292621) (lf 1941709) (lf 2056371)) (node (node (lf 46730922074117) (lf 139653010145376) (lf 46730922074117) (lf 46730922074117)) (lf 33538930286643) (lf 123709622509781) (lf 3326211)) (node (lf 2214846487) (lf 137451705614490) (lf 15101272273) (lf 3227987)) (node (lf 55528357404707) (lf 1630403) (lf 1941613) (lf 125354526933016))) (node (node (node (lf 112711552966797) (lf 14228676692) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 123709085556881) (lf 1040507)) (node (lf 100615582834835) (lf 34638441930775) (lf 549490837693284378) (lf 3277077)) (node (lf 12819095703) (lf 69823216672799) (lf 15504007331) (lf 10200743943)) (node (lf 15369412773) (lf 125908377247941) (lf 1080994218401956012) (lf 15302099044)))) (node (node (node (node (lf 2483101701) (lf 105565196386356) (lf 2483101701) (lf 2483101701)) (lf 11208532105) (lf 43985364631620) (lf 141303419363565)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 14430134419) (lf 69827176546398)) (node (lf 88520954929289) (lf 1515577) (lf 69825498701915) (lf 3211569)) (node (lf 123708011454623) (lf 9371810785588483047582) (lf 60480052314150) (lf 1695879))) (node (node (node (lf 319495) (lf 109963377180726) (lf 319495) (lf 319495)) (lf 11611234467) (lf 1794243) (lf 67076786634802)) (node (node (lf 3422724115) (lf 125358553464916) (lf 3422724115) (lf 3422724115)) (lf 3691405347) (lf 47834259308566) (lf 141303419248833)) (node (lf 10537361555) (lf 12416639129) (lf 9371954918371161129118) (lf 3227975)) (node (lf 6644080675) (lf 869299194036617376) (lf 7449976939) (lf 94568200896536))) (node (node (node (lf 110511187435657) (lf 117660629778496) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693907620) (lf 647239) (lf 9224480056518695862450)) (node (node (lf 10182981044251920580612) (lf 16108011622) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 33538661720085) (lf 123709622509721) (lf 3293449)) (node (lf 6375596059) (lf 35738221977645) (lf 123709622460577) (lf 3277151)) (node (lf 55528894275589) (lf 46734412161093) (lf 7315693645) (lf 11544002604))) (node (node (node (lf 139271) (lf 15033983072) (lf 139271) (lf 139271)) (lf 11745452199) (lf 132505178546321) (lf 8523833435)) (node (lf 118209782161559) (lf 34638307581975) (lf 1794203) (lf 3277079)) (node (lf 1318945) (lf 12953575607) (lf 59930162520133) (lf 11543085063)) (node (lf 125905692565637) (lf 8412634141899923931268) (lf 69826438291503) (lf 98967589650476))))) (node (node (node (node (node (lf 1204357) (lf 109962706092076) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 98531217785703672605851654) (lf 132507192090799)) (node (node (lf 385055) (lf 1966147) (lf 385055) (lf 385055)) (lf 16040583343) (lf 1728595) (lf 2056411)) (node (lf 7895918115861830975622) (lf 279253416822489110) (lf 14698586269) (lf 3277089)) (node (lf 53328528744465) (lf 106115691372703) (lf 55531914428452) (lf 12214919222))) (node (node (node (lf 4630814725) (lf 13893009460) (lf 4630814725) (lf 4630814725)) (lf 11879620745) (lf 14564270279) (lf 16175177937)) (node (node (lf 5436088337) (lf 15034081376) (lf 5436088337) (lf 5436088337)) (lf 132504104607917) (lf 5704925204) (lf 140204578824415)) (node (lf 828750302635278472) (lf 4362543159) (lf 69825364418591) (lf 3244349)) (node (lf 123705863938193) (lf 35738356162593) (lf 15504023753) (lf 15033171975))) (node (node (node (lf 1630343) (lf 123157516910646) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 5436448837) (lf 2007219)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 135804250415255) (lf 3187075)) (node (lf 981871590655615122) (lf 864792845495992472) (lf 53332622835744) (lf 3244363)) (node (lf 12013838499) (lf 1153027619828400288) (lf 16040960235) (lf 13087473688))) (node (node (node (lf 86321394720901) (lf 139650862661696) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 1827023) (lf 17114783975)) (node (lf 47832447000599) (lf 101167217918116) (lf 123709622395033) (lf 3244303)) (node (lf 10805829787) (lf 1564735) (lf 7181475939) (lf 3244399)) (node (lf 15369281699) (lf 55531042086981) (lf 132507057873069) (lf 1597596)))) (node (node (node (node (lf 1335431) (lf 117659287601196) (lf 1335431) (lf 1335431)) (lf 12282290339) (lf 8486430125394151096454) (lf 140203773485287)) (node (node (lf 1433745) (lf 13893173320) (lf 1433745) (lf 1433745)) (lf 35737416605713) (lf 6107619411) (lf 999484)) (node (lf 18143619768341) (lf 135801968320663) (lf 14295867549) (lf 3227943)) (node (lf 10625756950164884619280) (lf 12819292335) (lf 9003074083391570215076) (lf 1597447))) (node (node (node (lf 11074117765) (lf 125356405981236) (lf 11074117765) (lf 11074117765)) (lf 1515697) (lf 12175328519692063703106) (lf 9445818464107209818288)) (node (node (lf 10805715081) (lf 15436734566) (lf 10805715081) (lf 10805715081)) (lf 16174686353) (lf 16443416773) (lf 9445881521099733975230)) (node (lf 7969822190145161576584) (lf 3825639449) (lf 140202833862875) (lf 3244351)) (node (lf 123708011454617) (lf 292766964886405152) (lf 1892553) (lf 15435874311))) (node (node (node (lf 9739988966106397196292) (lf 139650191573046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3984766962290204688420) (lf 1679557) (lf 2023603)) (node (node (lf 46730922074131) (lf 125359358771296) (lf 46730922074131) (lf 46730922074131)) (lf 1466531) (lf 9076770979996205891734) (lf 3260675)) (node (lf 10805813389) (lf 16845725851) (lf 17248821471) (lf 3178833)) (node (lf 8338730055520019054755) (lf 680003) (lf 16040943787) (lf 116558433779736))) (node (node (node (lf 112711552868493) (lf 1597519) (lf 112711552868493) (lf 112711552868493)) (lf 4228243499) (lf 53331750395921) (lf 16577781943)) (node (lf 84023517438318590189256710) (lf 134152566751396) (lf 1008925627771322520) (lf 3178773)) (node (lf 10671579287) (lf 69823350956079) (lf 15504023779) (lf 3252619)) (node (lf 12148121765) (lf 112713432342661) (lf 132507057627309) (lf 14228357204)))) (node (node (node (node (lf 873787397950718084) (lf 16107536428) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 40136939708425) (lf 9372026984762365821102)) (node (node (lf 1433759) (lf 125357748158536) (lf 1433759) (lf 1433759)) (lf 132503030849709) (lf 14430150867) (lf 69827243663423)) (node (lf 252215324504653832) (lf 9076626847213796245654) (lf 123159531061404) (lf 3195179)) (node (lf 123705863954589) (lf 17114325151) (lf 60480052543558) (lf 13422878792))) (node (node (node (lf 1105927) (lf 105565330604086) (lf 1105927) (lf 1105927)) (lf 1342130966160048171) (lf 1925325) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 52232641372183) (lf 141304358904033)) (node (lf 155037179559963) (lf 101717107974297) (lf 140202699612375) (lf 3195205)) (node (lf 8265006124671624741008) (lf 141300197744801) (lf 1974473) (lf 17046683655))) (node (node (node (lf 10268778629) (lf 12885549120) (lf 10268778629) (lf 10268778629)) (lf 95119232770189) (lf 1679501) (lf 1859795)) (node (node (lf 46732801155093) (lf 126459138850916) (lf 46732801155093) (lf 46732801155093)) (lf 33538661834773) (lf 119311441764553) (lf 3350935)) (node (lf 4228128799) (lf 137451705548954) (lf 17248821465) (lf 3277139)) (node (lf 55528894275619) (lf 1728707) (lf 7315742821) (lf 126454038577176))) (node (node (node (lf 918820095555379332) (lf 14362001475) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702699) (lf 132505178579089) (lf 1007723)) (node (lf 118207768879251) (lf 34638307680295) (lf 1827035) (lf 3326229)) (node (lf 14966579351) (lf 11732417495893667069982) (lf 15772442787) (lf 10201653272)) (node (lf 15369281669) (lf 125908377182341) (lf 1067481769849749676) (lf 15436316774)))) (node (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (lf 1368229) (lf 40136872591368) (lf 17248952559)) (node (node (lf 2214731785) (lf 14228774996) (lf 2214731785) (lf 2214731785)) (lf 12953460909) (lf 8043744303020015894674) (lf 69827176546366)) (node (lf 119307817394327) (lf 35737953558581) (lf 69825498701911) (lf 3244337)) (node (lf 88521223381137) (lf 1581121) (lf 16040911015) (lf 14227767303))) (node (node (node (lf 581639) (lf 12214460470) (lf 581639) (lf 581639)) (lf 15772000427) (lf 1925315) (lf 2023669)) (node (node (lf 5570207763) (lf 126458065109076) (lf 5570207763) (lf 5570207763)) (lf 3691405331) (lf 51682885550102) (lf 141304291786976)) (node (lf 14698127515) (lf 12953526453) (lf 1843297) (lf 3260743)) (node (lf 6644097059) (lf 1153027620231119024) (lf 7315742819) (lf 98966247473176))) (node (node (node (lf 13490069641) (lf 123158187999296) (lf 13490069641) (lf 13490069641)) (lf 8707655931444491223180) (lf 778319) (lf 16443547861)) (node (node (lf 10182981059645083369476) (lf 139653412798566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 270246767524986916) (lf 119311441666201) (lf 3326217)) (node (lf 4228112407) (lf 4362575925) (lf 141302345441441) (lf 3318163)) (node (lf 10773132750418740527108) (lf 55530505183301) (lf 7315693613) (lf 12080873524))) (node (node (node (lf 253969) (lf 15301640259) (lf 253969) (lf 253969)) (lf 12819226795) (lf 132506252353681) (lf 17114816747)) (node (lf 100615985488019) (lf 279253966913945638) (lf 14967070931) (lf 3326231)) (node (lf 35736342749209) (lf 12953575599) (lf 59930162520101) (lf 11543830572)) (node (lf 125906229436549) (lf 8412670172895966150788) (lf 13503516619794991923246) (lf 100067101294636))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2418982230779169e0e981d906c62134191868f0d2229dc2f080d11162221c3d98a508b3f1a3c1fdc633094900b61b1802d04f61a42142c489097909ee2ef88d8805b0d8c5418323109a0d8c541831d0942144c0d083890cd609ec0168659062a0c4c07e8225034204c42da84e884f7128418c827b05090c66219843d0a210a1610f831284f709ec02181f7125509ee18c8045125600ac093402d86c62a0c191831d094209242fa802d086210d421b844f0b1e191c31f8641151221341c4831501fa03e429d402d86c62a0c191831d0942144c0d082490bea1444220843d08721a0427b8a89109a0e2433586b5150e0fec30a809504f60a14495802d04650fee2d3859f07f60c6401680fd09d204c2544c58f0c8e18fc4268a8787120c4c35a82850b3e18522fac4550bea2a1622085109507273c16f451785560f1a289c517086a144a540c5b3119d29fe33a868e94f70cbc06b8a7a94fb03842664a7b86c6297a53cc8610b66219253bc9cf05c129d60708519099929ce2e7824694e3078c11e825a94df123c28d84b894db19d43504a6b8ee21b1400147398ede1ce2534c323106d299e06b818c94cb038425e46db8ede1b6a531c4a70d22281634582dd140925a619c896894c3133c268849b0a79297e51f82e094bb0cfc1734a5b86be219a3a6c74d085d296616182ee94af0adc181496b862e0c54141896a94ab1a144fb4a538cc612c432d82ee94a319e433b8904949f0cbc4b480e10229293631f864f05d1292e31984a6945719845154a49856e27d2523c0e501c62432522c203062d290e19582e4943b0f8450e4a4185c628fe31d84a6947b039c1804a3b8806166a51cc2a5052a026a51bc5f90c5d28d619588668dcb1b940444a33865e0b7a518c5650b2d28be10a8312945b12242534a2b83ea0cfc1744a2983f60bba513ca0d11b5289608083168e8f1d1c2174a2385d6288611582ee943f16b44704a1d8aca160a50dc189022928661f084aa942f03f418a4a1587b612aa509c0fd067a0c52508c0d70951283e2d988da941b16cc470411d823a08ca505c3e1141326a444e4749841e0c4a368c42f0da21d22503c07504c928163188584940708fc131492583362492178c0fd062d0b9e173864705e1280601d803d060527fe33a89a293fb1614318868c93f70d4c1a8868702de051a4fcc0d705c927de164837d06a927d61b182de93e711542e5844293c706ac15589e293e30b0c17449ef81120dec4f6c6e90ed21cc24f5c0b301351bbe00180dd0d8a1dc437741eb83fa07ac00b49e986da0ea214dc29b0135279e2db87e893cb0ac414e809a93c70d141e24743816609ec04d46c78d8e1d0c21749e18aca1612206c4110b5e10324efc6750d192776050809f0759170e2de85c30b05276e0b985010a79276624484ba93af107c051841c93ab0b8431d84a893a718d435049d189ce269a4e7c6350d1d27064e0809b139b04ec1c88354938308ec4e049cb847626ba4e4c6710629271e11d809a938b04f44a549c38e8a10ba4e0c38f06a526fe1c8809a937b0d8440849bb85820baa4dcc66b062923fe1ca88fe936f1a0c35f49b58b6e234a4d9c5330cd21aba495c2cb125526c603a825a935f04ec04d49ad864e0eba4d5c23d06b126a62db88e0934f068c09449a5859204ec1c8897e92eb0dfc4ba49a38a3e1a824d0c167131f0d541ac816b131d267e149809a933b0e4c18a499b84260e3c18849998fd216dc3fc499787160e3404d49958426026a4c9c23d04b9264616882cf002d263e13f809a931b07a4174473f8ed21cfa4c5c5b70f692626193884c930f198c1754985881619b426749838cea177c3464981841e005a4bfc31512fb19241aa497b92de21524bcc20f05960c5a4bbc2b706460b8a4bac381013525a61098969070a25ce327831892e3083c165831092df16dc432496d84f225ae0b5809a92d30e1418849678b6e205a4b2c2990135258e0f282e892c30e0c1aa495f858a0ba24aec66909991c063b9870092b7256c14f82a310c9256e40082ad102d25664a788148e2f1dcc38b4957868a0a7c119495586860d1440e4953803e12aa4a8c66105d121d643a8016929f15942c3494d8f42227c04d494b8932032a478c86b0f2e23c24a4c5b71181251e3e485b70fb1251641189438b6e20ca4a0c4e5025924fe49888968e231da4388493d82e6051a49dc089085e1b9449cc7730e8924de24b83db096124d624b84ce92670b1c17549318b66226a497c16f018e0412496c51f0a8924ae1668016925314342828442924f125c2644925835a026a48dc5990c720c0a3a0c56512351bb63a086d781121b5c376492386c624860ed82de923f072c10c491d833a06c404d491b8bbe161248cc1890755245e0fa82ec922b0abc489c06b04c9244619f83be921f0c9c1d5490d8006022436487730dc91b3615b839310791b2e00186cd0d95242e24d84d292130adc170490781c20c02482c003085e1b2c3b7874692070d84480c5df0d211b5600186d70da923fe1cb809a91fb022414886e30ee21c6a47dc1ef04c923e61a5826091ef19fc340844291eb069c0cb809a91e706a41e148f183ca07cc00b48ef87c2129221fc43f002d23b607384bc81d703ac290836b11d712ec31d830091d3193c473c63f05d523963c383270f15238e18f83250f7d) (q (ReplayFast.packedGroup 6 0xb24341839313820d4c1aa8ab7055201ac11e89f3029604f42888265002e1134015851480bf00b402f87dd005a017c40084d1102e1af440581a90efe298c40c86750d1617544ad86bd07860d9c4ba869f08fe28da531c29d155126be02d81268aab051c1aa423187061ac202fc5551556017c2688a6304621eec3f480d709560f844c8c7f511e716cc3fc42318462223c3e4879710d6035c4c88929047e1a1453d8abf04b508c611887cd01ae12ac1f088ab0b6622ca118c29f11e61e4c11848f391e622244948acf0d0a2b3435d89ae91e706a435e8ac511e60e0c5664a638aaa2aac268885310b21e2c3e180d70fc624a4520823f0d0a129c0e88a7b0c662af4131455589a2298c56984a112ca1f8442087870aaa210441d89290f0e2b3c2f3884c8aab0a54152855495a7298c268829f06460adc2508965068a0ef41e383670aae2b4c1804acf925208fc3428a7b04c12b362ea868b0c6619d4252888d07c224a42f488da958b0a9c1e1896f00d625d423484630c5d298e268805f10a621643c5883710aa0c8c3f18929034608fc3428a7b03d6098c2f3886483d71e2c42981d11482054409e81eb10c20f844e5c4a30949134601684d10ffe298c314c8130beb16cc40b429d8d060e0c14e86b913ca04ec1a883550c9e0b3c53986ac86af06941ab44d189a2128455985130bea0c741918aab0f0e259414f83bd078e0e0c4ba86bf00d618a454649c7938e02222fac4d1053e017c26884a1156617d427789cb0086011c049877701ae129c24384890f4a132c26784f70cd214f24e5c4a10a260c645628357034a01ac55c81510a2204f45388455140e07c400b45f589a2272c3c383450be9272e250851312ca0c6456289cb157201ac2888151089a04f428a805308aa005c11e8260958b12845598acf12e917d625082b712ca2acc1de836707020dfc5678301013603842fa44d1906e1344432418d811206344e3c6e30ee21c120a7c14f033e064c4e3826092df23e40a844d18b66298c430405f805a25bc2db8ac509a2205c3fc829f00bd264615282950352155604d89751599017e555805f0f261e74118c7771252035c520823f094e074412e86331579017e25088b30a0a06a402f855512ea23cc1de855913220f4c1ea823108552646494823f0d0a0d441a9814d132207c412d405f88f6017a2aac1a90a0a15542ab83c312ea017e02f851489a316dc40b84a109a2139c4b2831d15a3018409844d1853e12844b28ad11595132e265864d09a12b4608689d109422b44273896512ea0d9c23384631082158415b830107662b4e070812a95a3139c4b2847b00ba145427b8561076604c2562c02d12de16dc40b829f158a1ed456884a106ad2b162508513034a0a94035805f15892b462508ab3159e1ed44ba4acf8942144c0d282a500d6054427e851108aa23e2566c13b06a209540a84acb868a0ef2564c37913db27b404446e98ed21ba2563c2fd09792b1605b8ac3889a144427e8150958317541324abf83a229021abc5131566272c0a58195013608ec1a8c3570caa0d4255ec5d50d15272e18c85131572272c55dc4550a21272e55983190a262ae4288845702a2272c1304ab989fa2adc0a8807113212ade27d8ab589fa0d52559c43108721442558c06b02a12abe2f7862e955b0d9c53687b912e9145605b845700d61452555c323065e1f021ffc3d307fd2aa61c183c293a3010c020877b13a21dda553c17d07852a9602f80b6935f0e0c11f88f306ae0a5415289ae9547102c2644aa18912129254fc175019529ee038814d13220d62531c323056e29ec53189770956129c2c08a9b8c661a2a53dc6910b3e160416f4a6385ba128c53184a50d1215f431e44a38c6e128c2c3491d81ee1332016c02d123a29ec54bc36314fd29ee2db8a7b1139265618a831301f2265253dc3630b3e0f84507498181ea049a4b2c1a1035e144a48ec02d06c629fc47048f78bf21a7a27cc4f909ee1322359c3c1078e05d44b245a7870e0e1404d454d8a6a1ac2016c02d14f6169c3358a970a9a1f0c3bb87cd07120ce435986af0caa0c4c109891d07811ace2a88535078a173615589648a9b0cf447b81af0712278c1e282ad053217342a6854b0d65173633586b10d5e11a432a85cd0626085430a48f78f16216419e824910ca23dc2a881ad153523de42988590f16260419e866b026215542a58a9b055e2a3422b88f70d5e1aac30284430a0a01ec0178a9d824e0c2c1194a9b8cd62a6435886af0c1a195404d80f90629260619e866b00b6015c4958a99062a0c4c07a898095330e641cd809a952f1adc54b4a9181fa04ba2d3c02d0b4e2a4454bc6bb10c92a462d38a7b0fb2169c0168865035e0d1454882ab0f6a22cc4cb83c0952b122420184bc9527222422146b38ac2119c29a809b0086010409745a7805a29ec35b85a7055a1acc548c1af15152a3e2d985f6951b016c05b46b386c61f0415b83230b660b7c0ed87d48d631acc32486b095170d141e345a78b4e20da544c5b710a9169e19182b7124616cc430402d805a16cc2d345f58082049a2d3c02d14f60d8c2d386b90bea1f5415681db15060c7419187c1150f0e241df45f58d72128428981a1068a0ab41c183c48b4f0d8c4808860805b219453d87d90942144c0d0802d0b4e0cec1c4866b0be9294616483548beb) (ReplayFast.packedGroup 6 0x18640094aeb85a22adc287813d00261a141aa4ae98c820d52573c4cb099a19b420745718cbe15c432e4ae585a20b3c21e4ae385720aec365487d8d0e21f41aa4ae185920e4c56fc68306a52b7602a80b692c31a0c4b04295852a0a944e1497d8c9e25f256dc51d0a3e1d3436886e70daa15a431e4ad98cbe163a55cc2d11295298e168849901e6050406549c392ea026c09d8350910313f4343888113430b3c1ac491f8c82194c258488d8262049c26c810a91130adc1804885856e0bfa440c687087a21f4168835890fb051421e4879913e08f411f800b10eb004c3c74871847608f43ab809a90df29ac36587090e8e17740f0486b90b208fc0058859047a08fc00987e690a71ae4531483b8126268200bc7b5002d20863d4883a8f8f1ddc3e348058f0e20823f3c78b10091e863c187e68f1f1e8443a477b8f4a1e3a3b9c7b10ee51dc63bd87708edf1eb43b747698f721da23afc77f0ebd1d663cb8758881b119420644438f3a110a3aac79b0ea91cce01b873287ab011c1ea43c98f220f223c9c045123d10462328410881f119420747578f3a1d5a204c45d0811101e22e8406880b11742024409879a1022203c3cd080d10161e6840488871e4c2214015802a110a005c00b0885004e0098442802f222400b483b90fa005a3e3c7c7002d208641d8016900b214c00b47e79042005a3c7c879002d1dce44280168ee31f9c00b476f9102005a3b4c88d002d1d7e40280168eb321ac00b475790e2005a3aac86f002d1cce3c78016887b10f400b43d587aa005a1e4c3c9002d0f5e1eb8016886710cc00b43d387a6005a1ecc3d9002d1cae399872a8e471ccc39147198e661c6238ac7330e291bfe39986fe8def1ccc37b46e18e661b8236fc7330dbd10be3af842e81131d7c04440038ebe000a36ec75f0db91b3e3b486ce892b1dbc24a470f8ede1c3a37dc76f0df51bce3b786f28e7b1dbc39e474b8ee6270a364c7730d911cde3b987368e4b1dcc39246f18ee61bc2371c7710dc512563aa84948dd71d6424a46e78eae1252217c74b085d022637580888dc71b8c04446d38dce0222001c6d300051b3e3678002953710f455c46b380861aca531ca9b14c5265619e8994948f00ec52349c18592270214ec2a7053902d623080b4934302644d0497f859225fa54dc2a7153510361ea840c93370b244cd4209807a0822076c03b01d9082e01e820a841b00f41064495879e1252300c4610c0111ce22d847287db0f2c1f645ff88c217fa296c45f0a5914a622f85288a57117c29543eb87960faa028c03900a1013e01c804e881300fc2044407807e101a202c03f080903c601d80f081df00ec07749ed872627b23a1c4690e852b5e331893280c70104031448388c6120a242c463090912062318480820f010c083410b8086042a082c043020904260218108923f09f448f461588d2185210cc045043114f6233853c893f0f5c24f43f987a60fe21fec3d307f9184e23486128c2f11a430b457987b215e229dc4670a7510461ea8410881f0f542074a73850229ca4edc46713b524be021892e95ab0e2435c83c495a715942cc4acf94961a3a566c48901ce12ea562c6bd0fe51ba6374808895371ae455449ed8cd61a0c35a437793da0dda528c64b0c7e163a49cc529085e24e43ad46c98d92000a527c055046525b61be83bc816702cc4b64a1581ae0b824cfc2a1133d26de31c858492cb19d4345492b82020c52362c00303c21b143b8870892532a6c253429785520a5c04d4745847a0d4a390c68506a507ae150809a816b10bc2ff87450ee61d9202fc7210ed21c1a016c02d00be02d440087dd10161dfc402837d12ca07ac3de80d7065e0c640e882c9125624a452a8685029a04ec09e835304ee091404d80170162285401a492b925625941be880b0efe0ab41558299136e026c09d8a5083d724ac4b283bb06fa202c3bf880503d525961be880b0efe25943de80d7149d29ee28c84c8949f0ce41de817d034a0654527809a92cb0df4250896506760ef2495c37d1016088419c82ab05320f040ca8a3684430df419c83be83d70cec1558299013603e40938057044224ac18840b580be02d40f5829f14f5040e338810306292b0e22a845704c12afe02180450f7219ac18d4a7b86fa12842898339077a156c1df49bf8d7a0f1a0f5c7e3016b017c05a81eb053e26fa520c0fd099528de04d89f38592010c0228310937f06a41be814e83d707ac016895a83d707ac05a496f859218663428515847e0d4a1abc6050d5907ae432885910a624a42f3878b10b2214c56740b5816a0a7c0f580b500be128418e832f06fa0ef44b2877706ad07ae05a81eb00bd134622684550c5d07ae25082c906fa2adc288845503d6010c02287b506220a9c19d8a070eee074418cc0d7148107ae14f84a106fa0d5c0a7c339077902d63c584a11566017c01682c9016a0c7419787c312b6053c4e08649132a0e3c4df414f80d6067c5618a8c816b017c18c88670cea1b04432878b005a1a2c2ea814f10aa256c164867509422acc05a8ab70a2210dc22684570c5e09842d582810c31053e016895b0632219c33a868b0baa017c16486c110ca1e2c2508ab3016a2adc2888457140e07440f58a41029e035c3e140b586ce0e3c1c8869f013617e4035862f016a25ba18cc8650f16128402f8ab30632))) (q (q (ReplayFast.packedGroup 6 0x1c015825306aa02dc0a5814690fb05141688011000e110443e8c3f06b12f065e084bc98ef0df41648312949f07c45274bcb8baa2f2a63ac671186931ce269842709992e7e28f851d173d31c663585170b4d31be1648213071e0c4a636c32f0652206a635c3bf07820a646064c69893a04042694c6788e2062c2a44c658aca28ea631c3df07ca2412630c51f134618cc25c4c5f862e05d41894c3782f2134a471cc3711c61f0a62ec6750d39316e34183930d593166033815098af07940f983d698ab04f455c4c538962113c1fe4c518086011418b4c4f84260e641894c4d83a20bb23a4c2cb0e91312e5b584bc986b031c61a4a5585920df418a83130426083c620829f0556026c4e1816f14aa091a624c36f0bfa1a7a623c1e503e61da24b1c2c512c5311653986b498870d844c14c41981a0ef261fc27f048d30f61c5860d0d59238e47187c0946b28d441a4c39858e1f9a61bcc37187220da61bc32b186d30ee23484670d5530e640e83210f8530de471881a986b05bc0834c338a5e1a0435742178596085c18b45a18b42103a618c2cb07a92c0e19583aa944b0b34512497385860d523f6c7ed16050c464b9831093d7059c4f54c2f84fe0a0c0e7449b8d0219a424d495f8cc207b44af4c2d858e0d04175490b887a1dec1ea80430cd2242a615c443002600541eb83d50ef614cc33484d3099213740824c29856e0b7a543c6b9150d309e33182ee984b19dc2eb868c9847177c0ed89b713e92d9e25486370b051b9e3a386e70cf618f22b3c56716cd250607a8940984303f433884d9126929ae0ed85df13ea1cd631a868c87d729ac39a83ea983f0cf407c812e983b04c40b4812c983709ac2a485450152058c3694c1984da09a42cc4c1785be18e42c34c1583ae1b2a609c1db052130360d28c0c98230a8c5034c0f86860b9a606c1950135302e0a8845700f130260d08a8a97c32f843464c078a661adc35541bd81d2100c36581bd0b353016051809f0a8d300e0dd82de97ff0da41b58bfe980319dc2ed868c97ff1b8c38d868f0d2219dc33c893b0bc20a425fec189075d2fee20184be97f31d6c2954bf7831215125fac63b09792a560738a9497e7039c08c4bf1819e03543644bef888e24ea5f6c1a102552fae32684b097d319e43474be786ce05f41de4be587520ebc5d78369031624ea085c17702152f8e0be812697c318c42c14bdf94860b7c0698ae297bb1b9436986c915c603341704bdb979e160a5ecc9cf14292f5e2448bd581ae129a5e9c0bb01d92f462018420979f18c43454bcd8c6a1a2a5e5c3db0b052f261b083a894c3132c2678a610cb605e40814a45856a29125e3c48909712f164e982fe97870f945714bc18c6e165a5dfc5730cb92ef633e869c97770fcc2584bb98806165a28bc1a50a2d2ede0f9843e976b038428c8ae6976713942584bb185de196416382c515b20fdc1e94baf86d62eb60c183aa974b09f45d24bab83ba0b8a3a2c2cf0e892ea6168813d06a92e9e18f8ba2974b072c123429b855e0a6a5d1c2b706da0c025d0c1ef13e12e7e2028b9d8e7a1d1a48fc44f123d2e6e31a869e97330b0419b8316972f123c2488904972b09140e74b9385960b341e94b91857a0afc3644b8f81ce0c12557c2a908ee2aba5c6c66314b12e2e299892697131a1435b83930cd60d5a32bc6430cae12c25c3c36d0d412e1615383c29707147c34e4b81854e0f1a5bfc58316fb18dc2524b7b85d60b9c16382c503f607fc3af4b7992661d7a5bbc4890a3e129c25d810f0a892d764528b5c96eb06242a484a5088e11ca5b9c2a512252dc60aa81610a892dbe246863c96db09b405a4b6b8c6e166a5b4c6050cfe1aaa5b3c7470ad21b2a5b2c7790fca24ea562c66103f60ba23b1cac50ff1178e2f1842f0ec52d8e24584a496c31edc445893a96bf1ecc443893a96bb1e9c43d893a96b706141d74b5991b2233c35b88da93730e244dc4b5788b6117c2a14b55858e20125a9c3cf079612925a8ca010f092d3e454887f0f5624ea24dc49b0cb92ca619983c716520f025a6c1850da52d2e0388034969305fc1d54875913e21d2549c8b315252d1e1ba83730dc92d16160833305d12d0e0af8114968300ec01c8118967f0b0419982ea967b111c2554b3b87ae0f6432e4b3988b6117c2a34b378eb614a259ac48b0a3a13d2599c15702b21a820c8c9c703212cc6230845f0d392cbe1e783d10c792cb625483e90d912cae0fc82e696530e1c4f24b2786ce0ef2592c48b094d21d6005887496470f1c1e0838714712c2642c8b089607002c5814b21807600e408b4b1f86de0dc43694b1d88e61b1c3a74b0b904e2c2a58dc1890fe52c6642080150016004c4024b1788e211b45884b158da61cf42034b138aca166a588c51d0a4624ea587c48d01c60312582c00b16092c3624684a696170054009800b0f412c2600a801300161f9a583c0890ed617fa4c6c2c513192c1600980150ebd2c0e00a80130ee121d600a8874960314642a24aff8a321aba1f1c3e309551bb622e86ed08112bf60b780c702152bee035825a95f321ec45287a712192bde36b876095eb0f243aa890c946f0a841498a3695e70b2411e81e3041e073c3258317062603e41c7809b00b60a841194a6381ea298c093899b00b6026a578c37d15970a7c5654aef847a1c8400a4aed85a2) (ReplayFast.packedGroup 6 0x1e7404c80910eae21c40f1825c99ff198c19f8ad714ba258c0f9875685af19d42b2885910da1e6422c89650d1e177c2ee85d71016338441383e505ae0b7431e894f017e2b6c5368ca30a8a150c0ab80a7082a33fc5a3859b040a1b2266cc68f07c228644a782dd03a2336225ac4b50b35340e1f286ee9a0313644934cff8f3211641bb4cdb8cea268c1b38cdb07792f9e28f89a317ce151267bc663167d2a3e1f0858a84630d7c4ef422191662a3c110884104620c8c193882710b233860f78a5c846322cc5478221108217b445585ad115e17544f081d119ee3384118885884431754312822099f3119c234867513da22da110c2a319f21a34110882719fb07bc67dc33505cd08861af822099f319cc33a8c3b116d33de31288b299eb0cd45d04cf3851e0e8a678c28f127533be2d988aa99db0c7c15b836d05fd2a3e459843b08622a3a675c331075133a63a5828d051e1b924ddc3351375339e19a82e899cb16dc4474c3b8cd630ea671c1db13c133862b28249116621b422c846708d216dc4478a1d0b06227c1ef8cdd0d1a277c61286350cf222dc3a686b10e460d9c17f83ab075209a4052829099bb0d7c66e82c3104d08c61188965116d08c623384690461337e15f80e306050886110885899bb0d7c613882699b710e421d843103421fb266cca5d104d31ae28b897518d5335e15b831f05bd335662f8c6f013526ae12c800f0012026c09d8c0a934323044198c790fb1267e14b85ef04c109664cf823d04b2078c22a8262933f003c00489ab047a096400a899f1341334e016885a99a30d7c53f4ccb8c720bfa53aca750d412bbe1af883684b3003c00489ab00ea096457741eb847a003c00489ab03d62bbc1a88075133f04ec007899f14e109e6130825b0baa07442c241eb801e332c13c8cd102e207aa666cccd0759334611e800f001226ac4d0850f0029333e15b8a3c999b06241d4835f0f7d096611e800f001226ac167807500d600544ba88ff0aee2684342817113820e74617828704b2174a665c23d001e00244d582cf03c629c457d8075002a15dc4d08c2f02e2026a664c1e9184d2a1621b8a84998f0b0c17549ab827e1a1c57289aa998b033c58643b38766213256fc38315bd330e1bf83509983195461e4cbf90921ffc65ec5df0d1532ee0fa854c997307bc1734cb78c820baa656cc23195932d63418c3c99570d8c4c14ca18a32323e1b38a6c976309144d04b6787c22d9a5aac1db05c9181e15683bc8a9b260c42444d1855a0f0a1d9c7871082181c40d83b30d7a14340d48cab09a2279415382b119422d54302854c96ab2d5442744d1876606a435e8607191e206a1d9c3b30f0e21045aa884f17620e0c35c83c3181a183435884f709a214425d8c78710820a725aac607103629740f98b55176132ce0388264976325940f78a2b17612d561628b5499471a8413a869c976321242ef87fe8767181c40d8ca317621ae41d9884e99630cfc1754aeb81121daa1d9c66305861a1417582ef07662bac65889650ffe07fc2ef88489763328c3c38841176230340d2814b19652ec6303881b0f0e21045d8833f194b0f1c1e082b1132d2ec64278ca30c0e206c3318787194a2e143ff89650baa177c42482c30d0a32c40ff8bb0994b143c303881b0f0e210464789e5054e0ac4650c3b102e20b9c0a8802f00f1323e19f83c68c0f181c1cf8ca086af19fc1ab4607994a1e1c4208853194a181c6518cb50f0e21041b187ff054e2e142f3823f191e25d2303c39f0f0e210401688431946181c65b83630ffe0a9c2f3823f04c201ac4e14cb78d7232d653f884e8c0f0e7c016884319461ae442786750d1e181c047878710820d8c3ff868512ea090c1a985e70cb2174a652c787108230340a581a5194a32ce4ba824306a1120e31785b7090532c65d48353048a2012657c3830d5932b62d98848994b0e7c6524cab8a0a32a62868b18994f0ab41e349a18d0a2682652cca11947143c2838b18994300b44214c9f8476096a64ec687193704fc1aa4c9983e60b9a390c5cb0e41325e1fc8034992b01041738ad70cc600ac4b1843e923b127448e4aeb8cc60b0c177884103d207e4575880497bf0d7c5ef4c938bba1a42648c35f0d1d323e0358260991b0cec18a49c7938e063a301c23f0bce180c2e94bff8d0a172c1ad4adb965e2b6a531c00d14c52e7e1e68b9e95e7003c5794b0f819e2c3a43ec00d10f92e562bb8b9495b7117c56d41bd807606f21d1c3a317fd306e59c8c1a98c70f2c6314b1788be2c5a531c33d14c52bd63998af49623117c5884b9f88be2e7a52ac33914a931c619c8c7087d70f2c1f54b97879e2e5a5b0c8b516c12d7e4588b5e96cb1fac5b24af3867a2bca577c2cf15dd25ae628896a98530c8c6144c118bde3042587c2bf161d21f6343887c949f0a845274c3d8d7230f2627c66b189d301e3348c0696f719845bd4b95859e2e52645c2c705dd2cd633e8b348ddb00fc376483b811a20ea512c671144931a63388c68960b202c58245a1808a1682206c047081910460238410881f011c2074c7b916e002c63d45c58c7a16642e28600991308ec1a94c8786ba2062642c56507c2161a641c1f305d9320611f835898ff17543484c7d8a06142400a43e587ca07742c347618dae1d842954c7b916e0054009876898f30d7c5ec4c3f80d2)) (q (ReplayFast.packedGroup 6 0x19bc10b4d5386be0d843fe4d5187c2272c50c4d4f830615126a6c2ed0b5e198c2744d4b994602d434e4d47823e351a4e2c2c901ea27126a4c1251a8f067c4b549db893a040406589db18d1351633182ed03e6314a6a1c1d70d91350609e80ca9a7f16b43ec4d3d8db6013e20f89d7009d14e629c86ae9a5b002c00a8d2c9a77197c69d4d31867a34c269dc3f7096114e629c809a9a731a0429b86b49a6f1a0c5d44d35889e1442699c3f703fa2b62698c215062134be0d58199013534b600987c69a57067c04d4d298016004c00a876e971f002c5c74d2798a228a44ca4d258ae20fd2691c3670bf214643584d1f80a604c202ec05d1a3d348602e809a9a3f067c0984d1d80ae04b268dc225025d168e1af87c2881b10342d145098a061422307c60f0ae6168a68cc8d11a2f16b44694d1586be216a52ac33914aa011463b4d138b66235a688c8631a1f16b44324d0d87260b2418d4c318426026a606c2cd1861142628484d5181a002c00983d5124d342e26d85609a13002c00980150ef5341e009800b002a2082682c4730a850fd61fb83f50886004c00a83d299ff004c00a8cf980161dca677c609180d2676164899c9547136c5514ce5809210aa66ec0e1023133563418cd499b700543ac46ed8dda107a66ac2c90cb932960218047099d31f6306809a98eb233c50e88d098e309ac5ee4c6b840631061b38310812302446354c3b812233524d5c091135509660488258933f02444cf45cd81221732615c091194930360488c7c83d702440f54bd1812231024f5c09113d52e3e0488c2a94ab024452a4b29812231c2530c09114c12c8e0488c0c8537024414d4af381222ca2576c0911645002e048800a802702440094aad81222bb2531c09114c528e60488a38946f024451b4a9981222bca14ac0910529270e04889c2802b024400a45a78122169a059c091016528a60488a9891ff024447f49978122265a14ec09105391ace04886b290a702444294a1781222ab24cac09113290a5e048829692d702444b549e581222792492c0911249263e048898e938302444e04975812225d204dc091013523d604888f494270d7c431490d86c6206245bc35f06c62002459c35f0fc522be0eb886e915720dc1d9c3b30fc1180e2b986850c05229e37d80f09147038444fc2c9062d223e33882c9142521b61948a3c90830684565470b819a034c36a4417882e165a0efc3231491000e001870b03bd209e03182329017027c21147cd880612e23ccc1bb12191d5e0dd83028e371bd406f47058cc228a22e2c31318ea0c422adc33b0a5306841de44f38a3e276225bc1ed03fe11a624c83d688cf0b0c4c344658ad20702231c0e1097d116607a831688770b042e24439829a0d62110c671142d02660f78a588123024404c88270442202c1af832d116629ac6774221812202644138249044110c6069811b003a0b92110c32d06be119445388b308ce11a453b86910d1e29fc4e786730c6619e433b8cf9116e0b7c4208baf04420d9c1b486b50cce19a445788a3096e0bf425e840319c90886011886d0f3211644428889037602ec4374099812222cc04c88a70eae2104193846508720d844058431044110e6233846906ce0db445b86b70d6110c631984388443024404c8757108207ec455868b0442177421841fb8cc207ec52c42218132229c04888b30eae210419384650442118c234843b14da1c1221dc4f3087316cc2db81ef1156223c66e88ef113d10c6453843b087210c416187ed0ab6092419388b3044221b422c846308d214a4043807f0f9a0eb4145862f0d6e22dc34f85bd0d8e1c6c14847cd82fe1f32294c8a7087610e421882c30fda156c19388b30442118c2348bd10a521c1645b86b7054618ba294c3ad10da1164350869f0b7a1b1c36887050eba14a461d808104e62e3c0c74c3b875a21b43cc8459127606143e6c3430f992f4645988a7044221b43cc845908c611a4145862f0d6e22dc350869f0b7a09b45b6893b0da202a4050875d0a5216dc5e8888e88cb119453f88b68eaf026461d80908ab70884459846308d20b9c17581f903d219043ab813d06b2094c12b862f0ab6054261dc8b3114e16cc19a88ab187622dc6218cb9101530ee19a82c1044222cc23184690d6e18bc61d82290c820ba22e2c33705d5119611088b308c6119c23486b70c5e1ac4145836707510266048809908c912de3cc84590d1e273c31886330606166c2e284b70eda151466cc18b0dad2ace12b815088cb22cc45b853f0b6616b42db88ab115e223c2328841064e33641b0880b03de33745594cd9975e30942b2886d0f321164348868f18ce177433c893b18322f9242cc3e10b3d1196233846913d90b5e0f78c26813314fc048839f044222cc23184690d261b0431785b3054622ac621880a81230884459846308d221642d985ad0b6e0ab445588af111e18bc2b286b90d7a22dc45380910132209c67f889f07c2253c16ac1d114b90266191832f10821f3453f831d0cea119423382d519b618f445184870ce203f426940918cea159442c8439087610c466c889f05ae33fc4138c2307ca202c3f6809901221e760f88cb2813321b43cc80b901320b8c0eb86c90cea1e6422c89650bba175c56d8a6d194615142a18157014e1b9204cc67508ca119c15b8841067231a45f388a28123) (ReplayFast.packedGroup 6 0x364c42e833d0a3e360c4bd4d938182016234ec51f097618cc34e4d91842a19bc19e80fd14c228944bc8d1d07a9363e020812c9b1b276425f84031121017602e8c1d18de026a6c5c0e10259016619e80589b13010c022889e9b0f03d40964d858a3e360e2018c6a9aeb18d416f4c6b88c631aa530c0fd14c1353619b82c1190d303609d8d4c80b319c407e8a61190e04b420780591819321e33880fd18d304b409580af12d529be15c844b07d526a605485468bb3172c68442839aa629fa09bc51d0a890306060833d026e237c1418c69106a0b044d488cd11aa22d4445889d09d2100c33182ed03a207bc0fa881911b615945378c650b2e161c4f0827307be17643a587650c0131a60608867026e0a0c4668c691ada0cb446f88c309ca227420187b9067a038407a80f9024212f431d86370b36080c6ba81d1190e0b7c3b4835d13b620626bac7b904660a6c4704c87865a07440f88c8705bd35b63fd87b90ad535a624880bb097931a60608283094226a427449db83c608cc14989b58542026a4d2c7b91ae90a0e3fd867101fa0a0a34cc51f1ad10ace109823285070cf46b882c9133626941c88c510135030619e80c105060b0415980fd01ea192c1768663136a13a2159c0c1026e0a0c4da82b28c9707940f9882085670b0419e840f18d20cf4338897913b632644104283818204dc468833d105a0a0c07080fd01ea03e409088c51ada139445d848913b2149c42f835f0592217c19687a90f4e229419e82f3021a1a64410820f153220446c1836706de1d2432586491b0a08cc0e7828b053609041d782b3013a271a6c2c1c506a5360e1d583a9014a0a344e346998f4e21ec00c8d8306de1a6c34c85b5119e159431e859905720aec5fd4d838f4e22941d583a9014a16d44e388cf1af7159460c4d6d918a217c416832d0f52225420184bd0c7618dc2cd88d304060a6c11981d11a930d7c16f4c379ae230da141c2830fe5323e1c8897097f71b24386820885071ea42b540c1867a03041608bfb0506038407e80f510ba147c6b6885b0cc60bb4620c1e503e61f9a141cbfb026e218c060828310ba147c62087e3067a01846a44c4190ba0b0419e885509d2100c33182ed03ea218425c8b130c66080c62086a0850704dc26f840f05061f8a4a8c1f512a12fee0608bfb01c203f407a833d191e13946bd4d81867a35ee6b984f31af30b9c0f281f30f1d35ce1738d2183ca07cc3bd4bfb818234845fd8d690a3e018419e87f11a930b0417581270c7e3522690c0c117f6323e160833d18d3261c2744bfb85820cf409b867109be314418a840f191e14642698c690c8a315c176428385820a0a060c13701822fec28c851f10ba19c407e84df081e134c32d82830fc52fee060813710c6348407080fd10ba35b442d84e517f621526b6c9d910b934860608d210fc531ae25c86330c6e1a84635859a9a4303043c5856a98c3015c6b64c378326026a2b5c33d1ae2266c4d28391013503062b581371af6030407080fd01db03b4668883110462fec41540c18ad604dc2078c3709d20304076c51f1aed03066bc8d210fee00ec179810d0fbe35cc19688b301da030437d832d067a31841b389710ee2015c093817d1672151c1d780a9163d35e664789a5867a35c44d28c30986f30dc6bc4d7f905e35f62d988329a431fc469084be9af713944a44d7394c605f46b94c61867a3184093817d0a89318619e899b0082015c02d809b072225c43ac8c610ef535e626c87ee98c3100c6304d7180b635c26bbccd1105535d619e899b1adb049c695c1931a55351e66887a097c71f7c4598a7e93b70b344ed456b8ad62f8c26f80e11ada27646b54be38ad6018426f833d1a8e2f8c6b9c92d0fe135c60cf81269adf0cb41d44d47867a15ac0308d47024d35b628f8d6b8b6e232a6a3c56b09be0cf40be819f0326266c04d800d000a003c496877a986327cc61883108ad70b242b54b4f8d3e31242fd8b108ad70cf425084e901fa19c418b820f040604dc20789db1a8e1dc402b812702fa25ac04e80ab0fee1fa42a285490a321474291846d09a6121c25283db082a0f8401a859b0b3a07dc2b585fd169d351e25084e9081e30de164828381fa19c419e8c51062a0c5c6a389db041e0a0c093805700b60f5c61b809a9ad3358453f4d678bda359614b82649ac7328c2a285431666029c0c64d6194da357e1d285449abb0f341e788770a3e12e26a6c19302a134c604f89c69a431fdc68bc4030fd1343e0208d209a07003409e8ab10135185e18d81cb06a504de337813705820cdc628821517320c4c07e80f50b5a340c20682870c2e343c0f28bb69a1f19bc10a8b9901fa0cdc1608d4c9a07190c2ba8c8307b1228e42e851f042a19bc34e8633114612ea09bcd0f1a2e04dc5d6c5ad106504de1af8a1f0b5e04dc27484a117591a7628f82150cde268c34e83670bf20c4c32c840c975b19bc10a832d0b5e16a419e810d0592227c189812106ce0ea46ac828b0466074416f82e50c6a18e415c82bb13461e8c4498d03118d04de196833d042a03f45128d31042e0d9c1d5817d024e16b402b8016818b04dc06240ed86e22eb2060cbd301da03041704d5b8a3e2f1a58ac45d162935661e68c6110ed355e01d803f050a1e8a5cec51f1346318455085430cf619f4203844717393556038878e842f)))) (q (q (q (ReplayFast.packedGroup 6 0x19d43c48857021a07ac28f8d6283d72dac191885d03d60d9c33a87e304c6191c320865f10c2308c400850f06aa0d4c09f886a83d7217424b83230cea07ac31f8a7483d70adc191885d092e2ed42588bbb07e221846a281eb0fc5351640088b71a23076c6144bb58f162ed25b5c4d909ca217442a851f13fe344420184bf09720bf45b546eb8daa1baa4d2c67b134a2e563318d58934b19ec02c8b95134a35125cac0590cf62e54668881b064e29fc1b687df0cea209440f87810f06125c1b08d53018209643d0801900ae07c40388d3b006a20bc1ed83f3170e14745da869f0c720af415f8d930b8621bc2c14b9589b22e546a2cd9b10352e5626c89a5894204345ca835f13492e565778a7e88d311a45ca849905da07d46a24d598686331a4d2c36d056e0c7c50082e11ab233b45d18cd70176269233dc67b10b629fc1af8cbf86c220a4617cda31019255614583a88cf7016433d8954978b19043238643047a1d141ac8c2f02e20e7233dccbf178a0db41938d590cf635dc1a18a7f05ce0d840f7880e978b32fc1938d5b19a22f141a18d9492ab19d46d58955103a369433082e710c207bc65e88009b5719d43f1878910ae043453f868b116e0d8c2ea82591ac6147c42e80c10fce368603881f11b4136561938cb9178b04343ef8781103e2f1431d82bf0182096425287a11a9e0f6c02b8217105d356e6ad87dd1b0319d41b0868e9ab70a0c6ad82e7050607cc0f28a7f06c203043af4d5b86860a0a65fc8370cea356c668881b05ce07bc0fa8cbe9ab70d0c668881a978b0db46b98bc50cf60f2c5504bc59b522e746ad467b86da147c33d8bc49ab70bfc6c083009a9f18ec15e84a7094a0fa46a04b9d8a46353a583c3ad0a9209b46ca46a381a20b8233dc36d1b3e35cc28f867b173a03ac6ad86a30316100c1398b069b53062c1d68da7815215226bcc343126635e26d2c963126632643f34da3868632e25cec36d0a3e2e746ad86a313a6165417f4d939046364c41749178686245a6c0cd9f1b02129c319848d0d3e1bf413986e89b03367c05d80ef0df21bf437886e901b609cc0128d809b43256c1324d9f88c2117c35145a98b6616a446e4d9d902a16b440b4c9f8526327a440c15100ea095c440851094eb29d44444263892e12c4347850f0a0e22dc345886b03d6175413141eb818207ac3f3426380e200cc1314b2f8cea2cba6ccc3531b320d626cdc82b0cea147c5c3467b8a3e0c9c1b68b870c6a18cc33d867d05fe03ac25c86a30a8e09cc2ca846f8bfe02d43b6846f0dad2ed61808bb514d91236244848d01dd2c360688b0c9b3305c40a34d9785a204f464080129b2b02a447e499383d2264a6c9c6350c720af415f89b70d3e161c2de8c6294fb0ad432d8a7d060136460fc82ee9b1707b40ff877299b3060c66c4d8187f61a7a6b9c03b007a0c122b5c1ed0ad535b601883fc81830b4407b80c09a9b0b440604d418d9e1bd406d4d35814e271a4d4c0a51351347625287470046123437980da973b12cc6ac8d5b08ba2e72583cb8713a61a8c33d8b5108c22c1a61bc07102a200d427e8d3497c7204c1f08806973318f434b859894c304f45d486530195287e2ca86a28ad707fc40240c1893a350202ecc53006612c202cc05d10ce03042b580ed106a296c50f80ed106a128446f8059119a2824196888b0f6e04342018d6d01c212f431d863709220b8416f859b134b008c0dd86ee92f30ae415d86ee8ad701742b588c29147321446d469d8912100c25e84b9094e12940b080bb004a2f4c06d86f10df115ae2b5805d143d15ae02e88d50ff60cf43dc88b50f6e0304179810d11be016446684890ad60124030889d080612e414284210a42038423884a717a604ac37e8c3704ce1ba22b5c05d01821fec02c88cd0912237c4d280e1097a100c504421783fa2d2a076c2c1067a11a46c38b9480bb03b442f833d00ba030410b8d4d1145085e0768d9510bd03b602e82c1067a030410b804100b611a4076866f042a30ea234c06100ae010433182ed03ca07d42348c5281db01742b5821700b60174160833d018203b407a896b025503b6060833d042e01842078a610092017418780ed11a222ec44a88c5119e100c1f0841e81db018402d805700821a74160833d01da1dcc1078c3a81db147c19e8d830eb203b44bc469d867a35ca10bc05d05820cf40608d87172a085c3378d890b5a234c19e82c10cde08546a68b9901c20c4c6c3869d1a4208cc0598130972b198c09682ed1906010c0f28c5707a612c210bc217018201642db88d30d3235aa10bc05d042e15ae31f843a87eb147c19e8d82842f103c060833d14c2085c46888bb112a23142018d8b0509085e060833d081e298410b805c861f0b0419e8950842f0cf46c3812d01db03846c0405d80ba20b4668885e80bb0cf40608d97018201746c8833d1aee03b4070869c81db0854337833d042e0c5c68e82cd1a8d01765f180c100ba18fc32680ed0962141c6c9804100ae018462983f50ad603d418783d303ce2e526c9c33d025a04c4186814b12f903b66c9833d01823664020805b00c203b4070899b0136064c0954d999b2635dc28f8d9901c2366c4ec88289b37147c4ec8d1514fd366619e80c1025901766c9833d0182362419e8d770a3e33444188d831046018402e4d979b2a36444514d9590c6) (ReplayFast.packedGroup 6 0x23dc20645758c8619442ba8c8316752c9646b8c431972205248bc661122d2c7e16084dd190d1a5634a85968df71cdc18e86fb163e16d44984b1f81e2290427380611b0e16dc572cd4505cd290644b8c431972201a37dc2c1063a25442c88413081e0b4c39b82f3080a0c740788a6d0a32290434ec69d0df6231a520c4dd1481297e65c8812945f0f341e88596943712243e647378e6e34fc3eb4737865a1efc18e87d9198e19843ea843b0df70f840fe894e887716dc3e4440586da10142aa840508760cb41b382c9111e0c7437d83130cde104418880e10a9a03c44188a1b1046139c030873703a228bc23c8832945f10ac2da83db129e20ba39bc061063a0c4407c89f30e6d286e6c18403128f1a6c5e0473784660a6c41946fb86ce223c2a6831d13e603c4101821504261cdc19688310df6208a39bc925063a139c56846fb9b06100c34d859c8aab0cb440d454d865a20aa241c4410d0a155221dc32d0f7d101620283a106da10ec65d836d05860e8418e82ed0cc2153221dc737080a0d9c18e82c113e6120c37d843b0c7e19041898353038609245db8ba4914f258c0f9877090af28743f447378e6e101239fc66f145d1cde1d086fb03ea260c3ea46fb863a0b9a202c36d06ce0c7420286fb0e2332e43ff46fb863a0b9c18e86a389061a660f781e503e61d7a241c2c101ea24cc31f8314880b0c7465c87bc81e3360407843719376198446740f181e21a4c1cf84a110ae20b440880590fa60cc41b886750d3e17e436087f303de10141d6828b090625922e0c4510069120e2ea8913140e120c469440581e21a4c1cf84a110ae20b440881ef00b21f4c198837105ce0cd442381fb119e19d434f8a6d10f622940bf81851a9e2c944b28a2d0bba16f449c437183de0db467d884685070614372410385460992078c693073e128442b80590cea0dc43df87810312040c18e840502060c741cf869300b2128442b837101e207441b3836d10360a0c3ef85c11341040e1cf869300b2128442b83710f7e06243c0867501e207441988a7f12ca0a0c1b087df16ee20ac52f82590baa1e0c1b3836d10360b24338831502062684080829719661e822e0c2c912de304464e8b0a86e319d41b8831d0b8206245a0840506e203c40e88a7f06c22964323864106da0d9c1a98355066a1ffc3f0823f027e21346088b188b8303c4349839f0942215c02c87c50f9636043de8a7f12ca0b0c35187050faa16042eb85dd0837347425544059ab2297a1b8c0f103fb074417340f18d260e7c25080f0826f07f46b340f190ae2f5c0788d8106620c7402c87bd174219843ea8d51128d03c602c885717ae2b946c0836d1ac606245a0867503120dbc1b8836d14fe1a2c5988d610d322d4c662869b114e06242a48449026e33145a9836f06e20db42f185bf0b82106c0518c670236046406a80f10df21bf439b8bf10e221cfc1f6840519d1106e6628b5303120dbc1b8836d163e1b8c37286fb0e1e1d3c07884730232286c20d841919d22fc26b1c7bd19fa1f02572cd8115ca06245a0867514bf1a8422f8a5e95cb1f143ba87bd0cea1a2c1618a6d1b521c143ec87d50b5a177457248a7826e15246b185dd0bae028c3a388a70231358e33a81371ab624ec6afc5d70d15356e2ee868a9ab30d8448c4bd797ae20ca52fcb9d14bd353e06a80cf021e0c041828635057a1a7c1398af894fb29f4213c4d3084e13ba6a2c1f303ca005a62fcc5f053608ca4a9c953023534162e8824699d312942cb863b041a070259ec11b0956007c59e4bd797ae311e2db882297af35445a7c5b3105d2b965a787d68b5f16bc3e4485780b2334442d885719d129ee343813f15ca0d5242bc86503a2311c3e1885b17b20d8c33a80d710a2215c34585d517ae2c9425384ab10ba121c1ed8581089621842f18a510b7a16942d88c5d09de103c53d4cf18b02112c2f147538dae2c443a98d0499db09c42cc4ce980b2311c18c87c2967b12ac2a4811b01462cf420d847300a21b7c3a94c47865e1f0a602cc0119e12c1e6028118922b24544e04a5f960e1a7a529c0710f8d16be2d787d68cfb19f428e86a094230f3c1e5887314221f12351c67d0a3a357c35041eb975e33a45f2405983d61a8c02c883513d3198c4f440598d4607ac4338059109e296c52f88db11aa22d444587b7056e0c9c1708baf19ae1a3c3488c25063e19e42ee8a5294bf297c46a4bb5864e2ebc6008cf117c9297e19388b511161edc53b8baf19ae1a3c34886730cee19e452f8819063e0d9c3fd825917521da410bc05707ee085a18fc023111202ec18f4a5f849a17845f246a383d6219c02c884f11aa230c351883514be198446d8b6b10b228225b5c34306c232e440c4a75817204f46a789070195297e4f488348d47219c19388b511161edc52d82b70d46297c66b868f0b3e2ebc34880d90cee19e4225831f14a71d2c5f28369074e369c37249e9868624cc25bcc4705cd0fc61f88a53096e12c24d2c1d30d921b940c58799851e26b218fc31f07520eac44280a504d21e620f5c1eb10be016442383270cea0db43d388a5021a1a7c131882d068626944f483ab014a09b459989c6934b32e44de4263864e0db41af888904c633b233dc64b05cd098e1d483ab04d202940aa89c683d719ec4d281eb0cc60d0c6d241eb8cf6269440e8059106e)) (q (ReplayFast.packedGroup 6 0x2f140b781710c2d1a56161897306a2190434a48718d0a32020cbc2c30ee208f40f481968207040c3e5c5d512c91cde05088fc832f0d6432082ee8207092450185750a4e03c44928699032e0534081419781e2065c078892504921a64286850504b20f543b782a304ba244c11f8a59088618fc322873710e205e40ba84d31a1216dc34e8758832f01c40cb85fa8e6f0b0c4b983510c8208ec17788f515651a5612b82ee8bf7001403881f91ac915d60788a0306be354c3ef8675157a0964151879d124a1e820cbc19702a1149e2d98a0288371e343a5418f831e280a202c08101b2076417242638fb2063e2d9805e81031b2c57181d313e9017e04087cf073e017c68a8cbe80bf020433a87cf12a2352c29f818f101a368c414832d00bd063e0408983117902d62db8890810325446a58575010221243ea818f06c20d7c52f882e810f0d0c6a74081816a25442ba82631a96063c1b08675140614fc6cf869f080a02042db8086880b19d46ad835f0bf610142db882306862902202c3e1190a2d8c5a9841a831f101429f86751ae6367c536869f031e0ea205ac9510aea098c1cf8a7f15de206c1a18694810f1fa4403889904b2249430187370eb1020633a869f1ab629b41f085c316c62d4c34f80871b3e101429285270da22db405a870701020eb2131cd4b04c61f02351c1db19ad098e3e587750a7e098c2028a7f06c21ef43df81ef0fb20a8c33a86a30d15021e59b808701691a8e3df87bb04b2296432282c30f8a1dd42ea826514ea294a34ec3e1154115d66688574831f09b44e3405f8d3e0ea41d5826d014a2ccc148805f031d15d66988d4b0d3a1e0c3ef8a7f1aa60d8412c86a30a1a249419e87a1071e15d402b81f100e2325a34ecd3105e60cdc34e8a03066e36f2698ccd10faa36546984d89801a00143e34d31930634c24a8c39f12a219d46c488291a2a1a3a6c4c36d12a2210c45e8d4b06ce0b4c62186a292a3352c1b689510cea3624648881a9b130db41b382c314fe1f841b085050a1a1ffc30c8b1892a336946df867512a23244417495185920db41b382d3066e1a746c489509b7f352c1b38c4314fe0d7c3514dbd8b5a25426d2cd4b06ce0db43e08a7f0f760d842868da50f79352e349839f00b203c43e74b3796621d2c59b8d4a9b770bfc1808207040a291a6dcc81504b223dc3b94db783ea339a2edc5e10bb61d322b8c6850ae136d61648335130d2e860358ba115f528f60738a3c97eb0d843ff4a3d97ea28f26d9c69b0b3136c628587f89b5f123c25d43fd891e12e212fc45307fa114412f4dad80660f4a39bc5050e6d36ae16587a09b4b0b244b78c9d1a59365e287850711ed2c960fc87c6963f018402b8c5292a30b044a88b248d3b365c50185b301e22c7c2db869d1481366e01f803d0b35365e53f8d9586c234c26c9c5dd0b05362619a873e9b0f17440e6857893930cd44e44b9b973628f269ac4db081d2cee00580151675349e5d4877293a704046a6415d82ba056c4e9830098bf122c27a49c787560ea405289c68ea707643a942db85ba0b6a602c28d180930fe21a8c3e88d3198c2344c3b859230ea5abc32f06312b163358d26934b0b0c562475386ba269218fcb570ea50b6e16d831e980b0d846024bb586c22ed261fc08d187d11be230846e98a3314462f4bdf86562f7a22dc45b1a692c7e19b8b1e88d30d0c23446178596185a2b3c3d10acd30ee6288c3a9aef0cdc1734a5f8686297a09bc005026d31860028c6093b7003c4ed4a6185a22982693c33d1a4d30ae35c8c2a81ff0b3407f4b15807e2c524e6c2c913992eee2728bba9adb0d0c6414cd58cd6335263cc32b18f134e63348d389a1b19ac686499d8cd62672307c6670c1d359e1a082e699930b14664445388a635b26b1c05b046535860688d5985760b825d1cb91060123be5d183ab121223bc66b4d4f89ce353a501ca0319a220ca501c67501e21fe453f83611406205a6a7c0610aa91a8e1648d31067a1a8c3ef87fd1a7f32744b78cba8d471a8c1734d318f7e33f43de4d1d866a343e0fa82e6940709645014ce98e6e005a501c5050a1a249434580170baa07e40388a03001500e601c8d3099b7291440b4cbb8a1a2c2a178c67105e10a0e0bf8282942b0adc50a4cb38026002c66d4c6b80a602da5ebc27301692ede0fc8a58975b1f843ff825914b207e4492880493131fdc4c4881497430d2c0a849c782b2271a5a6c17f1699291612c8a4496ef20e43a54b4f8d0e2ea2522ca5903f2249400b498984b229640fc8773124b141428688f79b2e1a1400948ef82aa0c7a39bc50d00151bee12c801681ff03fc09c80ca8aab068c0984405880a1bec19385548e230c9c42546fb8df616cc4c446fb863a0c9c424869598861c422a6c3271079103619387c0880b10142a6840c8ca3016c098454d865a2eb2206c405065a2514202840d0ce21534244832d106616cc477882e881b1014196840d10460cb44a1440d865a101441887830e6e0c7407886950ca2153407e82c9081a0c5a34ac32d080a1cdc18e80f109ba1534328c48908061a54142883301c219445a746958c621a5463546518aca2c4c522863c881b084c492812a810302040c744058e6e101437d840c8aeb139c492812b026203e4687440d8b520c740788b1f058219d4592866f042a362418b80f50aea) (ReplayFast.packedGroup 6 0x110a0dfc6e90da61b943ae86cb172214ac0df86790c7908d60738ba905860d54099835306c226f43be880313b21464587811501aa040c0dc824113561b2c04e86d2820729cc35a86b10c7e1adc081407f85860d5409d8ba9193a0bcc1a98361094201fc3a2823f0476105c3d48821013607e402a8c3680ff26f440786690a661ad42e7857480430b0c1b3807700fe0624010824f06a60944161836700ee01fc0c48021049e0d54086823504de12cc61a854f00ca1f822a7c2c3049e0d4c64e8371047e019420dcca9108d0dc616183531022153c3ff426f82fa062403b824f0942274c125c2c3049e0d4c1aa8c9d175204ec4a88745047e092c55f89c104de2084058c1f9157630dc058891284df093c1618c9d17521d141a9823f04de26cc35b8ce884df1434684424b882e211a11ac02100fe06240c2817f06ce01dc179836917d208d42598acd1aae1d8211ac0770312093c0c2817f046a274c161824f06aa04ec64e8353047e105c43d87a70e321c1211ac07712a1008603f818502fe01dc01086830d0a1a1c3db888b18f6111452983690dca2fa4600874a804301fc1d38189030a05fc1b38077046a12cc6ab8be91802070412589ef04ce09bc0104065866a2672010c1c118022fa40c280770042222c520884e8043043425982c306aa30d41a98249031206140bf807700422c6c3f0866b0c2e091c5c487f88043043425982c306aa30d41a9824909420084423866b0c2e1ce2010c2c306aa2ea408684b3186a0d4c124854f038230045f484890966092416184a110721d2c3a6875b0dc214ac01089d90baa177c087884d109212a435b86610ad60f6c5288064846b106c03f83a7030a0b0c1b3807706a608d41b8888b109e2fa460081c114831d343708a4100410dc61b3841b00fe0e9c0c4818506e2274e58d87f10e6f26cc35b87f886e30b0c1b3835306aa09240868371108a231461a854f8cd6185c53989ed0a9e1ab21b8c2c306ce0d4c11a873710f6211c5f48c0103821d3437080210bbe0dc239cca85048d1cde33482c3193a0d4c12485330d6a173c539849f8a1a005220dc07f031206140bf82c306ce01dc179836917d230040e08b5d16ca2d842178c9d06aa0d4c09d841a885f21dc3d1893a883719a429986b50b9e105e2868b8e849f1a0c342868711aa093c3fd425191aa20643fd823f193a093e2868c7a80cb1a0c64e8ba90d5a0d4c24f8a73039a1972010c251049e0084032407f866201fa1f6c5cf1749092e03b836b159a039c29582850eb60f343a5420d8a561a743ae41c18bc21a420dfc1bf060501fe39b83af00fe01dc14789d317d2300434786910c6217842ef824d0496106c2cf808302be0f2c08c8115198a10bc3a3801b03821c4c3b5873907da0834300841694a719cc341868d109e29062ef8d1d11b527d643d888b10ee24e4443441b86f627bc20d872c93a70dac5a08be90b3e2d4c348844b1809215e1bd869d0e6101fe198807f0e6f09ac1d7471997d230944e9893a88cb19e462f407f80fe2d0c38c4237846e119238cc07f00ee1c641bd87310e6e1ba401d81148e6f0ebc050811a8e3326b45a08737023507065f489cf0382241234ecbe90d1e1a442cf8b530cee112c368407f86ce1a7403f836b02be058c03b83af13b2151438c47058586254438288c711b62d64467868313651c6638c885713a70f9c2cf485797d2274a38cc8570e31274e148871d12a207bc42b82e7184a0cd45bb49519032204440b880f0d0624e635b89b290af0b0c3828cfd10911a7634e83af168223f234ec077075e028408c8be910ae167c5a9869108961a7242bc6770d1d1c664098d1d0ffd1a7603e80d5019e1d2c3a6872d0e321b541bd823705fa0af42cf868f0d2218c42f1858103811a563fd87f30ff21fdc67787f08aef20644088817101e29cc603407780ee29fa121c3350b89018e11985b700c5040e6a282ee80ef01dc08183610fb9040e03b8a0302060d8409f80f1048615d62868b048a4f07cc17742438cea04ec0a68361027a15d416185770ebe090c1b3869f0bf20d2c34281f305de190c2934243800a1a142ba82c301e20d4c12188f5013611fc14d8adc8aef1a1433a82450aee0d4c1b3869f0bf2149e3e585d284ff07444f0415383ca0bba081c67500ee149c1b088131ab6200c5988a030aea0b0c078853f0d260e7c081800903e60bbc1738641066a0d541ac87ff04fe2e1c123839d0b76054c2db8be316c62a8449c410386c201dc2ba82c301e2040c0a885050a1a069c58286851762263c006875e82070d8403b8a030aea149c078839f0d261a5434c869d0206023c046839d0b6e274c5f18aa1101d1a760f282c306aa19041158b788d2b0b0c17782e70c820cd41aa835904fe0e7404681038a1a01e203bca03020601dc29387f50baa16b43fb85b710ad01de0818a030aea1a4c1cf81ef0546099412e823b047e01dc2988951001a05040a2809b00de1fb2298c00500d201cc04d819782861fb203bc2a30aea07bc12e823f0476099429387f501e20e7c2988197001a01dc037809b0586296434a8645153d01de0f7869300ee1fb4046868712e633ec1ce4531854607bc12e823f04760994002806900e6296434a809b0fda18fc322853102ea16dc2d687e9081e1a7426987f092a31dc400781e91326296414b863f0c82))) (q (q (ReplayFast.packedGroup 6 0x15e401086170dc2188c58d890e8dc30084370462385860084250806d049e187443d87a911fe0eac1d4817d02fe0a2c2d886228c3b008448c46178d6e1fe435b802107560ea40bf81850c2d15e61cb80210af21874370c919108d187642286690fc214cc35585c1109915e61cb80211ae60eac1d4817f051618743f887e50fd62c6c2d887dd0ff2126e4c986690a661aac1618cef0c0a1b845c7849b0b6615e2370c45711f5187601083a905160eac0c4817f02fa35cc16184a10c3a093c43d87a90b6223fc311c8111b2201ac48988f91101187601083a9075605fc6b982c30c3a228443b85b1101e09646c889250ef5187601083a9075606140bf82c30cd214cc28285cf0c2f336c2fdcbe9038230041468b5e8b9f1aac302850d0ad51706282850d049718145c7406580ca00843f087f1121e1cdc58d40658042092c422891900ca0dc642386b71099019633489b30d5e0194423424b85862ea4010824b0e8a36443bd83ab0312208449c8a448497008403b83ab075205fc0c281891ae6254403b828d13ea07045f48c0116ba092c1b845b183822fa46024575856e149a2b5c44300262cea036c7a703122d02010c07700da008441a839f146a153e03b80d7073e296c53b406d8d0601b2293c0d706560b8220bc1730a0214ea036cc7906620084250810d00da26821d0c6090d6901b6010806d105a20943c183a105e60d9c20b82c91aa62b841aa87df12de270412c813f027a2c2c15487a108ee17bc61f891280db31e4036449f88be127a1f7c157168501b61d0802106ce0fbc198806c87df354c3ef82c91a7d01b6010806d0fbe1a0433f8cba80db008441980210f060e8433583670d6e0fbc61989b30d5e1ab4046847f105614643048605178e27644188b0b02be100c4118527075e05f403687de8a4f027413585b10a4d13ae5f48904874300841b3839f021a238c1d083a506be354c3ef881b0d06096469b87a10a9e20b42a285490a3211ac27586af0ad61b0a275c4a1021a19a4333882b09d6104441880e715422a5408c83db19ca208a2b5cd530d5e1ad430e86230f39153e1d0835f00420d9c3ef881b1aa6096469b87a110661a0c35b89b31056039c4ec85190d5e1ac4286864f0c0a327400543a180420e7c08688e30a9e14c41b4836b142a20943c0881f074220b22a7c021073e0434471854f0abf2f6440d454f8a7e00841cf810d11c60d9c03b836b142a2fa4412868310661adc4d9882b01ce08344ec453198f2206a217c8a1085d149e4128781103e1c64417406d80da094224fc45d178e228220bc189093e09ac20b851382c6151224fc18906620eba20bc07710ad0fbe35b86af0d5a14d463e43a1831215241988bfd17d21a3c2cf80a90cee2fba1b8c331180230145ad893a84a30a6c552410182022722010c02106ce092c127c8a503122ce2125c077116a117422f8bc711421a0c4d986b71161090e280893c8093091424f4021858601dc01083610092190434188190ff608d612c8d910ed201fe0f78c8a809300841b082c306ce01dc1aa8353009220643fd8745047e32745d4813b0ed231ec0df88e0809301fc024853f0942144a0dfc5ef0bf501fe010836700fe012429f8361074a0b0c1cf85450a3202c431f81b783de0bba058c2c306a608ec11f835502762ea464e86b50d5e1b0c30e86230d32244c5038443013501fe161836700420d541a9804906c2043403f87ff0162072c12140b185860d4c539806513d901fe161836700420d5409d8ba902660d4c0248361074a0e841b4836b00fe06dc539875f0a8a146405886b4836f200c3be800f0372026c04e86e502872fc458789530d9101fe1618ba906a60d8412082810ebe01fc058c63f0a4d01fe35a80658a322fda024c077049e00841b082c306ce01dc1a9825105860d9c0108355021a012403f87e10fe61cdc032407f86c22ea403f8811108e1d1441081f919f501fe1618c9d06a60d541b080770942043403f823f0476106c05884b300cb30d403240b185862afc47a824a80ff0b0c1aa8951096630d41b8404985860d9c010835306aa0d841d283a100ee0da41b5807f0fca1de43ee87f304761cdc3f8848901ce012400680b90282026c04e86e90eba27642958b63037e007c08c4049804201fc1b382c307420d541b087dd0fe60d4c11f823b0e6e1fc407384890e8a1de43f2836b06d204cc1d280770ee2001400c81f90a62276458781bf02320274024804d013600d43f4814307de1fb203fc10d05860d9c010835505e624bc1a98361073e32745d4813b00fe052405880e7046a1d1411f823b036e0084161836706aa01fc08682f306c224bc05880e7046a0d4c11d823f0e8a2ea464e88f5000a110c34c826f9822005a11ac36105860d5449780b102762ea41a989bd034e276428c8103001e090404d40b185860d540a4813b175232741a9839f01621d1411f823b046a06de3d488211a0e06dc4f581f9015e1704489423591ea0014023877b0a6626cc2af84ca816326f440786690a661ad41408a73001e23d203fc2c306ce00841aa813b175232741b5836906a60e941d084a100fe08d43a2823b04de1ea441080b1013509be161836700420d4c1d083a506d20dac03f8235047608fc073848909660d5409d8c9d026601dc4ec8b0f1aae12f408a83cd01aa06fc04e809b0a1a) (ReplayFast.packedGroup 6 0x128403688470f0e20e441f88490136027415089130baa2aec278868b0c6619dc25283e707c21b1c3a78b7480db0e5c1ca81ef04b2092433086450c8e0084250806d049e050c0c48bf7075a36a45a9851905162cf406a870501c2039c108809b00d6244c57d85d506961a2c06586331576129421e83db04190846322863f008e134c3d24143872e0e5443d87a901360274150891315f617542e5845512521a2c2f980d50c6a36ec2d688d0816318fc32380b106a608fc11d8973027632745d482590f522084683809b00e20834228854e816309241cf8bf70a3202c202ac04900ca26f45fa824f00da16ac24f866102860e541cb88ff013a01540dc818900420eb40328361167a200c4098cc501aa2fc43828a4700061d441348d5116ea18ec17f40558c8e128402a813d0e720d6202ac065021a1874082857900ce015401a83db00ca26f4322863f094204345fb8aa10a3217044ae855f09dd050e0248065137a01b42d5849f0cc2191c1a98c9d06aa04cc09d82110372091412080150136111404e8b0f031201941b08b3d1006204c2a4814301aa1d440018d5108e5084603289bd03122c042fd4049809207bc67d804903de249412c849f0cc2191c08682e704220e541cb810504de001401b879b0f22011402387ad0f0e15dc1ac8133027e2c3c30b860f088608bc4d8461780421dcc2c6877b0912039c4368a95060a0af410386170db20a0c08a811901aa2774028458d8a661d822bbc23f08371434282844284df026c47a82a11741084624f804903de249412c853f0c8e25cc1a98c9d027608ec11f841b0422001413784428423008404d82a1122617542868b8f0d1618d4436410385422bea024c49f0c7e04340248335133a0e4c4e68ba90e92041c29985fa8093019429f849f0c8a191c03b810d0092004409e8ba901960d641cb810909660d842bb404980ca16ac24f86470c7e2fd42c6828111ea190c010810d0c3a040c4d5808d020a08442e080e7060a080c0e785050091084632386430a0a1d840248211039d040e30e85ab020615e22fdc63f0c8e31141a941038c8e18fc330864509420d84081839711fe04140338055006a14341ed83f91542157c407410382060d4a2c6c0650a3214cc56685c0893f17ec3118219905a01946a980210942043410c849f056a193c32d82c9103621b41808bf71056038428c8a7c843306240328d5304b2092440f87830f0200841cf810d072a0e4c47f834710360274150806b199a2cf406a870501c2039c4158d4d0f4207c41068a4f0f3a2bec2c6821908a2172c2d685f28e0b0c145d182690ccb1c7414846238bf611d60328d530042141412c8783124a1e8403881f1193e23d423a88ff1382026c24f881b0a6a04ec15a890702f511d60f880710542244c56e8afb0b9611d4585461d86c21a62140c39506a60a0435a45fb8586288a2e0c361101d16ae0068005001e15e61b0875e8abf257421284d28a9f09645d4835306aa10cc11d813b136a1e7224fc2590f062ea41a98c9d06aa1e8411d823f161604ec038809b05421e74228820c84970e5c0844235987e2452106c05503e200d2032c33100ee0194470806500ee08345ec8834841b01dc032820d0cc2236c44588b50f6e157c46f88590b562272106c06500ee08342a78834841b019403b87fb111622d43db80210e0a05fc16183a90b6208d440c406586622f641258065093e1c140bf861d00ee08344ec810f145914c646b8661106108365f4820c80cb092c032882b0cc2231c465824b10ee22843d1855f119221642d588928a4f16dc44c424b8b82019401084a1021a19942bd824b1066035c2938d6f0e0a0ae415d817f030a17ec4fc8b2113aa28442bc424b8b82092c31185308ec3191431f87608b831704471861d11a5238e03285c10cc214cc46c88e311ba23ec48748e38aca366c44388b10abd170603286610b82238a2afc0210abd17062e0862380ca190435b83931365170630e85c111a614cc2e080650c4623ec032866111b2243e42c889a91f7191431f8aa28c471704032866100420ea444387b31162237446c8d7b0c45170603286610b82238e2d688e28b83019432080210c7e19143308cef0b81238e30e88e3004221ec45287a7119e157e2b2855f0751170635b8c07136618342e084db0e3232940be88f5121e1f822e0c5330966103c26981750b821fd442c87e891c7187446847618ec2134a42bc4d318e6103a412c5ad081d1d8669a84cc8e6f332c2cc406586620192362c909109914c630e8c7910590196032802109420434298883301ae149c6b7863505720aec1d5817f030a27e459089d514221a342fd80270b021b12298c5ad0a611c6635b84790a66342a2bcc0270d8914c65ec85308aeb1ec44e088148a6300844128781103e20c41d485310abf306431145318c621a3a125c53104961cda298c61d0a61092e38c855f00420eac0c2817f17d20ea429f8077142a15e4125882a8a6320b42ba85308e6f213450a88328e331f7c2ba87e08497143425986b70d0614144d98c07072e092a382c02107551b861c983128c4700841d583a902fe06142d888fc8c2f2fc4596406593760194259802100ee355c1d583a917d205fc0c281890af220e441f88470b622eb22bcc4b31aae039c51e8acd060a1174295826915ed01963418c7f00ca)) (q (ReplayFast.packedGroup 6 0x1524010852d06b60d7c1bd80e7022a046400d80df09220a0c476435b8dd21cc4348868f089219dc49d837b01ce17ca080c2c10201050e3418ba9027a050a147c0431b1d0a362d987b4849f2564409424b984a3004409424585820cd4641410782d2041a117c67f177d070e0e181c7062507360b0888882ff06b46978058817f0b041998312809302fc02487ff107e1e1434984f106e1012605f8451021a01240bf824b0d260734147417f809202fc228869306c2093c29f86b70a2605fa024c4510cd2125c0248d5306c21a0c33184448093114424b8669017e0e7c024877d100620240e686c3102206241d789190aee0d9c1d180e113521a0c28c895d09a6135c1d041cd8d6e205a024c451017e0e7c14686c3039a09142c6836906d601242bc8b411672127c40f86a30b6621fa0e6c28d039a246411741cd851a0d9c2a7836718020bdc28a82450cc60a3424b86690d2604345a086830586197422f84010a1224bc262835b0d6a07342e8860d048d0e8633484c30742103a284cb410a2a14242958b39093d14ae3f28b8d1a9a07940f983c88a13198c3348b410d06125c161865d0ac614ac2d685088a570b0c2cc82fd040a046408a801b15f202e432582ee8803198c3348683092e0b0c32e810d080224bc1ad81cd0ba2195c539844f1a7215aa200c693048a145417b8c011682117c33186690d06125c161865d0ac624d42d684010b2e142222fc46115d61802146c6b71b6102fe14680bf0ffe211c349883f0f0a13c205fc28d08a21a4c08680bf051e092e6a983610fba2e3430e813d1a6e092c55c428f849e1df4404880f1022039c0c48576849f0bdc28a8245051e093a17bc36b16910a3e0c48b391682127c1e683cf11da21da127c7a7118a039c22f4245830a1e6205fc28d0cd202fc6a9828f05ee16341b482450a5620b443d88a50f4e093a147c669051e0bde17b8810851f1634341828e8b1b145448c8d73075620b443d88a5049f093c5a6428f8a2a0d9c1b586ad0bf21824147818500930624416887b114a1e9c024428f968226b4284828f0af22ce451783a28af32d04416887b114a163205fc28d017e114440b857906c22464469457986ce14ac2a7c18916362e3469b864a8a570d845a089ad110e22c467940bf851a114433184970cd202fc40882f70d06111616187dd0cba2e340f2861d027a34dc1ac83951a090bde40488030efa24645fe8367074626a43418afe817f0d8405f8189045f08bc48088ce817f14541b08663092e19a44d68b4107560a3c1b3836b0d060b0c35686af0cba17e430486050a6e158c2b584450a1214ac08c81150036246c517859705ee081422e86e5180a1b2433c80bf0c7914ae33186690d06125c161865d0ac60d9c35685f905fa1662284c8d1110622b424f428d88a214242bc8d53051a1df440188090ffe1ff440782b701ce0b840698ccf0606335c1b4836b03762f740c28576851b14fc349828d109a05fe2a7817f030a1704465428d851a32b440d424f849e07645ef428d8a7e1a4c146817f030a14ac2e0c0e70a2a117c3c082b7140114ae3d188a110ee20ac28a8048851b14fc34985c101ce26b4147828d07562d041b5845f8a56117422f84be8be70f341e784bc8b831e8c4508877105616364d6828f051a0eac1b580488af3144c228454f8a2a0ebc1d5828f06d61ecc458854f119515de08c89ad075602841b4836b11f9153e073852b8dd21d7434786330cf214ac25d451586d20a345e4451385862e3411589868a1336c4299866916d21422278c18906c20ebc147828d123227bc0c4851287db0fb41a94451804223044068361101a16cc2288690893f0d840c489ad051e0e8c48c449b95ae1a6223ac6550d6911ce166892a84df07c413744518bbe22f2214c5071525109e28784258a0e341a20ccbe90e8d093e571824e85071064028424f85c20334040424597fa221c45887b319e508be0fa8b8c82870e54123835880ef177c67140499492074c024406589aa2e2a024ca4903b22f72010c33100ee01240328021106a0e7c52d40b183ba3052010c04900ee1fec03b804900ca0d8440c8cfd00ee0124427810d073e01941b08819016223545fb8519004236a40c483ad04b20b0c44587b709422cf40f781b701aa18fc322870501c2039c46684cd1a9a134c2778769084a10a45a540b184b20b0c3dc89250ed207e40388d910c82327c47a8151027e04ec2868c7b073a1452024c331009101b63ee835d0fbd01263418065073e0124459806506c21f7c3ee8cfd00ca0d843ee87df0ef21f9401084a1021a1f840f780b116361fcc1d68bf7167a36a428c80d514b21c1431f864501c2039c03687f081631f843f587790fca0084058814301aa043c5d183050506081c10cc7f70b5a1fe20a1c0650fc202c40be836100421f7c3ee87e10ff20a8c0a18a3f0601050e3fc86b70fc2039c0a187f10e3226cc3f48397093617542f68b670fe902c603287df06c21f740f780210162035452c83ad0ef21f943fc8143060a04645d1826913ba19920a1c0e101ce1fc4677858c8163019401083ad0a7e0d8403b811b022a277407280e70fd61de434a88fd04da09a439b406d884e257202ac64f0c7e0bba024c06506be012410c847500930124032839317520cd430e82e680930154024849f01620e5c1ca81ef0cc2) (ReplayFast.packedGroup 6 0x137c5484235878e0f04152897481e32374293808710621ec4078886308d208d468982ad0a721f5c3fb84a3117e035c50c44a3810e20c42518363102914e61a285a28a6319a44cb8538846b08d43fb446981e2218c35c88df08d229fa251c2590946365c3b944a3898617bc2f3850719fd11a607888630d72237c33a808710620d8c3fb881504b211a43b98abd098511a6043883106c620543fb869510c61ec409e8ba906e20dfc1c08d0285d30ce415686b915aa19ac4f18d2f19822b1216bc37d0ab50a76591837104760524130423581e2218c3d88a7f0d1e1a4446f87310baa1ae414e854681e303c41cf8087142620c2078ca7f01e2021c418832d11be0b5c3eb818907560d9c3fb87d7004222fc46f884b010e20c419688ad0f5e13c434182c90f6220542ba82e91b2e199412c808d133e17bc23b82350ee50b5e0438831065a22b444187af0fee0b5c45f868f17d218d433b8a4b0b3e1a4416f80230896160427581d30bc50b5e0438831065a2a0c043883103a20b5c0ed8d1285af205417482d683d30cb417082b905ca062408a811b07560ebc0af80a1003a31c2078c0f1010e20c419688ad11061ebc31140f191be1fdc07888bf010e20c41968baf056e22b444187af08d21f5c48c8bfd14660b841b4828b03a203343a9881505d2141c0f4446981e222fc0438831056e11a42d986a311ad11a60438831065a205417482d703a20b7a174c8150f6201c403580751b7223fc53d42d78f62141c606829703d309942f785e719fd03c60438831065a2ebc15b88ad11061ebc17080d119ae0b6c1b487530d1e2fa433b859f19e21a42043c2d7181e07a445f82d70fee03c446882c303a2245c0438da311ae226440a85df151d07a616b88dd01e2234416181e885af128c43180f111a20ba438882c30fae008445f8663131206dc1b0804914fe237a0f4c4e30b6e11a2078c8dd0946218c1748711109622b444187af03d222fc16b881501e2127c3eb40f1868603c216bc2c305ad07a6251886301e2008436d40f18a7e0b0c25188630f6214c41b087f7102a261c36c82e7117e19040f481f901e200845d4813d11be1f5c1ca8d2b110114c6251886305d2212c38888ad11061ebc3168531102a2ebc2d84531934a14c446b88bf10b2149a316c4a310c60ba44258711115a220c3d7862d102a269429888d7117e1a3c33b86790b3e0f9c5f2462d92021d72251c33f094515f633c868a805700ac05b454787862c8c306862f0d621464235862d154e151a2aac2c315bd128e3ae84a30ec222fa298cad703d20b9a28bc1a9137d128e174884b0a620ca43fb855506ce145c17381d1094615f418282ff01c2039c4db88c90bbe353434c457d894a145c06a873106ce220c3d786a511be259434f84510afa09cc2ff863d17221d92352c7b107162c8c38e451786521cc41b388830f6228b425384ab1192121c31d848b07ce0c0417f80e10d66237c33489970a2e1a9442b46b38d3e11445eb45318fee14c43eb81a11ace0f1c11385170d66049a398c6750706237a298c555076e1ec429888df0e3b30ac46e45318cea1f5c2988da3197a2052298c2d311ae14c461687508aab1c7439887b10aaa2c8c3fb4555877e0b9c3f587310aaa07cc0f287731752025c047875703651fae39881a10fed1e6633486ac8ec32b5c331896319321dca3aec2d30a62235c17389331b151d5e35e88dc8ea3362c1734731877a1c7615688dc8aab195465b427784a609dc12342e985d215543208b3e8aab0ba41be855506660b044fb871d041e2cfc31f8315186a03d43988d768e3b0ba44fb837d06660b0463b83110b8a18fc07a871d1aed1cde1e383c1070e17322aac2e9066619c439b84730aaa2974174473786fa0ba22aac1c30e610ba643182d305d214c46da88bf00421f5c39b88d10aaa139c44c83e11b4620543a4c3610e73177c5f045559b6a22fc43180210fae0cdc39c873711a20b04562805b0aaa1fda174c8631b6a22fc01082e90fad1ce6431874911be1cdc46888630fae347439c805e8e9f063c45f473989c603b239bc8630e6e14fc07887388e6f237c43187370fae1d2601087388e6f1fdc19b873705cd1ce66da88be8e6f1c140f2873183e61dca174c33705820ba4499871d9ada07943b94719867a0b2c1078d6315891c1619e80f5059a35c456246e1975e0b6a36dc3430fad07a60fc81e90ee51b66499898d16561dca363c50b0fed1a563fb86c70d2a143c45f46c78d0e1a1467f469586be00b22f5c5e50bd6002a332c25907260b244b78d37193a33e22a7c2b71212153c08787568c8702c45ef462386da23ba284c3290806142230bc0cd1ab113ae6b084ea8bf72f3c2c245c19802070420c45a3878e0efc0d589748b1b18f41f28491091e2e5c6318d928af31e2c2bbc35f0f0515ae1ae8b548ac7171c356864f17fd153e01182dd17b914ae6ba868c8a2701340c3811887c703541f1450981ce28f45e08d23097d130e1248da088a319dc6af44018d0a1972131c51f097d01fe20087bf04c629fc1b0807f0f7911166648d97164a2e32200ca7f073e168a0abc66b0dc100e60ab803887431904323837f19110dc6591823b19850d6e1608db680ff198c6648bb700fe1f1a079c0f3024d0a0e10789da81bf06242a2816316720cc45a086e90e621d7436986f30db6))))) (q (q (q (ReplayFast.packedGroup 6 0x10c006854514fe14643b4866909a5108e002800d001e1e0c3b8857906c61d7c283850f08861ed42f3823f054e09720efc01d001e362406787a504de0ca420a8783092e00140068821008e010c0e882df0ee215e40ef875f0a0e143c2a284430a321ed42f38685047e134c153864f0872098220ac01d082a2e3420fc0cf0f4a09bc0078d89065200140068821001e003400287e7092e362413780470086151428c84d30cd21ee41b6861d1231105600e841486f307444a78378882b003c002800d1042198c06787a5092e011c02185450a32134c3278cb086f307d43d6401d803a1e0c1bc800f1b120014006882103121e2c051871109dd0de600e8783001e3624002800d10420624088c78b008a0104006833f022208cc2db8d44803b028c00e828d931613ba088c2ad0f690076137800f1b120ca400e810f12ee07444848111000a0034410877103121e2c0be80cf0f4a028c0238043092e135c3cb828d09a619b433480870f720de41b386b286f3061c13787910f3622146dd80270846107c2a08a1e851b09bc0078d89065200740878005001a20840c48181030e05f41bc826f0f221e6c14687ad175636ec3d885ad0f690de6137800f1b120ca4484878b000a00341b3837906e61da41b1875f053e1c041e14379812610542a3401d800a003400788211b121dc40c4878b0302061c0be80cf0f4a09bc19480a30126011c021830106060d9c138801d09de125c1bc878308de044c4bb890903a2105433286b3801e0014006864f0c920d4c64e83630ebe0a7c11f83c30886304435f44158f3600dc20a446f801e001400688211b1209bc1948301060600740678271014613bc1bc87830f4a125c0c48181030e024c023879b006e010c08b80d3019a2bd410287b10cda134c2a384158d262b221bcc005001a003c41081e1831204a6388878a803b003c002800d1042362406787a50146135c3c7826f065233140c0879b030e00dc13886e30e121ba439487070e061b4c36b81890f222b2409a896514fe2cd42ed836514ce2d5c08b801d037602c40f040cf814612cc4c584ec818b061c58340a3801e001400688210252362405180c50d061da2062c0470ca6010c32484cf0f4a1a1413780950126022c28f8acd129a1a1c48f84428147003c0948d890126011c02180a30f4a132c06287830d66011c00780050086003449a84cf0f1e121c5ea40c5800a00340078821025236240238043099614642a281890f16024c2a38669099e196c3228cb0814709bc00781291b120ca4002800d10421e443cd803701ce03140c480eb125a045408c85450a92006c28d80a3019e0c145d183ad04d21b92067c26f06d2037a062c00f0252362413780e70652001400688210f16033c3c182b7199e0c0c138841508de021c10280c509220de40b181810a890de63c8879b006e2b241bc81870e5e045408c801b0d95031613780e7056e0c0c1028ccf04e223b425d84030a42146c3cb80c50b6a1eb4398c0d3175511be0078005001a20840948d890f16033c3c184150ed209bc1948ccf06ce12cc23786090f691b1e0c3854888df199c04986c70d6910561378329199e039c15b830304e21e4401b851f04c60dd449685430976061c319848f170616543d8846f162a10542e187b50e3b16943d640cf8116025404980cf129a1c4633186db858632c206bc403010d033e00781291b1209bc0738329000a00344108a2d159a146428f851b001e0014006876901ae1e0c010878b019e035413786d506020d9c36d864f0c7e32c236ac26f0f221e6c01b8635057a273c34586cb0daa176c39383648e031ae43da46db8f6a1b6635c86ae851f18fc32284ce836b0ca40728181022904a634a8041001e0014021800d025206d43b881a10af106d6020804302520a3c049808b0db20d140da46d984de1e0c1918041008604a40be800f000a003441087910f3600dc0d087e7135a0eac6d383a28d8f13dc29d46b38cd2151a34ac343051d145e0078005001a1dc2184c9830f5909be3c3826f0611063e010818e86130c2402180451a1a003c006800505920c6c1be87e7012a024c04580470a2e3624010894d126a125c26a866589a6151e27b853c8a2f010c022833d113d0c260218045113e0cf402180451a1a1ee4007800d000a0b2418d837d0fce19d43d28367012a024c0458d89004225344d187a90a161dc2137c7870086011468687b90592003c002800d04de0df418487e70c7e3344175878284df1e1c4f9833913e6010c0228d0d0f720cd42bc8a7e81e3143c22140c5808601140078005001a1da468687870f2200dc1bc872f0e5a1b2c38080cd01c60312043c08710c61a541a280870a2d03666b0854681a30b8406c80d10a8d021e34a810d01e223443fb808711be142c3a7408791ba344c46e808710620cb434187f7073e284c611881504de0a8c3328c7f0f3909be3fb80f111a21a5412c89250ee601c428588bf021a063c46f8c0d0f620e5413746a58d061ab435786a514e60d4c1a882d104851a9600882cf04860d5234ac6a50d2a22fa352c7d70042021c01688308d2b03c436388d08a2f218c46e80f111a20ab428b87f688d3018407e846912d234ba332c2591a4d18b61be82c906a516c6697811f12d115d606c89d5004e0b922a3c0810b81149e4bb8d43168d128e058874688d3) (q (ReplayFast.packedGroup 6 0x6161618699184d05661af82e082ab18341c586b0826716446c34087845e021a094c591049d044639f808681e3164463a40ef8c06021a075c985010d0366205808681af182c04340a3842a021a04ac667010d024e3368086811719bc04340658b221e4a023c5910c2901162c886128087182404340418ae6021a01cc591082100de2c885b8803f1644207401d8b5a021a00dc5a5010d003e1c186830f3100361618960800b006c28b841b01460e7c137801d0f060c8c3c8879b006e00143dc85790c4500162dd80a304de00743c183230036011c022800f000a010c006860f010e00e42bb801f0f4a0194299878f0996285426e8776803f011c022860f010e1a4c2dd80a3073e007400f40398d26028c1cf801d0cd21e9400fc5790a2e028c137801d0f060c8c15b801b012a024c04587910f3600dc00782df008200e44a6801f1b12333c17b818506d2153a01cc26f003a1e0c19182b705c20b7c051801b0a7e1e443cd8037142a27443cb8a1b0806056416d83690072116c210404184de00743c18323056e0b8416f802303a2145c051839f00361e440078005001a0eac4d68369051601043c78a1513a21e5c201828505fa06f42ce87670c01010613782f3008a010400f83470465028e0078005001a1dc400d80950126022c051850b1299035614f83c2819f0d141e040a3803a00b43c1401f89c6007a025c1550755007e0208043134d00760458095012600744a6801b003e1ddc2718694803f007400f826f064e0b0c045809501262534331826f05e6309c0db877f0b5601240fa83090f71007e045809501260074094894c803b006c1378047008600743d2801f00421ddc26e84cb0a3214cc3dc836d14d9007e00e87a50036022c0078005008600343c587710352028c34980cf0422007c28c8553142e012a067c6db0f15028e3d28047001e0014021800d0ed214cc33486bb0422242c269865b0ca6173c3da404b867e0f0200fc04700860a3a00ec00f001a001400f87e700421ddc00d804100861dc40d1801c803f0b4c0078005001a1dc40258d8915421ed400f85b70f2d007e1378a9507c21c743d8401d8686049a00dc00f001a001400e878f00360434051882104de022c3c8879b006e1dc4067804b06462c3400f83670706222444287b9142e2dc44ff867512ca14743d280ef0d3e137c37c86fd04e616f43cb874b0dd22c5c1ee880b0a91007e067801b000a003400787710096007c1b188410ebd007e007800d000a00743c7801b0ee2033c025826f06460adc3c8879b006e15d416f80d903a2007c3af40cf801e00140068821003609bc17987910f3600dc3f388e500b2033c1b4836b01aa035c3478be90d2219dc2258be512760e9c6d340d7801e003400287e70036035c2bc40d5801e00140068821003a1e3c0238043154212942cf87a5090e0e943348b0109a5033e13782f311ca003c002800d10421f9c00e878f00360434067878301aa0c0408880eb004a03c2088c00f000a003441080cf0f0600743c787e70036035c2cf40f1959e12ac2d583e903f61eb2075c78301d6035c56740eb8f0604343cd80bb01b61bd434e80d79b4616aa06ac26f0f2200dc31d82bd057e129c25280251a81033e13782f311ca003c00680050fce1e443cd8037056e0d7c17086e105bd012e0d0804100861e0c1a08126803f01140208956803b0074137801b001e001400682f3012601043b881a1068a223200ec00f000a0034410826f003a1e0c19180a3003613643d287e701d60adc2728797094204343c8879b006e15e417082df05b6008c1b4801f135a062c37286d30de21c3c06e8001017635a418184030415007e13787910f3600dc1d1847101421ed421085ad01ad00765ca801b801e0014006826f012a024c04580470086033c3d2801d056a18ec15b878300361da43348683003e129c4a684970cc6134c32e85370ee2012c2aa85d101e1012e049808b012a09bc00e82b70f06003c002800d1042362431d801f094e25345c687e70312107a00fc26f003a003c002800d00361da434180cf0f4a19a415b8783057e0af431a82b51b12028c3c88037003e135c3c7802101aa1e2c36589610aaa0e0c39381330222130435a804b14e5044613782bf01aa18ec01082b70c6a011c02184d30a3213d436a404b84920d94347401f84de00740078005001a006c3b48683019e1e9433482b70f060afc15e8639056a028c3c8803709de128424b86630cba077c0118025082a1ec42b785870f59006e049808b012a09bc00e82b70f060afc15e863b0c6a033c3d2800f1b120ca40518005001a20840888ca30d420dd417c80c515ea007c06a801b004a253426b8b8d0f2e0de4376401f812a024c04581170096007c3cb84a909ae2532088c09301160254137801d056e1e0c06787a5001e362419480a3000a00344108047008614642918111129a125c26b84d30f2e19b4043828d03c209bc15f82bd0c6a003c002800d022a046c17c804b009a1a7c2fe8af4851b033c3d2808b012a024c088894d008e1464021849709a619b4043826f003a0adc3c1828d082b00941bc8b8c851b09bc15f82bd056e1e4401b81df8d9e1c6a088c00f04de007415b87831b12028c25084ef0042044200ec01d051a028a00ec1df003a003c06787a5082a125c002800d1042108c023800f000a) (ReplayFast.packedGroup 6 0x121629f8484890314fc240453d8a7e14f229dc53f0a7501662b08058835b06b402c41b1836201620cdc19b00b106760ce80588a0b141402c45038a0601620d7c1af00b1135626a805889bb137402c44db89b60162273c4e700b115662ac80588abb157402c447f88fe016223dc47b00b111e623c80588aa3154402c45358a6a0162297c52f00b114ce29980588a1b143402c466d8d6e0162285c50b00b1068e0d18058834f069c02c454b8a9601622abc6bd00b1138e2ab805889c3138c02c44618d7601620d4c1a900b1105e270805887b3025c046841e801f0f640d486b908b605543418c3d0c9e06942d3860d001e105a22ec8b1003a11742b288a90b6622c222ec45d08c2165a333c7e5088210dc401825911ee179c3ce83c88ccb11b42a44653854630443ce85e718f5128e25185e28ca30cbc19687c28c4718fc5f54531812a1aba14ac29504b512a6129829485af08d40ca845b08720dfc1df40f18d7212a202cc0f100b20c7416b87d3065e32e441642d780b203c46d1882d05ae0c8c42342d781e2368c41680590a621fcc16b80f11b4620b402c829f0a630cb442f42a185420a4c04d411d89ea084c08e896888d330f42984427853e244202cc0590fe505a60b4816712fd10961648683189e20ec04d405980b2217c21384251059109e67080f0884b234c078825910be0a7c01688bb084a1e74234442581e2179c213405991a610943e980f100b2368c41640598b660162110c33d0b5101664678221045610943e988cf04420cf4423835f114a21ec3d3805906ce012e15b8cd705c2012c1804059884a1f4c1cf805901e20a8c3f982591a6e2084038879d181a327c3138603813615bc56e45ab86be1a42110c39f084a1f4c02c80f1054616dc44a85ab108e0b241c98157044204441018c65118916ae2d5839f084a1f4c02c80f1056e1fcc12c860301c222241818367040634dc11980571041180e07882591ae2103c69b882118c201c464f45ab873e10943e9805906be03c40e881e303e220842d585a981ea267222cc2cd08b11096078802111761fcc21281f10b51109601088bb0fe603c446982a3182210942d4c0f104b211a66cb8820884b03c4038879d04b6172c212435b9b6a0122078c35b08d220b4078885f0c461f4c198881106c216a4467898311aa0124160833502ad0d6e078885f10220d84469835b11aa260c54045cf8582339a1adc5cf08d220b431187d301e2217c01088bb0cc60cc4408835b0092233c16083350bbe31344f0435b88d220b431187d301e2217c01088bb0cc60cc41ad80488b9f188c3e980f110be0cc440883610146012453f88d48b4b022c63b40f19a3211a441688110c06198446785df0b9e22ec46980f10b49185635c8cb50c2a1a92301c469105a0cfc52e860305d5173e234882d067e173a311c8110b52233c2ef86228c9706ac328462388d220b41a188d305ce07442e644a989520efc0d5840a8c3b0ab42a744698c3a346219dc33b08d1187640888d300ee2a0230ac45b07b1184e13a860081a30d8c068460f86c63442305c4d9190d182602186aa860b039c198836d147a2e6c18285950039180e163864a8b9f2b5c33d45cd93c200722dcc41506f116c627a812e8b5b19ac62d45ab99ae211a2b5c32d0ad516a62d988d28b4f09bc1aa45a58b6e22522cec345055a16741df838509e9168e20a83c485d30e24174459d86760f041e382b108290ed61a283b5051a164607c83108b0f0ef41aa813b0519044619e81108af3318416dc0f90135012e02582da8aef0aac5464575802208f412c8d98849f0a341de42438486093a214c2cf05a2005a127c5d512ca2382121c865049e090c3fc85cb08aa10a2002c0050e6d11a600284688ae700142d84235800a08d229cc0050a7114c6002853085d30014174429d800a0a720bfc00502fd0dc600283708adf00146954553800a36b22a7c0050b45094600282508a8f001448a43f1800a0fc228bc005153513d60028d2e898300144cf4091800a0242254c0051855121e0028bd088e3001462b446f800a2ca222dc0051645110e0028b928537001414d443f800a2bca21ec00515d910e60028a3887a700141e94433800a10f2211c005087d0f5e00283d6852b001414a4421800a10ca20fc0051385106e0028ae6882b00142d340b3800a02ca208c0051451103e00288fe881700144cb43d9800a214a1bcc00513290a5e0028296869f00143a14309800a279215ec005131d0a3e00289c084df00144ba409b800a026a121c3830d062b7c1a8864f04861ad42e387f9027e09ba121c00515be0b442aa883307060d442ea850102e6090c22a8a93029a2f3c3488363102e28e42f4827911b10a3600285cc84df1154549424f90ca0e0c117883305861c8422a8ab7152508be01688c0842b1cd45194211880616a20f0c005089a1154038813b14722b0c13288f904760d3c1a68c3f0135077e2918b330a8906f60de833100421e3c0f087a10cc6077a0f0c35f065600843c787550e660f240de81e10ede197c0ef41e1984a185c61189cf0d1e1a4416f87310cf222ba0efc0050ed200843c783d707b21d5439983c907a6335440281df0f420d7c53b8cd70c2e1a3c34880d303a219dc33c85d515b21dbc2ef88ae83bf00141ec83d719aa026402441bd9a8e00843c78a7f06c2))) (q (q (ReplayFast.packedGroup 6 0xaf446183ed0cc60b0c51043ed857a230c56b84b6860b142c3fd42bd944e282c15e87db0042219c19f82e719c2074440c85df16fa162216bc55717010586201856507c2286c1428c650b2e275c0b082730b86117a16ac1fd0bf50af650489e91186283446d83e1057a219c5b58da30e72206215ec9e91186283446d83e11b4620642ef82d50b1509de139845e804f009c01282e4820317046b0840481e335845f4868f0b3e1a444e7867708960b7c06884a281d3076c1ae8c16801b0034460404989b6012205ac26f06a500362d988c1001a0072024c4790a661a540aa869d00b1003646080b5001a203445e85df13c207440248a5d10b502ce1b3809d0e0101260748843117a003419380b300921f3a059c8bd01d2210c1938413003e02cc45c800d101a15943cf8873021a017c46186691af219141b085df0a2a1a342c1867907be1b9c0804049901a310c02488c281d30cd416088bd001a2034074885b06c2177c621868d118619cc1c985ad07da055a074c46f0fdd02ce07480b3058222f419a88c318ca080c0ab40b3917a003440680b31886216a059c0e906663614460843f0ada02ca074c8c1108603a446180f110b60cfc15682770a9e1f3a13bc40308260ca40738a3d17821a6c6c640f1860a017a074c8bd10860034406879f04ee081428487cf01e2216c201856506c2177c2c1868d184a18cc33c86e101d212f2078c34311820ab4078427798ca22f20bcc33f05860efc1e0828d1076059c320868506a227c44b18276820710540d8800481670ccc1df83c1033a0a32057c533099100363f7800d10b60cfc16b400d9182003446180990c820a8c3f7867514fe1a2c15e85d50f3a02ca006c00d05861a0c05786af0e8a18fc1fc87ee815f23043f7840f00d60e0c42d839703de368c22380af0f9d0036161810310e205e400686830d5214bc4b988750abe103a006c51902060034213885b05860d9c1aa86410d06230c1b68cf51085109e53688c282f3003442d8103058605e421387370d060d644b9823b0e6a1f3c2b787ee8e6f040c0068179084e1a0c4b9840f15621fba39ac367073a05c43f7442789ee14f20bcc85b0a320b0c0bb817906aa25f433986831186109c18a873e884f216c536836d10860cdc5fb87ce801b0034213472f833a06c404d400d8206003465088c282071cd435481ef0206103c39747358a0205cc39a834b03de0a8412e872711811cd60b985010a7a146439a809b0e6e216c461867519fa1cfe5c388428e6f10e40d883c28e6b0b0c11d83530c820262354c6a903de1cbe34182c306aa14040b98353047e21d411d809b00de2304223c727088d040e28086830586040c1a988790abf2abc46041038a021a0c161857506961fbc09e878f03f2040a1fccd911a6e1e3a1cec331123102be1b38393108602bc39a42bd827a05c45d440af815e0d846174171873e05c468a882882e305c40fd80af021a017c461840f00d6067c0a8417182e233f44144171873e3452059c2590f1d02be1b0835f101a20a412c80af069605c409e814d0f1e07e4150825a815f0d7c41482c306c220340db86450c8209641ac823b015e026c15e817502a2032c6aa40af86c220341af882905860e7c0db864106b208ec322863f03f609643e7884306ce0234035839d02a205f405981a7015e151428c872f0f1e04140fc8265006a175422a83f90d16157c31a886d11711cbe1af88290586032c070872f11811cd619389190a091cbe19383670e6a1cbc2ea8bcd06011cd61b0880c8e5f103c193836700d60a5c132888903de20a22d1c47f00b1157623f855d0b451c9e2f785e710e91c7633485330d5d1c6e11a83bf036209ba388c5010a7918260d882b10785117604a86088323253c04a409f813e064220cc45d0831128e22e84a28097117402540d188ba0342293c45d0a4d07a622e81e889d7117427545c188ba17022c6c45d0b191c2622e8b1c89e31174278432588ba0c922edc45d0bb51c1e22e89048e0311746dd46fd88ba2d3237ac45d138d1bb622e8c048dd3117447e41eb88ba07aa373c45d1769159e22e85668dcb117466c437788ba0dda0c6c45d03191b8e22e86e68dc3117463146d788ba2f7236ac45d17c90e8e22e83a28da71174564419188ba0642368c45d168d1b0e22e893a8bc711742f146c188ba1b4235fc45d0e951af622e874c8d77117436b46b788ba1b92044c45d01111ace22e87468d4b117436945f388ba21ba2dcc45d148d15b60d884148a37192432a85b885f718e417d8a3a894f01ac1374447852e099210dc7bd00422002080c53309ba1322023c101008e0cfc3524047808e04061c483b2808f04041d9845d091212cc19f82c10cd626e462780bf041e03841018d5713b217cc25384a50a32146c0128b3f05ce19040f9821b0d6a0ef42fc804702fa16642dd84230a9215b405c844712091a9635c82ad077d04061d986a5067e232c0808ae48d4b0cfc1568a868d3b067404d469588f606c402c449f835e04aa192c325093d19ee1cf802c8c2b00f45fd411d868a047217bc3830c29094619282f682d70234128416982d605a2325c3450c9515de0d58576800b0ce400241558d7205520bfc08f02fd14fe29f86be8cdf14fc36044e98a7e13a2277c53f09dd06ce29f81b28a2314fc28844ed8a7e13b22b0c53f0d85) (ReplayFast.packedGroup 6 0x110c0e2830d0356146c20a8352861b0cf422342f1929201ea019c0390066230427284570c9610ac114c44d090901ee002821f04520a9419e830d076a12dc03d81f7005e00dc11182e901fa230c45c8d85035e1064098841507da2a3203dc005043e08a4152833d0f1e071c0f181e705e200dc45c82e91186361420c8557082a11bc23f807b0aed12de152833d059a03d451289b91172230c6c2810311810ed61da84d1096e13c43b482e9002d13c6152800503c6079c0f2803705d2206446d8077106912de26883b5054a007c610830d000a13c43bd8d211056078c0f384b689e30cf422b83f505491346152801f18420c34002833d03e607dc01b82e908ae13444158d8510691346152800503ee00dc17481f109a2236c03b881884ef312c13b8bc089a30a9400281f703e2007c610833d1b0a12de4638cab101d115e0d784e102610c360028891076a115c3ac81f70619115e00281e706190ed607a8222861b0014114833d076a18fc326822300ba0c342b983bc876b001410f833d18ed0a664b485b084470cf44b484f5024d0476116800480f7115c03d40058446001414c811c86170cf41e28c1f0519088e1da821304460cf407c828d09ea0c2c1de422384460ed410984f5067a346a253c4f5067a192c16d812a876b0cf41da811d0466016c20a83bc8447088c2b9833d077a105402d8a9c8447088c1da442989ee14ea126c403147618dc25e42178a522304196835f042e23646488c230c6a19d440b84d105be238442681d1072612da10bc35f139e085c1af832d05bd085e64885b511360cb431a8159004619d447086330ce607443fc839f0a9e15841af85291182221c3d984a703121f6410b881703a6093437783a901760d9c21488cb097635a428c84030a6110a632f84d9092e19a469d84b10a0e10a46924217842e117c37d424d849a1a42253c32d0cea238433c86330a9e0d7c29488c1110e1ecc1d783ab0cca0d9c13584a7102e1bb437384f102be058c42687d90976223c46540af89aa125c33480ae8a9f14a4460850b0ff111262258449083914be0d6819b013514ae24c83d68a530d7c19688870f6603c2268c4d111820c9c44387b30a2f0d7c07844d1856e0c9c28484d102b1142615b83271a91134616e81d10ff2205c19388870f66012c1b88367094e238225bc7f9094f096469b801700e2143c2838a93047e096c1a8813b0541117e3418ba9081e0e541cb819f1a050be613486e8813f05e417c87bb0652039c22f87df056e2e9c4448a570fc60d9c101809f05be1fe42ab82ad023218241df819d01360d8c3ee823b0512186c115825c8233155c268409f85f21eec073832908be1f7c52b81bb0ef222241ba87e506e605e45d3809f01a60b7436b84a7023201344cc44a782f20be43dd832901ce117c3ef888914ae0dd41b98779174e027c06982dd0fca06ec06686c90e1a082c1b387e3056e05f42538d170b6a1fd449087dd0ec60352253c947097d117e17c87bb08be198c3f780210cc21fd40bc84a70fba12d62ef8964894f1f8c19f829f0ec61c6a22fc2c308be29fc1b081b70fb9117e36d87e285fb139c56842f985f21f7c53f82fd0fc60d843ee8343058604344c389a500bd0bf617c87df02f20d040d787f9073e155c65387e285f31de43f2817905f21f8c459837085f30d140d782f90fba19ec14f87ef077a1384325826e85f3183c4c841798a3e05e419182b7018a04344ff836d06ea0dcc1798b5103190bd61a282630a7e0f020c6c0a7031a1512131c3450c0d03160bc83230a3e317417982b716a22cbc25a81790646147c62e82fd0b5e05e4191851f18ba0bcc15b8b51165e27fc25a80c482f327fc28f817905ea147c0bc82f9178d05e625b89ff06da0d9c3498179094e117c19480e705f2098a253c5090586119c663885b001a190425c853f06aa04ec184445f88ce1f3a0bcc51f13fe0db425b8179063a3174062845e86072e343e742f98a3e31744ff84b702f2029c17c40c58a3e039c06284bf05f3147c17c837306ea2c54253859506050bd617a89d88a131fbc33184db95ae229c4f841798a2e14244ff817909b61a5c1568be68a2f0cfc284c9ff09b60db43c488510969136e28f8c5c89730d0429441798d2614fc4ff836d10ca0d9c0bc44b7903e1e044a188230cea2e0c25ac9ff06e60dd41b6851f12ca151405385430b7a063423680e71b5e1b0a14cc29909e90bf628f89ff05f2129c18182fd0b2a12fa053c0a70a8912a62de85fe85f318ec17c84ba860712a418144a78a3e18dc25384b8895312d45cc44a78c62164c5c1445f867e0d0c3e1444780c2139409840a7814e150a20cc557035e0f121b8c32d06da012a081c339055a040c2ab83be8207155c081409f822a027c08b434b8a56175c16f8c1717861062152c3390146169214ec90d03c21fea14ac2a500d209920f0c25903c210dc220823f11ee1da403881f10529095e0a5837083c307841b8825708aa31ec28b84a702a1095e12b8b7304de0a7c2234257873e0d2c0f0835104ae0a720f0c13f03c231ea14ec4a9053a05420f0c259027a07843b4444784b2281c132825d00e208fc3b48b4f18f510fe15e88348697219c137806b06fe116c1c0843902a20d2c09f8ac318f5109e1be89f70ab61712202c5bf0b7a2ee21fcc6630b9d0fb62ab855c857b)) (q (ReplayFast.packedGroup 6 0xb0c283811d092e021e28780871609047634182c302120d541a9813b038a29cc35a84290a1504266da8467072e0d0c0848c550d31041e00287bc81ff138424f40fd8186039c24a407b8aae1cbc1e2406d88fa05aa031c4cf099613fc29e4045859231dc008c5c512f9001e19c8311078a041c0d88007002208040314037866e0b046344009806e01140d6805b001200c44148489067a20cc00e85b71046100c5328126808b01146be810d0012017c41a866b006e2b1420886550d5a1abc29a809b0c1a20ca022cd7d021a002402f8835006e19b44194009806e138419e800900b6011404d80f9033604aa022c00900ae018401b84e11afa0cf4109850b008a01b43d0849908b218fc58f406d812e0a8410982cb03c608e40e7825f0cad01163fe800900ae011441a8d7d105e01b44c1404584260cf43358c4f08b236aa004c03709c235f4417833d025a307409880f5034606b400487a105960a0c56287fd00da03f2004c33d006e138460e8131035a026c09680f5001201142a9862318dd011619e803709c2307409881ad0136084c0d18d7d105e01ec11987fd00da0d3c2a8804501fb260c41a40e98d7e2fe201bcd7d006203a441a851f006e038419e84bb0c661a841648367022236144a240e9928600c4349882f006e03e40708781067a208c419801d053631942018203178212fc2fc85190a42011404e805b04ee08cc2de827e808b19ac2088475158900de19e804512e20c4410987df006e15bc19e8031096603a201bc33d0fbe00dc630809b0f42126407f40e98256049c03084e8808b0e3c19e8391006e026a01cc05b035a04ba018c0310ce20cf407e888f072231bc04d805b133a047201bcd710fbd00c6002885d00620d840e3833d133a03e401b82210ef60b2456286830726203c4b78a3700d207c43f88265193611546844037838e0cf401b4031838e0cf401880378596083c0ab4031806e071c335833d0062116401c8553119608cc33582af18a2188431584110caa1ab2018c037008a0f4c00c8553014600c419e8d6b01d20b9c41540e981d2079c463406788fe02da022c221038d00c60e3833d0b5200dc2a983d3101e232c01b803107b603a446382a3003a15945608582806f071c335833d119600dc407804500ce087c0f884590ef5019e0e38045038e0cf40bf80390ef61fc403d8071041a08a2022c1e3008900de46585b71126007407488c7006e08c445c4037867a071c335806708b2089401b877a844b0cf40e382cb02ad00de07488c7119600742db8019006e20ac0f3c1db03cd019e109820f044a087c0bf877b0fe200d403382288463177c50e41e781d2231c449800510ba21dc3d1810d065a15ac16f8c8512f103a60e3866b067a03a400882cb041e079c01c8c51119503a6074817f0ef503a6074882b000a088c42e4229867a15e20e3c00510ba08c44158229046220ac002885d06be1fc4002885d119a04342bd805f046220ac19681c714d6203a0e3c1c7138a096407c877b054201c428781f10f3a096c28385d88463001442e88cd1b460c3c4078c43118d08a646382238b66085a0e3c7f1067a266c4e28d7118c2026c647877a837319b410b403980ae016c01c877a835709cc30a417f859a05fc07a833d133606ac04d80cb0722193418a417f80b603d419e8221023b05fc093403380660cf408e81b90b5222720dcc2cd01ea252c19e869314c605fc0d5c1411336026a08ec00510aa043408e889d1262017a08ec7050fd103a6330824480f70a4c159403985962b12019c033113500de3318244806724fc0198823006e00e43ac404585961c641578ac48073001442a832d18462a644034037806e001442a8033104624fc2d98795021a006401c889d00be12841af8045100e0a8c11885d50f3a1fa2022c32d03b615ac49080e913c202f45374039800a21541af800510aa0cb419e80570072201c15182330426011410185650b32267444985f9100e00642b288690f2a038407c809b00d200d41ed8c170b06170c0eb89ed0a3212ec248848f0be5011619e80fd18c21fa201cc00510aa0cb41ae8a6a806f001442a803310460cb42d9893f03a2087c01c875903e2201c1ae8045113a00dc15a82de808b001442a81f1100e0d744c1403983a2001442a832d0f2a04340dc82cb03c6201c1ae8037113a017c2b589e1129e1284012844b07d60aec16f4037867a001442a832d0cd60c4c36682de806723c46bb4005823a001407e8222800b0114114829901ea0cf40028131034200cc0fb8770806708a419e8131034200cc178829901c20a9400281d1006e16dc174830b0fe100de114864b0a360cf409881a1000a0a6407a80450aa60bc41528039035601ec01b842b090a10d40a382c90b4d01161788229054a00e40d5833d00f60a3401984a1000a00240e281c703ce0c342db84a70c960e146278289008a10dc1ff848508550c3600281e7038a08a40d5833d00f60a341528037061a187c098833b89ea0edc144430d800a079c152859d006d0c2e1858d8511450c2e279889c85e308a419e81af026108a62b981ab067a01ec146896c8357087c002407b870e1642019c2a5000a0cf403d833b0b6e00e401982f109ca06ac215830b0c9608a2185c2a5067600e4272842b035e11ec20a855906150a6619e829883570cf44a080050aa6) (ReplayFast.packedGroup 6 0x5fe3418cae82e70a9c0034165872a0d4a0afc0a719460c7a0aec32f06461eec00287e082b3206c0a1c0090f7d04ce28e8bbc825f060c0c586b682470c9c5d740d984ea33b2045c2710411018e091804f0dba1c4a020caab18da1efa007c33902660df41648586800f17d40a1812f0fba001c4008967100e022c406800f0f7a010440980d9102e018c40c41438fba022c285880c825f001c400808b101a1ff419f849b14b903960c0837501c9042628081730a750106003880114fe20640848816800f1f7400387ff01162034020836706da2064341812f1aa62ea40c2412f800e1ffc193812f0bea092c045880d0fba204c401877d0d1e1a4433c85dd0daa142a097c041011620343ee83a7025e02a42a4850a825f001c3ff804106d20dac3be86e88083001c3ff8327011620343ee88030efa01043fe8d53009504a615b8a57110a057c35b86a50e2e1b24058823681cb03940ae852302c902b623c80588053008402f400f868a00a40d0800f025603ec0708131000e1ffc283850f160a02b4191811391120d9c12740298342003c09580e10262001c57e85070a1e2c1401480ad992a1ff2014c0070ffe0c8c444836702a20ef428780ad0051003e27084d9000e1ffc40781791032003c40b40798646049c0708888805300a403c40f382e61c4206cc77d1006001c3ff808b101a044c15b83290e6205e433a84510d16077c2ee881715b6029c2a18545194629b462e86bb0d6e03cc3b686c901b212a41028a5682270adc1948001019a337c07181b502b2222428982710d76022436987130cea082c2b2863d0926041e228868b0bba1af2079c2b706521cc402681130a4d036600387ff056e0ca439884a110061df407180d9021e03cc36586cf0b72028c34780631032328c28e85670dc503ce00387ff056e1df40eb85691466161403185d70d12206456d854481b3001c3ff80e3056e0ca439888030efa0b844bb811b00c6075c0588541103216e40518ca2818b1c3c352406385a61f7403187fc8117031440c8817000e1ffc04587fd06461f74401877d00c603c2062c08b0ffa29fc6a9802c814719dc33c86b28117022c10d83431002008425087dd16f60b9c02f869903ca206416389330c8212840a1887d01822ea421b880f072a2a842b7851105fa2f8a045c5f510260cfc40b82e703a235440944087851a089c0794063801e22da023c2bf16dd001e06c833902fe036404387fd00c620641c48007102e0ab4023801c810f041c3de80d9018a074400380870631018e06c808b18ee031409781c300c603844b3880703a2001c279880f08e61d7c05181f7190a204a031c967100e03140e8800700c60b34165875f1aa207dc409406381b2022c3498967000e128418a8317070e06444078005014613bc00f80628323259c4038d850145022e4b38807011619c46c2880e82ff0364081881682d7155c1e0816b077d031617380d9000e1284062416b833a0c22099c62d05920eec22d827d084d041e00280d8808f0b0417980470265001e00381068267313c03d4007800e04be1be80d8800f205c097881901b20b4c1cf8133000a256c19c801d12ce201c0bf880f080605ac6c28b130af6155c101800682ff19c406c8a550fb905ae4018403080a11242f1852507f904ce0978965103104be40b80d90213003c3ee40d99002036408487bd0bea204c45b8a7f103219ac401877d065a185c3218767184a205c0968133025e00740abc5650b3230641388cea8267080c56980a2825b04b4300412f8e3e04243de82c910020364196877d0dfa0ebc1d5829106ce028466e831a825b09d41368cea8247165c091859a825316dc403412384e6082208ec6170c2a0ae460141098c52042406c88b701b200c41798803023a18e415c82bb07ca367463281ab1771047606c803110020cb4179880305c20b7c01181d103ae04742b28c6508062ee46b481aa823b0cf4164880101b20cb404580a3022230ec1b3805b12aa08ca084c967100d01060208b8c820f20346da87fc81b31ff406c8db5101903664b387fd100e086c160880101b2008425080eb922e017a06cc21b00621df406c81611b39036610d82c1122e204a062c7fd0cf62032049c0b10d65021e19781068083119c1618507018a03ac02081ed03fe1d7c24c813d1572048c285850f09da2c142638570808303ac06288070a0e0b0c0e886631026036424b84d909aa1ef40438819023a024c084804108010476401877d129e27841ef867514da1a7c2eb81df0a3a17f43618b170d8d021e3de84970586198c3418669010e197409981c90aaa0d64400813d03e606f206cc0c5100e119c18e82c30cc6203c08e80d9103236d43ff8087080628f41a187bc810f141c04a80868213143c58240eb83ea0314331811d00b903160e88663018a03ac1f8862310260f6c09481910126036440c40eb81d620640968d370d3103ae26b80d9825e203a062c66301b2105c27284d7101e03ac062815681d7135c20b85070586042440c40d981b2141c16181d10cc60fc407588190a1604a41ed84b1092e042208ec49908e103ae097880f126e04a206cc507023a2064097880f09ae125c06c80eb124e05dc29e850a82af26ec3ff412f93fe142a096c467063a0e0c400834306b61ef2084c1090d060d541a9813b038a14ec622411d8cc6)))) (q (q (q (ReplayFast.packedGroup 6 0x21c0be8119057a20d4081884f056e08c4197808706ce0c04087830e8237008418288c2810f10fc118832f0ff6185c08d88670862222c3db808703c1046e197888b0f6e0c3450740818102306a043c691010e1a3a026c26b02360fbc02686e8861f0cbc4848103109d0c3630b864302ad0b961cf82b711550ae613781b1194d055e3478c93014504b623b8510823b125435940bd8f92008444840a58aca0ea41d58c19014a304a045c61301161662013c35f184a15946cd8cd713c2253c17282df0bba0f2c01382b9017a2b8c27587670dde04b40ab811d0b3106f600a81bc836b1fa43f887e10aca366c15b81b50b190c2e16182a90596053409d826103e90bf629e84d28393072445e42f7830e1b420dec013001606f43e341c983922182003c841000d078e0f1800683c3078400342f18e4e001a174c45f000d0b866998006852b0a54003417182e2001a124c24905ed0b5e3298006859b15d400342a18542001a165c619000d03be077800681ab03540034235846a001a160c3a1000d06de0db8006857f33f4003420d841a001a159cc9f000d0abe6cb8006855321c400342a79b46001a151c79d000d06fe0df8006853f151c0034137826e001a14ec2491aa50a6e68180068533092445b42978982001a12cc259000d07ee0fd800684f309e400342938e8a001a148cc11000d0a3e1248ba485132e14003428390d6001a140caad000d09fe565800684fb10e4003427b9532001a13bcac3000d09ce578800684db29c40034265849229ca130c297000d09764b7800684b70a3c003406b80d6001a034c069000d094e129800684ab095400342578552001a11fc23f000d093e2f48006849709242fb407180e2001a11ec23d000d091e14f800684870924123421784c2001a03ac075000d01ce039800680df01bc00342118be2001a0fec25d000d07e6132800683eb23e400341f18bce001a0f7c5ef000d07660f8800683a707e4003416f8546001a07fc1ef000d02460fe89cb0955003e00787f8810f178404080a2801f021c3ec800f10ca085c01080fe801f003c4708091106605bc33a866103a6001c13d868a83a70244670883281f73384003409181f6024433d88c1001e14fc285412186c60402007c0870fb2003c460802110ca048433d88328243021c3ec800f11820084432812101f605bc32386410706161a007c4a1001e219410b80ff81fe20ca007c0fb010e1f6444387b30122119c1c18683001e20cc127884d1556044a090c1211066085c432845b071603ec12780870fb20484419821710ca0cbc0d280fb110e1ecc0898425109904860be812110ca116c0d485450a3205bc323863f0c820a020b7c0fb04b503fe07d80fe824303ec04387d9004203fe23388c081f703ec19f883301fe19ec46040ff8f66221c04387d9063a03ec19f883306722134090839f0486365c07f4121800e044e1b182b714662fa417081d30e16176c34840ff84b2130c00b40fb810e1f6444387b310ca085c010883311820cd4331884d01f60c9404c40fb810e1f64010850b1181021e0438343068a09c2076c0e101f6044a043c16f10ca001442681a101da021c41981d9000e256c4208c0906ce01e433d812100b62304205853f01fd07660b78865000a21340438833056e0c8c076810d110e1ecc1b180d10d8a230427284d912460b7c44d88cb11b207640e986ef042235a2043c16f10ca06840768d671a8a021c25c8c0909c60e0c29f416f910e1ecc10b88331b46001c0b7826d042e20cc6d1800706c2092c0fa8d4511b21c144c188e08497085c173883282df085c41980ed09c223040b78a03109a23843828ae482df0c9c07684e1118213744658489042e20cc6d18007021a221c3d983611406238428a8be90382300407484bb01c235c42078a6115c903a637a816301d103b607688d902de343c419416f842e21940d0864b025604c402b821710ca0014426832301c20684444836710820ef4605816f051903b607681a302560384125821710ca0014426832304e5092e07681a30262016c02b812b1066368c1738c0b018e3512076c257118203b4419824b05cd03b612b88c101da213410b832310ca2fb4070827391120d9c420860f000d03b600280ed04e3219410b883284af095c095813101c2018444d83e104e621340028865042e09c2139c3e104e2085c19188651aa2076c4ad8b27111109c64198da3000e177c5ed4257894215ec44387b3034215bc4328217005220cc4708da3000e095c136c84d04bf0c9c0c8425b92662b9212bc2c1189d093e1cf800712b6095c1de424b95ae3512122c383077d08ee11d8006847309cc13a8884839b058c0e6423784b6001a119c031106d08c614e8a5a81cf1eec07387f08453122c24686ff0d79089e0d7834105ae001a006c00d105108962818b08844301fc3e1421b882a0efa107c66d0a661172104c3e707f6356a100c0070f7611143df40998132001a0f6c5ed000d07ae19887bf064e0026004881a83cf0d7c1b841e384b2141428688f70fcd073e00a800b00260f520e4c0210fa9071e3e880211171071621084330a21070e1a281af08c20f120dac4030c6218cc5638a3a835735fc481881c833b2fa40f5419186c22fa428a81c10dcd062e25883db17b5036e5168aa1004a036a0c2cca3014e1ada0c0c43d000d) (ReplayFast.packedGroup 6 0x15c05640af814a0b0c164881d053220dc6888a78815b04c409384c5021502ae20780a786923162052c07100ee05441a68c0d013f0a840ec823680ef15bc04f81a303420b24037800f003a01dc43088490f5621fc12f4077858601dc0d5409f80e2021e0ec82b280f709bc1a840798b6e003a022c05b00f1010e02182bd106a0c8c44587b70462289c00c80f11186011408d8866808b011402182bd106a0c8c00c823111161edc3478c29009619cc007825903a20d9c5d487690a0e0b5a022ca27057a20d41188d1100870af441a888b0f6e08c402288670086061c46140438032289c02187db057a20d40228867109e0cf419682310d1e308c339827b138a096c3b4819f00d6347c256820c80e70074007406f8b66003a02ec50b003101460d18018809314bc098812b00b60b6a022c84f000a1f6c021c087001d009e0d480198ff223cc3fa80a5004e0e7c09487ef00861fec0378173008a191c31f86450cc60b043ef80a7028e01cc079805d02ce1eec00c8051021e1f84497809f00f61fc200cc1290fde011433187df00ba059c3dd864100de029c14981470c7e191c47987f5014a009c00c80490e6101ce2ab872f0511017602187fb0cea1a342ea806f008a190432381290fde198c3ef80a706a608fc1498147004e0b040b9805d03f205043b8806900e6065c04d405d808a190403781290fde198c3ef80a70526051c31f8647014a009c0e881d905be01263b882e5018e045a022c02700de05cc02187fb00921f7c053805d0fc2040c19c80050c0e01140b481b3015602b42ea80d713bd02b610f81f880bb02b402e87ba815b010c3fd80490fbe19d401380c90d1d0176052805d00861fec02487df11e61fd415b87310cea009c1cf868f00a21a2a02ec1290fde010c3fd809f0fe2125c02487df014e009c03781730cea23cc26a81190d1e1cbc06b823b0b6e01740fe40a780861fec01381290fde0df413781450fc2146404f87f1014e155c26a81b10b45029e013826f013a02941be87e100861fec0a281cd0ef219d41b3869f04721aec47987f50fca19f4083406f91e61fd405281290fde308c3ef86630093009c09480ad0fdd010e47987f50092010c2fc806f0fe228c42db8d168093012403780270d721a0c1c1817f0d62193c084835480df009c15686690d7202bc1ab80e702aa1a9c29b84690fda05ac12281ef00de029a0b5c249004d055601386830db1039e334817f004d02be1c18026815b0cfc26d407b899a134c26b88248093009c1c18027055a01ec3f081c30092146429987f101ce12fc2db8d170039012601386b911e61fd409487ef02aa1ac439785f9008628c402487f11a2e105c056407b804e02bc3358389067201ec6608c4e815f0ab40134049815e012400f415d88c22aa20a2c02706ce0e0c53687fa8153155c15c816a814b04a43f7802702ba1f7c331831d09b5009e01388f30fea240c3f1409981fe0fe2013c1290fde009c045c6630131009e47987f5043215943f187e50ef21f7c196835f184a009c0ab8be919261c3c35e86bf0e461d9453f89cf05be075c05280d901161b9436a854901520e8a013c7e30fbe0d7c34887df028a23cc3fa87e3065a0d7c61282190aca1f942ee87f90d7a1afc53f868f0e2a1c8c3b287fb004e19cc052866d03ae0d9c045871d0b6e0bcc0da41458fc60d7c5f4414185a20d4c1aa823b028a050404d8281054201bc0fc4167819222ca094c129043104ce19b8980825304cc09487e306be059a0f0c34305a904ce0b381290fc600843dd87df068604a43f1836102661f7c5bd82d50fe9059e348813382521f8c01087bb02660d7c1b08166826704a43f187e50ef204cc3ef8187865a03c2099c13303f61fd43fc885913cd0406196810082cf0a9c3ef41298cf61f7c19f81290cf61f7c1618a2b0fea28744cc41298cf61f7c09487f50cc2257c17382eb03fe0b1c3b841298bbe04a2099c5df132104a633d80fb0fbd045e19c8314814f08ac0fc4051865e17742eb86890ef21f941b181df01120aec06682e30afe160431e84910926030c08386bf022a045c36f873b030a061c2a0805116ca107420485fd01b21a7a044c1df065e059c33e851d026609d40c280a701121b241bb876b025208142ff41678d662b8c0ef86bf030a128c5ab8ada821f0ce41528315077a2784070817d05ba045206bc0d706c607c40f787ed02ce1cbc11d810e82cf0d8c06487bb01ae05f419781ed0fea07841728731073e22ac2ea87e502ce09cc0b6826284e725f41b181f103de1fb434385d50db22594118416786c603243dd80d702fa0cbc0f687f503c20b94398839f115617543f2816704c706cc04e832f003a28144f085650e0204540eb80d90b7104960b9812483c30d8c0b98339024b18941df40d786c605cc31283c28193035c1cf8363019209cc455832305ca0d9c1c183010462038404f8a6d0cf61fc428c87ef092e04920cccd3b177612c402e845303f1051e3238ae8824b13642db841a81af098c064c36302e60e7c0d784f5033208ec1bf835103c2051c16880c701922b7c1a9823101e6192464688ab02f21fc448e84d3024a137c30e801f01ae168419d41e186c613d411d837f021f13f41a8402f842e00bc0fe4087941e021c08787fb0312219c15e8835065e046e61181e0821f043c08d8866821f)) (q (ReplayFast.packedGroup 6 0xf452b8784807f0234150806903b207e201ac05f004200fc1b0835f00321efc12c80830f4201c40428c0d00a600d42be85d5016d014e2288053105d020e3df87810032030417480831056010c378867503be147c0c24085807e0d7c02f8209105e006401087bf06c201c46068053826e003a01ac03f0032017c010835f0f7e0d8412c878101d62d4c35e86f7006a020c3d08071181a014c0388da9000e1b9435d8549075a2e74235828b00861a0c068860280a700fc1b0801904b20d7c02f802116a61af437b80830f421efc1338053001d020e3df80190172030406d882a80a715bc0388c0d02a2026c130813f025a31aa01ac05f00421efc12c80070f020d9c1d28c9d059615242a28b0b08d6058c03a8c0d0106099c1b783690ade0a6c04d804310361084570844f00a631ac129803481071aec04e800f013608ec14b403f80be03ac5a9818f0d1e2fa4348859f139e19dc225803f0d7e1cb407680f101060214500837a81e32d4c07840ed80be03ac347867716a62fa4348859f08961af401f878101da206c09183690daa1b946d386ba81db017c010814281d70cb40f5403f80421a3c5f486910b3e18d433b8acf0796112c1d583a90d7e060c37c806f17a603ac01f877516a20a1401840eb804203c40ac406f94020bfc134812e80bf01bc45e890300bd034611d816480bf22f406887cf00e6159402f800f02de006412c878f00ae076403882a3179600d206fc0ff05cd017e02f804305d2006206bc1d90069034600788bd009a0034414805f008619b400c80d106ce103c1ce825700d605c427e82f103e9034612c8683058634dc55b83550f1e144409d81be80bf01bc45e805f009a03440378c43117903461cf8693001a19bc007800d0c4a20a4161800f001a19b402180d101d601fa068c00f1052043400c85050a1a0c2c0de407d8cda010a026c32b06be03441e6878d079610b4443807d073a06241d7826b184616dc434804d13ae305c16c8b2f01bd034603e832b06be06245a0830c819319d431e407d86560d7c0868c2300fa221c0648635056e1a3441c85d501a2290c0e8816f0032199c14f82910d0e06f2068c3cb06560b6460b40c980fa0cac1af8887021a284461182df03a200640b786670522141c0de407d80fa0d7c4e7407d86be0cac6128c230c2e0e7c16f87310d1e19cc31886330cea19e4021869103ae0b4c2ee85f304e200ec01f807d010602146cd820f097a10ba063c533008502de15082a2811f231c04780b71091023e25080770562023c463867500520ca400c802d105e0cfc24383670d42146433a81df094201dc158808f013a043401487ab10fe00b4417833f090e0d9c34f85b7003a225c277801f0bfa0f8c26586b701c22e8a053c6750aae18241b3869f0bf225942ea80a6816f128403b8029016e02fe016882e816f19c4164837d056202340478333017e0c54239848713f6120c14781cb0ede074c0928294815f001442440ad867e02a200bc2ad0aae005a055c5070031029e23f82b10c5d029609f801880ef218401488bc802f06bc5454007859e0b4403b80070a161e3c00b8043014a063c3f340a585a20b3c03b800705861e84285867b0f1d005e167807705a2001c0d182c30f42005c1b1835f03c6091c0ae4017859e0b4403b80070a161e3c16187a1059220141918733079203c2003c2c305a20b3c03b87a1059220141e9865b0c8e0ad432c80070f1e2ecc258875909b21dec0bc8043014a1f9c0d08383068a181c00b40a586461ccc1e483d306be319c5f4868f05be1a4433b81d10baa2b643b78c9300960e8c36a400785860b4416780770f420b2440283230e660f2405280a7008605e43bd800703ce1f9a003c2c305a20b3c03b87a107aa10cc16488050cb6193c0d08007068a03b41c082fc814f029416882cf00ee1ccc1e482c30f420b2440280a70fce0e0c00340a78646145a052c2c305a20b3c03b87a105922014191873307920ad40684077815602b40528077018e142c05780a705ea01dc06380ad0a0e029405586470cb62eec167850b015e143c00580a705a20b2432a864f0d5e1ad436c82650c2212041ec8351083e053402980b707722232057c2c3103a0a640578a7f0085031e05580770586031c05380e6818f195432780ad018e0b0c05580e70db20322063c077018e02ac16180d701cf334c40e40d7868a015c17a84e30261033e21b8510818f0b241618077014a02ac15a80c7014e033a063c83710a21e2440e885b06460342055c0ad014a01dc16186550c9e04341cf80c70a1606ac06b805f0155035e1cf82c301ce0292055c043015606e435740c7873e02b405280770caa193c6c0804301561abc35a861f0ac102be28386550c9e02ac35786b50ac21814287800a815b191c32d80d70a162eec03b80af01560b2416180ad073e02940d58519056a13dc287800b0b760cb407980c7065a0e7c14c8b511242150c424887f08da0672079c65b0caa191c32c8d3b07ee07dc26c858f021217942b0856281af0b2416180ad073e02940d5832d05320ad406b80f30216043c351887e821f183c3d5810082170cb41cf829914d622f2079c0a5058602b41cf80e7844606aa06bc7851072034442140af815a02946c08042815b01dc16882c9015a02ba064c22f1065029e053826e818f248c44b40ad868a) (ReplayFast.packedGroup 6 0x2362047c64102f200dc0b188bd00262184161813d011e169a05dc5a70276026a051c01310c2025c050c55711b1025e0098861012e09bc0b58ca711b1025e0098861077e0f040b8828c80d306040b8816b04fa086a02bc16b0135015607881130629004e1cf80130392198c02b82ef0456004c1cf81c90cc6015c175401380ae0d0c4c3839f00ae0d0c03b806900aa212404b801301ea0b9c01bc1f303ca1dba009c343062a00dc0958013135e054204bc34305da35b40f2876f01ea116401b821d002604ca02ac327073e01dc1a1810d00ae015443f87ab06c2097c28a81c117d2300417382eb01d207cc0f286450ede04f40a380cb06ce038407b88eb118d01a61a188e700af002c3ea8343058a0b1c64c876e80ab015433180ff14be0bbc00587d480ab0e7c52f81c8809303b409f8048804b03b40a08024805f029409e8d290ede08fc017404982760d52021c35f110a0be41d4403d83be057a009c11f02d225aa005c2c3073e09c4026803900260a741cf8021010a01c40ec816f03f211540f880ab001500e616882cf0f41004e1cf8021010a017402680130592206c1b4836d04a20e7c0d58781103e07ac01080850cb206245f48bfd007220bc055803c8073309464986bf0d861d6c4d480a117e614b2009c04d03d60e7c0108013010900ae0348455089a00ac0fc402584760d4a008c2c904260044637401b855605ac1de40178332314a00ac2c502a5004e48c805c801b1f2c2db807d08aa00342f2861b030617ac00a801307ae009468480170035009600981cf018e03cc26484d309ba05140ba8049024a041200bc00d0bca11540c18cb3002e186c0f6807d091231fc3e683610a3200e4584401788aa00342f2818300ba21d2006c61b08aa003404b805d117a225c43f87ab00fa005c2ea8041118e28b42448aa1004a0f7400e8a1b0806146425e8d69028a015c1b3884905f60bfc10286cb01461a2a006c05d001a21a43ca8891020207c4021882301a600b2021c05d08aa04040f885bb001a01f407c861b0082224c4488aa1145a17542e683e7004a01f4020889309121e5443481d103aa010c28c84bb01761c1c36784650e06056c09a404380fa01540214101801a11540c18cb281f3042c0808cb2801b017403e85d5024e0f8400680f90206161207cc0170c72248c07c41278baa2dfc2c5800d0207076c07cc18305e101661f08b7e8083031c0798042807304a40a240178c3600e407c804108aa016400b812681f303e43e5807c81f3115402c812d020603e4113410380b200e418e84550baa16cc12580ff12ca040c27b84fb149a010a096c059007211540ca812c80b300e418e8059015204b202cc051063a179401c81f10c4a05ec00b85c90baa065c2a5805911d2010a0cbc131045a0b9a0bdc039002e05ea097c137025e026a0bdc1ab027303ac534412d80be10343e1405980be088418e805909c20b5403b40598082138402c412780b203ac112410396320c9c5844039824e00e408184550baa04e402484fb0c3604b209cc5d50b92171c096405780fa015a096c12d12ca015a096c96500f9049e22a8039020613dc02481f1003a0c742db84f70a3217540938965018d049e22a80490baa1a441b0885510ba0b243908d83022503e62d9824a809306f4584403981f200e42ea8965025a012207cc00508aa17542a584e309c2139c042801d006625942ea80f10b66186c0218a1d012f042c0808d2880af03c40214039803a16dc019803900ae138c2708005010a00742ea85b30c36051450e807680b303ac073405780720144312862700b100e618e8057003a00c42db8033080614642a58463007230c202bc005063a025c0cd80f9062225c402b817b0a96012202bc31d0272049c02b821d0fce0b9c07541958b66092c07d40af865e0c8c05787d482ef08f404680a506b10576267817702b9064e11e87e6831f04f41544111822604420a8c63f0c8e0de4096809a8237046c0aa401982a200620c3c1a70031061628680188307141400c417f832600620b8c195003101ae035801880e301c400c416b834a00620b4c19f0031059e0d0801880eb01d400c41658a1e00620a5c14b003105360a68018827704ec00c4139827200620a4c149003104f609e801882c71a4c29f415d8d2614f2021c6ab00850566357804282ab1ab402141458d62010a0a1c461008505061ca8042827f0e5c0214137871a010a097c38b008504b61cc804282570e6c02141298706010a092c3890085046e3068042822f181402141138726010a087c6b90085025604a804282171a0402141018cfe010a079c669008503c6335804281db1a0c02140db83be0612025c3270095034e1b0810081a30c840894049867a0122060c3cf045102de33a869e810303ac040408d859e0b32041c0690419017e1988082805300a402f408580be216a041c329106d020640e83230465014e11f8350807b008402f810d007a0b82026c223009a014c195835f0f5621fc0418189075e2c0c30b81e901a60202029c01900a6021402680190042017c195835f031224641d783670516096469b85070ede0764038823703f2172c22a8d28810b013402180190042017c195835f010606241d7828b04b2277c15785d505461dba041c01900a70084285805e807b084412781bc800f001c00c403b8076))) (q (q (ReplayFast.packedGroup 6 0x177c16a40218026001c2ef881d0532076c4fe401981da04f432e835506b205042e88242800f00fc003801300420214005810d001e05bc012806b003a159413c823f02ca02ac0de4007807e00bc0098033000e0c7406f80ea800f003c003843b001e001c00c85d5054e01041af816f139e0b7c0e88037006a07e41688038806f00642ea82a7008217742eb80370b6e21a201bc35f139e28045f486bf00921b541d180511b4d006621d85ab0095001e007816f000e00dc10087750f8a175c2ee85d506be273c0ab834b18ce02c40e881dd0b0202e400c8034806f0a9c00385d50942003c01b804182de03b40b280ab1616045c11f805a807301ac012403798ce17742eb85d5001e0d7c53b868f139e18c416f83e503a216040eb8019006e055c1e6883900c6021a01bc16f0de6037405c8035806e07e40358071004a0b24402401986be2fa40918a0100860da436186a5079a34f2003c4a1000e16ac3df80ff0605001e1538bdb0d220f6c1af8007004a00e4035808300a60062019c0350066175407f800f02de0152019c085006a003c02087c5041201642be8451008a00cc04e817d0e121522028c3a700dd012e153882300c200dc0b280ab00a22c2c32384af031e0aa4211814d01ad01060f08034807f004c03b808b0096256c0078a89082600dc076806d0baa01f4089807b059201041aa8025161204f401f842080fb00dc076810d103a19444288837068e0adc398801d00ca07643f382d1027a0094059835480cb07e40fe806b00e20194413406d8bf607440b280ab16120a0c0f881fc80cf005461c82ee80971f0c025808512b6003c076816501562c2414181f1022e016e10b85d300d619640124051806e13940c5865b0a5600941f9808280970a9c047404182262ad201cc169004900ce0228257005500be0078039005e0ab40a18032807304a40174033804e0f0a017c05d005d00c633181b6805f01040178013010a00c40258050805f00c4042802f0082004c01c804b006500e60078039068616dc02583610042224c41e879510d21534104851517d230942e082e701d21cf40e88bc70e82101a025c3e10e9100e600785df0356076c54785b70f2a21a4069403180820214009803100720afc02d403980720212024c35f009500c60098041006200be03e80c709ba003c01781ad0b4500c603e8085004200c43ba81c7001e00740b0804880b700843ba87c50f7e03ac28b4051801e01262db80bc807300843e287750f820c9c10480390f7e03fc007816f008a061c035806d03f202f42ea805880730d7c2848d61184a2fa40494031810a00c401c4033801e16dc019801c8063355c00785b70062003c00e8161006500e6153800f00b603ac02880a1004a193c01c801b00e2026c09d8018804b0124012809a80b705bc028806b00b6019a050c00f06be00ec6b08c2517d21a442ee85b7003a02940b0883d10d20282052c84510ee0286251850880830174020409f8412177c6628b7f0bf6114434583e903aa19e438340418026027c042897b07c2177c5bf402f818e03cc0768041005e056204fc05d00ed01f603e800e811f00b440e4077802621944ad80e71512021407f80590baa01560fc806b008b0b0c022403781da00da029c0ed006e04f43d040458142012404d402f850e04fc04d401b81da050408d40138036014c00d801301d6218200dc02f002620bc54b804501e20154092833901da0b24637801b0175015603b88bd008a004c4178861009a1f54018833d11b200740478447112e03c4164811300aa0c4c07082030499023e009882f10c2011402687d5067a03c40b4817f18de026a043c2c9022101160228013105e2a5c01740459092004c41783231092004c417802f10fe1eac02280d10fa90116424802f008a2184043884910fe1eac0c8408780ba021a022c013105e059c46c810f068a0ab41e28367008a04ba043c8bd00ef004c417802f10fe1eac090402f802620bc0178cd1005e004c03b803501560594694807b005e004c03b803501da00dc0558165013e2124009882f06be21fc3d58367009501ee089825c80a7004c057882e805f014c052807702c6023c4308165015605cc6948685047e07c40468217005e01ac03d405390c2014c0b58171013609f4137823b06a204f40a4808704da1dba029c0a5011e218411a805304de0ec405581651a5201ac11f87cb042d029643080f510c204a4029816b02e2026c11d814b06a1014e0478861078602ac0b2827d1a5204ec029402b80d60064052813d0a2209dc01580be8197059c1de827d02760d4412a8018817f08f40e2408f811e22f2054c247029d01de02e80a9073e01dc05f80ed0526060c0c2809f9a520a0411f876f06a201c409d809e817f0d9c1cf8077002620bc1af887f0f56044c02588488153023c02e88bc811f004c05f4037859e05da009c8d90026218404787d5068202a4067801310c2023c3ea8341000a21240bc88c705ce00dc16380f7093a04f406540cf811e1f540098861021e0d040b383c1078e04dc184408f8026218419f808e801b003431740a38cea147401e40a18586009204bc0ed028a05540798108811f004c43080970142023c424801310c203ec009886119ee2cfc31f86410c5a31dc4fb828f014a033a047c2e70146025c66384670026218404780f5821e) (ReplayFast.packedGroup 5 0x114400c85dd01c6337c2498513040e1b0a000c013065e001c00682b70e62039401180010033004c003800d0cea00544b284510bba0222000c00d000e0004071801906e62222011c013065e001c00682b70e6219d400a896508a2177404480a3019a038c35f811505ee2222010c021000e0054001800d00461f3c19c80690052058a011c0050043005401180210fb200a60148247088207c4342823f005a07f410b81d900d61f1c16880b4804300840118007002a003407d83b302f200cc0b3800d000e0d14415802f09b2125c00f8131163e18fc01b4033800e19d4009856506460adc31e801500260034003817902ce000c4b284510bba09fc1b383010cfa030c08e40238006008c3e740218042005400187cf0fb203bc0144021801a005401080068047008c0064021804200740b1402982ca02ac6964027800e19d4006801500261a3c4b2845106ca177439487250d82147406d40038942000c006c007001a0174042802711820464053826e801b001c01c805d0052023c0038027002a003c0b9855707860d9c05b85f9001a11fc0194039800e00e400a805d005219d44ad80ff0d1617540fe81f900ea060c1414039815a003a019c26f051100b6342808c80570adc00386750026159431e832f12ca11442ee80a3007a1acc5cf80fd14621a6c1804023801e000c0428345002a05cc0b3802b0195000e00a802d000e19d400980290cf6000c1f0885916a600e2001c007005a000c33d8675001e004c00a80230b6e208c3ca8869107a13bc07f801d168a007c31f86450d16175c2ee803d0a32147c2648892804719ec007801502e6001c1798079104603fc19f89650baa019400e4003805a001c33a800f002600540868345000a19ec2db803307c2354434580910afe175c2ee8781103e206c0ef8aa1143212945b18047004618ec06081070d7e000c36f873b01b606ec02783071b661022019c67b002a0a9c411402d800e19d4007801300520054428802d00660f8442c803996c6041c3958364806f13e40ae84c8806b07e403880668067001c0148a88805700ac137402f868a059c223401b9b0a2a22008c011003500964b280068033337c071820b0a26031200ac007096a004a003c0070032091c0078129021e005406a864f02d60092010c2470a71006e0b880568033001c017800f055a043c09480ed002a0f0c327897d02d60d4c04b80bb0482099200ac10f01da04a400d83c302b205b402b4007800e004c4818007002600843e18033103a00d433185df0586005417781d11882278424c8095003100d604287c310a21e2404f40338bbe0a640ed82148043004c00380210686)) (q (ReplayFast.packedGroup 4 0x4418e865100360202008c0130002002400282d304e200742b28015001a05bc2ee85d7000e19d41798a8907ca004411083f50465004600a80050f12175400680070026022405c82bb019a0b8c0e881f903fa01c40c940098022001400082f30006021400a8009000a004c00780730aca00442eb80070cea00340008003010a01fc0c48d9b189215142a48b171b6a311a004c099001100060128005002617540398565000e19d40068003010a00540078001044200641698139007629fc1af8aef12b605e415b885d0c7a125c26c8a8908260f9400f81df004203640c685191a0218fc00b4021800e00340bc8003110a222433e820501861baa00cc007000a000411080130bba175c0398675001a005400882a701d6206c3c0836d14da31246d48b108003004c00280730aca001c33a800d0006021400a810d00be00046cd80111892002c018881b06da03946668da90dd1004600285d50006021400a881d12b6198c07f80348003017c026803b000220da002c015003200140084019800e19d400c8839000621cc1e883cf002a18f415b808b103d006600c801500420434008c33906fa00440544019802a006401180fb0f01008e1cf8027003300841cf832f007622ac000c001056e001c33a8013001a159431e800300560cbc39880e512ca) (ReplayFast.packedGroup 2 0x1e16cc001800d000e00140428001079e0f44004800b103e032415a82b710720cf43058d5c8017002400a82a68013001c002800110a2000c042801500fe01340058031103d000600389650012000466880068003001400482d304e2001c0068001003a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h44 h56 h58 h59 h60 h62 h64 h74 h84 h93 h94 h110 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4002,(R u1 Z15 1),(R u1 Z15 1)⟩,Z915,Z1765,(R Z2830 u56 56)⟩,⟨⟨(R u7 Z305 7),Z4092,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),Z2058,(R u121 Z3143 121)⟩,⟨Z535,(R (R Z1364 u59 59) u155 155),(R u101 Z2317 101),Z3443⟩,⟨Z765,(R u93 Z1582 93),Z2560,Z3903⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4021,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1002 84),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u116 Z2892 116)⟩,⟨⟨(R u7 Z340 7),Z4116,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1220 84),Z2117,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z581,Z1397,Z2389,Z3548⟩,⟨Z796,Z1607,(R u116 Z2630 116),Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4040,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u93 Z1060 93),(R u101 Z1901 101),(R u121 Z2931 121)⟩,⟨⟨(R u1 Z401 1),(R Z4136 u56 56),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u121 Z1265 121),Z2197,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u93 Z637 93),Z1432,Z2444,Z3651⟩,⟨(R Z833 u145 145),(R Z1655 u94 94),(R u37 Z2710 37),Z3943⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4073,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1126 u94 94),(R u37 (R u7 Z1974 7) 37),(R u121 Z2981 121)⟩,⟨⟨Z493,(R Z4164 u56 56),Z493,Z493⟩,(R (R Z1311 u58 58) u154 154),Z2260,Z3380⟩,⟨(R u7 Z723 7),(R u62 Z1515 62),Z2486,Z3757⟩,⟨(R Z887 u20 20),Z1726,(R u62 Z2773 62),(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z938 u20 20),Z1791,Z2837⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4096 u56 56),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1177,(R u57 Z2067 57),(R u62 Z3167 62)⟩,⟨Z544,Z1374,(R u110 Z2366 110),Z3488⟩,⟨Z777,Z1586,(R (R Z2566 u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4025,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u116 (R u84 Z1009 84) 116),Z1853,(R u116 Z2902 116)⟩,⟨⟨(R u7 Z344 7),Z4120,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1224,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3257⟩,⟨(R Z594 u74 74),(R u60 Z1404 60),Z2404,Z3602⟩,⟨Z800,(R (R Z1628 u64 64) u160 160),(R u116 (R u84 Z2677 84) 116),Z3926⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z1076,(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z431 65),Z4142,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 (R u93 Z1274 93) 121),Z2217,Z3319⟩,⟨Z680,(R u93 Z1485 93),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3666⟩,⟨(R u65 Z847 65),Z1659,(R u101 Z2734 101),Z3948⟩⟩,⟨⟨⟨Z285,Z4079,Z285,Z285⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z3037 121)⟩,⟨Z509,(R Z1336 u94 94),(R Z2270 u124 124),Z3386⟩,⟨(R u71 Z736 71),Z1558,(R u57 Z2497 57),Z3823⟩,⟨Z895,Z1732,Z2786,(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z947 84),Z1817,Z2847⟩,⟨⟨(R u71 Z322 71),Z4105,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1205 u20 20) u56 56),(R u57 Z2080 57),(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z551,Z1388,(R (R u110 Z2376 110) u126 126),Z3503⟩,⟨(R Z782 u14 14),(R u93 Z1591 93),Z2594,Z3913⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4029,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u116 (R u84 Z1016 84) 116),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z366 71),(R Z4124 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1228,(R Z2167 u74 74),Z3261⟩,⟨(R Z598 u74 74),(R u60 Z1413 60),Z2412,Z3610⟩,⟨Z804,Z1637,(R u116 Z2685 116),Z3930⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4065,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1100 u150 150),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z450,Z4148,Z450,Z450⟩,(R u121 (R u93 Z1280 93) 121),Z2221,Z3324⟩,⟨(R (R Z699 u74 74) u94 94),(R (R u93 Z1494 93) u94 94),(R u110 Z2465 110),Z3690⟩,⟨Z864,(R u37 (R u1 Z1678 1) 37),(R u101 Z2745 101),Z3952⟩⟩,⟨⟨⟨Z290,Z4084,Z290,Z290⟩,(R u7 Z1146 7),Z2029,(R u121 Z3041 121)⟩,⟨Z519,(R (R Z1340 u74 74) u94 94),Z2276,Z3413⟩,⟨(R u71 Z745 71),Z1563,(R u121 Z2519 121),Z3866⟩,⟨(R u84 Z902 84),Z1752,Z2798,(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4016,Z35,Z35⟩,Z969,Z1825,Z2858⟩,⟨⟨(R u71 Z331 71),Z4109,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1213 84),(R u121 Z2100 121),Z3227⟩,⟨(R (R Z571 u44 44) u140 140),Z1392,Z2382,Z3525⟩,⟨Z790,Z1597,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4036,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1050,(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨Z387,Z4132,Z387,Z387⟩,(R u57 Z1244 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3299⟩,⟨Z626,(R u84 Z1425 84),Z2427,Z3635⟩,⟨Z811,Z1650,(R (R u116 Z2694 116) u124 124),Z3938⟩⟩,⟨⟨⟨Z182,Z4069,Z182,Z182⟩,Z1121,Z1958,(R u121 Z2943 121)⟩,⟨⟨Z460,(R Z4154 u56 56),Z460,Z460⟩,Z1296,Z2253,Z3352⟩,⟨(R u7 Z714 7),(R (R u93 Z1498 93) u94 94),(R u110 Z2475 110),Z3706⟩,⟨Z881,(R u101 (R u65 Z1704 65) 101),Z2760,(R Z3956 u56 56)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1163 71),Z2054,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z525,Z1353,(R u110 (R u101 Z2307 101) 110),Z3424⟩,⟨(R u71 Z751 71),(R Z1577 u29 29),Z2537,(R Z3897 u14 14)⟩,⟨Z907,Z1759,Z2806,(R (R Z3976 u14 14) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,Z1773,Z2833⟩,⟨⟨(R u7 Z311 7),Z4093,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1172 71),Z2059,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z538,(R (R Z1365 u59 59) u155 155),(R u110 Z2356 110),Z3446⟩,⟨Z768,(R u93 Z1583 93),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4022,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u116 (R u84 Z1003 84) 116),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2894⟩,⟨⟨(R u7 Z341 7),Z4117,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1221 84),Z2126,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z582,(R u60 Z1398 60),Z2392,Z3551⟩,⟨Z797,Z1608,Z2646,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4041,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u93 Z1064 93),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z402 1),Z4139,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 (R u93 Z1268 93) 121),Z2201,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u93 Z641 93),(R u84 Z1434 84),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3661⟩,⟨(R u65 Z840 65),(R Z1656 u94 94),(R u37 Z2712 37),Z3945⟩⟩,⟨⟨⟨Z189,Z4074,Z189,Z189⟩,(R Z1127 u94 94),(R u101 (R u71 Z1988 71) 101),(R u121 Z2982 121)⟩,⟨Z496,(R (R Z1312 u58 58) u154 154),Z2262,Z3382⟩,⟨(R u7 Z725 7),(R u62 Z1518 62),Z2488,Z3816⟩,⟨(R u84 Z891 84),Z1727,(R Z2776 u56 56),(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z940 u20 20),Z1799,Z2839⟩,⟨⟨(R u71 Z319 71),Z4101,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1182,(R u57 Z2070 57),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z545,Z1384,(R u110 Z2368 110),Z3495⟩,⟨Z778,Z1588,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3910⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4026,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u116 (R u84 Z1011 84) 116),Z1866,(R u116 Z2903 116)⟩,⟨⟨(R u71 Z362 71),Z4121,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1225 84),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3258⟩,⟨(R Z595 u74 74),Z1406,Z2406,Z3604⟩,⟨Z801,(R (R Z1629 u64 64) u160 160),(R u116 Z2679 116),Z3927⟩⟩,⟨⟨⟨Z156,Z4045,Z156,Z156⟩,Z1080,(R u37 Z1911 37),(R u121 Z2936 121)⟩,⟨⟨(R Z436 u74 74),(R Z4143 u56 56),(R Z436 u74 74),(R Z436 u74 74)⟩,(R u121 Z1276 121),Z2218,Z3321⟩,⟨(R u110 Z682 110),(R u93 Z1487 93),(R u110 Z2462 110),Z3668⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3949⟩⟩,⟨⟨⟨Z287,Z4080,Z287,Z287⟩,(R u7 Z1137 7),Z2011,(R u121 Z3038 121)⟩,⟨Z512,(R (R Z1337 u74 74) u94 94),(R Z2272 u124 124),Z3388⟩,⟨(R u71 Z739 71),Z1559,(R u57 Z2499 57),Z3824⟩,⟨Z897,Z1734,Z2791,(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4011,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z948 84),Z1818,Z2853⟩,⟨⟨(R u71 Z327 71),Z4106,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1209 84),(R u57 Z2083 57),Z3211⟩,⟨Z557,Z1389,(R (R u110 Z2378 110) u126 126),Z3505⟩,⟨Z785,(R u93 Z1592 93),Z2606,Z3914⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4030 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1017 84),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z368 71),(R Z4125 u56 56),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1232,Z2170,Z3262⟩,⟨Z599,Z1421,Z2414,Z3613⟩,⟨Z806,Z1639,(R u116 (R u84 Z2686 84) 116),(R Z3931 u56 56)⟩⟩,⟨⟨⟨Z178,Z4066,Z178,Z178⟩,Z1103,(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z454,(R Z4149 u56 56),Z454,Z454⟩,Z1288,Z2222,Z3325⟩,⟨Z705,(R (R u93 Z1495 93) u94 94),Z2467,Z3696⟩,⟨Z869,(R u101 (R u65 Z1692 65) 101),Z2748,Z3953⟩⟩,⟨⟨⟨Z292,Z4085,Z292,Z292⟩,(R u7 Z1148 7),(R Z2034 u56 56),Z3105⟩,⟨Z520,Z1341,(R u37 Z2287 37),Z3415⟩,⟨(R u71 Z746 71),Z1571,(R u121 Z2525 121),Z3868⟩,⟨(R u84 Z904 84),Z1753,(R Z2800 u126 126),(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z997 84),Z1831,(R u116 Z2886 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4110 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1215 84),(R u121 Z2102 121),Z3231⟩,⟨(R (R Z572 u44 44) u140 140),Z1393,Z2383,Z3545⟩,⟨Z791,Z1598,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4037,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u93 Z1051 93),(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z389 1),Z4133,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3300⟩,⟨(R u93 Z628 93),Z1426,Z2430,Z3644⟩,⟨(R u1 Z814 1),Z1652,Z2700,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4070,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1123 u94 94),(R u37 (R u7 Z1962 7) 37),(R u121 Z2944 121)⟩,⟨⟨(R Z461 u14 14),Z4157,(R Z461 u14 14),(R Z461 u14 14)⟩,Z1302,Z2254,Z3353⟩,⟨(R u7 Z716 7),(R u93 Z1499 93),(R u110 Z2477 110),Z3752⟩,⟨Z882,Z1712,(R u62 Z2762 62),Z3959⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4089,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1165 71),Z2055,(R u57 Z3116 57)⟩,⟨Z526,Z1355,(R u110 (R u101 Z2310 101) 110),Z3425⟩,⟨Z754,(R Z1579 u29 29),Z2541,(R Z3898 u14 14)⟩,⟨Z908,Z1760,Z2817,(R Z3979 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,Z1787,Z2834⟩,⟨⟨(R u7 Z312 7),Z4094,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1174 71),Z2061,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z540,(R (R Z1366 u59 59) u155 155),(R u110 Z2359 110),Z3469⟩,⟨Z775,Z1584,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4023,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u116 (R u84 Z1006 84) 116),Z1846,(R u116 Z2896 116)⟩,⟨⟨(R u7 Z342 7),Z4118,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1222,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3247⟩,⟨Z591,Z1400,Z2394,Z3599⟩,⟨Z798,Z1609,(R u116 Z2674 116),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u93 Z1067 93),Z1905,(R u121 Z2933 121)⟩,⟨⟨(R Z410 u137 137),Z4140,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u121 Z1270 121),Z2203,Z3317⟩,⟨(R u93 Z644 93),(R u84 Z1437 84),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3663⟩,⟨(R u65 Z843 65),Z1657,(R u37 Z2714 37),Z3946⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4075 u56 56),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1128 u94 94),(R u101 (R u71 Z1997 71) 101),(R (R Z2998 u124 124) u126 126)⟩,⟨Z499,(R (R Z1314 u58 58) u154 154),Z2264,Z3384⟩,⟨(R Z728 u143 143),(R (R Z1521 u14 14) u29 29),(R u57 Z2490 57),Z3820⟩,⟨(R u84 Z892 84),Z1728,Z2780,(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z942 u20 20),Z1813,Z2841⟩,⟨⟨(R u71 Z320 71),Z4102,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1184,(R u57 Z2074 57),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z546,Z1386,(R u110 Z2370 110),Z3500⟩,⟨(R Z779 u14 14),Z1589,(R u116 Z2579 116),Z3911⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u116 (R u84 Z1012 84) 116),(R u37 Z1882 37),(R u116 Z2904 116)⟩,⟨⟨(R u71 Z363 71),Z4122,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1226 84),(R u110 Z2154 110),Z3259⟩,⟨(R Z596 u74 74),(R u60 Z1407 60),Z2408,Z3608⟩,⟨Z802,(R (R Z1631 u64 64) u160 160),(R u116 (R u84 Z2680 84) 116),Z3928⟩⟩,⟨⟨⟨Z159,(R Z4046 u56 56),Z159,Z159⟩,Z1089,(R u110 (R u101 Z1933 101) 110),(R u121 Z2937 121)⟩,⟨⟨Z443,Z4146,Z443,Z443⟩,(R u121 Z1277 121),Z2219,Z3322⟩,⟨(R u110 Z687 110),(R u93 Z1490 93),(R u110 Z2463 110),Z3670⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1672 1) 37),(R u101 Z2740 101),Z3950⟩⟩,⟨⟨⟨Z288,Z4082,Z288,Z288⟩,(R u7 Z1139 7),Z2022,(R u121 Z3039 121)⟩,⟨Z514,(R Z1338 u74 74),(R Z2274 u124 124),Z3390⟩,⟨(R u71 Z740 71),Z1560,(R u57 Z2503 57),Z3825⟩,⟨Z899,Z1735,Z2792,(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4012,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z952 84),Z1819,Z2855⟩,⟨⟨(R u71 Z328 71),Z4107,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1210,Z2086,Z3225⟩,⟨(R (R Z569 u44 44) u140 140),Z1390,(R (R u110 Z2380 110) u126 126),Z3506⟩,⟨Z787,(R u93 Z1594 93),Z2613,Z3915⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4033,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1023,(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z369 71),Z4130,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1235,Z2185,Z3263⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R u84 Z1422 84),Z2418,Z3632⟩,⟨Z808,Z1641,(R u116 (R u84 Z2689 84) 116),(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4067,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1105,(R u110 (R u101 Z1939 101) 110),(R u121 Z2941 121)⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,Z1289,Z2250,Z3327⟩,⟨(R u7 Z710 7),(R (R u93 Z1496 93) u94 94),(R u110 Z2472 110),Z3701⟩,⟨Z871,(R u101 (R u65 Z1698 65) 101),Z2753,Z3954⟩⟩,⟨⟨⟨Z293,Z4086,Z293,Z293⟩,(R u7 Z1149 7),Z2052,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z522,Z1347,(R (R Z2299 u46 46) u173 173),Z3417⟩,⟨(R u71 Z748 71),Z1572,(R u121 Z2529 121),Z3895⟩,⟨(R u84 Z905 84),Z1755,(R Z2803 u126 126),(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4019,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z999 84),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2887⟩,⟨⟨Z334,Z4113,Z334,Z334⟩,Z1217,(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z577,Z1394,Z2385,Z3546⟩,⟨Z794,Z1604,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u93 Z1054 93),(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z395 1),Z4134,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1250 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3310⟩,⟨(R u93 Z631 93),(R u84 Z1428 84),Z2432,Z3645⟩,⟨(R u1 Z821 1),(R Z1653 u94 94),(R u37 Z2703 37),Z3941⟩⟩,⟨⟨⟨Z185,Z4071,Z185,Z185⟩,(R Z1124 u94 94),(R u37 (R u7 Z1971 7) 37),(R u121 Z2945 121)⟩,⟨⟨(R Z462 u14 14),(R Z4158 u56 56),(R Z462 u14 14),(R Z462 u14 14)⟩,Z1305,Z2256,Z3357⟩,⟨(R u7 Z720 7),Z1511,Z2479,Z3754⟩,⟨Z884,Z1723,(R u62 Z2770 62),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4090,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1167 71),Z2056,(R u57 Z3117 57)⟩,⟨Z529,Z1358,(R u110 (R u101 Z2311 101) 110),Z3427⟩,⟨Z758,(R u93 Z1580 93),Z2547,Z3901⟩,⟨Z909,Z1761,Z2824,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,Z1788,Z2836⟩,⟨⟨(R u7 Z314 7),(R Z4095 u56 56),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1175 71),Z2064,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z541,(R (R Z1367 u59 59) u155 155),(R u110 Z2362 110),Z3472⟩,⟨Z776,Z1585,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3906⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1008 84),(R u116 Z1852 116),(R u116 Z2897 116)⟩,⟨⟨(R u7 Z343 7),Z4119,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1223,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3251⟩,⟨(R Z593 u74 74),(R u60 Z1401 60),Z2401,Z3601⟩,⟨Z799,Z1614,(R u116 Z2676 116),Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4043,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z424 65),Z4141,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1271 121),Z2206,Z3318⟩,⟨(R Z647 u69 69),(R Z1443 u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u65 Z845 65),(R Z1658 u94 94),(R u101 Z2729 101),Z3947⟩⟩,⟨⟨⟨Z284,Z4078,Z284,Z284⟩,Z1129,(R u101 (R u71 Z1999 71) 101),(R u121 Z3036 121)⟩,⟨Z503,(R (R Z1335 u74 74) u94 94),Z2267,Z3385⟩,⟨(R u71 Z733 71),Z1553,(R u57 Z2493 57),Z3821⟩,⟨(R u84 Z894 84),Z1729,Z2783,(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z945 84),Z1814,Z2843⟩,⟨⟨(R u71 Z321 71),Z4104,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1196,(R u57 Z2076 57),(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z547,Z1387,(R u110 Z2373 110),Z3501⟩,⟨(R Z780 u14 14),(R u93 Z1590 93),Z2592,Z3912⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u116 (R u84 Z1014 84) 116),(R u37 (R Z1888 u5 5) 37),Z2909⟩,⟨⟨(R u71 Z365 71),Z4123,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1227 84),(R u110 Z2160 110),Z3260⟩,⟨Z597,(R u60 Z1410 60),Z2411,Z3609⟩,⟨Z803,(R (R Z1632 u64 64) u160 160),(R u116 (R u84 Z2683 84) 116),Z3929⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4049,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1098 u150 150),(R u110 (R u101 Z1936 101) 110),(R u121 Z2938 121)⟩,⟨⟨Z444,Z4147,Z444,Z444⟩,(R u121 (R u93 Z1279 93) 121),Z2220,Z3323⟩,⟨(R u110 Z693 110),(R u93 Z1493 93),(R u110 Z2464 110),Z3689⟩,⟨Z859,(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3951⟩⟩,⟨⟨⟨Z289,Z4083,Z289,Z289⟩,(R u7 Z1143 7),Z2026,(R u121 Z3040 121)⟩,⟨Z515,(R (R Z1339 u74 74) u94 94),(R Z2275 u124 124),Z3412⟩,⟨(R u71 Z742 71),Z1562,(R u121 Z2516 121),Z3854⟩,⟨(R u84 Z901 84),Z1751,Z2795,(R Z3971 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4013 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z958,Z1822,Z2856⟩,⟨⟨(R u71 Z330 71),Z4108,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1212,(R u121 Z2093 121),Z3226⟩,⟨(R (R Z570 u44 44) u140 140),Z1391,(R (R u110 Z2381 110) u126 126),Z3519⟩,⟨Z788,(R u93 Z1595 93),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,(R (R Z1047 u5 5) u29 29),(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,(R u57 Z1239 57),Z2188,Z3298⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1423,Z2420,Z3633⟩,⟨Z809,Z1642,(R u116 (R u84 Z2692 84) 116),Z3937⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4068,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1108,(R u110 (R u101 Z1940 101) 110),(R u121 Z2942 121)⟩,⟨⟨Z456,Z4153,Z456,Z456⟩,Z1294,Z2251,Z3328⟩,⟨(R u7 Z713 7),(R (R u93 Z1497 93) u94 94),(R u110 Z2473 110),Z3703⟩,⟨Z873,(R u101 (R u65 Z1703 65) 101),(R u62 Z2758 62),Z3955⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4087,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1158 71),Z2053,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z523,Z1352,(R u110 (R u101 Z2304 101) 110),Z3420⟩,⟨(R u71 Z749 71),(R Z1574 u29 29),(R u121 Z2532 121),Z3896⟩,⟨(R u84 Z906 84),Z1758,(R Z2804 u126 126),(R Z3975 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u116 (R u84 Z1000 84) 116),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u116 Z2890 116)⟩,⟨⟨(R u7 Z339 7),Z4115,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1219 84),Z2112,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z579,Z1395,Z2388,Z3547⟩,⟨Z795,Z1606,(R u116 Z2627 116),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4039,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u93 Z1058 93),(R u101 Z1899 101),(R u121 Z2930 121)⟩,⟨⟨(R u1 Z396 1),Z4135,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u93 Z635 93),(R u84 Z1431 84),Z2435,Z3647⟩,⟨(R u1 Z827 1),(R Z1654 u94 94),(R u37 Z2706 37),Z3942⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4072,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1125,(R u37 (R u7 Z1973 7) 37),(R u121 Z2980 121)⟩,⟨⟨(R Z465 u14 14),Z4161,(R Z465 u14 14),(R Z465 u14 14)⟩,(R (R Z1310 u58 58) u154 154),Z2258,Z3359⟩,⟨(R u7 Z722 7),(R u62 Z1513 62),Z2480,Z3756⟩,⟨(R Z885 u20 20),Z1724,(R u62 Z2771 62),(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4091,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1169 71),Z2057,(R u121 Z3142 121)⟩,⟨Z531,(R (R Z1363 u59 59) u155 155),(R u101 Z2313 101),Z3430⟩,⟨Z764,(R u93 Z1581 93),Z2548,Z3902⟩,⟨Z910,Z1763,(R Z2829 u56 56),Z4000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
