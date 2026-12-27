import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17046757502) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58826892337187) (lf 5704933395) (lf 2089175)) (node (node (lf 14027202705) (lf 12482797626) (lf 14027202705) (lf 14027202705)) (lf 11437233557518980268054) (lf 6241869909) (lf 3162383)) (node (node (lf 10330320810210796666888) (lf 17046683727) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11806208975238511067168) (lf 9445746397716005126304) (lf 3424585)) (node (lf 14966841503) (lf 8560262142083443753096) (lf 7584194605) (lf 3482023))) (node (node (node (lf 1368199) (lf 136349643374616) (lf 1368199) (lf 1368199)) (lf 4228243499) (lf 120960776315076) (lf 25502253148)) (node (node (lf 46731190509587) (lf 13893107776) (lf 46731190509587) (lf 46731190509587)) (lf 1414162721943142426) (lf 123709890863261) (lf 3490073)) (node (node (lf 32437673631771) (lf 139653010145376) (lf 32437673631771) (lf 32437673631771)) (lf 1153027620231053472) (lf 1892455) (lf 3277139)) (node (lf 53330676293649) (lf 7315529805) (lf 69826438324327) (lf 3219847))) (node (node (node (lf 9887797112474236461060) (lf 136349911810076) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446959) (lf 123709622509769) (lf 141304358969537)) (node (node (lf 14295441557) (lf 14362894422) (lf 14295441557) (lf 14295441557)) (lf 69823350956091) (lf 123710025195679) (lf 3440941)) (node (lf 10478164982626875818004) (lf 5167947781) (lf 62129454243913) (lf 3277151)) (node (lf 106113677861009) (lf 663631) (lf 62129856946257) (lf 10201653272))) (node (node (node (lf 1187857) (lf 17046683692) (lf 1187857) (lf 1187857)) (lf 3959840803) (lf 9150593986187843240136) (lf 3260675)) (node (node (lf 100615985504407) (lf 126457259802696) (lf 100615985504407) (lf 100615985504407)) (lf 106115691405471) (lf 123710025212121) (lf 3440955)) (node (lf 4228128799) (lf 57729796874311) (lf 7449976939) (lf 3408231)) (node (lf 10846928735012479320070) (lf 62128917192721) (lf 141303419117745) (lf 1695751)))) (node (node (node (node (lf 872488965) (lf 102264782405656) (lf 872488965) (lf 872488965)) (lf 26941055131661) (lf 1744981) (lf 1761463)) (node (node (lf 1812111379) (lf 13893058618) (lf 1812111379) (lf 1812111379)) (lf 12819292327) (lf 53332555767837) (lf 3293455)) (node (node (lf 10330428900450345582600) (lf 126458065109076) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11806208975238511067168) (lf 876643) (lf 3195211)) (node (lf 35736342749209) (lf 876635) (lf 892973) (lf 3424627))) (node (node (node (lf 40133852209157) (lf 102265050841116) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 990910679573102740) (lf 25502253148)) (node (node (lf 46731190509573) (lf 126456722931776) (lf 46731190509573) (lf 46731190509573)) (lf 855787295844155546) (lf 53332690034775) (lf 3326235)) (node (node (lf 10404369013426501148690) (lf 136355548954736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 581699) (lf 61029808136231) (lf 3473749)) (node (lf 88521357631641) (lf 7315628109) (lf 132507192090855) (lf 3441021))) (node (node (node (lf 385055) (lf 12885426220) (lf 385055) (lf 385055)) (lf 62126769446929) (lf 119311441666201) (lf 141303956250849)) (node (node (lf 47830433718291) (lf 15436636262) (lf 47830433718291) (lf 47830433718291)) (lf 69823350956079) (lf 8265145767599913156766) (lf 3309873)) (node (lf 103914654638235) (lf 112163609419970) (lf 8121032777) (lf 3375457)) (node (lf 7084274890716363292816) (lf 1712335) (lf 62129722695729) (lf 1105964))) (node (node (node (lf 3288473609) (lf 13087719478) (lf 3288473609) (lf 3288473609)) (lf 1499191) (lf 6241869907) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 14227767375) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200686117047) (lf 123710025179297) (lf 3375425)) (node (lf 6375596059) (lf 12101532530700077023300) (lf 7181459499) (lf 3539303)) (node (lf 15503646887) (lf 123709085556937) (lf 9445818464107209818288) (lf 14228185172)))) (node (node (node (node (lf 9592613174099549683717) (lf 109961363914776) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 1351139264859291660) (lf 51132995510293) (lf 206716307046456)) (node (node (lf 5570256915) (lf 126456320278586) (lf 5570256915) (lf 5570256915)) (lf 66524279136281) (lf 6241820749) (lf 3326229)) (node (node (lf 88520954912905) (lf 123159664394326) (lf 88520954912905) (lf 88520954912905)) (lf 106115557105825) (lf 7315677253) (lf 3342667)) (node (lf 35736342732825) (lf 1925325) (lf 15906717900) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 109961632350236) (lf 110511187435657) (lf 110511187435657)) (lf 16040452267) (lf 1540282755446358038) (lf 210015244632126)) (node (node (lf 86321931657363) (lf 13422362691) (lf 86321931657363) (lf 86321931657363)) (lf 106115557187741) (lf 69825498701855) (lf 3178785)) (node (lf 102815008776339) (lf 1630403) (lf 131407143297191) (lf 3424599)) (node (lf 123705863954585) (lf 15906513101) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 1187975) (lf 647212) (lf 1187975) (lf 1187975)) (lf 132504104607919) (lf 123709622493337) (lf 1157564758855909600)) (node (node (lf 47832446984211) (lf 16644595832) (lf 47832446984211) (lf 47832446984211)) (lf 69823216705591) (lf 53332690051105) (lf 3473719)) (node (lf 121508719730837) (lf 98530627489893313900199942) (lf 16712016103) (lf 3514795)) (node (lf 2886000675) (lf 1712209) (lf 111225344864161882050265136) (lf 12483354682))) (node (node (node (lf 5436219409) (lf 116560447045686) (lf 5436219409) (lf 5436219409)) (lf 34638441930791) (lf 6107586587) (lf 3514795)) (node (node (lf 18143619768341) (lf 15033172047) (lf 18143619768341) (lf 18143619768341)) (lf 140200551866543) (lf 123709890961569) (lf 3522881)) (node (lf 86441664369572614550798358) (lf 110514274869385) (lf 16040943787) (lf 3244399)) (node (lf 1908903) (lf 123709085524113) (lf 811059) (lf 15033491552)))) (node (node (node (node (lf 319495) (lf 117657945423896) (lf 319495) (lf 319495)) (lf 3288719399) (lf 12544200348022960848916) (lf 17249018089)) (node (node (lf 84672462880915) (lf 12885450816) (lf 84672462880915) (lf 84672462880915)) (lf 1531963) (lf 123709890978005) (lf 3293463)) (node (node (lf 972861642219094152) (lf 139652339056726) (lf 972861642219094152) (lf 972861642219094152)) (lf 869299194305052832) (lf 1603340847951921220) (lf 3244369)) (node (lf 53330676293661) (lf 1925339) (lf 69826572574827) (lf 3473785))) (node (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 117108525670547) (lf 1695939) (lf 117108525670547) (lf 117108525670547)) (lf 1564735) (lf 105784551419033653416149022) (lf 3211559)) (node (lf 981886983952629915) (lf 5704851525) (lf 7584161895) (lf 3359067)) (node (lf 123705863938201) (lf 15906611405) (lf 8855513644349823500462) (lf 3473791))) (node (node (node (lf 1433735) (lf 15033172012) (lf 1433735) (lf 1433735)) (lf 132504104607889) (lf 136904298930377) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 13893173320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 69823216672799) (lf 12986944728738600452128) (lf 3277113)) (node (lf 8117414157133615890572) (lf 8486430125394151096454) (lf 16175145161) (lf 3457381)) (node (lf 1368103) (lf 53331750395921) (lf 132507191877809) (lf 1105987))) (node (node (node (lf 10805715081) (lf 131953610063926) (lf 10805715081) (lf 10805715081)) (lf 34638307680279) (lf 122060556427418) (lf 3178761)) (node (node (lf 31337759301641) (lf 16107044943) (lf 31337759301641) (lf 31337759301641)) (lf 1581121) (lf 141302345375905) (lf 3227975)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 893035) (lf 3375473)) (node (lf 127555161342088) (lf 8855378520966094717072) (lf 2040039) (lf 16107233392))))) (node (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 6107619411) (lf 2089143)) (node (node (lf 7674638256168252833928) (lf 13087752250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11437260579666835849238) (lf 6241869853) (lf 3211535)) (node (node (lf 10330428900450345598996) (lf 17047347326) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1441187619047669808) (lf 9445746397715736690848) (lf 3457353)) (node (lf 1318945) (lf 647245) (lf 7584194637) (lf 3539313))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 120960776315028) (lf 3113068)) (node (node (lf 15944596496389) (lf 116561118134336) (lf 15944596496389) (lf 15944596496389)) (lf 11584834533905444192282) (lf 1008927827197264028) (lf 3522841)) (node (node (lf 32437539397651) (lf 131956831289446) (lf 32437539397651) (lf 32437539397651)) (lf 1153027620096835744) (lf 61029942616135) (lf 3375445)) (node (lf 87045020344130017658339344) (lf 5436448781) (lf 69826438291503) (lf 3375485))) (node (node (node (lf 13691388045) (lf 139648446742556) (lf 13691388045) (lf 13691388045)) (lf 35737416605713) (lf 136904298930391) (lf 141304358904033)) (node (node (lf 14295474325) (lf 15033172035) (lf 14295474325) (lf 14295474325)) (lf 35738356211759) (lf 140202833862871) (lf 3457325)) (node (lf 10478164982626875817996) (lf 5704818693) (lf 66527500755017) (lf 3293535)) (node (lf 123705863905425) (lf 647239) (lf 62129856946225) (lf 10469212167))) (node (node (node (lf 3288473613) (lf 102266795671606) (lf 3288473613) (lf 3288473613)) (lf 3959840787) (lf 8265118743802991411352) (lf 3285391)) (node (node (lf 118208171548823) (lf 131954818023496) (lf 118208171548823) (lf 118208171548823)) (lf 140200686117051) (lf 123710025212113) (lf 3522875)) (node (lf 6375612447) (lf 44535120453641) (lf 7315742763) (lf 3424615)) (node (lf 10847144907794593103878) (lf 101553310987325458780586000) (lf 9445818464107210014928) (lf 1105999)))) (node (node (node (node (lf 1409392645) (lf 105563317338136) (lf 1409392645) (lf 1409392645)) (lf 59926672416811) (lf 51132995625029) (lf 1144050660230742198)) (node (node (lf 5570207763) (lf 116560715481146) (lf 5570207763) (lf 5570207763)) (lf 104465886920854) (lf 6510321741) (lf 3326223)) (node (node (lf 84122774184073) (lf 131955623329876) (lf 84122774184073) (lf 84122774184073)) (lf 1441187618644951072) (lf 811043) (lf 3244363)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 7315497005) (lf 3506547))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 1761367) (lf 2089087)) (node (node (lf 10182728842672787832836) (lf 131954281152576) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103366643761306) (lf 69825498701915) (lf 3473693)) (node (node (lf 102815008792731) (lf 139654083887216) (lf 102815008792731) (lf 102815008792731)) (lf 680003) (lf 13208364209916567371846) (lf 3490133)) (node (lf 106113677910173) (lf 100344827939109294114897932) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 647199) (lf 548908) (lf 647199) (lf 647199)) (lf 11216124826914795126800) (lf 136903762043033) (lf 141303956250817)) (node (node (lf 30238650343447) (lf 16107044931) (lf 30238650343447) (lf 30238650343447)) (lf 69823350956063) (lf 9371950412022486253726) (lf 3359031)) (node (lf 121506572230805) (lf 116561924366530) (lf 66528037642313) (lf 3408225)) (node (lf 8264866511433774596240) (lf 1695943) (lf 62129722499121) (lf 12214255623))) (node (node (node (lf 5435957257) (lf 109963377180726) (lf 5435957257) (lf 5435957257)) (lf 34638441930803) (lf 6241869851) (lf 3416479)) (node (node (lf 7896026205551489900678) (lf 14228774996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 140200686117039) (lf 123710025113761) (lf 3408193)) (node (lf 4228112407) (lf 12101532526851584983048) (lf 13355938164705535475754) (lf 3359083)) (node (lf 1035927981531652230) (lf 132506252353741) (lf 9445818464106941382832) (lf 14362001415)))) (node (node (node (node (lf 1105927) (lf 10201194520) (lf 1105927) (lf 1105927)) (lf 1351139265060642828) (lf 1531274456545771588) (lf 25233924152)) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 66524816023577) (lf 6241820701) (lf 3211543)) (node (node (lf 119307817394313) (lf 126458199326806) (lf 119307817394313) (lf 119307817394313)) (lf 141300197728433) (lf 7315726405) (lf 3457357)) (node (lf 53328528777241) (lf 1794255) (lf 16108069068) (lf 3408249))) (node (node (node (lf 13490069641) (lf 10469629980) (lf 13490069641) (lf 13490069641)) (lf 12819226791) (lf 1540278906820018198) (lf 210015244501054)) (node (node (lf 10268876947) (lf 13423370312) (lf 10268876947) (lf 10268876947)) (lf 12685107357) (lf 69825364451415) (lf 3277089)) (node (lf 120409073901723) (lf 1613893) (lf 15503777959) (lf 3473751)) (node (lf 123708011454623) (lf 14832738501) (lf 140203907735727) (lf 3383707))) (node (node (node (lf 1302673) (lf 1695788) (lf 1302673) (lf 1302673)) (lf 12953460881) (lf 136903762026697) (lf 1157564758855909568)) (node (node (lf 47832447049751) (lf 17046683715) (lf 47832447049751) (lf 47832447049751)) (lf 69823216705583) (lf 53332689952801) (lf 3506487)) (node (lf 6936696433977169445004) (lf 98531217785703672605851654) (lf 15638257865) (lf 3375461)) (node (lf 6644097059) (lf 53331750395977) (lf 13577312605488510795824) (lf 12885426183))) (node (node (node (lf 9731940489) (lf 117659958689846) (lf 9731940489) (lf 9731940489)) (lf 34638441930775) (lf 12765570287955625000986) (lf 3522821)) (node (node (lf 31337759301653) (lf 15034081376) (lf 31337759301653) (lf 31337759301653)) (lf 140200551866527) (lf 123709890896033) (lf 3547567)) (node (lf 10805829787) (lf 128106595131529) (lf 130857723322538) (lf 3285391)) (node (lf 11879637129) (lf 132505178546321) (lf 679987) (lf 15435874311)))) (node (node (node (node (lf 581639) (lf 123155503644696) (lf 581639) (lf 581639)) (lf 4228259887) (lf 1531274456545656852) (lf 17249018073)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 1414164371814629418) (lf 123709890977949) (lf 3375385)) (node (node (lf 972865490711134344) (lf 126458870415456) (lf 972865490711134344) (lf 972865490711134344)) (lf 1153027620231151792) (lf 195720049868868) (lf 3260753)) (node (lf 35736342700049) (lf 1053962173398220994) (lf 69826572574823) (lf 3506553))) (node (node (node (lf 24740957921293) (lf 123155772080156) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 123709622509781) (lf 1153061708313116862)) (node (node (lf 14295408787) (lf 14227767363) (lf 14295408787) (lf 14295408787)) (lf 35738356244535) (lf 105785658228184424664121374) (lf 3227943)) (node (lf 1286173) (lf 4899512325) (lf 8121032807) (lf 3277149)) (node (lf 106113677893777) (lf 14832738445) (lf 9372022478413690945710) (lf 3506559))) (node (node (node (lf 1433759) (lf 15435874348) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 123709622395033) (lf 3195139)) (node (node (lf 87421443301523) (lf 116561655005256) (lf 87421443301523) (lf 87421443301523)) (lf 96114251522628260181950494) (lf 1585320401457348640) (lf 3309881)) (node (lf 1302559) (lf 8486466157489704943750) (lf 16712016073) (lf 3506533)) (node (lf 30239724199971) (lf 62128917192777) (lf 141303419347177) (lf 1597575))) (node (node (node (lf 14026940553) (lf 136351656640566) (lf 14026940553) (lf 14026940553)) (lf 34638307581975) (lf 1810525) (lf 3227913)) (node (node (lf 18143619751945) (lf 16107823216) (lf 18143619751945) (lf 18143619751945)) (lf 35738356228145) (lf 9445746397716005191888) (lf 3293511)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 7315742765) (lf 3408241)) (node (lf 1400875) (lf 8855446076609906966672) (lf 2040023) (lf 16643981319))))) (node (node (node (node (node (lf 1597587) (lf 10200907800) (lf 1597587) (lf 1597587)) (lf 15704899755) (lf 5839151123) (lf 1892567)) (node (node (lf 1204243) (lf 109963645616186) (lf 1204243) (lf 1204243)) (lf 11437260579116744491030) (lf 53332555767885) (lf 3244303)) (node (node (lf 10330428896601853558792) (lf 117661971955796) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1441187619047669792) (lf 9445746396616225063072) (lf 3490121)) (node (lf 18144022470681) (lf 745551) (lf 7584194605) (lf 3359091))) (node (node (node (lf 1122313) (lf 10469343260) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 118761551593620) (lf 3113052)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 104466222637226) (lf 995415378645057692) (lf 3195163)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 1597507) (lf 61029808365639) (lf 3391829)) (node (lf 87046200935750735069642768) (lf 6241755205) (lf 110620845065368920025317422) (lf 3391869))) (node (node (node (lf 13691486349) (lf 12214255660) (lf 13691486349) (lf 13691486349)) (lf 62126769446957) (lf 123709622509721) (lf 141304358904001)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 35738356211743) (lf 123710025162911) (lf 3522861)) (node (lf 10478164980977407000588) (lf 97926090784102505085681668) (lf 8121098345) (lf 3318163)) (node (lf 123708011454617) (lf 778319) (lf 62129856913489) (lf 10470088732))) (node (node (node (lf 5435957261) (lf 105565330604086) (lf 5435957261) (lf 5435957261)) (lf 1548437) (lf 9150562459341049888920) (lf 3318163)) (node (node (lf 118209782161559) (lf 136352864600136) (lf 118209782161559) (lf 118209782161559)) (lf 106115691372719) (lf 123710025212065) (lf 3277119)) (node (lf 2080595991) (lf 57729796874309) (lf 7449960547) (lf 3457383)) (node (lf 12282355879) (lf 101553901283135817486237712) (lf 9445818464107210014896) (lf 1695879)))) (node (node (node (node (lf 4630618117) (lf 10201096216) (lf 4630618117) (lf 4630618117)) (lf 59926672416781) (lf 51132995624981) (lf 2039929)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 35737953558553) (lf 53332555702301) (lf 3195157)) (node (node (lf 119307280507029) (lf 136353669906516) (lf 119307280507029) (lf 119307280507029)) (lf 106115691421857) (lf 7181492323) (lf 3260747)) (node (lf 53330676293663) (lf 1695949) (lf 7315497005) (lf 3539315))) (node (node (node (lf 9740205138888510980100) (lf 10469531676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11745452199) (lf 47834326425623) (lf 69826438225983)) (node (node (lf 10182981044251920580612) (lf 136352327729216) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 104466155389082) (lf 69825498701911) (lf 3522845)) (node (node (lf 102814874558611) (lf 139654620758136) (lf 102814874558611) (lf 102814874558611)) (lf 811075) (lf 13208364209916567371814) (lf 3359063)) (node (lf 123705863954589) (lf 14027432133) (lf 132507192090799) (lf 3506557))) (node (node (node (lf 647215) (lf 1597484) (lf 647215) (lf 647215)) (lf 12953460911) (lf 123709622493385) (lf 141303956119745)) (node (node (lf 47830836387863) (lf 16107724912) (lf 47830836387863) (lf 47830836387863)) (lf 34638576148527) (lf 1843297) (lf 3408183)) (node (lf 121508719763613) (lf 1630279) (lf 132506789404873) (lf 3440993)) (node (lf 8265006124671624773776) (lf 1827023) (lf 13577312605488510992464) (lf 12214919222))) (node (node (node (lf 3288604689) (lf 12214460470) (lf 3288604689) (lf 3288604689)) (lf 31339772796967) (lf 6376087635) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 14362001487) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 140200686117023) (lf 123709890961617) (lf 3440961)) (node (lf 6375596055) (lf 12101532530700077023240) (lf 16040960235) (lf 3457387)) (node (lf 1450151) (lf 123709085556881) (lf 9445818463007429755056) (lf 14362402902)))) (node (node (node (node (lf 73735) (lf 13892780056) (lf 73735) (lf 73735)) (lf 1433647) (lf 1531274456545771540) (lf 206716307046456)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 1405158271937331224) (lf 6241755165) (lf 3227927)) (node (node (lf 720660063086346376) (lf 131955757547606) (lf 720660063086346376) (lf 720660063086346376)) (lf 141300197728417) (lf 1603340847951921220) (lf 3178833)) (node (lf 35736342732817) (lf 1925327) (lf 1957999) (lf 3424633))) (node (node (node (lf 13490135177) (lf 13892812828) (lf 13490135177) (lf 13490135177)) (lf 16040452263) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 117108257235091) (lf 1695811) (lf 117108257235091) (lf 117108257235091)) (lf 12953559197) (lf 52232909938719) (lf 3391779)) (node (lf 837756402579759250) (lf 46734412161093) (lf 1071984270166769830) (lf 3490135)) (node (lf 88521223381137) (lf 15906480325) (lf 140203773485231) (lf 3408255))) (node (node (node (lf 1433745) (lf 14227767340) (lf 1433745) (lf 1433745)) (lf 16174817457) (lf 119311307448473) (lf 1157564758855778496)) (node (node (lf 84022336846697872777953286) (lf 17047249022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 69823216705567) (lf 53332555735073) (lf 3522871)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 136905372803273) (lf 3391845)) (node (lf 3422904355) (lf 62127843418185) (lf 13577312605488242360368) (lf 12886007872))) (node (node (node (lf 10805715085) (lf 123157516910646) (lf 10805715085) (lf 10805715085)) (lf 31339772698647) (lf 14967087323) (lf 3547567)) (node (node (lf 18143619768329) (lf 15435874383) (lf 18143619768329) (lf 18143619768329)) (lf 9371810785588751483038) (lf 141302345474209) (lf 3227973)) (node (lf 10805829783) (lf 119311039013001) (lf 1941613) (lf 3309935)) (node (lf 1450121) (lf 132506252353681) (lf 203416228479026) (lf 15436144742)))) (node (node (node (node (lf 1122439) (lf 126454038577176) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 121510599237829) (lf 16712016089)) (node (node (lf 15944596496403) (lf 109964048269376) (lf 15944596496403) (lf 15944596496403)) (lf 1414164371814629402) (lf 123709890928845) (lf 3408153)) (node (node (lf 972865490711117960) (lf 131956428636256) (lf 972865490711117960) (lf 972865490711117960)) (lf 1153027620231151776) (lf 195720318304324) (lf 3342673)) (node (lf 53328528744465) (lf 5436448837) (lf 62129856897071) (lf 3539321))) (node (node (node (lf 24740957888517) (lf 126454307012636) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622125) (lf 136903762043093) (lf 141304358969585)) (node (node (lf 10537345173) (lf 14228676692) (lf 10537345173) (lf 10537345173)) (lf 35738356244527) (lf 123710025195735) (lf 3309863)) (node (lf 51129237069845) (lf 5704884293) (lf 7047274569) (lf 3342685)) (node (lf 123705863938193) (lf 15906480269) (lf 1974385) (lf 3539327))) (node (node (node (lf 1695903) (lf 16107044908) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 136904298930329) (lf 3227907)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (lf 106115691405495) (lf 1585320401457250336) (lf 3359035)) (node (lf 2214846491) (lf 1646665) (lf 1117024664621465800) (lf 3539301)) (node (lf 56628540137507) (lf 53331750363153) (lf 132507057856721) (lf 13422362631))) (node (node (node (lf 11879587985) (lf 139650191573046) (lf 11879587985) (lf 11879587985)) (lf 11437260579666835947558) (lf 53332555817045) (lf 3326217)) (node (node (lf 31338296188949) (lf 16643981391) (lf 31338296188949) (lf 31338296188949)) (lf 35738356228129) (lf 8302034753247350751392) (lf 3375433)) (node (lf 12819095703) (lf 8560262138234951729288) (lf 7315742765) (lf 3441009)) (node (lf 32438747504683) (lf 5839167571) (lf 2039991) (lf 16644104312))))) (node (node (node (node (node (lf 13020315782) (lf 100065759117336) (lf 13020315782) (lf 13020315782)) (lf 15704998059) (lf 102157552558725185994768402) (lf 1892535)) (node (node (lf 1543675923) (lf 12482895930) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 6510321749) (lf 3260687)) (node (node (lf 10330428900450345598984) (lf 123159530176596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1441187619047604256) (lf 843875) (lf 3162443)) (node (lf 35736342749213) (lf 876623) (lf 893005) (lf 3391859))) (node (node (node (lf 40133315338245) (lf 100066027552796) (lf 40133315338245) (lf 40133315338245)) (lf 7449600047) (lf 120960574849172) (lf 25502253148)) (node (node (lf 46730922074117) (lf 123158187999296) (lf 46730922074117) (lf 46730922074117)) (lf 104466222637210) (lf 1826911) (lf 3277083)) (node (node (lf 10404368998033204142098) (lf 139653412798566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 565315) (lf 61029808365607) (lf 3424597)) (node (lf 87046201075363972919787536) (lf 7315497029) (lf 110621361578709332567638062) (lf 3416479))) (node (node (node (lf 647185) (lf 12482723884) (lf 647185) (lf 647185)) (lf 62125695672337) (lf 136903762043081) (lf 141304358772929)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 69823350956087) (lf 140202833862815) (lf 3178801)) (node (lf 10478164982626875768844) (lf 117111747322053) (lf 7584161865) (lf 3342687)) (node (lf 123708011454609) (lf 909391) (lf 62129856716849) (lf 360455))) (node (node (node (lf 2214731785) (lf 12214362166) (lf 2214731785) (lf 2214731785)) (lf 1540244) (lf 6376104027) (lf 3326211)) (node (node (lf 100615985488019) (lf 139651399532616) (lf 100615985488019) (lf 100615985488019)) (lf 106115691372703) (lf 123710025179345) (lf 3350935)) (node (lf 4228112411) (lf 44535120437257) (lf 7449960491) (lf 3506535)) (node (lf 15503581351) (lf 101553901350691461298487312) (lf 8892402629997261095088) (lf 14227767303)))) (node (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (lf 1351139265060642858) (lf 46734814781461) (lf 25233924200)) (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 66524816023607) (lf 6510321693) (lf 3277077)) (node (node (lf 119307280507017) (lf 139652204838996) (lf 119307280507017) (lf 119307280507017)) (lf 141300197744829) (lf 7047241797) (lf 3293515)) (node (lf 18143888220177) (lf 1794253) (lf 16108069098) (lf 3252619))) (node (node (node (lf 10268844169) (lf 13087506460) (lf 10268844169) (lf 10268844169)) (lf 12819226795) (lf 1540282755446358086) (lf 210015244632158)) (node (node (lf 10182981046450943836164) (lf 139650862661696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12953559227) (lf 53332690001951) (lf 3522847)) (node (lf 120409073885339) (lf 1614019) (lf 13208337187768711561254) (lf 3408215)) (node (lf 106113677910169) (lf 14832771277) (lf 140203907735783) (lf 3539325))) (node (node (node (lf 9961593105864873607174) (lf 13422362668) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686383) (lf 136904298930389) (lf 141303419248833)) (node (node (lf 47832447000599) (lf 16643981379) (lf 47832447000599) (lf 47832447000599)) (lf 34638576148511) (lf 53332690051153) (lf 3424567)) (node (lf 121506572181645) (lf 56630687899719) (lf 16175145191) (lf 3490145)) (node (lf 8265006124671624741008) (lf 1958095) (lf 13577312605488510992432) (lf 12482723847))) (node (node (node (lf 5436088337) (lf 13893025846) (lf 5436088337) (lf 5436088337)) (lf 31339772796951) (lf 6376087579) (lf 3457285)) (node (node (lf 1253401) (lf 14362992726) (lf 1253401) (lf 1253401)) (lf 105015911309487) (lf 141302345474265) (lf 3506497)) (node (lf 6375858207) (lf 12101532530700077006856) (lf 15906726059) (lf 3211631)) (node (lf 1368201) (lf 132506252353737) (lf 811091) (lf 15033171975)))) (node (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 3288719403) (lf 1531270608053633044) (lf 206716307046456)) (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (lf 1405189058262908952) (lf 105180088500219139439820828) (lf 3277079)) (node (node (lf 972865490711134356) (lf 136353804124246) (lf 972865490711134356) (lf 972865490711134356)) (lf 141300197630113) (lf 195720318353506) (lf 3211601)) (node (lf 53328528777233) (lf 1925315) (lf 62129856929895) (lf 3449251))) (node (node (node (lf 900803498022609030) (lf 116558702215196) (lf 900803498022609030) (lf 900803498022609030)) (lf 16040583343) (lf 122610110881991) (lf 1720444884026638398)) (node (node (lf 10537312403) (lf 1597519) (lf 10537312403) (lf 10537312403)) (lf 105565801365660) (lf 69825364418591) (lf 3457315)) (node (lf 981871590655615122) (lf 5167980613) (lf 1908841) (lf 3539287)) (node (lf 106113677893785) (lf 13758931085) (lf 140203773452463) (lf 3441023))) (node (node (node (lf 1302663) (lf 14362001452) (lf 1302663) (lf 1302663)) (lf 16174686353) (lf 136903762026649) (lf 1157564758318907584)) (node (node (lf 84023517438318590189256710) (lf 13422420040) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216672815) (lf 1585320401457348688) (lf 3178809)) (node (lf 8117414155484147122316) (lf 7896134315035445444742) (lf 16712081641) (lf 3424613)) (node (lf 10699552943005631823907) (lf 62128917192781) (lf 13577312604388730732592) (lf 1597447))) (node (node (node (lf 14026940557) (lf 126456051843126) (lf 14026940557) (lf 14026940557)) (lf 34638307680295) (lf 14832853147) (lf 3383707)) (node (node (lf 31338296188951) (lf 15436734566) (lf 31338296188951) (lf 31338296188951)) (lf 9371806279240076607646) (lf 123709622460577) (lf 3211591)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 7584194667) (lf 3342703)) (node (lf 1908873) (lf 8265082710607389065360) (lf 2089209) (lf 16107044871)))) (node (node (node (node (lf 1237127) (lf 131951596797976) (lf 1237127) (lf 1237127)) (lf 3154468903) (lf 121510330671253) (lf 140754200363224)) (node (node (lf 46730922074131) (lf 12885549120) (lf 46730922074131) (lf 46730922074131)) (lf 1414164371814563866) (lf 123709890928797) (lf 3424537)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 9445602264933595480224) (lf 195720318353476) (lf 3227987)) (node (lf 53330676293657) (lf 6241787981) (lf 69826572574767) (lf 3187075))) (node (node (node (lf 42334217805837) (lf 131951865233436) (lf 42334217805837) (lf 42334217805837)) (lf 62125695688749) (lf 119311441764505) (lf 141304358969569)) (node (node (lf 117108525703317) (lf 14362001475) (lf 117108525703317) (lf 117108525703317)) (lf 35738356244511) (lf 140202833862875) (lf 3326247)) (node (lf 18143888187405) (lf 46734412128261) (lf 66528037642343) (lf 3211615)) (node (lf 123708011454621) (lf 1695823) (lf 62129856946281) (lf 10200743943))) (node (node (node (lf 927837191354318982) (lf 16643981356) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405331) (lf 136903761928345) (lf 3252619)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 106115691405487) (lf 1585320401323032608) (lf 3391803)) (node (lf 2214846487) (lf 44535120453701) (lf 1925227) (lf 3359079)) (node (lf 56628540203047) (lf 62127843385361) (lf 132507057660081) (lf 13422878792))) (node (node (node (lf 14027071633) (lf 105565599039546) (lf 14027071633) (lf 14027071633)) (lf 11437260579666835947542) (lf 6510321755) (lf 3178765)) (node (node (lf 84626873552489231146975240) (lf 16644694136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953509409) (lf 9445746397716005191840) (lf 3408201)) (node (lf 14966579351) (lf 8560262142083443769480) (lf 925805) (lf 3457393)) (node (lf 32438613270563) (lf 6107603027) (lf 2089191) (lf 17046683655))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6423d87810f56189a563c079158d2b2603c8183004a208c40089030136042408082910526031443e88af158f27dc562c05f02ee2b0e0f7828a94a32ae452886249583200403c8036957f0ff419c841713fa145255ec45f0ab62aee01a837c9573121c20a4965851a0aec12d830112ca2a9255bc55508b2187a55ac0cb018e197a4eac33913a92ace3138ab194a21052557c861155b16243134aab900223540034aa98c462a9e4d585d6954b033c13f4aa3869e14ba550ca090a292a7e0c984de953b1884504ca090eb127ee4fd86a0934315fc311469f8f2e1a7a351c80111aa268233ac6750d451a0e341804e95370d3c54cc5070a552a5e15c8320952b030c1334a93809e1c543cf86809523183c4a0895493c30ff430a89d908291c961ed84de8cd71c9433587930c291c2e385838a8eab064418247258e4a1d544f0498f931e1c92547c3fd0825275628385148f0b141c1fe841713aa1e143914a8d86d2104c267842e8f0b1ecc3c24a8b8672151c28f4a89833e040a543c489150127864f0851a950b129c26c4a83867227a2540c33908351cee2a186148e1b09542f646638e760e2c331870c94ff185c081879b14fb1d44350495d92ba1a7a4c2c1b1130929ee122858514ed29e61688a2f945e188a53bc2bb0c4625c41814a75895a121c539c63314e328b43124a6f833e1cb64d8862288ef1ecc3964137812a11dc09b4a6d8382094c1904a6b809e0b6c34387730dc929a62a2857f0c1e299e4a1862294cb01f402f482f858e0c0a3e2c82f0f8a001a4c5c98b0db9298e4b187a294c3093c02f425184b2094402f470780fa08ac02f46598cb21c1c1c54a5f84fe09f406881df03ba197a52ec3fd0861296e1b5806b06d12966283852c94af16cc12785ea94ab08d411581f894a70aec3128971060d29463d487278f2e1c9a27cc17509f1293e168827e949b11ec2134a4b846607e2524c59b0b99291e0968098948b16243614a438e120e2a51cca391005290612d82bb053928fe1478a1290d321a40034a3d85e20bcc02f42e185be0b82511c4ad0c650aae0b982a7055605dc51148b391661f7c51a42ef83ca0bbc1454a3b8ab6289a51cc80f146f02dc133480f8f82203c0034a3584ce02dc0034a338cd61e4c3094a3187de116c2824a2f8c6628b64d187a294570bac176805e937f121c26f475f937e1d7a514c24f03f1289e22f861e944b116c0dc811a944708bc02f4a2189f614140bc81c8943f1df4336c66d0f2a183a50ec755143719ac50cc7930c1d285e2c48622942b25a42974a13861628463768a0f8cda1e543094a0d92d2146a505c5f90bf60d6a503ca0713d913e627c81cc8d87084c361862294131e043d54a0786fe0df41a383fa940b141c29d851a9407071422e811a9403001c4ffc32f06620df2170c2e100bd27f63ac87810e5127de0f289f693f71d443d649f9845205dc02f49f785ca0a2a4fac24d03ca07e24f9c3c907960dfa356c6750d591b0e3d587810d8525064a0875493e3093402f49ef8f4e1d52355c58909261aac10946998cd61d2c26f46658cca1a624f6c37f06fa0eb41a549eb8cda1d324f4c3fd082d279e1f7864f0bd91aae0a386c30f021aaa4f2c48908351a963d086a493c702ec04c49e18bde105a4efc0b304cd27764ec841a93b7212412a885c93b3255c3c949d78a0e147245ec8bd000d27561fe85f493a70fbc1bf49d188be115448649cf8fd223ac02f47578f2e1d5a4e6c66d0e4e106a4e5c25503f1272606084550231271e22f8449122d271612a85ea9387268c3a449c18182099a4dfc7b30ef1167616886328b2f16742cb89bd809e0e2c34187a10e1126ee1cc84a293731f7c4598006936f0ccc21249b5889e26ce24f8422936325c418546ef8dde1d3e3a8874e935f136c4d6c7a50f4e1d2a4d5c96f0ef526a64d18778932302ec13347b193221ec23b1c7970ec51b5633a86d4934f12244d2c19909b5268e3d987b0934302ec003499f8ec61e5c3db499d8f2e1e524cdc9670f21266625684da932f1edc367c7970d9d26563db89938f2e1cc24c8c7b30dd1126e250849b073519de30987910f2619dc3ca498f8f4e1a724c6c5f50c4a1e144c5c7b30f45262605a8422930f124c31249858386017a4a7c2e9129d0eee1dd804493071e142fa498184aa06bc1904679809e00b4340879f0cf11a2e23d86208cd3013c334868a92ff123c26d497d8366071c02f46778cee19ac33686dd0f4a1bb44bdc29b0c46082c181494f85da095402f802f129d1cae22588dc8ce319c43954979833e25d24bbc971060925d618289738c4a25c6375896f8f4e1e924b6c3f50a0125ae4b1879092d31d4c4b3c7b30ebd259637489638f661b2a4b0c30512bf1e544aec7970dd9256e0a38141007a048c090865f8002013c32d87a10d051976000865f0cb925663c087588de319d437849578f4e1c924aac5070a2d254e000838b0cba1e3c38549518b220e64252494f83d607e24a6c3f504ae17aa4a5c5890a0e14ec4a4c6110f2619ac3aa8516928f188c4a2c61112871e944a0c7a70f2524fe027824b0d021e7c363493d837a06b402f493b910a222c19c8412872f0e5c0034939819e10ca498c92f05260a3c4348931100d24de2a2853b124524d62a28878926721ec14688211263099c0598006925f1f343ea828f0ff9) (q (ReplayFast.packedGroup 6 0x1f5e46188f10fde197a3d9c3f50c8614123d3c2410aee26f23d0c6690e8d04c605a80dd02620454177802f00bd1e7e21c860502951e5e01883f301051e3e1dc83b5084d04c606d813101311e3600287728f170cbc213478985d6253a02ec05700b91e1e3fe89328f03183449840078ff2001a3b6c7f10ed91dae3fe876a8eff1f3443447658faa1d923b9c7e911791d463f687508e8b1fd43a247438f921d0a1cdc7e507351cd63f187348dcf004c37343258fb20c92198c3cb066107ae01081ea86b70f2c1ad435787960d5a0a5c3cb02951ce63f2873886a70f0c1a9435187860d421a9c32906a50d46194835087371f6c1cd4005800a0e6a003c8cd000d1db646280068ed7234400347659136001a3a8c8c1000d1d1646480068e87213400347399172001a39ac8b7000d1b9e3eb8006864b0c94003432f865e001a333c6e70ccd1afe37386be8d531b9c35446918dce1a4233ec6e70cf90e2e3a2838a809f1d1402747218e8a1d0a37dc7450df500063b980008e371dcc38d44078f1e101a35dc78f0d751a563c786948df31e3c37c46f38f42290a32dc7a10cb51a363d0868c8ce71e7c33941718de605c2008c6f300211b1637986c48d6b1e5c35a47018f2e1c02357c7a70d5d1a063d386808dbf1e9c36f471f8ea21cd2382c7510e091a263c0868887571e041d541d78f02075a330c7810cc11c4e3c0877e8e1f1e043b247038f021c0a2b5c7b30ad511ce3d984728beb1e2c2fa46b78f1a17d235ac7890be91abe3c385f48ad71dac2b546898eda15aa239c73908e5101e38f84068d0b1c8420343ab8e260eaa1c5c70f0715075e35b81d68d031ad40eb41718d5e05c2027c689009d19ce340804e8cdf1a1402740118ce60042330c66f0021000633080008ccf199c00049ff93fe281a441caed11052ad600b8ab48e13193c57e42ab878e1c2202ec05d055527b64ff89ec926723444994679802a19e2498c2f912612ade2ac8ae294630714518449b9112126a4aac53b12a913e603f84f8949f096c52741e18032078206ac01701a9078e00c81e2880f0cac20345a7878e169a1f2c3c107c916961e385a489730f1425c44bb878a12ea1a2c327068900b600a802c86a7006c1a9435180360d421f1c3c107c50f9e1e083e681b3005c06c40d7802e035a505c649156d1c1e1e7870686630cc45054037803a00da1fcc3c907f10fde1e483f687f70f241fd40e9803e03a2076c01f01d903ae00f80ea83d708b40f545b9879e16e22ddc02103d50d26197834889970f3426544c9879a13221adc33106b50d5e198835686b30f3c2dd414b86620d6209bc14b026d2cb6174864506412cae1fe80cf08612ca61aa8aba8d0f1a1c0274a318c9e28c2593c1e704712c96067888c8cb7196c0004b238dbe1e9c3da4b21890e28ca4fcc79912b2147a371c6f30dc51b763d986dc80fb01f44fc4a339466188258fc5430c1d2c7626183ef088213ea2ecc5d90c75260e3d989828e130e2c2d287090f421dba58dc45b07de13f258cc9a30f210eee1dd8aee962f180c4004b1595621892589c0e508712b9e4448ae6962300d408e4b0f95ae1842586c3af077217a229fc53f0c1d2c2e1aa88a89613152430a4b07896e12cc4de4b0595f6104a358c6b1009d0d7e26b835f085d068e02781a30d631a043cf86b0960716542f24b0180aa014c17b4af9818a045a343c7730d0d2bd64478897095a2232441caf515f10d2e197834a8937220c24d882895ff15342d785ea894b04ec2524afd89ca071c4be8a2b0b6618ea57dc5ef081e146a50dc3fd08291e9650d87a495f317ac2f683b90ada0e6a57bc53f0a962382172c2e705ca017a57ac32f06620dda579c25313e12bc623b879095df00bc0414aed879e0f242f54aeb869a2ba61fe843295cf1f4402f4ae5825a0552571c25715c300cc0fc4adf880612a421746f58f1e1bd256ec5450c1d2b6e01a81f88f2b1e543cb877c8cf71e3c33d4ad98c1e2b5e3ca879713d71ea431048d5885e11dc37e473189b627ac39846998d321e92350c9670f4504460b981750d42044446a4ad5891e2b363098ac78f2a1e5c560c7a90c49235640088d5158d1a863508ac08e23123c31246a1806a1a82365c71107151a8656686cb0d4224b2566c6cb159a24b2365c6cb15a717f443e46cb9002240c02d86cb115e25f449081ab1086123c0d7882302e605d40c1802511aa17ec56389190136033c08089fb155d1b2e03c8025006a208c2fe887d02e605d440088d512061b2c12d88970556099456346cb8bf624642fe887d019e0a340b981750306200446a8903158e026c07f869b0f661b2c55282bb112e09941554a3591aa20041598a3495a315b42f54acf820e25741854ac58186108a350cac50d421d443cd8612959b05dc0ba8acd158621f2566c291006a208a519ca330f492b2e2a28ac98afe251a562cac900f2060c0128823100200dc5658109020e031403c8823100223544818ac510fa033c48c8ad1159e099c56682af000e210c0e580a50882026448781390932108a567c80100f223540628acf15a305cc563c099000d2b1603c8ac7158a016c567c1c9159b001c133814901312b2e4008079006e2b240c180251046240c148829310fa22bc56380c502ea04043038267124e218415a853b1086072c0528589121e255422684230eb3) (ReplayFast.packedGroup 6 0x18bc3108c6d02be0d3c16b85c10ac20f744624a498bf217ec448888d069e292430f85571532224a524c64b0c9a224c44783db0a8215fc5244c75912e18cc3188c710c3e1934639c5fb15e931c62a885571122166c4494c6f8896117457a4c6d911e112c22b8af51116121c26b493b8896117422b888d111e24ec4454c6b8c4a188c1d4847f0e1531a6375896f0dd2268c31986310c461894233856107521b2a633c6cd0d9e25bc3db862509a218ca632c2b903060c62631c30306162fb416181a1137931862438c311115317e4b7872e98bb12bc25489bc98b71c3c3944c59891e2a9a49dc48712752a9e553862898af1c9c4f54c5593d2106c44684870886223a61bc5370aa230da629c2c9059626f2628c333084d15de2bb86228f4f1e9c3114b4f8c82225c57a8b4e989f167c2cc89bc94a30ff42438a50935f26bc3124c4d934618ca4aec30512ba041a625c3db0a822922624c19312fd311e3118c458b12211a621cbdb0a2d31065218af50c92224a61fc6eb187b25bc3144aa98afe151c5544c3b9122290c61cc57f145a188a61bc8910afe2a6c3508622986b15fc3144c33810e03524d6c621135a135a618c47b091e108c05f8828953314e42cd8a989537166c54d4c2f8a0e2a7428b4c2d8c460b1c4bb4c2b851e18421bcc379066614525fbcbf7086930a61d9834a984f171c318467f8d9e1edc51140418ce619fc0204c25823a024c0764c2387fa10ba610c3690a56259c37e4c1f866e145260ec0bd04cd22f62f7852a87c30f8445e4c1b819e306655285f30861305e2fd888d111e17dc2fe889710c630561638c0c982717bc28e4c118ea6141c607c9670a5530365bb86e91817268c5114c098ab628ec30f880908a62cac4454c07848a211a2e7c5810b9d1d7e3af852a980b14ac3b187b717b12ee62ab88930b02211a4f8cc0317720b940d589f10635300e0dd8253064530064ab872e97ff14545fec9fd08252fee0c88415131e040a49dc3fd081224ea599c4311666040a5fcc19302052fde38f876697eb2d2c5ec4bf388460ecc1a44bf1911e10f457a84da97df1ad43d44bed858a06341824ab1814a124c558898697d709142c28307045b25c43114205845a08125f4c12d054d2f265528bc91655298612b8a6097cf0ce4283834f157e27a4391872912ce1c0c29585c106d12f9632d8b7297c70fbc1c046d18e1e1b425f0c349084112d62198435080a197438584b50cdd2f7e12e825f0cb51cc63988b2a936326c43144bdd856a20a24d4c62f135217324d5c6231356173a5edc9590f56188a5ecc4ad0c5d2f5e31189ab0b992f5620d8b4d066a26f24e6c0a5092627344c34bd38f5a1d3c3d487270f4611dc24383fd177a286c597884301362f4615a8266979f263c08246a98a2a17bc2094563853a023414d829d0ac6049c35486ca979b0ffc2408bcb975e18925e4c71f0da52f1e4128bc5946e1d0a5e1c4871783273431049bf87c206744df4bbf824206140a04597832626fa1ebc5d70b9e0f841eb8596977b121c1fe84ad157210c407884da97770b4412d8a23132e2a925dcc2e506392ede3ab851e92f3121c4bc42cf859e0b343374bb592de1892239c12508e52ece2498acc939b27343d44bb194ce184a5d7c7a90e4e104a5d6c48715992e4e4788b92975720f405b874497532c64319415f82be05b426d415d857e05741824ba78ede16925d2c0b70ee52e8e130850b0d5d05760ae829c974308741554a9384b6032c5494b9f8bde14ba5cec70b0a1619725cdc7c3105a26f25aac6f316e62d544de4b9985a218c25cbc6a5024d2e563ff88d313792e4e3f788c313792e460cd830a971f062c0658106971b166431846638cc6125a5c5c2b510492e260b2829c970f20ec05b876c970b12442c1862097070f041e284d697030cac193841296ff0f041e385cc96832d045b389bc96fb21443e3884b1379257e4af830296f7066c3374b6996d21b2a5bcc18906092a4e167827e87c7173c2eb822515260f8a5bbc19f06091e36475878c96eb0fbc2804b7385b20b5c3414a8b8bae2a2c1f0868296e32d6412d886688fb11f426d4015802e005408345d587820f1c2ea4b6f873e0e7420d4b6d87820f1426e43a7874e106a5b5c6f316d310541d2841696cf0cac193841696cb062415f830496c71cfc25c4b61831205b40814b5f87fe119c20a447387fe11f4255847296bb05840b1863296b70f1c1e2862e96b30cac19689829517175c2e783d715152d5e1698b558b3e18c25a9c4170686196a5a8c2c114852d3e2cd862e969b0ffc23e8414969726a42e74b4985821d525a3c20b05352d0e48d8b4312252d162fe884496870ff45974ad38bee2b4a5a0c017002a041259fc2c9059619ba32cc3e50cb21c5237fc9ef0dfd2cf63ae851a96770b045114b39833e064441d4b3790de00143bf4b3588622cce23b869a966302dc3b24b2f814a122420a4afd944621ca576c3330a3526563178995085d08ae11585b895c70f741e98932951716643794a438b3618c2503c66f0df20d4a4a7c5070a5d24ce25584b1137924c6200841491a302dc3b548cd8b022a2a464c567118b013c3ba85a4918328dc3b648bd87ae26f245cc0050e8522de4d18630913700143e24869800a1daa426c1fd0cbd1fc612285d68fd317e43f2c5fb12251f6e0bd809701d9))) (q (q (ReplayFast.packedGroup 6 0x218c62f8161004a057c1b1887f058e03ec4b189a30c6231c46228c2d0c4603d43d782830de207644178783847607e207dcc5f0bfa218c1b1887f058e18ac0b0815f0dd21c8c3d1882f16ee0c14462888f190a03ec30f845918aa0ce4442436386c61e8c62343638bf2224462f816112ce1e0c29b85571772156c6388893110a2a641b18bd68f0711dc4b18c5f0ef217e444885fd10c60584012815f01de187c0fc85fb03b216ec446805500b608cc067832106360a0415a85f3039610cc22c834f11091de62fc88910c5608ec12a88930afe166c31189ab0f4614dc2a089a30c3e221431785fb08b22bd2363c2c3058a19a433986c70c4a11fc24587a70d96092c34fc57d0c45197e0cf830a82c331b42fe886302be033c3bc816110fe197c567819110521a7c082809b136a17f4431816110fe197c0af87cf1102221c04f80a70bee225c163830318d21ba4333896304ba2a9234fc16110fe197c2fe88630d3e1bb418182c718bd1de60b08c1710fd058662f8c4502c1174e4b18477134610c421a8bd90be60d342ca828103b214a429a889082c331b40b0888f0c9a188c3d7867502be17f443180cf186e187c2278105166a222a26ac44f111a301c44541618c461ebc33a815f0bfa218c2668b8f02c2224c32582550bf622340678c19020e0ae40c1832082c30584311862b02be13542e9819317b9174e26687ad0e9e31cc26d44d58c461eac38987af0cea197c0af85fd10c61f3c440888708fe122c26a85fb164a041a0b0c15f0bfa218c44487d10f9e2204443816104aa09341298893108e017c2c2815b0bee225c61c864d111e17ec4468af5019e174c3bc87830ef611dc4d1867512de10c45ec81070c42100c2cc819d09162d522e9c5fd10c6057c3e88c390c9a17ec44680cf111e058412a8893111217dc44b8253049a017c0ad88470b0a197c3e78881110e2d3c3de87b512de188423f848b191613560ce84d5189e174a5a7c5fb169e31ba61ccc3902c2095444985f7112e17f443188470b0a197c0af831d0572322430f8c8f111e3234221888b111a033c311815f0f5e19d459a8104991f13346474c3982c21f4444485f704a6093402f8183036606ac4478829091e31cc4d7416198be17f40af8c390bf622340b08863019e223c3e78881110e12b460c82b905ae0c6c18c864b0306224c083869b0d3e11dc4d1874d08622f6426e84030b320f82647cc1918d930c629c8c30991314dc2ab8bb918e22d2c4494c398cbe057c44487d10c9a322418d832310520ae40c181c71456225c646888b014a124c084869d12ae27bc50d888d088630e46414c8d889e17e464188910a6e155c5dc8c311125322632681bf064530e629b85511772156c44889d51109197e32f8c6c981325bc5e7c4870c49197e61c823b02be17f443180cf0cbe21fc59a8bcf180f2cd41fe8a1b1572124c44788290c9a06fc6044b3582be026c0528bd11051197e60388931872057c2fe8863019e2cd43e78881110e17dc44b82c71832282c44285f91122318439b86f10cea1b54182810504fe0a0c0cd809f014e097410c865e9873222c61c85f7190b225c445888f0bf622342278c371906321443f4c378aae156c4498c37110932162fe88631116223c22782c7190a268c3188c710c3e19244238245112532160af86e90f460c14312819108f62b144144c39990a21fc2fd8c8908a6156c30f85f90c9622444498c39169d32266448884991719d40834c8982be22342fe8863019e13342fb85f915ea22441a784350e5e321e4b78c46990b133460bcc1702bd1ec63d88b76966b08ec63681618bfa218c0b085f302be032c59a8c85111d2cd60c584af166a041a642c5fd10c605842f9815f01963214083869b08ee10c425b8c5e990b057c0c18189030a21fc414864d18130ad419141618bfa218c0af80cb18121a6c0b08105020e026c0c5818502c6223c4148bc9136b26d44454c838c9a187a0b0c5fd10c6057c0658161020d30262fe886302be032c4b18477154a0b1416c816f10fe225c3208c09110a17e4448834f0869320639f84ba98ff11fc24586f298fb11ec6284b4f8c9a2d3a368c0cf069e31f421985f30bde0a04368852e98fb1cdc39986d50e1e0a042f8852e98f7067c24384da983318ac2fe886302be033c215888f15ea288c3de87bb0daa1c7c60c4c798be610ca4e1c6331386136a4cbc631132e0a0a630c0cf069e2ba24d9c0c313652d2e5a586309877027c053865a9863290c2cd8b4a82bf20240af88850ab628ec61d888f18c217dc2fc85fb112e22444468c31188a192c31088930f46166c63bc9a317b130c64468897111e17f4431887f0cae0b1c6188a751115318661d888f02be2214404845f18c130ee0af8885101228ec31f88970bfa218c326887f058e282c44985f9187531be2fc8890986313342fe886308ae187c2fb864b1862225c57a887f058e29ca636c5fb1119317e2fb889682bf057c40446ff8a2a1bfc1b44c4195be317c3124a498c5217bc550415f8bee057a462cbb90c45057e2fe8863112e057c62286230f4623144d1887f058e18cc3188c710c3e17e42fd8c41112124ee2ab864b0c3d23163d187ab12ce1c4c524415f86ba24ec225888d08ae222c1fe845d111e121c44b8c6f0bfa218c3e788870e461c9c23b89a30f521d3452e842f0c66) (ReplayFast.packedGroup 6 0x108c21080bb065d0ac62fc8859191e246c64f826d8eae1ea450b423f80c6172c2ad8409047e17dc2fc85fb169a14b462a864b194a0ac41368874994b17ec3f4891110ae245464dc4871913327c2c48a9c84db31541fe82b1191e246c136892098ab229c452886510922f0c24385890c42324c3d1452d990619244528865178622a445583fd04db141c64f859b0ea6259c4c1826d0a592d3661b8a0b18a908fe03185cb08b2111c11f8b4d07fa322443a828d114e0ad4558883a9913121c15886250f461ea43d684770e4e1d3c5de85f7178530de1468c36978722bc146887c969b21cc4888857051a121c2c488a50c52190432582b5055e1e8c3d68919122a20e407a89a30e9e064c1688c88847f326c45f87eb11da21cc488875110ae0a342438589010a229413386410c96026c05b8919122a20e45e78247047e064c3128bc3165e2d344d7889b0f460d0c19e85ef09622dcc4de8c4f0cb608042b54c9b87fa2f4c42c858904ce026c5c38c8d89262aca158c64105612f4e133809b14a10ac62438bd30c49018e2ad823b0b96187c2298459088e018c09d85fd05620ad418d82b90bee099c05b8ba5170e1d4453a8aaa856308ec38b82b101ea17dc62a8865114a229c45188af05a229d262ac5f705f60a3460c887110ea29d443e42b185622cc41598267051a326a158c2b118aa300c18d88eb05c12cc61598b3098ab0ac4601831b05720b8c170890311de32344794717803a00840fc46898e9211dc52e40638bfa156c30f844708b2114c2e5806310e221cc43a8827090e0ff40528ca51089018e2ad861f088e116422985cb051a329c2ad861f088e1164229835d00c62444483883b10b208261fe80a509263292031c5f7047632ac2438c55065617bc1fe83ff11da1fa441c8857179e02940c985890c42106c3d787a90f561eb419e86ad0eae1d3c0a38c9f09be018c104891507a20f942f587170b2a1a243794cab921e241441b8ca9895a31ba62ac487195220e4412858918a932a65978bcf8e4e1ea45e74ca7914a229c451882b07fa121c0528849194b16245594c9b816e1dfa598cb3104cd30e615a8a368b97172c2fb88228b97156c2e58c39102e114c2fc85fb103a206464c87b5194a206c6418649193532965118bd905f6166c405864b103d32664b78c98993f15fc6504c99942e201261cc5cb1872207c505864b1036202c17d8a75183130e640285cb0bfa201c61c880b0c9a206c2438c990b0a18843d189a3193d2dce5b98683194712c4319440f8c421ea43ab851d081e2632650c5070a72145a64fc62b0ab617e42fd881d133e32761388a429937202c61c881e99331164223881b1032121c2e3881f0c96202c17d8a748b9717f42e54c9786360c8c580817700be08cc11b81f906ea17aa2e5c55b100e187c229881708b2206c22385cb103132562dd81f8992712b464945cb895a08ec24385c7103e172c649c477134629741398a228b971d243d184d70c420f442ba85ec8b8f12b42e58bd90b8e170c4d645cb8f6a1eec4b7874f0c42172c26b4c758afe31d2648c6410c9624aa647c8a70c962472646c4ad090e288c4e187b501fa255c50d4c8b9146192c4854c89984e137a643c96f130d32162c288448d431a843104c75988e1882639c2b51562210a080c9fb020131c62f685eb046a15b41ac4c6f891e31b60c989ae98d325bc50b4c5f890e31565e98620988f166c3d189670a59311612d82d10509267e30f880b1046206440e8c830c96206c40f859b17b2267c296c5070a7214b261cc245100930de422824510f130662fe85fb10e60a3440c4c1786560c9c20c4c078d0e1a9c093829c980b180c304892d095a245a0bdc17b01d12fc62cd862313561e8c17d88b697af124c50d4aa9891e26ba44dc7b512de285c312848f10b120d60c984ad12fd0f7e41a889a87ab15fc2a38b4b0b32167c3118aa90f460f541ef89a3160e18ca5dcc7630f6e18ba5cec34f095a30142f78994971f0a3c30982c7175129960b98a64969f025423c4b358af2188a592c4170bde14524a4c5f112912b3e1ed84d6953314245ce4a59890618924dac0e10235231608e81750231222610d84df09b601c40b7866e8fa31aec3374779837606ac02f46998c9e0fbc2f54619836e0c8a2e9c79312de1a7c3ce86f1158e11fc2458c6289ab0954190436387a217aa0b0c5590bd5057e019837a81eb03d462f40fb8d3218a207ac5fd10c6057c07a828d10fe03ec12a8779108e224c2c286230f46268c5a740fb8bfa218c07a80fb04e2321c3b081610a6e15446388a591121058631580fb0572321c3a58c450c461ea439381610f6a17f4431815f01ea0a341b141618bfa218c0af80f5051a21fc30f831b064217ec15a8183111a20a4603888b089e2fc4247888e81f703ec2fe886302be03d4146887f04aa1de442388930b0a188c4b787b50bfa218c0af80f5051a21fc315861b18e903ee62385fd10c618ac0af80f5051a21fc3d187a913461c9c3198c7501f6223c2fd84d481f718ac2668c7281eb03ec30c8c450bfa218c62f8161004a057c31187a312c61f4411d81f903b2174c43f82c7185a03d414145d381f6188c3d1864d0bf6223c62f862b02be17f4431888d15ea033c2e947d181f6317c31187af0de21e8c4d185fd10c620bc1b1c87f0c962d3c44940fb8bfa)) (q (ReplayFast.packedGroup 6 0x2f0c66d834f0a7a141c079852f19a21d843b38763089e27bc382871f0f6e334c56f84ad085e10d4195801701f2033c28d851706da21b44328845066e15ec1ee899f137903ce1a783390a7a141c29787610ece255c38f89e901e62ba2581c5f90aae17dc0318c2107a22c0a610c5ed19c217aa581c5570c3e338c221844f19be018c2fe8ce5190a33546688cdb06720d3c29e85070dfe30842ba8b0299cb204440b8819103a339419c834f0a7a141c2ca86ff0aea1792673c53d0a0e1bfa672c811102e206440e8339069e14f42838c2099c7155c2fb80630bfa325266fc5570bee018c32582550c3e17e42fe894d192b337c2f285eb07620fdc02a8c9499bf33842f68cdf06b20e441fb8c9580f63252670c56d06b2337e02a803714a931c62f285eb076201fc1fb494d84aa31c40fc803700aa25341fa83590ada17b2638c25518e213dc1908cdd846616ea621c5891885336e454828d10ed1a0612d850703ba07fc29786810ec1336621985f58e3e17d266bc3fd19413356452828d10e5334e43a828d114d3346438828d1145333e07c8434999b1c7c3ad4bf7869e033c5fb852a9993189c3d487270eae1aa23afc75f0b9933163ab8c9e997f121c54e89d481f7123c0cc80fa99771094211833308f62a7428a4bf397e61092655c193091e03ea598cb311055321644e828d10d531ce05d800698bf25bc50b885c9583121c560853d0a0e0ce43ab851a9863024c2134b9f973e10ca5fac2c1033e0c1a5a5c5850c4505ee04b817a94eb14e42cd8bf4933f0b242d1863085bf0ed42f64063856217dc41182df00c6156c4cf881b08b2320c2fe880b100e17e4163881d0afe30c24cfc2b10bee208c2fd881905be16f4031855b099a29d440b84530c3e17f42fc8657100e207417c859b0a72267c2bf8271169529d625686ab1326297453a827317a717f440346ab890e12b43d4874d0f6e188426b85c117b10ac62fe82b089530ff455842b18562321416f806309521aac2fb88ae8d5717ec2fb889b1232243c49083fd18e62f4a254c5fb0bee17e448c89271786226c490857f0a7212a4296c991155512a63ff88d312020ad44218193091e1c444d784a90f550ac616f8c5f190a0b7c29682b10d55226e2ad8cba856317e41588267113602ec257489b99221d12158c62b0bf6156c15a82af01ea0b44158845308b232ac48342b18bf2187c64182b119221fa441e889b14451aae2fc8c91115114b63158c850bf6156c35588a501ee17e445384590a5a187a355c55b0bf60b7c0318cbb0d5624441fe8ab110762f9615a88c08d57121c07b88bf0fd623b465f8839014a064c42b85850d561d443118ab3135e226c01f803b007a02143d185ef07fe12c46278b550c6215ac1008be4997f0ad451b875081ef12b407b4cbb88b2320a65cc2d1144526ae2bf89aa895f324448444a9895e12a438983d6996f0acc1334ca1814a323264bc7a90eae3282642c28d05be2b4c14685fd0bf221dc642853917e1317e2fc8c9110ed306641385cb946e1dfa16fc55b0b96187c2fe845308b217dc16f82f91832317c1468bc310ea32ec4384c5f85be30642fb8cc5197e208a16fc5cb05be207c62f880a85bf172c2ad861f08b2114c2fd8c9718be229445382df1145317e2ad85f70c3e11642fc85fd18bd325e2ad861f08b2114c2fd8915123a0b7c4854c6d8ab617dc30f84590bf217f4457892b18bf095463681f9156e0dd42f585ed0ada0d6402d823718bd31b663885bb07e6016c1198c5f86420c6c15a81ca85bf156c2fb861f0bf217f41fe80f7095a22bc4958903100231cc12a831b192e0b8416f85bb156d172e65c8cc9186e1c5c64784ad18be192c40580f71916114c2fc85cb18aa212405d85070b121094311833305ff1ea43ab851c81ef0ff465b80fd01ee0bfc55c4c5f999232e440f8717186e18ac32b8c8f095a001c42e858918be322c22980bb1322108c15a847b18da20fa664ccc905f217dc41185fd1785332665c8cbf198a0a346648ccb8bfa21d2664c649198f17f443c4cc5903e282c40d4cbf895a32fc2438a7519870bf44d74cbf997e0a340cf84ad0c5617ec661877310aa32ac2c480b70c46099c3d182b313462cec07a4cc388a617f43e68b4d198311ec4d74cbf8bfa201c1638cbd944632643da4cbb833e12b465bc487196d32e62fd8c19047d018e2fe8062996f136c3a4874b08ee255c52e80f3143532d62f3837b19670ed41a54cb190aa32be63487b4995b22a4122885a994f15fc6534c918afe2f6c64f4c37992222bc31e88aa8e2f192432688aa8b97248c32588a885ff300452e423f914a192c48a40638ab608ec38b85cb047e018c17c82fb05fe0a3461b8871141617dc2298875178630645a684ad191311ec4e14063847e018c2ad823b0e2e172c64486490c9a116442488a3115616242fc8b4d115211ec6534ca59412327a644cc8908a6111c3b988a3120e19046524c898bee17e42fd82b11912241443987e90ea2229448c8b4d1322192c23d82b5122a31d441c82711136290a644cc890ee6228c652cc39195532265a6847b194a2f0c430892719123242653ca9d193d329625685c718aa02ec21283330c4a26bc3d187a9031601b407b847713461d5c218843514462d6c19585ef0806006c10d851d0cd215e42c386ca98ab1d943258006969b) (ReplayFast.packedGroup 6 0x2a42678c79313de25522c9c54f0b2508b6116882e963f2c7c46c4cef81661ce2676c6df0d9933ae1818ce592e2285a670c7b50c61337e4a08a0499b715fc4944cd5893e13f257ecafd10e9334e2bf851e99a324b448f864312513326168827c93770e444dd4931813e24c21d8c5eb076217924a1c943142d330629d860e989f192c6274cbf890e2b6265ec487083532de12a8318992b06fc3278322844f18cc113862e991f013c3ba4c8986460c7412c8a2a98db117430f4c698b12317619c8cc898b72fa43bf4c4f84aa0c8a097c12f054d30be343869701b1305e2478199095a270a602c49317cf0ff458a46b1817a32da0d2c6b103492f5622e8c84974b00bc08a43e380320f8a5cdcc37173504c600181308b270f2c1e7853486bf121c31287a313462f6423b83fd095a10bc3d4872708261eb43a7835f1446089c52e816b078e005c26d84d700de19bc37c8353073a19cc38a859b07c9163e2c783910b251e9e12487a696ab2d6c5aa45d5982e2f521f1c5d507c52536327894c87af17541eb488996da22225cdca3b18d92e561938ce495c70f145714b2f8a7a32fa583c3c7189d0f861e083e095a70f1462e49ff878a2c1a499c3c5126527ce4f989fe8a8315045f34a9d92022e5254dc83317350a8e13082a2822301e408849d58a722a6a3c3c53d13a903f607780fc80bb014c02e47818f021e1a51ac5fd180922e638b8c8e912b030c5d2486990a622e2351c8ff10d10cc6011833086b7008c1ad414b8046052a2b9c0f511290a8e0ff82a2845f08bc11b85728563116c5f140b9953a17dc05c890f0bf6246435180ef0bf2249c5698a350562338c4734a358bee28d445780b9121e17ec48c86a315a617e449383fd17f6210c67188e7113624844b2898f165d2fee15a8c2e953b17dc51a88af0d4602e4487809b014a099c15a8842946b2b4c351828d0bee02e448785fb1232033c1fe85f9124e141c54e8843014a28d254ec28d185e0acc44b825b05761ade55286d50d6d28d62498bfa8d4717dc41180b9121e17ec48c85f9124e28d4351855b15392fe628383fd069e0ce42978c5b082d1a8e5fc85f7104628d405c880106621a8a5fcc5f7104628d42fd89190172243c2fc8927153b239c546c34f07fa141c29e83390a361d4c3ad84770e0a19c4219836b082e0314012809b023128d62fb85f9124e17ec48c882308be239c1a7845d124202e448783fd0a0e14f419c851b0ea61d6c23b87050ce22a32351c03513d918762ab861e81db231407640b98d4617dc51a85f7112e17dc3518a9d06ba2fe44118aab01722fcc2278921185e0ad443088af033e18725fcc457017e2fca54ec6a3018617dc4738453084611ec43085891539044608881cc89f300d408e837f09f204624b2c0cf17f118762fb85fb12322b4c2fc85fd0c3a186c22984571046259411d8245192a24aa351c5f710c216242fb884318d22484351848f153b17dc2fc8927153a0ccc212845311ce2f6c6034a9d8a0e2a7428e4c858aae192430f4c6f80a600bc076811a98d317dc2fc89270a0e2aac22780bb17e6282c430892b0b0214e465d4c558cd21d1c25d4c2f946e2aaa603c5070a7a145a5fac541069e22f623b8967117a10ca0bdc60902f50d5e011835697870c6c18e824d0ef12a8e2a0859b1739253e0528a868caf1ed41eec9ef193d03f607980fd192217e466d415b899a195a07ec879051a22aa079c5f700c616f466f80f30c92056c2fe8c851786334c6178cd1090e18943d6874f17061ea439387af0de21e8c36e833915022f3420980fd014a027c2f989af09be2a8c25883dd17ea28dc4a74bf595460acc07a8bf50fa6219442482d1053607f46034bf5851a0b045fa87cb108a08f46034c2f8bf633542568c6f1546253c4c882b301ea30bc1468b3b195e2112617c865109230861688c09942e2c0e5168a229547209c146882a929f1dfc1468c5491ab14f44a747c18a7a30ba3dccc090e951c061ee81a109bd1b0629e85071545056e2fe815b0bf2207228cc43d074732f440c415b80c617dc411880719be202c0798649103620440ad82718bf620620f0c5891009056e283853d058e12b4511834f0f761ee438f870f086a09d429740f399be155c2fb80630c3e2c0c11d85fd0bf217ec61087c114c2056c079801903c220444118819103a202c4038805101e0d3c16381df04ea077429e850704e20e8c227881719c22ba21d1c819103612b421a8c690e5d09c6042880d10260ccc19c833b102e196c22780bb0d06206c21384ad034232220f0c5570bf617e430f8c8519aa2f0c66d827110ca21143bf81e106660ce4668844f0176334c21384ad033e33020f0c5f919b6141c29e85fb19aa0d3c506852b0b4207842c585190eba1d6c362870504260e8c1b441e190ce21b42fc8cdb0a7a17ec66a834f0032168c46a81e10e0207443608589041d1c06380899314b60dac5838cce91ab1ae435e86f3009e12cc20188d514b509c61a780cf04e2338c668844f19a612b421a8ce993261edc3194ce5866e0cec4a94ce38a0e14f419c8c6119c3333428d47c18faa1f3414687c09843228440a828d10dd03ce2ab8cdf0bfa17ec2fc861f0bee018c0ad80f31022208c40c881d1016201c29e8507069e0b1c29787610ec627bc3db8a231036113c40b80f98672146a079cc8519aa)))) (q (q (ReplayFast.packedGroup 6 0x11543a88b5186be1dca4d2c4610ea234b468884ad0c1e2694348c74f0f3502b630380ad0d2227441af89c68d2324943fd88cf11fa2394304891708c20d3c204853d173a16842d186911a4e123c620469190be32bc5c440ad8c0e182405684550d22244c57ac35f12111a4601a84550c0e18241ad8691095a24146898af5058234a411488390332122466082c10f221e743cd89a30de21d3c5a88631060e137c48a859504760f4465a4d1388aa24143588839189b12243128a058f5226746604691806a11543488cc0845302f40da81150352073c14482288d231e443cd89a30e9e281462686911a262cec4d3888a989b02f40da8115035218cc15c81ce940b1e6c3a7879312de1ac4348835f0e2220da348c905134e20e2056c6090c0e03bc2308409018234b46888d31189a0f1425584ad117e237442b87511072021404c8199023e183c3ce87930d5a27bc5028c0706660cdc19d857b084e1b2c23d8691015a0502698cd0310b531363038d2d0c1e18243c889671346313431982b905820a2c446888503b21b02626c6090f221e6c3a7879313de118406086071a5a344462682b912062694098818309b611ec2138d2f86662812688c6b11a22183a696c53b0a92238247bc47712ce10bc2f7863311ee14ba5c4c0bf095a2cec319857305722e24696466d8a8619b2696c1b512060a2c0e7812b055a08161cb8204934b1e2c3e2847b134906d601781b5022934ae57886129a5314dc3078791134615645d484ad15ea2d4448a41cf9206073c145422985ea08a40fc4ba98a6e2ea43074ce18e921d3423b89a3133a10bc31a85230c1d24ce318899f0b4224ca5fec50706722ff428d466d8cda1eda268c4d10609143628685a10d5e3382620c4ad0c4a26bc62087ad031a06843a789bd07a6135a693c84108ae20da692c91708ae2412691c329065622fc256842e9a4320f41a788309a3f005c00d84349a3b2c643094d1b81661d9268cc4ad1553066455443638b2a08ec1b14d118f221e4c4d1896f142e344268bc5491139281e1e18a069a2b005c00d8ae90fd5344e41c8b3b1051344642b8b3b108d2c164d18b3a95030ce44f78957160a2a02687c18d09b53436059876a9a17089c155862e82a704b40a94b8981ba291a2b1cb890ac534260f4828a99eb0fcc57f4cef838206bc02f4c8981be046262bc44b0c3d30ae002880e9787045c08e80e3005e017a120c2c304820c0a58fc63d0c7e2472579c2b914cb1654253863a94c315845d04a3d88f6123c21180bf108128ae2a785af0a6927c62a2854911c5073e0f2805e80eb05540ab817500ea073a4c2c4410a0525f61cd8005065d24f62d7854d0bc5240e00f8021051523fe3c3891a91f71934320892091ef0764479c2b90515019e0338af291df019c64448eb80ce299246cc067178522d603389f08ef3019c3bc48a180ce2982002c067000904c6033813085cb019c172407d80ce01f2437c0671479214e0338a2a8e13019c384425180ce094240ac06713091f86033897c85c3019c170478980ce1e2202fc06700bd1cf6033893c8103121c1ca407b80f602040fc47398aaa187a1cfc4db073e1372347c9250aae248a2e9c28f05760c0a2c9c1a104920c2a1e6c2911549019e03383cd14d223fa27ec1f70239125e3d48439933a2b721e6c5f9079a23da1efc6dd0de225bc14e830302ba189423587a6879f151461543cd9922019a1e5c34f085d0f262c184950c5102be000868f015d05ee0bd828a877f06dc18c4395867215fc1c9cc5708250c4e233862480cf23ec03383cf079233d418988a10c96155c2f1438d818a10d2189c06711f6155c03388fb079e0f2467a85e30c7a240c32488f310a6285c3d189a3062617ec477431394460b1c2fe886e80cf23fc67a88fb07920f3c58f85e700ce2054189829319dd0c4e0338815079e0f2467a88fb163e179c47f831311e633bc11d819f14250c4e0338815079e0f2467a88fb163e178c2f3823b11fe22d43f083bf0c9e190c450890310a6184c27e8acd14261e443ce87930322066c0c4847713461bc44b78303105e188c34f82c910de16344de866909021cf43bb84cd11d6125c304844d071211a423388ef11b218bc217834f0b49019e1e783c919ea23ec58f85e30bce23fc189864f0c862284481838d08a2111422d88ef11b223ac1e783c919ea23ec2f3823b10a6019c147886f0726341c47b4067916a1f841df8613159a284c3c8879d0f261e6c248848113461bc44b7870516ba0c0c417869f059221bc4de806700de0e4c47b834f0a860db21c9c1e90b250e36450823b07960f341c688ef08720394437828f09f90e36450823b07260e541c684fd051e21bc2e983df0e72026c0608c0511d51ce60fa811901ba1ce22e9c1b9017a07d408e44fd87920f345668a1308f6060c27e4313879e0f2467a88fb163e178c2f388ff062621bc2e98cef84aa22822e9c85311e608ec45a87e1077e0a3c2e98612862733bc18986030ca933be67782669a0f162450b87a91a0b1d5c6034d039286183a58fc8ff11f6153c2ac88f7163e1e4c4b78a1710a5340619c8a049993096c6644cff885a14ba67ec0c317a131962568a2318ca136a67dc33913f2185250ac507069e28543c34cf9848626f267bc2930322284a67ac395071a1642679c6f3047a090c3414a918a76) (q (ReplayFast.packedGroup 6 0x17ec243835f001e18943f588bf11da237436487a30f521eac3d684b10dba268c393874f0c621c041258839056617e442b80f51226096c14e899f0b4224cc14d8b7315c617542c68335075607fc044800b0cb5092e24386250f46268c31887ad0e9e1ea43ab87af0de212c41af88ed117e1fac0cc830709be0874571824b0afa159419c851c8d2702841af85fb10e5021e07d80a10caa021c456848706be189445287a9133a183c68b84491615021e1af8b97010e1a4c5db8d4f122d2ede01a835f01de003c1478d488d27121c1af87cd0d1a21cc34986c8972f0d7c0438449138e353c439408781de2e5c24386250f46268c16386310b2a18cc3d4872717021eb43a787af0de2021c0cc8d57060e137c3fd88e510be08ec038824507a20f4c49489330bd6153c4924087890e18943d189a3058e18cc25587ad0e9e343c5ad87a90e4e1b741af800f051e1fec472885f10821c04159857304b60a6c14e81fd0406021a5cbc4870c4a1ea44ce887b14e621aa377c7810f5103ee37785fb01f5021e2ea8b7301122e5a007c4870c4a1eb43a78d0f0f521c9c5c082c70f46268c31886350f5e1bc44b18d3b105e351c10e80870d0617cc5ef8ab9001e104a3c0c7570e4e304c20946ef86be277c3a840fb814219546a180fb0dde2edc1638781171d2ede3778bb71aa1319e06f876a976f319c377c7cd10ca172c4138aa91a7a1a4e2538d4081f71a4c6aa80fb115a0d8c44e844906be22921b1cd530e2103ee07d84491aa103ee16381990912355c472885f0dde1c4449487a30f5e1ea419c858913461bc45db80fb0c620c1c29b83629aaf0a3c5d94d5590ca21ec69e84490e2221ac6a9c7a91a9b267453946939a9a354c45684871092162465f8b210c4215243d1889d19261a4a6a9cd4d18ce35466a7835f122d319e63388411a9f0a3c5d64c6798ce0a3c3924c6788560b1c0778bad0ff6217c3b584870162162450b8ceb0ae630b43d187a90486096c0c68c6713461c9c0434d4d90f621142c4835f197e21cc2a4844910d5352e1fd80550b7601ea3f8c5470b020f6c3f84b0b806a14dc4f6853b161535263b582651911021e13e808704fd343e2588d0e9a8f0684184807109bd35164ef87729a87277c3b24a818a92183c540879294e7152430747259a1a099a377c2450e4a1bbc1834697946e1daa043c635010e105434b8a72810f18d404380d70d2f1a5c34382250c6118d61e383c50c6935063bf879f8166037c08c80350f3d25864b086129a7f27bc28f4acf895a2b3a021c3b7008534e60cc83049987184c613c79312de285c42243d987c21694155877707b219a25c7c199091e25d2268c2c70f3a1bc456684d1171d29ce1fe840101ad1b266618a72849701c40278c270d92092a058c0b11a7134f668c88729a77005c00c82829a73037c5234d378752147a63fc06f034928360368a0c98671aec0f14c0b8c26302c3c84af98672213a349c44911491a3643d8bad10e102ae16382c110c502860508d290155044634f862518fe1a0a055c0ad121e17f40568921014224b4055884309121a4c01a811111ce1a342a1860f0f221e4c23b89570c1224641fe834f082a2ba404d8af88d2702b40508d34815709a4077813b0c1224642438d35006a239c055868d8c0e249a055c3fd0a860d3c30787910f2611dc4ab8433085e1054209816d010e003c61980ab0d1a1a4a69acd11155534ce1228a12815b17f40564d299a4e344468940ad8c0e02b445688a7115234a401a889d189a18244524d29815a02845a8cd110ec902b60508b511a4e181c0564d27806a0dae0608bf2815b2d4401780a1015a02cc06e8099022e099c0b98149039902b63048035004a0dac3b587510e8a12b429d8c4101590dae48f891b120e237c488853b069e0ce4307836b1a431c0c3cc4b51814234446898b509a371e443074d138182046400f832f08492d460508d110c121db46898d1116a1269e29d853d11c902b625688e511b6183c3c8879b13461d3c59d89a7110a1ac40564d138ea2344605980dd023131062a1834f18813386348860e815b20c46908543015932d600e8118975315645d4499b9336183a657c99b0a5d313629d834f095a310630780ad0f210e3655189b8815b11dc1c680ac97530fcc1bf4b8990ae213c551885c941b01c426e49a587a2137a23ec4ab08f90cde35a86e0814317f405040f98a0e14f407c422981662aaa050c0a10452037455542298142248430389270c1224b419b8455121e00d41148c4d108508a63588229090e14dc2bdc7a50c490cde49689191242240446988e70a860d3c43085070c1e1e443c9847712ce27bc56f86c10a56146c4aa8225066e16042bd86f311ef1dbc2d340a18bfa0282479c5070a7a0ce450686c091ab0d7c451466d8a0e14f419c866584da146a0e7c0dd0ed902860508607123e246c0d4c859021b14ec68140d5860a0c0c036823d034902b64d188f6814302b405080dd0ec9028605688ad0c0e22a430488a5095a043468d845511460ff401a84ad04d203bc08a8183035220ac24484db0e921d2c3a68ce108ee255c4ce8a5d082a184c0b580a1052a035433286da835300d408a81b50d6206a40e7822905722ea2086c8a5115a22742a1834f0cda183c3c8896711aa07644798632815b181c056801f01ca0374086876b134a) (ReplayFast.packedGroup 6 0x29123ebc4930c4a1ea4393809b0166286c304875085530d9c16382c11012201c15482b31006124c31287a90eae1f5c410858912aa2346303881c8faf0b04404836705520acc40184930c4a1ea43ab80f300c6207c46688108f7311c4200812885530b0440482c7100e0bec15c85fd1042285c2c487af0f521b143ab820f12aa07ec40e82a903d205ea1b3c2c706ce201442282c1108e0ae400482b3104a124c31287a90e4e26742fe885f0c12215c1fe84130c1e0ccc29b874301ba2be4684893708b600d45f14367900a08464ef874280831b7c4b78afc8013002442c8ce50c560be400483670016206c3dc88d116460acc447813b10b2230c3f788f106062d9411e82430cd21d1c3b68085142e16243d187af0f52268c36287570c6618c40208bcd0f02147425c84910aca27fa020c7ef11e20d0c19e87d7008207fc10848d185820b1c4478875056620ec24980a50c4a1ea43938a1b0c1224423dcc81b0526247c03180f311be216448e85850c4617e43d4875711fd0d9e3dc8367001218ac17c800b103623444608b2291a3206c149891f01e62e1c48e819117d51ee61b380090c560be4005881b058e21d42fe891f0cf70a4c1e9c9430c250d9e004885884e3066c34140d991a22102004c62b05f210241b3800b001200b61af82708013002431582f90812003c1b34017802e30ba007c2f90bfa03f2004c62b05f210241b3800b001e0b1c5e9862b05f210241b3800f090e067c3dc84df001201c44cb400998f612b4243819f09be2db416582c9058e305c31287af0f5219d43628727002a2e044988b3f0d0619ec34a80d91512041c05280a7187600b41e98ae3001215f41008210982f31ec2568c138bf6215a4cbc62512e2197a007c62b05f2002c4bc835f1032003c30488068d1b086410e89968cfb17ac2f685950aea1c74318436780161a3433e82c705fa0d9c149887b090e28d44d7467d9826305c0cf829311fa233c3fd848713862fac31284b10f5e1eb4378874f060e08f4121867c982f002c410828f06cf0d7c1b388069827304c149885e9827002c402468d8016305c1638c13033e121c5d689af146a1a3260bc97918272eb4410471d945a188233ec6690e3a121c23e84df0cfa26f41f2857913d70ce4377c6ef0c4119f62c3867d13d530160fd820e970f2e1c1334bb7907202dc3a84b93816e001a004c00900812dbe096876a8cfb0e741d0878086cf182440c406b8836137c084806b16de0d9c1f2802d0cfa1c725a3c69f19f12c8e41d8b3912eb124c4ba4abd87fe10040934abb867a106a557c3fd13052aa63338746874b12ac31940a1874a34da005c00b0142297e05c892c92672fb46798c628143002c49088af014221f448088d30ffe0a3c52f848b08fe184c3ce87930de225bc59a8c631266218252fc00b115e028443e828f0c261e4c4b78aae926708f4479c28f17da1a7c67c8c628a4f162443044d193be2aaa069c243147d002e050800b114e034c0608bb70a4e247c22b85f9010e13442114527922221d4163828f1a3a18cc31884b70966149a3dec5891859149e14782c70c262b343ce87930de225bc41783050c4601b410e83a90ac22e4a069c00b114e028443a82c7120e1ef448f85fb12220ff449987a30f5e1ea44b189a30de21c9c3198631096612dc06985f912360d6c521899f123a155c2938a5f1076124c48383fd082623cc1998aba94bf1ac4447825b0d91149e2d083fd058e1fbc46188f1105e0c14293806d09261a0c4de8a3d067f0cfc0548418947b2f7c52f40d390ea241c49987a308be034c4798a3c9267285c42c48f391be0d3c483887508ee2ba413a88f281a724cc0698a3d8bf2246a499c2c70fde23c407786e90f4620bc18286250c46124c41d88590d620354105888f16ba096c591829a81a7117c46f834f07fa0b1c3f788c311e2258c23b89a315d218c44cf80d301a2149c2498c0512ea02a40ca8a5f04ba1f5a293c2c70fde23c4077883b10b21ac406a888f0dd6096c66485270d5d1ef6483828f058e1fbc47880ef0c262ecc3c8879d13461bc4318882f060a01b410e8b5d03491b262838982810f277c3b6400b8142002c043886501822edc45286c9084611ec3de44d186b613445f947bd895a03044d7818315791b2622b8455115a22744998a2305a221fc35883631055021e00580a101822edc04384570bf20d6c27cc26717e6108c268ca3b006a156c27c814d0239021e5548087058e134448b8a23147a29c2043c40908aa0b1c043828f11fa233c69288e5095a305c51186c910821ef43da87bb091611fc35886d50dc625bc38f857310be188c12d85630d3e0a6c142843518d6087c0e8834f1865021e1638b8f010e34944208a230d621ef43da857310be1bc4371896f04b625ea57ecb470c452aa6060887b10e62aa425684550846330c23d86c8955321ec439886b095a2aa441386b1015624cc57e4bb7818210fc212842316160ecc133814d094611d43cf8b979a4e344a3cfc0030f3d2dce420828f12c12c2e0608abd9a4e0472499cd4d0f6d1c0601a855b157a0dfc1a38d4a81f700d42ad80fa8017002c45180a110e20b1c268890d0bf62414349ccb114451346147808789a2184a005c08700160d7c2eac5fb1149002e043800b0497156c01a845f01f70cc44f6400b810e03ec0778693058e))) (q (q (ReplayFast.packedGroup 6 0x152467d49fb8aa627ea19dcd3b1479004619d801087b30f1c1ec4a159a5227b2503c3c118fd0cb61968a98940b14f450a49fb88922ca2477c64511dd006e00d8a068f0700cc5d445cb856a172a361c1c11749194e15a8c1c8b3f19346364411832a0c2a1eac45b0d8504fe07d813f1252003c107c61318be1e4a09fc00f027e1e0c309879d0f261e444d186530c6625bc5c286310b32167c37882490b9227ec2a2800f0c261e7433a879312ae1e444d18b5b0c6625bc5c286310b32167c37882490612029c04f89ef12c6274c2088d3b0b3e15fc1ea8b0f0902083a208c8670f9615fc587848108222a6428a49fb8f8e212c4ff860910ad0c265b08b5f168109260cd824906111e0e00786530b9203ec42f4653827e1e0c32948b39426066c6294783801e184c3c9896f170a2d2c3c889a316b60b2c1648acd0902184c3c9896f0aee1f1c4258b7d0f4e066c5094653858e03ec43d86071922249209fc13f001e03ec3298545001e03ec32986110f22268c31886110f3a1bc43c189468ca7217c2e4c24519d504fe31580fb05f2194c16385c9027d1b0e01a8be28b93003c00486130f221e743c989a30de225bc5a58bd3159a188c23d86c30b7e1724317830b094e060c27f880508b6181c57b46c3801e2b2209fc2c7058203ec00788210ae621ec304891707fa1c94159885f108209142c284931362124c58a813f0d8509c65318a4e81f703ec45985fd04e2003c2fc87e911ea1fcc49ac87710b61a362c4868d031230b2459c0fb0bfa17ec28382710012003c50589fb01b224d4502883111ba0ff435b825b01ea0acc4594a058cda338c42b49fb858e24d6591886a84e300245ea85f914162074408866d1009083e2cc8b070de6032c35c893504fd054e0c4827081f703ec0a9885d142e1e8c4b184771346083c2fc8922841f003c2fd85fd122a21e406782c705062ba4294863082a7003c17c8c910bf217f465688770afe08b207dc00f00121024107845901f617e440f880502a62072107c60d0bf227ec10788e293f70be46488cad0afe28944fd4153848a054a4fdc22d10ed25c647683fd07860f1c1e289948d1b033c1638ceb142e1a3412187a30cde258c35d8aa5126b0a0c12e81e2925f089415542ff8322029417f898682c7058c0d2481583122dea3c1c5c30605199e14d81d183a2078a1eac327065a145217fc9fb020503660c88974810b25c44c34011807a00a40088b3c801f003c0a58293051a21ec303814b0526003c06c808510bd0aa65f4876a810b052c149800f124a285c3d189a30f521d5c2c48507051a21ec47e87fb119e099c3b5851d010a0cf41a18609122e0ff455886b510820acc2b982c104c218c431986670b4212cc36540d98296003c149828d10f6182448b83fd15620362007c00f0295083e57e8922829700e40a582a905fe2b8c1ea828f05f224bc004820f1626116c2a9803517c621044c387af0de21e0c686811c8f07060c40a830703ce1e0a107c3d506721994290828f119e217c50b85890f461ebc3d48bcd13461b143ab87810c621474248850905562e84111820e8ccb151c50243d5926a19942a7800917b62c4c22d803507160ac41aa833307aa0ff45f18a09104d2f8e0dc80bd02392f6e43d8549184e183a49ac87b0b7a24d4307879312de2f4e5a5884495c717e415442ff900e0a3c2fc88208553052c57182a905fe2e1e43b828f12491f5e1ad838a8ccb24a4147887885ff2e1c589803500121f5c332828f1252141c2ac82b110be0ccc50b858905fd199601a887b10f21564283853b056221141998664970f2c8c1478b3f8cda217a591c66d10892c4e435828f11c90f5648b828f10e50aa6571803900122f5422e8409055203ec47087d711c50aa60048bd50bf60aa45898923118e23d43f982f9195a0f52589c00908ba2a3257ec66d10b90aa65ea82a912252b8e0a58807103a0a3c41080f30fae207a2e7c2450b9d0aa63eb891482970aa40a58a45948a181c0048a250c1223841ad845b006a0e2c544c9371246183c3c9896f1696216a522ca250c0e15246984a258bfa181c4924a0989262ebc4c34a05867215fc5ed8cd293a7290c58c853e93571d0c003858112a9265e4ef89b8829717f415480090fae052c14b8521001228144c386db08b600d4688800707160d6c0728a250f891b6e50b884e871715644e9429791ca116c01a8d110ed5052e0a585430c1e1e4c4f78d00829717f415482690072002414b86db0296285c42f414b91fa233c290835d02961e8c3d489a30eae18cc3188787094e16842c38997071612cc48b4997888a2c4a3ebc5390fad23fe1fe83ca8faf15fc5f846d98a8a183c3c989ef11990d9e02f82370bd50aa615488d085f70ce428f42a98bfa208429d860f19321e4a136c4810c49075629e8bf882a7166c29c89aa80730d9c17d82c700120aa413680ab0f9621b4433877f010a02cc50b85890f5e1b0c3628039041e075441382b30372054a0eac2cb0592124c01e803f00762cfc32e850b040207544de83ff131909b6154826d04ce277c05e87d70f8909b6154836705f60b2c16482c705820ae400482f90bfa181c36c826d0566043444842ef8b1228244aa426d84ca0adc136890311fe037414582ef03de205408a48ff8e8a16244aa46d98ae60a5c35887fb11fa210436c86870076) (ReplayFast.packedGroup 6 0x3ec43d82c70f7a17243198183032224a4253884107de335207dc0ab142e1ea43ab8589013e0c1c226867d0c0e24942838265136e147206cc0ab00820a3443d809f060e11343038609124a0d6c2838c9110be24a42c48a1707de15643d483770eae0ccc28e409f8156243400480ab121a027c094842b015624340208605124a141c00780d9108208b42b9885f001e02ac47e87fb119e010450b8ceb047a1ebc37883050d96054c24083ff01f508b61598696825302ac163860910f5027e055800f122e0ff402084cd15ee23f43fd88cf1562210434b82b30ae6217c1608a1719d608f43d187af0f52090c36e89a30de219d43938633060a2d9425981530cd21a943a38777045a049c1318931013e04a42868491061108b61fe829f0546080c61d8b6881f72c544c68261187502ae2fd85f901f608b418385fd008203bc03180aa845b17f407d8307008203bc031822d141626443bf80070e860b1c2e440fb81f61a3448446db895a2302346c5fd01f621c44828307008203bc031868d182a1baa346c3071416324436d4271868e25f2116c5fb0d1a17f411682708d1b0c1c02080ef00c617ec116804101f6241448387410ae60acc68c8836852f0fbc3c18a20845b0a5c116830708b20be4346422d860e282c46482b312ba26cc41f8589048a08b42fe882692bb01041838a0b119206444ae885d0afe30b45a2495d860e282c464895d0f7a331a4aec8c9126b0914672830a852f232449a857305820c1c50580fb052e242a49ac95d126a26ce1598824926b2574464804110aa24d416380d892bb2324020893501f60acc3de8191106d24d62fe80fb10e12326183804101de018a3a0c2c10e81230633f8ce918351f5e0618b6f02a91ec651b87728e831ec459d46eb81f6241a36dc0fb12151b2e4bc8305060606240cd823d0d0e19a43a08667097228ba35fc6230c4a0ea42338a608ccf16342be86ca871312041ff8b14860f0c1c0208389123e067c333868f90f60a343de885e8d1b26cc15b467d93221daa1c4c30711ca199c43d84cd10be0b1c020828d11fa1fec50b87bd0b9233ac3d18189033608f44d1804f0d0e18cc31887750e82341c34685a5071212e2336c0bb0ed5199e18388e510be162450b87a90eae301c51245198c12245a1f3c6730e2a0f9a1d1c0cf12c611dc1d144b585f203f21eac9ff0c5d0e8e63c8aa4867f26443e243078bf617f41838041067e0be407e85f90fe623d449a8912867f010419f827185f2010407e80ab874602ac59c819f1182244443a82b310b2033c2b98271142d02ae05582f901fa12d460683d481570b1c055882709f30acc54a44b590e61ef442b43a385f203f40c883a31a320f5643a87bd10b10e8e4398911058e2e3a19fcc91089e0cfc64288e2867f113c648833f0322113c64283d4867f324417c80fd190a141c29e833f0746245443c88cb0fee00a401580cf069e0b1c61686d1060a161c2bc81dd03be1ba423b84b4895f03bc07943d5936620fa1d1c879122a0b1c067895c867f0f1c1e288ed17ee21b2183c0fb11b617e448485070a7a310c42a42978b922152113c0b50ed5078622d80350c12181c3eb40ad9346089a020c1e100820a5c48680ad10f60b1c31582f900161144060842308f60cec08e8625030613d427987a30f5e268c3788631060e165411d833f125219f42f485370a9e1a3c2ba850719750cfe5f5885e852f078414b82f908ae030419884f8867700d45f9433794162fca14bc04103c218ac17c800b17aa17e4257890a83c302b402088171042078440382c7052e207c64285fb0746206a14bc5f9192220720f0c807058e113c28c881a815b010431582f903c217f44868d2908a202b20f0c5fd1041065605e816581661f120a2c041028a002409f85210c120d6c0b2853b001e18443c989ef12de340436d416588b6156450a41458082003c29d81e1128d04a631886330b4a0e242b3856509720a6c1fe83368163096c4b186dd1346332414d8631044a159c33385a50d7e1dda020c0b10ae603ec14b887b04b623f43fd8009099a003c0b28129028a217c2c48ceb142e30b4121823d00821e8c0d286eb0dba05720a2c25b001e2bdc4ba8987030e06543d187af12c61b744d186f119920a6c318882f04322322094c0fb052e21ec410800902ca0cec420885f07aa0cfa058c0fb052e21ec0b2829901f623f446787fb0012133400780b10a4204a442f858919d6285c6168243047a1e8c0d289a316b904a600484cd001e2bdc4ba8493130e061c0ca87a30f5e1ea44d186f10d5a1c9c3188633105e0874343804f0d061d0435387750b4a0e242b284b907fa263412f8bdf025202a420c800d028902c607d882115ee24a4004892506762104058835b10be19b4472803508b60e2a058c0b10ed50cee07d88fd119e1fec4108009001e25d42498987030e06543d187a912c6268c39386310c66267c2d084a70676245c2228b238f3e1daa19fc66d11c90cee34183fd06760cfc4ff42978c0e03ec492882100122cfc14b4165858215cc07d882102ca2104159872482cb03ec163887b1042182448b800907fa0a5c19c8a08802f0594046801695fb2dc44404af78b7a04fa333c25b0cce3322571c9a3159305a43194163860a0c0c0368162953308f45a340118146004250ac0351429298e29e8bfc947b)) (q (ReplayFast.packedGroup 6 0x92604284a084632e4c133421d8d2e21020d6c4bb0e7e30ec5b5412b843a10ac04281e10256184c3c8879d0f2611dc378896f1a2a0c14181826d0312066c0cf812f825e219c43684b5108904be21584771a2a258c06783a316560a0c1e184bb04321e82095c21d07fa021447e88cf0ff621ec095825b154a1adc36689630dbe25bc374829b04da1894182830316ca085c2b48491033626f2095c50d123e1fec46788fd03c215cc118812b165633443218cdb0c46143404287af025e1bc4124412b90821ff41188b2b094e04ac178886f0e7a217c03084a7099a1fec46788fd025e188c312858508f625b4494412f819e02140f087a30f5e258c3788aa505060c14181825d031208640a9866918761d1c1c484ba82570a9c152812f025606b2118c7fb119e23f404287370e5e1bc44b783050606062425a885e835b1ff431d85ff0ae208c435185b9035a017a078c25b010a184c3c8879d0f26258c36e86f112ae09fc13e8a93060a0c0c06380f10432054c352829d024e2af423584148a1b02144bc44a1833e258210ec21d010a12840c486010fd623b445f89170c261e743c986f112de0c0c25ac17b04da2a62250c3050dda2674309868e893701a433c430987fe1052183c3c505610bfe54182fd980223fa0e9cc3b17be074c357420d91da083215ec0cf1665098623d8acc835b1cf4250896c810b02140f08261052606b444b82bd057e184c0f088d312021ffc3ce87930de225bc1368625092206f443042db8526184a158c3c3184623b20d6c60304c20a4c0d682b105762eb443a42b1835a09841498085175a223a0d6c2610526180430987910f3a1e4c23b86f112de34540d682bd057e0aec136862516e221b42488845037b0a4c34f8a99172226f20d6c2610c020a4c309879108ee021415c8863111a033c17f82b110522cac25386430c7617fc2d985ab1122126c630888516ea06b40de8ae685630214449886305860b1414986130f2625bc44088870f9e211c1368577170a09144de819b147d098613081e114bd0986042857305760a8c301887a809322840244085810a098447e82a383c202e2130c2610109098e0cf8b6d141e1d32130c1e112020f0c1e28293012a180447640959a56308a042c1e10546218415c808503220a8c04a82610c06209a130c9b304c102561518095010a0bf40cf819b0312078416186130f221e4c23b896f04da098c2158b2b1a2a3152131c1e104c50a8e04a808505fa0f4a106c8bf0fd626f20bdc4910c59025604282b903c2064431a408581de078415c80850526059c04a84a902f5081638d86a682f7180c28c4095962e172415382a504ce05ec04a820482cf0a4c14684b510f5021618480a509262f9c184808506120c1c14c81e10436059c15882ff02d60b6a0b3c3070436090c18484930532078415181670a1a05ac17f41678436124c05287af0d5a05040a38167041a1a0c35287b919411a3e30089168d1b12445da43098612078415c86358b9202e4154c2a910811436136850d0c5b163431445c98566210c2fb884083a7074c1404519923217ec496450d84861a7c54e850d153217dc3fd450d8bee233a184c3d3060d0ac616286130f221e743c984770cea25bc00a826d0d3e2b1c12186690e8e0784243849109762a7454c8b2b05610c1e14c81e106120c1c43085f710bd0216042830a860f0a4c183821b14250c1e14982ff02d6124c0f0830705b625cc18542db8926029416d86e5176a1a7400a810900d21a1a183c293014a0b14183430993662f1a183ca3f0c261e743c9867512ae25bc00a810916ce09b4034893f170a1e9a158c601117d0a8e3ff86010fd5098e430821d8c02215a0f0c0410526184c3ce86f1043a078402082930c261e444d18b5b05821f3c4408acd0902124413182cb00820a4c309879312de1a7c54c88b284c70784160884683c3010414986130f3a1bc40f0821d860a0624181806d0f22268c3c9896f159a188c3188481092208742b08a1716f907860f0867b008107860f089b305722094130cbe90e85078602082931765035613081ff0535012601980828073051442a814503c21f9c47488170072098c2668a170f461ebc3d489a30de22674319830702c6012406a41e1828a205c01c8263027621540208a170f461ebc3d489a30de226743198631094e1654151830703c233ac18283ef0ab200d411d81830562179c58d83b512a10c1e020828f10e229cc46d845b006a34443b942a38082052e534890a828b051401c814b04c60c1c26680410296184c3c8879d12c6268c3788d3b0c6a18cc31882a3060505160a280410296330a183cbb3008108b60598006828b051411642a3843a058a0a2c14514890a7e001880e807300e4131c62b05f2002c0048816845b0514468421196b61bcc5b18d0a807300e4163822d108a08b442a82c1100a05141088607112108460208211176626ca116c3d30081078646d81298b1203ee2a4894681b322341598838807301041638039102e21c43048607120a24242838c910a76242c0f088db069e3104307862d181e1e4204fc27d04fe077c0ee8ab4808302ac02080d9123e067c34780ab10be02ac06c891f142e1e8c4d1809f1446146204fc0ab01b2247c04f82c10ae613e44208d190a310366055885f01b202ac183809f089a010450b87a31346) (ReplayFast.packedGroup 6 0x185e2ca85f7121e32c431845d7876231c42f5832116020fda2bbca3b08ae0daa0b5c28104fa05ac06b43c981762fca120c24107921044162866a882315dc52c83c9137a1e9c20845d58552216a28cc2450c2e1e542eb439b87360014197842080eb01d428c44b58baa12d2338c4930c421eb40528671083512d62fd88a50e36227445585570c3e0cdc2fe85f9101603cc05c88651152033c1a78ce31146113c45384ad0d2e1cdc23b86d50e92293c43f84b5189220aa38dc8ab0aae187c3e9889f1132282c5138453114e202c07988a3173617f40ce8864886f10dc1ab46eb8e9a26622b8c0cf08ee0e8c45e8af30869074e2b8865e833b121c25683fd0db6033c3988b2b05b20b5c0ce87370e5e1a0c36a89571572029c0e946e9856620aa2eac6e9109230dc45c8b31142e1eb43a783371016123c0c989990ba91ba643f85fd117230dc19b880b0baa219407e8bba8dcb2fbc31343378dd2228c06084570dd61b9419b88aa8dcb1bac37488a30afe1b92374c6e90dd717dc00546e98bf622942fc88a908ba2a34648889d141622aa372c5f91152117431187a90eae0304212833313ad1b2e2c286268d7f15e431046b7912a20da353c3f30bd51a7616085c38f221e743c989a30de225bc31986310606188c2e186be8d2f12b421a4159856a030c0ac42d585aa2b2414e46778b1227aa335ca5906060c140c387a686170664185465f814a2592169c5450c21088e169829b044618c22dcc38f0b4f0e642c8459381b602cc08a449b93fa2a0a1efc48f0af50b6e2478ac705b503b607681188657007c65a431390ea0a3c45342a999be184a10bc6110f221e741ef8792841718444a387910f3a1b74378829b02ba0c0c10b820b127d04be0608451023904460e18cef0015034e1e38c8f0b4d005603a812f002a211443a84a11422184c32f823d0486067c43687cb10ce1e4c3cd896f0e9e034c088886281a70ae443687cb0c560a64535816f12fe209c1598c5a802b01d409786010c261e4c4b7879d0de2005406987c71096214442c82a916ed034e309879d0cea1bc400a87c710a2215c42c80cf033e1a9a00ac6130f3a1bc4194879312de1e4423b868f01a600541894329858a2de200ac6130f361d3c3ce86750f2211dc0cf8b6d002a126c194832b127222fa189c8c30fde2444067831281a7066c06943138d2e0f0c1e28434825f01d42c986010cd604bc34e83130b7221e2189c19b0312064433b86b70c261e443ce879308ee1bc44b7868f09f20c4a34ec69d1a6621e234ec6130f221e743c984770de225bc347830b060a091412182c50fee232c47c869d12291ade2dc88928cd716f403a866b0f8e21444228857019e184c3c8879d12c61bc433a86a703060644412849f0d6e211c12d82bb07991ade06182b315ca1d0a353c107147e0c1403482c3058a24fa33bc25b057619da34ec0cf0d2f19a431286230cce100c23384308d1f0b0c11e830286271a7c189858d0c4519ae1e98074862720e454d80cf08060c4c218411196ca04422c9c59300e916e6309879312de2d2a2c9c08507a6215224dc19f147e184c121879d0f261bc44b786c716ed12160c88960887b26443a140758c0601d214bc1e9145501d631580b900e909de483843d122101d603a885f108209dc0c8893484ef0a5c43d807510be09dc4208589091e18a43d786f1032226c411e88fd17da19d41c5868f019e259408380a309350e2e2c4848f0f8109de43d8277052f17fc49242779082164c3158cd1123e24a4042890d05f203bc290827711ca0fbc226860106b60a5c1c5849903ea220a13bc5070b1214f4008868f04ee0d3c24245939252153c2ac892511ca1a3c29b834f0a0e004413b8589090b0e8c3a98c0684ef12143158cd10322233c47e87fb05720b0c162868f069e1b4413b81dd0b2600ac083869b08ee22f453284348b2719bc32e840519b101d630185f700e90aa632f85930d8d01d62dc885f10f60214486819f099a03bc03a8573057633941824075818604ec17c82b30ed60aa40968099057201d42c4830508f630fa2dcc6350b7102462c4825b0a7a141c13f86cd0dbe27bc4b786af05360a7428a8627012211a42e4c20303fe2e522dcc87b10be16e42b9825b0576121413f86cd12c61b7c4b786e912f516e6042891f121a127c2dc818305661f5a2dcc5b90ae6172431ac62b01711726042890d10f6247c15d825b093e0c14374896301862a9448b843b084516e604284b5856628dc54a8772890b033c34742a384b60f320f0c61512d60f3206ccaa90975021606c81e1010a0a4c49680ef01e6018c47386651255021606c81e10546234c48087ff010a184c242879d0f260624378896f060612d443042a383c20364151892c8ae31a744ab846f814a2f5a06cc46f01b115a62a4866a8a1b25043c34485810a258206cc0d9032202144ba40d981b211be30181668493121455d41ad8c862c72095c64307de130c4c240d98bee04ac30180d882d330ec5a9412f9596217206cc169049202140f080d90856184c3c8879d0f2611dc378896f1a2a0c14181826d0312066c09740d98c020362078c9770c4503663f588ed10e603c406c4169810a078447e88cf0ff6210443d82b30ae6217c12d89790d1e0ff45e48aa50d9a1b7c4ab829b053a080c0ff846f02d206b2095c6030255))))) (q (q (q (ReplayFast.packedGroup 6 0x249409587e882d314dc634412b984202e2055c06b056a20f4053881d10b60abc448800910ee1c443d6874f0f46268c36e848f0b7a096c47a88c70fea1fcc2bd85370156249c1688ca3053618cc1118631040612ac2d283d90eee137c0cb8668815709543c48645130229b4190805f0306269452b40a780d60ad441e800910ee029c492829115aa02ac48d41058c9e140c1fa88530bb20c82055c00910ee029c49282910b7a01ac157889110b61fd405580b1124e04ac08240b185a202c43d18a16825704ac38481ac820b04a447040ab80d6216c2c4864f014e2494004887705220abc448825b056a20f41ad8913019e335c48480ab020a238458487910f3a258c33a83cd02060ae40c184d4820b11341f786230f5e1ea433a899d020a1854012853706fd02ae489858919ae2424148825b11ea1fcc04d80ab11c205a40e5c47b146505a622684228157028c04e85890a922c243c887930dba27bc4b78627092a120c09e832d0542172428a40a780d60ad441e800910ee12bc32585570c3e17ec055889b08a6246c32f890880d705a449180a7124a01ac3f4891b10b6099c04d87d71212226c470849b119905a60b480a7124a01ac48d8a0b11c21fa442d8009067216242fb826701362a0c39489590a3e14dc3d0406b90b6029c492806b0572072c2fb8926839730243f240a7814e05a63eb8908814f002443b884d0522072c41e80a7126e095464a891b11022c82053c84d001221dc148806b0c2a1e4c4ab89ef0432029c206840b11022c92053c48109220a4430a879312ae1e444b182b911ea231c3f981690d5e09fc2858509018e254c1a180a7082d05a614886150f22258c4d1879312ae121c24083170572231c3f9825d04be096c0b488910d720b8c4938631044a078a18bc2910572231c3f9828304fa032c06380cf04ba096c0b488910e7e0b8c25c8633124d08660048877109a0a4430a879313de1e444b181cb107a01ac15c831701362bec10c828304fa031412d894911221624523874284330a4430a879312ae104c18b80a712de1e444d182b9118e1fcc10c8927146618c435f857f0a2208942d286af17be1dba10cc339067a0a4430a87990e261e444b18793057223d446387f505c60bac42988910ef2018412d8a93174623bc357827f156a248c443851104320f8a18bc2910c2a1e4c4ab879112c60ae446389e1082a106c48985f307fe0cf413e83170c02249a18bc79312de1e444d18a330c621afc2bf892e839721340528493001221dc148806b03961fd429b89370a92095447083171236193c34c8323046e1f8218bcb210c26144c4ee41cb928a261a035c7d71212225c3fa87d1103a01ac18b806711b206cc41e81cb124a17dc32441cb8fea225c035831711b220f43eb890900ce06cc48d84890fa2207442d8255124616040048877052224dc587406b8fa220743eb8909112e060c00488770fea0c6c0e587790fc220f448d80a50912216c3a289250522184c3ce87930f3619d44ab896f0e9e106c1a186cb00d51d163208649924e17ec3ca41cb86361f443eb8909112e216c3a28a3700b6015440e800910ee072c324864f124a24dc14888c18b12251a32fc4cd12262d0c4c7865e9167048414e48978fae225a44cc291128d225e484831d0632225c44c892509260954491893710b61e9436548998c92190448d892706be1f9244bc83d146e1d12443c923126e15fc65f48678686197241ac2910c251e56489891b1686064c24486eb8e4e1baa004c5fd124a1e543d4899d0c1e1eb43a787270f46268c29b8609122600242fe89250fea1d1449b8d2d04aa221c40e883510ce02ec5d5846f121120d6304891300122cb449388350572288c318891b0b2a1a6241ac009165a249c304891306320c8415a864f107a20d448d48678fea0024443881d04aa1824489886700aa016c5e8883d039611bc34c89e7121216b43c7859090cf182448980090fea1f843bc891b107a31242568866910f0374059803513ee33bc08a48818b12216a3d3c4930af5002630180090bfa249445482930d3b1e9c3094009924e002448d88a9103a1a7401c4145810a051234ec4511a51002645485fd124a231c26688670c5600240058909103a0a4c30982db0d3a20f427c889090cf180c493484d8fa220723ebc9910e89192631f864d0c92249c4548af712450e561fe83948fa3277c3a247cf82ba1e72371c28f0c25057615d825b051e1bc436a86e30ba60c1413e829b02ba086403687d103a11ef614e898b0c451e863d08c828f4f1e4c4b78795942e216a30dc585128d08ce4928041017102b631280ad0f4502ae2de860d0c3602e42fb85fd0fd202ac43b84b50f42246c119879508ae2bd23cac5bd0c1a02ac3ca84b4846709540fc85bb14aa08cc63883208f43167c4a6479584aa207407980370db601e454b47418afe151c28a473d8522150c1a785708e6331f428f471b8a92151c38bc4b511591c0634f817b04da1c2a335c3b70695185e24786ca83830c8c18d81c105c115de14e829b0242048c42645558aaa289a11fc2f90c2e15dc32587170cd617ec11f466b88ae17e4215835b0e0219ac47147018bf2115c2fe87008cd70d741b5461785f2322c4858a3b04aa155c5ea88db18ae241430b83b10bd617941fb857500f6076433585f9121119ae3608969180d) (q (ReplayFast.packedGroup 6 0x76429485b7895e102a2d8c9910ed915de06a85768b5f0d9c08d45a984360c822cfc3c9000d14861a78ae9199a1e1a1fdc47712ce2e7a1e6c9df000d0e5e4c88006830b24a411f881e8007000c0c24079800601e2088c0030221070600181c08093000c024437580061e2a1b3c00319dd0d660018bc280cf000c033432f800623aa192c00311b10b960018b4c85c3000c45a429f80062282128c003065d09060018a008467000c1cb421b80060b9203ec00300f906f6001886e82bf000c42940cd80061c1a040c00304a101a600182e080bf000c02f4059891e28ca02bc57f121501462588b5d09b5008601083670ed500861498613000601443a880850ee600843b682db0f8a030c130878a80a3000c3c9896f0f3a19d437880850ee61cd43738325159a188c23d83a90f16026c44a87c5032233dc52c810302120c1410d80cd00d206f4208893e804715641f9815e8043000c21d82611699007e2d982eb0c7500762f98ab28027121c2a383390afe292404040038006004c1ac8aaa8027000c12080130ab626e402c8233003e1db455180568027000c00f876d04660d64555801d04820164009805100420fec01185fb0ea22a8c4dc837f06f6114c1a54059896e090202bc5fb0ea1007e1208003003e1174407805100b2015c22789cf08b2110c1ba8750803f000c14f82330482004c001889b19060f344dc849b0ea20d2400f8635155610844ea857f08f61a82120c2410ff906b629081ac80f3148403c422b8a4208aa14bc5210ba9002614b80088abb33d40044553927a00222a8c9fb0011153e59380088a9b2bfc00441e783ce0022298c53100110d561aa80088a6b16c400445338b6e002228dc5a9001107a60f480088a1714cc00445098bfe002226ac605001112de2fc8008895f153c004449b8aa20022242c553001112063038008883b153400441eb8a4207aa20ac5210b75102e29a800887ff148449b43e38b5e00221adc52106b50e3e290855c86e71484305429f86e61d92119c0210ff1004e001838f0eda008412087fd04660144011801d0fb21f8c00983cd0fda0f8c3ef855b13e6114c22f8773053e018c1ac819d10010f8e1c783cd0fda09043fe80030eda00842fb87f904821ff44008aa30bf21fd21e6c2410bf61ff21c7c2410ffa17ec12087fd00061fb41e6838f06ce1d921c7c2410ffa113c24e838f00ae193431a84cb08420eb427d43cd84821ff40018773003e116422e829f06eb08cc3ef82410ffa17e41ba401f80061dcc12087fd0466007400f83730faa280c44d8c83053e1f7c2a8837599c600221b9c00304821ff41b3c0410bee2aaa010c24106b2200402080210fa90d6612085f70ff9008612087fd0aae008400e89ca861312041844241848208cc14783590c2509063ea824106b31e4c4b786230b121f221a0c57f15b10906120860e865b2764539432b8f26255c4f784130bde146a120c021003a14dc0fc825504810c5e3c9896f0e210bd61488bac854315fc2e6424781820412120c5450ff108ce3e6805904660a64301805704820bd448142418f9a007c010828b0572180c40085fd0ffa181c00487c913a61fe46818021003a14dc4e542338f9a015c028805915ce180c40080030bfa18243fe87ed04660ae416e876504821db40058a23053e1edc1498a0e84831ff400182470f8a0a84077824100710a8614f82930909091e35882b304ce0a7c042889484831144060832a8467240c3e64219858a281a0d6c23706b1065e20e841f0239061618e832304b20b8203cc55904aa0c6c191807919ba07e203cc17700f20dd41b34105887e108a013c4570c3d002601388a9020a24940048b870d3904be3c9896f0f3a1bc41204105804e22a43068232814f26245cb406b819606140814027804e249c05389230bee06b2013c105014e248c035885b056a20f41578891001221dc168802712362c0c30b4027801221dc03582af1122009c082885b014e248c15a883d11ea231c3f981971212114409781ad94d224920cbc2d10b0a096c24983fd130e2f2c53c87bd15661e8c259812301521b7414d80d504060cf44a9412f838a04bc060859f009f10941b98bf2804f01ac40e8197124e002443b82af11220b4408282b5107a009c48d848f095a064c4e1402780d60ad441e82af1122216c05389230b0a041440e8cd71212065c493800910ee05a4492844f001221dc1688585103a05a449280cf04b623d446387f30c4629e43de87a30f5612cc25b812312c61b744d18aa5188a0a6c06a822303c6080c35c86bd00c62fcc379865b009e238404d803f0682009c3304197801221dc053892310b616140b48635124905a61488bb0820b04143f48924820b029c54440ab848e084a053c0ab1236029c40e806b10b60ad441e87f5032e249c0d6810508a2242412a849311c2193c0e2832102d21fd43c441058fea01ac15a80a7103a02ac48d864f038a041426382510642214c1fa83bb0f6506b632781c508b628c408284c704a20c8442986390f2e2c340224197832e02ac48d806b10b60abc448800910ee0b4450b87a30f52268c4ce82550c6229cc2ca88e10ab21a620cbc0ab1236193c053881d0b7a01ac157889110b60ad441e800910ee24942aa85f70b3e2384493853705a208fc095c49318d102ae03582af1122216c00488770156) (ReplayFast.packedGroup 6 0x125a004c00911fa113c018861d0a6e157447c40318c3e23f2004c07d001214dc32885490a7623e446b83ef06e2146c2f5829f098e00c21b8c3cb07de113403e84370bd60a7c12784c106e209c41c0443787960fbc226807d0a6a0dc41c0827108ea0b921b8c44d00fa00cc1b8805f0c9e05e42ea849d0a090f2e1f7844d00fa1e0c1bb837f068e07cc29a851b00be13042ea41f38bd607cc205400980fa0024261803192022d6c3da896f142e2142004c65f11f201f41e283c311da00c4228844d086e204c00488d6806323b401883cb11ad0db60e281168063197c47c807d07de00c444f86350c220db43c8890112ce131c11c829f0a9908e628382388063197c47c807d078e0f0c33085070a561d9c3b1871f0f6e2d6c48084c70102172440980c1038a0474190803102bd17261e283c3086a033c2e446618cbe23e403e841d0cc2204c34087910c2a1a46148848110d91a061e283c308ee268c21a8b5b019e1724480466187de03040e281170a0a05fc24c80811105197e1e383c10afe287c2e6464f88ea10821b6cb5b1632184203ec36d0cbe193c03e88fd0e7217f44368507078a0f1c46b853d0bf623b45fb836b102501f6327807d11ae14ec283823912ce1e44539407d8c9e14ec28382390ec61edc5ad89010cbe0db433083ef09f6002c24c85d50b5618ec03e81608c9f197c1b686610c9e10741f784fb001611ec24c85d51106146c03e85e30c7615d4480871d16b5193e32788d68cc30fac24e84fa8c9f0db425b88fd0a920f2e53983c307821e6c382864f06d10db632f83c50786113c21d8451089a23f4476881311ae0d5c004c36d14e61e4423b89a3086a2d6c0678901001221b21b6c549078a0f0c1e083cb08321bf43c8876706da2c2438f8cce8c9f0ccc327465f91f2194432a88fd0abb157425b465591f210e62bf84390ca3151429c84b711f915761e383c307821572327c42501761cd22c2c9a90b0a2142326c4ff00fe13ea324c293102518d614782930c69191e283853b0a290f2e1e283c30795190e1f785ec8c7f23a41e183c10a920ce41b48d210c1d18d64368d291025182e204814484c7115422688130526098a21ccb7f08721df2194c05f010214d42f5419d88b6071428240f781ee0672029c28d065101260298048859f1564167401f8c8a007a2aac64b0aa9044602a8110899b13343284503899a1952230c4cd08c1073626681cc894713342514463899a118a1fbc4cd07ed132626684c88017140c00545018a02002a27fc4ff001513ee27d800a8a0b141400541c38386002a0e3c1c7001506c60d8800a836706cc00544bd897a002a27ac4f50015126624c800a89e313c400541c5838a002a274c4e9001510ee21d800a888b111400544418882002a22dc45b0015139e273800a89e713cc00544ed89da002a27bc4f700150fb61f6800a87eb0fd400544eb89d6002a1f8c3f100150fbe1f7800a89cb139400544e389c6002a262c4c50015131e263800a8983130400544bf897e002a261c4c300150fae1f5800a893b127400543e987d2002a303c6430015127e24f800a837306e400544e189c2002a302c64f001513be277800a88a31144005445d88ba002a2ffc64d001517e6323800a8887110c005444f889e002a0dfc1bf0015176631f800a889b113400545d78c261a445c145d5800a1cd22e4c60310d916c62438b8288b31164005454f8c1a153c005847713261d243db8b6d16b6067c4808641113d15762bf85070ebd153e47e863f0c9a125e4808041113d1066283853d04710f2e23b8967085e17bc11c431387962bc439d42cf84aa2b6a11cc3c3078e14aa103c4df09b601c456941c1867210642f7874081231b744b1825b04fa0a6c0ec81fb0471002e42c85890c461ea43ab899d0122247c4aa800b1036184c240829110e906a62c284970c45002e42c85890c46024448f800b035207043d241cf84b6260a0e0c5370a7615242a288df123a00d4322825503f215740f3815f1302017a0d4c091123e073c1898bb0810f0abc0e0400b801606a441d82b5010d06a6048891f10b206a413b88de8353081c04881a9123d081e01a82cf0276073c43a800b090a16c406084550846047413389bb061a0d9c18882af040e29542a745b19222024448f890709260ff42bd8b151796026c13382af111e096c287898c859f0b3c26a42ef887e0daa167c091123e216416782ef0c490b3e23d8493048e241a0e7c1cf0c06002a0e7c1cf09020b3c2b8c9f70d860d9c10d8ac302290b3e048891f0a7621642c480bd018220ec483849315b109de4a18a7281eb0ecc1d783808123024440d8087096e324407a8091103609dc2fd8911123a12dc2aa88df069e14f428385170ea6259c29585951996024440d891d04ee155413485f70aae002c15782550bad09de30688b9163e1752048c091120e02144538be51076029424988590b12189c3d48727143617ec48840f58b122162048c0ef081212dc2ec845304ee237c2e485b1114e0abc15a80f5107621642fc8ccb0a0e14f4008834f0fde230c47880cf04b61a0466c84050cba024416882cf124223ec015818f0ae21a6c08345f981e6324448e45d9896e324430685f71242010448e88b90c39175602089208b93183402085f7124116ee0678293058e184c3c88963074622dc141834d0b2a))) (q (q (ReplayFast.packedGroup 6 0x112408c80df15550896154822485f7152417d42a98f2627bc05c892d0222243c2a4833910c2162428f4225817229cc49640d3844a034a0b6c95713de1aa2094c16d044a0f9a088ca5f10c22aac4698111029634a430488af08a2115448c848111ce14ec283834f14e61e443c9879908ee259c4f7871315be1b0429589550fe208942c58561070a23da088c86110fa0c54457828f022204a4473411190fa0c54457828f10c22aac26880c111a61ffc01a89c908aa036c4c48425023a11ec1998183029a044442181cd093213cc27a8669025e08ec49582a9095e220a18ac4d101820ad4421857111ce00d406084d1056a210c2b888e708aa109455589890766272406d811d00ce07141b3831509460f7c53485b90a6e24ac52a85e48ae30d742a48bf307be11420a5c0b301ba15c2073c4a707a213ea06bc2e701ce0a2a046c575128d021e32c88550caa021c451890d0ce60f4a043c655121a21541e988550296195448686590cde205c25782550902021c438888b011a1424487408d84b616242de82d1142e1ef43d189630dba268c11180d5053616745cc82d5040616542d285eb0ee21a5435d81e3188a023406b8277095a1752337c2910cdd19ce147866f890221c2334c5891361199e0d984c50015198e2ac825511051986030809e8cbf13fc1d7800a8cb31954486853b1a06215232ac14b0c1a01fc45180410bee243a328c55b08b2187a0a5c90b02962434327cc91096d017618d831d00ba019a097c28f025d192615782e30bad190e03383208a7f14fc2c08cf08c7f0bb40af8067038e0c8a31ac123024a10e22ebc31b063a06cc03345d587de236a2e9c955090116c60d981c700bd04be09783ce8b530a4c250458587de0dfa231c3f5001509661fa84f70b5101fe2ab864b0b0a16c4231888b055e01a4001825900fe17aa231c64b0bf624142fe88710b7a16c415c823f102e033c2c2861f096e17dc487825b04aa03cc2f285eb149e15d41e886cd0d9e1b7c3db85d3189e01e423184f68ba71f9c15a829d0536215441b8123024a07fc1018a2308b2236c1a785070a7a0f1c37f45b18b0a192c2fd89050c3e17f443885f7121e16f42e4888b05a208fc40b80cf04aa03cc19085eb149e19fc27b45858bf624142c285b08b930abc001831b00ba02022d8c64b0bfa21c42fb890f0b7a095418d8321055e060c44582d1047e205c07980cf149e1b4c3678a7d0f6e041c51180250366071c52a805e8b0b165432585fb120a17f4438861f0bee243c25b85bd057206b411f856d102e033c12a80f30bda161446d8463069e0fd4283853d00d214ac44587690daa293a2c2c5bd047e03cc12a88170c9617ec48285fd10e217dc48786db0ac5082e12d861105761e7437885d3060a01b41054577928a1c422b1c5590c85157614f85ea865318140e381b30651154e37d87748a9f048c04e8140820b127424c8b3681db04144c480ec801300242bb415d80120572097c009025d153600487ce81ef002407b451b80121c02260c0090cb1082e004820a8823002420842178012085a24bc0090ccd10e6004895287cf00241f3409f8012027a00bc009002d054e0048152886f002440a41638012058a20cc009127d0f7600489328797002447941a38012068a0d2c00903490f1e0048b94878b002436343c38012158a1e0c00915150eb600489bc870f0024331438580121bca1c1c0090cd10dc60048686869700243414307801219ca158c0090e150a86004866e84c7002433c42398012256a106c805010a2122071c53f07ba1e4a025c53b0063121c2bd4009806223f41318008808f110401a81c502360c840718066801f0fc40e3800a8013003c00488e9078a0f1c02388d7041a23e4025841d069632cc1d685530bda240431787bb0e9e25c42d88355088207d44f6420d806210e447e404b808e235c00488e900960fbc2d8874908ee1354183404b801223a41e2804b0562264c3db8b5b06e1012e01888fd008e235c20e8551041a204c348804a841b0d542208376809b0fbc1bb404b806223f400488e9090e175a007c03111fa012c00786548097002447485b10e9211dc4d1830716b61804480400f806223f400488e90c0e1814480889f001e34745ad4047806223f4004863e80630e1c1c28383009a012c02380310bf60832018c00911d20ff41e283c70786265405c4009801223f41e283c70062235c05c84b717721062018c00911fa00c440980c108a60f141e380b9084618bc23d8a708063002447e84b7054223b400488fd08a60f141e183c110da033c21a87330a9e1c3c018853704710f0600485fd11f90a8600485fb11f9098e29d899b0541002600483c5078e0f2c2a4853b11ae098c5c1874913460f02131c00908f6123c41980c319fa108c131889e87970f141e3860f0f22259c4d182a1078318bc1b8c50912010a8629d823880fb030c2134009878a0f1c1e0800900fa17e4302890111f210dc2c2407d80120dc4480860711f210dc44f807d054218d41e58610886f00242a2807c879700241b889010c0e23e403e87990e260f1c1e0857f0a8a1732150c00906e2240430388f9113e01f41e383c108a2113440988d70526152c30887990e260a821b8c89f001201f45ad87b7133a0dc422886490c250dc6004807d16b61edc4ce86350c2501f647e85ff0bb2) (ReplayFast.packedGroup 6 0xe341e0836308a209041ba84810c121d441e18255000e180c13c43c3848207e40ec8375090218243a889b9067e09cc06280c106c10d8e1208375090218244fa8367067e0d8c4da80c500ce07e44dc875103b209ca120c37508aa09021c6c38d07860fc622a8d2887870e342ac890b067e120456e879313de25542c08854871b0e341e0c14b0ee50e361ba838d0c062aaa1c6c3750c120e343a883c10a590eee1dd850487830cfc626848081a70d3c53982730f22034c45e43a1838a114408e438d91b626e41bac0dd016a0d821b1c9f70b5d0d864fb836702290cfe19f80dd0bfa1daa18cc26506310cfe4fb8367051604542fe8d0c851707bc017821b05150b5e4e3872b11c9075647181d512150a0601a845b023509e61c68aaa84e70d3c2a183fb1a35089e113890c84d7070c0d8805e834b1b243c841a383860fc40054159848608f4150407d889a0fbc2824043893e06fc0ac8043093e01f20b2c82502ca200c14883d282cb006c0d1828f02ca20ac0d28837038a09bc135883084df116c588426b904a29cc2c483390a9227e20d2c1c508a2030432983c90f89068e309879312de1e444d186dd12c603bc416801b0c4a188c1d481a3105607144d0883f0c0a0694168825b149e167425983c2834b20ac41483e10005068e309879d0de21e444d187c3105a183416385c3105e2dcc31885a316ba01b40d240d1880a0344218401b84de12b40d183fd003609ac1398a5d0e5e11dc3c8860f12ae121c32a86ae803712b40d1801b0129068e0d1826f05a20b1c14082790522033c41a801b0f2211dc34b428187c20a044e0883685031ac454a888a84f3205c40484f91005006e25686130f22268c317826f08ee09e42158d230f361d3c3c9896f12c60cfc00d806f091611fc140842d0d5e0dd42b283530df20ac2140c2810a520d4c37b83850ac2188a0d1c48f06c2184c3c889a3095a18bc13782d9095a0d84309879108ee347c16b879b0e9e01bc183871509b6064c26b842b1a461e4c19f82c700362b7c0d183e5074228ca00dc4ad08ee09e44b3896305ae0b6400d86590a4614a42924361852209bc139826b067e0b5c16c82c7095a123c1b087490e961d3423b89a312de267421a862f0c42183c2b085bf0a460d4c2a985a486c3123c256806f09ae0d8423b89a316b2347c21884350c5e0c1c201801b0e2a068c29183e50c1e0e8456b43618f46189219fc36304de0b4416383e1091a0d842a484d1067e20da1b0c26f05a20b1c1f08a95091a09bc1e0836105a20b1c1f082b9196e09540db84dd0c261e6c3a78c65090e1ec226ec29106be205a246c26f058e20ac13782d1058e21fc27c88d486c30f0413782d1058e0f8415c84ad0c5618343dd87b70e3e1d3c4ce86130c1e09cc52e843506c213740c18cb70a0621fc04384f910550f0613782d1058e0f8415c83c1091a152c3078c770f211236315860d099a22ac02e8892878309bc16883c1112618ac30684cd078209bc16388ab05a20f8415c805c8783152c2ea85990c1e1e443cd879908ee268c3a7871307810f861f082af0dd10f865ee887e878312b468f842b1a46152c13782d705b211fc2458b550b1615fc1e0439f872e242a037c06f09b5068e2cc8b0707c20e7c26b848d034509e62f982790861149629282808cb3268c23b84ad0bde0dd4217452599fe1aba1bac52517b109be1ba83fd181612b45118c930f6a1eec39187910e3e183c52e826f0d5e121c1fe86558a1e104a329c03508aa04722eac54b19c22b3a1bac3750d26302c14785d5181221222eac991095a18cc3da896f0e22188c2c48b8a86eb302c1488a230f6a25bc3b9880f01821d0c1ba85890d15172e060880e80df01bc26b45c18c0a0714190458b895a2832296c4511a511346307879b0e9e1e444d1899d05f232fc24386ab0b12276c63240778b96209a039c07700e60dea1f3c3ef0372116c28243498a9215ea0d4c5310bcd05a605d82e5084e11341a4411194be21842c48111104605a41498bb082d322bc5fd88af14be210c1f381a9125605a448c84d111ce21842a4812b121e10ec1e48aaa82d306a449583e70c0a21842c484d111ce09540b481111046335c487852d04ca2fcc2a482590a4e1e3c1a484270eb2174a12cc60504b1149e2f685e9095e16541a78c11180d1346302825502d20444411855909020fbc2b185eb0aea15b40d6831b04ca18242c889190f1e335c48741a9835221821f3c1690bfa24b40b484810a760f7a1d9c43b05c905a64308589022202e4496887d02d2208a1bcc3ef069b126433142298186089624f84228223044411288e6822302e4496822908b6044429d83e6822308a422d848110fa04441a68842822302e44968111121e194c29383b2869b120443e83791256218401a8485062a08a422d8111121e12242c4858b0f521c9c3c0833306990de6114845b017224b42a283e6845300d426880b9125a04441148485090227b443e850b03f2099411d88c5023a019c0c18a3f115d08a605c8229006a34d41b942a987a217041bc422984520aa22c5c4890c4d147e2ac83ef07010f9e05c892d0222243c2938cbe876722bc1478b20869b0444487844912320ff422d8035017224b42448a1b01360164314828f0f4622bc23b8367155604542c980c500be10cc1a68022862b079c51442a9806a)) (q (ReplayFast.packedGroup 6 0x1f1c1848071197a2ae450d82b106660ce41a185130a22100442b86f9109e183c32e83510f22259c0e9852f0aa1074e025884503ba135208cc7c71096012c422802710c204640e9830900e20ac40f486130f22180428488570a0e2aba0f4c5f304ba097c433841682bf213c57c85688233217430380e9100a15d40258845004e0a3c42489db0c9207140798321108e057c12d83f50bda046457c84af088a1e1442b41d392ae1e4c309802681d303bc106804b108a009c14880850aea184c3c989570afe21744ed80e90c0a03cc57c841b092620945c58109837e0c8a074c02700960bd4422407189220e9a025c0e9004e01c4025848080e318240e9880503d21e4c08480e910ae0ff40388ab11715042608480710296217456e802683d3215c0e9880501d2255c0f4846f178d07a64ab80e900e211bc5c5414b8c0a0c740a5831a83a7008c038414b83660202074c07105f2074c3c9896f01d226844ed40e983a61e4c4b780e913422172074c02700e221540e9879312de189423d8cfd104a1c444f7814b0902008c0f6805b13ee18240748d2f1861074e0138cc10901052e038885519fa209417482dd04362184423814b03a6042603880270c1e04242a4884e821314ec08441d385721e444d18633094e18c43c9896f00c2212c3e3830d061e188c31287110ac211ec1d485010c9a0fd421d885d10ae2d5c4ff414b887a2152084c1e9090a052a079c6050ac5028621d842080e32124013884b03a6215412c884f0142201414980f30c261e443ce879313461bc44b78acd0c460ea4038884705822d2431986310b52119c2b0838680e3009c1498acd08f610f4309879b0e0a1e4c4b7879d0cea1bc442587c7050e26cc16582c9032210442408a130a861064015807102120dbc04d8c50850f009c149875509f22092050c84904b2213c0e980f3004e2154060860910ae099c425854914e615ec3c88793134627bc4b780a1166a0a1c4d9884705822cec31984b3070d0a1e0138273818215c212cc0271092074c42a83f1100a0a4c21e825913660b6c132844d004e10941998297090109660e98855087a21241f88805004e211c15b860310c20b042d4849f089a2b120e9c8490c1603ce3018860804f217c07980270c8209ca013c0f304b20a240ad82e703a6009c1448193091e217c43087ad0e9e266460941d38512123c0798259186a2172079c1d310ba0a2401380ef10be0b8442b82870bfa03cc424884501722eec36d857305721722170c5fb10bd09e62e38a7483a709e442782871092009c077885f0ab6018c30f8453088e215442b81d3104a2e2c144802710961f1c1708325180621140af80f710c1074e144802710be074c5a242798b7a0a2442f835d0bf612dc5c4827885fb253c394895901f10a2642f82730bfe0bf430f82890ab6213a144c85f04e617fc17e861f0a6e0a24013849b0afe141c2fe85fb0172211442b859b13aa0d3c3af8bf70ec20f44253896f0d1613ea17ec28910be110c42b844f10aa11644278273004e12dc2a0809b014a2e2c13342e797162f1a144c85f04e617fc42e828910ae0a2e221861c8513217442f82730bfe155c328884f051212dc42f82730bfe187c2278855004e31845a2428990be155c13985ff0c3e113c42a80270e5e255c2378825037e2e2c6274273850e2122013c02710090966139885e804f217c14480270aae324442e402790be09641448287109217dc43082e710aa009c22b85fb0662192c42b828b10ba12b401a857f0b3614e44d483d106fd0b9e2fb8861090e0b9c42e85550c96213c57c8c5710ae0ff425682fd08250b9e2438ca68517192c3208b8910c10a2625b885e84b3217c22e861f0bb217fc12c428790be010413cc5f710c109ce31e864b04b321840208848848311441b6408f811e033c2034009807a00ec12d8008847308e414e846b08e21b9211cc6e10dba1ad43d184690c4d07c629e812a83db18142d8832083cb311c4d0414f89de13c419041318bd617b42b681ac81af04c406b8481029220843b5885f0c12141c48b814f121a33f433688410b12324449481e50c4e1ea43d687570e9e1474603833311ca10942268a351891079667e884108f6123c21184270c0a05a42268259076a239429e8526829f04c43b58609122e217c0a488211872082442041018326040438840d78262019c0f680d70ed5052e173821b00ce2b82085c5590215052619f8131915a0104301892c8233070c0178083023a0eec0a78504821f0e14640410b806a116c2c240e58cba02a411c40e3824a04841d640e18c12180c01188a51232010442b80dd8b12285c3d487570ba502d64dc8023113a14ec07780b50c06239c01c86091a52237408984510c1e04c43c88b05110902d6011889d01de02d401c860311cd02d629d89b901ba008c05a8099022a04640b98451132205240e681b5022a20c41ef81c28047008c145810b021e039406e80c5006a120419f82510ea226e42a1834f0c1e1e4423b8ae9084a1dca011c14b00460cfc12084810a7628744d58d01059e26e2011c33f04821024306848103ca07b413c80dd01c20394143825100be0d6c0f8802301c6001a0f8c279090203941ad80dd04a203140f881d9067e0df43a882731371008e01185c084f30a2413c40238046118213cc36103ca0d9c0f683188483) (ReplayFast.packedGroup 6 0x33b414e42478a1e1e02109c2d10c521e8c3d786dd0d8a002410942299032021448242178afe09e2016c02d102e192c2ab8255096e17f430e85fb08a62064408853d173a165403dc5eb07620fdc03d8055082908561af8818841b0cdc405417188f605c20e4c26b0015029e59086130b1a15f43ce80a70de20f720d2c613014e1e743c986f112de1a3c1e5848b0c59063e12d82d10535062e243862081cf1ea43be87b70c421734317847b01cd061e24781991361057e3258738821317fc0844119895618ba069c29d01aa18d2065c9f90c1d023606b887a8097079c56d4015802a063a024c4cf0b99010e0c582d90195009e21f8bf2802b010c4278027002a201408c847b069100560138043109e0124424804b108a0a44566847b002901ce2478a9e8087012442480d30086201406081868087057c42e80d307de01244248605008602341a6885d0096211442b80cf004e0a4402488490c0a01f40c18423013601cc53f408d80962114013829102be217406983ef00922124302804309aa199c040853b034a01f421084fb0b620d1c25e88690b5a02342f441a582be217402180d300922124302837881a7057c42e80491092009c025884501a62e2c56a83df052220140e982cf06ce14ec0f340d381a6270440240d3804e012c4228043052220d43c9896f01a61c444124043804e1134025884508aa2014148840900922124309879312de1894247804310490176157805c830f071413740a788fe2b32026c44d009901ce0248849004e14dc2a2853b0a922174427860504aa0fbc2268563065216e4331807c8093012442a8073041a13e44234073804e012c422828f10961f1c41286130f221e743c989a30de225bc52c8b3500e62184163882f0c4a170c182899f092a01b40c383ac80e718040c7804b108a009c1478a11104a215c039884f0f8e012c4228027109604bc42e828f05f2069423d848f092a120c22683ef042a0b1c16282c310c2181c284807d09f614ec0bc86110f2625bc59a83ad00c2029c0e4421580962114013828f042906960258845034a009a10ac3050eaa060c0e98804834b0a3c5664073804e29cc18b802700962114539879d0de21f1c42581a510c21e44097807310b90696106884700962114013828f034a2b34402847b023101ce1ae804b108a009c303850900e61cf41b5880482e310ec21140cb81962b8c2588170841b009c0258845041a1bb44ce86e284170aec12d828f0416251c2c18216841b012c4228027051e1f1c106884f0a922b2c105420d804e012c422818f05760a3c182818303a620142508755089a08a441241d38182194a0c7c04910a903ee195861481a7009c1308ac4808733f442a4015802a012c42280270232201414885490aee209400fc0c3084e30e41284015809621140138119100a0a44584879d0cea03ec2bc857f0766215c0678015020e034c424801f00c2063c0218824803f03ec2bf8119100a15e41d9804b108a009c1488857019e2c243ce8675002a041c069858703a61e444d18963003d034e025884510ae033c013829116121e7437885490f8e082c0c4819b108e069443080d30a1100561d9885701f615fc42e85870af2074c0258845004e0464402829116121e444d189630056007c2dd801510c1007e42e884b0f8e21244ed860505ca08342d884e909ee085400f85e910c216541ea420d80962114013832306420abc15c82a3108d07a635d82a081f7012c42280270232201414880fa83a704644028027009621141488b090aea299a0d2c04b108a0b1c1434119804e091c42b835d0096211408c8861003603a208cc0c1004e1524307879313de14242838aed084d03a6228836a80e7012c42280270876114442b873d100901260398027009621140248849051e184c3c9896f130e21244128bc50f2625bc013804b108a1f1c4d9884704b61534312840d034901261738073014a201424982f9004e261c2bd87a308ee0122039c027009621140748119090e30f439787930c26183c41a828f100a012642485370812009c2a285490a7621744278035062a1d0c1b380b30b26045402f80c501be0fcc02488570cd62bac039416b80ce07d42c94119823221740afca69004d0466204811910c2057c0a2884882bf0464430802701d2012c422884b04aa18140af832106460ae41578b8b0c460e24643884709261e8c3d487b504b62e642ce8ab30af61b74393859507fa14dc14d82d5083617ac2b384b907de1cfc42783350709057e0258845004e07140df8805104a0a442498a328233009c02588450c02215c1fe811902be060c2d881c5003e201425382910579057e08c82550c02215c1fe860701d20c8c6468b8a8233180442b860701d2009c02588451092083414786130f2630f44ab847b092627a441283e715f103a62bf8579023210240748027009621140e986130f26255c184884b00e200e442487c7056207a434a879112c62174402857513b6057c07982cf00362ae40ec840102d5057e013815f03a7009c42e80e9100a15d40258845051e21244ed81d30c0a07140798323109e2e2c10dc4930691074e013804b108a0464074880510961f1c00d8857179e0c240388cbd15720ac419983390686144420086f90a26213c32e83510c1e15440ee8cae823304645e78119090e009c07488051096)))) (q (q (q (ReplayFast.packedGroup 6 0x44c25a80e702be114c12f806d028a03e400a85fd096e01e410a806500e601da03cc5bd022612d432584b70bfa057c15a807880e720e43e1882d01ed01962438193014a037438889af162a321c1c487eb117e1e8c3d787a9096217bc3a587b50d5a1c9c039814708360e7403283e509821c542d0857d0ad60c1c110863081cf16f408984b501f220442fb88e702f6069c0738830834f32a40c2c5fb11b905ee2de8113096a192c14585bd022612d4098883111ba03e440885bd022612d40bd844f0952097a0bdc5bd022624ec25a4131837e0ad4627406d8b7a044c03684b4822717dc0bd40f98bee18342de80f904d2155c0888041096a192c2aa861d04aa044c25b845d057a0d9c12a8163026200bc1fb8391035a0ec2089c64b0c3a117412a85550aae03e413481850642044c18a8a5500f50616325861d08ba09542aa855701f209a411b807b096d05ee306817a81f312dc2de81850c9615540d3886b0a7a187422b844b04be03e443941a78c1a0cfa0c2c60d0bee16f425a817b808204420b7c0e110e505ae408808511b503e607c875b0e0a1d4c23b8339069e2a341fe88ff08ba0da42678a6282c710540fc4145888e057a09fc7bf0f96008c3e9408b81161a12098c131064104f620f8c2882530a440f040e7987226e206ec6eb1435008605d802080e30014010c021101d01b622c815e80d715fc30f8537096e166c66280e680630ed41dc8420800f232c0948929000e20fc036813d014e207c06e80311156120443c8291027e242c0528493106a1e443ce8793134619d44ab896f187a0abc0358bd700e20c24151892b0d7e084209fc031115608fc0364031825224a40538031103d0376053881f000e037441f40a7827a051445581631216120443c81291252232c3fb8015014e04fa0b1c16b11c6051445581291252232c3fb84551a5204fc0b1801482d7001c41f8129125205ac139890a82d7001c41f8129043624a209fc13d028a22ac09f8509125504fe0948929027e242c0608451002a34a419d811d0b1221e40c1828f1859051603682af079901b6036816f028a001c41f812912520e5c00a848f0e221ea43ab816b103e16241a4895511c6074c24283670622012a0b5c007107e01b406ec12912521c443d4899d106a21e4307812902d624a2036c06d01ba21e209ec129125202c6086801480db05bc639816f002a16240948929000e20fc03688e313e215c440f829116121e4c4f78731187901b60b78145002a162444981291252096c17c8007107e232c3fb844d05ca11ec31387a30f5e1ea436e89a30d5a1d5c4aa850912560b4409e80b10012084c16a82230522051c03681a682e31144585413d82de05140948929013604f4148881f08a20cec1d0413d813605140b78893000e20fc0948929027a0314120881f019e2b340b88914827b293c12c86cd027a2ed20b7c129125206140b7881f0522001c41f8bb3121505be0b78145045a0714485826f002a04a449488e3000e20fc4f8812a82df05ec449818504b604a4494890b000e20fc4c38bad0f520a4440f890b025224a4003883f091215ec39381b5002a16240b741b5800e20fc094892917ae279448a83330aa227c20bdc90b02f604a41ff8928830b04a4494890b10f205ac0bdc1291252001c3d3883e82d70ffc2404145915605141e6881f010a0e7a0a2c2b7000f04a44948007103e08c445580318526083a003c0bd025224a40a288ab004621e40db8031056a00540038589132205ac48583bf0c3205ec137827711c505ee4948487099a2a0417188e31126112412d8623122a32fc52887a902df091c2074145825224a446587f7002a051406e816390f20a3c0d240dd825224a406e8014828b00c4228890b028a04fc0c24145825224a4147803108a2242c222891507fa06e413788e3002a03bc09d88cb0fee184c09f87910f3a1e4c49584770de225bc347826d02f61a7c0878313086215340628893036a0acc0de8be9000d043e0b1816f021d00c601881b9025224a413789f1044a242c094892911961fdc3588893079a0ad4455814504160616495860310f100c6018890b084a108c19d8197029a0e5a018c1291252061408e803513e204a40188928830b1024094892911961fdc0db88ab028a24ac00a860310f2029e14780a6825304a430685f704b904a60c28129103e102412584b7030a08c441f88e3092614f4634885c825318340c280ef046220fc16084b7014a10243fb850709260b242fd8651122a238c1fe8a1b03aa0bfc1a783390a7a1c8c3948abf08ee259c3818587086614ac52d812906d10b260c28231107e12dc16482fd11c50b260c282f911961fdc5cd85fb0bfa245407b8878830b183412f81850ae608fe1578396830b331c05c8231107e096c12f85fb122a18341688185047e0b2455280631952113c2cf42c985a217ec48a86cf0f6e288c2ff844f0ca2167a163c4ff075e0fe2118c2b504610b06494881f010a22ac2ff82c10e4e1ea438842c1903e11bc2fd89148127046c049811c857b0d9c19042a38bf20a8a143c28710150ac62fa842e854718fc2eb42978176172a144c3ef083a0ca2143c01500820f4c020828f01ba201a0e4c3ef0391069e1b886b3034d09e61f0826684c30b4431b425f80fe242a12ec92b008212d20cec3ef0339096612d82d1149e) (ReplayFast.packedGroup 6 0x3f414380df046600bc04941d585ca0e6425782e1077215d407c81d50bbe13cc1fa84ed07de037c191823305260f2425240df81fa0a1c11980b3022e036c06f805f06ae079c20541d5895e007c2f58255049e0a7c07e828704d60b9c005817f098a0a0408d835703a90b9e07e8287023211ec228845b007222742a48ad885cb0ee42c842e3845a0442170c01f01ae15d4548848085bf0fbc20e838085bb28cc43d42d9922e335c0f842cb8a6a14c455b805e85930b4436e89a30446063c06a8b990406196c5d342c1865a2a1a15fc4af0e190af615488ad0a92286419c82a9115a15fc2a48d3e856f08842db42b588920d6a05fc451017e03dc21142b38932108a154c4b7192212d2151c0b70ec9058614f816082f30fbc03e855909f605e4106829f15a209c209dc13b056d073609d81cc82af04ec25140458276011209cc13b027104d609d813480f7055c03d415582aa01ea0d5c1ab00f505360a6807a82a3054403d41bb837601ea0dbc1b700f50a4e15a807a816f02dc03d412d825a01ea145c62b05ed09f6315837284e718ac26541118c760442131c4c70221097e2fc811084bb176408842598b6a044212bc2f10221092e1798110848f0bb4088424185d6044211fc533022108de171811084630ba4088422d8b660442112c5ab022108861f18110843f18e4088421b8c8a044210bc641022107ce300811083cb171415441d5895e07ca0e8c48903a906fe12d81be8393116c0e44075808201d2058c257016103ce12a80f28347116c0d141b9895e0c520b3c01f10bd04c610f81d081fb059c07e41138262228a05ec865114602f424981130c4a202c3d4899d106902f600a8217017a2272089c4930c4a0d243d187a9113a268c3ab81b9114a044c1ef853b09a9044e08988ab1596135464e81e48227112401a810b002a147c0898354837300d400d83fd08b62f2c53483330a3e22aa05eca170f52267441a880b00f60f8405e821b003606e4137421b942e1e8c4d1859d094e1ea44ce883510162294224879f0ec9085e38d8d0281fb219407e8291115901ce00f88e5069e01cc00a4215851e09144af83ce8427239400f88e284230afc459420f8ff6007c3fb420d897e04420f8c821003e207a0f0c8cf003e232a0edc3eb05bd01362838c070a2e1474472853706660132069c25b05a21ea43708015056a2ab40c7807b092a034a0cec165033907560528193028d06fe15d827c836b0acc03d41318262243401c80b8826306fc438828f036a001c30680150072044404381310c0d06fe01c81bd8c0604420dac015007204442a2861b051e180c4384039802a010433d80388213181c088410189860442032c2550c0a052a00bc22300ca0a72006c4870c4a1eb43a787a3134601443d487270f5e1ab436e89cd156202940c985f3021205040a38223002e003408041ad89aa245a0a4c57308be27441fe81ad029221ea0d6c25b0d69069e128842480070abc00141a589f60fa41cd878c830b0abc18e417b803e046407c4165803e16f4302811919a1051648b88e5069e05120afc1ff040610e2094c25b0251056e135844506b1052e0e2832281c70a6c14e81fd01c5034e10180d2828b141c29e83390dfd04c648688710fce22ec0d24119808222b2061c0c300f5044e19985890c8d0406131810081531dc43ba865d0e4202a450d84b8805b1b843d4829b053a189c0fe8125024200b200cc5f7003104262448c870e961e4c26f860f06ca106a07cc5090221029e283848080af121c33b4019803e001c00c8057022101ae0dc807a80af183402080ef041a015c22e85ff00d5015e204824b06be004c0c2404f805e024c637401982221834020801f0032117c22b844b08ba236c48588a31a4a0f6c2568057135a123c03d82b51a890066088860d00820cdc00c85ff0c3e021c060804f0741012600f80068033007c00c80870c1a007c0ad8049014e15cc1578d44814f044430680410092322c00f815b002a351401184b7056a21c42cd807b1732123c51686ca8093007c00cc111014e12dc2cd857f0a0e14e400c85150ea61d5c4d187a90efa18bc02486208033042429c85070afe166c199832701f2188463a87a30f561eb400c896713461c4c3a7821700a214ac3178a43023217341eb835109a61be444441098a0e15fc625877b13de25bc3a08621066603e623d848f085202fe05f807a81ef127c03d40e7837e01ea058c5590d4d000e302800302950086060802080f7039c41380b100f5039e058848080f701ec420850909aa210c0b288388193143430740b180f602c4420407f8a762b6203dc01f0c9e20fa03cc1db03ad01b6064809d0205019609386a5069500b61c18496803f03e400f80b90b7a044c25a8255005a0194036880280e70ce42c48ce680cb16f408984b5003e03e405c802d0c961874227825f00ca00540f884b6803f16f408984b500f201fc073847b003e01cc073848f0b7a044c25a864b0bf6019425b853d01720d7441c8b9d0b2a03dc2ab85fd00f503de2de811304aa12d2073c0150b1212dc3e0806480f312dc0398ac100c901ce2de8113096a01cc03f864b089e1872039c0650b7a044c25a864b0aae187c22180150b1217f425b853d0f0e04ac3a9807708ee3184098883880db0ad40844037806e07e2001c069038e000a032c0b90b7a)) (q (ReplayFast.packedGroup 6 0x4bc003810907de03ec00584fb0476060c23d89b0825f16240428545042a04bc0aa8d32812b029c0358113002a057411481bd010a09dc30687bf101a201c0d8809482bb02140a2c0b91041043e43587dd1162221450b820b0f5e14ec0ae406b822600540f98145014e06f403580070212069c13b860d010a237443587dd11622c4c04ac6131aae1e743c986f112de1a34347826d166a146c08786f9012a252c1a9406b8b12183404282450a8a0754035819504de1b6443587dd1626085451f81558a320b0c10c4145828a006406b41458386001c02481df10f605142498155034e084a0aac1ef122d051648b83fd0b1201ac0ca826f11ca0d5c0f2815503de11ec28083d1028a03e20f7c33907fa07ba0aac4a704c6139c270829f02aa15cc12d82210a0e0d3c1584221844212bc2f541ef975e2ab20f2c11d022e0314290822103de16da0e1c0a70032245c0e18493072a239422d803503ca14e407c41e5955a1eac38987a90eae09142c48aa70b9e03e4283835b03c9095e686826e847300d422d8c250501070e00c806b032a09bc33288e482ab06d40aa812d0ed506e60e1846281f70fbc0dc8562814f06f442480a7055206c42c48bb10395029e0de80a708a203ec01a82390182074c27a80ec847307dc01a84510182074c6a180ed027609ac002823389ca095c12c811081f703a4053c113014e042400382bd113a072c0ea81f6814f21242c4811301f608e40e5889d0a920ce40538a1d0a2903ee08981cb01f607dc0f981d51156069e1f7810b06b6069c165816081f7044c42481cb113a15240958113113a03ec43288490b1208cc45280f90a4209d45024233839601ac44e854910921624080844503ea13fa07dc113046603ea11cc45b006a2d42119c8490396042400382bd05a622743c9896f03ee124c36540fb822621240e58233092603ec44e8acb08b600d4455855907de069c28f8161053e076c11285910ac508ce11981f7113908ce2c48a3d039507562a281d483ef01ac0ca826e80e31134159807104e2127421441df84ba3342002c49d000907562498340834f016c0d341cb855222b20e4c6ed0f520c2c69c8243078906fe2ff8650837300bc27d41a784c607220b2c255023504de09b850482a3086c14981b7063a0c8c123808080f7109c0b4812d076e01ea0a7c02f0b1d04f64f880070a8e2392025c04b06cd04de017800b0bd211d4139821e81f7152419c80fa811f00d40e981b904d500be017808f0aea072a05dc5b10482053a047c01f017623940b283b9027a1a8c2b68151011e06f443d856f005e15d423d85bd01f207cc29e8507122e04dc15c81a7121a0ce41fe8bfe834f0d3c23d81bf08a2069a0dfc34f06d6069e0f883a30f46189a09bc111055a0a942708263026e06d45f984a48177007c0b283b9027a1a8c2b68151011e0fbc0d380bb0221069e12581608177098c0b0408f8ae6069c1f7857508f6007c09e80bb115a189c3d786f10f46258c0a883b90d4615b40b287fb005e16f406b855901f2058443d85eb0a0e016c131825b057606fc11d81cf039208e413f81df060207c4041808f086d069e2ba847b003e189c3d4875702a223940b3cc0701f102ee0828151003e04f40b3816507720954001811b0ae6129405d867d061a053a0a8c01f02320414063413d87320b9205dc01f017623944678605005e15d423d85bd0a0e14f431380d70f46095409e887b12c60c840f8825b057205fc0088660829f181427282e30b61031e063813d877216e40ea40c78176181401783b90aea11ec00f85bd027a021c24c814f0ff607c447286a301ae059c33e85070a7a157c16e82af0c4e15cc3d187a905a2096c4b186dd0eae09fc06a82390a2a031c1e3414f8a762c3a09ec0bb003e269c2ba847b15b215d423d801f18ba2392082c07f03cd02ee05d86050772095408d85a7094902ee302807f020a02ec257825503ce2fcc27685ea820b08cc1724005893211440608005034d020e00f85bd03e20214456407f8ada0b92017c3b9005e15b42c8402f805e0b92039c499020a1a8c1488c2a805f00bc17083b9003e0e6403981b10c0a095408d8045094a01fc27884ed029e10ec2f581f704fa020c0bf411b81ce0a4c191407f85c204f41e4823280e70ee4170813d073201cc03584f100fd01ce1dc839905c204f4039811b02a2114425282df832a099a0a8c36b094a065427e411b87720e64170813d005e01cc29b85db0bba075400f81510016046c2ba81f588f62b6208dc3b90aea0464472810102360dac48b81170226031429041518a6e0ee42ba847b08a2111408984a502a207dc08a80c515b22394290891683ab019414980df08a212920bfc2470482017a039c2e1027a0e641dc80730c0a095403285eb09da037e149807f86d61292039c02f0aea11ec039807f02c901ce170813d005e15d423d801f01be0f4427184ed04660f243cf811300fe01cc48b411b86d612940ca40df81be0e6417083b90aea007c2f5829f0236138422882e7094a04440be81f5032a045208dc00b02fe07d408d413d803e15640f381b103aa04f20f3c55907de18144e2413d88b600d4137813d0a3d06c607e880b100e0a3c41040df8362037a0eac1b109ea037e279855c805f0b8425782e503aa181408484ef09ea03f4143802f006a09bc09e82de805f) (ReplayFast.packedGroup 6 0x4c4e080250053074c22a814d0845009600a85890c461ea43ab81670425004e0e5804903c2083c04681950226121c55687a30f521eb44b186dd0e4e1d3c00981b50ae60aec12d829b03fa080c02b8213006a0094529876b0052245c16b8c8880532a3c19e8206804b15cc12d82bb030606840c6811d022a0a8416b8149018a1aec28381310509004e0248724801700940e58015048a16040028269001602e441081b114dd002e00580c3002a16040e58005138206d42b982bb0172188c3d58beb0e26060c3f8865311c9002e0e58015048a16040028113010a00a4410818b00261ebc0b586f10d8a018c1818a77057215cc602800a8053044c0e58015048a1604002819505be06d42b982bb04b6193c3fd8623090e004c3d187a914a623944b186dd030606840c680350536047408a81fd03fe0b5c06282a102920a1435d850703c500862478628801706d41524005837a0084005800504be00ac003825501f200a401681ed0b820c84116807101ce02ec088810109d213ac2f48575002a00bc01b8291006221aa01bc811006304ac043803117c100be08884a70a0e18543c8879312ae27bc28a8333005e00dc2378421010d00de3c989ef0a2a0ccc2108074805f20244b384771032201c4088091069e1b0413d8434805b097c02e40218016001412f817f038e008400a85890056001c01483f503ea1402015ca6900150086002817f038e01841238067046208dc15c800b0c1a097c080820d043e01ac09c80150b1229a400380f900520fd40f385e9026e003c075846513c6203c010802b02521dfa015c89910c500862838873117e1fac44688dd0522096c008802b013d003e0338aef077a0112005c00504be013405c800f02220084023804f03e6245c00a82af0b1208244868037089a00b4003800b036616c412c8095005e1a8a04ac49905662d3c09a84788017097c0888595064213fc005823b08f60f4431387ab01f21c4c29c85d0806f001412f80150b12023448b80cf01de044404a81b30b62071c066823f046a08b41c78036812b097c088832104aa094c0038095072208ac07c409591ca04442ca83f90a0211ec31387a317ea03e2039c0a509260ce45e0404f863a0c6c0d980cc808f003c002825f01ce0a4c18e402d84aa03ea010c00f000a013405c808d04be20840e2831d0c8600542c4802d122e0a4c0108573008e243422880c103a6197c27f82b301bd011e1fe84930c4e1e8c0e7850701f100b60e2832104aa29b42228667008e0b1a007c005009a02e406b808d0ff6233c12f82b9046e091c0bf857300ce01840e3825b009e03bc0f98917023600542c48209121a00ac552809508f61274016862700e61d5c3d1855f0dba038c04d844d001d026e47280f90a0e14f460f40958a020fb40b4876a81130a6c14e81fd026204840f4402b8d9a1b3c36f802d05361254015407b8b12096c0528493005a189c39387a30dba0a6c1018abb01c5013e002817f038e013405c80d704be20840d188e500f6245c0278451121a0ff419c8a0900d701ac002407b800a013405c817f04be068c4728241088a056c0dc864d0136001c66d847b0c4e1ea439387570382089a03ac90511ba124c62e406b84be091c033811a809b06f4002804d00d602e40808263002a01d448b807b041224341068299027203bc075806c80f70014131806704be039c149831e80eb097c02e857280e308b40f3406b809a03bc131810101d60014033820d04be08dc00a806b0172046c09c8209121a01b64f1876a80d702e448b404d84c6001412f804d0c8607140a2404d800a040413181bd02fe005412f8145038e1624033814b0472013c228845d121a245c47283fd06720e4c2498292805f12740d2402b8406038a010c2370309001600280a7004219ec00a4005800a00ac0de880680570084053828f002a2304014c53b01f10016035845101820cec211811d000a09ac27a84e504b204440a7822e80430084012c0b90119008604a80a704d202e441081b1004210ac03a402184d2025403580a7002a02e40d88821017e077c053806b002a025405c882104d206c448b80bf000e00a4010844d0ab20fbc07c835b004a0ddc15d85730056178c2b18225053e01c41388263083e04cc23c402b889a00ba012c3ef0ab211344108191122e033c2c4835b06fe0094015875d009900be017817880570fbc2ac86f10cea0c0407f823b0136158c2f5856d00e1008605c891704d206c43fd88cf104223941ab80210322033c0bd82c3058a141c1a7853d0da200440ee807b0e6e19d403681070cb600ac1a5407b886610d4236840501b100860c880cf0b12022455282830be2076415b834f0a7a0e8c3a987a3004201ea044c6cd0da627bc4b78a7d0206026c07c85070a7a01ee28a8333149a189a014c0a700d6005404a80b9104209a40d885890ff6233c20480f7018601ec2b9825b05762a9436686d30dbe25bc53e871f0536290431381fd03fe11ac01488e5089a108a014c0cf005206240a9819b07061a943a3812709760342014c103020e022401480ae817f162453d82450ae601ec0c8872c80f706d407b80c300f61daa04ac06b08a2006406087250846109405f833b000a065c09d826b09ea08ca035c0a702260054035815d04ee05ac04a810108821824042860d0b121efc40688070362))) (q (q (ReplayFast.packedGroup 6 0x2e0008013000a1c443d189a312c6008429b810d06be12241a4803d008a162401f86ef0666265c26a816f04aa001401a804b001600c465b8593057201a431883f30b2a003c2f34045800a0004009810d06be12241a4803d004600fc0238873008a21aa023c01309120004002834906be043401e803f055e1c443d4872717021eb43a787a31346014436e8963004214dc3d585890016221423982d1031e2e640fe856705561f7400483d9067a0eaa005c255059e00d4025800b03b2045422480c5188a223201fc0b309aa1d4201ec005081200e4000835f003b043426a88a48027007401e801301861ada00ec0130002044c00e80298186099a00ec10d0c1a285c3d4899d003a184c24081b0803b001450b87a9133a29cc3d189a3036a007444e810f110a2cec070401d818600a2009c0010b122c8465f853b0026007401ec29304cd00c640785510ea100761498195016e203c14884811831004e002840900720a8c1338005081200e424080bc8003001c0028031142e1ebc35687a313461b7400981f11952123c0c9801f041e07840208717011a0074486867d055e15cc168854f074a002406a8147014600fc00085070116073a00ec0050062285c3d6874f0f521c9c3d786ad0f46268c3d5848f002607c40c98589041e07840528ca100e607442cb847d1262014400e82490bde00f401d83e509821c6438a865d060e080403c403f841e07842b9825b059100c600280410e2e0a4c00f821c8027001c00f808d0062001424786250f46268c00f80410e2e00fc6868047121a19f40098bf3055e009c6928cb90ae5011e00f800500821c5c018848f0c4a1e8c4d1803f06be06b201fc0050b12007c01f890d0cfa0abc2b98c210b3a245c253843f164500fe002801f06be2cbc48b82d711ca00d43b58d0d191100c600f8005008200c438b4005800a005201bc03f006e2414022c449001700d4242800b023900fe06084d5120900de242865306ce0934025403384b60224142402f85260872002c00501f100ae0118870802700d424289d10ca6002e4628067009500160028013001600dc10d802d0055004e009802e80570a4c015825300ce05fc0d5831c8027002c10d80130ae608dc02e4013803e00140058507002616f40f8808d043609540158047121a123c2c486270f5a1d3c3d48757007e0014005821b04aa00ac0c9801f01ae1564022822d02c600cc0bf805f064205d40b9806c808f123c0c985890c4e1ebc356854f0f5a1d3c3d487270f4616f410781e1014a01cc1848cbd03a209245df8213068600ec022815f00f616542b582cd0759011612a821b0ab202c42f5817f07a22a14088403f980e2392015c29306360c8c0dd817e8027004c01580378a7e001a015c00b0a7600140108150802700140058013005600be6488006805716f40a8838b0425004e00980070b020014005802f192e185a009c005001600d4011825504361564009802b02c606bc11685e5022216e40f984c8805f00d401181b70026001c2c08a91005e00c61498724805f085c51d401384aa086c2ac802b0641002e07c80130396002c00a8005005b14ec010c5890059004e01080050026002c00a802f006e1624018403785b62042017c021000a004c0058015005e03e2018c549005900be30682770a7602d45898589091e2c3a010c0210026005429f80f880430014009800b002a00842c4860d00b206f40d8402d891e2b62010c005002a002c0098007004a044c2c48020804b00d42ac80c103a60fc422a88c501da03d414f81cd02ae07e402a83f30f0616e40b181a8804300d400385590332122407c853b0c1e1e4c3cd816d0e9e0ccc26f83d1005d004e0058015000a004c0128581048a00b425b8581194a0082016c5bd027a23941ed8c58804b084c2c480210f521d5c0b340138016001400a8013004a160412280b9011a20841468186804b0d740cc80070092078410781f10106023406b80fd0b1200842478187004a07243d787ab047a090c2b987570de21ab43aa805305720a841a580f90dea141c0168143028e047c051809d055a2f7c32e81fb03ba075a016c03d007e0d1428e4013802a004c0028581001600843d48757193e03e2009c0350016001400380130226274406089c103a6231409d81cd053e2adc3c1802d0a15004e00280150092162400580210f521c9c3d786ad0f461b74247808d041e07840cc8d0d006e15cc00980f9000e156401a802d053e1784462802f138e0ccc547402d8092035c0038559006a07e40b1802b0ed607ac02a805b055a073404b81148027012407c8725002a002c002819903c2083c024808d091e162401087a30dba1ebc35680370ae600d40038d0d01ae00b4127829f002600c446281eb08920ab43ed832f022900b602480d7000e156401a802b005900de529825b05760a6c5208211047a090c0ff812301ca0562018c17d02ee0452017c381056a0dea009c01301b61daa016c4890ab200d406b816304ca1dac02a805b045a07340b08111012604541e884a7138e031434484d88057292c0b14013806a15640fc829f04ca1dac2c981730131002e00a800b021a03e2005c015000a072c00580070092023406b85890026020c0f881b10226067c06180250ae606d43b5812d01320a9c0f9824b01d5009615d80f08027001400a800b032a) (ReplayFast.packedGroup 5 0x104243818b0f461ebc3d487ad08ee1c9c3a78d15126226fc5de800d13461b740218a7905a2096c2558016801b2edc13c400b800200142cd800b120a195c5ec400b99360002003c005008200bc0e540038f521d5c64f8001800e1624007800b0002188c08687a9133a184c30782910a921204435400180160004009801f001a24340018605003e001412a84af0cda2fcc00880c709da0afa008c01f0cda109c0ed816904a1000e00d800b0426141c007853d0022001400f800d121a083c0f080130b120004046867d000615cc68280d28037007c006890d00260a4c33e400d8016084c007858900e6006a005c005001a004c000800a801b004c00f801d001a243200ec00107de004c302800f01de007c00285890036124c16c86270882199c3d180811346023407d81e7094e000c2ca82610ae5006e00080130c0a0592009c005001e004c50b87a9133a007c08c8613090203f2009c005003e043408c400f80260004007860500360074043800d04ee204200ec001001e006c0028013142e1ea43ab858905f62044005c10d0015006e0028013001e000430282550236285c3d189a30006071401185c1057218c42ca81e7003605c4043401b800a285c3d189a30c6618c457e87a90e4e1b74000849306921f74442886b01aa096c0c7829d05aa088c1018123024a02a408685a48027003c00f88210002071400f801302e22432009c0010036084c0328293003e07142c48339092600740098916803b34342228c67022d006e0ce810501e5003e0028287000a007c08c8001001e006c0028589081200e444e85490672032a007c00f000a162400081f7011e116c0858035022600e41aa851f09262294199801387fa0e4a007c01f000a046429d85070b1200040078013003703a408940138a760014204803901922272007c5890002116c01a851f142e0ccc550400d8002181400283ef03ce03cc082844d0b7215b403e84fb04e206cc05082728017000c12a860507de0a240f380f309020c8403f85350a0206041454001800e0004009800b000a1c443d4899d001a32a441a810d09021354439400d801a0be400287110f5a1d3c3d487570f46268c24783490b1200740168297001e006c2568059027e0a54056806f00a20c1c36b400f801e204401388dc801f00dc007401d800a205c46d802b0036255401b400d800a044c00e800d050d007600282db19520072006c48f000a0d24012889d05de346446e400b8026001400084890016064c05282c101ba162456a87110ce232844d78cab05221ebc19e84b10d5a07440a0803b001a0f9410287b880170004002835f021a002c007c4d51031)) (q (ReplayFast.packedGroup 3 0x96c36e89a30eae1ef406a8b8d024604941e38cd28013000400188e50cca2432001c003000f003425b400380160014000800713421ebc36287a30dba258c3fd88cf0082072c2c0808d0006003433e800f055e20842b982d10012135448b80cf015600ca001c08d0016001400089a10082072c001867d055e15cc61081ac8017001c48680050082072c005800d001e208410481ac801f071412b400d99220002005c90d000a00044d0835f000606b2003c0050082072c00581bf000d002e00280410396002c14980288017001c00080050082072c2c08293003217ec0318a390016120403b800d120a2eec35b8278801b) (ReplayFast.packedGroup 1 0x15000629a40004003800e00040028009000623942de813d0ff601040e58581011a19f401782af0c4615cc3d187a905a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h44 h50 h58 h59 h61 h62 h64 h82 h84 h90 h92 h122 h123
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1030,(R u57 Z2074 57),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u71 Z370 71),Z4051,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1365 u59 59),(R u62 Z2335 62),Z3382⟩,⟨⟨(R Z568 u44 44),Z4130,(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1627 u30 30),Z2485,Z3654⟩,⟨(R u71 Z751 71),Z1870,(R u50 Z2766 50),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3957,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1143 7),(R (R Z2164 u105 105) u122 122),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z447,Z4069,Z447,Z447⟩,(R (R Z1472 u30 30) u61 61),Z2370,Z3437⟩,⟨⟨Z602,Z4152,Z602,Z602⟩,(R Z1657 u92 92),Z2594,Z3703⟩,⟨Z778,(R u37 Z1908 37),Z2817,Z3868⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3977,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1191,Z2254,Z3297⟩,⟨⟨(R u90 Z482 90),Z4088,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1557,Z2412,Z3530⟩,⟨(R Z675 u30 30),(R u50 Z1731 50),Z2653,Z3754⟩,⟨Z801,(R u37 (R u7 Z1962 7) 37),Z2862,Z3896⟩⟩,⟨⟨⟨Z334,(R Z4016 u86 86),Z334,Z334⟩,(R u57 Z1253 57),Z2270,Z3323⟩,⟨⟨Z525,Z4109,Z525,Z525⟩,Z1582,Z2462,Z3593⟩,⟨(R u7 Z713 7),Z1824,(R u37 Z2703 37),Z3786⟩,⟨(R Z938 u20 20),Z2031,Z2905,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3944,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1079,Z2117,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u1 Z392 1),Z4055,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u123 Z1385 123),Z2342,Z3388⟩,⟨⟨(R Z572 u44 44),Z4135,(R Z572 u44 44),(R Z572 u44 44)⟩,(R Z1631 u64 64),(R u57 (R u50 Z2493 50) 57),Z3663⟩,⟨Z764,(R u37 Z1885 37),(R u62 (R u50 Z2771 50) 62),Z3837⟩⟩,⟨⟨⟨Z156,Z3964,Z156,Z156⟩,(R u71 Z1163 71),(R Z2169 u122 122),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z458,Z4074,Z458,Z458⟩,(R Z1497 u125 125),Z2383,Z3449⟩,⟨⟨(R Z625 u5 5),Z4162,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),Z2613,Z3712⟩,⟨Z785,(R u37 Z1913 37),Z2833,Z3876⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4002 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1202,Z2258,Z3307⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,Z1562,Z2430,Z3550⟩,⟨Z681,(R (R Z1761 u66 66) u114 114),(R u50 Z2661 50),Z3758⟩,⟨Z805,(R u101 (R u71 Z1988 71) 101),Z2872,(R Z3902 u86 86)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4037,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1341,(R u37 Z2281 37),Z3328⟩,⟨⟨Z541,Z4114,Z541,Z541⟩,Z1586,Z2468,Z3614⟩,⟨(R u7 Z720 7),(R Z1839 u44 44),(R u37 Z2719 37),Z3792⟩,⟨(R u84 Z952 84),Z2048,Z2909,Z3922⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3948,(R Z61 u18 18),(R Z61 u18 18)⟩,(R (R Z1101 u18 18) u30 30),Z2135,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z405 1),Z4060,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1404,(R u62 Z2346 62),Z3420⟩,⟨⟨Z583,Z4140,Z583,Z583⟩,Z1646,(R u50 Z2547 50),Z3670⟩,⟨Z770,(R u101 Z1892 101),(R (R (R Z2804 u86 86) u114 114) u126 126),Z3858⟩⟩,⟨⟨⟨Z185,Z3968,Z185,Z185⟩,(R u71 Z1171 71),(R (R Z2193 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z467,Z4079,Z467,Z467⟩,Z1529,Z2392,Z3469⟩,⟨Z637,(R u101 (R u65 Z1698 65) 101),Z2639,Z3719⟩,⟨Z791,(R u101 Z1934 101),Z2839,Z3880⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4006 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1217,Z2262,(R Z3311 u126 126)⟩,⟨⟨Z509,Z4098,Z509,Z509⟩,Z1566,Z2439,Z3577⟩,⟨Z697,Z1787,(R u84 Z2682 84),Z3763⟩,⟨(R u1 Z823 1),Z2011,Z2882,Z3908⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4041,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1346,(R u37 Z2294 37),Z3337⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,Z1594,Z2474,Z3619⟩,⟨Z728,Z1848,(R u101 Z2742 101),Z3821⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2055,(R u57 Z2927 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3952,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1135 7),(R Z2142 u58 58),(R u123 Z3083 123)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4065,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1447,Z2356,Z3428⟩,⟨⟨(R Z596 u92 92),Z4146,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1653 u92 92),(R u50 (R Z2564 u18 18) 50),Z3691⟩,⟨Z774,(R u101 Z1901 101),Z2808,Z3862⟩⟩,⟨⟨⟨Z247,Z3972,Z247,Z247⟩,Z1177,(R Z2218 u105 105),Z3257⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,Z1553,Z2404,Z3500⟩,⟨(R Z649 u69 69),(R u50 Z1726 50),(R u50 Z2648 50),Z3733⟩,⟨Z797,(R u101 Z1939 101),Z2855,Z3884⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4010 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1228,Z2266,Z3318⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,Z1572,(R Z2457 u44 44),Z3585⟩,⟨Z704,Z1814,(R u84 Z2692 84),Z3780⟩,⟨Z917,Z2026,Z2895,Z3913⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4046,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1353,(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨⟨Z554,Z4124,Z554,Z554⟩,Z1606,Z2481,Z3645⟩,⟨(R u71 Z740 71),Z1866,(R u62 (R u50 Z2758 50) 62),Z3826⟩,⟨(R (R u84 Z1021 84) u92 92),Z2060,(R u123 (R u121 Z3027 121) 123),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R u57 Z2076 57),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z386,Z4052,Z386,Z386⟩,(R Z1366 u59 59),(R u62 Z2339 62),Z3384⟩,⟨⟨(R Z569 u44 44),Z4131,(R Z569 u44 44),(R Z569 u44 44)⟩,(R (R Z1628 u30 30) u64 64),Z2486,Z3656⟩,⟨Z758,(R u37 Z1873 37),(R u62 Z2767 62),Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1145 7),(R (R Z2166 u105 105) u122 122),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z451,Z4070,Z451,Z451⟩,(R Z1473 u61 61),(R Z2379 u126 126),Z3439⟩,⟨⟨Z605,Z4158,Z605,Z605⟩,(R Z1658 u92 92),Z2600,Z3707⟩,⟨Z779,(R u37 Z1909 37),Z2824,Z3873⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3979,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1196,Z2255,Z3298⟩,⟨⟨(R u90 Z485 90),Z4089,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1558,Z2414,Z3531⟩,⟨(R Z676 u30 30),(R u50 Z1732 50),Z2655,Z3755⟩,⟨Z802,(R u37 (R u7 Z1971 7) 37),Z2863,Z3897⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4034,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1254 57),Z2271,Z3324⟩,⟨⟨Z526,Z4110,Z526,Z526⟩,Z1583,Z2463,Z3596⟩,⟨(R u7 Z714 7),Z1825,(R u37 Z2710 37),Z3787⟩,⟨(R Z940 u20 20),Z2033,Z2906,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3945,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1080,Z2122,(R u123 Z3050 123)⟩,⟨⟨(R u1 Z396 1),Z4056,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1388 u89 89) u92 92),(R u62 Z2343 62),Z3390⟩,⟨⟨Z574,Z4136,Z574,Z574⟩,(R (R Z1632 u30 30) u64 64),(R u57 (R u50 Z2497 50) 57),Z3665⟩,⟨Z765,(R u37 (R Z1888 u5 5) 37),(R u50 Z2772 50),Z3840⟩⟩,⟨⟨⟨Z159,Z3965,Z159,Z159⟩,(R u71 Z1165 71),Z2170,Z3211⟩,⟨⟨(R Z461 u26 26),Z4075,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R Z1498 u89 89) u125 125),Z2385,Z3455⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,(R u37 (R u1 Z1677 1) 37),(R Z2615 u59 59),Z3713⟩,⟨Z787,Z1931,Z2834,Z3877⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4003 u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1205 u20 20),Z2259,Z3308⟩,⟨⟨Z499,Z4095,Z499,Z499⟩,Z1563,Z2434,Z3572⟩,⟨Z685,(R (R Z1763 u66 66) u114 114),Z2664,Z3759⟩,⟨Z806,(R u101 (R u71 Z1997 71) 101),Z2875,Z3905⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4038,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1342,(R u37 Z2285 37),Z3331⟩,⟨⟨Z544,Z4115,Z544,Z544⟩,Z1588,Z2470,Z3615⟩,⟨(R u7 Z722 7),(R Z1842 u44 44),(R Z2722 u61 61),Z3801⟩,⟨(R Z969 u81 81),Z2051,Z2910,Z3923⟩⟩⟩,⟨⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R (R Z1102 u18 18) u30 30),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4061,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1413,(R u62 Z2348 62),Z3424⟩,⟨⟨Z590,Z4142,Z590,Z590⟩,Z1647,(R u50 Z2553 50),Z3675⟩,⟨Z771,(R u101 Z1895 101),(R (R (R Z2805 u86 86) u114 114) u126 126),Z3859⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3969,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1172 71),(R (R Z2194 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u90 Z469 90),Z4080,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u90 Z1532 90),Z2394,Z3472⟩,⟨Z641,Z1712,(R u123 Z2640 123),Z3721⟩,⟨Z794,(R u101 Z1936 101),Z2841,Z3881⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4007 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1225 84),Z2263,(R Z3312 u126 126)⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,Z1568,Z2444,Z3578⟩,⟨Z699,Z1788,(R u84 Z2683 84),Z3775⟩,⟨(R u1 Z827 1),Z2022,(R Z2883 u64 64),Z3909⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4042,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1347,(R Z2299 u61 61),Z3338⟩,⟨⟨Z549,Z4119,Z549,Z549⟩,Z1595,Z2476,Z3620⟩,⟨(R u71 Z733 71),Z1860,(R (R Z2748 u113 113) u125 125),Z3823⟩,⟨(R u84 Z1002 84),Z2056,(R u57 Z2928 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1137 7),(R (R Z2143 u44 44) u58 58),(R u123 Z3084 123)⟩,⟨⟨Z440,Z4066,Z440,Z440⟩,(R (R Z1469 u30 30) u61 61),Z2359,Z3432⟩,⟨⟨(R Z597 u92 92),Z4148,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1654 u92 92),(R (R u50 (R Z2565 u18 18) 50) u58 58),Z3692⟩,⟨Z775,(R u101 (R Z1904 u69 69) 101),Z2811,Z3863⟩⟩,⟨⟨⟨Z261,Z3973,Z261,Z261⟩,Z1182,Z2250,(R Z3261 u125 125)⟩,⟨⟨(R u90 Z476 90),Z4085,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1554,Z2406,Z3501⟩,⟨Z652,(R u50 Z1728 50),(R u50 Z2649 50),Z3746⟩,⟨Z798,(R u101 Z1940 101),Z2858,Z3885⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4012 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1248 57),Z2267,Z3319⟩,⟨⟨Z520,Z4105,Z520,Z520⟩,Z1579,(R (R Z2458 u44 44) u64 64),Z3586⟩,⟨Z705,Z1817,(R u84 Z2693 84),Z3782⟩,⟨Z928,Z2028,Z2896,Z3914⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4047,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1358,Z2329,Z3353⟩,⟨⟨Z557,Z4125,Z557,Z557⟩,Z1611,Z2482,Z3649⟩,⟨(R u71 Z742 71),Z1867,(R u50 Z2760 50),Z3827⟩,⟨Z1023,Z2061,(R u123 (R u121 Z3028 121) 123),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z3941 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1072 u69 69) u81 81) u86 86),(R u57 Z2080 57),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z387,Z4053,Z387,Z387⟩,(R Z1367 u59 59),Z2340,Z3385⟩,⟨⟨(R Z570 u44 44),Z4132,(R Z570 u44 44),(R Z570 u44 44)⟩,(R (R Z1629 u30 30) u64 64),Z2487,Z3658⟩,⟨Z759,(R u37 Z1879 37),(R u62 Z2768 62),Z3833⟩⟩,⟨⟨⟨Z141,(R Z3961 u86 86),Z141,Z141⟩,(R u7 Z1148 7),(R (R Z2167 u105 105) u122 122),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z453,Z4071,Z453,Z453⟩,(R (R Z1495 u89 89) u125 125),(R Z2380 u126 126),Z3443⟩,⟨⟨Z609,Z4159,Z609,Z609⟩,Z1659,Z2606,Z3708⟩,⟨Z780,(R u37 Z1910 37),Z2829,Z3874⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z4000 u86 86),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1197,Z2256,Z3299⟩,⟨⟨Z493,Z4090,Z493,Z493⟩,Z1559,Z2415,Z3534⟩,⟨(R Z677 u30 30),Z1734,(R u50 Z2658 50),Z3756⟩,⟨Z803,(R u37 (R u7 Z1973 7) 37),Z2865,Z3898⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4035,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u90 (R u82 Z1331 82) 90),Z2273,Z3326⟩,⟨⟨Z529,Z4111,Z529,Z529⟩,Z1584,Z2465,Z3610⟩,⟨(R u7 Z716 7),Z1830,(R u37 Z2712 37),Z3789⟩,⟨(R u84 Z948 84),Z2034,Z2907,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3946,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1092,Z2124,Z3052⟩,⟨⟨(R u1 Z398 1),Z4057,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1400,Z2344,Z3413⟩,⟨⟨Z576,Z4137,Z576,Z576⟩,Z1635,(R u57 Z2499 57),Z3666⟩,⟨Z768,(R u101 Z1889 101),(R u62 Z2773 62),Z3841⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3966,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1167 71),Z2185,Z3231⟩,⟨⟨(R Z464 u26 26),Z4076,(R Z464 u26 26),(R Z464 u26 26)⟩,(R (R Z1499 u89 89) u125 125),Z2388,Z3458⟩,⟨⟨Z631,Z4166,Z631,Z631⟩,(R u37 (R u1 Z1678 1) 37),(R Z2616 u59 59),Z3716⟩,⟨Z788,(R u101 Z1932 101),Z2836,Z3878⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4004 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1213 84),Z2260,Z3309⟩,⟨⟨Z500,Z4096,Z500,Z500⟩,Z1564,Z2435,Z3574⟩,⟨Z694,Z1765,Z2679,Z3760⟩,⟨Z808,(R u101 (R u71 Z1999 71) 101),(R Z2880 u64 64),Z3906⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4039,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1343,(R u37 Z2287 37),Z3333⟩,⟨⟨Z545,Z4116,Z545,Z545⟩,Z1589,Z2472,Z3616⟩,⟨(R u7 Z723 7),(R Z1843 u44 44),(R u101 Z2729 101),Z3806⟩,⟨(R u84 (R u82 Z997 82) 84),Z2052,Z2911,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1129,(R (R Z2140 u44 44) u58 58),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z418 65),Z4062,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1415 u20 20) u26 26),(R u62 Z2349 62),Z3425⟩,⟨⟨(R Z593 u92 92),Z4143,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1648,(R (R u50 Z2562 50) u58 58),Z3689⟩,⟨Z772,(R u101 Z1896 101),Z2806,Z3860⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3970,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1174 71),(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z470,Z4082,Z470,Z470⟩,(R u90 Z1538 90),Z2395,Z3479⟩,⟨(R Z646 u69 69),Z1723,(R Z2643 u113 113),Z3722⟩,⟨Z795,(R u101 Z1937 101),Z2847,Z3882⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4008 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1226 84),Z2264,(R Z3313 u126 126)⟩,⟨⟨Z514,Z4102,Z514,Z514⟩,Z1569,Z2450,Z3579⟩,⟨Z701,Z1799,Z2690,Z3776⟩,⟨(R u1 Z828 1),Z2023,(R Z2884 u64 64),Z3910⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4043,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1349,(R u101 Z2304 101),Z3339⟩,⟨⟨Z551,Z4122,Z551,Z551⟩,Z1603,Z2477,Z3635⟩,⟨(R u71 Z736 71),Z1862,Z2753,Z3824⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1139 7),Z2154,(R u123 Z3086 123)⟩,⟨⟨Z441,Z4067,Z441,Z441⟩,(R (R Z1470 u30 30) u61 61),Z2366,Z3433⟩,⟨⟨(R Z598 u92 92),Z4149,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1655 u92 92),(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3696⟩,⟨Z776,(R u37 Z1906 37),Z2813,Z3864⟩⟩,⟨⟨⟨Z264,Z3975,Z264,Z264⟩,Z1184,Z2252,Z3295⟩,⟨⟨(R u90 Z478 90),Z4086,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1555,Z2409,Z3505⟩,⟨Z659,(R u50 Z1729 50),(R u50 Z2650 50),Z3749⟩,⟨Z799,(R u101 Z1941 101),Z2859,Z3886⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4013 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1250 57),Z2268,Z3321⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,Z1580,(R (R Z2460 u44 44) u64 64),Z3589⟩,⟨(R u7 Z707 7),Z1818,(R Z2694 u114 114),Z3783⟩,⟨Z932,Z2029,Z2897,Z3915⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4049,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1363 u59 59),Z2330,Z3359⟩,⟨⟨Z558,Z4126,Z558,Z558⟩,Z1612,Z2483,Z3652⟩,⟨(R u71 Z748 71),Z1868,(R u62 Z2762 62),Z3828⟩,⟨Z1025,(R u57 Z2067 57),(R u123 (R u121 Z3029 121) 123),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3943,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R (R (R Z1074 u69 69) u81 81) u86 86),Z2086,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u1 Z389 1),Z4054,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1384,(R u62 Z2341 62),Z3386⟩,⟨⟨(R Z571 u44 44),Z4133,(R Z571 u44 44),(R Z571 u44 44)⟩,(R (R Z1630 u30 30) u64 64),(R u57 (R u50 Z2490 50) 57),Z3661⟩,⟨Z761,(R u37 Z1880 37),(R u62 (R u50 Z2770 50) 62),Z3835⟩⟩,⟨⟨⟨Z154,Z3963,Z154,Z154⟩,(R u7 Z1149 7),(R (R Z2168 u105 105) u122 122),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,(R (R Z1496 u89 89) u125 125),Z2382,Z3446⟩,⟨⟨(R Z621 u5 5),Z4161,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),Z2607,Z3710⟩,⟨Z783,(R u37 Z1911 37),Z2830,Z3875⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4001 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1198,Z2257,Z3300⟩,⟨⟨Z496,Z4093,Z496,Z496⟩,Z1560,Z2418,Z3545⟩,⟨(R Z678 u30 30),Z1749,(R u50 Z2659 50),Z3757⟩,⟨Z804,(R u37 (R u7 Z1974 7) 37),Z2869,(R Z3901 u86 86)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4036,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u37 Z2278 37),Z3327⟩,⟨⟨Z531,Z4113,Z531,Z531⟩,Z1585,Z2466,Z3613⟩,⟨(R u7 Z719 7),Z1831,(R u37 Z2716 37),Z3791⟩,⟨(R u84 Z950 84),Z2035,Z2908,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3947,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1098 u18 18) u30 30),Z2126,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z402 1),Z4058,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1401,(R u62 Z2345 62),Z3417⟩,⟨⟨Z581,Z4139,Z581,Z581⟩,Z1636,(R u50 Z2544 50),Z3668⟩,⟨Z769,(R u101 Z1891 101),(R (R (R Z2801 u86 86) u114 114) u126 126),Z3854⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3967,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1169 71),(R (R Z2191 u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z465 u26 26),Z4078,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u90 Z1527 90),Z2389,Z3467⟩,⟨Z635,(R u101 (R u65 Z1692 65) 101),(R Z2618 u59 59),Z3718⟩,⟨Z790,(R u101 Z1933 101),Z2837,Z3879⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4005 u86 86),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1215 84),Z2261,Z3310⟩,⟨⟨Z503,Z4097,Z503,Z503⟩,Z1565,Z2437,Z3575⟩,⟨Z696,Z1773,(R u84 Z2680 84),Z3762⟩,⟨Z809,(R u101 (R u71 Z2000 71) 101),(R Z2881 u64 64),Z3907⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4040,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1344,(R u37 Z2291 37),Z3334⟩,⟨⟨Z546,Z4117,Z546,Z546⟩,Z1590,Z2473,Z3618⟩,⟨(R u7 Z725 7),(R Z1844 u44 44),(R u101 Z2736 101),Z3820⟩,⟨(R u84 (R u82 Z999 82) 84),Z2054,(R u57 Z2926 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1132 7),(R (R Z2141 u44 44) u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4064,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1418 u20 20) u26 26),Z2351,Z3427⟩,⟨⟨(R Z595 u92 92),Z4144,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1652,(R (R u50 (R Z2563 u18 18) 50) u58 58),Z3690⟩,⟨Z773,(R u101 Z1899 101),Z2807,Z3861⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3971,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1175 71),Z2201,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u90 Z472 90),Z4083,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R Z1550 u86 86) u126 126),Z2401,Z3483⟩,⟨(R Z647 u69 69),(R u50 Z1724 50),Z2647,Z3724⟩,⟨Z796,(R u101 Z1938 101),Z2850,Z3883⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4009 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1227 84),Z2265,(R Z3314 u126 126)⟩,⟨⟨Z515,Z4103,Z515,Z515⟩,Z1571,(R (R Z2456 u44 44) u64 64),Z3581⟩,⟨Z703,Z1813,(R u84 Z2691 84),Z3778⟩,⟨(R Z833 u18 18),Z2025,(R Z2885 u64 64),Z3912⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4045,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1352,(R u101 Z2311 101),Z3341⟩,⟨⟨Z552,Z4123,Z552,Z552⟩,Z1605,Z2479,Z3644⟩,⟨(R u71 Z739 71),Z1865,(R u62 Z2755 62),Z3825⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2059,(R u123 (R u121 Z3026 121) 123),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3956,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1141 7),Z2161,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z444,Z4068,Z444,Z444⟩,(R (R Z1471 u30 30) u61 61),Z2368,Z3434⟩,⟨⟨Z599,Z4150,Z599,Z599⟩,Z1656,(R (R u50 (R Z2567 u18 18) 50) u58 58),Z3701⟩,⟨Z777,(R u37 Z1907 37),Z2815,Z3866⟩⟩,⟨⟨⟨Z267,Z3976,Z267,Z267⟩,Z1186,Z2253,Z3296⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,Z1556,Z2411,Z3506⟩,⟨Z663,Z1730,Z2652,Z3752⟩,⟨Z800,Z1958,Z2860,Z3895⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4014 u86 86),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1251 57),Z2269,Z3322⟩,⟨⟨Z523,Z4107,Z523,Z523⟩,Z1581,(R (R Z2461 u44 44) u64 64),Z3591⟩,⟨(R u7 Z710 7),Z1819,Z2700,Z3784⟩,⟨Z935,Z2030,Z2901,Z3916⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4050,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1364 u59 59),(R u62 Z2332 62),Z3372⟩,⟨⟨Z567,Z4127,Z567,Z567⟩,Z1623,Z2484,Z3653⟩,⟨(R u71 Z749 71),Z1869,(R u62 (R u50 Z2764 50) 62),Z3829⟩,⟨Z1028,(R u57 Z2070 57),(R u123 (R u121 Z3036 121) 123),Z3937⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
