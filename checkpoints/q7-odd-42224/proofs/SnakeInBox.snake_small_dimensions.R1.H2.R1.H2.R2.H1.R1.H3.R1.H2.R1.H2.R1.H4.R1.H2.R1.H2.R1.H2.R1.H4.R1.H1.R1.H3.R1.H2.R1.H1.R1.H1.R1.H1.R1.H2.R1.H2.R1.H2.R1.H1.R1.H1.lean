import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2296210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568469331996) (lf 57349) (lf 57349)) (lf 94569275629730) (lf 15906480269) (lf 16980582641)) (node (node (lf 1302663) (lf 123157785346106) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 136903762043033) (lf 3473693)) (node (node (lf 84023517438318590189256710) (lf 16644751446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288703129) (lf 52232909938719) (lf 3260747)) (node (lf 10671579287) (lf 680003) (lf 139104127639725) (lf 3416479))) (node (node (node (lf 4630814725) (lf 94569274638376) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 132505178546321) (lf 3195139)) (node (node (lf 11879456909) (lf 138551351017536) (lf 11879456909) (lf 11879456909)) (lf 11215841098488869093392) (lf 6376087635) (lf 3522857)) (node (node (lf 119309428007061) (lf 17047683198) (lf 119309428007061) (lf 119309428007061)) (lf 1414197357163462682) (lf 1585320401457250336) (lf 3408215)) (node (lf 53330676293657) (lf 98530627489893313900199942) (lf 8855513644349823500462) (lf 11274616839))) (node (node (node (lf 40134925950981) (lf 102266124582956) (lf 40134925950981) (lf 40134925950981)) (lf 32438747504683) (lf 12544200348022960848916) (lf 3383707)) (node (node (lf 29138736029715) (lf 123158724870216) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497320592) (lf 53332555767885) (lf 3522869)) (node (lf 102815008792731) (lf 139100906021037) (lf 61029808136231) (lf 3490145)) (node (lf 8265006124671624741008) (lf 8560262142083443769540) (lf 8389615675) (lf 14362001415))) (node (node (node (lf 42334217805837) (lf 12080242740) (lf 42334217805837) (lf 42334217805837)) (lf 11068532859376786243596) (lf 12617996332616565440534) (lf 3211543)) (node (node (lf 83418980732527781374738436) (lf 2031695) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387137825643986964) (lf 123709890928845) (lf 3506497)) (node (lf 121506572181645) (lf 1144019871287689390) (lf 136904835670185) (lf 3260783)) (node (lf 3020202019) (lf 6241787981) (lf 69827243663455) (lf 98966247473176)))) (node (node (node (node (lf 548899) (lf 10469531676) (lf 548899) (lf 548899)) (lf 3154452519) (lf 778319) (lf 16980517057)) (node (node (lf 927837191354318982) (lf 138550948364346) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 136903762026697) (lf 3178785)) (node (node (lf 1253401) (lf 16107962464) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 123710025195735) (lf 3178833)) (node (lf 1318945) (lf 5704851525) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 319495) (lf 11274838056) (lf 319495) (lf 319495)) (lf 10920688686960707141640) (lf 5704933395) (lf 3260675)) (node (node (lf 14027202705) (lf 14227767363) (lf 14027202705) (lf 14027202705)) (lf 132503030849709) (lf 104576584825608357357961242) (lf 3309867)) (node (lf 7969822190145161576596) (lf 855787295844155546) (lf 8302034753247350751392) (lf 3539287)) (node (lf 88521357631641) (lf 963883583378350214) (lf 8892402629997261095088) (lf 12080701492))) (node (node (node (lf 40134926082057) (lf 116559775957036) (lf 40134926082057) (lf 40134926082057)) (lf 58827831877675) (lf 990910679573102740) (lf 3178765)) (node (node (lf 46732801122323) (lf 138551887888456) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 53332555702301) (lf 3473719)) (node (lf 51129505521691) (lf 139101174472885) (lf 1612349146650951718) (lf 3391845)) (node (lf 2886000675) (lf 876611) (lf 8255266875) (lf 15435874311))) (node (node (node (lf 112160656195725) (lf 123157382692916) (lf 112160656195725) (lf 112160656195725)) (lf 130304007577741) (lf 118761685827734) (lf 3375385)) (node (node (lf 117110136348821) (lf 17046683727) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524836) (lf 121510330736797) (lf 3211591)) (node (lf 8117414155484147122316) (lf 175926222913568) (lf 7449960491) (lf 3482023)) (node (lf 3020234789) (lf 7315497029) (lf 210015244632158) (lf 109961363914776)))) (node (node (node (node (lf 872488965) (lf 116558702215196) (lf 872488965) (lf 872488965)) (lf 6912598055) (lf 1827023) (lf 16711950529)) (node (node (lf 2214731785) (lf 12885549120) (lf 2214731785) (lf 2214731785)) (lf 8781505959783715651750) (lf 123709622395033) (lf 3211559)) (node (node (lf 10330320810210796666888) (lf 16108011622) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614182553) (lf 9371954918371161129118) (lf 3277139)) (node (lf 53330676293663) (lf 46734412128261) (lf 69826438324327) (lf 3441023))) (node (node (node (lf 1368199) (lf 116559507521576) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 1744981) (lf 3326211)) (node (node (lf 3422724115) (lf 1966147) (lf 3422724115) (lf 3422724115)) (lf 97318390276241) (lf 122060556427418) (lf 3359023)) (node (lf 1269787) (lf 104466155389082) (lf 15705358498) (lf 3211615)) (node (lf 88521223381137) (lf 44535120453701) (lf 203417839091762) (lf 12886007872))) (node (node (node (lf 110511187435657) (lf 16107536428) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431523) (lf 990910679573102740) (lf 3260687)) (node (node (lf 29138736029701) (lf 14362001487) (lf 29138736029701) (lf 29138736029701)) (lf 417811) (lf 68725718556701) (lf 3391803)) (node (lf 10478164982626875818004) (lf 139100905971885) (lf 132506789404873) (lf 3539301)) (node (lf 1351843) (lf 1794253) (lf 1711436586065690716) (lf 2031751))) (node (node (node (lf 385041) (lf 138550545711156) (lf 385041) (lf 385041)) (lf 8707655931444491223180) (lf 119311441764553) (lf 3490073)) (node (node (lf 116560313417877) (lf 126458065109076) (lf 116560313417877) (lf 116560313417877)) (lf 3422871575) (lf 1826911) (lf 3408201)) (node (lf 6375612447) (lf 175926222913568) (lf 7315742765) (lf 3506547)) (node (lf 29140078338053) (lf 14027432133) (lf 17114833137) (lf 117657945423896)))) (node (node (node (node (lf 1409392645) (lf 16107405340) (lf 1409392645) (lf 1409392645)) (lf 783718705347707014) (lf 53331750395921) (lf 1144050660901912768)) (node (node (lf 5436088337) (lf 123158187999296) (lf 5436088337) (lf 5436088337)) (lf 35737416605737) (lf 9150593986187708924056) (lf 3408169)) (node (node (lf 1261025489527668744) (lf 2031856) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1531963) (lf 53332689952801) (lf 3473749)) (node (lf 53328528777233) (lf 13691846853) (lf 13503584176538449985582) (lf 10200743943))) (node (node (node (lf 22541129293829) (lf 16644374568) (lf 22541129293829) (lf 22541129293829)) (lf 8560118005452542083208) (lf 51132995510293) (lf 3482023)) (node (node (lf 5570256915) (lf 13422420040) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 53332555816989) (lf 3391797)) (node (lf 50031738707987) (lf 103916399665325) (lf 23891312676) (lf 3342687)) (node (lf 106113677861009) (lf 1477220814650114056) (lf 136904768684216) (lf 1695751))) (node (node (node (lf 1155085) (lf 102266661453876) (lf 1155085) (lf 1155085)) (lf 59926672416811) (lf 1540282755446358086) (lf 3358995)) (node (node (lf 46731190509573) (lf 15435874383) (lf 46731190509573) (lf 46731190509573)) (lf 1387137825643986964) (lf 123709890978005) (lf 3375425)) (node (lf 86322065875085) (lf 106115691405471) (lf 128108608430249) (lf 3457383)) (node (lf 24741763391523) (lf 1925339) (lf 208915598770268) (lf 17046757502))) (node (node (node (lf 1187975) (lf 109963645616186) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 136904298930391) (lf 3277083)) (node (node (lf 2080579607) (lf 139652204838996) (lf 2080579607) (lf 2080579607)) (lf 170427658059798) (lf 69825498701911) (lf 3539273)) (node (lf 10551960966121102983190) (lf 12953526433) (lf 7315497005) (lf 3187075)) (node (lf 95119098552483) (lf 15906480325) (lf 17114800353) (lf 16644243480))))) (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (lf 98967590576290) (lf 1695823) (lf 16980582625)) (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 123709622493385) (lf 3490077)) (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184565) (lf 69825364418591) (lf 3293515)) (node (lf 12819095707) (lf 1613893) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 78582687194285503361908741) (lf 98967321215016) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26940786647049) (lf 8855446076609906966672) (lf 3219847)) (node (node (lf 14026940553) (lf 139650862661696) (lf 14026940553) (lf 14026940553)) (lf 11215908654132681342992) (lf 6376087579) (lf 3195179)) (node (node (lf 119309428072601) (lf 139654889193596) (lf 119309428072601) (lf 119309428072601)) (lf 1414197357163397146) (lf 1585320401323032608) (lf 3424599)) (node (lf 53330676293649) (lf 98531217785703672605851654) (lf 16175177961) (lf 11275395112))) (node (node (node (lf 22541666230281) (lf 105564659515436) (lf 22541666230281) (lf 22541666230281)) (lf 58827026571307) (lf 1531274456545656852) (lf 3178761)) (node (node (lf 46730922074131) (lf 126457259802696) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827497287824) (lf 68725987057749) (lf 3359031)) (node (lf 120409073885339) (lf 139100906021021) (lf 196819964190790) (lf 3514795)) (node (lf 1335331) (lf 8560262138234951729288) (lf 8523833451) (lf 14362402902))) (node (node (node (lf 9887797112474236461060) (lf 13893009460) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 95119232770189) (lf 122060287959238) (lf 3227927)) (node (node (lf 99516339658901) (lf 2031823) (lf 99516339658901) (lf 99516339658901)) (lf 169328347742228) (lf 139103322218709) (lf 3522881)) (node (lf 6936696433977169445004) (lf 1144019871287689374) (lf 1925227) (lf 3285391)) (node (lf 3557072931) (lf 7315529805) (lf 1720444884832075870) (lf 102264782405656)))) (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912548903) (lf 909391) (lf 16980385985)) (node (node (lf 1187857) (lf 139650460008506) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 119311307448473) (lf 3391779)) (node (node (lf 18143619768341) (lf 16644833376) (lf 18143619768341) (lf 18143619768341)) (lf 106115288604825) (lf 140202833862871) (lf 3211601)) (node (lf 35736342749213) (lf 46734143692805) (lf 1135039063399416012) (lf 3359103))) (node (node (node (lf 581639) (lf 109962437656616) (lf 581639) (lf 581639)) (lf 1333088032240467976) (lf 6107619411) (lf 3285391)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 14967087323) (lf 3391789)) (node (lf 7969822186296669536392) (lf 104466222637226) (lf 1925351) (lf 3359067)) (node (lf 106113677910173) (lf 1035941177416278150) (lf 1007699) (lf 12482723847))) (node (node (node (lf 79791760533807327459983364) (lf 117659287601196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736874783114616866) (lf 120960776315028) (lf 3162383)) (node (node (lf 15944596496389) (lf 139651399532616) (lf 15944596496389) (lf 15944596496389)) (lf 3557187603) (lf 68725987057693) (lf 3506487)) (node (lf 51129505521685) (lf 106115557073053) (lf 16040911047) (lf 3424613)) (node (lf 10699336765825203077155) (lf 876635) (lf 8255135803) (lf 1966087))) (node (node (node (lf 112161729937549) (lf 126455917625396) (lf 112161729937549) (lf 112161729937549)) (lf 130303739076749) (lf 999917878962077846) (lf 3408153)) (node (node (lf 98966516727957) (lf 17047347326) (lf 98966516727957) (lf 98966516727957)) (lf 103366442524820) (lf 139103053717661) (lf 3227975)) (node (lf 8117414157133615890572) (lf 21475369008) (lf 16040943787) (lf 3359091)) (node (lf 29139809902597) (lf 7315628109) (lf 17114587327) (lf 10201194520)))) (node (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 1958095) (lf 16175079617)) (node (node (lf 3288473609) (lf 13893107776) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 136904298930329) (lf 3227943)) (node (node (lf 1261025489527685140) (lf 16644882534) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 864792845361676440) (lf 1843297) (lf 3375445)) (node (lf 35736342732825) (lf 5704818693) (lf 69826438324271) (lf 3473791))) (node (node (node (lf 1630343) (lf 117659019165736) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 51132995625029) (lf 3350935)) (node (node (lf 5570207763) (lf 2031683) (lf 5570207763) (lf 5570207763)) (lf 132503030833321) (lf 1810525) (lf 3178801)) (node (lf 32437673631771) (lf 106115557187765) (lf 7315431461) (lf 3244383)) (node (lf 106113677893785) (lf 44535120453641) (lf 16712016089) (lf 1105987))) (node (node (node (lf 110512261243017) (lf 16644407340) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 1761367) (lf 3293455)) (node (node (lf 46730922074117) (lf 14362992726) (lf 46730922074117) (lf 46730922074117)) (lf 3959840803) (lf 68725718491165) (lf 3440955)) (node (lf 10478164982626875817996) (lf 139100905971869) (lf 132506789404841) (lf 3359079)) (node (lf 11476983971) (lf 1925325) (lf 208915598884972) (lf 16912449543))) (node (node (node (lf 647185) (lf 139650057355316) (lf 647185) (lf 647185)) (lf 8707709976289488486540) (lf 136903762043093) (lf 3522841)) (node (node (lf 1237015) (lf 16107864148) (lf 1237015) (lf 1237015)) (lf 170427658059798) (lf 53332690034775) (lf 3424585)) (node (lf 2080595991) (lf 175926222913568) (lf 68726792478765) (lf 3539315)) (node (lf 3557138469) (lf 14832771277) (lf 17114833121) (lf 123155503644696)))) (node (node (node (node (lf 4630618117) (lf 16644276252) (lf 4630618117) (lf 4630618117)) (lf 1035923583015338118) (lf 53331750363153) (lf 1135043461647171776)) (node (node (lf 5436219409) (lf 126456722931776) (lf 5436219409) (lf 5436219409)) (lf 26941055115281) (lf 6376104027) (lf 3424553)) (node (node (lf 101715094462601) (lf 16913399932) (lf 101715094462601) (lf 101715094462601)) (lf 67623924883483) (lf 1585320401457348688) (lf 3490133)) (node (lf 53330676293661) (lf 14228750533) (lf 140203907735787) (lf 10201653272))) (node (node (node (lf 40133315338245) (lf 138549740404776) (lf 40133315338245) (lf 40133315338245)) (lf 8560118009301034123400) (lf 1531274456545771588) (lf 3514795)) (node (node (lf 82814444134824463330082835) (lf 13893173320) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751733905) (lf 68725718605909) (lf 3424565)) (node (lf 10404368998033204142098) (lf 103916399665309) (lf 195720318058532) (lf 3375457)) (node (lf 123705863905425) (lf 1477224663142154248) (lf 8523849851) (lf 1695879))) (node (node (node (lf 24740152582149) (lf 105565196386356) (lf 24740152582149) (lf 24740152582149)) (lf 24741897609229) (lf 1540282755446358038) (lf 3178773)) (node (node (lf 46732801187861) (lf 15436734566) (lf 46732801187861) (lf 46732801187861)) (lf 169328347856932) (lf 139103053766869) (lf 3408193)) (node (lf 121506572230805) (lf 140200686117051) (lf 136905372803273) (lf 3506535)) (node (lf 29139809902627) (lf 128657491869900) (lf 16980353213) (lf 85772107743256))) (node (node (node (lf 1302673) (lf 12482895930) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 123709622509721) (lf 3326235)) (node (node (lf 5838675991) (lf 123159664394326) (lf 5838675991) (lf 5838675991)) (lf 20804059158) (lf 53332690001951) (lf 3162443)) (node (lf 10805829783) (lf 7121298999747529801888) (lf 68726792233005) (lf 3219847)) (node (lf 99517145063587) (lf 13758931085) (lf 17114800321) (lf 138548666662936))))) (node (node (node (node (node (lf 286725) (lf 102265050841116) (lf 286725) (lf 286725)) (lf 1368103) (lf 663631) (lf 16980582593)) (node (node (lf 1695903) (lf 16107651130) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 136904298930389) (lf 3522845)) (node (node (lf 86871620378758) (lf 139652339056726) (lf 86871620378758) (lf 86871620378758)) (lf 101716973658265) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 14966579355) (lf 46734412161093) (lf 139104396091565) (lf 3473789))) (node (node (node (lf 73735) (lf 102265856147496) (lf 73735) (lf 73735)) (lf 10920688686960707141640) (lf 5839167571) (lf 3227907)) (node (node (lf 11879587985) (lf 13422362691) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 6107586587) (lf 3244331)) (node (lf 6789122479188201341064) (lf 11585104749883086422042) (lf 15101304993) (lf 3473751)) (node (lf 87045020344130017658339344) (lf 98531217821735768159698950) (lf 16175177905) (lf 11543830572))) (node (node (node (lf 40133852274697) (lf 109962706092076) (lf 40133852274697) (lf 40133852274697)) (lf 32438613270563) (lf 121510599237781) (lf 3227913)) (node (node (lf 29139004465171) (lf 16107765832) (lf 29139004465171) (lf 29139004465171)) (lf 434227) (lf 53332555767837) (lf 3408183)) (node (lf 119857371906203) (lf 106115557138605) (lf 196819964190758) (lf 3539297)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 8523833435) (lf 15033171975))) (node (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125925) (lf 999917878962077846) (lf 3277079)) (node (node (lf 117108525703317) (lf 16912449615) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447573) (lf 123709890928797) (lf 3547567)) (node (lf 8117414157133615939732) (lf 1144019871287591070) (lf 7449976939) (lf 3309935)) (node (lf 29140078370853) (lf 5436448781) (lf 210015244730478) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 10469629980) (lf 1335431) (lf 1335431)) (lf 3154436131) (lf 1712335) (lf 16712081633)) (node (node (lf 1140957193) (lf 12885450816) (lf 1140957193) (lf 1140957193)) (lf 12819226795) (lf 136903762026649) (lf 3424547)) (node (node (lf 13745439023113) (lf 138553498501216) (lf 13745439023113) (lf 13745439023113)) (lf 136902151184553) (lf 140202699612375) (lf 3244369)) (node (lf 35736342749209) (lf 4899512325) (lf 1135037413930401964) (lf 3383707))) (node (node (node (lf 1122439) (lf 11274936360) (lf 1122439) (lf 1122439)) (lf 1333091880732508168) (lf 5839151123) (lf 3293443)) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 14832853147) (lf 3440941)) (node (lf 7969822190145161576584) (lf 104466222637210) (lf 1892515) (lf 3178845)) (node (lf 106113677910169) (lf 1035945575865442438) (lf 1007667) (lf 12483354682))) (node (node (node (lf 79791760605864921497911300) (lf 123156845821996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318601250) (lf 118761551593620) (lf 3211535)) (node (node (lf 29139004497941) (lf 14227767375) (lf 29139004497941) (lf 29139004497941)) (lf 483379) (lf 68725718556749) (lf 3522871)) (node (lf 10477894764999764770828) (lf 139101174472861) (lf 1071984270166769830) (lf 3457381)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 2072701) (lf 1966215))) (node (node (node (lf 139271) (lf 16107601972) (lf 139271) (lf 139271)) (lf 6936768500368374268044) (lf 122060220711062) (lf 3424537)) (node (node (lf 116558702772373) (lf 117661971955796) (lf 116558702772373) (lf 116558702772373)) (lf 101167217803412) (lf 139103053652125) (lf 3342663)) (node (lf 2214846491) (lf 21475368992) (lf 1941613) (lf 3391859)) (node (lf 3557105701) (lf 7315496973) (lf 140203706269886) (lf 13892780056)))) (node (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 96218610196643) (lf 1712209) (lf 1144052860462170336)) (node (node (lf 5435957257) (lf 116561118134336) (lf 5435957257) (lf 5435957257)) (lf 35737416622125) (lf 136903761928345) (lf 3326247)) (node (node (lf 1261021641035644936) (lf 138553901154406) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1116998273120764072) (lf 53332690051153) (lf 3391829)) (node (lf 53328528777241) (lf 97926090784102505085681668) (lf 69826438291503) (lf 3506559))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 51132995624981) (lf 3416479)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 53332555817045) (lf 3309873)) (node (lf 32437539397651) (lf 106115557187757) (lf 23891640388) (lf 3277151)) (node (lf 123705863938201) (lf 44535120437257) (lf 16712016057) (lf 13422362631))) (node (node (node (lf 756688309946753158) (lf 138550008840236) (lf 756688309946753158) (lf 756688309946753158)) (lf 1417261) (lf 52232641470487) (lf 3326223)) (node (node (lf 46732801155093) (lf 15033172047) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 105181121531399715726983244) (lf 3522875)) (node (lf 10478164980977407000588) (lf 139100905906333) (lf 136904835915977) (lf 3408231)) (node (lf 1400995) (lf 1794255) (lf 208915598884956) (lf 16912539772))) (node (node (node (lf 385055) (lf 105565599039546) (lf 385055) (lf 385055)) (lf 8707709974640019669132) (lf 119311441764505) (lf 3195163)) (node (node (lf 1677910035) (lf 16644735060) (lf 1677910035) (lf 1677910035)) (lf 20804157478) (lf 69825498701915) (lf 3457353)) (node (lf 6375596059) (lf 12953575601) (lf 8389501005) (lf 3252619)) (node (lf 3020201989) (lf 15906513101) (lf 17114833089) (lf 126454038577176)))) (node (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 12396576851988690042896) (lf 3162371)) (node (node (lf 82209907429036952849055752) (lf 16107700288) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605713) (lf 6241869907) (lf 3457321)) (node (node (lf 101715094446217) (lf 17047617662) (lf 101715094446217) (lf 101715094446217)) (lf 1414162721943142426) (lf 1585320401457348640) (lf 3539285)) (node (lf 35736342700049) (lf 1630279) (lf 140203907735783) (lf 10469212167))) (node (node (node (lf 22541666164741) (lf 139649252048936) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 1531274456545771540) (lf 3522821)) (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 51133398294557) (lf 3473717)) (node (lf 10404369013426501156891) (lf 139100906021045) (lf 195720318058532) (lf 3408225)) (node (lf 123708011454617) (lf 1477224663142137864) (lf 8389615723) (lf 14227767303))) (node (node (node (lf 24740957921293) (lf 12080144436) (lf 24740957921293) (lf 24740957921293)) (lf 11068262641749675245580) (lf 1540278906820018198) (lf 3195157)) (node (node (lf 46732801122309) (lf 1966159) (lf 46732801122309) (lf 46732801122309)) (lf 169328347856916) (lf 121510733455517) (lf 3440961)) (node (lf 103914654638229) (lf 140200551866543) (lf 136905372803241) (lf 3539303)) (node (lf 2751766563) (lf 1679437) (lf 139104060407996) (lf 92369177608216))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 136903762043081) (lf 3391773)) (node (node (lf 5838659603) (lf 126458199326806) (lf 5838659603) (lf 5838659603)) (lf 170427658059798) (lf 69825498701855) (lf 3195211)) (node (lf 12819112095) (lf 565315) (lf 139104396091627) (lf 3375485)) (node (lf 99517413499043) (lf 15906611405) (lf 17114734817) (lf 139648178307096))))) (node (node (node (node (node (lf 548869) (lf 105563585773596) (lf 548869) (lf 548869)) (lf 2751782947) (lf 647239) (lf 16980517089)) (node (node (lf 1695919) (lf 16644522042) (lf 1695919) (lf 1695919)) (lf 11142328842871013457958) (lf 123709622493337) (lf 3522847)) (node (node (lf 117658348609670) (lf 126458870415456) (lf 117658348609670) (lf 117658348609670)) (lf 136901614280873) (lf 105785658223678075989245982) (lf 3490125)) (node (lf 14966579351) (lf 5167980613) (lf 132507057627309) (lf 3506557))) (node (node (node (lf 188423) (lf 105564391079976) (lf 188423) (lf 188423)) (lf 1333091880732508196) (lf 6107603027) (lf 3252619)) (node (node (lf 14027071633) (lf 1695811) (lf 14027071633) (lf 14027071633)) (lf 106114751783085) (lf 8255135771) (lf 3260715)) (node (lf 7969714099905612644488) (lf 105015911211163) (lf 15101206689) (lf 3490135)) (node (lf 87046200935750735069642768) (lf 127008023060679) (lf 16174948529) (lf 12080021511))) (node (node (node (lf 40134926016521) (lf 13892943916) (lf 40134926016521) (lf 40134926016521)) (lf 58826892337187) (lf 120960776315076) (lf 3326217)) (node (node (lf 46731190509587) (lf 16644636744) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 68725987057741) (lf 3424567)) (node (lf 1286173) (lf 106115557138589) (lf 196819494158374) (lf 3375461)) (node (lf 2885984291) (lf 8560262142083443753096) (lf 8523833403) (lf 15033491552))) (node (node (node (lf 112711552966797) (lf 117659824472116) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125901) (lf 122060287959190) (lf 3326231)) (node (node (lf 117110136316053) (lf 16913129596) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 139103053717709) (lf 3227973)) (node (lf 8117414157133615939724) (lf 1581121) (lf 7315742763) (lf 3342703)) (node (lf 24741763391493) (lf 6241755205) (lf 210015244730462) (lf 10201096216)))) (node (node (node (node (lf 1327238) (lf 13892812828) (lf 1327238) (lf 1327238)) (lf 6912532515) (lf 1695943) (lf 16712081601)) (node (node (lf 5435957261) (lf 109964048269376) (lf 5435957261) (lf 5435957261)) (lf 16040452267) (lf 136904298930377) (lf 3457315)) (node (node (lf 18143619768329) (lf 139653010145376) (lf 18143619768329) (lf 18143619768329)) (lf 136902151184537) (lf 8265145767599913156766) (lf 3342673)) (node (lf 53328528793625) (lf 5704884293) (lf 1957999) (lf 3408255))) (node (node (node (lf 1237127) (lf 13892911144) (lf 1237127) (lf 1237127)) (lf 1333091880732491784) (lf 102157552558725185994768402) (lf 3318163)) (node (node (lf 1812111379) (lf 15435874371) (lf 1812111379) (lf 1812111379)) (lf 106114751766697) (lf 14967070875) (lf 3457325)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 1925283) (lf 3277149)) (node (lf 123705863954585) (lf 1646665) (lf 679987) (lf 12885426183))) (node (node (node (lf 92919001391241) (lf 126455380754476) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 120960574849172) (lf 3244303)) (node (node (lf 46731190542357) (lf 14228774996) (lf 46731190542357) (lf 46731190542357)) (lf 417827) (lf 51132995575837) (lf 3359035)) (node (lf 85837127537679366701088780) (lf 103915996946589) (lf 136905372803303) (lf 3506533)) (node (lf 11476967587) (lf 1695949) (lf 68727732019293) (lf 2031623))) (node (node (node (lf 253969) (lf 16644472884) (lf 253969) (lf 253969)) (lf 8707709976289488486564) (lf 123709622509781) (lf 3473689)) (node (node (lf 116560313385109) (lf 123159530176596) (lf 116560313385109) (lf 116560313385109)) (lf 103366241058964) (lf 9298167940976811278492) (lf 3375433)) (node (lf 2214846487) (lf 175926222913568) (lf 8389501035) (lf 3424627)) (node (lf 2751766533) (lf 100344827939109294114897932) (lf 17114833145) (lf 116558433779736)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 127004935774371) (lf 53331750395977) (lf 1144052859925168320)) (node (node (lf 3288604689) (lf 117660629778496) (lf 3288604689) (lf 3288604689)) (lf 35737416622121) (lf 9150593986187843240136) (lf 3375401)) (node (node (lf 1261025489527685128) (lf 139653412798566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1116998273120665752) (lf 53332690051105) (lf 3424597)) (node (lf 35736342732817) (lf 117111747322053) (lf 13503516619794991923246) (lf 3539327))) (node (node (node (lf 13745036271621) (lf 16107503656) (lf 13745036271621) (lf 13745036271621)) (lf 8560081976655523119240) (lf 46734814781461) (lf 3449251)) (node (node (lf 5570224147) (lf 17046683715) (lf 5570224147) (lf 5570224147)) (lf 132504104607917) (lf 68725987057755) (lf 3375413)) (node (lf 50031738724379) (lf 106115557187741) (lf 23891640356) (lf 3318163)) (node (lf 106113677893777) (lf 1477224663142154308) (lf 16711884985) (lf 13422878792))) (node (node (node (lf 900812294115631238) (lf 139649520484396) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941055131685) (lf 52232641372183) (lf 3457297)) (node (node (lf 29139004465157) (lf 15034081376) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 10478164982626875768844) (lf 106115691405487) (lf 136904835915945) (lf 3424615)) (node (lf 1351717) (lf 1925327) (lf 1711436586065690716) (lf 17046683655))) (node (node (node (lf 9961593105864873607174) (lf 12482797626) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488437388) (lf 123709622509769) (lf 3244315)) (node (node (lf 47830433718291) (lf 138552693194836) (lf 47830433718291) (lf 47830433718291)) (lf 20804157462) (lf 53332690034719) (lf 3490121)) (node (lf 6375596055) (lf 106115557105825) (lf 8389500973) (lf 3449251)) (node (lf 3557072901) (lf 14832738501) (lf 17114800369) (lf 16107372568)))) (node (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 132506252353737) (lf 3187075)) (node (node (lf 10805715085) (lf 16644571200) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 6241869851) (lf 3506473)) (node (node (lf 119307280490633) (lf 16913465468) (lf 119307280490633) (lf 119307280490633)) (lf 1414197357163462698) (lf 12986944728738600452128) (lf 3359063)) (node (lf 53328528744465) (lf 56630687899719) (lf 9372026984762366017742) (lf 10470088732))) (node (node (node (lf 40133852209157) (lf 98967589650476) (lf 40133852209157) (lf 40133852209157)) (lf 1400875) (lf 1531270608053633044) (lf 3547567)) (node (node (lf 15944596496403) (lf 117661166649416) (lf 15944596496403) (lf 15944596496403)) (lf 132503030800529) (lf 68725718605853) (lf 3506485)) (node (lf 10404369013426501148690) (lf 103916399599773) (lf 1892455) (lf 3440993)) (node (lf 8265006124671624773776) (lf 110514274869385) (lf 8389615707) (lf 14228185172))) (node (node (node (lf 24740957888517) (lf 109963242962996) (lf 24740957888517) (lf 24740957888517)) (lf 11068532859376786292772) (lf 1540282755446259734) (lf 3277077)) (node (node (lf 83417800140907063963435012) (lf 1966287) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387137825643986964) (lf 139103053766813) (lf 3473729)) (node (lf 121508719763613) (lf 140200551866527) (lf 132506789159081) (lf 3211631)) (node (lf 29140078338083) (lf 5436448837) (lf 2089087) (lf 94568200896536))) (node (node (node (lf 1695889) (lf 117660227125306) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 119311441666201) (lf 3440925)) (node (node (lf 5838725143) (lf 16107880534) (lf 5838725143) (lf 5838725143)) (lf 106115288703145) (lf 69825364451415) (lf 3244363)) (node (lf 14966595743) (lf 581699) (lf 132507057873069) (lf 3391869)) (node (lf 99517413531813) (lf 14832738445) (lf 17114734785) (lf 92369446043676))))))
set_option maxRecDepth 524288 in
private def p2296210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c00b872d8e5a28bc411472d8f4625ac3964a21800a00dc17880930122005400b8a211466288c3f24a33806e1f7c10280150026005c01a8233145e1f82119c2af03fe0bfc119497392e61d22518c1ff05d9288e5118538944f289c4224a2f943a0b7a516ca2d055e0acc44e4a2d90860af44284a2b8f52003a514c85b14022252513c83f14022122510c00505e2081401d80150026005c01a8a2105be286c512c53901260244511c9550e91286e0408a1b111e217c42282af03fe08ca510c015002e287635e86390e9a14e250dc081143628740ff885b055e08ec50fc56110dd287611c82330ac20abc44f4a1b810220fc3d2892f047228662b08852942f24cc36d4a158f4a003a4fec1f9001d27be26284428d471dec351472d904e27fc26ac34505d10f761a882e8863725cc33e424d8e2e18dc33f815681030c14185885a80e321bc50088f4800b03cc102806f00e200dc01c82f10002000c4fe810107ba114c12a81470126024401d808b00e600540098011006a001c002824d06ce0da436c86db0c8218d43b5867d0d561ae40ab826105b2127c2b389ef079a188c37d87010d22187c31582130e5a19e429f813f063615dc4c184d50a2602044f6c7f905831fdc30087fa810318bc50789ed141e15e404080858abe158448c4081825a06fc041823b058204b40df8081010a0eb42d383c493ef107c1e249ed906227d4411462f90be27dc45e457986220c14437424d81e601bc038803705e2000400189fd02020f7404a8093012201cc00a80130022001c002857905b227b435b86b90d761bec38087030c8218d431b861f0c5618bc3b5873d0cfe1ab439686790d52055c130824d027e0c6c2bb85b1084a115429084d494230c44185889e941f125424588f48d4f1ec4007457981e6081401b8039007600d42bc8a15142227fc35387b7105625a644788c5057a25a22bcc039000203cc102806f006e0bc400189fd02020f7401a8011002e004c00a803b0122024c2bc849f00e6001c21289fb0ace0f34380862b0cf204fc18d85b10ed61904389843e94171ddc3a54a078f5a003a501c835140e1244096457982ae19fc34086370c721c5c35782610af215dc50a8a1113fe1a9c3db882b111e23241a489bc8d4f27fc5008831112a280c4794579884a11021eec093012200e401d8037002a004c008803507b9114633c87630d4d0f762bc86350db60da41ee82d90d7618dc33f86ad08a115e633e86ab08a3055c1f5826087bb0f742bc82610d5e18e434081570966132426784d308a21fec3f2860b0fe511462288a0f141528563f487e50fba284e3f087f705fe280e2af8a029423217c4118a0590da157c502445193fe284446088bd0732121c0738450942328044778895141b12445064a0f90ca216c411886909160c2c506c1bd0259282e44788c10c162322504c6370e2e110a4fec071000a198431186a3049a27bc0498091002a004c00889fd02ae1a0431c86af0af20982503c827037a20d2502c85b104621b41858a03857a08ea500c0e7091604aa4ffc301060a209a4fec093002a005c00883eb13f7098435689f98c6e1d2c29d49f793ea123446349f593e6039c09549f386120c1441c49f1892a11fc480424d879604dc12649ef8dfa19d4039806f000e000c09f8249079927b616c86bb0c6e19fc356815704c20fac24f8567079927164e2836a93d726fc39d49e992ba1a5a4f3c3f70731279600781d105d1278e08989e18d861e3433449df80ee0f3432689dd8ef61bf24edc3d909dd27661c1844c93af139422549d589c6112a4e9c96f06e5274628e89cf8dc21d063a18740939b0c244e5c48d0b71272628e877f138f1e0439e49c5935a17924e1c371135b26b43c547578eee1d5a366c63f0d992706262819b0a39176e2ed82ea937f1e343c549bd925e0ba24ddc7570eee1e424dcc1d5001d06060c08104936f050c25849b589f214724d9c7910d8f1ddc36349b18f2226be3bb8722935b1e3436c49ab8c7e1b024d4c6b9134f1e0433549a58b6217543b589a38f1a1df24d0c97b0d7d267e26885d4837706ec044499d8ed616c2321c077009a192c3bc8642933703a4177499986760bba4cbc2cd05f12656376865580ee18cc32a4993899614724c8c1e505b5263e03280aa931b07cc16d498b863e174c12c836a931302f41754987858e26160f682da930710942d84981890222fa4bfc1a106d925f649d878292f718ec38d4979858e0b724bbc4d909c20f6a4bac96f06d925ce3c086da92e306841b685d512df1b6c4b6c7810efd25ae0fe800e92d324bc119496783d2082c29b854512cb1d1c3a9c78d0ea5258e14c820b06d2258617a895f8db225763c686c28a630744298495b8eee1b724acc15702a2017c09a813312af002c03b86210ef619324aac6350db60da24a9c2c505c1189e00586258c4e18924a8c2db129f14dc4a6c6bd12971da43a649498e9a18e435e8944928f0b1c16d4945858a0b6a4a1c2c505b91b8e31f86e292831e0438a493f817a0bba49ec00b079a18943ba86fe927718dc35d49398b82174a318c00b0c6618c249bc143065d24d636182f692671e0435c493180ee0a8432587790d6524be0fd800e925b20dc436892b860e16e2494c87910fa249e1c4843a924b082c2a244fb81fe13ec22d85af05ed13ce25c84f30a39) (q (ReplayFast.packedGroup 6 0xc44533881b062203c21bbc001012602440098011000b294c0a64001806a00e40798377007620ac01b87dd0002208c00287ff01c618ba31ac5770bb118be41c89f3092a04aa000c039006e0ddc3ee80050ffe295c41381b3007620ac079803514d61afc31d871b000220c450780e5024d0dde01b862f002e004c048809506ee00ec3f480050fb618d43fc49bd8f3626f231ac79b0c6a1fbc33a87f3144a0d4c3fd84c314a1289618389bc8ceb1584247892a8c6b0c1c0748a248c5f00d400880170026005401d80390122024c04a80f3000a0ddc311c305094a038c092812b036a188c24a8a0f0fa2242c51f87a506a61c5448f863509862932311c30501c604ac16b87b7118e18bc2408a3f117e0d4c1a78425119221142bb843f04c228d438b44a59016288c40d40038ac224aa000c005006e01bc00980170006000435781010cc2188c33a813b094a127c2204377800a03cc04a8091007600dc00a8013002e00d41bb8a7494f7179c53cc9bf0ef929de11d81cd047929d653887e90fca1f843fc8a738ac20c3411987ef0c0a1fec30887f309860b8c52786b894e3284453888c71036227c43781b3025a283c53987a494e32844538888f10be202c0d9812d091a120445e88bf084a10fc539c71b0c761afc4a94a71942225a21bbc03b06ee295c42f4a6f934210fa1bbc03706ee295c3f04a6d88fa10fc21287f086ef005400b83770ac221bc29c874d0c721af4535c01500260b8a4aac25104dd0dde00280f30126024400a8013006a2554533831106ed29a6275844a94cf122c09580e51492206a4aac09301220054009801712a9299629783da94c72684170495592aa29542bc495592aa283c2dc88f492ab298c3d289550e29298e2dc837794aa21ba002c039000a00ec4158377148320e42ad88369407209c1878a030a721d2c31b867f1486181441d4377800a00e401d882b006e1f741bb8a4094c30d4452fc1fd05dd0dde01a8011002e004c00a80390122024c0798005007620ac01b83770fb9292e0fe83dc86370c6c0ab467d8f0219f2320ca1705c50dde41c849506ee20c44fa8a5510450dde41c83771496208a1bbc3770c82134441a8603107529762b685a894b707fc52cc2b3047929163f7892b091e29143f94a578126024400a801314ab0b8c4aa86b894a70c6c1b94a25925e0bb2002ca25000925ce4b98538945f0e9c2344a278b76287e2bb85d2943325cc29e4a0589a228062e085d48f4b1abc4f845278b5617520dec1bd148d06fe29381be800b00ec01b80150026005c01a80050e921e924fdc2330fdd1e963f287e90fc228143d244d583fe13523d2c2ff0f3624bc11e82bd0fed1b0e3b48784846712242dc4005800a00ec4478a1112d2227a0dec3c507860e5c211400580760014463803b006a0c2c0798091002a004c00b80110a721d2c31b867f037a23045218605119106f60de84930259074e157823303fe0d1436181d3001d1d261628a2e8d8709b4137840100d10d661ac808881e31254042c0f10255001601a8005010a0c2c157823d047607e4018800e849b0b5c12646ad851605f40444685881a103c1e24641898a0dde0ab867f0c6e1aec38b82e10b5e1102003c63f0d090016049803b002a005c0088005111e2114003824d8f6e217c03989fb119101ce1a48a3e800b03cc048803b0116004c00b8011006a0014421807314321e94423884310a60c2c24a8a0081030aac04440738616283442682d7049a289a002c00501e6024c048808b002a004c00b8011006a0ddc003808110b601cc50f820284bb1e043a440738f52218c1558089035a04b424a886e800f0014049809100e601bc00a80130022001c00182e30d6e1aec32086370d8619fc356815704c2097424f83eb0ace0f34380862b0cf227bc09f4a01825a06b404482ab040708f411d81cd04050dde1bb855f14021f3451f4a019402227251fc305137928a60fd82e894030d245004377860a0ddc00680310f6228fc11d4a0193f6246a1bbc30514020b5c1bb8a29125e294a4fdc57713f5294e182823d057a23ca1bbc92f060a08f4174837713f614e42bb87471142190419e86c310ea27be16682f486ef0c1412682bd06ee04b424889088d0315dc268868104c109364f784c5049929465198442949f18d4526c73d0a45288e1828969892a0b662b085b8800b024c0488015002e00144b48a2305b1292e41c89f3149312542dc4a47878a0f0c1f8839a948b27bc2628a328e5b18dc39f42d9807200dc3ee803b10560bc40798093012200540098017002200d416c872d1041290e26581569483209c41c849513ff0c3c2dc46af884a10fa16cc2d9104627fc5008a031062131412e868182ae1abc3b4868092d328944b44a138a16119a4b4c0350022005c0098015006e00ec01c8091040a024c178800512d228bc5094a378cc2286e3bd86749427286c3ef87e504661f824b4c2d912d20da412e86db0d571e0435542d985b2097451a86ba92d325a43f48a130fc928162af87f692d325a4502885e92d3020451b87b712d128de0408a3703f629042af8a3c948307ec040823b147628fe15e8a3d8f9a003a51dc7b1125d28e63e8800e946f021411c4a358eee1ab2519c523138f271c38a4a218966112a002c005144228cc512c015002e2892519c039006e1f7441082f1002a) (ReplayFast.packedGroup 6 0x7ac31349dd8a0a0f344ee87308c4318840054b198da21e043c746d587120ee2367c58f0521162e37286d487b30f441ec858a8d5b1e3436740a5814a1ab2154c2b90552022258bc6b7133b1e344ce498f80a2263a58ac78d084e2672312c0dd06c704ec00586250ced0d861b1808306c11bf61e685970dfa1dec3af4b1389e2118a551caa305b90ffe1fe83ff04e52a7e54f85d486b70d6c1954b118a0613fc4ef4b0f95ee10ea586c20504751a2634480769617146c1d88458834b01dc0d286898c961de43444b098b56249a49ac78d12692b9606d8ae4960f16ec2ea4b05840a0bd2235c3a708d519463b1865096071794580c20515ff163c2a64afd858a299a57dc881111613e443f498f8842263a57cc5bb058a2b92360c6e50d82250a57bc4370a712bd6212843c95e7104c207854c95df0e7457746bb8b761aea578c58f0bc90fce1fb83f307812bbe1c183c0857700c4019854c81030aec0404aed858a2632575c5d515d316ac21d4ae7884a1172572c6bb05b9253607984668d771aec4a685d495c703cc570c4f108cd2b7e0fc825104d92b762dd85e68dcf1dd43734adb84fa0bd256cc1890a452b5e029823a8c8b1dd43224a4f892a158402983c68e5b03ec0ca845b0e47147439687228eff293c3bf4ad588f2119a569c2dd15a3268421e4acf8aba16e2566c5c11597132c2ea47058e0a0f32564ca99158f257c1b64ac586720bba4d3c5b90ab6185a35cc0d5098604644d386b8958729144c1c9830a6d19c6338811895830b1417c46718ce21d0c35f82dc957f11c42254abd88360eea55dc0bd02312ae655980390ba92ade39f8522956b19cc29b43c3892a158402983c29567130c21e4ab1859a0da4557c95f15312ab62d5843c955703e407a8956955307b44a94aa7871214d238ac34f05d11ae635c8715154b0b7c551c5af087911b6278846c9543175c54fc03908792a7650585349537157448e4a9981f60bda194c14106512a5e1cf8546952b174c549c6730a691d360ca85228d871744339c6c30e9919b63bb866c8c7f18fc339464d8c9a01da548c9a902312a3e07382ea951b03a4175469d80ce09d231cc6390d391a6e3bb869a951708bc1b8895b92b61a6a37fc6ff07992a260c9836c9307097434c476b884a10fc4c187130f1a1daa543c1a102252a1606d8a83898a2a061c4844294ff065453ec04902311cbe06a843e83cf079c11747018e5e18ae1e6862b0e0129ee0798a2e84ef019c13b4a7584120bd2539c20b0a8d29c63a1867094db044c535c3690377256c33641af835e06ea533c20b05e9295e53d85d294a717042e9896f06d52946013802905f1293653c85d4948b082c1134a418b5a271251fc20b045528d60d089d30ba528ce26d844e8e3f0354171465b8f1a1c7a30ec33305d1038600580e10c3a1de432d45098a12118a4d1c9a30d9d1e2e3c5878d0d6d28964ae877c855b0ab40444a0d8f3e280e296800e8afb15f42c183da8df70e9c231461f8c3e1bec1e649fb85ee0bd407e8211041e255a257c32d095e17b24fac5bb0ba525363bb87828123024c04883709257061425785108f6f109422d47a5877202541db471781aa0b742d7843e8d03171c18f462f8b5a179a0dfc5ad029f14e44a682da81e307b4437403b8b82274c2ea40398f0600de3bb8716802705ec0df401184a20caa002c5ad0ba9000601c8037000a1f7401d882b000203cc0498091002a004c00b8011006a20e424a868110761e94411862f13ea038c41887ff09a203c40a747a580260054048809314aa00e400280350022005c0098015012203cc01d882b006e1f7441c8495104e0c3c09681b314061ffa340c839092a1a0441189f3148216e2340ca550c4718144134005802a00dc0498095000a00ec00880130122188c34087f88e97109c25d84408e37005c00a85388d0715b42ee46818fca1fa42b0830d04661fbc53987e10c0a1fec3418347068a1f6c34087de8d071f843cd8a248cff1bf41e6463b859a0c82311c005006e004c0488015012600ec3f48017012a188c3fc463381d229a2311c5610c460c1c31989fa8c6f18ec34146338f3615842188a45125619d43ed87f3144a0d4c3fd84c3146629b2311ca550fc10dde1a98376894b0d4c1754377860a0baa1acc2c705c10d5e1ae835f01110aae128832e854b0394534424d8cce0f34319870483a70d5c1ac414d89f2179a042c2a50111001600080f3012a024c04880390076022c00a8013002e004401a8085000a051c3114073860a01c607182ea800b03cc00280710f6e223c0e9824d108901c6252830505ae288c3e88071113e074c03988530d02247a002c005094902160498091007600540098017006a02140a382ab029a295442f414d806a005c0098015007602140a3814d055703cc538414d806a022c0798085029a295c437421586ba0caa0a6c561092a0c4409580e5029a00cc523414d8622125409681a90ac21a14044800f042a074411c40858002024401d80150026005c008808510160534078c67f0c6e1d2c29c4085800203cc048803b011600540098017002200d41bb8a71142203cc042848b025a25a447187d1113e003c0d68089055629dc2af8918810b284407980f111ea227c506890b098a053c33f86370e2e1e9404240f1942203cc078437781e600d41bb881b0ac2))) (q (q (ReplayFast.packedGroup 6 0x44c01e804316621c4c39682f50d8a1ac4340824506391cb61048b2e8e372c9438d8605167217bc40384c50f36228c23e8897084a1cb238dcb25103a1f4c45a88e5019e1c6c247847d121a240c262819501f62cd4089472d89f21cb238dc99511921f4c45a88e5114218444868049019e13140ca871a8f37065426280cf0f5e2234448888f00921c6e53f86690cd619bc4ae867d0c72055c02e871b0f1a2562325c2990c9622cc47088871036033c0c9836b0db21b7433681191662044a325c2990f36123c23e864b100a205440981a11561192e14c80cf03260dcc36c86db0dba1b8435689410cda1d0408c8113007a010c07d887f11f60b3432587a28f370a643df88050f3a2034404880b059a01241b586d90dba1b844ae86ad137e19b434d874115321e344098479102a06843dd81170186034c07c8b3d0e671e6c07c8aab0c4e106c39985230a4212d42834b3d859a171c34083210bce09142518362967719dc09d44a7894e2caa59cc6050c06226259bc60510852cd616686690cd6257433e82f50f1a055c103805d12b12cce12089569663010c01e82cd12ba0bd43c68b2f840e2aaa596c1e90a6d2cae55b889f1653247c593c60912312c9643a860511112ade4ca8a759142183c48d49958c0a258e300889c8f8f19b455b47a3819e1314221837d0a461014013831c8e37081c0ec822a8c87101c4ca83a4894f129c3c0457189e2142c49084bd8b8e179a253c4a7097a2004402881b0fb61ffc14c82cd06d61b644ae8a9914ce204c3d18816897b0ebc25e8821104a20b43d088290fba20ec41c82cd1512033c0c986d90db61b744ae86ad0cfa250412e866d0226046407c85710e360c74321820d05e915c602e8157098a180c41a44bd93da033c0c984bd10820b3454486d90dba25743368a9914ce044c4258a7b109d12f60c980cf05320dcc36e866d022603cc07d81cb110e24043ac8243945e244a0e5c193019e0a641b986dd0cda0464021803d004a044c36d89410db21ab40e588b511ca222418e82cd0c95072e067819305320dcc36e866d02260464021803d004a1b6c4a086ab0db225740e58243059e081c17a424390f621dc07a8299019e2aac313820905ea16bc21e84cf097a1bfc0f482430ae2097a0e5c193019e0a641b986dd0cda0464021803d02261b843a086db12821b644ae82cd0f1a1f1c10381d9048a072a3e3c0f901ea1f1c30187768f8f033c2628523088610141be8aaa894f129c40087db0ffe202c14c804906d61b7434d879e894f1f1c4108825105a1e84414882b0fba2a2406781930db21b6c36e86ad128219b40898119007e011418e81c30ded0c7607a80cf059a18c45558241063a0c7c25385ab0b9210f426787048f8f1efc4f647c38f661fe23dfc0cf03261eee1b686d90db61b744ae866d0226046401e80490086229445c884510f21e341668aab0c97081c0ec82450c951ece30087f68f0321f443288f70f0223d23d1c5a101e6029a3cfc1e9045d1e06424878110611e6e10381d904491e0640887ef059a03b43938781112a064c4b1852d11e11e361668a748f030d2418182ea8ef7132c0cd81508ef320b441489568eef22b446a87c512ad1dd6157830b06f51dce162876d05ba0dd649986c4864f0cd4193837504e50ad616482cb0c4d0a9e19a82a7056a0ca23b8c4f509f218ac217899c8653074c19480888edf12b41974125825e049423a81068edb0b1417b4769858a0bd23b1c6270aea1bfa3b0c2730afe0f6a3acc2cd12c51d0e3e3800e8e6f1f54007472b8f36003a393c7bf001d1c463e1800e8e0f1e7c00747038fb2003a37bc7a3001d1bd6019800e8de71ecc00743ad881e0eb21d4c40f07510eae20783aa8daf1eec00743a5880e0e921d1c40707450e8620383a0874b0dfc1d243a386fe0e8a1d0c37f07411a5636b86948cf71b5c33d46678dae199a323c6d70c8d0f3639b83cc80ef1cdc03b400b8e6e002a314c7630c511bae3b187608d271dd434946638eea198a372c7750dd519fe3bd867e8c431dec310465d8ef6197231ec7790c7905e6372817880471b9401146a18dca1a8232bc7770cad072e3bb81ca8da31ddc37946538f02194a325c7810c951ac63c086d087df1d0c1f7468f8e861c9a346c7430ded193e3b4864e813b1da404e468b8ed21d62343c7690de912a63c684a8850f1e3414340bb8f1a02ea2d8c7710b6119663b985b08caf1dbc2d846538eda16c2254c72b095110be388842e87df1c1c1f743cd8e060f32143c6b1050d072e34681ca8c9f1a3c0e5464b8d16072a0bcc68702f102ee32c80ba813b195c04e40778ca601da31ec64b00ed18b63278076804718f4011400b8c5a002a314c62900152aae0138aaa8dfb102c37e4643804a190a053c47d145d004e05380128b430b3417b42138052084a217c381085d16662058598883b101420e45978816165a283c4090a0d14162048504872b0df41ca404d804a0132025c02500950e9601583a4874700ac1d143a180560e82080c0270201015e016805680ab00b402a4423881a108a083c02f020d041601781048433104c2d040318062086210dc0310435144620885108b3f104c2cf450f8822143a495c41112550606017818096472ab42ea4b21884a03ec22d4b1f8cca1946328807695cb13445724b1d8986175258dc2cb0592) (ReplayFast.packedGroup 6 0x102c20485e297270e044ce4b918b8e2e3e27e85e6971b077457b899c971710a44ce41cb839620ec41c8b898c0220da5c3ca610ded2a1e2d089e1150d2e1632b879096bb03ec27c8b5c970703545b74b8183ee14e25bfc1f305c12df65ac89ad06d9192e247864a96f709745a24b7981e6044a5bbc427096a10f25bac5850bb90b0e041807b05852dce0d0836e930f14b451c472f8db624cc4c346498a721d443a789ab12f60b7c2d7872e8c3f0964340406384c2097c03182490c3e19225b8c93305c52dbe5b4897896db07b429b4b6b83422da650b836c8c17182c0894b678dca0ad41d082df0a861a2c35e4a5583ca29525b2c41d0c3e1c225b1c7510a712d8643183da96bf06840c9881496bb1094543845b0cb619a25adc94108852d662e3814c969b12d4260870494eb106c20b899487bb075c1ee81e90fbd192e2aa85b88397072c3258a74874718b437283a2968f07b45a2c3890a712cc61a382ea94eb29d448f464b8396192c4f6cb27113d0c9603b86510d5219e4125813b0649265627a84fd13bd1eee021819f02311bae5308a388c97072c4ca45f5807a08aa05dc42901ea02ea2b8c4290879072e0e5891f11ea1fe4443857101aa25e449986db06da068448c8607121515c60e58887059a0d9c18b88e10ff223d448f88b310de17d4429871b0db21b744ae89bf0cda2a64533890112261bac325881b0326033c3dd811313da0e9c079890b0ae21192375c71b0dba19b436c89bf0d5a257447088b306a61bac49085f3121626244f6c1a1150e2cc408c45f58396247c437836713d9072e0e585f511ee1fec44480d512f224cc36d836d03422d1a59ec60110a1281e38d86db12662642399c0d505b917d63d986030c0217d447944518276114412545f5858a035416e89330db60db418ec1a11211072e18e88f70ff6222443885f510aa1ccc0e5881c8e671fec166871b0db2257454c89030d5a1e3437087410dba1a6c33689bf0532239445a87d311ee051c503847d08f2232448680490342045c08c80f501a62cf43994a07828e1fec166871b0db2257454c89bf168a24342fc89230b8e168450385e701ea03e4251813b0a0a19ec39c4b45859a1c6c36c895d1532240c36e866d11ca22d43e988f703422d644648b4516992d661668a9914ce24544818555074e11a40798117006a291a59ecb3d00de188a2fac5f511ed2d5e296873696ab171c2f2832505062d4e2b4879b80ee1d942cb45f5859a1fec2fa881d0326033c54486d90dba25743368a9914ce29f44818915119211f43cd45f5869e17d42db8b518e6e2d3e0fe82e88beb09543fd85f5169a0b3453389151532240c47288b50fa6168407980a711922d1c5a2c5a101e6171c0d08b4506e21b644df8ae10bcd2d1602482cd05ea08242d080f914ce2a6414f86230c86034c5a245f58bea2d364918b4b8bee246a2fac5f5168f243459bc60d123517d636387910b8e179c2f2895d0db21b2c53886c50d62051c16687fb11ca1f4c0d084fd09ea0dc414f829700ee19443548679168e0c942b4824b03861cda18ec31d0bea1efc3d98601166e16dc4368b49949628f259bc6010bde180c12a8b370d8a1b2c4ae86c70d6229c436c8791123a0b340a385c70bca179c2058909034213f427a8371053e0a5c3e580770ca21aa433c8b47064a15a412581c314792d1e09d80af01ea044a59bc6010bde24741668a671532180430185c70b420bd452880f301f208244798b37121206841b8829f0442190c46e88b111fe244439680a701a623145a2c119071619be3378b438d0e0ee259bc6010db21b744df86d10bce13c447f8911014e1194462839d00921b52597c5690017002c354824a8beb17d418ec31d0f7e051c1668b2f0fbe2cdc38d4b4186a62cfe300886c965f17bc3008b2f0db2257435689bf123a2144375c78d059a299c2e385a10bca179c07a80f90dd52ce60eb82e8966f1b644ae89bf0c061fcc2f787fd0b8e16842f38a0702ee13e427a8b35816a28de09d8a3702011bae2e38147140e1a042518249027619e43758596965f1c6c4284b25875614b437a4a0785320dac19086b10db524fe0eb893e8e370a641b54623859a188c2d045f586ce17d4592871b0ff61f842db8a4b0e551c6e3c0871b103a22240678193059a0db436c86dd12ba19b454c8a7d120611f4464471b8e3621642db8a4b140d1c6e2db86030e36200c52587068e370b340c98a890db21b6c36e86e112ba250433687410e351e0625388f68beb0d9c2fa8781164b247c43789ed862e25665258a388f030b043c088890f7f180444247818f0220743d1c60110311e0616680cf03262a2436c86dd12ba19b454c8a6714fa1e04481891511921e6e53d81128f03064c54486dd0cda0b3436c895d0dc21d0436d89410c061c6e0678119022600f4021871b098a148c221840506fa188a38dc8ad11aa188e39682f48c172b8c28e45f591ee23d4253c60111e50c763c084a7063a20943ff883b1072188c3ee80cf059a064c54486d90db61b74370895d128219b43a08a99023220cc23e8479105620d42628523076a110a18ec4a70f020c7442988550fbe2cdc40080cf0f7e2a24247847d0dba2134425866d01f62a1a18ec4a713da1e04325871b113e22cc48f87cf11c2221c40d82cd019e17d43058921121613140ca8b350232)) (q (ReplayFast.packedGroup 6 0x2162524ca4910ea31d444587bf111216ec64488250fc630a443c887718f6216465d87890f2e174c2ea85e515ba0fac2b2849b19a72614668c6fd12761b745ce4cbb858a1b8c4d586cd19760daa4a7c94f1309333e25b85d8949330a443c8c97149133364b685d294931f8c1878c29149221e2644cc2910f21f8c2b08311149130a63f18c2919122092665c38909862a4c2ec4c8998ea322238ac1ff0e2932266448311199132263df88890902124c2468c8910f933262dc8cc78aba2212662c5570b71330e0d980e502512c7636d896d1639330625b8cbf8b7e175265ec5d50ba60fac25b86fe98531f8c3df888918520c3c184887510b20b1465a88850c1a17dc440888b196e0db436c86db12ba24cc65dc2f5043e0b6a65bc5bb058a32e417a821f05b61adc49d89bf0f0632da65cc5bb0d8a1b1c4b68791196f175428b8adc996b0dac659c6db12662612658c9410875321e0f68389037e2e32614c7e319562204614887f09020ebc3df88890f5a16e464388850a9e17dc44183ab1116082c2dd85d50efa11a44ae80f305f5321e2618c8710f930a66148883196232144424cb188a6124c246887d110a1efc44485f7191132be2a7888498cf0a7c6334c29985231da656ccab110130a66148cab8c1a2212614c5df073e114c57d8c289953183c4424ca78d16151a548c0cd03262a441714ca5817a2882651c2e305b6328606882b4993f02f406689d710093276326862d0c420ad406082dc8f8f1f1c08c4c9b89862b4606a8ad10f121e0c4d5803715452b4606a80050baa1ccc2d58ad099331efc44486af088621fc26184791101325e2ad8884983f07b429e81bf183d2cc65988804992b0e0c2274c938ac208ca58dc2e316360b7255cc42509862ae24e4c9c90ba906ee1b681bb022d32460ca8992991f155c2a64c8d8baa182e3058786981b30341de4c5198a21cf216cc47d05b1322e3398aa6991321fc21288810986222c57d85bb0baa1df43c187870cb600dc585c741161610ea643c4b30996112c0728804990b153c2dc4c8387a212ac6174c81817a112a63fc96d089612cc2ea4c7d8f5621dc43d87970f1e1b8c4b68b9b0ba6175432a84b707d615bc3824c7b8612292263cc34f05d531de4458c758bee2212639c97513e9168e2d185dc8eb71d6c22f49e393c61db2638c46918e2118a629cc5312fd31c60c3810498bb1b2c363868f0f223172637c0e70895271e4e3843a98cb170c6324c6d884a1162635c7530ddd31a61c682b498cf068c1b94c658b8a277a2f1c5c50bc5318e07d8c61953216bc22d4c5f92fe1b6432d89bf18bb116c2d5814c98b7257c3b64c59939e0dc262bc6db1266250a62ac19b01b60dcc629ca1705b92616162898498a3250421e4c4f928224a2324c3890c91313606a8772989716041ed464981aa19224a4c9490a710dd60f6820b058a0bd41ba82da989311a443f4c47832a044a622c9bf0299310e1cf8c288eb71a3c3ad49e793ce112a620c19106d930fe4d082dc987b25bc2e949618342300c1b685ad12c130ee2398462986b0c1c61a4c3983ee0b7a61bca9918262c8215fc0db0ee50ab615f82ac986b07fc19c82e88e2f24cc4a0871698670e8437286fe8c9307b4324460b94e21d0430543c7883e0f1a618c68b0d9130be1cc8446985b00f406581188a0316b42f2442d88ba117c21686270dfe14043164c2b859e0b443104c298416151c3ae875b0d9a1a3c53385af08b11c8e3918b2093a7274c2ec4c27868e201201cc5d500722bd2612c66d0e7d308e0fe872698432cb42bb8c1f92961e142e94b8d898617543c18a0b006e1df41c48a81154e305421d85750ade16bc2148af70e0a2e340f786309413033c2688a0914092cb62bb8b2c983b07f43a14c1b864202d460cc31f0642159c09d867b0e09305e067819314f9305621384bb18021752609c68f0d9530462618c0f94121742606c6870e31302e1668b5913662a62604c1fd0d4d301e05e843e980b07f451e4a9587122a52601c4c312e112a609b84a8941328243c14c018f0600dc21d4bd991aa2f6251ac299146921062bb884097ff10a421f4bfd89e22b725fdc5c1143d2fe60b781770a3905b60b6836c97ef0b4c329416d82da0c825fac27f0df92fce5d6853897e30b343294bef85322dca5f6c6ff0dca277c28183a097d71f7c5a7872a97d309745f3c39317cb07bc29c4be38aca277a5f0c2cd14cd1ad62b785d285471ad41514bdf884e10ea5eec5930bc92f6e3eb88b713bd2f663e288ad13bd2f5e40c834f10a12f5640a834f10991c060c780f9022d135e38084d697a705cc1904405880a102428d41e787020df421d41d983b2189c01e81e683b30764103822697a30bd439682f6979f0e842a34bcd807a07bc1174bcb8ad2092a5e4c0f90b412f1e061893c978b239c1ed4bc38b0a162446f83da9783010c1174bbf856a1bfa5dec14701d92eee0eb82269773066c1b642d585aa10a43294bb7844e00541164bb5859a2e4a5d9c4b50a392ec6371897e975f009c0128116975b075c1774bab87c20f7c2214ba986a20d4c4004ba794e21b841b64ba58e0a18c4169899c97470a5c1b84ba1880a102429043e7887a0f9c21f4b99973214125cfc18d06d92e7614b836a97370a7c0ce83709733109c24d843c8953109c25a84f509512e5e0b885e6972b) (ReplayFast.packedGroup 6 0x32a623784e3185d15f6471857c994f082c2304c9585de0bb41a2831699132ab42e84c77869e266a630c1ed0596030416f46b58b7a1ad225cc4b909ea14725b4c5dd0ada14d256ac0bd192929261028768910f2ad451344bf897e32fa43fc6e317711d262258447017a0e0c3a4487d84fe09f42a2487b818a0b7243bc1e30c4d21060f6853c8b0713b42c185dc835706dc0d54235857a0bfc11a4277856609da0d5c1ab0111209608a88868f7f16b454c477f84ba2cb2392c77f0bb1149e53c85e4822b04544128a490a4e31dc392830d060e21d442c82c5021e31343b68ad512ba1b644bf410f821a043c5b482dc8e4b04544128cc70e4a29243df86d912fe32b23dfcc7718c21efc44485bb0a4e00d408a882510ee21ec4ae89bf15ba17942b28c8905260dac36d8933128225b42ea83eb093618ac39a887d040a08e40eb8841128a2162420c115104a1efc420888890fb149c52487bf11120bec17a80fb01f204342d7887f0a0a2acc43e8c9f88e616e2644c527006a045441287bf111208f411d82050ed22164420c1ff1081318663b87bf111216ec2938035022a209452485d30efa2574630829304760814654887518e6043c17d4c7d88fa000a630c7bf111231dc2dd85d30f121b8c1b5872498531b641b6487983be32723d6c47308951cb62de85730ba50be658682f88a4f32b43d68a490a4e21643df8c9b1111149e614887f0f5a0454412830705b2149c43c887518c22204218872c98c30454412830718c119ce33989f48a4f29243d68c2910fe04544128307195221d4293866b0232068463e4527822a209418387bf1112149c63ec88118c311e4664452792da25042618527156521e608a8825061a21e45244bfd832606ea3d6c87d0f5a22042fc888b10fa220456a848519112b5643e8881090a04544128a490f7e222443b887b060e216416289eb10fe327c3b982dd01e61adc56a89bf17f927ae16285bb01f62a643b986c50d8e03344b6879113ea175456e85e509360fac2b284d68f5b1eb45248109022a20946308c7d10ea31d42fd851310fe27ac4454c7588e631d263ecc61194e21fc2398c7c994f29240d08c8d81f606ea630c115104a2924186830710ea21640d082c5191a11cc43f80fb022e31843344c8d9492329c43f80fb1919329e5248115104a0c3443a87bf11123234079846709e222142fb888b194b2b7464cc9ad12fd32365248115104a0c3443a830710b20684646866b022d323616287bf111224cc4b688830b7631da644c1151992209263ec115104a292408487ad18eb324c2dc855707561eaa630c95d15312cc6104820712ad2bee32d845e91070b7465285d490f302f40678b30822b0454392cca910e9118607d839f08c211742d782f90a9330c42a34461994e1c9208aca490f7e222408a887d110a31d444585bb0c1a300c440411598ee177c230811519562bea08acc7d1492318408a887909120e9c4418467041603cc17d888512ba183436c897f110111863df88890b7631841ce811510f229242f387970f2a1b34347846110fe0e9c2a4888288c303ec54c85af08c131f62788c61022a21e42a48883074e30a443f454998ee082c5248c61073a1efc44485bb0bce1e5c3c986cd0d160bec07c88850a9218342ca8c7d110131865248109185221fc3d5887d18ea222c3df88890b7630a443f8a49022a21e423e846309e2179c3ca8741195a313e0d084c30a3930a66148c76989330ac3264c29995627ae3df88890b76177c52480fb08a6220457d8961829a1e5c3ca86cd0d1e318208aca490f7e22240248885022a21fc07d85f7111616ec64488058342053408b863f0f2d19be2d7845c822b221461483671492087408487bf11120454239860d0b7222042fb83130342222c2dd87ab073a19bc05e80e9100a132c646466f809211342258383096624a4278846701e619bc08b49298bce27ac28e47ab88e631c208ac115110a0a7c14b8a490f7e222443e87ab1106082c306896111011eae524887d08a601243d5853f0712183444081a1125219ac3788117077203e432149298f7e222443e84c314920ebc3d5887710f6250412e8a8112522a9c06980c3084e2bdc2ba89c58ade077449e472d8f7e222443e84c314920684601836d0b56313c36d454d8bca26cc17d438b81f60e7c5734115910a292402483af18521efc44487ad022a21fc1d480fb0716081410588830a9a163c2ce888b0b76271208ac885149201243df888910ee21ec624887d0c1a22040d084c316e61b6c36e86e1128219b434d86d10e82045408b822d0a46106c3964c49949201243df888908e617dc306888b110206845b986d90dba26fc3368add15c6045a1c5c22d13d20bea08aca4901a60e2c08a83b919321abc079839d189132be06180d30c41325e25d89de985330a4657888293af03a44eb4c2994921eac43b887b041622142ad8879009230a437186cd0d422e6c17a82fb045608b416782d101f207bc14b8956985322142ad88791492012429f87ad0756082c3df88890f5621dc43d87510eba1e5c2a28547073e21fc2fb888b15ba16542c884f1187621f41c48aa70a7215d40f781dd185208b414f8995191318344404c298d2e1a6c4ae86dd05f62e6c5554a49985221e464b8c891491335665d87890ba932266448825185221e43f1837518f6)))) (q (q (q (ReplayFast.packedGroup 6 0xfd40eb81fd0b3e04740e981b7015605ac05e80ef00a202944368aa90d6e1af44ae894b15fa14f4478838911850476128833f1b020034153826d03fa0734155827307ea0ffc0ad8cf305220ca40d580ab02d6047407740a5907a20c441185bb0a6e0b143a38751141626744d587830ba210d44a9408585560cfc00682511b0235f434e80a5055207e404282750282059a154c00d1afa0cfc6c0825105560b0c34e80a50526209c41b82a90b0e050413a816303fa02f44118c5706d51a761288d8285870cfc34e82c300211a76155833f04a23604139826d0ada161c0eb81fd129e21b2161c21d05560cfc00682511b020a4c05282c30d3a09d42b683fd0b0e05ac48880e31af62b0a34ec29303ae07f43b089e88587003405282930556312c0ad833f04a23604161827503ae07f407789e902c6050415442c3814a0a4c10e833f0ada0ff42c3816b11e6227416187f7017a1a7448c8a651b1717e44844a658986362a155c2ab14c927a648889e910d9363607182e69b172dcc64486da85e703d41794229850a09fc1144d878f1e1792552c0d5098617443c48783135600dc55249a99352044a625cd8104a20aac19f8c4b1b1a361a625c2ab1b16312c48d416787fa059a6cac9a11551364e4ae89bf0eda364657185e69b1f03543fc49e9948a27a457e4d8d98962f126c5c2511b020cfc6c342b181f61412042c00d15be0ac4042415b82b61d8448c4d8981e220e26bdc83703da21b20adc15b091235ea294c4e50a510a2e43683751221056e145848502b50a2e145848d02b51d86128833f06560cbc0c18d81001a0aac154876085170cfc14580109b0f074413a4d85923a246c4f1c5bb02990a2e0068d851b16060c154828b01120ac412882a70526363c6bf8d89017a278c6c68d8693c722644f188969b1f11cc6bd4d8d86d61b7433688370fee336c46249e38fee21b444e80fb0342278a6c5c251067e0cba6c4c00d1b0a02946c082ab067e05ac2748a649b0f20d44348cb5113136166c08251067e360e0e8826c9b030aac6c04c4b8b12312a6c0c06714c91d8613985870ec135fe0fe8c769af70aac0ad8d7b14c91a7614582a706c9056e128833f13ce1a74223815b065d1a76128833f07320fe40e8869c9afb0cfc0084d7b872e13a42234d79890212541d44d778bf221a26bac9211ae7242c2fec5fd12312af60238abc9ae324cc4b6800505b9276e1e989da9adf035c15a42ab867e050c1554d6d818615c26b5c93b0f06289a1acc4c306b135a60a181669acf130c2214d658aee07cc171893b0f0627d26b1c19f0086045a6b0c0770ec9357e2bb8a92991325044b68c888baf250455243598aee07cc2e0835912fa175a6aec575098e17626adc5bb0d6a27d42ea8575096e277a650c93312da0b8c16d8ca11a493566265819b09f224a201cc4d10071355e0718d109aab156c119468983d6076c31341a78d12069a3abc20b0a8e1d743ab86cd0f22354e3178a6693c3045c4f082fa9aa3082c02486cd0d42299c17d8a3f045a0b3c0f7829f052e2aaa6a7c71d0ea210fc49f8538978b161c2bf8bc48ee32e4c3b84bed86fe2fb2619c37f186502ee06180ba94f3130c2dd8a790ba91dc6204877097db10245f64c5f89f2317a6a3c0251a8d347e1be8d1e94eb102453a44d585fe135263ac30d18e92cc60148b30962310245884995881226520dec685037930ce2048c3297b723a45ed4c15843a072a194c33706511de63d0877884ef161c13b45cb8b7e3052254c5cb095102ee16880ba99c30c4467046438056190a673ccfb19cd3536071872a978716045e14d4b91c60f6a1d6c03307590eae01983aa9a93068c3164d47808600f46244d459532350e36686589a8303cc0c481288027014c09783c5002604aa623c0fb188d34fe563876899af170466b4d3d83fa1c0a69dc97d0bb1041e03d804f020e04b25c0c38d170134e651487029a6f13e461b4d35930e244a619c4f909ea30ca699c4b30d0534c6017803308d10ea601983a8981b303421d4d2f8b76210c5138a7994f20532696c399089d34ae1e983989a53106c0d185229a4f106c2904d258d6a32f2691c34f151934862d589289a3f0e1c1c6893c9a3b13e40a685ab08b12a4e1c48a929a3728a439b475b873e03ec3ad854295272a4c2eb47258996066c3924aeb928225b457549e793ce113268cc389006e282c54085391a2f02f468ac1d705d9344e2ca85e498a3066c2628c50947728ec1744a1583f62852688c33b05d5343e0fd87029387270c5ac4bbd88622ef2686c33d06592e162e38b59059a2e12685c9f90f0534260fd8a3c9a0f2434682c6011211340e48d85ef123934063008a3c99ff183c302891a99fb33a445185f7113933ee3068611113933e6488860f113533de66382e099eb225c30788fe99e70dec14881aa99e315bc2ba870499df1a9c3078a3c99db07ec39b4ceb971e1932628cc510a39086e53b821a99d317ec307891c99cf2264307890899cb183c47943c1869e0b9a1cdc3cf081a103c1cd83c099c730644fa4ce18ac2337e029823c99bb068c18f81c704f6255a2e4c6510cf2277c09d85c90641336e0d08a7c99b3034401f811899af0b345338a250ba933265058536998f1afc49d897b0f062c8a65fc4d115e932b626589c8959716ec565480f901e0f6a655c9c70a35) (ReplayFast.packedGroup 6 0xdb414c819b100137562f285e90b7613e44814dd3898a036c57a4dd18a5a28aa6e7c5c11339349e05680e0833306646934dcd8316065c31643ff8d120ffa6e5c84d1b9300c43a14dc78a3a0f8425a867e98db13e463643a3880e0e8a6e2c9bf0cb60dfc68e88aa87ff0ffc16d4dc3898a25045418b0f018e03640ee862697472e8c31644e789b6139a6e0c4b30b0936fe4818b59111136f60ad87028b0b17742c286189b3b251c4bc836b03d636726ddcaff06d52c3e1c4825d12822c3c5404db9832214724e1c351067a214c4128299138536de27c842514f22074464819b098a0e244e3851c9b6b23dc6acc5bb1ab1080629682009b67289c4244db194f223226d7c5bb007136b60cd8da29b43240c47b8da1103936ae41988310ffe368627c8da09b532cfc4384cb1871232c2585c4250f1e1e544a0868f1615369e1b586d90db626fc499862f1321321e3e088d1115622fc64388ec83cb21bc47a8a7903c936965dc89ad935a2d626d1c5bb195936862128d829b37366c40d819b01b613145b788251b3e247c1a0885314ab0a6452a4d9f81b616ec57285af153d366e6cf81e5923e0d541a18853104a07946cd4d9f8f9e22cc47084c30b7617543c487870dc61d045ce8d29016207940f588531b3e0cfc41240b18b76130c2ea878913561df44df82db05c602c416480dd0c42193427e8adc9b3f16ec26185d50f1226ac371877d0d5a0b1c1b6894712f20dac6cec0c915fd366e4a38a170e3535262e382c706421b4c35686b112761b643c782db173a0db45c886891a91366636c8bb89b2f15f42ee4c1b83f628e25e9cbd31835362e5148a389b07036c6284b4784ba2d1a6c0c643076d139e273852b07b535f647387109adf190c1dd4d1594ee28e2679c82518bb31744294ab5956a174a66ec50d0bd93176453881a8aff214c2c3857f1a9505a6295816898970c4416c4c45825204bc081804f01112f1625984cb0f5a03944034b758bee362a4c7c0e513cd0ae615c81b1131d2bfe0c88cdc8aaf155c2b083aa95e728bc4634ab18966132c22580e510352996102839d15fd27a61aa871b10a526de0f1863089db16046a541c1904a05ee4738a3882d3137c2768d4a813f05940b4817b013e07024ccc41d0a3525de0ad800e92df056c39b494f8756118a43cc0bd09661eb2052c1f110f100c601880a480a300c4028408180620202475c03112ed239e0188c4a82b700c40ad42ad80620ab21edc03107b50d5e0188356835f00c40d741d38062074a044c0310111238e01880a5001d237e01880a50d4d236e01880a50e6d235e018881f014a1c0a469c1e30ec5233e2ba84d68477136c2738d4a8147028c054823a87e714ac2a883a708c60fcc2558d4a9177206c45388248d771aec16d42338aaa08ca453c031014a28e2449c52d1479218e2968742908f14ac6a5482f8c021554462480f8cf204ea3f6c8f5103613ac48f43e18a3a0f8429047b9923e214c5ba89188ec3155c18889ca8e4713e462e46d78902118a34ec2c501aa314a342c05313cd16d607d8c4c8b1b345429b4413873e1162208c1c512ad103e1c1853c881b0f844ef4403935626121ffcd6f05c50f5e34482b501920b721e7c4cb19ad07460e8820084e72dcc36c895d0cb6318a02ac35300e100c647183d700aa1fb4188803111b60c244318375105d01561eb88e3081e10442db827300aa237c206841311c60f5c2da85a9052617dc475860111ce16ec30688d707fe224c1e78b7287ff238c30788de87af238c46f83d70c1e224a1ebc8e300aa237c206841307ae15742d48293056618042fb884711ce03bc47543d791be238c1eb860111cd0f5e41788e311be18342fb88d711d600c446d837507ae218a018c8e311be153c01843d78b76238c46f83d71176156c1198c7b119e300c3f643d78b76238c45387b9081e100c20883d5171a234c61d88ce87ab13e41cf875687a712cc3a443cf988a1b621cdc0e305dd0b0e19e82ea84c70a6452240b781d22662043c1a30ca90216131816280ff082c17d405591c6237c02a83d7079e18042c64031810e2bcc296803080ab02dc46f83d517862f141ff856d07a6087404288630c1e224c16188bb0ab631ec30687ed11ae068402a88cf0736130c23e88d309f21c8a02ac07f0912015434242c387a616ec20784110586233c61d88d3073e183446b84f90ead0b0e161867389862a4a042c08507a717dc47542c38c1a235a05bc56d11be0f5441783d317862f1447185f711d60b0c4fa87890dc619cc05b88628ce7183c449860d11ae0f541eb83cf069e2ee440742c391c60b0c43181ff060e0ba2161c8e30bee23ac05bc9f50efa257452485f711d6183c449860d11ae0b0c46d85bb13ea1df44df8d130f1226ac371895d0f06229c3dc840305520b143b48c73128a31043b68657041e025c0fb80b712ad167e056876c87ff236c29686d687a70f4c1eb83cf0b190fd633f8295053a19321e9c8df0c02238a1adc2570a6d0ca60c98ab085e707cc4a842c38aa62bca155c33d01550aa61b5896f13e90a9e18182e885230b44179427388c6234a0dbc2ff145106ae26f89b682cf0b14629411d8986274a077c36b12de289a055c307145102962968050810b19cc5b6405185560f4c625815b067e00341288d81010a0a9c1ad8adf04e609b41ff856d0b0e)) (q (ReplayFast.packedGroup 6 0x1cf42e185c5137e1b8c4a085e906e20e1421d49e99bc620744098e3310150ec624a84810f46066c4f488a9119a23b445e84f917721b6436d86e112ba196c4df825d0e8213ec68e862f0332148471383b117c927a65dc86e10e8227044d6c4f91c590e161c28bf4810f06440434121808e048447a891f103613140cd828792ea2c1a090c04711c222cc47a881b098a066c090890109f210944e089290e761d142d6895d0cb61b8c62884fb06e2036414f8e268243011c40d805508fe231c0cd88f5098a1f3c45988e102421b6436d86e104ba1d0425c89c10a4634a427e84171b862a9c31686ff0aca159c14b8209050d256646388f5098a07a4587412183360dc414c88530dd604844ac440195d21792091c02700520bea02ac8f510de206c025c19b1be9011e023848d1216011c246889f008e12340258839091a048c47088b30f9e247c4f187970f1e1e5437186cd12da1a3c38d84fb10a6100402a882488031e3418ac36b053e356a02ac48d114d012e023848d00960c5402a8838862b0d4c5464055808e123423a84eb00aa048c1a18825135a27a2091c475091a240202ac05510de13e46d3858510a5015643382c5140e1614425404b89d60394245848d02460c541a985dd02d610046964047828e012c0238835113223bc02a848111f61094682890d1c7221a407182eb17aa308e14c80ee80ab242c023c047092a120402a882b106220cc7198973971220ea02ac047092a12040258055112a225c44784f912e638c44504c1399621cf24b9c0470096258c02acd79092a120402a8c1301c638bc4b988f713c6308c3cb49739c5e36c47178e3305d60d3c4b94e2f91da240c2dd84c305d60d3c2ea884b190f390c3c44c13990e304c71b88649827304c42f8e3310e1304e27c8a791192304c48a8e2f0a9e246a643c867190e240a02acd79092a120402a84a70b9a38b46d48e411c8f18044624e45804e1c8c5284e4189f2310c30089110b6638ba023c0471071026628e80990a35011e44f804b1c82011a721c6e30e35390607188f5163a0baa611c6e30e3621241a78c2305cd011e44f80471c8223d44f8886f03ca13e453c8da7123e214c0b4c1690b09390647a849710de287471fc91f19ab16ec2618cd4943b114c50e4d9b9a522fe432183b9076e088420b837118ca14642f34a1d90de0b1450388531b36231c08480f107122d1c362873d0eda1da41038a1d0f9e22cc55480c901ba18a42c2866509662fe40804e1d8bd2170c37e417d82fa0d9232fc38912822c3c540843b03ba07bc21486290cbe037a023c047075e387471ec8f509f2109447088b30f9e21bc4898afd1aa61b1c39186d90e261cec3c880ff029a17a42e185c50b2a377471dc1a30caa31945a6851b07be10ea6cdc86f1b36231a023c0f11226011c463404b8b6e012a71cc2c50b7632ec32c404b8096242a6edc1431bb52ede3a9895d0416299c6a9807f124a0b3c16881770b2a04043308665176e1882025c5b70095304e1cf8afd182631b271bc8f719761e5c4f14e3586860452719c4f91c63130c58589e29c5f2d1c362878f0ed22c042f4497392e62152716c60111fd38ae35b89848097012c44f4e259086302660482ee809720e47128453092e012c18a8121141e080445388251c5310945c24201963a08041774e2785ea0bdc07e8b3096f707a45bd4e25862a04844f888f5118e2c74712897387120a640f4897306d538964298e2385de38860fe8a38963b0cec1a9834f104a247c42985c7163a1c6a70fca610e210106020822118560bd270dc3891089012e02589128c8b082437e404b913e386c41c8453092e0c541d784f90242042447087cf141e29e41058d53123e1a5c36c874706a631045ce836d05de068c0eb862d045614e432283930095354e4ae89bf1aa5386e4898e1b1c3b27c44634e1b82420c5441c81a5069e011c0f48852834b2eb4023c8e111661f3c47a83890a721d1c3a8895d0ea626fc3508a67124a28fc16782d10c5e1654020804703492fce12e8bf2976f194414f8bb69777082c1b886dd0d362eec1774e19803a07140704e13934e279a497c92f00a6384a497c0e702560bb4017892e94b3157452c4e178aae16e26d6c8031b5a21c258bc2c7162d38562d689509c23240c2dd8e109c27039c4f34e11920620cc610884a9c1f29e444b4e0d86da1b6436d89bf126618bc16d4c85990a185a705c7890dc626ac43d485990b22d644334dd19ba221aa704c4d317b121ee70383ff87fe0b2c43d4e07973a37341b64e0587c213cc4ef4e038e36212a700c975159537fe19e82e89bfb247c53c89009bf7229c4294ae195c224026fcc78f12da2ac45834df792da2b2a6cec2c70dc626ac2c58d9d06d92ece27a8bb29beb036c262836d15461b6a6f9c6570da531ae63583b89b0713e42128d83103137c61b6836b012e0a540d34def803a03826f6c1fb0e4d11b62d5846c9bd717946898591132917862f085449bd3096429b4de78b22194c6c34d9f89a2367a58bcb17128d379653c89149bc7206c2468810954724cc4a08aa29bc3240424688ec9b4f0a646d3446d88da179a0d2c62109fa193204cc0990349377e1b5836d053e069a22cc37f070222ac27c845895f70e7c57d4ddd86e20f84290829f16c9376e26f8164995b066c6564dd985320dca6ebc33906d6) (ReplayFast.packedGroup 6 0x46c22884a5167d114652284f909fa13d4204811b02120b1429e81150b8e32ec3cb85e503b6048c2d08659070210a451b8d4883b7171c1628a070d8a257449986b10db225e44a28321063e2e7406481db0ad2114229ec4f90236011c716834309e214f42f086fb0c0224422f0c1ed058a082c57e86c50d9224cc12e868b1552178431c453d9c8e07b41c48ba30d8a09745878d330a792e8e1c48ba309f213f420481230eda1da4104860111622d1c36d86f10e7a1e3c0f2c1e51b352e8e278853f129d2dee4288b6d806228f2523c94d0ed9291608d8a47022a171c2f387970dc61c6c65d8b6d148a2cfa5b6c35306aa20fa57bc0e3061204a2523c11b148e2bdc59f4b3d907e2c760188a2a95ef038c5f24a47948e046a532c76918da29942f44407880e102c4688c6d136217a2526ce450f81291e52380311a01291e6d38b3c87af16ec26185d50f121b8c5ce89ab0c5a0f5c0584a4581c60c2417544a581c60c242524a4181c60c24688496588522b4a4acc4c315ba1e3c4aac96d160d24fe2e385e71b3a1e5a08dc11b113d1bb6554863995ee194a2a2c78d0c8502665fc80988237046c41c424d84fa09fc28082f483a3026c498411b8236066c45988f503a213e4100824d18b1074608d804702120742273c1fd12a9074648088f5098a066c143891f034a1f3c45985450db21b6c37081d112ba25043a0885313820d4427884fd09ce244c23588c7161e24fc5404545920223d40cd87cf116623843db8371052e093427884fd1746193431c89130c861514020cdc307121b143788041077118e6372820b09ce1b143648dc30d162f3a126c297098a066c4e089290e761cf42d585c30b8a26fc6a989410bd210ec1c786fc840313e44e041d18dc21d0447a89c109fa13c40cd84c50a4612e448086db0db222cc470829903a2244c235895883a31b6c4a086d912ba299c03f85af05a2290421d81010b220f7c12641a591ea21bc0b4c0db0243315c1b6411b903620e408d81211bfa23d2090c8f50236048448081a50f2e1b343ca868f09f61e4c345878f04ba1a8407187cf116623841a982ef03ae074448981690401074653389250b2a29145f3829f18910696071835316b2209417788a703a1046e41c812101c6011c08488f5163a046c48f85bb0986146456e84f1034a130c2dd87cf116623845838b8d0efa11ac46345519bf6209228cca4d123d046e47a8121163a038c0238109023613c40d2853f0a32151637d88c68a33114c17781d70dd6214c1c484fd05322dec36d86990de20dc411381a30a3208246c041a589fa13d427888f50f9e22cc489820b034a139c36286c90d8e097431c868b0f2217842a285471a2616445d685370a72089c1f4829f17d9139e105845314ce01fc16880f302021194330839d1856151c4b28be6823723d458e87cf1166238422980e30dda244c5b688c7074e139c36387910bce171c4128a2f0586046c52385511231139e1d388f5163a22cc4708169145e214c079829905ee139c17d82d10f2e1e3c371825d06e206440d18be716612db658e838916da2fcc3624b6d87122c745b68bf30f1d2db61c48913163a1f3c47085e70c5e17a42d585c305ea08240b48d4f10a61b8c14c83710b2e021c3b346ed8416354c3ab86d90e8e06941d086e90dda2f9c6158a670d921a2c2a28595010e0db2585c5c714f736442d0446b937e25741d3846b01e6139a365cae30b41079628b851506e20a7c1108d6e824320e409088f512021b2c0f28a79123e05a448084f91226310c71e4a1d89821bf2090c839024223d471f886e824320e409083550d9721bc42982c5140d048647088b30f9e23d443780f1058a281c4298a1d075e04840b489128243082c57e86c50d921b2c4ae86c71282097434587410db21e445b685390a8e15140908565071e30ca50eca1d11e9270e1d38a7b09cf0bdc589862e88b3025429141218bce17a42d585c30b8a16546ee81911c75011e090848d121604842468047113d08a61058a96808f04842468839008e04842188475091a378c11489011ab2247a114c121091a11d424580470862378c4638459120213e46218913033613e447088b30f9e270c27386d90dba1b844ae865b137e1a6c3a084fb1a3a053431785e9033214841f08e27076631940f7822889cf173438d84e70f711166463890110de13e4621819b197634fc39487450f2e082422c84b907c238740a64121808e048444c88151616120447d883511de1f1445688d51a0a24342688287160e36bc0cb818b0efa1e2406c80c712ba1b8c7138e07059e189a4afc95f13dd2c2e090890a8f6f0a7c0cb83708243011c0908827112a201c44f8481092a225c4478cb110b60c2427c84c50f5e22344488e33161631444508b59029a17a4389871d006e21d432d86a10e7e0cf463687b70a3606641748bf9082e0ecc0eb822918c932c644a88271ba6036c6ca4c519c66228421284f9098a2c2c5ac88751ba610f442d80bd17cb0c2416143b18e2600dc39f89bf12ba179c6a9862f0bd2146c2e185c505ea105c3224121808e048441887ff098a066c41c8481092a36ac419882b104613e42128e33061224a441d83858b8e314408a80bd058504860238121090212541d889e9070a36d447643858336131414388b51206232427c84251382310c494873b0e8a))) (q (q (ReplayFast.packedGroup 6 0x1e9c2598d310e3620fc1b68b9d010e1d9c4bb81150b76335c2ea85970a4d049e18489a7131d015e020805719662ee428c881c80af049c019814700820e942188109058a015c36c86db12ba24cc091876d0ed2081c10f82c505b6250c0f58d26843f22d42dd8b9280af0b140a3871b0a321f4c472890300ae13e408a8dbf0b8e1b245ce836d06d631043cb8207043e068c4d586cd0b160b8c32880770eda0c7c19080ad0cf21aa4125c13b0796092a28cc36b196e0db202bc96f00ad049e01983a5008e01040938519022a171c6c98e2a8a3334c44bb4127858a015c36c86db1b2624cc2dd899110a9015e38d836b06da32dc42a4041808200cc1d2804700ae20cc09388230bb604546d282a50ffd049e27c87a1105220b415287ff03362ee469f86d90db61b844ae89bf12661d043b6814d0bd203f407f85c30b8a0a144a28943038a007431387790dfe132420c851e80af0a9428c87ff00ae208a020c127074a00cc02380410c720454152882f10f6369440180e714c21c1a43dc86701ce387a417ce2d16b236943cb8e4310011bee166820b14ce1b244ae84f90db2380a31ccb3f0bb7039c5f24041874a00cc02382a500821e8a0a2c32b028a0cba093c3a50066049c28cc0e70612176c3d641278066011c15281270a321b640bf8dd08a332ee4401417f92ba354c571807e824f011c01983a5054a146431c805783360db436c86db12ba24cc3b6894301e602f423484670f5a1134255851100f605fc09383bf00ad18e61528a0d102d146657e86c512ba24cc36c860110321f2c45888dd10f50e9601983a50a3218e441c891f120221bc4f187970dc61bec5dc881a8df71c6c42986ed9afe28e2375c2850a8219ce2cb86fd0ece106432a4519907218e401983a5008e1462333c95d137e0bdc5718adc8a33247c43785bb1562146456e84f101ce1f3c45988e108a6042458389e70efa1e2423586a1176e244a32fc19b1c01056e0ad8a2a8c7320e40198047074a0a9443780e7089608ec31c86438a56244a31cc81b0336039c31c885301ce1baa31cc2990eb22eec28dc33d10490e961d2851b107115c63c18aca8a370dd448f85bb0a7a32ec27a87890f2e27d458385e50aca131c28b8d3f116619121d2c83905ae0e940cd836d0db624cc0788944874b00cc023811b854a206a04cc8df100d00ce01988950236011c1d288a10986227404c889709f210944f18e330f1e1e5444789410d1e1d042ad851a813300cc44a83a5114216ec41387af111a224408d80470132216c18489a7171a223a04cc8a10b76209c08482c5013213c40f685711266097437645718d8a291a04cc5bb058a2b9426187af11222b743cb87950d9a1d043b6876904120262232c7230ed911464ae865b137e29921d2c11b0b9a2adc019c11b008e00cc41883a5033613140b4882306122e2441d8acb0f06269c68c882a870b13140cd89290b560e121d2c033106220a4416811b008e04243ff8451107616ec26183a510460c245208115059a17543be8783134e1ab44df803710560c8456e8b910ce62a0425180af0aea30621d2c4c30b7617543be87890f0625744df86e3135600dc3b687690bca0db46208945050a068c0e283a488a300cc5c4811a876310942148100874b1e84416862d0cc607943bc810101ba2bd20f2c0c90ae1076e494851d0b56271a019c11b008e076c0cd803303ca380447b41e5833613140b4828710e22cf4184853f074a13c427c81e512050e966a9873b138100ce01984a6808332cc5dc4033876213e427e8409033613140b4860100662cfc18485b911621f2c488882f00821b6c4a08b0f1a2e2a02020c19b06e21edc14b862d0c9a190c020403389f213c4105886d11fe0c24228846500660e9408a895f17711146079807f12ba36621d8c4a70336131422886010c7221b4458891106120ec441785b887630e241d88d21087518e66a986d910da1c6c1848b4910a111460cd82c518aa383410f8d3e874b0cf44f24145830605120edc11b008e04240ed879d101220441d287a3103a33544018309134e197c40543a583b6204408d87a312b220720edc11b008e11440ed88f70b7618e456e89e30bca13c447683a510ca0c2464281e4874b23b427888f70b76233445487bd06ea32ec47886f90f1227d45838565098e145c65e836d1a7e1b9436c8209074a11ac4ca8abd117918e63cb86e30e36212465d886501c60c2463c41db88a2046c31c84f903b6199c43380e3061238ba333c04703b624fc59e85bb0812199c1848c85134e1f244578b8d1185199e27881090f4e2174435865f0df6217a32fc4c30b76197c362873d1a522a4c27c84fd09ea10242b78575132a1c14104866705ea0bec4a7c2d1020124fe278893f0986253c4aa86c4929f253403f493f8a7e21c418481e5934e253a0edc4f919aa240c66a87d3116a13f427a84f1008e076c48a81e50df623220f2c4f909fa10241c48b470db61b14378873d0f1e1db43b4820903c9076e1628a0710aa2bf4363879111b604542e381db0bc9146e28d843b18da1054577463988a218e408d8047127e256459ec871122a29161848c84927f082c6a986d90d920454520871b16791b262e389ef1366179a31cc53d058a281c42a811b11ca1f4c45a893f0bc3236c08a453d99761e5c56e44a59bca23f2228c11b094e) (ReplayFast.packedGroup 6 0x1de4412447f937e2d6423f445189f21f3c45988e10d52257432d89bf08a21da463685e90a82244c2a98918823f171c162895d0d5a26fc3b683211722179c05a84a3146d01be35b86d91286310406486a88083047c084804110a6370403747798b8e37cc28b465d81ba0e4c53781da892f16ac6c9406f90a6114c0d2881b0f9e22cc47082c5087e01bc35b86d90e261cec0f28559092e1b14358817b0a2e209224bc76d092e1da22acc4fd1b71145e2e3836d1b76251a037c2c5087e214c22981a5103625744df876d0ed201bc3a2873d135625040f28497172211fa24bc7cf1166042408086610c4207144a3847f82f62092037c95d0ed21db44df82c5087e04241f3806e887f03741c981db1342110a1f3c2c5080101be5fc80f308a61f3c45988e100de0ec41078d2915e6244a020c4530f9e22cc47081f3128a1adc35f893b12ba26fc4bd86dd0eda0dac1b68c41087a0a7414a80c9085207941f38040887b0dac620829d052a2c7c0804401819225921d8c06f0202083458f42bf83460dc404d852283b7037461c411f823e23d20a7c30514521c9a08fc89f023e00cc0a7849713e215e443784f903b6206c5dc89cf1381053e08f8033021211fc47087cf118e15e443781db103613145dc86d90db61b844ae89bf12821d044e08d2909fa0e2421d85af0b560bd40a782f683b70d4c0e0c0e318360b9a06fc53d01be10f42d5814f8762179433282850ca1037e29e80ad02021984332865d0ca2037c142801f0801047e08f88f4810f0624043411f823e227a03ac0c917fd01be31886290c421994080807500de2fe467585c31699047e0a782d7023e125c4f881a5084a206c0bd8b85104905ee2e6817a824f251c3c58b58823f114c23f812703c607dc08f88c707121f3c45988e1021207044a186b70d7e24ec4df897b0dba2a0421f836d0a2e16ac2f341c1858a032431886290cca040427e8c410322076c36e8435169a170c32b411f83ee078c46383890f9e22cc470876d0d8a257436389410db21e443b98c4106d60db406481a30c4e18b413f85e9023e17920d2c19b0349049e23f88c708a6053c2e682bf024e1da436289331282251c54281c0824f231c1c487cf11c204244a286bf127625ec36e8c4106d60db413e81a3024d07060e0881a857f173415f876d10361b144998947038114f620584090bd1053e47a803310a6227c162814f092e293447088b313e213e423280ff01fa1aa44ae865b137e11443b48c6d0bd2156429e46a98d6e1b644a1894506d603740ef829d052a255a228c4f912ba196c4df84510ed231b42f4853d8a82244a0a7c47f118e114c08488e10f9e07cc1c489450d6e1afc49d895d12f61b743b6876918820dac14e827d024f194433281010762032421f411f8a2e2ba2043c3431bb501c60d88106808f047c17640418a2e31942f34033808e00cc41a88990082049c4348087121a242c184805711f632144838c2300e2243444c814f134e23020a7c39f04521d5c3ae875509fe140c371896d173a1edc58386b51c11049e02084310066226441a87c5115a2354043890d0b760dd429e8cbb0f121e5c4fa8b070bca15941f5849b0dfe135c66883fe808300cc44c8835008e23bc0208087024e21a4184814f074b3214483414f86122434105814f04aa01c42688cd711020ce460e82e880e320545ea8070829f2434426871b0db21b6c4ae896d13de2c1c44084d114822052093c8ef121a16ec44c8835115a32ec1ba87890f2e27d458385e50aca0fac25d8cd2810f00cc6828041921600ce02380330082209c04383a51142049c642830910b60b14354844b096607b435d412780820e944508033010e209c023889b0416053c42d830900ae225c4f186fb134e223a02bc30901ce049c02b46fb8f261a2c54b46a3800a299a0a7c041104e226c1d288a10066021c023814f0d46225a354c8a101ca1aa42658806829f22841628bc50d5211341c181ed029d1aa605e8af88d47278c4d98afc874b01044b180878082227a02bc7ad089a32144d383f70756021c277404180ae010441d83a50a33197c3ff43a580ae010441d83a5006610c40238109028e146441989e30f2e1b8c4d586cd0d46290408a85a106da03cc0c48af68d471e844148823058a18e616d876d0ed2250c0e280fd1bdd1466072883b0b76011c3d684b3024e208c125cd9302b71df42ea4087895630ea02bc041074a00cc0238057010e056c12586d9137e14644f1865f102514664818b3d09f2354a125c5191772200c40980e70612278c1258797022a1b342d08d4106d914664818871103a36940738309049604520adc15b0db205fc59e865f1006291440b415b82b62ee440180e706121eb4642824b0966205c66b81148497375c175415b90e2039c1848e12810f015c02083a5008e021c28c815b0db225744df89e310ce0c245208115059a299c64288fc82b7011c1d2804100ae00cc04385190b76051c38d815b022a2e741b58c41053e18e412583091a45092e16688670f4e218442c84f90c9a1e5c3648a1b0d461b342c582070b420c7c19080fd049518e637d883f148a213a0adca4102b620fa28cc90310e22cf427c8a4104161b2408a4087808e00cc1d2804100ae03943d684e909ba049c5b08871010e1b640bf852b10d5021e07287ad09ba13a45b0856310c2)) (q (ReplayFast.packedGroup 6 0x29046db40c7806601ce240831100f9012e000806f005e00cc084804b018e11fc1d88da10752045419f8072818f0b1408484530902031c2dd84c3160e10043be87890f0e25744df821f092e1b8c3a087690eda29445ca8ad318820afc06e40c7890200cc188845300960424464881d07120d8419f82010b7101f62dc80558aba185a017c06f0002227c017891f0cbe29e406f401f8cbe29e400f402f821200bc53c891e805f0b5c017805500960cfc0cc406f80660694188806f0462000403788a11c1e00cc00081a500de0b1445084c3062201f406d8cc7159633dc5bf878303ae210c01b8a85111e014c52c861680fb01bc01981a5062201f403788070002069406388a109860e2408f88df10ea28043be8783006e125c21d411f9142210c0f985771a16289a063c8a10902383a037c001034a00cc0b4821d00de07042dd84c3023e066c6568acb081213f43be87890f061e1c4df86e30e8217941b785230526026c13f824b0f4e21b42ae80c704aa0742063c311018e014c101424b862202ac2dc855d1479031e261803703ce16ec3d3883f10be33ac54183890aee031c06c89f903c2188208fc0330002069403781c1070a01bc0198001034a114c0e080df8212007e2618b070f0e1d042ac8783006e079c2dd877d137e179429e87890dc62574091836b057e09fc06f864d0b5e30ac559801f087501be00081a5006605a4084804b00de16ec261824b076101be00088e50fa622d40d280330212207408f847f1206045446d885500de257432d89bf0ed231b46ea8205073a163c2a08c8f0949047e00087d5034a00cc0b4831108a6047c029861707e227f452c43f18ac2014c47287d3116a0c44084885506c201bc1c1895d149e1da42d38b0c823f0c44229881d0faa23943e988b5058a0424464838906c2236c08a811f0d6e1b64389894503b60b74620836d00ea078c05e81890346188462282790c990d8647287d3116a215403781f312ba251421e876c82d312041b0819b02d20e140e04361892a120408489e906c20e141d8c4c3058a29e4526840111a222ac583877d0f121e1c4ae89bf0dc626ac3a0876d0ed20afc620894301bb03741d8438594f2219c055871086c335e424a84810212070423f85e100e5070643880ab0e6d01ce42a890311ca1f4c45a8072834b0004019889f06c237f40848453103607040d2821a8383206c0178579038221ba1b0c19b02d215e46c5886e846328ec42d421b8af2206c43781ff1b1906964538199923e16ec26185d5104a047c3be402f858a247c26186bb03e6214a000c02f094e0002054c19b177234fc36c86e1137e1d040a685e90332170c1428e0481472d64093879703ee1b8c4d5858b0a2d01f616c888e80e3108c03e80a90436028a017c02f12c60002017c03300020c44017819b02d201c43008cc5034a21b41c284f911fd06961888601033605a416c886d07562c4c1c24071833605a4188848100e226b41c2402f805e000430081a507e21804084847f1c6a0d820d2c033000200bc0d2860104620fc65a0881884630c442dc860104020d0c40c4201858a114c1888109046106960848481092a35e40d28b3f06a61e8a0d2c2c5149a11fc08a8343068220344048813100201ce203806e805f00040198311005e02ac37a80730e0e0e1427884f90dae1c42017c001005e066c0b48b3e80e31314240849510ce217c2128c13040100be0198001034a180443680010c020424017836100e219921b0cd83102501c601980010622180466283ad06c2014c2b083c3078a0fc4038842286c318041b083a9095223fa1b0c3a90b9a1144716402f858a000401983110212114c2dc802f04630d8408a85c7023e1adc36c897906da0dac05e8189052604bc094802d046203cc622876d0d8a1b1c3588791063e179411f86ce805f00cc000860110320c442dc85570c0211a4079876d0d8a24cc0178aed10a100be18885b90aae11a401785cd11ce003a0d2cb3f090204240d28665822a11fe71485c7058a293446888ab023e1adc36c873b12f2251c1b68c4106d6037406481a315fe1b4c35886c70f1e1db41d88768834b35e424a8481034a12a423f87a28953101c35b8aec880f119407f84f9080e10941628a4d12ba196c4df8dc50ed231b40a685e9040a170c2e2858f050a1504647867311860e2450e8caa88ff35e424a85cd08a311444738d0088a310944228e1b08fe2574524845088ff1c4c3a3843b09662da2228c4f90cb626fc63685e9073e163c647884e834b12041628a4d11a2204c45584510eda25740d2806f1095114624a8481117e234408481a5109607cc1c48945087b1afc49d897b0dba01d421e41a58b9a35f2000c8f50002227a020c6830a7500060208033021205ec1a9833d06a2238445987cf10362094429819b0b8e0b346d28bb90db21b7c4ae86ad137e12a42d083210d022e4409a8241048a092408086610cca19fc310865100c21064000829d013905ee1828d8a808321bc0208033021205ec1aa805482f705ec26288e111661f3c429881b068620942e3806f137e053408f417b858a10040bd846501fe1144429417b834a214c40d81f306862514412811f0d6d0106020886e81bf0bd406f82f6808300cc16288e111661f3c0d2881b00822404212846501fa03fc22888530cba11fc35b86d902f6) (ReplayFast.packedGroup 6 0x54e01c8001124201cc49188a3121e092c0a984cb0406207a0a9c8a30496215c45b87d7140217542ec888b0b7a16fc10f883d054a0f8c1f68dbd103e066c5dc86db0dc219f44998d710e82054c1ff80c50a3e05d433b813e854b32cc62081a483a331040e8424b858a087c503883c8407000401c892100e612340728a2112462804101888a834b06941b5421f86222a6c4e542039b7a215a08dc2cd0cad01ce000890f114600e4491892111f2080c439811b0f0e1d043c180370f121b8c3be86ad12ba0c2426188e9116e1f5c0cc8857043e222c520881f03360dcc14c883d123a01cc2ae890518f6109449388ca843f15dc62084c30b820b3452982f7057e0c7c19082950c5a091412b80b50c4e0e4c4fc4199843e0662118cd3d05d1087e69e820181c60f0208dc309098617542e0888b1482207c0cd84c30baa170444585ab0bb2046c36d8941156602f417583390aee215a08dc4c30baa170444585d90ada16fc47488b70fae08041b9885705260ce408d42038072000449188f9121e130c49088a304061b6c499896d15d6251429985d8840723a445b87d71882080c3be878912ba26ac009c9450026250a101cc41058a130c21f840111d222dc3eb86b50baa17642d585bf0aea2b4c382836b017a18c40f18945037e1afc1c183890e82232c24a81a5107a0c445278053082a2b6409741a5853e0692100cc4109861764396857b03a30fd41b541c1931a15dc69d4013803a1db40568012834b0a5c5ed41999772207a08dc4e70e0500e6000804b007101d60648c3f00e9012e300891c80730004490401386d60db43b4809704fa1042000c033000200e4025886901ce0c1408d890b091a1d8403e844b075a004a037c57718e5012e01c8001009624342dd8033058a242c246831100de23ec0b4c0a3024f16ec4ae89bf01521db422a8adc80730004025890d113200cc4858311024e21a403988fb00722b3c484415d87220364220414f985627ea01cc8ef1af201f42dd814f137e00e42f289070b1e323c10b8742829f16ec3e288d502121b643be836b06da2c1c4fa84d1102a2f545208df104b222045cb82cd02572c643404039892a23041cf84250b761f1445688d512ba196c4df8ae71a2603fc07e812b09a200e414380d9032e27ec167877682571f1446a8109102a2f545208df111022fc436d412780660004025890b0622243447787c5115a2354093812b023e0e92095c2c50b761f1445688d5084a109c21488fb1b261adc3be86b503b6251446989f4824f0b142dd87c5115a2354240849511f6230421289a50cb216c432b84bb099a26ac4bd87830d6a0e2432e8705128a01d44db411f8b760b146f380a90d6e1df44a2894313ea2c1c00e80c909761d8c0e286590d9a1da2054c2c5133901f605587428097000468280011215004e00989e6800300040258033113e2844054889c80ab35ac4c6404b800200cc03e804b0236047c02a89cc8027014c2b0801302be04ba08fc11f123e24046fc89e2823f10c448f83050cbe37846c5881b13c6355c1a787970f1e209442986e30b1625b4166836b0c3e27d208dc475018d012e000804b006601f406dc3110c2e02a62ae89ca80df015464f404b80fa0004037886f0862042445987cf123e240432f89e30f2e26ac366804b128901be437800100fa01bc162891f0cce16ec16280a38d6e1df4441406f90de11d42188109058a2934459891f1bc2197c037407d800200cc03e80a3091a0c44300892f10d9028e0518001006602a4063c305125d02a603e8001086200cc23a8de1015221bc1828da50a36362a054c0010862378c0198001014603941bb40a390de01f6000803300fa1234188808701461e8c0cd8bb91a7e1b6436d86e1005225744df89330e821db471684f9029a03f42e185c51c1a250c0e280d7137e14f46e283e11279028e24682a480e31234029856107860f141cb8070810f385c16c8c3b08d2061c28883d109b630ba025c7690eda012c4a1407d80fa0b140008087149a2384459890109f2119407f811b03362ee469f86d90dc2196c4df8741029a34742f484f30a42170c37540878212114c15288b30f9e206c0cd8d3f17721b644ae876d0dc21d0436d8933128a250c0e2801d017a0314310844b0cc212cc2ac810080fb0424000843108ea0b1452688e11166378424588c7010e378c23280fd00fa0d0c1aa882510a62d6409381f103be1e5c07086c0810f119407f84f9015101f6000843108ea378423280fd09f222cc47082c5149a17346f187ed01ca186403e80a3104901f62e687b90bba07cc2be80871c19012e0568e18805f07c40ef8620800300bc44a800111ee00cc47a804b10ca01cc47689e30f1e25b40a78d5910220d3c6d9404b805e225400088f711521ef408482c50cbe012c476806f93c61e5c4d586cd0c71012e0178895058a000447b88f5119a22a43de848100961b643be836b06da31040d18cb915b6356a025c8f70b76364a017c001006600bc188804b114229e444b848100f9012e019802f0002012c24a806f018e29e4625800310cd031e24a800310e101be017804b0212031c1d8800100de00bc02580c70066014c24a8311120611946d080f30256057409640c7989600ca025c02f00020424025801f018e21c4481842501b62e1408a40df8276037633d8b4c81b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b404a809104be0afa04ac6dd0dc219b43a08459023101b60d0806d017a0fb45c48043053e0dc436c86db0dba1b8437189bf04ba19b434d8741022e148c20c8093021900260d08085022a00244bf40938c0222c2004c5c7125213f427a84090db21b74370895d0d5a26fc33687410bca2ebc0c180bd019e034c06183ed0b8e0b344f782850c9a027c00483c9064902160d08085012a080c0e7809b01261f1a12fcc250231080e27e855912521cf44a08aac839f02142088095034225fc0c1c52317661b6436d86dd137e2504336806a812b068405e82eb060e05f40128095053e2e22012c027004a00a44f0417d834213f42ac80f912521cec2d68934812b104405e82eb060e06845d08095170e208204ac0bd05d60c1c06982970c9a0db436c86db12ba25040f3809e810b06841b886d90db61b7437086e312ba26fc4a0825d0cda1a6c3a08baf1766156429180850832025408c8117017a0bac0f383071712043606180d30a7a089410382f10c4e1bfc2e185e50cb2159421b853a810b148c5d98baf0a7a01ac05e80d3010a0bac17781e706560c1c0e786f700820234326406b975e14f408c844317560df403540858a7a02f406780d305d60bbc18381e7010a193404fc0411711021605e827906ca05f40c1832f011a208404287fe811b0824112810d05f501066158bd0802f010440d84c50802033c3e788e1034202343cb878f0f2a1b8c31f89410e820dc408c84430ab2148c15f801717560ed420e804d0e120a5c31e408d8082206c2628401019e1f3c45988e10342023436d86dd0dc225043368741088604645d985590a4602545d5806a811b0104200807b9512206a035c3b508fd010630c84011932101c02083df0966161403588531166238425a84c1080206843e781470002027c2f384f109fa25fc36c86db0dba1b8435686ab0cda1d04252829d0356209402d82d5059a306202dc26104be016c0468249048a2f1c08c406b8b8e160c2ee88250afa050c686832f051a0d940be807b00d60a9204fc4b303420ebc1c484990872179c0a684f11202119c04f8202835706ac6cb409f81e612cc3368113017a060404f44398b5617742b6853b0e9e306c4bd8c0705dd0f7e2008c990802010420383df082206845d985590a4625fc36d86dd128219b4228843917551146459853d03421f3c23f8095023210e605e841598360bba1efc401082214f420081a10f9e051c5d985590a3a148c6948417116625fc36c86db0dba1ab44a083df104a171c6b68389087627e42d78c1887bf22cc27881ab0b06352c5848deb0c85010641c8401082210040d087cf080e105436c86db0dba1b8c35689bf04ba19b422883df0966130425287bb08720102252c8b3092e13c42ee85850afa214c0d584b1104a04c42e383230bca09241418994892f2e8429085e7083a170c6e3870a87bf100420384150dc61b644df86dd0cda114445981a117662e843e785590a46125c14f83df08fd125e20084150dba06842918559080e1b8c36c89bf0cda1a6c22888b317662e843e783df178211fa1efc3df07c627e223fc41d0e161c2433f863d0b862f72228c1a100020ebc0248cdb0932045c07984510a3a10d421c8d4e88a313c427c8467120110f614c879e882b25fc200441197621d12203c02f167e00bc437440180021fdc30083ff80021fe21fac33d13790fc61a983ed06a602ac6a643ed860e0baa06ec6db06d500be017889501ba000444c87e5193622821f0c0d50986036c39e819f08b21ae21ebc655132a1c3c4cc40dd8b9a00bc55b80dc809b110c2918119012a2eac1da841d009a191c38743d18712223a06ec02f113d01ce09d856901b900be0008073005e1fbc47788f70b76233445487bd12fe329436c86db09ea26fc499896d0bca27d4583856507d61bfc65186ff03c607dc1c2c763056a0304629402f80e600bc1c2890d01aa0f444a143778b761b6436d89bf1ae21794266859103ee0dda1e8c5bb0d6e24ec4df86dd0f0617941b6836b13ea2c1c13f819d031a0fac2b284bb17b10f0640a8b5f0763134414343a58b761adc49d89bf0dba1e0c2f2836d173a2e6c4fa8b07031a19341f58565097619fa1c2c0730d3a00ba150c6d90dba257433682f50232081401a8236843f164c37f41e5807a0462058cdeb0c5d00be00087f30ff6130c58387870e821e0c01b87890dc61df44df85bb0f321f9c3f58add0bca13f410f821d06d6079415f827f0162193431e86b3005e0a8210fc4c3160e1df44df8add09fa1e1c3a087890dc61e643f387eb0fba2e7415f821e86ef24cc6b882dd09762efa10fc0b103d60f5a039c0730b9a087c3c04361819a315c5dc434381f6119210fc21f1a0a01ca171c58104a609ba152c4df1ad1092e26287a2843f1a7410f4229871e110a10fc0010f6601ca06dc9330bad01ce47a80730002242c3fc8c9b123d01ce00087f9121623d40d08b83104a01cc25984c51036087c0f980db10a5087e48580d516d60b8a101c6dd12fd06662e1895d137e0bd42f285910425036e1a1858480e700043fc890b11ea035455180578db625fa01cc5c509ea179a000c001121e228c01c8923124201cc24680db107a054c439830900ae269c64289051196245c114875d0eaa1b8c12e8199165a215a0a9c001114600e4490807301b620f40a98cbb0f11) (q (ReplayFast.packedGroup 6 0x19a4335895d137e25040428021088501ce1b385df0002007c160406380b6075c174801f040604540ec83670bbe0004160813b002e171c45a88e51076087c166810d12060b64464897f00c61b6425a895d0d5a26fc2d086810642179407a807283b3080c08a801f04ca068400b828d12fe1b74370866d0e822ebc0be8bb3012b02544bf86d9137e2e4436e869b0d5a25742e388b5103a02141a782cd0b42215419080f503b22cea146cb3900b509961b385df0002007c3fd83dd00b5080e00f805b03ae0d9c2ef80011bfe0ba43fd808d8676023206fc7411741024612f822303062dca00fc5bb1806177c1b38431005e007a02dc5df06ce10c4017800904ca0a34101805b060e024202dc5df06ce10c4004820300020994017828d0ff6068447288b500b604542e38017103a0d9442a897f0db21b844ae86ad137e1d046df8b9117660bc44648063059a168418f832101ea092406f40638b8e25fc36c89bf0bca0684370874117662e44356895d002e239445a87d30a4634a420b818301860b344f782850b91016e2ef836708620024101805b10760004017828d0ff6018c046c0171039018e19d8d1a80b7177c1b3800108620024132802f051a080c3fd8063002e207404684b50982016c1b2885480b704540d088e5116a1f4c02d4365869e2d42046c5df06ce10c4004820300021fec017828d002e20743ea808d00d62152046c8b50fa61c6c14c86e10e820232035c34f12d60ba2031c5df06ce10c4004802f051a080c00087fb0342239445a87d300d6131425a84c1103a0cec17580bd0e6e097c47388550532018c5b9406b8bbe0d9c2188009040600043fd84110bbe0d9c218802f00120994146820300021fec0d08bb30ab2148c28e84f912060bc4464836510aa005c14c881d16e60cec4c4806a86cb0ce41758b0f017a19ac53e42f188fa269a152c8e31049080e2ef83670862080c15242c384fa09fc2a6409180120a9445a87d31076072c04842bf80c625fa10fc4f91a6e2c840f2c9b10c5d072e0d0873b0e8a25744df86e30c7e2dcc0be80848123002441d82a5000202440e5410d979226cc5c840638db21b74086866d02f9016e16685c705321c6c36c86db0dba257435686ab0cda16845e9817d00b6018a048c1a1176600243e988b512fe1b6436e895d137e19b40be8085011a131426080911039021614f82970109024646d88e50fa622d40d0885505320dc436c86db0dba1b8c4df825d0cda1a6c0be810d0122097a0bec0d303c904364df895d17a202142d682d1059e1794313821e811b05f40d0852317660dc436c86db0dba1b8c4ae89bf04ba19b434d806b01a6023404280431ac61064086406b8dba19b436d89410db226fc0d0825f00d50a960048001005e007c3fd428d800221c42dd8c030fc109e62dd86d90db626fc4b685e50ba2163c52e4265800200243fc8203123d09861c482259a161742101c5bb180500260048d050405029e05389068407002448541cf81a6030c08582f705f616b416785e5050a1dda004c407080200240e7813b802e02561a9879d101220345d4833d022a171c0d0836d0db21b844ae86ad137e1d045c885e517660b342d089ef01ea1a0419082850392092409d86770cf219ec3138651169a034c04a41cf880e0024200806d86a6206c00bc4c5019e06840e74009802e10042038009034201b406784c5039f2ee4049c095030501b60e7811503420db4370874117661b743368baf0b8e1b644df85e516b22e4429e86ad12ba0b342d089ef0d020c84142824900da03d409d81190cf219ec328809504be01141018b4c80db06841b686d90d5a0b34340824912ba27bc0e485c7137e179414283210dc21d045d986dd0cda2ebc5ac8b910a7a034c061813b012619dc33c852300da189c328841b040720a44558c7d1149073e0e780bd04c22e2412f803d834200945ae829906e21b6436e86e1030625744df866d0e82130429e8119022629f401e80f30c0222c447f88c517a2125c23e822483071b843a081a10406060a0e7c1a105860c1c0e78b5d004a2e2414c825f06e21b6436e86e112ba26fc33687410a7a04640898a7d007a03cc07c8183098218042db88b111fe23145e88497044b28bc2d68deb1221073e16183070342034c0128b8905320dc436c86db0dba1b84371895d137e0974336869b0e822ecc036808d0982180445880850123010c0868d62810b14f45e880410b5a33aa036c1a105320dc4370874117661b7434d866d0db6097436c89bf0dc6009403680431ac608942918d2901e603ec1058419010a0432036c17d03420094069829906e21b6436d86dd12ba26fc4a0869b0a7a023432681e70081002600b8401080e0004004806d0122073c05e825f171209860558d0084bf06843dd829f14d5073e18c85cd07da072a049c4b50982034c0618435176a2e92036c401080e005c00484b5098213140d0806d0122171c04980ab0de60b34543802501f203d44bf86d912ba1ab44df89ef0a7a17942f382851bd619444078b54813f09f449840938632173400081ca812304543008b7b0495021645788ab014e2292036c401080e005c00480bd07da10d4069806d1712021430088dc810b0b342e380931a86188a036c4b3022a18042ee82ef049621441328937178500260d08085022a171c49484f50012) (ReplayFast.packedGroup 6 0x289c2bb877d12ba196c4df83c11222331423c8c7311fe063410943c18b7601440be88c505b223fc07d82fb15ce15042f2428780a20c1c10e8009078204542e3891b0f9623743fb849300063314462891102fa21440ff820110322814268877d0f120a1c4df86e3032e062c689893106d50f0633a8c35123623140be885084131b3454c4177930a1adc4ae8769041232d42f385e5053e05dc3cd40518012180c004860d00a10e9638e803713561e0c399871f13ea1ad416482cb03ee1d8a1c5c19d12610dc60f683a50e3d0da63be8789137e1b8c56e8b9b173a140c31643659b261ada109c0fb0b7603bc51382c3053a1df4316895d0d262a6417d82cf042504ee2dd838b0e521c844d786e312da1e441b5836d13ea2c1c56e85e51a26025c2b2813a865306344ef43238c4e0d8c352832305062f2a192c6f90f2e0ee422b8adc857f1ca44d786cd0f222c0c17d42b18aea15bc5fa42ad8c6233c2146c2850df90a2e36680f300fd09961258264851331ac539426580921b64377877d17362e7c5ce83bd160e1ad4206405191260142020c5bb0ba631cc154877d0f0606340ce829712ba282c3268041072607bc29d425f83262e9c60b42598efa1e244df86e302e22b72125c2cd0b76257435689bf0f1a0c842f28add09461bf2116c31f0392084a028c0511235087e024822c80a320dc0288911043e08e61ba886c843f244445888dd0f960c243fb82078b7600242898207173a0db45cd818d0caa1ce410f82390efa27d42ea84cd13be15942f287930d16249211cc95d1aa60ac403f421f8976109c2ea877d12ba01fc0858a9e840f16ec36c86db12ba26fc6a9896d00fe17942ea80fb01f2164426684bb13b9014648d88370516244410381cb1032082c45888dd0f9616ec610885100a204544f78cd7059a007c362895d099a12ec35882d50db216ec4fa816d183101460288a3c840f082c46e87cb0b76002428987f7040e045436489ef19ae2574268821b8db205c2103ca41040620644288c87133d05c65ce836d02e2377a101c33903b3301417441cf8db21b744ae87531aa61a6c0e6c07f14e6115c5db41cb83260ec20d7cc0510a1008e02f81f5007e008c5b141ab80c60bb20ccc1b501c604ba096c55f00a6124411c823d05120ab40d781030259060e1a783ec82fb289c2bb8c8a809f013c097413b899a2c4209bca270aee07a4685410d8abe27da053c34f043502562ba8b108127214c710820081231094209408d869e289c3ef408589761752031cc1b107100960e68a38802f07fc50a40159c42214a004c015002e177c1b38431005e21a4042890d067a22042e380010fe60d4c5af88150012009442688ad11aa018c36c86db12ba1ab44df867d0bce033c2e382cd17920c8454c8681026e1414124825b0e62055c267867e810b00542ef8367086200bc434801700021fcc1e0833b1102051c2dd88ad11aa0b3404286d90db62574356896d0b422f2419085d50ba603d424f84cd1831021600a85df06ce10c40178869002e00043f983c10676220416685bb004a21343e288d506d60db45cf8295053a195439c806d0d8a1e3c54c8add039e141425084bb153d01b62dd86b112da1a0412c85d280c72d7c1b64017802a242c2ef8367086200bc00a8869002e01f441a4017802a242c00a83670bbe00043f98431005e21a400b8025109a0a64031890d067a0d4c08a881516be0da436c86dd12ba19b460b88c10b420ca43ac80f3014e23ea031c5df06ce10c4017801510d200043f98017004a308c426405b833a1932012c351069e0f044864017802a242c00b81e9002a341c00a874306ce177c00080150fe60f040a385bb109a005c0eb88ad0f8a23540188115059a007c01240178bbe0d9c2188015001224346118015002e1d0a00fc77d003e257410389ee802f005442685df06ce10c4004890d002e045400087f30782051c2dd802f10d222b43e288d5038607f4166801f004b2c1c2e984cd0976009401ec6d912ba1ab45e985a0804b15b41b5829300430754137401f859a16ec3be878912ba1ab44df86e30b421e345e4868106422b742f28b9b016a15a42518324802f0d9c2ef8015086200244868c230bbe0d9c218801500021fcc004890d1b960f0200ac3670bbe10c4017801510de00542ef8367086200bc00f8da8802b007c00b8021123e01b400a8bad00b5005600f80170042247c036803d017a016c00f80170042009448f81a10f9e22cc470881b1472070c4bf86d90dba018c4df866d096612d42608113023203d400a86210c4e1a4437f85c30bce17942788593123206640d58073859a2092031c1a1012500f61b385df00022ef2012c021002e007c48f806d00b6005c01083670bbe075c00f891f05de02f401284c1098a12cc12f81a10f9e18644bf86d90dba1b8435689bf0cda1d0453e84a51035009612f818312fd008600b85df06ce0ffa00bc063060e005c00f8972802f01cc0d0801f004225fc36e86e10cda1d045d7817d1766009408a80170129009619e808c8043008400f83670bbe00042188c1480430214039801f00b6075c17780bd04be0084300824b1a0200f44738850804306840128091004204641be8b5b0cd5021600f8073034222d43e981cb1766239402d81d705de02f412f802109820afa010c25f034202440c1811916e6))) (q (q (ReplayFast.packedGroup 6 0x285c4a2406d8066004c03681990bbe0d9c0a9860d0b7605b4162808d02d223fa0d3c4b309ca1754705881883330d9c2ef800102e31834436406d802605c403641778b76261465d86b70f121e5c4ae86b502ee1db20b8c0510bbe0d9c0cc815280db00cc036886482db124c00040138066004c16041298aae31c2046c5bb02da364c259815a80271f8404680510fde04a416285bb00261fc4051cd93014505b62dd87ad017a0d92094c1a70fe5023616080510fde12143f984730fe2004e3f087eb0fce1e6423289e301fe1e5c37189ab0d9a004a019c5df06ce0b5c0368033011a1fe400089190c0e247c16b806d006602343fc88f513e6308c429812902931bb440d412985ae01b4019808d0ff216ec47a8367060a05c4073812918fe1b6a094c5bb00660b5c036808d11ea1fe44f98367060a05c42ef800111c21f3c459836d0f6e2e740c580770eca31bc25984d909c22c1c6a5877d0f12158c4ae8753137e1a8456e85e5039a165a06ccd4314cd023618487ef06120b0418483070fba02343f98c230cbe1f7c3ed8d7f0e55023618481a680670b5c03685df06ce023401988f501ce000424380d913aa247a06cc08d05ae01b401988f50252177c1b38001090e039c06c8838825300cc1b3808d05ae01b447a80e70bbe000424388e10f9e22cc0948913089613642708846825316ec0e78b9d06d60db414f8189025203cc03f86c50d8e25b43c886b50ba6175456e8b970aea126c4ef4033811a06d401985df06ce0004246860d018e20da06cc44b0d0a14940974033811a177c1b3821d01b200cc30686031235036610e808d0bbe0d9c019808d036a144c30680d90c1a1234073816d1221048e1b582a90db215d42b7824a81b316ec46e88b10f96308406c81cf041620941b689ef19ae0b3409186c502921ac419041b585ae01b404685df06ce0664000408d85ae01b43f787f9011a06d43ee8acf0fed02360da87dd090a11cc3f987f1011a1fec1f887db07ea36943f1408d890a1fcc23987f113c635643c787db12da03a404683ec836b0b043f587e70f32177c1b385cd034e1fcc0da87f5190a11cc3f889e304071e5c3c786e312da2e746208314836b069c3f987f7036a082c29f8d550fd20eac63887f10df6278a0dac47309121fc41ea87e8834f18343fb41998c1a23ca0b8c5df090e00ca0b6c64b13cd05761f58c1881b3080c428402b8b763082014c02b0052151a036c05100da036448f412d8bca179c2cb83cb0ad2141434084251be50406166895d0d5a26fc4f786810bca0a142b4822d0b2e1a543b340d980a2029e00480938c0e2462036c05111c222cc3e787f910de002428985bb01b22094166806d13e6024c40d812304b2038c0da85d5096613340cc8853069e059409886b50642092c35886d90f1e05c2049c10102b901b606c882500a20b342dd88e10f9e1fe443780090a2604b40ae80931072029c2bb80ef144e31cc14e829500da1df40d386db0d5a05b2049c00900a21fe43e788e102ba206c2dd88b30a2609642ea84cd0126066638d872d04961b620aec2cd0b760ec44cf818b032e1df43c4895d0d5a26fc37189ef0d0217941b5827d16a504b606c882500a223843e787f910de0024289812d1036048c41c80a7033210e2091c2cd0416299c364895d0435036602888e111661f3c3fc886f063205744f9843501b2048a21ac0510ff205744f988e111661f3c08081239036308c6fd41018b760ec4268899f0316065c3be87890f0625744df8d530dc600dc533807f0bca344c70382d10b22198c091810082bb0c6402888e111661f3c3fc815d0a7e10d406cc5bb0012144c1d884d1133e062c0cb877d0f121e0c4df86e3000e00dc2f285e706d609fc32880770c9a1cd433c87650b2e0f2c2828425134a0b44615813f01b2110400d815482bb01443fc8913086a04b62dd805111c222cc3e887cf0ff2246400483b109a2267c0c581970efa1e243c1895d137e1b8c01b85e50bce344c1b585911b9a198c091890102ba20e44988063025a10e60be88c682bb299c4a7807e82471934212812302ba2c4221bc5750a6910d66ab881a886725744df8501153110660d3816f82de2e5c209c5ad05ed08b616685c7045a27ba1c8c3910885101605e8e2287e726fc4ae817502e618bc17b40a7814e214a011c0cb00450f5e23883f2871b10141eb414f8b6a27aa091c123029d008e1c68022810f11cc04342cb986a261a03ac2cb00e90b8e1a082e2874700ac1d144118672139a0dbc349036d0fee1fd8398881b0324203c2cb05b9066624881988803072c62e40a79036029c437419980a606620b8c1710bcd0ffe55d82ee87732e6c64b8b06821f13342ba85d081530b1406a85bb15a2250c62686b70d7e043c4ae89bf01521a343b485e5086615041dc43df944a1682028c0090c0601421eeca9d0db90d961b28942871716ec14386d90db625744df896d15d60bec2f286b5099a0a32143c5bb06d60db4161838a842715dc109818d18e50146028860d00110146143891b10da014406a85bb001216d44a188ff0d6e11e46c9405180a200243fb84930622331448880090fee124c2dd88b111ba1f2c08f842511fe364c35b877d128610d4583405b831a016a1e0c2c50e650a1e028821d00120c1c143891b0f9623740e583c107932f5c0558a3c8783) (ReplayFast.packedGroup 6 0xe041628d448797144c0a7438583c607dc2dd88ab0f8223ec4bf8ca50db613d44b689f51a4a1ad41c240df8b762e5446a87950342037a1e3c5bb0f8223ec6508056876309640a743a98c1a23fa15ac66d056a1b74703406d80da1d221bfc193019a19041b6407d802604240cb837f00fa1eac5ab83aa873326fc4ae8b0a86ff01f4009890301f62cdc62f890c86cb073439187be86330fec22442bf85322a2a158c66f15310a360fe825104e90a260e6872304e6088417d410d9906144203ec5bb032e004c08485df06ce043403e84730f560eac29f8289190a0ac4183885d10d20684652897f18e613c427a86d90aea15bc233895d137e03cc2f2828d05f50ac641188350cbe0afc3ff428982121eac239860d106e155c496407d821a065c009807d05120ac4160c83504b220ca144c21b02e21214183860d198a244210dc60d106d01f6009821b051220ac03e885e8513004c14482b180fa219c43481cf81f6317a03ec013039e0ac45af81a100fa23ec19d8bd501f620941ef8a2685630ac412c82c0862b0cec54642c180de2f5403e42b1902601bc07481831095073e1838193039e15741588d5900de03ec0dd884d006a296a158c65f11f50a2641a81a10511086e10d860d1189086e10d8193090a1834156421b8c1a0ac416088ff11621f2c01f804501f60e7c639846106da15d42b7820f0422086a144c2b10f4220a441980fb073e31cc23081bb06da15d42b7820f042200fc022821b8db2196c21641cf9212356447f410d832e043442f88b9114a1ed4462860d1182080c32f89e3101622fc074847313cd04361448013043a065c08485df06ce012408684730f560eac10d8c850626073c18a81a1194a2b8c0dd4315902a0afe07489e6839f16ec0c98c730cbe0db42ba856f0f8a22b446a81ce843711cc306821b055b0ab4436421b8b76064c45888dd0f9631cc1b685750ade073e36c86db0dba26fc333896d0d36179416782d1097e2fd43828bcd0c61043602485bb07520c641b281cf021a075c0f481ef03ba086c0e68869102a2f544cd41cf91560734456410d80920dfc0e7854f0b760c5407d81cd021a06ec15f87c50db21df40c6819d173a174c35a857517b22c44215845a839f242445888dd0f96073a1bfc7c911b222bc0e7890686cb0c64242860d009221b440c82c101d213940c48c2308922f5c1fd816a863301240c982c10c1a0dfc1b281ef03ba0c6410dc8d10f82086c47d437f915635644564365862a0c6607d8bfc862b23443e081cf11f50b0664688fe855b275c40c4289802616ec0cb81090a7e0eac3d58289114a1ed445f80fb00fe1b144ae86c712da1b643c885d30d6a02565cd8b9d012a2b72144c013043a0ac414482ad194e219c70888131afe1c42144c04906fe0df414442b1881610243ad88d0855b329c15681dd03de064c3e08d51041631cc1b687890aea15bc36c84bf12ba1bfc17a82d10c4d0ab60c98049147e256c1b6425989f232920cbc5df06ce065c093802e82ef0dd40bb424b8b5e254435d856f093a135a116c3870aea307a0cbc19703b701444324197832e0c1c093801300a223dc47781a10cbe204403787151091065e009812700a21ef446688a9117a23dc41888ef0092065c0ed81ef03ba086e0d081bb194a31cc07a84f50559076e477804911ee22a446687bd039f06842dd8203194a31cc54585e509ea0ac20e6c0fb1009065e0d08051117a16ec02488a9119a1ef429f8d51194e082c1d586f90eba1e5c47689e1124a2b7468980f301ea164427a846d14ea03641de82cf1a3d062e2bb8a34829715dc44341278c1a00ca086c0fb12ba10cc58082fa8067014447940138bbe0d9c019801310de1fe40a989190c0e0434009891f0b7600cc43789190316075c3fc88e10f9e22cc07881f31072214c029855f056608dc10287691a7e1b144ae86c712da1b643c889f50baa1ad41b58add0bca2e5c2ba8097093609fc4ef410d8026247c019886f03161fe42ef836702a6043424384310a2623843e788b3032e20940a5895d137e168456e8127033303cc570414b858e078c0fb85bb0d6e1b643be897906da17540a5819901c2069e0598652832f004c01987f910de177c1b38153021a062c0eb819703e6214c48c82b3034e09440da81cd0a5e23aa0e6c013006621bc3fc85df06ce054c0868487088d06d61fd839907f209c20d3c0131471065e00980331b12062e009803310de1fe42ef836702a6024c019801310de177c1b387f902a6144c47087cf1166247c2dd82c5128a1aec35b893b126625744df86dd0f0606643b485e506da27d40cb818b097e134c1428be283331b6c362878f06d60db43b4809704fa1062086c013021a34d208fc5bb058a251435d86b7127612ec266895d137e1b743c187690bca0dac35a827d0df904360098919006621bc2ef83670ff2054c0868607123d0436009819911ea2464019886f0bbe0d9c3fc815311c21f3c459811f084a240423d81a700a6157c08683c7073a0e0c4a481d703e6214c1598237040a15243b441a78066004c43785df06ce1fe40a988e111661f3c08f8425120211ec2148427058a16ec463866707122a5435b89490ade076c46941998066004c4378375107101b63e588b111ba16ec0d3401380da00cc00981990bbe0d9c0a986030bbe0d9c59b815282d3)) (q (ReplayFast.packedGroup 6 0x12cc06f85bb12e1037e2dd8835120e05fc0ad40a780a223da020c19706d100ce009803311661f3c47088c7025621bc02088250b8e0b1c0a4890b034225fc36c86db0dba1b8435689bf126619b43a083210d022e442f285e719b2097c2b4828309ea29d429180a7038e251a053c3630c4e132437f40418082029c218822d006604ac43781e5118e23843e788b30b9a004c2ef836704fe0a3442985850fda037c2ef803306ce004c02081e5025608b4053827f051a214c2c2823b0b02186443785cd08621fb41298839056609bc0eb837e851b00cc095886f002601040f2822d014e09fc48581f302d1097e06080b5022508b6019812b10de097c116882484bf00cc095886f002601041a0885303e624643038169121504ae053825f025600cc146881b01d21052146c03304be04ac05380130292242c0d081e517721b74370866d0e82246414684b30a3a13c420a80bd088a2534089428d8dba19b436c89bf008200cc12f812b043a004c46381491216068447088b30bba168c2d2806305de02f408c8113054228e401a803f008a16b416782371556085c689891284bf029c2188033118e004c41c80490256052448581a1008217342ef836704be214c14687ed0b090a360098033029204ac48581a11072231c024825f10a62a2436e866d080a29f2095c03300820d4c40d835110a60cf44128013118e052448581a111c21f3c4598bb902561b6436e86e10da21d0425c85c7137e17942f3895d020227bc2d08d130a82164410780f5055109fe23784e3088e32a41fc85dc845b0b1c2e38013006601041c2881b06aa214c0f989470d6e1af449d86ad12961b7418f8de906d5079601989010292242c27c801301f605f63918a9903ca318a0a4c0410066024a05bcc1b016d029e0198041014e23d2019c0130212052414680330082004c13f860102f9021e4338121102500ce0a480330082177c1838603010e0104300822c855329d468f83b6845b004c02080330c060aa4116882485530aac51e414982760102019c0410c02004c0a4810900660a362398d31070109fe3018040829301040a4801284cb1cbc1b6424b83422df2116c909181623fa0ddc05111dd05f647f886d068624220a4c601118a180c484883711fe012407d836482770144253412b8092097a08fc181096102a62dd8c0306da0dac0c6819d052a194432a873500f6141452b407d9a2624c203dc57b0ae61c12020c07d123e238445980130082242c0d0806f0cbe3174412803d09ea3292020c07d123e23843e788b30026144c05488250082087408f88f5025621bc166813715322404237839900f504de2dd86c512ba1b1c358896d0db21e4419086b513ea2c1c5448add0946233a095c5bb02ba0b1c104836d173e0dac0ce893104fe09ec09585e4823f087403e891f0b76231c47087cf1166004c1c48a090b9604dc01e818d033a047c154836b0aea15bc36c89df137e344c080411f8b76047c080877d144e043c35a89310c5609f439a85050d9100f616685bb18e60db42ba803c826f0e242e58a0901f604ec0618213173e0e2a08fc5bb02fa24c468989bb10f9030e21285bb0db21b6c35689bf128225b45fb8add0bca1abc51385030186034c191404181522094289807d123e231c47087cf1166004c41c8137059a010447a811f08de199c03dc9d70db201ea08fc07d118e247c28980a9104a20e409b801311661f3c470804111ea308c4298149023d01061c482070082172c2ba856f04c904de00985bb11c222cc43780f10c9208b41c2824b162d047e47087cf0026240402485bb06da06ec36c86db137e25b456e86b5160e126c22a8bf7064902a6289807d123e16ec46388e10f9e22cc0098137051a21bc0a782c5120202a447a846f0cce1adc36c894512860db41b581f703c6042c0c6819d05863272054c14f071202a462680d5023e1c5c03a85cb01f207dc0f1878f0c420e9456e873117310a36009891f051a214c15f88f507aa31cc51c856d08220acc48c42bf8026100448f428d802601bc0c9881b0676289c3c18a0b0aee05f429b88f503ae266a104ca2703e603bc3c4829504121b8c5cf414b83e6052a09bc07d123e23843e78839026e05dc437413780fa20e448f80131846214c1ef88c70fa204dc47a846f07aa0ce41b686db12da27d4583856d0966111c00783fb0519097e0f482be826f004c1c4825f026d0f7e03e88c7002620e4024891f120203ec0098c2317fa3172192c04906da06ec37180f71a3e0c921eac8530293064c0a44137826e31721e5c1a10b7609644bf88ab0f821b6436d82c502d231cc69f89bf12da314c00e81c50bca0304313856519790ec62dd886701f613e44b0415d870a0b1c2dd86d91726057206fc04901bd0ea62428c70870b064c0668b6e82bb0b1c2dd86d90db61ab44df893312da0c8456e897913ea28040ba84a301820572158c0fb12ba196c15842b582fe07ae0c98c28832f328c34480c11635037e0c980cd152219c408c81eb056901f6009819700fa037c1c2890d058a0d0c481847318a602f44f3416982d225fa1c2c0df166d04860c980cd0241037e0cb80df08e634c4009810907032c943d54209944e0a743c4862d1356328a06fc07d002608242dd80df070a0e041d8438591560e141e342098b760ea41c083cb172a1e5c16282088703) (ReplayFast.packedGroup 6 0x6424185130862247c47088b3002604241b3821d062e00f441282cd026e2a6417b8a67120203cc121403d86723884174401f800a247c01980190906004c513877d137e01bc56e818903262464278881b083e14a200cc00511ea002400288f5123e00644378005116623843e7801306e203546b285bb130e244c0e5881b007a0db41b5801f031a0674412807d0f1625e201ec01301aa001447087cf11661b6c1bb8b70803f00146fd4019800a23d448c8033083e247c009801908a611dc0e5881b003e20e401e8853057e07fc1a7882504ee014448983a70a5614246a54051859a001441c891910a60acc019855f0026072c2dd88e11166014436c86db04f22574356896d05aa12ec2668bc919c5014616680130b76001447087cf06d60db45cf819d00fa24c43cb827b0b160c7a01ec0130b76001447087cf116601bc51380ef052a016c3c487830dc600dc05484bb084e26941678c2b195e014200fc013000a072c2dd88e10f9e22cc6118c5d104a007c103810f160e1ad409184bb052e0a7c194803c80a30e4c3a54019800a247c28980050026072c48080fb11c21f3c00c821d00a2317441282cd0b4230dc4ae85030db20a1a028c01301f6001447087cf144e084c3be895d08660ac42a082fa8033001400981cb103620e46118551000a004c0e58901084a16ec47087cf1166006436c86db137e25b45fb8add021e1ad427f86ff01860e4c16a8626803300144808425002616ec47087cf11662e6c5ce836d173e01b402d80190976133402889de80db001448085bb11c21f3c4598033075e004c5cd8b9d06da2e7c32a862d07461ce43b3806d021e1ad41dc406d8efa1e0c32d89bf006e2b9c09680f702160b4c31383930d5d014635a85910a4d006654f89a505a632ba002c0330032004c002847d00a201b4300800310da01fc0b380bd019a29a440c407f80da180c682406d80fe006401980130212001423e8051011a01b448681a1058a177c1b385610c2e1eac0b48c531a7e075c0f980bd040a215422682b3077e08da03fc033000a006423e801300da000c438886110ba21a432f81a1100601bc41f8013034200cc32f801908fa34c465284f5007a0a92036c033000a0064028847d000618340b8808d123501460938005003200cc23e800304a50066019801900a2180c00284890006004c6828041010e219c16284eb1902314a020c0fb008101460098033000a0064244800300fe01b4306805080ff01fc481834310e101fe1d883cb08123292036c90d045a21a2028c91b11fe21b445888dd029d0066028801311da03ec00c86030376010627c817c803301444768013014e00640e781ba8033014447688a9119a001401980130a26123c0a7800303b500160028601106e004c002806d00661224020860102121eac1d3839d00322442020c041000a004c04a860100fe23fc27c80fb039901fe0098041012a218c03f409584be20d203fc0050c02004c020890911fe244407d872300fd01b609d80048083180c002c013000a20ec019804108fa0424036890d00a225fc47b86d90f5605fc1d3891480db2cdc002c01300da0d9c0848005006601042ef831305e100663ab8a7309e21d741458466800b00cc0208013021211f403680050f560e9c04a80190a3220d204ac033008211f40368013021200143d583a701d2037c3d6401980262d7c00c8095102d00660098b5f06da197c36c817f120d00160098033008211f403685bb00a220c446687bd115223bc0d0836d194a1b6436d86dd0dbe13c427e895d137e25b4336846b0bca23c42ca859100fe299c07a82cf000a351c65e84c70a2a0464313899500320a7c04e406d8066049c3068041025611f4036412b806601040098109024e04ac1d383a88257004c019860d0082049c16b847d106e244415a82ac812b05fc614404182560104486883b012a056c43840418256004c1608095006604ac12984890316004c0f6804104b2234445583c6808307b4009804107a62c1a0c5c5bb0026219c3d488690316092c27c883f104a238c6d6412b80260254019810906ce049c30683130c9607aa036c171106e35ec036409580660a2410d80950aaa04aa0e6c72305f60bdc11085ad039904ae009812b00260b042dd853f002609cc0e7818b11a222ac3e0884b0406197c6ea88130b1e35fc15d800e84e7004c47d88ad0552308c40a884d1afe1d0a04ac21b012908861108272812b004c04a812b8256243204ac0130582004c14680fb039e1f14456890700fe1b144ae86c712da1b643c886b5012a27d2146c033075e004c46888ab0f8223ec47e8203034232944bf8dd518e61b642c885750ea630cc539421b851a0a2410d860d123614fc00980330c1a122416b88ff11620ab4154c0fb03260db463986d90db615d42b7895d086625b417d84bf0c890a863c181e919910a36306828903d710c448d88370a26004c0f5882511fe22c446e82cd026e2a620f5c5bb11fe2444610820b01f6214417d8b6d12ba07ac40c42898026029c2dd805111da20c407d8127037613e4144427f92ba26fc53d425f839e20ca129c5df06ce00bc0ed422d91f622b446a814e808316ec3be89bf172a1e244d5883511f61f14456804083cb1b6436d895d12da001454c415b802606840f6890309f238320a4ca171bb104ae0e7890281bf)))) (q (q (q (ReplayFast.packedGroup 6 0x200a0c1c1cf030621b20e7c0e910d9062e05380a500de30d40758867163a200c2fc8869188e19b40c540eb986a11cc2fb85f901d61eb422683f7163a276c277850d19ba12b461d83310a96093c10c40eb986a042458e80ea839b0c1c51840a5814e011405240a7816e029a090c58909d9029e09085df014d048648f8839116623843e7806f039a21bc0dd81211175073648f804511ea0d9c0ff836d0db21b6c4ae86ad0cfa25b42fe890b0c360acc0e6804511ea22cc3e78255017a2b1441285c1059a0c8418f80af18ee206c26580cb0bb20bd42b381c90502002a0e6c1ff039a20942e082cd063e08fc63b881b0996055c2ec80590ada09c20e6c7d104aa31740e581310ef5072e19c89b9065d06ee16385c106da1b6436d86ad126625b418f832112f2251c50085d3038e159c057849f01a21d8a0cec0cd128506660cc8acc831b28044be897882b7044c5718c9080df01bc41c810b8bee20da037c06f0bde02dc037c19d169606740ad819d16ea01bc0c680450bee23cc45888dd06c224b4244810a831b15742b088b111ba042e0c688c480df01bc085419d923e214c2bb806f103635cc26585d9033321fc3c4418d8aee132c2ec878314161e2431f819313a60a5414e853700461c9429a81e1076a2aac08b418b8dba2ee20bec36d0db21b6c4ae896d0826174a0bbc6ff0b7e32f209bc3b3083901be03785ef026d05760d08168826f01bc05bc5f1123101be03781370342011405b815d1092215441f82c506da04ec36d80f301f624cc4b6884b08e605c423388830b9e04720b8c93312da250c43c85d882bb04dc03780b702b905a607d813a82bb06841b686db12662bb42fb886c816f02dc0adc5f710a102de5a5804503420db436c86db12ba25b405280b717f6209205bc0e902b615dc2ec85d3096616b43d68a99106502962fb88f280df04dc0d087cf11c222cc429891f00de21bc16280b7053a0a5456382f706da03e436d8933014902de0d08b730db624cc4b6894512861cb40ef81f10182189c3188cbd0b7e01ec49e84c713a501be02288f5034202dc41285c106da01bc36d40b7816e20e209bcb75026d02960528944826f242c48f885302ba20941668045026e0bdc2e086c512ba1ac44b686d91315057641c891f10a6011447a80b710de053e162814e82b70cec18382e9151a37b20a7c57705e5021e04389428277316c1b6413791ea03cc07d890108de284a096c1f710ed04ae286846680fb155c234404580fa001448e800500fa2484002807d0c1a243c02281278c02248a091c5771995047627889d106d90236046836c81ef033c65f40c3954e231a054c4c1045101f605485f100c317bc48c40458186018201fc045007e01f2054c0f7169602a208cc77f0db503de08c80a901ee17dc0618908823302a407b85f700c22422087ca67186229ca085c5f7103101860d0836d0dc21d045d0806081ef17e405440f58f0603be5058b2c81bf25d42e940b1945228f2054c91f016202a4061c1a118060db42d68aae8163247c05888e11216018600280608163144c054c0051ae901860d084c318060db42d685bf0db21b6c370895d00c21d0417b8735189e03e428340a7834235d204ecd0f1bfd0146177805105d502562b5828f0431024e2628150811b35c436d408781f626a2042c3070e2901fe2bb811c80e7034c1c8406f92da287a030c96d00b625042ea85d915d6079c2de83e90c55016e2df8084807b0b4c122868080671b8c544401f850a1792009c0130a72271429a40198a5e0f6a004c3050abe0022009c4bb17bd00260298a5a800b001400980190b9a0024218801f0fda138c485812110de010448080330bbe0d9c02d823b00c2214c30c83d7122604244bf86d912ba1ab42c0803d056607fc13782e3047e2094036c2cd0d0100f641c831714ce00f40394061801200cc00280130032007c271890b00822404238843109d62d7c2e687ed0966016c5dc86d90db61b744ae89bf0cfa1a6c036891300de20e40308157017a1054066886e80c3001401980090862004c00c84e31216010448084710b9a1fb45dc86d912ba26fc036891311c21f3c459805d00be018403e85ad016101f617a82f70422083c555406f83d2098a00fc00500260024019801f121601044808471089602f4037816710dd01be00c800900b600140198013003e242c020890108e2111c2ee856d070618cc40d83dd177101b64e1890080b70014004843100321734009805b10de01b409087ec80db001402d886f058a004c0048033003e242c0e78c53120202f455f405b800a006419e88250b8e004c004803300b6242c0e7897f12021b64238827e80b700cc0048483000a006419e8825059a171c1a9881b00262a2436c895d137e168454c81990bcd007e00c80050125002600288f51232006430380088033004c002801f1216068448f88e10f9e22cc00c886f0412214c1b6865f02ba22ea00cc005123e004c00f890b03420064084836700de197c429881b069e31dc546805183fe0c5a00fc513003210c4002891f11c21f3c4598013003e21bc1048853058a04840bb881b114e20940ae813706da0dac5cf8769033a027a00fc005123e00cc00c84830b76004c00f885300a220e44eb881b032631cc1b6856d12321b6420f855f056626fc57885a880a3001400f88530066) (ReplayFast.packedGroup 6 0x226006808883ff21441a58303035e0ba20f8c4fd172e1472007c00d001d07ae2d685af1541057629f815c812b14fc04a413f859604fa0f3ccc5027d0796501813e83bf1d8409f41db842e04fa0e7c3a7027d0736296813e8397154c09f41c78aaa04fa0e2c59d027d06f629f8530837714fc1d6418b8a7e0eaa0c1c54f027d06061fc83fd088d00363e687d1001a06043ec800519dd06062fb87d082ff012451f401d858e171c16d801d05b905d6663894282e3130c5004169825a1bfa0b3c475089504fe489813f1136001448b85f71221057618480e70bf229042ed82ed0f5a276c298414b881e113a09fc9110c1e244a08fc4c3023d04de262874c82570c844d185d2813704b46514043833e010c291809b045d043606084068207000444f40998b8e0c843408133026a2cca038c0710c1e0c3c4798099046617ec48e8837061e0d9c4888103156e16ec08680e70f5a02b42598111965a15dc361410d847220da082c9e31bee1e3a081c10310da20dc4888afd11fe028c2fd891d06ce1b1c3c889e3156d040e47f883702060c3c07380ad014617ec48e83491236278c3bf878e8207039c18782ea815b21441a281af05cd028e1b38ce68133181448d85fb123a12341b38ce7131e206426589e701ce21b46bd808f858a1aea038c30f06ce339424685fb0ec233e43078ab719f6339c0388cf5193e0b642ab846908c6040c086407186ce12341878cfd0ec2114c4f183ad0f1e1e544b6868f00e2023c46240718ec201c2047c39f025603cc6618acb10310076085801d0d020c842f28569038e02bc005403f821600742d089ef0d02179405681c5165d00662238397003100be70a8ab48007171c2f24001956e339c67d889d0bee00043f2803f0132225467e802f10b6023c0018c08811f0d3c035c08f100d000e67e8cfb113a17dc0008099005e216c01f80030b6e03b43d8806a800702f455b8ce719fa33ec44e85f700021f9404c88950082225c017885b09861804638839d0146000c1d38827113605fc3898ab30b5e043a051c39d00021f9444783ab190a0c1c5408389104e1c640248b42813333ec44e85f700021f9401f8cfd19ce2adc04c885b014621d460582cd112e11cc3d580eb104e04140748807159a0e643be4105873a11cc4f383a7021e226a051c6a70bee000419c81fd05d216dc3f287b1039624ac0c084670082225a04cc89d156e33ec6738cfd0bee00043f280a310ea00fc44e85f7156e041404c40a3858a16ec60580a3112d040619d8806807f040467d889d0bee00fc4218cfd156e339c5138783026e201c19d811101561a9a088ca0b0222210a09bca270f0e1d043c18a0b00021f9404784cb032a22544da889701d60442080c85b19fa210c0a58ab680e706546d1403f913a21d44218cfd156e16ec2fb8ce719f6000416687e51816225c039803f10b600bc051c473014501ce6738cfd10ea22742fb8cfb00021f944218ab700e6040444a40738f5e22340478072820304dc43a4073859a16ec2618b070efa1e0c4ae86ad137e00dc5e4878d14ce0c8418f803d0bca2b746b684a304920d8c03986fc807f339c67e80b50fca302c44b82cd156e16ec3d78891111a209c18380eb05b2225444784c3160e1df43c1895d0d5a26fc08086d113de0c7c08585e515ba00fc2a0824914ea0eea09bc843144e34bc3be889712ba26fc23986cb15b904465968826816b33ec00085df19f9024e2de856f0ba1023e0ca84d1019e2244446815d0e4219ac39e85231326059c38e8037000e1e0c0498157140a2b2c02d85d502ea023c1f285ab0b7a1c1433f867b0e161cc409f8507016a044409b845c82cf033c268844302ba03dc44f81950e7a264c278866b019e2de444b846708fa0f420aec94112da2c8a095c4f908bd04a619081750bcd047e2bb8260823b001447c80450ff9042e18f82830bc904164518ce719f62b2c00087890fca26ac0ce40a78aee294a052c1e90aee28645f74085853220da03cc40b1ac21662037c29506d5009e05385ef004d00b60b88056804f009c08580a6804f0214082802d104a01bc08e8079063a009a03cc90d02ba240a037c5f9014d009e09d802701f6234445581ba805b02140168105014e17e45af806f02ce03340b4881280df20540668b5f010e23ea016c105010a0294053806f006200b403c81a102d21c4208ec5f7014d01e62428dc8805b01bc05385f70bf2047c08e80310dea003c0168079037904760528085020a01bc01880a70bf2372408e89e6823f01bc05380a5010a041401885f91b9204742b089e6823b068405e80870e21041604280a7014a17dc2fc82c5121206842398c53017a1eb4259813b01e60474233409f8a1a047c0954085814a029c0378085013e209408281290bf2073a094c0bd0399041608485f710da03ae2398128813f029c052806f186a21c404f8b1d1006219c05385f910d2132c0f28bb8813f042408280ea810b029c052806f1696060c04280a700de09540848c3506ba0d7c3d388610f520224045810510ce35dc07d81a114da044c334895d0cb613ec04f82fa820b0d7c23985eb020a119a0c1c0a7014a01bc0c58085904a060c2fc81cf0bee02145af82cd06da1b644ae8a9911fd073e4348867059a06845644183821211cc2fb85f90306073c094c3070252327a0e7c8690332)) (q (ReplayFast.packedGroup 6 0x104451c4253928e00fc25b823282470b14091423392761e0c35b86ad12ba0b142dd8a01127216842638282813b027415d41b984660aaa083c4890ac20f0c0298397078a094c0dc8106813b027417782f1022a17dc0028d0303322062178c339001e09443b7821285df0bbc00040b5816a1f920c9c1a10326204c0cc890285df0d141818b4f001d0b9e168886e85c7130c2e842d58712250412e8be905a9004e0248389181a0ef4378894104ba2fa400942d5802610ea15bc2b705750b4e19a82ba85a321b430785f710b60014439428597721b6436d895d12da1a8a08cc11917dd092e265819b13a5090e27a85e2831f06440d1824280f3109c14a40298052151c2a18285132a166403c875f09ee09ca025cab7000a340c2fb804a81f3063c07c4185830a092a07cc0f907e613f40bc42cb95522b5442042c781ce0c1411f40e18b3e0382161c5bd0b7e0562009c429086e004a160c2d117150afe30e88248577214c42885f70c1e215c00288428133017c02e82cd01310ad641c82ff1b150ac62b782ad8aea05a2154cc0102e10a764f88981118d0a3e11d891881ff132c2ec409792761b7435b895d0eda1da407f836b06da09f404b828e82030a741998100853b309c43a42318b76171c118423f80a6122c097423190762284676861d1111012e025892282a300bc2b7893304ba25b416d853918d205da089c4c301aa2a942d68a63155903ae0f785f4813b35fc007407b8462215a023c601124100d615680470ffa054404e82b111f222dc3eb8921060e03ac48280fb0326222c18a8c35103e215c11f806f173e0dcc149829d123a098c121855d0472132c01a87830e7e1764279807a806b19b43638113022e032c01a8c2b05f108fe02387fd056223e4075890501f60c1c6498151013a1b6c36e896d0cda044c05e89e70466132c31a4193859a2b220a8c2b111f2011c3fe8193103e03a40a888a3034208fc49082330895064e02387fd03260654154409d924602741838920813b011c3fe82b111f20ad44518d39013a0d4c445881f059a2a2436c895d153224140758920856b0bfc1a48d388563011c3fe8045055b228c67489208553228c051892082a30d1c17f8d38808f24841828d0f02a2215c48e8a590aba011c2dc41519446031a091c4cb0d7503be09a80bf02a1031e465891d047218041548923111615dc520881f0246132c47c85d9091a031c3c180ef10790aae11f844a8553180449185770b82174c3c18a0b024623e44e6855d165a20f2091c91d047218040918922854b0e5437381588453039c52f4177845205da0b4c22902d102661148098853f08a45b240138452004a03dc22900f50a56114893c851f08a449841d184520742146c2291a490a2e1148d1e851308a4675428784522cc2141c22917a50a061148b8c84ff08a45e8427b8452277a13cc229079909de114862a84e708a433f427184521c12131c2290ca9090e114864c80ef08a403b4161845218f20acc2290dfd02ae114862c80cf08a455540319b1e23d2010c10301c6090c02280050ffa00843fd85ef0ff1008601080e3008a1cac01887e3069e019c3ee85c10ada02ac66686c481570b3453381cc80cf011405587f88043038c022802100ce0acc3fb406780ce011407187f880cf038c022872b03fa00143fe834f00ce17bc3fd4067808a00143fe81d504ea058401887e30b820b343ee815900ce073429780d907b61094258850d0fe1008607180450e5607f41a7802084871f7c0228842831b090c0c6846284c3039c12fc48d13cd08a611488e082b706540ad412b8b8204aa085c5c7021504a62e38128841f157c107404f8616013a016c60900590966289861684ab144c30a42538a26108a125c5130a1d063623d818c8487142c0c6423f89ca063211dc613031908e6306818c846b17cc0c64233890a0632016c5f10c0e00b2114c8dd0bee23a4002860f1121083e15e822882a7043404d402d82060014490891d0c02248c016856f0aea040c002818d02a61ff41078056805b040c0028921123a18040168922841f24cc4b6820e845f235c42b402d831a040c0a980050ffa248408e822f01f600b4482422f820600140a9818d02771ff40d0813a811b068426580cd0119083e0a98103000a1ff408688b70fae23a40c6809b02ed07ee20b84c70a45073e1078362831b073c485403f858e1704500818d0d761df44ae86ad137e00fa0edc55f19bd072e0fd81db039608d2116c2cd1b9d013e0dc804e84530c2c56b422187121daa10dc309151d073e6738b75039d081e0028ce6839f00144874187843a009a0aec1cf18e1026601e8098824b0b144ae8b0480fb11cc07981e7024a01f4079c21d061a0c4444e87f7000a009c48e407d88e601f443680f313ce02f43b94125831630ec2398469030e13c41838207113a001448e8d0316ea03ac0ae80e7110a059c34285c1096604940c489c8840f0bfc61d861100fa17ec0c38511040e12ac0738166820b0c34079807d11fe0d9c55b8cfd19ce041410d881880fb11cc03e8c9e8437086c07d87f68437123466142199a12187210bc837130a1adc41b895d15f9084e1288031028901ce27c807284232464038c0710fed007e00f8768801b003447141e5801a0792104c00d188902060068080840f003463a4203801a0d5a0e9c00d03a5) (ReplayFast.packedGroup 6 0x1411c86b51882357466081a4813f17dc11c860f0c02000400288cb107a248c04f8115016a0b440638018816b248c0a7898512761b745dc822e813f17dc00288b70fae0b342e0828111f2123405a8183139a0b440f6809e816b17041ba8c2100320b42059c16d0b71027e16d893b0f06175425984c30e9223e203ec62702ed01ee265811080d702cc2174021809e20da00cc0190326006403d8309060601ac010820080f701ec41280b1028901ee076807d016a01ec2f78019013d01f6076806b017a006403e80750bf618140ec8d4d03921c9c38185c70e6e1bd43838a0515721df438889bf09022c4c25e41c980ea2faa0dbc0b105d103b6084806b003203b403f814480d701ac1818212832717dc2f7801280d701ac04e807b00320bc404fc5f7002501ee002801900fa0474184807b01620bc403f88251246066440f406b803201f405a88951c4a0bc403f806b114100661048019000201d415340198032001401a883d00fa027c491800f036e064c40f41bd833220920c9c179039905160ec800e813f00641b38601055502760e4800e812b066c265831b177100660f2807d013a06f4073800f012a11cc3d5818b013e006204ac1e500fa17bc04e81bd001e075405380e701d217dc10b82e5032602540a2820307b2015405080f2842f01f40ec80b1032720940c987f6837b112c22784890b6e0bb469581bc80fb2dd403e421380ea0baa03ec23900f9008601080ec8413029c0074201823a22520ffc283057507f626a82ba83f308a415d41e7992a0aea0efc213057507665a782ba8393297c15d412182420aea004c009057506d60da82ba8377080415d41b985720aea0dbcd7f0575004600882ba835f1dd415d41ad864e0aea0c3cadf057505d656282ba80cb019415d413f84ce0aea094c2690575041e13582ba820b094415d40f7855e0aea079c2750575035613782ba8193161c15d40b186720aea056c1f90575029e0fe82ba812f0acc15d408586960aea041c33f057501fe1a782ba80eb0d1415d4013923223cc48d808100fe24741558919060616ec261804f106e0214412808300261fdc03a81110575004e261804f106e22c43e5804111fe16e423e88c505aa004c02486c50cd61bc420d86d50e022f842a240838606020c15d834505d6020c15d80750fee010447f84c3017a07fc2d98819032a182c5664085860618740d780838b76130c041407f923217ec03f4083809e044441b407f9236227448c88f3008a1fdc1848081009e01fc0ec80830576206404280918aee092a03fc04f11e6020404888190336066441283390576021403f4091809e246447980450fee0c240a38d5717ae209404280a68107013c48c830903b20aec0428d57014e2092040c91916ea246403ec0a3055501d61a2830103b1015620882ba809f2464014c055009e227415581870fee03cc10e87cb12d200a4479807d11fe09844368075017a0b140a7809705b901d6027889d01e60aac0c387f712d200a412f88f2805303cc02782ab113a061c3fb8969118a2dd401481e7090223fc2128055098622c43e5838908761c7401b89ab0f06024c040886d128a172c2ec807505590206261843b006e1e0c2ec82a90aee209409f82ba8053013c1558b7501e622740c387f712d2231402a84c311621f2c0c5802909020e24038886d19962bac2bb873d07922c4c4e040718712130c1f38ccb0b960ac44a440299162015402782ab16ea23fc462839f084a130c1c4843b0e261c6401b865b0ea61a1c4a5878301221e941db8aa701260f8c0144055809e22740028d02809f0d9c02a8071009e2064104886d0106020448d408380aa01c43fb8367009e2064104886d1446173402a807106ce013c40c820910da03cc10e8ce9046223141c484d106ce08244368083088602f46af80ac81071c6401b894b0f062d1450281d7057d01c6038886d00aa042405880f7103101c6051805501aa0d9c55b84c302e901561b380f319ca01f447f8071104a086443682c5156e33a4051808300e6206402a800c810733a4672807d11fe028c27c80f306ce04143fb804f03be20640dd81ad020e1df457d88c480e30d9c67e80711032339403e88ff042233fc03980a2810306dc51e407199ca01f40828367016221b467485a10d8a1b1c4998791156e25e405e807080fb03cc16c807c80e323fc4f181b8809f08440278337104a0d3448d80b110da051c1b38ce90192028a027c36701462adc2fd891d0b7602c443680710fee0b140d9814706ce03cc26180c9104a2dec53c85d511fe1e2424089ab16fe02f4041804f0102074c1bd40c9898616ec16287f711621f2c0b88a790efa1e243c1895d0d5a26fc4d58037064201b40948039166a265c0e480c906b20b845408a2d03ae338446240c981921892058c0f3068e02c207bc9190fee011455b889d014633a407b80370ae103de3fb80cf01e6011444e80a3156e03dc47f82d915062312104c89d12322adc6cf8ce8838f085c0e341ad956e2b2c67440838616020c0d68208849f093c15d400b83c607dc005418584da0aea03bc07705450256196832b012a12bc0c285ec85e30d4415d405180a20aea142ca4b057505e6265828482df26fc4ae84fd17f20fcc0b7817882bb11c40ae410182020baa177c12304a5003600682ba8557247400280008507))) (q (q (ReplayFast.packedGroup 6 0x157c041856f0aea016c3be878912ba26ac4a281d7160a08da02dc2c502aa051402d8cc10d6e24ec139895d0dba031e1b580ed06d902461d081e50a8621f42cc4083898600bc2ec81d70efa049411b407f8106027c03f4011802a0042034c06903090056063801480ff05040bb40118022039201ac00d10e2006448f401181660044093810300fe00d414c8090806b003409382e7021200d40de407f8022040c0938119008a030c00682e701d201fc04e401181ca0044059413389960a8431a40118266004408141338206049c173814502aa04ca008c011013504ce4c2893b0dba1e0c633813282f3033c2688389181d036603a82b48137006400487f880a301fc074805080b7251420686b500b605a2044c083011100d605880348113036404d808882ef056c06c809b030505060bb81790112020c06c4077849a01da04dc09b01060504196418380ca02220c0c31902b505f607482ea82cf00040a98045113d058e04f8166828f06046174069828e01a202bc16300ad05960b2805680ff01fc02b41798352015a032c06500ad057e0af805682ef06c402b41738366015a0b8c4eb00ad05b61a3805681c7038c02b416b89d2015a0a1c14300ad05060a08056822b177c12a409b86be026a087c59b013503ee2ff809a81a317c404d4035803200d2060c01903cd014600c8050801707cc00540a5898a043a046c37d054901f6000857e8013006400440618bf60292014c00100510036030800c804f05c4463400d816605ac013800d0119009e0b581a10166001404d802705322fbc52a80fb022a1b6c06880c1059215ec2b9896d028a055403e400d82da00320b8c001118905b60b581a1000a026c132802682d70014093c09b16ea049a0aac7cf00021f2a099c6b5188204ca046c08d00ad02ce059891e80c300b400280610135054e3fc80010fed05164598001116104ce6ae8cc102a5031606b80c5052900764df86ad0039043e067819502ad036606c809a81db294417a827d031d020e041805681bb0cec02b40d9849e0852061c8f5000223ca05bc173166902860eb822307fd004614c877f01b90026004830101da227c008816d1ae9004600888f503f228e2008c01100120c040768015816e026a008c009060203b46ba8011002a209448f80090602227c4f9817918b90046004830101da00446ba404b83be28e2008c0090602005441280b10022227c48f80a10ada03b404d85d90f121e0c3718a0b1232030c0e2857f095e080c5dc81b900ad005648f8009060203b404d89f300960792008c0090602227c008816d024d004600a8010814f0a1c113401180120c04076809b014e004451c40a189a23172008c1050022015407980a10405029e004830101da026c44f89f3104a34d45f0895d0db2012c48f823517720e6c02b404b97c21b144b682cd0b8205c406c4009923228e40048145113d002651c8285123e029c0dd805702fa039c47a84d1017a1f3c45980050136012c41c8009012e0734463818b021e209416685c1026608840b5410f8162041402a8187065e15b402c8131154e05540038750809728e405381bb00ae0a140be80e711ea06dc002809b123e209416685c10096073406cc0d902ee043a0beca39014e0bb20bbc425073a05aa0b6c07f01620bc402b804b104904ce2e0838909a2066c0b88ccb0b9600ec3be87870ade15d435687530e8209c431d887d1a5204cc131416b831a24020adc16b00ad046e41285c1141e109408d415386d60a5c13d414580ea0762078c2e701e205120a4c057001b003441241458246015c3e788b304a6154209dc4dd00ad049e48c811d800208ec0768d74822b03ec1b985ad187903ee0a4899081db001444f40e981d2015a072c839019b000401040c78bde026a052c09b014a031c168800519ce000444e8605123616ec3e5804f1162008407280cd0502071c46240e58136001467380a50002227406382d10c0a008424a8481118a23fc5a3878f1b09033604d8005000227fc44e40c781360014000889d014a10c430280128167000448d40a5814a026c0028ab6814b026c10385cd000209640848210813f039402b4085810a015a04dc92100022472043c12d0169015e40d80011031012e0cc891e808f08343274035862e0512000c5f70c1e00040028047103e00d404f87fd009620f418382d1033a1afc3a08a71019a08e40d0811d010e2414239860102b6248a025c09f0c1e087401a83130bee183c0008005008e207c11c809f0ffa049c00c84cb17de1b6c4b68634808f08e430780010bee00140238923013e1ff445b87d7006a026c052883d060e0b4402b8933021a012a052c11d000a241423989230ffa031c05982d1003203a44ec80a48167248c45b87d70165031e00280570ff902ce4998c610095026e00080050ffa248c0d080fb02760b4400c857702f9012e499896d013602d201ac0b3006a08e42fb8005013e1ff445b804b12fe1b6c4b680b5851a35741614035806a17dc002809f0ffa25fc11c40358bee001404f811d1aaa232c3fe88b70fae1b6c36e89330d3600d441e8049087a00640cb82d0806b17dc002809f0ffa22dc3eb803502a60b4204fc09f000a02ce3078000813f33f42fb809f062215741b380b2813f17dc04f860f0ab60004002883d18f60b440168923130a24ec36e87830bee) (ReplayFast.packedGroup 6 0x2aa015c00d098616ec08980db0ade1b143c7801f00650096006800502060004012802b11ea0e2400680130986008c3e788b30b760b5c01882c515023044389871d0ade15d4160899d1356109c0b4801a804b0034002810300020094015c1fd05cd009647a80230ff200343e788b3002616ec01882c5004a16542c880331822359c2ba871300562674160842702d100ce26182c5087e00342dd838f0056078c29982e30efa267416080788057130c2dd83e101b61cf43c78b8f0719009600685bb058a01040158c111ace15bc2ba8713004a26fc160824302d100ae00685bb058a130c020838f004a14cc6448d86804b130c21f82df02262d9c35f856f02b225ec5bb402381ca03340068013000a23d4000800905ce0b1426187cf116600342dd80230712332c58389a50b9615bc2ba87830852282c0b48b448047231c000810301ee008c010820f004a076a009c00d000a040c0228020802320e401387f902e60042000c0130002020200ac4d3070e0892009c0010239001e13b82950cf204f405d4001801a00040108007002616ec03d4013800200340028034800f00cc0008919001a0014081830302da00d42e6817d00250006027803b002a0034027803b144e1e24003877d137e1ab4015815300e6132c0ca800102aa051400281030066011c15a8333104a03bc01c8099007a055c065862900d608b2023c00d009e00ec51387870e821e0c01b8789000e1df44df8785099600ac0a981950b7615dc0aa8145019e05e40528137176635b40f881eb0152017c02e841d053e1c34384862702c2078412380468077003402785bb0aee0004015815302aa05140028103006601440f4803b11ea03a402d80f51272174408084b300c61d1c0a54063801a16ec4df814d000223d4074816d1202057422783fb06f2056a02dc1e9001a16ec2bb8b2d12ce2b0c3a38751141616542c8829b01f21e0c13185d1199e131c138403b80a2003401d804e80a300cc006800500a2040a02cc1cb14710146000816d0569013e00680050206011630480b28057003400281030056018448c402b808a02cc0158033001a001408180e5008a02cc15e857700020c0402788f501ce06aa027c0011996231c03181da808b00340028609020500ce173814f006500ae015800c807716ec2618110806b2adc48c4033801a0014595402f801a00144f6402d83ae0302014c07500320ad2013c0230fba0c343fc402386160c3c41c401b85ce00c44a9401780c2247a00ac5770265003600680fb19d22462008c09f047d0036081801b002e00340938011002a00b40cd8029028a009c48f857701fe132c3c487830f0e1b8c31f8a0b0e8200bc0a987251a5201bc29b8535004607841da8067022d00be014891f0aee03fc3c18a0b004e0c1401780c301ce1632017c577191603fa016c015002e049c0068011005a00a40a9891f0aee03fc0198788805b049c0068015002200a448f8577002e03fc3c486e3009e157c029801b060a066c51c8a7705260dba00dc00d0022049c00d8029028a0554017891e80370b9c016804e802f005c068804f0021005e0068011024e040c0278029028a055448f8577005e005c0b3815301860684074801b104a037420a401b8b82037a00bc127001a040c0088029028a055448f802f01c6005c00d8035058e122c0af844a806b00340818011024e05140aa802f0036037441282cd0b8215dc49c877d0d5a0c7c3c18a0b004e0d6c017801b01ba209416685c10aee24e43be86ad063e091412482410f06282c3c486e302561e1c1b781a3032202ac29b81f504b6189c09c827b098e105c1c383ee802f040c014814502aa247c10e802f01c627cc02780c3098618d43c1803501ba2094022802700a6157c00b803b0526306c11e401793e6062400b4045898618d43be86ad059a170418f82450aee04ac3c1803707122a0408f85cb015e07d412b8363032200ea01ac029123e05140aa817b005f0b9c57682c51276070436e8783098e12dc35a81d08037086c0bd4017825e046c14e400d80220034068804e801b006c08180350206006c0938011009e025c02280c3001a0424173801700a2066441280b102ea003c05e818700b2025200dc01b002200a448f401b82060044093805b0186026c17382c502aa05140a9802f0ade15d400d84b3099612dc2e7807f04e6209406389330d6225144a1863b015e05a200dc05b010600bc04d82e702a601c402780270abe014c2ba856f0ada030c01482c502aa051404b8a011982175405a882504f21b943b280890336006c0eb81e302d208dc06282051ae21b6c362875506d62b0407e809080370b6c0df86bf011a18dc06b801b1485022603f816b0276352c08785a908420222041c02f0aea15bc04d82e7058a05540a28083096e173c07085750ade0b1449981511286069c0b440e184e6031e36d86c5018d020e017809b05ce00a404180718efa1e244ae86e3135625144a181f703c601c2041c5750ade05540a28cc1010603846b8815103c60312070c6db1771020e5008cf2805f026c173802f03ee078c04185d90efa1e244ae86e31356250c038cbb900e1020e04d82e703c607dc01484cb01061df43c4895d135601c44a14083899624e4679407181360b9c0aa814501c1016e04d82e7058a05540a28153009e025c038802700a6)) (q (ReplayFast.packedGroup 5 0x3400980d90012007c00283cf104900160008019001a004c06c820b0136007c004819500ea003c46380050cd21a5c0bf80a1043d00160008019001e231c00680130012007c06c820b12320adc2dd809b0f9e01d44ae8753137e0a444928595000a075c0f781dd0c4228e41448055020a022c0648068800b0124002869f0455003e006801300020064004801f0996246415b85bb001e1df42e8856d03fd003e1d7800d0026000400c801f01b2082c48c82b701361f3c020895d0ea60a4453983a10dd2003c0e180550c4215b40f7898301d500164df8049003e0024265800d0b760654002800714e21d0453f8c2d0e0207ec25c8c91017e008c12e896d0a72024c14582cf0ee1004608280ad01a900260048013001900260a280090c0a2c9a004c0b3003e00340008011001200a417380cd02aa317441282ef007e12dc119801d021a1df40434009816600b4000808500120b9c00080e90139002600f800d000207b40aa8008802300bc0a981e5005a027c030817300020214003801f001a026c00b802b05ce16ec1628025002220e446381af022a00844128031096605940c0813108ea37841908b1916b100c6162801f001a16ec50089a50efa1e0c4ae86ad137e282c1908b9116b200e45c080b70172073c17e4021813e01840b980850042074c09d806500fa06b402b4025803e00340008024805f1f0c01681710002026c1738085003e00340b9809f00c2056c0108163104a24042ee8b590ada048409f810702521e5c3c78a33036a26ac12e82cb002100b600380c280571f3c030879880130bbc004402580c203c200bc0170ff500260008148800f001c0068005156e001c017891e800f003400480070002006416881ed003e130c047400980121fe43e788b3003e130c00685bb0baa1e243be80070f0600dc31f895d004a2a7c3dd84430b5e0e4c13f4025803e130c00685bb0baa1e244d583c105ce1df43c38741000e05bc3c180371ada26fc4b6821d000a000405e80d3005a008e34c86c5001a007c000804300ee029a004c009000f10c4003801e8013000400482e7003e130c00685bb0baa100c3c4402182ca050c025401f801a007c00940158aea005200fc0a3051d006e0008447028e0fec0794013800a040a003c0e5019a0034002810300420094003805905cd001e01187f911ea1f3c45980130062001c1c4801e800f004c47a84c300461fe4162843f001a00043e788b3007e16ec572803105ae30446b3856f0aea1c4c38e89ab01f2006c0f18b15000d007e26182c5087e00342dd802b0a660b8c644877d0f121e0c362866b0e7a1e3c16080f9006e0134096819f003e) (ReplayFast.packedGroup 3 0x28a001c061800505ce00340098001019a1814004800d003e07b409180b280030014173800d0026002400f800103da048c5944001801a004c59388390f9e001417382c503ca00340048007003e247c2dd8acb0efa1e2435689bf135606743fc8017118e0004412810b00da000c25e83210b2204d400580150ee1000600f891f001a16ec08a800f08ea0034009800105a603dc51c80ad020a004400d876f00f9005e00282e70012247c00f800d15961e244d5819d0ff2004c013883900a60034009800101ee007c08a855f1a29003e0a68900800b003400980010032079459480010032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296210 : (runProg 6 (evenMask 217) (s2296210,get4 s2296210 0) p2296210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h30 h31 h44 h50 h52 h56 h58 h59 h60 h64 h66 h73 h113 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3961,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z913 u66 66) u114 114),(R u101 Z1941 101),(R u128 Z3301 128)⟩,⟨⟨(R u71 Z327 71),Z4058,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1141 7),Z2259,Z3455⟩,⟨⟨Z515,(R Z4144 u60 60),Z515,Z515⟩,Z1432,Z2395,Z3666⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1677 1) 37),Z2788,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3980,(R u1 Z45 1),(R u1 Z45 1)⟩,Z976,Z2056,Z3319⟩,⟨⟨(R u71 Z363 71),Z4077,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1205 u56 56),(R u37 Z2287 37),Z3515⟩,⟨⟨Z588,(R Z4166 u60 60),Z588,Z588⟩,(R (R Z1470 u30 30) u31 31),(R (R Z2460 u44 44) u64 64),Z3718⟩,⟨Z777,Z1787,Z2855,Z3899⟩⟩,⟨⟨⟨Z157,Z4001,Z157,Z157⟩,Z1025,(R Z2142 u58 58),Z3341⟩,⟨⟨Z443,Z4107,Z443,Z443⟩,Z1232,Z2340,Z3570⟩,⟨Z628,Z1535,Z2613,Z3762⟩,⟨Z809,Z1865,(R u57 Z3112 57),Z3923⟩⟩,⟨⟨⟨Z267,Z4023,Z267,Z267⟩,(R Z1102 u30 30),(R Z2196 u59 59),Z3424⟩,⟨⟨Z462,(R Z4126 u60 60),Z462,Z462⟩,(R (R Z1313 u30 30) u58 58),Z2366,Z3618⟩,⟨Z696,(R Z1601 u91 91),Z2693,Z3822⟩,⟨(R u50 Z871 50),(R u37 Z1907 37),Z3225,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3966,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z922 27),(R u37 (R u7 Z1973 7) 37),(R u128 Z3305 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4063,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),Z2263,Z3469⟩,⟨⟨Z546,(R Z4149 u56 56),Z546,Z546⟩,Z1436,Z2409,Z3689⟩,⟨Z758,(R u50 Z1726 50),Z2799,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3985,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z993 u52 52),(R u57 Z2074 57),Z3323⟩,⟨⟨(R u71 Z370 71),Z4085,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1212,Z2299,Z3524⟩,⟨Z595,(R Z1494 u89 89),Z2483,Z3724⟩,⟨Z785,(R Z1813 u97 97),Z2908,Z3904⟩⟩,⟨⟨⟨Z161,Z4008,Z161,Z161⟩,Z1032,(R Z2165 u105 105),Z3372⟩,⟨⟨Z450,Z4112,Z450,Z450⟩,(R u57 Z1244 57),Z2344,Z3577⟩,⟨Z656,Z1539,(R (R Z2620 u49 49) u59 59),Z3776⟩,⟨(R u1 Z823 1),(R u37 Z1883 37),(R u57 Z3123 57),Z3929⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4027,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1118,(R (R Z2220 u105 105) u123 123),Z3432⟩,⟨⟨Z485,Z4130,Z485,Z485⟩,(R (R Z1336 u89 89) u122 122),Z2373,Z3644⟩,⟨Z703,(R (R (R Z1627 u28 28) u30 30) u31 31),(R u37 Z2716 37),Z3830⟩,⟨(R u50 Z877 50),(R u37 Z1911 37),(R (R (R Z3236 u31 31) u59 59) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3971,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z935 27),(R u101 (R u71 Z1999 71) 101),(R u128 Z3309 128)⟩,⟨⟨(R u7 Z339 7),Z4068,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1177,Z2267,Z3500⟩,⟨⟨(R Z568 u44 44),(R Z4158 u56 56),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1440,Z2432,Z3703⟩,⟨Z768,Z1730,Z2817,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3990,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1006,Z2117,Z3327⟩,⟨⟨(R u1 Z395 1),(R Z4095 u56 56),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3536⟩,⟨Z599,(R (R Z1499 u89 89) u125 125),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3752⟩,⟨Z795,Z1819,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3910⟩⟩,⟨⟨⟨Z185,(R Z4013 u56 56),Z185,Z185⟩,Z1054,(R Z2169 u122 122),Z3386⟩,⟨⟨Z454,Z4116,Z454,Z454⟩,(R u57 (R u27 Z1251 27) 57),Z2348,Z3591⟩,⟨(R Z675 u30 30),Z1544,Z2679,Z3783⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4032,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1125,Z2251,Z3437⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4135,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R u27 Z1355 27),Z2382,Z3653⟩,⟨(R u7 Z714 7),(R (R (R Z1631 u28 28) u31 31) u64 64),(R u50 Z2760 50),Z3840⟩,⟨Z881,(R u101 Z1932 101),(R u128 Z3292 128),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3976 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z964 u91 91),Z2026,(R u128 Z3315 128)⟩,⟨⟨(R u7 Z343 7),Z4072,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1193,Z2275,Z3509⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4162 u56 56) u60 60),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1447,Z2444,Z3712⟩,⟨Z773,(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2830 u56 56),Z3895⟩⟩,⟨⟨⟨Z153,(R Z3996 u60 60),Z153,Z153⟩,Z1020,Z2135,Z3335⟩,⟨⟨(R u1 Z405 1),Z4103,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1224,Z2333,Z3564⟩,⟨Z618,Z1531,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3757⟩,⟨Z801,(R (R Z1842 u44 44) u52 52),(R (R Z3102 u122 122) u123 123),Z3918⟩⟩,⟨⟨⟨Z247,Z4018,Z247,Z247⟩,Z1080,(R (R Z2191 u44 44) u59 59),Z3401⟩,⟨⟨Z458,Z4122,Z458,Z458⟩,(R (R Z1309 u28 28) u30 30),Z2356,Z3614⟩,⟨Z683,Z1582,Z2683,Z3789⟩,⟨Z865,(R u101 Z1901 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3938⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4053,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1129,Z2255,Z3446⟩,⟨⟨(R u27 Z499 27),Z4139,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2388,Z3660⟩,⟨(R Z728 u31 31),(R u128 Z1651 128),(R u50 Z2772 50),Z3866⟩,⟨Z891,(R u101 Z1937 101),(R u128 Z3296 128),(R Z3957 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3962,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z915 u66 66) u114 114),Z1958,(R u128 Z3302 128)⟩,⟨⟨(R u71 Z330 71),Z4060,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1145 7),Z2260,Z3456⟩,⟨⟨Z526,Z4145,Z526,Z526⟩,Z1433,Z2401,Z3668⟩,⟨(R u71 Z745 71),Z1712,Z2793,Z3876⟩⟩,⟨⟨⟨Z61,Z3981,Z61,Z61⟩,Z982,Z2061,Z3320⟩,⟨⟨(R u71 Z367 71),Z4078,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1206 u56 56),(R u37 Z2291 37),Z3519⟩,⟨⟨Z591,Z4167,Z591,Z591⟩,(R (R Z1471 u30 30) u31 31),(R (R Z2461 u44 44) u64 64),Z3719⟩,⟨Z778,Z1788,(R u128 Z2896 128),Z3900⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,Z1027,(R (R Z2143 u44 44) u58 58),Z3351⟩,⟨⟨Z444,Z4109,Z444,Z444⟩,Z1233,Z2341,Z3572⟩,⟨Z635,Z1536,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3763⟩,⟨Z811,Z1868,(R u57 Z3116 57),Z3924⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4024,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1108,(R (R Z2217 u105 105) u123 123),Z3425⟩,⟨⟨Z478,(R Z4127 u60 60),Z478,Z478⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2367,Z3619⟩,⟨Z699,(R Z1602 u91 91),Z2700,Z3823⟩,⟨(R u50 Z873 50),(R u37 Z1908 37),(R (R Z3232 u59 59) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z926 27),(R u37 (R u7 Z1974 7) 37),(R u128 Z3306 128)⟩,⟨⟨Z334,Z4064,Z334,Z334⟩,(R u71 Z1163 71),Z2264,Z3479⟩,⟨⟨Z547,(R Z4150 u60 60),Z547,Z547⟩,Z1437,Z2414,Z3690⟩,⟨Z761,Z1727,(R Z2800 u114 114),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3987,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z994 u28 28) u52 52),(R u57 Z2076 57),Z3324⟩,⟨⟨Z386,Z4087,Z386,Z386⟩,Z1213,(R u101 Z2304 101),Z3528⟩,⟨Z596,(R (R Z1495 u89 89) u125 125),(R u121 (R u113 Z2525 113) 121),Z3733⟩,⟨Z787,(R Z1814 u97 97),(R u57 Z2924 57),Z3907⟩⟩,⟨⟨⟨Z163,Z4009,Z163,Z163⟩,(R Z1046 u5 5),(R (R Z2166 u105 105) u122 122),Z3382⟩,⟨⟨Z451,Z4113,Z451,Z451⟩,(R u57 Z1245 57),Z2345,Z3578⟩,⟨Z665,Z1540,(R u113 Z2632 113),Z3778⟩,⟨(R Z833 u49 49),(R u37 Z1885 37),(R u57 Z3124 57),(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4029,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1121,(R Z2221 u123 123),Z3433⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4131,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1337 u89 89) u122 122),Z2374,Z3645⟩,⟨Z704,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u101 Z2742 101),Z3833⟩,⟨Z878,(R u37 Z1913 37),(R u128 Z3247 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3972,(R u1 Z37 1),(R u1 Z37 1)⟩,Z940,(R u101 (R u71 Z2000 71) 101),(R u128 Z3310 128)⟩,⟨⟨(R u7 Z340 7),Z4069,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,Z2268,Z3501⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4159 u60 60),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1441 u91 91),Z2435,Z3707⟩,⟨Z770,(R u50 Z1732 50),Z2821,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3991,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1017,Z2122,Z3328⟩,⟨⟨(R u1 Z396 1),(R Z4097 u60 60),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1221,Z2329,Z3545⟩,⟨Z602,Z1527,(R u50 Z2560 50),Z3753⟩,⟨Z796,Z1825,(R u128 Z3095 128),Z3913⟩⟩,⟨⟨⟨Z187,(R Z4014 u60 60),Z187,Z187⟩,Z1058,Z2170,Z3388⟩,⟨⟨Z455,Z4117,Z455,Z455⟩,(R u57 Z1253 57),Z2349,Z3593⟩,⟨(R Z676 u30 30),Z1545,Z2680,Z3784⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3935⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4033,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1126,Z2252,Z3439⟩,⟨⟨Z493,(R Z4136 u56 56),Z493,Z493⟩,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2383,Z3654⟩,⟨(R u7 Z716 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2762,Z3841⟩,⟨(R u50 Z882 50),(R u101 Z1933 101),(R u128 Z3293 128),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3977 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z969 u91 91),Z2029,(R u128 Z3316 128)⟩,⟨⟨(R u7 Z344 7),Z4074,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1194,(R u37 Z2278 37),Z3510⟩,⟨⟨Z580,(R Z4163 u56 56),Z580,Z580⟩,Z1467,(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨Z774,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2834,Z3896⟩⟩,⟨⟨⟨Z154,Z3997,Z154,Z154⟩,Z1021,(R (R Z2138 u44 44) u58 58),Z3337⟩,⟨⟨Z410,Z4104,Z410,Z410⟩,Z1225,Z2335,Z3566⟩,⟨(R Z621 u5 5),Z1532,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3758⟩,⟨Z802,(R (R Z1843 u44 44) u52 52),(R u57 Z3106 57),Z3920⟩⟩,⟨⟨⟨Z259,Z4019,Z259,Z259⟩,Z1082,(R (R Z2193 u44 44) u59 59),Z3412⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2361,Z3615⟩,⟨Z685,Z1583,Z2690,Z3791⟩,⟨Z866,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 Z3200 128),Z3939⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4054,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),Z2256,Z3449⟩,⟨⟨(R u27 Z503 27),Z4140,(R u27 Z503 27),(R u27 Z503 27)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2389,Z3661⟩,⟨(R u71 Z736 71),Z1653,Z2773,Z3868⟩,⟨Z892,(R u101 Z1938 101),(R u128 Z3297 128),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3964,(R u1 Z6 1),(R u1 Z6 1)⟩,Z917,(R u37 (R u7 Z1962 7) 37),(R u128 Z3303 128)⟩,⟨⟨(R u71 Z331 71),(R Z4061 u56 56),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),Z2261,Z3458⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4146,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,Z1434,Z2404,Z3670⟩,⟨(R u71 Z746 71),Z1723,Z2794,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z991 u28 28),(R u57 Z2067 57),Z3321⟩,⟨⟨(R u71 Z368 71),Z4079,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,(R u37 Z2294 37),Z3521⟩,⟨Z593,(R Z1473 u31 31),(R u128 Z2477 128),Z3721⟩,⟨Z779,Z1791,(R u128 Z2900 128),Z3902⟩⟩,⟨⟨⟨Z159,Z4005,Z159,Z159⟩,Z1028,Z2156,Z3353⟩,⟨⟨Z446,(R Z4110 u56 56),Z446,Z446⟩,(R u57 (R u27 Z1239 27) 57),Z2342,Z3574⟩,⟨(R (R Z647 u69 69) u73 73),Z1537,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3764⟩,⟨(R u1 Z814 1),Z1869,(R u57 Z3117 57),Z3925⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,Z1109,(R Z2218 u105 105),Z3427⟩,⟨⟨Z479,Z4128,Z479,Z479⟩,Z1326,Z2368,Z3620⟩,⟨Z701,(R Z1604 u91 91),(R u37 Z2703 37),Z3824⟩,⟨Z875,(R u37 Z1909 37),(R (R (R Z3233 u31 31) u59 59) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z928 27),(R u101 (R u71 Z1988 71) 101),(R u128 Z3307 128)⟩,⟨⟨(R u7 Z335 7),Z4065,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1169 71),Z2265,Z3481⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,Z1438,Z2420,Z3691⟩,⟨Z764,(R u50 Z1728 50),(R Z2804 u114 114),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z995 u28 28) u52 52),(R u57 Z2080 57),Z3325⟩,⟨⟨(R u1 Z389 1),Z4089,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1215,(R u101 Z2311 101),Z3530⟩,⟨Z597,(R (R Z1496 u89 89) u125 125),(R u121 (R u113 Z2529 113) 121),Z3742⟩,⟨Z790,(R Z1817 u97 97),(R u57 Z2925 57),Z3908⟩⟩,⟨⟨⟨Z164,Z4010,Z164,Z164⟩,(R Z1049 u5 5),(R (R Z2167 u105 105) u122 122),Z3384⟩,⟨⟨Z452,Z4114,Z452,Z452⟩,(R u57 (R u27 Z1248 27) 57),Z2346,Z3579⟩,⟨(R Z673 u30 30),Z1542,(R Z2645 u123 123),Z3780⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),Z3158,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4030 u56 56),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1123,(R (R Z2222 u105 105) u123 123),Z3434⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4132,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R Z1338 u89 89) u122 122),Z2375,Z3651⟩,⟨(R u7 Z707 7),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2753,Z3835⟩,⟨(R u50 Z879 50),(R u37 Z1915 37),(R (R Z3263 u123 123) u125 125),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3973,(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,Z2011,(R u128 Z3311 128)⟩,⟨⟨(R u7 Z341 7),Z4070,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1184,Z2269,Z3506⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4160,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R Z1442 u91 91),Z2437,Z3708⟩,⟨Z771,Z1734,Z2824,Z3885⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,Z1018,Z2124,Z3331⟩,⟨⟨(R u1 Z398 1),Z4099,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1222,Z2330,Z3550⟩,⟨Z605,Z1528,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3754⟩,⟨Z797,Z1831,(R u128 Z3096 128),Z3915⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4015,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1076,Z2183,Z3390⟩,⟨⟨Z456,Z4118,Z456,Z456⟩,(R u57 Z1254 57),Z2350,Z3596⟩,⟨(R Z677 u30 30),Z1546,Z2681,Z3786⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1895 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3936⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4050,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1127,Z2253,Z3443⟩,⟨⟨(R u27 Z496 27),(R Z4137 u60 60),(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2385,Z3656⟩,⟨(R u7 Z720 7),(R u128 Z1641 128),(R u50 Z2770 50),Z3854⟩,⟨(R u50 Z883 50),(R u101 Z1934 101),(R u128 Z3294 128),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3978,(R u1 Z43 1),(R u1 Z43 1)⟩,Z970,(R Z2034 u56 56),Z3317⟩,⟨⟨Z360,(R Z4075 u56 56),Z360,Z360⟩,Z1196,(R u37 Z2281 37),Z3512⟩,⟨⟨Z586,(R Z4164 u56 56),Z586,Z586⟩,(R (R Z1468 u30 30) u31 31),(R (R Z2458 u44 44) u64 64),Z3715⟩,⟨Z775,Z1765,Z2837,Z3897⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,Z1022,(R (R Z2140 u44 44) u58 58),Z3338⟩,⟨⟨Z440,Z4105,Z440,Z440⟩,Z1226,Z2336,Z3568⟩,⟨(R Z623 u5 5),Z1533,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3759⟩,⟨Z803,(R (R Z1844 u44 44) u52 52),(R u57 Z3110 57),Z3921⟩⟩,⟨⟨⟨Z261,Z4020,Z261,Z261⟩,(R Z1097 u30 30),(R (R Z2194 u44 44) u59 59),Z3413⟩,⟨⟨Z460,(R Z4124 u56 56),Z460,Z460⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2362,Z3616⟩,⟨Z690,Z1594,Z2691,Z3792⟩,⟨(R u50 Z868 50),Z1905,(R (R Z3209 u122 122) u125 125),Z3940⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4056,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2257,Z3452⟩,⟨⟨(R u27 Z509 27),Z4142,(R u27 Z509 27),(R u27 Z509 27)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2392,Z3663⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1666 1) 37),Z2781,Z3873⟩,⟨Z895,(R u101 Z1939 101),(R u128 Z3298 128),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3965,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z919 27),(R u37 (R u7 Z1971 7) 37),(R u128 Z3304 128)⟩,⟨⟨(R u71 Z332 71),(R Z4062 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1151 u31 31),Z2262,Z3467⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z4148,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,Z1435,Z2408,Z3677⟩,⟨(R u71 Z749 71),(R u50 Z1724 50),Z2795,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3984,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z992 u28 28) u52 52),(R u57 Z2070 57),Z3322⟩,⟨⟨(R u71 Z369 71),Z4082,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1210,(R u37 Z2296 37),Z3522⟩,⟨Z594,Z1487,(R u128 Z2481 128),Z3722⟩,⟨Z780,Z1799,(R u128 Z2905 128),Z3903⟩⟩,⟨⟨⟨Z160,Z4007,Z160,Z160⟩,Z1030,(R (R Z2164 u105 105) u122 122),Z3359⟩,⟨⟨Z447,(R Z4111 u60 60),Z447,Z447⟩,(R u57 Z1242 57),Z2343,Z3575⟩,⟨Z652,Z1538,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3775⟩,⟨(R u1 Z817 1),Z1870,(R u57 Z3118 57),Z3926⟩⟩,⟨⟨⟨Z293,Z4026,Z293,Z293⟩,Z1112,(R (R Z2219 u105 105) u123 123),Z3430⟩,⟨⟨Z482,Z4129,Z482,Z482⟩,(R Z1335 u89 89),Z2372,Z3635⟩,⟨Z702,Z1606,(R u37 Z2710 37),Z3825⟩,⟨Z876,(R u37 Z1910 37),(R (R (R Z3234 u31 31) u59 59) u64 64),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3970,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u27 Z932 27),(R u101 (R u71 Z1997 71) 101),(R u128 Z3308 128)⟩,⟨⟨(R u7 Z338 7),Z4067,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1171 71),Z2266,Z3483⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,Z1439,Z2430,Z3696⟩,⟨Z765,(R u50 Z1729 50),Z2806,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3989,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z996 u28 28) u52 52),Z2086,Z3326⟩,⟨⟨(R u1 Z392 1),Z4093,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1219,(R u101 Z2317 101),Z3531⟩,⟨Z598,(R (R Z1498 u89 89) u125 125),(R u121 (R u113 Z2532 113) 121),Z3746⟩,⟨Z791,Z1818,(R u57 Z2928 57),Z3909⟩⟩,⟨⟨⟨Z184,Z4012,Z184,Z184⟩,Z1051,(R (R Z2168 u105 105) u122 122),Z3385⟩,⟨⟨Z453,Z4115,Z453,Z453⟩,(R u57 (R u27 Z1250 27) 57),Z2347,Z3589⟩,⟨Z674,Z1543,Z2678,Z3782⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),Z3166,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4031 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1124,Z2250,Z3436⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4133,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R Z1339 u89 89) u122 122),Z2379,Z3652⟩,⟨(R u7 Z710 7),(R (R (R Z1630 u30 30) u31 31) u64 64),(R u50 Z2758 50),Z3837⟩,⟨(R u50 Z880 50),Z1931,(R u128 Z3291 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3975,(R u1 Z39 1),(R u1 Z39 1)⟩,Z947,Z2022,(R u128 Z3314 128)⟩,⟨⟨(R u7 Z342 7),Z4071,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1187,Z2270,Z3508⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4161,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1445 u91 91),Z2439,Z3710⟩,⟨Z772,Z1749,(R Z2829 u56 56),Z3886⟩⟩,⟨⟨⟨Z152,(R Z3995 u56 56),Z152,Z152⟩,Z1019,Z2126,Z3333⟩,⟨⟨(R u1 Z402 1),Z4101,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1223,Z2332,Z3563⟩,⟨Z609,Z1529,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3756⟩,⟨Z798,(R (R Z1839 u44 44) u52 52),(R u128 Z3097 128),Z3916⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4016,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1077,Z2188,Z3395⟩,⟨⟨Z457,Z4119,Z457,Z457⟩,Z1288,Z2351,Z3613⟩,⟨(R Z678 u30 30),Z1581,Z2682,Z3787⟩,⟨Z864,(R u101 Z1896 101),(R (R Z3183 u30 30) u58 58),Z3937⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4051,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1128,Z2254,Z3445⟩,⟨⟨Z497,Z4138,Z497,Z497⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2386,Z3658⟩,⟨(R u7 Z723 7),Z1646,(R u50 Z2771 50),Z3861⟩,⟨(R u50 Z884 50),(R u101 Z1936 101),(R u128 Z3295 128),(R Z3956 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3979,(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,Z2054,Z3318⟩,⟨⟨(R u71 Z362 71),(R Z4076 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,(R u37 Z2285 37),Z3514⟩,⟨⟨Z587,(R Z4165 u60 60),Z587,Z587⟩,(R (R Z1469 u30 30) u31 31),(R Z2459 u64 64),Z3716⟩,⟨Z776,Z1773,Z2853,Z3898⟩⟩,⟨⟨⟨Z156,Z3999,Z156,Z156⟩,Z1023,(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨⟨Z441,Z4106,Z441,Z441⟩,Z1227,Z2339,Z3569⟩,⟨(R Z625 u5 5),Z1534,Z2594,Z3760⟩,⟨Z808,Z1848,(R u57 Z3111 57),Z3922⟩⟩,⟨⟨⟨Z264,Z4022,Z264,Z264⟩,(R Z1098 u30 30),(R (R Z2195 u44 44) u59 59),Z3417⟩,⟨⟨Z461,(R Z4125 u56 56),Z461,Z461⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3617⟩,⟨Z694,Z1595,Z2692,Z3820⟩,⟨Z869,(R u37 Z1906 37),Z3211,Z3941⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4057,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1139 7),Z2258,Z3454⟩,⟨⟨(R u27 Z512 27),(R Z4143 u56 56),(R u27 Z512 27),(R u27 Z512 27)⟩,Z1431,Z2394,Z3665⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1672 1) 37),Z2783,Z3874⟩,⟨Z901,(R u101 Z1940 101),(R u128 Z3299 128),Z3960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296210 ok2296210)
