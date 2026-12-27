import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2459922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11544002588) (lf 57349) (lf 57349)) (lf 89464347826477860678565896) (lf 14698602707) (lf 17114833147)) (node (node (lf 1302673) (lf 12482895930) (lf 1302673) (lf 1302673)) (lf 1499315) (lf 995415378645057692) (lf 3383707)) (node (node (lf 1261025489527685128) (lf 139652204838996) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200686117047) (lf 127008828350631) (lf 3424585)) (node (lf 106113677910173) (lf 12101532530700077023300) (lf 17114718383) (lf 3441021))) (node (node (node (lf 1089541) (lf 11544100904) (lf 1089541) (lf 1089541)) (lf 97318390292645) (lf 12618104422856248672326) (lf 14020088509751603462204)) (node (node (lf 10805715085) (lf 125357211287616) (lf 10805715085) (lf 10805715085)) (lf 93696104703966975552176150) (lf 1004422578034032798) (lf 3277079)) (node (lf 10404369013426501148690) (lf 35738356260913) (lf 136904835915945) (lf 3473749)) (node (lf 15235113123) (lf 1794255) (lf 1153052362061512880) (lf 11275395112))) (node (node (node (lf 188423) (lf 12483657786) (lf 188423) (lf 188423)) (lf 7449600047) (lf 136903762026649) (lf 141304358985967)) (node (node (lf 1745043) (lf 2031683) (lf 1745043) (lf 1745043)) (lf 94905178124557991190806554) (lf 15772459235) (lf 3375401)) (node (lf 4228128799) (lf 565315) (lf 16846250155) (lf 3473761)) (node (lf 11611185285) (lf 14027432133) (lf 679987) (lf 14227767303))) (node (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (lf 11879702697) (lf 6241869853) (lf 17249018049)) (node (node (lf 47832447049751) (lf 14362001487) (lf 47832447049751) (lf 47832447049751)) (lf 35738356211759) (lf 1062977070778040516) (lf 3277117)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 16980484301) (lf 3309933)) (node (lf 127005875298467) (lf 1958095) (lf 7986798647) (lf 100065759117336)))) (node (node (node (node (lf 286739) (lf 10469531676) (lf 286739) (lf 286739)) (lf 8560081976655523119240) (lf 12544308438262509879364) (lf 17114816747)) (node (node (lf 1433735) (lf 125356808634426) (lf 1433735) (lf 1433735)) (lf 12550856883) (lf 1826911) (lf 3195149)) (node (node (lf 1261038684137005064) (lf 138552827412566) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 105015911309471) (lf 1071984270166769830) (lf 3162443)) (node (lf 725166411895472272) (lf 12101532530700077006856) (lf 17248936173) (lf 3359103))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 1062946280693907620) (lf 122610110882003) (lf 140754468946156)) (node (node (lf 11879587985) (lf 139650862661696) (lf 11879587985) (lf 11879587985)) (lf 104465887019174) (lf 6241787937) (lf 3424537)) (node (lf 981886983952621714) (lf 35738222010401) (lf 16712016041) (lf 3408215)) (node (lf 55528088969221) (lf 1925339) (lf 958563) (lf 12214919222))) (node (node (node (lf 1237127) (lf 1409096) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 1794139) (lf 1153061709118423230)) (node (node (lf 1745049) (lf 17047249022) (lf 1745049) (lf 1745049)) (lf 1126004372998013082) (lf 8634112179769926238370) (lf 3506473)) (node (lf 4228112407) (lf 1614019) (lf 68726792429645) (lf 3375461)) (node (lf 1368103) (lf 15906480325) (lf 2056371) (lf 15301640199))) (node (node (node (lf 1207006482650996740) (lf 13893025846) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11879686313) (lf 8389369941) (lf 3219847)) (node (node (lf 100615582834835) (lf 15436734566) (lf 100615582834835) (lf 100615582834835)) (lf 69823350956063) (lf 1062977070777794724) (lf 3375425)) (node (lf 4362346527) (lf 1026932878448541828) (lf 139104127590573) (lf 3309935)) (node (lf 1384489) (lf 12396576851988690042896) (lf 17181909224) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 13892812828) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 1531287651155091524) (lf 16846119099)) (node (node (lf 927837191354318982) (lf 139650460008506) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550824083) (lf 8523604055) (lf 3211535)) (node (node (lf 10805780617) (lf 138553766936676) (lf 10805780617) (lf 10805780617)) (lf 140200551833775) (lf 57731273498665) (lf 3293515)) (node (lf 864779649611399312) (lf 745551) (lf 17248936113) (lf 3473791))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 1062946280693858444) (lf 119311441649815) (lf 2089087)) (node (node (lf 1812127763) (lf 1695939) (lf 1812127763) (lf 1812127763)) (lf 855784546461073558) (lf 193520355377184) (lf 3195163)) (node (lf 10478164998020239958042) (lf 11806208975238779502624) (lf 7449960547) (lf 3539287)) (node (lf 125905692565667) (lf 6241787981) (lf 974947) (lf 12886007872))) (node (node (node (lf 22541666164741) (lf 14362706006) (lf 22541666164741) (lf 22541666164741)) (lf 16040452263) (lf 16846135515) (lf 17249067261)) (node (node (lf 954848893111255172) (lf 14362001480) (lf 954848893111255172) (lf 954848893111255172)) (lf 68723570860061) (lf 107598678076773038304280644) (lf 3408183)) (node (lf 12819112095) (lf 1613893) (lf 16980484331) (lf 3506533)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 137454121795762) (lf 2031751))) (node (node (node (lf 112711552966797) (lf 126456051843126) (lf 112711552966797) (lf 112711552966797)) (lf 12953460905) (lf 68725718556701) (lf 3326211)) (node (node (lf 100615985488019) (lf 16913129596) (lf 100615985488019) (lf 100615985488019)) (lf 69823216672799) (lf 108203214782563847118798886) (lf 3522881)) (node (lf 35736342732817) (lf 98531217821735768159698950) (lf 69826438324327) (lf 3539315)) (node (lf 31339370061863) (lf 5839167571) (lf 2056315) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 14564368581) (lf 14020088513050675347516)) (node (node (lf 3288473609) (lf 12885549120) (lf 3288473609) (lf 3288473609)) (lf 34638307581975) (lf 69825364418591) (lf 3326223)) (node (node (lf 32437539397651) (lf 139653412798566) (lf 32437539397651) (lf 32437539397651)) (lf 9371810785588483047582) (lf 136904835916005) (lf 3342673)) (node (lf 11476967587) (lf 1695949) (lf 1153052362330144976) (lf 10201653272))) (node (node (node (lf 1613957) (lf 16644374568) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 999917878962077846) (lf 14093884496544902529086)) (node (node (lf 1728659) (lf 14362894422) (lf 1728659) (lf 1728659)) (lf 35737953443865) (lf 6778806307) (lf 3440925)) (node (lf 14832345229) (lf 140750441922736) (lf 16040943843) (lf 3342687)) (node (lf 125905692598437) (lf 7315497029) (lf 1007699) (lf 589831))) (node (node (node (lf 40134926082057) (lf 16912842876) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 9224371956933029675162) (lf 17249067201)) (node (node (lf 30238650343447) (lf 16912449608) (lf 30238650343447) (lf 30238650343447)) (lf 35738356244535) (lf 107598678076773038304034852) (lf 3522871)) (node (lf 14966579355) (lf 46734143692805) (lf 139104127639725) (lf 3424615)) (node (lf 100616656707747) (lf 909391) (lf 8523800679) (lf 17046757502))) (node (node (node (lf 647199) (lf 105565599039546) (lf 647199) (lf 647199)) (lf 3959873587) (lf 139103053717709) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 125358553464916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115691405471) (lf 128108608643239) (lf 3227975)) (node (lf 2214797329) (lf 57729796874311) (lf 13503584176538449985582) (lf 3219847)) (node (lf 89464347826477860678582308) (lf 5839151123) (lf 8389615675) (lf 16644243480))))) (node (node (node (node (node (lf 155653) (lf 100066027552796) (lf 155653) (lf 155653)) (lf 128104447402149) (lf 14430134419) (lf 16980599019)) (node (node (lf 1433745) (lf 13893058618) (lf 1433745) (lf 1433745)) (lf 1532083) (lf 1135028616763703452) (lf 3178761)) (node (node (lf 1261038684137005078) (lf 125358687682646) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 140200686117039) (lf 1071984270166999238) (lf 3457353)) (node (lf 106113677910169) (lf 12101424440460528091144) (lf 140203773452463) (lf 3473789))) (node (node (node (lf 872488965) (lf 100066832859176) (lf 872488965) (lf 872488965)) (lf 130304007577765) (lf 12618104422856248672278) (lf 141304224768237)) (node (node (lf 10805715081) (lf 126456722931776) (lf 10805715081) (lf 10805715081)) (lf 93696104730989123407757334) (lf 1144036915530023070) (lf 3326231)) (node (lf 102815008792731) (lf 35738356260897) (lf 16712016101) (lf 3490133)) (node (lf 8338730055520019054755) (lf 1925327) (lf 1153051262549885104) (lf 1409031))) (node (node (node (lf 319495) (lf 12886310976) (lf 319495) (lf 319495)) (lf 11879702695) (lf 136354006221012) (lf 141304358887615)) (node (node (lf 1286297) (lf 2031811) (lf 1286297) (lf 1286297)) (lf 855786745484361882) (lf 15369789603) (lf 3408169)) (node (lf 6375612447) (lf 581699) (lf 9224444023324234498218) (lf 3490145)) (node (lf 15369347237) (lf 14832771277) (lf 111830139851395718072385586) (lf 14228185172))) (node (node (node (lf 684626317392527492) (lf 13087719478) (lf 684626317392527492) (lf 684626317392527492)) (lf 12953460911) (lf 68725718605909) (lf 1157564759124410560)) (node (node (lf 84022336846697872777953286) (lf 14362992726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738356211743) (lf 1062977070778040484) (lf 3326269)) (node (lf 35736342749213) (lf 125908377247941) (lf 16980484269) (lf 3342701)) (node (lf 6715398561535624495238) (lf 1712209) (lf 7986667575) (lf 102264782405656)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087506460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 1531274456545771588) (lf 17114816731)) (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 6376087639) (lf 3244301)) (node (node (lf 10805780631) (lf 139652339056726) (lf 10805780631) (lf 10805780631)) (lf 140200551866551) (lf 1071983720075411622) (lf 3195211)) (node (lf 864779649745649816) (lf 647245) (lf 17248936169) (lf 3383707))) (node (node (node (lf 9592613182895642705925) (lf 11274879016) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 8707655931444491223180) (lf 119311441748119) (lf 140754468946140)) (node (node (lf 14027071633) (lf 589891) (lf 14027071633) (lf 14027071633)) (lf 104465887019158) (lf 193520355475536) (lf 3473689)) (node (lf 1286173) (lf 96716463925156082222497824) (lf 1117020816129425576) (lf 3424599)) (node (lf 95119098552483) (lf 1053962173398220994) (lf 958547) (lf 12482723847))) (node (node (node (lf 1368199) (lf 1409103) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 6376104027) (lf 1153061708313116862)) (node (node (lf 1286277) (lf 647240) (lf 1286277) (lf 1286277)) (lf 1126002723126591642) (lf 1876069) (lf 3522857)) (node (lf 6375596055) (lf 1630403) (lf 1639370194860933196) (lf 3391845)) (node (lf 30239321546787) (lf 13758931085) (lf 1859795) (lf 15301927012))) (node (node (node (lf 112709673787525) (lf 116560447045686) (lf 112709673787525) (lf 112709673787525)) (lf 106114751766673) (lf 6241820701) (lf 3227907)) (node (node (lf 118207768879251) (lf 2031695) (lf 118207768879251) (lf 118207768879251)) (lf 69823216705591) (lf 1892455) (lf 3408193)) (node (lf 18143888220177) (lf 1630279) (lf 130307497500845) (lf 3342703)) (node (lf 26940786663461) (lf 14027432081) (lf 17181909208) (lf 10201137176)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 119311307530437) (lf 9372081034554964132026)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 1458340) (lf 6376054815) (lf 3244303)) (node (node (lf 14563942553) (lf 139653278580836) (lf 14563942553) (lf 14563942553)) (lf 140200551833759) (lf 57731273269289) (lf 3342667)) (node (lf 1335331) (lf 876623) (lf 15906709681) (lf 3506559))) (node (node (node (lf 1155205) (lf 117659019165736) (lf 1155205) (lf 1155205)) (lf 3288719399) (lf 999917878962176198) (lf 69826975096895)) (node (node (lf 10109185075051814371347) (lf 14227767363) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 35737953558569) (lf 193520221159456) (lf 3277083)) (node (lf 10478164998020239958028) (lf 11806208975238511067168) (lf 7449960491) (lf 3359067)) (node (lf 15369281699) (lf 7315529805) (lf 974931) (lf 1597447))) (node (node (node (lf 40134925950981) (lf 15302230116) (lf 40134925950981) (lf 40134925950981)) (lf 16040583343) (lf 14832853147) (lf 141304359002305)) (node (node (lf 1237015) (lf 15301640264) (lf 1237015) (lf 1237015)) (lf 68723839311901) (lf 107598678076773038304280612) (lf 3424567)) (node (lf 14966595743) (lf 46734412161093) (lf 15906726061) (lf 3539301)) (node (lf 56628540153895) (lf 663631) (lf 8389566565) (lf 16912449543))) (node (node (node (lf 918820095555379332) (lf 16644489270) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879653521) (lf 68725718491165) (lf 3350935)) (node (node (lf 118209782145171) (lf 17046683727) (lf 118209782145171) (lf 118209782145171)) (lf 96114251522628260181950494) (lf 108203214755541699262988326) (lf 3547567)) (node (lf 2214830097) (lf 963883583311200390) (lf 69826438324271) (lf 3252619)) (node (lf 26940786663433) (lf 6107603027) (lf 8523849851) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 16644276252) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 14832804037) (lf 14020088513050675216444)) (node (node (lf 5435957257) (lf 13893107776) (lf 5435957257) (lf 5435957257)) (lf 93694038668630720082395158) (lf 105785658223678075989245982) (lf 3358995)) (node (node (lf 50031738724379) (lf 16913465468) (lf 50031738724379) (lf 50031738724379)) (lf 9371806279240076607646) (lf 128108608659625) (lf 3375445)) (node (lf 12013838499) (lf 1679555) (lf 1153052362330144944) (lf 10469212167))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 7449468971) (lf 999917328870719638) (lf 14093884496544902398014)) (node (node (lf 10403111059) (lf 15301640259) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 7181492323) (lf 3522845)) (node (lf 990879889489084556) (lf 140750441922720) (lf 16846282987) (lf 3375457)) (node (lf 11342749829) (lf 5167947789) (lf 1007667) (lf 1105992))) (node (node (node (lf 79791760605864921497911300) (lf 17047060606) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1369121227842846736) (lf 1810525) (lf 17249050873)) (node (node (lf 47830836387863) (lf 17046683720) (lf 47830836387863) (lf 47830836387863)) (lf 35738356244527) (lf 130307766132963) (lf 3359035)) (node (lf 12819095703) (lf 55530236715013) (lf 16980484325) (lf 3457383)) (node (lf 127004935774371) (lf 1712335) (lf 8523800663) (lf 85772107743256))) (node (node (node (lf 647215) (lf 12482797626) (lf 647215) (lf 647215)) (lf 3691405347) (lf 139103053717661) (lf 3514795)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (lf 140200686117051) (lf 131407277777063) (lf 3342663)) (node (lf 4362346521) (lf 44535120453641) (lf 16040943847) (lf 3375485)) (node (lf 89464347790445215167578120) (lf 14430150867) (lf 8523833451) (lf 138548666662936))))) (node (node (node (node (node (lf 155655) (lf 102265050841116) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 8043744303020015894674) (lf 16980599003)) (node (node (lf 1695889) (lf 116560715481146) (lf 1695889) (lf 1695889)) (lf 1466531) (lf 1135028616763637916) (lf 3326217)) (node (node (lf 1261038683667218440) (lf 126458199326806) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 140200686117023) (lf 1071984270166999206) (lf 3490121)) (node (lf 106113677893777) (lf 12101532526851584983048) (lf 9372022478413690945710) (lf 3506557))) (node (node (node (lf 4630585349) (lf 102265856147496) (lf 4630585349) (lf 4630585349)) (lf 130304007577741) (lf 12618104419007622332438) (lf 141304224768221)) (node (node (lf 11879456905) (lf 16644571200) (lf 11879456905) (lf 11879456905)) (lf 93696104730988573316399126) (lf 6376104017) (lf 3375385)) (node (lf 102814874558611) (lf 35738356228129) (lf 15638241449) (lf 3539285)) (node (lf 1351717) (lf 1794243) (lf 974965) (lf 1409159))) (node (node (node (lf 581639) (lf 1409091) (lf 581639) (lf 581639)) (lf 12819243183) (lf 119311374647448) (lf 1153061709118554334)) (node (node (lf 14295474329) (lf 16912449603) (lf 14295474329) (lf 14295474329)) (lf 1126004372998078634) (lf 15772475619) (lf 3424553)) (node (lf 4228112411) (lf 680003) (lf 1941613) (lf 3514795)) (node (lf 15369281669) (lf 15906513101) (lf 2056419) (lf 14362001415))) (node (node (node (lf 756688309476966532) (lf 12214403126) (lf 756688309476966532) (lf 756688309476966532)) (lf 106114751766697) (lf 68725718605853) (lf 3187075)) (node (node (lf 84023517438318590189256710) (lf 15301640271) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823350956087) (lf 1044961022799544484) (lf 3277119)) (node (lf 35736342749209) (lf 125908377182341) (lf 15906480301) (lf 3211631)) (node (lf 8486285992611741450374) (lf 5436448841) (lf 141303956185305) (lf 105563317338136)))) (node (node (node (node (lf 1106053) (lf 10469572636) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 1531287651155091538) (lf 17114816699)) (node (node (lf 1695903) (lf 16644522042) (lf 1695903) (lf 1695903)) (lf 12282388627) (lf 8523604059) (lf 3326221)) (node (node (lf 14563877015) (lf 126459138850916) (lf 14563877015) (lf 14563877015)) (lf 140200551866543) (lf 1908841) (lf 3244363)) (node (lf 864779649745649808) (lf 630851) (lf 16040927441) (lf 3408255))) (node (node (node (lf 1122437) (lf 11274936360) (lf 1122437) (lf 1122437)) (lf 1062946280693907596) (lf 122610110881991) (lf 139105000063196)) (node (node (lf 7674638256168252833928) (lf 1597512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 100617260679318) (lf 1585318752055590944) (lf 3490073)) (node (lf 51131384602653) (lf 11806208975238779568176) (lf 1925227) (lf 3473751)) (node (lf 11342749859) (lf 1679437) (lf 958515) (lf 12483354682))) (node (node (node (lf 1630343) (lf 1695916) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 104576584825608357357961242) (lf 1148555359906676926)) (node (node (lf 1745053) (lf 1695816) (lf 1745053) (lf 1745053)) (lf 35738222026781) (lf 59930430971973) (lf 3178801)) (node (lf 6375858207) (lf 1728707) (lf 1639378441399517260) (lf 3424613)) (node (lf 56627600613411) (lf 15906611405) (lf 1859763) (lf 15436144742))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 12953460909) (lf 8389369933) (lf 3252619)) (node (node (lf 100615985504407) (lf 2031823) (lf 100615985504407) (lf 100615985504407)) (lf 69823216705567) (lf 61029808136231) (lf 3440961)) (node (lf 35736342732825) (lf 56630687899719) (lf 139104127393965) (lf 3482023)) (node (lf 31338833174565) (lf 114912791199888) (lf 16712007896) (lf 10201194520)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 14295916741) (lf 2072701)) (node (node (lf 5435957261) (lf 13087801408) (lf 5435957261) (lf 5435957261)) (lf 1499191) (lf 8523603999) (lf 3260687)) (node (node (lf 972865490711134344) (lf 16644882534) (lf 972865490711134344) (lf 972865490711134344)) (lf 7084410014100092207262) (lf 57731139051561) (lf 3178833)) (node (lf 2886000675) (lf 876611) (lf 17248919729) (lf 3539327))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 999917878962176150) (lf 69826438225983)) (node (node (lf 1237139) (lf 14228676692) (lf 1237139) (lf 1237139)) (lf 35737953558553) (lf 1859683) (lf 3326235)) (node (lf 10805813389) (lf 11806208974138999439392) (lf 16040960235) (lf 3277151)) (node (lf 11611218085) (lf 5436448781) (lf 974899) (lf 1105987))) (node (node (node (lf 22541666230281) (lf 15436447846) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 14967070875) (lf 17249067257)) (node (node (lf 30238247673875) (lf 15435874376) (lf 30238247673875) (lf 30238247673875)) (lf 1423205656064114716) (lf 107598678058756990325784612) (lf 3473719)) (node (lf 10671579287) (lf 55530505183301) (lf 139104127639781) (lf 3359079)) (node (lf 56628540137507) (lf 647239) (lf 8389566549) (lf 16912539772))) (node (node (node (lf 918828891648401540) (lf 138550679928886) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460881) (lf 139103053766869) (lf 3416479)) (node (node (lf 118209782210711) (lf 17047347326) (lf 118209782210711) (lf 118209782210711)) (lf 106115691405495) (lf 108203214782563847118569510) (lf 3178821)) (node (lf 4362346525) (lf 1035941177349128326) (lf 69826438291503) (lf 3449251)) (node (lf 26940786647049) (lf 5704933395) (lf 8389615723) (lf 125354526933016)))) (node (node (node (node (lf 1597603) (lf 138548935098396) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 990910679573217476) (lf 14020088513050138345532)) (node (node (lf 5436088337) (lf 116561118134336) (lf 5436088337) (lf 5436088337)) (lf 93696104730989123407855654) (lf 140202699612375) (lf 3211543)) (node (node (lf 10404224882845128286226) (lf 17047683198) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1581121) (lf 16712016103) (lf 3391829)) (node (lf 15235063971) (lf 1794253) (lf 1071986469257216176) (lf 10470088732))) (node (node (node (lf 1105927) (lf 139649252048936) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 136903762043093) (lf 14093884496544365527102)) (node (node (lf 1253523) (lf 15302418532) (lf 1253523) (lf 1253523)) (lf 94905178124558541550665770) (lf 6913024035) (lf 3178785)) (node (lf 1302559) (lf 140750441808032) (lf 16040943787) (lf 3408225)) (node (lf 15369314469) (lf 7315628109) (lf 811091) (lf 1105999))) (node (node (node (lf 92918464454789) (lf 102266795671606) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783085) (lf 6241869909) (lf 141304224751809)) (node (node (lf 47832447000599) (lf 14227767375) (lf 47832447000599) (lf 47832447000599)) (lf 35738356244511) (lf 128108474425509) (lf 3391803)) (node (lf 14966579351) (lf 55531042086981) (lf 15906676941) (lf 3506535)) (node (lf 100617059377319) (lf 1695943) (lf 8523800631) (lf 92369177608216))) (node (node (node (lf 9961593105864873607174) (lf 13087752250) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405331) (lf 139103053652125) (lf 3522821)) (node (node (lf 18143619768329) (lf 16644735060) (lf 18143619768329) (lf 18143619768329)) (lf 106115691372719) (lf 128108608413863) (lf 3375433)) (node (lf 4362346513) (lf 44535120437257) (lf 17114718443) (lf 3391869)) (node (lf 89464347826474012186542088) (lf 14698586323) (lf 8523833435) (lf 139648178307096))))) (node (node (node (node (node (lf 286727) (lf 105563585773596) (lf 286727) (lf 286727)) (lf 1044931881915957412) (lf 1744981) (lf 16980598971)) (node (node (lf 1302663) (lf 117660227125306) (lf 1302663) (lf 1302663)) (lf 1466515) (lf 1135028616360984732) (lf 3178765)) (node (node (lf 10330428900450345598984) (lf 16644751446) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015911309487) (lf 1044962122311188646) (lf 3539273)) (node (lf 106113677861009) (lf 12101532530700077023240) (lf 16040960233) (lf 3539325))) (node (node (node (lf 4630618117) (lf 105564391079976) (lf 4630618117) (lf 4630618117)) (lf 792728653582860428) (lf 12618104422856248573974) (lf 1153060609606910172)) (node (node (lf 14026940553) (lf 138551351017536) (lf 14026940553) (lf 14026940553)) (lf 855784546461073558) (lf 6376005665) (lf 3408153)) (node (lf 981871590655615122) (lf 35738356162593) (lf 136904835899561) (lf 3359063)) (node (lf 55528088969251) (lf 1925315) (lf 1007733) (lf 12214255623))) (node (node (node (lf 1122439) (lf 1597612) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 136354006204568) (lf 1153061709118554302)) (node (node (lf 1253509) (lf 16913031292) (lf 1253509) (lf 1253509)) (lf 1126004372998078618) (lf 15504007331) (lf 3457321)) (node (lf 6375596059) (lf 811075) (lf 68726792478821) (lf 3539297)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 2056403) (lf 14362402902))) (node (node (node (lf 1155085) (lf 12214460470) (lf 1155085) (lf 1155085)) (lf 97318390276241) (lf 6241820749) (lf 3195139)) (node (node (lf 84023517546408279781031942) (lf 15302516836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 69823350956079) (lf 1062975421309026468) (lf 3350935)) (node (lf 2214846489) (lf 954875284410613892) (lf 139104127590605) (lf 3285391)) (node (lf 8486322024707295297670) (lf 5436416017) (lf 140754200363224) (lf 10201096216)))) (node (node (node (node (lf 1204357) (lf 10469629980) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 1531287650685304900) (lf 16846250171)) (node (node (lf 1695919) (lf 138550948364346) (lf 1695919) (lf 1695919)) (lf 12550824099) (lf 6376087583) (lf 3162383)) (node (node (lf 119307280507017) (lf 16644866148) (lf 119307280507017) (lf 119307280507017)) (lf 140200551866527) (lf 57731273498697) (lf 3260747)) (node (lf 864779649745617040) (lf 745549) (lf 16040927409) (lf 3441023))) (node (node (node (lf 11074084997) (lf 13892911144) (lf 11074084997) (lf 11074084997)) (lf 1062944631225090188) (lf 122610110881943) (lf 140754468831452)) (node (node (lf 1204243) (lf 1597519) (lf 1204243) (lf 1204243)) (lf 104465886920854) (lf 193520355475488) (lf 3522841)) (node (lf 10478164982626875817996) (lf 11806208975238779568160) (lf 7449976939) (lf 3490135)) (node (lf 11611185315) (lf 5436448837) (lf 1007735) (lf 12885426183))) (node (node (node (lf 1122313) (lf 14228488276) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 14967087323) (lf 141304359002361)) (node (node (lf 1745029) (lf 14227767368) (lf 1745029) (lf 1745029)) (lf 68723839311931) (lf 59930162274341) (lf 3359031)) (node (lf 10805829783) (lf 1859779) (lf 15906726117) (lf 3457381)) (node (lf 30239724216359) (lf 14832738445) (lf 1728691) (lf 2031623))) (node (node (node (lf 95118293049477) (lf 125356540198966) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 8389369885) (lf 3285391)) (node (node (lf 118209782161559) (lf 16912449615) (lf 118209782161559) (lf 118209782161559)) (lf 69823216672815) (lf 108203214782563847118798918) (lf 3506497)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 1957999) (lf 3391859)) (node (lf 22542605918217) (lf 1728595) (lf 140754200363224) (lf 13892780056)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 14832836821) (lf 14020088513050675347548)) (node (node (lf 2214731785) (lf 12885491776) (lf 2214731785) (lf 2214731785)) (lf 31339772698647) (lf 69825364451415) (lf 3293455)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 9371810785588751483038) (lf 15638257893) (lf 3211601)) (node (lf 11208532131) (lf 12175328519692063703106) (lf 17248886993) (lf 10200743943))) (node (node (node (lf 1351813) (lf 126455112319016) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 972895731106496662) (lf 14093884496544902529118)) (node (node (lf 1269907) (lf 14362001475) (lf 1269907) (lf 1269907)) (lf 31339772715033) (lf 6913040483) (lf 3391773)) (node (lf 14832378013) (lf 106115624206496) (lf 15906726059) (lf 3318163)) (node (lf 95119098552453) (lf 6241755205) (lf 1007715) (lf 1597575))) (node (node (node (lf 40134926016521) (lf 2031788) (lf 40134926016521) (lf 40134926016521)) (lf 35737416622121) (lf 14698569883) (lf 141304358969537)) (node (node (lf 47830433718291) (lf 2031688) (lf 47830433718291) (lf 47830433718291)) (lf 1564735) (lf 107598678076771388835266596) (lf 3506487)) (node (lf 12819095707) (lf 55531042054213) (lf 130307900350637) (lf 3408231)) (node (lf 88859811084653856798556166) (lf 778319) (lf 7852564565) (lf 17046683655))) (node (node (node (lf 647185) (lf 139650191573046) (lf 647185) (lf 647185)) (lf 7084346957107568115856) (lf 139103053766813) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 117661971955796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115691405487) (lf 108203214782563297027211302) (lf 3227973)) (node (lf 35736342700049) (lf 44535120453701) (lf 13503516619794991923246) (lf 3187075)) (node (lf 89462576903014139050622984) (lf 6107619411) (lf 8389615707) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 1761367) (lf 114852565098911132447113276)) (node (node (lf 5436219409) (lf 117660629778496) (lf 5436219409) (lf 5436219409)) (lf 93696104730989123407855638) (lf 140202699579551) (lf 3227927)) (node (node (lf 10404368998033204142098) (lf 139654889193596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356260921) (lf 15638257833) (lf 3424597)) (node (lf 11476983971) (lf 1925325) (lf 1153052362329948336) (lf 11274616839))) (node (node (node (lf 73735) (lf 12215222326) (lf 73735) (lf 73735)) (lf 7449468967) (lf 136903762043033) (lf 14093884494345342271550)) (node (node (lf 1286291) (lf 15436636262) (lf 1286291) (lf 1286291)) (lf 94905178124558541550665754) (lf 15504023779) (lf 3326247)) (node (lf 2214846487) (lf 1597507) (lf 15772442795) (lf 3440993)) (node (lf 125905424130181) (lf 7315496973) (lf 811059) (lf 1695879))) (node (node (node (lf 92919001325701) (lf 105565330604086) (lf 92919001325701) (lf 92919001325701)) (lf 11879702701) (lf 8389369947) (lf 17249050817)) (node (node (lf 47832446984211) (lf 14228774996) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956091) (lf 130307766132901) (lf 3195197)) (node (lf 14966841503) (lf 55531042021381) (lf 15906676909) (lf 3539303)) (node (lf 127005875314855) (lf 1827023) (lf 7986798679) (lf 11543969816))) (node (node (node (lf 1187975) (lf 12482838586) (lf 1187975) (lf 1187975)) (lf 3959840803) (lf 1135028616763703500) (lf 3547567)) (node (node (lf 31338296188951) (lf 138552693194836) (lf 31338296188951) (lf 31338296188951)) (lf 106115691372703) (lf 131407143526599) (lf 3408201)) (node (lf 87045020344130017658339344) (lf 57729796874249) (lf 17114718439) (lf 3416479)) (node (lf 89464347826477860678582280) (lf 14295916691) (lf 8523833403) (lf 92369446043676))))))
set_option maxRecDepth 524288 in
private def p2459922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27224fdc52313f319842f447278f161c9a372c28305250bce03e82f30d2a1d9c37249f78b8e1074301860506c60eaa4fac1bf06ca13924f9c2e5065927c64a2877a93df098404849ed8b8a191a4d9c601136527ae13a82630121091e0548247012127a63bc8666938f17cc30c41918c5e18ac2a88561138d062e0c580810321025e04c80970665279e1f884228c7f0e1404d83808c7b18fc2d7863c93cb17fc15e49e38b6a16ec31d49e18c36254c19849df8f021c7e3ba871e93bb1774175829e93b716ec30d49d98b8a18b24ebc4c309c52756385839693a7193c31549d18ab622824e7c2eb11511a8e303860d123d19ce35183970ce61c4a17cc2f705f12736248863a93970c2c15549c98c06271e30283aa938b25bc3bd49c386060c1404849c183ba02424dfc64f0bcd26f625f84e0937706bc14946b78efe1ada4dcc55b09c526de0da8269041d26d60ef820a936715fc32347838eda1e0a4d8c265036a083a4d7c1d905160ab24d6c3010c8d0be617c809093571d3c3b6872093531d143c24245848a269e0a880908d7719fc35d49a58efe1d2a4d1c1ad0525268617d82c6933f0a14149499d8ac618a233bc6770e7d266e314862f0c0624ca4ccc3f1081d1ac63bc86b092ef12cc4bb871c932f09940da8204932b09a41388842932715a431449918b9a138a4c7c1b510a522d645a801e931b1f0c46f80908e9b1dd43a6498b90fa1eb400f46fb84e20832340c681119e175c46986fb12fd26264b7873a93071734272496b928a1b024b1c4c309c905660ac81268d031bec49388d10d02260a493c43d0bd51a0607d80c10df61eec456841f12d6219406e80cd019e203400f82850526249c4b1882b11a60adc2e988d90bd61bec2d585a5082e18ac0b786010206236c34086a492d70a044c28293032e25aa367c6cf0f161a924c3c07d072e1a443bc870a930b0aa4156815b01f1260e4a787ea8827172c20984e493031804314497f8a4617a24b8c5190bd11e264a983348df725c446c85d311a61bec3c4497d8dde1d0e3a2874292f711042f64979895e1df63be89778efe1cf24bac3fb086d25b620c85ec8f1325c446c88ad0baa233c3dd896d05251c2638487888eb31dd43ac46d98cfe1b624b9c46b02ea12ba4b8c65b11ad25be3c5878892db0a1c14280cf003d249e14980c1124d25ae01b801e92d30a0415549678c0e17423aac75509e1055625f851b0a0902ee0aa80bb01ed1a0624886810e4e108a4b2c491095d258e0d981c5003d188e2e286030c0a188a4b0c5cd052524d63c786d38eea1b4a311c623126a0eaa4afc78f12af1dd4395493586c613823b7c3fd0ba11c263c586e88df7070c424469987f610ca341c77f0d4d19d6238861a83e307c428685e911ad07c60f888d6841301f402d868f0eee1a0a053c0a7041119a637d866580fa19cc34c430f88de12ba152c19f03cd07c60f88865126a2364322857f11aa1eec46688ad06ea15f42c0856f0c920b5c187889705f621fc2fc8279054910462918956854b178449d85e91056148c0e988d30ba612dc27887570eb619d433c876f0daa170c14e82a507de0adc069843b0fd623444a783f1119d0c3e18782b30cd10c3e16b85e10e121fac49d882b03a61044340871b061e148c46985d3096e13c43ad86790daa0a7415185c101a603744688439087a1992187c2d70bc21c243f5893b10561044340877b0dd2074c18786d50cf21d6c27884b5096e234c424895d8abe070c271430f85ae179c3dd88cd115a0a7415185ad0b7609e406980dd10fe2344187843b087a024420088cf08d20eac0bd83eb0c2e0ccc2a282550b4510462f086cf0eaa1042384c7090bd1255e2af84e28e130b5c2f085230a52234c41585d3096e074c27887550eb61a0433c871b0daa0a742e0894f0ccb233c2c7c469081907c649a88d90c8a15fc46a87bb119a15f42c0856f0c920b5c180830b0626225c43f80910bf20b3c46b866512ae233c2ea861b0ef61df434086750eaa1bac2f4858f0b0e07c41978175101a2124036895a83e31c243f581f1066205d4061880c83e3148c29488d3105612dc0f884f10bbe17ac391c43f11a11c260bd8709065d19ee33d872292b708c41168199043d25560bd895492b3254c1974957929e17a449d87eb0a4620ac0bd88d30572174c4aac32f0c36254e37589518efe1df2332c95112a61fac23488cf0cca1c2615c8669927620aa332c093059e17e419786e90dd61bbc34086750cf61d543be8743119622ac3dc85e9127617ac291882b087a234c46885d3096e117c23685df0c3213c42a381d1072e1c2438586650cd21c5434883e900fa124c2584953929e11a4467495182f611a43f588cf129f11042f54935926a18a24a6c74912971e2c3aa4949853a251e37489458f161b3a4a1c01f03ca250605a82ac927f003c00c81c6927b0674264493b8a5217a249cc7750dd91a2e005807d0cce1de4348466d826604c403481190d1619ae005866d0cd524de3b6874e926b158c42446f18cfe1bc2499c47508f20eaa498c77f0e3924be0408083062924b600583970cd61dcc386492b836a0a4a494c6090c160eaa493c1ad0376007a492c51f03be0832491c87f11122214490c35708110e9e1d3801e8823074c15984f10b7e0a72205c40b0b561042070c0e109260b8c21185c1053d) (q (ReplayFast.packedGroup 6 0x1e643bc47778fa21dda3bac7a90ee91dce3d887728ee31f0c45a476d8f8e1dc23adc7cd0ed91d163ce875a8e6f1f2c3a247338fb21cda397c7a10e651c463d2872e8e071eec38844598c0a11621d5c7bf07551b9e3de8702807b00f4373434b809a0d2a19fc7b5067d0a9602582a486e70f741b9437587ba0dd2382c7bf0e090dc61ea837086df0f541b7437186860dc21b7c34306dd0eae3db83aa803b00741d5401380260eaa00dc01b0755007e463801e8ef31fa400f47779186007a3bac863003d1dce44a801e8ee322e400f476d917e007a3adc80b003d1d1645e801e8e6f232400f47339052007a397c847003d1c46456801e8e0b22c400f4703915e007a373c7b3003d0e961d2801e86970d2c00f433f867e007a1a6c34d003d0e6e1cd801e86930d2400f434f869e007a005c6e700151b8e37386e28d7f1b9c35f46b58dce1ad2346c6e70d191a163738684872f1cdc1cb407d8e6e01f234fc7730d3d1be63b986f88de71de44ea46678ef2199a36fc7790dbd1a263bc86888cfb1ddc33e402b8de600aa365c6f30d951c063ba87008dbb1dfc36e469b8e8a1cba34bc7450e091a4e3b6875a8d1f1db4381444d8f161132059c78b0165170e3b885c2889b1ccc22643978e220e5a059c69b016501f634b807c8cfb1a3c03e46718d2601f2015c67d0055002e338800a9287006c4a14a17808228f20dfc013037d1c2e2eb8a1681c3178c07044bb87b21c2a1a3c347097528c61598a3083230d240c84209807e082254dc289055511661fe845893eb15644fa49dd84f22772071c04101c5075e02181d68af30f642bc43e987a60fa21b0c34106c115de1ec857689370f5c24d405b807e016a1b8c04506e10dbe022836e81cf010407340e580820392548c30b1521091e1f0824695330a144dd436786920d9a031c04700c50fb61ed83ec81f3012407c40f7809203da152c2490549079602581e483c7012c0f141e78096079a251c3df094510161a6840486d30d241b4493d869e24f2264c34f099112861ef84a086e70d2c1b9458587c216121bac34b06e9019602380648a7b093429e46af8c021aba088c047022102ee02480ba952f12dc2784a95947e186a549c3f101ba108a34ac69500f927a6072800b13d21a72548c60d0c99199e333800a951f0d5c1c24a8d83a607f210bc21704511b6e3c586da848b02a41224a8b81e60aaa12fc26f04be0242544c21505892a1e30782c48e170e5c2bb870b0ef21d92542c0f505552a0e2e4864895031144227864894ff0f341e7822c925324a40488289054f012402582a69253220c4944a7d8512183c10c82c487870f0c1e6859e8e97157c27444998efe1d2c26c44978932125c4c346bd89560ddc210417f80fa05fc34787770d7929ee2b7859a93db020c040831a8ecf17cc30d46958ece1a52164c57f13da2962161c2c90b920b0a53cc45108a60b1a53bc8910922221a53ac5650b3d1d563c5875494e715f42a9859e81d703ac21a4a7187e21032537c3e107ba14224e0c2ab055203b44e04a6d85fe0bf40484a6b86220c4c0484a698c3616e42044a678b661032243c3f10849120e243839d0905299625f8a5892531eb4048487d8c1a21f44944a6381a6122421a453d8a7a0872530c1ab042a089a52fc2150345122e1fb848b084129763c0861694b717cc31d46f78ee61bda52cc57f0a05295e26385d08e5712bc33bc6770e55295621b84390802128a529c9190bc221da528c90b0bc621da527c5210bd1293613283388223028c016811100c5292e4a5877a949317e4523c46f0c351c4e389839693b716b44ed4a45820e280419a445988ea1162521c3e7070d269e15682ab049e269a4efc58f13be186a520c73f096512ee25d84bd1259163e2ea858e928f251c4d44a3f8b72103251ec0d901aa1a2a50fc357143d28864ef840c93ef198449d49c983b226124d4c0dd0bc60a7a4cdc36d09e50976135825d012124ce0b784b28f07185c3a7c7830e9d1ab64d486ac8d5f17243ec88c9143a240406080cf003e26ec42d46a98eea1aa2311c6c70c0223d430188c9143a2404499862313ee179448e467f8cfe1aba348c69100f91b1e30088f5119227245108601119223d450e899b120119e633c86c6947706d442d4a1d8c02287446d49438b92006405a8943055a093c1554a358cba17a250ec601143a28d44894a3992720802362c7750d8928de0de8292946b172414981c310b528ce28b84e2946309e416c81d313fe25ac0ff4a2f8cb624ea516c333127324e43624a2b8b920a4a514c9390e012876300891d143a289e32d85e8944b03cc1564a23859a288a50ec601143a2472386c70d072d288e0b6832e943b196c50e497788d625dc50a471d8d8e1db435546838d061c72510c56d10b5287630088c911ea27242b08357143a1d3c33c87210816116c3174a1d8b9228740d28292943f12dc2684a1d8c0214341ab85d709aa12dc28e8918943705ec0814a1988d6285250bc4d50b7a103a50ac3570815284e21f85ea942305bc507c059021128360ec82a894170d8c273470f9152197448e466f872e19bc3874a0980e208c2503c249033e087a502c7450d59280649c86a893eb086411741bf93ea06fc5004a0385020ab2500c20b09c613941e4803106cd27fe2f081d3053927f60e9851303f906460c88629078e) (ReplayFast.packedGroup 6 0x102a5a0c34d069e174259fc3d307ae12c259ec9ff058104b6096840c96770d141a0840e9673281408446f584ae0b6c196444d84b205dc19943b787e61174246844c828719f434886f50cce0fd4206840f076e0d820a0c141028618ea59bc3d907ae18da176c5ff092a0bb24ecc9d909cd01d603a883b1072196c59ac62f0c56180c30283d10ada20821e8c82f07a12cce4ee86cf14352cc63ff84a990422a642548287165f032c39744a9852607042544af98bba03742488af8965b196c2f485230c5e2b5431585630aa215843028037003a071a595c2cd15aa20843ff8037017e2a6439744a9817e1cba1e8c013003a006c397407580ea0f4443a88ff0ff6223c48d84a9114e2c9c46c8b2b0bd21434291891111de23143e9817b06ae175c02c82b902121a9c3558a051262269434786ef081e1c2c1c48335065e0fd40d381a907ce095c16e868a96570ae459388d90caa247c16f8b2982f61a5e54f832e89531f5447886610bd227ec286851d1222236448b85d715ae0d5c02c84b709aa1d4c3a8867f0d2e19ec1c4840b095204040698969067a0bfe17f89ea964f0b3456a8859103a2c960e081af017e007a591c0d3161f0b5c4b44adf85022b7a1e8cb0f07a12b061f184b094830fcc22e840c85db0bb431d43d182522b0444687f911fa0ae4328891d05be215c0bd888d11da158c31686030c0a22e4520881b059a11ac51186eb0dde1adc49887430266102c259806706a20f8c1e84b218bb6241a3d2c0130f492c7e16f8a22963b0b5c2b7864696370cf419d82ff04b92c660e480d3056122be44d88ae962f0fc457348c78026231a58ac041007e0412589c0d70cd52bae575843696230b9c1748670961f196c58341eb83d60cd2586c46b160a2842585c9a50dfd2c262eb889708d628541ab8721126e1352583c62f0c56180c3028abb8ac62aea582c6a7160724c450a4b018bfe0b7c1114aff85520ab40ad80f9816a03e257ec869003a004c00d877495f707041494af987e2286c2118af78e4e1a9257ac2ab055a093c0cb81e495e7262c578ca9910812bbe33f8a0e95db07940cb8ad495d703d4251843295d302fc3b94ae788d61032572c24f03c92b8e25f851909c52b862ff822295bf25044c24add888a17b256dc0190022034256cc6ed0d522a9e15c8aa682770ae409d4ad7834a2b56140829295a7070c1494ad18c6e257c2104acf86ae1352562c45d08ce1c4a549c4450bd527361f383e51585088e2ed89cc80eb01d411188ff0ff6246c5498ac4959b074c565c4b709e52b2611b8a168e1714541ab870a958b229c562891f0faa23c419e833b138609ac42c4ac7833a1742562c88f05d617fc2ee88a704f20adc47788c50fa62b1436886d70da624c4502878f02f218ec31c85e913f61474488891711b215d42b88a1508ce2b0a562c2b713fe2aa448b4a939236198445348c980262322111c07504462b04094c12910ad22e600988b8825323b40948a929587123424a898682f301540bc81089583197c4524abf90ae290440d422380ea088a55ec05103f902ce1fa80d50165230e46f812911852aee42685611543004c5504ab987ea103251ec65d0c9e22a2111c5930446210a457c01d0036004c3b9479d8cba210a111c65b0c5e18ac2e4879d067a088c149479d8c561814317856d0ab2226c094801d0f3901d603a885700ea223416c87f9115e290451e881a94832a644a1c0cb017e1dda112c883128501d603a888f14822162038c06d00e20fb42d082250b312ade2e28644858317fc31c82c1047614cc55ac07d0ed215da520c2d90ff622bc559881d02da29045114ab3819602fc54c801e80eb2ab403a49438252250a558ca0f10fd2abe0658a99017e1de2556c65b108d2a9605f8702954702fc3b84a8f8dda1aa455248bd8a2a2a3a423c5630c5d04ee0bd8332825318ac31786030c0a15b4009407580ea032c42088af0fbe200445e884e80eb211c5518399010a02341d08075027602fc0944aab8cb62aa628e85e89547196c5514aa782f6283a552ca0f11b52a8e315862f0c0618142b08aa1803600743884a9f8dda1aa45074a9d928a27fa423c295108d2a4e315862f0c0618142b688b894cf0bac2ee8279056e277445a829c94831bb43548a0f11b128f60b68a2313ab1bb43548a0f11ad268600e801b0ef1250e315862f0c0618142b688c9803a006c4c548c7803a006c3a248bd82da0b6451186ed0d5209e437489450dde1d0c37589310212040c028805508d612cc20583d3068222d445e829c918718ac31786030c0a15b43d2c01d0f49211e4278847104a208c3ff883b1072230c2c9882691871f7445782d902da288c37586ed0dde24c43548743021220ac23584b3117f0df4205484790ae21643ef883f108e164c4214847856e20044318846916b073c45a48bd8b4a299a45cc01d00361dda45ac1cb142d22c632e85ea8cd31aa4520437187aa19a41b848af85660ad43ee486390c62002456c519097e139444ac4e307930f241b34863859a2102423c16d108e0b644204847865e1bb4354810900b22122414c65b101714742f345938cba18bc51a859306791fa62ee829c8f9711bc0ba81308f8f199439c47b7867e1b9c34547b58c1a0b123d9c60d13411e9600d87708f3b006c3b9478b802a250a3bfc5e31525007e3ea801e8ef3))) (q (ReplayFast.packedGroup 6 0x30c61c084ef185f252c37e4c2d87f61072615c5fd130d031606288848933196c24c4c1581ba2fbe4d485c10845126624c88408c4f17a449d8523185912662b18bef110a126443c86270fc630ac3148c150b922014149893b038630b64128889161a21fa615c2b91276209226bc5bd09ad30a64a584ee984f2684374872712de309621185b90445304e2e085b316c9189e43f86271552222a313c627129e2212313cc1306ae143c25b84cb15e617a42f5893b087e209444385df06da0fc426e8421091229dc30086450ade161c27786271296116c38d8c1689bb143c25b84dc97ef25f41994b2d818a2012578c73d1262103251ac67f0211126632e8bef0cba12645788a9289bb1ca439689a50d1e1a4c26a838503de13ca26dc4ef0eba1d6434d878f084216e45dd44998cba126450987e28933197424c892709b6151426e8841036a137e515862889bb03ec51a865d104a0adc42e8ad50c52305401b80d10a3a1e2a26dc65d093221fc493888501f628d426d8b2d1112149c41282b710ba137c26e85c70c512cb65968a3489b7197424c887f124e221451a84db11122cb62948883104a0adc42e8ad5034a2f8c22d8b2c89b7149c5fb84db104a181420082b70ba20a0442e4499946a1264611c52910493056441862f0c5211dc23e8c1492ef05bc4bb4593900a2f1442044df95aa06cc5aa4499946a1974493888510fe12644028b0d0a46222224cca350a1a19745798b53034a308c2c9862f02c2151426f8a0f11121a9c1ab84989847069451a865d1106116c23b847d1192180c314854509be2f8c4444c2187e210342108c1f92621ca260ec67b0dad306e4d58408844b08944204c1982da10343418102982f0fc42038af31245305630188c8982725fc4444af195e2031c05e898a95e7223457988850baa175c44788891823196c4bf4c0f8182033c4c54c0d86da221a5f7c841181a08942ac8bee981b18a4317860317dd2bde2118af70205272614289c895e703040678af297df220c23a8bee981718042e84c0982de040a4b6c96d09d1301e1b685828323156c31481910b8a1382602c64f0bd1300e34d875c9803193c3234bff95ca25a25fec5270bd12fee0da88408e831a3c3a04bf98aa218a25e0cbc10c892fde44185550ace23225fac93903fd2fce4a584f297e312fc2834a3994720cd25f6c43d17d92fbe23c88c897db29dc25749b98a4a26e25f5c2e302d20cba5e1c2cf178528862ea847114422e025f4c87905a2201c5f3cae9108525260bd85e1056a255419785bb12912f9621e869897c7175c1ab8515142a26ac26c4bdf84922f7a544c28f15112f861488125058d2f7e0cf821c93df09cc4f74bdd836a1b925ecc03701a11a2614082a8828b04c4099814500d21a243484bd597b22f54294883b0572229c33085ea97ab2f54294883a97ab148c5ea4bdb940a1d0c0818a63095d2f662f2846b0a1a24ec28e85231076245c46c8911096e28541ab85d7161a1c8415b893710ea2f5e56b84d497ab23645e9cb0d12212f460a780f6979f1a4c36a436980720da25e6c05102110fde1fb83f912592f2e06d80d70d152f2613d827d0ccd160e2f08513179216fc2de89ff0b0610825e4c5e103a60acc279875f0eba1b6434d89ff0b82108253ac26f07d629d23c4c7890c412f1e354873e97870b4c420880517862d4a5e2cad5178706bc5aa4bc18ade13ba5dfcad5035e2a8a5dec66117592eee2ed84910c6d2ee615b8b96976f070c56a4bb588d217545d9c61b0f022ec638f8a14975f17542388b8d17012eb6136833c9757141c2818ba984a2078a3a5c1c30e952e8e32a857f174610b43254ba7898625725d2c2b902da283a5d1c5190791160e34d86d6879312fc28385030b06078c008819715c60f2427244dd8502146456a81c509ba03443c585d0974320640658b88973f200c0658774973b17542348b8d0c2d2e6e15b82b910bd2e6614382850eed2e5e175827915c224d44d44b958cae17a25c9c5d508d2185c3c0871f0e9a2e4a574cad5006e06bc5744b938baa2b540d284d30b7a163a5c8c3010cae0cea4aac5d508d225525c7c9510c352e363c0871f08152e2e3c0871f08112e2640c80bf0eb52e1e25f895c96ef05dc5bb414b86760cf413589c2827f04fc0a584ae970b11bc4094aa381962a8a5c1c23f046e07e25c0c5f905a219d25bfc23709752df62de84f296f715f4304864496f31e6c404898696ef2dd44c3816505d20cba5bac25705ce0cb25a9c293050e0a145a94b7384f227fa2a5c54b0ec30e5c3b045738ae618e20bbc25902ee0cd20b3c16701b2041a5b8c28105262dbe0e281c303662db638880bf10012dae1e983d709552da6143877496af0d141a08408897312e45ab484b90961e8c42289868f93239445d87c9130d2d9e20085d085ff0cf417f833a96cb0a7445a829e96332c640834b6386de13ca5b0c4c309cd2d7e02881a904012c6658c81fe96bb23c400e80130036007a5adc4890c7526860bd832e8f4b237c3d248af8c0a180c3f78013134105ae2b088ae80ab01540b5810896b3156c42942f185e20bbc3484b57834e134a5aac0bf16a7032c4c54b5180aa05dc08449a18fde180c30289a0969f0b340ba832e969b06bc504801c969702fc0658778969308dc31c4b4788ba12ba5a2c041007e041a5a1c3b1075e) (q (ReplayFast.packedGroup 6 0x223c2348af308192f5e29485ec978b10fc53b4bc18a4217b23abc499111e10fc2208a77110a11a425545838bee186a0e8c75712621022062c7e303a2221c21f85eb0fc60744443843f01b6217424c888f15e61eb42f680c50b06222462a851d0caa19844458375112221e42f081d30be60b941598bb50c3622143bd8975128a034c151458383a2221c21f83f98a4617b20e8c1d11116314420f8441110a14742f48499111e19543308c57178621e21a3c5190bd9074606d885d0bc612644478af30f5621ec44081d30a260db40e8887905660fe45e18583088222141f883470c36276c2db85f50bee13cc3af87570de21b644988beb13fe10241708353130e2c8e12c817d06690d1e1f8836d0bc61dec3c0872712961c7c212848b09e6102406f835906a60d1a2c1c58311222b7e32a85ea87f312641fc888e8b07074443c80db10ba0b9431882b306da107c53b858283a307444428ab18cc2253a0e8c499111e144c06d885d0bc6074c1b6846903a227ec444492392a21ca23becb2d0955074626584b7182e13cc071c6930e41036e57980db0bd217ac49d897f0a3a209443f88891116038c43c81d10fc6253c21f8c35110a221c1f8836d0bbe1374243842101a629dc180896883a3036c4bf88890bd2147444584b710fe14342f58499111e2bcc0e88887087a22141ab8469142a164e390893717ad074607d841f15621112071c0db12fe22242f4851d111612dc43f893b104a17ac2868281052a126444787ab11022f0c2c98885129e249c3f1888700b20ae41b685df02f621045e2880508de1df431881d109e61d7c3ae86f101c61d0c0bb832f04ae312425741d18392074406982ac8b2712644478bc301b625fc44485e90a3a222c25b887f127620942f5850d15e60d5c2c987e3087e221c1f8836d0bbe11a449184dd176a315c38d84210be2252c2448bc08b27036c4bf888910fe0d5c2c987250479164e06d893b104a21fc33f8ba50b252ac64208ad5035e303a541cc4f1115038e37886cb01c519a60a7815315050dfe3348108847b1264447816588d2102a071c1ff02ee0cd4196823d02ca0bca06dc0e306fe036a34cc2e705d2261a1bfc499111e11b462d40e38932223c22f8c5a81b72b7c1bf841f01c61f8c24c888f15e61eac43d8881156220940ef888b0bbe21fc1b686610caa21e44488a77178605ec2f986990e621d1c3c38795084e12c44e38a5b0c6e036c1f3852f05ce261a34cc0e30fc605ec24c888f17861a64378867f065e2c8c0814ab19562317632a889095632ac46294b7787e211a44ef4ab186fe12442ed8499111e1a6407187e315e61eac43d8881178605ec55885f30d4a1a9c354896f12a21bb431b89c70a5e2dda62dc37f083e038c3f18499111e2bcc330865510f2224453b8bc302f617cc4bcc9790c352b7e1bf80e3083e1eb456f4c5992de296a5f6c32f1402041a3bec499111e22442f98af317da1df430d46998d32314a61cc16f061d1a6656a80e30fc60ae4321cbfb1049179629085088893190c129831686ff038c3f18499111e2bcc44386610caa21e44488bc302f617cc43f837f0572209429485ed087a2214234861b0f0e1e043c2867f0e3e1d0c25984af091222fc22484f508760fbc20644f581a60402224c7ad18720dd21bfc87f0932223c32a88910be6198443c80e30fc605ec5e1888715e611242f2843d110a11a44aa861b0ef61e1c3c2894b0de219fc3a18335096612bc12a86330c6a283c4128109009e0dec1bf8925041a222c0e484f4889321fc24c888f0caa22442f9866110f2038c3f1817b1786221c44187ad0f5621ec44085ed0a3a14a4291888b06ea209444485d902be01645da80d3110a041c1fd86990d4a1aa4575848912de1bb439f84490c6e296c2588b7502ee15c417483e5130d2f6e30d8bdb0f09038e6298499111e038c2208885087e21fc5e1865518af221c1f8846915e6224453b85f30bb6186c3bd87810f0a1c9c38f8c3f8e861af420440e391061eb42f680e301de147432a8c3e98ab12644478bc318a7198443c40e38bda038c626c51d111503162378469018a2012596c67708410fe6234888509320fe444740e3910e177c2f6850d01f60a5424c888f15e621ec44086610caa14a42918879112229dc43f882511122f0c2f9836d176a12dc44280e309e60fe41b685f30bbe2bcc30d877b0e4e313421343f988de2cb2071c5f30eae1d743ac89510d361e3c4e3848b084e108411185470a921c340a483f90d3e038a628c51d0bd9248e579894f0bd2148c4914c3593f61984444894f186907460e9885d03a207241b685df083e313c43c888d05021264154888f05ae0c044488a77188f311c52d4c4f80b2144c1b685df15e61eac43d8881057205ec08386a50d4e1aac393894b12a21a3c2458425084e0e1c2dc85bd092612941f283e7111a13bc4c384990a5e185c4474c4d83a62174625c1c901a6280a624c49109260bca623c95f084d258e2918962988b271c17289589887195c2f54a8395060aaa620c9310b1d30fe1ba815e987b300c2134c3b8c5a17142714c25886e10cc0ae80b501ed295636b86d30d361e3c612497d92fa12c20afc439086e29542e7815f150930e63d68373086210fc3f182b9056a209442e81df140530de2188506985717ec6154c3586ae2212619c3f10841) (ReplayFast.packedGroup 6 0x5ec19a86ef0e861bb435486eb12a211a41e4816709661e2430d83b30be617d42fb866f0e6a126a18dcac10bd10a6611e8825053209944204299847a209434587ad01b6031407d823d104a0c6c4428299064e221a18dc661063521fe0168062863708f441280c501b6217424c888f11061eb419c833d05ae05840a8831b1386028c08486a50d4e2514498858f0b8216cc14e81c91582083218dc23d104a031407d80db0636020c1278ac1040e083401780628c4f08f44128499111e189c43f846914ca102c50a83511112149c0de8983146d29960628499111e2a0c5e1887904aa1c9433f8a6502112b0611e8c22950703143138a8310f22b04353817b02112b0624c888f15e62a564a8893108d22a52541c0c50c4e095424c888f15e611a453281090d4e29de4988951152929960b086610679189e442823d104a031407d80db0f5a189c43c8299178a221c12a8891064f0c9c16b86610671262e2b88986853310f414c46279316221c21e86269317031424c888f178605ec11e882501b6217406e81070d521bb419782e50d172f144484627847a209406280fb01b61eb414cc5ed0a420dd42e341cf839e072c34540f782ba03da11ec23d10f20a64445866115510a864a2894b054213cc069836b086d0a6611e88790cc217ac06d885d018a0adc0e9887f0a261cb4443843d110a08f443c8661018a016406d885d056e27ec3138299100a1b0c0fe81a516a51cc61fd8c248e5b178406e836d0e5a10942e085bd05422f3c279472d8bc21cc439686d90d260a842df84f292931474164423d847a21fa45ac285050e262a3d5c2b7182511360bd83c988d212ba193c499111e17cc31880db10ba031406e85e3083e29dc11187950f261b6434d8bee847b113406280db10ba0adc24c888f0f5a016411e82570792221c1b980dd064e1eac44885f310fb05ec11181070cfe1e523d5c1e901b619543d5888b059315fc1648a590a12131c12781e28f57031406d885d01ba313a193c0c501b6217406e85e300b20adc16b82e5064e224408386550d4a0b244a287271116074c1b682a1090f170421243c9847a210412c825704aa113406d885d1106121c16b82e5112219542f3843d0792222c289887d1112157c4ae874b0b46171426083c10c9212744644487889a031406d885d056e12644478af3090e10f41fd85e70caa05ec44885f3019a201423782d317b51b2631d8989095d171e1fd843d1849121e11e884104b2095c22680c501b6217424c888f110a0f2444581d302f625241698805090e0a645d38b54890f016415b86a702110f260628885083e016406d885d056e1eac2758b87111214541ab817b05321a9c37f8107070a03641b842998932223c44284691606222211ec0c500b2113406d885d056e07a411e85130a2a222c444829902f60f2460b80db10ba0b5c17288910caa2e8c2f343c9818a036c42e82b7089a08f4289888b0a2a222414c8c35087a0b9462e85e6853312fc06280db10ba126444787ad110e0dcc2f180dd14ca141c2818891039215bc2f982e50c7224d4151423d889a031406d885d0f5a08f416b82e105ca224432a85e7053210f4443837301ba0b24541429983d2036c42e823d05ca224422680c50caa179c16b8059056e126444787ad110a0a6438387310e8e22d444483c911160dd40e981ff0d922814243888702f611a408384af01a6122421d85c70c91121e2f080dd06da121a1e4c3c917460dca45ac0db10ba0b94448844d018a195416b805910fa0d5c445838506d60b2211ec0c500b2113406d885d056e126444787ad047a221c1b985e301ba2b040e481d3111614242b7857f112217cc31c8c0d0f2908f6062805901b6217415b8499111e21ec4408c35110a05ec234813b0dd61bb437789310d521b143a1823d020e07fc25983e7116930d60628059089a036c42e82b70932223c1fd843d0bce195444885dd02f604ec37486ed12de1aa452d8a63020d305e09d8c0f8dda1aa40844c0d8cfe0412560c1ff12d60a8a11ec35904790a6615b867f0d9607fc14c8104889b313428680c501b6217415b87ab10f622042f081d30a4621fc444805910fa2b0437886d90d96113414e82a303fa07fc13d827d01b206a412b868a9583143443f8523111221f425b80c500b213ac3d6837501b621740e985e1056e12644478af30f5621ec44087470ea61d7c3ca84f109e621042b7836d110e2b044488a5b0aea15c42448be5110a0d5c50f84d50a9206a40d38c0d03fe09645614c0d856e1b0436289450dda0a8c2268a169583031424c888f0caa2b043228be50be222145e189549583220c24e8ac10aa61594464487d896e031402c80db10ba074c2f088830f5621ec44082d705ca224432a8b0b0e8e1d7c27884f3108215bc323864b10fa15946068ac18912220c3d6849f04be05ec560859e96170b8c17082b70db21b2c0fe81ff0352069c12c8a170d222f2415047e382f60cd2062c0c510fd1d5e32a85e8818b1f8c0628757104913462688b0b0701248e2fb848b1246186a3abc757178b195449d47578eae2f5a55ac5270bd91d5e607843f110e110444283f10932223c2348891178a036c42e85dd0be62bcc3d588810e361c7c393896f0f021cfc4f3842114b618dc30b8757027e0db4177852f07ce2ad2607c43f110e110444283f10932)))) (q (q (ReplayFast.packedGroup 6 0x122431d85b30bb2313c5788b88841b14a43cc893b178a16142f9865b0a52249461a8995041924961408c7f08d217540bd853910ff0e9c5a083a50c262f74388453983760834639825513c100be2f9893b0a522f1431e8639091216cc2ec802f0bca313c3e68375086214e42c2c1ad03b214ee052887e8a731d6c0dd8c7318ce2e82218c40301e610ea106c1bb041900be2ec85290b2230342188281005e07740ec85850a7614e42e884030eb6320c106c02d041d00be1408207041a0ab401781ad01e61d6a218c529124a077c14085ed055a03cc21889b48bcb17942f6499b87ce05f4259499187ce12c233bc677084d24b628784b713351e663cc828118e91e665e287fd1276196c3fd85f313ee1f943f587990a521f845b382e5125a1fdc2f680310fea174c4c887f106ae11a45c6861a9323174c5b385f3087a1fcc111878d12a2186c2378c84806314a42f681bd15c612fc2ca85890aba1394107850300620dcc21e8366925b2f143fe87e10bba27dc3f282e51276196c3fd8b670be61fac3cc852909d60dd449687f5037a082c4db85c70fe61244111836d0f1a1e4c4a8869b084216ac4e382930a8a26424dbc4eb0fc217741728b670be61fc42ea84690c361dec4b78a5b0c7215d424684950ae226da105c20f041609842ca89d703cd26de0de802d0fce1e5c3f6852900c6024c04180a5130e079c1d6836712c524b63cc84eb06ea2f143fe87e10bba27dc3f282e51276196c3fd8b670be61fac3f387970fda14a428785d3052e1fcc2e387f106ae320423485490a8e29a43ef86ff0f1a26dc52d8575009e2b0c1f38388852f12dc28785dd05ca1244111836d0f261e4434d8693084e0a5c279435586aa0d6c4964ca58f621ea415a879899470d5c2eb84d49943124411185b9084121fe43f820a82b70ab40ad82a8993f228415a886e993b17cc31b4c9b8b3616841e280ab07d9326640b80cb18c9325e19e8339060616fa64ac89f056a21b2649c86b056a2272648c4050ba105760ae80f8991f17841b680dd187a13ba646c0491917012c1574c89885a1912643c0c1019e1de250fc5d7143d32062e984691902287a642c0cd0fb52d9e5b38bc2990706b40dd834c94d324c44a88a6899031d3c30e4c7f8092012c1564c7d90ea0ad44534c7b912e0ad44324c7983ba0c441544a0d851628325bec0b5055518865be84248c3b18842d3861c98ef077c156444983be141415482ad02b611222bac5d905ce15d431c4c7592561f7a578c17508d62bc2639c6e5178503fe2ed80fe93470a144d140ff892203fa638c84f18df06d456a4c6d837a2b52635c28318d32f741498037035a2db2633c47113bd319639b80bf102d318e30388c698bb200c05f8c5d18c30a145cf4c5d900602fc14981ad173d313622d862a81ff0fc462e80ff189a163a51dca3b15a9317e192897898bb17542348c5c93bf17544ef4c5d895e1cf44988a7098b7196c47f4c5790b2193c42d4c558cc2196c4534c538cc219544544c4f8cc2228a626cc1f13cd31262a385490e2530d63308772984710740608348982f22a415a8876982714fc125821c981b011c025820c97f70bd419c42f18bba0bc434884950c752bc657884ae96ef17545bb4bef8cc222725edc6e501892f3e23786c8970b02fc5c24ba388d61b225c0c5d517012e1e1f083df0c892d9e5ee87de96ab0a2c0f082ac96a711a430d4af388e229c2568c28b0695029610380a5041513fe52781df0a4213fc4da859104192b062378978950717cc5234a25851a28922f2c1df0a42179428284310b9a0ab24dac04703be148453785e50a0e17142e684c7055a0aa45a0815b04a6017404849418a4217b40ef8a6f05020ab4154804902b6250408784310bca141c12985c5098e02445a089ef00ba2492087c1df05020ab402485210bda26140878373136a141c0dd81ad0b8a2d024a0c1df05022502463c283058d204640888c689b70db42ed849109b616dc2de8ad08acf23b42aa85671171299647685610aa222e251bc60b16cd27ce4ff89a90fed085e2a98216936728fc30b49838cb20c0419c48b58bea151c30c446188c21234257458388ca160a446c0ed0229222611a84b3095e027c0a68670910319444d947ad8a2e26f23c4c517170d190e23e85610c59087e11882270aa6087a2dfc1850b7d09c613882068c4f09a450445bf83020242123c30106760ce4334824689330314446431b96fa108214cc9ff03a616fc278423d8b7626a206dc657149e09940a581b505260ce414281110606079c10240c581b621740628299056a21e411e8825108209940da8293116a00b401989b1040a089c29082a4853308f441285290932223c14c804f047a209418d8bc30f5a21e218dc31b18a6189c06280db10ba0b9443d862701b621741728299009e08f44128945110209544f986eb12621e240e4820b047a190a3c4c0db10ba189c2ee80c50932223c151829d01ba1704443858f0f11220614c804f047a20945fd820e90f71ba44d047ad93622102313c62711211b3632b893a8c4f08f45e2882484b719f4366825a864f037408142998932223c14c88791786189c06280db10ba05ec19a86ed0d520c9c44380dd020d0c9e11e88250a52220443d8af30932223c06d885d018a189c14c88791786107c1938789910a1a2e21e85ec864f) (q (ReplayFast.packedGroup 6 0x233214bc2971099134e1ee808f07c2140c53784c703c50a5e65981e90a8a0f741d0808f07c2158c2bd84d30be60a5c474851d0a0629bc26381e30e92145446647498f7e2b540e0834f01822e4c46f42978a8a23342698783113613ac2f984cb03d20f741ef874911be2f94471836d092232d443482e5052e1d6265ac7bf07462b54140800f127a07040d780c1069a17423c1c4d30cc22ef446685f3011a02143a488df129e03340c447498ba611a43c18a1e89a7174c3a484d311d11d2647a8655170e17141ee83e10a3a140a269c8f5073219545c38b3b0c1a17241ef83e10c960b5c0f4808f011a13ac28884b7001e21a418a81d30bc209e41498bbd1886069426981130e921fbc4a282b70539003e56a81c1035e003c3824cb3905e2134476852904d206d41498cb3040d2a46092870491070e841d183df07320f842fc85f311062a4447a4cb387ba023c1f085cd05020a1428181e6996314940de8270995f18043288b86995b11f423b801c99571a2c1b94ca982b6082c0484a2d8baa174c47c45b5835e2b52151c17b00b228b214dc2a30b6a0a6a653c28f1375282e11f823703f506ae0ed81aa836306c42b58a0a994b17cc1114ca18aae3282623c82b106620ec41188370fba12441b680dd188d32862b5801c992b10fc1b94a438c9e18041e6c629079a18aa02bc05714851fa617587e89927003400b87028f6b0bec3da4c6198c20a4a1e2c5a1078a166a642c37508752da64378bb510c918de1428b68848318ec120863680fb01f43b44c81867a0cec13a89c2936724c44a889b298f7139c1e38366950f14dc5434c758c52190c23b855115f903ae20180ea899b13341004c678a1a17b262dc6950d42039a62cc91305ca21ba613c9a118b21ba260cc5f3116a271c30d854908be261a60bc46f02ea184e24886c88347056c15481a304960c5a2aecb41074e0e94309454f8aba153c5ae4c15832e007a606c6cf053d3026065801e980f21645928ad497e306bc0e0801e97df0b5c16c86490c1a12623acc4b70bba074c28884f30ebe1d6436c878f14bf278c4ff41ab851e131c0d58a5e9617041c36782a2945b28b40ff4a1783a6178402c8b0b03a6178402c86d90d9627fc15189fd03fe09ec0d4825904ae285a5f4c5d70e4a103a2bdc5650aa62d722a1c2190aa615ec2a14bcb8bb62f2a5edc2b3180d179629085e496771834304860b11051af623485d50be6186c3bd896f17761c9c1f885db09221e0438f84090f0a1d0c35e82230482279c0a483d9008212bc255809d075e19f438a83e882872cec0a14b65856e2d925b3c5d516cd222659f888897971244613435586820d524e6c3d713992ece2ed8ca0936717544d941cf8086073a3d5c3450f552e362f18c148533178414c4b7980822f2a24bc3d7092d2cce15a8b328f6f00f43db4ac387ae2b0a534c5d514d12a562ea8a948297195c0a543f7868a0fda5a8c80f16f12be60f4807494930ad457c49a798fe269a087c017021d19a61688a4886270c4c33446278aca189a4a4c655129105de15c81768f970ae45a840b384fa02ca3c5c2d30f95003e007878a8e5b0adc39648b58ba622d250fc50f143d2e2607d802e946712fc5194b8597862fa21dbc5fd076d2c9e1678b2686e301141b847ad8ab61eb2551c0cd15452d2e0618b4a96b3158c5ac4aa18cbe211a464c84d1541220e44188c8917323b445c4375809a0dd24dac8f5002626d20cfc19f03c907de083871d03ed170e36c85c296cf11c460c4acb8cb62672071c4b70bae0fc41b6835709e6038c2074a3d87e2175c25b850f06ae13543a8867b081d27de10c82ca93c328f431549c98ab218a24dbc0dd18111cb60e985130e5926d647a801d00361cca4cac6ed0665261605f89a301961cca4b1c8fd07f6241a492c4b70a1e134a44ac28d0eed1f0e28d8bf08f3331fc4c24373809a0dca2c2ca6d150a0242105c28903ba0c1c15440638b9e10ca018c05d041d00be5e2852913ee24ec32d8799005e329463d8c1718fa26546498031193e26d44d180630b0a0a1c05f82930f8606d4169884280c706ec06589250f8500c629481bd0062082c016852900c6020c05281e7098622544b149b588d217542f98bb2932b17cc3458c950922265406687c2932b26540d681bb018216124cacc390e7a2544237816f124a25e430e85d30a8a25b464f492585a22f6a3e1c803056a201a2c2c775056a30d229cc50f1595043e00c89c8805f00bc3cc893b0a522f142f68585088a033c32d810f0182007a087c0c1019a1ccc087876d186a1c0c0bd87450be61d6c2ed849105a611bc61c836d12f21cec2d58727084100be3cc893b0a522f14345802f1202316c5f787c30be605ec14085850a721dc407982ad0556077c16b837511f610c42ec8489170a1b22017c7991276196c4fb8529178a00bc48f88a70faa1614140817b0a72007c07982ad0556077c16b8375122e10c42ec8489017e2074235887f8d92169c2dc8af0805f2f1451d802f05ae283449d8bc512d203cc1408c7f0cb621fc29cc1bb15a900be2f985d50f3227dc294802f0f76225c140846902f6161429c870301e60ab40ef837511aa10c42ec820d89121b22017c02f0f1a24c42348281052606f40da8a1510a500be2f985d5127614a4017856f0bca083400780150032100c07983750876) (ReplayFast.packedGroup 6 0x1dda667c6070c5132b621f844101862aac65688a9113e227444b8807114e124423585f30baa30fc31d82d7021a25a2656caab088210fc656883d1216236c480881f123e0fc423585d505a6333c489851506ae2ed420485b70b25333e3c4885a995b147464a8cad1556110421f8cd3199e23dc40988ff092233560ba85f308de0b4c5168978999f02f40638ccf0e05334e28e85e9195a0a0463f84bf0a06162457189bd038a02f41a44cd191fe305e2f98c16999f10fc1408c7f017a031c0868a0312d2078416b8b410e6e1d143b685f10bae11ac2488c3f044532060ef8c950a42320261fc3f10f1a1e4c498869b187d1c265a78709160133360d681bb0eed332e0bd85af0b4a11a44aa863312f1068e0ef8281098e06b40d14cbf934632fc1494cad898e32b2664c9010bb623da52ac01914a9331e46d85db11a1331606080cf1681330e44f82b910652c8639985db0ed91f0e590891c837f17340ef81bf0f8532ce009801d19653306304860b003932fe01b8776997b247c2ee88749977247c2ec89169973247c2ed8908996f182c24e86448ad72d6440d40278776009c0a245578ad6155c45c4cb5887e17ba659c01b0ef132be009801b003a1cda5a9c5af0b4a2d4a600c601180132b60f085069953024444d8a84924316cc2d2892094a7294c650c5d90bba21c264bc8a90bba217a528ca510bba176c4364c8b8ffa17743f041bf8a3606fa640c5070a12173415680e909fd2b3e2d885a50a2a2b3a3acc75910b530de5c5876693d727ac2ec85db12092e4e3fe85d90fed2e4623489de912b225454587768a170dcc2854b8788ee11f457e4b5988ee11f445c45558aaa139a568c9070bbe24524dac6510c551f0e0ef8ad10f8511e623c847513692d3620185d095a30a345684b1b8026006c00e876c86cb0f8c2cf436386ca0d8c1d5801b003a0d22537c01b003a004c3ad4a6d86c615ac2744a6b8c560f3423a88b893970a244e54a5583c21e62523c67f01a6041a44ac28b112905ae2a8816a935b012402684368b0b226c3248647093e1604048424786022e4419c80a9048e172463f82a904861612123c301135a1924123842f191527be314862b0b0e154455d844f0c8927ae4f58918855f072416b82ae93d7177c48549c38bbe23da4e0c9170bc221d24d3c86b0bc223ea4b0c961134d26ee4dd882b0a1e20da4ddc5150a2223524bec17b12fa0cba4b0c5e112c1269e43885e3120925ee42885df10a925862ef886c81ef03dc21949298b5e1694523400f801e32b247ac00f195123c60078ca091db003c64b48e9801e32022c2c00f0b09036e00780da82bf003c0af45bf801e16fa0a5c00f02950646007819091cf003c4f748e3801e2d3217fc00f05fd237e0078b1a8027003c009401b801e006a12ec00f04b90076007801c919b003c5364245801e091244dc00f14d521a600789c2909b003c4e0482f801e24a212fc00f04bd1fbe00789a68f7f003c4f542f9801e0be2048c00f01211d6623b855913691d260078a790036004c1d58b408e0b00e420e454388ea11e445c44d383be28942f28521051213fc1ee44c5898a183c2a143e18c06181445c43df8cf207f21eecc3705590f6e5ac855f10b10ec6359811e874712bc1d884b08743246c1ccc8570c0e0c562b1862c85870a2415642a38a52245214bc49114a9023e1b68420811b0fc42488af0810b1c24111400f91da0f841ed8297001e226c330859f04da2132007c8ed052e0f6c1f0800f0a5232da007c31d11da0a5c1ed83e1010a23c432d85990a3a02340078868811b20bc47683e107b60a5c04288f10cb6166428e88e903a626ec466859f04aa143465788f517262584473808d11c617ac21f82a30fdd021641788ed0e0a21a4042865511ea0b0c04788e8858723b428e84d2811f0b945c9884d011e23342f9896111ce23b41ee83df011a2ed44718be511bd023e1d083a307320b4c6398811017e1efa046c49106da1d62042c705105e0c7414b808f010a0f6c1f0859f04ee23b443483e107b60a5c2cc88cd0a3a23a42cf831d12c2239c1d0808f011a0e8c1cc85eb062a23d418c85f30e92237c5da8bc305a631cc16188108e930f741ef8be50e92238a18ac08f011a0f7c1f0864b170e183418a488381a6109a382c88311da20bc5c9831d12c2239c14b808f010a0f6c1f088cd0a2a32cc28e8a6f0b3a072412a82770e0a2ed446f897b0fde01645fa87e2996725844738883109a32d4382c28107420e8c1cc82d30e0a20425c9c31d11da32cc294851d105e0acc434800f172623c2007c8ed052e023c04283db07c2196c2cf8277001e18a25c9c3a307420e644768cb30a5220bc159886905721fbc28e88cd109a32e41698b929973220c4b088e7196b2ed465a88de996723b41f083db052e166432a88f50cb623c42ce8cb9196620ba65cc5f305721fbc2f6897b087e237c47184690d7a176c2488329063e1b224b0c085052e0f6c1f088ed0a46167404785990cc232e413b895d0386258265cc8ed07c20f6c14b8523196f1674659c26910992f661728c269727030c40849bb87be0f8416b82e511ea19443254705817e032c4dd87049523074c14d42c3844206bc0e08a91058506de0db803304611fa613c87e88f7f06bc0e087048f072f6456a429791da0a5c473855f10991d2622087ef0e5a))) (q (ReplayFast.packedGroup 6 0xb942358175107210fc419849107e21b242d38af0810b030c02f8ba3087e0214046837705ca0acc0bf437790d621d443685f30baa33ba0bfc9af02fe334447b417f82ea11ac07088c51212236424883f112e62f6c364873b0e8e1cf42d385fb0bfa25bc37889310c7a0ccc4b3840881c3175406fc2d311e90236401817f103a205440682e503b1021664a843f010a0acc435880310da219424889730e761cf4393893119ce0db443881c50119021664a843f12b2021417280ed10d621b44328607092225cc39e8931109a023661e886e810b02342d380df11ee021451e40df8b4e05d423585d70d9212446088902811b26bc0ba808d1166237447b88cf09222f6c47d81c511f2145451e86e90dd61bbc4a2872712de26943a180e104462ecc4f181730962037c2db83770352135251ecb4f018a181c501cacb109d023605e80c7011a2b924d7c17510c221ac436886508d612441f884af0d921cec3a3873d0b4e17ec2fe872712de1bc44988ce70c7a0ccc204836d12cf0d4c5bf4959887e200c40a880d05ca12445ed8aab103123d64ac8766915b0a0c569488d8082010c14d44e180be21ca1e0c4e107820fb242ec1c10ee907662ea81d8838b14640e2484d8ab6196c3144405914a0acc4394273922a144c46b42538a0e140c0cb8ba8840b0a0c4b341d9892211a461f8ca4838b12fc5d585070022065c45640df853a0a7c06f81ce80a7014c0f98bc90539068e1af84d482b7214c1ab884881df25144b78a5e81db0b9416f885c81d333f447e40e3838a06cc3bb409d8dfe0e1202fc05f00c302f40638cfb0e65017e04e8b5517ae22941408b55013a038c023805f00c20324076842303be2134501815b11ea03a404881a304a503b605e809d16aa038c1ba80ef00c2017c0238281120e245466a877703b223d2071c09d0192038c064840481c702745aa837501de0c5c05e828101c603b4666820e81db239c13980ed0fde2232071c9150a4a143448789070922235c06380bd01c6034c076815f11ce0812071ca03135e07240718770840b072410281a5147a33fa543c62b0c522a1c5ac43178092012c0438089191a0b0c18b4cd591ae23f4682849896ab2e8c04e85ed19f23144291837501de03245aa889d1146228444b889f15aa069451e4b558186335c2488b5519aa23fc48888d908d625cc5d8873e96ab1ffc4098819102e2034678812d16a9335e48488d111ee240c66b881499f32e8c04e8ced8cb617aa61ec3f10bae0d5c2074b55902633c46734883859a2dc2157c72711060aba0afc92d06da30f2077c0ef02bd264663f8b40884703bc0af8b55017a031c1a5440599b2241c248828111fa030c40d817508d60fc4257873b0e4e25bc2118b0101a61264155840505ae329448d440585022644303829300320044263819919da17441658457080933b6077815f16aa0d2a675c56f0c7930be5ba8ceb065e33b419a4bf381de0dd40af4ba399f2334a5a3c48d168d09062b18230813b090404e80bd018e04344d78732888730bc1c2409d97e61104120844301f6341c2488ba311321ebc4518897113a0db449d83f119ce3154394872712ae17cc2ea84690d7a24c439d878f01392e8e248828118fe110405e80c3018e04344b489af05ae1dc45a087450be22e8a683c43f017a031c08689af0ed93416580836d0f261a6c6734d0191ce083a157c96f055d2fce0868bf299ff06b40dd877097e709044d78cd2855f1c9c4a584210b7216f431d82af09e52d6e1f785b916b610ea124c6390aea15c4561424188860904454883d1232092421f84411216236c48083f10a260db46808cff123e11a408689df0b1e280c2db871b03922fca680c441120228743ec8281017a031c5a08cfb9532216a124c91d0483110c07d824911321ebc41388a3114a10fc220889f112e227424883f106da1084394872712ae24c439d878f025a22844bf8c550be61754234809d0d7904b62eb8240813b12bc096809c983712dc1ab8c1b09a909262218cfb1a0209246818491018633fc35e891711b220741b6817508d61cac6734cff85022c9c1498499021a33fc0cf42498186092424c85ff05be340c2488b010f261a6c6738cf1174705d45d14d03887e0a0414980bd018e043467f876c99f733ec66d4d0185020a4c05e80c7019204343b88cff832e280a67dc2810886030c40d8cfb09220fc41498cd315e206cc67ec5d7121d33ee140890701de280c155824f03ca33e654c885684930a04149810d04912b963b68a9910a109265018197132109061ab84dc833f0a241618ae5055505a62f984910ece25e4491878502d205f43a1898707ca12aa0bfc81b0882204a0a0c289058a0aa4124819e813b090425784ab028202740bf4cf7864612ba67ac343068a22dc248842099e7156c3164cf190320db4406450b8ad22d82129c34f04a6142a677c491158305d41698ac093230a0463f8607017a031c5a0417382e62642676c259162133ae0b181710ce133a625783a308ba1bca673c49118653396006876c99c725bc3938343176622da402c81516022012670c9311431337e3388b1104ae0cca66ec9091602223a656c169095d00ee3d6855b06ce00ec51944438886077c0868a02888732b42218cdb819223f2221c407088633660778a0303c2334a66bc5f305a62ed2669c0bd018e) (q (ReplayFast.packedGroup 6 0x284460885719d2158c296895a81d30e8c04e846708b605ec15c833304b2095c4d08b3f0f9e04ac1e087dd115e125424884a50cca165c31c88c101d2243c56182490a2a0d5c297853106e21342457c615115e18ec2ff82d4915f1b8c2cb863b0fbb1e54312c67f154d165e22d85f10bf60c544228ac48783017c02c86150ab633cc3ee862f0b8a17c4303863b115e2be42cb80ab078102760bd82b90666096412b89a1167e1f3c09586150ec212bc25986950dc20b5446b85ff02f60ae419983e300b20f944578625118217fc31c856f07ca01643e7825904ae0f8c248825504920dc442b85630b3a1434487835716060272457c17b05720ccc12c82550ab615843eec2b902f6189651a87948ac31f3c31c856f0b3a145c46082491229009e15c86a70d521adc49886ed0266102c1978b7502ee009a1ddc3bb02890e8e02f85610ff20e8c280c02f0fb913f605a8bff14490e8e02f856105661f8414087f903d20e8c30a8293006e11240c587db01a2055c00c80b5017212242488969055a1fcc127843b03ca140427e82050ba217a43128af888930a04149844916951ebe51280d08ac3017c1b085610d0b28bc3ee45618ac21f6c1d1846b0cb630443fa87eb17c62c0c2a286eb0c522d3c30380c48ac3196c3d788af08fa15843174449835e1f7a1d1c2d705ca1f84140896905520a4c05a8197006e1de21b0c05f0ff100ae028802a837f12fc0df844880b7102c259810901362d0c1be83e900b61a1438c414388e20382004c1430012039c248899907460d8247ac6930d5522362ac8219045121fe22d865b0c55213653c84808f5f196c321862b0c5211dc2a88cb28f231d1c259469d8bfa123467b863a8ad32f7442d405f80be01822aac9a3017a031c39944d789821552133c559043227d4114826700e510e6294868a80bf032402f443382a6128a1b4c36918590d1e18d878081cb11a42ea87670f0a1d0c3b087810e3e0b943bd896f0f0e1bc44a2888d02fa03942e0858e86371d3438f84d70811018e3bd87870f0a25bc37887430c721a74198405f80be15a4029405f80be0d1c029405f80be0b9418d8053134602f4063834b01861d140ab848909221db421f8063087210cc14980491905039614e80e5053d1d8624a8cac8d430ccc34ec4b3046e05ca0bec17d0666027c25945699346103605e80c70ee10d1e4d180bd068d0c6e02989a319a5039631e840d0b72039431c86a1047e1a520dcc1b90ad20c6c5ac84c1137118f61ec83d70c790c6e2928c3a80bf014c02f883f1256031c31b41d9900602fc63041c58f261e4434d86930a260db418d417594c618ea093c77b0c3503be2e98c1881d70b1409382ca81bf05d4169832e811b05d423780de80a70324029408587660712029c0eb00be217c04680eb113a03bc4538053113e076444b405381d6227407788a70baa11a402980850bd631442f68c4f112e0dd4286852311421a74244843300c60fbc14981a518351a762348a5b16061e32077c0530c2a03ac04280ee86ef210c54c8347818e1dca077cc550bd503ae029808501de20c4075846b19da20ec2ea82d315061e042f6852310562ec441a415788d605d443f40e587e20fd407240ef80a60214075817502ae0b941598ced01de23fc169846f065e1ba4375894512a22a0c4ed8a2d13fe0d1c47d40ef85660b940ba80fb08d6038446287d30d3a13ac0778489092a124448483f911b20dd448884330bae0d5c1bb83ef183a1022077c2e5056603bc39d897282af03ac029808500be21ac67688750be60b4c2f6852316d1049e0ab81268a1706643ba40eb810a030c28584890922205407588011532031c3a2450b8186204c28582e500a60214676881d08d2175452d878d12a21d9c4008bc305060a4c05e80c7035e1d1237fc90d176a235234ecc51122d16de56588548b532b2c4294291852204944fb801a8a17017c0618802865317cc194831f18bd0ca62f98a5b0d921e341948b8e89c3196c63a862a80a7014c45244ab89660254097440583a62a5a029c053107105ce04f825a80a712ac0ba805f080a138417288c111fa142c48780e900a612442d485b717ed014e28580e9121e12ac02f8405010a138407d88fd08d6014c3758b0311ad014e48388fd05ca05d43e788c111d605cc19982570b6e122424a8cdf0d221a741b888d70a2a33841ab86d10dfe014c1c2469d8df2074c28884b706ee1b4436a8ce10d262d8a2dbc25708d60b940ba89730d921cec39e85b90bf617f44b780ef126218f4204835d097516a624889728a1712ac02f840509c20b9447e846b02ea038448d85a90dd624c442b81c319a6142c20545a9969e126442b8607038615a467980c719a6130c63d450b86a2142a255c0c310350dee0e1885686ef12dc28881d3083e27fc548827d01a6039421c869d06d62f24279894d034706a40d14223813612ca0e2c7610a9905fe0e9892c810b0324042417384b205c419940858186017c042885f104e227440388a5087e325444f889702e616a42eb88a1038a228c0e9836d0a26339c60184f282e70234248846b0f5e224c44c8c3f162e2b84111863d0e361c9438f88790e4e1b2c39f828319ce279c2558173052604fc1f2837906f606945058c2a811b0bac43c82830526210c0e080bd035e1dca042c0c300be021441188310ffe) (ReplayFast.packedGroup 6 0x1d409786e90dda25bc3548b45044a02a40c7808b155a09da097c05f005617fc0bd89a106660954111812f007e08943ca867f0db204240f987e8844b2ab431c856f0c762114124865b10aa147464d422391060894302860315760dfa100c809017e032c19f405588b6196c02a417d81962d0208fcc69012f1ffc4108ca7017e2cba012c17b004a047c04b862702f9047e37686ef0d521d0c111810880571ffc410865b1596158c31786050c0611f41e84025805603140bd85fd163e00943d1879b1532014605f80cb0079009601580c502f617f458f8333134217fc3648491092a0f5c028873b0e8e1cf44a2896f0cfe24c431c81090206102c11b8025068219c434f811f04b6299c097c12f0c0a180c55d85a6823f034c14a828115aa220c07382ad006e02bc55c81970bae1cda028c02b018a05ec2fe8b1f066617fc364849507ae01440f481cf023e31720e7c9a315aa31bc01b8b6c80a305ec259802b018a17f419985ff0d9212541eb827f00a2208c08fc25b046e08cc31c89350fd101460bd85fd163e0ccc2ff86c9092a12341eb861504ae199434a87190ec61acc0e786050c062aec2d382791666035408f8c1100a205ec2ff86c904020e341ca88bb07d215345f141cf892a0f5c0bd833304ae1a543598b1f091a04bc13c8b3301aa047c0e7805180a2042435289450db625bc59e427f82f617f458f8333134217fc3648491092a12341eb82951656220c12b8cdf0d2a1a7c35982250c0a180c55d83af01ce286c35286a712de24c42058b43068203a41ac827e875f2b5401b80af07ea03441d781af18ca2aac51385d71742143460d8702875f071c007837e84ff1a7c2488495091a0f5c2ff80e7023e19ac50d827f0d4a1a9c36d896f12620b045a18248844b2b5414082250032065c0ce8799055a174432d842b0bd5089601b8acb038d080613c849507ae17fc53386d10da61b744d2878f058209241d683af076632bc2eb851109b1073e100822502f60ccc0978b1f092a12341eb825719be1a5434886b3023e073a112cacb1089073e37c8279092212541eb85ff044a073c33586d10daa1b4c36e86930f1e0b0412484bd07ca0dbc2798511182216a22fec5ff0d92125437787430bf5169e4018b8706ff196c317402b82f6169c16a85fd0056027c04c837e8c4f2f1c08445fd8c0e2b2c3d142d5892a1d84364873d04e724c4298402b8b4e0a0c30382bb0bfa00ac4d18bdd052600dc38880b70172318c1658c13040900ae0bd802b0e761d1c39e894512de19fc4988109081614c41a08272805705ec59f84b30bf62684015820084e7009431c823704e500ae30a82570cca1a5434887190dc20b5460885a9161a0fa41c68b43075e0ed438d87250056251411245fd8b4e0a0c3038ad5062e00dc2fe89a312562d0405a80b701720b0c16582050a7e2f7a2fecad5006e189c39d87470e7a25bc37889310c7a268429886390bfa08dc12d462795aa00dc303817b167e17ec4d082010bfb0aec30a82570d2a1b8416a812b01a2006405a8aab033d17ee2598b470dd21bac376896f12621aa40dc403f808200fc0218b0a8b4f05ec255c33307331ba437586ed0dde25bc49886a90e861d842598399013604221ccc4b3168e06e2139c63d044a1a420dccb450c7a04242058b43068206e2112c12f00b608065658820825f2b2c41f405b97922d92013c3a300b60b5c17282df004e0ae443984991072318c14080b7197d009e02d82df004e116c1cc849880ab18ac3038224804f0e8c0bd87cf00b60b9c17482df05ca0b5c47588730932215c53e860718c60c5408b845316b2120440d83ad18de20e4013812f00aa1a9c35486b70e7e12aa097c6650cfa1c6434383e9025e1e42013c8eb02f62a9c1008321004d04be33f86bb179a01a4097420180b22a9c58686ab121e19e43c482730401016e1d1805b0b2f0ad415c857390e6158641c82810a5b24ac42b409d97ba20e202dc09d103611ac1d187cf11d605ec29687950f1a1e4c378867f12621d0c199810908161d84259817d004a2d0c1be83e900b61c5412b867c8a5b027440d846b07461f3c46088eb02f614b437586ed0dde24c43548743081604245a387610966026c5a181b88a5b027440d846b07461f3c475817b066614b43a3873d0cfe24c408480970a621b2431c8495046e096c02c88d68a63169c51f452d903605ec23584b30a5a0f9446b452d82f611ac25983e302fa1d844b98b47163e1264141833310ae158c3e788c111d603a4296892b107114b612a87cf118223ac12b8b0d1856158448741b986fa03a204ec3a3013a06e415a80bf10e60a0465f41b9813a06e422d8857078306d418a862707c106e604e83c10f1a24c40dc88d68783235c04e83c10a5a1cf21e0c3a30f9e02740f483c10dd614b649881b990ae06e450a890e878305ec46084b307ca18f409586150782268204ec09d10710c6e18d8b4904b50f063b086a1063618e204ec09d11ad0c6e2ff85fb0bfa0b543718712813b0e8c04e86250e8d02761d1809d0dda1aa455388d6827b0ebc1d9831a81d30fa438b87150de619f42fd8572813b0e8c0bd82b90f9e04ac02f89a10666095412b8259013a116c23380e9027a230442b8ac30ac60c54296860511c6250a09ecb3f0c2a12c41f487170e2a1b7c33e82d5027a0aec57c818f0106))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac1948009018a009623485d50ece1dec4b785f305be18e424687850e86266c3c0871f0db6163c20585c106a62794124823b0a6612ea004c1a50dc90006318831d080e0094000805f0ff6002401e811f050e0a0c14280c5003e009c065881c823f18c418e8407004a000402f8009007a1fec08f80c5004e07de40e81f710b1047e318831d080e0094000811f10762f7442c411f8c620c7402f8407004a0024000803d0ff6047c0628027103a2acc42c41f7964a0a4a09ec293017e00dc0d7855c823f18c418e8407004a0004141811f08d6207405f8293006e007c6538858823f18c418e8407004a000402f87fb007a05ec46c885905062b4c4888b030d4e283a08ec037182900f63fd831d18fa0ae4140883b12562162000c631063a101c004805f000200f428085f3013a1fac1598bb50fc21fd45db87de81cf1fd456987de807b000423485f30baa18c418e84070012017c002c2b5057205ec07f81f306520a041eb8495000a026c30d877b0f0e1e043c2896f0de219fc38f87430c720cc455c84b3046e027c01e80e18082316a04dc2d3023e2f0a002c2b5057203fc16b82df09320394002403d800e22fc0804007805e20aa002c02f10410006318831d080e0384318831d080e002400082df09320ba417282d708d205ec003844d09661244002809f0136266c01e80e5109100f64248283052600dc0e181af007a042435386ab126226cc33c84cd08150016226849105be126414182e505ae0014072882110a220fc5428c7f0556082c50680f3105e1c440dd805d0a523402072c28317ba0a4c4198823006e06bc15580f30e5d00160bd82df09320a0c17282d708d217cc2ea8005107e0aac15480d30392212402c810703ee1a9c1908b8e800b0b7c24c828308d217cc14981af000a0d1410082d313bd00f616b8c5916fa1cda002c2df09320a0c14981af038600dc0bd8b3f05d20b9c16b8005055602d401e813d0e6d001e14184690be6175439d87470e7a25bc33f893112a22cdc5ab8ab90ece185c1698293006e2dbc5208a711436102c12d80e70772151c339400585ca20fc16f849905ca1ea443388610f4e05ec14182e905ce0b5c318813d18b2148c5d3895d0e96171401c8b41016e231a000c631063a101c07085d5011a11a42f9817b12aa1b2416783d7092a12641418293006e2dbc12d827f000a025c097800100b61d1c09d867f04ae2c5408e400597ba268c5b6400188d205ec25985d5011a17cc13f80370d92123424a83d7025e039409d8257027a000400280070f461e6c0d780bf0f6d09fe42281af0401096e4298ca718c907e62f985a10b4615bc2a281f90c7109364af89e280ab05ec39d8747128a25bc378867f02762f3412c825700a906e6653895d019602fc1a740e58dda1aa437589310dd225bc0bd812f03710386012805f0ff6038416b82e50fc20a044b482a9013a1af43f980f30f062b540cb8b4a813b0b4c04e87da81c3017c01287fb0baa02343ed84490fc2039404ecbc3049a1f7a031c40301e610d2004c02500be002403182d705ca0b7c192831f0ff20ae447588c10f9e246c4398499107217cc23485d501fe25e41408767120e18d43bd87810f0a2a141548a0d0416252c38f8743105e07240ef8895157212cc049891500422c4433586f9097a13dc278837906dd018e1b0817b057223ac3e7891b0be611a42ea86c9092a02740318498813b027442b4063859e018c3b3400980be009400480e105be215c5ee8498849b329c5a540e18ff205ec48d85f308d2255407082cf044908ce119881a83f3271430b400980be00940fc87f9107205ec3e782e705d20b94126891b0baa0b4c5418a950f0223ac46086eb0d4e1cf438f8c2f16462f345d28a1b0dee1a7c09e8008849b0b7c112c81b10ae08cc24c411d8baa11a42f986910d6204f439d873d1262254455c8617023a15242a383b7130d04f633287190baa11a42f98b47096604f44c383e90a8e0d5c1a38616827b17542a4813d14b907e602f80250cc61fe40bd883903f211ac070891a83f305ec3e782250dd21bac37686ef12de24c44a886c50e8618f45a388c1123617cc23485d50c72185c55c84b30ade14bc2a283e30766167c2cc83970e26152c12a850d0ed22d7c5c181f90aee073400542259036268411288570467329c4a142259786246a111c0c500570a043038c6300560b120abca7f079e0f0c126895a804f11ac16f817b0732288a012c3a300be009c01282b5057207cc1408ad5006e088c09580d1016a25a415682d7049e055c24484910032089455581e4844b31bc4a0885106ea10c2111c2b50572073a0f9cb891045073e598818f839e3172015c0b70055016e377874302f60b542fd40558c7a2d9402d85bb05e10096013805f004a0b5c17282df018a181c1418c63058a015409580b70056034457d883e80ab0a0c30382c518c602dc015883f15122e7a015cad5062e00dc0cc8b40804b009c1d1805f004a11ac02a812f145e00aa097c17b02f20964354899480ab017c1d18027004a1174233846b08b605ec30a80550bfe04bc0f489a3039e080462e8279166600fc06c80d5031e1ba44a286db12de1fa431e86390c7608fc124869507620b020c7c17b007e2684199818f0f2a1e4c36c87430fd22cfc119825a831f18f418d412f8bfe0aec0bd861500be) (q (ReplayFast.packedGroup 6 0x204c0468ac115aa0b5c24881c1035e25a466b80f30ee110162f68bc1054505c66538aa282d309640b840e78c22007202bc2e70a260db426d80570ae211b40b4405786da136c1e085710d32015c5148b22813b12dc2e189fe80bf1e543c686f112a22c8c5f58b7501dd014e07380c9013a039c0298631063a21ac2ee805e81cf02743f887df1532321a029c09d01ce336c04e80e700a60324318831d1062101425d88fa80a7039c5d180e703d20274318831d097a014c06488fb199210fc21144bd8c620c7425dc5d900bd12ae5f8885888cf174c28884b709aa1d3c30d40e7813a1fc406780c10ef216d43ef4045808a010c279409d8c6200042ec85dd013a1fe43e1891519b221ca04ec0010bba18c404e8467155612aa04ec0010bba176c3188467095614742f68d0305021fec3f5809d08d22d4c3c0871f1242039a255cb9313d610fc5f944958d6e04ca0cac279128a1b6c4b787e913ca18e411f8533032a15dc35f876a88cf322c4398a5314a210fc628445d88ba206a231c2b5181a0cc222ec8391346250a111c631063a0b5c16f822281db0b5c17280ed18c60a0c30386e5058a00dc05b850a8893004c00e8b40888729f442b4431827a21420ecc83f1006076454c80bf10b910166408bc0832b09e42ff81950fd10fd625f8b4d01c5099e4fa803304cd0f6e10a80ea87870adc1e143b18a1e0ec21d1c60107450e562f083948323197c0c841698bb605a21e7cca1188d0f0e28a8a168783117c491412f857204ba0dfc51b037d0ede2d98b5a8763175c60d43af8c0e2a1a1d1c65113dd0e662ed8c16810b0f4c0424267873e099a0e2c5df0389057e2ef815e872f0b7c38441a38bae068a1cac51108090e362ed8ce682ff178c0bf428b851629521bfc65911d107ce5cd81f2807f177c01f43798bbe24b21b7c60113690d9e16989288363130c0d8436189960f6a1a9c5630af50d1e2ad854e868b0a0431b40f5809203d4048417182e20cd2198c16d02050ca6167822585a60892190c527037a14ea18dc563199d0c664d58a1e804f0a0452a802709f22bfa178cba514022c7a176c2550b350b562a4854716fd002e0058c48858321240dc80bf19250a5640a885103722e9c05f8ce4823f070c08f42918f52200c0dc883e8467110c56641d782da08cc02a41cb903a02fc0e54195857a06540eb427f90a6092656a81c1035e3192120c2910c1e006a11dc803017e2e7a119c6ad0205050e0b6814284272dc4102c853194e3262100c95300a907e60cb8744836f0a0415680b5197d06ce506889482770a0415c852d107104e605f879881d303ac22b82ca8103215c0e081af0eed01ce2ea84711716015202dc549092d01562ea82d30ce900fe1f8808e807b118c30d4027840a1b9405c8037069900966668838804300840da81ad03761c42010c821038206bc397400983921fa2002c1b313ad00060108001000a0024012891b034a20e440d88570ac609a41e0813904610086010817b001208cc012803d08d6009c12a84aa804f008418e863100be00040028009004a00f4013812b080e246c0d284991072215c30383150ac631bc0db8231045203441e78073042602dc040831918c500f615a8572804b18c418e84070002001411980090042017c0fc891b02f6009422d803d15f2062c09a89d5034a04ec12a824110ad00f600082330012008418e863100be07e411d8025825e05ec3e7803d05aa016c08489a10d4a1a9c354896f12621cfc31e869d0a62102c25984af06822d0c074885704920d5c48a8789121d00860128009800a00040d2831d0c62017c00480c5004200fc02a820105260a1c142827f019628bc397427f807e0c74318805f000a0024062802100aa009c1008a2f0ffd080601380b19076207405f89a30395015634287fa807f008400081a5007e0ad456a81f2807f008418e863100be1402010c00904fe02c414a80c5004e05ec11980050002069414985c90b9e0a1c1428c6104022ccc524803f00aa034c0e5802101960d2c3b6843b091221fc257402182f600fc02a8b3f025e0014000831d0c62017c203818b01a22be4010845b14ce00f459c86d68397302440e40b184fe002406282330002069418e863100be0a543f082790fce1e5c2ff8293050e0a145a587790fb600841668b4f0e121ba44a286db12de0a744ee82bf05da072c05889e8852b2b5c000427f8002069418e863100be0ae41598ad50fc100260048000846708cc000423b88d6077211bc743167d08ce16f820b801212620fcc2b90ff107d63fd82b9005e20ea08fc55f0a4613a45048231006b00d41b340299286206a002c001000a00a408f41dd8466215a01ec12f03ea016c09d4029834a17cc01e40058c62185418e80050cc6000408f85d508d20ca415a88730502125407f8907057220e447587cf118205ec2f9809b0ece2a543c086eb0d4e1cf43c6871f0966102c1f18b43005207741988255013e07e412482098a3e0a8a0eec2b905ae0b7c17382a905562a140ee80d3105e040404988bf0411047e0028025863a18c41b040058be600040d28005004a00f601e8c7312a900f616f86e50931009623485d5000218c418e805f0f2e1f9c04e87670ef625bc3f58009018a0b7c0128a5a800b11a42f985d5063a18c402f800508d21754000831d0c62017c3cb87e7013a) (ReplayFast.packedGroup 6 0x2c003815f1076268c047415f8016236402989090c6232e415c805902be21d417280dd04f60a5c11e415f8016001c02980fb05020a4c06080cf182a2bfa047c0c1019e007a005c0070016023c0af84391069057e003808f07f610f446980530c620ae402c807310de31642ee815f05a60922047c1e1011e07e45e1408f9206014c24885db0c620c740478c59193e309a047c90300a6001c0f0883511a6023c124c0cd102d023e24885db01ae30e44a085ab0e762434393808e8467121c4d441e19206234c2f98053057201640f082d310a6092413d886e83c3234c02980590572240c2ed85f302f6124413d8c2710de0b5c4b480d3020e1aa439f8853061e0922005c00b059e12640f081f98506026a0f0c00b000e014c0f081f901f6015a0fec705184507e616985f303ea07ae06682b91006203402c827a83c3001c318807300160b3c24c828900a6001c07d8042839b122c22f872a80b712c43a0838680870b4c56a80cd01821e6406781f88017001c02980fb0086002c02bc43d00b6171a005c0430016001c029805702e318c452888331046124415a8bd8813b03745e5405780a6015c02f8b890c6229440fb81f480bf0b940b840579712174c06b809d10d9010e00580070182008456a400b8ba6001c02982b90016010c43282e5011a0732021c0070c6201cc2e988d101ae0732005c05700a60ae400380590086002c21e83fb00be05c417285dd02bf05ec6138a6317d9017e15c85d300be0276172808c80bf01642e985f310ce21843d3809d1581002e02c82b90be6057c0f5805f0352069c0f0800a83d722dc13d886080bf016428a82b90be6017c0f0c27b02e30334401415f8a2a016415c85d302e2057c0d481a701ae002e3188a5110da23843e2800a82e3035c45b415f8ba6017c06bc5f319dd017e3188a5110da23843e2805e8087010c003863100e50276531809c80e710f40b8805b98a20dd2021c057000e010c02980fb0502033c06080cd15fe1d140f088188087174c2f9804319de22da021c0530ba617cc56b804307ae2b02021c16d0a2a016415c805b01a60274083804307be1aaa02dc28112d20ab416b81c9065e24e40fe405780a60ae42e985f3000e03ec27585d906ea057c2e3805711561ee443288d105ca037454886d1128a1b4c4a886e90f1e186445a817716ea016c52d405780a6144425b85d90ba6035c0f5807303ea1cb43d3805683d701642888343068208cc43040d787b20f5c4708c8f10cd01ce03985d90be607ac39687a701ad07ae03981a7035205b42ec82b90ba621b43e282e50786074c622832f0f0e15242a386e90b062514386829d04fa19aa039c16d00b20ae40f5886710c21e9c039886c83d70b944fe8939065d02760b682b90ba617cc5f68a45020e09643538951013a18620afc053000e2b5c0af40d786da069c0d482b90ba605b40f58619116a160c26785490e1a0fdc26e866b01ae10920f5c77b0f0e252c37881eb06f1057e27583750be6174c318817102be23442488ac1039b03344064171887a0fec5f28aeb073a113c1b4415f80b217cc28885d90572174c0e6817103ea0db40bd849109b60f0451c8c2712f215c4236815f04b21a641a084dd19e9057e020804302bd015e2ec82b900ae07de2488c2683eb033440a41718a2207342f98171068211bc23341cd87b2136c470417182da144425b85d9057205c402288f5168905c615c85d302e2034c587808c82e3016428882b90ba605b451c810717da096435389a512a2249404ec8b50b06152434c407386da016428884b7057205b451c825704b201cc2328473013a1a943608bcd020e07f40e68b78813b17644a5896f09de15c424b869914b501ce0b680590572174c2f984670ece0d6c3bd878712961bc433f8379185e041c0e68b12800f027402980fb02e217642ee8405088a001c47d807310d5001e2ee85d9000e245c43a80738a3a077c2f2828103e9001e2ee85d901f6001c486886f005e134c5e18cca800f17742d985af03d2001c4328b8906ae332c039809b1006032c1a240078b6616940f480fb0502026c2348ccb186e0d5c00341f587ba289427f4171813a014c07d800111fe23e401785d302e221ac172808d1026213c0da83b682e30004638409d813a17740b8886b0846213a0b8c5dd00a603ec0b88911107621d446c81f505022c340fb41718bba014c18e817110de208c43281f319962c34167883f093208ee653823a82e316cc2d2828102e220d4415809b06ae11a461b4171857205c466582d304fd05c615c817105aa332c1698bc318e6203465381c115490b561ab82d50e4224dc56b8ace85ab16cc2d2840e82e321242d78469176a24846398721034a24dc567409d80a600043e088dd1166233c47f88f9106201642e982b9109e108c43582e5011a204c04e82d50352069c0b8800b85ca05ec2e98bed184e311406a848d00150b5602c88ff0572213c2e982e5011a204c28a88b311ba1f0402f8171859e05c4442405f85ca05ec15c85d30be6017c6138c45147218e424682d4876f0a4c1428aa284f70b9406e887c813b0b940bd8001119e145415c85d30be6016445988dd0f8213ac1e1872d03a60dd4383875f0f2a23dc585839514b615d406980d50ae212341db89cd013a0e2413d83548847014c41882b911f223fc2e985f3177e))) (q (ReplayFast.packedGroup 6 0x233a013c0270c0e196c015c6290c56154423a8aba804f03ec318831d004e2944000883111ee21ac467872d11f611144144027850600ac56a8309062e2bfc07c8197033e009c56e4009800e088c0764007800e027404d841f00ae21cc2ee82e500a60ad448d8009065217cc000896301ce1ba44a2896f14b618e4244856f01de16b414f829d01a607240aa8c8481df001c02b887305ca246c2f985dd00120ca402982b501ce1ba44b7863914b61bac4a884cb11d623044e387670a5e0ef4225854a81cf2684029409d8012001c02b88731072215c02982e5056a246c19488ad093209e443d800700ae21cc172891b0be617744b786390ade251402982b5001227fc14e8915039212fc28b85048137001c02b887305ca014c15a891b06520274483408d819e03043bb4057801231b4046800700ae126446b883901360296066881a8137014c16f8059057205b46078a22811b001c48d805709320b3c16f805310720ae42f9895511f9015e003883900ae0aec02982b9000e246c46b82251651015e02b800905ae001c42b80cf018229f43bb81b101ce2a2202bc007001223f400085d9122a1e2442b4009800e246c029890f0ba6002443982b50119002602b8007001223f4003802e80af001c48d890f0ba6014c41c82b900ae21cc046c2e50bba0234000805f9036033447e4057800e235c02988390572246c02b849905be0b3c5944057800e014c48d890f1072235c15c85d300ae02340ee40578512014c41c88eb0f9e230402b82d303b9015e17382e905ae016428a82b902f6015c37586ed12a21aa436280ef04b22c6202bc2e705d20ae459180ef0c4a1e1a027c02f11f9010e15a8873005f0a040608cbe801307a431880010bb21f0c140891518ee077c28f800901e609840128206801307a463b81df0a3e03cc07a80250149001e0298631000e0024021804f093200bc02f8631063a2ff421c81bf11fe32ec000402f85be03ec4848cdd0f2a1bc40178b9713422c9c43a404f8c62013c02b805f997a000421c88fe80af149c2f684d300ad013e07d8631063a32e4484804f10ea31f417280dd052e0c840e4829a809f18c465c800111fe1f5407d817080870024003805301f618c441d804f0086126402f8cbd000223fc2e383750f12216202fc2df11b20ae40bd8b270d2d015e3188cbb000223fc21e8056809f014c15c8009000e2424021849919ba0b7c5cb879510ea1bc459389a0808722b442c4009800e014c0a18043009e12645e181cd08722e2416f80fb0c6229444d08c270dd212444a2886d00120c82027c1cd1712149c0f4817b17fa06f4141809b12da15142ca820f009e042435386a912a21bb430e89a108de017a0e6c0fb0c620c7421c831702e3043c06bc5270bda06f420c80cf01820d3c2724043800e010c1fc405787f626b4144837512ea2f9457580b5089e184461687050ba2130c1a440438286001c029843d06e6010c24c82cf00ae057c0b880d70a3212fc129841909c9035e3188a51059e0b7c4d08c270dd212444a2886d16e6241202bc2df00ae20cc1cc8b3080af0b3c16f837300ae146425f85030a0e15bc02581f305720b7c31889a10dd225bc5808805050210c202bc2b9059e0b7c31889eb1342309c37684910d522a9c4684043887a0dcc02181cd01f6015c06b83ce839b146425f850304a62eac27184e508260a3c0e640d78086015c21e863114a2057c2f980d70922309c16981ea81af10f4021805702be148c06b82d303e9035e3e2817b13421ba437586ef12a21d0c0fc829480af10f43188a5100ae0dcc17282e905ce208c43288610f4e21b4141805902f6035c4388519097e140c1298ae3082613940e6c5350ba218441b140d789220db428981cd00b6136c1f283e71315010e21e83730086146425f85030ade035a0f9c5f302da0b4c0f9832f0dd21bac4b7895106ce18e206bc43d01ae0334456880081af035c456885081af17cc2488bbb131230e2021c0cd01ae10f431889eb051203ec0bd82130ffe205402182b903ed084e16981f3065e1ba437586ed0dde25443548743168a07e62f9863113d625bc31c8a5b05a611bc6718ca50c3a12cc48288d10a5e15d44e641f3863a0e6466140d7887a132c109817b05ae18c44f5828903e6035c2d581f9105620cc41b849106da2cb461c41f982f60b5c31889eb12d222b434080d310aa214402c8513020e12441b682af0d49035e16980d7150620cc468878700b2291c4b441f38c6227ac18e82b919860aac415883709220db406986771871078606e89450e4e08ca0afc31d056a07ca0a1c00700a603ec0a1815f064206f40bd81c918e600bc0f0849905be0cbc37489450fd231b443541e1837a1b920afc15f1786000407d802f1995057e00081e917120a0c04d8cca8287001c029814309320b7c167815f119e20c40bd82b90d2d057e00085b30be62e420a1c1e102be0c7400085d50bb217740a1887103e6023428c8290828700042d985f3051207e40a18b7083f30ae404d8b9083c3057c17280010bb207844388789107d07862f980010c6607840fc82d316e107e6665800083c3175418f832508d225e20afc8ad109d023e352810280af17cc59b879302f608da005c3d307aa016a003c05301f6001c047800b02be015a0bac96f128a17fc0ba89dc82bf2b5406084aa811f) (q (ReplayFast.packedGroup 6 0x1ac02e80ad0196062a04fc05109320b6416e82db059e00c4304860b0be2175402a887315fa219c3d383ad02f611a430d87870f0a1bc43a18335096609541f1809f0cfa1c541f4883f0caa2ed42b2886f0a46168a073c3d518662382018c05109320b6c16e82d90062000443b82810fb212642fc82cf00bf175430a817b08d2186c4bc87810f0a1c7c3a180e712160fc402f40e788d223cc3eb85d5083e236c4cd86650e72290424d405f9442207c09e885a8063014424c82d905ba0b6c16b805f0061039632a8a9280df1954036c9690c9210bc2f5405f85ae17e416785d502f611a44bc84890caa1922018c499059e175400087cf11d600c440d816d170211c43c387810f0a1aec38f8743026604c4538811b00be12cc24d80950f8d00c643982810fa223ac3e788c1093217e416785d502f611a44bc861b09121dec3c387810c92193439386f10cfe1c7c55c858b0b1216442bf85810afa00c441c82b916462f3433888570cd6064c4ad81e500de01b4158877701e20242018c915050200c4155890715a2034c1f8842506da235a018c2810fa206cc65481bb0061014616b805107ae05ec072880f05a6017a072c00111e618343de839307220e2c03d807900ee0a0c5f0884b151205f203ac45502b10146000805105a601d4306885b103e038e65380b3819602fc399407580a201d414182d7058e02dc169880105ae2a243a281c118e501d616b805101662a245f082d300ea11a406588ad04b61c0c5828aa681670a0c16b82c5016620fc071819915a9038e5f080e281670a0c16b8051058e048c5f08117058a0b4c191831f05c20b8c07280e30f46005c0c981a10122024c34888450f460a0c03a85d107de163c38d8725016619fc5e6866681cb0a0c5f082c50436038e0658710813322dc3e2898680a305ec0284055856a057c43940518baa0b5c000805108e2026415a82b901c60154072878080ab11c42ea80550be2231c08b81310d72039638f8a7101c9038e42d809b90ae2f14410409985ae014404c86eb013608d419a409b8046014204cc4710d6e25440988055022e17c4463402388e2008c19a86eb1262254429880548047026c020847101c61e1c3c0867f0d761c7c08481330816026401183ba81c7026c020847100aa187429887250cfe1aec08481330132008c1df81448137075c2dc8b6680a3014415c807598d6025a028c051046a0cd4031ca950dd50146028814d00bf2a5439e83c880a3000463580970576017c03182f30f461e6c653805080c7018c5a28a950d4d018e635809700be1a5433e87350e2a017c0008469152a1a9c39e8103141e113425980dd09360e3c1f4405f8f9628040bb405b92a200f449885d50c3618745348b570bea0ee4337403d8baa17dc01e4057966e17cc4774035879600d2029c7a10ffe20940dc88208087158c42b403b850204e2017c4c31989009e54c88548033154455d4009803213f2003c28115fe022c12780f912d10006021800911ae1f3c460800700a605ec02d803b00020fec017887305ca1774013890f014a06f402b84990bfe09e41668b1f0dd21bbc4a286db12de05d43a187e9057a0afc31d86390472045c2448533139a1164259856708b610644ec40578c0e33cc2a1841b09ad009e004803b000200bc43981e900b6235c47587cf1182014c02b8499014a1774172817b059a2c7c37486ed0dde1c043a18461004d015e000803b000e002430380a50256215c0da831504ce150a000c03b001223f402f8000807700ec00480a500a6001c004803b02f6016c41c88d710ae015c24c8a9f163d015e3038283062a11d42a1847b04320304075403b8012016c003804311ae185402980fb0c6223f422380010b6617642ee891510e60a0402b890f0ab61eb401d8a33073a0f1c07183f500c6181c219807480af20e40bd835700ad009e2ff896f0c7218ec4a281950fd22774287857509da15c40ea80d5004d017e2ec85dd122a21cc0ef81b68087026c02184990c6200243e1890700020e5c02f409b8012016e2cb80528087010c0048053120e18c43e180070c0e016c000817b092223f4679845b0a8612bc3a386f101360ccc12a88570386223204dc2d705ca110c439405b8012014c15a82b9000221cc02788388087016c00489070c621f0c00088fd0922014c021802f10e60b9406e8297135209345c6405b80a6002431887c3013620e415c890700b612641cb80a480b70024003805302f6241c31887c30136185442b83a10ac6150c2628491121e235c41c851500b21f4448a852b0e5a0db426d887300b615bc1f1859d14fa0c2412f409b8012000447e4027939a0d541c04009801228bc00340098012001c013809b1062196c493409b8002176455588368013001c32d8027124e0024003805301da1264077865b0572039c42788471596114430187a508fa026c40940e78572000417885d91556039c0a1ca99174103be46780010bb22aac46a40ed8c0e2b2c42780010c0e2b2c2ec80e79556215204ec5dd02e9026e56c8b4e80af2bbc5f440278012001c02980270932015c2ff865b013620cc2ed817b09221b2422d8b348137033415c809b10020e5c428409b8cb617ac20b884680af03ec02b84450bfe18c441489eb000220c447b88fb057201642488b01172e21f40e28c4b10d5015e3188cc70002) (ReplayFast.packedGroup 6 0x8e0008011123a05ec0078a2f065e018c48f40118046004402a82b901622f1432a80d50eae25fc41588370a1a20d42eb84b714320d5c2c9401180460044058840701f603bc007816d0086101c07d8bd515b9004601180d50046195402d893b063a02c409580fb031600040b6800f080e17ac2f482810236148c63f80d3085e10ac1988b7b0d4e1aa435b86ed065609542358a9502662f540338a1d1816161432284c90b1a004403280ac80b7017402d8023080e03ec32a84451015017602d80230162003c18e86550a3a202c04f857f178a32dc07989490be218043068609085a255446c813116ba192c3c483c5049e24bc13b405b80ba008c0588bc500b6008c0008a1d159602c441f8001143a2b2c32a80e710a1016e07c816d001e03d4007805b121220ec06e89b70d9e2a4202ec0ed004602c4000805d143a048c565884910a62c3441041238caa25fa02ec0ed016205b400780f902460174021813197a620ea091c86500b6236207cc87100b6245a02ec0ed06ea02c40b6800f00ba03d6021887480bb008c2918655016205b400785e100b6017441d83471422016428981d30d4a03d44a2894b04aa29ec14c40ed978a008a02ec00f093a100402e843b0b5a03b202ec49d080203e421d8ae701a6017208fc5d515e5046e1408969055a0c4456d81e481cf000450e800f0235010e238832f01ce09cc37540238162010c011813b023d008e0b6800f0045047e0b6800f00aa008e19786eb0ca2008a021c597008501763418330808702c408f80430162047c000805c823f003c48d80230dd6037a08ec133077e187a08dc0dd0bc6118c19885ad0d4e24c46268a7081f3003c1f785c1087603b6069846281cf080419740b181620ae40738bc51661039e05882b908b902c605880e71036193c40d80b1074617a2073c0b100022874328836f01b318a423b801881ab14743ab409f8caa202c28e857f0a1214142168ab680b7027c02d40b181da207460380b101da039c40e80f900e3223c32a81e902f6101c18e80fb01aa202c28e857f1292111465b842d01e6192c2e28609125e14145038b5d049e0f140f18277032e01c41a9822e81ab236402c887504f2231447787d3001e101c48b89c103a6144c4ff8b0b1462216436a86d701b2035412a825904ae047c33c8a050d2224444fe8bcd034e199a07cc0ed10b2329c0e540f597ea0caa058c0ed016101b6306830b00d9001e00381e481e71954405851d0afe3224164405b801e016c1e983d712f903c618582a881db003c0bd8063065d039e007817b065e008c375409f801e05ec4aa832f0b76251a02dc00f000205ec2348955065e16ec2d785f70dd21bac377894500b61d0c14f8735089a036424d4023952a246a007c001001e008c48f809f143a2b2c42d409f801e000448e405d943a18a2007c0010046003c15c8041143a015416b82810556009614980c5016a0092020c91b178a20ea007c00f01ce0a0c140805d01ce0a04141809f0002287416b849905b20102062c64f0189017602e849881cf027c16b8001143a1944062405d859a0b64401404190e6193c02e8c00801f003c020809e818b191c3158a81079a18a429a83ab01cd017631586290a6a2e1a020c2d7008225a4069828100020a9c50e83f1083e101c07d8651110203bc076864915a2206c24480c48083010416b841f00ba05ec0008a1d07e20b5c328864909122bda062c16d15ed017644089608083000450e841f05ae01040a480dd10ce21cc02e864f110219244388961091231342708803018a175c4bf886e818b05ec1f882d715ce3084392871f06da19fc35d873f02f201bc09984ad022e0ed41f48c630e2a126416d867c813f003c20f80231236101c07d80e4801f003c16c82d7000203ec04f8a1d018a21b4483864f12d2057432440ef8ca22a4a062c09f001e0b5c16c80c481db1944321836f0c8e2a042be80e780361122062c001143a031407386510c921274532862881cf193c03640c5800228744398655180219242be849d14862bf204fc023001e0b6448482d710ea0a04154896901e6047456a400f801e027a037c46b0261003e011809905ae03bc24c806f0512008c04c82d7080e003c073409f85ae008c04c840701de027c06280ed0caa191c2be857f0ade192424e8283127605ec0788a430c5600743a440f18bd623644e08917107610a450781d30a26174435284b50ea9003e32886490c8e18ac1e6800e81df026448488870ca20a0c1b783cd0c5229e42a88b1a813f008c04c809f093103b643a86510c92191c1b783cd093a15f45c38480813f008c16b84070506027c48d865102520ebc426409f813e246a007c49d0afa1d24007848081cf008c48d409f8ca20f3204cc6010c1a223a035c3d701cd017e60f803e80a3147452c403191c20262011c00100a200c42e485f10046224416d82dd0002224416787d900bd01765e288228047017404f80310b920b5c20380fb00460aa432a85eb088a25a42f485eb085e192c12884fb15d9008e02e805109320b6c16780310be2175446087cf11d620e40bd84690572186c3c387810f0a1bc433f871f0e861f8c5e68ab91112008c33581930051017601882d7013e014424c82cf0be201745e28b77120d01762e482ab18f2182430580f5054e0c7407d8bc5150a22e40d988e707d6)))) (q (q (ReplayFast.packedGroup 6 0x3ec1498843006e06940e181b501a2228441380af016a2e6c15b89cb15360b0c45482d706120c1c0e485f30122024c0b780ff112e2c0c28a80590d4e1b0c39e878d161204040fd805b0b622d2201ec5f50a8e185a001c16f08e2175444c8893015a1cf4259830f01621c9438f86bb0f0201bc0998b81007a186c0a38095076a17d4389868d0d6a04840018068816311c420585d5015a2b9c08f816f0e7a0c3c244847109661a9c05880d302020df444b40b1913e0fbc21d8375112e0d5c4508789108502b62ea8a7680cb18341418199168202dc05c82c70ba20c3429f821d115a24f2002c0050c1a13ac141831d018602f414981a5006e014c0cc8b410e8a0124023807f010e0224235818d022a10fc3b687bb07e20ec439b81c3043a0ea42608c9080a70a0c1498037017a030c30682cb01d60e741d484570ba2019449e8b410386014a002c60d050600143f880c3017a0a4c01b8771033a066407485d0800b001415c8bc51061001630680c5109e0a0c00280ad09d607a405d886b134e036430680e111f22e9c4ae8aa3096a02c4169881281c319542f3800501f6111425b85110caa05ec3e088b311ba183446783c30e8e1d7c278856f0c8a191c244849f061a12c44c683e304de168206cc17b0caa1f0445988dd0c1a143429188cf11f21cb425b83c311ee1d1c3af84f1109e15bc3228647196e122424f830d061e12c44c6881307c601fc1378a75048229cc22440c5940623fa05dc60d06160502058c00f11fa195400288cf02f62a9c28986a50d52252c37684f1163a0cba056c2830392074c078886a800f0a040038afe814f0004480800f0ff9029621f8ab4813f1abc4f0409b806e03043b981af1085026621e8c2c812f18bc315860502d5023e000879d10ad01f616c8b7280db0a044c840678c3617e4420406599822b1a031c19703360aa2017c3d900fa15e2002c00f0136001400880671062193c3008a430c5218ac2ac847507a100460318067005e20cc41d8011093217e4167879f105a01b404d80cd0ffe05ec2378065106a174c33489790f0e1e1424986f10e8626843f184b305b605ca032c2810386033c060872f098606c4660876f0ba223c420a8b6080c7019c01788331076004424c82cf104609e416c8062805f01b4002843d15bd008632a8040802301b4008828905260304010401180ce18343d0800500da026c047802f019a1ffc0338833106a0dcc4158823000a19544a4883713760db425b801100c900be141802f019a0304662876f07b5023e306843d01f61cc40798374805f0a0c01740858bf21262038c28d151501b6007883100cf2f1400240639352013e4a2887a800b013c3288004809f20e4027891b001e23f441c809b10e605ec033860d093206d4066806d1036243c2e9806280cf20e404d807110e6246c00788fd06520cbc37486eb0dda1b6c35b89510d5209a40338327120d019e1fd81b5010a12642fc8279057a0844066881b08de04cc30e80670a8a08aa042c7d103ba021408b878a810b0a0c2e882cb03423312038c873001e23f4038809a800b001441c804f801e013a002c00f11fa026c0028601139229aa038c2d705b21264544808c80cb05b406e85e303c2023a002c91b013620e4002890f0ba6003c47e832904d221cc032890701ba1f44052816d08de018c24c860d050633140818a610d4e019c24a4005801e001447e40659072019404d406d8b8a182c304855706c6139a032c91b001e03ec47e83fb10e61f44052812b000a243c2e980630932183414185d1018233140d081ab059602ec03a8c8480c70b64334895301bd001613481b50f12157c292859b14da00142d1858103ce029c1f640559276215a020c43d10160dd42e3402597f229aa008c2d717de191c244856f191d003e000800f0022009444882cf123e2874166881f00822472012c00f000224740078001004a207c008885b05a61a8c565891e8083196c321862b0eb218a2012c00f0002038c42d400f8022003c15a82b900aa0a040e782cd05a61264020809913960c2c012405d81962db202dc13f01c1014e00a800d002e1c42007c06300ba00040078a1d0022016c02940638002003c50e80530506031402e864f0c5218ac521840701f6018c2408445089e26fc2c3864480c70c34141864f0c56290c24083a908a628dc16581a11596087202ec00f00a6000450e864f01b218aa02dcacb10c5014e0078001143a215c328899c804715144d9400f8022101c07d800f123619540118b2701ca01b424c4023801e246c00880231076014c02d8499059a01c440e405b90ea195441d840700b6242407d88d9088a1cb4405891680b7183443a87d31076231447780f311b2245c4dd805906ae0f0c38387530ebe2fa41c48a1f072a0fcc2978084801f004420380fb059e12641948655001e01b4072400f8022008c167849905a6025c02d823b00220b4c02e8ca70196003c552405b907e003c424405380a6246c091891080a7004401182d3059e12641028011059e1264112801105a6148c5b88291059e014c00882d300b60176007880c80b70b04007c46902f6003c0978a0f0d4a1a9c354894512621cfc2c7840b167e0d643d54023978a0ca448d40118002004401182b900aa28ec41e40438ad22242011c0010022008c41e8001002205ec0078a8f065d) (q (ReplayFast.packedGroup 6 0xe941d388b900021ccc003801f0c022b2c38840078eee0004399800705722f143974007801a00043998777001e1dc430a80fb069e0e6c1a483a5069600440f480170ba61cdc010806d019a121404c8007020a012c32080f4802f185400087330022005c010c00f0ee21ddc00086150e660044381800d0eea03ec1a7834b004204ec0284017801a0004399800f0ee20e6c03680cd16761d1433487870cfe2a9c381401581ee10da006c047002e003400a8703002a005c006804d008201243b687d10e5e039406487790e5a009a026c7d1002e003400a8087186901263e8804d009210f44ba4041801a005c00a87d1008201fc3b9808780021954399407f8fa2005c0068015063a30d2020c017001a005402087790e5e01fc09a873680ff005c006801500fe0224043898d0e0604f43e88017002a003421f876d07e20d5c2eb80e501861d1423584090e36252c0bf8026827b17ac3e84041801a005c00a872f008204d64bf87d08083005c00a800d00fe0224043898d001e1dcc07282b70fa21cdc3818b0d0e8a009c02081a50dca1c445de826d026a087a09dc72d0ed9009e554802680cb13ac032400789d6001a09cc4eb1909046e275811a81ab0354013405180a2009a098c28b004d04be275897a825313ac5294123937a009a090caab004d047e3c48026822f293c013411594ae009a086c1db004d042e0ef8026820b146401341038a42009a080c4eb054903fe27581e481f3141c01340f58a06009a079c57f004d03c627c802681df12fc01340ed89d60dd2075c51d004d012e4b88026808f005c0068015008e012c3b980010fb1012e5e287d0808f1f44294804b008e1bea074c2830f65039e02c8a8c81cb1ea4006834518fd031619e833b04d60be205dc05b030a16fc17c80e480b70cec19e827505f1014e22085ee804f031445180011232009c47d800f0fee1f3402d82830526031c032805280b703a4064805b10e2031445187f7056a000448c89150176222c0738917059e03a416c827913421ba44a289f300422412073c855018a228c00089190c02245432780e90c5618a4521847501cd03a60748915018a228c0008919122e18042db40e991f60314451888b059e17e406288a3122a000448c865512fe1bfa070c2830f690316062890d13f62452062c855122a0c7462780c511f6050c070891500b621c40b785e911aa2864392867f054620dc15b8a0e81cf156453740c581822a6406240e18fee215405e8a9901c103961318338804f009c06080c481c711ac49940098e3e0022062c0cf0eb5016e02d891480cf254c033405b85020a4c06288fb00b6228c00780e30fed016e33080c505020a4c01b85e90bd60394073812b01a202d4156820300b5039e14082930f9a20645d08063119a061417f40c585020a4c06080c481cb0a0414980bd006e04343ad89a300b5038e05e80c5818a2152070c0c70eb503160e081af0eb502ee5e28836804b04a401286030a8502c619e8339030e0be204bcab10cc217ac0898096815f09b44274097977a213a039c60113a5007608580b517a1006e2b78c2880270eac00e801300360d241a6841c80b70a0457a404180b200e64fe86c3134a24c438540098e7e2592001c8970072000c020807300b617a449d851d00de1f942228009018901ce00185ea80b7010404d84410fca2b5406240418082016c450404180e60104001806f1525010603980410072000c50985e912761474004c00917ce0342039c003124e227c02080031276209c4a787e50bd20a04066851d15fe201c45181c9142223d41bc40418006010444f80731276209a039c06f0fca217c001872d1552228a020c06f0006010444e80af1152000c49d8827083e01bc3f2885f00722c3440380bf0ee601cc50a845b08d2025c453407383260d5c02c85151132224c38d87250e4201cc4b7867f0d1e228c507817902ce0e241c2851d098e129c1b583710a060bbc67540af80de1f94001893b104e016428a885f007222644498021113a0d5c5868807017e1dcc0c980af142a1c84039868f11460e1428e836b059102be22d846906de229a039c1d3096e1c6c3928721129619fc3658937072a05e408281ff03462b2202dc523000617a201cc039006e016c453807300de033c06587e5113a201c56a80c500de1f94001893b015d01ce45089d10a4613a202dc05b019e227202dc8430072032c403807300b62282057c827161a225a02dc06f0fca000c49d805b112d01ce291874a8007315403787e5108601cc44e80af0382032c403800305a21b9443c40af98aa195403780731086196c44e87e5112e02bc40380d1050e0a4c0e181b51142016e02d8826815f1ec405f8773050a329c09e40738caa01bc3f28073018a325c42f884318a63154057887901620bac44f843d07f6033c04d80cd0182201c3b980e11142174c33481750ef502be65380cf01821dca039c65500de1f9462a8c53108602ec5f38807000622740b7846f0be602bc45085d312f2124403940e18986104205dcb8500de1f9457480bb17ba22b4403889d104e228444b805b94322c3438f878100b5036624883f10efe310439440c597122e6c413407380e6227a05dc09b15a902c642f8b9717722e2441340af8a46210c0e1855f12d901be05e837680b72e0443c828308e2101c09587b11132) (ReplayFast.packedGroup 6 0xc04189807f067100de0028885006e21ac16c8279001623f44c088ff059e17e449d883100ca18644bf8a2c80cb1dec3c389450de227fc19680eb01e60bb201bc005110a002c47e898111fe0b3c2fc87c111662efc2f488130a1a24ec07585231062233c47c8a2d0c321e1c3c086f10d761d3409d81690dea12e4492807b0352199c08c878a801b08c411480a102a203d2005c00b0ac623fa005c55f145a001444285f9001621ac47e8021177e17a444e88130b0e0004480804109122b02005c005110a002c4188a2d11fa008444e800112020acc16785f90c321dec4a2807d01a9002e47e8021178a02c2002c005113a008447e4005815e0a0c14981c311f2003430688fd0c920c2c43586450ade038444e8bdd10621f04459813d000a0e543f8875f0016233a006c00d00ea02c43068283059623f4149803700ca009a006c075050603a404b80b7058e184425181530019025e47f8097089e230a05bc07501d2240417a886b0bba0b5c24485f3001a05140b08bcf102502c644e80af8002240204bc8ff0c0e02ba03acca7012e01d2057c8ff0c520f342ac87a4812f04940774075816e01d202dc6c71325008602d888513f2233c29488310042240433080270bb202bc19c833d05ae054404b87f1013221ac4f680ab034a0edc0c4409985fa2b542f58099006e01e43d784448157074c13c82b701ce25ac14e405b93f2233c29488310a46198401386e50176016c0d28037015609b400b893f03060342055c16101622fec3f8886b056e283c38e80e6804319842f4884f119e14a441880eb0cc209b4072833d13060ce43f8886b05f60084181872d0156028447b8a7312b6051c2b285530f49010632580410c8a2dec53a860b0f4903d6125801081df032c3b840dd8502174203bc0770c46000400189fb00ed002e00583c281af002c379407b80161a4203cc19701fd01de1bd8a2a80d702fc06580c300ae01ac54c877280d7030c02b80c3001e2aba02bc7df001e210a018c1bd131d002e475800b11ba04844778079006211a45b5873b12de015c32a88f2806301e403b850d1196002c46e812111de0f541e98031105a11a45b5873b0e7e1c9c380806b070e284c02c87ec80f316cc09088ef001623742348b6b18821cf203bc12111de002c46e846916d61cf449880770b66163a03bc5e90016237409088ef02b21fb40a785ec8063002c46e811717fa0552005c8cb11d60484477839307220e2c03d807900ee002c01888e106e603243f681310bd2042c07e80d7105a052c28a87c901de040c07a40d791c21fb41eb83d511d604840af842701ba219c47780f9021e035c28788e481fb0f5c1ea800b119600c447088eb024203243f681310bd2057c21388ef02160f4c1c3805901fa20b459f80f902921cea098c0c90fda232c01888e1001623ac294882d029603aa018c0c911d610f43f6803117ae20b2018c8eb087a002c465805918ce232c475812111de0f541e983870216249a005c8cb11d60e4c1c8838b00f601e403b80c90fda05740988031087a10144168059119623ac06487ed07260e441c5807b00f201dc1eb85ed019a14345a8816f001504c6064841f0bc6219c098814c82bb16bc2d288eb024223bc1c98391071601ec03c807707ae177c2ec803111e610f40668c4316a22b0444c414d8182033c37341478b0e32da090c1670fda04840ae81631132051c1e988eb0cba2ff449388cb11ca23740a689770bc2063a0b3c15d134602f406386e682c705744758001178a23ca0aec82d02ba23ac09081470cb6232c1ea83d312fe249c47288dd096e0d5c2eb814d09a217642a286c70c51057609085131195051e47581470a46064444c8001180a23ca0a3c8eb0cb6057409088e10bbe239425b81470eba1a6c0b188dd02ce14a4465882d0296253c3f64167944e23aa0b1c3d707aa30ca0aec8eb0a1a289a0a4c5df07ae0f540a44121824223aa09ac5df0269039e28980e681c3195c070413b859a04ea0a1c657048d048e0a88142807b174c01e410b87ae0f6437e870112de1cfc64e815d167d040e02c83d507a60e0c1a88589024503e630a80f902b2237207cc10307ae0f54655868b11c2057c21380d301ba219c08582ad0b9a03e20afc72712ae1cec3c78b3f00ae05760bd88f30cae22620acc615001e11a444c8b6b0cae1cec479896f00ad05560a688e4829f0f5c1ea83d3088210fc46e88e108d20fc43be414d87b20f541e984b70a1e0d5c618414b87ae0f541e980590a260e1c37e81498e4e252c21085bd028f0f541ec84ee828b00340c0809900fe0bdc19c40e58cb203920a1c14f153504360d6810d041209c2072c0e50672061c0104141898601b2070c6e505f6038430683390c8e0664110853c827f0a4c01b865d127e071c3c18197124e1e6209ec0f30c8904ee16e8163065d04d614089690552034c0e481070d4a0316393894b0c4102a619d8243029e02a4008400d801a031205dc00d0175016e006805a80cb003403240b1801a02c206bc00d01ad041600681fc81ef003447640e5801a0dfa06dc00d01b5026600685be812300340a54089801a0bfa043c00d11bd01fe006825c80db00341a74051801a0e92026c00d074d012e006834c809300341cd4047801a0912020c00d113500860068868802f00343df4011801a0242003c00d0736))) (q (q (ReplayFast.packedGroup 6 0x18c062804a822f253c06780c1014a001c3bc410f821e0324643410f819e0304003410b8ff62f540e541078c062fe2053c061014d02de053889c803302dc00c406580ca006202dc05b003101ee03d80188017002c00c404f809e0062081c31b003101f603e8018801b003400c40ff994e006207ec11f003103e610b801881eb293400c40db81b60062078cbad003103be5de801881d326c400c40e5932e006206fc5590031037610a801881af099400c40d584520062069c231003103160d78018812306d400c403f95a6006201ec091003100be1b683f108d217541ab850f08121c6c390871f0e4e252c34789370f0200fc31f8381143e00f41d9802e8187089c00c40b985b2273a05bc56d0cbe09b40ab8aa081632b2c00c40af95420062055c563003102a653a8018814b2a6400c408f8abe006203bc09b052501be487851511ad019e0e180188027004c00c40638382006202fc5e105410176467846911b1015e03787e480ab03240608779000e1dca009c055019a030454c80cf082e004a02aca99090602fc065804900a211fa029c26d003101162f9871b0e3e25bc3c0873f0c72185c259856f0a8a0d9201dc92b003100be25b80450a7213bc11f8ac30af200bc3b2848f01ad00e63228647060a1282018c0a90671006602980551042215c01880fb0076015c013801910b211a42ea840713f621244298059007220fc00d8bb110821e0402e812b02de0b4450c8a830e4a216c33f84f50235017601d8857006203ec02b802700aa208442489fb10a600e441f8281080e017414980890132018a01cc03100b20adc01c8b0d034a200405f829301960a14388403b90ae00ec49d88208077213c018805f10a2215c00c88590076210c000817b0572216c424802700b20db4289872d107e033409a897f10020b5c185885305a611bc06f85d300cd00ee424805f10ae009c097803110a2006442c836d0a261cb441f801b007627ec420846f02de0b4442985f90ba601dc4b4868901a60724062812680ef0b5c180861310b5017e49388568077200401880fb15aa01740cb803a8033185402f80191086000401880fb00ae213c363885710b601cc521862908ea154446440198c2a017c42b807710a6029440080191042045c4d1808f109e212450c8721126e025c50f81a50a8a137a047c0c1019e1c4200cc849014a200442b807710a6185402f8075011e18a43158545003211d442783191431023e0f480a510ae01dc30a805f006203ec2e486010c0e1b1c149808f025221040d2883f05d602aa052c85700ee214c30a805f017e212406680cb109e1c441428293034a01d404b87510cf6285422d8b0680ef185402f807706c218a2047c281027d017602e88008063014c42b80a5011e213c3ef8031104217a40758a1310a20fc442485e90a1a04bc1b680af10b628744bf885302b6175c25b812d007e1224322856f186213bc25281d0815f2124428836d025e0e344bf812d10a50296047884f10b217543ef80311042215c052843f08d2214442483f112fe214c0ad84090e361c844a5868f0bd203ac1b68379076207bc45e40a58bd6215a047c0c90fbd017e42b8859011e315a029c0af10ad00c642b852910ae00c4602885b011e17a2018c857016e216401880b11086017c427866100a5017e5e2885b0ba6132c23486611092056c65a885107e2124402f84088063216442b88530062029442180010eae216a052c0a510a22e5437280c310b6210440082d10d7a032442740b790ae035442d80011086198408b40b190ae00045e2885a815f1954330885b0002210a056c2d7066d025e25b850f1945004e026805100921214009408b8e46235a043c4710159012e1ff804a8107000450e407f8182033c024407b953201ea03ec26d043e089c041808b0496062419b407b8182033c3a240798cb6247a03ac661004d013e36389c908f218aa021c1a9157901062e78287002900de01b89010182268c0678732806f15543fe800f115200dc0208661123901064898bfd123900de01b835711b500de2aa87fd001e010448f870f0082247c50e80370e4224dc3148545123a045c50f88da8083261440f8baf008500de4c2881f08d6102a00dc08917f6048c00b4005909e23f401b8545000a2214010889d000224044c088ff059e006c435827905b2009c010889d000224045e28831056627fc36a869300821fc4509897f11ee233c0bf88f88083008444e82b3009e27fa00dc021113a001444280370a8a0004480898111fe0b3c5e28831177e17a4409850d01d6148c46788f9145a12dc03a801b0fe2046c15c816d00b2034c5f6401b91fe17e4010889d0002240450988f713862b041b6866909121dec00d804080eb0a0447f82d712d20aa406981c900ea1fc450988f706f2292c3344075857205b402c81070d4e2544334403791fa002c0028885006e01d444e80011202260447f82cf00f220c415c82b30fe221ac5098bbf11ee233c409846f0c3a1dec3c0897f004e252c3a688f9145a0de40f6892480f300044808bc511f901d60058075106206d45268265001a0cf203ac8fd153210343f8800b000a07a415b886b050217a40438ad503821dc405c80b512d20ab43f7804705fa01e407880a101ba08b42a0895a806f23f401b8901000201d201bc8fd006e01d6010889c80cb) (ReplayFast.packedGroup 6 0x44421a80ad0419004600588fd00a21fe4007857301b2241c2b080ed088e02440208292801f000c005891b0002008422e8027073e0ea430180df00e618b2006c05515a9002e007800300b2014c03a800b00ba0034017802b007623f419c816f08de0164018807700a60b5c03080110932024c00187cf118202340c98285018a03e401e805b015222e402483fd022900f613c85f905a20adc2e981d313fe1b4436a86b712a219e402680430cd900ee015800d00ba003c0018059006201dc15b807b00e900ae012800e801b003c00d80590019009602c805300d5002e001800b1235003604880d701ea0cf40308011001a0284051803d0a6e0092005c03b0d5e003c02b80310c52000c03a802b00ba01e4439800b00fb0adc03dcb0d11ad00ee0078057020e009e001801b012200ec3728027173101e6083856b0c5501ae19c833d00d6004203bc00310e5003e010801900420114007805d80a2012a018c05d006101d6001890e80c7003c022401f8006246a00bc003003e012a008c01700c60042039c12b090101be09580d08027032c009406b830a004a032c0bf0025005e182801680c70c0c00b406185f6005a02ec301002d016e079801680b3196400b40578ca6005a024c60b002d011e2358048807b024401e400b8a8a002a006c04700190156001808080a3000c5d1404f8006235a026c4730239012e00187f880630a043448031055501260b78132808b000c47e403d81ae030a01cc65f000d00de23782b700f100be001806e804f018c0168033004b039406b8a070185008e175809c8043000c452401f801e229200ec0cd0025006e00188388033029408740078206001a00bc0031239004e001881a800f02ac3148007000a020c3018003114a00641f04007804a000e009801b003a000c05280171696001c00980050fb6007c3bc8287052606943f58a190e4224dc04b8074803f000c05280171696018c01986e500f9007600b8003003a27ec3fa401d8026006e00185eb022603ba00bc01f01f6001c00980030bd611142f480050036175c00b80a5127601d402980f10672058416b8099003a008c085805d0041008e0838103015e02c400c81370c0a1202010c5d90be60114364858f09120fbc09c401f8026000c2f4801b01f602940038005003e0a4c2e48021142a1c8403a805301e224dc50f83390a8a0032010c45b08d218ac085401f834a006c0038013000a0d5c00185e901f6029403a80970ea219ec50a816508b62c1c085401b800e004c07d8003014a006c4698c9902de24ec03a805301e220d419c809910de008415b849914221b9435581a50cf2039a00dc9fb0005005e001801b002e27ec4894017800601d407d80070026000c2f58005014a17a400f801b007a0194222801d01c212640b0831d004e0084033803f00b6173c08581390912127c25780170e7a0ce4011800c8043234c41a886f00b20adc13c805302120ce435282d71539006e010800700260014001831d014a03ec2f48027003e006a013c45b08d2027c0854021802617ac07d80070889007e00186cd006d006e00180130bd603ec00d8499003e236c415814310ca0adc13c8013000617a40528007000a01d402983a301ee0ce4085880d05ae2e044f889fe803f004c00d84990bd2001c00280fb014a0d5c00f84a90ffe009c41e401f800e004c0028a150e4a19fc1ab8003003612642f485eb01f6029400f82b70042050c0ec802787462ebc08540218006004c0038877011201d402980990671007e00180a5000e004c0028b0d141e058401e80b3103d006e00180070026001405d801b01c221dc41e881f11b60adc58640038006004c000801f0d8e02c200fc00700260014007806b003e1f6c23587fb05a6004c003800512fe009c3fa87eb176a16e42fc820b0761007e00080070026001406380bd142617ac01c85e901d625fc00f802105a6021c39e8973091200bc46d81f1011617c45bb402f800e004c0028049067e1db439b85df005d01260038013000a11a406286e5093217e45c08b770f022ec4481403980c202f40638007014a290c0398051090100860038013000a11a400787db018e02f45098745102a03141f88c730dca02144ef4009801229c2009c0210cc2015c32a8012803f029400f4021800e00e401080fb0caa02da01cc00f0cc2000a009c001014e001e00980070072105c62180028073004c06480070072012462180768093001c03b843d0182033c06480130d9a195c01e80a50e5e0194643876d0e061dd43968074807303040678013000e17242e7828505020d140828c8700fe01443b9804d01b610f438186570e5e2c6c01c872d01e5004e00980a5019e0152009c013015e105c4584013800e013c03180c5009601ec00980c901820414255873300a201240268779019a10f42f988110eda2c840b7846f09221b2416b8c3500a60ce203dc04f000e026a027c6e5009d01e60b78965178e26da027c4070932267c0098293076e0304064807b0b9e033c643816f020a1ccc00f8345087a17fc23785dd05d61b24248876c800f045c000800710ee013c24c80cf018203fc39940078002045c06487fd15aa02940608063000d013e0008117009e247c1678037107a03243fe82b9063a02e44d086ed0d522a9c46d404f822e000430a8079009d045e32a81168097)) (q (ReplayFast.packedGroup 4 0x1cb45088447120e1a94353893115ce0fbc2e085bd00bd003e000802480170024025804f00221cb42038003120e258c004800301da009c00580c1019e00543bb8419002d003602c8001800200e400f400180a200240068011009e03b4001802700ba01dc01b800b00a6241c06a80d30002111c01a800f0b963092000c05d056e009c00180c1019e0fec0008777001e037420c84991422008c352400d804e003400e800b00a6004a008c009004e002c02980a5003603540698287020200cc008872e802700ac007400d80ca0034009806c805700d4069400780ae001a014c281003500060a08000804f019c000401b807e000200bcb61000100466588000801f139c000400d89860002005c08f0001002607e80018002004402240018006002448d800b000200e401040098006014400b805108d2002c2f980750bae1fe455f801b00122ed430d80870f0e1e0439e86bb0e3e038c023840b012a0fa438c868d06be01a2004c00f00a21fe40058abf08d201d42eb816f0012241c168849905ea01c4006400f80a21fe455f8075001e01f4439401b801617cc03a854906ba2e72007c407001d004600180a50119003e00d8003001623f402887f9001e15cc06c89070bba11a4000802101ae17cc0088209021a03a4014802d02de01bc20180b5088e) (ReplayFast.packedGroup 1 0x402e801900c50006010802900a201dc00280010006001c48d40058012003c006800b000a175400881d3009e012c0018513056e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459922 : (runProg 6 (evenMask 217) (s2459922,get4 s2459922 0) p2459922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h44 h48 h60 h64 h74 h90 h92 h94 h100 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3961 u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,Z996,(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z320 71),Z4054,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 (R u90 Z1265 90) 121),(R Z2377 u112 112),Z3341⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4139,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,Z1586,Z2636,Z3654⟩,⟨Z787,(R Z1839 u44 44),(R u120 Z2841 120),Z3876⟩⟩,⟨⟨⟨Z35,(R Z3980 u22 22),Z35,Z35⟩,Z1103,(R Z2191 u44 44),(R Z3184 u64 64)⟩,⟨⟨(R u71 Z362 71),Z4073,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1365,(R Z2430 u112 112),Z3427⟩,⟨(R Z625 u5 5),Z1608,Z2682,Z3712⟩,⟨(R u65 Z856 65),(R u101 Z1895 101),(R u120 Z2910 120),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4001 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),Z2265,Z3239⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4097 u60 60),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1473,(R u121 Z2519 121),Z3508⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1666 1) 37),(R u101 Z2746 101),Z3761⟩,⟨(R u90 Z907 90),(R u101 Z1932 101),(R u57 Z2928 57),Z3921⟩⟩,⟨⟨⟨Z184,Z4036,Z184,Z184⟩,(R u120 Z1215 120),(R u48 Z2333 48),(R u120 Z3308 120)⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,Z1558,(R Z2588 u122 122),Z3602⟩,⟨Z758,Z1735,(R u120 Z2793 120),Z3816⟩,⟨Z958,(R u101 (R u71 Z2000 71) 101),(R u57 Z3014 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3966,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,(R Z2138 u44 44),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z328 71),Z4059,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1274 121),Z2382,Z3373⟩,⟨⟨(R (R Z572 u10 10) u44 44),Z4145,(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,Z1591,(R Z2645 u123 123),Z3661⟩,⟨(R Z806 u112 112),(R Z1844 u44 44),(R u120 Z2887 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1124 u94 94),Z2197,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u71 Z368 71),Z4078,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1389 u92 92) u123 123),(R u48 Z2450 48),Z3434⟩,⟨(R Z651 u69 69),Z1618,(R u120 Z2691 120),Z3718⟩,⟨Z880,(R u101 Z1901 101),(R u57 Z2916 57),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4005 u22 22) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),Z2276,(R Z3260 u123 123)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4102,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R Z1497 u94 94),Z2537,Z3514⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1692 65) 101),Z2770,Z3775⟩,⟨Z917,(R u101 Z1937 101),(R u121 Z2941 121),Z3927⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4040,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u120 Z1221 120),(R u48 Z2341 48),Z3320⟩,⟨⟨Z522,Z4123,Z522,Z522⟩,Z1563,(R Z2593 u122 122),Z3614⟩,⟨(R u48 Z768 48),(R Z1761 u100 100),Z2797,Z3824⟩,⟨Z970,(R Z2034 u56 56),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3970,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,(R (R Z2143 u10 10) u44 44),(R u121 Z3150 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4064,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1280 121),(R u48 Z2388 48),Z3384⟩,⟨⟨(R u74 Z583 74),Z4156,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1597,Z2651,Z3668⟩,⟨(R Z810 u112 112),(R u37 Z1879 37),(R u120 Z2894 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1128 u94 94),Z2205,Z3211⟩,⟨⟨(R u1 Z398 1),Z4084,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1393 u123 123),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3443⟩,⟨(R Z675 u10 10),(R Z1630 u64 64),(R u37 Z2712 37),Z3724⟩,⟨Z897,(R u37 Z1907 37),(R u57 Z2920 57),Z3910⟩⟩,⟨⟨⟨Z155,(R Z4009 u22 22),Z155,Z155⟩,(R u71 Z1174 71),(R u101 Z2310 101),(R u120 Z3292 120)⟩,⟨⟨(R u74 Z488 74),(R Z4106 u100 100),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1510,Z2562,Z3574⟩,⟨(R u71 Z739 71),Z1712,(R u120 Z2781 120),Z3782⟩,⟨Z924,Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z293,Z4045,Z293,Z293⟩,(R u120 Z1226 120),Z2348,Z3327⟩,⟨⟨Z531,Z4129,Z531,Z531⟩,Z1572,Z2616,Z3619⟩,⟨Z772,Z1791,Z2817,Z3841⟩,⟨Z975,(R u57 Z2067 57),Z3105,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R u74 Z2158 74),(R Z3180 u64 64)⟩,⟨⟨(R u7 Z340 7),Z4068,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1358,Z2401,Z3390⟩,⟨⟨Z605,Z4161,Z605,Z605⟩,Z1604,Z2675,Z3696⟩,⟨(R u65 Z843 65),(R u101 Z1889 101),(R u120 Z2906 120),Z3896⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3996 u60 60),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u7 Z1141 7),(R Z2221 u123 123),(R Z3233 u64 64)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4088,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1411,(R u57 Z2497 57),Z3454⟩,⟨(R u74 Z696 74),(R (R Z1654 u92 92) u94 94),(R u101 Z2738 101),Z3757⟩,⟨Z903,(R u37 Z1911 37),(R u57 Z2924 57),(R Z3915 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z4015 u22 22),Z161,Z161⟩,Z1199,Z2325,(R u120 Z3299 120)⟩,⟨⟨Z499,(R Z4112 u100 100),Z499,Z499⟩,Z1554,Z2567,Z3579⟩,⟨(R u71 Z746 71),Z1727,Z2788,Z3787⟩,⟨Z945,(R u37 (R u7 Z1974 7) 37),(R u57 Z3010 57),Z3938⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4050,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1248 57),Z2372,Z3335⟩,⟨⟨Z541,Z4134,Z541,Z541⟩,Z1582,Z2624,Z3645⟩,⟨(R u48 Z776 48),Z1824,(R Z2830 u56 56),Z3868⟩,⟨Z992,(R u57 Z2080 57),(R u57 Z3112 57),(R Z3957 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3963,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1000,(R u121 Z2106 121),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z321 71),Z4055,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u90 Z1268 90) 121),(R Z2378 u112 112),Z3351⟩,⟨⟨(R (R Z569 u10 10) u44 44),Z4141,(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,Z1588,(R Z2641 u123 123),Z3656⟩,⟨Z790,(R Z1840 u44 44),Z2850,Z3877⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3982,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1115,(R Z2193 u44 44),Z3186⟩,⟨⟨(R u71 Z365 71),Z4074,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1366,(R Z2432 u112 112),Z3430⟩,⟨Z628,Z1609,(R u120 Z2684 120),Z3713⟩,⟨Z859,(R u101 Z1896 101),(R u120 Z2911 120),(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4002 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),(R (R Z2270 u100 100) u112 112),Z3246⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4098 u60 60),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R Z1494 u94 94),(R u121 Z2523 121),Z3509⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1672 1) 37),Z2748,Z3762⟩,⟨(R u90 Z908 90),(R u101 Z1933 101),(R u57 Z2929 57),Z3922⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4037,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u120 Z1217 120),Z2335,(R Z3313 u112 112)⟩,⟨⟨Z514,Z4117,Z514,Z514⟩,Z1559,(R Z2589 u122 122),Z3604⟩,⟨Z761,Z1755,(R u120 Z2794 120),Z3817⟩,⟨Z964,Z2011,(R u57 Z3015 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3967,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1020 u92 92),(R (R Z2139 u10 10) u44 44),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z330 71),Z4060,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1276 121),(R u48 Z2383 48),Z3375⟩,⟨⟨(R u74 Z573 74),Z4146,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1592,(R Z2646 u123 123),Z3663⟩,⟨(R Z807 u112 112),(R u37 Z1873 37),(R u120 Z2890 120),Z3881⟩⟩,⟨⟨⟨(R Z61 u10 10),(R Z3987 u100 100),(R Z61 u10 10),(R Z61 u10 10)⟩,Z1125,Z2200,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u71 Z369 71),(R Z4079 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1390 u92 92) u123 123),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3436⟩,⟨Z652,Z1627,(R Z2697 u100 100),Z3719⟩,⟨Z891,(R u101 (R Z1904 u69 69) 101),(R u57 Z2917 57),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4006 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),(R u37 Z2278 37),(R Z3262 u123 123)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4103 u100 100),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R Z1498 u94 94),Z2541,Z3515⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2776 u22 22) u56 56),Z3776⟩,⟨Z919,(R u101 Z1938 101),(R u121 Z2942 121),Z3928⟩⟩,⟨⟨⟨Z286,Z4041,Z286,Z286⟩,Z1222,(R u48 Z2342 48),Z3321⟩,⟨⟨Z523,(R Z4126 u60 60),Z523,Z523⟩,Z1566,Z2594,Z3615⟩,⟨Z769,Z1765,Z2798,Z3825⟩,⟨Z971,(R u120 Z2053 120),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3948 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1051,Z2145,Z3155⟩,⟨⟨Z334,Z4065,Z334,Z334⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R u48 Z2389 48),Z3385⟩,⟨⟨(R u74 Z585 74),Z4157,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1598,Z2657,Z3670⟩,⟨Z811,(R u37 Z1880 37),(R u120 Z2898 120),Z3885⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3991,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u7 Z1135 7),(R Z2217 u123 123),Z3230⟩,⟨⟨(R Z410 u10 10),Z4085,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1399,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3446⟩,⟨(R Z678 u10 10),(R Z1631 u64 64),(R u37 Z2716 37),Z3733⟩,⟨(R u90 Z899 90),(R u37 Z1908 37),(R u57 Z2921 57),Z3912⟩⟩,⟨⟨⟨Z157,(R Z4011 u22 22),Z157,Z157⟩,(R u71 Z1175 71),(R u101 Z2311 101),Z3294⟩,⟨⟨Z493,(R Z4108 u100 100),Z493,Z493⟩,Z1516,Z2563,Z3575⟩,⟨(R u71 Z740 71),Z1723,(R u120 Z2783 120),Z3783⟩,⟨Z926,(R u37 (R u7 Z1962 7) 37),(R u57 Z2951 57),Z3935⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4047 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u120 Z1227 120),Z2349,Z3328⟩,⟨⟨Z535,Z4130,Z535,Z535⟩,Z1579,Z2618,Z3620⟩,⟨(R u48 Z773 48),(R Z1813 u100 100),Z2821,Z3854⟩,⟨Z976,(R u57 Z2070 57),(R u57 Z3106 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3977 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1060,(R u74 Z2161 74),(R Z3181 u64 64)⟩,⟨⟨(R u7 Z341 7),Z4069,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1362,Z2408,Z3401⟩,⟨⟨Z609,(R Z4165 u60 60),Z609,Z609⟩,Z1605,Z2677,Z3707⟩,⟨(R u65 Z845 65),(R u101 Z1890 101),(R u120 Z2907 120),Z3897⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3997,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1145 7),(R Z2222 u123 123),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4091,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1447,(R u57 Z2499 57),Z3458⟩,⟨(R Z702 u94 94),(R (R Z1655 u92 92) u94 94),(R u101 Z2740 101),Z3758⟩,⟨(R u90 Z904 90),(R u37 Z1912 37),(R u57 Z2925 57),(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z164,(R Z4016 u22 22),Z164,Z164⟩,(R (R Z1205 u22 22) u56 56),Z2329,(R u120 Z3301 120)⟩,⟨⟨Z500,(R Z4113 u100 100),Z500,Z500⟩,Z1555,Z2568,Z3589⟩,⟨(R u71 Z748 71),Z1728,(R u120 Z2790 120),Z3789⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),(R u57 Z3011 57),Z3939⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4051,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1250 57),Z2374,Z3337⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,Z1583,Z2627,Z3651⟩,⟨(R u48 Z777 48),Z1825,(R u120 Z2833 120),Z3873⟩,⟨Z993,(R u121 Z2093 121),(R u57 Z3116 57),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3964,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1017 u92 92),Z2112,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z322 71),Z4056,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 (R u90 Z1270 90) 121),(R Z2379 u112 112),Z3359⟩,⟨⟨(R (R Z570 u10 10) u44 44),Z4142,(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,Z1589,(R Z2642 u123 123),Z3658⟩,⟨Z798,(R Z1842 u44 44),Z2858,Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1118,(R Z2194 u44 44),Z3187⟩,⟨⟨(R u71 Z366 71),(R Z4076 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1367,(R u48 Z2437 48),Z3432⟩,⟨Z631,Z1612,(R u120 Z2686 120),Z3715⟩,⟨Z864,(R u101 Z1898 101),(R u57 Z2914 57),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4003 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),(R (R Z2271 u100 100) u112 112),(R Z3258 u123 123)⟩,⟨⟨(R u74 Z479 74),Z4099,(R u74 Z479 74),(R u74 Z479 74)⟩,(R Z1495 u94 94),(R u121 Z2525 121),Z3510⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1677 1) 37),Z2753,Z3763⟩,⟨(R u90 Z910 90),(R u101 Z1934 101),(R u121 Z2939 121),Z3923⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4038 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1219,Z2339,Z3318⟩,⟨⟨Z515,Z4120,Z515,Z515⟩,Z1560,(R Z2591 u122 122),Z3610⟩,⟨Z764,Z1758,(R u120 Z2795 120),Z3820⟩,⟨Z966,(R u48 Z2022 48),Z3095,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3968 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1021 u92 92),(R (R Z2140 u10 10) u44 44),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z331 71),(R Z4062 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1277 121),(R u48 Z2385 48),Z3380⟩,⟨⟨(R u74 Z576 74),Z4153,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1594,Z2647,Z3665⟩,⟨(R Z808 u112 112),(R u37 Z1874 37),(R u120 Z2891 120),Z3882⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3988,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1126 u94 94),Z2201,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z386,(R Z4080 u100 100),Z386,Z386⟩,(R (R Z1391 u92 92) u123 123),(R u48 (R Z2457 u44 44) 48),Z3437⟩,⟨Z668,(R Z1628 u64 64),Z2700,Z3721⟩,⟨(R u90 Z892 90),Z1905,(R u57 Z2918 57),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4007 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),Z2299,(R Z3263 u123 123)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4104 u100 100),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1503,Z2553,Z3545⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1703 65) 101),(R (R Z2777 u22 22) u56 56),Z3778⟩,⟨Z921,(R u101 Z1939 101),(R u121 Z2943 121),Z3930⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,(R u120 Z1223 120),(R u48 Z2343 48),Z3322⟩,⟨⟨Z525,(R Z4127 u60 60),Z525,Z525⟩,Z1569,Z2613,Z3616⟩,⟨Z770,Z1773,Z2799,Z3830⟩,⟨Z972,(R (R Z2059 u100 100) u112 112),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1054,(R u74 Z2152 74),Z3158⟩,⟨⟨(R u7 Z338 7),Z4066,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1341,(R u48 Z2392 48),Z3386⟩,⟨⟨(R Z597 u92 92),(R Z4159 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1600,Z2663,Z3689⟩,⟨(R u1 Z823 1),(R u37 Z1883 37),(R u120 Z2900 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1137 7),(R Z2219 u123 123),Z3231⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4086,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1400,Z2488,Z3449⟩,⟨(R u74 Z689 74),(R Z1632 u64 64),(R u101 Z2729 101),Z3754⟩,⟨(R u90 Z901 90),(R u37 Z1909 37),(R u57 Z2922 57),Z3913⟩⟩,⟨⟨⟨Z158,(R Z4012 u22 22),Z158,Z158⟩,Z1182,(R u101 Z2317 101),(R u120 Z3295 120)⟩,⟨⟨Z496,(R Z4109 u100 100),Z496,Z496⟩,(R (R Z1525 u22 22) u26 26),Z2565,Z3577⟩,⟨(R u71 Z742 71),Z1724,Z2784,Z3784⟩,⟨Z932,(R u37 (R u7 Z1971 7) 37),(R u57 Z2952 57),Z3936⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4048,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1228 120),Z2361,Z3331⟩,⟨⟨Z538,Z4131,Z538,Z538⟩,Z1580,Z2619,Z3632⟩,⟨(R u48 Z774 48),(R Z1814 u100 100),Z2824,Z3861⟩,⟨Z982,(R u57 Z2074 57),(R u57 Z3110 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3978,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1072 u69 69),(R Z2164 u122 122),(R Z3182 u64 64)⟩,⟨⟨(R u7 Z343 7),Z4070,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1363,Z2420,Z3424⟩,⟨⟨(R Z620 u5 5),(R Z4166 u60 60),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1606,(R u120 Z2678 120),Z3708⟩,⟨(R u65 Z847 65),(R u101 Z1891 101),(R u120 Z2908 120),Z3898⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u7 Z1146 7),Z2252,(R Z3235 u64 64)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4092,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1469,(R u57 Z2503 57),Z3469⟩,⟨Z705,(R (R Z1658 u92 92) u94 94),(R u101 Z2742 101),Z3759⟩,⟨(R u90 Z905 90),(R u37 Z1913 37),(R u57 Z2926 57),Z3919⟩⟩,⟨⟨⟨Z179,Z4034,Z179,Z179⟩,Z1210,(R u48 Z2330 48),Z3303⟩,⟨⟨Z503,Z4114,Z503,Z503⟩,Z1556,Z2571,Z3591⟩,⟨(R u71 Z749 71),Z1729,(R u120 Z2791 120),Z3791⟩,⟨Z948,(R u101 (R u71 Z1997 71) 101),(R u57 Z3012 57),Z3940⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4052,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1251 57),Z2375,Z3338⟩,⟨⟨Z551,(R Z4137 u60 60),Z551,Z551⟩,Z1584,Z2630,Z3652⟩,⟨(R u48 Z778 48),Z1831,(R u120 Z2834 120),Z3874⟩,⟨Z994,(R u121 Z2096 121),(R u57 Z3117 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3965,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1018 u92 92),Z2117,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z327 71),Z4057,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 (R u90 Z1271 90) 121),(R Z2381 u112 112),Z3372⟩,⟨⟨(R Z571 u44 44),(R Z4144 u60 60),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1590,(R Z2644 u123 123),Z3660⟩,⟨Z801,(R Z1843 u44 44),(R u120 Z2886 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3984,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1123 u94 94),(R Z2195 u44 44),(R Z3205 u122 122)⟩,⟨⟨(R u71 Z367 71),Z4077,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1388 u92 92),(R u48 Z2444 48),Z3433⟩,⟨(R Z647 u69 69),Z1614,Z2688,Z3716⟩,⟨Z868,(R u101 Z1899 101),(R u57 Z2915 57),Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4004 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),(R (R Z2275 u100 100) u112 112),(R Z3259 u123 123)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4100,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R Z1496 u94 94),(R u121 Z2529 121),Z3512⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1678 1) 37),Z2758,Z3764⟩,⟨Z913,(R u101 Z1936 101),(R u121 Z2940 121),Z3924⟩⟩,⟨⟨⟨Z247,Z4039,Z247,Z247⟩,Z1220,(R u48 Z2340 48),Z3319⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,Z1562,(R Z2592 u122 122),Z3613⟩,⟨(R u48 Z765 48),(R Z1760 u100 100),Z2796,Z3823⟩,⟨Z969,(R u48 Z2029 48),(R (R Z3099 u122 122) u123 123),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3969,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1022 u92 92),(R (R Z2141 u10 10) u44 44),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z332 71),Z4063,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1279 121),(R u48 Z2386 48),Z3382⟩,⟨⟨Z581,(R Z4155 u60 60),Z581,Z581⟩,Z1595,Z2650,Z3666⟩,⟨(R Z809 u112 112),(R u37 Z1875 37),(R u120 Z2892 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1127 u94 94),Z2203,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z387,Z4083,Z387,Z387⟩,(R (R Z1392 u92 92) u123 123),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3439⟩,⟨(R Z674 u10 10),(R Z1629 u64 64),(R u37 Z2703 37),Z3722⟩,⟨(R u90 Z895 90),(R u37 Z1906 37),(R u57 Z2919 57),Z3909⟩⟩,⟨⟨⟨Z141,(R Z4008 u22 22),Z141,Z141⟩,(R u71 Z1172 71),(R u101 Z2304 101),Z3291⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4105 u100 100),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1504,Z2560,Z3572⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1704 65) 101),(R u120 Z2780 120),Z3780⟩,⟨Z922,(R u101 Z1940 101),(R u121 Z2944 121),(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z290,Z4044,Z290,Z290⟩,(R u120 Z1224 120),(R u48 Z2345 48),Z3324⟩,⟨⟨Z529,Z4128,Z529,Z529⟩,Z1571,Z2615,Z3618⟩,⟨(R u48 Z771 48),Z1787,Z2806,Z3835⟩,⟨Z973,Z2064,(R (R Z3104 u92 92) u122 122),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1056,(R u74 Z2156 74),(R Z3179 u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z4067 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1349,Z2394,Z3388⟩,⟨⟨Z599,Z4160,Z599,Z599⟩,Z1603,(R u120 Z2674 120),Z3690⟩,⟨(R u65 Z840 65),(R u37 (R Z1888 u5 5) 37),(R u120 Z2902 120),Z3895⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3994,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u7 Z1139 7),(R Z2220 u123 123),(R Z3232 u64 64)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4087,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1402,(R u57 Z2490 57),Z3452⟩,⟨(R u74 Z691 74),(R (R Z1653 u92 92) u94 94),(R u101 Z2736 101),Z3756⟩,⟨Z902,(R u37 Z1910 37),(R u57 Z2923 57),Z3914⟩⟩,⟨⟨⟨Z160,(R (R Z4014 u22 22) u60 60),Z160,Z160⟩,Z1187,(R u101 Z2320 101),Z3297⟩,⟨⟨Z497,(R (R Z4111 u60 60) u100 100),Z497,Z497⟩,Z1553,Z2566,Z3578⟩,⟨(R u71 Z745 71),Z1726,Z2786,Z3786⟩,⟨Z940,(R u37 (R u7 Z1973 7) 37),(R u57 Z2954 57),Z3937⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4049,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1229,Z2365,Z3333⟩,⟨⟨Z540,Z4132,Z540,Z540⟩,Z1581,Z2620,Z3635⟩,⟨Z775,Z1819,(R Z2829 u56 56),Z3866⟩,⟨Z991,(R u57 Z2076 57),(R u57 Z3111 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3979,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1075 u69 69),Z2170,Z3183⟩,⟨⟨(R u7 Z344 7),Z4071,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1364,Z2427,Z3425⟩,⟨⟨(R Z621 u5 5),Z4167,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1607,(R u120 Z2680 120),Z3710⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R u120 Z2909 120),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4000 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),Z2259,(R Z3236 u64 64)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4094,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1470,(R u121 Z2516 121),Z3506⟩,⟨(R u7 Z710 7),Z1659,(R u101 Z2745 101),Z3760⟩,⟨Z906,(R u37 Z1915 37),(R u57 Z2927 57),Z3920⟩⟩,⟨⟨⟨Z181,Z4035,Z181,Z181⟩,(R u120 Z1212 120),(R u48 Z2332 48),(R u120 Z3305 120)⟩,⟨⟨Z509,Z4115,Z509,Z509⟩,Z1557,Z2580,Z3599⟩,⟨(R u71 Z751 71),Z1732,(R u120 Z2792 120),Z3792⟩,⟨Z952,(R u101 (R u71 Z1999 71) 101),(R u57 Z3013 57),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4053 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1253 57),(R Z2376 u112 112),Z3339⟩,⟨⟨Z552,Z4138,Z552,Z552⟩,Z1585,Z2632,Z3653⟩,⟨Z779,Z1837,(R u120 Z2837 120),Z3875⟩,⟨Z995,(R u121 Z2100 121),(R u57 Z3118 57),Z3960⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459922 ok2459922)
