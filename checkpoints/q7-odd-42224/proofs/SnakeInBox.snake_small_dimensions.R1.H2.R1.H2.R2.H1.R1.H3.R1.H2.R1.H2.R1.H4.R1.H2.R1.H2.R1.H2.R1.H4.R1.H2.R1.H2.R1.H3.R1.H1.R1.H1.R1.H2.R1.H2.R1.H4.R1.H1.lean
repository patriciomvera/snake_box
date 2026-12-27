import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2295286 : Store4 := (node (node (node (node (node (lf 286725) (lf 106114751766673) (lf 130857454854310) (lf 136350717116456)) (node (lf 7674638256168252833928) (lf 4362592305) (lf 1957999) (lf 7674638256168252833928)) (node (lf 123705863938193) (lf 62128917192781) (lf 8389615707) (lf 123705863938193)) (node (lf 129205167038635) (lf 68725718556701) (lf 3326223) (lf 129205167038635))) (node (node (lf 11074183301) (lf 16711622825) (lf 8121032745) (lf 138551351017536)) (node (lf 14228299908) (lf 117111747322053) (lf 140203907735727) (lf 14228299908)) (node (lf 2751766563) (lf 1080978823225868432) (lf 572024230804963390) (lf 2751766563)) (node (lf 1062944631225090188) (lf 69825498701915) (lf 3178801) (lf 1062944631225090188))) (node (node (lf 1155085) (lf 8389140539) (lf 1117020816129196200) (lf 1155085)) (node (lf 2214830101) (lf 468414498119122952) (lf 508967238012370992) (lf 2214830101)) (node (lf 1324114368627269666) (lf 1827033) (lf 141304358772929) (lf 1324114368627269666)) (node (lf 12819226795) (lf 436900847076114464) (lf 3211591) (lf 12819226795))) (node (node (lf 1187857) (lf 69823216705583) (lf 7584194637) (lf 1187857)) (node (lf 6375858207) (lf 6241755205) (lf 811059) (lf 6375858207)) (node (lf 468400752277372936) (lf 14967070875) (lf 3195139) (lf 468400752277372936)) (node (lf 35737416572945) (lf 7181492323) (lf 3318163) (lf 35737416572945)))) (node (node (node (lf 1327236) (lf 132504104607913) (lf 1908841) (lf 1523770)) (node (lf 369322658980069395) (lf 869299194036617376) (lf 69826572574823) (lf 369322658980069395)) (node (lf 1335331) (lf 62128917192721) (lf 8523833403) (lf 1335331)) (node (lf 1417261) (lf 123709890977949) (lf 3178785) (lf 1417261))) (node (node (lf 1122313) (lf 4228341811) (lf 62129453998121) (lf 138553498501216)) (node (lf 262152) (lf 116561924391109) (lf 1144046262788374702) (lf 262152)) (node (lf 3020201989) (lf 1744981) (lf 140754603065566) (lf 3020201989)) (node (lf 4228259887) (lf 15101321435) (lf 3195197) (lf 4228259887))) (node (node (lf 9887797121271134789636) (lf 4362444829) (lf 7449960491) (lf 9887797121271134789636)) (node (lf 88521223397525) (lf 7969930299079227113608) (lf 132507057660081) (lf 88521223397525)) (node (lf 15503532199) (lf 15101272277) (lf 141304224555201) (lf 15503532199)) (node (lf 1450033) (lf 141302345490593) (lf 3195211) (lf 1450033))) (node (node (lf 3288604689) (lf 12953575611) (lf 8389501005) (lf 3288604689)) (node (lf 6509830175) (lf 14027432133) (lf 2040021) (lf 6509830175)) (node (lf 8560081976655523119240) (lf 68725987057755) (lf 3293443) (lf 8560081976655523119240)) (node (lf 91880723694654925561987088) (lf 6644342821) (lf 3244399) (lf 91880723694654925561987088)))) (node (node (node (lf 2483200005) (lf 3959840787) (lf 7047274537) (lf 1835104)) (node (lf 46731190509587) (lf 1153027619828400288) (lf 69826438291503) (lf 46731190509587)) (node (lf 6644080675) (lf 132506252353741) (lf 68727664902236) (lf 6644080675)) (node (lf 97318390292645) (lf 139103322218701) (lf 3309861) (lf 97318390292645))) (node (node (lf 4899086345) (lf 4501284809600976371738) (lf 132506789404841) (lf 138554572243056)) (node (lf 10404224882845128286226) (lf 21878079559) (lf 62129856946257) (lf 10404224882845128286226)) (node (lf 94569275629730) (lf 50583239802948) (lf 141304359002353) (lf 94569275629730)) (node (lf 4228243495) (lf 139653010940122) (lf 3162431) (lf 4228243495))) (node (node (lf 112711552868493) (lf 1423172670513840156) (lf 16040943787) (lf 112711552868493)) (node (lf 990879889489084564) (lf 1794253) (lf 9445818464106941382832) (lf 990879889489084564)) (node (lf 1384489) (lf 16711885001) (lf 141303419248833) (lf 1384489)) (node (lf 62125695688745) (lf 8302034753247350751392) (lf 3342667) (lf 62125695688745))) (node (node (lf 10805715085) (lf 17114341567) (lf 139104396091627) (lf 10805715085)) (node (lf 6509830173) (lf 15906480325) (lf 8121147495) (lf 6509830173)) (node (lf 32438747504683) (lf 53332555767885) (lf 3326217) (lf 32438747504683)) (node (lf 106114751783085) (lf 57181181870116) (lf 3252619) (lf 106114751783085)))) (node (node (node (lf 10000343173) (lf 1564839) (lf 8121098345) (lf 2064508)) (node (lf 46731190509573) (lf 4899512325) (lf 140203907735787) (lf 46731190509573)) (node (lf 11476983971) (lf 123709085524113) (lf 69827243663455) (lf 11476983971)) (node (lf 130304007577765) (lf 139103053652125) (lf 3309863) (lf 130304007577765))) (node (node (lf 110510650499205) (lf 104466155389082) (lf 136905372803273) (lf 110510650499205)) (node (lf 14631010459) (lf 1646665) (lf 62129722499121) (lf 14631010459)) (node (lf 25841275035683) (lf 50583239688212) (lf 141304358969569) (lf 25841275035683)) (node (lf 11879702695) (lf 53332689952801) (lf 3178821) (lf 11879702695))) (node (node (lf 385055) (lf 35738356244511) (lf 68727060930667) (lf 385055)) (node (lf 2214846491) (lf 1679437) (lf 974931) (lf 2214846491)) (node (lf 26940786647049) (lf 6376104027) (lf 9482770506746634698944) (lf 26940786647049)) (node (lf 62125695672361) (lf 9445746396616225063072) (lf 3277139) (lf 62125695672361))) (node (node (lf 14026940553) (lf 140200551866543) (lf 139104396091565) (lf 14026940553)) (node (lf 6510092321) (lf 8707854109071898083468) (lf 16711884985) (lf 6510092321)) (node (lf 10994736881380318601250) (lf 53332555702301) (lf 3211535) (lf 10994736881380318601250)) (node (lf 132504104607919) (lf 4353927054535982596134) (lf 138548935098396) (lf 132504104607919))))) (node (node (node (node (lf 286739) (lf 132504104607917) (lf 127558852591782) (lf 138549740404776)) (node (lf 1812111379) (lf 4362592289) (lf 62129856929895) (lf 1812111379)) (node (lf 123708011454621) (lf 62128917192777) (lf 8389615675) (lf 123708011454621)) (node (lf 102816082649251) (lf 105181121531399715726917660) (lf 3277077) (lf 102816082649251))) (node (node (lf 13221666949) (lf 136902151184553) (lf 7047028777) (lf 131954818023496)) (node (lf 2214764553) (lf 112713432342661) (lf 140203773485287) (lf 2214764553)) (node (lf 3020202019) (lf 6107603027) (lf 572024230268092478) (lf 3020202019)) (node (lf 1062946280693858444) (lf 53332690034719) (lf 3309873) (lf 1062946280693858444))) (node (node (lf 24740957888517) (lf 3959791645) (lf 1117024664621220008) (lf 24740957888517)) (node (lf 6241394717) (lf 468418346611163144) (lf 508966138500743216) (lf 6241394717)) (node (lf 11342766243) (lf 1777863) (lf 141304224751809) (lf 11342766243)) (node (lf 16040452267) (lf 53332622835744) (lf 3227975) (lf 16040452267))) (node (node (lf 2214731785) (lf 69823216705567) (lf 7584194605) (lf 2214731785)) (node (lf 1318945) (lf 7315497029) (lf 679987) (lf 1318945)) (node (lf 468400752277356552) (lf 122060556427418) (lf 3227907) (lf 468400752277356552)) (node (lf 62126769446953) (lf 6913024035) (lf 3342687) (lf 62126769446953)))) (node (node (node (lf 1409359877) (lf 132503030800529) (lf 7584161895) (lf 1572928)) (node (lf 1220629) (lf 1153027620231119024) (lf 62129856897071) (lf 1220629)) (node (lf 2617548835) (lf 12396644407632368042000) (lf 8255266875) (lf 2617548835)) (node (lf 3288703013) (lf 139103053766813) (lf 3211553) (lf 3288703013))) (node (node (lf 2751537157) (lf 4228341803) (lf 66527500509225) (lf 131956831289446)) (node (lf 2147647496) (lf 112163609419908) (lf 1144046262788341934) (lf 2147647496)) (node (lf 10773096719422698307588) (lf 51132995624981) (lf 140754603065534) (lf 10773096719422698307588)) (node (lf 7449485359) (lf 140202833862875) (lf 3244349) (lf 7449485359))) (node (node (lf 86321394720901) (lf 8389140525) (lf 4501501009324950700074) (lf 86321394720901)) (node (lf 121506840682651) (lf 8560262138234951729288) (lf 9445818464107210014896) (lf 121506840682651)) (node (lf 15503515811) (lf 14564368585) (lf 141303956250849) (lf 15503515811)) (node (lf 26941189365801) (lf 123709890896033) (lf 3244363) (lf 26941189365801))) (node (node (lf 5436088337) (lf 106115691405487) (lf 8389500973) (lf 5436088337)) (node (lf 53330676293663) (lf 15906513101) (lf 2072789) (lf 53330676293663)) (node (lf 8560118009301034123400) (lf 53332555816989) (lf 3326211) (lf 8560118009301034123400)) (node (lf 91882494582086001678942224) (lf 7315431461) (lf 3285391) (lf 91882494582086001678942224)))) (node (node (node (lf 4630683653) (lf 1378133375235407890) (lf 66528037642343) (lf 1884262)) (node (lf 1946329093) (lf 1613893) (lf 13503521126143666995246) (lf 1946329093)) (node (lf 3615787041520735256611) (lf 123709085556881) (lf 17249050861) (lf 3615787041520735256611)) (node (lf 130304007577771) (lf 123709890863261) (lf 3326245) (lf 130304007577771))) (node (node (lf 4899282953) (lf 105015911211163) (lf 136904835915977) (lf 138555109113976)) (node (lf 10404368998033204142098) (lf 21878325319) (lf 62129856946225) (lf 10404368998033204142098)) (node (lf 92370051022980) (lf 50583239802900) (lf 141304359002337) (lf 92370051022980)) (node (lf 7449468967) (lf 1843297) (lf 3277119) (lf 7449468967))) (node (node (lf 95118293049477) (lf 1423205655862673436) (lf 130857723322538) (lf 95118293049477)) (node (lf 990879889489084556) (lf 1925325) (lf 9445818463007429755056) (lf 990879889489084556)) (node (lf 26940786663461) (lf 123709622493385) (lf 9482770506747171700960) (lf 26940786663461)) (node (lf 62126769446959) (lf 9445746397716005191840) (lf 3178833) (lf 62126769446959))) (node (node (lf 14026940557) (lf 140200686117039) (lf 132507057873069) (lf 14026940557)) (node (lf 53328528777233) (lf 13758931085) (lf 8523800679) (lf 53328528777233)) (node (lf 32438613270563) (lf 68725987057749) (lf 3178765) (lf 32438613270563)) (node (lf 132503030849709) (lf 59380607778852) (lf 3187075) (lf 132503030849709)))) (node (node (node (lf 11074084997) (lf 12752191654) (lf 7584161865) (lf 2080894)) (node (lf 10182981046450943836164) (lf 5704884293) (lf 132507192090799) (lf 10182981046450943836164)) (node (lf 93469629776035) (lf 132505178546321) (lf 69826438225983) (lf 93469629776035)) (node (lf 792728653582860428) (lf 9298167940976811344076) (lf 3326247) (lf 792728653582860428))) (node (node (lf 110512261177481) (lf 12550750362) (lf 136905372803241) (lf 110512261177481)) (node (lf 14631256219) (lf 40136939708425) (lf 508967238281003088) (lf 14631256219)) (node (lf 56627600613411) (lf 14564368533) (lf 141304358969537) (lf 56627600613411)) (node (lf 12819243183) (lf 53332555735073) (lf 3195205) (lf 12819243183))) (node (node (lf 148437157003280) (lf 69823350956091) (lf 8389501035) (lf 148437157003280)) (node (lf 4228128799) (lf 5436448837) (lf 1007715) (lf 4228128799)) (node (lf 468400752277372964) (lf 4501428942933745877018) (lf 9482770504547611443392) (lf 468400752277372964)) (node (lf 35737416605713) (lf 843875) (lf 3342675) (lf 35737416605713))) (node (node (lf 11879587985) (lf 17114325167) (lf 132507057627309) (lf 11879587985)) (node (lf 53330676293649) (lf 1712209) (lf 1153058409375531192) (lf 53330676293649)) (node (lf 102816082665643) (lf 68725987057693) (lf 3244303) (lf 102816082665643)) (node (lf 106114751766697) (lf 4353900032388126785574) (lf 1376296) (lf 106114751766697))))) (node (node (node (node (lf 141839281831940) (lf 132503030833297) (lf 1071984270166769830) (lf 139649252048936)) (node (lf 3422724115) (lf 4362477601) (lf 69826572574827) (lf 3422724115)) (node (lf 123708011454609) (lf 53331750363153) (lf 8523833451) (lf 123708011454609)) (node (lf 1053937981860438178) (lf 123709890978005) (lf 3195163) (lf 1053937981860438178))) (node (node (lf 13221798021) (lf 136352328261800) (lf 66528037642313) (lf 138552693194836)) (node (lf 262164) (lf 117111478853765) (lf 140203773452463) (lf 262164)) (node (lf 3020234789) (lf 5704933395) (lf 572022031244836926) (lf 3020234789)) (node (lf 1433647) (lf 69825498701855) (lf 3309875) (lf 1433647))) (node (node (lf 42334217805837) (lf 8389091373) (lf 1925227) (lf 42334217805837)) (node (lf 6241361941) (lf 468418346611146760) (lf 141303419363565) (lf 6241361941)) (node (lf 127004935774371) (lf 1827015) (lf 141304224686305) (lf 127004935774371)) (node (lf 16040583343) (lf 53332488618016) (lf 3342663) (lf 16040583343))) (node (node (lf 3288473609) (lf 11732417495893935505438) (lf 68727060930637) (lf 3288473609)) (node (lf 53328528793629) (lf 7315628109) (lf 549504032302579762) (lf 53328528793629)) (node (lf 6789194545579406164104) (lf 1810525) (lf 3252619) (lf 6789194545579406164104)) (node (lf 62125695639569) (lf 7181459491) (lf 3309933) (lf 62125695639569)))) (node (node (node (lf 4630585349) (lf 132504104607889) (lf 8121032807) (lf 1638472)) (node (lf 1946329107) (lf 1153027620231119008) (lf 69826572574767) (lf 1946329107)) (node (lf 2885984291) (lf 12396716465226405969936) (lf 2072701) (lf 2885984291)) (node (lf 7315267629) (lf 123709890928845) (lf 3326241) (lf 7315267629))) (node (node (lf 4899020805) (lf 4228341787) (lf 136905372803303) (lf 138553901154406)) (node (lf 1269787) (lf 116561924366468) (lf 1144045712696983726) (lf 1269787)) (node (lf 95119098552483) (lf 46734814781461) (lf 140754602934462) (lf 95119098552483)) (node (lf 4228243499) (lf 17114603743) (lf 3277117) (lf 4228243499))) (node (node (lf 95117487743109) (lf 8389140509) (lf 16040960235) (lf 95117487743109)) (node (lf 121506572230805) (lf 8560262142083443769480) (lf 8892402629997261095088) (lf 121506572230805)) (node (lf 15503581351) (lf 15101272265) (lf 141303956250817) (lf 15503581351)) (node (lf 62125695688749) (lf 141302345441441) (lf 3260747) (lf 62125695688749))) (node (node (lf 5436219409) (lf 140200686117051) (lf 7315497005) (lf 5436219409)) (node (lf 2214830097) (lf 14027432077) (lf 16913465556) (lf 2214830097)) (node (lf 8560118009301034107016) (lf 68725718605909) (lf 3350935) (lf 8560118009301034107016)) (node (lf 91882494649641645491191824) (lf 59380608024644) (lf 3309935) (lf 91882494649641645491191824)))) (node (node (node (lf 4630814725) (lf 1564857) (lf 62129454243913) (lf 1966192)) (node (lf 5704491029) (lf 5167980613) (lf 13503584176538450182190) (lf 5704491029)) (node (lf 11208532131) (lf 132505178579089) (lf 140754468831452) (lf 11208532131)) (node (lf 130303739125925) (lf 139103322218653) (lf 3211559) (lf 130303739125925))) (node (node (lf 9740205152083120300036) (lf 12752216234) (lf 136904835915945) (lf 139654620758136)) (node (lf 120409073885339) (lf 15503794375) (lf 62129856913457) (lf 120409073885339)) (node (lf 94569275629700) (lf 46734747664404) (lf 141304359002305) (lf 94569275629700)) (node (lf 7449600047) (lf 53332690051153) (lf 3326271) (lf 7449600047))) (node (node (lf 112711552966797) (lf 1564735) (lf 1941613) (lf 112711552966797)) (node (lf 990878240020267148) (lf 1925339) (lf 1007735) (lf 990878240020267148)) (node (lf 22542605918217) (lf 136904298930377) (lf 9482770506747171700928) (lf 22542605918217)) (node (lf 35737416605737) (lf 9445746397716005126304) (lf 3244369) (lf 35737416605737))) (node (node (lf 10805715081) (lf 12819325103) (lf 139104127639725) (lf 10805715081)) (node (lf 4362346513) (lf 15906611405) (lf 2039929) (lf 4362346513)) (node (lf 58827831877675) (lf 53332555767837) (lf 3326221) (lf 58827831877675)) (node (lf 106114751783081) (lf 1892455) (lf 3219847) (lf 106114751783081)))) (node (node (node (lf 13221568645) (lf 12953526441) (lf 7584161833) (lf 131954281152576)) (node (lf 117108525670533) (lf 5704818693) (lf 140203907735783) (lf 117108525670533)) (node (lf 1351717) (lf 132506252353681) (lf 572024230805094494) (lf 1351717)) (node (lf 1062946280693907620) (lf 8265136760400524181660) (lf 3260715) (lf 1062946280693907620))) (node (node (lf 92368641532036) (lf 4362559533) (lf 132506789159081) (lf 92368641532036)) (node (lf 1286173) (lf 44535120437257) (lf 508967238281003056) (lf 1286173)) (node (lf 56628003282983) (lf 990910679573102740) (lf 141304358904033) (lf 56628003282983)) (node (lf 16040468655) (lf 53332622934096) (lf 3227973) (lf 16040468655))) (node (node (lf 1433745) (lf 69823350956079) (lf 7315742765) (lf 1433745)) (node (lf 6375612447) (lf 6241787981) (lf 1007699) (lf 6375612447)) (node (lf 3837138962656239321096) (lf 14967087323) (lf 9482761497348356702400) (lf 3837138962656239321096)) (node (lf 62126769446957) (lf 876643) (lf 3277149) (lf 62126769446957))) (node (node (lf 14027071633) (lf 1144019871287689390) (lf 139104127393965) (lf 14027071633)) (node (lf 87046201075363972919820304) (lf 53331750395977) (lf 8523849851) (lf 87046201075363972919820304)) (node (lf 129204361732267) (lf 68725718556749) (lf 3260687) (lf 129204361732267)) (node (lf 97318390276241) (lf 4353927054535982366758) (lf 126455112319016) (lf 97318390276241))))) (node (node (node (node (lf 1335429) (lf 106114751733905) (lf 130857387475110) (lf 1409068)) (node (lf 5570207763) (lf 35738289045536) (lf 62129856929839) (lf 5570207763)) (node (lf 123158188531856) (lf 62127843385361) (lf 8523833435) (lf 123158188531856)) (node (lf 1053944579064422562) (lf 139103322218715) (lf 3326235) (lf 1053944579064422562))) (node (node (lf 7231862348606289805445) (lf 1531963) (lf 66528037642281) (lf 136354475212896)) (node (lf 163848) (lf 117111747289221) (lf 1080995317913796782) (lf 163848)) (node (lf 2751766533) (lf 1522266157712302098) (lf 141304358887615) (lf 2751766533)) (node (lf 3288719399) (lf 1576312652513886238) (lf 3178813) (lf 3288719399))) (node (node (lf 9887797112474236461060) (lf 8389091357) (lf 7449976939) (lf 9887797112474236461060)) (node (lf 3394345040695296950284) (lf 8560262142083443769540) (lf 132507192107185) (lf 3394345040695296950284)) (node (lf 11745435815) (lf 14899937478) (lf 141304224686273) (lf 11745435815)) (node (lf 8781505959783715651750) (lf 123710025113761) (lf 3162443) (lf 8781505959783715651750))) (node (node (lf 5435957257) (lf 11732696719070832476190) (lf 68727060930605) (lf 5435957257)) (node (lf 4362346527) (lf 3984911095072614285324) (lf 2072825) (lf 4362346527)) (node (lf 8560118009301034123428) (lf 53332555817045) (lf 3285391) (lf 8560118009301034123428)) (node (lf 62126769446929) (lf 7315677221) (lf 3211631) (lf 62126769446929)))) (node (node (node (lf 4630618117) (lf 3959840803) (lf 7047274569) (lf 1736788)) (node (lf 5704425491) (lf 1153027620231053472) (lf 69826438324327) (lf 5704425491)) (node (lf 3422855203) (lf 114912724066449) (lf 8389501021) (lf 3422855203)) (node (lf 3984712917445207425036) (lf 123709890928797) (lf 3178789) (lf 3984712917445207425036))) (node (node (lf 2751602697) (lf 8254906427) (lf 132506789404873) (lf 136355548954736)) (node (lf 50031738724379) (lf 1630279) (lf 1974385) (lf 50031738724379)) (node (lf 95119098552453) (lf 51132995510293) (lf 140203706269886) (lf 95119098552453)) (node (lf 7449468971) (lf 17114587355) (lf 3326269) (lf 7449468971))) (node (node (lf 95118293082253) (lf 8388976669) (lf 15906726059) (lf 95118293082253)) (node (lf 720662262378037388) (lf 181426532859980) (lf 9445818464107209818288) (lf 720662262378037388)) (node (lf 1035923583082487970) (lf 16711950553) (lf 141303956119745) (lf 1035923583082487970)) (node (lf 35737416622121) (lf 9445746397716005191888) (lf 3293515) (lf 35737416622121))) (node (node (lf 2951695242168969035784) (lf 12953575599) (lf 110016824881924623630434348) (lf 2951695242168969035784)) (node (lf 4362346525) (lf 14832738501) (lf 8523817079) (lf 4362346525)) (node (lf 1400875) (lf 51133398294557) (lf 3178761) (lf 1400875)) (node (lf 97318524526761) (lf 59380608024612) (lf 3342703) (lf 97318524526761)))) (node (node (node (lf 2508919334607006007301) (lf 1515687) (lf 62129454243881) (lf 2031736)) (node (lf 5704425477) (lf 5704851525) (lf 132507192090855) (lf 5704425477)) (node (lf 11476967587) (lf 132506252353737) (lf 2089087) (lf 11476967587)) (node (lf 130303739125901) (lf 121510330736797) (lf 3227943) (lf 130303739125901))) (node (node (lf 92918464454789) (lf 12752216218) (lf 128108608430249) (lf 139654889193596)) (node (lf 12483526811) (lf 15436677319) (lf 62129856716849) (lf 12483526811)) (node (lf 1368103) (lf 414377900465750036) (lf 141304358969585) (lf 1368103)) (node (lf 11879702699) (lf 53332690051105) (lf 3350935) (lf 11879702699))) (node (node (lf 918828892453732493) (lf 35738356244527) (lf 7584194667) (lf 918828892453732493)) (node (lf 990879889489035404) (lf 15705260236) (lf 974947) (lf 990879889489035404)) (node (lf 26940786663433) (lf 1794139) (lf 9482770506747171569856) (lf 26940786663433)) (node (lf 26941055115281) (lf 9445746397715736690848) (lf 3342673) (lf 26941055115281))) (node (node (lf 11879456905) (lf 17114325179) (lf 139104396091597) (lf 11879456905)) (node (lf 6509830161) (lf 14832738445) (lf 17249018089) (lf 6509830161)) (node (lf 10994520702001000833058) (lf 68725987057741) (lf 3162383) (lf 10994520702001000833058)) (node (lf 132503030849705) (lf 4353927054535982596166) (lf 1277980) (lf 132503030849705)))) (node (node (node (lf 13221601413) (lf 16711688377) (lf 8121032777) (lf 136352327729216)) (node (lf 14228357269) (lf 11953868503918762827780) (lf 132507192058031) (lf 14228357269)) (node (lf 24741763391523) (lf 1008921229187940496) (lf 572024230805094462) (lf 24741763391523)) (node (lf 1062946280693907596) (lf 1826911) (lf 3309867) (lf 1062946280693907596))) (node (node (lf 109962438246537) (lf 4362559517) (lf 1080992019110232232) (lf 109962438246537)) (node (lf 18143888236565) (lf 468418346611163204) (lf 4169459615997977296944) (lf 18143888236565)) (node (lf 1324083581899038754) (lf 14967054535) (lf 141304358904001) (lf 1324083581899038754)) (node (lf 11745452199) (lf 53332622934048) (lf 3162439) (lf 11745452199))) (node (node (lf 1425552) (lf 69823350956063) (lf 8389533805) (lf 1425552)) (node (lf 6375596059) (lf 7315529805) (lf 811091) (lf 6375596059)) (node (lf 468396903785332744) (lf 14832853147) (lf 3187075) (lf 468396903785332744)) (node (lf 62125695672337) (lf 811043) (lf 3277151) (lf 62125695672337))) (node (node (lf 14027202705) (lf 1581121) (lf 1135037413930401964) (lf 14027202705)) (node (lf 106113677893777) (lf 62127843418185) (lf 8389615723) (lf 106113677893777)) (node (lf 102815948431523) (lf 51132995575837) (lf 3293455) (lf 102815948431523)) (node (lf 132503030833321) (lf 130857454854342) (lf 131952670539816) (lf 132503030833321))))))
set_option maxRecDepth 524288 in
private def p2295286 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x185407c81e3047a035c30382870082014c12b82590ec615e43bd85608efb1de430d85330d4218423bcc61b0a6a182a3bac5090ee3037405241a58eb213bc284877104b608fc11e85210bee181c3bc87750116023c04b80d7009e014c3bd8561034a039c1d282870c22078c2a28614834b15e40d2805e8ef70424004477584b61de43bb87748ef3078407a82868eef039c052477589de142412d85210ee61a8430885450c2a1d742efc57d0bbd1dce191835906651dc63ac84ef0a12182c2a485470842184430a82630eba0fa42bc876f805e1db607b80a887d30fa43b5c08f012e1d842b043e98e9a0fa23b4c0f70ec51d9e191836707420d6a3b2c02f014d037606d80dd0a4115de2bb80fc8ec700bc0f2830900dd1d86107876084c714241d282628ec304841ef832d09c91c7626184bd06021c723aec50904c2123428f43e987d2138c1078211066a0a742b043e987d21d3c3ae869a87d304840938561064a13941f483348ebf1d3c1f9875d853616ea3adc4610b951d6630c875789ce185a263c271051e131c2954755891213cc28e47538142035a3a8c3c3096e148a3a7c45707ba0fba3a6c32306ce0cca3a5c4c10772148a3a4c4850e8f115c25e426384c614823a2c0950d411d0e10f87418d6a0a4239fc25d04be15a239ec30d0abe174a39dc12507dd1ce622684a68e6f078c39ac0f9050d0ec61d883468e6702541ba83328e63142438d472f842e100a396c1d908c61b32395c29707e11ca62b5872786ce0dc42e84725890212f2391c39f0e430bec1ea471f860a0bf438a471d890a16ea38dc4f30912147a38cc2fb09851c5e23c85148e2b0e841d2864c8e2700bc07b80aa8e2300cc214816282e705cc1f181128e1f11dc16b470d864a0cca385c4630d451c26284851f046206bc22485ed80b617b424946c986021932343c2b5059119a601986868bbf177c1d345f589ce18622f9c581056517c625184528bc302d409a45db84ee08d22ecc0370101173e1ee84e48b870f7c27245b7833e11cc16b44c5838a13122b5c5b70ad516d62db85b48b5f16dc2d7459b8b6e166a2c9c5b70b2516362db858c8b0f16dc2c345758b6e15d22b8c5b70ae10b3e2f082ce80b7178402d40058bc200122cbc5f10b2d16fe2f885c28b7717d433445618bea15822d8c5f50b7516a62fa85a88b4b17cc2d8457f8be616fa193c5db064d15ee2ec8326859f173c16742138b4a084a02dc57f00b515a62bd805a800b15a4002456b8ad60012262c527089a13142544685887a1b2233bc40d0ced033606686848e0f12241ed83f88afb15f402d45b38b660992381c26f0daa013c06980d7014202ec003802105aa1c0a382c361017515862b080048e07061c0cd470189fa1bea37fc06702c51bf61cf852e8df70dcc288465380f6194a37cc22504351bde1d5852c8deb05fc11a45c9859e124c2e485f50bcd1bce1cf83468de3060411a46ef89fa1442376c1ef03fa017a375c4fd0dd3117c28846e7840a07cc02f46e5817208da2f5c04f0ac9162619683308aef016c2bb85f30b1116ce2d9805a8afb17ac2be46e384aa0a3a370c0e3051d196632c805f03e20a3a36fc02905990cb626f832d07e11b760a3821a8db7134426982f5089a0b5a36cc2550daf120428f467d886e19f236ac26f00bd0ba610382e88da709ec02f46d189ba0cc2367c20700bd1b3618184c28d9704b40bf819a828b04b40a2817f02351b2610586c7807605aa362c4fd0a4116f62f885bc8d87052420085270435156627d84e70ab117462e882ce8d830c1416146bf88a2133235ec26904351aee1f083e30c811ae626e83328d4b0a5c35246b786060b1235ac20103e2017a0f4c1e90b43168402d46b381e20f122bcc57900b51ac61ed83f68d5f01540d0469f80aa1a7a356c13704351aae02d85d30be615da354c14904351a4e04a86928d4f0c0c1e245cb8b960b3a352c3db07d91a8e14b841b07e51a8607c80a48d2b04dc34a469f8176035234ec3750d2d1a6e1f884df06691a6607880a48d2f0a5c19c469584aa086a349c0f10d2300cc055468f887a134a2e6c1430435159e16785670b991a3602a81a28d1700cc053468989b60fba343c42906060b0a2e3c30106120b3c02385c70be615ca09ac269046d04c6098800702691a161af80b88d07016c13385b38afa17ac2d9468180f6017a33fc3a9068d07de0fb805e8cfb0ad4325467b856a0ffa33cc20d03f2017a0dec07b037a017a2afc55f0b8e0b3a33bc3db07dd19d60f386738612130a338c44d095207140e182348a4b0194031828682ab0554085813e8a47149426a85228cdf013c336465f83f6197a336c05f0ccf05ec333466b891212ea334c5c9059d199e13a82348ccb14cc331c3ad0a591986096811a8cbf04b40b2465d82fe08ea32dc26b00bd1966139805e8caf0f6c20683f08cab09c429546538376017a174c1f500bd0ab616682cb05d20ab2328c2b50805193e1ba83388b0b17d42c2459d8bd616722a1c60b0c32150c30b464d80b60b3c2bc85f50b91192e0a484028c93016c01a85770be615ba323c04f034516062e2856d80b615b42c0464586f60efa321c0ff00bd15960d1819f022e061a2b1c0050aca158a320c005059e158c2f885ca8b4315dc2f985a08c7f040402f463d82060a3a31dc297066118e618083790789) (q (ReplayFast.packedGroup 6 0x9fc2fb82470a851ede23b847105ad1eae21b87aa8f6b1ae428847b3866a137c1f6436b86d60e841df432787ba0c9a3d8c3650a291ebe06080c507891eb624b867a8f570ad420246db86960d1a032c06500ce130a0dec271051a06f4145449b80ce018c1e143d783fe132a03bc0f900eb0dcc1df403d86aa152c18b82c7059a007401e807500ee126c1eb835d0db51ea622d81210c811e9e04780970ac11e9612a80e305111e6e07f86d50f351e8e21a864a8f3b1e741f647a184ba097c326444f891a12143264415860610543354187825e014c0d1819b089e061a322c0f10c89149e29381c504f91e7e20584f309121ac2383c40b0e0d1e7626d85108f371ad41454799896e1b24282851e8f2f0d0c201478f8a0a1e3a3cac25d03a60a1a3adc4570eb51e4e244871b0f23148c28287148f1f141c326478d8a0e1472364c3090d911e2623184bc8ed300cc054471981fe081c148420b848218220c2c1bf023206120fbc20b03ed16061fc83f7027a160415847138056024c05540fd88ba03f2381c45f090e0a5c26d83ec8cb3080c14745eb893217aa31ec3ed09be0cc224dc54b062e0d541ec41178c1a10cc30940898842022430440fd87ba1cea059c49b099d0226307875f048e02cc3c282450c0e17dc044861504061c0c1474089848e17dc12286070112115435a828f0daa013c06b819f0346045c01080088113091430382470bee140c24386110c7a186c232827f0a220db43898659090a02242e8808b011e025c2b580fd01ad1ab602980088cb312f4356851e8c7b09c432c863c8e2713bc30d8271075a18f41ea81c90e31196610086588e13084419284e48dd306cc0d5815a8d5b0724371458787ba0fb2044c5030a220df41b68373048e02221f4c1d107d10f9624c852887c71ab40ad43278b960f7c2b140b3816618220bbc3dd0e9212140e88177089508b62e585bf056107b60a5840082bb0a74093869a827305040ae40b38ebe02cc30740d98ad60c9a059c0d90a06090412282470f0a18542fb85510a7e184430d837309de098c288822d08b602cc17182df06720cc41e2808b011e025c27180f701460344056813904c2147c2488708827315e402d85610b4607b42ba40b389de1744059808f012e1da2059c5bb0b8217442c384ef04c60ccc19c87130d2e0c9414e864d056202cc2b5826102720f8a06cc45f07ca091c2fb82450c0e1e1413f850308ca14441b9836d0c22172c2a0861b01b2022c047809701ae158c07ec0530ef50366281851106da0dcc23280fd01b202921f2c2470f0a09fc28184590a220dcc30885410c3613bc3ae8485097a147428f81e501c208ac2b486e90896023c04b83e50ac51e16120860a8ed31d842b547658b4607b22f2c2cf0bc908b628183a10ece08b4362458d80d202aa24ec323066103f62e8858d093a03f405246e98aee0292270c39f08a214ba044c0890149121e1b986e888cb0df40acc4650a2103660f2806b098502262c5848703a207942bb80d9014e00ac0ac83ef0e9e138426b84df0112177a3b1c5d30615162e1ef8784890f130c25e806b090e036434580a7061600ac2ea856304220c94044448781fa15dc2c584870b751d7e02085fa8e4b03dc052472381ea15a2355c2b107f51a46015812702c517a607885dd812a02922bac16302160582263c1590151127627787748927039c14343ff82820582020c0410c310fa624384bc84871d3c3af84610b7508f604780a483af118422b83eb0ba215ac192808f0669072e25e84c303660696355830a808f120422940418c1e06943ac8609008208f421084ef008e025c04785090a2a115430a847108ee11e416b860706ae04941f9832d07de0a6c1ee85de82e3075c0b140478a2a115430a84790c0e090c02340ed805e03b4055404789de1dd428481250d3619dc1f7829b053a137c1ef83dd0666011c2ee851d0a42098424985e90bde165c2b6814103ae056a023c3670e2616ec2e885790aea072c0b88047031d0cfe24e8612847b010428a861b047a182c2638614847b185423c80af847a181a020c4f5084e1c9427780af0116025402085f70c22145406b845507d2182c19f81c903b20a3c303804f0da90cfe25784c3097a0bec240848907b20f54309834d067e110c1ff43e98a12078c12d84c30e461482020c095011613bc21385090eba098c2fb80d700821da41f440af89de109c284875d0eca1dd42b685e30ec61a4412a825b0a2a115430580af03920a3a3b1c4ef084e1dd4284875d0eca0fa61f485788d231d8c29040af8ada175c2bc8509098612f43be830b090a1a442dd80af0aed1c96213851508aa186c392878d0c161954240878909791e3622a81e30986184417d83d5075608f43c5c6070f0f11f423a82d68e4b186c392860b0f0e1e260e48271051d1e1e21387250c16186c25e84810ca91c9621381e30e4a03e430d877904aa14aa0d2c1a50c111e1609083ee8f0703a405240f381e60f1238ec4c30e3a0c242bc45dd8ee60ccc1c1c5dd07051e060d5851e82bf00cc0af477f86ce0efa1f1c20f0e120f8c1fd477d85ba0b6c19c477983c60a1a2efc5d10ad6170e10785c28bbb0ccc17083348707159c2ee838286b71dcc2ef40af864602bc1b7877306b51d8e3b983a6834b06943be808b012a023c04b861b0ef217dc29985310c22) (ReplayFast.packedGroup 6 0x35c067802706be0bba3f7c3a507420a5c1f8870d09b60f741b883b70a3e16ec14386e903c215e23f6c2970cad0186030866c8fd708fc304479f80da0f0a3bfc3a10efd1e6e28f87c5091e1c523c3c4db0a320fe23b1c2350436053e0df814e8ea70a0c1df42dd850e0b741e181e10e791d2e1df82dd06ce16ea3a1c5050b951c6630c824b0c0d02be05786088e1b0a5c2c486968df303ac1df46f3841618622e4c7db0b921472369c1f501a11a1e26c829306610e6e1d7852e85df0bbc1cd43d788620f5a338c54b085a13ea32ec5330a5119560fe847d0c8d06f629a81bc8ca713ac31046238832107c3114651861a0ef231bc21f037918d6369852b0942017a0dec1bd0ca918be3cd874282d713641b9863a8177033c06b835f017500760978169003a006419e407f80f201fc0b5462d87121cb2315c43909f500f615a803c8593008c164455b8a2a139c2ad42dd877e0b741e1434384420d0c27d4627801a1922302c1490f5503ce18480f28c03087410d45ff89fa121a2c8c0050b2204aa060c0c501820efa2fec58b028112ae1ef8112888711842e844338f4e15e2203c3950a290f5609787dc8677049433b41f587320e2c16b4191897a064425d41bb8e32196c0fa40478fa2017a003c047000d04562fd84210c2d001e0bf866f022a046c19d8006833318142fe85ff091212f208dc6e708f6067a003c17f0bb6046c003412d81c60a1a08dc7f50c290456386817f0cde0b5c37a8115033e114c37381bb008e04b208ac70d05ae11cc30a80470dea001c28687f8808f05fc08a86e70296046c02381990c29011e02380070a1a13b208ac17f0bb60514023870d0cde067c2db83d5022a110c33881ec87ab1c340bf814b0cde16dc0cf85db056a19c4203411582fe067c0a5811b023a045430a4199808e04741ea811588aa04540cc860e87ab011c0bf866f023a001c0cf86e70c2a0454307845f03331a8c30640078cde05fc38687ed0e1a0664003433b84aa1bd20d0c79f0eaa0abc379412d8bb612aa08ac4330ca1001e30c817f0cde067c35a8115025a001c273861e825b0454273862e800f05fc337819f046a194c02380070ea605fc337819f034204b411a81c90e1a0e541cc82d70676114a1d8c3510d0d0cee240825509ce180431385db0c6a10743a58286822b04543f78614822b05fc2ed870d02fe19bc19d80470c1e186c0e4862b025a04541d884f507aa095437c43d58c5a109c0e4862b023a0f540b1815b09de042414385250c6e123424481410b2a1664121805b0a0e037231bc74f09de12f4381851f0e96118426d850707e20a5c2af87628c5b0724315812d0bf518ae386817f0cde068422a87870c6e106425e84890c5a052c08d43d58c160ec6386817f0cde1ad419dc19f03331e1c30c404789d61864386817f0cde011c2db86150e1a05fc33787fb028a17ec02385b709d21bd40cf84550c2e108427581990bb6186a0ccc2550a2e13bc13485550c161bbc0f1828706ca130c07186c505f60ee41cf80cd87aa1842023c17f0ff61ffc08d86f5028a19bc27584e90e1a072435a81990ca606ec32e805f0dce01fc02380cd01ae0d941cb833b0be20b5a19dc61508be1bbc30d40cd82360474066833b0be20b5c17c829305421faa19dc55506760f641d882b50c55011e37a81bb0ca6017c03f86e702fe1fec3ff811b03321ad40e48255028a17ec27584e90e1a18cc31086310842176c2aa8637050e011c39a862906920f62023c38f072e18a416b80470e951ffe0a587fb8ff61bd23fec11d07dd1fee27587ef0c2a1fe612a86190c261f0c3fbc2770c351fd630987c30c351fce34485108fe318540f185fa8fdf05fc337870d0fdb1b9c2db462b8c2a183438885fa8b6f067c23d85b68823185438d86128817102c208841d0c55102e2ff840b0bf91fae2fd87eb083a108c31147eb8c2a1fa622f83f28e1b02d432e415d812e05722e3c08f0e1912c628383a10a3a12c41de418f8b8e063a3f3c7d307ed1bfe03686fe8fcb107c3f1c2970f651f861b983388fbf11c428a47dd80a6068a3edc521036a14720cdc17b03351f6605a82368e5b02d41b1470388321302367c41b0e0510a6214872c8d4b08743674187800e061a020c151008100f621c803c82e7083c0b9440f881e1a922a1c2210a851d9e28387668f5b10bc3d647d78a8e1c5a0a7c119029d1f5620b81e302b5192e0bd8234897310ec27d41958876152c27d41918972192a065c4750a29006e0268025003606440ca823701020be406580b886830d141a082c88fa70e8411641cd88c6073425e47d1828e09d410d47cf813a00223dec4630f7907d6145828d03ea190a3e6c0950d391cae20783db0e551e8e18280fb07890d0e1a187a28f9713f428e417582ea112a0b2c01d02c91f2630c87c1848a181a293c1490802149c10d46cf84d2086c0a386cf0f811f1e244845f081612f23e2c4f304ba124428f47c389fa1c6a3e0c64305111efe134828a8f7b0f6c20583ee8e0313cc38346c387b6102c1fc416d89d2183a01dc03b02d9192e36484b70895150e21a81490c96086c20081c500be0d0c27d86c309d2139c2a186090e0207f40a287bb82ce05ac00d80088e031eec254854b0c22186c303860f0c3211ac38047bb85aa11443dcc0b90475150e1138149043610d420084f50a4e))) (q (ReplayFast.packedGroup 6 0x1c6c3aa825f00860fac0eb832306b20cc20c2c1850c2906561be8522830b0fd420584fd07ea145c22f818503320a0438d418588be12240f184bc819f139c0674167830a184a067c0cf02cd061621d854b0685033e00280cf04420d3c0ca41678c2a18640b380cf000a061430941a5852e106c3d983ed011e025c1934185886a145c13f82210a86052410d8401069e071427d84a904fa017c26284510496181c33781fd033d059e0b386188017039c005402d852e1a8c16283ed0f6600b41ef808f0b21059e3e182810f8d046e1c8847d0a29033e27380cf0be903ee373868c819f03ec067842d000a152c126820b0e3217dc08d866d063a059a08dc54b04aa096c30486f10fb20b5c23d83110959033e00280fb019e0d541258607049a082c2fb866d02360c5c21c854b02cf081435f411b8a96095412d86090fb2046a067c2b7000a03ec2a5824d0bee092c303820b000e0d3c33f811b04ea18fc02f86e70cde002418e8081003216dc11980ce82371bc416b8311072601541ec863f02f6046a08fc0e70e4504462ba83fe81f717d4030c6150bf603ec22f82410c1213f400283b30e32107428f848508ca14441b681110abe174c0f180610616130a088c4fd03c6107428f848d090a130c17f83070a220db4249864c81f7117c12d860909fa107438c84650a220db403080fa821f001c35680d681f7078c3a487a08087105c0f187d502c604f401780330349005e0218129005a005a01dc43d03ee00ec0a38166807710f40fb803b00bd03ae0ee8788818f061416a86e4815b04943de4005800a1842007c2f1004d002e07a8578800b03ac07d811f000a03e416e81db012a023c04b81ef0b220dc4195810f02220754272400581f20294075811d01f6186408f85fb04aa096c3048237015a003c2fb80670c0e03e43bf808f012e002c1b8832b02460c9c2b1800504261d0c272400b812e023c08e85fb04aa096c30480670c0e08dc05a823501f2145c005861507c618343d1873f0246158a033c2370de21022007c0f9012a0dd4063864f001e019a204c0b50cda195416b411f81f203ac08f84c7050d047e07d80f90e8a168c075825b04ba097c350808f0ede1cfc2bc85630b52047c12941db83b60b7607c818b050d07be0f784430789076e07c877f050e02ac29282dd06ea0dc40ea81db0a420e9420442dd8d7207ba033c0f90016019a07dc0f906e613f428680eb023a1bbc12687190416092c2fb82dd0df20f1422380fb03dd111e003845504ba116430a86e70fba002207dc37309fa03e429086ef0a3e1cd407d83c5088e073c16f871481d7145c13f80eb0af91b2615182f88d7f13f436b84d08b47025c3cd457d8b4615f233ec12f0011168e12d860904ba097c07c86190b461c6233dc17b0b6d15f630c8373049615f40a884fd01f207ba2bec61909fa14841d285fb0c3203e41b9873501f6073c2be45d7806610ac0b145a380c215f61b984fd0efe148c326855b88b61442291c4690a21116622c86c883df14841d082dd03dd12b637384d2870703bc2ee410787061ae2051c1630dd2028c1ad407b80f6041a0f3c1e7050d110e26e87f503a910260ea878103d5075628485050a0e05be12985af0ba103ae273861101f2185c3bf80eb03aa18543ca878f03b6095412d825f0c1208d40b7800b06ca156c22a84190cea1d4a005c25f01f21e541e286a7061202a4052800b0c91076e14381e70ea1075630880eb01f212bc0ea85f7012a0dd432780ab001a019a0eac6110c2e03ac2fd80f903aa18340ed825504b6182411a8237016a0f8c30685fb0cfa184c32b832f01490f8e0fb843d078a0bec1f182d70cfa11dc26681c309590f8e23886be83b717ec30684af0c2e1844286828703c21dfc33b81db031a0f0c29184470b45078633e861283ab184430b81d5052e107c1f8869b07be0f7404b808f0e5107562f2861681d7139c308874502a2089430b861101f2143408a81d506e20f8c3bc86150e6a175c07581cf03c21834309842f0cf612043c8851e83ab057407c877f02a20b741e281d50fe218540b187950612110a0eac3e301f20f1417d82dd0a1a1cd407d81c903aa073c303857d0af211e42d682530a12147c24084cd08121dac350465188ee14522ebc2970fde0fc426d852081d7076c07545718ada1c542eb8650861b1204266406786720f1405580670efa0af418680350ae2175a2b7c55f0add126e24d80a88ff319b410286468fcf00a40b4479b805602aa2d0c4350685110e2b685a10e3a1d2422145a18836107432441eb8b4207aa3ccc29b06711e3e1b8830107891d463ca82870a320e943a847538f1e193422783dd089507be0f7851e85cb141c1d0852085c30b8417283f28df3141c1d087530a410f8e12a828107c5156621a85588d63103435845e5883e1c3216ec3a50df107be14383c503560b7207dc0fb050e01b41e2419b83de066a2d1c2df05551466227878f0a3d11be29185210a0e113a16ec06d00b61e642d181ea83b70f6c20683a10cae0a5c14d846f0a3e1c6c3cd848f05ba03ec0ed828688df141428c87e6855b0ab401282ca86bf049c1af42dd8cee195c14d82ab8bca11ba075c5210a46137428285070922122416e80eb0ff1007e00f82aa8ff303ec2b6878f0e4e0ef43fac2db06611e7e034879e86bf0a741f842ef80a6) (q (ReplayFast.packedGroup 6 0x176298863508f20814295805d0bd50386087825505020a0c00286650c2200642fa86090fb208d405e8617022a046430a84190f1e04b408f80e1047a1e0c1df8097065e0d9c19383ed08c6115c0b7412d84aa06d40e684c1097a181c17d830308aa1bd4378866f0c1a002436482d6823f0a0c3418267061219d42da83c508ae1c9a08cc36507320efc27082d6822b14c4296852b073e11441df82d706ca1942087c0190c3103ee2b2804f00bd03ae22881c3094d01de191833280eb1074092815a80a317e41c986288033001400c861a8047014437683d505d6176200cc2410032008c03b86150c220dcc07c850d04aa18241268719046e1bc433386f50bee02d416b805f001201d41e286a7073e0bec306852f054600e41d884a6801f013c01b86ed025e003c346407784aa14dc296852b0c6a0ebc24c82d704820c5412a850d0c12093438c85db0bee001c23d87f900360022011c0190c22143412a827f00ee090428682550c12093438c85db046e17dc378866d000e02d416b820500120c5423d801b0c8d006612a850d049a082c38c85db0bee199c33686f1000e013c3ec863f05ae00241c98313021e008c00c82f903260202073c6e7099d01de2ae852d073e01da030c5390cc5010e19383f0801703ac19383f10f520fb2002c03d09de00140058043049202543f580f50c2a181c2a284790146046c1b2838705ae1ae40c082350db2114a021c03d09de00140058115008600f427780050766002c30a85f70a8a0e5420387df08ee039c16b8255016a1cb411d839f0382148431f806101161b4a021c0fb007a13bc02185fb0e3200f427786190bee13f408c845508e611ec28882d706ca1cb41cf86c504aa1f6208cc00703fe0f5400440fb807a13bc002800b01f6045637980af0312012e025861481f700f42778005001603ec0a884ef09ea18542fb81150a8a012c1ca80fd080e1f7c092845508ee0b5c19d83f307de0d5c396829b09b60e7c2e440fb8c321c6401e84ef0086054400285f7000e03ec099802100a604641c4839305ae06042db82050cd9046608780d50c7e02d4373867a81f7046412a86f10fb20b5c23d80fa823313f401e84ef0d8a0e7c3fc845508e611ec28882d706ca1cb207ac24d0c3103be186851c809715142fb804b0c0d03ae1b6849c81cf18542fb8545072a101c3ec80cf8fbe1c3a051c7170c0d00f630b84e70079019e15082d6807b186401e84e900ce0d44307800b019e185427984390c22184c1b9820b049a1c6415a85f7000e002434382cb007219b201ec4e900ce183c00580cf0c2a13cc30981670079019e30b84e700ce185a049c01f0679019e274806680ff0fac160407d857602a2033c07d00ce183c30c860d02d6184203ec07f00fa183c06784f302cd01f603e860e80ff01fc04984f30c1e18342fd8613052e00cc211834f085a19c439782af0581024e067816c80ff05b403ec00b0c29019e067860e809711e420340478b3617ba016c46907d9002e033804b0c12142405184ef000a0ecc3ae8521030a08fc049802d01ce002c2b687a70bc603bc2e1402d865212bc023850d0096019c05184ef000a182411f85f7072a01f40a885090a3e120438d8613050e077425984b7096a00b4302860c80fb1fc4096875e80cf012c12d86088097011c1c180a309de001402580930116023c04b85f7072a019c303810f0cce18fa033c18503ba118c14380e7083203ac24685690ac6048c1ef83ee809709541c180470bee012c03e8607000e19f4033407d80960544051841904ba097c0ee846301d6130c24084890c26052403f87ab0c1a1c2c18381230865012e051804709de00141c185f7072a095420c823504ba13d4257827f044a1fc42fd821b026e053c0df811902c21c0431f805f001201f4014804b0c1a035c1a682b506320b22051c757008d024e2778185000a0ecc03080a280ff029405387b30fc603d4313407d806602a40888597023d011e257851704fe010c26c84f309de185c309807d0bf610d411080470a4e1682023c2210292150c21a84af0fa2011c03f87970806156415a83450c7e18341e883650c7501f637984af0086186412685f70496181c00384f30c2613bc30b832908be024c08b860d06a20ad4004866d00720b3415682cb063201f401182ee8127107426b829707d9006e168801a802f024c00b406189fa018200bc299002d02260a88088833313543c3401f85e6007a083c4df066d028e3bb80a28087010c30c40ef86460e9a021c61509fa010c077824b020e1b1428f84650902121424681850332023c04b8411029205443d586230c1a0a5c22f86a307da0f7c2c841998eee1dcc326418581ea079a083c0cf0c2d03be12d86090086092c1268255000a17dc3038007050619f437887d905ae01541c980a50116043c0cd863e80c3141428380608147147c290848d06b5018626e81068087010c03086310c06033c3198199084e078c14380f501ce03bc00283b3030a147c290848d06b6028c00581210f4d0666067863304be09740f18427050602a401785790b521cfc2cb825b0bba094c09284630bfa056a0c2c18508c2118c0ea418589b61cec26183ed05b60752021c18507ea102c00283b30c0618c40f1848902ba1c1c3a484c1097a04f409d82df0086141c2e585bb0ac6002c11e404385be) (ReplayFast.packedGroup 6 0x1f043df8608871b088c25c438982a612f21bfc21d06fd059628981a2804b00940b24387843a1b5417486c6870b16fc2e5416384120a22035c3bf00d60ef2042c21d04ce058c0424227843a082411382830515089e1418162814f089c0444063814a018c0534107843a052435e409981320a74083835e870702842c5851109b60fb41af829b0c810dfe36a86dd00bd0dbe20f829707da1f8c1f9858709be0f7c0088091066215ac1b7837f0ba10d6e198833906460c9404c832d0246190217fc39f05f60bfa1acc10100bd0af639e83c482c71b5408280fa80cb1064032408585d20a2a032c463024a07640b183f30986019400682bd01090d560ff868e85ab0b5417f41f783ee1b121a9c10500bd0d3e2358676869b120436a82cb099d037e15d827101bd0c7621e831c86930ab416b41c38506070a0eac1c503aa1b6a1a2c105041a0a3a1a1c29f066f16f42e5432f8b620a7a031c0630aed0ade15b82f88657041436a432183b21c420eac1870586096417981c503aa019c163431f838a1b6a18ec2c309a50c6636a828a8387041402f86790386134203dc00300f5033e20b80ce81f7087407d43178766154a18ac3b30aad0c4e1d9839c86230ecc18f430d87a21842183c3d30c210bfe1e7861085f30f643084105820a1842179c3a90c210bc61c4861085df0e1c30842ed870a1842175c3490c210b761e6861085ab0d3430842cd87961842165c31d0c210b261e3861085870c5c30842c18792184215dc3ad0c210ade1888610856b0e3430842ad87221842151c53d0c210a661c78610820304043084285872a1842141c5510c2109f62a2861084f7153c308426b8a821842081c1030c21099e2a4861084b30d4c30842538856094a12bc34f0c21094e01982c2847f04ec2e086aa84670874144422f823a00ea042c2db053e021418540c7818e047a0f6c149043a1a1436a81ec83b705240ed4185833606120dbc21d036d08860cd8547041211c40d284ca83a7087414541b784d208d407d87bf036e1a020a5c14b03a61b6410d421380621b020dcc28d03721a02105c17f000e1ee2102c3a501ba0efa0fec1d9097907e633c828e83ef13bc01e40eb87ea03aa0fac3f50e7107be1fa876283db1aa430941e787ae184a0eec5a10c2505160a2861283b71eac30941d58f5a184a0e9c1ed0c2505360a686128297052c30941c5856a184a0e1c49f0c2507062528612837f128c30941a5892e184a0a4c1490c25067e1fa843e833710c43094193886e184a0c8c3f50881061e2178612830b101430941818806184a0b7c3f5056d05ae216861280ef0db403b416785da0c820b0c5ad04a1056e07b849a829f19dc00a83ec826703dc1e24047808e1252096c4550fc9047e134823482370c240f284c28233117c3da40e586ea039208ac21f0c5d036e13480da821b045407f86430cb6043208ac28d0522083432d41138a020da4288410f88d604943f9410d83f20a2a072c0e5077d03ee174829081bf14ec29640db843a1732036c0f7005e0f140368162819f122c09e83fc81970e0428840c980621db205dc1e503a21932050c4ff0ab502162de85d480eb09ac325406188321fa2025c1d900e900d638086950e35006e04284e48033036c054400f82da0016002861b001e00643f585f68033003c087801b003203e43088285015e14cc1ca811b0096032c28a84550832032416b4019801e02bc087801b003201843bc85fb0142182420c8287030a074c052808b017607d401a40bb8c22029404b808f00320a1c0e981c90f1e06143bc85fb015e111423a83d5015202ec1b386a7077e0e8c32440bb8ef6190201ac61103921e3c08f82d106ae02ec22a81a5006902ee1ea80fb028e09ec1cd80090386198201ac78f0312115423a82d706ae02940478097064e0fb41f7832f0b220efc1e2820f021a12dc05d80df015208c401a850b0add02ee0c8850b0c9902863bc85fb015e0ca429983950236032c16b86f7050e09ec0e4805f030e013c08080a101750186087800f009602bc30a85310e2e0d941cc838b019d012e0578189017a012a007c00f01f209dc08786650c21003e00785dd0bed003e13b801900c21de4089800f0bf5044e00c80610c0e0774143406184ee1f6408785db0c2a045430a80610c21033e30882d7077e0e7c1f240618a620e542038061019d010e1b88367065e010a03fc2b300fd043e00d84f5065213b2030c3ab0c59006e3ab801a801f001c007401b81ea17dc30b87190de6043c2fd8277000e006403082350fb20024308817b03020b5c029873700be1854373847b062a006c0d1410f8e321bcc07a85f7000e09dc007c66d0de21f6411b8009001e0b5a01bc037025e009a070c3710f3103261ca83ab0dee197413d84810c7e1c8425f407b8d760fe4224811280bb04842b04019800a006430d402388260fe2007c0230192003a00cc019070617da00cc2550032043c2fa86170cca1844141828104fe0384113822f04ae0964057805d0c2a10643c78119061201ec1ab839b0c9a12043a3411989820f0c24086fc80f718443c782270af20464096808b0f4e01ec16b844508ea17c43268613064613c42e1407b873211f402a80d700f6067a096c5790e9a19341218445023a0b5c23e86ae823315e408c80a50116047c22284510dfa1d2a08fc69f05ad)))) (q (q (ReplayFast.packedGroup 6 0x14ac30d426b84d6186a0dfc1bf0c3509e613c861a84e709cc30d41c18382186a136c26d0c3509c6138861a85ff128430d42ef8932186a16ac33f0c350b4629f861a857714d430d40cb840a032a0a7c3db029d0aa61d8839c854713bc28e41fd884e07f20b6c37d02d9008e27880228207142c0814299884a1ada13ec41b071d09de20e83ae84930c8c1e4416789fa147a026c209063900de0268036822b04541ce407380e6059a10dc3590bed060e0c1861a841f142427786e904c2147a106c383009a04bc0d141dd800a183a0c1c277054905d616d82df07e504c6151861a820b0d2c0c3831f038a0e7c1e180a905f61b7a009c367002502be27e84ef05060b2c082834503ba0954066851f06ca12043778455015d047e3ec85f681af035c2fb410388ba05d205bc38b0bed014602885f681670a6412685f6815f0b2c10684ce814705f4229409f8576186a02bc5e10bed00fe05780b305a20bbc05182c502060b2c02b84eb041e0aa404f80b7023e01c402f8183026200fc0138008816f02cc17782f306c602bc05b410384fa02cc17784eb0782038c05785f702060292107c0b305de09f416182f305a9040e04a860e815f09f405982ef0146040c28a83c10596132436a828e802f084410780170ac5028e05982ef05e60d8c13e821b014602d4057860a843709f405982ef0bee028c124860a829b086c0a6805e816702cc1e842cd85fe183a059c0b30691068609287ec816719e413e84710a2a06841a982cd01650f5614d829d0bbd0f4e1ee845d07dd0d2613e870f069214521e8c60b079f00141d9c4eb0c1d0e76007861680a302f40284307807a187a171c3b306dd0aae14c85f682e30dcc0b88331024e0e720a0c1030bed011e231812500961ba407e858b008e05020d3c28306a60e320b9c39f05d60c1a0afc4ef0eb9055e28585ce80f70f6c1af85c30ec2162c107813b02420c8c34d82e302e601ec15540cf881a13c42448701019e063409e87030cd607940ab845708c21e4c00c864c80b70c140af85d7034e016a1e6c79f00b50f2e134838c87830bcc06643a3800a18921cdc56301d215a2199c0870af5024619280910665010e3a783f30d360fc4230804307be0f1a1c6c6590c0d06260c487c881cf039c303435586aa181a105c20b0c0d0e0e3768606828b051430341e783ce181a03ac0750c0d00de01b8606815f0624057435b83121c6200ec01d0c0d0d462db860686131bd430343018d6a181a162c7d70c0d0ab63658606854b1bc430342918cce181a13dc65f0c0d013e0278606809b0134303417d82fa181a0cbc1970c0d07ce0f9860683e307c4303426f831211fa029c0530c0d05fe0bf860683f707ec30340578312015a02ac0550c0d095e23e860682630624098419d833a181a0d1c1a30c0d08b62398606843f11ec303420188f2181a097c12f0c0d07fe0ff860682f70804303417186e616243f040bf805e05c2058c17b0c0d01a618484c100d20f02009c3230742141c277851d091a1d9c10280cb0e9a0f2403583bf0ad2161400980bf0106158c2e180b083bb0a0c1cf839b0a41016e02d87648387107c14b835b0766161a0ddc2c3030e070a0d0c28f042a0a420b6c29b0da206520b5c4c3035612ea0acc4f10d61033e20b848906060c040c680cf0a3a136c282822d07ed033e20b848906060c2418083a50b020f8438a87d3019d014617882d7055a014208bc4670979045620f860c821b0da4258811281bf0ddc0ac40db85d60682003c6070bee001c3e7833d054a0022065c7db00d615e201ac7410c0d003e137800f0c3613d401e860b070609ec06d85fb006a185408a838c806b036c2fd821f09ea003c30d803d0c160e0c13d816d0eb213f422f80cb0bee06ec304803503b9036e27a800f0c3600f4305811502a2087c27a800f0c3600f4305838304f605b43ac84fb01be1bac30a80db02d5037e0198423052e0d941c085f702060be417d82c4801f095c08b800f021a037c007425784ae0e0c1a8860c871f117c366438382da043417fc0050c15087e10f816c8407080c303421f800a087c305426f8c1a0d4408b422389fa144425d851d06ca0bfa0dec3a3097905963e785f6822f045c007c00f0c15045e3068117043e05920dbc06b0fb615c20cfc3730b8e044c1c141178c2a139c30c819f022e13dc31b861b09fa06820cfc21f09ce186430a84fb02da14ec13d85ff0c3505962a6862a81b705b4002860b043e0ae406d827b09f6067c33c828b04f6087c13783530521045627c80db04ad043610f80db89ea1d640b681650bf61b3c30a854d01b617dc08681150f8218220b2c4f50eb205b436786150a9a088c104838f022a1f342fb40db8d2605b201ac5030c36088c01a40c7843a06f430d4071843a09a410d8147036e1a9406d805f040e0a240638071001204bc0b2418d87421e320c5c18d031619da1e4c36706610f1e1988325064619021d9c46d08ba107c14b835a83bf077c33943b1867617ea1d7c1d908c6130a1d6c74d0c810eae1bd86b281570a7c009800d01550ea61338514874f028428884690ba10e8e1f6858707b612521cec4df064a00b6016800a873719e4371415f8856057a0dcc1b905150e1e0a48193070d0c76141831c872b08142b884910b010e4e0a4860083670fdc1fd81b3027d0e461a5833c871f) (q (ReplayFast.packedGroup 6 0x4d40758361017100e600282d1008e07ec0128023048e182413681d2804b027c011839d008e00140a9841908be0094089811b00720204181827d0cd20a540b584bb00b203a43b440598176120c2f94039873a054c20c845f033e183c30680590c12047c0c1823305ae095c0bd804f01fe00e202cc45f0832044c0cf850301be14441b2808301d20b6c02c858705260294045839080b3049c02c85bb0686179c26381bc8107106422f85030a22037c08d81130b16067c0c48127033a04b40e883e9097a19040d781b5042208c404180a4833b03dc1dd816b025b19342bc832f0b0d009600280470bf607ec138821d025a07c407180ff00be051c05280a9004a00220c4c45f0832044c16d82370e9e03dc0b5864c82a7185413882d104060a3c07f81b900bd04b613885cc80470a240114025811600a401240238c32183c011809f000a0aec1ba8181073e08f2011c39d0c32011c00282bb00460622034c78b04760b5a011c1ef0c1e0f6c21080050576011c04f815d033a12bc096818109020e7c011813d027601a43d8845503ea054c33b40698b8e01a41cd83be833b0aec30a82010476069413782d6831309c40c081bf0382062405b834b05ad062615d85150f1609e40ce412f86ea0b8a063c24f0c31011e1ce812f000a031c30c82070312182413682350c2a10842358046840f081c2fd42378fe60eec16d4207825e081c00240c7873a04bc00280bd0c2a0adc0638463008f011c0fe420784e20e4a097c005073a04bc30c834f049e091409286090bf609b410e87d1040d04be1ce84f1081a0f6c002809f057607bc0a880ad0c2a0aa422a846d08ba04bc0788713025a12041fc813b076606861ba809501220eb2097c2bb0476069427582d70c1e0bbc18e81a1025e18320f7c005018f031c2fd41b984e60bfa097c1b90cf20b4a002c60b079e00141ad860a800b182c1e78004806f106414b830304920a6415f8031056617cc2df875b02d5009e14d863c800b186430580050c1e07bc12686f302fe08cc08f816503060b5c12b82a7006d0096029812f004a009a076c421024a025434d829b06ea1a4c07880ed0e9a0f4c15e41ef87a207ba08fc7f7023d07be2fd86190c160934305809f073a03e412584f5000a183c11286f3046607bc3fb8183046e02a405a802900660b5c306830f05420d0418f41c582260f1405081c50f390b6e08987f307e60fbc1bb83dd066e02aa0b6c37b01e20f1405080950d2604640b6807701da1cf20e0c1c106390ade20c861481bb1c1406e41198702046215ac141051d06fe0df831c84430ad415b409f813e0b3427586190c16093411082d98496182a146c4e90c2d083610680088233025408c428989d6186210fc21f05ad088630580050c1e0aac12086090442017c027810101ae027604e825682a7108424081c1097a13c40a986c284d70a5c20f87e507e60fb42c3801107be157c2c7812a84af05fc004402d89be0c941af802c8473087413481f10fa20d4a026c4550099027e135809e840f017c07f8207051108ce110805e83e307ec119419784aa1cc41c34021809e03fc1a581970042035a0cbc25706c5034e05a80dd01a6196c0cb8238833b0d8418080dd03720a3a0bec203033a068c0be804f00bd027e04f8180806b00d419581f083f313f41b483a1036d026e0a081f880070d6402a80d680030004001809a80c71dc403141178826122408b428b806a03fc180831884f303fc02f41f185160a340f88352844309e41104173873a13bc12a81730d8906de10281b685ab094c1de82b307420e12077c2fb077203ba169c31b099d09be13882ef063908f607883be830f19dc0c38656808b0bf4022408180660a6201cc039061e020211ac2d505a20c72110c0b10469086615582eb0282024e04980d6842f0f3c30c41c585b60d0a0c3c46d015504c601f8619026211541b286ee826300fc0c382ed05e20714098818706ba0604305418785ea061c11682d6830f00fc17a818704dd071612683a2837309cc02f41878262113419f410f8842043a0c0c271064504b6138831c817b02f40e280bd030e06042a38219042e06e205ec4eb017901162368379008a0a5417340bd801e185c110803f0c1a151c30780bd0d3a04b40d242218c1e183405e8115007e0d5c2a38095034a115414b83f307da004426f833106e2023c19341c38f621c320d2c0b70a2902f6306839d0c1e151c01f81c308e20b4c0d287b10442179408e85fb024a0b1410181a3017a133c027831084770d2c28a41c3873a183c16b860d0f6e0b642a3851506ca0bdc1a585e50386047410181a283970014307814509d60d6a0bac61d007e188206ec04f01a5012e092842109de02fc0ae84630e16076402582770d12162c0ba830b0396175406e823d0ac5082e27782630842118c0ec875d00261c72075c7f7068a03ac11a417f82fe082c05a823a868b1fdc1a241ef8fee07ba19fc09f067d0d8e02a81a2862708b407342ff85fe0c7205ec0bd062502e605e80b881a7034c2fb40d581aa17da068c0d10bed040608085f6850b0a142fb42f185e217da027c04f0bed014e02985f6813b02742fb40ff81fe17da02ac0550bed0d661cb85f686970e642fb40b5816a17da18bc517062d0c5628b83148693145c2aa43458a5e186a19fc5290c350c8e296861a863b) (ReplayFast.packedGroup 6 0xaac00e84f5000a00c428684af0692117c001842102a2182c0f1803f09860bec17c80e302020a1c1128255029900ee018801d049a182a018c01d006100e632d838c803b0e74144801d0072003430a803b00b100e600680050556050430a8203050605cc147401d800a0a2427e800309de09fc006845f007200f41558141003a18240af803f00c6022c0688705063d00fe2108005091219dc1c48700803b027400e4039800600fc30680390d1500fe144803d88be001437780c3018a029201dc26900ea069a01cc08b043100760bf8038800717ec002801d0006003e01e860a800700740078003007e00ea022c7850c1100fe27a8005095e14341a4845f083213bc12c8223090212240ed403b803a00c610b8652803b09fc0018289043a00c2007c003001a001400e821708be1bbc126824106ca1824007814502ca00e4148821a8073011406b401d851200741464031800a117c27e800d0c1608e4377860906ca091c0a081f104aa1b5438d804f01ba052406b82eb02ca0c3403c827a803b0bac001860b001a007411c8608803b1834305800509de117c3778365001a091c0a0801d061a0e7c362825503e1007600284ef048e057c22f84190dde0d94257800d05f601cc26180d701161dd40f480310b19003e00284fd01b5000e2fd86150006001401d800f060e00e40ea840d07b610f412c82c3000a13bc00681ff007e182c059804b01ea014c12a82a5008e0abc1fd8137003a095a029c00509de13f400681670a4212041cf830d0436051c029404784b21b6c16382f300cd000e002803b001e0c1c01c800d0c2a07fc01f8047000600340cd81ff05d60524006860b04820184304400380ca0014277816f05d60d1c1cf82f30d8a01a412a800d0c1603d415282d700aa000c156816480d30014304825b0c1501960b782dd05820d1a023c615007200ec0078005008e0c1a029c27500a5011e1758047029200340cd81ff007e182c0258061839602cc00e8008808f001427e816f008e001400682eb04420d1c1cf82f305460b5c240822d06260b2c051805e808f00140b7800d03fe13f402340538162071a025c6f30c15011e006800505d60d1c1cf82c905e60a8c24084cf0626087a01dc2270c2900e630a803f042e00e40ba40118bf6185400682cd040600941b9839d000a13f401d82970bca1bec08e845503461a5c1248011074e164c09587cd02120116029800880770e7401282cd0c2a18340068203087a07b41b9800509fa13bc37d845508b611a40db87d302b2120424884cd0e2a0bec09940258c1e0e740ee85fb0c2a00943058619004f0a5c20f800d04020b142a381c306ca047419c8095016e05f403440258c2a182c30c800d04020b142a383650c1a0d5417d83c501c603ea00bc7d104f207c2006c017073a00ec022832900ca01141948005073a13bc01d8017004e00940878125095e0adc170806101fa118c2c580ad03b210a408683430b7600342ca8138808b00ec0128017073a001427e860f090e012a01dc5fb004a00ec1228609020e0014012839d002e062c08b403b85b20092013c017000a0e7425782b7091a0732012c017004a009c2fd81250641009e10b80250c16186401383b304ce0ae400b8005073a12bc15b84ef08c60a5c31e83650f660dbc1f6808b0282136c06b8073019a0e7c29082e90dc5009e00b8005073a12bc15b84ef08c60c0c20a81df04ee05ac26184bb0bf607242428107043a18241318027052a17cc15f40278e2a11bc3d283c2804b005c1ce8025004e019400b800500960e72013c5fb042e182c30c8085004b009430c83b3002e07640928005073a12bc15b84630026009c105858b01fa0fcc16781fd03be09dc14e859f091a113c38a817901ca063a012c60d0076005c002839d095e0adc27784630bf61864038860904c61d740ef85690b2e0094091813f0e020782012c39d002e118c012403b842e182a012c67703c1005e01280170c2a00fc0634017804a093c1ce8005042e182c30a8619017a103401280f106d6005c2fd82a9024a03b407e871308da195c3b48342802f001410b860b0c3202f427780f106d60f6c03886090a1200ec0978045002e123c081401787b6172c2b3801709ca0ccc052403b842e182c10e860d045e085c3058619017a103433b83d3008e061c2368336804b00941ce80050076185412286090496182c141809b0c2a02bc32d4083881a07b408a4025873a001401d84fd08d613bc37d86ef06d20ddc012812508420cec07e85c90b960edc1da85bf05b60acc129402580760b6412286090c2a17ec134821d004901be07b8031060a01ba040c48f089500ee30a8005073a13bc10b86190c1600fc2a380bd09d60f6c206860f004e00ec2fd812501fa1cec1af872b08aa1ec42e380bf072a141c39e8641077a04ec0cc403b842e182c30a86190a8e0e7401f80bd081a13ac3078027008e0474040860d043a00ea040c12902460a5c207845508ba1ec41e3402786e211b401340478412001405e840d007e151c33b872b07a61154236860d0f6210f426984cb05f612041de87d302b100e61138602804b1f4413c816280470a5c0b840058046001404f839d004a0dec078803908421c4c0b68645073e011c30a845f0d4e0712023c2d1030100e60118025000a17ec01c804700b3091c3044047820e))) (q (ReplayFast.packedGroup 6 0x49c12f825d003e056c0964013801618640028003002a03e4377837706d200342fd81490026005c00c825f04ba0a0436680c901520e0c30a864d0052066c1ee87fd02d1006600180050c321bbc1bb836909de1cd40fb816703560e9424080190c2a19d428c401980060034257818503d60abc1094017800603e4004800d05b6183408e819301520e0c3f34011800a00440fb4013856e005400180f90012183c08281148017186400a800b0002186422f86150026005422d8455000a13f427a8003062a003407c87c50a1e0efc1e282fb0e3e17ec1aa860c8027005430c80130017001400180f90a1e0efc1d0800b04ba073c39a40138006005400284ef0002186422f861508d2116c22a84f5062a00342fd81e7002612040b3818d01921e8200ac0010c15004e00284ef0012183c00681e709021f2c008c39f00290006004860f09d60e74000861880170014277800309fa1444234820501421dbc32640018012183c000800d000a13bc001815109fa13d413f801d019e185410180110a220284005845508d200f400981b7077e0ef415c819101dd004e001800507421c5407b801280230034001800509de09fc00e80cf09fa00241b483770022157c2b980170d8a1f6c010804900460d0c01980190c9a1e7c037402387b6108428783ec8043000c210800d00561a4400c83cc802f000c1db80128023000c1bb836907b6001427784fd08b6123c00b808102ce06b400840138abe0b3c2dc859900261da4002800307b613bc21080090fa60a7c1fd8657027a0554054401d800a13bc00184fd003a001c28880a1040a11a401082a30fb601ac2f64021800a000c210800d073e0e8400a85cb00660b542df807f00b5007600284ef0006108427e800906d20ddc00e845b07ba162c1f78127003e1b143ed801104c608a40ab802101b2021c34540218842000c004876f02590046210800d04a2169c00885a500660064132401f80060e7c1db876900290076001837706d20014277842109fa00342b385cb0b7616b42df801d0fb61724011826304a10076001839f076a0acc1298015863e1832009c02b01510006006800509fa000c27784f50bf6087414583170106004c00a860904c600f400b801d0dde11a40008003001a00141d082e5077e095407181f0803b001427780030bf6020c00680150c12005c01e826306d20ddc000401787b6001427e84ef08b6123c040822b02cd00061ed800509de000c004864d0ace0b3c07b85830b320294064815b00021f4c0d94015843a09a400b4013801a08740fd800509de05240cd814b0f75004600485ab0b5a16f42b383dd0b0e0fbc00a829e8017001427e800309de003437780a104a211a42d685a9003a159a004c32903ba182c00185e9001a00141ce84ef00060ca40058011004a1084016815d0c2a002405e80270a12098c1ed807b0e1215ac2b085c505621dbc1fd813d0af1004619481dd0c1600141ce84ef0006106419481dd002600441ba80f1012a1ccc32780f30d7218e4271829d040a007c227851f0b6606c40d481ad0e9212f40d083eb09550046001800d0042002400880e10e4a007e002839d09de000c20c82630eba004c00f832903ba00340f487490c99004600f85fb000a0e742778003001a00840048263012e023c008859102161c0401b81e10c1900460478097000a1424001839d0832004c27780108043003400f84af073a13d40058003000a0c5c301821d0515007e19481dd0c16000c006801f005a17a4004c60904d20a44152830900ae017c180800900420b5a016c00b0c31007e002839d09de000c20c80cf002605743ae82630046090c00f812103ae0c9404782110236055c070864c804716542bc802f03ca044200fc05d048500463a7832d07aa010a005c01100060e740b6801100060dcc00284ef08421bbc234845b09fa121c19481dd001a008c00581f9036e01b41d387150b5e083c128401d8742032a008c00509fa0ca400184870021006e001800501821ebc1d086ff0e79001e375800480070e7400180070c1d002e210812707ce0fac016800b00360cd2003c007003e00d430a801d0282003414183ca803f00d400f8005006200740a0800d09de000c04486150262080c14182b504aa0d340b34035803e001427e80310842065400e81410006077422f86ef0b160d941b680a7001a058400680050b3a05dc2b3401f803a003401a8269054a014400f4035806200740a0800300820a1430c4031800e00c430a82270bf500c6002803108be1bbc1b6837d0bf600c422f8005003a050400681f1047218240cb826b0c1900c600e8141001a000c0188603050a0ea43c580d30ebd00c60428618803f050430c83a901a61e2a00ec0030c1e00e421080350702001400384ef023200c400f86ef0572116c23480990c2a024404a81bb07b6007201cc007006a046430a8381000a00c4377804d0bf500c61c08030806b0254003800d0c32099c01a8301042a1b840524031812a0ce414b860c803f0e04002800709de003408c86ef08aa091c30a860905060e3401c82550596059c24080e6803b01dc32085bb047d001e1668003800a007400782eb0006007401d800d0c2a00c41558045000e00fc19e8093003e086c06a81f3016202d41a8403f801a0272003c2ab000d00f627782610922059a001c2eb0076) (q (ReplayFast.packedGroup 3 0x400686190bf60dec123821d0dde182435e8455028608341bf40078006001400084ef08420dec00384fd001a03c434c8713078a0dac102808d0c82048402d801a80030014000800f0012183c2758011081a0f6c00a800b0c32000c00280f90dde0da41bb814f07da004c3b480110c32001400a800301f2002c377836906ee10340a783db07da004c20a84fd0f8a005c00c82a30786123c18287a08033001428d807d02b1005e00286190006003439a81f7074a03240f54013800a00241a180ab091e16e40ac857f0561004600a800b0c3200243078013000603e43b480050006108407c86ef06ee0da400482db0022) (ReplayFast.packedGroup 1 0xe740018001049a085a001c0090c1e182c275861900160014001800106f60eac37780a105be001a005c0050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295286 : (runProg 6 (evenMask 217) (s2295286,get4 s2295286 0) p2295286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h50 h58 h64 h75 h90 h91 h107 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u12 := (R (R (R Z3942 u26 26) u76 76) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2295286 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1222,(R (R Z2642 u113 113) u123 123),Z3996⟩,⟨Z386,(R u30 Z1608 30),Z2806,Z386⟩,⟨Z799,Z2025,(R u57 Z3111 57),Z799⟩,⟨Z1058,Z2348,Z3390,Z1058⟩⟩,⟨⟨(R u65 Z69 65),(R u91 Z1429 91),(R u50 Z2662 50),Z4077⟩,⟨(R (R (R Z490 u73 73) u76 76) u90 90),Z1749,Z2841,(R (R (R Z490 u73 73) u76 76) u90 90)⟩,⟨(R u50 Z868 50),(R Z2060 u103 103),(R (R Z3234 u64 64) u191 191),(R u50 Z868 50)⟩,⟨(R Z1127 u94 94),Z2385,Z3545,(R Z1127 u94 94)⟩⟩,⟨⟨Z247,(R u30 Z1504 30),(R Z2697 u114 114),Z247⟩,⟨(R u30 Z664 30),(R (R Z1842 u44 44) u164 164),(R (R Z2884 u64 64) u184 184),(R u30 Z664 30)⟩,⟨(R (R Z943 u3 3) u27 27),(R u107 (R u75 Z2203 75) 107),Z3300,(R (R Z943 u3 3) u27 27)⟩,⟨(R u71 Z1169 71),(R (R Z2459 u64 64) u176 176),Z3644,(R u71 Z1169 71)⟩⟩,⟨⟨Z334,Z1568,(R u50 Z2765 50),Z334⟩,⟨(R u7 Z725 7),(R u37 Z1910 37),(R u57 Z2927 57),(R u7 Z725 7)⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z2317 101),Z3319,(R (R Z995 u28 28) u148 148)⟩,⟨Z1199,(R u57 Z2499 57),Z3756,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1226,Z2647,(R (R Z4018 u26 26) u90 90)⟩,⟨(R (R Z410 u11 11) u137 137),(R Z1653 u94 94),Z2811,(R (R Z410 u11 11) u137 137)⟩,⟨Z811,Z2031,(R u57 Z3118 57),Z811⟩,⟨Z1076,Z2359,Z3469,Z1076⟩⟩,⟨⟨Z141,(R u30 Z1448 30),Z2666,Z4151⟩,⟨(R (R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44) u140 140),(R (R Z1759 u97 97) u114 114),(R Z2856 u103 103),(R (R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44) u140 140)⟩,⟨(R u50 Z883 50),Z2117,(R (R Z3258 u123 123) u125 125),(R u50 Z883 50)⟩,⟨(R u7 Z1137 7),(R u107 Z2409 107),Z3599,(R u7 Z1137 7)⟩⟩,⟨⟨(R Z272 u5 5),(R u30 Z1514 30),(R u37 Z2716 37),(R Z272 u5 5)⟩,⟨Z679,Z1866,Z2901,Z679⟩,⟨(R u91 Z952 91),(R u107 Z2250 107),Z3306,(R u91 Z952 91)⟩,⟨Z1182,Z2471,Z3663,Z1182⟩⟩,⟨⟨(R u7 Z342 7),(R u91 Z1580 91),(R u50 Z2770 50),(R u7 Z342 7)⟩,⟨(R u12 Z765 12),(R u101 Z1932 101),(R u122 (R u121 Z2975 121) 122),(R u12 Z765 12)⟩,⟨Z1019,Z2332,Z3325,Z1019⟩,⟨Z1203,(R u50 Z2551 50),Z3821,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1254 57),(R u50 Z2651 50),(R (R Z4027 u26 26) u90 90)⟩,⟨Z447,(R Z1658 u94 94),Z2824,Z447⟩,⟨(R u1 Z821 1),Z2051,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z821 1)⟩,⟨Z1103,Z2369,Z3495,Z1103⟩⟩,⟨⟨(R u12 Z159 12),(R Z1473 u157 157),Z2680,Z4163⟩,⟨(R Z620 u5 5),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z2862,(R Z620 u5 5)⟩,⟨(R (R Z912 u90 90) u114 114),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3292,(R (R Z912 u90 90) u114 114)⟩,⟨(R u7 Z1146 7),(R (R Z2432 u79 79) u103 103),Z3606,(R u7 Z1146 7)⟩⟩,⟨⟨Z289,(R u30 (R Z1521 u26 26) 30),(R u101 Z2742 101),Z289⟩,⟨(R Z701 u94 94),(R u101 Z1891 101),Z2910,(R Z701 u94 94)⟩,⟨Z970,(R u107 Z2257 107),Z3310,Z970⟩,⟨Z1189,Z2483,Z3670,Z1189⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1586 91),Z2781,(R u71 Z362 71)⟩,⟨(R u12 Z771 12),(R u101 Z1937 101),(R u57 Z3001 57),(R u12 Z771 12)⟩,⟨Z1025,Z2340,Z3359,Z1025⟩,⟨Z1210,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3854,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 (R u75 Z1384 75) 91),(R u50 Z2658 50),(R (R Z4032 u26 26) u90 90)⟩,⟨Z458,(R u50 Z1728 50),Z2834,Z458⟩,⟨(R u65 Z849 65),Z2055,Z3225,(R u65 Z849 65)⟩,⟨Z1115,Z2375,Z3505,Z1115⟩⟩,⟨⟨Z180,(R (R Z1497 u94 94) u125 125),Z2690,Z180⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1818,Z2875,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z918,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3296,Z918⟩,⟨(R u71 Z1161 71),Z2444,Z3632,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z314 7),Z1556,Z2755,(R u7 Z314 7)⟩,⟨(R u7 Z707 7),Z1905,(R u57 Z2921 57),(R u7 Z707 7)⟩,⟨Z982,(R u37 Z2278 37),Z3314,Z982⟩,⟨Z1195,Z2487,Z3703,Z1195⟩⟩,⟨⟨(R u71 Z367 71),Z1594,Z2794,(R u71 Z367 71)⟩,⟨(R u12 Z777 12),Z1957,(R u122 Z3094 122),(R u12 Z777 12)⟩,⟨(R Z1049 u5 5),Z2344,Z3384,(R Z1049 u5 5)⟩,⟨Z1217,(R Z2616 u179 179),Z3978,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1223,(R (R Z2644 u113 113) u123 123),Z3997⟩,⟨(R u1 Z392 1),(R u30 Z1609 30),Z2807,(R u1 Z392 1)⟩,⟨Z800,Z2028,(R u57 Z3112 57),Z800⟩,⟨Z1060,Z2353,Z3417,Z1060⟩⟩,⟨⟨(R u65 Z70 65),Z1438,(R u50 Z2663 50),Z4110⟩,⟨(R u12 Z557 12),Z1751,Z2843,(R u12 Z557 12)⟩,⟨(R u50 Z871 50),(R u57 Z2070 57),(R (R Z3235 u64 64) u191 191),(R u50 Z871 50)⟩,⟨(R Z1128 u94 94),Z2386,Z3550,(R Z1128 u94 94)⟩⟩,⟨⟨Z264,(R u30 Z1508 30),(R Z2699 u114 114),Z264⟩,⟨(R u30 Z668 30),(R (R Z1843 u44 44) u164 164),(R (R Z2885 u64 64) u184 184),(R u30 Z668 30)⟩,⟨(R u91 Z945 91),(R u107 (R u75 Z2205 75) 107),Z3303,(R u91 Z945 91)⟩,⟨(R u71 Z1171 71),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1569,(R u50 Z2766 50),(R u7 Z339 7)⟩,⟨Z758,(R u37 Z1911 37),(R u57 Z2928 57),Z758⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2325 u105 105) u125 125),Z3321,(R (R Z996 u28 28) u148 148)⟩,⟨Z1200,(R u57 Z2503 57),Z3757,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1227,(R u50 Z2648 50),(R (R Z4019 u26 26) u90 90)⟩,⟨Z440,(R Z1654 u94 94),Z2813,Z440⟩,⟨(R u1 Z814 1),(R Z2033 u39 39),(R u57 Z3123 57),(R u1 Z814 1)⟩,⟨(R u30 Z1087 30),Z2365,Z3470,(R u30 Z1087 30)⟩⟩,⟨⟨(R u12 Z155 12),(R u30 Z1449 30),Z2667,Z4158⟩,⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),(R (R Z1761 u97 97) u114 114),(R Z2857 u103 103),(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140)⟩,⟨(R Z885 u26 26),Z2124,(R (R Z3259 u123 123) u125 125),(R Z885 u26 26)⟩,⟨(R u7 Z1139 7),Z2411,Z3601,(R u7 Z1139 7)⟩⟩,⟨⟨Z284,(R u30 Z1515 30),(R Z2722 u181 181),Z284⟩,⟨Z682,Z1868,Z2907,Z682⟩,⟨(R u91 Z958 91),(R u107 Z2251 107),Z3307,(R u91 Z958 91)⟩,⟨Z1183,Z2476,Z3665,Z1183⟩⟩,⟨⟨(R u7 Z343 7),Z1581,(R u50 Z2771 50),(R u7 Z343 7)⟩,⟨Z768,(R u101 Z1934 101),(R u122 (R u121 Z2978 121) 122),Z768⟩,⟨Z1021,Z2333,Z3327,Z1021⟩,⟨Z1205,(R u50 Z2560 50),Z3823,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1256 u26 26) u27 27),Z2652,(R (R Z4029 u26 26) u90 90)⟩,⟨(R u12 Z451 12),Z1712,(R Z2829 u39 39),(R u12 Z451 12)⟩,⟨(R Z833 u145 145),Z2052,(R u122 Z3195 122),(R Z833 u145 145)⟩,⟨Z1106,Z2370,Z3496,Z1106⟩⟩,⟨⟨(R u12 Z161 12),Z1487,Z2681,Z4165⟩,⟨(R Z621 u5 5),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z2863,(R Z621 u5 5)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3293,(R (R Z914 u90 90) u114 114)⟩,⟨(R u7 Z1148 7),Z2435,Z3610,(R u7 Z1148 7)⟩⟩,⟨⟨Z290,(R u30 (R Z1525 u26 26) 30),(R (R Z2748 u113 113) u125 125),Z290⟩,⟨(R Z702 u94 94),(R u101 Z1892 101),Z2911,(R Z702 u94 94)⟩,⟨Z971,Z2260,Z3311,Z971⟩,⟨Z1191,Z2484,Z3689,Z1191⟩⟩,⟨⟨(R u71 Z364 71),Z1588,Z2783,(R u71 Z364 71)⟩,⟨Z773,(R u101 Z1938 101),(R u57 Z3010 57),Z773⟩,⟨Z1028,Z2341,Z3372,Z1028⟩,⟨Z1212,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3866,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u50 Z2659 50),(R (R Z4033 u26 26) u90 90)⟩,⟨(R Z465 u26 26),(R u50 Z1729 50),Z2836,(R Z465 u26 26)⟩,⟨(R (R Z859 u89 89) u113 113),Z2056,Z3231,(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1123 u94 94),Z2376,Z3506,(R Z1123 u94 94)⟩⟩,⟨⟨Z186,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2691,Z186⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1822,(R (R Z2880 u64 64) u184 184),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨Z921,(R u122 Z2159 122),Z3297,Z921⟩,⟨(R u71 Z1163 71),Z2450,Z3633,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1557,(R u50 Z2758 50),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z713 7),(R u37 Z1906 37),(R u57 Z2923 57),(R u7 Z713 7)⟩,⟨(R (R Z992 u28 28) u148 148),(R Z2299 u173 173),Z3315,(R (R Z992 u28 28) u148 148)⟩,⟨Z1196,(R u57 (R u50 Z2490 50) 57),Z3706,Z1196⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1597 91),Z2795,(R u71 Z368 71)⟩,⟨Z778,Z2011,(R Z3103 u123 123),Z778⟩,⟨Z1051,Z2345,Z3385,Z1051⟩,⟨Z1219,(R Z2618 u179 179),(R (R Z3981 u26 26) u90 90),Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1224,(R Z2645 u123 123),Z3998⟩,⟨(R u1 Z395 1),(R u30 Z1620 30),Z2808,(R u1 Z395 1)⟩,⟨Z804,Z2029,(R u57 Z3116 57),Z804⟩,⟨(R Z1072 u69 69),Z2356,Z3443,(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1446 u76 76) u90 90),Z2664,Z4138⟩,⟨(R (R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44) u140 140),Z1753,Z2850,(R (R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44) u140 140)⟩,⟨(R u50 Z877 50),(R u57 Z2074 57),(R (R Z3236 u64 64) u191 191),(R u50 Z877 50)⟩,⟨Z1129,Z2392,Z3560,Z1129⟩⟩,⟨⟨Z267,(R u30 Z1509 30),Z2700,Z267⟩,⟨(R u30 Z671 30),(R (R Z1844 u44 44) u164 164),Z2887,(R u30 Z671 30)⟩,⟨Z947,(R u107 (R u75 Z2214 75) 107),Z3304,Z947⟩,⟨(R u71 Z1175 71),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1574 u27 27),Z2767,(R u7 Z340 7)⟩,⟨Z762,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z762⟩,⟨Z1017,Z2329,Z3322,Z1017⟩,⟨Z1201,(R u57 Z2506 57),Z3816,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1228,(R u50 Z2649 50),(R (R Z4022 u26 26) u90 90)⟩,⟨(R u12 Z441 12),(R Z1655 u94 94),Z2815,(R u12 Z441 12)⟩,⟨(R u1 Z817 1),(R Z2034 u39 39),Z3158,(R u1 Z817 1)⟩,⟨(R u30 Z1091 30),Z2366,Z3475,(R u30 Z1091 30)⟩⟩,⟨⟨(R u12 Z156 12),(R u30 Z1450 30),Z2678,Z4160⟩,⟨Z599,(R (R Z1763 u97 97) u114 114),(R Z2858 u103 103),Z599⟩,⟨Z891,Z2126,(R (R Z3260 u123 123) u125 125),Z891⟩,⟨(R u7 Z1143 7),(R u107 Z2414 107),Z3602,(R u7 Z1143 7)⟩⟩,⟨⟨Z285,(R u30 Z1516 30),(R u101 Z2729 101),Z285⟩,⟨Z685,Z1869,Z2908,Z685⟩,⟨(R u91 Z961 91),(R u107 Z2254 107),Z3308,(R u91 Z961 91)⟩,⟨Z1186,Z2480,Z3666,Z1186⟩⟩,⟨⟨(R u7 Z344 7),Z1583,(R u50 Z2772 50),(R u7 Z344 7)⟩,⟨(R u12 Z769 12),(R u101 Z1935 101),(R u122 (R (R Z2998 u90 90) u114 114) 122),(R u12 Z769 12)⟩,⟨Z1022,Z2335,Z3328,Z1022⟩,⟨Z1206,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3824,Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 (R u75 Z1373 75) 91),Z2653,(R (R Z4030 u26 26) u90 90)⟩,⟨(R u12 Z453 12),(R u50 Z1724 50),(R Z2832 u39 39),(R u12 Z453 12)⟩,⟨(R u65 Z840 65),Z2053,(R (R Z3208 u94 94) u125 125),(R u65 Z840 65)⟩,⟨Z1109,Z2371,Z3500,Z1109⟩⟩,⟨⟨(R Z164 u3 3),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2682,Z4166⟩,⟨Z635,(R u107 Z1799 107),Z2866,Z635⟩,⟨(R (R Z916 u90 90) u114 114),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3294,(R (R Z916 u90 90) u114 114)⟩,⟨(R u7 Z1149 7),Z2437,Z3612,(R u7 Z1149 7)⟩⟩,⟨⟨Z293,Z1553,Z2753,Z293⟩,⟨(R Z703 u94 94),(R u101 Z1901 101),(R u57 Z2919 57),(R Z703 u94 94)⟩,⟨Z973,Z2266,Z3312,Z973⟩,⟨Z1193,Z2485,Z3691,Z1193⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1590 91),Z2788,(R u71 Z365 71)⟩,⟨(R u12 Z775 12),(R u101 Z1939 101),Z3052,(R u12 Z775 12)⟩,⟨Z1032,Z2342,Z3380,Z1032⟩,⟨Z1213,Z2594,Z3868,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u91 Z1425 91),(R u50 Z2660 50),Z4075⟩,⟨Z484,(R u50 Z1732 50),Z2837,Z484⟩,⟨Z864,Z2057,(R (R Z3232 u64 64) u191 191),Z864⟩,⟨(R Z1124 u94 94),Z2377,Z3522,(R Z1124 u94 94)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u30 Z1502 30),Z2692,(R (R Z188 u67 67) u76 76)⟩,⟨Z652,Z1831,(R (R Z2881 u64 64) u184 184),Z652⟩,⟨Z924,(R Z2165 u105 105),Z3298,Z924⟩,⟨(R u71 Z1165 71),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1562,(R u50 Z2760 50),(R u71 Z321 71)⟩,⟨(R u7 Z714 7),(R u37 Z1907 37),(R u57 Z2924 57),(R u7 Z714 7)⟩,⟨(R Z993 u148 148),(R u101 Z2304 101),Z3316,(R Z993 u148 148)⟩,⟨Z1197,(R u57 (R u50 Z2493 50) 57),Z3746,Z1197⟩⟩,⟨⟨(R u71 Z369 71),(R Z1603 u79 79),Z2799,(R u71 Z369 71)⟩,⟨Z782,Z2022,(R u57 Z3106 57),Z782⟩,⟨Z1053,Z2346,Z3386,Z1053⟩,⟨Z1220,(R Z2619 u179 179),Z3994,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1225,(R (R Z2646 u113 113) u123 123),(R (R Z3999 u26 26) u90 90)⟩,⟨(R u1 Z396 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2810,(R u1 Z396 1)⟩,⟨(R (R Z809 u76 76) u79 79),Z2030,(R u57 Z3117 57),(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1075 u69 69),Z2358,Z3449,(R Z1075 u69 69)⟩⟩,⟨⟨Z87,Z1447,Z2665,Z4150⟩,⟨(R (R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44) u140 140),Z1756,(R Z2855 u103 103),(R (R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44) u140 140)⟩,⟨(R u50 Z880 50),(R (R Z2086 u33 33) u43 43),Z3246,(R u50 Z880 50)⟩,⟨(R u7 Z1135 7),(R (R Z2404 u39 39) u43 43),Z3598,(R u7 Z1135 7)⟩⟩,⟨⟨(R Z269 u5 5),(R u30 Z1510 30),(R u37 Z2703 37),(R Z269 u5 5)⟩,⟨(R Z674 u142 142),Z1865,Z2889,(R Z674 u142 142)⟩,⟨(R u91 Z948 91),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3305,(R u91 Z948 91)⟩,⟨Z1177,Z2470,Z3661,Z1177⟩⟩,⟨⟨(R u7 Z341 7),(R Z1579 u27 27),Z2768,(R u7 Z341 7)⟩,⟨(R u12 Z764 12),(R Z1931 u166 166),(R u122 (R u121 Z2973 121) 122),(R u12 Z764 12)⟩,⟨Z1018,Z2330,Z3324,Z1018⟩,⟨Z1202,(R u50 Z2548 50),Z3820,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 Z1253 57),(R u50 Z2650 50),(R (R Z4025 u26 26) u90 90)⟩,⟨(R u12 Z444 12),(R Z1656 u94 94),Z2817,(R u12 Z444 12)⟩,⟨(R u1 Z819 1),Z2050,(R u30 Z3178 30),(R u1 Z819 1)⟩,⟨(R Z1099 u150 150),Z2368,Z3488,(R Z1099 u150 150)⟩⟩,⟨⟨(R u12 Z158 12),(R u30 Z1451 30),Z2679,Z4162⟩,⟨Z609,Z1765,Z2859,Z609⟩,⟨Z902,Z2135,(R (R Z3263 u123 123) u125 125),Z902⟩,⟨(R u7 Z1145 7),(R u107 Z2420 107),Z3604,(R u7 Z1145 7)⟩⟩,⟨⟨Z287,(R u30 Z1520 30),(R u101 Z2736 101),Z287⟩,⟨(R Z699 u94 94),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2909,(R Z699 u94 94)⟩,⟨(R Z966 u67 67),(R u107 Z2255 107),Z3309,(R Z966 u67 67)⟩,⟨Z1187,Z2482,Z3668,Z1187⟩⟩,⟨⟨(R Z360 u136 136),(R u91 Z1584 91),Z2777,(R Z360 u136 136)⟩,⟨(R u12 Z770 12),(R u101 Z1936 101),(R u57 Z3000 57),(R u12 Z770 12)⟩,⟨Z1023,Z2336,Z3351,Z1023⟩,⟨Z1209,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3825,Z1209⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u91 (R u75 Z1375 75) 91),Z2654,(R (R Z4031 u26 26) u90 90)⟩,⟨(R u12 Z455 12),(R u50 Z1726 50),Z2833,(R u12 Z455 12)⟩,⟨(R u65 Z843 65),Z2054,Z3211,(R u65 Z843 65)⟩,⟨Z1112,Z2373,Z3501,Z1112⟩⟩,⟨⟨Z179,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2683,Z4167⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2869,(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨Z917,(R (R Z2142 u58 58) u170 170),Z3295,Z917⟩,⟨(R u71 Z1158 71),Z2439,Z3613,(R u71 Z1158 71)⟩⟩,⟨⟨(R Z297 u69 69),Z1555,(R u50 Z2754 50),(R Z297 u69 69)⟩,⟨(R Z704 u94 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2920 57),(R Z704 u94 94)⟩,⟨Z976,Z2276,Z3313,Z976⟩,⟨Z1194,Z2486,Z3696,Z1194⟩⟩,⟨⟨(R u71 Z366 71),(R u91 Z1592 91),Z2793,(R u71 Z366 71)⟩,⟨(R u12 Z776 12),(R u101 Z1940 101),(R u122 Z3089 122),(R u12 Z776 12)⟩,⟨(R Z1044 u5 5),Z2343,Z3382,(R Z1044 u5 5)⟩,⟨Z1215,(R Z2615 u179 179),(R (R Z3962 u26 26) u90 90),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u91 Z1427 91),(R u50 Z2661 50),Z4076⟩,⟨(R (R (R Z489 u73 73) u76 76) u90 90),(R Z1734 u33 33),Z2839,(R (R (R Z489 u73 73) u76 76) u90 90)⟩,⟨Z865,(R Z2059 u103 103),(R (R Z3233 u64 64) u191 191),Z865⟩,⟨(R Z1126 u94 94),Z2382,Z3524,(R Z1126 u94 94)⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),(R u30 Z1503 30),(R Z2696 u114 114),(R (R Z192 u67 67) u76 76)⟩,⟨Z653,(R (R Z1839 u44 44) u164 164),(R Z2882 u184 184),Z653⟩,⟨(R (R Z938 u3 3) u27 27),(R u107 Z2201 107),Z3299,(R (R Z938 u3 3) u27 27)⟩,⟨(R u71 Z1167 71),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3642,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),Z1563,(R u50 Z2764 50),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,⟨(R u7 Z720 7),(R u37 Z1908 37),(R u57 Z2926 57),(R u7 Z720 7)⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z2311 101),Z3318,(R (R Z994 u28 28) u148 148)⟩,⟨Z1198,(R u57 (R u50 Z2497 50) 57),Z3754,Z1198⟩⟩,⟨⟨(R u71 Z370 71),Z1606,(R Z2804 u114 114),(R u71 Z370 71)⟩,⟨Z798,Z2023,(R u57 Z3110 57),Z798⟩,⟨Z1054,Z2347,Z3388,Z1054⟩,⟨Z1221,(R (R Z2641 u113 113) u123 123),Z3995,Z1221⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295286 ok2295286)
