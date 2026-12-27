import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2479494 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (lf 1044931881714614408) (lf 663631) (lf 68726792233005)) (node (node (lf 1302663) (lf 105565330604086) (lf 1302663) (lf 1302663)) (lf 106114751766673) (lf 9003002017000365523092) (lf 2056437)) (node (node (lf 118209782161559) (lf 14228774996) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860077) (lf 123709890977949) (lf 2089087)) (node (lf 14966579351) (lf 97926681079912863791333380) (lf 1153045214430691536) (lf 3326269))) (node (node (node (lf 9463472261) (lf 139648178307096) (lf 9463472261) (lf 9463472261)) (lf 837765199746654370) (lf 101553901283135817486237712) (lf 139104127393965)) (node (node (lf 14027202705) (lf 109963645616186) (lf 14027202705) (lf 14027202705)) (lf 12550824099) (lf 9076798001593970114710) (lf 16980549845)) (node (node (lf 84122707067016) (lf 138552693194836) (lf 84122707067016) (lf 84122707067016)) (lf 103916399599773) (lf 9298167940976811344028) (lf 141304358904033)) (node (lf 11208532131) (lf 98530627489893313900199942) (lf 55531914428452) (lf 3293515))) (node (node (node (lf 1122439) (lf 138548935098396) (lf 1122439) (lf 1122439)) (lf 8707709976289488486540) (lf 6107619411) (lf 1144046262788374734)) (node (node (lf 46731190509587) (lf 117660629778496) (lf 46731190509587) (lf 46731190509587)) (lf 135252212596886) (lf 8255168603) (lf 16980599019)) (node (node (lf 102815008776339) (lf 139654889193596) (lf 102815008776339) (lf 102815008776339)) (lf 69823216705591) (lf 140202833862875) (lf 3285391)) (node (lf 55528894275589) (lf 8560262138234951729288) (lf 132506789388489) (lf 10200743943))) (node (node (node (lf 7379382255801213173892) (lf 12214255668) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452267) (lf 46734747664404) (lf 132507057660081)) (node (node (lf 117108257235077) (lf 15302418532) (lf 117108257235077) (lf 117108257235077)) (lf 103916399583387) (lf 51133398294557) (lf 141304224768189)) (node (lf 846763051944411276) (lf 581699) (lf 53332689952801) (lf 3227927)) (node (lf 11745419427) (lf 6241787981) (lf 1941613) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 1712335) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 12214460470) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686353) (lf 51682885648406) (lf 2056439)) (node (node (lf 6715326495144419672198) (lf 15034081376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311925) (lf 123709890928845) (lf 69827176546366)) (node (lf 53330676293663) (lf 125908377215173) (lf 6778806307) (lf 3178821))) (node (node (node (lf 10000375941) (lf 102265050841116) (lf 10000375941) (lf 10000375941)) (lf 1053944579064422562) (lf 132506252353737) (lf 1957999)) (node (node (lf 5570207763) (lf 117660227125306) (lf 5570207763) (lf 5570207763)) (lf 4094074901) (lf 123709622509721) (lf 16577650871)) (node (node (lf 118757524684936) (lf 131955757547606) (lf 118757524684936) (lf 118757524684936)) (lf 139101174472877) (lf 1826911) (lf 141304224686273)) (node (lf 11476983971) (lf 44535120453701) (lf 134706081112293) (lf 3277139))) (node (node (node (lf 1122313) (lf 102266124582956) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 14698586323) (lf 62129856946257)) (node (node (lf 46732801155093) (lf 138551351017536) (lf 46732801155093) (lf 46732801155093)) (lf 450613) (lf 14832853203) (lf 17114816731)) (node (lf 981871590655615122) (lf 69823216672799) (lf 140202833862815) (lf 3211529)) (node (lf 15369281699) (lf 1695949) (lf 131957033566408) (lf 11543085063))) (node (node (node (lf 86321394720901) (lf 1597492) (lf 86321394720901) (lf 86321394720901)) (lf 62125695688749) (lf 119311307530437) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 1126003273486450842) (lf 53332555767837) (lf 141304224719037)) (node (lf 8117414155484147122316) (lf 1630403) (lf 53332488618016) (lf 3178789)) (node (lf 819750800901554310) (lf 7315628109) (lf 68726792478821) (lf 14362001415)))) (node (node (node (node (lf 1597587) (lf 10201194520) (lf 1597587) (lf 1597587)) (lf 96218878664867) (lf 1712209) (lf 132507057823949)) (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (lf 3959857203) (lf 122609976631495) (lf 2056419)) (node (node (lf 2214797335) (lf 16912449615) (lf 2214797335) (lf 2214797335)) (lf 33538661785629) (lf 123709890863261) (lf 1153061709118619886)) (node (lf 53330676293661) (lf 117111747289221) (lf 15369789603) (lf 3211591))) (node (node (node (lf 13221666949) (lf 109961632350236) (lf 13221666949) (lf 13221666949)) (lf 59926672416805) (lf 8855446076609906966728) (lf 7584210991)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 119311307448473) (lf 8389615707)) (node (node (lf 32437539397651) (lf 131956428636256) (lf 32437539397651) (lf 32437539397651)) (lf 1135012671898730652) (lf 53332690001951) (lf 1157564759124213952)) (node (lf 8338730055520019054755) (lf 43985364615176) (lf 8707908163813707907236) (lf 3277151))) (node (node (node (lf 9731907717) (lf 13892943916) (lf 9731907717) (lf 9731907717)) (lf 4228243495) (lf 14698569875) (lf 62129789599792)) (node (node (lf 46732801122309) (lf 1597519) (lf 46732801122309) (lf 46732801122309)) (lf 434201) (lf 14967070875) (lf 2072701)) (node (lf 51131384602653) (lf 141300197728433) (lf 140202699579551) (lf 3211535)) (node (lf 15369281669) (lf 1794255) (lf 7449960547) (lf 12214255623))) (node (node (node (lf 95118293049477) (lf 14227767348) (lf 95118293049477) (lf 95118293049477)) (lf 11879702701) (lf 121510599237829) (lf 1007715)) (node (node (lf 47830836371475) (lf 116561655005256) (lf 47830836371475) (lf 47830836371475)) (lf 1548349) (lf 68725718556749) (lf 139104664395965)) (node (lf 4228128799) (lf 46734412161093) (lf 141302345474265) (lf 3211559)) (node (lf 11879637129) (lf 15906513101) (lf 62129722662989) (lf 15301640199)))) (node (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 129205167038635) (lf 62128917192777) (lf 132507057627309)) (node (node (lf 11879456909) (lf 139650191573046) (lf 11879456909) (lf 11879456909)) (lf 3691405331) (lf 8191327264458147414166) (lf 1859763)) (node (node (lf 84122774184073) (lf 117661971955796) (lf 84122774184073) (lf 84122774184073)) (lf 95507501207548606221221916) (lf 139103053717661) (lf 1148555360443678942)) (node (lf 1335331) (lf 8412634141899923931268) (lf 55531981545509) (lf 3162443))) (node (node (node (lf 73735) (lf 117658213859356) (lf 73735) (lf 73735)) (lf 103915460059301) (lf 1728595) (lf 110621361578709332567638062)) (node (node (lf 7748434236364146507923) (lf 109964048269376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617327796375) (lf 1008925627905540248) (lf 8523833403)) (node (node (lf 102815008792731) (lf 138553766936676) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956087) (lf 105784551419033653416149022) (lf 3187075)) (node (lf 55528894275619) (lf 128107668971721) (lf 7382777926) (lf 3309935))) (node (node (node (lf 10268844169) (lf 125355869110316) (lf 10268844169) (lf 10268844169)) (lf 11879702699) (lf 46734814781461) (lf 132507192107185)) (node (node (lf 117108257235091) (lf 14362894422) (lf 117108257235091) (lf 117108257235091)) (lf 4501284810151336230954) (lf 53332555817045) (lf 563017030879117372)) (node (lf 121506572230805) (lf 140750441906352) (lf 9371954918370892693662) (lf 3326223)) (node (lf 3154436131) (lf 1925339) (lf 15906726059) (lf 12885426183))) (node (node (node (lf 918828892453707908) (lf 16107044916) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607919) (lf 9003002018649834406084) (lf 811059)) (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (lf 33539064504365) (lf 105181121531399715726917660) (lf 9445872513900345000124)) (node (lf 6375596055) (lf 55530236715013) (lf 1013431976714764496) (lf 3178801)) (node (lf 15637815461) (lf 13758931085) (lf 62129722466349) (lf 16912539772))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10200973336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127554490237064) (lf 647239) (lf 132507057873125)) (node (node (lf 1433735) (lf 12214362166) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 9003002018649834291348) (lf 2007267)) (node (node (lf 100615985488019) (lf 14362001487) (lf 100615985488019) (lf 100615985488019)) (lf 68723570860061) (lf 139103053766869) (lf 69827243663455)) (node (lf 122056462254230) (lf 97926681115943859833552900) (lf 1859683) (lf 3211583))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (lf 1053937981860438178) (lf 123709085556937) (lf 9298240007368016167116)) (node (node (lf 936845489248239752) (lf 12482895930) (lf 936845489248239752) (lf 936845489248239752)) (lf 12550824083) (lf 123709622509781) (lf 16443547861)) (node (node (lf 972861642219094152) (lf 139652204838996) (lf 972861642219094152) (lf 972861642219094152)) (lf 139100906021037) (lf 9298167940976811278492) (lf 141304358904001)) (node (lf 11476967587) (lf 927851487757353094) (lf 59380406452260) (lf 3342667))) (node (node (node (lf 1237127) (lf 139648446742556) (lf 1237127) (lf 1237127)) (lf 8707709974640019669132) (lf 5839151123) (lf 1080995317913600174)) (node (node (lf 46732801122323) (lf 123158187999296) (lf 46732801122323) (lf 46732801122323)) (lf 1107986125593821334) (lf 6376087579) (lf 16980599003)) (node (lf 120407194820755) (lf 69823216705583) (lf 123710025195679) (lf 3293443)) (node (lf 10773132750418740527108) (lf 8560262142083443769480) (lf 16175145189) (lf 10201653272))) (node (node (node (lf 1155085) (lf 12482723892) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 414377900465750036) (lf 141303419314385)) (node (node (lf 117108525670533) (lf 16107724912) (lf 117108525670533) (lf 117108525670533)) (lf 102816351084699) (lf 68725718605853) (lf 139105067180253)) (node (lf 990878240020267148) (lf 680003) (lf 53332622934096) (lf 3326231)) (node (lf 12282290339) (lf 7315529805) (lf 62129722712165) (lf 1105999)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 32438613270563) (lf 1695943) (lf 130307900350637)) (node (node (lf 1187857) (lf 13893025846) (lf 1187857) (lf 1187857)) (lf 132504104607889) (lf 47834259308566) (lf 2023651)) (node (node (lf 7895918115861830975622) (lf 15301640271) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738221912093) (lf 139103322218709) (lf 69827176415294)) (node (lf 18143888220177) (lf 117111478853765) (lf 876643) (lf 3195205))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 123709085524113) (lf 7584211051)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 3557072917) (lf 119311441666201) (lf 2056315)) (node (node (lf 118757524668552) (lf 138552827412566) (lf 118757524668552) (lf 118757524668552)) (lf 139101174472861) (lf 53332690034775) (lf 141304224555201)) (node (lf 12013854883) (lf 43985364631620) (lf 130307497435301) (lf 3178845))) (node (node (node (lf 9739988966106397196292) (lf 105564659515436) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228259887) (lf 14295916691) (lf 62129856716849)) (node (node (lf 29139004465157) (lf 139650862661696) (lf 29139004465157) (lf 29139004465157)) (lf 532535) (lf 16846135515) (lf 17114816699)) (node (lf 981886983952621714) (lf 96111964126363120197550110) (lf 140202699612375) (lf 3227913)) (node (lf 125905692565667) (lf 1679555) (lf 1925227) (lf 11543830572))) (node (node (node (lf 95117487743109) (lf 13422362676) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446957) (lf 119311307530389) (lf 9445818464107209818288)) (node (node (lf 47830433718291) (lf 17047249022) (lf 47830433718291) (lf 47830433718291)) (lf 1126003273486385306) (lf 68725987057741) (lf 141304224653533)) (node (lf 990895282651824268) (lf 1728707) (lf 123710025212121) (lf 3309861)) (node (lf 11879637157) (lf 3984911095072614285324) (lf 59930565189677) (lf 14362402902)))) (node (node (node (node (lf 1597603) (lf 13892780056) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 53331750395977) (lf 132507057823917)) (node (node (lf 5436088337) (lf 125356540198966) (lf 5436088337) (lf 5436088337)) (lf 3557187619) (lf 135804653068487) (lf 2056403)) (node (node (lf 2214797333) (lf 16913129596) (lf 2214797333) (lf 2214797333)) (lf 68723570810925) (lf 139103322218653) (lf 1153061709118619870)) (node (lf 53328528744465) (lf 125907840311429) (lf 15772442787) (lf 3227975))) (node (node (node (lf 13221798021) (lf 10469629980) (lf 13221798021) (lf 13221798021)) (lf 59927477755949) (lf 8265082710607389065360) (lf 69826572574767)) (node (node (lf 12013707411) (lf 139650460008506) (lf 12013707411) (lf 12013707411)) (lf 4228309015) (lf 123709622395033) (lf 8389615675)) (node (node (lf 50031738724379) (lf 138553498501216) (lf 50031738724379) (lf 50031738724379)) (lf 1135011022429847708) (lf 69825498701855) (lf 1157564758318907584)) (node (lf 1351717) (lf 128107668906183) (lf 9003056068993060733092) (lf 3318163))) (node (node (node (lf 10268778629) (lf 116559775957036) (lf 10268778629) (lf 10268778629)) (lf 7449468967) (lf 8043744303020015894674) (lf 62129655382064)) (node (node (lf 83417800140907063963435012) (lf 1695939) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 532505) (lf 14698569883) (lf 68727664902236)) (node (lf 3394471141484863324172) (lf 12953551024) (lf 9371954918371161194702) (lf 3244303)) (node (lf 125905692565637) (lf 1925327) (lf 4501501009324950700074) (lf 12214919222))) (node (node (node (lf 112711552966797) (lf 14362001460) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 121510599237781) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 117661166649416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738222026805) (lf 51132995575837) (lf 139104127525053)) (node (lf 6375612447) (lf 55530505183301) (lf 141302345474257) (lf 3227943)) (node (lf 15637815463) (lf 14027432077) (lf 62129722662957) (lf 15301927012)))) (node (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 102816082649251) (lf 53331750363153) (lf 139104127590605)) (node (node (lf 14026940557) (lf 105565599039546) (lf 14026940557) (lf 14026940557)) (lf 12550856883) (lf 9076798002144061571222) (lf 1728691)) (node (node (lf 119307280507029) (lf 123159530176596) (lf 119307280507029) (lf 119307280507029)) (lf 106115557187757) (lf 139103053652125) (lf 141304359002353)) (node (lf 2617548835) (lf 8412670172895966150788) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 188423) (lf 123155772080156) (lf 188423) (lf 188423)) (lf 6936768500368374268044) (lf 5839167571) (lf 140203907735787)) (node (node (lf 1220629) (lf 12885549120) (lf 1220629) (lf 1220629)) (lf 135801968320663) (lf 1008925627771322520) (lf 8255266875)) (node (node (lf 120407194837147) (lf 139653278580836) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956079) (lf 105785658228184424664121374) (lf 3195139)) (node (lf 29140078338053) (lf 8560262142083443769540) (lf 7382777894) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 131952938975276) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 51132995510293) (lf 132507192074417)) (node (node (lf 117108525670547) (lf 15033172035) (lf 117108525670547) (lf 117108525670547)) (lf 4501284810151336230938) (lf 68725987057755) (lf 68726725247036)) (node (lf 121508719730843) (lf 17181450416) (lf 9371950412022486253726) (lf 3195157)) (node (lf 3691307043) (lf 1053962173398220994) (lf 16846282987) (lf 12886007872))) (node (node (node (lf 9961593105864873607174) (lf 16912449588) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460909) (lf 8117540287063797563540) (lf 679987)) (node (node (lf 118207768879251) (lf 138551887888456) (lf 118207768879251) (lf 118207768879251)) (lf 33539064504349) (lf 105181121517887267174711324) (lf 9445872513899808129212)) (node (lf 6375858207) (lf 55531042086981) (lf 1153045214564942040) (lf 3211569)) (node (lf 15637815433) (lf 15906611405) (lf 68726792429645) (lf 17046683655))))) (node (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 127555161342088) (lf 778319) (lf 139104396091627)) (node (node (lf 1433759) (lf 13087719478) (lf 1433759) (lf 1433759)) (lf 12953460881) (lf 1761367) (lf 2007251)) (node (node (lf 118209782145171) (lf 14362992726) (lf 118209782145171) (lf 118209782145171)) (lf 35738221977645) (lf 121510733455517) (lf 69826438225983)) (node (lf 53328528793629) (lf 117111747322053) (lf 827491) (lf 3277119))) (node (node (node (lf 11074084997) (lf 10469408796) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430763) (lf 114912724066449) (lf 8855504637150434525356)) (node (node (lf 1204243) (lf 13893058618) (lf 1204243) (lf 1204243)) (lf 3557187621) (lf 119311441764553) (lf 17114783959)) (node (node (lf 118757524684948) (lf 123159664394326) (lf 118757524684948) (lf 118757524684948)) (lf 139100906021021) (lf 9298154428528259072156) (lf 141304358772929)) (node (lf 12013838499) (lf 963883583311200390) (lf 130307766132963) (lf 3244369))) (node (node (node (lf 1368199) (lf 11543150636) (lf 1368199) (lf 1368199)) (lf 8707709976289488437388) (lf 102157552558725185994768402) (lf 1144045712696787118)) (node (node (lf 29139004497941) (lf 125357211287616) (lf 29139004497941) (lf 29139004497941)) (lf 135252212498582) (lf 4501428942933745877018) (lf 16980598971)) (node (lf 120409073901723) (lf 69823216705567) (lf 140202833862871) (lf 3326211)) (node (lf 10773348923200854310916) (lf 8560262142083443753096) (lf 15638241481) (lf 10469212167))) (node (node (node (lf 24740957921293) (lf 12885426228) (lf 24740957921293) (lf 24740957921293)) (lf 1071953480082866342) (lf 50583239688212) (lf 9445818464107210014928)) (node (node (lf 702645114753925252) (lf 16912449603) (lf 702645114753925252) (lf 702645114753925252)) (lf 846779546229620890) (lf 53332555767885) (lf 139105067180221)) (node (lf 990895282651873428) (lf 811075) (lf 53332622934048) (lf 3326235)) (node (lf 12282355879) (lf 6241755205) (lf 68727060930667) (lf 1695879)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 1827023) (lf 139104127639725)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 1466419) (lf 51682885550102) (lf 2023635)) (node (node (lf 7896026205551422750854) (lf 15302516836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723839311917) (lf 123709890928797) (lf 69826371108926)) (node (lf 53328528777241) (lf 125907571875973) (lf 811043) (lf 3227973))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 59926403964965) (lf 132505178546321) (lf 69826572574827)) (node (node (lf 3422740499) (lf 125356808634426) (lf 3422740499) (lf 3422740499)) (lf 33538661720085) (lf 123709622493385) (lf 8523849851)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 139100905906333) (lf 69825498701915) (lf 141303419248833)) (node (lf 15235080355) (lf 40136872591368) (lf 9003074085041039229124) (lf 3277149))) (node (node (node (lf 9740205138888510980100) (lf 13087637548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449485359) (lf 14698602707) (lf 62129789829200)) (node (node (lf 46731190509573) (lf 13422362691) (lf 46731190509573) (lf 46731190509573)) (lf 450585) (lf 14832853147) (lf 16846250171)) (node (lf 1286173) (lf 1581121) (lf 122610245099679) (lf 3326217)) (node (lf 11611185285) (lf 1794253) (lf 7449976939) (lf 425991))) (node (node (node (lf 95118293082253) (lf 647220) (lf 95118293082253) (lf 95118293082253)) (lf 62125695672337) (lf 121510330785989) (lf 9445818464106941382832)) (node (node (lf 47830836387863) (lf 13422420040) (lf 47830836387863) (lf 47830836387863)) (lf 9224218816401005428890) (lf 53332555702301) (lf 141304224653501)) (node (lf 1302559) (lf 1859779) (lf 123710025212113) (lf 3326245)) (node (lf 11208532105) (lf 14027432133) (lf 68726792478765) (lf 15033171975)))) (node (node (node (node (lf 873787397950718084) (lf 116558433779736) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 62127843418185) (lf 139104396091597)) (node (node (lf 5436219409) (lf 131953610063926) (lf 5436219409) (lf 5436219409)) (lf 3557187603) (lf 122609976533143) (lf 2056371)) (node (node (lf 2214797321) (lf 17046683727) (lf 2214797321) (lf 2214797321)) (lf 68723570810909) (lf 139103053717709) (lf 1153061709118554334)) (node (lf 53330676293649) (lf 125908377182341) (lf 1876069) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 13892812828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3984766962290204639244) (lf 8855378520966094717072) (lf 8523735147)) (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 1008925627905638600) (lf 8523833451)) (node (node (lf 10404368998033204142098) (lf 139653010145376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1135012671898615964) (lf 69825364451415) (lf 1157563658807279808)) (node (lf 29140078338083) (lf 128107132035269) (lf 9003074083391570215076) (lf 3342687))) (node (node (node (lf 110511187370117) (lf 117659287601196) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 1744981) (lf 132507192107241)) (node (node (lf 83418980732527781374738436) (lf 14228676692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1405158271735988248) (lf 9224371956933029675162) (lf 68727664902204)) (node (lf 3394471143134332092428) (lf 140750441906352) (lf 8265145767599913156766) (lf 3260687)) (node (lf 1026915284114751620) (lf 1794243) (lf 16040960235) (lf 12482723847))) (node (node (node (lf 918820095555379332) (lf 15033172020) (lf 918820095555379332) (lf 918820095555379332)) (lf 12953460911) (lf 119311307415701) (lf 1007667)) (node (node (lf 84023517438318590189256710) (lf 123158724870216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738222026781) (lf 68725718556701) (lf 9445872513900345131228)) (node (lf 6375596059) (lf 55531042054213) (lf 141302345441489) (lf 3309863)) (node (lf 15637733513) (lf 14832738501) (lf 68727060930637) (lf 16107233392)))) (node (node (node (node (lf 4630683653) (lf 131951596797976) (lf 4630683653) (lf 4630683653)) (lf 129204361715875) (lf 62128917192721) (lf 139104127590573)) (node (node (lf 11879456905) (lf 12482797626) (lf 11879456905) (lf 11879456905)) (lf 12282388643) (lf 9076770979996205891734) (lf 9224480056518695862450)) (node (node (lf 119307280507017) (lf 125358553464916) (lf 119307280507017) (lf 119307280507017)) (lf 106115557187741) (lf 9298167940976811344076) (lf 141304359002337)) (node (lf 6644080675) (lf 1630279) (lf 59380406698052) (lf 3244363))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 6107603027) (lf 140203907735727)) (node (node (lf 15944596496403) (lf 13893107776) (lf 15944596496403) (lf 15944596496403)) (lf 100617260679318) (lf 1794139) (lf 8255135803)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956063) (lf 105785658223678075989245982) (lf 3227907)) (node (lf 55528894341157) (lf 7969930299079227113608) (lf 6577242150) (lf 3187075))) (node (node (node (lf 13490069641) (lf 138550008840236) (lf 13490069641) (lf 13490069641)) (lf 16040468655) (lf 50583239802948) (lf 141303419347177)) (node (node (lf 86321931657349) (lf 15033983072) (lf 86321931657349) (lf 86321931657349)) (lf 4501275802401721630746) (lf 53332555816989) (lf 141304224768237)) (node (lf 121506572181645) (lf 140750441906352) (lf 1843297) (lf 3227925)) (node (lf 3691372583) (lf 1679437) (lf 16040943787) (lf 1597447))) (node (node (node (lf 1302673) (lf 17046683700) (lf 1302673) (lf 1302673)) (lf 11879686289) (lf 9003002018649834406036) (lf 67076786634802)) (node (node (lf 100615985504407) (lf 139651399532616) (lf 100615985504407) (lf 100615985504407)) (lf 68723570860085) (lf 123709890978005) (lf 9335178535360133824700)) (node (lf 10671579287) (lf 55531042021381) (lf 1153045214564942032) (lf 3326257)) (node (lf 96768164659336) (lf 14832738445) (lf 68726792429613) (lf 17046757502))))) (node (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (lf 127555161325704) (lf 909391) (lf 132507057873069)) (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 16174817457) (lf 51682885648454) (lf 2007219)) (node (node (lf 118209782210711) (lf 15033172047) (lf 118209782210711) (lf 118209782210711)) (lf 35738221977629) (lf 139103053766813) (lf 69827176546398)) (node (lf 53328528793625) (lf 125907840344261) (lf 7181475939) (lf 3350935))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 1053944578930204834) (lf 132506252353741) (lf 9298240007368015970476)) (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (lf 4094074917) (lf 119311441764505) (lf 17114783927)) (node (node (lf 972861642219094152) (lf 125358687682646) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557073053) (lf 9298167940976408625308) (lf 141304224686305)) (node (lf 15235063971) (lf 1646665) (lf 125909316706469) (lf 3342673))) (node (node (node (lf 1630343) (lf 100067101294636) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 14430150867) (lf 1974385)) (node (node (lf 46731190542357) (lf 131954281152576) (lf 46731190542357) (lf 46731190542357)) (lf 4362526773) (lf 14967087323) (lf 17114816747)) (node (lf 120409073868947) (lf 69823216672815) (lf 123710025162911) (lf 3350935)) (node (lf 11611185315) (lf 12175328519692063703106) (lf 16175145161) (lf 10470088732))) (node (node (node (lf 42334217805837) (lf 548916) (lf 42334217805837) (lf 42334217805837)) (lf 1450033) (lf 121510599237843) (lf 9445818464107210014896)) (node (node (lf 954848892909928580) (lf 16913031292) (lf 954848892909928580) (lf 954848892909928580)) (lf 1126003273486450858) (lf 68725987057749) (lf 139105067049149)) (node (lf 990895282651873420) (lf 1614019) (lf 53332622835744) (lf 3178785)) (node (lf 100617059360931) (lf 7315497029) (lf 62129722712109) (lf 14228185172)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 32438747488291) (lf 1958095) (lf 139104396091621)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 3691421747) (lf 122610110881943) (lf 2023603)) (node (node (lf 1253401) (lf 16107823216) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 139103322218701) (lf 9445881521099734106334)) (node (lf 53328528777233) (lf 125908377247941) (lf 15772459235) (lf 3162439))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (lf 33538393350181) (lf 132506252353681) (lf 8523751535)) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 270245118056103956) (lf 123709622493337) (lf 8389615723)) (node (node (lf 32437673631771) (lf 125359358771296) (lf 32437673631771) (lf 32437673631771)) (lf 864795044787617948) (lf 69825498701911) (lf 1157564759124345056)) (node (lf 12013887651) (lf 43985364631560) (lf 9003074085041039229092) (lf 3211615))) (node (node (node (lf 84122371432581) (lf 109962706092076) (lf 84122371432581) (lf 84122371432581)) (lf 7449468971) (lf 14430134419) (lf 62129789829168)) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (lf 532533) (lf 14967070931) (lf 16846119099)) (node (lf 51129237069845) (lf 4362592305) (lf 140202699612319) (lf 3162383)) (node (lf 15369347237) (lf 1925325) (lf 7315742819) (lf 1105972))) (node (node (node (lf 112711552868493) (lf 1695796) (lf 112711552868493) (lf 112711552868493)) (lf 11215908654132681342992) (lf 121510330785941) (lf 9445818463007429755056)) (node (node (lf 47832447000599) (lf 13893173320) (lf 47832447000599) (lf 47832447000599)) (lf 1126002723126591642) (lf 68725987057693) (lf 141304224522429)) (node (lf 2214846487) (lf 1613893) (lf 123709890961617) (lf 3162407)) (node (lf 15637733541) (lf 14832771277) (lf 68727060930661) (lf 15033491552)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 62128917192781) (lf 139104396091565)) (node (node (lf 9731940489) (lf 138550679928886) (lf 9731940489) (lf 9731940489)) (lf 3959873587) (lf 9076798002144061571270) (lf 1859795)) (node (node (lf 144128933447761928) (lf 17047347326) (lf 144128933447761928) (lf 144128933447761928)) (lf 68723570745373) (lf 121510330736797) (lf 1153061708850118878)) (node (lf 87045020344130017658339344) (lf 7822338331541218279556) (lf 59930162520101) (lf 3342663))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 97318390292621) (lf 8855446076609906966672) (lf 8523735087)) (node (node (lf 14161240211) (lf 13087801408) (lf 14161240211) (lf 14161240211)) (lf 279253416822489110) (lf 977398781112287384) (lf 8523833435)) (node (node (lf 87421711769747) (lf 131956697071716) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956091) (lf 69825364418591) (lf 3162371)) (node (lf 55528357404707) (lf 114912455598217) (lf 9003074085041038983332) (lf 3285391))) (node (node (node (lf 13490004101) (lf 123156845821996) (lf 13490004101) (lf 13490004101)) (lf 4058562945784431853606) (lf 51132995624981) (lf 132507192107217)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 1531963) (lf 1810525) (lf 68727664771132)) (node (lf 103914386186389) (lf 17181450428) (lf 9371954918371161129118) (lf 3293455)) (node (lf 1368103) (lf 1925315) (lf 16846266603) (lf 12483354682))) (node (node (node (lf 918828891648401540) (lf 15301640244) (lf 918828891648401540) (lf 918828891648401540)) (lf 16174686383) (lf 121510330671253) (lf 811091)) (node (node (lf 87421443301523) (lf 125357748158536) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311931) (lf 68725718491165) (lf 9445872513900345131196)) (node (lf 4228112407) (lf 46734143692805) (lf 9445746397716005191888) (lf 3326247)) (node (lf 11879620745) (lf 15906480325) (lf 68727060930605) (lf 16912449543)))) (node (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (lf 129205167022243) (lf 101553310987325458780586000) (lf 130307497500845)) (node (node (lf 14026940553) (lf 13087752250) (lf 14026940553) (lf 14026940553)) (lf 12282388627) (lf 9076798002144061472918) (lf 16980549861)) (node (node (lf 119307280490633) (lf 131955623329876) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472891) (lf 8265136760400524181660) (lf 141304359002305)) (node (lf 2886000675) (lf 5839069255) (lf 59380406698020) (lf 3260747))) (node (node (node (lf 581639) (lf 131951865233436) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 5704933395) (lf 140203773485231)) (node (node (lf 29139004465171) (lf 116561118134336) (lf 29139004465171) (lf 29139004465171)) (lf 135252212596902) (lf 6376104027) (lf 17114833147)) (node (node (lf 120409073885339) (lf 139654083887216) (lf 120409073885339) (lf 120409073885339)) (lf 34638576148511) (lf 123710025195735) (lf 3252619)) (node (lf 55528357404677) (lf 8560226109437932765320) (lf 7382548518) (lf 3219847))) (node (node (node (lf 13490135177) (lf 139649520484396) (lf 13490135177) (lf 13490135177)) (lf 11745452199) (lf 50583239802900) (lf 132507057856721)) (node (node (lf 117108525703317) (lf 15301640259) (lf 117108525703317) (lf 117108525703317)) (lf 4501284809600976371738) (lf 68725718605909) (lf 141304224768221)) (node (lf 121508719730837) (lf 565315) (lf 53332690051153) (lf 3211543)) (node (lf 10846928735012479320070) (lf 5436448837) (lf 9224444023324234498218) (lf 1597575))) (node (node (node (lf 1433745) (lf 102266795671606) (lf 1433745) (lf 1433745)) (lf 16174686381) (lf 9002984002601856041108) (lf 2023669)) (node (node (lf 118208171548823) (lf 14227767375) (lf 118208171548823) (lf 118208171548823)) (lf 33539064438813) (lf 139103322218715) (lf 9445872510601273245884)) (node (lf 14966579355) (lf 97926090784102505085681668) (lf 1153045214564909264) (lf 3227961)) (node (lf 127555161342116) (lf 15906480269) (lf 59930162339885) (lf 85772107743256))))))
set_option maxRecDepth 524288 in
private def p2479494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7c2de49ed850209cc044477984de1de403d4959831a15a22ccc6bf0b32248c475891713f21ff443e895907220b4441080d9151200524acc6bf0b32248c48b86c111d6256416482d1113227b441049ad93461b7435f89170d8223ac2cc892312b227e43fe86930d221a041c785b5090200bc43e89ad01b229823a8c75100f52a161f6866e93471afc4d18a83950620824d1c6bf122e1b044758599124625644fc887d134624ec1c789ed059222624d1c6bf0d0223ac48b89f90b32248c54288cb1346217c360895910fa06f4164889913da2a3e1b78998951b0e7c545c5850b7127b6349868108f227b424049a38c42268a542c6bf15092a2634a868905921e7c44c49ed8ffa23ac07080d9002a1a54344811b13d92a1e4658a85859e21f2541c2d110f92a060bf814a844b09641124a7f87f216d253ec10505851e763ce83c694f716142ce4a798d261a2453bc101093929d61ba85a294a702d45294a73819e29c62748a6a94df168433b846094db0dd44c94a6b86ea119252ec36f08c9166635f887d0b3229744964a698d221a042e285ae94bb1afc34a868905920b4444c88210dff040416045998d7e10ec2cc86ff1086033c52e845f09d224d237fc6bf11d61ff434a86890dfe0b2416888991042037406b879f00291bfe2cc86df0dc21b1435f88b311d6245c4fc86ff05f2217c039816a94c30b4441046ff8b321b7c37086dd0d7e23ac48b89f90dfe1ca452d494b825a082416e46ff8ffa23ac49f82cf11960b241688899104205ac03183f900e6298442f893b037a17cc11a826706a5166635f88eb122e27e436085990176033c421894b14b60cac37d83ff02d5166634086bf0d821b1445988eb122e27e437f82910b32186c310893b10be299e0de82ae8b3310ec2cc846094cb09ec1ae45998d7e1b1445982910d021b04475891713f21bfc21d859894c7171c3374a618d2a1a4434486810b6a16b40e481ef03a20b0c52fc0f900291bfe48b88eb05e20bec17c884310be252c31086fe8b330dbc35586910d0219f415781b30b3216d449d4a5d8e56296e16788ca8f3f078c15f4741878e1d043cf4a5983ae16f252bc6930d020e14252847894ab097c0d4822894a705f40a549558d3e1a442c789550de929461c685b2949f008c4b74a4d82020b0a525c6ad13fd29262cf86710da9291e34e82ef089205f40a449f793ee1bdc1fa89f8947f140c51f47b785360ba23c2c28506b51d563aa87b70f0929162f786d4948707441014a41871e11e251fc449090128f635181d1072a16ca51dc63b0c0a199251cc277011128de3018a358b1e16b2519c0e108fd28c602a838b07811e661b7899285170a2c13c80888e731ce43cc83c6945f18bc297870c945b16142cf4a2b883a194a514c6ad0da9289e14882fd055d27de37d86f90c0a18544fb45d18b9a17442ce4a2582fe13442ab4a2388761222047c3ad011e0eaa510c5850b75287e33a870a943b098c12e8204940b09ec50246fb8df61a0437f4a1b942e022450cc13905d1285e10982e6942b09d41a94a13871216b2508c62f0c99283e34886fc92f31c7c4bc4991827a26423cdc79b078d283606c8120941721fc17c884694131b14365872e940f231430788c692df0a744b74a05838e07f2501c21505d9280606f85190d42111c23e49cd853604e44e649ff8a5e1c2a4fec2710111055e173815705dd27ee0f282bc93f31b044fbc6c307b527d635089f38a320cac37c49f1840a068410349ef89ce15a24f6c1e3058527ae0f2808893d30c14184885c93cf09fc0e7820693cb035c4e849e38392080a4d1c3291345278630e85ae93bf183c2d7415582aa178426b86f493bb1a4c37e49db8d4e0b024ecc3f707ea1bd24ebc6bf0de9275636582ee93a71ab42fe86d493a3078c00a49cf8d661b5a4e6c2c10d120ba24e5c72b06b927264cc88c4938f1a8c4e2c3890b65270e0f1829d058527060f181fc937f1a9c38849bd802a26ee1b38369078126e60f289b7857a1a3c16249b5802a26ce0f1829d057926c613a81e5040926be13a8088935b072400a49ab840e08140d081d49353185c37b49a7889211f24d2c3c307820fb41cd49a38dee1bfc3608958932b1a8c34b8591132a11fa4d0c9a104f609fc46349a190960a1c42d499f89620364093499d89d2119246ac8d50029266e21483c2933316142d049978fce2404044499581b200524c9c43b08c1264622580b8931f12c41e0498d913e1f5c00a498b8e3a230a4c4c4b30251261e1438666930b23dc2e188f8930705fc0a4498186821c2a4bfc6310c5625f603d83c70ea21efc3cd44698d2e11a42d9497b8a321be24bcc6bf0ded25de223849c92eb03e41604973872a12024b8c4e903221592084c17d016a04224b7c29f002925b628c86fc92d7144428083da92d3111c24b496791720b3c435496581b2112c23e496389ea1b5a4b0c28706b51d6626b86d28e8f01ec3a3875892bf213c193883092bb06a40f4495b86de118239fc2450482068c114473d80061cfc39e49598a0614541ed49578592221a4aac4ff0a1e0f6a4a9c003078e1cf43dd879c92a30f64292494f8d661b523a2c0030e8e1d123bcc74f0f7a1de24a6c6c70d920f6a1ebc3d70029252e283851b07b507760ee86310b75252620b84ed0ad1251e1c48478928b0b2c4a1c2cf10c1) (q (ReplayFast.packedGroup 6 0xa1413a808901fa048402981f112de0af2198c483109105860b0833104f61492083c6a9020e0b02265c4cb098e1c4a44fc72506b5149636884550a4a2544290835306b60c6c392889e86630cc4591c2d110110cc619884d7035a05844158315162e1f6c36884550a4a2b7e13e89eb05362b7a590c63d0cd50cc6168880909ae06b40b0882b062a2c5c3ed88b70da211542928951164227ac14d829d12de0cc40e6805303fa079415c8229024200a411d4b21835a1b4422a81610a4220ac18a84d716422b7a58bc6a7162d2c8614d87db116e2c8435386cb05820afc07c81e3002a01ac38b85730ada1c4a590c4d7162f2bb446541618ece0582565c101093125ae4b580890536010c02282bc92d72294565416182c206b426b88b7117a2c5c4b54b1f8d5a2c6a58bcb1715bd2c762598988963718bc3844b1785360c8458b4b1985362c5e366821905cd05860b0827b02c22c56193835282c3135c0b08ade961b0374583c053024105863ed86d108aa2c1c0d682d11012286c13e816094370c8414d8a1a95bf120c44d4a1b94361a244f5416186422b7c0368ac30e2e0fbc28e84cd02c12bee30985b0835b020c5868afa835706b40d5869c96270c5417e8828961b135c55c82c9161a2c4618d874e961f14dc29a897c88b3116422e4b0d890621fa3b3c3270e9f09ec1a9419780f6065c3a787bd0ecd2c2e30981cf0b61127e20684090afd126624c868d093d227e26b8483113e22cc3aac31515d914961e483d10a49058654d816085d71d5403d42e585d61a541724b09899613341744b0787920f4428e4af5915622cc29788a882b7056c57a4b0585920b444024b03839a081a1cdc36707352bee1648846913f227c4b5882893a3035c07b812488b319dc22c85a08107020c4e88afb09ae232c580c31315d92bfe080849a95f72bec1898afd89ae2bb257dc31309ae0a1c36b84830ce622cc22f80cf15f60d4a4f5c2c1057e03f44f54afb863a210a57cc0f902412bde0f282be95eb19b433783fb0baa0f6a579c0d702412bbe01780e693a3020c18984d713a224fc576c6ad0dad2bae2558ace95d31324263849695b304042558a5f80be04a24e8c4d715b1262602f812a929b03740954511863a209a0adc36706d20eea041c08305a20c4c11586d102b61a9c52f8989101a20243e1881313a21c4c365894d0a220ccc1ab49d18a920d6c4d7c285135d26264c4878506b60a1c13a85db0ada15ac57545db8d4e1c54389840f0bb6190a4c4c4d7131222dc45e87db13a21a9c26b8ae90ade15ac57682890e2e0ff44a6871295db1a9c38a87130c7a1a5404480fd05812746353805312de0b0415f80f913a12ba6095812901762b9608088c1156f10ec22f4a5f89ae1c84392898995b6231a0adc08302b61c9455c415b94be020c168845502b62b9455c856d0ade26243688ab915d22bb403e8059156d2bb61f7840906b610d413a805f06ae04ac0af8aee93131e141f7840906b610d413a805f1312010c07f808882b70b445728a5f01062ae41ad828504ea2bac259856b09522bb456e84550da202241ab8aef02b62bcc074818295e70b24443888f15e30e7c56b4aef8e2a25443214aed85921f4a575c57f081a15240448ae9808601040944add8592222a52fc0830e42258455c471780b2028a38ac7170d121c524a8c3cf12a1020e168831309ae11543688adf01062b7457088091572170c3ed86a70b6e0dbc24186db1136178414d85b1058207240e88a5e95cf103c204866c95cb0b244024add8106135c56e8ae18e46258256ec313118a17f436d4ad986262b6a041c4d705a20c4c0418adb103916de36b867308b916c62db86830b61020e26b831301062b4c36d4ad78876122a569c5fd0bee24da041c4d706260b2456e86d108aa14841158ad715be1a9c56980830d061a642c882c1057e010c08080f9002a037456c85b703ea037409585c509692b660138ae095a71b4422a8adf0a422b6416082bf008603e40d08ad295bf0f2c1ea851c95b32b6402181d112dd2b66162804512de037401281208107135c18982c90da211541158ad701060f241e683cf07ea16d4343867f0d022b7c56e82c1020203f42aa408389ae0c4c16486d108aa08ac56b851d07b20f541e886c9098e2b7c56e86a70e322b64321808304ba098c4b78ae3804e07f2570c38d096a04aa56fc5b50d0e19fc56c8add912a2b6e2fb86da95b30afc38c82630c852b5e1fd862707b2147256ac4190ca52b4e0e880148a4f0b2444845218a4e0f342904ad180be2b3e0808128959b015c5214acb8fae0222564c58f0c892b1e4c98461118210e4354869c958b1a7c0e885ae9587071c10a823a95830a2402e8204957f11042958486957b1ab43854abb80da05aa39bc7bd0e6e000a3c6c7bb0f192ae61648880956f04a409580af02192ad602f8204956703a4245474b8f761d2a558c6890cfe2abe30a86f4955b127424f844d0aad2aae1fe807495531a8428c848108f6111c25c4aa78d662a9627786d68f471e8c1e34aa38d1a11e2550c51908f92a7e22384a508f92a7636687b689070bf44e7447b88f61a142414a9b81ba035c00a4a998cea1b6254bc37508c10dde02f83c083b70ddc54a85bd0b72076c3158952952b162c2c689529527139c22f4a918ce6117a544c1d7058529861ba8a7a93f3) (ReplayFast.packedGroup 6 0x13a422f4b3d8d7227fa59dc6b916352ce6195816a966f09743214b358836104c5944b338c5a1e2a598c5850b7929be1ba8a6e946300245184b2f865228ea596c3291657185c37d4b298a5a14cc4be4b1790a2216c30a8a4f8012293a589c0110f752b9621f845e959321bc37d86f90c0a18543618ac78026004400487ca952b004c00880090fb91fae37c86c30df6188430688bd152a004c3f54a3b914a28ea53ac5f314e928ee54a8a3a9583105c4be4a958df21bec36086c30c420022527c01100261ea251fc01300221f0a51dc6f90df61b0436186211463004c008898c93ef004c00887bc8ffb004c3fe49d58f6214e24b5c26b0ca5251e2d985af07ee0e5a475c17d016a0432473c6810d2611f2471c27d04e225aa470c29b042a071c0f181b10d160afa46ec215035a004a46cc68105d123561d1849891a71a8c2c7869c91a30a6c4ea48cf85460a841ea42958d46251a149c293052a1cf245bc3fb07ee1202442c29b0d960b9a140c051014509ce18d8273050220ba434c5870cf91116296852f0f461d0422287450b1219f2426c6a30b6903de151844b01ee050405c482f811204e4172482d85420bb2406c6870d3612020a3c14707a91ff600887c68ff31a1c34d82a10feb0d9c24047f3805a01d23f7c8bd0432002445e821504321fae00887dc802b1fd400a47e78fde22da3f1c7f911091f0e3e1880c8fc31f4c43447dd8fb621323e5c7cf105d1f1e3f388d48f7f1fac3ee47bd8f8e1efa3ddc7f30f791ece3fe87ba8f531f2c3d947958fc21ea21edc7e507b51e1e3f18794806f00dc3c34369808e0da23efc04510590e9620583a48747102c1d1479b8fca1e6a1d0c40306c20e821edc7df07b5004e00983da801300241ed401180220f6a00ac8e3002922de46e8014910b239c00a480d901a0052434c8850029213645b8014905f21a400a47dd91b200523dfc82f00291ef647080148f7723ac00a47b3909a00523d4c8cf00291e6e46980148f2b234400a47878fba00521eac3d500290da61b4801486d70dac00a43cb879600521b3c36700290db61b680148f031e1c3c0477d8f0e1df23bbc7870eed1db63c3876c8ecb1e1c3b247638f0e1d8a3a6c7870e9901ee3d9807a80071ecc00147938f661e523bfc7bb0efd1dce3dd87728ec31eec3b0475d8f761d723c7c7bb0f251e2e3df879a8e771efc39d476f8f7e1e2a3adc7bf0eb51d5e3de876e8ea71ef43c744458f52111203dc75700f51d0e3a9807a80071d0c00141db86e2076a0adcae702b526ee1b389f6932b0db44ca49a5937626924aac36d12a928962e38ac093f712c451849e78e3628ea4dac29b13f525be2e189e683bf00f40ef40f3807603ca222c363088918e6203863888431004210438186be0e0229ec4050a7914e620285388a77101429d438386be0e0a1bfc35f06fd013601c804c809700e402543a1807e0e8220fc401083d03d601d80f492bb103c56448338d4228fa1cbc367072d01860208060886b102421a4433881210ca21bc409086d10c620484308217010c085410d80860432416c25f12b9190e207864283d301140f44557881a155a229c36b08a50e661b383988c83103c320455b881a156a2aac40d0aa9156620685588aa710342a943a586d20e92322c40f0c890e8e1b483a28f8b10345124109808604223d0c40d081225ba22bc4110ca1067622b89b5158e06722e7c72306b50f1e3178a20833b2c4c0ce84f5019e071654886d6833b0b441648b1310521ffc41384830d660a44419882d0f8a20bc11584e709be13c441d889f10862b7c41f8a45038a20e421d867d033a03440618a94833b1acc1488a27087619f4514819d0b9e1dac1e387b30f41071625486a9020204a40928a4f0581067621d89930cfa007c0ce81c495bf1cb41ad4ac788ae0c6c1a94abb89ea2bb254dc6a70d961c621e3c4df078d0bae175834a94371a2c33f85b48e771cec00149e580a207f24dacb1508ad25be2bc8908878f13c41e34217842e08f24a8c6b305fa1b5222bc45715721f6c45e895110560c5427a82d1162e2b7c404495188ae2ae43ed88bd116e0b44404827104fa022407e8b0d136625bc00a82bd01ae07c4090494b8b2206c222bc457164515c633c859e8a43041416044578a42226c22b882b09ea120a22bc52111360bf43598291117622d43ec86d70daa13c426f857101a2030c22b8a950cf915c62f0852111360bf4359829115721f6c45b8083144e06cc4a8896f129601b402c857113ca07f24a8c07101ba15c24a5c1b30bc21f6c45e89eb0d1619fc3448ac706de166c2da88c48ae3058c4a5823e8a4b139c241452195720a6c290882b062a13d40678b1715ca0b02290cab90fb622f445b80830642286c0368abb15862a6a198c43b152506b636682e682c30dbc22e408388aa1b4426b8083035a0584425884d0f96214419888230a420c544a882d1100226d42b8828504ea1494044896f01fa2c9e0298128936b020c0d6816110960cc4368835706660a6c26b8083035a0584425833112a2208c18a8525909621443e5828513d61a9c29249518662208c18a86d108aa148426b835b0e4a1496576885e87fb016438b812b07fa00a403c433192a20cc442887cb109a0a1413a85250112035c06e80fd13692c9629484968663135c1a9831d0661254616888008a4b))) (q (q (ReplayFast.packedGroup 6 0x22a24eec2cf113631644588595036606f4424827b165e1c7c39488b318c222ba065c89f115613a445384ed09ba135c62c88b1059e226c3ea889d114602ec05f80cb05562774457872918ce2ec62c38bb098cf1a842cf85a10bc20dbc37a8c658d2612024eec6a10faa22744518b4f0f3a1cf42c4859f0b4217842f9836f1092120419489dc858b0a1413a808901fa0b12631c0f9133d25de08086a9094e25da630c5850c5e16ec62fc1d718bb07fc0fe805f0b91018e164887f05a2201c03181010d5226cc160829f131a014c62e4063859e226c44f88ab059221fc1688807114a1f5c0318c5f04ce0a1c13d8275115e212404485f30ca610640de80fd1142167c02f8679024202ec1574c5f859e226c62c88b106a60d6c1948729109222bc325c1bd046b17cc516406391520b3c44d889f11560b444038c5911620a143c283530e3e1ca419488b315ea22bc42485630be606f4208859f0e2e19c40318bc50c9608d262ec101024204a405d84ab094e228453588a698b3227c45582cf11360c542778c59050e317262cc89f115613bc18a8c5918bb22bc62dc5ef0db53166167889b113e22ac27783150dae1ab42e788b295bf0b44403489f859e226c16482d110fe201c62d88b1062a317462c889f11661ab45228adf115d317625984af1142229c1ba84f50b6d316e167889b05a2201c164887f18b61cac62c835a98b70b4440384a9096612bc45488a1188e229a62cc8a50fae0a1413a808901fa31344d9812500a607c44c680b30579309e2718c2693970ca413d89ca98af135c37d4c5589ba14b42b14c538c7626fa51dc2f1062228ec42447378e6e31463c4837e989f03844c64c4d81fa04a2625c24d049216ea624c1b90e79311e0678a6c988b1a7c2d64c438626218a5f0c69f17c1310634f86f8987f0bc41ab4a3b8d4228ea61ec0190705284e3518a1298772ecc243413b8276135261cc2c910c530de164887e986b1abc2f686d4986718b45604c31909217f44564c2f8f5e14ea616c0df08f530ae346847e9853136c613c6b10dad309636b86d507d2136c3ce4c2383020432295c5310a5625f2610c53516a10cf619e897c983f0dbc2404c1d8bca1abc36a46338c6618b44be4023804600bc1014c1b804e00cc1014c198832284260bc1d70b7d305631886509827029c0794c11873e0eba607c10114ee1a6c1604c0d8ec203ca605c62f151530263178a8c980f135c36b4c058ce21b4a601c4190acd30061fa839a97ff2c6c33885b8955b1274556869b020d2fa65f485ac97f304ac057810c95130a345444b578d6a2fe22f1c5e316ad2ff6223847897f718bc58d870d0d6a2ca25fcc6b712f92fde33b85b897eb140c23e4bf38d6e1c1a5f8c38b14652b0620e8ac097df19bc332825d0c892576337866504ba25725f6c68b0d1216b45f5c5af13b22fa6019839697cf17cc3274be58d86140c37c4be38a5e158a5edc395005e16c251dcbe3147618345ed4be38dee1bec3608bdb914a140c5ed4be18c1e1bdc4dd86910b592f7e0e581d307ad2f7634d847c97b7145451849df8b86277a5ecc4b108fd2f1e17782e7063a052217bc2f7178d06a612f81a897af0a8c09e82e8835306a41114a39851228e25eac29b05812f4e0eb82be97a30e843c7879c979f11f45e6c03107312f2e220844312a5087e10f81b08edf0a7414f83668e930dfc3b7874897931a8c1c485b30d071a0c34b847e978f0c244314bc58a5e1c1a5e1c465169a0dc44be4bc18b3a19dc22e4bbf90ae0c9c41d4bbd904a0c9c422497f8ca6193c20e841712fd2eee34285ac974f241c5d34bb9887e11820b7c16f02f215925dbc6b30606258a5dac5870b392ece33b85bc97631e742c4873c975f0a0c0ce42df852e0b7a5d6c2f705fa21925d5c3410e110b7e1a082de975310f422e4ba78fda236c4be4ba589e217d43694ba3880210142b14ba186c60d7c22e4b9f8176256a5cec62b0b712e6e2c885b4973319cc35d86bd0f5a1e8a5cbc9130026002400887e2972b14a43854b93882215e23fec9010ff928fe36186c11026002451f4b918d3e183c37a4b8f8d821b0c54a4b1397122c4a5c6ca950c2a231a5c5c6170c422e1a5c4c60f0c362e1e48780130012004400a4b13926e243430a801300122c4a5c2c8790c1e21da5c1c1d70b752e0636086c3158d1fae3f5884a96ff2114310860d158d2df61a483470ea128fe40986c10d8628fa5bdc18f0ad12cce3298b33083a1d4227ccb6108be1eb427c4b798e3e1cac49a498b9316232a5bbc401080e19425bac3e107be11921c0c78d07012dce1b5836d0d392dc620b84e50ac51eb622f83e508c113e63a087ad09f12dbe39587291261131621e813309c22d842624b6d96c214e25b5c36306be11825b4cb6711961c6c4634b678e3e1ca449f4b6590fa1c7c4324b638c3a1a7c37e4b61887a12fc22f417382e205cc3854b5f880e10143834b5d86c60d9433e4b4b8d7214cc5a54b338ca6193c20b8b3296b71ae41a186330e11283e50785b496b3178437a4b578be21e725aac3370e152d4e194835696a318bc3834b4f8bc6161c2cf4b4d887a136422f4b4b868a1c2a5a4c6c10c121bf23fec0090ff92a5645e8a9493ef00244fb4b478c3618245634b458d720cdc4ff4ac790de2b1a5a1c5d50c852d064458013001200443f04b3f818e) (ReplayFast.packedGroup 6 0x14bc2968bd08abf178439f88710c5e157438085c50eb2075c0f185bb0b7e160c3388677073a2f143838b3f10e614a441286a919422aa456287ca8ab321ac31787cd10ce21b42af88770ab221c43ac864d0c9e075c20b841d0b7619c42c587070e12092c59447598eb21aa4439852f14461e4e07489b68ab3043c2ac873e8eb31e4c43787cf0f3e1d643e5828504ea319a3c9c5c515991d662e28c7d0f260afa2afc62f0f9a21b42af875910e11e4e14f87ca8eb3193420e864f0562161451085b9145a312c0eb819b03be1dd44db879300f603a41d085331445157e22a886b10ce21b432684170abe1c1c33886b50d6e167c2ce8739003e31422afc5610abe32b22acc5e10d4617141c4855910f61ab43ac89c5147a07243e5844b194e1b4a3acc6ad0d2e28242528759052915662ae8701168e140c3618449052a129452b85590d16282465886b910c515662248295094a171435189c5147a07243e58559136e07ac1a94a57968e11242818295094a0c7c509c8630d722826439862f17891cfe3e7855d0e7e20940c68a650d42282418f832910c6211452b88770b8a0e2451a8a130d162ef42818515158d2ef63508c7e94af1ae43e6886710da061c65684dd09da2d2c5ad8b3304da18cc4be8587191d2826350886f0f9e295c43b8cad09ae282435586fc94af1a842e28389146a284c2d886910b22074437e836d0a0614540084a09977a1a843e6886710da157432384d709ba1bf45048b8110c6295c439852f178a2d2c5ad8c330acd32f62e285ac995b1594294852f10e61aa42528969073a302a51ac3890b8a28d25dec6a10df61bdc28a8b8094cb1574323870110f61cbc35684ef0dae0bc418b8a6510891cfe32387010e7e21ec3978aa918d20d5a554c14d17791cfe350832b0a321bf4349868917020e143cf84810227038c06d87ca82230b4c432886f0f9e32a42ae86470e02043c1d3811110e2044c0c68825194a21cc354882f183217845de86a10656146455486fd10ee17243608b810be632dc422827b00e61cfa5dec64710f61cbc2fb8845177a2992554c6a30656146437e8b81071e2aa450780e301b607243e541878bde17cc656887a822710640894115872a16d4507858f0a06145400441138c5e15a42b38a110ca20fa4296853304ce0d4c089887b0bee13bc5de41138f9a219c436831f0652218c4228b5b04da179c4be411188320e9c16988650f9e32a42ae810f08aa12ec08888730d5228441d185e1022627bc2b4856710f6135c2748529104a125c19586930d0a1bf2089c41919520b4c432811110e618bc328826714221aa443787cf0f9a219c4368187031a04540898193104a0ec45a6882f06e2218c5ad897d0bce2ef41a941118a5e288c0888c029977182437b495b8b0619dc4ad85b299731a6c15c84a0996f26c40f28275196e00940ff4cb18d8a32c265bc07f00c226c265ac107011132ce14d8af699630c7c14d87b702160b025c1cb83057d32be195851b0df532b6194884499570afc34d849680a30a14028820699530b441668860994f135c277848101b62092652c62f12f1328e0638a708ab3042c081855909a9328622781050941065620d81950ad1327e20d8566993b16144fc4c9b82a2309264cc37306f2254a64bc52f13fe19cc2434c9580620e5a635c66f18d619b2649c6cb0e2132463158c8f841a174a63bc3cf18ed32364138327108d322e41c832710a9322623f847d07ea0e62643c043008a0b0a642c6710b79320e13e805116051e7e14e879e99031a5c2404c7f8b5a16c434886970d32069c0e88b73090202bc1604bb39766122a54ec057071a0efa085c0b5021520be14d831d05820afc0f281e318ea09ec1428089105e05f454e822286770cec31b870898fb015c63dc1d1040d31e6273852f0d5a1b4c2b1864917892cf61a08b3c98ef0f6428f4c75863a0d4a639c29d053e1f72638c341167531be31e8710856714bc51182b313fd319e14f8c67011131b6207840d0e1d31ae2ea864498d30bc45144c6782060b02630c05f040d118e1b1835f08c5316602e820693771a7c30789bb0dee1a442da410b82fa042a61bc0df096211ea2b8c571055d2cbe27a8ab695ff0a741b44af583fe02741014a7f819e031440a4a7d862a0c1c4644a3b8d5a2a924fbc29f14f9277641a89f692f30e7c29785b90ce21c1a44fc61d12f122761ff8a7e85ff0bfc16d445188a202c426a47d795ba21ba3eaca910da5054635785e90da9032e23086770b39018e56f82cf1136018c188884905e231644588c370196017c0a887d7115e16143ea47d784f61ca41aa47d584f618bc2dd81d703fa28140e6898d057b0a7c07c82bc82a322c4459871f187d032e167889b113e22ac61b806318b222c445080cb14e6229a065c8a111561f5c51d871f0e5222bc20c87d502a2032c601852915ea040446a47d591561f542b1852915ea1aa42238afe8fab22ac25384b115ea228433ac4190ac5032e45584a709622bd460188a080c70b3c44d82d1100e3164458889f1156018c27488a70d4213b426e84d70196277415786750cf2167c2d085e106de1f5459788488fab0dbc2f08c5911621a84167889b0faa227445185f30bd622bc3ce872905261bd41bc8693114212c423c4b2f8d420ca459789790dfa1ca44598693115e18bc23c8bc5094e)) (q (ReplayFast.packedGroup 6 0x1e6e1928cd68ecf11e4018847c8dff11e423e89d9179918b604f80a10409174e25282948aef00c41de449f871211ea1f0c56507c2159a207c5190a0614544ee440d85360b0a205c3230df90086437802119cd0f4e1cf8c3287a31aa414d86fe879318b42e94087883a2dea010cac3010e245c01083d112260f2443787d70d52241420589cb0e560f4c428864b1219102e1e4862f121214bc5e286710ce616ec244840983ae1e4a1e9c67f0d160f44489849f0aee12cc257835706b6135c3798bed120207e42da824388760582043c3d112261034207824280431f5c1e483d1122633b448b862f0042075c2dd85bf0ce22d4456183d1122633b448b8087120a14bc1cf890911de1cac259849e810f102c206810118fa0b02010c3c907a2244c67689170c5e1e7c205808707a610242ac89b7057e08a4074869b053e1e6c4378021121a2a7447782d11026331c52b890480430f4448983c90b0a192c428827b039a0ca466c802103f90f463d083c9105a22f41e886b313fa1b542fb876710a10f461e88917081e10343f247a18f4224241e88917081a103c41a8aa70fcb229454d87d68f430f4448b882d117a1c941e88add122d0f461e887e512010f4643783c90c8e1c0436883d10e5e2b0c2ae8409081a12bc66a87a1106a135c3aa47e58d5a0f2441688bd0fca2b2c67d86d4959720b445e87e5159621ba67dc5f710a209ec0ce886e95970c4c428888b84f606723b5c31514890f461e8886e8a4b17bc66843d187a21494482882d01060f242bb8c79121115de204840d0af914961e882c905a2222c40986a9159604042548bd51212149445243d1920221bc1e48577120a111c164888b0d52331c1e88813022224222bbc76b11de0f2431786ad081210345e28909095a15dc26b850d15da20d418a886e8ed70f2431786ad073e295c2df8b1b01d2075c15a89b71115000e001876b038533e61cf848699ef17d436d4cf586de168a679c5f509ee1b6a678c5f70da9331e205840d198d33be0c7856682170afc08589b69597102c2068aca99db103420786bf0d4e1c62674c67316a1243e29789708c3303a424643c9921e0f2430c8409081e33a43344ceb81f20b0a674c86f050e339a58ac6a90dfd0f2641683c887a3102c20684a319c90f2630c890f0812103c45e85c3050e243433587230e5a1ca448b890912260f441e983c919d2274c576885109de2c544ee4ce985e20d4a663c101094131b60e68cc695cf19fc37b4add881a103c38a49fd85fa21ba30cc90f13fa0f44596861904fe1784573886f15ba31b416788bd0daa0bc41ae4c6d8d561ab4636891699cb1aa44b44ae790de243c4fe83d1165a186413f85e115ce245c51482f106120d4c45e4ae78e46339a4fec90f15ce27f4428886f0e46245c39489130bc20c4c5144ae790a2243c41688bd15ce33944864ac3958621ba636c6a718d9339e16788bc99cb17844378cdd837a28b2573c5c3050e2b9a561c2d1102527f645e882d859e21ba121c71f0e2904fe0e481c70c4901ce09f8321042a01cc0e389fd048604e466e413f864201cc10a800d000e04fc0098ac31059338e04188be99c321e466fc2c9112933761fd8166964b302c5a8839d1649336e43d88dd8592225a039c00d000e04fc190807311b92b0e09c89fd801a2b0c13e89fc99b3090411d85e10366167a66bc6c512f71a844bd4cd58a1a15e2669cb1b10f1280e1c2851708f1233e37b83fb0df104fe190813f0d9e233c5014cd189ce1b4a54cca99055d333e1ba80ca999b139c36b4ccb850e0d4a105c20b0e7933263918356998f01c41224cc58e16095438347b980f61ee2661c72919830a1c1ae482d8d9a20b2301c6030b5d32fe5828860835b17640d64cb98bf632c627586da994318443018b968c3318643038b9699331b342ec82ee97771a5c5dd4c678d42140c37a4bc380b20482222cb5d088913e65b584f88e7f0d8439f421f8b26087a5bbc4e715d91116202844488c7118c5e1497f96ee25fa27cc40509f1076e1af81da966b0d7c64c4ac1880a2cd2319c4070c6510062008ac08a5710142954b0f880a2c3a262c6bd09892ca62028b288e7f101439f41158d3e0452005c00b18cd1cde1af873698431adc6104bed8cfe2fb25e5c3631795237615088dc954f0c0c5534c438602310a507c69f141d1fe615187f88397182c0e543b384fa0eca51ac6a3146931f63478cb8953b171454e4c6f8b8a31f25c5c72318dd2e263538af694ef1aa453b49df8d3e277a10fc2a1043d2c5e5968b1693ef1aa44fb4b798d5232825a4c69f16912cb63068b8a949f18245c4498b96f2262a518c72916591fce4288a4e874b229451840f781b203da1d1c3f90fe5011e02383a4842f011c1d141cb8396085a5cec43d087e1d143cb87a307422e72656c4c70ab5329e2c283750b41323e33f868b128d0bb635e867c8433086417641578d121a3c0ab4c7f871211fa628c60d0ded30ce20c83aa97a30e7c47e4bc780fa01640868128977b0de40e085a0959b21ac652887295530fb421a4a6585de05f45e34a57873e28265fb848a93cb1a2c33f85ae82230b4408849c586a60d6c18f872e8eb30a1462c455f8c3a09122acc29b057d0ece0e689e482171aa4085418789420ecc24d411199520b4c432811110d615642af8877030e17cc3a788448e7f) (ReplayFast.packedGroup 6 0xb3c5664c878b860a6c65986c5190e2864044885100b227c4103812903a203e45b94c3b8b1e177a30cc61918753526274856297a718bc5e98a209a8f20fc65288309a8b10b41e14901994a2462452c1011149134e281890088a7134c2294d43871217041dd4d418202049269dc0950acd31fe3518c7e96ab1aa434d829b0936218c2948b5495871a6c5618a769a731a7c2d94037806e21f401b8a5a9a63071c0fe827104fa0222694c93f0c96217a566cacd10f10bd617a82f31049243e487891c992f329400a4af383ca07f201bc037132334a446147c581ba1f1239dc73b0ee2077a3e2c0d70fcd118e3568d30806f00dc23185290a5e230435481010956085c3e24463806e118c074810111822bcc45f84b1132222e2579ca231181118e01b886515e620ac23188c11a7222fc2588c969a7334b44604463894e118c45f4af3806e2bcc45f84a70962230464bc8b9073e30ee4db81d718752bce01b886508aa118c25a805f13662c3457987dc88c71f6445d86a90956270c45c8c9707a20b0444d829f0d722d2c1a187dd0e0e18d4586882b09d2033c64f8462992f1c2c35c830987a2226a01bc037192e0c24074810117af0564167886b10e626461cf848c861300dc18484b517ae0f8669083e101be264414d8bc3136624244db8add058204e44e6868902420bbc190805307ae06a267dc15907c1325e258804497af14bc1848d3287c30b3c19ec7cd10ce21b4435882510e60e7c0c889790c6a18dc64b8abf193e0f8419e4a25873e0eb23fac36b0fe90c262538045859e21c201bc037008a12ac1848d330a5e28945cac0e91445289602f8af314492af64d98b94944b017c4d98d42808b115410b84b50d52040402285290f8b128434d8b1486130b3c412887b061e13a4576404588aa12d43548101138600dc10b83d1008a33ec14f87c4808b040469d8045066e22c4414830910c5011655e8971108100de02280e9006e12ac6978d32808b00dc2558d411a7200dc02f8a25066e06244db8689064a2f5c09080dd0089289601b84ab144a34861678acb90c62d144394a25806e017c09080dd01ae34e425589b5064a27340228a2482b314bc6994045864a1a24347804503c60f5c1738acb035205646904a25859e21cc3e5800d0112289451788789a7300dc2558d391a820a7414f805f1a872e540904add92122b744db4d398956017c16181e31a723506699852f1a7f25c469e4d398242035c5cac0dd13d100de22a84b502021aa469c8037017634fc14d8b95066e062269fc455162a12d25cac217172a34fc22f4b95887219cc5ca84a0806f34e422a84b502021aa410b8d410d360a7c14e829b094214a469f80369a83115425a81010d520b0c0f182170f8a2c1c4f44d3f89d234f616788249a73115425a81011a7234ee06b80dd1a760a744f44d3b8d520b0c0f189e89a73115425a81010d52085c58a869b053e0a7414d84a10a5233ee583898d16ab1ae45aa4189859e218a01bc037160e1e5201bcba1174604840298037131a0cdc0c44309861228ea5abc6c519f506561b0836311ae14bc2434189832a15942b1870b0e1a0624209863716ad34de1cf88309a6b00ec01f848c9a670b3c4394d218cfe1a24690425f936e097c1734cd78082335a411c615158d0c1e18388229a630c3c5524d2f8a5e288a696c4e9019e2ada695cb0d0fb934a616788749a4f03743e54d258a5e288c5a280e9081a218a691cb0d0f95327e0c78c9e9a431be437e86170e65346606f8d1893d30b3c3e5430d93d221ec186884488b30dd422c8a6a85ef0bdc5d6887a9a3f1b1437b490f924e243c41e4d1d81ae03743f14d1b81ae03743df4d1981ae03743e34991853603e44c847c5889e041405c87c516f1345e0128033077d345602481209a270b3c4404d1185a20b3c404404b875a023c0254d058f0a34143894d0f80a607f2686c2cf1181342e28a8d009a1300c42d94d018012004c6804d07813e19a2519c6a3072a28ca682c5510111074e1ca81d31099340e05d812093c31a7c0e789e09403129c5004d0180221f0a67fc125025603fc02c808899fb002400880130f7533ee19186f6985b14646164ced8142199a673c61d0b69204e643881293c7078c4f14cd991a627f2027c04f0255335e02d808899ab035c3ee4bed817611ea5d6cbed175a0c2444d4bed97da23225f0cbe1198f0c1c1798828996b1c7c1ab4bed85e622c25f0c89b05f620aa5e6c32b06ad20be41780450ab12e3630485b496f71b1c4694aff8a2a28e256ec1e501112b2e19282e89407111c2528a0295870a7c57f4aad8012004400987be9473004400480130fcd1086210856293fb0e541c789f387b627b6008801306cd27ae38f89f29397164434e49bb871e187c2d849af871611ea4aac0130f29245e1968b629227231c3028b8c921b1c6c5c84909808601144db49059236144c41b49018a2a2a522e9c69708da16d2039c4470ba50086010807291df00844d7411580420452162c0210589238e01089ba905f0084417400b8042002a45ec021196922960108aac90df00845f04851804228e2004c021001100460108010906b00844f6482d8042238a139c02104e5004e0108012902700844f5428b80420a2a3f2c02112a9022601080888faf27a4464831310950e461c8847a8f4329f442083091055)))) (q (q (q (ReplayFast.packedGroup 6 0x1f9443584b300be2b3c02f87a709660b3c3e7855d08aa011c4cd88790c5e2c6c58f86b903121c346598577163a003c00380bb01ce05345eb47e5859e1f3c6a78157074e085c56287e51a66040453b8a7916aa270c342844f164e2dca3f2c3a70f4e115421d839f179e186456b88790e1203a431489c3151221dc2e18beb104a0c3c3f24beb97260492562c3a7059e353c0ab87a708aa12a4699843b073e2f3c30c8ad710f21c240748629151221dc2e18beb0fcb21ec3938b851aae1f945628d0f0cc92fae3d38d4f095234cc4cb8535073e1864167886d10ce0ac41878825014e349c2788d548e071a2433f868b0e4e170c3078beb1aad186633887030c31355e34f87270b86183c3f285ac9a1f109c1cb4a898b0a2cc4544867c8ebf023c587437186de0dc42d9878b1a1e07243af4d559a9e0ac40ab861915ae1c2429b80e90c6a270c090878b00a61d7e3af89e9014a03ca693c11b01ba035c4e189e89727035c6934b1d8966049409580fd19ad1c0e38185b89337171c4cd430f861e258a4a1c36106ca16e2416c43b19f10d3e26f86d682af0ce44a18d4f059e055a19bc9b701f20624470882d039a27a20abc33703120a6c1e88d55057e26dc07e80f901d234cc484834f0f4e055c5c98b1d10d52e4e4cb839f0e0a28220abc0e908aa1e9c05d811b0232055c0fe885110f218bc5118ab70ca214a426b8b929aab0cdc0c483d11a6624243d381d703c607940238577059e354443545778966017c626812b02520224057842b0aee27a26a8c997073e1c142df4d0f839a0744167884513a621da0abc02f01ce27a40d18156905b26dc07e80f9031223844168d0f13d1353e16788029a9b17dc5144d478d3e21da6a0c02d072d1e9e380834d0f4d34ee309866e99f7146c67d47a785a633a401b880288431d1c59487a70841349612885ba9a43188454a4cfb8c361bf2674c2cf006e2c8a66ac43f0cf91d6e36283250eb52ffe1bd846497eb188437e4bd78ce61ad427c499581c226525e7c62f17fd2e362c78b8c97731a842248bf4972b351c41c4b5d912a223c652888696b32f3c5fe4aff9656220255ecabd15fe2cae164886495ff0b2c55ec943110125ae2f9841912d500de55e8865059600da572c0c317712af616480369543074455047e1839a071c3f04037806e218401b8d12954307243f04a8781b22a8252fc52f0ce9239647286ad16b927461c685b0808718bc02140f5887610fc07a49a581862b924a6c32d16551f6e07f84988eb71be446786f70a0e118e30287fc87c3269401983c0867b140c57f421f805a0e620c8c0dd19a905660488d3a81a73224019847e806f00dc54340a788760e7c245848708be11740bc80a7003a304c069875b0ebd010e2dd867116a100de01b8990808333a42444037808601044648865006e20ac3d08a3a806f1ab43ed803702b2011c460852f16b2265c07480f901fa22e469788bf03222e520acc6a90679010602184630086253401b8d250cfe1a344e880df08fa11fc2828d590082014c02f8c8913fa056407c82bb1a420d9c0e4821e82b305641f049d18086253401b8a5f0082016402f8d2117ae03a44da808913a22af40924a5f80862534699852f1aae03a41678a2310e1253601b86a9067a118a452c99f01c20da2231c2cf104a118c43d4043808621943ed8037114a011c460852f132e22e44a6882b1a5a22fc52f80e901f203f424481910ce62e565a888c6954303843ee494d8a5e265c45c894d0cfe1a3455088bf172a2d66297899714be22e24a6c05f129a03a45118489117e10e4568c6a11541265e1cf8618929b35344e1812701ba1f72452c0370d5204044528a5f042d243e02c812a8087010c34f86a10cfe1a1c01b890f1a96356c2c28101114a0b0c1ce8a58921f010c33f8037067a34cc29780470d4219fc5a2890f00be04a407480fd1446122445386731966265c5a88d5f123d243e297867f0d0e1a8456880e90581159e02c8128867b350406b8d4e8323017c6a84043921e010c4a686a9008e1a2401b8cfb0a5e0b3c412833d0b0a064402f85670aca104426b83c3077a171c1b7873316b216726a8c5c710a227ec6ae4cfb929a1aa46994a1980be2b2a487c043129a1aa40238037121e286402f8d4b15970e242e283c094331aa467d490f808625343548047006e243c67d805f0b8a0f044f1838d1aa227a2021c94d0d1a00dc5508d550d520b3c4398acb0a5e017c344868f064a355c50c80e900860aec51184890ce62d4448f85c710a208126aac6a91aa92a8606f8aa09aaf00dc0944ad1944612341cf88f0929b00dc4a68d5700be34945688047059e21cc412852f03222b2c2b3829b08222f4c1e18d618b8e21e26afc5c71a8935764f889bc9ab734cc29782cf10e225c44124ad195a2355a692cd5700be00dc6a68d4f1a4a356606f812a9a4b017c6a682cf10e621c42978d251446078c0748d229aaf00dc10b88a51aab0b3c4358873190f0e7c2978618929b242401b894d190e2b440238d4b1aa7017c2e289e307820e344de8d5181f204a2568c03715a1321e01b8217114a33ea19ec52f067925364848037190e25346a54d4f8202350445289c301ba0da24a6c05f1a9a17144f1894d1379353607c80d7024d321e6438d4b859e21da643c037042e22946a58217114a34841928c869a97) (ReplayFast.packedGroup 6 0x367627489589b37178467a412f868a04ba6ccc0f9053e2f0c5aa403f80e200fa6cbc1e3021536561908166986f0e2428c8c369b272d241ca88330011364606f8b389b131a8c23c8b9b149a11246c44d8f8c260cca6c6c7290ded357628b8385186d06465d687d7004206441908d5c980b30142cf4d5d804205ac0b28071027a1f72452c05f094e1aa40808977138622940934a81986a35741a7879c93a317144e843c98d7208341e4439b89a22a02016c02d07f20e6a68fc2910d7219f2028c1d100a12f5e22780fb09392cd62778d1e954719f45de844308822f2c59a8bd693db19fc551438b87160e144f64d8b932a171450c8a3d03920da26c4c61b07b5361e6548d85960a200a437c86f109535f66bd82d31a9d0f6e1ed8013001200441b3836b08f1356644d83251055348634d843915660b0a5d5c6b9175531b630f860b152931ae2f08c6c90df183469046cf8b8221ba04ec09d00fe10b463546cd8d9a1b3a68fc5f71a170c5c36d4c818d5e17a436947a58f1a1e9250bc6a7057d0b6e3408687142d05d61a282db02ea1c2a591cbf10901291e22b83be91c70c7c68f423184621942315c5031a15103639488e2866b18ac6ac42d9990221320d3cd7d034a069c0d181c70342003c59182d9066a157443282d10592202444080df006e0cbc365840d0d4e291a19acd7d0392071c59182d90366230c43288c5109635ec06f8335065e142c3628d810dea1c9c6c1c64b118d36062f08a2c9afb21940178d84964721940178d850d420b6443281c71b020cd216ccb230d42232435188c510ca00bc05d81b305a20b24404888101b2037c3ee81c70346212c6be82d9119535f64428a2711352c8e6be88cb10ca00bc05d81b31646036406f87dd10560b240e381a31102212c442831111360a441574d7d9b0e23146c18865005e1c0459180d901be00dc3ee81c7109635f416cc8c90f42274a127c34305b2093c3844d8790ca00bc6c34d8390ca00bc6c181c71b09360e432802f1b06361e0e48d858fba03645914d83909606cc11a88c49b03037c5914d7f8d8a1be26bec8c70e4e142c37d86f90d86244a6bdc8091af30b444324cab878e302c5a881d7073a14a4655400d83c6003269dc5c31a7535de2fe8a4898631b5c36d86b318610206040810306cd35164cc88ac8f7317046a243e587ca167231cc4070f7218e21b0c36106c6122a308c6110cdd35d611188d09ab71a5438c4521853e14826a0c5c7039e0e2457d4cdd93fa356a619c1c903fd23361b0835f18662332612c79d0d623092486c6bf121931262fe8cdc86170704624413b8a9e04ea183c30b060e2112185c30b060a2092596c4e509b2116c6a04b17965a2c5c302885a9ae7256c2de4d479a8e21ea6b8c0c7165d35be02383bc94c710b453141878942061c10b4bff89ca2ffa6b6c28f052221fa6b5ca390c0a24c2527ca4f1626181449b4d6980ba0efa29dc1790a75177630a851b13ad09862ee82610c852e8e1ed8ba29acf10f422f4ba380222e8a6b2c8d102fe13442aa498389a2260a6aec4f11ab9358e353879e9abf17740d44d5d8c021b6a67bc4f119ed0d3e358834e9a830d942d04be983c206c210cc6cd04312ea61fc8d40943f2fa42d740a7814e01124f9c4df17510bfe3b38479070a27ca097c6b9025e14cc50f82fe99431a4c36086c3194117b630085ed0f45356e30885ac8d9f1b3c4fe4d598b1616e26abc1d7078d35566aa847c807f038c0b54039807e00e41d74d5588f21d9c06d83668e0b1c142dd4d3183ae3272301c58f0c05349e10f839907ee08fa4cac3890b8a271c4ca8bc888171b1420549af81c226ba687c39501c211ea682c62f0b7133ee0198366994327f423c4c91853a1f2a62cc21f02c5303e0708014809f03840274bf181b6038c3e14beb80be014c6444be7807e00f42de4bd78bf616725d8c92b0202207a229c0b708a52e8e004801316e51f962f087e4973b066c0014b8d88762e72544c5e715112d56353881293d71afc4f5489f8d3e227a58ec3ef07e21bea210cba308412b3e3528d04958b0a7415f46ff8d421bfa1b2c36517612a2635d8c908f371aa4607475b8f361d6a006c00d1a61097e14d825e82070a7c0814a7989622fc2342c05d1abd11a635184688ba71a142e949eb8d4227aa44fc329113d0cf6285833c949b1a7c5c6440d8d4e10324eec6a717a9266e3078ca0843f0fe410f49558d3e33ea4a2c69f168e1bf23f2c6fd0be6351a0a9c4f300ce054a3d3c0e915ad0bde1a682f68ebf13c42fd86d28e1b1aa452647038c2e2d5a336c5ef145118663b981de8aef0044004895487d31b0436189dc86e30d7c1b2859c86771ed429c43378cee16ea187c5f7109d09ae16980a6831319b433786050c89040e08181370171055e2e3885118b20222053c945059e353c0ab87a703121aa402380a710d612cc02f899b10f218bc58d86710d7216ec0eb8337108a09ac186865110ee10442e283c2861b09ac5f340a783121aa4699843b059e219c3e681570f4e11541d3839f132e2f3c30c887906761c2431a80a710f61c0c43b837514c211741f4875e814f0b3c0ab81890d5234cc1cf86190e1218d419d8bcf10f22b5c4cb85370a6a19fc345886d10ce1f3415886d1061e029c278875f06de0dd443b85c30b5a0dc4309830c83130b3c6a781570f4e)) (q (ReplayFast.packedGroup 6 0x28640e481d1008e26f422380d908fd0e465c5808884e71a8c1c48bc908d2120211bc273106a08dc09c8d94867b21d449984f90d420b3c4618dcd10ae0cf4361850308920b24168889110320e4449781bd08ce17cc67a8dce88cf215c0de85030d861a845b78d810de90e46461839112622dbc5c8439198ee011c50c86a10c8e373c1ca876f1ad624d44c589bf17122d0c37a433d8722326217fc6a1067a0bfa1c8cdcd059e24cc27c88570722119c4fe892f037a2a3a238ccfb15c5119e1c888570a4e0dbc46186a118ee119c239847113162dbc6b58a35147135ae4928bd511e911c636086a1147211b42388c77008e24942c78a19146623d43b7869d0d4e24d44b08bd5126128e6236847108ee2fac6da44738dd61bcc1ab446798ee1b041e788c30d4235ac23385e10c1229ec4974467924a1b0435086f513162f5447a864b08e50e46461839108ce149a239ca35125d11be3048a3488cf119c239846b11de03f46de812088cf119c350847f01b203843f389b301fa23bc235c3530dde0d6a233c69b0d1a119c237812b00b2204a1c8c8c310ae28e435083911ad60b244488dcf0d2e112c23584b11b163742235c6a11b9e112c346846b08f603846e9446b888e23d4225868d08d6374c49280531ba9374e3cf87e69b9f11e424080d901c2046c4d987e69ad72dbc6b586f48723230c42b8a390d422abc6e7844b088e374c1e5839101c2014c25888f50a4e24c44928dd5824203f42aa8db717aa24d26e9c93117363746325892e9b9f1a8423c84810236036407083cb059226cc4484b9b8c3607245cd4aaf8e522aba51cc6a10d261a24360833d147211e4240811b01b203841e589c30a4d373616789331186372e194874e98ef229410b897689f313e44e2c2cf118513e616889c5123624cc40c896112620d6c4778275059222445e680fd136e31dc27c893498ef1afc4df89db0c862d0c3438c7713ad32ee34f8cba938b271464cc2d11031271629382cf118624cc4c58b6f12362714492843b17aa23d402f84f913c208142e2892f0b0a192c68f885717d32c4445549e191de256e07e89b689f327144928bd511ea017c21d862f1266075c1e385bb008624bc2c1858b0d3e17144f0885712b613e4188867892b702ec0678121107603f419580b48cf319e415781b312b52f56317839f182e1e4a4e2c3d115b2040445582170d722d442948b1518fa26da4b9c35305d204e4477488581160222311c0fd01110bee17d82ae86cb2b9406883648c430c5451d417d8542086c5f44147850a1c5a05bc21505cd02d64778352816322bc46380b502fa188436286a1110a157443c82c9112a1edc0588147002902c605b80b0828f0b241688895138a2072058c00f016221e43db8cde816300540a380b1193118862ec862282fb1884311817c910b1a844988b6f0a1635fa311c5d71b9505f631088c71b9a0b943118029005e05f41e68145110a189a0bec6211b9a0b9443c862301c600140a4817d19be36cc3448bd48c470b9431189730d0e1a6c40688b7099a2e1a4b9c2e70d021a4c4b94dcd8d8a372e6d98ce0910b20d411d4621918e17644428dc710f218846e58d93162218926e5c0e11b9118862ec80070c42088c12c83529b8f14542818b86910b33842ec893d0536221443c8dc7062a0c4c41f803f10b5188e1ca83f70c45371e49e85e1145224fa5d7c2d110f11f3e3e78bae9b5b1f3c6d649c58f9e27121c5c7cf071533ee3e78cfa9b171f3c6c5488b8f9e222a6aac7cf1aa926563e7899482af1f3c0ab4d538f9e354a3fac7cf0fe933fe3e78cfe959f1f3c56748ef8f9e23ba162c7cf058922f63e788bc8edf1f3c3b74bdf8f9e2f7a428c7cf10a12dce3e78b72828f1f3c0a348358f9e20d23fcc7cf0ff10d9e3e7836686db1f3c1b643d58f9e0f524dec7cf13790f5e3e783d686d71f3c1b542738f9e09ca1e5c7cf079523563e788d4833b1f3c0ce428b8f9e0a2a044c7cf01112c266e4887892e722dc5c38623161225ca64cc8b7170d22161fd8b09170d0b861648878816b22bc43c8cdf118e0a6c44282e107b202d464c42e1863e0c6c3538627079a02d46e388d0816b0a6c36582e1016a29944ee40b5816a2772442c885118d3726168881c9b8f06a42ac48858536285c0d68885162206a26e2c881199622526e1c53302e61592484c7cf1b821f0c1a683cb07aa0f5c380803712121a842ae84af067a0f6a6e0c2d10f9535a62e3842d1ad11e4e317879314ad2a6627a80cf062a2a6236cca910db136fe14385c30cdd359e26f8d6687e70fcc21a4193832615a23e9caa70f791f3e3e982c90f9d26a6344867f0e5226a2484c26b0f8d1f4e48487d29b7b07c44db4dbb863e0d5a1c8c0e1072133c63598cf09b730c4c6a64db78d4e1afc38f87129b6b11c423b812a9b670a6c1734c5186523142602c4e7139d0ab627385ef1b62301415686da9b63139c2f787d486171d0c185897c803f0e0c00e801f055d339e0e78ce6938307244e04a19896228626d7c32916c50236046877886170c2c5a74dad896226526d5c71f137d271615081e3142e00dc4d980fd11de2712205c6a1081536a6195835c9b4f03640924c7b80a631ea619c1e31865369622384a708f9368e14882dc9b431c8c141832706b125b6350896c9b3f1c6c4eb49818d722602678c30119e1) (ReplayFast.packedGroup 6 0x103c24080df0d221fb42da861b0a791fb606d80e301be072416887c28cb31b0436189fd0d261a7c32c84810a2a004400980090fd9196634886c10d8627f432c814d0f6a213443681c910ad21b606c85c50ac1215e34886c10d8627f432c814d0f6a213401787ed8b8a1e523dac6c10d8627f4349869f0c361b8c00880130012328424087950962039232cc69f0d821b0c4fe8693081e12042e2883101be1586168880e8a7b0b4451f44c388560ef2105c6590fd9063e19e818f030a158441d87470e861ed429e84c1169a130c16e80cd0182082a41dc63104d2194240cc4e7038920462738c308fdb152438a47e7888e2d623e7c50f0df51f16214866e867b0cf4436478788061dfe28586f88ebf12cc2c0424f8d72093a0bac6b902e91cee1a6888a807b00f439d4735879a3372233c4b108cd0bfe24382fe8747171c1d145dd8e361772201c48708051cce2e18b0a8e6312c44d7472f8a162412203c729080d15762ae872e8e5b157439844b58aba12d225dc55d0975148e2ae85228a3f157428f451d8aba147225cc55d09711cae2ae87328aff157439a44338aba10ca21bc55d086d10c62ae84308aaf15742ab45558aba15522a9c55d0aa500de2bf80368af315e401b457d8afa00da2bdc57b006d16062c080368a7f14fc01b45018a0200da27fc4ff006d13f627e80368947128c01b44a9895200da259c4b3006d15ce2b980368adf15bc01b442f885e00da2bac575006d10ae2158036885310a401b456d8ada00da2a3c547006d15262a480368a87150c01b45418a8200da2a2c545006d109e21380368a13142401b450f8a1e00da211c423006d1c8639080368a1b143401b45138a2600da2b5c56b006d1c9e3968036895f12bc01b450b8a1600da392c727006d1c7638e80368db31c9401b44ad8e5600da243c4ad006d101e38d872719d1101618f8cc288071a4c36086c305fd0cf636c8915067a161448586770b060b4416482cf1022222445d86a70f3e121c3c28b550d0e0a7c3c381d1015623b42028407080633e42df890303ae1d3608089b6890f0b3c45d82d110221b6448a82c911120cf433b86710e4a1c7c01b8911090e240c1e88c77114623fc17e8ccc890f101420184868db30cf43388b5e87470a1c55a433d8806101c2dc42a585421f72149c31b06ad053e33f8c2a806f21d44e2814f006e0a4c1158bbf06a50a4e01b887504f627120cfc27d04e202220a7c33d033e24d440c87c5006e26440a7892f039e2c441a6814d10ea222c48d8dad18ee35ac49886130745067e3e28819132200dc13d814f125e073c1a6833d120e236c570819f126221d458888ab0d660a44445891b1b5a23d436b84f709c61b5460e879d0f1a31dc00f89250db20e7c02483ab03fa192460b414f867a00dc0a78931033e29143598be8833f1d3419e414f8f9e23d440c87c5006e0d3419e82b1021e241c46d87ed15c224d435682d5123621d418a86d71452309c0a884f70f3a161463b82a5177a24942cd829313f20abc551814f033e368c5f442a58f8a206419e88db120e043c158834d0f9e23d416a891b10ea0c540a886ad0fda16144cc8c77054a06e4551892485ab1ab427a83750ebe320436b89f30f3a0c543bf82d48f9f00dc13d834d10321f1419e805f107624c42e384f913e221d40e687e70f9e318c48d483b806e0cf42f7887512a22fa240cc891059221d23e2c81905a221d230cc585066a2cc42dc879d04a618623d2c09b013e08fc52a82008e9b0c5443a46d991ea2894492460184c607a227cc5c718c10e8e13f86a312de170c301805915f607fc1d1841f94aa08fa1efc29f19d500de01b8874826f17f418b84f50db1041e1ef837f0f4a107a056c6710b3d02ae2e28a50806f215c19e84f9126a00dc41a892e806f215c1648891193213e449a803711860cf43568313015626cc02f8ad9008e02b450c883b12c6246a056c7c5024102ae2ca8935006e02b40558891053e23d4461833d0d5a043c189890711b61fb40838925132e1b5c2948601030613d409b883a815b224449a803711860cf41898a290bee24c44d985c3050e31ec3f340ab912224d401b88c3067a1ab4189821701560f444bb88ab12361b5c14884f109be05d41278c35174e26e444240ab91ea224419e86ad021e0c4c48388db0fda24946b5839f0dae265c49885350a6e0a2c51485ed0ec6180456b84f5182603cc41d80ad015631d415788ab045a0b72300c535062630d451486010f3a1e342f687630e9a14dc1cf893301e600041c1804a92670e7c504848b0c6e19ec4998b0e91870cf4189890711b61fb407480f901fa04044928835125e230c47a839f132e14d4504848b15ae18d431b8a290cf618043ce8b0f0f1a24ce00f808e918717144778c3318de1f9a41ac31313a513e664c82c9112213e456c89c50592224464c84f9067a215c46189330bee20d2499c2c911221a9c19e885706261b544a886ab115626fc389829b142e357c6b24835906a24c2461c33d06261c8c49885f70d4e1e7c19e86db12a222ac14d882f16aa25d441d87e709ea246c258804e89f332641648891067a215c18988f5106a24c42fb88c3124a1b544a88671115613e44fc48c3867a0f444a888aa906b0b3c57088c28a4f0e7c64244f983ae11ce14d8a1688d30fd41f783c488cf0e24351805f132a))) (q (q (ReplayFast.packedGroup 6 0x30422e874509c213cc1d248db84a618e2448c5c312820b441648821113231ec61988910f6603e44dc8b15058224b434688bb1086230e0678330917703e406b8bc302060222455c8911025228e06e80d70f6511960678464913b1a8428586f491230a7414f87b2881318bc50484090b7d222e07e812082b7171c143815a91130c044a748858d5213fc263844d15d2128408084ba90eb143c37a4379837e0de42d0486d82da23ba099c585011617cc516859d0ca606cc0df810707520e9c59885c903ae2bd2098c13102661de2424c6a919551eae0468b9088c7185423144fb89f619643d547fd88520f0a3e2c5c70f891fce35285450e251f3e2fc840c8f9313fc28783548f6b112427e82948e9302345a48955002104fe04b81fc81931e3419b404d8e920132046c08d027e0724064413f83a20232064c0c9027e1b0436189ad06aa0f2c344869510ca0b24168888112ea202209fc9ad059e04fc3d1c26b10e10cf619e8c2485ab0cf416a4619867a18621b2c33d06c90c2e19e830a8f3b0cf454045e3867a178a3c5c33d165917b619e85ec8ef30cf44a942eb867a0baa0cbc33d032d1d4619e8b8c8e8f0cf43bc4743867a326a3a0c33d17f51ce619e8bca8dcf0cf45cc46e5867a2cca36fc33d16f91b7619e897c8cb30cf439c4461867a1d02206c33d0f150e9619e87a287270cf43a34387867a1d4203dc33d00f50cde19e879c85ff0cf43a141db867a076a0c3c4270b0103260c380c9066e1a4434f82ff070e32f217fc9ad0dc20e4c04681d103920f2c36286ab0d120bfc431840d074a2182206c87910d62f542908872874b0d046694393866e1a442e18287150a311217fc32b05e202340d9813f0d8a0bfc6b682c90dce0aba17fc08d03a207241e5832b05e206cc09f86c505fe247c457883f0522033c15742ff935a1a2434a8521058218bc07480f905a2203c52b8816830f0cdc04686c30d821a2434a86910d3e00440098ac719f616b40f782c9057e2a82064c08d03a207241e58337072604fc4d68691019221c40c38c4507f20fb416882c910da20520c3c5c50b8607bc20788f1123e27dc48040c9935a02340e881c907961b1435586890d2a032443181870b8a0bfa0c3c6c510c60cdc1c989ad0d561a44622836f07ea0e1c37d886b0e5221e420c83ab073a334c5668b51068214a45bc886081930cdc1c989ad011a07440e483cb027e1aac34486930d2a1a4420680bb0192033c0c38c4507f20fd41f686df0f6a05ac3ff41878b8a170c1d28cdf16a20b242948b5d100a03ec0c3440d866e023436286890d2a1a4434f840d0cf635b4230836f074a16b2206c08d03660b2419b81cf0d8a1a2434a8691055e0b4450583a5188a0fe41f687b510020be440343a583de0afa1c9c4ad0f9d0cde37286c30d82186c0088009002626b409f87fd04d61b743ee408d811a1b0c3608ac70d3e1a445a385b5070e26b42d783930d8a218c35586890d2a0bfe2e1886b10f2334c1a088610f3e0b045ea83cb020a21ca046c33d05fe0d344d686c50d221a7c19b82f1081a0e9430d889d0b6a0dbc1c383f50df612b432c87f305f21f2442d884f08322d2c5ad83b10c5e023432847f39142212445784190c5e30641198650874b1b0c36086c50d221a7c008801300120e941b382f90b6a18743f9433785fe1b0c36086910d3e0cdc008801300120d9c2da86e50dbb1b741ab485785922d0219bc2ff027e1a4434f861b113a16d41f683f505a20cdc05d86df0f6a29fc59c87fe8dbf02ec1648b390dcd0cde36286df1ada0cda36fc2ff0d3e1a4444e861b0b6a0fb416882c9070e215c1c989ad0d121a543da89df103a2f543cf82c1102e04141e543378d3e1a4430d85b505921b7c1b7813f135a1b14355887f1106223442389df112a2c6c3178343055e2b9423081bb036a00f419b486d8f6a223242bc887101e1ed60a386890d2a204a373c8270dc7033c44646df8d221a7c30d889d05fe0ca432cc27b04890bfe09f89ad05fe14f6135804485ff1a444ef89ad0d861b0436286ab0d121a7c54a88c70c3616d4534839311720bfc5ea879f118214841e5440f90e20fa6164888c85ff226c463888106822c6a161c111100504fe161813f0b8a0bfc4354355952a0044009800912110bfe1618659027f0b0c36086c313fa26b434986910d3e165462285b3147a186c3078b130dc604fc00883690f2a1ed450c82ff02222c8a161c6c10d8627f434986910d3e0b0c62285b3147a186c30786e3027e00441aa40e5829a0392161c6c10d8627f434986910d3e170c16185b50c361b8c008801300120d56240853d168e03940a683e88587170c36086c3135a07440e481ef03f20b0c087853d0a2a2e0400883551212134a161c9ad0d820b0c2858dc7022218aa161c6c10d8627f434486930d2a1a7c240840f0f96200c05782c31951103e68882d10d821b0c4fe8691081e21340e881c903de07e41aac5c307d2053436086c313fa1a2434986950d3e0d54240853d01ca02bc16482c310090d5636f86e706a914f636086c313fa26b4349869f1942120425784a701b2325c3df440f935a1b0c360869f0b2a186c58986e3147e18bc65084af094e25e455643e98d3e1b0436189fd0d26103c24086910a7a0fa430d8b9b109a00bc3de80d90fdb0b443ff453d8d3e1b0436189fd0d26) (ReplayFast.packedGroup 6 0x4dc1f3c8f911ee0f1c47e413787620eb420c83e681ef022407b88bb066604dc24083991a4e0f3c11441379176022409b8aab079e107a08fc01705821a3433f89db136626e40408b1506a21bb416286490cba12d4103805300b2047c04488b70732120409b81438f7e1e5464387b2826f22ec05c81430a4502061a88017026e07fc619820718f6079402c811d023e0224409868b0cfe1a3464789e50b661bb41b38081058a03dc6c74137802e2c542e185a5026e0b044db82c5143607d4256812108ea12d209bc5a50b86005c58a835101f203f408e811b03fa27040eb81e505761f4c478891f096a246436c8527026e248a3e9c4af0d460b646da85b50daa11ac348858f0aba190c38c46d5898e155216cc6a305b21fd2313c0e9176223ec2d4c39f13f219dc24545a58b86005c58a835105e2178437685a90b4a0b1407e811d023607f40eb81e505762d0c31384af0aba1f4c34986ab0d8e1b2445b86d5172d1f4e34e871908921552313c92111e2246429386d4858b2c544ed89b70aba075c2578923124223c448f89190d5a04de6a88b1a802f1a64343868f0d2a0a7c14d829d0c4e005c0fe820703ae079415c835b06a604a409082f1026e0b142e285c30b6a17845a186ed0fa620a436a86b3189e229a3e9c6ed0bc20bc43e984a90db202ec4558a29038a228c42148ab915624f20e2c4f5038922ae4a088fb17aa24aa3e9c6ed01760bc42ae87190a52206449e88fb1a3a10646a48840858b1fc414d829d05e20b1405d828d0fa6206445585c70e5224e443d88fb1a3a29cc42048ab85e217242ae83290656275446f82af10b20f1c0de885a90b3271441e47d385360a7417882c501760a7c14687d310520ca439485c913aa12c448f83c7123920a649080e10fc51fc632484b30b911f4e68c87d301c2244449147d38fa62632162c7230db21c7c2e48ad9096204c44538d19106e2a9c49041318176206468e892b10f634b442040178c4e0a7414d829f0d2a1a3c343828d0d3223bc16280fd03e631340908017026e16cc098413780621dba098c0bb04f61fc409880e1026e1f2a3f8c0bb01ba2e4c09bc98d0f5208b43dd4131817609d4477827b050e099c0738031026221e443b884510e2209445581370e3e21ea098c27511de09ec1438267069a1fc409888ad10b2247417c88ab0db21c7c4088938826304c41168063105104c6429813111572b3c3898711008e15243148a47096904c636c871f055a217200bc8ef0c4e03f409080bb0d1e0b140f9827b05361a1c14686991156005c06e80310b6604c44eac87d116624ec116885e82631a3c16281d7050e04c446fc879078e21da098c68f058a075c13d828704ce0a6c146834d02621fc645789a1126e08b617c8a6682630f1c41e829b115a216417c86b90fe2237c317828d055e06d432785f90bce08b40988da2938b2b642598d2d124d22ae34782c503e6075c1428287053a0a7c34386990ede005445585b3135f18bc51087ba8c4f1a3c31381f10589189e14f829d00a61f2c02c829b131a017c3ca868f06b60d4c1788627080e173c32487e31156321c35987bf0dae31dc27387c68c4f0d4c178835b053e0a74029829b131a0f2c1ea83d70ede1a1c34c8015135e1ecc36c871f0fc61acc5228aa519fa1ef42da83270c4d26be14f805f053a014c3ca82170d361a3c5ea87bf020226dc25081d70a52010a4d6c8771272289c45648b1916217bc2cf48b192822ec4490887b11621ae421d82910cf9265643b8939115a216456989508cdb0bc43dd83d5079607543d9866d06522e5a4c8c47b1552027c09542738b8a09ca1f3c39f12510b6635181d1072a0b621f1c3e707c60eaa4c5c68d03c60e7c69048a5914a011c50c498988960daa4c3c4a90af525f6115832e8eff1a843bf49639b361bd24aac0d9181d24be2ad857c924b143425780df12ca15ec1cd81648e5f1b1439786a10df1242616488248dcb12bc2858964868f12cc4c443398126065c2b242b3859208de492892f068e0d241a083390e02219c3e6887b10c6219435682b310d625542ae887914be135c27784db09d6209418e8bc50c6624241ac86e5046e17dc4224955924a21ec497833910ca0d04431828706a60bc418e8a3b10490ace492887b0d5a24bc19c88650682218c38082b310e2255443b82cd1006017c4b18879050e171c630835312360c6c01789aa92c7191c522855d187d25562ca83a708aa121402382cd1261254e1668802926721e45c28d8c81570744055409381261592492c92f06820ce449982c9124a218a49ac89b115e20a414387291b5124ce497852f00820ad40214925924a2192497c2c913fe1ab4497887a926321c4401886b143221da159c6ad056524be16482cb10ca2cf45178863124b101443c4601850e0e8c394866700be27c4300491b80be2456258812a922328ec41b490b8e521eaa049c0930ac5242629781588e07101c3814907895a0d5a482c72706ad118623089d48f6311843d849038e4e261a04bc09b012e0efa480c2a305d2050404448ff86f61de23afc4290ebd23d602f88fc91db17144e347458d522bdc45e46498e4e0d6a12dc25b03d118e62f780ca8ba30e7c2c28375105a2b5c64e85b914c2023c1d5817904a61744324863889e7171c21483c489c30dd42ce8ccf0b462ed433b85890036)) (q (ReplayFast.packedGroup 6 0x2c6c1dcc6710b750b160eb835b05820a1c0f982c507720f9c47b8bd51275189e429864b10e10f9e64e83e6877323e464e8936858b19fc34583b883e3188c01d81f106b5071602f84b30251050e29d862303c600ec1ab82f102620714162805f02520484258835b050e24fc48f8b7703ea050a29dc62303ca00ec29d4623807627841ad453b81fa10263c28088858b0714162803b190e258447c42c5826200ec4b0893e83eb0cac68e41c580760d6c09888ef01fa26cc4db81d703e23134090817d096210220bec0431146248c29d887c808714bc021406980d20d6a098c03b002e1e145aa4069989a23ba01dc01700d205f40f281f5008e17b40f181c5007604c449641f58202159c3a2413181762d544ed86d90e3e1e6c14280f906a624ac3df82f11032038448c403b838a01a40be81e50bda02ec0f18017007607d407c80fd11de0d4c17881310f2a23f407086d90e3e23c440c88fa826301a40be81e50bda005c0e2803b03ea046407e88ef06a60bc404480f9090a011c0f181d71aa613e416286d90e3e04c422a804f01be255441487bb0cba1ef2098c0bb02621eec00a87e31b621f1a098c0dd02621eba162c485008e198c3d941f593b623d4094403b838a01a40be81e50bda078c0eb8017074e16a401d80e913b604a4593805903ea1ecc40980d91246323c2e8893a838b05f40eb81c50e2e03a42d4817d03ca1c5c07e808900d217b407c81c503c6075c31180e10589188e242804706ce0f5c1ea83cb0f2a35a45c38d53135d0b16034817d03ca17b438b811901fa23bc1a9808901f2071424280470e02078c0eb82c511e21f1c6a984f90c450b1607c80e90176043c5d98a231a5e2adc29484ad09ae15e421587950c4e03741624717838a1c04034817d03ca17b40f181d7002e04a4593805f00b207d40f888130e2e1e5406c80d710d623c4647883107ce34b4324471782fa0794034812903e20d4c02f81c50e0217b40f18017023e321c39380f717aa255448f41c58e020714034817d03ca17b40f181d7002e0b540948c4d01f204044778089008e23cc3df83530d0a354c331c0e10c4700c41de85a508550b5602f80590e8a23ca0e2c70100d205f40f285ed03c6075c00b834d021e0ac41d381c502522c9c02c81f50e8a204c46b87bf1a361a2c33f80d91072251c48c892705aa24ac3948080838b0e9c034817d03ca17b405d81e303ae043c07c80fd0202046447780890f7e346c1a9820701c200c4014883905e2246414086630b9224a40e2862f0c4e16ec37486ed0b0616d22f6c90f08cb188c092417d80d2005c08782b113c207fc38681fd0092017c029805916aa204c4db83530d1603a407c80fd02320bc404484650bda1c5c43987bf02fa06c4454821110aa20d449385c319e224a238bc2b1002e1c344f081ff03fa017c029805916aa204c34589b701d203e41a982f1023219fc07e8089021e01a402484650bda1a3438b879510d605f40d888a10422213c41a8cf113091c5e35686d105e2321c36b872709ae03dc5ea847d123d17b6123892d10fa23a447e87b3073e06640be81b111660844359885f17661b5c24681df12a212fc3bb85ec88cb0d34232892d11fa25042568b6908323042232c67f01d21a341a9830f176221cc1958729095a11ac3768b950b9211f450d891906de13a4232430f861e23ec39484ad11f216ce2978040861f047c64387271155047e64384ac80d301a408f8352858b2cbc69b411f861e12b425784b30e4e1b64254801711de0a144f080fd1026075c0f981f102420b14345867f0176047c1dccd09191d047e45583e701022cbc536811f12750c3e00b830f077223bc14289e101fa2d543a281e303e2048425a840981c204da1a8c03100520a0421883f107de283a09bc21712ee04da187c30f050e13e2187cad9008e12c402f80170772099c477828513c203f45aa81d703c607cc09080bb061e24a449689191a3618bc41c8a4709d22972187c0fd069a15741a8830f0a5e2c3406b804300290ee6034835286a32d9449188a30a7502064948409125901a600b82f106a22c54040805f096212cc63083b909f217140fe81d703c616945aa89db0e3e1c5c07c80690f5e16cc494892712560ab4439406998ea0c9c03489950f8e00543f182ad0f9516ce2d987af923e247441b89210cbb17bc2e7c4ef0db516ce2d98841104a20fc156883c8b6713a4696887910ee316c43d45a5869a1574195852716ca24b4491853b9a5a210a293c30f125210261e38926861f14bc021891f028720fc69688788103005c58a835105e2020422a84b50db2192425680f711f223f447d88f30d5a1b5c20484f51a6e28a4193830e81ef2c5417888ab01ee28a457684f5023e24a42fb8c8a823f0e7c5ea8ad7107e03a44dc82c113662c3434688bb002903de1a7892d127e23a4416839f19ee30742068ad70f5e14ea040c017162a0d44178810f010203dc07c80fd023a07f410381d703ca078c3f885c90112173c39486630e2e050c034806b0c4e047c29388f711fa274c4274527993a321c49d411f925a28ec41c40f78102005c58a8351023e03dc25a84758c9212b416240f7802e276c4d98b15095e03dc070813781b2050a07bc4af136e075c00b82c10d1a19fc4ed89b313722c541a8812117860124029814301ee11ac394848106de) (ReplayFast.packedGroup 6 0x5c0d981e503c607ac05f80f901fa040467d8089008e025c09b802b0f9607440e6887910ee03de11a8844812f005c0f280bf0202011c0f180f919f603a40f781d7078217b401787bf0b521e52015c01703d6079405f835b0202011c07e808903c603e467d82bb057201e422a8137012e03dc36c84ad005503de22a801703d6078c67d81e50112011c09b835306b6075c07b802b0dd21b845b981d10b4903de00b81eb03ca0d6c1a981e3069a1c7c07b85550292051c19981cd033a1f8a0a3cb1111a2357c54d40f787b21b241ea86430e3207344c18d750665025e03c8455002e07ac05f810103c603e467d81e501fa0224023813702360d4c1ad82bb057207bc417832b00561b6425a83bf012e109407b83d90d92190c38c839b0daa058a07bc14b0a3a058a015c35b06a6005c2ae84b30aea03dc3ca802b050104de3248d69096904be4218131116502fe090812f13b602fa097c01703d60d4c01780bb03c601e422a81b3053e0a6c57787cb131a289c0fa40bf802e04840f5835305e20d6c0f181d700f22c5409780bf10e604dc0e28649095a03dc435413790fa11545bb817d10f61ca443c412f962a005c0f5835305e20d6c0f181d708aa04bc0a38839026e05f4394883e828f02ec0fa83311a3504de4218b77108104be00b81eb06b60d4c01781e3038a192425680f70f2a035c41840bf85821a2c58a8017024207ac1a982f106b600bc05d81ef03c601e405f81c50c9212b407b88fb157623f205fc2f109d202fc2ae83290dda26ac52e8c44817f1ca405f889112821cec0ea40bf89d22bb4696892a80f301e40a380bf025e1f1c14f80f9024204a406b8837136e005c0f581d713b62c541ad835312320bc409b81c508e904de491817d123e1ca451d8920825f01e405f89b1002e0744019802f005604842f680fd020223bc044804705021e142ba84b51ad204ba05fc1471362005c63b81f1017e33ec09b81d1005e00ac0e68121058a03a407e88ef0112081414081d705761e141a982f105f22b8421883cd079e0fbc2aa86430e321a0463242f985f221cc496892710aa274c325892b0e5224a217cc5a9034321ac42788f711fa20d41874147802e06844f089f0826f005c09b81eb13c104de05f81f1028e12bc4d88017036608140eb82f900fa03f41a9812105e202ec3e5813716aa0a3415742f983e231dc3df83d507ae1e542aa85a901d2048409b8ae10d4e276c3218d5a828f02fc0f88c770252313407488ef13e208143ca87bf0287075c2d440bf98ee011c0f884b113f631344de88ef13e101e600b81f903de02fc56c85c70b8a011c09781430962318c03c83bd025203a417c814705fe0ed43df80150b661eca1dac78506a61e7c2ae86ef13d90bfe21b83cb07de27b43cf42f995b2011c25883bd18c6108c034857313da1e7c15f83d707aa1a1c1ed41478d4e1e7c15f83d707aa0f2c1b5868706b60f6c23f871f01be148a03ccc63096217142e38ad9002e07bc0fc836f19f60ed41c281a3038e01e46b184b1002e06cc48d80bb01be01a41a9855d063e051a127c855115208b6148822c828f26646a28877026220f203cc2c5189a36d406f85810af201e436c855b028e0f64044864104c9050e00b80bf15b2171c2e2812f03de247c0a1891c831f156c2bc4143802e06cc51685f310a6071c15e87c6825f011c019802f039a04bc2588731058a243c1de83ef086d04be48f8627123902fe00b81ef03f2063c05f82bd0286074401785c902422b840808923025e24620a1c01703de07e43e381a503921c342e4891915c2248c097cc870c9102fe00b81ef03f207c40a180bf025e1ecc57086a70b9200542ac81cf131a1ea41ad871f19e21f8a097c017038e07242e4864715c2217c49d853b10f902fe0a181f1042e25dc0c7801703661c5c3f488d70f7e21cc0cc81c7039221542e48927106a161449584050e522f34454883905221ae417c8663049e04bc1578999145a2ef405f83730bd6111439e8c9f05fd1c5e0f8801703de07e464386630c921e4c00a4663802e07e40e486238c9217221fec3fd0b01050e10b8977031e005c0e8802f0b92048457082c5028621cc643887c8287005c0e885c915c2191c0e681431276217c29dc53b16ce31244a0453b802e07e41ad42fb9766236c5044143802e07442e481cd042e25dc0fc810f190e249c42a883502862ec2162c4af0255063e00b88f103e20b143ca81d1031d0b1600b81c9031f063c43541f181f228320c7c21712ee23cc00b81f911ee172457088fd031e19fc34681f10242034c07484af06a60d6c178830f13a61ab4552895e83e306cc05d802f01b2037c3ca8831038e213c41a88fb080a04c4450418f802e07bc1ef818f0f3e1e520c7c0170b922b8447e88f703f20734427883511f6050e394835a82630a4417d403b802e07b44db4017802e2c540c782c5028614ec0f881210176188c0f181d700760d5c1788131002e24a4331862f12320d6c160887303e619fc04086790b75198e06c80e10f7d063e16281430a7607c409080bb0252188c0f1803b06ae0bc4098892d0ff623a443e893f1146210c56c8c7707a212a447e89231166106440c84e9052225045a985630ad2063c42f42c5807625820a1c53b03e204840948623007604c400b8143038a12bc162465d90f2170c43b43e78c5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f40d08089020601e4027887d0a5e01a407481d4834301e4027887d0a5e21dc03480fd01d206840eac4890ce62f14643862f1ac221aa0d0c0790342017c0ea41a183ca080c10281b310a2067c07b8878809f02e403480fd01f201e424286a7009e06840448b5503ca1e7c343869b0f96014c0708c1b143a12040f5c6d503490686027810380b221dc03c80b900d203e42428047034221ac64e81d702060814422828912d621e20d0c059096227ec1e187cb03c618b2027c6a7017201a407c81a1096207ac027879f0f9507ae3538b550f3e1a1c34d8a790f95068603c870110ee01a407e80e90f9a21ac0d0887910a232741cf81d71412123431485290a620694045805905f607f42e681b3145906963538d5b16a9068632385c8820703f407c8059076600343e540b9820601fc087806910e201e401280a710fa21dc07480b901f200543cf87cb034221e451185290bb615fc35f87190c520c3442283b303ae28820d0c10300fe043c034887100f20094053887701fa1f3424280470ba221ac6b4803302ad040e0348871004a02e407e80f9011207943cf81030f95009607e80f901d201e4242812f00be17144f180470f9607440508025040504be578886a817321c435380b8820701e40298871087601a4074810f014e21dc43e86a7171232cc146869510c6161433e8a230d6614a443d87130e321c6c314825d10f20c340fe81cd108901a64d989b703ca01a44128103172604ba034c1a1017601a443884e9156e01e20d0c069025f01e424281ea80d301e44d981a10f960a7c06c82c10d4e21f45e18069034900d61ca81d10069040e412812f161a044c04487cb0896040a0f5c1250242017c25a41d5990e21aa0d2cb4510c5068602980e10241052e167814990e202e6135887c80f302e40808b1500f212a45938ac280f302e408089b703ae2c54354852100f2270c0a485850b7a0e7463e8529029625c40d087cb161a20920d0c2cf00f1052e05c807918ee01120a4c14901722c54343869900f212ac56180ab1a95052603c80b9020231dc4db8b150d5214844e1821718fa14a40228d3f161a27a203cc0b900f21aa408089c3002a21940a480bb02961f7406e802f0062038441588bf034222e40d284a9042e206458a83d1136e232434c868718fa29cc4628a4d1a72339c4ef85b503e60cbc1a8861b15ba153454a41a5802a02e435481011386052c59387dc8343014c575417d873a16f20a5c0b915b2005405c88650292036445f80d7105627dc0eb86a9089e0a7c05d8079020222e410b8a77094212a429484e91032232453988c50d3e023434e85830b7a26741d4856282931aa408089c3002a052429087dc82930404583407982920054432830902921aa408089c3002a0b5c5f080791a55052635481011386052417982f500f2348a0a4c6a90202270c1e88863198e01e4586898c825f20945c98bc280df0f3c1fb806f083d028663780a11539047669988c0817321cc00a8d0c812f078c14e8cb304361a2c33f868d036207245f54079853e1c3422781e5117501a614f806901721a341604069828226d4044403b84e22bca015c053160500960f28088802f078c619895b10a1005600a805f007603a40808119002e07dc02c835b06a60bc401281a5038e07240f6895b01122e243cf868d023a19fc069802b0346099431481b300d20b54653892680d328241cf81a08057246448e892310a6274c1874025802e00540fb803b00b20d4c08c811d020203e407481ed12b60224012805f19f61efc1eb8795073e28243148ad704ca1f1c11c8227029e156200ac02b0e9a00ac4ad88ef00f2005c04b812901d203e400a8069025e02ec01787bf087634bc54987b30fc61c7c1ad412f812e04aa034c02b12b623bc10280690b8e005c0e481c700f200540d9812e80d3005c0e48079002a025c09480e90056256c477820503661724570812b017601a456b8d2f17a101a64938a6f11e50056015895b11de081400b80150392188c015895b11de005c04b812b025203e403c8455002a2bbc63a81c9038e02ec0d98069095a05244d6824f10e5052603c843b0056256c47782050b8e005c095812901f211545778c750392071c05d81b3021e12b436c89ad0b0a051c45888791a3e22ba00ac017012e04ac017812901f200ac4ad88ef040a01e40d983d70f7e05243dd8ca70f2a171c00a835b06a61b64336414980f2005c01780f901d200ac4ad88ef040a17145788794812f00ac0a482bd012d0526015895b11de081403c8455002e07240a483a3096a1fc20a4c0170392071c015895b11de081403c81b30b9204bc25941479a5221f2097c9b70f3e0d6c1a980e90d4e157418f832b028e34bc097887c828f21cc4548839124e215405fc0cf0459025e015895b11de081403c8455002e06cc04b80bf03a200bc0e6812101d21fc41ad8353096a0bc42e3814702920cac09788591a5e192c42a41498aba1a9c2ac8811132a192c42e412f8e3e0c7c1958843019e04ba0a3c85b125224dc6bb8d2f16ce24f209bc42f0b9102fe3df80970056256c477820500f2005c4db80e902362b5c1cf87950b8e17141a3801503aa1eec1568d2f0fc61ecc38f8b52812f1f2c0158079002e06cc0e8802f039a21cc43b8121108a03a407e8af111de21ac10285c7046a21e2015c07908aa) (ReplayFast.packedGroup 6 0x1de19586a10a3228046c880df002a05944758bc30242014c03b83f905321204349896c82770cac0ea89eb057621f443c811110060054500813390c208dc439406b90ca1a8428c813300d6344450080df118212044068439059222045ea88cb16aa2f0c074839f091501ae0358d1101b61a8450086e511820b244408ca51b32232a035c13703121f746888a0111820dbc09b82d5059222043b7813b05e60724652806b11950bce2578ad10d1a2b1216ac1e3157106261b7839502770b1446241338d4214641d388c7080e07d40c488c50592344444080df00f204cc64388cb134617746cf8d991226327422488330276075c1cc8851000e11c2099c0df0d42146409984af0dca0e6c62c8c2c858b17cc14642bd87ba2a52140c481050211ea15dc6a10a321ca456442b98a32364c5a486a1106612043a4801306d50a66350851907ee0ffc45b847b1b220a02146c1bd0b4507563508519029a12b40ea872f124a1a4c36086c3051a004c00880090fea34041688112851b146437d86a1163a22dc1ff857d01b60e6c0b34281888e12e211cc6a1047109ae4778ab484cb12cc095424f89de256211cc4ad0f0d089e268817f0aa9089632389a10b8e199a10dc447094611f2108c4870f69082e64086d30bf60e92084c10911a907f63438bdc83eb101c3d541f18d5e1ac419b41ed8c9e07b432641638532335209bc137108e0b24422405b811a3102016c43b096601fc02d802d173e04aa09bc845026e058a0f7c7270f8907b604a874683d70a744e541d5895a1dfa0d2c7230af9068639186c718a50626203875a82c7212c167884482bb16e42de825303bd055e2c888ec826f0b4409b414981b6038c1e5413f8a061b0c22486fe826f00544004133895e14342bd412f8db20d6a08dc4070f56062428a843281ef0f14252804681e3073c09f80b98652157a019c03315c5025e2e3885102ae022404b89aa8147171c04c4097885a345a035c07916aa016423981fd0d4e252c112898b16f501a613f84f8806b150427f857c805b022466b84c302520e743d340298a6203c45114025806a009407b802900d200b42b3406981ee00a401a8059004a01a403c8871087621dc259886b005a048405d8a96805b016403e800d033e03e43e58c8300d604dc0514029806a03dc02c807d017200940878069014e21f4353807910e210ec43b8485012e21e4428842f008e028c0168d6910d60e7c097802915660482014c079023600a464e89c30f96075c1ef412f80b2028c09583fd02ba160204bc84500f2121401a802510ee01a443880f7012e17cc53d40f7817200940878069014e21f43538877006a2d5434a829f053a1c4438987cb0a92014c04481e50c7a09740fe88790366073407b40b9804a043c03480a710fa21c443b80350e421c7443c887b0bde02e45aa829b10c60bdc4a740b98bde01e42428a7b012f01641b7837510d612cc2158d6e80d3009443b8035095e01a407080d901be1f2c04b80b901fa00344228307025e161409981370f3e1a9c43e89d310f6142c2c089ed0e4a0dbc43c85f30b3904de215813682670094097809700d2038406c87cb017203f4006884503c6115443b8035040a099c144813310f104be03480e101b21f2c14e8813006a009443b809700d2038406c87cb017203f4006884501be0c1c14e8b5510fa02244e9887b0a16078c257868b13da0dbc09781fd04b206c2097c1b3133102e604b8035095e04a204bc06901c203643e5829d0332009443b886700f20ac4024805f00b221ac5aa887d0b0a0e7c4cb8535166216e41d686370c6a0dcc0ef8777074901a601a84af00d20164232806900a6017c01a84af004a079404b80b9025e1f2c22583df0cfe2faa097c085033e079414e81c7042206c46938682812f014c02f84af0a1a049423d80f9043e0d9c1cc8163012e0f3452940b9908a01a4029812f10fa009443b8035060e02e44e9887a825f07943538b8907be324205cc05300be12bc00a86a10a161b9447387f508f6025c1cc832f07ee1bf2034c0350589013e34d868d1025009601a804f00a6009443884af01c204aa012c025009e014c01a8069095e03840934069817201a42e2886b00f2013c029839f006a219c438843b04d604bc416833502f2340c3d68b61020710346174069817201e40278053090a011c0e880050b2a00d40d0820303ae0794081819f011221142b380a100d20484257886b10fa02ec438839f13ba218c6788d471ae5040e027805303a2080c0f280b90c8e00d403e812101c200c443885b104d62d0c43e8549034902e602781d100a600142ca803510f219740d0810301fa2c9c09084af006205242d887210415013e2ca80b901f203f402788790cba040a027c04f00f209ac43888a517aa21aa05cc04f0b2a01e4242810f008e02e41358bd5126102e60278595006a21e432e80170f961e8c2578da68133017c25987fc80d300d42b384af0f45013e43e86a7009e078c3e5829f12e9013e43e86a707be026201ac079090a01a407480f901fa02e402788a510d616a40eb81d50b862b3443e803501331f2c14e8a16806b01e4242805301c20e540e8803503fa02640448b5504ba07ac40641d580f212140818acd10fa07543e580531485075614e81c915ea2d520d0cc7b18661f2a081c851002e31ec3e5404f80d2)) (q (ReplayFast.packedGroup 6 0x2d440a98b6d041a1ec21fcc81707ee17141fc821110290fe621d86791a3d0fde40b8bd5101d0f562a08db687a314fc2bd43cb876a207468889070652192c09b428d9a22241c1948137179a1ffc1788385076a2074349808d103617cc0de8571017629fc60f828c870b34441c286f3120d0e1628987ff0a1e28fc688838518a204dc188850b14fe205426b88e3100e0a4415781b3037a206c2c78a5d0b690ed66a78809050e1c941ad42f98b86287a165c72505960be41c2863b13ce15b438a42f985f218543028d01076a1c9401a43b58c2a181468085410e4a195c38a42f98e4a1afc5c8881b10060ed421482f8876b1c94165866f10a215242be42cb8d7e1c941da82cb0c0a18ec4eb838b8cfe1c42165c3b50e4a0e2c33f86a71562367c4028d010cbe0b2c2a081a510110e2e39286bf076a0f2c38786550716275a1e5c7250d7e0ed45c8881b0a821524680861510060f2c32d87c505f3203c17c8b048797109c1e1c8510cd50ed61c2863b0d7e1c941da89bf10090ed639285c7101e0ed440482c710050ed60d08d84870b13fc1da42f9870a0be440f4385870a0f0c2fe81370796201c55387ff1b420eaa1e5c6a70b0a0f2a1e1c6a70b0a0f0c40383cb8536324c3148b8287872544401438590061a9c1c286c70d92340421386cb100e0be440f82cf0906202426b812f03490e1638887f30c522a3440b42f98756068635f86a71b6e06846d5862905f234042a584cb102e24341cf8a8b10350be630a8caf070a1ffc4018a7f0786243451886fb103604dc18f82f8878718541c28caf0ffe200c53f86bf07de0f0c37883568787185446788e305e20ca4403813705220a1c33785c314ce206a097c549051604ba1dac50f1a010a56243829487672d8c09b43ab9a22200a1d4c613026d0936329824d0c990e2e340867f0e250e1e432802585a6200c165802510c10e1635085151b3d073e2e281cf18c10e0e1d78c3d07550da6009800900220da21bcc1cf026d027e219862d00fe027c0f4c9f103d10dae2248c6d0ba50d862fb864e86bf100432643518b162a221a4ccf110c50cc66b387b116d90a4e1498136812733140498386865f2bec09b40ed873e0cd4625852b01d90a0e14181368637181441142db8a2a2aba16bc31b026d044e089882484bb2d5c09b412386360b6a04ec093198a108204cc5c10d3e023439284b30852227437a866f0cca144c27f850f04ba2a54301863b0b1e00dc04e80890132151c023409d8b8201f404e855b0f72124c24a849102461a740598aee85ab0ca409b42998b0a0dd41bd8750835306a448488268353209400a87ec828f0d3409b81ed04f631aa08fc015021732d45414081920e32d400a829b1b761b146d987b705aa042c040874f03520f3c1ec86091692147c14c8a3515061ca45668561023e02c616888168103005414d86c50f6e042c0eb8dbb196a1ca44838299010202c40a380431611051e0a3893a816336ec394801505361b143db810b03ae32d4483829901020b5416b834d16320ae429380431b8e02c42054299802a0a6c36287b70216079414c88bc85730054541425386be03241c1407b888219f42608cf8807b16141bc85850b420e7c0478c9d0b0a06dc165839f0b72094c5f3815d007a1dd41b18361057201ea076c39f19f2123422080ed0db90c3e44e86c10d860d544d1430d894625a2183c2cf10f10bfe40a84a3102d0bd62968bf2846708cc1178a2c807b0e7c2dc825317ce057401e8775088601ec24582b982f233e212ac4d908b908e612a8d2483bf09440ef4237811a144c48b41d5834e12020a4cced086501ae03581d502920cac45c832b046d05260358149117221ac16882c9101e005444341678ac221aa0a4c1d50d4214640a4816712f6016c37d86c10d860bdc312801301be2b241688bf082cf07540b38239046f219411b82d11236202211bc0df1a21059e0a481d502ce219420382f5118e04dc0d6c64b1189059e0a481d50a3204dc3948167046e0ae417b896d0c4a06b443c891b1b9106b628c82f712da17642f089eb060e1a6c0d686a10a322a7c4f5830d0c960bfa186ca1316c90c261368a2a860f0bdc3508a9f090211f41b784b1197e36cc1838a7b10ed0c1e14682ff927622b449382fb8c5e1ae45e242f78d421a4c36086c30716120215cc2370e52037c15c8cbf05ee28fc088859885ef04dc39482b901be25b431285d91b660bdc05d82d110360be611688068573037c58442378e520e2461b82b905f208dc43c42f9986e0bd417bc80302222d9217acc3707120ae411bc2d117e2055e0e4815682cf07541588167140208da14ec2d1103508de164895282cf0b2411b414983aa05246ae8d7a82930e146ae86a11406146411c816713ea05246c3416785ea1a8428c814912da0ffc0b341498d2a1a4c3448481057e078c0a4416782d6052414e8d9702cd0bd6582823790e62d9411b8860812b18bc1d087970f1e0bd4508864f012a105c1c983490e810bd62f385f90e7e2fcc19b42f38bf21932035c06b03a90b5614d897285771b0465d41d5917e01de03b8189902a04ee168887080ef0054207406b80d60cac0ea813b13d61a8428c83a7026e01dc58282d11042062422386a905761e7c59142bb86560dbc14c87450d2a1dbc4b683950bc20a3440d4299850a0d4a0c4cc87102d) (ReplayFast.packedGroup 6 0x34b402380a28ab322e41648a6d0369097e2c282b908aa14f42ac85670abe22e42ad81bd0592115429e8881118e06d42428047087606a422a853d1a3e34bc49a85a101d21b14192836f04be27346b480888acf06a422a853d118e156c0de85130ebe158e65388b88abf06f4653455b88aa14f42ad455985c2101c15c84550a7a15642adc8351191156615c82e1080e0b2400a8835112d15563f5850f09fe2e3c43786f68a9701640948bc685cb23ac1724021975a00843d045478b0232b401b450d89ae13bc23d80df81be06a21d9c1a91312355201fc5f51961008628680210642355401f8988864f0c9c0d442b990fa0b2415c434f811a0eca182c305062201ac0d4402d8966017c626802c82072b5c67b834f020514ee28681a88a5b01e424284b3008e354a0cfcc4d033d0ae643e8a5b05722262295c0cf1699105620a8650846f08dc0d4452780c6218a291c303139d1476256889c8a2317f444444dd8b3e16740df81b70e6d136638e889c826f09ec09b44d18d5e179466844cb8d7621a2264c6710d7a23fc2d0417984fe1f12016c02d0111040e0bc8102835306a469e882a89871c9c3af44c181c228cc53c847f01a6087c12244b98d0e2362250c4270c211256143864889270d341478d6d08f314446e2439988f21d9c0c3839883e31d0c65c81f0892317f454c448d80f2223a0f4c1e9040908a6114823e89171f043e880150fb1073e00981ce88eb170c301443f88ee00c4600436b8df2233c15d84ff1529030621f80c108bd0a661be8298839f00440048dc10f8504de0e7813684570dac09b402b805604da078c0f1026d025e115809680d708ac035403b807604da034c069026d02e605c813680df01bc09b4237846e04da239cbf5026d074e0e9813688e31c0c09b40b7816e04da0cfc19f026d119e3d2813688cb26a409b403f807e04da091c123026d113e6368136801b003409b44459a7604da220c733026d10e66a081368433086409b4431929a04da216c22b1abd10963f08136884708ac3eb4421937604da010c021026d072e0e58136883f2d4c09b441d97be04da20bc7ef026d102e3a78136880b238409b419d833a04da1ffcb19026d0ff6502813687f325bc09b406d80da04da138c271026d0fde306813687ab182c09b407180e204da10ac215026d0cb6196813684f709ec09b42238456088a110c22b044108fe11f81368483090409b43d18c3e04da11ec23d026d09161228136866708ac19943cb8c0e04da1d2c617026d0e3630e813686470c8c09b41cd839a04da0e3c1c7026d09f613e813684ff09fc09b4327864e04da190c321026d0ca61ba85b685c321e41708dc8860f1cec09b42e185c2225400a821d860e231a0f0c0370af60fbc21a41b18b26078410e81b0851b021467f4213842604da11dc5c508cd08c606c814f17ad07ae11d813683bb0a7c3a241bb8d521e7a0dac079110106865dc886e81eb10f407a8763074904a609480af0255051e2038864823f1a2408d40958b0a18bc60581dd05ea0e8404a87970f1e1df42f1864d0c9e1074137411b9b0a02fe0d08d4f10120204403811b102a02fc08f832b036a200a05fc0bf103a04b408d88150342353c4048081100e1f0440586b916b62d2c31782fb16a20bd440b85210f3e1f0c0a3835108020d7c32885f904da2ca20a3c081100e1f0409b83291006051c0dac7ff019e04c20d0cd4f10120204403812d017e207408d87c1101606845ad8b4b0c5e0bd416e8351080208c41af41a1825a2054040880710061f044058821023e36dc194832b0a5204dc3ff8b71055606ec0da835109d22d344d28778817f353c404872906ae353c4048729179a1ffc04088070342206c08d88150652200c05f81368343353c4048729023604b434f808d0c1e1eac37b832b03d6203c0d08217050e170c4108c870cde205c1f788850a3d07ae6a788090e52046c40a860f0d3e023437b832b0f5604b42e081eb071a0fd43b7851f0992131c34e8db70b4e257414383b7040d07ae2e0872910061a7c307808d0dee0cac3ff812d188a1a646968817050e298c3a241539b5e04da08dcd4f101204b40a9808d10060f2c40781eb103a0a1c39485c30f56068465b811b051a18ac028846d0ede234a0f5c12d1a9e20240a983cb101e023404088070d420f44410862f07ee306422385e103d614843e1839503a221342c1869917050f460968419011a1f04405871f137e36dc4f5889f0c5214a43ff81370c9a300c64f856310760d442fc818509ba1b721e5c809011a0204403812d07121714146881d08de18ac039881705f6208438f89bf076b2cdc1ad428d8d421ca43d58a370c55054e6a788090102201c096881b02a6208435c828d101e0e1431787070a5e2f4c40b869b094a2c92146cd4f10120a341c2c81d05ff1ca44b0428d82a620846a7880910360a3416ecdcb026d0a36096820d8be630620a9cd4f101232d4401881b065204dc0de8ae1046a2072040c31f010104b609684ad075504b64018d11076a2074096869f10361a844838bcd05e20ca43ff813714fe17cc0de8570825b0ed440e8d11070a2c144838bcd1b760bc419487ff026e0a3437a83cb1036186c3048d0107aa208409680bb14fe084410d83f6825b201c35c84bd05221ffc40583f9090a14fc22683d109aa0bfc09682dd02ea))) (q (q (ReplayFast.packedGroup 6 0x17421b458384f202da2bbc22705d115be11384fc8a43102415c45058c5214a4282449d893a0604290456b827a1f722a9c51b0aa5086609e82188abb10ec22e405580aa03740954557839a1f722a9c12f1529035e06e80d70fb9154633f86871025153e4328d1110ca19fc34382c9061e220469882be8a9304e40c14191832234422a3c91b1171147e23284d8829b05344be4333829a147a0d4c14d0665039e0a680e680eb053403a416982d206a20b2c16503510cb619681a88a27144c0d445018a0206a2036c06d035101c603881a881bb03740d440e381c606a20afc15f0351146628c81a8864b0c940d4431d863a06a2195c32b0351035e06b81a881b7036c0d445178a2e06a228dc51b035104e609c81a8827b04f40d445458e021caa2a1c7010ab91506380872c8a431c042ab450f8e02154a283c7010c890ae638c82b88a0b1c3c15c44fd8e260ae226cc7110571135638a82b8899f152415c44b78db20ae224dc54f057111ce31f82b888cf154415c44658c7a0ae2231c63b0571114639182b8889b1c6c15c44458e3e0ae221ec6c7057110c635282b8884f1a9c15c44098d960ae2201c6bf05710cc65b583308127370c049418f831e160213ec27d08cd0dae3468d2086c702341b5402188460082078c27b01e106460c887a081eb0d8c07a4255887a0952026c01900990fce35687088793179c1e443cd811a2512187c11d061d0b6e35082da816f0a8405b4231894e08c21e1ccc30089005e2e18016873309fc22242898512298a1c8c015196d0b4e36082d282f3163c0bc414b8b2a052a1c5c2d508c9054e046815287031a84372433d83a22742190c6a90a41026e04d83f2861f219417cc2c903690b4e3048c3a8597150415c42c78d421454239429d8e3a0ae211fc7df047d0a2e168881484f30c840d4425f8e420ae212cc6a30422121c1c484290b82350c51b83690e6a1a5c04c41ef8a8a0ae200ec4e70b6e307401f833d003a0e020c7c71d031d073e14e82c9002a224a0a4c1490cc9069622484af09fa11f20b5c16b035103de07b83be82f30f540e9414b949e266c49e413f92560acc44b412f8a0e06a2084c5050351040629f810909a9031629f845081331a8c2848a4080d714fc4c34025818e03144384013892a004c01282cf00272bfc00982b9013214f400982b90e4a01ac27f87ab013206940808865117e230409783a504f204fc0e781a8825f004c15c872500d613fc3d58099034a219445f864704be052a04cc099095e04b46bc8099095e0b4c0964099825e02620a5c0130295029e29e8d7a8133004c392806b09fe1eac323812d02f2133c053843115a20262053c06b02f2150c08080130e4a13fc0d480a70852151a04cc099057104fe392806b09fe1eac1e6830f0515029e15c87ab027e06940538865117e23040e7cc47117105e639281cf00d50406035853f089a1aa40bc812d020212a424d417980d613fc29f80130e4a15ec251810f0297052c6bd412f85a635e204cc1a5014e219412f88be80d7004c24a872500d61eac285814b0c1e1c9400982b90f561f2428588651a220264097406b80261254392864704b20f3c302830f03de0964302872502f201aa145c72502f2004c32381ee84b301ac21480130572125439283550c2a171c5f741ef808a0ae40d2853d04b1061e201889c80d7004c15c84950e4a0a2c1aa87c90c2a07bc02286a1113a1a4c1cc84af025a061c21882d300d5061e392849500260ae414583550f92185437d81ef008a22740c386c5084e25f413f866b0c8a021416341878946061a163c0130e4a24ba0f7c49500260ae422a853d03de0692145c01305721c941e78605061e0694022853d03df22e443280130c8e07bc13c81a9019e0dd416482d1025a264c0da42798e4a144c218425990ca07be12f8d10834b14f4462412f8c0a0f3c2c782f8807b031c262403584ce0d6a009c013025e00d400987250716069201ac0350de6332400940358026096401a8427058e15b427f8db7078500d600981ef04b21c9401a803d0a1e2b1c00a8856807b1c94009803d034a152420441ef80261afc26c872505960e4423181a504f2152414581ee88c70b2c1c88725006a096428782d1158d0e460098259084e0b1c2b684ff1b6e0b345a042c7802610bc35f87251b3e0e2c33f8549072109e60d285810a8a12da01ec2791641004e392803d0026143c0c3401384b20b1c54a8011002600244f442c7807a1c942a081cf89fe15ea08ec2cf004900f612c86bf0e4a191c16385450a8215ac5c8811d0c2a0e944898aad039e12cc2578577007a118a08ec11d05960b4c6bd411d858e151408e86bf09b2011416384b30a5220b44b342c78e4a0b1c2b7838a807b00f467e438b8d7e1c4c38a867f0cae275a163c6bf0e4a1c4c1c586a704b215f401a850f058d0be634f82f8858f2d041638ac68787004c004801116820b243e5438b8e4a09642be84ff0a1e2a5212cc63b0e4a096438a403d86ea00f2022c045117d0966392863b0d7e181412c838b1b3d096630287250a9215b41e1422384b2088a2bac65106c2106447d448f80a604ac090848f184515ce4328ce31191159e1648d1286030c04602455f888e129463f455b89ce1b6a248c1bd0921156600a895684bf0ae422a853d118e097c22a853d019e156416481b5090a) (ReplayFast.packedGroup 6 0xabc06184c882330cb420182a9054e2adc51684d70bc21bf434381a1024205ac07e826481ab035c08c89c281a30dd45368ae50aba0344155878a8167106460185050c99002608e8033039e35e440482ad008a232443283c105c2002427783150ace07ec24284270dae1acc44d829b0286204c02388b909621a12004c3c113420b844328809055a0114464800911362eb414886b30ace07ec0228809116a1f6436b84eb03e205443ae80b31172161433e8bbd0e72110c0dc80d5055d02ce258805f0b8e13e4631850d00db27c467d400993420b8420482790012145c0848a95082e0f2c23182410bbe01b434c8212801309e406f8617001202ca1e0c8651192191c2bf83c109de0c5462d43c18bde191c4328567084e254444d82790c4632cc1ff8642855b232415689a1033a2192156c2ad10c90b9e35086f707d6244a165c427017d08b619686f70df204bc58b41f38dea134c0f5c46309b1043614d832d0c3e0ffc06b85530c2d00ce019848908060714654810c838b12dc27681eb05cd04362448013080600cc25b812d002a0434257851d0a1616041f8857b099e07bc0e2854b086904360198489025a005416581cf002612dc6dd832b0a4e0b8420f85f3080605a41ad8585008e08b43e6887110e617442ce886b06de12cc02f83c103e60432116c2c90dc608b2165c4b706ad09c625b82cb03d609c2244c033096e1224173828711de133c26a860b09d912262448cda82d310c40b4448980661224248c49505c112260198361896e0d6c133827b11de133c26a862906c110ae257854a87b30c1c1f442cb896e102418e860709fa1a3c2c54271863a0d620e2c05f09662fe40e24033823a00ca016c02d00f1084e13c83d904260222019c0331af506862138af6806700cc2578aff034e17b403f8551009e2fac095418f81be246a019c04515fe01e421d84270066063c464829d080613f403c8529091203a40e24033839e063c4648033008a22e41ba801305c20b14432418f839e00cc2fe804515fe06840c78427068e1e7c06b41a1839e298445c418f89222192019c0331192100c14e88650ace34440c78045113a069c25781a0831f00cc464829d10ca159c213840309fa00cc464829d10ca34440e7856703f6155445c84b304e2033c2428403099e0b2c43786250dea1544215818e8c4b135c55b45558fb21742138c29d08060cb428985550df619fc2cc886e8067219468888650c4a12bc2b38427034e17b403f827103ca154415f804f006631ca312c04510ca16a62b38d110b5226840ce45a98b52067e45c819d0966017c0cf45a3865221aa1f2c4270812188c1f282ee88e711cc2e94589825a207a1b2c375199e168c2ce8bb5003616241b286590ed2070a311c4090ba5187e20485828c3b04f43e5461787b2084c132816a8a3f102428f461585ae102a21fc43f0985184e173835704f623bc0d484cf081213b2308c4cf0af9050e213829b05820afc07481428c1b109c25b835b050e23bc26784fd09aa182e21e8b368c0f0c744824033806611fa10fc53b095e037c10f41cf839e0474462406b89fe01aa302c6c318cd073e0e788768b1710242c584d4844f102426a84d90862089a301c62f06c110b6174813901110b0621382c087cb10b415f43d988120f62109c40904250f6613c813905d10996036808883f70c3c68841f783f62c6c170887b0f9a219c0fb886b073e292c1f9870b0c5218d431b852904ca21dc2c28261011e0dd443884af023a219439389050af60bc457e42658b860e1c48189050bc231a20fdc9ff002607ea130c5370a6a2c3c1c985fb07ca082a0fdcb1b05c107de242804716360b8405182b3023a218400a8864830f12dc1ad828711de09d40fd81f7099e13545a1864313ca060621e84fc821b047443284b7090a005402f83a3096609940e28129017604341ab808503020d6c26a857b04f609845a1864309ae057c1ec843d09fa1a3c53281a9030e2adc438409d9b860272236c97910e5104e23683950ede3362171c4a9099e1f6a033c41300cd07ae26788ee82d307bc27e400980e2038c34d8687039a09fc12281eb116e0f2c1718009021205a2150c2a305421f2a173c4b706b5096e43d825b19b5084e10982e684b7096c260c11d1191096e00a802385a2207a003c0070046096c63d43f7863a0d4a10fc21f0b210976350832304b90d562608c8884bb1b14163825d07d60fdc1aa421f843e05aa2f1c0130bbb005466d45db83de10c418645d3884e136221fc4b300be0d1c21f84f28b9b1ab436945bd903e0b4443d45b7862e274a276c42709f90fae3508be486371a8456485150a062e0418d86f680cf17fc276806706e60faa2d9c6a10a06258c41945af8e520cac660451b802a0fa20f1c32b0a361bea0d3c1a70b5d06b646380131191069e54381e3034e16cc45c805f0406171c0d688c68b672a1c43285b3150e078c0708c73084e0afa0d6c865150e055c0d645b3856206d46438bd5118e004c00b88c9106a23122d7ca8703c626dc08cc0fd023200322d4c8c506ea17bc31c85a3055621922d3c4ab008d0a963508d7e81671fe405982a48b4b12bc06f853b08f9168606f8da48b3f17842fb83790b5d166616584fc8b2704244d3422b889608aa2c8c0df0a7611ea115c41d04551486290858b84c20b9a02ec3c10776)) (q (ReplayFast.packedGroup 6 0x73c2f98a2d16760f1c0db81de823f06fc08e887b038221942568dbb023e218a0ecc5851a3d07060ec81c101da00240df8861002a0b0a0f1c0ed0012073c2c383c883b3047400482b301da073c2f9837105921f3404a41c1823a21940dfc1cf0c9603b208fc0090682047a083c59d037e09b4083411f81da2cec00440ed8012073c076811f038221e400985b710f507060e78009106a070408f81b88383073c0048835023e04740d685e305c1047e0768009039e16dc08f811d10ca21e417f887a823f00240e7883501da073c0de8009023a0b4416482e1091607046888d870046202c08f8081017e1ca451685270cfe1aa42f085ff0bd61ae437a881709ae14bc643809c8383070400a81c105fe336a0e0c009023a073c0de830f0ace121464380471172171c02f8d2d133201141b7898e81db00240e081cf0bfa03b443c838714520bc466541c181da047443288790b5e21ea076c009039e20d407641b985a21622076c1cf01da0b8408e8d11059206ac0de8a2d0bc2008c195872903c60b4451f8ae7017d03b6170811d01da005416481ab912e0cac6e240ed801204740e781bd1192004c20380ed008a1a8428c80df0b4223041598881145a178464386f505ee22e2076c0090026101c0e78585037a28b42f089c9194e0dbc45c85c700be043420882c9036a10ec5f18d1f09ae226c19286fa81c3103436f404d88a20d5a019c0d901c21f2a004c1ab009a00240e780330c2a149a019c0ed039e00cc004804d03720b84277830318b506e6277845106ae0a4c17889cf0a4d06ae02681510011057617e8a4482a30c9c20540ed801203b443d85dd004504e626384fc81db013400480eb888a107a06ec32704f60d7206ac11710e102d600a8cf110c6102418e8a1506a6099c142864f120210b431482a1057203742474097802a2232033c2cb1b0d013606a80090066073c026806710f6025c28888631b0e02ce18e84090f6e04e405a40679892008a026c403001211140e780d50b0a00cc08581170f9a219c401818d01d60b842f9804d0832019c05983090ca610c4076887282170cac085411785a20b2c58240d581aa002401981cf022e05442f9864b10d621ec56a8cf1012e056613383f710c50546170845102a221ec04b851119820c744314151802a11440a882c9012e225a0a8c01519820c74164887f0a22225a08bc1cf01aa002401984450806045c32385f30c9617244358419145a06cc329826703fe075c64e815110e5045e17080eb801211144b040d397d6034c10340d5839e00cc07582e10c96002406a8117012e21ea0a8c4310012073c2c284d909fa18a423385bb11de317a08bc009002a073c01980eb05c2192c43085f301aa017c2c28445080636ec2938297022e21c4258815103660564023859d06de0ef4208864d0c52057421b84d90a2a27b20aec0150a95056635084030012017c218844714f2046462e81ab0f9603ec4cf41198862100c222811911dd05460e780eb046a0b8208bc64b10ce1f342f9858509d228b40db81bf17820d4414c80c106f60bb43bc40eb80fa002206ac07d05c2022c0c7864b10f621c432588670f9a17cc2738525145a316c35882f1045e25fc4368352817b0c4c2ad408b888a0cac1ab407d850e11441ad40098012047403e808b039d01f608e8d7b006604740e780eb0012025c46482e10066047407580090806113403e804505ce21940a682c91102109c63b829b0ade0f9203ec11d00fa22e40e787d90ba20c3a03ec11d0012073c03e808b8c962192026c5850be6063451681b7037e16744a4830901aa13741bf804d017a1e2408b87530eae0b3404540d585322cfa04bc5fd062e173a03ec11d1af6017c08e80eb00122194188807d11920b2406a8881008a069c48a407d85c21134201811d10ca017c075800903f6159c2428427008e13f426c846508c6025c03e849b10262a54343829b029a233a08cc46709f904361e285a7077d03ae08e88651a2204740e7800910ca360c08e80eb021a1a8428c88650012037c0e781bd0806191c22686f50b66244a086c1cf001204744328d83008a073c004811d10ca06f41648881036a12142b1842701d6113408e84030012017c3cf80d7008e1364232888b012d03ae08e88c9039e00242fe8865084606f452440d58066073c00485fd0ab5030e0eb82b680f70f5c151821880130474004402986ea09545e084e506c9002600480330052219468882e110ca0e945b48403165622040da842700f634b402286a103e501ee21383a508060cb437d81eb0aa500a66bc8029008a191c00480331012219406184851656220421381a701aa226c14885471102073c2c28647116a0e9c20c807b07a60e7c4fc8c1106e617240eb80490c32080c1ef81990aad0356213840306460a6c2bb852081870c3c40440299af200a2045c15d01d60e82014c033039e22d43ec80090806202443282c9110206d4213843b1a5a034445c805f0b0a043444d8291099619f435e80d5023205640e080290372054451689c9055e17c422d80c3011507061be81c1133105660d0803b039a31ca0a8c2390c6207641078c4b04ad030e0b785311445022e36e808b11160222014c43b0b0a0a4433e86bd0996109c06182ab17fe264c37387790b361df4014897f189609bc0f681590c5214a415c40c38522) (ReplayFast.packedGroup 6 0x26c51681b31a2206d42978c8716a222e403488c681b7023c167803b0982073c2f7808f043a178400486ad001a1504066809b1a220c3c2978c870e0e22e4314822481a30cb428c86a1023a1fac0a38544819b00ec2b3808f80760e1a042c28f10cd00a600188708037038c06d87c28007003422a80030052006c00481110019006e0428803010a002422a853d10ca005404287cd010a003400d84e917422184047800d0012073c00d84e917420214060809b14e2116406685850c5e2e742dd4085839e006c006800909d2033c5488dc308be19dc5ff852b010e2e8406084550a7a01dc319830b04721c2200dc01b0012115429e808510c9006e00d82b10012073c00684550a7a026c2458085075606d40688d2f117203a402f811f05f6226a08fc4050237035c0904085803600340018009010a207c05f80810d5202b640380a785f6205a042c0150037002422a853d010a006c432408f8012003415981cf08aa14f404a40858ace006e04d801b065a021203bc2c90915006e0018647001a00242a1809b08aa14f406e88c8800700243568455001a073c2928002801b006c0068045015a006c09d800d8012006c29e809b00ee21942d48009003614f403b8865001a073c04d88c90a2634440fd808f0876076444d408f865a1b142c180d7011d021604d840a80ef003401dc09b02a1003601d800d003601da01dc03b001a073c04d808505c21c9c1498bb70a4d021627a811a807700ec006809b0b120b44042403b801a073c053803b023e046c1708905087e0bc42d1411b8012073c054c5ef0b9900ee006809b010a026c01d800c814f003404d84f5020900ee00a82c90075021607a887a807703d444b402d862a1b5a006c009014e006c02281cf0a7a026c4328567061e033c53688b900be00b4042803b001a06cc0e681310fba226c07c89b4814f002400d80a680e30d0c31b83f280db239c2c180708037006c03680a902360e1c08d805f090e0b3c2b381a70255046e1a3805f031e026c00481cf023604d40198d5707f904d600486ad0ed6073a038c16b08f60594038813d06cd01b600d80a900da047443285670012047445c81cf181201e2036c009015201b400d81cf02361ab409a815d10c60c0c522415d8136185209ac01b0152073c036811b00121ab43b5411b813604162ee80f5895a107a054c11d015203d443280a91a2203d604d81b910f60b54256850b07d62dfc37d40a98012006c0e786ad013602a468882d10c2a057440340a9839e0024356809b10ca2914049c2f10815023e0b5816500e215aa036c09b064e087a00dc11d0036024c57f401b815212bc04d82e104fe006c2e3805f00d2318c03684f2803702a4049801b023a073c03c8585095e22e40d385ed048e079400481cf0fb222d425786ad073e265c2dc836b0c6a0984047836f0a9e11fa054cd7d01270b8404d827f0c91006e170811d035a178c00985bc80070b8404d811b050600a427380090d5a073c29e8003023e03d41d3837508b20ca425d8cd103660bc42f085e90bf6091411e8dc3174229ac22e82550aba0824054801b041610343b2876d0f021f3440188730386024c65181990a5204d418c807111aa0b7c3e5810510c103d6014811b0006047c170886b01360a0c2e3880309ce002435681cf0b0a33442f085e90bf62f9c5d0809d0e7e2a2c31486370cd22ca420881928007046c01484e700121ab417081cf0136043c00a811f02e605f41ba845919a2165c2f485fb0f9a219c4308dc314d6117412a8163003619ec07a840d0006024c0cd8705056d05f608f886a82e7005404d8009039e171c02f83a300d221840eb82b310e612ac2c2817d07c1047e04d8306823700a4004853d01362684432809b033900a6170809b0052248402282d5078503b6574849d092d00a6004853d0052026c1708865019621ea014c2e10012073c29e809b059203b453980291af60c9c1ab8407004500a60e78a7306ea0b8404d810f091600a42f0811b002a06aa08dc8c9036a101c1968c570ab903b6164809b001214f44d082e1020e344416880ec820f026c08380150196225a083c0090136232445c81b5074a101c02f85c70a5e0894102862903ae0ee43834029839e026c1b8802881db026c40f838b0235032e394841e815b21c428d88148137002404d86ad039e03b452282330c05026e004811d020e02b4432887b023e12b443387cd01da073c04d88710a1605cc43186b9019621840bf8c0910e505fe0768009039e128c42440cb820e02b443d811d10ca0ac40658d8682e70c7c15240cb8f9a219c08f809b10e2142c2568009095e36ec2bd88630a52260204dc4ad074e03b432381cf0be60dd45e084d70196138405d832b02d6059404d857d02fe23bc1ac411f81da002410681ce815b02b40dc82c9023e005405682c9039e03b40de8a75023e025c25783a70c8e17cc44b84ad060a142c350858102e610ac5548bed0ae105ce5fe83ed0fcd047e004811d01da073c60481b4815b073c0768009037a04742f98419015a0dc41628b4f061209341b982c905a210642458b29180605cc0cb8c550db9041e0e0811f0012073c07685f30c5e1614516864f020e193208fc1bf023a219443d8867038203b40e785f3023e21840408015120e218c2c4832b018e078c26280cb06f60cdc3b980ed0012)))) (q (q (q (ReplayFast.packedGroup 6 0x15ea065c137016a0b84065827105920d22065c137016a0b846788c39026e02d4170831d00d2017c50a81e904ce180a05ac4b3098610a4393850102b501562de801b00aa361c0a883130c1a12546a682e080ab006c1a688670f9a054402a88711b0e0ac430686ad092a0b842fb860316a22c6c2e6826d04d205ec17584df09e20d4436e40558a7608940ab81128037006c00a801b00aa03f466d801509ce01a40a782e10bee1b6c2e682f118860c4c07f80b50d16032a0a7cccb05e22ddc03e40fd826e006a02ac1e50562025c031806d0962037c5ec814f00aa0494095869b131203f466b81e7057d0796109840e83a701a4135401b8b7a006c0a881d303ca0b44180880683cb006c0a881d30602218a0e9cd8701670c7405983571996150a00dc01b031106ae34581798d221a6404e8ba281b7018c240868d00c6120440686970d2611244c481d302f2036c5d1401b9b0e16f4005815703560c4c168801b044a301c35686b30166201a0d5c15700d201b403188030226089428b8109158e02740e0820f0bae057417089890f96044414f842702c9002e0ab806904f609940cc81ff03561d641b681e50d16002a112c15700da018c1128481023e2622157c36f039509762fb80dc81531a1c14f825d01510ab6046808f01b221d2155c12901cd08ce256808f063e238c6bf84ff02fd088e256808d011e144c19586f882e7026c0b941af826e361a097c08d011e0cac467808d011e0cac11986f9025e2b1a065c05f009a0b8420585f710e6139c3ea855d0db6334459a80bb06de310c355812111d60b941a980cb05d217640d78222819707cc05380cb0246187425c40ff86a623bc07f84670a9102f62fb80bc854f08cc2a942a5869a11e2151c31d0d5a33442fb8ccb10f1051607f854d028a060a14cc2f1064e28ec011417382e62ea4122424180c614642d040e38a320cb41204085810a220a01dc0cd01c600ea04ac13507b5021604288e4806702541704007895e037c29d820b0065000e0038002830f061c00142958826000a115c22b00050a4e2cf80028523242c0014237846e000a04cc099000505e60bc800284b30964001414b8296000a00ec2d300050026004801c851f36fc001428d88ea000a142c36300050a06250800284f314b400142738abe000a132c379000509862378002826f04dc001425d883a000a12bc38d00050956004838283a7074c00142538842000a126c2950005054e0a9800284830d3c001423b98fe000a050c0a10005016e02d800283eb07d400140f181e2000a00bc0170005055e0ab8002817302e400142358012094a119c2bb000502360468002842308440014231801224ca117c2d9000508961398002843f002432e40ab8156000a10ccc7b0005085633c8002842708ec001420f946e000a106c6cf0005007e004801e8417127c00142099866000a103cc45000508166c480028407113c00141f3867a000a0f8c6cd000507b61cc800280a3014400141eb8882000a0f1c4390005076650f800283af343c00141d1879a000a0e7caa10005073656580028397293400141c99466000a0e3c9e30005070e4fe800280e701cc00141c1946a000a0dfc1cb000506f65dd8002836f279400141ad997a000a08ac115000506ae4e3800283372a74001419998de000a0cbcbdb0005064e0048a06831f1eac001417f968e000a0bec009170905ce197800282d7286c001416591a6000a0b1c84d0005057651e8002828f0fe4001413d87aa000a09ac6090005048e0e48002823f074400141078b82000a06dc3d10005036630d800281a70e3c00140d18b56000a066c3950005032e2d68002815316d400140a78b62000a04ec58f0005026e1d48002812b170c00140938c1e000a047c69f000501b61c4800280d3171400140638d46000a01dc0030d460a02019c003095e1a8c06f83270a7605944b2806d073626442bc4029913633c4463400d8bee0c5c51440098b2a000e08e8003116a002400680151015003608e800305a2219a004c11d0006220c16488668007000c0318009008a025c00482c900510026031800d0012026c01982b100d2219401d86d1011e226c0da8c8705f6231c4d0810680770034004803b098229f451d4069806600540314033806601a42b3408f8d42003404d80a7001101a60198063001a00240e7809b059209ec06688970d42032c17083c71816075c1ce8c5d036610944cc80d908960dbc5ec823116b900ce4328009001a026c43082b304f6023c43d86a105aa01a400482e10c5e018c00682b310e6129c22387cd0076026c0e78095074e2eac60c85c901a6149c2f080930065023e0318873001a00240e7803b09de023c05482e0811f191c01d800d09de002435684a7088e026c13d81cf0b9a2bb42f085e90bf60bc4181808f0a4e0e9c0498033051a243c044812306a9024e10a81c70479023e0e785850f9a0034004886b013a0e8c39f8a5880c7023c04980631a21029e238854504b9018e0e7803b001a026c00482d1019a207c04080bf00c60e2c35480a705c1033600680090c4200ea049cb05011f000c4388865001a026c0048803011e0b54088806905c1023e006809b0076002443d84ef01262bb2034c729063500ee001803b008a003404d800901a2023c167808f01b6002401d84c10d5a0334158800d039e) (ReplayFast.packedGroup 6 0x135c01d405180c609940f5814701360a3406680610a0e341a021c03305c20a1c104800310d6321c43983210f9601440ae86990e8900de01b8d8700b2010c1f4405d80060b84019872901260a44143866f07de027a021c003008618bc02e80670592221c44187d108320bd403640678086191c001824105922d7202ec08d04ae038c16a82c704f6099405c8115047a01d43ef80f08087023400182e100661ca4049804280b3000c438886110d604cc02c806700b901b660c8651107617e42f3826d16521b740c28c0280cf1f3443380658c5e0bd420c8c190ca220ec2fc85e704da03843a0405d888e129c0e48241011a000c10b825705aa054c163827b04ca03b405c816b00ea11dc4874059811a000c0be82e100661ca4021c28705b6027c1474037806e103a01ec26505c200cc0b94037807a00dc3108cda807b00dc01e86470a8603746dc88dc807b361c01b849300c6000c10b834d007a156416488830fa23714152887f191a0bc457684d709b613ac0ba8071186a168419b86dd111e1e3420d8041873e095201ec03301be018c09f8447094e16842c9847f01da04940a581b701f6048c67d4037800621ec430886b006e191c317841918e230642a1865110c617dc13382d706b900de356813310f2087c1438d87043200dc2778a3b0b9a0bc418b85e104ca094c122814700b201d201bc4a7021e111c001886b0f9a219c031834d01be16842c9847f025633fc26b8517158e0dbc02482471b86172c1d88ac1067100be01780e6800700f400a800280171ae43178b510a52115c01b40038082010c01e800b0006088a02ac23310c231c44314041807a005401e804100160174045844500d236ec02a81e5019e0b2443f81311a5a06cc447811918c10156005805d088a36ec02f806900aa022c046808f10e2218443184e900ce019437a806d02720ccc4ec83ef021901b63458431035a090c4394067852e05b419f816f0186074a032c7cd10ce17840bf84bd006a25fa02ec05d026e0154317800b011e01a40f2806505920c4469680cf091a267410a84ab06de16e41ce801a80cb017c034862f00160234099886109562eac431831f1b76019423486eb066607cc26682a105d10196005831f00be01a4046808f03a21bf43f28145142223bc2088c6101a2043202ec00b065604dc02a862f011a023c1d3806900be28540f4826703ca250c17a864f0ca217842f385f908221bf4206810d09ae1e441b7855d08ba0e845fb405599c2041c00580930c010106109803d801601040468d87038a002c020812d008601546c38223004a12b407a808d011e18bc09d894300ae0b4404089070f9a218c178803d06a22cec5ad83450dba062c136806502aa193a02bcb7505e501560098bae8087002c25682ad011a023c10884870a16025428e4041801601040338043001601040858445011a06346c384ed0a52159427480d48087002c0208057088a02346c385d304c20ed2020c04300da0d346c382b1010614bc02a82fb16a219c435a86b700822f9c0ca8a2f02ee08e4175840119dd0156005805500da010c0418385004a04ec2748ab6808701b46c382b100160cac02e834d00e618bc0ca82f502a2020c29782fb008634d45178bc5008209440bb834b0d6a0d7c3e78782810702c44394073865602340478dc9046101b66c3800b0d5202fc0888d8700161aa405f82d100d20b84143820903320c843e5405d80161ca4106405780da002c083801080ab01b4005806900220b8402a8d8701020444056405584c201a40368073094a140c28a836900b90046046808f0e52024c16d82070c0a06aa005c00b0b7a002c008401b80d20dda005c00b0036084c00a8003896601a402f834700060aaa026c4f50d5a2c6c5a885cd02f617942fa80c71ae20cc2016c2630a0d00460058011096e006c3098d86802300b435680110036013400d8055062a0c5c04181ae80ab1ab401686d6809b1b5c18a880310e635c4438402d8022006c27a8188802302ac023800b003600b402a800b0a1212dc243821100da006c0348157039a0eec02b856d1312135411d80e5002217540e0402d80160964170821100361ab402a84d70a1200b40264055890e018c126820b0d2e112c02a40ab8016121c12c82110036111c04c80ab00e6135c1708755009902ae24384470132084425b85db03de10c40c0836880ab02ac072404d80c62b1c04e81c100d20a4c685813c801701342ee800a809b002c00a800b0426006c02a804d10c2223c461888c809b006c0058137062e017c03484ef00aa032c56d82e107460a1c22880b5009a1f7c0f4868f0d1206a450e822705dd032e164813280ab002c2ee800b003613bc034805f026e0c5c02a8431016a2b6c17040b5802a013414384510352147c0f4405581ee04da005c5bd003601540058189016a032c40140b589de0b440128ab710e5002e00d84ef1b0e002c18b8adb016a0b8207bc317147502d60058317147601f202ac5bd00aa361c00d8189016a032e18a8a7f103102d640180c701060c5c40c408380d209ec13281bb03321d640ee87ca80ab361c00d827300e601b4034832101ca065c02b819900a20fec07b8287086d006e00d85dd00a9006e00d8055002a02d417081370bee12cc1a681e501962184189808300d2017c09481cf18c223bc51484cf096e)) (q (ReplayFast.packedGroup 6 0xedc219400b8c8e00cc031809b03da07ac132827f03c6034c1468667086601fc283400395fe0006005801500220004005801f030e003432384b70006085c3c2835b11de09d426782e309aa07843148b37168612bc04e83cf087a13f433f81d903f205ac64a812101d215641648a57111d007e00880010016007c006887b096e0ab404680030c8e1e140b4835b086a21cc4778275099e135427e81e10afa2d0c34584af09ae009c43881f9087605840b5401f802200041b0800d896e2584170400b9b0e0004008860c800f2f5401b40018022001c00580010922005400680150c5e000c4a1801f095a255c1cf8c2114ae34145e783350b7e163415a81df06b61dc413384150819007e31788fb112e0e7c52b8bcf056a16fa006c87b10c208cc43186b9068207da000c011000e002c24880011b7233c4301886304ce0d4c006831c800303d40118025020a0c1c00a86ad0c5e043c0018b510a6a14dc205894305e20c9c16b8c1d19e635b419b878d0e961d8400f82c9110e0e7c52b804b000203ca012c87b00762c7a011c2e10506026c393803303da00d400a826500560a0421781ff00ea08fa005c007007a002c6c3800317aa1582005c62f000621ac4018a5701de2f5443040078022009401e80230086001c2548db9002a336c164808f011a12b403582ad1b762d0443f813500161bd4133846a800f041400a8007062a03d402640378d5a18bc1f98b51184e30746798036809b1ab4317870716362bb40bd84e309ee021429c8c1d0f61001e0828647000e00541ec4023804a02c401e802500220134011800d0371008e1118db900450136026801101ea009402a80230d5a0c5436b84f505150156026801101ea00f401280230022000c10b83150d5a111c25180630c5e1c1c36b852909ae126410d8767015e0392026c011004a0c9c07a800304f60134011827b069a0674145404d842e018c25184470a7602643b38067037e0f6c29f830d19ca1a2408040438592123201ec2e10022125201bc17b08c100960088491007a010c012801500aa00da012c62f10e6219c0088803006e08cc43186b9009a21c40128b1b0e0e05ec1a88b6d16c2015c3d8404d811a023c251850b0a3a111c3b3847d02fe031407240378f9a00dc43d4043802200f4439849101ea21ec3568043163600ee00a8861068200ea021c01101ea21ec3568003042e200c5a8804d0a5221c42518ce51b0d00f624887cd044621ec0a880378bee1ab43018b1b16a21734134826d02f612fc1c9833a806b1c9c06e4011806a005401a8011007a00dc08582cb031a0234222842709fa14a40018117180621aa01ec035006e005401e804304b62cd430a8aa715bd010e01e8037006a0054059815105a2207c6788806806b004402180eb088a00dc02e8061011636ec03682c910fe0d4400188cd088a01644478d2d073e019401a8abf0191019620c844500b2223c1cf803504a901860088117008501760088043088a00dc6dd886310c203ac1a8800310d61064222812f0f9a016443983d318220e7c00c8abf006a08d427480c103b500d620c83e3006a194a02cc44502320d6a021c037007a361c0878003069a01b403b805102a2336c16485f719e221fc0218ad480a3233420c825b062a13bc01f8c1d18522a9404385690ce2061436e8c4b182900f601b887b000621ac01e85f719e22cd40ac8ad48087099c1fb403d82a213bc291803b8c2a218a01bc037002a00ec6704037806e372401dc01100f900de008807d10f1009e04781d907ea081a008c027002218bc4a18037007600f403680398c5e0bd420c8c190072194441d85f90bce09b43a086dd165205c4601403d869a054c26b806d0c5e106433a80390ca215a429980910e8e092412583e68077009c008803d006f18bc4a180030f9a21ac088880305ba019400a88608023009c01d8011004e00dc01ec0031b0e01cc0b34037811a023c43c823102fa1ca41958037100600ee00a805c806f3674208828e804f00440018027006e18bc4a1803b007a1fdc47d801500ca225a01ec6ad0bee334201dc0370c5e00444a186470a8600ec02880dc807718bc17a8003069a21ec43586ad174a0fcc2688419081a19444f7877b049602441374037804e004401e8015007600dc66d403d8022009c00a845500060b84019828704ca07ac04d81ff175208fa01dc87b09ce2bb401d8301062e0a8c43140278022009c3238543008600f405e8022807b009c323854300b2010a013c011007a009c011803789ce2c02013c01108aa000c1708033050e09940f58037028e07fc01382d700c201bc1cb403d9b0e004443d84e715da00f418b83010166218a01ec011007721ec2738aed05e2115401bc00305c20a1c01e4011806e0ac400880970312004601b8015007600dc008807100e7321c05886a905a202fa038c00302cd00464018111000621ac04682e1006605f43948291050e00443338605052a18a4354846c80db000c2ac406780c60eca01dc037002a019c01d818880cf000c01b80150c8e18bc2a1894305ea010c028805902ce15d420c8c1904d209b401c85f70bf2179c59484fb0ce9016614c835680a3188412d4043800621ec435880308323064127825c8077000c01b801505c200cc14383910412010c0288167190e0b4440f88170c420c4c1908aed0f86) (ReplayFast.packedGroup 5 0x672008c0030002087400a8011011e0234049811d10ca07d420386f702be039c01780310066029a008c11d0021005e0008190802300040038003003e002c00c88c910ca15cc00a821d0066004400b842301ae1f7427a802f0062086457680a710a2097c33086108033000400388c910ca005405d821d001600442118818802b0474000800b043a000400f8033002e1f74029821911162142008c01f006609fc0f5801700560d9a005c0011579001e00180010089000e08e801f0002001c013801f0002000c257850b0702075c3ee8123040a018c0d281fd038606c42f68afe800f007c00080270002007c00184af10ca018c01088c9004a22d40058abd0bda01fc00880070342013c0e48c728023000400f8003095e2af42f6886500c60084464821d0066005c13b82190fba31cc4b28afd0341002e00f80010006018c0d284af0b4a14ec2c8869b0896075c0e18367024606c42f68abc8007047400f8001000600740318455116a219401288c908320234008803903f60b2455e839f18220f4c00581a7084e2afc19a836f003208d4091811f10660f744c48c7302f21a72008c00104ca2cac005c01f0002009420c801d1192115444081b5034e0e7c60883d3157e0cd41b78019046a20cc0e582bc80070474000801f0016087400e8865004a23240fa8407042600cc00a8193000614540a480790c5225e2005c001043a0474000801d10ca2324203800b0021007600e811d003e0004013c8650592069c440401d803e0074031802d004e0c4c59a8adb183a00fc61484d70b4204740008455116a009446086590f1200d2016c01d023a00b201ac419008100b6000801f0da21f6443280250426014400080250832099443288b50da211540168c1d007e30a432c81fb0f120102016c00105e22eb401688c1194a0f4c30f836f01b6145c0848203152a02740b1402d803e00040318447094e369423f81c90b26145c0f88a95016e01ea00ec001003e087400e8027059204744408017150d009e0008386804b000400f82131171007608e8001004a0b8443280330002007c10988b9004e23041cf82c91102005c0a1889b0906254426b85e1003a08bc1b780f91a2a0eb2013c001003e121417c402580020b843688541023a000400f86ad00c62194109800b11720c4c5768aa509ae168446082b30a5e265c4404023821e007e08e80011af500760008063037a075405340158002231c0468b690126063c3028aff09a6109c14a846308e6072c311801d03460882008c00101360234001818f0c0a109c2698295013a08ac0548164801b191c019809b03d609fc0f6866707da141c016807f0402))) (q (q (ReplayFast.packedGroup 4 0x191c2a282fb1ab20004153805a801700040038009011a023c432800504ae002c11b80cf03f62af400688b917aa0a7431286f4801b09e400f400b8002001c132800904ae0234047886503f634b419686fd09ae154c157855c8013007c0008865000a191c46480090846002c00681fb157a09e445c8143005100366dc80048017001c2738ada8013000c00f8001000e0014464857310ca22d40048017001607ec55e827911720e7c4168c1d0205002e000801f000e002400288c910ca07ec55e8bd5033d002600088c9001600040038865000a139c241889b116a07ec55e8ab702860aa4004400b800e007c0008005119231e41874005803e004400580f9053e0b0400f8001001601e4242801101f2001400a808f011a08740498013023a219420386f703ea003c64388b900be0a24006814d136a02240a08183098e143a006c0010236007a002c001002a023c10e811d10ca101c008800f000a11c4046808f045a024c009803303d6099413f81ed051a2764333827d001a119403a8228802b04740018001003e232443285730022029410e8019002e002c07c829f00f2121402380a3117200541608001000e008c1cf82b1119222d44cb853715ae30343ce4019800e000400f88c910ca004410e800b01f20a7c00a842316ee0b0200ac00704fe) (ReplayFast.packedGroup 2 0x22e45ea829d084e0ab437a8599026a2a52007c01f000201a402f8347038e035a006c003000e007c000800910ca001432381fb157a12146968047001a109c00788b9096a0e7c20c8ad7075e03a402489c301ae049a007c01f00d2017c0e3800f03e6066c05080d9086d003e000801f01ae2be43ee400d8002)) (q (ReplayFast.packedGroup 1 0x121400780cf00220a742138285055a16640a6817905361a7422983e48023000400f8007090a011c5ea88b909661e6400d400f800202340478513001e) (ReplayFast.packedGroup 0 0x23a001c000800310ca0014004808f011a002c00681fb157a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479494 : (runProg 6 (evenMask 217) (s2479494,get4 s2479494 0) p2479494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h51 h52 h58 h59 h60 h64 h80 h84 h90 h95
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479494 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3941,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u84 Z1019 84),(R u37 (R u7 Z1962 7) 37),Z2773⟩,⟨⟨(R u71 Z327 71),Z4035,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1222,Z2168,(R u121 Z2931 121)⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,Z1509,Z2359,Z3211⟩,⟨(R u71 Z749 71),Z1735,(R Z2487 u80 80),Z3604⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3959,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1070 u69 69),Z2034,Z2799⟩,⟨⟨(R u71 Z370 71),Z4053,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1279 121),Z2222,(R u121 Z2978 121)⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4138,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,Z1534,Z2378,Z3298⟩,⟨(R u65 Z840 65),Z1787,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3978,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1126,(R u57 Z2076 57),(R Z2853 u115 115)⟩,⟨⟨Z447,Z4071,Z447,Z447⟩,(R (R Z1390 u92 92) u95 95),(R u37 Z2290 37),(R u121 Z3136 121)⟩,⟨⟨Z637,Z4167,Z637,Z637⟩,Z1566,Z2411,Z3324⟩,⟨Z884,Z1868,Z2685,Z3895⟩⟩,⟨⟨⟨Z189,(R Z4017 u90 90),Z189,Z189⟩,(R u71 Z1171 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2901⟩,⟨⟨Z481,Z4092,Z481,Z481⟩,Z1481,Z2336,Z3188⟩,⟨(R Z699 u80 80),(R u37 (R u1 Z1672 1) 37),Z2444,Z3425⟩,⟨(R u84 Z944 84),(R u37 Z1907 37),Z2753,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z2784⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4039,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1227 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨Z540,Z4119,Z540,Z540⟩,Z1513,Z2366,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z768,Z1752,(R u57 Z2497 57),Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3964,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1075 u69 69),Z2054,Z2806⟩,⟨⟨(R u1 Z396 1),Z4057,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u28 Z1300 28),Z2256,(R u121 Z3041 121)⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4143,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,Z1541,Z2382,Z3305⟩,⟨(R u65 Z849 65),Z1819,Z2578,Z3703⟩⟩,⟨⟨⟨Z141,Z4001,Z141,Z141⟩,(R u7 Z1135 7),(R u121 Z2096 121),Z2862⟩,⟨⟨Z456,Z4077,Z456,Z456⟩,(R u60 (R u28 Z1398 28) 60),(R u101 Z2307 101),(R u121 Z3143 121)⟩,⟨(R Z647 u69 69),Z1572,Z2418,Z3352⟩,⟨(R u84 Z894 84),(R u101 Z1889 101),(R (R Z2694 u115 115) u124 124),Z3901⟩⟩,⟨⟨⟨Z284,(R Z4021 u90 90),Z284,Z284⟩,Z1186,Z2145,Z2908⟩,⟨⟨Z493,Z4101,Z493,Z493⟩,(R Z1496 u95 95),Z2342,Z3197⟩,⟨Z703,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3488⟩,⟨(R Z969 u115 115),(R u37 Z1913 37),Z2758,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1050,Z2011,Z2791⟩,⟨⟨(R u7 Z342 7),Z4043,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1242 57),Z2207,(R u121 Z2939 121)⟩,⟨⟨(R u28 Z552 28),Z4128,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1517,Z2370,(R Z3259 u95 95)⟩,⟨Z774,Z1756,(R u121 Z2523 121),Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3968,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1089,Z2058,(R u51 Z2813 51)⟩,⟨⟨(R u65 Z418 65),Z4063,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1341,Z2264,(R u57 Z3111 57)⟩,⟨⟨Z605,Z4149,Z605,Z605⟩,(R Z1549 u90 90),Z2389,(R Z3313 u124 124)⟩,⟨Z859,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2590,Z3754⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4007,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1146 7),(R u121 Z2109 121),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z460,Z4083,Z460,Z460⟩,(R u60 (R u28 Z1410 28) 60),(R u101 Z2317 101),Z3158⟩,⟨Z668,Z1647,Z2427,Z3384⟩,⟨(R u84 Z906 84),(R u101 Z1895 101),(R u37 Z2712 37),Z3905⟩⟩,⟨⟨⟨Z290,(R Z4025 u90 90),Z290,Z290⟩,(R u84 Z1209 84),Z2154,(R u57 Z2923 57)⟩,⟨⟨Z506,Z4105,Z506,Z506⟩,Z1500,Z2346,Z3203⟩,⟨(R u7 Z713 7),Z1723,Z2473,Z3500⟩,⟨(R u84 Z1002 84),(R u101 Z1934 101),Z2765,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3953,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1058,Z2028,Z2795⟩,⟨⟨(R u71 Z363 71),Z4049,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1251 57),Z2218,(R u121 Z2943 121)⟩,⟨⟨Z574,Z4132,Z574,Z574⟩,Z1521,Z2374,(R Z3263 u95 95)⟩,⟨Z811,Z1761,Z2551,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3972,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1107,Z2064,Z2830⟩,⟨⟨Z436,Z4067,Z436,Z436⟩,Z1381,(R Z2274 u124 124),(R u57 Z3118 57)⟩,⟨⟨Z628,Z4156,Z628,Z628⟩,Z1560,Z2404,Z3318⟩,⟨Z873,Z1861,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4011,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1158 71),Z2126,Z2889⟩,⟨⟨Z470,Z4088,Z470,Z470⟩,(R Z1469 u157 157),Z2330,(R (R Z3183 u58 58) u190 190)⟩,⟨Z685,(R (R Z1656 u80 80) u95 95),Z2433,Z3390⟩,⟨(R u51 Z930 51),(R u101 Z1901 101),(R u101 Z2736 101),Z3909⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4030 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1217,Z2164,(R u57 Z2927 57)⟩,⟨⟨Z522,Z4110,Z522,Z522⟩,Z1505,Z2353,Z3207⟩,⟨(R u7 Z723 7),Z1728,(R Z2483 u80 80),Z3545⟩,⟨(R u84 Z1009 84),(R u101 Z1938 101),Z2769,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3942 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u84 Z1020 84) u92 92),(R u37 (R u7 Z1971 7) 37),Z2780⟩,⟨⟨(R u71 Z328 71),Z4036,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1223,Z2169,(R u121 Z2932 121)⟩,⟨⟨Z531,Z4116,Z531,Z531⟩,Z1510,Z2361,Z3225⟩,⟨(R (R Z754 u80 80) u95 95),Z1737,Z2488,Z3608⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3961,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1072 u69 69),Z2048,Z2800⟩,⟨⟨(R Z386 u80 80),Z4054,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u121 Z1280 121),Z2250,(R u121 Z2980 121)⟩,⟨⟨(R Z594 u80 80),Z4139,(R Z594 u80 80),(R Z594 u80 80)⟩,Z1535,Z2379,Z3299⟩,⟨(R u65 Z843 65),(R Z1814 u115 115),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3979,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1127,(R u57 Z2080 57),(R Z2855 u115 115)⟩,⟨⟨Z450,Z4072,Z450,Z450⟩,(R Z1391 u92 92),(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨Z638,Z1568,Z2412,Z3325⟩,⟨(R Z885 u20 20),Z1869,(R u84 Z2686 84),Z3896⟩⟩,⟨⟨⟨Z247,(R Z4018 u90 90),Z247,Z247⟩,(R u71 Z1174 71),(R (R Z2142 u58 58) u170 170),Z2902⟩,⟨⟨Z484,Z4096,Z484,Z484⟩,Z1490,Z2339,Z3192⟩,⟨(R Z700 u80 80),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3430⟩,⟨(R u84 Z945 84),(R u37 Z1908 37),Z2754,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R u101 (R u71 Z1997 71) 101),Z2786⟩,⟨⟨Z334,Z4040,Z334,Z334⟩,Z1228,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,Z1514,Z2367,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z769,Z1753,(R u57 (R u51 Z2499 51) 57),Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3965,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,Z2055,(R u51 Z2807 51)⟩,⟨⟨(R u1 Z398 1),Z4058,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1302 28),Z2258,Z3105⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4145,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,Z1542,Z2383,Z3306⟩,⟨(R u65 Z851 65),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2586,Z3742⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4002,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1137 7),(R u121 Z2100 121),Z2869⟩,⟨⟨Z457,Z4078,Z457,Z457⟩,(R u60 (R u28 Z1401 28) 60),(R u101 Z2310 101),(R u121 Z3144 121)⟩,⟨(R Z651 u69 69),Z1574,Z2420,Z3353⟩,⟨Z897,(R u101 Z1890 101),Z2700,Z3902⟩⟩,⟨⟨⟨Z285,(R Z4022 u90 90),Z285,Z285⟩,Z1197,Z2147,Z2909⟩,⟨⟨Z497,Z4102,Z497,Z497⟩,(R Z1497 u95 95),Z2343,Z3198⟩,⟨(R Z704 u80 80),(R u101 (R u65 Z1703 65) 101),Z2462,Z3495⟩,⟨(R u84 Z997 84),(R Z1931 u166 166),Z2760,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3950,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1051,Z2022,Z2792⟩,⟨⟨(R u7 Z343 7),Z4044,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1244 57),Z2213,(R u121 Z2940 121)⟩,⟨⟨(R u28 Z558 28),Z4129,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1518,Z2371,(R Z3260 u95 95)⟩,⟨Z776,Z1757,(R u121 Z2532 121),Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3969,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1091,Z2059,Z2815⟩,⟨⟨(R u65 Z421 65),Z4064,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u28 Z1347 28),Z2267,(R u57 Z3112 57)⟩,⟨⟨Z609,Z4151,Z609,Z609⟩,(R Z1551 u90 90),Z2392,(R Z3315 u124 124)⟩,⟨Z864,Z1852,Z2591,Z3756⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4008,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u7 Z1148 7),Z2112,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z461,Z4084,Z461,Z461⟩,(R u60 (R u28 Z1413 28) 60),(R u101 Z2320 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z677 u142 142),(R (R (R Z1653 u80 80) u92 92) u95 95),Z2429,Z3385⟩,⟨Z909,(R u101 Z1896 101),(R Z2722 u181 181),Z3906⟩⟩,⟨⟨⟨Z293,(R Z4026 u90 90),Z293,Z293⟩,Z1210,Z2156,(R u57 Z2924 57)⟩,⟨⟨Z514,Z4106,Z514,Z514⟩,Z1501,Z2347,Z3204⟩,⟨(R u7 Z714 7),Z1724,Z2475,Z3501⟩,⟨(R u84 Z1003 84),(R u101 Z1935 101),Z2766,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3954,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1060,Z2029,Z2796⟩,⟨⟨(R u71 Z364 71),Z4050,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1274 121),Z2219,(R u121 Z2944 121)⟩,⟨⟨Z576,Z4133,Z576,Z576⟩,Z1528,Z2375,Z3292⟩,⟨(R u1 Z814 1),Z1763,Z2560,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3973,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1123,(R u57 Z2067 57),Z2834⟩,⟨⟨Z440,Z4068,Z440,Z440⟩,Z1387,(R Z2275 u124 124),(R u57 Z3123 57)⟩,⟨⟨Z629,Z4157,Z629,Z629⟩,Z1562,Z2406,Z3319⟩,⟨Z881,Z1865,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨Z185,Z4013,Z185,Z185⟩,(R u71 Z1161 71),Z2135,Z2892⟩,⟨⟨Z473,Z4089,Z473,Z473⟩,(R Z1470 u157 157),Z2332,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z688,(R (R (R Z1657 u80 80) u92 92) u95 95),Z2434,Z3413⟩,⟨(R u51 Z932 51),(R u101 (R Z1904 u69 69) 101),(R u101 Z2740 101),Z3910⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4032 u90 90),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1219 84),Z2165,(R u57 Z2928 57)⟩,⟨⟨Z523,Z4112,Z523,Z523⟩,Z1506,Z2354,Z3208⟩,⟨(R u7 Z725 7),Z1729,(R Z2484 u80 80),Z3546⟩,⟨(R u84 Z1015 84),(R u101 Z1939 101),Z2770,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1973 7) 37),Z2781⟩,⟨⟨(R u71 Z330 71),Z4037,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1225 84),Z2170,(R u121 Z2933 121)⟩,⟨⟨Z535,Z4117,Z535,Z535⟩,Z1511,Z2362,Z3231⟩,⟨Z762,Z1749,(R u57 (R u51 Z2490 51) 57),Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3962 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1073 u69 69),Z2050,Z2802⟩,⟨⟨Z387,Z4055,Z387,Z387⟩,(R u28 Z1290 28),Z2251,(R u121 Z3037 121)⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4140,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,Z1536,Z2380,Z3300⟩,⟨(R u65 Z845 65),(R Z1817 u115 115),Z2568,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3999 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1128,Z2086,(R Z2858 u115 115)⟩,⟨⟨Z452,Z4073,Z452,Z452⟩,(R (R Z1392 u92 92) u95 95),(R Z2299 u173 173),(R u121 Z3138 121)⟩,⟨Z641,Z1569,Z2414,Z3327⟩,⟨(R Z887 u20 20),Z1870,(R u84 Z2689 84),Z3897⟩⟩,⟨⟨⟨Z261,(R Z4019 u90 90),Z261,Z261⟩,(R Z1177 u95 95),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2906⟩,⟨⟨(R Z487 u90 90),Z4099,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1494 u95 95),Z2340,Z3193⟩,⟨(R Z701 u80 80),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3449⟩,⟨(R u84 Z948 84),(R u37 Z1910 37),Z2755,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u101 (R u71 Z1999 71) 101),Z2788⟩,⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,Z1515,Z2368,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z771,Z1754,(R u57 (R u51 Z2503 51) 57),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1083,Z2056,Z2808⟩,⟨⟨(R u1 Z401 1),Z4059,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1305,Z2260,(R u57 Z3106 57)⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,Z1546,Z2385,Z3310⟩,⟨(R u65 Z853 65),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2588,Z3746⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4004,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1139 7),(R u121 Z2102 121),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z458,Z4079,Z458,Z458⟩,(R u60 (R u28 Z1404 28) 60),(R u101 Z2311 101),(R u121 Z3149 121)⟩,⟨Z652,Z1606,Z2421,Z3359⟩,⟨(R u84 Z902 84),(R u101 Z1891 101),(R u37 Z2703 37),(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z287,(R Z4023 u90 90),Z287,Z287⟩,Z1198,Z2148,Z2910⟩,⟨⟨Z500,Z4103,Z500,Z500⟩,Z1498,Z2344,Z3199⟩,⟨Z705,(R u101 (R u65 Z1704 65) 101),Z2463,Z3496⟩,⟨(R u84 Z999 84),(R u101 Z1932 101),Z2762,Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1054,Z2023,Z2793⟩,⟨⟨(R u7 Z344 7),Z4046,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1245 57),Z2214,(R u121 Z2941 121)⟩,⟨⟨(R u28 Z563 28),Z4130,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1519,Z2372,(R Z3261 u95 95)⟩,⟨Z778,Z1758,Z2541,Z3649⟩⟩,⟨⟨⟨Z87,Z3970,Z87,Z87⟩,(R Z1102 u150 150),Z2060,(R u51 Z2817 51)⟩,⟨⟨(R u65 Z424 65),Z4065,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1358,(R Z2270 u124 124),(R u57 Z3116 57)⟩,⟨⟨(R Z621 u5 5),Z4152,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1552 u90 90),Z2394,(R Z3316 u124 124)⟩,⟨Z869,Z1856,Z2592,Z3757⟩⟩,⟨⟨⟨Z182,Z4009,Z182,Z182⟩,(R u7 Z1149 7),Z2117,Z2886⟩,⟨⟨Z462,Z4086,Z462,Z462⟩,(R u28 (R Z1415 u20 20) 28),Z2325,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z678 u142 142),(R (R Z1654 u92 92) u95 95),Z2430,Z3386⟩,⟨(R Z915 u90 90),(R u101 Z1898 101),(R u101 Z2729 101),Z3907⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4027 u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1213 84),Z2158,(R u57 Z2925 57)⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,Z1503,Z2348,Z3205⟩,⟨(R u7 Z720 7),Z1726,Z2478,Z3505⟩,⟨(R u84 Z1006 84),(R u101 Z1936 101),Z2767,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3956,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1062,Z2031,Z2797⟩,⟨⟨(R u71 Z366 71),Z4051,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1276 121),Z2220,(R u121 Z2945 121)⟩,⟨⟨Z581,Z4134,Z581,Z581⟩,Z1529,Z2376,Z3293⟩,⟨(R u1 Z821 1),Z1765,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3974,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1124,(R u57 Z2070 57),Z2841⟩,⟨⟨Z441,Z4069,Z441,Z441⟩,(R (R Z1388 u92 92) u95 95),Z2276,(R u57 Z3124 57)⟩,⟨⟨Z631,Z4163,Z631,Z631⟩,Z1563,Z2408,Z3321⟩,⟨Z882,Z1866,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4015,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1165 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2896⟩,⟨⟨Z477,Z4090,Z477,Z477⟩,(R Z1472 u157 157),Z2333,Z3186⟩,⟨Z696,(R (R Z1658 u80 80) u92 92),Z2435,Z3415⟩,⟨(R u51 Z935 51),Z1905,(R u101 Z2742 101),Z3912⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4033 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1220 84),Z2166,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z525,Z4113,Z525,Z525⟩,Z1507,Z2356,Z3209⟩,⟨(R u71 Z742 71),Z1732,(R Z2485 u80 80),Z3551⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1940 101),Z2771,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1974 7) 37),Z2783⟩,⟨⟨(R u71 Z332 71),Z4038,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1226 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨⟨Z538,Z4118,Z538,Z538⟩,Z1512,Z2365,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z765,Z1750,(R u57 Z2493 57),Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3963,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1074 u69 69),Z2051,Z2803⟩,⟨⟨(R u1 Z389 1),Z4056,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1299 28),Z2253,(R u121 Z3038 121)⟩,⟨⟨(R Z596 u92 92),Z4141,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1540,Z2381,Z3304⟩,⟨(R u65 Z847 65),Z1818,Z2577,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4000,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1129,(R u121 Z2093 121),Z2859⟩,⟨⟨Z453,Z4075,Z453,Z453⟩,(R u28 Z1395 28),(R u101 Z2304 101),(R u121 Z3142 121)⟩,⟨Z644,Z1571,Z2415,Z3328⟩,⟨(R u84 Z891 84),(R u37 (R Z1888 u5 5) 37),(R u84 Z2692 84),Z3898⟩⟩,⟨⟨⟨Z267,(R Z4020 u90 90),Z267,Z267⟩,Z1182,Z2144,Z2907⟩,⟨⟨(R Z491 u90 90),Z4100,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1495 u95 95),Z2341,Z3194⟩,⟨(R Z702 u80 80),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3469⟩,⟨Z954,(R u37 Z1911 37),Z2757,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R u101 (R u71 Z2000 71) 101),Z2790⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1239 57),Z2203,(R u121 Z2938 121)⟩,⟨⟨Z546,Z4125,Z546,Z546⟩,Z1516,Z2369,Z3258⟩,⟨Z773,Z1755,(R u121 Z2519 121),Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1087,Z2057,(R u51 Z2811 51)⟩,⟨⟨(R u65 Z415 65),Z4061,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1313 u58 58) u154 154),Z2262,(R u57 Z3110 57)⟩,⟨⟨Z602,Z4147,Z602,Z602⟩,(R Z1547 u90 90),Z2388,(R Z3311 u124 124)⟩,⟨(R u65 Z854 65),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2589,Z3752⟩⟩,⟨⟨⟨Z178,Z4005,Z178,Z178⟩,(R u7 Z1145 7),(R u121 Z2106 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,(R u60 (R u28 Z1407 28) 60),(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨Z659,(R u28 Z1611 28),Z2424,Z3382⟩,⟨(R u84 Z903 84),(R u101 Z1892 101),(R u37 Z2706 37),(R Z3904 u90 90)⟩⟩,⟨⟨⟨Z289,(R Z4024 u90 90),Z289,Z289⟩,(R Z1203 u20 20),Z2150,Z2911⟩,⟨⟨Z503,Z4104,Z503,Z503⟩,(R Z1499 u95 95),Z2345,Z3200⟩,⟨(R u7 Z710 7),Z1712,Z2472,Z3498⟩,⟨(R u84 Z1000 84),(R u101 Z1933 101),Z2764,Z3926⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,Z1056,Z2025,Z2794⟩,⟨⟨(R u71 Z361 71),Z4048,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1248 57),Z2217,(R u121 Z2942 121)⟩,⟨⟨(R (R Z568 u44 44) u140 140),Z4131,(R (R Z568 u44 44) u140 140),(R (R Z568 u44 44) u140 140)⟩,Z1520,Z2373,(R Z3262 u95 95)⟩,⟨Z779,Z1760,Z2548,Z3651⟩⟩,⟨⟨⟨Z88,Z3971,Z88,Z88⟩,Z1105,Z2061,(R u51 Z2824 51)⟩,⟨⟨(R u65 Z431 65),Z4066,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1367 u59 59) u155 155),(R Z2273 u124 124),(R u57 Z3117 57)⟩,⟨⟨Z626,Z4154,Z626,Z626⟩,Z1557,Z2401,Z3317⟩,⟨Z871,Z1857,Z2593,Z3823⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4010,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1151 u151 151),Z2124,Z2888⟩,⟨⟨Z467,Z4087,Z467,Z467⟩,Z1447,Z2329,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z684,(R (R (R Z1655 u80 80) u92 92) u95 95),Z2432,Z3388⟩,⟨Z917,(R u101 Z1899 101),(R u101 Z2734 101),Z3908⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4028 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1215 84),Z2161,(R u57 Z2926 57)⟩,⟨⟨Z520,Z4108,Z520,Z520⟩,Z1504,Z2349,Z3206⟩,⟨(R u7 Z722 7),Z1727,Z2482,Z3506⟩,⟨(R u84 Z1008 84),(R u101 Z1937 101),Z2768,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3958,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1067,Z2033,Z2798⟩,⟨⟨(R u71 Z367 71),Z4052,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1277 121),Z2221,(R u121 Z2977 121)⟩,⟨⟨Z587,Z4136,Z587,Z587⟩,Z1530,Z2377,Z3294⟩,⟨(R u1 Z823 1),(R u51 Z1773 51),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3976,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,(R u57 Z2074 57),Z2847⟩,⟨⟨Z446,Z4070,Z446,Z446⟩,(R (R Z1389 u92 92) u95 95),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨Z635,Z4164,Z635,Z635⟩,Z1565,Z2409,Z3322⟩,⟨Z883,Z1867,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4016,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1167 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2897⟩,⟨⟨Z479,Z4091,Z479,Z479⟩,(R Z1473 u157 157),Z2335,Z3187⟩,⟨Z697,(R u37 (R u1 Z1666 1) 37),Z2437,Z3424⟩,⟨(R Z938 u20 20),(R u37 Z1906 37),Z2748,Z3914⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4034,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1221 84),Z2167,(R u121 Z2930 121)⟩,⟨⟨Z526,Z4114,Z526,Z526⟩,Z1508,Z2358,Z3210⟩,⟨(R u71 Z746 71),Z1734,(R Z2486 u80 80),Z3583⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z1941 101),Z2772,Z3939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479494 ok2479494)
