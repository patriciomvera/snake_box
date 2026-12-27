import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s810031 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1466419) (lf 130307766132963) (lf 1695811)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 909415) (lf 10403094675)) (node (lf 7969822190145161560200) (lf 1958095) (lf 901214) (lf 7969822190145161560200)) (node (lf 6778298373) (lf 14698569883) (lf 98966247473176) (lf 6778298373))) (node (node (lf 13221568645) (lf 12550824099) (lf 128108608413863) (lf 14362001487)) (node (lf 46732801155093) (lf 1613893) (lf 811059) (lf 46732801155093)) (node (lf 6375596059) (lf 14698586323) (lf 3326223) (lf 6375596059)) (node (lf 88859811084653856798556166) (lf 139103322218715) (lf 102265856147496) (lf 88859811084653856798556166))) (node (node (lf 2751537157) (lf 846776247694688404) (lf 7047258153) (lf 138552693194836)) (node (lf 47830433718291) (lf 5436399625) (lf 140754200232120) (lf 47830433718291)) (node (lf 270361) (lf 990910679573217428) (lf 3293535) (lf 270361)) (node (lf 101716168335525) (lf 1008928926708908190) (lf 12080242740) (lf 101716168335525))) (node (node (lf 1695889) (lf 101717107974313) (lf 8389501035) (lf 1695889)) (node (lf 1253401) (lf 6241787981) (lf 8389607532) (lf 1253401)) (node (lf 11208532131) (lf 136903762043093) (lf 1695751) (lf 11208532131)) (node (lf 2885984269) (lf 9445746396616225063072) (lf 123157516910646) (lf 2885984269)))) (node (node (node (lf 1204359) (lf 3557187603) (lf 1062977070778040484) (lf 14362001475)) (node (lf 7748434236364146507923) (lf 12685099188) (lf 131407344681134) (lf 7748434236364146507923)) (node (lf 6107389979) (lf 6510223437) (lf 17249009888) (lf 6107389979)) (node (lf 99517145063557) (lf 6510321755) (lf 13087473688) (lf 99517145063557))) (node (node (lf 188423) (lf 29140413874196) (lf 1044962122311188646) (lf 15302516836)) (node (lf 99516071190675) (lf 6778560517) (lf 2056403) (lf 99516071190675)) (node (lf 12819112095) (lf 8043744303020015894674) (lf 3211559) (lf 12819112095)) (node (lf 100617059377319) (lf 139103322218701) (lf 13892911144) (lf 100617059377319))) (node (node (lf 92918464454789) (lf 3691397142) (lf 136904835915945) (lf 16644751446)) (node (lf 47832446984211) (lf 57179973926920) (lf 1024123) (lf 47832446984211)) (node (lf 794657) (lf 52232641470487) (lf 3219847) (lf 794657)) (node (lf 8560118009301034123428) (lf 53332622934096) (lf 123157382692916) (lf 8560118009301034123428))) (node (node (lf 1695903) (lf 136901614297257) (lf 7315693645) (lf 1695903)) (node (lf 17593863946248) (lf 14027432133) (lf 141304224768221) (lf 17593863946248)) (node (lf 1351717) (lf 136903762043033) (lf 14362001415) (lf 1351717)) (node (lf 7248101388) (lf 6778806307) (lf 138550679928886) (lf 7248101388)))) (node (node (node (lf 1597603) (lf 3959840803) (lf 61029808365607) (lf 15302418532)) (node (lf 46730922074131) (lf 105015844126878) (lf 7382859880) (lf 46730922074131)) (node (lf 6241296397) (lf 663569) (lf 3293443) (lf 6241296397)) (node (lf 1026919682362613922) (lf 68725987057749) (lf 117657945423896) (lf 1026919682362613922))) (node (node (lf 1237127) (lf 103915996995733) (lf 7047274597) (lf 2031823)) (node (lf 117108257235077) (lf 954875284410613892) (lf 1728691) (lf 117108257235077)) (node (lf 14966579355) (lf 50583239802900) (lf 3350935) (lf 14966579355)) (node (lf 6715398561535624495238) (lf 6510338139) (lf 125355600674856) (lf 6715398561535624495238))) (node (node (lf 756683911430455428) (lf 101717107957927) (lf 7449976939) (lf 16644833376)) (node (lf 100615582834835) (lf 1695949) (lf 8255135803) (lf 100615582834835)) (node (lf 123705863954585) (lf 47834259308566) (lf 11275395112) (lf 123705863954585)) (node (lf 1400875) (lf 53332488618016) (lf 138550545711156) (lf 1400875))) (node (node (lf 360305563516633096) (lf 136901614280857) (lf 893005) (lf 360305563516633096)) (node (lf 119307280507029) (lf 1695823) (lf 139104127525053) (lf 119307280507029)) (node (lf 3557105701) (lf 136904298930329) (lf 15301927012) (lf 3557105701)) (node (lf 7449468967) (lf 15772475619) (lf 13893058618) (lf 7449468967)))) (node (node (node (lf 4630814725) (lf 12148170899) (lf 495453140528414758) (lf 16912449603)) (node (lf 3556974613) (lf 1614019) (lf 1007715) (lf 3556974613)) (node (lf 50579279872012) (lf 5839167571) (lf 3211535) (lf 50579279872012)) (node (lf 30239321546787) (lf 6241820749) (lf 16644243480) (lf 30239321546787))) (node (node (lf 22541129293829) (lf 103915996881045) (lf 7047274537) (lf 123159530176596)) (node (lf 954846693886673028) (lf 98531217821735768159698950) (lf 141303956054201) (lf 954846693886673028)) (node (lf 1318945) (lf 121510599237829) (lf 3195211) (lf 1318945)) (node (lf 22542538801160) (lf 6376087639) (lf 100067638165556) (lf 22542538801160))) (node (node (lf 630797) (lf 855785096552530070) (lf 16846282987) (lf 138553766936676)) (node (lf 118209782145171) (lf 1794243) (lf 16846250171) (lf 118209782145171)) (node (lf 1335331) (lf 972895731106496662) (lf 12214919222) (lf 1335331)) (node (lf 10994736881380318601250) (lf 9445746397716005191888) (lf 12214460470) (lf 10994736881380318601250))) (node (node (lf 14027071633) (lf 67074169126954) (lf 139104127590605) (lf 14027071633)) (node (lf 7969714099905612644488) (lf 909391) (lf 1139548160517701820) (lf 7969714099905612644488)) (node (lf 55528894308389) (lf 14967087323) (lf 2031751) (lf 55528894308389)) (node (lf 12819226791) (lf 486445941139456068) (lf 125356808634426) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 3691421747) (lf 130307766132933) (lf 1695939)) (node (lf 10403111059) (lf 9224218816401005428890) (lf 909359) (lf 10403111059)) (node (lf 1269787) (lf 1712209) (lf 141304224751841) (lf 1269787)) (node (lf 55528894275589) (lf 9224371956933029675162) (lf 100065759117336) (lf 55528894275589))) (node (node (lf 11074183301) (lf 12550824083) (lf 127008828350631) (lf 14362992726)) (node (lf 3556941829) (lf 6778626117) (lf 679987) (lf 3556941829)) (node (lf 6375596055) (lf 14295916691) (lf 3211543) (lf 6375596055)) (node (lf 88859811120685952352403462) (lf 139103053766869) (lf 11274838056) (lf 88859811120685952352403462))) (node (node (lf 1677860873) (lf 846777897163456660) (lf 860201) (lf 123159664394326)) (node (lf 30238650343447) (lf 5436383241) (lf 136904768684216) (lf 30238650343447)) (node (lf 6509830169) (lf 972894631594852500) (lf 3318163) (lf 6509830169)) (node (lf 128104447402149) (lf 1004422578034032798) (lf 13893009460) (lf 128104447402149))) (node (node (lf 1302663) (lf 101717107974297) (lf 893035) (lf 1302663)) (node (lf 13745439023113) (lf 6241755205) (lf 8389607516) (lf 13745439023113)) (node (lf 11476967587) (lf 119311441764505) (lf 1695879) (lf 11476967587)) (node (lf 7315218469) (lf 1859683) (lf 125356540198966) (lf 7315218469)))) (node (node (node (lf 1335431) (lf 3959873587) (lf 1044961022799544484) (lf 14362894422)) (node (lf 1220629) (lf 16912982202) (lf 7449976937) (lf 1220629)) (node (lf 120409073868947) (lf 53331750395921) (lf 3195139) (lf 120409073868947)) (node (lf 125906229469349) (lf 6241869909) (lf 10201194520) (lf 125906229469349))) (node (node (lf 319495) (lf 3557064724) (lf 1071984270166769830) (lf 15435874383)) (node (lf 117108257235091) (lf 55531042021381) (lf 2056371) (lf 117108257235091)) (node (lf 14966595743) (lf 1744981) (lf 3227943) (lf 14966595743)) (node (lf 127005875314855) (lf 139103053717709) (lf 116559507521576) (lf 127005875314855))) (node (node (lf 92919001325701) (lf 30239925518358) (lf 136904835899561) (lf 138552827412566)) (node (lf 47832447049751) (lf 57179973910536) (lf 1007723) (lf 47832447049751)) (node (lf 2214797329) (lf 52232641372183) (lf 10200743943) (lf 2214797329)) (node (lf 8560118005452542083208) (lf 53332622934048) (lf 125356405981236) (lf 8560118005452542083208))) (node (node (lf 1695919) (lf 136901614297241) (lf 893029) (lf 1695919)) (node (lf 17593863929864) (lf 14832738501) (lf 141304224653533) (lf 17593863929864)) (node (lf 2751766563) (lf 136904298930389) (lf 14362402902) (lf 2751766563)) (node (lf 7248052236) (lf 15504023779) (lf 12482797626) (lf 7248052236)))) (node (node (node (lf 873787397950718084) (lf 12282405043) (lf 56631493189671) (lf 15435874371)) (node (lf 3556941843) (lf 105015575691422) (lf 7382859856) (lf 3556941843)) (node (lf 17593931038732) (lf 6510223377) (lf 3318163) (lf 17593931038732)) (node (lf 1026913085091496068) (lf 6510321749) (lf 123155503644696) (lf 1026913085091496068))) (node (node (lf 1368199) (lf 103916265447589) (lf 7047274597) (lf 16912449615)) (node (lf 117110136316053) (lf 1026932878448541828) (lf 137454121795762) (lf 117110136316053)) (node (lf 12819095703) (lf 46734747664404) (lf 3211591) (lf 12819095703)) (node (lf 8486285992611741450374) (lf 6510338135) (lf 126455112319016) (lf 8486285992611741450374))) (node (node (lf 1140957189) (lf 105015777091751) (lf 7449960491) (lf 138553498501216)) (node (lf 118207768879251) (lf 1794253) (lf 16980599019) (lf 118207768879251)) (node (lf 123705863905425) (lf 119311441649815) (lf 12080021511) (lf 123705863905425)) (node (lf 3959808043) (lf 141302345490653) (lf 102266795671606) (lf 3959808043))) (node (node (lf 10805715081) (lf 136901614182553) (lf 8389501029) (lf 10805715081)) (node (lf 88520954929289) (lf 663631) (lf 1153060609606910172) (lf 88520954929289)) (node (lf 2751766533) (lf 1117015867454570708) (lf 15435874311) (lf 2751766533)) (node (lf 12819243183) (lf 15504007331) (lf 116560715481146) (lf 12819243183)))) (node (node (node (lf 2508919334607006007301) (lf 12550856883) (lf 468430992672604198) (lf 16913031292)) (node (lf 5704458261) (lf 1630403) (lf 1007699) (lf 5704458261)) (node (lf 50579682525196) (lf 6107603027) (lf 3244303) (lf 50579682525196)) (node (lf 30239724216359) (lf 8389369941) (lf 138548666662936) (lf 30239724216359))) (node (node (lf 1140924421) (lf 846777897163571364) (lf 7047274537) (lf 125358553464916)) (node (lf 954862087049461892) (lf 963883583311200390) (lf 136904835801273) (lf 954862087049461892)) (node (lf 270367) (lf 119311307415701) (lf 3244363) (lf 270367)) (node (lf 57177356419108) (lf 6376054815) (lf 102266661453876) (lf 57177356419108))) (node (node (lf 9961593105864873607174) (lf 828762948696850582) (lf 16040943787) (lf 16644882534)) (node (lf 118209782210711) (lf 1925315) (lf 16846119099) (lf 118209782210711)) (node (lf 2617548835) (lf 999917878962077846) (lf 12482723847) (lf 2617548835)) (node (lf 102816082649251) (lf 8302034753247350751392) (lf 13893025846) (lf 102816082649251))) (node (node (lf 1812127763) (lf 67074169126938) (lf 130307833233612) (lf 1812127763)) (node (lf 7969822190145161576596) (lf 1712335) (lf 1153060608667254972) (lf 7969822190145161576596)) (node (lf 55528088969221) (lf 14832853147) (lf 16912449543) (lf 55528088969221)) (node (lf 16040452263) (lf 486445941139456036) (lf 126456320278586) (lf 16040452263))))) (node (node (node (node (lf 1335429) (lf 3959857203) (lf 128108474179749) (lf 14227767363)) (node (lf 14161207443) (lf 9224227823600260169882) (lf 7449960551) (lf 14161207443)) (node (lf 3959676955) (lf 6510223437) (lf 17249042680) (lf 3959676955)) (node (lf 99517145063587) (lf 1810525) (lf 102264782405656) (lf 99517145063587))) (node (node (lf 13221666949) (lf 3557179428) (lf 1071984270166999238) (lf 15033172047)) (node (lf 5704425477) (lf 6778691653) (lf 67076786634802) (lf 5704425477)) (node (lf 423355959239458838) (lf 14698602707) (lf 3277079) (lf 423355959239458838)) (node (lf 100616656707747) (lf 123709890928845) (lf 13087604776) (lf 100616656707747))) (node (node (lf 2751602697) (lf 1499191) (lf 136904835916005) (lf 125358687682646)) (node (lf 47832447000599) (lf 57179973926980) (lf 1153058409375531192) (lf 47832447000599)) (node (lf 270353) (lf 990910679573102740) (lf 3285391) (lf 270353)) (node (lf 128105521160357) (lf 1843297) (lf 116560312827956) (lf 128105521160357))) (node (node (lf 1433735) (lf 136901614297269) (lf 68726792478821) (lf 1433735)) (node (lf 17593863946260) (lf 7315628109) (lf 8389492828) (lf 17593863946260)) (node (lf 15235063971) (lf 136904298930391) (lf 14227767303) (lf 15235063971)) (node (lf 2818867212) (lf 6913040483) (lf 126456051843126) (lf 2818867212)))) (node (node (node (lf 1335443) (lf 3691405347) (lf 1062975421309026468) (lf 15033172035)) (node (lf 1677893651) (lf 105015911309487) (lf 7449976913) (lf 1677893651)) (node (lf 119857371898002) (lf 794705) (lf 3227907) (lf 119857371898002)) (node (lf 125905424130181) (lf 8389369947) (lf 13892780056) (lf 125905424130181))) (node (node (lf 581639) (lf 101716973740197) (lf 1071983720075411622) (lf 15436734566)) (node (lf 117110136283283) (lf 125908377247941) (lf 1859795) (lf 117110136283283)) (node (lf 10671579287) (lf 51132995510293) (lf 3309863) (lf 10671579287)) (node (lf 127005875298467) (lf 1826911) (lf 117659019165736) (lf 127005875298467))) (node (node (lf 92919001391241) (lf 3691298838) (lf 128108541542568) (lf 125359358771296)) (node (lf 84023517438318590189256710) (lf 876621) (lf 1007707) (lf 84023517438318590189256710)) (node (lf 6509830169) (lf 51682885648454) (lf 10201653272) (lf 6509830169)) (node (lf 8560118009301034123400) (lf 436900847076114464) (lf 126455917625396) (lf 8560118009301034123400))) (node (node (lf 927837191354318982) (lf 101716973658265) (lf 8389501005) (lf 927837191354318982)) (node (lf 88520954929301) (lf 15906480325) (lf 141304224653501) (lf 88520954929301)) (node (lf 29139809902627) (lf 123709622493337) (lf 15033171975) (lf 29139809902627)) (node (lf 3154468903) (lf 15772459235) (lf 13087752250) (lf 3154468903)))) (node (node (node (lf 1409359877) (lf 12550840499) (lf 61029808136231) (lf 2031683)) (node (lf 5704425491) (lf 565315) (lf 7382827088) (lf 5704425491)) (node (lf 50579682574356) (lf 114912791199888) (lf 3326211) (lf 50579682574356)) (node (lf 1026919682362613892) (lf 6510321741) (lf 125354526933016) (lf 1026919682362613892))) (node (node (lf 1630343) (lf 103916265447573) (lf 57731273498665) (lf 16913129596)) (node (lf 117110136283269) (lf 1630279) (lf 141303956185305) (lf 117110136283269)) (node (lf 14966579351) (lf 50583239688212) (lf 3227975) (lf 14966579351)) (node (lf 1384489) (lf 53332690001951) (lf 16644374568) (lf 1384489))) (node (node (lf 139277) (lf 101717107859607) (lf 16040960235) (lf 126459138850916)) (node (lf 100615985504407) (lf 1925325) (lf 16980599003) (lf 100615985504407)) (node (lf 88521290481808) (lf 999917878962176198) (lf 12080701492) (lf 88521290481808)) (node (lf 3959775267) (lf 141302345474265) (lf 12214362166) (lf 3959775267))) (node (node (lf 11879456905) (lf 833265998702641304) (lf 7315693645) (lf 11879456905)) (node (lf 101715631349909) (lf 647239) (lf 1153060609606910140) (lf 101715631349909)) (node (lf 6778331173) (lf 6376104027) (lf 15436144742) (lf 6778331173)) (node (lf 16040468655) (lf 15772442787) (lf 117660227125306) (lf 16040468655)))) (node (node (node (lf 10000343173) (lf 12282388643) (lf 495453140528185382) (lf 14227767375)) (node (lf 29138736029701) (lf 1728707) (lf 1007667) (lf 29138736029701)) (node (lf 1302559) (lf 5704933395) (lf 3260687) (lf 1302559)) (node (lf 56628540153895) (lf 8389369933) (lf 98967321215016) (lf 56628540153895))) (node (node (lf 22541666164741) (lf 846777897163571348) (lf 860261) (lf 126458065109076)) (node (lf 1237015) (lf 1035941177349128326) (lf 140754200363224) (lf 1237015)) (node (lf 2214846489) (lf 121510330671253) (lf 3342667) (lf 2214846489)) (node (lf 57177356419080) (lf 105784551419033653416149022) (lf 12080144436) (lf 57177356419080))) (node (node (lf 1302673) (lf 855785096552431766) (lf 1941613) (lf 138553901154406)) (node (lf 6715326495144419672198) (lf 1925339) (lf 1135045110511911098) (lf 6715326495144419672198)) (node (lf 2885984291) (lf 999917328870719638) (lf 12483354682) (lf 2885984291)) (node (lf 129205167022243) (lf 9445746397716005191840) (lf 116560447045686) (lf 129205167022243))) (node (node (lf 3025491222364862709779) (lf 105016045559979) (lf 1957999) (lf 3025491222364862709779)) (node (lf 7969822186296669536392) (lf 1695943) (lf 999534) (lf 7969822186296669536392)) (node (lf 3557072901) (lf 16846151899) (lf 16912539772) (lf 3557072901)) (node (lf 16040583343) (lf 468429893160960036) (lf 16644522042) (lf 16040583343))))) (node (node (node (node (lf 1597573) (lf 3557187619) (lf 1062977070778040516) (lf 14228676692)) (node (lf 14161240211) (lf 139100906021045) (lf 7449927727) (lf 14161240211)) (node (lf 3959644179) (lf 663629) (lf 17249042656) (lf 3959644179)) (node (lf 125906229436579) (lf 53332555817045) (lf 10201096216) (lf 125906229436579))) (node (node (lf 13221798021) (lf 3557179412) (lf 1071984270166999206) (lf 15034081376)) (node (lf 5704687637) (lf 5704818693) (lf 2056419) (lf 5704687637)) (node (lf 10805829783) (lf 14430134419) (lf 3293463) (lf 10805829783)) (node (lf 127004935774371) (lf 139103322218709) (lf 11274936360) (lf 127004935774371))) (node (node (lf 2751668233) (lf 3691397158) (lf 128108608659625) (lf 126458199326806)) (node (lf 30238650327059) (lf 43985163288584) (lf 2056315) (lf 30238650327059)) (node (lf 6509830161) (lf 1761367) (lf 3252619) (lf 6509830161)) (node (lf 6789194545579406164104) (lf 53332690051153) (lf 117659824472116) (lf 6789194545579406164104))) (node (node (lf 1433759) (lf 101717107875993) (lf 8389501029) (lf 1433759)) (node (lf 13745371906056) (lf 7315496973) (lf 141304224768237) (lf 13745371906056)) (node (lf 8338730055520019054755) (lf 123709622509721) (lf 14228185172) (lf 8338730055520019054755)) (node (lf 7248101412) (lf 7181475939) (lf 16644489270) (lf 7248101412)))) (node (node (node (lf 1597587) (lf 3691405331) (lf 1892455) (lf 15033983072)) (node (lf 29138736029715) (lf 105015911309471) (lf 60480388137040) (lf 29138736029715)) (node (lf 6241345557) (lf 6510223377) (lf 3252619) (lf 6241345557)) (node (lf 125906229436549) (lf 53332555767885) (lf 116558433779736) (lf 125906229436549))) (node (node (lf 1122439) (lf 101716973740181) (lf 1908841) (lf 2031695)) (node (lf 99516071190661) (lf 125908377182341) (lf 1859763) (lf 99516071190661)) (node (lf 12819095707) (lf 50583239802948) (lf 3309867) (lf 12819095707)) (node (lf 127005875364007) (lf 53332690034775) (lf 123156577386536) (lf 127005875364007))) (node (node (lf 684626317392527492) (lf 30239925518358) (lf 1925227) (lf 126458870415456)) (node (lf 84023517546408279781031942) (lf 12175328519692063703106) (lf 1007675) (lf 84023517546408279781031942)) (node (lf 6509830161) (lf 51682885648406) (lf 11274616839) (lf 6509830161)) (node (lf 8560118009301034107016) (lf 53332622835744) (lf 16644472884) (lf 8560118009301034107016))) (node (node (lf 1187857) (lf 136901614280873) (lf 1024109) (lf 1187857)) (node (lf 101715094462613) (lf 15906611405) (lf 141304224522429) (lf 101715094462613)) (node (lf 55528894275619) (lf 136903762026649) (lf 15033491552) (lf 55528894275619)) (node (lf 7449468971) (lf 15369789603) (lf 12482895930) (lf 7449468971)))) (node (node (node (lf 2483200005) (lf 12148170915) (lf 495453140528414790) (lf 2031811)) (node (lf 1677893637) (lf 581699) (lf 7248609360) (lf 1677893637)) (node (lf 50579682574348) (lf 1728595) (lf 3350935) (lf 50579682574348)) (node (lf 1368103) (lf 8389402717) (lf 126454038577176) (lf 1368103))) (node (node (lf 1122313) (lf 101716973625493) (lf 860263) (lf 117661971955796)) (node (lf 810731505810817156) (lf 6912925767) (lf 141303956185273) (lf 810731505810817156)) (node (lf 14966841503) (lf 117112149942421) (lf 3342663) (lf 14966841503)) (node (lf 57727112241189) (lf 6510338079) (lf 138549740404776) (lf 57727112241189))) (node (node (lf 106501) (lf 855785096552530086) (lf 15906726059) (lf 16644866148)) (node (lf 118209782161559) (lf 1925327) (lf 16980598971) (lf 118209782161559)) (node (lf 123156108132496) (lf 999917878962176150) (lf 12214255623) (lf 123156108132496)) (node (lf 7181131819) (lf 141302345474209) (lf 13087719478) (lf 7181131819))) (node (node (lf 11879587985) (lf 1531963) (lf 139104127639781) (lf 11879587985)) (node (lf 6789122479188201341064) (lf 778319) (lf 1153060609606779068) (lf 6789122479188201341064)) (node (lf 29139809902597) (lf 4501428942933745877018) (lf 2031623) (lf 29139809902597)) (node (lf 12819226795) (lf 59930162274341) (lf 123157785346106) (lf 12819226795)))) (node (node (node (lf 11074084997) (lf 12282388627) (lf 128108608643271) (lf 14228774996)) (node (lf 46730922074117) (lf 1859779) (lf 811091) (lf 46730922074117)) (node (lf 2080595991) (lf 14430150867) (lf 3293455) (lf 2080595991)) (node (lf 56628540203047) (lf 123709890978005) (lf 100066832859176) (lf 56628540203047))) (node (node (lf 1677795333) (lf 828761849185206420) (lf 7047258153) (lf 16644735060)) (node (lf 30238247673875) (lf 5436399685) (lf 140754200363192) (lf 30238247673875)) (node (lf 6509830175) (lf 990910679573217476) (lf 3211615) (lf 6509830175)) (node (lf 57177356402696) (lf 123710025195735) (lf 13087703092) (lf 57177356402696))) (node (node (lf 1433745) (lf 855784546461073558) (lf 7315742821) (lf 16913465468)) (node (lf 7895918115861830975622) (lf 1053962173398220994) (lf 2072701) (lf 7895918115861830975622)) (node (lf 2886000675) (lf 123709622509781) (lf 1597575) (lf 2886000675)) (node (lf 128654538793122) (lf 9445746397715736690848) (lf 117659958689846) (lf 128654538793122))) (node (node (lf 10134659219) (lf 9224227824150620029098) (lf 909419) (lf 10134659219)) (node (lf 7969822190145161576584) (lf 1827023) (lf 999518) (lf 7969822190145161576584)) (node (lf 6778429477) (lf 14967070875) (lf 92369177608216) (lf 6778429477)) (node (lf 11879694480) (lf 486445941139210276) (lf 138550948364346) (lf 11879694480))))))
set_option maxRecDepth 524288 in
private def p810031 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf94235817507f50c1618783050ec51db626787648ed711fc28d476987d6125c24a845d08fa101c21282a10ecf0ad41624765890213f237cc441054a1be22f6c0070bd91c76003871c8ec70ec41db869c83d701540f547618022003c00385468ebf11fc334475d8142089a3adc46b0df91d6602384430e0d1d5e184869c865b0cb41e8475584160ef428b82468ea70044007854c8bdb004400785ec8acf011c37342a78022159a0b9c0a500ae0a9c02081730035145e0cd85168e3b004400785548a2f066438042f585ea145c016461b888a0fac205840905da0ac230bc09b02821bd2308c5930c1f0e4c0a487048c17015418780708c0f05d40df46038b4e168c28745d789520d022dfc3ed0965169610382090a1915ae26d856b0501162623385b08ae3080c124456b82160b622b3c00f0aa1158e105866e802715bc009455f8afa16fa2a6c54d0b1115562bc85a48a9315642a445478aaa151a2a8c5670c0d150e2b585428a8315c42a045398aa214e21c1c4d507050cde012833685bf158c16f429b806a0a6a15dc2fd05750af617e82bc8a63158c298402d85ea0a5c01642df8abe0b7a008c01105bd001e00382de801f003c16f40138c1e004a2dfc61b002516262c480128b4b185c00945498bae004a2a3c5bf0025150e30580128a83184400945398b4a004a298c60300250b6616c801285370a6c009429d853a004a14cc29900250a7e14f80128a2b14c428a405b8a86016a000c543000114d62a185408a57151c295451f8a8e14d228dc5490a71142e2a4850a80b7147c02d45118a36016a000c5110001145628a80008d07098434146b584ce1ad2380c0290e391a6e22187008a43001c29043e1874a0f82335c29f0cd50e0e1908382866f0a6419b43bd841609220d1c02b0345068601581a085730bdc1de402d805a0ae2067c029019d033601480cc85630a641584051805e0142027c02f009d0c5617d831481bf00c406f40dd806203720d9c033036506c601981b087830bfc1e04329853a0ca2159c29905651226180848887870bfc1e142bb85360aea15ec29b057904c617f8130810700c4041451d8a3a016a167c2cf0d3614fa285c50b00011abe03b86ae8ea3036412c474f894208a23a6c0db04b11d2e00280ba8e371c6c113474981ae0d6a3a3c4810bf50f7e17f82fb07bd151626484e28a3b151428e4745840619ba3a1c5f7076617d23a0c0d306ad1cfe06b83568e7b0c0417e842a8d6b096412b80d50d691cee0bf81710b611ce6019803508551cde18c83508e6b0c3424b473387d61092398c0bd06ad1cbe05e872d875a0d5a395c4c909fd1ca61ac835b064a0f02393c26f048514f629e82ce8e4b05e421f81be8d130994344438387460e0a356c25b04b207e43564723847e12c41a1472184161c5238fc20304491c7606180bf0a1d1bfe15286fe8e37128c198471986ca130238bc1a50d311c5606282488e270adc20d45198a32016a388c2b70e1f0f9420b470d84e619ca1f0c4a907c20ba419f46eb83561baa385c1ab04ad1c2604d81428e0f0c341654705861a0f42381c0d904b514ee29d82ce8e03011c0df46ff87ca0fe237ec2a5087a0ffa01bc43f006e06fa37dc0a70def0e4c37b46f987fa127c19946a9854a1aa237bc2a50669050e0a186f5808e03aa379c26b0de30dc426046ef81420cca376c2ad081919ae25383ed0cd613ca375c25b017a0392374c495058a11f415a842c8a431b5c0c681cb0812102c1768021056105460a885208dcf110c18682c88dcb035c12d46e3885e05fc1ff428b805200ac125427d84fa0a2a19bc33705611b8624e84fc8dbf080c12346dd874e0dac1a246db814208aa0cac481092906460c8800503290dee040837b02191b66225818d03951b5e0c682af08151b561df832506a91b4e190833e88b3116425946d181620d0a367c48107661402366c20504491b2e189849688331324270437f890210e420c413182620dfc1e046c98142089c25183328d8f133c13c46c5893a13fa361c1fb03ea0732360c31706ad1afe24e84e28d7b129c27c46bb87de102229cc539059d1ae61d984fe8d6f12b41a046b5835201b2359c2ed05d613ca262c371098911ce264847309c11ac60d2821d04b51abe0f986ad825201b2355c1850475149e10b823a8a27144c29346a986320cca353c219015208f2352c4ab09f1181e3038012898b140c26245ed8bda157400946a384e209b42da46a1888a12f234fc36109811a7602d82cf0a321a6e2a485388d33095c12d813301bd1a5e1d383408d2b12d420283428d2709c4348c36f09851a3e18f83588d1b0864056823c8d170e4c0a483ca8d13084c12c468789ae12ca096c3eb088e109a041c12d01060372342c48109211a0e10981ab04ae10a421583f103fa1222340c321096519fe18f83548cfb02ac191834087370e6c271452182a601b228bc53700b6145c290467b82e2089233cc179044919de10282268ceb09ac339c36f098119c613284be8cdf067412341058236045402b8107020a143e000805b0a16152428c450d8002143c286466d8406089a335c3a107520b7a334c001059e14342a3853a8ccf0e9c27946658bf217cc152832e8cc7058c0ef82db85b6004a20cc19d0832128412343b581960ed41a784a304911986184839507a10ebe1c483af0795) (ReplayFast.packedGroup 6 0x2c41a1802101f91bc61d1834086270c4c3ab434f818a1c54251834e8ddf0d3c371c49b0d7119e6214816103f50ac601382b0846708cc2d086790b7609bc36985fb086e06442fb8195861a065233cc1910bee0c3411985a10cf2161413986d30bf610dc24a82330b4209cc3a386d3889212fa33cc1910bee0c3411985a10cf21b4c2fa82330b4212f425f836104d217cc40685d28da706442fb830d0466168433985d304d212fc33cc42f089206542fd4673818a15c22f6c30d08861252119c2330ce617ca20ac46b092108ce0c885f7046617e419cc46b0dc50a26101867884671bbc20a85d3032217dc2ae86ff0bda1fbc14483ed046610bc22286d30bf616140ce836f016609c40dd81690e4508ce2038409067208cc26145ed8dde1bfc0c885f70be213cc25384a909aa134c37885ed0b0a0ab4203842f0da51bfe0c885f708ba1e72378c36f068202cc14446ef832217dc33985f31002117437185f90fda13541d184f68dc710fc39a46738322183c2fb4415888606442fb84150b0a09ac339860f0be519ae0c881490bed10560c885f70cd611ac2fc86d3061a011c24a8769037a1b9c20a85fa8da711142fd830d008e12540de84150dcd19ae0c887350bed13c62f983a986de16120c8c503075206442f9836b097906461d4880b0a060ea43ed84f10bf6157415d819108ee19961f5877489e3064422e84370d0912ee21986fe8753140c1d484bb0be613c42fd8445098220242fc44f1832212ec2f98503075210bc22e86ff0bf2112c2d086170de2161225dc3a90957140c40143a98322140c25d83a90ff21fb4201844b09e2168425586d30be512ae28184ab0b761fec30b8584895705c4332867a87530ea42f985f90322117425546658db61992255c2a5085e0ffc37181750b7609bc2d043a98bf210bc0c8845d075209bc13484490b76174c2fd83e509560a841fc44ab84061b7404582268753168428183a7032212ec1d484f70bf210bc22e8289046a1b740ba82a107fd0ea62f884a909aa134c19f82ed0bd9064628183a9032217cc1b583a709e6175c260823505110646281866b0bf2064440584ab0dde16ec13787fb0b4216143f3c1750d351bbe21786ef0bf611242d082a502f21f9c2c2826b0e3e174a3f3c0a10fcd1bbe37785a104d209cc2e98585101b080c3ae46ef87ca10bc0bc82a507f919962c2820304d6174a255c5030bf21c642fa831909820dc42c282a50cca13cc25583330dde022c11f85ba8ccb140c38c85f5070a1992405c5f90a061f6c2fa877d0b0a20161b884bc8efb0a943be41918a060ea43358191097e12f41b888050b0906462fc850303221304404c3710b0a0a9438c85f50efb0c643be4191846607140c8466586320cac33243a98be213d427d84d509a60ea42f6480582d208cc376c6db0b7519ae28185f10ff219ac37685f3100a1684225840903160a22376c5030be219ac1b583a709e612a4376833f080a12f2403c503097d201628186170b0a20143fd85ba900b140c1b886a10bf6130413587450ba5200e1b584c0900313d427d84d30fdd1ffe28187da8ddb17c426a84d30fda1bb42f647fd842e098438b47ef8be20e8c3f747fb84e21bc23fcc5f10ff2135426987ed0bda0ea427d47f989ee13d41d087ec8fef0e9c28184f68feb084c132823d09de13023f6c5f108ee11e42f64723847e1c8c10c82170fd91fce1f5842888370adc20d47f189620d023f7c3ab0bd91fb615782988fd70d8433f47e9830608a2160c41701d60b0424a47e782f21d3c0bc83fc8fcb0cfc3f1c341012f0094159403d807a025c07547e18426098c12d41dd83ba059a3efc21d043e0a62106c20d041e142a20dc43b08361284337441b833a106a3e8c4c90fa11f76109826501d203ac05e808b04b61f640cb8169037107ee214842503f606c23edc36509791f661328213047d1f5e10c82170aa90dde0848376859300b416447d5875a1caa3e9c20b018609221f4c53b07d214323e8c46f09c11f3e3cb84d508f21e823e6c16b033206ea3e5c2470a2e09223e4c03d02f606fa3e3c1bf02b606f23dfc7bf084d1f160d181bc88bf11a422f83f70a7a145418e809106651f0e31a8011000e003c2af42a78c3e0a9a3a9c4d509a61634003858d09a613543a947c1828e0f423dfc1970f7b05a40dd476b892e1dac18985188f770a7414f84b28f730c241c783c885c70cc417183328f6f142c29447b585721ece18d837506610dde18d838707620dda3d8c4cf024613fa3d7c4cf076e13fa3b5c49709220c243b547ad899e120c27e46bd8d7a10323d0c5a90f411eae23e84268f53117427947a786660cd418c85ad06ca0e4c2d747a58eda16ca3d1c3ad09fd1e860038011001e14e23cfc30d09291e7622187348f37117c1f383fa8f3311fc22f84908f2f134c23b84f88f2b07440f442a7800e0a9a3c9c28909f5036e06d83588f230e1c34e478f82e208aa3c6c0470c0d1e2e3c185c68ec3170c3b0478984ca12fc2178787808e039e10981bf037a05a40cb823f04b6022c05e80e681bf095c12d813300fe037a06dc0db07820d523c2c1f903651e0e26786b88f0305d4322477f87d61114204477d81360cca3bdc26509851de6132821304751dde35c85de8eeb109421481fb09111dce23587348ee3117423e84908dfb11ac0ba86fc8edf)) (q (ReplayFast.packedGroup 6 0x84c13e41f78266095c0b381f705210b6e3dd82db05b2137213ec27d0abe1544299c4c9073509f60d683f304ae09f40b3417782ee05b428642c98886011c0de819d0336066407580e9013e1b8c06287010a660c4416446ad8d8a19ba2aec31f0cfe13c409a82eb0006037222dc1370781002e00586ac821709bc2d040098012042a1fac31f08b507761fa81dc858310dc16042a987661bba14ac29505510c1617b830486270be42ae42f385e60c4a1a8c02b06a11d8e17b87628e2f12b441346ad801a1ff2305c1470c15180e2a7860289a3205c356443180161c5a184c43106110dde26883768217136c085482b84d2203a024c2690091077611081dc8e3b18c438e446589b2119215ec035057917f60a785fc905302bc0c4823e8fe7064c120424b833a092a3e7c39f074a00422b5c6cf0b8d129e367864485bb18fc18f86488217042c111800d00060b742b584a705051a6610f8554863706ac16ac4470fe50ac627d87cf09ed05be0b7831a8397205c34c407587d610943ba82d508aa0ac2027c075009e072a413c33f0682009403f829e904b0ecc3f6482389620d52127c17f08d6093a37bc09b0ded0f8e1f18197085120861f981a7084d1c5e0068716903f04bc14847c1864e03641ae430f861e1f0240ec30f079d1c4e21983e50e250aa615182a90cd108ce1d982328267096c099825690370c8c40c84b1047d20660c2818905390bae1a1834105d60aca40bc0310066096a0e6c169047d07260e4801f03991c5e10e8716890f121c27e481588ba124a409c4c90ec91aae10b86aa902305a40c5824f0c991ce614387038f06053a361c4d7042a0a1c140469783121c9a25ac341067e02b414c44a783ee077a127c3e508620fea04ec20b049d00fe04e803f01d5116e1af869686a708740d6825a81ff03ec00e80fe8577087414d4075839201d40e5404983561124024835304ae09742578031057610a21a9c44906a606ac0fe84070852116601a82ba86a706ac22484b70e720aea042c21f04ae07f412d8085080e1164244404983560124142c21f0e05012622484c3050a06ac02481cd0d8606ac203842906a6096c12e821b096a01740ff440787e21222142c1ab089212dc2138353095e096a024c449098606ac142835304b60974257821d084e0a6c0fe801f009207fc0e44285805e06ac224873d096e10a425384af07e6096c12b87bb026607f4024806c810f086c1f5844508521dd421281ad09b2115422d84b30efe101c1428087004e0a72407c44909851f9618f835f074e1f92293c63108ee11e438e446589ae136c3e1445f830e149a1f4c333093e0fe218dc3f708be0c6c199438987120ec41e543e787ce0fa21cec0d706c61a3a1c6c22b044a024c051849d040e1afc28684e1071a0e74232474f867e0d04150808b0e9e0ff2093c101024e03f2405c08b045520260b781830b4a142c401c093044d200624e871481c7038c113479d86c2130a3b8c31f06c20d023a6c14101d10d460cd81990a1d092e06282b706a2128c125474389e20f4c1a0472989460d42388c31f06c21fac34784f1026a0d04387c37907811bb615b87368dc7024404f850a8bff10a42fdc1970dbd17e622584c28beb1dfc3b884268be7111426145ef89021b822f5c0990455174e13485a1889612fa232c4650a75105e21f8416829f053c2ff8419029e11bc2ff455d890611fc34e44b9803a008c0e544b7889210aa25ac1fd05210e461c88544882f05e40dd439788621204387430989021c42119c6e3069906461cb8544829f06442fb8233029e12dc25c8417061216ec13782710b42161438487590be60a840a1831f01160d0a184c14f061212d42e9855b8406026411344f186b20d5409a807f01b912d60c8814f0bee09a4132826b0b4216ec2c284638132050a20bc5f7061a1d0c23185d304d6105a231c5f50e86157415d879d0bf60d3c2c282710b761b7c0cb842b08fa140220bc585075305341e74309861216121c7c7650932105a1c3c171037d0c26139827104d616842dd85d305eb080c33d42c786b60d6439484b1026e1d32158c77f0562101a0a7c1910bee0b1c17a814f076e04fc3f642f585ea06442fb8309070e1d0c1b483610b0a17cc0a6838e870f06442fb830905ea1ee41e785f3029a0ea2196c49b09fd0b1e17a81910bee0ec418683cf079205341c384f0829f12d417a81910bee0c3421e8437088616840a7847f08c6124a0a7c5fb0bf217dc186855b0bd617bc29d851b0a3e053c3a183b306d20d8401685850be60b1c3b18483092611743bf816903161bb2163c14d061a010c075832d058d053e2ad85ef0fde14640a783ce896b06442fb84b50ff305243f647ef890614023f6c30d079d1da626587ee8e0f0c641a644b5832217dc11982f50e860d842f983690b0a053425a87070bde17ac2ad879f061a120c23f8763071f0e3c1e84707861a010c24a84810bf61c1c15287690bf10bd60c884c3085e17dc17a85a1089206542fd46e7863e0cfa17ac191098617dc17a85f9088a17ec335c4810bd90bd60c884c3085e17dc2ad85eb0bde1fb4240848308fe0c34335849707a20f3c234837507660edc37382f48fdf133434e42f587661d8c17a82a305891fb62f685f68dcf14ec022851f005a1b9a3cec5f70d9e17d23abc3ad0a011d1e1f884b28dff) (ReplayFast.packedGroup 6 0x1c723a3c6370e7b0ecc3fc471d86de1c7437f473382aa191238ec3390da2191237fc5ad02aa16aa37bc3390b9501d622280748dcb194435986490b9e16d4368c3b30cf71b1433d46b58d1618fa359c3690b6a0da42e7836906c618fc357c171014e08aa098c32701b2022409887c08d3306140c485548d2b08fc0c482ea8d0b141c260467f84c206ac10983f3030a07da31ac6ab047a19fc11d45a189a61d1a2aec00d0ab9116e05680b50f75004625781ab08b61682003c007002218d212ec26703560972341c2af0da119fe01185548a7b14f42aa81ad04ad18d6007854c8a83001c00780110a8118c623e85ec8c5b099c2bc825b04ba03fc29e4629874a1c72313c05f02ad188e139880e88b7111c29040ff809603fc07e845b0046071a30fc0d7058e0a4c300c4490579101e214842b095e095c0fe84068577035c300879c826f0b1c21086e504ba01a425882bb06ae04dc148805f02ae03fa300c31f073a1bfc21082bb0dc917c606b82bd058d176e29e87510aa900561cf8014881b11dc20645c3895e06ac21481c9057516a622383eb0dae12cc2d0c1ab05760b522c6c32709650aee10f82ba802b0e941af8015000e003c14d867e85bf0d7c15686e685a30e9c18f835f09660b4437342ad855e0ab416f800f00220a622b0c3ef096515760d681ca8a7b087434c411d823a0f0201ac031006a0d6229bc03100660972298c8150efd14561d3809689a30c7c2ae835888bf0d14201c40309e5005600a87ce858f00541634007802a001a007c015001d004600a801088b7005435743df802a1ad21e4c01509a1054600a8150871b0054341406d802a01b2164c2c900590c061f582ad0966136426d871c85ff0c9429342b3867e00941a0425f8436135c25983eb07e20fcc17e833f068200942aa82b301b20b4c1ab845b04bd0bf61d183ab0e39025e19f83410d66025a17dc449088a16c2170c03308510b5e32f865306ca192a168c341004a1f7a114c3cb05c20f3a035c64b0ee21902034c21b04b5005631887d10c6a0bec17f80690c4e140c00a861f06d620ca00ac2d100d601a431382290b1a0054134826f0bb619cc2e142d180d601a431382d10fa2201c31a42d18452163400a844b0efa18a2114c7d10c6a140c00a8273098a1b4c225862d056e0e5c314406980d600541d982d10c5a01a42c6809d0d16187a034c2d10c5a08a42ed806b018a01a204ec44904e61a42034c2d10c5a08a42ed801505fa0c0425b819700d202742f842d18d9e01aa149c269098501ae00a82fd05fe188c3f5861f00d609cc1b485f9098618a4224862d03bf11ac25d406b8c4601ac0ef8481086e1f4431a85030f3e189a0efc2fd05fe188c00a83010c5a08a425b84490bb6065c21284ad06ba02f4126406b8b1a077c035862683bf005417e82ff0e320d94134873280d70bf417f87eb0c3e01ac00a826904de176c40685c280d70bf417f87eb0c3e00542d086f70c5101a62ed87d105a2119431a801500d601a414986df0b8609bc14382d703be13e21bdc37106ab140c26042d78fa218d41438215002a0b5c168823b031611ea178c0a70ced0b2628a8536802b00542d44245832e20d2114c0150b5206ac224873c81bb08a411540158c620054314853d059218b200ac0dd0b86005431a86010ac20bc40bc838c802b03742e180150a06189c164862d0a7a18a421f82448593037410385c281bb0374164862d06aa18d4143876d0be10d56164862d087211bc342434f816609c41b786930e461a540c3818f05970c8c14e42c98a7a18a400a82c90c6a140c19c8626859314f41bd40dd81ba1f4431a40dd836a01ac164853d05960994109877908be08f40c780dc85970b2429e862d06fe176a164c0150a06189c19c862882ab0ecc34540dd836614c2030c0af048500561aa85db002a170c030862701ba188c1d9834f0b1a09c416584c080c30d542ed80150b8618042b082f100d201843fd858d02aa05041ef836b0592187a1aac0150b860d543c4858c86ab1fec33a86270c1e187a165c0dd0c460ecc300856105e20dbc30f8443061a1b3c28087ef0c5a11fc29e83b50c520a9416583c90f7201143c840dd802a170c17e82ff0fd6187c06e83690e12163206ec2fd05fe13041aa826504e20372399c35501bb0bf403482ff01b9005600a8207890206c6370867a834705c42f540158c5a14f431481b102f218042b0822504561c9420b820704121b8400a850b0906068a29ec4450e650916300856105e205e43928799044a08ac25086c5040e082400a83fb07621454234853c836306d4122837f0c5a06c422282890c5103761ad832701b90dee23986288503084c131823c83bf0854035806905ae09fc14081df06f6058c1204839850e08f241bc19d049920d6105824690670e9c1ec41b185fa01ac18084250e7a0fcc0d8473385fa0c04399453184b601fc298482d850e20b2418c831049e1722418c24f0ad5129e32a84a70c9920be1b28458905b09bc35548278ae21ff639784fe83eb07d424446e584d61b923f4c443087a16c23bbc45908591d061d9872a8e0316bc2d686cf0b651bbe3bb85e08dc70da422c46a584de1b4a177c4f505de13da2afc6a5048108a605185a482df02843f4816f0451068e29481a289bb0c9c3a0427d8a3a1494067423984ca08e405980af0152))) (q (q (ReplayFast.packedGroup 6 0x3c413580110982141c0788011031a03dc02fc26b0426205c05987f5107208fc1a28341004e0c8c14e81610266095c148812900be014408040f781e200440c6825f029e133c13583290be603dc35c83388653133c15e83310d720bee3b6864684bf084c1358329102a0a1c26b85f1001a1de40b2816304bd063617d8353002203c40c6873d0b590d4e00880f105f606341a9873d0b8d11a60bc86cc86a703c413582fb002206341a985f30da209ac348842f0ad218243228179061a06fc3cd8495092e011424184690ec61072211c56b0b991076362822486a71cf43358646831b09ac15d818c869b00343a542fb81e209ac00884c306a616ac1a682fb054a0c3437f842f0ece0cc21a6c34d0e010d4e00880f104d60d4c261813704d617cc37b826b0be6150c39e86fb0c6d04de135801101ae04da1a9c34d0c4e15ac36786af0c6d0d3615e833184d60b1e06b82c681e303c432840f784c6084c06b8073058e0d4c05480af053503c607880110cb603dc19883af0c92098c109834c86630cc41d7c2630426035c03983530f110ca61318213102a0a1c26b823b001a00141f98163075e097e259828307020ca207bc0f10cb616d400880f70656064432f825f0bfa133c3c184ff0c920b741d6873e84bf086c195841d0c920b7406b868f0d0e108c12f441d876619ec2e740f78b6a03dc31f43af81ae0b1c1a9829a843f0ecc32341ff8f1616ea078c0f10ca105de0bb8209100506a611483af0d3903c620e80f10022103c195821e81e3107407880b303fe16d2078c01101e2086c03981a8883b03c420780110be20cc21e4c28704750cc632483b30d6901ce06b80fd01f601cc1e4421f8bfa18fc3c1818d0c9107fe2e7813181161e3a078c0f101ae06a2078c0f10c7e004409881a98d9e1922098c40f0261063606b8131857a1a3a082c6c1066103de35785ce81e3098c05dc5cf0d5e16d2008c0f104ce004408283690e0e193c32187370d6202ec3f0819701ee04c43ec40f783161c4c32640bb81e2099c08287070022193c39b83690c860dbc15b80f70efa10dc240818d035202ea0c6c18d097103de082870701e2099c008864f0e6e1ac41b48643056e10dc24083090c9a03dc00981a9843e096c0c6c197083903de133804b01ee1b640c681a903fd1cde1b48643056e0dbc31c80bd0e6d1df622583090c991cce36781550c791c1e082836f06d200443138195886e0652313c63d02aa191a0ffc44b039e01dc0ff41298252189c14845438e6618ea243c8310c8912160c28189002504c605480af002504163288105042603c413387f902610e6e0c281890aa10dce0c281890a8504c608280f10022084c13382bd026219241b9834d81661fbc11e41318426099c358878902621e62196c72b0d9e192a18bc32d06990416082863f06c620fc008830f8d9e196a098c21f02610416008832b06e6035c15e85cf0726029c34583ad06ba0c5c19840f181e20c3c32984c9020a0dbc1cd8638861f03c442088470bfa133c00887650c9d06ce3b6864e820b1944078c841002204141b4836f036620fc07887390d6506ce0d9830f0722197415b8706861f06cc1b4877c8367211c2fe84cf0d72211c2fe84cf06d215a4304864702920e4c27f848709fa0f442428304820b210408287cf036618fc05987b9050103c61318213047a08ec05480af016603c42a881610fc106ce32483630c7d0416422884100220e4c0aa81490cb615dc30a862f04c6084c32480d7108e1f8412c85fd03f2133c14881b3103a05640458487061e0412423c26304260a1c11e823b01e21f840b088149083004442085c90ca2193c42388498eda17f2423c5af0c9e10ec1b48643056e0dbc31c826b108616ba420c0111082173c2e683690ad51e1610d80690f0a0962421c171108521161c8865e90871cdc0dd80bd032e01a2420c011108216d41b4870090831abc42083690da220fa420c63f06c61b44324483f8c920dbc31b483d8a1213da41dc1ab0fc2034406b821304c604cc12b8817050208fc143818503120a4414f883383fa1dda40ec791047d20561318213102e0a1c26b82810f7702a405787ba828f051c40e480782760514288417782ee0372383c3b30e0d0a5e14b82330c11037606e8224898f086c03484d7102e06b43dd413f827e0f2a008c0110426098c26381ab080e1f843fcc0d101e21e6634c823e898f0044263865104c6084c3cc863f06c602cc11e86490fdf1ee43e7c1910cbd1ee6143879f8f0617f23ccc65104c6084c195839306e6035c3f08259035e06b43c4823d047e1e4414882870a8a197a3c8c05d025203dc00f80508f1302a405785548e8f183c32846b383221902263c6e306de01d426386390c9a1acc3ec871d82d21d6a359c0a9015e03c400981ad0fc1131e1b783690e8e1b8c1b7807506d2131c38e86b28efb0e44325471d84c6084c11e8287029e1e0c19cc5ad06721912263c36904c6084c40b80a9015e03c43f081ad0f76150c26386b88d670e442db83390cb1004635984070ca20044372c3630e7a1922008c4070b9e101c328863f04ce06ac1b980d704b6004437d865683eb10a421583f103e9101e13381ab0dc6112420346b38d661b941b7871d0b92171c0aa85c48e3b0dbc371871d0b5e18e4053875100ea19323a8c17904551c761b786e300ea) (ReplayFast.packedGroup 6 0x18142b283690c6e06a61d981478ae2032c0a486df0d7214040a384cb03e206a214ec43d0ee5069e0578696820f041c31f415587da11dc2044107806e055401080e102f60a1c31786150aee17f40a484cf04161e0c1bb83bd04f61b1c3d7810703a607540eb80cd0a46149428d850b0a3a0164185803b00e105ee136812882ab121c01b413f876e04fa030c26d0d561a9c2a8839b00c104a63558789048608f410c869881fb0be417b8500806f008400885dd067203f42dc8037029e0e4c0a483770f5e0f8a07ec339004209cc00885dd01fa17e437d85e281fb17741b481550bbd03e60d38428806f09b414382150d5620e441480a90a9100860bd802101f2172401b85390ca100de094802101f2172405985af002217840bd829d057e17dc13883250c9a05d41de80bd006e03f207cc0210b5e004407c4129804218e42d78129053a00842d780110bc205ec17985c904e20c962f9837f0c9d0bce07c85ae853b008432840f985ea178207bc771057a1fac1ac81350e1d02ae11184b280df12b4029c6df0a02065c034405188b210aa01cc4b1064603dc11f4021807200843134039804201bc0bd80390322150a01cc01100420bd414e4021802200e42cf832500de05ec01085ad00a2167415f870280a30ecc2cf854f0b46169c0a486df0ae21ae428080c90196132c26681f10e3e19b40ad80170a1a180c29d839506160f32010c0ab0042167201cc05100de0c940bd801101f200e40a780530ac61e0c2e3864704e21a4c2f9842f0ee61912029c7830bbd00e615f85c70b72154c2de85c10766052436286b90a02091c12484cb099a120c0cc80c901960bcc1e68395062614ec286805300710afe05982be81f30bd407c412f84fe04bc14140f980a2004436885de80a301bc192817b00a202ae18f8035016609c42b58771068613bc121868d047a009c02ec21705310146192817b00de0c7c00880510b72052402e85cd061a03e43b882b30156151c227814f05cf133c3fe83bc81f30c7c1c283a307560f343b083ad076a168202ec6ad0e5e20da028c01105ea0b9a010c31f0ae219b405e808b06ae1dc41a183790782017409580f900420142227c3f3089d0b9e2ab85d90baa05240bb867b07620edc2f68443061a11fc241876b0a761444173804500e1113e110868680df1f3c2da833900de16ec19286490b9e1e0c2fe81490f720ecc2bb861509ae20f41c282fd0d721b141e6844f099a092412380cb03360bca313c1910b6d01be03787ce886b0924397872a80df16d4192817b0b76004418f85e70b9e02cc1a082fd0c4e195c037865b07e2168416385fd099e1e8c1da406f8166179c21a806e8c4f0c7c059834105fa134c34187d70b7d01be2b1806f0c3f0a1c2fe45f1811619b22ddc5b500220bd42f3456f888a0fac33c877508ee1dfa192c3250c1e16aa2b6c3130ed213f22acc50109fe1334189419f8406129436f819f0ed10c961a9817b064a183c2ac85c504e2130c1bf842f0c7a17cc3b9863a8ab31d1436f82890c7a065c31d844507d618c4213432586a605ec00885dd0d160eb41d883b70766177c26e829d072615640a486af0b7209c4192814f07c7133c2ea855709fa1eb423f82f307a10c9626b8215050e0f8c11d816502c612cc13f8283064a04be097810c8ad709c426045438ba214e6138868489331a8426082710b9907ee22c81fa807300e403844878c7e105c2e7445f899e17f220dc187031e15521dac20109621cc4124417b82f60dbc328817b06de1b920bdc01102f60ed42f086e30c7216bc1bf864f03f604a2087c10f065d0f8e10a84d70f7620e21e7c5e1082e18e21dac17b0ca10afe138833082f705ec2d585b506d205542d6417b802205ec1a9429d832217a2119c1550c9505ee371836907c6052430786050c3a18dc1d9841b0c7a07ec31d8441076a1ae411986c5028e0f3c14e8499057e05ec1fe4417814e19b21f1c1490bba177c1c983b307950d4e3a3863e833b029404a835103390ce600885e683f711140fd4331842a20e2194c43b0cb50b2e10584cf106a0f8c25242c7842a1a1a0fdc3eb03f610a400281610c350a76123824901920d4212fc47d03bf065c215419d841a091a07bc18f030e14e2037c19d0cde08043de824080cb0bac013834280230044037826701ee03fc03285f910561dec15e8331094e077c327877d0c85077e399864703be18da07fc21304ce097407f81b084bb012c01780b3047e06140c582cb05d506c605980fd047e20a4018818510320a641a140ff8152034407e40f7802201bc032882b01ee03fc13385f90c9a20c432740f780de099c03280110bf203dc39e8137890e191a07fc2670c3d0196032865081ef099c2f8406988fa1dda032c01100de0194133806300d219240d5862d017a0aa2034c1ab04ce035c163828504ba1ac407f829a80cb01bc1338011057a0b1c187864880c700c4019806300ca14dc034829081e3175c22f406f80de03c413580110d0901be07b85af01e209ac008806f00be18e412f85f7036617cc094c6fd0c9901be07b85af0b9203c4008826b0ade15b430686250252190c09b85f30c9a05e436685f7043605e40378257032e105a037c28d051e06c433d806d09060eec03780dd0a2106360538750826f16bc103864e825303c4135801109860cc409b82bc81ef)) (q (ReplayFast.packedGroup 6 0x9f613c815f03410976417807484b7162420c4259899213f420c847d08ba119c245859504af11141f587bf0efd01ce03985330b6e19741bf85e904ca09ac2e8859b03e71204370875c80e701cc29985b70cba0dfc2f4407380e6095a0a5c14b008603a2039c61700e5078621c876e80e7095c0f081570a66166c2e8865d06e210e43b6814f043607cc039864b056e210a0f9c65d065607cc1a6878483e702f406b86ed0c9507860f085330b6d078615e81f3012a10ec12c848103c10966409809484af1f442db41f38fa2166a0e3c3710b3602e62398594803b084c12b825b026601fc34c8189052202e40f9801d038d078e25c804e835f01d441785f2835b0a941f281e304f1007e0d781ad02a2064c00f8100848b133c27e827b09fe125c084812106220c1c189410f87f20fa4250849f021e09ea0f1c4bb03c60ff211dc765050e117a11cc04d020108661b885f281a3135c163812f07020a0a04ac15701a202520fcc3710bf1034610981f90cb606ac12d80d10d3214cc32f883b031219fc3c441f986e220ac1aa80a98a66197204ac21302ae14cc04a81e70cb6197c0548331047e106c06887e104320962054c3eb042602a43c4841b035a06240fb41e786e20d542f9865c812b14cc0ab81e70cb616d432b81f902ea1104152862f0aee1854324831907fe11d422082a507fa1be419780a5012a0e2c1f341e786e20d5432e865906e20d5438e81e684331e440d7829083f30d9c1d741e78ef208e43ec41e18a02055c1b883ad0e9203ec32541cb835611244158365105e12dc0fa80850b86072a0ebc449105620bc1c641cf8dfa16520d8c1570a061c642c882b70ce210bc07941538a6e0f7c02681530201055e30781cf065603e42e485330ca60a1c2fb84cf0026164c0a08157036216bc306862509fe075c2f081f90ca1075e04d84cf04161f4c13d87150d8e042415c81d703c214fc08d83990a35073e30781b10b5e0cac07c85c9002614cc329815702d2194413787790e4e062411d85e1029e086405c876d0c9e112412284b88363183c00986170b25063e0a58518830f061c35d4189842a0f22044c213102e08fc0c7818705b60364142832701121a22014c02904f9055e0d881cf02ae1d1c0c481f90bc209bc0da81e7050e0972145c0c501c9079e0da81e704bb17dc2678233841620d43e986c70e421db43d6827b09fe075408481a104530ae429a852c83cf135c10a8331047612140c580810c9a0a0c23581d103cd07e6024864f0eda053c143877903162044235864c8313185c2d74185842608fc0c481850d32176c06c8327050a022604481f9103d055e0ab81b0841b08343e542178316195a0e7c1b101f217240abc393013605340ab41b3830a06242a641b1802618420d3c37f0b2d065610982650479056e23f853a82af0cd41e882c301d50556225815481f3055c00980f90b1e02643c785ab02b619b42ee415b8092089c2f7863c82af004c307859301f2105c2f0875d0db612743b2864f009205c42d74149862615641e38492828f06ac09640f98ca218fc1c980130b3218fc050871a80bb11241f980f8805701141a84013828e00ac009802100ba1942051c4c9014615c41a4872a828f00ac00986530a6618e2095c4af047d028e10184a50dbe104427e4013802600ac01080a306de09cc04e81270c9e190c083c43701f70adc079c481071d004e015802101f6028c139880f0c9e03cc2e480130eda17da07dc02b0022178401080a306d21b8c32180f30b92004c2fb8639063203ec326810706120b2c327410788920c2432740fb80ea06ca009c273105a0a1c0d386a7002503ce008802b079d034e1f6840c814700ac328407786421bc201bc447081500ae01b802100561f3c02ec5070e1900be15b84470cb500ae01b8021005600bc1b78273013a049c21180b300ba12c438685f906820194277824280bb02cc12e81b106460172017c107006e02cc010826d0662028c017879f0c9100be13680b3063e0d0c1a083a3005e034c26e80fb042e208c1ab8035053203cc0c48077038e0af421081ce81f709b412e81b081a704ac1e0405d847e062c34a402f84da02cc08080fb005e012c12e80d300b9041e01585ce814700ac01b832b00420d8c41f85cf04da1e0c30f8128805700dc0108011020e0dbc139809d024e04d40a486df005615c409f83b30d72032426584cd083a19b40ad80a301fa0a5c1148668827f065432341358bca1b3c2ef412785e60c7c3f5868f0bf204d41e082d3074604763f186e6812702f418f83470e3e19b40ad808b0126028c1a0850b0746148c1ab811d0199041e0838339040600dc093828b0c5e18540d48648824f03841a3831f0c2a15dc36f85710e3e19b40ad80170116024c28583410a460e1409f80cc820f0ce4101803706560d8c145862f0c2a06a441f40dd8a32144440480dc806f041c01b86b2820f041c01b8127072208cc1c883690a85049e01b841700220e442f440778202049c03b8156820f1f3c01bc0370c1e00840838273057e051c407863d05e60be42e282870eda053a17cc4810ae2140436780bd075a0d6c31b414786d218dc0a387390b89051e1d9861d0c0a15940a342bf806e183c083802104e601842e282bf101e18f424085710a021b3c05e83ad0c6e0d6c179c60109850afe03085c50c3a) (ReplayFast.packedGroup 6 0x101c41540a18416133c1de87ad00fa1ec4296851304f601ec066407d8416133c13e883480cf01f403380030bce17f42bb86150c5e082c26780a1106a0ef413c827b0f5a1db427e815f00f6114c08481a10a5214ac285851b100e015c1cc80a50235028600180670bce01f42fe84cf041609ec08483bd00f620d40cc820b0c5e18542bb817280fb019c00185e7082e000c03385e7013e173c14380a902320dfc32d821501fa135c08b810f02760484092864900fa022c12080a10dfa195a050c3eb0b1a106a03ec6150aee135c089807d022a028402b8385071613e422e8443018d04961dd80cb0249031e3e6875f092101f6107831d018e01f2090c121023e1b141244117850e085426b814500aa044c045824102d207ac0f2845d03a213e414183850206045a089c4d70236044c1c2810309f20a0c22e8794821f18542bb85e701fa14640ce85e708861f3408741198906066c3708246821f18542bb80fd04ee016c2978119021e156208cc2cd08e201640ec81e8821f1ecc08740a98b6a16640bd85ce812b08e4036406780ce17f417880670bfa133c3b280a90006173c1318094814f09ac053410f81fa15b2086c433035903ee10e81f681a3099c0a940bb86c2049a057c21d0ab9029e1b482ba806f0fac01b403180621c5a033c09f0152019c0018267015e04a405340af850e029e2e780a700e708ac113817f093a1b8432b876500e5019e04f80fb000602ec14080af00ce0a3413186a70312086c2bc87890cc6059406840fb850e02ee00180ba8153000c2cc40678436135c14386c304c60a0413f86a70a6e0624057816305b20434033866281430e6402c8118813f14cc001865e80e7196c23e81468007028400180730896055c195809f0a061ffc07185d3015203ec0e781c681f7064c28181cf0b9902a628181cf0b2d027e3e881570006027c07080a10cba063c2f4880d0142000c0398157021e0cac0d780a8813f0cac0ab800300e602840958417013e03ea095c12b0bca160c13981ae825709a407dc1f9035e165a050c15700e604ac05080030a06174c22580e303e60a2a071c27309890286001816f014209a4095880d01f5028600180730896055c05080e282df04ac001816f04e609a4145416f82ae01cc00181f90a66166a095c00300e6055c0b7812a8327140c085416f8a06174c22587ff0216171c2dc81c3013e13142c0412b800601cc0ab80e306ca17e4087c26f0a661742027c44b04de062c02781e30256148207dc765099217a2071c1071026192a050c365098501ce03980e301421952071c07302ae05bc281800308921a9436987ff0b9609cc13486450b2a19cc2f140a180e6064c2e580fb0bc6080c08780a10ae2038c0d8410f886e01cc0ab816f0a06000c2ca8273021d03ee0ab816f00e6140c0018269097e1c6421780fa832701cc0ab816f000609bc21b8503021f1c6407dc0fb0c8901ce039816f0326043a0e3c6470ce61792087c10f02ae000c28181c70ffe1c6422482730b2d071e0ab8003038e029c35441c78a06191c2c884491009064e0e38072821f0a94364407382de01cc0ab80030326038408785cd0892063c3ff85b90b8e070e062814f8282026c072410f854a03840ab8503000609bc35287190c8e10f408785e5018a070c1de814e838709bc38e8188821f09bc338846b0386053c267810e8387084c0c488390386037a0c9c50303261a943fd8596813f09cc137858081230a9421e83e907f2024404f83e6832716042e683710c4505be0c9800302ae05bc32c85cb0396038405088130caa063c33685e28397132400181570b2a0dc4139880f0eca19520b7c00302ae08cc07084730ba2093c32e818f0bd2080c05086330c3215ec152843d02de0fa20c7c269039504f609e818e8467000c119827304d21604145c4170b0508ce001815708e6166c2e88371101e075e127865c838f029c3b2849d044d064e0e3800302ae064c119826f078a11cc32e81d7101e050404d85e905160b5a0e3c00302ae09bc0e3880f0466197432a8467050b106432e423380e6064e3e8865880e7120421b84148007064c195815700e6000c119859d050a028428181410eba12840e785b309020b02142c32b04661674281857f0de6105c2cf42338a0608cc0a781cf0f4908ce26b8287056213d417783a108ee1e82001c193050a000c119859c852f1cec2f542338e761b6a001c15700e6140c0c98003029e133c14283c5052e04bc119859e852f16c4152809b0f4d0a160c9857f0b620a142ce873b0eb50a160ab80730a061fea12ec5030007135c14384f709ea0bbc1d08002825f09941aa400d8b720dfc2e6400388f6115c10a8283025e000c00680810fe506c60a080ea8327185c0d8402381be008c0b0819281cf099407341fb84ca1e1a0d8c6af0361073e12e86a08363055c0398503065606c40e781fb034e055c142815706e2140c1bf849882e7133c27e847f088609140b984710cd10a1628187fb0b71069e0d3858283f707ec1b286a0839f055c0398503039e1fec37e85ca8363055c039850306561bcc2c08265098206c4417859700ea073a0dbc2f70e5506363e387c480e714cc2db86170a6616dc039859b050a055c0c68659043211141f5826b0bd21c7c36f8169032e06dc2fa428582ae14cc2db80730ba209c410c86fd0cb1)))) (q (q (q (ReplayFast.packedGroup 6 0x4c135837b0fa2190201dc011003a171201cc3710025001e0088581007215fc01d805f0b36001c02985910006163c03285830b16161c2a5806f0352164a037c44b0a0612f2029c44b0006163c03285830ffe164c38882bd061a1b7c0cb812d0e3e11f40b48530800f00442c080390afe00ec02f8595010e166c12785970892000c2c784bd0a06164c1d9834700ca160c2f88077000e01bc1a040078756001c1f88052810f004402f859b007600e42bf85810006163c0328595049e165c22484bd0a0616442c185870a961b7c0498570810b0c7c1fa87ff0c0213c2032c82b04d20d54032405f807600e42bf85810006163c26484730b2a112c149858300a2164405186df09fa165c0cb847d02590146264831f104d00ee01c857f0b02000c2c7858b0b0e152c1b583610b26164401d81a90b0500ee1b0845906d6164c13484310122165c22481ab096e07d404281c90a9900e62c080390fa2166c01d82f50b0500ee01d80030b1e017c2c9866b0b2e1a842f9844307d611142f6847d04ae109c273847908ee0944028405f8006163c28183a7097a00ec22285970eda161410d84d709e6100423c847700a31a04003403b80ce165201cc5810006163c1b583610b261b442c8401f85c2021a008c01d0022007c31f859904c609b435180af0bce004c05985770c2a0dfc32d80390cae0fac221803b0cbe01dc1d385270bae0d1427c82a1050e17f410584cf048a091c27e848d032e1ba201dc4430026137c282872b075a11bc2728497070a0c0c1ec4039802602cc239865f074e0d141508021887e05d423583fe803f09c42c7803b04e200842c9801f0b3609bc2bf82650072069c222856f07d61a840288459063e1dc427484eb096608b43bf4051814a08dc1178187081611e42738337096500ee138859504e209bc033857e807309c41b0805e804309c400f859b04de15fc1b58503074e008411a84bd00ce03c42ca402189ee13ec254875305da0cfa00fc26504e209bc2bf8259034d004600e801f004218fc2bc80b300260db4008865f074e19f41a084b1103608fc2da841b00ce195a008c01f003a008431f801100260db405985790b6a206c0664011803e0074010863f0166132400885e700260db42bc84730cae1c8c20d83230cfa0d0c1c2840509fa1afc23e866f048e10d432d819700a1008600f803b004200e4009836f01660dec2be85b7103617e4054403980260dbc05c85f9016600e4066c34101870e142a240b99026096c1b780b3013a15d440d80a9868202a408083d70ff502a602582ea8043007c00881b50fa200841bd85e906fe197410c809f8cb2019e221806188d605d41ff81bf0586125a01dc01d003e00440098371007616ac030880f0c7a204c11d86408077004c01d837b0c8100ee00980270c7a086402b402786fe177200fc011003a163c2cc801f0afe009c407859700ce166c01d876d0b09019e013801f0afe203c4098596804f007c2bf836b06c2164c2c880270b3600ec3c185848077062419880ad0365007e01d859b003e165c03385f309860d542ca842f0ee6164a033c36b06c2164c02fc73d0b2100ee26f803b0b261a141b087410b2100ee1b5801f0076165a00fc40f034d004600e801f013e017c31f85b501fe0db4008405f813e007c00e806701520dbc07f85b700b6017a054c64106f60042033c213102e007404f801f0992019c33a836f069e03fc2c484e080cf16ac05488130c7901962c980bb00ce165a013c36b0322164a00fc213003a06d43e8809f00ca18fc2bc865f016608fc19885fd099e1d9432d80af075e004c1d3867d068a1adc20d8027003e14f40998833052102be1b6802080cb027c0da806506f60082032c01d0fa2027c0578213102e06d4320865d016619d4349836f069e029c11f8507085e196422c8065003e12b4216847d082902be109881700261bcc1bd8641069e078432c409f803a1f442c785990b36016c2c9809f0b2e02bc1b0879d0be610bc3b98594815f016c2c982130b2202bc05287390479029605a80ad0a99027e02d85930426205c033831f0eda16140c483310d0e135c0b2845a81230d84033c6cf0b21016e1b5812e80af11cc31d403b8be602e200dc20b0d8e07540e9807d0a5214b4285805b014a015c0c082ab0076006a02cc11f00f600a200ec05900ce026c00e8091000619b4039c0730bcd024600185ce80b3019c00e809b000601562e7878f0b69007608b840f022a0d1c00e80030bce055c1e28067019a01542fe820b099e1f4c13d87ad09fe0424114807c80ab045c08a8003019a16d404f805900aa195a02cc3eb088e062c16382ff0811015604f828709ae019c04d811502ae053c05e805509ea13e41c283d307aa041202ac45d00ce007400185e70282026c0a780c3013e0a1c10a862f0c2a15dc089805500b215643d98090822f00740018115068e179c32d862f0c2a019c04d848102ae0f140a780c30eca140424d84cb099a1ed417182ce822b007400185e70c92070c033410f8dc21c5200ec0670006027c06685b504c20384195810f0c9204540d5801d0662061208ac2610426196c240876d0a0217f41d682870c6a0af43e0410f80ce027c00180cd0b6a098410981410136053c08786eb0cb5043e240876d0a0217f41a58189072e085a066c61700cd031e1b283548153) (ReplayFast.packedGroup 6 0x13c0cb824c813b112c149818b0fb20cec05a80ad053e102a01ac31f006a1a3c3f580db01b20de41be86e705660a643ef8560812f0c7c01a821b057a03dc34787eb01b601fc1bc84db0dce0acc25983ef0531025632185e10496193a03ec459002a088c110829a80bb01743ba854909b201f2048c36b063e1fac3a187da803f10a4129801e802b0c7c25984d901260f4c00a401f87d6111400f4089863e1b542df82de80fb0c8c055404d818a013203bc3eb088a011c221869b037a05a40cb85f480db0314023874c80d70eb43f5406784ca0222032c0030b55015e04c867680271f4400980410cb1014e0bf85ea808305fc2f580048027004c00280e10fa21744029836100ae010415e80650b6e09bc40740658fa2027a02bc3610ef6015c2db882b0c0219743f584810ead015e3bd842f0f1a1962029c7d10cb2174400980050c96014c2db826f00ca17a406280570552194a02bc36b101e015a032c7d100a616dc32580650ca60ecc024865d056e0c5a032c7d100a616dc3258659000a03840c7805786121972029c7d1000a014c02b85e880bf200435c40578c9603142bd86190c6619640238441037a066c074814b027a1f2410640538fa2001432c844103f61742026c7290e29012e15984b4808b182435c860c80830d84268403b86c20c7c3f580db05a60de408e402b8c7605e42f540138006015c3204011818a043c12f824c800f0e7c3144005800e004401585cf008a014c02585b50b32004c1b683a7009a0fbc020805f0bce17f40ac80050aee18540be876d01420ef43d6803a8083001c02585b5008a166401580110b9e004c1b68053074e01341f7800502d218bc2bb8615044201042f386df032e07740b381db0912019432d8447104101962b88481086e03cc3b28501092a104c24d8123060e0c440cf404b800e004402585ce80bf001c00281690b32099c0d280fa80a7001c028c7d10cbd013602f867d0aa9012e0b88004808b001400380110b9e05fc32b403b80fa03243db40058022001c2e78067000e00ec2cc8013000a00ac020c36d00ca192422c831b020e196a002c04d0076001c2cc802b00260db4032845904ce0e9c33e8579008217f426787650cb606ac31680d5008a001402580b1056600c408084b1085a05440fe870a808b155429e83f3052207f42164041800e166401d82670056004c1b6857904360104029828f051a054404a40418436001c32b843d009a00ec00885cf0b3200ac009836d00ca116413383a70cfa02c42aa81a508d6093c32d83f3089e131c2168133064203b423e83c307b60c0c247403b800e00442e7806d000e166401580110b9e004c02683a706da19f4028805f0aaa05642da862f0aee185401d8649088608940dd81bf04121b1437081f1008201141dd850e80bf0abc02f4051800e195c00385b5088200442e7802b0b32004c02683a706da0cac31785770c2a024416e874e809b001c00885cf00ce00ac02880070cbe132400885cf0b32138c1c2806b009a01b636685fc809b099c009836d0af20a3c146815100da0134405810080d7004c1b6880b0fe2014a033c71f0bcd01961ce80d7057a06ac316405f81620d12029c36d01a10146003865f0022173c31785770c2a16d426480768077086c18f839d0dce00e618082bc8057001c006c01d0c7d001e003803900be003413985f8801b017c01d8011000e00e40068013012e0274015859f0b661a8422283eb0a0601442db402b801a004c01c80650a061a8431586130bca0af402984430c8e1b7c2b880c9019600ac1c3405180a211642ff4065801a00e40098065018619742f486a1088a0fac1e986df0ae2065c05e842908b20c7c1ab406580ca197422283eb00ce0d1c22c80a480cf0cac098806a80cb019c1a3845900ca029e22283eb014b1dd42128679014711543bf4065836e15cc30982850e56118403240678026019c18f80510ee2179410c80ef0faa0d5a033c0670c8d0276009826b0fa2079a04bc0070076004c01c840f012e140c15e8053013a041c2d6409d890210e43b685fd09ae199c22e8490812f0044003803b00be00343e882070b6d024e25484d909b6021e156833e801b00e42ce8013001a173435085030ba2019e26484fd08fa106422e848b04ad0036009859d081e1f442e885030cea003202fc0070072004c3e880670cb2017c2d8827306a9017e0338011000e00ec02f80130fa2196428186750bc60e9c01c80870caa0dec22186df032e01a426984d50bae150407a83e080d30e9c333809708ba12b418f80690921021e003803b00ce004c3e886590a0619d41bf85e280cf1f4400880070076017c0338013013a09cc1bd81d680cf0044003803b00be1f44043809300ce167c39d871e805701040154093802619d413586910a0610bc31986190af616dc32e80a70c9602460bc82250e4a06ec36286e1008a07c41dd80dc810f0044003803b049e017a032c3b908da019202fc5cb002611cc2e885030e1a019c2ce40538a061a7c1fa80ef0d1d00ee00380390076004c00180530bba017c3e886410a061a8431e80870896038a043c37f0b5501de39584190a8a13f422882e506ea01960bb853a80bf000c01c80530bba004c31d805f0c82140c14485ab04e6203c38c863d061218da02fc00300a61774409863d0512188c2d540538006)) (q (ReplayFast.packedGroup 6 0x1124048863a8033003c00b8013000a000c31b85c5003219cc04f40198006015c2e280050c6e18ec070855b0bba0c240c7863c801f005c009826f001e042c0c581890bfa000c3b6863d006e1dfc30d84ed004a090a007c00f0031009e105843d061a133c1d483b1106a0ef436384fd058a02fc0af847f05290066001863b053a18e2007c01704de004c28186a5000618f442484d7050e08540c4833109ee0bbc27a839b0742020400784570505005e009800501c2005c00c8027000616ac1b0831f00be16bc186803b00ca022401a85fd057a133c1d4844507d617cc1d6835709fa09543d5403b802e00640098027000616ac1b0805f063e00140708045009a17f4173859e804f006400b8013000a038401383610076017c0328051006901961b08275012d017e1b085030ffe0e9c373806d080500ee00b80190026009c00280e100760134388805180ee0af2026c36104ca00d42f982bc808b00ec18f8089058e1c441f582bc80770d8428180c707ea0e9c11a806d09ed009e0028093000a004c00b8019004e185c31c8443061a159c24a82b5090201d431e40278a06031c0e7861704ca009c31e402b861a008e0a680990bd60ea41138183076212742d2866102b613f200cc019000a004c00b80230fd216bc3b985b08047140c1b2802b0006008c2d5402b86ca031c281802b00c9008e02f80448033001400b80190076110c01180470282038402685670fba0ad4388404d80c2193201dc023028200ec2b387ed056a01aa01dc07d0b91008e2218047003a18ec2b286050c7205341868759037e1fb424a82a307ee0edc1d886cb0625006600b8013000a140c1b280190bfa008c01d8045863e1f941d3833f05da1e4a01dc6170099008e1b280c70a06008c015c31f07ea1f941d3833f046a0bb427d40238006110c030863a8033140c070825d0076014200bc013000a008c01585fd002e000c2d580710a060dac35087a4802f005c02284cf00d200643b686b900ee193a036c4a909a613540434017802e011630b80a508b201d43b6863c805700ac2d68071000616ac281836b0d42041c2d9402b8056024c02281a300d1016e09a85e08033110c02386090ad2190c18685670eb2050c0df84950032023c0b684810591011626b850306d6199c350845d08861a6c248848102e21732015c4d7050e0854022845901c201b4015856f012a029c09a40458a061fdc30b84f705de13d41d08477054d008e0098005004601142fe405781f21712026c0570b890116022804d00b601c62d680a30b5d016e02d804700d21e0c392864c809b0114026859d0e761b32026c045008e01341d3836b0a06133c03c81390f460f7202dc64508d2171a026c0030b8a11a431d4045809a01142d687830b5d011602680178886011c2678141037e03a407e80eb0fba06f400b80450dde145c062831100e2190c08883d0809b013402d80a50b5a1c842cf40a5899e011c0a08079874e0dac28184ff01d60eb404583dd07b21b741748079062901b600180a50c6d013600185ab0c76011c22085ab0c0e18ea011c023009901a62e380a30b91018e0a687ec809b0a5c026405f8a060dac25e842f089a135c02f82970b39017e02381bd032e01a2011c4d7050e008c3fb80e1042a00ac031805f0b5e01b4321405f8fd202a402f85ac8153053402387ed037e0ecc3c040a78e0202541bf814d043e1fb2031c5e30fce167a015c2650ef2065403180df02c2116a011c023000616ac01585c48047038401180030b5618dc03685dc814b18e4051c14d1049008e10a828704ca1de4011819481431a1c111829a813f177407c85030ba5025e2f982bd0e21022618f836109ae086c34383eb057a025c1d380888127000c2d581a30b890246127863c8077135c1b0831f01221a7c25e8275043600ec343841f057901f63f4807c8123140c28a407d808e06fc0bc84630c99014602680f900061ffc31d85ab085e1e32026c59d0fce172a009c01300a100be026802f00cf013400882b70cb5007e0b587c7037210bc0ef8328800f0c7c00f8007007313642df401f86be0c7c37380390125005634686348027001400987d1002a007c225806700060242033c0e10c96019c2f48673018a027c2e840678ca6192c1d9845906360cb432e401f8fa2005400980050b6e007c03e85fd00ce17a4001864106c20c7c1734067899e011c329814d01d202f40a1808b00ce174407c84ff06c20c7c396407d8b6e194c070807d0006190438882b50acd01f6329807d088a1c24048c64106c2141c25e407d800619041b08096803f00143e880150ca6192c1d9814d0fda194a00ac7d10026001407080030c820dac00a844b052617a400f831f0fb6024415e83eb0dae01f4052401f8fa2004c00a80030c82001422c864b0142007c32e40a188960dac1f5880f05aa1dd421281c10145007e15b80030c820dac2258293009a17a200ac7d1000619041b58013000a03842db801f0bd2028418f837f0cba0fac2f986a104ea0054052c2e70bf9005610a8014814317a42db84590c96092c053865c803f1f44001864106d6004c00280a10bfa086c00f80a5057a0fac00a86a0814b0c7c36a8093074a1f0c23285be8127024c044401f88b2007a050c76d00ee197200fc0030c820dac221804701ce1744103865d088a0fac00f85f2813f) (ReplayFast.packedGroup 5 0x304000852d099e1d943d684430319002600180050c92004c26b80090ca205341d98023107a0e141e540238006002432880050022192422c862f0aee185400982870b9e06a404c85e700aa0c6c18740098012000c2e780050132004422c864900aa00bc039400f8eca196a004c0030026135c0088005042a0a1c08a863f074e13e4293800908360624120808b0282003c37a85b48033018c328401782fe1b32008c0030cae004402085ce8023004400b85fc802b084c1308014802f000c26786570c921d9432d843d001615dc30a800501c211ac39082450bce0804250826103560fec06f81cc8023004c0058003000a085414381150c7e00540a0800f8006192400282610bce031422c80e50116019c0e282408017000c00285b50fce195a001c013000a038400b80030016003c1b0831f002202ec1348711057a180400c83eb0dae008c2fe84cf004a009c0a684fd09fe11f41d6870510420d5c1c2829b00fe1dc2013c8270bc1009617385b88047113c0504019800a038400980170006003c0088361017609a438882bd056a002c18f80190bfa133c0138025104e008a013c5cb0b82154c2e480270b71006600c80250ab6008e2f185d90baa155c015401982820c7c22784d70b9216e4186831f07520eb41ab83b50e0a12cc1c2803080230d84281871904d20212007c00b0006005c0098005001e006400885fd002211640118033005a028c10287150bc100b62ef802d05f500ce22c831b006a0bea008c03708960044225845900660fac36b877500ba05540b4871e806700d422c85df006600b62fd82d4802311642e385b9002200b201bc459063600cc01ac0a3020e193a019c13f0c8500b621185c88033005c007800300260dac037400f8016005c002800f0031008e0ff85c880330064024802301461724012c55b0bc1008e31086090ad21914321802b0b8d0066253813700321b3c211830d0c5615cc309802280331724127864e801f002c0018017002600141b5835504d2140c25e84490032003c06280250ae2172a012c30900a6173200cc5b90bc6093c2f2400f8c8a014c2e3400b8006005c009826f001e02ec00980170006003c137800501c2116400c844b009e062c0cb803302aa06242fe800b0cca20d402d400b8016027200cc013002e000c00280190bfa003c22c8035004a103c01b87830c8a0c340a684cf0f06188430485690bbe0ea401383b1005a13f4330851f02b500de22486430022178201ac459004a11241c64025899e129c21e846b0eca1cd43274019801e09bc14381890d1a12140518372801f09bc2554003802e004c00780190006015c2e287ff0896))) (q (q (ReplayFast.packedGroup 4 0x460018009053a1942005c003001e0024328800500020d1c31785770c2a004c2da801b0016004400e85fc80230c7c26b8215107a00e417e400f800a000c0048651029a004c00083470c5e15dc30a82870bfa133c008801b063e00742da800f0bce20d41de84ff09fa065c05e83ad08fa04b415e835c803b1ebc267814d008e1bd401e860b01d202343aa8029019e074c29182790422142a00dc00300120d4a008c0030012194414e8656801f09840c2808b016a02b40728555017a1ac2004c01300020d1c0018579000a0384004801d0c7e0b741d3835f00960cfc007879700da0fbc15682d1077e0e0c0418356801f000c00083470026002400e82dd0c7e0d7c1d3833f0fca0bb427c84d70bfa195c21e80610b6a005400740098006004c00083470af2002400e863f05ba0e9c1af83f5009601b411885608013000c00982870bfa00042bc865700120e9c18f835f00960cfc150800300260a1c2fe80010eda008432d85b50cfe003e17385e68013001400186570282133c00083470c5e15dc30a863f054a026c30b814f01d60ccc02184a3063a09e413d810d0f62006c0e980588003001400180090bfa133c00884590c9200042da802f0bce0c6c0074001801217f42678003000a050427e847d0c9211642bb8615008e00f400f80e90e42) (ReplayFast.packedGroup 3 0x4c005800107ea022c1af83a70012173c00385fd063e1e3c00b85b50cae1db4173806d001a196a007c08f00f60392006c5a90bcd001e00180050026050400485cf0132001c32880eb00860e2426b85770c2a006438286610a120edc1c287a90291001e00680050006004c000800b063e002407083a706be0fd415980b70446001a006c0030012173c00280530cad002e001800c8013000400185770c2a004c00280090ca20534007800b00360c7c00a85e70022195c0c5801d0bfa133c10582e7106a09e413d84ff09fa07b408183ad08a60c141c183d10a4e0e142af833b0d79007626b8215107a090417e833d01a5)) (q (ReplayFast.packedGroup 1 0x18542bb862f0012173c00385fd099e08140008651029a09ec36384fd09fe00fc007845303de0ec418283d100160574366400b8a1a0e5429d40018006) (ReplayFast.packedGroup 0 0x50006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok810031 : (runProg 6 (evenMask 217) (s810031,get4 s810031 0) p810031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h36 h44 h56 h58 h59 h63 h64 h100 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u24 := (R u56 (R u32 (R u22 Z1197 22) 32) 56)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u160 := (R (R u32 (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) 32) u64 64)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u130 := (R Z3330 u207 207)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s810031 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1235,Z2568,Z4082⟩,⟨(R u65 Z418 65),Z1496,(R u63 (R u56 Z2811 56) 63),(R u65 Z418 65)⟩,⟨Z598,(R u101 (R u71 Z2000 71) 101),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),Z598⟩,⟨(R u22 Z883 22),(R u101 Z2320 101),Z3942,(R u22 Z883 22)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1279 121),Z2630,Z4116⟩,⟨Z456,Z1712,(R u57 Z2927 57),Z456⟩,⟨(R u7 Z720 7),(R u121 Z2096 121),Z3390,(R u7 Z720 7)⟩,⟨Z940,Z2358,Z3983,Z940⟩⟩,⟨⟨(R u36 Z157 36),(R Z1339 u122 122),(R u36 Z2663 36),Z4138⟩,⟨Z497,(R u36 Z1825 36),(R (R Z3101 u122 122) u123 123),Z497⟩,⟨(R u32 (R u14 Z770 14) 32),(R Z2166 u122 122),Z3755,(R u32 (R u14 Z770 14) 32)⟩,⟨Z998,(R Z2432 u127 127),Z4023,Z998⟩⟩,⟨⟨(R u71 Z322 71),Z1422,(R u56 Z2755 56),(R u71 Z322 71)⟩,⟨Z546,(R u37 Z1907 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z546⟩,⟨(R u65 Z840 65),Z2252,Z3918,(R u65 Z840 65)⟩,⟨(R u22 Z1082 22),Z2487,Z4043,(R u22 Z1082 22)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1245 57),(R Z2589 u122 122),Z4087⟩,⟨Z436,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z2856 u120 120) u127 127),Z436⟩,⟨(R u14 Z609 14),(R u56 Z2025 56),(R (R (R Z3315 u96 96) u120 120) u127 127),(R u14 Z609 14)⟩,⟨Z904,(R u14 Z2333 14),Z3947,Z904⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2644 u123 123),Z4121⟩,⟨Z469,(R u36 Z1728 36),(R u121 Z2940 121),Z469⟩,⟨(R u71 Z739 71),Z2112,Z3500,(R u71 Z739 71)⟩,⟨Z948,Z2369,Z3989,Z948⟩⟩,⟨⟨Z179,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2682,(R Z4144 u60 60)⟩,⟨Z509,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u63 (R u57 Z3106 57) 63),Z509⟩,⟨(R u32 (R u14 Z774 14) 32),Z2183,Z3868,(R u32 (R u14 Z774 14) 32)⟩,⟨Z1018,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4027,Z1018⟩⟩,⟨⟨(R u71 Z331 71),Z1429,(R u56 Z2765 56),(R u71 Z331 71)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 Z1932 101),Z3187,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z864,Z2259,Z3923,Z864⟩,⟨(R (R (R (R u22 Z1100 22) u24 24) u30 30) u150 150),(R u57 Z2497 57),Z4048,(R (R (R (R u22 Z1100 22) u24 24) u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1253 57),Z2607,Z4092⟩,⟨Z444,(R (R Z1603 u96 96) u127 127),(R (R (R u56 (R Z2881 u24 24) 56) u64 64) u184 184),Z444⟩,⟨(R u14 Z670 14),(R u56 (R u36 Z2030 36) 56),Z3325,(R u14 Z670 14)⟩,⟨(R Z912 u86 86),Z2341,Z3952,(R Z912 u86 86)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1320,(R u56 Z2648 56),(R Z4127 u60 60)⟩,⟨Z481,(R Z1760 u100 100),(R u121 Z2944 121),Z481⟩,⟨(R u71 Z746 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3613,(R u71 Z746 71)⟩,⟨Z964,(R u63 Z2385 63),Z3993,Z964⟩⟩,⟨⟨(R Z190 u100 100),Z1369,(R u37 Z2703 37),(R Z4150 u60 60)⟩,⟨Z522,(R u101 Z1889 101),(R u57 Z3124 57),Z522⟩,⟨Z791,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3900,Z791⟩,⟨Z1023,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4032,Z1023⟩⟩,⟨⟨(R (R Z360 u24 24) u136 136),Z1436,(R u56 (R u22 Z2769 22) 56),(R (R Z360 u24 24) u136 136)⟩,⟨Z576,Z1958,Z3204,Z576⟩,⟨(R u22 Z875 22),Z2268,Z3928,(R u22 Z875 22)⟩,⟨(R u7 Z1148 7),(R u121 Z2525 121),Z4055,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1271 121),(R (R Z2616 u59 59) u179 179),Z4099⟩,⟨(R u14 Z452 14),(R u101 (R u65 Z1692 65) 101),(R u57 Z2923 57),(R u14 Z452 14)⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),(R u57 Z2067 57),Z3384,(R (R (R u14 Z677 14) u30 30) u142 142)⟩,⟨Z919,(R u14 Z2347 14),(R Z3957 u60 60),Z919⟩⟩,⟨⟨Z153,Z1331,(R u56 Z2654 56),Z4133⟩,⟨(R Z488 u78 78),Z1791,Z3097,(R Z488 u78 78)⟩,⟨Z758,Z2154,Z3663,Z758⟩,⟨(R (R (R Z991 u24 24) u28 28) u148 148),(R u63 Z2394 63),Z4017,(R (R (R Z991 u24 24) u28 28) u148 148)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R Z1390 u123 123),(R u101 Z2740 101),Z4156⟩,⟨Z535,(R u101 Z1898 101),(R u121 Z3149 121),Z535⟩,⟨Z811,(R Z2220 u123 123),Z3906,Z811⟩,⟨(R Z1049 u5 5),Z2482,Z4039,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1469 u30 30) u31 31) u157 157),Z2796,(R u71 Z369 71)⟩,⟨Z594,(R u37 (R u7 Z1974 7) 37),(R Z3209 u122 122),Z594⟩,⟨Z879,(R u101 Z2304 101),(R Z3934 u60 60),Z879⟩,⟨(R u71 Z1172 71),(R (R Z2562 u58 58) u178 178),Z4059,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1239 57),Z2579,Z4084⟩,⟨(R u65 Z424 65),Z1498,(R u63 (R u56 Z2815 56) 63),(R u65 Z424 65)⟩,⟨Z599,Z2011,Z3302,Z599⟩,⟨Z884,Z2325,Z3943,Z884⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1280 121),Z2636,Z4117⟩,⟨(R u14 Z457 14),(R u36 Z1724 36),(R u57 Z2928 57),(R u14 Z457 14)⟩,⟨(R u7 Z723 7),(R u121 Z2100 121),Z3424,(R u7 Z723 7)⟩,⟨Z943,Z2361,Z3985,Z943⟩⟩,⟨⟨(R u36 Z159 36),(R Z1340 u122 122),(R u56 (R u36 Z2666 36) 56),Z4140⟩,⟨Z499,(R u36 Z1831 36),(R (R Z3102 u122 122) u123 123),Z499⟩,⟨(R u14 Z771 14),(R Z2167 u122 122),Z3756,(R u14 Z771 14)⟩,⟨Z1000,(R Z2434 u127 127),Z4024,Z1000⟩⟩,⟨⟨(R u71 Z327 71),Z1423,(R u56 (R u22 Z2757 22) 56),(R u71 Z327 71)⟩,⟨Z548,(R u37 Z1910 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z548⟩,⟨(R u65 Z843 65),Z2253,Z3920,(R u65 Z843 65)⟩,⟨(R u22 Z1083 22),Z2488,Z4044,(R u22 Z1083 22)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1248 57),(R Z2591 u122 122),Z4088⟩,⟨Z440,(R (R (R Z1550 u78 78) u86 86) u96 96),(R u56 Z2860 56),Z440⟩,⟨Z644,Z2026,Z3319,Z644⟩,⟨Z905,(R u14 Z2336 14),Z3949,Z905⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2645 u123 123),Z4122⟩,⟨Z470,Z1732,(R u121 Z2941 121),Z470⟩,⟨(R u71 Z740 71),Z2117,Z3501,(R u71 Z740 71)⟩,⟨Z952,Z2372,Z3990,Z952⟩⟩,⟨⟨Z181,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2688,Z4145⟩,⟨Z512,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u63 (R u57 Z3116 57) 63),Z512⟩,⟨(R u32 Z775 32),Z2188,Z3895,(R u32 Z775 32)⟩,⟨Z1020,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4028,Z1020⟩⟩,⟨⟨(R u71 Z332 71),Z1430,(R u56 (R u22 Z2766 22) 56),(R u71 Z332 71)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z1936 101),Z3198,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u22 Z865 22),Z2261,Z3924,(R u22 Z865 22)⟩,⟨(R (R (R (R u22 Z1102 22) u24 24) u30 30) u150 150),(R u121 Z2516 121),Z4051,(R (R (R (R u22 Z1102 22) u24 24) u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1265 121),Z2610,Z4093⟩,⟨(R u14 Z446 14),(R (R Z1604 u96 96) u127 127),(R (R (R u56 (R Z2883 u24 24) 56) u64 64) u184 184),(R u14 Z446 14)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R u56 Z2031 56),Z3326,(R (R (R u14 Z673 14) u30 30) u142 142)⟩,⟨(R Z913 u86 86),(R u14 Z2342 14),Z3953,(R Z913 u86 86)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1325,(R u36 Z2650 36),Z4128⟩,⟨Z482,(R Z1761 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z482⟩,⟨(R u71 Z748 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3644,(R u71 Z748 71)⟩,⟨Z966,(R u63 Z2388 63),Z3994,Z966⟩⟩,⟨⟨(R u14 Z258 14),Z1372,(R u37 Z2716 37),Z4151⟩,⟨Z523,(R u101 Z1891 101),(R u121 Z3136 121),Z523⟩,⟨Z802,Z2205,Z3903,Z802⟩,⟨(R u22 Z1025 22),Z2464,Z4034,(R u22 Z1025 22)⟩⟩,⟨⟨(R u71 Z365 71),Z1440,(R u22 Z2771 22),(R u71 Z365 71)⟩,⟨Z577,(R u37 (R u7 Z1962 7) 37),(R Z3205 u122 122),Z577⟩,⟨(R u22 Z876 22),(R Z2270 u100 100),Z3929,(R u22 Z876 22)⟩,⟨(R u71 Z1163 71),(R u121 Z2529 121),Z4056,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u121 Z1274 121),(R (R Z2618 u59 59) u179 179),Z4100⟩,⟨(R u14 Z453 14),(R u101 (R u65 Z1698 65) 101),(R u57 Z2924 57),(R u14 Z453 14)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R u57 Z2070 57),Z3385,(R (R (R u14 Z678 14) u30 30) u142 142)⟩,⟨Z922,(R u14 Z2348 14),Z3958,Z922⟩⟩,⟨⟨(R u36 Z154 36),(R Z1336 u122 122),(R u36 Z2657 36),Z4134⟩,⟨(R Z491 u78 78),(R Z1813 u100 100),Z3098,(R Z491 u78 78)⟩,⟨(R u32 (R u14 Z761 14) 32),Z2158,Z3665,(R u32 (R u14 Z761 14) 32)⟩,⟨(R (R (R Z992 u24 24) u28 28) u148 148),(R u63 Z2401 63),Z4018,(R (R (R Z992 u24 24) u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1391 u123 123),(R u101 Z2742 101),(R Z4159 u60 60)⟩,⟨Z538,(R u101 Z1899 101),(R u121 Z3150 121),Z538⟩,⟨(R u1 Z814 1),(R Z2221 u123 123),Z3907,(R u1 Z814 1)⟩,⟨Z1060,Z2483,Z4040,Z1060⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1470 u30 30) u31 31) u157 157),(R (R Z2802 u86 86) u120 120),(R u1 Z398 1)⟩,⟨Z595,(R u101 (R u71 Z1988 71) 101),(R Z3210 u122 122),Z595⟩,⟨Z880,(R u101 Z2311 101),Z3935,Z880⟩,⟨(R u71 Z1174 71),(R (R Z2563 u58 58) u178 178),Z4060,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1242 57),Z2583,Z4085⟩,⟨(R u65 Z428 65),Z1499,(R u63 Z2817 63),(R u65 Z428 65)⟩,⟨(R u14 Z602 14),(R u36 Z2022 36),(R (R (R Z3312 u96 96) u120 120) u127 127),(R u14 Z602 14)⟩,⟨Z892,Z2329,Z3944,Z892⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2641 u123 123),Z4118⟩,⟨(R u14 Z458 14),(R u36 Z1726 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u14 Z458 14)⟩,⟨(R (R Z728 u31 31) u143 143),(R u121 Z2102 121),Z3427,(R (R Z728 u31 31) u143 143)⟩,⟨Z945,Z2366,Z3986,Z945⟩⟩,⟨⟨(R u36 Z160 36),Z1341,Z2675,Z4141⟩,⟨Z503,(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z3104 u122 122),Z503⟩,⟨(R u32 (R u14 Z772 14) 32),(R Z2169 u122 122),Z3823,(R u32 (R u14 Z772 14) 32)⟩,⟨Z1011,Z2435,Z4025,Z1011⟩⟩,⟨⟨(R u71 Z328 71),Z1424,Z2758,(R u71 Z328 71)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 Z1913 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z847 65),Z2255,Z3921,(R u65 Z847 65)⟩,⟨(R (R (R (R u22 Z1097 22) u24 24) u30 30) u150 150),(R u57 Z2490 57),Z4045,(R (R (R (R u22 Z1097 22) u24 24) u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1250 57),(R Z2592 u122 122),Z4089⟩,⟨(R u14 Z441 14),Z1590,(R u56 Z2862 56),(R u14 Z441 14)⟩,⟨(R (R Z647 u69 69) u78 78),(R u56 (R u36 Z2028 36) 56),Z3321,(R (R Z647 u69 69) u78 78)⟩,⟨Z906,(R u14 Z2339 14),Z3950,Z906⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1316,(R Z2646 u123 123),Z4123⟩,⟨Z476,Z1755,(R u121 Z2942 121),Z476⟩,⟨(R u71 Z742 71),Z2135,Z3505,(R u71 Z742 71)⟩,⟨Z958,Z2382,Z3991,Z958⟩⟩,⟨⟨Z184,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R Z2696 u100 100) u120 120),Z4147⟩,⟨Z515,(R u37 Z1876 37),(R u63 (R u57 Z3117 57) 63),Z515⟩,⟨(R u32 Z777 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3896,(R u32 Z777 32)⟩,⟨Z1021,(R (R Z2459 u64 64) u176 176),Z4029,Z1021⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1434,(R u56 Z2767 56),(R u71 (R Z333 u69 69) 71)⟩,⟨Z573,(R u101 Z1937 101),Z3199,Z573⟩,⟨Z866,Z2262,Z3925,Z866⟩,⟨(R u7 Z1141 7),(R u121 Z2519 121),Z4052,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1268 121),Z2613,(R Z4097 u60 60)⟩,⟨(R u14 Z447 14),(R u37 (R u1 Z1666 1) 37),(R (R (R u56 (R Z2884 u24 24) 56) u64 64) u184 184),(R u14 Z447 14)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R (R Z2060 u100 100) u120 120),Z3327,(R (R (R u14 Z675 14) u30 30) u142 142)⟩,⟨(R Z916 u86 86),(R u14 Z2344 14),Z3954,(R Z916 u86 86)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1326,Z2651,Z4129⟩,⟨Z486,Z1765,Z3095,Z486⟩,⟨(R u71 Z749 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3645,(R u71 Z749 71)⟩,⟨Z970,Z2389,(R Z3996 u60 60),Z970⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1375,(R u101 Z2729 101),Z4153⟩,⟨Z525,(R u101 Z1892 101),(R u121 Z3137 121),Z525⟩,⟨(R (R Z805 u78 78) u96 96),(R Z2217 u123 123),Z3904,(R (R Z805 u78 78) u96 96)⟩,⟨(R u22 Z1028 22),Z2473,Z4036,(R u22 Z1028 22)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1441 u96 96),(R u22 Z2772 22),(R u71 Z366 71)⟩,⟨Z584,(R u37 (R u7 Z1971 7) 37),(R Z3206 u122 122),Z584⟩,⟨(R u22 Z877 22),(R u37 Z2278 37),Z3930,(R u22 Z877 22)⟩,⟨(R u71 Z1165 71),(R u121 Z2532 121),Z4057,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1276 121),(R (R Z2619 u59 59) u179 179),Z4114⟩,⟨Z454,(R u101 (R u65 Z1703 65) 101),(R u57 Z2925 57),Z454⟩,⟨Z705,(R u57 Z2074 57),Z3386,Z705⟩,⟨Z926,(R u14 Z2349 14),Z3981,Z926⟩⟩,⟨⟨Z155,(R Z1337 u122 122),(R u56 (R u36 Z2659 36) 56),Z4135⟩,⟨Z493,(R Z1814 u100 100),(R (R Z3099 u122 122) u123 123),Z493⟩,⟨(R u32 Z764 32),Z2161,Z3670,(R u32 Z764 32)⟩,⟨(R (R (R Z995 u24 24) u28 28) u148 148),Z2404,Z4020,(R (R (R Z995 u24 24) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1392 u123 123),Z2753,Z4160⟩,⟨Z540,(R u101 Z1901 101),(R Z3155 u127 127),Z540⟩,⟨(R u1 Z817 1),(R Z2222 u123 123),Z3908,(R u1 Z817 1)⟩,⟨Z1067,Z2484,Z4041,Z1067⟩⟩,⟨⟨(R Z410 u137 137),Z1475,Z2806,(R Z410 u137 137)⟩,⟨Z596,(R u101 (R u71 Z1997 71) 101),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),Z596⟩,⟨(R u22 Z881 22),(R u101 Z2316 101),Z3936,(R u22 Z881 22)⟩,⟨(R u71 Z1175 71),(R (R Z2565 u58 58) u178 178),(R Z4062 u60 60),(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z1244 57),(R Z2588 u122 122),Z4086⟩,⟨(R u65 Z431 65),Z1533,(R u63 Z2824 63),(R u65 Z431 65)⟩,⟨(R u14 Z605 14),(R u56 (R u36 Z2023 36) 56),(R (R (R Z3314 u96 96) u120 120) u127 127),(R u14 Z605 14)⟩,⟨Z899,Z2330,Z3946,Z899⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2642 u123 123),Z4119⟩,⟨(R u14 Z459 14),(R u36 Z1727 36),(R u121 Z2939 121),(R u14 Z459 14)⟩,⟨(R u71 Z736 71),(R u121 Z2106 121),Z3428,(R u71 Z736 71)⟩,⟨Z947,Z2367,Z3988,Z947⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2677,Z4142⟩,⟨Z505,(R (R (R u36 Z1840 36) u44 44) u164 164),Z3105,Z505⟩,⟨(R u14 Z773 14),Z2170,Z3854,(R u14 Z773 14)⟩,⟨Z1017,Z2437,Z4026,Z1017⟩⟩,⟨⟨(R u71 Z330 71),Z1428,(R u56 Z2764 56),(R u71 Z330 71)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 Z1915 37),Z3186,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z859,Z2256,Z3922,Z859⟩,⟨(R (R (R (R u22 Z1098 22) u24 24) u30 30) u150 150),(R u57 Z2493 57),(R Z4047 u60 60),(R (R (R (R u22 Z1098 22) u24 24) u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1251 57),Z2594,Z4090⟩,⟨Z443,Z1591,(R (R (R u56 Z2880 56) u64 64) u184 184),Z443⟩,⟨(R u14 Z659 14),(R u36 Z2029 36),Z3322,(R u14 Z659 14)⟩,⟨Z910,Z2340,Z3951,Z910⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1317,Z2647,(R Z4126 u60 60)⟩,⟨Z480,Z1758,(R u121 Z2943 121),Z480⟩,⟨(R u71 Z745 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3524,(R u71 Z745 71)⟩,⟨Z961,Z2383,Z3992,Z961⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2700,Z4148⟩,⟨Z519,(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3118 57) 63),Z519⟩,⟨(R u32 Z778 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3899,(R u32 Z778 32)⟩,⟨Z1022,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4031 u60 60),Z1022⟩⟩,⟨⟨Z334,Z1435,(R u56 (R u22 Z2768 22) 56),Z334⟩,⟨Z575,(R u101 Z1939 101),Z3200,Z575⟩,⟨Z873,Z2265,Z3926,Z873⟩,⟨(R u7 Z1145 7),(R u121 Z2523 121),Z4054,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1270 121),(R (R Z2615 u59 59) u179 179),(R Z4098 u60 60)⟩,⟨(R u14 Z451 14),(R u37 (R u1 Z1672 1) 37),(R (R (R u56 (R Z2885 u24 24) 56) u64 64) u184 184),(R u14 Z451 14)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z2064,Z3328,(R (R (R u14 Z676 14) u30 30) u142 142)⟩,⟨Z917,(R u14 Z2345 14),Z3955,Z917⟩⟩,⟨⟨Z141,Z1328,(R u56 (R u36 Z2653 36) 56),Z4132⟩,⟨(R Z487 u78 78),(R u36 Z1773 36),Z3096,(R Z487 u78 78)⟩,⟨(R u71 Z751 71),Z2152,Z3651,(R u71 Z751 71)⟩,⟨Z974,(R u63 Z2392 63),Z3997,Z974⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R Z1389 u123 123),(R u101 Z2736 101),(R Z4155 u60 60)⟩,⟨Z529,(R u101 Z1896 101),(R u121 Z3138 121),Z529⟩,⟨(R (R Z808 u78 78) u96 96),(R Z2219 u123 123),Z3905,(R (R Z808 u78 78) u96 96)⟩,⟨(R u22 Z1032 22),Z2477,Z4037,(R u22 Z1032 22)⟩⟩,⟨⟨(R u71 Z368 71),Z1447,Z2784,(R u71 Z368 71)⟩,⟨Z593,(R u37 (R u7 Z1973 7) 37),(R Z3207 u122 122),Z593⟩,⟨Z878,(R Z2299 u173 173),(R Z3933 u60 60),Z878⟩,⟨(R u71 Z1169 71),Z2560,Z4058,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1277 121),Z2623,Z4115⟩,⟨Z455,(R u101 (R u65 Z1704 65) 101),(R u57 Z2926 57),Z455⟩,⟨(R u7 Z716 7),(R u121 Z2093 121),Z3388,(R u7 Z716 7)⟩,⟨Z935,Z2356,Z3982,Z935⟩⟩,⟨⟨(R u36 Z156 36),(R Z1338 u122 122),(R u56 Z2660 56),(R Z4137 u60 60)⟩,⟨Z496,(R u36 Z1819 36),(R (R Z3100 u122 122) u123 123),Z496⟩,⟨(R u32 Z768 32),(R Z2164 u122 122),Z3752,(R u32 Z768 32)⟩,⟨(R (R (R Z996 u24 24) u28 28) u148 148),Z2409,Z4021,(R (R (R Z996 u24 24) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1393 u123 123),(R u56 Z2754 56),(R Z4165 u60 60)⟩,⟨Z541,(R u101 (R Z1904 u69 69) 101),Z3158,Z541⟩,⟨(R u1 Z823 1),Z2250,Z3914,(R u1 Z823 1)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2486,Z4042,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R u65 Z415 65),Z1495,(R u63 (R u56 Z2808 56) 63),(R u65 Z415 65)⟩,⟨Z597,(R u101 (R u71 Z1999 71) 101),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),Z597⟩,⟨(R u22 Z882 22),(R u101 Z2317 101),Z3940,(R u22 Z882 22)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z2567 u58 58) u178 178),Z4063,(R (R (R Z1232 u86 86) u96 96) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p810031 ok810031)
