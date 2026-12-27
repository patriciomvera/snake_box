import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2292802 : Store4 := (node (node (node (node (node (lf 155655) (lf 13691846853) (lf 1085498367650955440) (lf 155655)) (node (lf 84023517438318590189256710) (lf 132506252353737) (lf 3227943) (lf 84023517438318590189256710)) (node (lf 88521223381137) (lf 68725987057749) (lf 16107044871) (lf 88521223381137)) (node (lf 132503030833321) (lf 7382818886) (lf 116560715481146) (lf 132503030833321))) (node (node (lf 1188989885118226438) (lf 43985364615176) (lf 8389607532) (lf 1188989885118226438)) (node (lf 10404369013426501148690) (lf 50583239802948) (lf 3195211) (lf 10404369013426501148690)) (node (lf 101716168335497) (lf 123709890928845) (lf 126454038577176) (lf 101716168335497)) (node (lf 12617998506) (lf 1925291) (lf 139650862661696) (lf 12617998506))) (node (node (lf 1187975) (lf 1679437) (lf 2089182) (lf 1187975)) (node (lf 270367) (lf 122060287959190) (lf 3285391) (lf 270367)) (node (lf 130304812884139) (lf 53332690001951) (lf 138548935098396) (lf 130304812884139)) (node (lf 532539) (lf 1135039063399415980) (lf 16913129596) (lf 532539))) (node (node (lf 7674638256168252833928) (lf 647239) (lf 3178765) (lf 7674638256168252833928)) (node (lf 53328528777241) (lf 6376104027) (lf 12885426183) (lf 53328528777241)) (node (lf 909359) (lf 123710025212113) (lf 1409091) (lf 909359)) (node (lf 106115557171361) (lf 132507192058031) (lf 139653412798566) (lf 106115557171361)))) (node (node (node (lf 1105927) (lf 98530627489893313900199942) (lf 8523849851) (lf 1105927)) (node (lf 1253401) (lf 8265082710607389065360) (lf 3178801) (lf 1253401)) (node (lf 123705863938193) (lf 68725987057693) (lf 17046683655) (lf 123705863938193)) (node (lf 106114751733905) (lf 132506789404873) (lf 131953878499386) (lf 106114751733905))) (node (node (lf 110512261243017) (lf 7969930299079227113608) (lf 16980476124) (lf 110512261243017)) (node (lf 119857371906203) (lf 14497259716) (lf 3342667) (lf 119857371906203)) (node (lf 1044931881915957384) (lf 123709890863261) (lf 11275567132) (lf 1044931881915957384)) (node (lf 12550750362) (lf 8389501035) (lf 15033172035) (lf 12550750362))) (node (node (lf 1433759) (lf 6241755205) (lf 3162371) (lf 1433759)) (node (lf 778271) (lf 119311441764553) (lf 3187075) (lf 778271)) (node (lf 1062952877965025450) (lf 140202833862815) (lf 12886278208) (lf 1062952877965025450)) (node (lf 532527) (lf 62129856929895) (lf 131955623329876) (lf 532527))) (node (node (lf 204819) (lf 1695943) (lf 3260687) (lf 204819)) (node (lf 35736342700049) (lf 6376087579) (lf 13422362631) (lf 35736342700049)) (node (lf 62126769446959) (lf 1013431976714764448) (lf 14228488276) (lf 62126769446959)) (node (lf 106115489988768) (lf 62129856946257) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 581639) (lf 963883583378350214) (lf 8523833451) (lf 581639)) (node (lf 828750302635278472) (lf 5704933395) (lf 3277119) (lf 828750302635278472)) (node (lf 123708011454617) (lf 105180088500219139439820828) (lf 11543969816) (lf 123708011454617)) (node (lf 319511) (lf 128108541313192) (lf 109964048269376) (lf 319511))) (node (node (lf 112711552966797) (lf 8560262142083443753096) (lf 139104060407996) (lf 112711552966797)) (node (lf 121506840682651) (lf 47834326425623) (lf 3277149) (lf 121506840682651)) (node (lf 163834346455083) (lf 139103053717661) (lf 10469531676) (lf 163834346455083)) (node (lf 103916399599773) (lf 8389501005) (lf 17046683715) (lf 103916399599773))) (node (node (lf 2214731785) (lf 14832771277) (lf 3260675) (lf 2214731785)) (node (lf 14966579355) (lf 119311441666201) (lf 10469212167) (lf 14966579355)) (node (lf 1062952877965025420) (lf 9371954918371161129118) (lf 14228455508) (lf 1062952877965025420)) (node (lf 483359) (lf 69826572574767) (lf 126458199326806) (lf 483359))) (node (node (lf 696345) (lf 53331750395977) (lf 3195157) (lf 696345)) (node (lf 87045020344130017658339344) (lf 122060556427418) (lf 14227767303) (lf 87045020344130017658339344)) (node (lf 97318524526761) (lf 1925351) (lf 16107536496) (lf 97318524526761)) (node (lf 581699) (lf 62129655382064) (lf 581699) (lf 581699)))) (node (node (node (lf 1630343) (lf 44535120453701) (lf 8255135803) (lf 1630343)) (node (lf 972878685320454280) (lf 1744981) (lf 3227973) (lf 972878685320454280)) (node (lf 1368103) (lf 123709890977949) (lf 109961363914776) (lf 1368103)) (node (lf 12886417560) (lf 7449960491) (lf 123158187999296) (lf 12886417560))) (node (node (lf 253969) (lf 1925325) (lf 8523735135) (lf 253969)) (node (lf 8117414157133615939724) (lf 51682885550102) (lf 3277151) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 1826911) (lf 117658213859356) (lf 129205167038635)) (node (lf 139101174472877) (lf 139104396091597) (lf 14362001487) (lf 139101174472877))) (node (node (lf 5436088337) (lf 13758931085) (lf 3350935) (lf 5436088337)) (node (lf 35736342749209) (lf 123709622395033) (lf 1409031) (lf 35736342749209)) (node (lf 7449485359) (lf 53332622934048) (lf 16912810108) (lf 7449485359)) (node (lf 11732696719620588290078) (lf 110621361574202983892762670) (lf 138553498501216) (lf 11732696719620588290078))) (node (node (lf 2080579607) (lf 53331750363153) (lf 3277079) (lf 2080579607)) (node (lf 123705863954589) (lf 53332555816989) (lf 15033171975) (lf 123705863954589)) (node (lf 132503030849705) (lf 892997) (lf 12482797626) (lf 132503030849705)) (node (lf 5704851525) (lf 1085498367919587536) (lf 5704851525) (lf 5704851525))))) (node (node (node (node (lf 141841429315590) (lf 14228750533) (lf 1085497268139327664) (lf 141841429315590)) (node (lf 118208171548823) (lf 123709085524113) (lf 3309863) (lf 118208171548823)) (node (lf 106113677893785) (lf 53332555767837) (lf 16107233392) (lf 106113677893785)) (node (lf 106114751766673) (lf 7382818854) (lf 117660227125306) (lf 106114751766673))) (node (node (lf 92919001391241) (lf 119310502125765) (lf 8389607516) (lf 92919001391241)) (node (lf 102815008792731) (lf 120960776315076) (lf 3244363) (lf 102815008792731)) (node (lf 128105521160329) (lf 139103322218709) (lf 131951596797976) (lf 128105521160329)) (node (lf 12617998490) (lf 1941613) (lf 13422362691) (lf 12617998490))) (node (node (lf 1302673) (lf 6241787981) (lf 17114710238) (lf 1302673)) (node (lf 6375612447) (lf 118761685827734) (lf 3309935) (lf 6375612447)) (node (lf 130303739125901) (lf 105785658223678075989245982) (lf 139648446742556) (lf 130303739125901)) (node (lf 4362559535) (lf 1080994218401956012) (lf 17047347326) (lf 4362559535))) (node (node (lf 188435) (lf 778319) (lf 3162383) (lf 188435)) (node (lf 35736342732817) (lf 6241869907) (lf 12886007872) (lf 35736342732817)) (node (lf 11879702695) (lf 123710025212065) (lf 13423181896) (lf 11879702695)) (node (lf 869298094524989600) (lf 140203907735727) (lf 138554572243056) (lf 869298094524989600)))) (node (node (node (lf 73735) (lf 98531217785703672605851654) (lf 8389615723) (lf 73735)) (node (lf 2214797335) (lf 8855378520966094717072) (lf 3244337) (lf 2214797335)) (node (lf 123708011454621) (lf 68725718556749) (lf 17046757502) (lf 123708011454621)) (node (lf 132504104607913) (lf 132506789404841) (lf 138550948364346) (lf 132504104607913))) (node (node (lf 147339658526733) (lf 8560226109437932765320) (lf 16980476092) (lf 147339658526733)) (node (lf 1286173) (lf 14765695172) (lf 3178833) (lf 1286173)) (node (lf 8560118009301034123400) (lf 139103322218653) (lf 11544002588) (lf 8560118009301034123400)) (node (lf 106115557187757) (lf 8389533805) (lf 15435874371) (lf 106115557187757))) (node (node (lf 1695903) (lf 7315497029) (lf 3195139) (lf 1695903)) (node (lf 10805829783) (lf 119311441764505) (lf 3219847) (lf 10805829783)) (node (lf 1062946280693907596) (lf 140202699612375) (lf 1376323) (lf 1062946280693907596)) (node (lf 532511) (lf 69826572574827) (lf 138552693194836) (lf 532511))) (node (node (lf 237587) (lf 1827023) (lf 3293455) (lf 237587)) (node (lf 53328528744465) (lf 14967087323) (lf 13422878792) (lf 53328528744465)) (node (lf 62126769446929) (lf 1013431976714698912) (lf 14362706006) (lf 62126769446929)) (node (lf 106115221553312) (lf 62129789829200) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 1122439) (lf 1035941177416278150) (lf 8523833435) (lf 1122439)) (node (lf 972865490711134344) (lf 6107619411) (lf 3350935) (lf 972865490711134344)) (node (lf 123708011454609) (lf 105181121517887267174711324) (lf 102264782405656) (lf 123708011454609)) (node (lf 311318) (lf 1925227) (lf 13893107776) (lf 311318))) (node (node (lf 112160656195725) (lf 745539) (lf 139104060407996) (lf 112160656195725)) (node (lf 121506572230797) (lf 51682885648454) (lf 3342685) (lf 121506572230797)) (node (lf 102816082665643) (lf 139103053652125) (lf 109961632350236) (lf 102816082665643)) (node (lf 139100906021037) (lf 139104396091627) (lf 126457259802696) (lf 139100906021037))) (node (node (lf 3288473609) (lf 15906513101) (lf 3285391) (lf 3288473609)) (node (lf 14966579351) (lf 123709622493385) (lf 10470088732) (lf 14966579351)) (node (lf 1433647) (lf 1843297) (lf 15033761888) (lf 1433647)) (node (lf 1040443) (lf 69826438324327) (lf 138552827412566) (lf 1040443))) (node (node (lf 696349) (lf 62128917192781) (lf 3227925) (lf 696349)) (node (lf 87046200935750735069642768) (lf 1810525) (lf 14228185172) (lf 87046200935750735069642768)) (node (lf 106114751783085) (lf 1892515) (lf 16912842876) (lf 106114751783085)) (node (lf 680003) (lf 132507192107241) (lf 680003) (lf 680003)))) (node (node (node (lf 1122313) (lf 43985364631620) (lf 2072701) (lf 1122313)) (node (lf 32437539397651) (lf 6241820755) (lf 3211591) (lf 32437539397651)) (node (lf 6912598055) (lf 139103053766869) (lf 116558433779736) (lf 6912598055)) (node (lf 12416516248) (lf 16040960235) (lf 126456722931776) (lf 12416516248))) (node (node (lf 253959) (lf 1794255) (lf 69827176546398) (lf 253959)) (node (lf 990895282651873420) (lf 122610110881991) (lf 3318163) (lf 990895282651873420)) (node (lf 129205167055019) (lf 53332690034775) (lf 123155772080156) (lf 129205167055019)) (node (lf 139101174472861) (lf 139104396091565) (lf 15033172047) (lf 139101174472861))) (node (node (lf 5436219409) (lf 15906611405) (lf 3178761) (lf 5436219409)) (node (lf 53328528793625) (lf 1008925627905638552) (lf 1409159) (lf 53328528793625)) (node (lf 7449468971) (lf 53332622835744) (lf 17047027838) (lf 7449468971)) (node (lf 1581121) (lf 132507192090855) (lf 139653010145376) (lf 1581121))) (node (node (lf 5838675991) (lf 62128917192721) (lf 3244315) (lf 5838675991)) (node (lf 106113677910169) (lf 68725718605909) (lf 15033491552) (lf 106113677910169)) (node (lf 132504104607919) (lf 884804) (lf 109963645616186) (lf 132504104607919)) (node (lf 5704884293) (lf 1085498367919587504) (lf 5704884293) (lf 5704884293))))) (node (node (node (node (lf 1335431) (lf 1630279) (lf 1007699) (lf 1335431)) (node (lf 86871620378758) (lf 132505178546321) (lf 3244331) (lf 86871620378758)) (node (lf 123705863938201) (lf 68725987057741) (lf 16912449543) (lf 123705863938201)) (node (lf 132504104607917) (lf 6912786470) (lf 123157785346106) (lf 132504104607917))) (node (node (lf 110511187435657) (lf 114912455614601) (lf 68727664902236) (lf 110511187435657)) (node (lf 120409073885339) (lf 120960776315076) (lf 3260747) (lf 120409073885339)) (node (lf 828759099802173576) (lf 123709890928797) (lf 138548666662936) (lf 828759099802173576)) (node (lf 103366643761306) (lf 7584194667) (lf 14227767363) (lf 103366643761306))) (node (node (lf 1302663) (lf 7315529805) (lf 17114710238) (lf 1302663)) (node (lf 253975) (lf 122060220711062) (lf 3342703) (lf 253975)) (node (lf 130304812884109) (lf 140202833862875) (lf 1409192) (lf 130304812884109)) (node (lf 4362559519) (lf 1135039063399170220) (lf 123159530176596) (lf 4362559519))) (node (node (lf 679955) (lf 909391) (lf 3211535) (lf 679955)) (node (lf 53328528777233) (lf 8255152219) (lf 548871) (lf 53328528777233)) (node (lf 1071953480082866342) (lf 123710025113761) (lf 1409103) (lf 1071953480082866342)) (node (lf 106115490054320) (lf 140203773485231) (lf 139654083887216) (lf 106115490054320)))) (node (node (node (lf 188423) (lf 98531217821735768159698950) (lf 8389615707) (lf 188423)) (node (lf 17593863946248) (lf 5839167571) (lf 3326257) (lf 17593863946248)) (node (lf 106113677861009) (lf 68725718556701) (lf 85772107743256) (lf 106113677861009)) (node (lf 132503030800529) (lf 128108608430249) (lf 139650460008506) (lf 132503030800529))) (node (node (lf 95118293082253) (lf 8560262138234951729288) (lf 16980345020) (lf 95118293082253)) (node (lf 6241394717) (lf 1761367) (lf 3227987) (lf 6241394717)) (node (lf 1044936280432255112) (lf 139103053717709) (lf 102265050841116) (lf 1044936280432255112)) (node (lf 106115557187741) (lf 7584194637) (lf 16107044931) (lf 106115557187741))) (node (node (lf 927837191354318982) (lf 7315628109) (lf 3227907) (lf 927837191354318982)) (node (lf 14966595743) (lf 123709622509769) (lf 10200743943) (lf 14966595743)) (node (lf 8707709976289488486540) (lf 140202699579551) (lf 13423149128) (lf 8707709976289488486540)) (node (lf 1040449) (lf 69826572574823) (lf 139652204838996) (lf 1040449))) (node (node (lf 696339) (lf 1958095) (lf 3326223) (lf 696339)) (node (lf 53330676293657) (lf 14832853147) (lf 1105999) (lf 53330676293657)) (node (lf 1369129474381430800) (lf 1013431976446263456) (lf 15033794656) (lf 1369129474381430800)) (node (lf 869298094524989600) (lf 62129789829168) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 1237127) (lf 1035945575865442438) (lf 8523833403) (lf 1237127)) (node (lf 972878685320454294) (lf 5839151123) (lf 3178821) (lf 972878685320454294)) (node (lf 8265006124671624773776) (lf 123709890978005) (lf 105563317338136) (lf 8265006124671624773776)) (node (lf 106115288604825) (lf 7449976939) (lf 116561118134336) (lf 106115288604825))) (node (node (lf 112161729937549) (lf 12175328519692063703106) (lf 2089087) (lf 112161729937549)) (node (lf 121506840682637) (lf 51682885648406) (lf 3211615) (lf 121506840682637)) (node (lf 129204361732267) (lf 8265136760400524181660) (lf 13892812828) (lf 129204361732267)) (node (lf 139100906021021) (lf 132507057873069) (lf 138551887888456) (lf 139100906021021))) (node (node (lf 5435957257) (lf 14832738501) (lf 3293443) (lf 5435957257)) (node (lf 1318945) (lf 123709622493337) (lf 1376263) (lf 1318945)) (node (lf 3288719399) (lf 53332690051105) (lf 15436415078) (lf 3288719399)) (node (lf 1040431) (lf 110620845065368920025317422) (lf 126458870415456) (lf 1040431))) (node (node (lf 1243039678521868306) (lf 53331750395921) (lf 3326229) (lf 1243039678521868306)) (node (lf 88521357631641) (lf 53332555817045) (lf 14362001415) (lf 88521357631641)) (node (lf 132503030849709) (lf 1925283) (lf 17047060606) (lf 132503030849709)) (node (lf 1613893) (lf 132507192107185) (lf 1613893) (lf 1613893)))) (node (node (node (lf 40133852274697) (lf 40136872591368) (lf 68727732019293) (lf 40133852274697)) (node (lf 50031738724379) (lf 5704933445) (lf 3227975) (lf 50031738724379)) (node (lf 1324114368627269638) (lf 121510733455517) (lf 117657945423896) (lf 1324114368627269638)) (node (lf 1531963) (lf 1941739) (lf 131954281152576) (lf 1531963))) (node (node (lf 385031) (lf 1925339) (lf 17114710238) (lf 385031)) (node (lf 990895282853224588) (lf 122060287959238) (lf 3211631) (lf 990895282853224588)) (node (lf 1053937981860438178) (lf 69825498701915) (lf 126454307012636) (lf 1053937981860438178)) (node (lf 139100905906333) (lf 132507057627309) (lf 15435874383) (lf 139100905906333))) (node (node (lf 11879456905) (lf 14832738445) (lf 3211529) (lf 11879456905)) (node (lf 53330676293663) (lf 1008925627905540248) (lf 12482723847) (lf 53330676293663)) (node (lf 385063) (lf 53332488618016) (lf 12483657786) (lf 385063)) (node (lf 4362477601) (lf 140203907735787) (lf 131956831289446) (lf 4362477601))) (node (node (lf 5838659603) (lf 101553901283135817486237712) (lf 3277083) (lf 5838659603)) (node (lf 123705863954585) (lf 68725718605853) (lf 15435874311) (lf 123705863954585)) (node (lf 106114751766697) (lf 1892455) (lf 12482895930) (lf 106114751766697)) (node (lf 11953868503918762827842) (lf 8892402629997261095088) (lf 11953868503918762827842) (lf 11953868503918762827842))))) (node (node (node (node (lf 1327238) (lf 56630687899719) (lf 999506) (lf 1327238)) (node (lf 117658348609670) (lf 132506252353681) (lf 3309867) (lf 117658348609670)) (node (lf 106113677893777) (lf 53332555702301) (lf 16912539772) (lf 106113677893777)) (node (lf 132503030833297) (lf 1071984270166769830) (lf 126456320278586) (lf 132503030833297))) (node (node (lf 110512261177481) (lf 128107668906181) (lf 8389492828) (lf 110512261177481)) (node (lf 102265185861787) (lf 14765719765) (lf 3293515) (lf 102265185861787)) (node (lf 1044936280432255142) (lf 139103322218701) (lf 139648178307096) (lf 1044936280432255142)) (node (lf 103366643761306) (lf 68727060930667) (lf 14362001475) (lf 103366643761306))) (node (node (lf 1433735) (lf 5436448781) (lf 17114710238) (lf 1433735)) (node (lf 6375596055) (lf 123709622509781) (lf 3252619) (lf 6375596055)) (node (lf 846773498580123788) (lf 140202833862871) (lf 12483625018) (lf 846773498580123788)) (node (lf 8523358267) (lf 1957999) (lf 126458065109076) (lf 8523358267))) (node (node (lf 5570224147) (lf 1712335) (lf 3244303) (lf 5570224147)) (node (lf 53330676293661) (lf 8255168603) (lf 1105987) (lf 53330676293661)) (node (lf 1450033) (lf 1013431976714764496) (lf 1695916) (lf 1450033)) (node (lf 106115490054304) (lf 1974385) (lf 139654889193596) (lf 106115490054304)))) (node (node (node (lf 319495) (lf 127008023060679) (lf 8389615675) (lf 319495)) (node (lf 119307817394313) (lf 6107603027) (lf 3244351) (lf 119307817394313)) (node (lf 123705863905425) (lf 68725718491165) (lf 11275534360) (lf 123705863905425)) (node (lf 132504104607889) (lf 132506789159081) (lf 12885450816) (lf 132504104607889))) (node (node (lf 112711552868493) (lf 8560262142083443769480) (lf 139104060407996) (lf 112711552868493)) (node (lf 414348759850500108) (lf 52232641470535) (lf 3277139) (lf 414348759850500108)) (node (lf 1400875) (lf 121510330736797) (lf 105563585773596) (lf 1400875)) (node (lf 139101174472891) (lf 68727060930637) (lf 16912449603) (lf 139101174472891))) (node (node (lf 1187857) (lf 14027432133) (lf 3252619) (lf 1187857)) (node (lf 10671579287) (lf 123709622509721) (lf 10201653272) (lf 10671579287)) (node (lf 1062952877763674252) (lf 8265145767599913156766) (lf 1695912) (lf 1062952877763674252)) (node (lf 483375) (lf 62129856897071) (lf 123159664394326) (lf 483375))) (node (node (lf 237593) (lf 1712209) (lf 3178773) (lf 237593)) (node (lf 53330676293649) (lf 14967070875) (lf 1695879) (lf 53330676293649)) (node (lf 1369155862660497424) (lf 1013430876934635680) (lf 15436447846) (lf 1369155862660497424)) (node (lf 565315) (lf 62129789599792) (lf 565315) (lf 565315)))) (node (node (node (lf 1368199) (lf 1646665) (lf 8255266875) (lf 1368199)) (node (lf 972878684850667656) (lf 102157552558725185994768402) (lf 3195205) (lf 972878684850667656)) (node (lf 1400995) (lf 139103322218715) (lf 10201096216) (lf 1400995)) (node (lf 12886417576) (lf 8255299691) (lf 117660629778496) (lf 12886417576))) (node (node (lf 139271) (lf 1794253) (lf 8523833455) (lf 139271)) (node (lf 990895282853224602) (lf 47834259308566) (lf 3244383) (lf 990895282853224602)) (node (lf 102815948431523) (lf 9298167940976811278492) (lf 116558702215196) (lf 102815948431523)) (node (lf 106115557073053) (lf 139104127639725) (lf 14228774996) (lf 106115557073053))) (node (node (lf 3288604689) (lf 15906480325) (lf 3326211) (lf 3288604689)) (node (lf 53328528793629) (lf 119311307448473) (lf 1376391) (lf 53328528793629)) (node (lf 401455) (lf 53332622934096) (lf 16107503728) (lf 401455)) (node (lf 1040415) (lf 110621361578709332567638062) (lf 131956428636256) (lf 1040415))) (node (node (lf 1237015) (lf 62128917192777) (lf 3211543) (lf 1237015)) (node (lf 106113677910173) (lf 68725987057755) (lf 14362402902) (lf 106113677910173)) (node (lf 106114751783081) (lf 15705358498) (lf 105565599039546) (lf 106114751783081)) (node (lf 5167980613) (lf 132506789224625) (lf 5167980613) (lf 5167980613)))) (node (node (node (lf 1188963496839159814) (lf 43985364631560) (lf 68727664902236) (lf 1188963496839159814)) (node (lf 10404368998033204142098) (lf 6241820741) (lf 3342663) (lf 10404368998033204142098)) (node (lf 127005338443943) (lf 139103053766813) (lf 123155503644696) (lf 127005338443943)) (node (lf 67074169061402) (lf 16040943787) (lf 138551351017536) (lf 67074169061402))) (node (node (lf 9961593105864873607174) (lf 128657491869900) (lf 2089198) (lf 9961593105864873607174)) (node (lf 1302559) (lf 999917878962077846) (lf 3244399) (lf 1302559)) (node (lf 97318390292621) (lf 69825498701911) (lf 131951865233436) (lf 97318390292621)) (node (lf 1135011022429847708) (lf 139104127393965) (lf 16107823216) (lf 1135011022429847708))) (node (node (lf 14026940553) (lf 663631) (lf 3227913) (lf 14026940553)) (node (lf 35736342732825) (lf 1794139) (lf 12483354682) (lf 35736342732825)) (node (lf 7449468967) (lf 123710025212121) (lf 12886310976) (lf 7449468967)) (node (lf 4362469408) (lf 140203907735783) (lf 138553901154406) (lf 4362469408))) (node (node (lf 5838725143) (lf 132506252353741) (lf 3178785) (lf 5838725143)) (node (lf 123708011454623) (lf 53332555767885) (lf 15436144742) (lf 123708011454623)) (node (lf 97318390276241) (lf 61029808136231) (lf 13893058618) (lf 97318390276241)) (node (lf 117111747322053) (lf 1085498367919390896) (lf 117111747322053) (lf 117111747322053))))))
set_option maxRecDepth 524288 in
private def p2292802 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x804151471d85260a542fb447183fa11c422e43e587ca10fa373c6e707051c6e1e383808e330cfc21d471783a2073c22a471585c6101a389c3dd08791c460c281868e1f0c0434b470d87521082385c28f0541129606d807901190c4625283108e1307cc0f782a08e0f159426c85610c151c161e483808e0705ac0ef470181d2115214ec407053a0dea37fc0ed03bd12f625e83d88dfb170411f45b78b6e08fa37dc3bb077e1be62df823e8def075c0ea84648deb03941ae46f3801a002c046426384be098c1ad46f1837610c2377c1f3080d1bb62a7823e8dd70eb425146e9879a10ea373c3c7087d1b962c9823e8dc706f421842ff85ea0bfc25446e188aa127410546df837210ca330c5670cc215c236ec1c10b151b6e2ef837309dd121e139860a87330e640018487026117ee2d485bb09f217ea36cc169074e182a090c119032601dc049812101291b5e13484ad0bf51b561a282f08c8b05f43574173835605cc0c186448d9b0eac2ab46458c8a0132351c42708420bf4187840b0945192e04c80910596021a27dc44f0762128a09bc1370c2d13ce27d800689df141c00344d3899e001a265c4f3000d132627b8006898f134c00344c18a16001a25dc4d7000d12be277823e895b13b400344a78012001a134c4e7000d08561348214842309a4108421384d2084a249c4ef000d0836130820c84170984105420984c20822106c1f10419082e0f8820a841307c4104448d8926123223ac49308e908d625d8234807f12ec01f40038976000a228c4c108a10a5e26382968903131c2404473898e11ca24ec4c70939125e265864a8897132c22544718996125a235c4cb08e1118e2648462852f12b414b4467895e0a5a11ac4a7046900fe235803e88c7118c01f445588ce00fa001c4550005114622880028d3f1a7c35144a184ca12822ffc1950bfd053e1db814e823b003c08e429783e60a5a1ebc26507ad09f612f827c87ab09941ea43d984ca0f621a1c263068507f60f781fc8043002c010401f8016007a106c0110419082e008820a841300441044081801a0202145c26705150a261338288810f00540434085802a02121a8c26b06a10d3e135834e819f005406741878d9a061c03986cb0a591b4e146807b056911a6234803e830f1acc0c346d18602108a367c11f02c9112e22580028d9b061c0db81e88d4f0c0435341878d9a01cc2974175830e05d402646cd88f615dc365c629081e0a6e14d840688f7138c226c1b108d9027e04f8003089a11ea250c23507aa128426584bc8d930ce415e46c785d6110234ac57f0d291b1601480988d87103c33246c187ba10fa35fc40908490946128825b07fd1af619c83c7088d17f60d685fc88ff11fc01f46bb86ae086415940f1807e03c423fc463099211fa35cc3cd0705199e0ec8667007d11a626084688d6f064415b46b58336078a2fec5fd031d1ace0d581e88ca7005400984d30ca6133a358c0d503d11abe0ca81ec845f006c11746ad851a0a82355c3ab084d1aa617986a7884e0de434e46a589fe001a351c4010806096c1cd823e8d43005c00c8386831306b40d181e90146063a0bbc18902ed1a7e136826708011a76211840505411a6e14682b68d3309dc1f846978812108a34ac4df00990cee149833b05651a4e0168101017911262648449000512662638498825700a4095445f898e117a348c17d03c91a3e207868d8612108a254c4a904691a2e1cd84008d130b24153468786360bc2342c279043d1a0e0e0858c8d0309dc1ae467f83f20dea33ec277044119ee19c82c48cf3081c1c24677830605cc02645f182da17c401f446588ca00fa33ac207070119ce1df866e8ce3039c0ef44a3894608d2258c38f080512962588453846a114c252466f806205420a7c1b30272053a300c0fd0c0119b6006800f032519ae18d82aa85db0bb40544669821a06240ca81ea8ccf11a426084908ccb0eac210446f800601d422484c908dd0fe61ee83b307f105e60bc804c8cc70dcc003418f831e05ec0264661877208fa32fc16b04f60fc232ec4090841196e1ca837a8cb30a3415a4657843a015410d465587c605e4200465385b2190a328c1370341193e1e683ea8c9b0e8c218464b894208d2324c3490881191e1a384408c8b028c0d344438886170a321c105012511b623681a08c830cc431fc1b5085918f6195842c8c770cc431cc1bb085918de09981a48c6b06d40d1463386620a9a318c1b90859095612a820288670eec219462f84ae0954214462d87be10fa315c20f058518a6207842282ef05dc026422d845e08b412782028c4f04440494625877610aa311c503000d188617982a68c3f187c0be81810b39187e2af818b0ae1187626d80068c3706540be81248c3313cc2db804c8c2f138c003461589be001a309c18b07f518460c584008c1f0344054460d84aa0802305c03f046a119426584a08c130cc4216460786721102067c0cf0109181619f83588c070cc42184601821e01322ffc18b01f607aa2fec0a3034511b609b800688b300fc22c846c8bf7000c01f844b09961192227c003089b113c22645f986360cb411f45f7800608d422684c7094517d6207842088af000c22c84568be700fc0b785f188c6132424445ef87c610fa2f6c07b056d0f3e08d83cf070517ae139830706b917a617c833b06b1) (q (ReplayFast.packedGroup 6 0x14602880f28efb0ccc3be47cf840e14ca3e6c00d00220ae23e5c31f016d086610c865a8ee703943b947c98b0a1f1e3c684f28dc30984370444d8a16163422685748f8b16043e1c7c30ad11efe18d87be8f871e3426545938b2615ca22fc1bd0855087622f821d0cae007a1a6c34d08811f062b981b70a811efe1968371047d1ef606a8680869b0d3402646d9821a03ec0264025804a026204ac38b0db1020e04a80990106008c02647bb836610aa3c8c5290f2215123dbc7b70ad91ee63c7842c8f6f0edc11f47b58b360dcc30b47b38f1a134a3bcc3bf0ef11ec61a5823e8f5f19942eb4223854e088c15547ad865a08fa3d5c2f30d011ea614c80a9034d07fe0ff823e8f4f0edc1bd823f03ea19aa3d2c31b0ef918f60dd863c8f4701bc2954567868e159a3d0c47b0aed1e4618f83b70dd911ee23d855e8e4707d4391478f863e08fa3aec32d0dc91c8e17982a48c1306f430444bb86ba0b841a141778f1a12ea025c04b02ed19de02587228c5f012c3ae4179809605e22fec04b0ced05ce0258172847f012c11f45c1809617f20c4c04b031105d60258174831f012c0c7404d809601322c9c78d09dd124e1db877c8887150c135c78d0981099e31782a284770d64121835a834f172c2a0832f063a1bf2054c33106360cb429a404b8f22164c1358493088617040d782670476012c3c780a9034d164e0e685928f3f06cc21846f581de1c0a322c27b0de915fe081864484d709ac2bf444388861e423cec06908ad1c360be81868dd300a430644438e76099a1d7c20705650c3e0fd837a84db0ebc187842684d709ac13681d30885170e2f584948b7f10143744567858e0af2133c2670e1a07342e1454f81de1162133c5670b7e099c13685930a9e062c1ff479b85620e123ccc2cb05791e5e0d7842a8acf16fc2b3823b0df61dbc1d1842108121e423cac1ab03c91e4e0318192834f045c0d3478f8f1a1e3a3c8c26d04d6110a3c7c78f036a0f9c394842b06ea0f0a3c7c78d0ae51c8e1df87228f1b06c432847298e5210aa129c40104a60fea3c5c03f098504ee09d81a08f13062c0f641478266051a3c3c31f085911fe1d88305084d03ce23f80f28edf0ef41da86fc878b0c6c21443c1878208e41e246d783de1dba1e8c26507a1121e12f8486894f129c36b449583de125238ec1f30e3919be1de866e8dab0c5436a46618cc21bee1db86fa8f0b159c11f47838afe08fa10ac0190429084e00c82128f0304e40d3477f876e10aa3bec5c3047d0a2e127828a8d931b241ad42c3802a00641614211803208423bdc1b508611de6199842e8d2306e4348477784020aaa3bac27901de0d723b9c27906b51dc63008744844309e4110476f83ee17da3b6c4090875183630682a88407095c101476b891a12a23b1c02902591d86039806f0a351a36204868c8a6b14d411f470d84da09ac21e460188161c32233c4a308ce104420345f9823204922bec27706ad13761d1837a815b02b42bb84dd0b1601cc2ae8581037217e226ec6010b0a0c2426e85790afa109c211840d075201ac27d460189ba15e42be86010b161d26035844f0d460ec41d484a305fb0bf43a446018ec2180226fc2f9067a0d5a24ac449092a07f2056c0ad00e61602056c0ad09ba15e42a387630b0e0e34037851305ae00a4035844f09be161407384dd0afa072c0ef81cd0392059c2c684550252013c0b5811f02421a542c480cd02a9137e2a384df01591d8e2a380ad0ec6161426fc4df0c0301bc28944df85a600a42bf84df09ba15e42be81cb039a07242c6806b089e115407181df02ce05ac2c48281071e04a432a860102411d8e2ae8547015a01bc3b185128ed30e3c08c81288ec7039c0ef84dd0af215f43b180e703be055c3b3c1cb0ecb1d9422a47638052059c073816b00b616241ae838f061204a42c5811907760e0c1e383fa82ab0f7c22340cb8132032c04b40ad8af61d8c05680730b0213742bc806b00de112c289815500b6014c110821f03ea081c2c182cb055105560aa84dd0afa072c232476580d6113a0aac15902aa0e0a3b1c4dd0af202b4035844f0b0e055c26e857d039a072c2c6845502d618b42c440ad8ec6162c26e85790afa01ac22781df0d4602b41d4874909f51d8e338858503be037c289876180e6160416a875f86460a9a3aec1070eb919be0c0866e8ebb03dc026475b85920af23acc3b308551d5e029805507e11d5608186ae8e830154028835a8db306041fd44898392072c23184890db20bdc182874102dd1b6623184890846109c206816f075e1b6203cc079018202323a9c20705711d460fa874f87560dea3a6c2f7084d1d2e17b8749881a108a3a3c3af084d1d162118421049a0bdc251474383be072c0e480ef0c151cfe232806908950e9e1d3873e8e8305a436c860b0e7f102c21043d187a20f2c305464f84ee193a39ec3cd0ce90e5e1cb84068e770eac32e473983ea0dea39bc27706b5021616180850579034e1df8430810b034c0424735879a0e02399c4110e651bae1d286ea8e67104c30547318036087a397c31b054d1cb6209843a890f09ec243472b863610b2394c25b08591c9e179842c8e4b101438c4723876e08fa2fcc42b085a0edc2bf85f88c1b1834153462f8c5e080238dc71b087906a60d481a1035a02a20bcc18d02f11c860e6859e8e3f) (ReplayFast.packedGroup 6 0xfdc14c85210b7a16ac037824c89bf11742b7852100de182429e445d8b8e01c4290441583a6161a1fbc55508ba148433985df07ee171c039853d09be15bc0be883a87ef19cc2ef8415066214f433b859b07ee177430786708cef19cc2ef841506360cb411f85b30add19ce1fb85dd082a197e17986aa8b6706e43bf445d88ba01bc29e445d88ba177c20a833100e2171a22ec41505e601bc29e86290d61105620a87730bbe16cc3b385c6882b1dcc2ef85b30b8e105429e856f0aaa06f422e817d0ce61e9c301445d8ee6177c20a853d0ade06f41fb85dd0b7a16ac27e859b0cbe19dc29080ed0dfe01a40ab844b0e7e117403c80c90e6e008233bc5b30b8e1dcc33b85de8ee70fdc2ee84150a7a15bc332840f10651d9e20a853d07461b8c2b745b387ee17742e885b30bbd174618086aa8b67105429e8639082a14f426fc56f0d4a1d9a20ac41500e6171a20ac41500de148220ac5c10ba2105416b88350b65098e13b84df0afa0cfc183835b0ee6035c1e8826307dd20d627e85ab0b7a0fdc2ee88430b3620d42ef8841908210b2421c0e70ce21bd439b816906821d9220ac3f70bba20d42ef85bd0b5613f4152872f03ea10542cd80e700d617a422786eb06f510562b781b9082920d61fb85dd075620961848426897b1d341d3865d084e0c1424b84bc825b00a40ca812c87ef0fdc2aa4635814618d21fbc3f70bbe20d42cd818b104a148441f8841837215ba41fc19503c920ee0dd8754904b20d42cd806f00e214f42e383310dbe15ba1fbc5bd0b5613f441d853d107e1484034844f0ee2180441283f6907f20ec29e88350b36062c41ec195020607aa41dc8350b36062c0378521032a15bc34787950b0d20e6034844f0ee1170616582a687ef20d42cd84ff0d2e18a421385e10b0e0e8c0d685c107ed207621483c5065a207241bc1c10b0d20d641a88370b8e0f9c0e085870df615ba41ac1cb106a14f433884fd0b7a177c0e0853d01ce0c2403582fd005520de039853d106b0704358c7dd0b0d0fde0f4862f07c60fec1ff8445067209bc1fb86b106b511b627f846c8ecf161c0e0859a8c1f166c0b581690b7a16ac27e8766847b183c16040b9836208f405c47778536108a33bc4310eee16cc16b872f0cee15ba3bbc56f077e085c3bb48338d4a161a3fbc06d0fed20c6038824d881e18a43008421049a1c5418843a1880e031614a82930e3a1b5c1d0408183260314040475f85a61d7a3f8c7f10abd20be241811c8ea70ce43a946bd840e1af23f8c3b70fe111ee23d852e8d7b01ec1c086bd05711e4619f82b88c6f14443c8850c8017030400543c3884e0c14251423d836218dc3174237846e08f41e142b3856a0acc03f86e084c710ec0ab8732848b03b41ac80c904c61bcc23484b906ba0d0c2138423048a102c305807b105d20b616b82a68fbf00543ef481585d60aaa39cc73905551e2e213864784920dea15dc2bb02ab055410945ed84ca1e2c1eb45658aca15ca0f9c1f103e617b42d345658c8e15b42b2856109b21bfc24486070fb1191e32384d90ac215942b5807b0392072c39f80e9102a20b2417c1f103e60ada416c08d03be014c0e481cb0be51bee0d987bb085a0c6c37d482b8cf61cda414c7390cd5209e39c82a8904b1034411c3050bed20861948319095d198637d8661076615c2129c253047d207e2f7804c89630a14258481d8d8208fa40dc39d047d08ae013822a882f105c20348198382161240bc27b06b91b1e21f842d0d8e1ca4215839b047d205607487029027106420347f789ca17da2dcc5b90fed20460d184410c1f0bbc307480f8ca213ca3fbc5a709ea182a3b5c30b03f61a723a3c30b0e8d139620687f682df17cc0b784e50ed51c2e3c283750c390bee17d870a901b0e3c20047278e4e0d62405c7ad0859202629881b10ac1201e12b842e900b038c15247b385260ad23c8c7b30a25105633b8430801f0044007838487430ec41bd43778af2105437742758742045c1bb41b5836a06cc295402b82ae00aa12fc26504e903ce12f80f2814308e4050477984b61e423b7c1bd0ef111f60d9847c8dc30044370425987761dba071c259040101460b580e303bd002e005805082ef05dc2a347f587761eea06cc0d90fe9200e195863e8e030364380480183de0dea3ffc02301311ff6029821e8ff707c41c047f9851a0eba3fbc2fb08451fd607484648287050c0d242698ac214c43c6826884bb09740a8417782ee14a23f9c15d07051fc61df86e48e831d0404647ef893207f223ec3b702720522230c44b08ba0082135c54303821132123c26b0ae902be10382b903220e12050c3b7036604e40a7814902fe00ca015c35d00b611a4231847d08c20284057824700551fb60e985768fd7016c1ae47e9839a16523e5c1b50f95051e0b881468afb0cfc2be44c58fd2157a250c5af08121bba13ac48707aa1284262827508b11fa63288616886706f421947e78f1a188a3d6c31b0f59153e06e854e8fcb07342a4417782ee15123e5c0a50f9503ce02c80f28fb3015c3ec4437880e10dc1c147e383660efc1db87e1885a0c6c11f45bf8b7e0ad23efc013012d1d7618d875c8fbb15bc352c78d0d491b8e19886e285db0bb415347db815a14b23ecc05b06b51f5e05485368fab0a5403182b68fa707c40f985a7067e0aca3e8c3410571))) (q (ReplayFast.packedGroup 6 0xb3c267400986e2099c01980350056011c022804109ce13b400480050122002c30c805309a6072c07481c90e7d002e01980ab006a00ac1a984ed001201c432984eb0ff2081c06181c9001603cc10f4091806602ac01a81db005600140ef81670122132c038865309d6081c34d81910cf1024600b801300a6066402ac12509ad00ce01a8005039a130421f804100aa08e40198035000a131c03784cf002600540158047008a01cc30c82d5012603540ef8167073e0e6c0a584da80ab00ac01a8005098e07342608041008e0114039861900de133c16a80550daa12bc19082a6811707a40f3817d0335014e16a80b0806b138c0158013000a005404884c7021600d402984ca806b01e427180050056024426381ad0216011c0228041064a02dc05e80a5011600d411c813d0351022e002802b09c602442638079035a042c19280b7014a011404581390351024602380450082004c00a807300de186426782d50c4d01e60028091099601e427180b300e6131a03cc00500f102ce015810b000a02442658013002a014e0388053099d02460028615000a0244263829900560d4c27384ed0382138c31d824d0a0d02c600980150c8502460158013000a005403784cf05aa024c088815c80ab0114176402b800a00ac2658073000a015405880910c3902c600284f30056132c05885070602139c27680090c2e07240e580b30da21394213840b04961d0c30580bb83ba1faa059c00509e600ac26583010d3902c608a8005098e136c0de80b3000a185c02380450082070434a876f016212bc18f80a50862050c05d40b1837a0edc09c879f01620692059c4db008e011402081bd016602f401882190d2a1f2c25783b70f3d02ce0de8047008a010418f8333095e086434a814f01661e0210cc00502bb070430b411589b60154048c4d7002e004c30d405389be0242015c0530a0e00ac26d81b9085a1ca420a408b8116038605e80b70062029425740538056015400280450026014c263810309be192a029c00509e60bf40358309084e108c20584e709da002427d402b822a015416584f7000a13cc02380450082185c02981c10d2a0384283802b098e06c426d402b801213b40e081cb01ce19c42f48309005503860228041008e070434a81b309b5014e26b800509e6045402a82cb09ee185c0e582d709d60a6404484ed0012038428381c900a6077c33880ef08ca1154235848100ea018c3ea8193040e0472029c0170026139c276800902ce1224094816b04f2014c281821f07161552070c055000a185c08a82cb09ee13cc21681cb09da002400282f30662131c07386710bd20704015c06b0055022e18e832f095d015600284d306060014269805500de131c30e81b70362185c03cc1c10c29015602a84f7022a0b242758079000a13cc04580e102ba140c1dd84da81c3015427b800509e6006400a80e10861022e03c800509a6015427b84f30a0e08641138019002a022a113c4e709da002420e8838843301a427384ed00121d3421084270816208a0aec019002a20aa070c2f3011719ec1ac4079800a134c045800509e6134c0c9815d01b603ac03484a680ab001427984d300f6045415682dd05b6015415a8339043211042604055800a13cc10c84c1042e01ec156819300f20ce41a082af01c203ac046805300aa089c38d8266844f045411383c707be0fbc28140e182ba13b4004846308b60384010808c81c313b40ae800908d2124400280ed01c20d5427181d9098e18ec314850680f301ec0c9815d052a001427982170586129c273800908c201e2161c0eb0e81089e02284470d420d3c1138814843301ec19f8791056a10140c9871906fe0f1c27f86a1071a135a08ac115058613da08ac00509e6045426985210432130403d853d080a181c15a453d800a13cc08a84d30a42086426082ad0082011c022853d0c3215bc1a784408adf1cbc2118506843301ec0c9815d09ce002419f879103ae18141ab82b501d61014149871906fe097c10c86e08aab081c133453d800a045403884d28a43001408a84d305e60a9c181c0710995045600980150126001408a84cb09e60064009801501aa0c0c1ac835d067209bc15f84f70d5a07d411481f909d50c0e0028115099613cc17983030602131c28381030c2e0014265806d000a072c30e81c9094e10cc37a8502882b0c6c2d984ae822b004c00a80930fbe01140208415022a137e0ca84d6882b004c00a809301aa001427984e709da0024081861703be18cc153850705e61fac24443f780c60ad2133c41507ee175413385c709be0cac29e44df89be166c420841484cf0fdc2ea8267082911b60ca818b03d511760c286b2882b10542c38554882b105417985df07ee175434b86490bc1105629083f70baa117426f859b022216ac2f084150ade137c2cd81ab08d916ae1a483688aab0fdc2ea845d09be166c08881eb032a155229ec0730a79161e26f859b09fe012c2aa452188ba0fdc2ea82d50b8e137c2cd85210bbe01cc31e853c8a4311741fb85d505aa171c039853d0ade1a94365858689bf20dc26f856e89fb077c1f683f10182058407944df8d4a14f426f85df0b7a16ac27e874889bf137c1fb85d504cf0c8c22e82d50ebe099a26fc5c7106e0fdc2ea8073100614f222ec45d0b0e148403787dd0a79117626f85df08ba) (q (ReplayFast.packedGroup 6 0x129c31f84a70d0618e42d044a7863e1df20a5c421081610341bd8427029601ac12483db09290bf61d883a905fa0fa6035845e84db09b4037852684db022417e85b10a1201ac300836504d9086e10387d508dd057e140869e818f081c0fc87f90d3619e41c0867f0cae086c063815f0cb60fa42f64231871e0a04118424b80da1394211869d084e102c125845e8947173424cc2610851116622784590e060d9a1afc33904de0c92166c2cd06bd0d8616d823886bf0a0416a835f022a0d8404f4497871e1952249c38f03161a7a15fc3b9013b0afc214409b8136027422f415d8c020dc2089c15d07fd03fe07f81130099124616a82bc8913042c0f4447d877a0ed42db4471840e19e4235c1190e6204921a6c38f069911a616a84408657009c09442ef889e0194203413d87ce04f432e41fd85de0caa0e3c1fd09320da2010c4710041011e02381c684db011c1364173808e05ca131c04704c5119e02384bc818b011c0624465808e1fda231c0470dd50e8602383a088c3011c418445f808e17da0b7c04702dd036602380d888b3011c3804455808e1d92229c0470be5111e02387328887011c2a740f1808e03c220ac0470be10f86023877087bf011c23343db808e1b5a17fc04705fd0f0e02387448783011c39f439f808e1d0a1c8c04709110e36023871c8717011c3334389808e1c5a1c3c0470ded0df6023860a8623011c1884235808e08d21bac04708a50dce023849686e3011c254436f808e11621b6c04708c900fe023803e86d7011c2314369808e128a1b3c04708a90d9602384fa86c709fc191436181fe01321afc2830226027a1aac315047d0d4e13f82d306490d4603c875a869f0b543894349857e0d221a6c28108050d2618b823e868f0984216414f864a0c8c0668113009a053c02a840082e70eac0b9434583b61c421a0c1db0e1904ae1c7812a821b0654086433786a60cda19ac35306690b761a982dc85130d4c144432b86a60d4204fc36d013d0ca61b5809e864f0da404f432586ce027a191c36f013d043e087809e8227044c04f40f981f2027a07ec0fd013d03fe07f809e86330c6404f4317862e027a18ac315013d0446088809e858f0b1c04f42cd859a027a16cc2d9013d0a1e143809e86430d9404f42838506027a140c281013d0c361b1809e86070d8404f42ed8692027a16dc345013d0b561a3809e84ff09fc04f42d38642027a167c329013d0afe193809e855f0c9404f4105820a027a084c109013d0a16195809e84eb0d7c04f426585aa027a130c323013d042e085809e831f0b4c04f417582ea17bc0c74257835e062c41f420f835e10c2023c20f008e12b2095c18b0255083e13082650701071e30083c282ff1b8c3b7849282e3110c2ba41358e5210b41db87a4800f0dd4003412f8b26162a059c1ab041d027e04f8552814305fc0b8804c813f02840598585081e027c3d740058bde001204fc12f04ae166404f853b00de19a428f412f825e095c2cc809f0a7601bc28f85ff034904be2ed80b303a61612059c56d04ae16640d5880e813f15b405581c70142027c36185d6813f074c2ed82570b3215b40db817d03d2063c08a80a101ee103c13a851f015616a427c81d1016604bc09a819f050a0d3c16f8069013d0a162b6834b0cde08fa059c56d04ae16640be81b703d2063c0e985db07c60454050840f0166059408c8407070a064c337814905620ed43d885ce84eb15b412b8599036e15fa136c6010e9211bc213830b0fed095e05088190b7616a427c874904ae14ea133c38f0ec5095e3e3856c82ab055415e417386f6109c13686a3061a1fba086c10d0ffd04fe0b083d68257065409540b982e6062409f80a30171093607d814e8473006421e40f381e60682115c045005502862b6822b0bb2028411c87ad0c62166211cc5b30b3102860508552838f1f2429d40a184561764050856d077606040e3879f08fa1eb20e3c3bb0b0a20740e385da814308ac2ec82390bae15b4371853b00a202840d9824d0b09028637184310f5a095c050858484af175c371853b00a2093603581c5038617ea11cc56d07460efc41487b6845717142ec80730a7608ac22f856c84571714039853b0ada17641db81bd077e1ee2113c1e30346028c0254219837216cc4054215824e02440264213803a1a12107c1e703ca03ec0c441a9865a0c6c37c41438b12050c08bc11703410016002834c8173001405c41a5800a207a070c00501c1066600286d881070014041404b800a012a0c7c0050c5d05e60028178831300142fe4173800a05ca0bac005031105760028174829f00140c7404d800a013208bc1170c45052e1868426828716742c481af03560f0209ec3ab0b91047e1c782850455001e0028006822b0f8c22240f386fa09d2074c7bf04cd03863318266812b025413340c38c5a099a059c6cf04cd02c631582668123047c1334079841e099a02ac3e104cd014e1ed8266808f0dcc13340458716099a020c38d04cd00d61be839080670e24133402b870e099a00cc3df04cd005e1b88266802b0df410a401386fa084a005c25704b60a8a004c3b308510016015807900660014410800909b606c40704009806a00ac01981db002e004c06a810503be06640b38054800b00d400281cd0a1500160158019000a005400484f70ace0d1c26582bf00e2) (ReplayFast.packedGroup 6 0xac17983310ae607f4314855d035a089c2a241fd832a1512068c0d103f90b7620781a882b31c54188407d80fa15cc01585110ac213640ac83b1075201a4227845f056a0b0e20382e3084505662b985110f1615cc14c85610c021084213806f081a0c4203ec02b0a2205642ae807d08590566015851100de14ac0e0863b0abd01f603781b4805700ac2b8827d0ae601f41328751054901f626c85c10ad600ac2b8827d0ae601f41d5827707d6158434c815908cd01fe13b83eb02b2087c3ab801f08b60dac03f87d080fb081c3a7870503ea0a940628265056e0cec03e83da8087010c191427d88520e8c39c402b80560f9c214820b8746082a015c5c10ad6022414c856109b215cc161857505f2046413e81a90c02103416e852b08de018c01542dd904a01ac1b242c3881218041d042bb8ae6158426c855f024e0734295821b0ae900ae2a2821705860064022802b04220aec30642c385fa15ac10382b7052a0b7416142fd842e10fc1ee844106961e14197821a85f31b9c06142dd857a158426c80ab05ba11ba10dc0c30ac60b0c05582bd0ad2086c2b582dd0b82144216ec41b0ac213642b2855f035205d4159421b8ac2136410d42c381560af42b480c3052e0b0c2b14297855e106c14b84ad0abe159428842c38ac21364234856b04371af410d42bd8ac2136415e830b04950af6036856109b2113c15a829b0ac21364125405580aa059215ac40b081a0da2159c40f0ab90a2e1f6828b07d50a8e14082d9013d0a5e08582af00c90a2e02d841484fb09941534263835e1b1a12fc6610f0a0cb421441c3838611520aec4230f3a0c1417b815c844709840c782a6842b0c6c151406780ce01ec14b420f81fe07aa049c2c70579021e1d4836480bf0444132809880870a94145804300be024c2e08086841720a433041a988420ea417783c2834f0b1c248410f821e03f4026417b8602092a0a1c2830099045e2b885ad0a0207042c481170bc61f9c29f812785fa052a08bc1c10b1215c40d9811681e701dc0c940b785b61102032c18f05020c8a00dc0650a1a01ec0c984d103ae14c40ea803f039a0f040388537023214bc0e9852d0a5202dc046801b003a14cc29581ab02fa0d1c0948541071e1024332853e816f01940e6852f03a614b406a852b0356022a048c2d90d89019601f85290122065408880650a5605f40d581e281230734297406583a614b201fc33f01e6128401f8089016e0a64048876d0d1a07340eb81d50cda058c18282f700c902e629f857101721622032c65d072a0dc423a807500ca0fda048c0f303a607342cf858b0122050c0d58572812303cc0e6859f007e022433684a103aa075c19f80d5020606641ac823b06b6150417c81a70bc605ec0488559032a099c2da82070cf206443c840918bc615640bd8195008a024409341a7867e09ec1e584470e31050e07981cd0b3e050c01f4163890e03c41ac40b7807e03cc0e981cd016e167c2c585cb00e615040d681030287156409ec19503cd02de01f81d3039a1a3438785950a6e16040d681030aa204f40ca87890b9100fe33681d503ae0cfc0d3876d016e050c28d807b0586064c15c803f06fe20ba0a1c70f034d02de0d3868d067e1db415680b7042e0b7410a40b7834e0cfc3b681a9067e082c28c80f3094219b40d3876d0d1a050c24382f3039a14540e985130a1a013c11182f7081207540eb827d035a0f1c015820f06b6035405b80a3009a058c04886b4841f083c12f414383aa075c0e6833f04c603c419d823b028509f610580410a1d082e19f81a70eda1a3433680f309420ab413e821704160b7431041a78cda03cc0ea81d7067e0ab4292807b0da601bc1618193056a0ae42e5803f080a130c38c827d06fe085c16e82a705e6069c2be839307a909f619f807b05860ae4131c1d503ae1b841bf8436842b0cfc3e682ad0fa61884105420f872a1082105c1d503ae073419f86bf06b2121c1ab839501e209c403d87b306f906a619f843703220dfc15c4143867e0dac1b783d106fa12ac24f83d304fa082c1ad879100f603c2079c1d3041e03cc2a384cf0aad03ce0e681d3041e03cc2bb859d0fea157a079c33f039a074c07984d7041e098c0ea81d702861624022821482870cfc3e682ad0fa606bc12b84c706ae121c01f84c309b617240a1843103520e4c1ea8719080a111c13882b289b7121c14682a10d760aca263c257035e0bcc0a1843084c71454289850f0a4606bc0c581e901aa1c9a107c4d701e607540eb81d3039a0cfc13184c7090e09ec179835b07e203941d1820f0aee1dec297420f8746083c1d186f10a5908560ca818b0bfe19a410a44cf8fea1512243c4cf06b1098e19f87cd055a1f4c13186e105660cec39283cb87960f44243823b06ae0c1c0784263867e1f3415687d304c603c439b44d7867e01ec0c980f303aa075c3e682c3007e20ba079c33f01e601ec15a82b9032610141bf8718886f064c3cd843681e703cc146833f0cb2064421b40f383a6073419f84d701e6151c28985770b12062c41e87da81e703cc2ca86fb0abd03ce0d780f289af1ae40c885be89a700a416b8098899f01641ab44cb822207aa263c33f0fb112f60fa81f90b9a099415782a4895f17e40c941fb83f6117a09ac135085512a625483b3085606f42ba44ad8502041416c83228953)))) (q (q (ReplayFast.packedGroup 6 0xaa0bfc17f00550286050802a868b16cc0154341868a00aa04ac0950055022e045802a828f051c015433f8c4a00aa19ec43300550cee3cf802a866f1dbc015432b8dc600aa17ec60900550bd63c6802a84b3096401542e78ca200aa09bc137005506260c4802a85c71b7c0154187830e00aa170c693005500b6016802a827304e40154145828a00aa0a0c141005506f60de802a82fb05f4015414d829a00aa018c031005500be017802a82930524015415182a200aa0dfc3b5005506e61de802a836706cc0154181830200aa0dbc1b7005506c60d8802a82bb0d940a5404382ba148c08b859d032a010c059c0b3005505760ae806f0a7d010e0ae853f00de010c2c4815d0a7e0b8415f821b0a45010e15f81b902ba14fc037852302220654269804303ce06fc0be81ea80870444132826100850b8634785e2837317240ae80730a7d05760dc852302ba01c42e4415d82ba1f9c015415d857e18ec2c485e300560afc0be81b70912103c0dc85230b5a14040ae42bf822e16720dcc1170b3a00ac30f81b70ea903ee1a0802a8107065402480fb010504ce099802a82e70a3c209840682870eac300873b0e9e19940b984270a12092420684650621019e03d81b906ba04ec25b84b5060a0c040338142857b07c41c242bb8a1a01ec29c425d8d5214bc2568590837312ec1ad413d879a1cd41e7813d0412127c24e848d08c60fac1f6827b02d906161df81b9030a097436f42b3839a1452150c38f06550146028821f054210b2028c05105430a14130850d00e6146a028c0510852070e1db802a80a314541508523099a145c1a4842d005606f40d9850d0a2601440e281c285570efc01540b7816e08fa150c2a10a4e073428a82b3035e0aaa159c42d06920ecc1508527039a14543cb82ab83a6144a150c2ab05420d241fc83030e250a8621483e705410aae155842907720ecc1f9823f05b610f2155c2610a360d241a7851d0556146421a84cd018e005a155c34907660aac14083f9069210a2155c38f0a1d0a862918297877600aa149c2bf047d08e616a8238852300ac3fa8512842b0dec0fa821484fb133428b8126821f0a040874183830601840f0815084e306542654241840e101435b8678821f043c04f4237830a00aa0d5c1ab0055089e204841f07d610ec179835e84471eec01540a981521b0c2a040a98152087e0dc802a8153086c286802b015201c429b40a9885a16cc054421b832a1a4401541fd874620a20ddc1ab0372162a02cc01d043e016404641758526101c17383ae82ab003c0e680c682870e5c1b9413b82760d7209ec33d0e5904ee170835a81b30bd415040cb85420a44147845e818b05843f9401f8eae007a015c0c50ae61514015856901b2157c03980710a5614440dd8103027903160158226813303fc193832305da050a03ec3e70c3e0e3c1fd402b81b2157c03e85730c7614ac015806f0a220b5c2a281950052032c04b804b00ee12ba03ec07d0ae21aac03e8571074e00ac10b80d90abe158426c866502e61d3c206852b0492117c0fe80690a2101f61f3802b013215d406c855f0ac2136430085450c3e0e3c096851100de01a4295844f02ea0a5c15983c2805702642ba80c50056030c2b8402b827615cc32f856300fa158c09d85730056144403483a709b21d2c1ed874e818b04ec2b980c50cbe04ec2b980c50e9e07d415540c58ac604ec2b980990aea15c4062802b04361e8c28840c5813215d42b88563027615cc0aa82d3062a1e141c9834f07ba15ac26c843d067203141d7415585e603642af80990aea15c42b1813b0ae6158426c862908461574205840d02ea14ac037806b0a22117c11182410ad60cdc165834b02a904ee2b180990aea09f4179831b04c20cb43c2813b0d8215c2111c0d90abe158426c82070a8a0cec30f819508be09c4238413b84ee181c1ab4099846e15cc06c855f0132088c18d826106620cb43c2803f0a5615ac03782c90a2215140e98195021a00a42ae80cb009a06bc09d4223813208dc2b986890ad600fc1114099846e15cc2b1827d0a8a08dc2b980d90abe0bcc1308331007e14ac2b581d300de157428882cb0dd2095c0ca85710f7a0262121c0e501ae105211bc56109b2082e204865d07520ec434b82ef0e2a0da206cc20b0ae6158426c860105c6036411b830505ee0e7a11bc0d905c6082c2b98601057a08dc0558561057615c433283ab081a0fc4121831085770364179820b0ae60b8c0ef80d5057a15a40ed806505750366105857305c6077c30081c9057a15a411b856109b2108c213840d07620eac1b9839f0ae203641578511095a00ac2b142e3841615cc15e8569046e077417e805b05c60bcc1ae82ae85c7082c2b982bd0ad207342ba85650a2200ac17142fd841615cc30081c903960bf433283ab081a109c1bd82490e0d0bf60e481cb09b2114a11bc52b041615cc26c8561024d082e19f82fd07ce08dc105839d0f09082e0e0855d041606d4394436b80da112a077c0ef102d0cfe10581c10aba06d421542fd841607042ae82fd036b01cc0da42fd8856082c039852b0f0e1982105c569041607042ae86410a56158426c825f80a207240e584548417082c0e68574841715c410583c50d82097a17cc281013d0b8e4168562844f0af42b441fd83fa0a9c18e832f0e1507f608182d70ac6) (q (ReplayFast.packedGroup 6 0x2c601d803d0cda02c201ec03300e6001403885170e120bcc01e81c10af100f60de803c816300cc039800503b60bcc14f833d01960afa01dc033007601cc03cc0050b261b7203bc03b00ee07042c5803300e6164c002407780660704039800500e2076c03b82bf037a19b403c85170e1215e4179803d87aa0b8401e40798066032406581c900f20a7c077407986d60db203bc03300e600140de833e807b18d4026403b8d4e00ca01bc1b1000900ce0ed8033057e07042c087c30b4a13c40e08581000a049c1ab85ca8067169427881c104be1f140024011881e1bba006c41b00e200440f881ef046616943a785ad001a03b40ef816702ae07cc01985a30cae0dec25086ef083a0912019c1ef059200cc3fd82bd06f60f1c08c83a30a960e3c1fe812904de08943644033859200cc1a8807901620ce403b835b011a09bc1174011801a03b437983b6801b0034377806f081e09a42bc400d8132180403480ab00e2076c0ac840508121034067824907620eac1b282bf001a004401b803b007a003c11c82b70b710566300842308420ec40ac417f85aa033a079c18b0069025e0798096817b02f40024171863e00120b0c31d000904ce09980ff0115042e36080ce816f0694067405d831609c2004c05d062e0b8c004409d835e07a2004c009052e1262004c009013a033a02ec05d0526002406783b3093202763f4810b050a0cf202ec293043e1d6201ac1110d5d002601a809d001100d61dc8009816e0f7421e83b309320f741a782ed02c20fe41ff83e502f2013402e800904ea005c00a803504aa08a20b0c3b3060610a20a1c3150dd9030e06180ce826b0d84067412b885a0c5c3f8842a820b0414002411b8f1e001208ac7a1000903a60be821f03d903460db8004819f033c29383bd0bca01bc00280d10bce091c361858c81a3033c29380710b9a01bc00281bd0c0607f40bf40cf8ab603a42f380cf0b6203441d0826d0e9e001425e814281a303a42f380cf01a20414136800481a303a42f3846d01a21682074c0cf01d20e84254800500e60a5c25140e98b62142407481c10b1a097c0b840e981d2173408a85a081d3033c26080e90b4203ee10f834681d316c428481c10b1a097c17a8004819f03a42f380fb019e0012065c06d08ae0dec1d283ad05fe032a07dc0fb00e6173208ac17d1076042e039800481f703a42f380fb0b4204d40d9868281f703a42f3821f026903a62d8850904da001416e844c81a309b413540cf837a10b421581c3094d02a61578004813301bc002405b8216001200dc18903d1001629480050a7e016c054852d00361434023c1950165006e00d805b000a14fc054852d0356068a00dc089019e011c002853f00b602a429680fb0a6e06ac4088543003614e4163823c808f001429f805b015214b429884d10132150c131854107561d34034844f008d02fe0b0815707d9026604480cf000a14fc02d80a90a5a076c07d853709a210d400d81d701a214e416282c1040a0b2439a853304ee084c04c83a307561504074833a8133075420a83f0805703fc1b9400580b600ac2688531000a082c2a140058a62134404c8115033a10fc00c83c7000a14e41c1811907021f3c1f1805b086a076c29884d1023614a40c5812b0a1a0a8402680bf03b2123c034844e822b14b416e805b005703ec29b854100561ea4171402b868a016a002c52900b6062c36084410696001429a802b0a5a06ac0dc802f02a100ae04c805b0a62134401582dd0a81026602d8529031603ec29b8271022a0ce416d82d50a720aec15c80990f9e030a04cc18f0502125c2498098822b016c07d8537022a111407f83c700320e040c285390f9e063c17c4185834e0b34009406385ca101a02dc0e10a5e14c426881850c02086c3a5847f06e2018c21383ab018a110c1cf835d00b60eea031c4d10a620edc286847f0e960ed41798063083a0bba031c60101c203ec29b853109a20dec210844f03ea071c2028063054a085c16581b50a71086e0c2860101f614c410d82c304930dec213824906210b0e0c2821b0c02038407d853107460eac1d8853f06221a5c2a1852908d20f441ca421b881a0b0a0c2c5410a5e07040c2852c836b1f3c15b4185836603ec1118185085903ee07d852f043615040da81c106ae14b20dac53f01f614bc0da81cb0392134437a83670a620f4e036844e87a306041a641b581f614bc10d8541036a088c0e0852c836b03ec297821b0a820aac0e18535062e070421681b50a59086e10d842109a214c4036842705370c2c125c44f0569086e29884d10496107414d40fb8a52086c2a080fb07a20f4c29681ab03320f5609981a087a7086c365854084370f4410d852887a301c428643cb889e0d9a1afc17d06bd0f0e0dc823e80a7014c30943bd877a0f0c2f385b10a120eda1e1c4a900de150a1dec5b100de150c25483bd0bcd0efe16383150e3d0ef6230844c876f01a41db43bb8396072422943b7889e0ed2042c01301090ed61f0847f05690ebe11b81e4874f06e437642038a4a01c42e5411f8962080c08f43a18086155a1cac5330a72003c12083a086ff070c11f418583861f5a015c1850055086610c802a86e711740154183830600aa0ddc1bb0055044e089802a86df11f401540d381a600aa1afc795005504d609a802a86af1fd401543498fc6) (ReplayFast.packedGroup 6 0x1b430084e508bd025601980c70ba604340218095022b060416c828103ee0d32086c10d0b5e141412f40958b6a06d40aa8095026a0962086c5af0a0a07042c5806d089e07240e58367009f013c06b40c7821a031a06bc03701ad031e021866d00da1804272811507460ec41e881c30256031c2d1845e8257169c22f411580da2004213829b084104361d588010cda01b433287470495029e27080f8810f021c2cf810d036212640fe87f101321a1c053806f0a29029e1308265014d043601980870b3e01cc095408789c2163c093808681f30eac0a54087810e02a404f82170a2a04542ce80f90b2204342cb8211036a086e079807b0232056c3a9822a842f0404043c03300e6021a0e1c0190129021e08a8033010e01c428a40878b3a163c270825d03f201b417d80870cfd04561d585f50229027e04f82170ab201cc019849903860aac06780990dd9085e04f821389aa152c09341ff83861bb20fec1b3068d07de076825901320c920f9c1c10159076608b8238838b06fc1e14109822e056418181bc813f152404f800d0a1d0146028852481f302a40328281031e03e40848325009a026408f81bd022606e437241b1800a0d1a095c0050255027e04f8559035b06bc0e2409f813e00cc080c26503b207d4080874f057d040613281d9015204140fe409f820a040416c809f0d9a06c204fc281013e0c8c0ac8099035a057411f8117022506c626a854b084e1084185840b08c904062a5854d03f21dac17d867f07520da426a854b07a5035e1ea80a3009902f605e83d50146035a062c3d1005205740d882308097031402540f5820203d4026803707a9078e08380f707aa01320afc0a904ca057a0ebc0cf03d205640c441d5801a13f207ec26104ca0d1c24c81b303860aac11f809905e2029e19380fd014d073e0f9866b05ae07fa0c8c10303cd051e0f4832107fd00c60c6803101790436163817f06a61c7a079c07b0325038e083804c81bf10ac21687290386046a051c0370146068a06bc02d009903160ac80ce8107020c00685248107031410b8013039a16bc28280890106031c33c82070396064415b8295089e11bc1b3867104f21ff2041c5d30a0a1b740e5803b0f320ce406980e7006e020c27740d383be1cdc3ec845281070b9c36e405982fe033a023c0470b3e1bd41e781cb00b1011e2da806f0a4a011c2c5806b0b5e141404180d701ca073c22a408384ee16bc282813b0bd6113c22f846303ad017e33c808080b316bc2828454803b073400e859f02fa01642e5805f0a4a01bc0e980d280bf16d42cf85af025a065401482670082017c2f1803f027900760e6859f003a0166038852500e6065408180df02fa078a00ec01d01060ab42d78505042e172c02c852500d2115c24f820d089607342cf806f01be086c10983868107007402c85250b5e14142e9806900f607540c98003105d01660e6859f032a074c059858a803b172c10b81cd0b3e074c2c5801d0376149402c85d305960434041804d028e038c15440598e7a00fc07985e2803b172c0e6859f0b5e1414034806f089e114422580df003a174c103807b00b20e1a00ec06f042e0ab41c3801d043603ac13c8221027607da10dc0a9058e016c40280bc83ef07dc1ef415f82be0762005c2c70015069e1e680e082bf038c05e415d843603b41d182f30d7e057407681cd05d600242cf815f02220a8a0afc0ed07460bcc35f83150746002411e415d81da0e8c179800902ba1afc292415d80de069a076c225023e05740af82eb01da069c18a876082bf08941fa83f302be0572112c225043505760df825b046608a412284e90b4600241d1823d04b60e6c11f82df02ba069a122c009074608a411e83a305e6200426e81f903ee13c41b782df034e109420583e8847b16d433f85ca812705fc049423982fe056a119c225047d08be09a823e84530e7412d8354844b0bac0ad4223871e0a04308421b84b6206a0f6c195020607b2100c59d0012167a0ffc807040107f61b18065040107ce0b082a683b302a415241d787920faa005c00b0e3d0716002842c830b06140e241c7878e056a013c109004e0a0c0168060838b05c4372415d8c0201ac0ae417982f220320dec1bf022506de08f8168836b0f1c33a801883630a04032838f064a033404c81790d1607fa055c0ab0669029e05580a6800b06f400240f981f20012084c109000906be1428004835b0b3c00241a78632001207ac0f5000903de07b8004805b00b400240b5816a0012083c1070009040608080048207040c00241a5866200120cec1ad000900c60188004831b0cbc002418586660012052c0a50009028e0518004819f11040674169887e033a0adc445019d056617680ce825f0d2c067411f87c6033a08bc3dd019d006600c80ce821f063408f40ef83de071a076c2d9021d036614780d8817308dc05c40df843e1f02019c0330b2903760ad839881330b6c067400d801a0264037807881a704bc002409980e20264019407780ee02660698099052e045c1d180691002077c379816908b2071417e83490fb5034e06f80cb85fa001204cc32b013101de03b831b085a06cc0694077819601dc002806f01a7070428940cb836602c411f81c3044502c619680d280ef0cac19b837e807b00cc01d8077007a02c41ac80dd00da121c33681c90795))) (q (ReplayFast.packedGroup 6 0x410f842b055610b405582eb019d00960008025006e080a01dc0d1011603dc08380b6806f1564016c0d1004f05f40f640258002007e06883450e52046c2164019833a06dc0f480cf019a038a003c1e5049a079a000c0190002007c00381b303e5001e00c8013000200f405880070fc1007e000800501bd006600c8001003e010c14b802700e600cc214810b0eb9007e016806f004a0004009802d003e03842c784e1079e00dc2bb806b089e122c027837b00761254139830707e219140b6403b82ea19d41e483da800701ac2278003097e120c027803b071203942e1837a809f0e941d68463071a204a01dc277017e0fc41f5811d00fe0f640c982b1072d007e28a802d00020094019858f09c2165c16580e1079e00ec2bb806b0b820aa4227875d03ea12141c9837b02620eb4231809b003d00ee000803783661312016c001004a00cc00281a508620e8c41487f0804b01c40128012803701b4227801a804b01cc07084e10b1e003423d857700da115c012828d082e101c17f841903f61ab2012c06d08ae127c22784b7079e08241c0870501ba0bfc0e8816306860ba400fc419033d006e22f8463061d00360fc806d01b219f4227844908c6116c00f40018036003400d801900260004012802d0086060401b86db008614942d7850500d60724041844f08a216d425f847900520e3c0948119032602041c2838305620e5c1eb403783020a6429285af0a0a0384041846f0b6a1e4c0148768805b16bc282825f00f10096009803b0035000600d80190026000401d8043030200dc02b83a90762009402784cd0a2e00b2012c043006e015c1d883a9004a013e07381df02ae0c240e5874b0fd605ba012c057009e015c1d1862907620ea40c080590b4615e440482d700520e3c0a88025025202d409040598cda1d2c1cf80bb0721015e14c842708420c1417b840b01de0dea016c3a305ba00b4289403780ae00dc027c41d0cda1bbc02740378eea0ec41d4837900b100b601b802d02a101663a581cb0cda07241be836703e2087202bc8250532109c300830510021d3411a84c306ea12e41b4848108e619b41cf81cb00ea07743c98157027e034c08e86750685000600d801307561744355874f08420c1418482f703de102c15a80ef08e601d4000827707560fc40b58390809f10740d4401b8026006400d805900de11ea00dc59f0036015c28a804f0066016430f8043006e00940c681610dca04dc0df814d005b00b406b40598b3e163c27082dd0aed009601b802480af013c019859f014e0eac28a85f50aee138403085910d32016402b80bf018203c2030c2d7104d016601b868105e60092027c59f0b1e13840bd40198a9200342a480130032013c1d08297007a0f14214832d010d013e2a48019009e016426a854b04bd01662878005034a10c40e7804a809f152401e801280970aac0ff4049800a10ac3bc842c804f0014215842d02e21982012c0f50179006600c800d0a9100662a480130ab2143c26a854b0032049c0cb854b09aa07042a380250a9a06a4013840d081610740e481cb07621dd41be402585ae03d401280d6804f109c21081c903960c1417b840b009e0df200dc58f09c2049a00cc01300761522009c0190026087c21680cf02b20c3400d40198092004c00c802702fa01dc0f5811100de1492024c0130032009c0ca8525005f01bc0be8076804f006400980270086062c017820f03d6012408f815b0642062c1ff815b0132027a017c019004e010c009818b005e03fc0f0811f00c500be02c8013031601dc0ca802f02b601841a6828101da0ca2017c0130186062c0ca808b00ee0ce4017809300de14740578518805f056400980c3002a06540c5804d050e00bc0258061031e043a030c06f0a3a06d428c404b822610040a2812300c100be143809903160c8c0ae81090806048c0c1802f047d009e00c8013009602841af8195004d012e025807681431b0c05640958b4a13c40934093823e088a013c1ab0266068200cc559003202240098027074208dc04a815b023e03fc04940958026009c1d082370112024c04c815901fe0c8408f8113037a0e9a013c0130756022401380950bea151a04fc1bd0785025604980ff03560f52049c19b03d501de02d80d103d1006600c855880c7056c0a380990389006600c801300c6135428780f9022209941d080770126056c19381170285024e03b8099010f042c376407785a60d8a031c01900e61542013c16703120fb40ac81c68033004c02d80d103ad005e11b81e88027021c0318013036203f403b4013810e00340098525099a145c0938013010e070431b401380c6021c04f80170a0a16bc013825f0086045404a80930472004c00c40958b6a14142d7825f0086174c0da8168804f021c031809f020a1b74013803702bd005e0318265013e025405080430146005c0bf809303b20d4c009822e8147099406240178086060405180170cda049c2d182410ddd028e2d384f5024d02863a787230d5502560808062802f04d400c8045002e094a031c059013e021c01980950012010c33680a100e6018c00281af0c9a2002050c073038200142c182e70991025604f808700b20252013c0a301ae02840134063851a097c03681c90396113c1b3816b03aa0de423180630d59025604a803300e2014428b84cd0ed6) (q (ReplayFast.packedGroup 5 0x167c13082b3031e01bc0028431074608543f840178012003c010400b8002073400b80210b3e00043f682610b220004004833b0016165c39e80e08043000407d801c802f0024007c73b00010026007800909aa152c008400f8012005c00c800f0f6900660e68000801f163c000800f0415005e1d0805d001200bc26685170023082c00040098742002400081cd0402156411b8271001208dc00085250022006400b80210ba603cc0e981190b1600ac0998054804301141638023077e008412c805280470b4c13f814e804300241df86fc802f002429280010b6a005c2e9807b040e19d421c82b8803301bc0684017858e0212008c06f002100561d080150b9600041ab81d30b01005600a855900e6012200ac001039a187c1d0801500e619fc1d18017003203440a880710002149417180b503a60274289401980e600b400bc00100e6167c002842f0292061409c87ec802b005403880010a4a074c148401581c2000401f81cd002a074c0ca861f0376079200ac001039a167c2c88597052e00a41c782d100fa0f1c1c082050459004e09e80e08023016c0548064800f00742ac400383a60006003806f000e000c00080130022008c00a83a08023004c00180070002004400ac66d03b60eac40085d10d8602fc00a80390192036c252823b0e6e00843a7401585160e2c075827b0eae019c0464011874219b4008801701aa03dc083804d023e056c19c835b04de041c07b804d023e08dc1ff81b9037a056c044801903361e0c0618179025e00542bd821b0b05004600882dc804703441d740078006001c011827d0006004c00080b30d1e02b2011c003000e000413e81950425001e00080070026000c000802301a2009428d8517099a0b74289803b0062068c0d080a5027208fa01dc0d103c500960018001032a009436685f502ed0096081801781a2005a011c0030002004c18080230a1e18a42e8817d0a2600641d040238602076c08181870d5218a42e880b8800f03440c881e502fa143a001c03b00de0004012803d0076004c2ac8525032a05f42d78505053202cc2c58007004616d4035844b093611dc06185e3000609dc040820d08d5008e020812c800f1564292819502fa16bc2828043008e16d41d0806b089611dc003811900bd001e0ca800702fa049401181eb0332023c08f816502820ffc144824f04a20a92021c02905ae049408c809680770004012803d0086004c06885250b5e141414c808b01aa03dc083804d02a60f542c581d10076178c034879d089e0f04259827b02760d7423186470625010e012803d006e000201ec21900010096012803d00e6172a01ec0250026) (ReplayFast.packedGroup 4 0x32000c2c781f10002002c28b854b01c20ddc250873504ae16b2001c00700120004002803f01c219b400180ad06ae0e841e683cf027a09dc32783ef0746090c3d5833a800f002400080050d1a001a005c06f000b00340008005039a163a002c005001a00cc065800d00161c84000400d800a00342d281ef0002003c0d2837b07460cec1bb400f801a16bc00084090dde003600f800b000e0002005c66d002100160048299001600540388073000200240e6866d000a163c01f800d00250016336800f000a005c2a580270a2d005e036800102e6113c00d846308220a72007c00b0a4a002c00081cd006e167a005c00108121dda004c001001e002400585cb0b4a13c4105400b801606b2007c001039a003c005847b0fd9003e00b800b00b6003c1a083a0801f003c00bc00b002e01242ac40178002002c02d8017032a03a400e400b80e6002400580950b95002e005800900e615440be821f006a1d8200bc07100a1002e004807300650026000800b0fca002c0048001002e1cec2ac4017843e0984395804b085d002e00480010016005c39d8001004207342cf86170fda06cc17340218222065404840178016002400b80010756063c0d38226802f002c00b8001039a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292802 : (runProg 6 (evenMask 217) (s2292802,get4 s2292802 0) p2292802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h60 h64 h66 h73 h113 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have u17 := (R u50 (R u26 (R u18 Z873 18) 26) 50)
  have u22 := (R u50 (R u26 (R u18 Z882 18) 26) 50)
  have good : Claims4 f s2292802 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2910 u128 128),(R u1 Z9 1)⟩,⟨Z515,Z2054,Z3501,Z515⟩,⟨Z795,Z2341,Z3931,Z795⟩,⟨Z1221,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4056,Z1221⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R Z164 u2 2) u20 20)⟩,⟨(R Z625 u5 5),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3663,(R Z625 u5 5)⟩,⟨Z1004,Z2366,Z3955,Z1004⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),(R u113 (R u101 Z2745 101) 113),Z4078,(R (R (R Z1495 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z1905,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),(R u71 Z319 71)⟩,⟨(R u31 (R u7 Z713 7) 31),(R (R Z2219 u105 105) u123 123),Z3823,(R u31 (R u7 Z713 7) 31)⟩,⟨Z1111,Z2389,Z3978,Z1111⟩,⟨(R u31 (R u27 Z1554 27) 31),(R Z2801 u114 114),Z4129,(R u31 (R u27 Z1554 27) 31)⟩⟩,⟨⟨Z386,(R u37 (R u7 Z1971 7) 37),Z3372,Z386⟩,⟨Z771,(R u37 Z2278 37),Z3909,Z771⟩,⟨(R u31 (R u7 Z1149 7) 31),Z2463,(R Z4003 u22 22),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z1644,Z2839,Z4161,Z1644⟩⟩⟩,⟨⟨⟨Z88,Z1787,(R u57 Z3106 57),Z88⟩,⟨Z546,Z2059,Z3545,Z546⟩,⟨Z799,Z2345,Z3937,Z799⟩,⟨Z1225,Z2679,Z4061,Z1225⟩⟩,⟨⟨Z187,Z1866,(R (R (R Z3205 u122 122) u125 125) u128 128),Z187⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R Z2167 u74 74) u105 105) u122 122),Z3670,(R (R Z647 u69 69) u73 73)⟩,⟨(R Z1019 u82 82),Z2370,(R Z3960 u20 20),(R Z1019 u82 82)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),(R u50 Z2758 50),Z4089,(R (R (R Z1499 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 Z1910 37),Z3317,(R u71 Z330 71)⟩,⟨(R u31 (R u7 Z725 7) 31),Z2251,Z3866,(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1124 u82 82),Z2418,(R Z3984 u20 20),(R Z1124 u82 82)⟩,⟨(R u31 (R u27 Z1558 27) 31),Z2807,Z4136,(R u31 (R u27 Z1558 27) 31)⟩⟩,⟨⟨(R u26 (R u10 Z443 10) 26),(R u101 (R u71 Z1997 71) 101),Z3386,(R u26 (R u10 Z443 10) 26)⟩,⟨Z775,(R u37 Z2291 37),Z3915,Z775⟩,⟨Z1191,(R Z2484 u128 128),(R Z4008 u22 22),Z1191⟩,⟨(R (R Z1656 u95 95) u128 128),Z2862,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1813 u97 97),(R u57 Z3116 57),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z593 u74 74),(R u57 Z2074 57),Z3610,(R Z593 u74 74)⟩,⟨Z803,Z2351,(R Z3941 u22 22),Z803⟩,⟨(R u31 (R u27 Z1358 27) 31),(R (R Z2697 u114 114) u124 124),Z4067,(R u31 (R u27 Z1358 27) 31)⟩⟩,⟨⟨Z293,Z1870,(R (R Z3209 u122 122) u125 125),Z293⟩,⟨Z682,Z2185,Z3746,Z682⟩,⟨(R (R (R Z1046 u5 5) u17 17) u22 22),Z2374,Z3966,(R (R (R Z1046 u5 5) u17 17) u22 22)⟩,⟨Z1534,(R u50 Z2770 50),Z4101,Z1534⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1933 101),Z3323,(R u7 Z339 7)⟩,⟨(R u71 Z746 71),Z2258,Z3897,(R u71 Z746 71)⟩,⟨(R Z1128 u82 82),Z2432,(R Z3990 u20 20),(R Z1128 u82 82)⟩,⟨(R u31 (R u27 Z1565 27) 31),Z2815,Z4142,(R u31 (R u27 Z1565 27) 31)⟩⟩,⟨⟨(R u26 (R u10 Z456 10) 26),Z2022,Z3413,(R u26 (R u10 Z456 10) 26)⟩,⟨Z779,(R (R Z2325 u105 105) u125 125),Z3921,Z779⟩,⟨Z1209,(R u121 (R u113 Z2525 113) 121),(R Z4013 u22 22),Z1209⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1819,(R u57 Z3124 57),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z598 u74 74),Z2117,Z3635,(R Z598 u74 74)⟩,⟨Z917,Z2359,Z3948,Z917⟩,⟨(R (R (R Z1443 u90 90) u91 91) u124 124),(R u37 Z2716 37),Z4072,(R (R (R Z1443 u90 90) u91 91) u124 124)⟩⟩,⟨⟨(R u7 Z304 7),(R u101 Z1892 101),(R u31 Z3231 31),(R u7 Z304 7)⟩,⟨Z702,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3754,Z702⟩,⟨Z1058,Z2382,Z3972,Z1058⟩,⟨Z1541,Z2793,Z4116,Z1541⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1938 101),Z3328,(R u7 Z343 7)⟩,⟨Z764,Z2267,(R Z3901 u22 22),Z764⟩,⟨(R u7 Z1139 7),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3997 u20 20),(R u7 Z1139 7)⟩,⟨(R u31 Z1577 31),Z2832,Z4151,(R u31 Z1577 31)⟩⟩,⟨⟨(R u27 Z499 27),Z2029,Z3427,(R u27 Z499 27)⟩,⟨Z788,Z2333,Z3925,Z788⟩,⟨Z1215,(R u50 (R u18 Z2560 18) 50),Z4051,Z1215⟩,⟨(R u50 Z1726 50),(R Z2906 u128 128),(R u50 Z1726 50),(R u50 Z1726 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2911 u128 128),(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17)⟩,⟨Z526,Z2055,Z3505,Z526⟩,⟨Z796,Z2342,Z3932,Z796⟩,⟨Z1222,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4057,Z1222⟩⟩,⟨⟨Z184,Z1846,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z184⟩,⟨Z628,(R (R Z2164 u105 105) u122 122),Z3665,Z628⟩,⟨Z1016,Z2367,Z3956,Z1016⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z2753,Z4079,(R (R (R Z1496 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z1907 37),(R (R (R Z3261 u95 95) u125 125) u128 128),(R u71 Z320 71)⟩,⟨(R u7 Z714 7),(R (R Z2220 u105 105) u123 123),Z3824,(R u7 Z714 7)⟩,⟨Z1112,Z2408,Z3979,Z1112⟩,⟨(R u31 Z1555 31),(R Z2802 u114 114),Z4131,(R u31 Z1555 31)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R u37 (R u7 Z1973 7) 37),Z3382,(R u10 (R u1 Z389 1) 10)⟩,⟨Z772,(R u37 Z2281 37),Z3910,Z772⟩,⟨(R u71 Z1161 71),Z2465,(R Z4005 u22 22),(R u71 Z1161 71)⟩,⟨(R Z1653 u95 95),Z2841,Z4163,(R Z1653 u95 95)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1788,(R u57 Z3110 57),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u10 Z547 10),Z2060,Z3547,(R u10 Z547 10)⟩,⟨Z800,Z2346,Z3938,Z800⟩,⟨Z1226,Z2680,Z4063,Z1226⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u22 22),Z1867,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z270 u2 2) u5 5) u22 22)⟩,⟨Z652,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3689,Z652⟩,⟨Z1021,Z2371,(R Z3961 u22 22),Z1021⟩,⟨Z1528,(R u50 Z2764 50),Z4093,Z1528⟩⟩,⟨⟨(R u71 Z331 71),(R u37 Z1911 37),Z3319,(R u71 Z331 71)⟩,⟨(R u71 Z736 71),Z2253,Z3868,(R u71 Z736 71)⟩,⟨(R Z1125 u82 82),Z2420,(R Z3985 u20 20),(R Z1125 u82 82)⟩,⟨(R u31 (R u27 Z1559 27) 31),Z2808,Z4138,(R u31 (R u27 Z1559 27) 31)⟩⟩,⟨⟨(R u26 (R u10 Z446 10) 26),(R u101 (R u71 Z1999 71) 101),Z3388,(R u26 (R u10 Z446 10) 26)⟩,⟨Z776,(R u101 Z2304 101),Z3916,Z776⟩,⟨Z1202,(R Z2485 u128 128),(R Z4009 u22 22),Z1202⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1814 u97 97),(R u57 Z3117 57),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z594 u74 74),(R u57 Z2076 57),Z3613,(R Z594 u74 74)⟩,⟨Z804,Z2354,Z3944,Z804⟩,⟨(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2700,Z4069,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u37 Z1882 37),(R (R Z3210 u122 122) u128 128),(R (R Z295 u66 66) u69 69)⟩,⟨Z687,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3749,Z687⟩,⟨Z1051,Z2375,Z3968,Z1051⟩,⟨Z1535,Z2781,Z4109,Z1535⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1934 101),Z3324,(R u7 Z340 7)⟩,⟨(R u71 Z749 71),Z2260,Z3898,(R u71 Z749 71)⟩,⟨Z1129,Z2435,(R Z3992 u20 20),Z1129⟩,⟨(R u31 (R u27 Z1566 27) 31),Z2817,Z4145,(R u31 (R u27 Z1566 27) 31)⟩⟩,⟨⟨(R u26 (R u10 Z459 10) 26),Z2025,Z3415,(R u26 (R u10 Z459 10) 26)⟩,⟨Z780,Z2329,Z3922,Z780⟩,⟨Z1210,(R u121 (R u113 Z2529 113) 121),(R Z4015 u22 22),Z1210⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2886,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3158,Z141⟩,⟨Z605,(R u10 Z2124 10),Z3644,Z605⟩,⟨(R u27 Z935 27),Z2361,Z3951,(R u27 Z935 27)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R u101 Z2729 101),Z4074,(R (R (R Z1444 u90 90) u91 91) u124 124)⟩⟩,⟨⟨(R u7 Z311 7),(R u101 Z1895 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z311 7)⟩,⟨(R Z703 u74 74),Z2201,Z3756,(R Z703 u74 74)⟩,⟨Z1064,Z2383,Z3973,Z1064⟩,⟨Z1542,Z2794,Z4118,Z1542⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1939 101),Z3351,(R u7 Z344 7)⟩,⟨Z765,(R Z2272 u124 124),(R Z3902 u22 22),Z765⟩,⟨(R u7 Z1145 7),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3998 u20 20),(R u7 Z1145 7)⟩,⟨Z1606,Z2833,Z4152,Z1606⟩⟩,⟨⟨(R u27 Z503 27),Z2031,Z3445,(R u27 Z503 27)⟩,⟨Z790,Z2335,Z3926,Z790⟩,⟨Z1217,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4053,Z1217⟩,⟨(R u50 Z1729 50),(R Z2907 u128 128),(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1765,(R u57 Z2924 57),(R u65 Z26 65)⟩,⟨(R (R Z540 u73 73) u91 91),Z2056,Z3521,(R (R Z540 u73 73) u91 91)⟩,⟨Z797,Z2343,Z3935,Z797⟩,⟨Z1223,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4058,Z1223⟩⟩,⟨⟨Z185,Z1851,(R (R (R Z3183 u30 30) u58 58) u190 190),Z185⟩,⟨Z635,(R (R Z2165 u74 74) u105 105),Z3666,Z635⟩,⟨(R Z1017 u82 82),Z2368,Z3958,(R Z1017 u82 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u50 Z2754 50),Z4085,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R u37 Z1908 37),(R (R (R Z3262 u95 95) u123 123) u128 128),(R u71 Z327 71)⟩,⟨(R u31 (R u7 Z722 7) 31),(R (R Z2222 u105 105) u123 123),Z3825,(R u31 (R u7 Z722 7) 31)⟩,⟨Z1122,Z2411,(R (R Z3980 u20 20) u22 22),Z1122⟩,⟨(R u31 Z1556 31),(R Z2805 u114 114),Z4133,(R u31 Z1556 31)⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),(R u37 (R u7 Z1974 7) 37),Z3384,(R u10 (R u1 Z396 1) 10)⟩,⟨Z773,(R u37 Z2284 37),Z3911,Z773⟩,⟨(R Z1177 u95 95),Z2470,(R Z4006 u22 22),(R Z1177 u95 95)⟩,⟨(R (R Z1654 u95 95) u128 128),Z2847,Z4164,(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1791,(R u57 Z3111 57),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u57 Z2067 57),Z3551,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z801,Z2348,Z3939,Z801⟩,⟨Z1227,Z2683,Z4064,Z1227⟩⟩,⟨⟨Z287,Z1868,(R (R (R Z3207 u122 122) u125 125) u128 128),Z287⟩,⟨(R u10 Z665 10),Z2170,Z3701,(R u10 Z665 10)⟩,⟨(R Z1022 u82 82),Z2372,Z3964,(R Z1022 u82 82)⟩,⟨Z1529,(R u50 Z2765 50),Z4095,Z1529⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1913 37),Z3321,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z740 71),Z2254,Z3895,(R u71 Z740 71)⟩,⟨Z1126,Z2427,(R Z3987 u20 20),Z1126⟩,⟨(R u31 (R u27 Z1560 27) 31),Z2811,Z4139,(R u31 (R u27 Z1560 27) 31)⟩⟩,⟨⟨(R u26 (R u10 Z450 10) 26),(R u101 (R u71 Z2000 71) 101),Z3390,(R u26 (R u10 Z450 10) 26)⟩,⟨Z777,(R u101 Z2311 101),Z3919,Z777⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z2486 u128 128),(R Z4010 u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z1658 u128 128),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1817 u97 97),(R u57 Z3118 57),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z595 u74 74),(R u57 Z2080 57),Z3632,(R Z595 u74 74)⟩,⟨Z808,Z2356,Z3945,Z808⟩,⟨Z1437,(R u37 Z2703 37),Z4070,Z1437⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u37 (R Z1888 u5 5) 37),Z3211,(R (R Z296 u66 66) u69 69)⟩,⟨Z693,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3752,Z693⟩,⟨Z1053,Z2377,Z3970,Z1053⟩,⟨Z1536,Z2783,Z4112,Z1536⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1936 101),Z3325,(R u7 Z341 7)⟩,⟨Z758,Z2262,(R Z3899 u20 20),Z758⟩,⟨(R u7 Z1135 7),Z2439,(R Z3994 u20 20),(R u7 Z1135 7)⟩,⟨(R u31 (R u27 Z1571 27) 31),Z2829,Z4148,(R u31 (R u27 Z1571 27) 31)⟩⟩,⟨⟨(R u10 (R Z462 u2 2) 10),Z2026,Z3420,(R u10 (R Z462 u2 2) 10)⟩,⟨Z785,Z2330,Z3923,Z785⟩,⟨Z1212,(R u121 (R u113 Z2532 113) 121),(R Z4016 u22 22),Z1212⟩,⟨Z1712,Z2889,Z1712,Z1712⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3166,Z159⟩,⟨Z609,(R u10 Z2126 10),Z3645,Z609⟩,⟨(R (R Z940 u17 17) u20 20),Z2362,Z3952,(R (R Z940 u17 17) u20 20)⟩,⟨Z1447,(R u113 (R u101 Z2732 101) 113),Z4075,Z1447⟩⟩,⟨⟨(R u7 Z312 7),(R u101 Z1901 101),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u7 Z312 7)⟩,⟨(R Z704 u74 74),(R (R Z2217 u105 105) u123 123),Z3820,(R Z704 u74 74)⟩,⟨(R Z1072 u69 69),Z2385,Z3975,(R Z1072 u69 69)⟩,⟨Z1546,Z2795,Z4122,Z1546⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1940 101),Z3352,(R u71 Z366 71)⟩,⟨Z768,(R Z2274 u124 124),Z3907,Z768⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4001 u22 22),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u31 Z1614 31),Z2834,Z4158,(R u31 Z1614 31)⟩⟩,⟨⟨(R u27 Z509 27),Z2034,Z3446,(R u27 Z509 27)⟩,⟨Z791,Z2339,Z3929,Z791⟩,⟨Z1219,Z2594,Z4054,Z1219⟩,⟨(R Z1734 u2 2),Z2908,(R Z1734 u2 2),(R Z1734 u2 2)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1773,(R (R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59) u185 185),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨(R (R Z545 u73 73) u91 91),Z2057,Z3524,(R (R Z545 u73 73) u91 91)⟩,⟨Z798,Z2344,Z3936,Z798⟩,⟨Z1224,(R Z2645 u123 123),Z4060,Z1224⟩⟩,⟨⟨Z186,Z1858,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z186⟩,⟨(R (R Z646 u69 69) u73 73),(R (R (R Z2166 u74 74) u105 105) u122 122),Z3668,(R (R Z646 u69 69) u73 73)⟩,⟨(R Z1018 u82 82),Z2369,Z3959,(R Z1018 u82 82)⟩,⟨(R (R Z1498 u89 89) u125 125),Z2755,Z4087,(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 Z1909 37),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u71 Z328 71)⟩,⟨(R u7 Z723 7),Z2250,Z3854,(R u7 Z723 7)⟩,⟨(R Z1123 u82 82),Z2414,(R Z3983 u20 20),(R Z1123 u82 82)⟩,⟨(R u31 Z1557 31),Z2806,Z4135,(R u31 Z1557 31)⟩⟩,⟨⟨(R u1 Z402 1),(R u101 (R u71 Z1988 71) 101),Z3385,(R u1 Z402 1)⟩,⟨Z774,(R u37 Z2290 37),Z3913,Z774⟩,⟨Z1182,(R Z2482 u128 128),(R Z4007 u22 22),Z1182⟩,⟨(R (R Z1655 u95 95) u128 128),Z2859,Z4167,(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1799,(R u57 Z3112 57),(R u7 (R u1 Z100 1) 7)⟩,⟨Z590,(R u57 Z2070 57),Z3609,Z590⟩,⟨Z802,Z2349,(R Z3940 u20 20),Z802⟩,⟨Z1228,Z2692,Z4065,Z1228⟩⟩,⟨⟨Z289,Z1869,(R (R Z3208 u125 125) u128 128),Z289⟩,⟨(R (R Z676 u30 30) u142 142),Z2181,Z3703,(R (R Z676 u30 30) u142 142)⟩,⟨Z1023,Z2373,Z3965,Z1023⟩,⟨Z1530,Z2767,Z4099,Z1530⟩⟩,⟨⟨Z334,(R u101 Z1932 101),Z3322,Z334⟩,⟨(R u71 Z742 71),Z2256,Z3896,(R u71 Z742 71)⟩,⟨(R Z1127 u82 82),Z2430,(R Z3989 u20 20),(R Z1127 u82 82)⟩,⟨(R u31 (R u27 Z1564 27) 31),Z2813,Z4140,(R u31 (R u27 Z1564 27) 31)⟩⟩,⟨⟨(R u26 (R u10 Z452 10) 26),Z2011,Z3412,(R u26 (R u10 Z452 10) 26)⟩,⟨Z778,(R u101 Z2317 101),Z3920,Z778⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z2487 u128 128),(R Z4012 u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1818,(R u57 Z3123 57),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z596 u74 74),Z2086,Z3633,(R Z596 u74 74)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2358,Z3946,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u124 124),(R u37 Z2714 37),Z4071,(R (R (R Z1442 u90 90) u91 91) u124 124)⟩⟩,⟨⟨(R u7 Z303 7),(R u101 Z1891 101),(R u31 Z3226 31),(R u7 Z303 7)⟩,⟨(R Z701 u74 74),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3753,(R Z701 u74 74)⟩,⟨Z1054,Z2379,Z3971,Z1054⟩,⟨Z1540,Z2788,Z4115,Z1540⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z1937 101),Z3327,(R u7 Z342 7)⟩,⟨Z762,Z2264,(R Z3900 u20 20),Z762⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3995 u20 20),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u31 (R u27 Z1572 27) 31),Z2830,Z4149,(R u31 (R u27 Z1572 27) 31)⟩⟩,⟨⟨Z493,Z2028,Z3424,Z493⟩,⟨Z787,Z2332,Z3924,Z787⟩,⟨Z1213,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z4050,Z1213⟩,⟨(R u50 Z1724 50),Z2904,(R u50 Z1724 50),(R u50 Z1724 50)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z162 u2 2) u20 20)⟩,⟨(R Z621 u5 5),(R u10 Z2135 10),Z3651,(R Z621 u5 5)⟩,⟨Z950,Z2365,Z3953,Z950⟩,⟨(R (R (R Z1472 u25 25) u30 30) u157 157),(R u101 Z2742 101),Z4077,(R (R (R Z1472 u25 25) u30 30) u157 157)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),(R u7 (R Z317 u5 5) 7)⟩,⟨Z705,(R Z2218 u105 105),Z3821,Z705⟩,⟨Z1105,Z2388,Z3976,Z1105⟩,⟨(R Z1551 u90 90),Z2799,Z4125,(R Z1551 u90 90)⟩⟩,⟨⟨(R u71 Z367 71),(R u37 (R u7 Z1962 7) 37),Z3353,(R u71 Z367 71)⟩,⟨Z770,Z2276,Z3908,Z770⟩,⟨(R u7 Z1148 7),Z2462,(R Z4002 u22 22),(R u7 Z1148 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2837,Z4160,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u27 Z512 27),Z2051,Z3469,(R u27 Z512 27)⟩,⟨Z794,Z2340,Z3930,Z794⟩,⟨Z1220,Z2613,Z4055,Z1220⟩,⟨Z1749,(R Z2909 u128 128),Z1749,Z1749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292802 ok2292802)
