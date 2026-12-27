import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 93696104703966975552176150) (lf 7047274597) (lf 94569274638376)) (node (lf 100615985504407) (lf 11953940565911115702338) (lf 16577781943) (lf 15436611686)) (node (lf 14966841503) (lf 990910679573217476) (lf 3359035) (lf 14966841503)) (node (lf 792726454291169416) (lf 121510733455517) (lf 3391859) (lf 792726454291169416))) (node (node (lf 22541666230281) (lf 7010609527555859234970) (lf 16040960235) (lf 102266124582956)) (node (lf 84628054252200188107210772) (lf 12101532535098593296392) (lf 210014640521278) (lf 15302516836)) (node (lf 123708011454621) (lf 1777753) (lf 3539273) (lf 123708011454621)) (node (lf 33538393350181) (lf 1843297) (lf 3473791) (lf 33538393350181))) (node (node (lf 1302673) (lf 106115557138605) (lf 202317522337872) (lf 14228553812)) (node (lf 50029725442067) (lf 1695823) (lf 3162383) (lf 16644833376)) (node (lf 125906229469349) (lf 136903762043033) (lf 3490139) (lf 125906229469349)) (node (lf 3288719401) (lf 7181475939) (lf 2031623) (lf 3288719401))) (node (node (lf 12147957909) (lf 106115691372703) (lf 2056403) (lf 12482797626)) (node (lf 8117414157133615939732) (lf 5839167571) (lf 3408169) (lf 8117414157133615939732)) (node (lf 100067236446375) (lf 1810525) (lf 3359079) (lf 100067236446375)) (node (lf 3959840803) (lf 1892455) (lf 16644243480) (lf 3959840803)))) (node (node (node (lf 1220749) (lf 105015642742935) (lf 7047274537) (lf 12886278184)) (node (lf 100066162573463) (lf 15369674949) (lf 16712016089) (lf 14362001475)) (node (lf 18143888220177) (lf 990910679573102740) (lf 3277117) (lf 18143888220177)) (node (lf 1044931881915941000) (lf 121510330736797) (lf 3219847) (lf 1044931881915941000))) (node (node (lf 10268844169) (lf 1548349) (lf 130307497500845) (lf 116559775957036)) (node (lf 88520954929301) (lf 876623) (lf 3195139) (lf 2031823)) (node (lf 123708011454609) (lf 6510288983) (lf 3391829) (lf 123708011454609)) (node (lf 130304812916909) (lf 53332555735073) (lf 10469212167) (lf 130304812916909))) (node (node (lf 113261375897744) (lf 1564735) (lf 202317119488048) (lf 15436513382)) (node (lf 120409073885339) (lf 909391) (lf 3326223) (lf 120409073885339)) (node (lf 15369347237) (lf 136904298930329) (lf 3408225) (lf 15369347237)) (node (lf 3288670225) (lf 15504023779) (lf 12080840728) (lf 3288670225))) (node (node (lf 14295474325) (lf 12953559217) (lf 1728691) (lf 117660227125306)) (node (lf 6375612447) (lf 5839151123) (lf 3522857) (lf 6375612447)) (node (lf 1384489) (lf 6241869909) (lf 3506535) (lf 1384489)) (node (lf 103915996995749) (lf 108203214782563847118798886) (lf 100066027552796) (lf 103915996995749)))) (node (node (node (lf 1613973) (lf 1107986125593821334) (lf 860201) (lf 116559507521576)) (node (lf 18143619768341) (lf 14362984647) (lf 3113052) (lf 2031683)) (node (lf 88521357631641) (lf 103367511405016791359471638) (lf 3227973) (lf 88521357631641)) (node (lf 58826892337187) (lf 6510338135) (lf 3441021) (lf 58826892337187))) (node (node (lf 1155085) (lf 4094009373) (lf 909419) (lf 126455380754476)) (node (lf 720660063086346376) (lf 1794255) (lf 3293443) (lf 126458065109076)) (node (lf 24741763391523) (lf 53332287332377) (lf 3539285) (lf 24741763391523)) (node (lf 4228259887) (lf 12986944728738332016672) (lf 12482723847) (lf 4228259887))) (node (node (lf 11879456909) (lf 4228341791) (lf 811091) (lf 12214460470)) (node (lf 51129505521685) (lf 1712209) (lf 3424537) (lf 51129505521685)) (node (lf 56627600613411) (lf 6241869907) (lf 3514795) (lf 56627600613411)) (node (lf 97318390276241) (lf 1603338648727339076) (lf 10201096216) (lf 97318390276241))) (node (node (lf 30238247673875) (lf 581699) (lf 974903) (lf 16644522042)) (node (lf 6375858207) (lf 12544200349672429731908) (lf 3457325) (lf 6375858207)) (node (lf 89464347826477860678582308) (lf 53332555767837) (lf 3285391) (lf 89464347826477860678582308)) (node (lf 103366241173652) (lf 9076870068535266394310) (lf 10469629980) (lf 103366241173652)))) (node (node (node (lf 188423) (lf 11584834534455804051498) (lf 136904835899561) (lf 126455112319016)) (node (lf 18143619751945) (lf 12101532535098593296452) (lf 25502122044) (lf 14362992726)) (node (lf 123708011454623) (lf 9076798002144061571222) (lf 3408201) (lf 123708011454623)) (node (lf 102816082665643) (lf 6376054815) (lf 3359103) (lf 102816082665643))) (node (node (lf 647185) (lf 106115557187741) (lf 7449960551) (lf 1573044)) (node (lf 972865490711117960) (lf 6241787981) (lf 3514795) (lf 126458199326806)) (node (lf 99517413531813) (lf 136903762043093) (lf 3473751) (lf 99517413531813)) (node (lf 12819226791) (lf 15101304993) (lf 14362001415) (lf 12819226791))) (node (node (lf 46731190542357) (lf 106115691405495) (lf 2023651) (lf 125356540198966)) (node (lf 85837127663781805736230924) (lf 6510223377) (lf 3522845) (lf 85837127663781805736230924)) (node (lf 88858040197222780681601030) (lf 14832853203) (lf 3424613) (lf 88858040197222780681601030)) (node (lf 1466419) (lf 1062977070778040516) (lf 117657945423896) (lf 1466419))) (node (node (lf 47832447000599) (lf 5704884293) (lf 16712130791) (lf 14228652116)) (node (lf 10671579287) (lf 12544200349672429617172) (lf 3424567) (lf 10671579287)) (node (lf 89464347826477860678565896) (lf 6241820701) (lf 3457393) (lf 89464347826477860678565896)) (node (lf 1499191) (lf 9076870068535266164902) (lf 123155772080156) (lf 1499191))))) (node (node (node (node (lf 1220745) (lf 93696104730988573316399126) (lf 57731273498665) (lf 12080971816)) (node (lf 118208171548823) (lf 125908377247941) (lf 16577650871) (lf 2031808)) (node (lf 1318945) (lf 990910679573217428) (lf 3391803) (lf 1318945)) (node (lf 1044931881915957412) (lf 123709890928845) (lf 3252619) (lf 1044931881915957412))) (node (node (lf 1677860873) (lf 9224227824150620029098) (lf 16846282987) (lf 12886310956)) (node (lf 84628054252196339615170568) (lf 12101532535098593280008) (lf 16711950529) (lf 15435874383)) (node (lf 106113677861009) (lf 53332287348821) (lf 3195211) (lf 106113677861009)) (node (lf 11068316686594672508964) (lf 53332690051161) (lf 3506559) (lf 11068316686594672508964))) (node (node (lf 1433745) (lf 106115557138589) (lf 202317522337840) (lf 14362771542)) (node (lf 50031738724379) (lf 663631) (lf 3211535) (lf 126459138850916)) (node (lf 15369314469) (lf 136904298930389) (lf 3318163) (lf 15369314469)) (node (lf 26941055115281) (lf 6778806307) (lf 85772107743256) (lf 26941055115281))) (node (node (lf 14295441557) (lf 12953575613) (lf 2056371) (lf 12482895930)) (node (lf 8117414157133615890572) (lf 6107603027) (lf 3424553) (lf 8117414157133615890572)) (node (lf 126455515512999) (lf 53332555817045) (lf 3408231) (lf 126455515512999)) (node (lf 12282405043) (lf 61029808365639) (lf 92369446043676) (lf 12282405043)))) (node (node (node (lf 1351821) (lf 855784546461073558) (lf 860261) (lf 11274838056)) (node (lf 117658348617879) (lf 1630279) (lf 136905708339416) (lf 15033172035)) (node (lf 53328528777241) (lf 1761367) (lf 3277119) (lf 53328528777241)) (node (lf 1400875) (lf 1826911) (lf 3375485) (lf 1400875))) (node (node (lf 11342585993) (lf 33539064438813) (lf 130307833036972) (lf 117659287601196)) (node (lf 88520954929289) (lf 876635) (lf 3227907) (lf 117661971955796)) (node (lf 8264866511433774596240) (lf 53332287348761) (lf 3424597) (lf 8264866511433774596240)) (node (lf 6936768500368374268044) (lf 12986944728738600517712) (lf 11274616839) (lf 6936768500368374268044))) (node (node (lf 1187857) (lf 34638576148511) (lf 974947) (lf 2031796)) (node (lf 119859250970779) (lf 1695943) (lf 3277079) (lf 119859250970779)) (node (lf 15369412773) (lf 1117015867454554264) (lf 3440993) (lf 15369412773)) (node (lf 106114751783085) (lf 15772459235) (lf 100065759117336) (lf 106114751783085))) (node (node (lf 117110136348821) (lf 12953559201) (lf 1126035161941164210) (lf 123157785346106)) (node (lf 2080595991) (lf 14430150867) (lf 3195179) (lf 2080595991)) (node (lf 26940786663461) (lf 6241869853) (lf 3539303) (lf 26940786663461)) (node (lf 99517816152213) (lf 108203214755541699262988326) (lf 102265050841116) (lf 99517816152213)))) (node (node (node (lf 1613989) (lf 1107989974220062870) (lf 136904835916005) (lf 117659019165736)) (node (lf 31337759301653) (lf 15436726471) (lf 3113020) (lf 14227767375)) (node (lf 106113677910173) (lf 103367511432038939215052822) (lf 3227975) (lf 106113677910173)) (node (lf 58827831877675) (lf 53332690001951) (lf 3473789) (lf 58827831877675))) (node (node (lf 24740957921293) (lf 1423171021246398492) (lf 909415) (lf 16644407340)) (node (lf 972865490711134356) (lf 1925327) (lf 3326211) (lf 16644735060)) (node (lf 55528088969251) (lf 5973385241) (lf 3359063) (lf 55528088969251)) (node (lf 7449468971) (lf 12986944727638820388896) (lf 1572871) (lf 7449468971))) (node (node (lf 10805715081) (lf 4228309039) (lf 811059) (lf 13893025846)) (node (lf 51129505521677) (lf 663629) (lf 3473689) (lf 51129505521677)) (node (lf 30239724216359) (lf 6376087579) (lf 3539297) (lf 30239724216359)) (node (lf 106114751766673) (lf 1603338648727339044) (lf 10201194520) (lf 106114751766673))) (node (node (lf 47830433718291) (lf 680003) (lf 7986798679) (lf 1572931)) (node (lf 86441664369572614550798358) (lf 12544200349672429731860) (lf 3522861) (lf 86441664369572614550798358)) (node (lf 89464347790445215167578120) (lf 6510321741) (lf 3375473) (lf 89464347790445215167578120)) (node (lf 99517749035156) (lf 9076870068535266394278) (lf 13892812828) (lf 99517749035156)))) (node (node (node (lf 319495) (lf 11584834534455804051482) (lf 136355080093924) (lf 16644374568)) (node (lf 31338296188949) (lf 12101460473105837752328) (lf 7449862207) (lf 15033172047)) (node (lf 88521223381137) (lf 9076770979996205891734) (lf 3424585) (lf 88521223381137)) (node (lf 128654538801323) (lf 105784551419033653416149022) (lf 3383707) (lf 128654538801323))) (node (node (lf 647199) (lf 103916399665325) (lf 131407344681134) (lf 1474627)) (node (lf 1269787) (lf 5436448781) (lf 3547567) (lf 16644751446)) (node (lf 11611218085) (lf 119311441764505) (lf 3490135) (lf 11611218085)) (node (lf 16040452263) (lf 8302034753247350751392) (lf 15033171975) (lf 16040452263))) (node (node (lf 10537345173) (lf 106115691405487) (lf 2023635) (lf 126456051843126)) (node (lf 88521223397517) (lf 663569) (lf 3522847) (lf 88521223397517)) (node (lf 100617059377319) (lf 16846135515) (lf 3457381) (lf 100617059377319)) (node (lf 3959873587) (lf 1062977070778040484) (lf 123155503644696) (lf 3959873587))) (node (node (lf 30238650327059) (lf 6778626117) (lf 16712130775) (lf 14362869846)) (node (lf 12819095707) (lf 119311307530437) (lf 3473719) (lf 12819095707)) (node (lf 92919941079177) (lf 6241755165) (lf 3482023) (lf 92919941079177)) (node (lf 34638441930791) (lf 9076870067985174806694) (lf 125354795368476) (lf 34638441930791))))) (node (node (node (node (lf 1351817) (lf 105015642841255) (lf 860263) (lf 100066832859176)) (node (lf 118209782161559) (lf 14295867589) (lf 16712130793) (lf 1695811)) (node (lf 18144022470681) (lf 972894631594852500) (lf 3473723) (lf 18144022470681)) (node (lf 1044928033423917192) (lf 123709890928797) (lf 3449251) (lf 1044928033423917192))) (node (node (lf 2751602697) (lf 9224227824150620029082) (lf 16040943787) (lf 11543273516)) (node (lf 84628054252200188107210760) (lf 647245) (lf 2031840) (lf 15436734566)) (node (lf 123705863905425) (lf 5973401685) (lf 3244363) (lf 123705863905425)) (node (lf 11068262641749675245580) (lf 53332690051105) (lf 3539327) (lf 11068262641749675245580))) (node (node (lf 1433759) (lf 106115557073053) (lf 202317522141232) (lf 15033860192)) (node (lf 50031738707987) (lf 647239) (lf 3244303) (lf 16644866148)) (node (lf 12148121765) (lf 123709622493337) (lf 3342687) (lf 12148121765)) (node (lf 3288703017) (lf 7181492323) (lf 92369177608216) (lf 3288703017))) (node (node (lf 117110136316053) (lf 12953575601) (lf 1859795) (lf 13893058618)) (node (lf 1302559) (lf 5704933395) (lf 3457321) (lf 1302559)) (node (lf 126456052383911) (lf 6510321755) (lf 3424615) (lf 126456052383911)) (node (lf 12550840499) (lf 61029808136231) (lf 94568469331996) (lf 12550840499)))) (node (node (node (lf 1613965) (lf 1107989974220161190) (lf 7047258153) (lf 11274936360)) (node (lf 117659959279767) (lf 6912925767) (lf 16846250171) (lf 15301640259)) (node (lf 53328528777233) (lf 103367511432038939215151174) (lf 3350935) (lf 53328528777233)) (node (lf 32438747504683) (lf 53332690034775) (lf 3391869) (lf 32438747504683))) (node (node (lf 11342651529) (lf 4094124077) (lf 1957999) (lf 123156845821996)) (node (lf 119307817394327) (lf 12175328519692063703106) (lf 3252619) (lf 123159530176596)) (node (lf 6644097059) (lf 5973401625) (lf 3473749) (lf 6644097059)) (node (lf 8707709976289488486540) (lf 12986944728738600517664) (lf 11543085063) (lf 8707709976289488486540))) (node (node (lf 5435957261) (lf 4228341815) (lf 974931) (lf 102266795671606)) (node (lf 1286173) (lf 1827023) (lf 3375385) (lf 1286173)) (node (lf 1368103) (lf 1794139) (lf 3473761) (lf 1368103)) (node (lf 106114751783081) (lf 15772475619) (lf 102264782405656) (lf 106114751783081))) (node (node (lf 14295670933) (lf 869299194305052832) (lf 974951) (lf 125356808634426)) (node (lf 6375596059) (lf 14698602707) (lf 3309867) (lf 6375596059)) (node (lf 31339370061861) (lf 53332555767885) (lf 3359083) (lf 31339370061861)) (node (lf 103915996881045) (lf 108203214782563847118569510) (lf 12886179868) (lf 103915996881045)))) (node (node (node (lf 882795696851353736) (lf 31339772715033) (lf 128108608659625) (lf 123156577386536)) (node (lf 18143619768329) (lf 5436399685) (lf 25502122044) (lf 14228774996)) (node (lf 106113677910169) (lf 9076798002144061571270) (lf 3342663) (lf 106113677910169)) (node (lf 10994736874783114616866) (lf 6510338079) (lf 3506557) (lf 10994736874783114616866))) (node (node (lf 1207006483456327693) (lf 106115557187765) (lf 7449927727) (lf 12215287862)) (node (lf 972861642219094152) (lf 128657491869900) (lf 3350935) (lf 123159664394326)) (node (lf 55528357404707) (lf 6510288921) (lf 3408215) (lf 55528357404707)) (node (lf 11879702695) (lf 15101321437) (lf 1695751) (lf 11879702695))) (node (node (lf 1220629) (lf 4228309023) (lf 679987) (lf 116560447045686)) (node (lf 51129237020685) (lf 6510223437) (lf 3490073) (lf 51129237020685)) (node (lf 56628540153895) (lf 12765570287955625000986) (lf 3375461) (lf 56628540153895)) (node (lf 106114751733905) (lf 1603338648727093284) (lf 13892780056) (lf 106114751733905))) (node (node (lf 30238650343447) (lf 811075) (lf 7986798647) (lf 1572943)) (node (lf 10805829783) (lf 12544182333624451366932) (lf 3359031) (lf 10805829783)) (node (lf 89464347826474012186542088) (lf 6510321693) (lf 3408241) (lf 89464347826474012186542088)) (node (lf 846776247694688404) (lf 8781695141208057757862) (lf 116558702215196) (lf 846776247694688404)))) (node (node (node (lf 581639) (lf 11584834533905444192282) (lf 128108541542568) (lf 12081004588)) (node (lf 31337759285257) (lf 12101532530699875680264) (lf 210014640652382) (lf 15034081376)) (node (lf 106113677893785) (lf 9076798002144061472918) (lf 3457353) (lf 106113677893785)) (node (lf 1417261) (lf 1008928926708908190) (lf 3408255) (lf 1417261))) (node (node (lf 647215) (lf 103916399665309) (lf 7449944113) (lf 1474639)) (node (lf 32437673631771) (lf 5167947789) (lf 3178765) (lf 125359358771296)) (node (lf 125905692598437) (lf 136904298930391) (lf 3539287) (lf 125905692598437)) (node (lf 1450033) (lf 1859683) (lf 15301640199) (lf 1450033))) (node (node (lf 99516339658901) (lf 106115691405471) (lf 2023603) (lf 16644489270)) (node (lf 6936696433977169445004) (lf 6510223377) (lf 3227943) (lf 6936696433977169445004)) (node (lf 127005875314855) (lf 14832853147) (lf 3506533) (lf 127005875314855)) (node (lf 3691405347) (lf 1044961022799544484) (lf 125354526933016) (lf 3691405347))) (node (node (lf 47832446984211) (lf 6778691653) (lf 16712130743) (lf 15033958496)) (node (lf 12819095703) (lf 121510599237829) (lf 3506487) (lf 12819095703)) (node (lf 128104984289447) (lf 123709890978005) (lf 3539313) (lf 128104984289447)) (node (lf 93696104730989123407855654) (lf 1908841) (lf 126454307012636) (lf 93696104730989123407855654))))) (node (node (node (node (lf 1613961) (lf 100617327796375) (lf 7047274537) (lf 102265856147496)) (node (lf 118209782210711) (lf 15369609413) (lf 16712130777) (lf 14227767363)) (node (lf 53328528793625) (lf 990909030104334484) (lf 3522875) (lf 53328528793625)) (node (lf 1044931881915957384) (lf 123709890863261) (lf 3187075) (lf 1044931881915957384))) (node (node (lf 2751668233) (lf 9224227824150619963546) (lf 130307900350637) (lf 13892943916)) (node (lf 84628054252200188107194376) (lf 745551) (lf 1835200) (lf 2031695)) (node (lf 123708011454617) (lf 48934106603545) (lf 3375445) (lf 123708011454617)) (node (lf 11068316686594672459788) (lf 53332689952801) (lf 10200743943) (lf 11068316686594672459788))) (node (node (lf 1695919) (lf 103915996946589) (lf 1657385142991847472) (lf 15302295652)) (node (lf 102815008792731) (lf 778319) (lf 3260687) (lf 16644882534)) (node (lf 125906229502117) (lf 136903762026649) (lf 3375457) (lf 125906229502117)) (node (lf 3288702993) (lf 6913024035) (lf 94568200896536) (lf 3288702993))) (node (node (lf 12147990677) (lf 12953575585) (lf 1859763) (lf 116560715481146)) (node (lf 2214846487) (lf 6107619411) (lf 3506473) (lf 2214846487)) (node (lf 126456052433063) (lf 53332555816989) (lf 3457383) (lf 126456052433063)) (node (lf 12550856883) (lf 108203214782563847118798918) (lf 12080873500) (lf 12550856883)))) (node (node (node (lf 1351829) (lf 1107989974220161174) (lf 7047258153) (lf 13892911144)) (node (lf 1253401) (lf 98531217821735768159698950) (lf 16846119099) (lf 15435874371)) (node (lf 53328528744465) (lf 103367511432038939215151126) (lf 3547567) (lf 53328528744465)) (node (lf 32438613270563) (lf 6510338139) (lf 3416479) (lf 32438613270563))) (node (node (lf 92919001391241) (lf 4094124061) (lf 7449960551) (lf 125355869110316)) (node (lf 119307280507017) (lf 1695949) (lf 3260675) (lf 125358553464916)) (node (lf 1351717) (lf 6510288981) (lf 3490133) (lf 1351717)) (node (lf 8707709974640019669132) (lf 12986944728738600452128) (lf 1474567) (lf 8707709974640019669132))) (node (node (lf 5436219409) (lf 4228341807) (lf 974899) (lf 12886392886)) (node (lf 18143888236565) (lf 1958095) (lf 3408153) (lf 18143888236565)) (node (lf 30239321546787) (lf 6376104027) (lf 3490145) (lf 30239321546787)) (node (lf 106114751766697) (lf 1876069) (lf 12886147096) (lf 106114751766697))) (node (node (lf 1237015) (lf 565315) (lf 974935) (lf 126456320278586)) (node (lf 4228112407) (lf 1744981) (lf 3391789) (lf 4228112407)) (node (lf 26940786647049) (lf 6510321749) (lf 3457387) (lf 26940786647049)) (node (lf 103366241173668) (lf 128108608413863) (lf 10469531676) (lf 103366241173668)))) (node (node (node (lf 73735) (lf 1531963) (lf 136904835915945) (lf 125355600674856)) (node (lf 31338296188951) (lf 7047012421) (lf 25502122044) (lf 14362001487)) (node (lf 123705863954585) (lf 8191327264458147414166) (lf 3375433) (lf 123705863954585)) (node (lf 10994736881380318601250) (lf 6376087639) (lf 3539325) (lf 10994736881380318601250))) (node (node (lf 11611119757) (lf 106115557187757) (lf 909359) (lf 12483723322)) (node (lf 972865490711134344) (lf 5436448837) (lf 3449251) (lf 125358687682646)) (node (lf 55528357437477) (lf 123709622509781) (lf 3424599) (lf 55528357437477)) (node (lf 11745452199) (lf 15101305049) (lf 14227767303) (lf 11745452199))) (node (node (lf 46730922074131) (lf 11732412989545260630046) (lf 1666396739890462770) (lf 123157516910646)) (node (lf 85837127663781805736280084) (lf 794705) (lf 3522841) (lf 85837127663781805736280084)) (node (lf 56628540137507) (lf 14967087323) (lf 3391845) (lf 56628540137507)) (node (lf 797232803100295312) (lf 128108474425541) (lf 116558433779736) (lf 797232803100295312))) (node (node (lf 47830836387863) (lf 1613893) (lf 7986667575) (lf 1695936)) (node (lf 12819112095) (lf 12544200348022960848916) (lf 3408183) (lf 12819112095)) (node (lf 89464347826477860678582280) (lf 6241820749) (lf 3441009) (lf 89464347826477860678582280)) (node (lf 103366241058964) (lf 9076843046387410583718) (lf 117658213859356) (lf 103366241058964)))) (node (node (node (lf 1122313) (lf 138001528627387) (lf 1630363545429098538) (lf 100067101294636)) (node (lf 84628054144109948558278664) (lf 12101532535097922191368) (lf 210014640652350) (lf 15301640271)) (node (lf 106113677893777) (lf 9076798001593970114710) (lf 3490121) (lf 106113677893777)) (node (lf 26941055131685) (lf 1008928926440472734) (lf 3441023) (lf 26941055131685))) (node (node (lf 9961593105864873607174) (lf 103916399599773) (lf 7449747505) (lf 1695924)) (node (lf 32437539397651) (lf 15906480325) (lf 3195149) (lf 126458870415456)) (node (lf 12148088997) (lf 123709622509721) (lf 3359067) (lf 12148088997)) (node (lf 3288719405) (lf 6913040483) (lf 15435874311) (lf 3288719405))) (node (node (lf 117108525703317) (lf 106115691372719) (lf 2056419) (lf 12886425658)) (node (lf 8117288054694580748428) (lf 1728595) (lf 3375401) (lf 8117288054694580748428)) (node (lf 127005875364007) (lf 16846151899) (lf 3539301) (lf 127005875364007)) (node (lf 3691405331) (lf 1062975421309026468) (lf 126454038577176) (lf 3691405331))) (node (node (lf 84023517438318590189256710) (lf 55531042086981) (lf 16577781975) (lf 15302393956)) (node (lf 14966579351) (lf 119311307415701) (lf 3522871) (lf 14966579351)) (node (lf 128104447385737) (lf 123709890977949) (lf 3359091) (lf 128104447385737)) (node (lf 93696104730989123407855638) (lf 7047274597) (lf 16644276252) (lf 93696104730989123407855638))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x133237dc6fb0885021e043839d06291f260e286228f8f0f2420983da8f7f078c0f747b987e20fdc0dd843a8f1b1274374830c8e2b071416b87148e6b14fc224472f88de1cba2cdc46d0866127a2c7c51b0aed16261c783950e0d05e6013841102f1070e0e18033034d161e17282f28b0b136c26944ed85aa1c1a0cac40f0f71000600084ed032915be0858371066215bc3af4583849a11c40ed821502b215e40fe4581804e0cd43aa457982a615e22bdc18d095915e60a787868ae3028c27a81588adf0b5c268878c8adb071422445678892138c2bb44c9858a13241474551826e05e22a1c47103f9123e07c808c844b0c5c18c847f05250326064848f0449031e12e8049018e08822a0c0b901620cec046452388d20c1a1fac3f508b20fe20abc47502ad143623b873485230b2c148429385960a4a147c2c504e20a3a259c50d096500062a18000895f15c425744dd8b061372289c5830a25143e2c485228953162425444bf8b1212fa01fc587007d03ce28780f289d3143c27444f38a1e13ca28dc5850a35115e2c784568a07163c28144c18aa2130229dc5510a75147e2a8851e898b15ec262453f8af615e228ec57b0acd136e2bd851c883f166c20f43558b360d5222bc58108ad107e2b6841e898b15bc20f43558a7e0d52260c54106a903ce26d80f2807f130401f44b1898a00fa000c4b1000112be2578000896712cc000415784f2055a3d6c3290f591e1e00c87868ebf0cbc3af4735864e1efa112c259044905660ed87348037006c0ac439b858e0e6a140c26f05010a3e00e828e80ff006403f47c5836e059a1cec2cd073910ee167843a873f0b341cf47c388661f061df83e88f7f0b8403c830e844f089c01f446388c6095a3dec0790cd112a625480008f7700ac0c047b984fa0a7a3dbc15502e91ed622084490862072438345078a1e141a280c59b0a0115fe2cd857e8f670e2c18a47b18906021c10747af810a0c5a1cbc399072e1c1a3d6c3ab052a0c323a5c4330cdd131e0aa831d88660fb218bc31708b60c72231c74b007d089e2b884c68443089c23182208f5710b41fc47a98cd60e4433447a785c20bca394c20f041a020439447a582b608321acc35906ae0c52130c26104be012238bc1d50e2d08960f3823904491e8e17083108f430b5c224479f87920fc23cec2e7071a0c32288c5830a211e6e03c80a28f330a6418685330a2d14de1d684b7896e14da176c31b063a0bb41ce47978da6162a3cac37509291c6e0f2823b03e90b6616c82a08373084410781b90e351e4e3c4873709291d3e246874e8f230c1423481f48f1f07cc23483048f1b152c1d9478b848607da217c55b07a5055e202878b07d60f9c0ab842f0d951e2e1e283c70d951e261b782f28f0f01d403884ac8edb09f43b64785892e1cdc179478389261e0637b84488eff01e423b81fe8efb10641ee41d3851a0faa0e5c1d3039601223bdc55b07a11c8e08583b28ab71c8c2ad471d866a149226bc24103dd135638e84d489a3161426844bb8976135a261c4c3007d1de61468777877e0f9a3bac06b03e11dce0ae820c89c716142714771828207ba3b7c14703e91d7e02c875e8a4b0b5c1d942ad8a4a0ab2272c4e50af6134a3b6c3bf07a11dae13e840b07a91da61a0848a8ecf0dc43b2c32f04fa0be23b1c085041d1d7e085875e8ec30ccc3afc027014d1d7620a83da8eb709240de826c815702ac0c0475981f2032a3abc55109a904960a18185000e0f7208bc11702491d5620882d705411d4e23a815503f91cb612684710e5a124a3a8c01900360802299c59b0a651d3e0f3825904491d3611a87128e97131c2b8850a8e9310640a1818485070a0c180474782860a241ee474581020122370c6e10a011d0e368858a8e8305741fb473f80c60c1239ec15d07e51cee170830e8e73113c25047378b2214ae2c2852a8e6b11c412681fe8e6710cc22045238a460ab2398c14103e5097612d825c8e5f0e44250472d89421cae2cc858a8e130dbc1d945618e121582394c15b00911c9e23e848a8e4b0f241ec44f1834e13c424947238af6164a390c1cf0272062212ec25d00911c660ad871904be1c7e22e82128e3b15442ca471b81ee012238cc25f0415136625d84d889e3164c2bd84f08e2f0734024471588920f5437dc5750aaf163c2ab44b7896e152a277c58f09dd14a61d986fb0a5113ae2c484ea8e2707940f745598b0a1562388c14103ed1c3e24e870d8b32151a385c46707b91c262cd857289eb13d42cd84cc8e0f00fc15684c30b12148a382c20d042203f4045470388ba07ca17dc46505f60f72380c343070a0c0a2a7c5510a9d1bfe1a3848a8dfb0eb42c6c58d0df7163c2a446f985d60c6a37bc6d70ae91bd622186f3893a1bc62cc857289ff12ec27f45998b3616622b2c5650b0a167a377c43308851bb61c5849c8dd7167c27cc58509f11ba62cf86e78b0a14da372c15507d11b8e17583148dc3166c2c546df86f21252092c125009115fe2bf84568dbb11d41f48453040114561b084908993145425ac03f096a132236dc37507591b6608c8129009114be13b82f4897312e429746d78b1e163236ac5550da7166c2b046d18b3613d2256c001007e12a42c484c28957000425684aa8d9f15ec2ad46cd8b1e14a2365c001055a12ac2c185248d9319b4333827d05e1) (ReplayFast.packedGroup 6 0x18da39ec65f094619ac16b836f0e7a19b4205878109211cf632f84a30cd60b5c1b781010b9a22dc23e84910b261f4429f86070892111420c873c84af197c251866b06de04042e688b708fa12542c9853f0fa2181c12b82d70a1619b420c850b0cda1e0c222873d880a10b433783c90e79142e205878284af22dc08085cd0cbe128c335836f092a1f4430385910ab206f412b866d0a1619bc455c3ff0ed9142e20b815d030610f6097876a84af06f445b81010b9a197c251866b06de12543e886070b2a153c41c85930a7e164428d858b0b3207e42d886610cc6106416b883707660eac083838f1156089c28582571182166c218843d09921c1c461c279053123062208405114719bc0ae88a3030522ae0df87ff0c6d1f46251866b06de16c401387e48203221408045658b3615941f647978ef21e5c2494101916e11f43358101068212241a386690cce0dbc17087a908de0b5c1d5870f0a8e152421986cd0cde222c1e487d087df19a4170866b06de1ea423784950b1616442ca85330a56153c3d682f0820311f424588c10cbe021423e8665020222ac1f7821304ce098401480b6918319ac45b82d7117b197c3d488bd117f12442c683aa917b0d841ba836f0bd6199c02f811d0612001c05c48bb896e0c3245cc36106ea0c0c02f85ea8eef0ffc23684330eed1f0e1ff87c28ef311bc2198778916f197c251866b116e1734190832f0652199c334889985d6021444c48b78cbe128c19a866a8ab7156c24c48b586c2128c335885d06de0dd433486670bd60bac19c806b060522ce0368840916309043df48af8a9222b636b849491570d0423e866509460a4c08048a985ae0ec2044c31b062a03fc04442ed89f2167c3974101862e0c6c176846902021ec225ec7c707b3004c1ec403f807e12f401a48a788160f2433648a584ee0f62451c1410c6d22863a88298913f0bac180489d87221624264827b0531226e22883e69133018c1828007016913b616e84ec912f01e444ac32b0efe115418747fb88aa11343fd489385ae1044223489188661586399856107cd223e219870e89eb080427a80a2911b1b3429a455f8abe13a40bc488b85c20bbc19286c89113101c0aa8433040221c41f448878cd62216251865e910714ec2b4475189b615322bfc2890f1d132e037838b044903be3358321067203ba257c469060503be3d483ac80ff1b442bf8751040207f425780ef099601fa440c65f045e18e411685ed10ff20fc311487d82820f7243dc47b06721b8a43cc1b7033521363bf884d0a1921de09c81e5047607ba43ac1e3041921ce07a808890e3147427d486f86021d16008830280ef0984106820f02be1d12039c07700e612b20eec1dd03be12a229bc3310a6e1432434c36f05ae21a2436c2430bd521ae23083148de31274378844090d31c3c1c887e490cf124c37b844290cb13442a5486380ce07c2430c7cd10bf1b3c2c9849290bb11bc1c8849c90b7124c42cc6f708811f4623785330b320c343e8849c8dd708543754857865e0be43ee82790e0d214e197836f092a16442ac852b10a5207e02c8379103e1b7a417c5950a9e1644295858b0a660cc44174855848607c20ddc47907ee0fc40dd816090a709f4207885187a21144178481d85c60da440e8494909f07143c1484d8a7613f2387c70f075509162f382450c39212e0a581f69093128c35f47ff900a1ffa423c0670bf9211603385e890870cc41b7881f092121060f181f2907f091c415483d842a193a41dc6df0b1a20da3d3c3270f4d20e619882dd021e1c2206bc0bd020a035a41bc33305ae20d6085870890670cc42068027106309f4416482f86de0b8423783910f120c3c04883ac8dd709340ed872f0dd61dfa3f2c2d7082212442c885930b2a146c29f854f0eaa112422083ab0382072421987e4904f0dbc24885910a561564413482d86de0b5c24882a30a361642415c1e310531efc00781f0904f078c3df81f1025e01541e984510f112096295855907aa0f44097845103ee015417a482386621e22410c1db049a1d4c375859a903f164429582f8903b164429582f090370f043e646df845e1b7a073c0e7014520661e083d08497076c03a824a902f11441f544ab855a0f0c25548158b5217bc38348138a1e1fdc01887069023019c0fb480f828e135a10ec1db04392036126849e843b093410e480b85c60bc2404c10700ea0292403c431093d201612182410bc9200e03385f890030ddc24847ff83c6052c0f747fd85860b1c1d547f585860b24220417187861fd20a7c69f0d1a16f43834131895604c40a781708ff707f42bc81fe8497092c0ff47f98042042405347f784aa094c26147f582660f4a3f9c62d028e1af21b1c36307590ae60f181f0856f0ae415b82f88fe3070422447ef85860b1c1d8436d85aa0db41d5434f87360b8c1a782f28fdb0b24163849c8aff09cc13a857e8fd7093c018c437093d005606c82f9006209dc00a47e9885a0fca3f3c14503ed1f961ca84c88f1b10cc3c647e388221e823f0c38b0fbf10cc236849c8fbb0b8c1b182f28fb710c422146f5880e10cc37a47d98de2110a3ebc67705691f5633e833d0cf5005e00c80170145021e043831a8fa30a2c21683f08ebf01641b887d10ebd1f4e2ab85188fa3133c36687648f9f18fc15a47cd826e0f4a3e5c30f0a66)) (q (ReplayFast.packedGroup 6 0x7743fb451d8146029402a810b10aa17aa27ac12f07b9135e080864d08ea128c463407f8202193403d821502aa10241f586690cbe01fc19c833d0cce19ac419856f0cda17ac31b8175848604ce0a5881080ff0404326807b042a055420483eb0cd2009c1f082930cbe13d426f817702ea07240e281c1025e1884099807f03b2135c31b413388f6197c037831b08d215a4099866d101e18da03fc07b0202193410a807f08ea222227ac07f020219340aa840908ea1b4c1f1c43307d101fe03f81010c9a01ec10a815508120fac334802707c20a4c23a845307c6147427a817709be1b442cc853889eb0404326807b07c20a4c204821502aa0fac334845300fe0f8c28e83c708f611d40e481c10ad2080427c859f09ea199c37686e289eb0404326845302aa01ec10a8475040213e42cf83c7004e16c43308663066613d43c687f70b3515a603d81010c9a198433187868a73080403786ed062d14761e384530202193403d821502aa10241f58669004e11d4330866306720cf4333866b063a13dc270854904021d4c0bb883903621e1a18ec36f119101fe080864d02aa102423a831d0202193403d821502aa1024013865f0ad613a40bb8175025e14740ec863703de090403f451d881201ec080864d042a05542b585690a3e13fc1f5866908f60f841498475040201bc28e832106661be4333451d80f6009c32f82a105ae0e321f5c47500f20cb4146851d06221154228820110e20faa28ec4750a7a14e427f851d0402114c1f547fb842a1fea448c1010c9a01ec03c8477061619ac3d4872f0b4a168c27f853b11291c36250870d0759223e175833908f60222445c47500f20a343d147d98fb2127a3c6c0570951163e224858f05451da62cd84330fb1173636b84e080ff0714310407b8b9a01ec03f86068e9716642cd407f80fe221a364c72b0b3501fe364866f082e1d2c334876900fe10d23b4c4791176122a3a5c6c90cde105c23c87688d931b2420c888b0d9204043268475074219a4194874b0cce0d1c14e845b05ae22e43d4888e8e9719a414683290202193423a83a105c219a43d4878c8d9319b4364866d0e9619a4445c47b0ed11d2e16b8401077e0404326847511211b2636488a30cd11b2616b8401068222f4399429987a21f4c14c43ef881609f41b7832f0d921264228877a853b1064245407f86420d041a483470cce0fbc114829d00fe18da388c3c902cd0a761a38667069219ac1b788cc80ff0d0433483470cce0b841a4866b06de0c8403f82f300aa1c420b7c4a1093e05ac24584a308f61ea20b5c4170e95055e08e805f016501fe1a08349068e19a4335888b0ccd01ee2e68157110a19ac334847b0682122c45e88d311b619b41fe8169020219342d886610cc60b5c20e878109320f840de81c9038207142c585910b26165432f86210b32146c2ac853f0a9e1104218847100f6162446b82410c6d01ee0b886d104f60f541e8816f02da05ac229807f053a080403d84c891b719b41fe8169020219342d886610cc608a432f841d08e20b5c1f084910b1616442c985950b32146c2ac853f0a9e112422081bd0392070421888d7072a1624264827b11b30a740b783d491af12841d7824911ab040c13648d382ae19a41a088850cd622f423d848b07fa104c33782d70e67124437b8732917b0dbc33382eb1171055e442866b02ae19bc080816906160a442b288bb05ae0ca445e48bb8cda0c841a483470cd6199c17086c88acb104c1e481ba886b11e4209848a82af055c32f43c5886615920abc28d0202193423b830b078a055c33384a30cd60ca43d4843511720b7c3c64435894619ac19481010c9a11dc18587a905ae223a0abc157071b128c3354157864a0b8414684090202193423b830b07420dbc0ab82f104f20e321e2c321069219ac1a3866705c21024080864d08ee0a341b7815705e209e4185838d871a14e43d4830c871b19ac1468409020219340aa84770b62198433184db0a3a0fac1f683c5051a0b5c3aa8435004a0e343cec8bb07550e361c9838d0e0d055e170866b051a040432684770b62198433185270a5a14cc36984db06221e7403e82d702ae0a62468c2d70f01233e0e2878091170dbc44547818f021262364c3cf05de0dbc36488cd8a561644248474187921d02465c1e310a9232636b8490918f1ea4219849c918b10dc21887069183153c454479385c20dbc3c946fd8dfa12520c2c003001e061245bc66d114711bc1fe84170cde0efc16b8891851a2242080c1010c6d20be219885d0b421bce29f825785ae101439941018cbe095c18584a30f5219ac08085cd116e078c379849109260dd41b782290bd61dd433346f38b2a20bc2a7866700da0ae412185eb0db7042c36d43f9882e0fe212bc6f304ae199a416c3c902ba0492413c2d706de12442c885930b2a14ac29f854f088220e41d984370862026c0838856813b09f42058843013a20b2379c6690cbe128c335847d0672122c1fe82d7104e105c3378293086611b4371873307161bca413c6690cbe128c33583390202173445b8607004e181c33482eb0b621f9439ec36106ea0c0c03485ea84af197c251866b06de124408085cd0cbe128c33582570452209c336873d037a0b5c1b788b70b1616543e885990a9e181c1d98419020609b4124859b1145209e45b840b104e) (ReplayFast.packedGroup 6 0x1fc303801f07fa105c24284890cde197c03f860700f6023c08084a30cd613ec16b86690e66134c1b78666803f024400f80e906da0e9e03f8607027e18da1b6c07f0c0e197c1148189039e188411885eb102218da173c339091503a632f807f0c0e124c2ca854f0b1601ec0478101094619ac22780e909a60b9c33340e98cd601ec080864d0cd21ea403c80e885cf0b5c227870907de18da0bac2eb06720c0a048c0910cbd03a623886d10a661664187831310ba1154145842d040205341f283f50cdd02461c680910452124c2cb84bb00f60404326844f1012113c0488229092601ec0748175021617ac121863682eb16542a7852481d3113c04882290926164c29f8597097601fc303817500f6023c080864d0b621984331836f06ca0dcc333836d09a61ef4052409180fe181c03d808f0202193433285b10cc2198c07481cd03aa01240728471094619ac22780910cce134c33487a900f20e9c2b9857d0aea14cc2cc84bb0dae0c3c42e80a509220b9c218810f06e6204a1d3c1010c9a01ec047807f0c0e128c048866709a619a403c866b089e03a433281d5039a012407281750b62198433182990b4a167436b849106ca0dcc2b4836d821e0ea446284448533040403d808f00fe181c25184d30cd219ac26b885d0cde10b40b5847905220b5c1f888a708910246251866b089e01fc30380e90cca0404326847103aa073402480e502ea01ec2d886610cc60dbc248858b0b2e16442c985950b3212ec295853f0a9e20e40488299014e1f741d3849d06da23121d3c49b074e1112048c07f0c0e03a403d84a30cd619941b784910b2a153c41c85910a56162c2cc844f0202193423881d5039a012407285b10cc2198c21e84a1093e0e3c21b843109da1c240488856887b01ec2cb84bb01460a6629c863681d3040403d808f00fe181c251843d0cce134c33480e90c9a01e423b866b053216c4330866307222244124825304da040c05284cd09a214cc2cc854b061e21741d882e709ab10c4276443d894619ac14c817506de10f413681030c6e01ec29c80a709aa124221ec66b00fe181c03d8249087a1be438081890c6e14e40a0884304fa19b2380c07f0c0e05ec00181f70c6d1b8e1ff8768887b0404326847100fe181c1fe816b0fb10a66227838c82eb18dc03f86070dc6197c114829900f614e4251866b06de0cc40ba82f90eca09dc336841902821c2c3b8417580f60a64371865f094619ac1988539045214c429684bb0d9e029c08585eb02ea204421e866c8dc718dc14c86e30a72197a371c65f00f60a6419984a30cd60dbc1f780a7115a133a1f7c07b021617ac0ba83ef0cd914e603f860700f6015402c85eb027e1e2a14cc667110e01fc303807b011e040432f84d3053208a403d8669065604043268079074206f43d48891049209b408180a5099a13442cc854b10ba13e621f83b08533040403d808f00fe181c26981bd074201ec334832b0202193403c8477053201fc30385b10cc2198c3d4889103621b8c337841709f214e418784550402053437cc183000a061a371c32b051a0c4c29e85350dce12ec36b859f014a125442e810f06ca0dcc21c87068ad312ec05245398a6a147636b849289f701fc303829d116e122a269c47b02a70ce40a94299910a19ac14c832101d219a419c86670202193403d8075020e0294268854b07270dbc292429980f6221433580e90cd211ec03f8607053a19b414c86670662122c1fe8830853311ec03f860700f6023c08081538916105c149888e81d301ec26981010c9a03a422a847700f601d4443810707261f2c05240e98202193423b807b00ea054c26682990efe13f429d84fb0146029402a8107020a03a433585eb109a0c3c33382df0e0113ee03d84d38656221a14cc10104aa19320a9c1010c9a01ec36882550efd01fe32f838d0dc601ec29c832d004e0ff4080864d00f211dc14c82150b62198433182d70dda134c083807f09f6164c100815309860e44378849108620d941b9850e80ff01ec33185b10202193414c85390dc60ff403f866f082619b42698107042a01e4013832d05ae1bb42b486670cbe198426d86cf0a7e0a8c0b882770fe2130c25482e90df213342c580a3092201541b086370a46147237cc07908ee14cc1c8830e89a7085403c8027065a0b5c05284cd09a61344368853f0a961dfc220849b11511bb608781c9014a112429f84d28dc70404326807b0a7201e423b830b053201fc33784790cbe085425187a90cd61b8c100814d05ae104414887ab0de11b8e080864d00f6085432f84a30a72224412a82530cd60c2c3d4807908ee16c43308663004e13e619584fd09f21d5c29d854f0b3e0294187885d021e0b9c21888c509da0dcc1d5456b84ee0a8c3e983d48a7319a432f807b0b62128c335844f004e14e419c866706de1f922b4c07f0cde01ec20988330cd914e603d807f0cde19a4013865f094619ac22785b1086a19b441986670fca0bac39e444f866a01ea14cc65f00f6128c33583350202197c03f866f089e19a4251866b08a611e403d808f0b6214e433382eb0672223c21a848b051619b41fe80270fca0b5c1b0829904ee0c0229cc65f089e1f4403d444f8cbe128c080864d00f601e4185865f0c6e115422781d9042a16c433086630cd60cac3d4830f112214f425d851d0042))) (q (q (ReplayFast.packedGroup 6 0x1c1204ec0690c06026c23e8419013a190c148882f0e82192204ec0690c06106417386410b5e18ec31e8335104d01a619a809b08fa009c208863d0c7616bc1a8806902da071430e873d05ae0c2c41782910c9202741e485a30f72147c21388a5054505b6034809b08fa0d442d7863b0c7a104401382d7066a11242b985770b32146c3aa828b0e7a0276417885d0c9210b43cf4069813611f41a885af0c7618f4208802705ae0cd4323809d0c8212b4173836106ea0dcc1b286430522179c237882f07221924378842d07e20ef4232816d0b1e09dc034830682db104419a81c902da23141e98107118215721a8c027066a026c23e8489085e10d4323809d0c82145432182eb06a1145619a80270b5e122404d847d085e10d432384ad06ea179c1b0809d0c8218fc31c841105ae0c2c237839105221bc4216851508ca0fec0af807b00d20c2413b800d0b1e038c0e282448a2b0cd40138489013611f41a8842e895b0b5c3f28391117d10be0b4841d0c920a4c2368433105e190c2d782d7085e0bac4348640885f0e8418a808707160d5c387836f0c82107e144830086a3104401382d7066a10d4323809d0c820d442c7844904ee15d418086d70a290d462d7841105ae05b41a8830b0fca0d842b5830086a3190c21782e586c221ba0eac20d036311a418a419183aa00ac0c4413d88fa0b9c1758339082e0a4c43d808706ae05d4074c0110601026e325871f011e1c4439d86350e9e026c32084d30c860a44074864708160e4423885af0c7618f416b83350de210b4218843707e20ef4232813d07a209dc45f836106ea0c1c03485e6827b01e41c884710aaa157429985990a9e0c3c39783ab07620d4412a8373021e1c1a074c3c90e8d026e23885af0c7618f416b8335013a0dbc32383c90922162c2c885930b2a1664295853f0a9e0eac1d98839071e0e5404d82f905e609dc13c845105ca0f7440988c5027a03a420f849f0c3a06c40c884ac8e9f16bc31d863d0e760cd43248405105e1cf632182e7104e1902399c36f05ae1014399473b8e3e105c324882f0c861064047864709a61c8604e86408e3f18d410a8602813b0cd404e471188f211ec324870b905e190a101c639027e080c33f84190dc6129c38081f308ce11741ee81250916001c143833d03120a440da816707e20f6c0d4c1a9084210aa380c003030a00440c483dd036a1c42371c419027e19860fb81ef00221c2a101c6390cc2002410187008a53042c1b8852900b21d9a101c41708f2122c330800908161b8c253858b0b220d0c19e86d10ab219e433d82910c9e09f42378079049a076c1e88203077a05341fb4661881604fc0f281ef03e608f403685ed0cf21b8c19986610b211c0632786810c7209342cd859d0dae1b8e2498229027e135437185ec8def14742ce46e3845208bc0f781e500110b9e23d82e68ce3000c0c444b7896e0c4a0e9c401077e074a336c13f116519ae13d86ca8cd3019c2fd46638452124a330c5590a5609f402c81fa8be7125c2c8852b0ab221422adc36f0ab61db22d8c305060609dc1b0855b07a115a616b83350a71158e11785ec8a73042c1ba88af076512ae09781f2865723242a4419b80d2119418340f9902e0c42049c32b0125031e0f382590472083c106815b0956073c0ea8049018e03e43a7819a872f11b421983ff0dc6110c1248573041a1b4c0a6839689f70dbc22184f98dee1242049c46f012513761ff886689af090c26ac067012d024e1c8809289a320fc3144485847a07c21d6c05906f21e1204bc13f03ed024e17080930136025c242878881270cac1b783ad0a8e152429986cd0e76024c3d344cd90be10f2255c23900f609b2242c88d0e75113e126859a887f11c43fb84c3072a128221ec3bf07fe0f4a217c391085e217421f88be885f23242ce43ef88da1f0a1f2c491075311b41d443c1848e07da1d4c4330b161b4c1cb43a783b609341014397877e0ffc1f4439384e609bc17b408b81f2022a1c6c0b3000602da1b6c3790f4d0d9e2f982b485eb11bc20587d9086210dc249850b0b160b4c16d8599072e128214cc479082e122a105c71f0415029e0138335014d084e115821a83f70bd40d5c45107a105be1b3838f075905ae0a68180823f0b5c1d54113878212aa080c1d5039a09840248081042503d6217849280ef120403b40ef810202da048c0b901ea02d203fc4dd096101ee08f81130091007e3388009803e040431b865f00fe181c114807b0c42073c09c81f70006002439081810356105c3e2407b845218dc11883a7102217aa00fc1010c9a01ec31b865f0b621984331809104aa094c00f81bd094619ac249858b0b22164c2ca85990a5614fc2a782990cce0dbc29c883905ae215c074c4310889007e080864d003e02440fd847100fe181c28e856301d20ff420b841902d619bc3e0866c81d314742ce865f01d2122c23c847b09ae19ba074c07b0cbe0244124851d0a92128c335844f0c6e03a413682430bd6042c1ba852481d3197c28e8549094619ac227859d0aea040c07483930ccd03a6080807b0cbe040c251866b089e18dc03f8607011e134c07782990f5213e445a40918926040432684710cbe01fc303858b0b2a16642a784a1093e05bc1c683210c6e197c2d886610cc60e841ca838f0f520ce4333836f07de0ecc21b84d4803f) (ReplayFast.packedGroup 6 0x6ac17b4845805e02e241fc349086920ce13e885f07a91ebe19f87ae84e309c413a83e689bb10cc26e4831864a0a343d1888307d903ee09b80fa905b04fc30d4827827e178a3b9c4810ee51d2609f81450c01150e36885990a861d2424f481780ce17fa40ac23b028e07ba374c6e90e7114a616b85289027127c1ca871e896712cc2a243c180ba0f02404c06110951fee23381f2836b10640da41b9837217da3a2c745113d047e1c88329023d132e26584a08feb132446147e98e3e127a3e6c0610fcd121602e81e509091f2e0a581f4836311740d847c380260c120b1c19902c514be0f1852e837320bc2fe40538906021405a80b300a606e21b1c38f06c5046e03081f2822300b402d811b01620444024411b805e046c05847bd887216223cfc6bb068e1aaa111c1e7044608340db816281ef03dc00280b082db104c0b6473f88aa1e1239ec2890e7d1ca602a87848e2f0574080418782ba04040c34149851205241ef46d98246045402446a98852109c15a46a588da11c432d46a188e2193a34ec4710b951a6620b82928d2b11b423786b8827b057409e46858d7611cc363467782ba1be2329c4c9053d189e13b86268c7f01bc0a682490415189e1b083088c1f026414d4047808e1c5a080c0470201031e02380c68137011c04d407b808e01ea03bc04700ed072e02381ca84c3011c13045d5808e1ca20dcc0470371045e02381168b6b011c36c425d808e0972024c0470091117e1b787c487f309dc184413d882a04f21bdc40b10b50b061b782c081d30bac07442cf8c320a7436142cb88960b2a166c40d07a50b2e20687cc8583233441142b3882e11e437f41df827e1fc2023c6a90cee183c023862705960b3443d86950e66011e02386770d0a16d416582c1059a1a940ef8479082e1a8424584a30d3a0acc34c887b06821a542ea836f09590ace33b804709461a74159849106de1a543de863e8567011c33b8417059e11e416583f109461a741c8837b0ca611c4233845f07f2162c2cc82b3094119c61a0847b0539199613486708c4f20bc34c460f89461a72159c249049a199431f8047056621dc11a88790445011e023860e86f7011c307815d082e1cf2023c0470d510d9e1bd8498856305543e140478c7e011c33b42af80ca0d1c0a5857e808f011c12087ca808f1fa4023865309461a740b482b105660abc31381c51056098c121836706ea12642c9853f0f3e1a8420681ea8f3f077c3cf86a507fa1bba3f4c0470ca608a441547cb808e194c0a287be8f6307943ba4047808e1f2c313822d003e07943d847cb808e08a43f2822905620acc15781e50cca051411781f700ce0d9a023c1f90f9605a41658047059e1fa423381e50cca05841fd86a50fa620843138215048205142ea87f180c207da3f4c4a30d3a104416b884f0c4e09043f2c14503dd1f7609784cc8fa710cc20387d1838a219a3e5c47908f61a9434c8677094620bc34e47c584fa233417841df8826077a3b1c4830ec51f060a3871a8f7b198c3ddc06d012d1ed609c81f68a87076c2a147b380d6232a3d8c2290f5b07c400781ee8f3f11f40ef804703c6058c10641df85960b3c23c879e80e3077c03882008f57140c27b47a9868e02e23cac2e7052103ee07d843c8f2711bc32147898da616643bb87df05161eca3b6c43310cd159e0bc82d70acd1bee208840b0c2d1936326840d080e1b0a326c61707fe186216cc3410521009601282d88a8709342a1458783ca07c212dc0570b0d010606680410caa01ac3b681f103ca19340a2814b002604fc30f86590a46181420683850cae08b40f5c2d7109d0106020886283af096c11040fb88661bea065c65709461972020c0cd0eda07940f58145001604fc3c486570242038c06e837f0196011402080fb03ae09b23c4c0cd0eda04fc302814b0cb2051430f877984fa1c523b6c84503ed1da614485228ecb0dbc17c4755826e13c23a9c27d0be51d3e1bc82e1064a1e122a8c40f0aa11d260a687e88e8300bc058473b88e21cea376c0210dd905b623c816c8e2b04dc38a473d85960b3c1fa432386de12542c583230a660b8423783910b2214ac17885950a9e1eb239dc7ed10251c863fa87b487270e4c42b46ed85ba1bb2098c21502611c5620887148cd709bc335455b8802156a38fc2c9118913b616184ec84e709cc3fd407388ee225a00cc01900e51bd623686f48b130b1c2c4431188e60c42294c3330a511c4619187928be317c440a4585845e1e522b5c3ff0ef10746192888a8277074409d43a788e20e9a1fcc47907f1132600e84c8848b201412242b58d520ad20dac02d0e9206240da81668a5f018409f81f281231614052408d812202321f5c21502aa10241f54519880a0faa28ac6b305d61aea188c5330da6226c188406980d2129225ec25903ce083209dc13b0f7512961d084a4810f0bac43d84bd06ae021a25ec33905d6107a256c40b05ae0cd424888bf0b22164c2ca83950a3614fc2a78441076610c421b810f113911964648518885f0dcc1b288c50de10d461d084a686170ef4228852f07b905b61e483f10f72108425e409d84ee210a04dc2610f620122034c0690136180c04e83fd080a102c324882d0c8d04f61e48124813b0274323808f013601a4301816d074204f4390416d88fa190c148882f0c92105c0ae83f708ce)) (q (ReplayFast.packedGroup 6 0x5a40de83790d8e0b3c35f80c50462150c46840c583d6196c35186311096100c28680550cde162c2c8859510120934368852b0a9e177c411883904e500d6358826d006a1b1c1bc81bd03d6196c16786bf018218640e7863104620cbc205875281830de424885930a7e16442ac858b0b321654351868f0b7e10340b884fb0fb6112421b82dd05aa10fc2c484a90a1e03040f04035879e1ac413681bd03d6196c351868f0b7e17f436382cf0a6e1afc097814506de18c4248858b0b2e16442c985950b3213cc2ac853f09aa1864326881b02e20f5427d844904fe10dc16e843f0b1212fc27584a90a1e078401a80c5032e06922adc8490d8d0776117810b06620dc438886fd0d720e2c0ee452f89461b1a20ec22d092507ae36381e30f5a07ac35f82cf89461a020f5c229083a1ac434082350486090433785fd0c620dc40f582cf1076177c1a083230d710b3e0b48727059e0ff4197875283d718642a181ea883b156c2fe8229083a14bc2b485de8ab7090c340441d845211f434082430bfa15a42ef86ff055e107229ec55909fd14de42381f68a6b211c3f3452584361b84249450d8dbe19bc201864889ff102c1e844b987921d72113c1c10392089a1e0c3750eed0ee610d8219017a02fc2bd43ab8dee1cba046c08d0609074e0e986d508790bc60548872857b069c15e83d4852b0934265428786f212442ca805909720be2127c023021e029211ec40910a1080e29285ec825b0dbc238839105c201cc03c85370a1a0954129810f0a7a14d426184ff0d9a04b441141b1840620f430441ab847a17b208bc77b0921014e25381ab0cf20d1c032805302ea0bac1dc8305000e16e2029c4a700a606ac33c834700ca0234032878f06120ee400285b880a7129c3f281ab0cf20d1c03285b30cea19cc0f1847d00a6210429782af0cf604bc304867f099a1a043cb81170f92083412482f4811b001c04641ab83561f941438349107e215c245829d0d020ff4304843303620de42f6824f0f92219a127c147078106c60d58287107e215c149868108660d2414e860909160ff423687e5092a162c2c886d30b3214ac24e838b05e206c433d8325051a093c1f641b18f5e0c540d8864f05be052c0f9815500aa0fb414a82f685e30a1c0d5883f0d0210cc3f288570692122c1fe885a850f1f940d5867d06de0cbc143847b068219c421a848b0c120a4c1fe82d705e21e8c0a383c10cbe17b436f85950a9e0eac1c5831503620b7c39481f285e31f243c042878cfa1f94191867a83530a1c0d48188835719fc0d582f1069209f42d986730fca207424583fd1066124c097858b0b2207cc42085010b3215640ec81e50d42193c45583d11032197c126868107861fac10c821b0532182439b81370782000405f85ec85e309f433e832f06de156c3408767068219ec170880b05e11d9e3f2829910a618222adc7e50ab506ae33f805500ba17b40d5867d0ece202e2958591101506ae02e85ed00aa19fc13e83490fca20741bc848b07fa06ac24a485788ba07fa40ec47b0cf611e434087e5078a19fa405c4930fcb1f943d1865f045e17b40a283c08fcb188c11886a9090a17b23d1c1e5047601840f8477784621262292c379115a042c2a4837906621492246c0670be90946246846a847f0e4418940ed84a2086c07684a083af08fc03d819903ad1ce6366855705e61144166473183c61cc2127c681051a11cc0aa864f08fa05340f1821100de1e8c29a86d70d9a0b841798055057208a424b41b3849e08640d9849e83ab1b4c2cc83ef0eee166c3ef814d051609241c581d4816b1b4c3688433080e055436e408d811a02d239bc67f0c4604dc30446a98c461a26116865e8b7301941a280b889030b4c16d87e888af1ab419c86b486db0ccc13e840b103a0f4422884930e6e015a18fc05906d90776149831e8123024414f412d8f1a0774096845684031a5c100444b8d5218ca100c6890b721c1a096c44b025a08021edc4d50c2907861b48480831f07840c7821887b30f641ed44c586d2202a21cc19308721312374c1e504761f92039c39100e50bb605e83950e72084a039c2ed0efe1ba403942e386d20b8c3c245cd8b9a1542045c1e70116083a42ac1411165021e23e808690631ad432b83eb0d7d150e20284110c31058e23885428117022c0b14751829a0fba1d8c2c3058a0ec2265c5990da2132c0ac43b187621d44150481583ca08f43ba4461848e025a1ebc335065a1ad2180c30107ae11aa20fc461083d1fee2b9844281bf003406f47cf80aa0fe23cbc14503e5130641785d886ef11f43e741ff80c2052c0f9405786661f141bb80568063166401840eb8b321b4407680eb0e7207fa240c2e3098103ee0e280fa830f12040c341b5828606d2201c1e510290f16202879684eb11b41e240fb880603ea089c473106103f613a811281ef03f407b470182861c0238bc4810e2d1ed61a08898859f11f416742b188da0ac20e9c47303a5010612180408e83048c3a041b784821ed20b0c1b702c11f3e24086c6885310a421387ce830b10640a081850ff604920fdc1410f7d015e199827d081607ec1e8805702251c6e09788328443051438d416383ce08341118221091a058c43c4851804e05da419c40b1065213613e84930b2214ac2ac81fa822f057c08b8005017106ae2c8852b0ab2) (ReplayFast.packedGroup 6 0x185404386bd00da006204fc2410cf900660f8822903e604bc013868b0d36051431681c50cfa08d412180090bf20fec27084e709de155c45687570386068c0d3817101aa034c0c68019013d0fee013808f0aa205cc10a814d0e0a195a1d9c33905220bbc22b846703c6079432b800900f212240dd43a7845208b43f3862c8377195c13981d7037605343dd822909261d0c1d34087810e0ce414883b304e60a4c0d681cd08060bec23581e30e8e0fea17dc14b05f5100e1398423076d0fee0d6829306720a440dd43b385de021c22b828d0766050442a81850cae053433e874d080a002412682748767021c19c86150766102433e81e30c2a1ecc40785f90c5a08c41fb4087810e19f416682890806106430a83b303c61ecc40785f90c5a08c41fd4403859a1c9c24583b308b221f430a43fb87fa106430a83f7838a1db2043c2cd0332021a1fac1370ed50fce2af876a83ff078c0ff43f1831e0ee21f0c02f016d097e22d84690db2048c12f85d48343068422143db84ca011c040820a87a30b6c26443cd810201221b6c27d081616ec345869b06660db41e883cd08a216443e2852b06d2015a1b6c33304fa0a1c2dd869b0d160db411486450aba147c2fc833304fa102c1ed802705460b6c2fc83db0aaa1b44345869b1006232c0f8865703ca160c00443cd89220de42fc876b025e1914401878a86db217c1b642af8c72128c32240c788fa031a07cc5330da603e2043c47b06720bac04382af011109fe175827f08d50ee611583b8879306b414983dc876f122416a4197838a110a08bc36f081609f40cb8451022d00d625c803481170f8404543b387c220c20b1c16300690e4e3b9803483730f840dc41b587c206d2111c3e1044505b60b6803486c7159401a433b8e2e00d2183c3e10d0904f609e803485db19dc01a42dd87c21a520c3c18700690ace159803485330a6401a42d58f7200d2167c72500690b3621a8034837706ec01a407780ee00d215dc7c70069057e0af803482bb057401a4293882600d213fc47f006909ce23c803484cf105401a425d882e00d20f5c3fb006907861fa803483bb0fcc01a41d787ee00d20e6c3f1006906de1e68034835b0f2401a41a587c2106a0ccc3e10525065e197845e81a30344052416f804e1eda0b3c7cf0545059611b826c82570ff4245412585ba0724224410d8b2a1242084c36f092902b636c80ad0e31041608583750b0a03f62c6871c806b00d432440db80f6075c0cc80db035903de175833b060500d601a86808063094c018404580ea04140504035808a00d41208631048617f411a866f03d6196c126852f0d7e0f04395872e808b1ae401a82410c6208d433781eb0cb6076c12185fd04521a3c2df86a5049a156c1e0858b0a02166417682190366084c250819301860e2c27686c7078216542a785910a560dd435185bf008a1ac419783b3021a033c1c9404585ce21ec1fe8699109e1862021c24d03b6124c39685250b1602f405f80c30a020e6c0c784b2806b011401a81970d8603dc358805903d6196c29786bf0216010c0978147028218c430c81c5042a1d842728178808700d436181f703de119c00883dd034a00d436180f70a5e1afc3588197008a07ac0b280430d8d03de0a580c4806b03dc31886c7079e011401a824903d6196c34785bf0d4a128c35f80c10bfa14dc09784d50c3219340e287d9086e10c407e81090cde08b439684f1109e0aec2c44109806a03dc31886c709461afc1e781eb0492011406085fd09aa193430c81c501fa1a943ec8431086e14dc097868f0b7e07943d881f10d6201540e6884306de1ce413f859d0b12128207ec04b05ba09743c1822d0cdd03de3638045006a09240f5868f0b7e14d406686b100b207341bc86a509461afc4648843021615242ce827f0e1a20e40b7881281b3042406c40cd828a0312022c5df008a00d43e6863103be186436384a30d7e099c06687790d6103360f5806503ee001407b8540808b20243614035806a1b0c02288090bbd01163638849006a1b0c0cb81250d6207ac021883b02ca19bc0f28770808707ac32d81850c3208542b7403582ce177c01a804300f616d42fe80450c621afc060c2310ad101160b385df024a1ac401a804300f617f402c85b50d7e03040f58139036e0bc443b81ef0cde117423481dc808701140fb8167006a010c0668846808b04fc0604043808a010c07e812a82cf077c060c0c10c62059c3e685de82cf1b1c060863102ce14d20e6c3311091059e30c81eb0cb6085404781250d6200d406681670b6a1d7c35f4167806a010c02282cf0255030606086bf01fb0b3c36340c18c3203042ef8137079e193409286b1006a040c35185bf06de0cc424885910b2a14ac2ac88250a9e096c166827f06c603f2060c035024a1ac430c811d0bfa049c35f81c503d6030432d4125806a07ac32d87bb0c3201b40fb81f102960514234863100260c140e28167042a04920b3c1030cb60734273875702ce04920e6c6c30c3215440138125824a177a0b3c619004e085419080a500f21ae419c86c6824b0d1c3634035806a01b40fb81f10296004c23486c3060e0c141b083b70d7e1b1c351868f0b7e0d1c25685de818b01b40fb403584da07ac35880350d86065c06286190ee207342338167024a069620c86c6832f1b0c0a58536818b)))) (q (q (q (ReplayFast.packedGroup 6 0xfb2026c2350ccd00fe2cc8501045a04dc0e2840d109e21843aa82cb103605c415e886708a6114402687eb01da1c7c01f82a7058a0dac24d8354858b02fc06182a483ab06b400683de8253120c0ea4119823204a402442c385ee0a42159c0650f8602e4003878e855b14440954039842a2082010c03900410aa601c83a6812700e404942278072089a153c03907710a9601c86ca80af00e402b42a18072118a110c0390cd5084601c84ac840300e417a41ed807210ba01fc039007d07a601c87f6838700e438341bb8072143a0dac0390969054e01c84c2829f00e42bc412b80720ab2046c039096100f601c87868077136c282403980721a4c16382c303760dbc19788be80731a9c0dd803904e611ec0f44039837600e401d803d0ba60884046812b04221832095c6970ba60b1c16281bb06521a9c159831300f2194431e81c310aa100434f408d858e0b1401c81bb00761a5c19486a7007a174c159831304420b0c1508027012a18343f781c3036a151a01ec1bb00761a5c19480390d4e18f416382c505860d1c03286ff07fa00f416f87990c4e1e7201ec065068e02343e1884080771a9c31e81bb05d60ce401d83350ba6027c0328305000e02e4135867480771a9c19c82eb0c7a06ec16282c30076019437f80f7060a0ff41b0827711421ff201dc6a7067200e42e9803b0c1a07b4393815280771a9c19c8039004e04ac16282c304420a8201cc6a70c7a0aa415382a5007a00ec01c814f0452027c2e9846d0592080419c82990c1a009c1bd84710ca10dee0dd86a70c7a027c2e9833505520a9c152803d007600e416381e30e4e1dd41fe85f102160ec2164c63d08ee194403682b8829f1a9c15482a7054a00f401d80390592053c236829306f611bc34b437b85ce1a9a164c2c905860dea0ddc1bb0d4d0ece1758744836b11cc16382c503690e9e11583f0825b11c42654093812604b21d0c40b10990e7e20286ee873b1aa4249416f881205ba018c471006103ae23880ea83db07b412e404388da010a11fc46f047d093e19a824e870f11c4406434b87420d2a1c2c3a107390e0e1d0839e80130eec00441298252002208cc11900110dfe1bf800886fb0df40044127824e002219bc33700110cfe19f800886db0ed40044349870600221a2c38700110d0e1c28008867b0d14004430d8692002217bc33d00110b561a18008824304840044221858e0b241104211858a16020e1c1c300120844349833105a908460e1825d04e60b1c162879505ce1a5c1eb82b3062601bc03c865102ba084423381d685671b9c15942d5838600241b787fd0a8e16643f642b38b3e1fb2131c4a3001106ee0dd80088443145c2cc849c83db0b2416282c307fa106434f83bf0ac107a6417869683871a9c0ddc4a30ce906d629986d3061a114416282c907cd06a60e682d508420b3a0b1c24d02c5069e0f1824103e1068e036822081571b640ad80ab0e3104d62c8852b0ab204c613e82f708a213fa091c06503e5002632280090d81046e1bb84bc81ab08b400d4021826205dc01084b080ff048c4224019859a0b640b640098032176c03f87f1025e00642ed807f00c2052c0a281f10d7a18b40f28009045a00642ed807f0346027e032834703e207dc23487c280ff00642ed809f02360184420845d08ce08a406a86bd026a185420881a707ee01fa0d3c2cd05b20d8a09ac671036a1064016877d052200d40d481cc81ab00642ed809f00c2210406a867d048209ac3168135017200b430a40d5881600642ed822906420d1c356827d0be60de42fc82430cf9027e11480190bb604bc0a586bd013e035415981a390661ab206ac0d502961af430a81450c5a04d60e28657081608a42dd868b0d36124c25388610f06162c11a824308a60f0c16d8501001217e412683b881ab00642ed809f02961af40f481ed025e08a4002867d106601dc09187a90d59027e0a582290fba1af203fc09f0c59010e20381c508661f6200cc0190d5a19f403f86bd00860b3419080d5046a090c00485f9103e09dc0a583c881ab01fc35e80430526198403f814b0d79010e021867d0866101c06a822904821f4431640d58086101c219807f1056195c10a8821003e079438981f10fe6200c0e2823110cd034e00787be80ff006403f40438032010c03f86bc808700643568615008619f414c832109ae17e40a083c904ee0a1a021c67d0c2a034c35e841902821b8c02186650e61010e00c86ad0cfa1b8c120862d09ae17e40a0874d001208bc2dd868b0cae021c02140d380321ab433e861509ae17e402c8379077e0ccc13e82f90a5a1b3c27f408786f2233418f407f8d5a0db433e401b86f21d4a00cc019010e1af400d80fb01a5006e219867d08da16ec34d86150f7608a411a824109ba124c26680090c5a071c0df858b026a1b4c2cc83ef0b3620343ef801b01e201fa00cc01901a718b40368145013e07da00cc0d30532185401380870d7a071400c846903c607944378657001201b41b08215074e22b427085508033034c139848b07fa0a6403681f30f860bac35a83d70031034e04386bd05de0ce422b82910766034c06a87bb00da19f41148263046a07cc2058393001204bc32b80f500f20ef40dd40d584e6021c35e8615081e0ecc19c82ef08ae0c8400c40d387660ce41778457064209cc1fe825d0033) (ReplayFast.packedGroup 6 0x7c07f83610922164c2ca853f0a9e11043d0856d093606f401f83af046e235207fc2eb0606227c17882770e2a00fc0e5816481ef03dc1c1838506ae0eca07bc11501fe0e3203ec2490c6a191c31d85af0c72098c238840b022e0b5c32081530532180c01286430e5e0ca41c8859d0b4622fc37885570a760dcc1b2843102e201f41524025822e190431d85af004a167436b849106c20dd407b805f0bcd009616b840b093e128421b838b071e0e5443d828b004a1124390827b06e612442c8851b0ab22362012c4a1072a0e3c2ba85770dae146c2488373074600943f4415384ae1c2c2b9847b05d61e22038c78d02a50086219840702aa11d40e280430886094c12a85730afa1b442748071004105ee034816281ab17fc13185e70bf617fc0bd80c5100a031411484930b161664369817d049209342f481e308fa03520bec0ad0e5e097417385f6818b05a4062417b8bf6045c2fa40c5904e03120b5c2eb0275056e13782ad050104ee19b829482670cd42f0411980061972089c2db089103ce083825501e5044609f81ee82030dd439140fd85d60cdc18140f380ea03ac1ca80f281f3127424f8255073503561c98751041901fe0db825080971d3400f403f8c3a18cc025835100fe187c01f80d50bca201407c836106de18a4408806b102a1d240ba86210dd618aa07cc61d00960d4406a880501f218bc248858b0da6179403f861f007e18942d684d50c020ac410840f98bca04cc30e40d581aa00fc07c804a81ab012c1ba84908167101c26340af8332223a054c2770791020607f838480ff18740f1807f045220a203fc62300fe18a404087b30c39026e0d682cd0f2a0edc0e6842105120b3a040c04b007e15a42f2407f80960dbc24a85950a9e1874025803f022e20dc3ff862e807f18cc01f807f0c52171c31980810c5e02163998018810301fc08b862880ff171c31983470c46098c30e809f045220141358375092616542a782b3023e0bac31540638de6164a025c633007f098c3114033845a124c2c585970b2213cc2ac803e805700cc0ed8062802b20b406240038c360204325802b025e050436284cd0c96186c01581390c661a0c001815b002a04640428229045a02ca015c6830c36000c32581e3029a020403f85e10202007c07e802b0ee20354362402b81fa078c01586bb0136012c45986b308da17043488241048618cc2ff805906f21b7c2c585970b2614042cc84d901ae0ccc1d6881f05c611542288279036610e40e1402b91661acc19382e1005608a412180ae805722cc35981f7010e205a00ac64b0c36000c04080150d7600ac45986b301520c8a015c6bb029a04bc0a081d30d890056080801f0c96186c341808108da000c0a6807f0bc220b40f1809b11661acc07e836f092a16542a785910a56162c2cc86d30a020cc402585c10d2200ac0c8801507fa015440b87850db620d422a8451056e06cc3de83e88203192c0f18683046a1eb207ec229045e205c0fb40158b2214ac2cb84d906621e2c2ff80590216005207cc10b06ea03f2077c54f0e3903561d48492816f1e9c12d84b3069d02ce1368259003d02be1d685fe8007000c32540ad8d921072001c82d03c6186c0428181000607ca055c333003502a611487be810b192c0408405037a02040f187ad04521db2040c6830c3604f43628081010a22cc3254085905a192a040c07f0bc21acc199861b010218cc164801f0c9608b41d0805500b217fc38d878a81030ddc0ae808104c221d4325408182ba04ea03fc61b005e1a0a02dc0c3017a070a023c3230bed00be02d8047010a1c6401786d9061d011e054807f00b6050c36286bb0102011c097817f034a1be40a681d2815302a40bf830d105e016c09f8642815301fc02d817f015e02b4093825f015202ac23e829d0f8620bc35581170d6d02ae05780ad0156049a057c00500b502b6174805a815702dc35d407f80fe00be02d817b005e0984105407f8e321b64058800f00b5018e0c782a680b702ac057815b00fe016c13180ac80b702ac057814d02b601fc03186d90166016c05bc82f02fd016e0bf86bb00b611f4131829d0bee1adc1ba83e4816702141f0809a80ff1b6403f83cd016502be1ed8186815702ac1308265005e06040c4820909121d04056c0610c9502ae056806302fe1d8c05b814d015601bc04080af0642011c0c483fd09120c1c35d828d01f2162c331826c8157018c3b180ab02fe083c23e882f0d7502ae056832102fe0c3419f833d05ba1aec359828d080a10cc15e8527015602dc0a6815b022601bc06a8055005a02c206ac6b305c20bcc1bc81110bfd02de1ed820b015e0602055c17f049209841328275005e05aa031c02d01aa06040c480ab040e081413680b70162122407780630d6503be02a8229094a0cfc02d86bb0e9e17fa06ac047022a00b404080b101de1174080817d08ce018c02d801107ba078c19081cf03ce05fc31b86470c3a19042f383ff01a905fe0ae833b02fe061e016818082ff0cec0c3817f05d9061e09f818704ba192a187c00f01610ba600780b880fb0ba403e830e809b013433c42f58c0e178c40a861085bf0b7c0d5c23503550b7e436865e859718d4020c0410bd10b260ae811a83bb0a4c0d681dc858f11a4044409b890609843d2809a858b0d940e142bd88661b4c188874b0c7e)) (q (ReplayFast.packedGroup 6 0x4b406680db03dd04b6079801101ee0f240128067011e0154233845d07ba12240cc82c706de0b0446482e10a9220dc2fb4105807e03cc03385f501ee009433c80c90e26041400f40f381e6032407fc0f703ed03ce07b802500d200fc33c81f701b708a406d8202816f148c05b40a78e3a219405340d783ca03fc0f7403f81ae032401f40d786a20092066c0c903dd02de07b81f480ef085403c8570804b009402fc147003d00960798055042e098c03486730b66017c327847d10fe22042f680770dbe0de42c585970b221b4c2cc84d90a56156406b831f0cf60bdc39383fd026219fc166829d08da1f7c3048025066602da03bc26300da19e202fc26301e6017c03b8679019a158c24940778dbe019c2f6405f84c607e40c0824d03b611c4034858b0b221b442cc851b0efe092c0fe849f0fd6166c03b867b029a10b417b81dd02fe0a6433f86790c1209f402f40f384c6061c0c4864f049a05f4079814f0e0607cc2b185ed08d20564096417d81ee098c0c381890c9e18244108273049a07cc0fb84690452036c0ac85ed025b19e436f83790b1605f417b812c830f061c0c4c0f71081061e1318181836201a20acc84105aa0c0c1b6836104c603342b1817d063201bc24c82630b161b440ac864e82ff05ac327417d84c62104034867b0c9e076c126877f115a13da066c2d501b603341a1806b08d20c2400981f4819b0d0c03582d5060500fe066803e8293052401f417b834e00fa0b3c7cd007d05960d1803e82af06741ce4151833a1cda0a7c461007d051e374803e828b1f0401f413d8ede00fa09cc8b1007d047e407803e822b06743e4410f833a10aa083c427007d00de01b803e820706bc01f40ff847600fa07bc145007d03ce09c803e81b7091c01f40c9848200fa063c235101102be0e381128147051c01f40a18462147204ac01f05be161a048c079064e028a046c24d045a0eaa03dc1db049a08b40ac87ab043501de23d867a80eb04dc20781c50acd001e2e481170bba050420c866104d206243998007079101ce08b85dc80d3014c2e7403d8046192a014c1db049a0862012c3c702a20f8a011c63904c6008c2e480290e160d04012803d0c820bac39e403d8e6600a601185c900e60d1c3208019022e191a011c0230c820dbc24886d7004619041b78029007a180c08b86470922162c20c85490aea047c321847b04ae06b40bd813d0c6900f60118641022e191c01e828b0e6605b201ec36f08ca1602014c01f0046190403480950c6a01dc301841105ae18ec014807b0e6a15340508839029d00a6011864106de007c03480950c6a024403b8603082200a431d85af038a07240e080a100ea089c04685090a2608cc24a858b0b22146c2c0828f086600f204ac0770c0618e401485e70472008c320806908fa096425e80c9029a045c323807b037a0714136803f0852036a03dc36f0822009c0bb88c909c101de31c80290bce08e406380230c82045c323836f0c7201a419a82d70c7616bc31a847101fe124445f80750b1616442c98595071e166428d853f0a9e095c41c870902da040c04a828b01ee0a6a014c0230c820cd416b8371065620d2011c02300ee18d2011c0290c8601a403c802280ef00a432183910e161e4c14882d70c7218ec2d780730912045417f82fd0512191c006840b04220dd437885e7085a07840ae815f0c0601ec03e80e280530cd416b833905d600a4166819908da10cc43d838b05ca1c3a039c2cd0051008e31d85af0046145c290851b0b3203cc25d854b049e01dc321807310ba047c129843106e60b1203bc0230a2e11ec19c8029059a0a7405a860280470cd4047847103f218ec2d780230b02180c05782990672190c0398391047e095403b85330dce043c2a3859f023e21741b983650e3d02be057870a8047023c0fc828b020e180c011888f0e15008e238863b0b5e0a6412e83390c8601cc1c8825502ca008c32381ad0e8d008e16b833508160844151802303d9045613981570c8e102c08a416584e60a2c13b8297022a191c0abc1ad0351054e21081cc822b09cc16b863b0b5e0844378836106ea10b42f3819b0399041e16b8335011e11c40fc863b0b5e05a4208888f0c861c2c039839106c6095432382110dda07b2050c01f0c7218ec2d78333055e045c16b86470142179c11c80ff85ae0dbc1998471092222fc2c585970b22164c2ca8395071e166425d851b0a5614fc2a7824f04ae1c740b681030516037c07bc2790e3e127c3ad844481bf0ccc30787648143042c02c883510ca0282049c36f0921024631d85af0125020e13e87c50922114429e859080fb0b5c1148569109e091201ec15508ea1b4436986e50dba0f1c01e4077896e22a202fc02708160ccc0ca83d1054500a61578647004a172431d85af022e19040a9821106c201a416b840b0532180c013802900be041c08781ed07661e4a02fc027066a0b5c45485530a9612ec28d8167014d00a61b0833507160e4432183a505d621ec112889f051601bc13b8090804b191c01282af022e190416b835102a61ed43218329072222fc1b083750bce047402f84af017200a403b4025855e191c08b864105ae01f41a881530532180c07b80250c860ca41c888bf06c20dd42f3811d02ae017c24780df0611009631a8471022e190416b840b004a0bac112824d0106) (ReplayFast.packedGroup 6 0x39c3b0400f8c720004034804f04e6003c1148057052606b404181090b22146c0458141006a1df415f810f0842073414580988117020c0078229000204242c9853f01de1822041c057009e031416640578cfe003c03480010ce616cc04181ab02ae16442958559066609f427f84c508a2015a041c67f00d20ccc1bc8082801f022c069808b001e01a4045804f013a097414c81ef0642019c0f2865f0e0219fc13e881e813b000404e867f02a201a40a38609000204541f9409d8116013c00883c8811707dc03482b9028e0004097813f0c1204540a583f30cfd01c612680ac809f0664034805300e2022c327804f0cfe22ac04e85550ab214cc2c881d10cf605b424982290221013e03884190282013c330408b80e2022c04e867f03f6013e114804f0925027645585550ab21b4c2bb856b04ae1f52045c47d053a19fc45585550da615ac094867a80e301c4304806f01160bdc33d828d00d2000408a8433080a0ccc0be87fa811702e400040718c1201bc23e8001022a014c304840503321db402186f504521a24124838b044621ac045406f80d2000408a84330332193c0a3815507d608f433d84df09c6166405a857700de224c17b87e1062d013e03480010b2614fc2c8852b0b16166436986730b6610cc3e9846d0b361f7c30480f1083205040c28333080a0e7c0a6844107d2013c0df830b078e01c204cc33305ae0c742a48709013218e40a0809d079102661998099007a0a6c0a080a8807f037401f40e181c200fa0c4c345007d061e1bf803e806f00dc01f406780ce00fa08ec11d007d0606121803e80bb017401f417f871200fa02dc22b00b504ee238813a80430854010417d88de0af20b5c47102d503e623880f8803708c400d4171890e0eda06dc29301b505be2068196816711b4059416d88ba0b1a0b3c21502dd03ae12a80ea82b3000440b41078796041a0a9c27303b9053e0f1839282930004098414783621a0a0a1c82d03ed04e600c86c481b3104406f402b83b600ac06c82a882631a0c064816681c7038c01f412d804e1782092c14b0e99048e3d9803e820f041c0a44121845a007a086c065067a15fa066c381007d027e1a48282810b05741bb870480b70864109818d00b501ae035803e805f186c04f801f003217140428611000200bc2d5860b045a10742c585970a02136406681ef0f7e07dc0ec860500aa0934033818f007e0de4153802b01b10336000809f003e08b40428611025e052c4198616813f00bc2c3800f0e250216017800105de027c2e28085042e0bd430480c104c5021600f80010c1200bc131806d03ee07c415c84690c0a004c04683050672184a017c6090c36090c01f822904c615a42e28019803200bc011808f019a01a200cc02f00320c841a0830d010a1adc16b839106de22fa05cc1c5021a024a00cc0190171031e131867e8173098c05c4019805e031c00c82990b7a1a3437d8617024210dc19782d706de124445f85910b260e541c8838f0a3614fc39081250fe9048616b836f10b21242063c733005f00bc190834706820c3433c879f05ae0e4445f8375007e031c30880230486077a063c02f061a0c841a383410f3e20bc00c839105ae22fc1ba803f0d5e1a1c2db8023000201740198094805f00bc05cc0530c7100be1318351017200bc00f80230002031c24282350d5e00fc0ef83750eee18442c981c5081a14fc3d0402f81721a1c2db8351004600040178611038a00cc35782cd1012090c08683c1007d00be00081df005e0a641218655086600fc1c383750e561dda05cc3510046027c032812104d602e423480050245048604f826b0565043620384330b2614fc16b8446820b0d0c01f40f38b2614fc077c1c50fc5037e16b88ce81af048401f40d5838a03541e0409b845e124a01fc03f0bfd01f60da8544808f01b4255402d80c200b405c403f80fa17ec02382cd018a008c000803f0bc6071404d85f5012603562c9853f0fc5026e149827301350316161816c808f011c0118001007e178c0e286f507160e442fb81990e6621ec2fa407d8bda008c03e85c3000200fc2f185ef0b52098c08b80330bea0b7c04f407d807e178c0118001026e10340e2807d02f2138c2bb87a1008d01f601f85e3081a008c10a85ed0596098c0f1807d0f59011e13185ec807f17b4131803f01aa17ec08b85f500460b7c062403f8bda098c0a180df0bea011c01f85eb01ae008a06fc41902860b9c3ca81b901b709cc0d682cd076e054c15d404782860dbc02384950ce216442ca85c305ae146c295854f0e3a1ccc0b683c9051609dc06f40d785be1c4a066c11704c502ae036814908ce04f2051c24d003d01ce11880aa807f08b4012c023000300fc012800100e60334327867903c621fc06d81ef0bda028c294867e819b01cc01f8001004a033432a84d10bea042c1ba80ef021903360398001004a033416580f301ae04b2079c0250146045c32c40cd81ee04e2039c0cd007e000401285cb0bae01a40f1811f00e5033603080f28003017c0ed80cd03f203cc01f8025002203dc03380610b86175c2d385d1045e1b7c2c585910a0216642ac80690d3a093400382190366086c2cd88070b8a02fc1e48001082205c42ee40cd819a009408b8104819b07e408280cd01ee03cc01286690cfe0324389812d9076007a066c0f7004a))) (q (q (ReplayFast.packedGroup 6 0x212c0044033801206b4022400b8d0601a401e80330cba0854177800b0452032411a801f0ad201d428a86bb00da197407e83610eee04ec2c5400b8066002c0368009004e197410a803b046207140358179025e07d40f2801f051201d4037879080d7138427386d70eae1ddc1b0808301fa1aea01dc009027a02ac3b4837d0895002e32e821502160dd404f865d011e009c01d8231001500ee004808f0266051400f82d7045e14e2005c1c50822002c09982d7025e233c2c7809503e900ce0048181006601ac32e82150076041406b80fd01c21aec05d807900f6007c0f287ca807700ec32e84710066104404782ef038a01cc090801f049a1f64218802705ae04cc467858f06ca0dcc0ad407380660714035841103ca07d4097800a80670024035813d020e1da4050803280d300240d6861b008b099c3a3403b879e0022019c0cd0569004e145821d00760a7a004c0330011003600c84a480130034029800904c61aca004c0090036004c0298009007a09140ac80fe8027014c13185e100b20de400981350921005e3fc8017006201140e1400d80a6002401e8001001a01cc034865c80eb09340ed8215004e0cb403c80770efe13dc27e85030eae086c06780a480e701b40bd4069801201fc0008069042a01cc00f81db049a026c2c586d102d61dfc35d407380120592038c1c90225003600480c901ae0032034c00900a6015e01e80518002024a026c0e9095d01261ac804780ae0c52019c009004b0094252401b829200f2004c0530012098c009801b081a014c019803d05ae213c11880410026006c20682d7109e08c4114803d03c6019c0f84033803600f404e80130036103401e805305ae045c019884f0bae08c400240338026085403a401b8012014c131803d005e0024029801b003202642c985950a7e153c01982d704ae0a6419083390102172c08080408067004c01e8009003602642c9853f0b22156400c802f03f2134c148840b05ae095c220827304ba10b40e683bd08ce011c1e9401b807a00bc00480530026102c16b81170b6e006c32a847d03c600cc12e814f02ba099409f81828067004c219846d016a0e5c42d86f10b3206fc0e3822d072a0a842cd401b8026045c2db868705ae102c01e802f00a6006c01985d704220d941b980b9045a1cb43c1885b072a071c38f4033801200f4017801b0532004c08b81df06821e7c046804c803700f40178053002b01c405c400980a6004c34885c100120054019801f007a08d405840158026002403485c10d22014c08c8471007a00540568229046a124c00f858b0b2209340ed85010b3215642928219031e201c07680bf01861204110850b033e0f52004c0690b821a4402980130d66045c01e801b01f604dc0e283f5006620cc2aa855d0ab2007c11482310b32147c2c8857701ae2004248856d02de1f6c1b0836905a20b6c38f812b03760394289800900e6197408d825902be09b440b804900a2038a039c47103d21282004c01307160e6400486bb051e0c8419f812d0329006e00986b3007a045c03480530c36031c00d8073064a178435d81270059031e01e8053015b060405640b580260ffc21985550ae6162c05a40b9803e02de09f874c816b10f40d08492805b0cfc016405d80ba01ac2eb40b180da161a056c81702850286035817f050a02da04fc055014d002e2f082150acd00160c0811d00ba161c0fb8005001602c4071803f06ba1d6204ac27706c2148a049c0c90029020e03c809f065a034203fc00102921782009c0130c8d00de01b80e28027004c362400d80d6041400680b6802719fc131807f0c2e19fc00080830302024c03581f103ee0254009822d0a460d8406c40938d5e01fc30b800101e6024a041c00100fe035430b407f80fe031c00081390bba025c060806680ff19fc0c08229018e15a400c85dc80df0cdc35d406988161b12006c00d01c5016e126805a80a71a0c007c639001e19e403786090cda020c037860905320004007867900d20a74245867f07fa0efc029846903ca1a2403685b080a701bc304808300a601a414e867f001e19e4269867b05321eb411483c480d301bc304800f0cf2014c269867b00d2051c3278083053201fc33f8185029a146203fc06f08ba1eb411480830c120f1414c406f80d2000433985b300de09cc23e80210c9d01be000807f00de03ec33f406f80fe003c33c80a100d601bc054c14b1081028603f840700020454118876c80ff104403f409f865a1e6a03fc0a900fe027c33f8293035a000408a806901de009c16b83350afa163c274827709ea05e204fc0a9000204540348083001e19e401380a080ff01a401380a9015a193c000811502d2020c0078679014219fc14981ad08e20d8c14882eb013e01fc32f8163049a137c3ec8177085a05340a9407f801e19e417581ad0106079403f827f0fae0d6c20f40a18aa204dc2708557119202841ea836100d60fe2056c001022a01a4041872703c60a4c3d6867f0452124c01385cc8153000408a816900d2020c00786790ce616cc0a382cd03c619fc0a887ad004e08a428e84e102e6053410680f5006609241de865f0402087c13f867a813310741e08098813b03bc2ba86d70142107404cc06b0129022e27c80ee810b108c21d4083801e19e41a882d48103078c042405781020c6a027c333004e) (ReplayFast.packedGroup 5 0xc417803d03320004049845d08d2015c1a580890d75004e01e81810066019c0fb401188fa21ec175833905ce011c024835f009a01ba007c00304621f4c30d80150231002e0108002800f113c001c003001e000c139807500f2122c00b800300ea09cc008848b0136002c000801300460dc400082310ad2001c045802e804703042eb401785b207340b8842100e5004e0018011001e000c03a8181006601da008c02300071a0c01e8011010600d400f803d0022078c04980130462002c359837900061a442e085e100b20ccc0e2841109260eb414388c90e7e213c43382e30b16113413c859d05b61c7c28080ec8027060441540118cba11c4341800b0d661a442e0803d0056186c00880090292007c09081db049a00141bc8411038a107429287810b1602f4061859909010046015861b007a002c359865d00f2178410a803b002e004c07b8095002201941bc82770061004e00f824d03b60484022872d06a61492008c03d0d06060425280d70056186c00b841100161acc2f08333004e00ec00f865d00f203dc04a808f00ca040c13b818b02c200dc0c48011056a00b401f842508ba02ec00981ea806f060406b8036802f00ac30d865d0bc2002c35986910b8212941a680170cba00ac30d85e1042a00ec1a68045007a1a0c25280d7030212940c38037902e00da022c411003e09340ed86910b8204840e2841d109e1494433858b05a60b6c07584310b321cea018c41100b20ccc013821505f2149c298852d006212ec26d804f01221fe4329403b8d0600d6004803c805b01e40fa801100c9005e208833300b20de410a84710922021c14388c90b1609e426785750b3a00c40358016805700f434184a500f201ec022803500d20afc01d80c9021e108401585e1024e00b403082910e060732015c5c10d22197401e8683016e007c126807b007603240b480ad00161acc1bc822f092e162c280859709b20164015406b855610c4403807101f2095403e405580aa01b201dc06b012d00d60228034801701e4005802300ea09cc01d872703c602343ca808508d500ee03a879501320114040400b801600ec01e408586ee01e40eb81cd02be0212004c1250011026e06280088133036c004409588960022049c11f0011023e0ea8008811b0bec004408383fe0022040c363001101ee1338008806b00d40044079835a002203bc661001101d6149800880e70f64004406f86020022036c145001101ae380800880d30f74004406587be0022022c141001100ee004806d015100ce0a580088017014c004803d00161784019814b021900ce01e800b00fe178401980650c3600ec06a81808077)) (q (ReplayFast.packedGroup 3 0x1e0018005007a001c03f803900bd001e001803d00860934025400580060014000803d005e02dc131801f0cba170434881db045e001c20285a50b3a168428386d70a7e00a436f83670d6601440c980af00b50016000803d04c602b2000c003002a1024000800506ea006c11880de800b00f4002800180060054204800b06ea0b5c0008231119d0006001800b06ea005401e800100fe197408582150072029c02a801e8017000c00a840908da00f4219882f004a03bc39985730da6010413880b3003a022c00583610bc217642eb805d02e90056001801500260dd400b801a802b000c0098375002a005e0318776802b) (q (ReplayFast.packedGroup 2 0x4a001c00d000612940008199000e00442608005007a00040f180c10125001e0018005007a00040f180930e66008a002c003007a0004091818105721ccc2464001800600f40028001003204c4004865d0146010a000c0010196000c00284070866000401e8007025e03dc0e284430afa13a40b382630bc1) (ReplayFast.packedGroup 0 0x14c0018263007a00040f18093001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  intro h26 h32 h36 h54 h56 h58 h60 h62 h63 h66 h92 h100 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1365,(R u36 Z2650 36),Z3980⟩,⟨Z525,(R Z1737 u2 2),(R u121 Z3040 121),(R Z4074 u32 32)⟩,⟨(R u71 Z751 71),(R Z2164 u122 122),Z3589,(R u71 Z751 71)⟩,⟨(R Z1017 u92 92),Z2362,Z3835,(R Z1017 u92 92)⟩⟩,⟨⟨Z158,Z1494,(R u101 Z2729 101),Z4001⟩,⟨Z569,(R u36 Z1843 36),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4121⟩,⟨Z800,Z2223,Z3660,Z800⟩,⟨Z1087,Z2435,Z3884,Z1087⟩⟩,⟨⟨(R u71 Z320 71),Z1537,(R (R u56 (R Z2880 u54 54) 56) u64 64),(R Z4025 u26 26)⟩,⟨Z606,Z1958,Z3382,(R Z4150 u60 60)⟩,⟨Z905,Z2259,Z3739,Z905⟩,⟨(R u56 Z1189 56),(R u57 Z2493 57),(R Z3933 u60 60),(R u56 Z1189 56)⟩⟩,⟨⟨(R u66 Z480 66),Z1585,(R u121 Z2940 121),Z4051⟩,⟨Z701,(R u57 Z2067 57),Z3509,Z701⟩,⟨(R (R Z964 u67 67) u81 81),Z2329,Z3784,(R (R Z964 u67 67) u81 81)⟩,⟨(R u57 Z1253 57),Z2594,(R Z3957 u60 60),(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1384,(R u36 Z2657 36),(R Z3984 u32 32)⟩,⟨(R (R Z540 u67 67) u73 73),(R u66 Z1758 66),(R u128 Z3095 128),Z4087⟩,⟨Z769,(R Z2169 u122 122),Z3602,Z769⟩,⟨(R Z1022 u92 92),Z2373,Z3868,(R Z1022 u92 92)⟩⟩,⟨⟨(R u66 Z178 66),Z1500,Z2798,Z4008⟩,⟨Z573,(R u37 Z1880 37),Z3319,(R Z4127 u60 60)⟩,⟨Z804,(R u36 Z2228 36),Z3708,Z804⟩,⟨Z1117,Z2450,Z3897,Z1117⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1553,(R (R u56 (R Z2885 u54 54) 56) u64 64),(R Z4029 u26 26)⟩,⟨Z635,(R u37 (R u7 Z1974 7) 37),Z3390,Z635⟩,⟨(R u66 Z909 66),Z2268,Z3759,(R u66 Z909 66)⟩,⟨(R u56 Z1201 56),(R u121 Z2516 121),(R Z3942 u26 26),(R u56 Z1201 56)⟩⟩,⟨⟨(R u66 Z484 66),(R u128 Z1647 128),(R u121 Z2944 121),Z4057⟩,⟨(R u7 Z714 7),(R u57 Z2080 57),Z3515,(R u7 Z714 7)⟩,⟨Z970,(R u62 Z2335 62),Z3791,Z970⟩,⟨Z1319,Z2616,Z3963,Z1319⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z1391 u92 92),(R u56 (R u36 Z2666 36) 56),Z3990⟩,⟨Z547,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64),(R Z4097 u60 60)⟩,⟨Z785,Z2194,Z3635,Z785⟩,⟨Z1030,(R u63 Z2388 63),Z3876,Z1030⟩⟩,⟨⟨Z247,(R u62 Z1520 62),(R u63 (R u56 Z2808 56) 63),Z4012⟩,⟨(R Z593 u92 92),(R u101 Z1895 101),Z3325,Z4135⟩,⟨Z865,Z2236,Z3715,Z865⟩,⟨(R u7 Z1137 7),(R Z2460 u64 64),Z3907,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z363 71),(R u63 Z1569 63),(R u57 Z2926 57),Z4039⟩,⟨Z665,Z2011,Z3434,Z665⟩,⟨Z921,(R u37 Z2281 37),Z3763,Z921⟩,⟨Z1220,(R (R Z2562 u54 54) u58 58),Z3946,Z1220⟩⟩,⟨⟨Z496,(R u37 (R u1 Z1672 1) 37),(R u63 (R u57 Z3012 57) 63),(R Z4062 u60 60)⟩,⟨(R u7 Z725 7),(R Z2138 u58 58),Z3531,(R u7 Z725 7)⟩,⟨Z992,Z2342,Z3823,Z992⟩,⟨(R (R Z1337 u92 92) u122 122),Z2641,Z3969,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1469 u61 61),Z2688,Z3994⟩,⟨Z557,(R u36 Z1839 36),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64),Z4117⟩,⟨Z794,Z2219,Z3653,Z794⟩,⟨Z1051,(R u63 Z2401 63),Z3880,Z1051⟩⟩,⟨⟨(R u7 Z306 7),Z1529,(R u63 Z2817 63),(R (R Z4019 u26 26) u32 32)⟩,⟨(R Z598 u92 92),(R u37 Z1907 37),Z3337,Z4142⟩,⟨Z901,Z2252,Z3721,Z901⟩,⟨(R u71 Z1172 71),(R u128 Z2477 128),Z3923,(R u71 Z1172 71)⟩⟩,⟨⟨Z453,Z1580,(R u121 Z2936 121),Z4044⟩,⟨Z678,(R u36 Z2029 36),Z3458,Z678⟩,⟨Z938,(R u101 Z2307 101),Z3778,Z938⟩,⟨Z1235,(R Z2588 u122 122),Z3952,Z1235⟩⟩,⟨⟨Z503,(R u36 Z1723 36),(R u121 Z3027 121),(R Z4070 u32 32)⟩,⟨(R u71 Z742 71),(R Z2143 u58 58),Z3575,(R u71 Z742 71)⟩,⟨Z996,(R u62 Z2348 62),Z3829,Z996⟩,⟨Z1341,Z2645,Z3973,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1367,Z2651,(R Z3981 u26 26)⟩,⟨Z526,Z1755,(R u121 Z3041 121),(R (R Z4076 u32 32) u60 60)⟩,⟨Z758,(R Z2166 u122 122),Z3591,Z758⟩,⟨(R Z1018 u92 92),Z2366,Z3854,(R Z1018 u92 92)⟩⟩,⟨⟨(R u36 Z159 36),Z1495,(R u101 Z2740 101),(R Z4002 u32 32)⟩,⟨Z570,(R u36 Z1844 36),(R u128 Z3309 128),Z4122⟩,⟨Z801,Z2224,Z3663,Z801⟩,⟨(R Z1098 u54 54),Z2436,Z3885,(R Z1098 u54 54)⟩⟩,⟨⟨(R u71 Z321 71),Z1538,(R (R u56 (R Z2881 u54 54) 56) u64 64),(R Z4026 u26 26)⟩,⟨Z609,(R u37 (R u7 Z1962 7) 37),Z3384,Z4153⟩,⟨(R u66 Z906 66),Z2261,Z3756,(R u66 Z906 66)⟩,⟨Z1194,(R u57 Z2497 57),Z3939,Z1194⟩⟩,⟨⟨(R u66 Z481 66),(R u128 Z1636 128),(R u121 Z2941 121),Z4054⟩,⟨Z704,(R u57 Z2070 57),Z3510,Z704⟩,⟨(R (R Z966 u67 67) u81 81),Z2330,Z3786,(R (R Z966 u67 67) u81 81)⟩,⟨(R u121 Z1265 121),Z2606,Z3960,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z1388 u92 92),(R u56 (R u36 Z2659 36) 56),Z3985⟩,⟨(R (R Z541 u67 67) u73 73),Z1765,(R (R Z3102 u92 92) u122 122),Z4089⟩,⟨Z771,Z2170,Z3610,Z771⟩,⟨Z1023,Z2382,Z3873,Z1023⟩⟩,⟨⟨(R u66 Z179 66),Z1508,(R (R Z2803 u120 120) u126 126),Z4009⟩,⟨Z577,(R u37 Z1885 37),Z3321,Z4132⟩,⟨Z806,Z2230,Z3710,Z806⟩,⟨Z1123,(R Z2456 u64 64),Z3899,Z1123⟩⟩,⟨⟨Z334,Z1565,(R u57 Z2920 57),(R (R Z4031 u26 26) u60 60)⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 (R u71 Z1997 71) 101),Z3427,(R (R Z651 u69 69) u73 73)⟩,⟨(R u66 Z910 66),(R Z2275 u100 100),Z3760,(R u66 Z910 66)⟩,⟨Z1210,(R u121 Z2519 121),Z3943,Z1210⟩⟩,⟨⟨Z485,(R u128 Z1648 128),(R (R u121 Z2945 121) u122 122),Z4058⟩,⟨(R u7 Z716 7),(R u121 Z2093 121),Z3519,(R u7 Z716 7)⟩,⟨Z971,(R u62 Z2339 62),Z3792,Z971⟩,⟨Z1322,Z2618,Z3964,Z1322⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z1392 u92 92),Z2675,Z3991⟩,⟨Z549,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64),Z4114⟩,⟨Z787,Z2195,Z3645,Z787⟩,⟨Z1032,Z2389,Z3877,Z1032⟩⟩,⟨⟨Z261,(R (R Z1521 u26 26) u32 32),(R u63 (R u56 Z2811 56) 63),(R Z4014 u60 60)⟩,⟨(R Z595 u92 92),(R u101 Z1896 101),Z3327,(R Z4137 u60 60)⟩,⟨Z868,(R u36 Z2238 36),Z3716,Z868⟩,⟨(R u7 Z1145 7),(R Z2461 u64 64),(R Z3909 u32 32),(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u63 Z1571 63),(R u57 Z2927 57),Z4040⟩,⟨Z667,(R u56 (R u36 Z2023 36) 56),Z3436,Z667⟩,⟨Z922,(R u37 Z2291 37),Z3764,Z922⟩,⟨Z1222,(R (R Z2563 u54 54) u58 58),Z3949,Z1222⟩⟩,⟨⟨Z497,(R u37 (R u1 Z1677 1) 37),(R u57 Z3013 57),(R Z4065 u32 32)⟩,⟨Z728,(R Z2140 u58 58),Z3534,Z728⟩,⟨Z993,(R u62 Z2343 62),Z3826,Z993⟩,⟨(R (R Z1338 u92 92) u122 122),Z2642,Z3970,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1470 u61 61),(R (R Z2694 u100 100) u120 120),(R Z3996 u60 60)⟩,⟨Z558,(R u36 Z1840 36),(R u63 Z3231 63),Z4118⟩,⟨Z795,Z2220,Z3654,Z795⟩,⟨(R (R Z1072 u69 69) u81 81),Z2404,Z3881,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z315 7),Z1531,(R (R Z2856 u120 120) u127 127),(R Z4020 u26 26)⟩,⟨Z599,(R u37 Z1909 37),Z3339,(R Z4144 u60 60)⟩,⟨(R u66 Z902 66),Z2253,Z3722,(R u66 Z902 66)⟩,⟨(R u71 Z1174 71),Z2483,Z3925,(R u71 Z1174 71)⟩⟩,⟨⟨(R u66 Z477 66),Z1581,(R u121 Z2937 121),Z4045⟩,⟨Z680,(R u56 (R u36 Z2030 36) 56),Z3467,Z680⟩,⟨Z948,(R u101 Z2310 101),Z3780,Z948⟩,⟨(R u57 Z1248 57),(R Z2589 u122 122),Z3953,(R u57 Z1248 57)⟩⟩,⟨⟨Z505,(R u36 Z1724 36),(R u121 Z3028 121),(R Z4071 u32 32)⟩,⟨(R u71 Z745 71),Z2145,Z3577,(R u71 Z745 71)⟩,⟨Z999,(R u62 Z2349 62),Z3830,Z999⟩,⟨Z1346,Z2646,Z3974,Z1346⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1378,(R u56 (R u36 Z2653 36) 56),Z3982⟩,⟨Z529,(R u66 Z1756 66),(R u128 Z3083 128),Z4082⟩,⟨Z759,(R Z2167 u122 122),Z3594,Z759⟩,⟨(R Z1020 u92 92),Z2368,Z3861,(R Z1020 u92 92)⟩⟩,⟨⟨(R u36 Z160 36),Z1496,(R u101 Z2742 101),Z4003⟩,⟨Z571,(R u37 Z1873 37),(R u128 (R (R (R Z3311 u120 120) u126 126) u127 127) 128),Z4123⟩,⟨Z802,(R u36 Z2225 36),Z3665,Z802⟩,⟨(R Z1099 u54 54),Z2439,Z3886,(R Z1099 u54 54)⟩⟩,⟨⟨(R u71 Z330 71),Z1540,(R (R u56 (R Z2883 u54 54) 56) u64 64),(R Z4027 u26 26)⟩,⟨Z618,(R u37 (R u7 Z1971 7) 37),Z3385,(R Z4155 u60 60)⟩,⟨(R u66 Z907 66),Z2262,Z3757,(R u66 Z907 66)⟩,⟨(R u56 Z1195 56),(R u57 Z2499 57),Z3940,(R u56 Z1195 56)⟩⟩,⟨⟨Z482,(R u128 Z1641 128),(R u121 Z2942 121),Z4055⟩,⟨Z705,(R u57 Z2074 57),Z3512,Z705⟩,⟨(R (R Z967 u67 67) u81 81),(R u62 Z2332 62),Z3787,(R (R Z967 u67 67) u81 81)⟩,⟨(R u121 Z1268 121),Z2613,Z3961,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z1389 u92 92),(R u56 Z2660 56),Z3988⟩,⟨(R (R Z545 u67 67) u73 73),(R u36 Z1773 36),(R u121 Z3149 121),Z4091⟩,⟨Z773,Z2191,Z3613,Z773⟩,⟨Z1025,Z2383,Z3874,Z1025⟩⟩,⟨⟨(R u66 Z181 66),(R u62 Z1509 62),Z2806,Z4010⟩,⟨Z579,(R u37 (R Z1888 u5 5) 37),Z3322,Z4133⟩,⟨(R u1 Z827 1),(R u36 Z2232 36),Z3712,(R u1 Z827 1)⟩,⟨Z1126,(R Z2458 u64 64),Z3901,Z1126⟩⟩,⟨⟨(R u7 Z338 7),(R u63 Z1566 63),(R u57 Z2921 57),Z4034⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),Z3432,Z652⟩,⟨Z917,Z2276,Z3761,Z917⟩,⟨Z1213,(R u121 Z2525 121),Z3944,Z1213⟩⟩,⟨⟨(R u66 Z486 66),(R Z1653 u92 92),(R u63 (R u57 Z3010 57) 63),Z4059⟩,⟨(R u7 Z720 7),(R u121 Z2102 121),Z3524,(R u7 Z720 7)⟩,⟨Z981,Z2340,Z3801,Z981⟩,⟨Z1331,Z2619,(R Z3965 u32 32),Z1331⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z1402,Z2677,Z3992⟩,⟨Z551,(R u36 Z1819 36),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4115⟩,⟨Z790,Z2217,Z3651,Z790⟩,⟨(R Z1046 u5 5),(R u63 Z2392 63),Z3878,(R Z1046 u5 5)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1527,(R u56 Z2813 56),(R Z4017 u26 26)⟩,⟨(R Z596 u92 92),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3328,Z4140⟩,⟨Z871,(R u36 Z2241 36),Z3718,Z871⟩,⟨(R u71 Z1161 71),(R u128 Z2464 128),Z3918,(R u71 Z1161 71)⟩⟩,⟨⟨Z440,(R u63 Z1572 63),(R u57 Z2928 57),Z4041⟩,⟨Z670,(R u56 Z2025 56),Z3437,Z670⟩,⟨Z926,(R Z2299 u61 61),Z3775,Z926⟩,⟨Z1225,(R (R Z2567 u54 54) u58 58),Z3950,Z1225⟩⟩,⟨⟨Z499,(R u37 (R u1 Z1678 1) 37),(R u57 Z3014 57),(R Z4068 u32 32)⟩,⟨(R u71 Z736 71),(R Z2141 u58 58),Z3572,(R u71 Z736 71)⟩,⟨Z994,(R u62 Z2345 62),Z3827,Z994⟩,⟨(R Z1339 u122 122),Z2643,Z3971,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1473 u61 61),(R (R Z2696 u100 100) u120 120),(R Z3999 u26 26)⟩,⟨Z560,(R u36 Z1841 36),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4119⟩,⟨Z796,Z2221,Z3656,Z796⟩,⟨Z1076,(R Z2432 u127 127),Z3882,Z1076⟩⟩,⟨⟨(R u7 Z316 7),Z1532,(R u56 Z2866 56),(R Z4023 u26 26)⟩,⟨Z602,(R u37 Z1912 37),Z3372,Z4147⟩,⟨Z903,Z2255,Z3724,Z903⟩,⟨Z1182,Z2488,Z3927,Z1182⟩⟩,⟨⟨Z478,Z1582,(R u121 Z2938 121),(R Z4047 u60 60)⟩,⟨Z699,(R u56 Z2031 56),Z3501,Z699⟩,⟨Z952,(R u101 Z2311 101),Z3782,Z952⟩,⟨(R u57 Z1250 57),(R Z2591 u122 122),Z3954,(R u57 Z1250 57)⟩⟩,⟨⟨Z509,(R u36 Z1726 36),(R u121 Z3029 121),(R Z4072 u32 32)⟩,⟨(R u71 Z748 71),Z2154,Z3578,(R u71 Z748 71)⟩,⟨Z1003,Z2356,Z3832,Z1003⟩,⟨Z1363,Z2647,Z3975,Z1363⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1381,(R u56 Z2654 56),Z3983⟩,⟨Z538,(R u66 Z1757 66),(R u128 Z3084 128),Z4085⟩,⟨Z765,(R Z2168 u122 122),Z3596,Z765⟩,⟨(R Z1021 u92 92),Z2370,Z3866,(R Z1021 u92 92)⟩⟩,⟨⟨(R u36 Z161 36),Z1497,Z2786,Z4007⟩,⟨Z572,(R u37 Z1879 37),(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128),(R Z4126 u60 60)⟩,⟨Z803,Z2227,Z3707,Z803⟩,⟨(R Z1102 u54 54),Z2444,Z3895,(R Z1102 u54 54)⟩⟩,⟨⟨(R u71 Z332 71),Z1543,(R (R u56 Z2884 56) u64 64),(R Z4028 u26 26)⟩,⟨Z628,(R u37 (R u7 Z1973 7) 37),Z3386,(R Z4159 u60 60)⟩,⟨Z908,Z2265,Z3758,Z908⟩,⟨(R u56 Z1198 56),(R u57 Z2503 57),Z3941,(R u56 Z1198 56)⟩⟩,⟨⟨(R u66 Z483 66),(R u128 Z1642 128),(R u121 Z2943 121),Z4056⟩,⟨(R u7 Z710 7),(R u57 Z2076 57),Z3514,(R u7 Z710 7)⟩,⟨(R (R Z969 u67 67) u81 81),Z2333,Z3789,(R (R Z969 u67 67) u81 81)⟩,⟨(R u121 Z1274 121),Z2615,(R Z3962 u26 26),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z1390 u92 92),(R u36 Z2663 36),Z3989⟩,⟨Z546,Z1791,(R u121 Z3150 121),Z4093⟩,⟨Z776,Z2193,Z3620,Z776⟩,⟨Z1028,(R u63 Z2385 63),Z3875,Z1028⟩⟩,⟨⟨Z184,(R u62 Z1510 62),(R u56 Z2807 56),Z4011⟩,⟨Z581,(R u101 Z1889 101),Z3323,Z4134⟩,⟨Z864,(R u36 Z2234 36),Z3713,Z864⟩,⟨Z1127,(R Z2459 u64 64),(R Z3903 u26 26),Z1127⟩⟩,⟨⟨(R u7 Z344 7),(R u63 Z1568 63),(R u57 Z2922 57),(R Z4035 u32 32)⟩,⟨Z653,(R u101 (R u71 Z2000 71) 101),Z3433,Z653⟩,⟨Z919,(R u37 Z2278 37),Z3762,Z919⟩,⟨Z1219,Z2541,(R Z3945 u32 32),Z1219⟩⟩,⟨⟨Z493,(R u37 (R u1 Z1666 1) 37),(R u63 (R u57 Z3011 57) 63),Z4060⟩,⟨(R u7 Z722 7),Z2117,Z3528,(R u7 Z722 7)⟩,⟨Z982,(R u62 Z2341 62),Z3806,Z982⟩,⟨(R (R Z1336 u92 92) u122 122),Z2630,Z3966,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1447,Z2682,Z3993⟩,⟨Z552,(R u36 Z1821 36),(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62),Z4116⟩,⟨Z791,Z2218,Z3652,Z791⟩,⟨(R Z1049 u5 5),(R u63 Z2394 63),Z3879,(R Z1049 u5 5)⟩⟩,⟨⟨(R u66 Z290 66),Z1528,(R u63 (R u56 Z2815 56) 63),(R Z4018 u26 26)⟩,⟨(R Z597 u92 92),(R u37 Z1906 37),Z3333,Z4141⟩,⟨Z877,Z2250,Z3719,Z877⟩,⟨(R u71 Z1167 71),(R u128 Z2473 128),Z3921,(R u71 Z1167 71)⟩⟩,⟨⟨Z444,(R Z1574 u32 32),(R (R (R u57 Z2929 57) u58 58) u61 61),Z4043⟩,⟨Z675,(R u56 (R u36 Z2028 36) 56),Z3439,Z675⟩,⟨Z932,(R u101 Z2304 101),Z3776,Z932⟩,⟨(R Z1231 u120 120),Z2570,Z3951,(R Z1231 u120 120)⟩⟩,⟨⟨Z500,Z1712,(R u57 Z3015 57),(R Z4069 u32 32)⟩,⟨(R u71 Z739 71),(R Z2142 u58 58),Z3574,(R u71 Z739 71)⟩,⟨Z995,(R u62 Z2346 62),Z3828,Z995⟩,⟨(R (R Z1340 u92 92) u122 122),Z2644,Z3972,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z141,Z1477,(R (R Z2722 u54 54) u61 61),Z4000⟩,⟨Z568,(R u36 Z1842 36),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4120⟩,⟨Z798,Z2222,Z3658,Z798⟩,⟨Z1077,(R Z2433 u127 127),Z3883,Z1077⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1534,(R u56 Z2869 56),(R Z4024 u26 26)⟩,⟨Z605,(R u101 Z1937 101),Z3373,Z4148⟩,⟨(R u66 Z904 66),Z2256,Z3733,(R u66 Z904 66)⟩,⟨(R u56 Z1186 56),(R u57 Z2490 57),Z3929,(R u56 Z1186 56)⟩⟩,⟨⟨Z479,Z1584,(R u121 Z2939 121),(R Z4050 u32 32)⟩,⟨Z700,Z2064,Z3508,Z700⟩,⟨Z961,(R u101 Z2316 101),Z3783,Z961⟩,⟨(R u57 Z1251 57),(R Z2592 u122 122),Z3955,(R u57 Z1251 57)⟩⟩,⟨⟨Z515,Z1729,(R u121 Z3039 121),(R Z4073 u32 32)⟩,⟨(R u71 Z749 71),Z2158,Z3579,(R u71 Z749 71)⟩,⟨Z1012,Z2359,Z3833,Z1012⟩,⟨Z1364,(R u56 Z2648 56),(R Z3977 u60 60),Z1364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
