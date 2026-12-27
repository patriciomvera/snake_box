import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2480439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886007872) (lf 57349) (lf 57349)) (lf 125905692565667) (lf 114912455614601) (lf 16175145161)) (node (node (lf 918820095555379332) (lf 100067101294636) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707655931444491223180) (lf 8265082710607389065360) (lf 16175177905)) (node (node (lf 1237015) (lf 13893107776) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 16846119067) (lf 69827176415294)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 1581121) (lf 15101321437) (lf 3326247))) (node (node (node (lf 873787397950718084) (lf 15301640199) (lf 873787397950718084) (lf 873787397950718084)) (lf 10846928735012479320070) (lf 1679555) (lf 1941613)) (node (node (lf 2214731789) (lf 100067638165556) (lf 2214731789) (lf 2214731789)) (lf 16040468655) (lf 8043744303020015894674) (lf 2056419)) (node (node (lf 118209782210711) (lf 14362894422) (lf 118209782210711) (lf 118209782210711)) (lf 1107989974220062870) (lf 51132995575837) (lf 16175079617)) (node (node (lf 53330676293657) (lf 139654889193596) (lf 53330676293657) (lf 53330676293657)) (lf 680003) (lf 1876069) (lf 3227975))) (node (node (node (lf 73735) (lf 10201096216) (lf 73735) (lf 73735)) (lf 96768164659336) (lf 3984911095072614285324) (lf 139104396091621)) (node (node (lf 7674638256168252833928) (lf 12214288438) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16174686381) (lf 119311441649815) (lf 8389615707)) (node (node (lf 10805780617) (lf 123158724870216) (lf 10805780617) (lf 10805780617)) (lf 139100905906333) (lf 121510330736797) (lf 3178761)) (node (lf 8264866511433774596240) (lf 97926681079912863791333380) (lf 1044961022799544484) (lf 3195229))) (node (node (node (lf 110511187370117) (lf 10469457948) (lf 110511187370117) (lf 110511187370117)) (lf 128654538793122) (lf 1695943) (lf 61030076833839)) (node (node (lf 14295474323) (lf 1597498) (lf 14295474323) (lf 14295474323)) (lf 12282405043) (lf 1008925627905638600) (lf 8389607532)) (node (node (lf 50579682598924) (lf 1966287) (lf 50579682598924) (lf 50579682598924)) (lf 69823216705583) (lf 123710025195735) (lf 3326231)) (node (lf 15235080355) (lf 98531217785703672605851654) (lf 9076870068535266164902) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 1597575) (lf 286739) (lf 286739)) (lf 15369347237) (lf 8560262142083443769540) (lf 7315742763)) (node (node (lf 385055) (lf 13087637548) (lf 385055) (lf 385055)) (lf 3288719403) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 47832447000599) (lf 125357211287616) (lf 47832447000599) (lf 47832447000599)) (lf 34088551759894) (lf 68725987057755) (lf 17114587327)) (node (node (lf 1318945) (lf 16107962464) (lf 1318945) (lf 1318945)) (lf 35738289045536) (lf 6913040483) (lf 3178801))) (node (node (node (lf 2483134469) (lf 1966087) (lf 2483134469) (lf 2483134469)) (lf 15503515811) (lf 1925327) (lf 68726792429645)) (node (node (lf 3288473609) (lf 13087703092) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 6174711890) (lf 1859763)) (node (node (lf 17593863946248) (lf 15302418532) (lf 17593863946248) (lf 17593863946248)) (lf 549473243359428634) (lf 105181121531399715726917660) (lf 139654084690112)) (node (lf 88521357631641) (lf 1728707) (lf 59930430971941) (lf 3244363))) (node (node (node (lf 1122439) (lf 13892780056) (lf 1122439) (lf 1122439)) (lf 127555161342088) (lf 14027432077) (lf 139104396091565)) (node (node (lf 5570224147) (lf 12214460470) (lf 5570224147) (lf 5570224147)) (lf 16174817457) (lf 9076770979996205891734) (lf 8523833403)) (node (node (lf 32437673631771) (lf 138551887888456) (lf 32437673631771) (lf 32437673631771)) (lf 1564735) (lf 1826911) (lf 3326217)) (node (lf 3422855203) (lf 125908377215173) (lf 61029808365607) (lf 3162463))) (node (node (node (lf 13490069641) (lf 109961632350236) (lf 13490069641) (lf 13490069641)) (lf 59926403964965) (lf 53331750395977) (lf 13503584176538449985582)) (node (node (lf 14295474329) (lf 14227767354) (lf 14295474329) (lf 14295474329)) (lf 12282388627) (lf 6241869907) (lf 16980599021)) (node (node (lf 2214846491) (lf 17047347326) (lf 2214846491) (lf 2214846491)) (lf 96111964126363120197550110) (lf 140202699612375) (lf 3326235)) (node (lf 55528357404707) (lf 8486430125394151096454) (lf 57731273498697) (lf 10201653272)))) (node (node (node (node (lf 1204357) (lf 1105999) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 8560262142083443769480) (lf 4501501009324950700074)) (node (node (lf 1302673) (lf 116559775957036) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 6107586579) (lf 811091)) (node (node (lf 84023517546408279781031942) (lf 139650862661696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 100617327796375) (lf 68725718605853) (lf 17114833121)) (node (node (lf 53330676293663) (lf 16107995236) (lf 53330676293663) (lf 53330676293663)) (lf 12953575613) (lf 6913024035) (lf 3211583))) (node (node (node (lf 11074084997) (lf 17046683655) (lf 11074084997) (lf 11074084997)) (lf 127005875298467) (lf 1053962173398220994) (lf 13429720636300764741676)) (node (node (lf 5436219409) (lf 116560312827956) (lf 5436219409) (lf 5436219409)) (lf 35737416622125) (lf 14564368581) (lf 17114783959)) (node (node (lf 17593863946248) (lf 1966275) (lf 17593863946248) (lf 17593863946248)) (lf 106115557138589) (lf 139103053766869) (lf 3195139)) (node (lf 123708011454623) (lf 55530505183301) (lf 468429893160960036) (lf 3178833))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (lf 58827026571307) (lf 15906480269) (lf 130307497500845)) (node (node (lf 1269907) (lf 123157516910646) (lf 1269907) (lf 1269907)) (lf 3959857203) (lf 119311441764553) (lf 16980599019)) (node (node (lf 10404369013426501156891) (lf 14362992726) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 69823350956091) (lf 69825498701911) (lf 3211535)) (node (lf 3422904355) (lf 125908377182341) (lf 468430992672604198) (lf 3342687))) (node (node (node (lf 24740957888517) (lf 117658213859356) (lf 24740957888517) (lf 24740957888517)) (lf 59926403915789) (lf 12396644407632502292496) (lf 140203773485287)) (node (node (lf 12147990661) (lf 15435874362) (lf 12147990661) (lf 12147990661)) (lf 434226) (lf 8255168603) (lf 16980484285)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 106115691372703) (lf 9371950412022486253726) (lf 3178789)) (node (lf 55528357404677) (lf 40136939708425) (lf 128108608659657) (lf 11543830572)))) (node (node (node (node (lf 1335431) (lf 14362001415) (lf 1335431) (lf 1335431)) (lf 8412526040113556504708) (lf 876611) (lf 15906726059)) (node (node (lf 1433735) (lf 126455380754476) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 14295916691) (lf 2056439)) (node (node (lf 118208171548823) (lf 1695939) (lf 118208171548823) (lf 118208171548823)) (lf 855784546461073558) (lf 68725987057741) (lf 17114603713)) (node (node (lf 53328528777233) (lf 138553901154406) (lf 53328528777233) (lf 53328528777233)) (lf 869299194305052832) (lf 15772475619) (lf 3178821))) (node (node (node (lf 1351813) (lf 98966247473176) (lf 1351813) (lf 1351813)) (lf 11208532105) (lf 7315529805) (lf 132507057873069)) (node (node (lf 14026940553) (lf 126455917625396) (lf 14026940553) (lf 14026940553)) (lf 12953460911) (lf 51682885648454) (lf 16577650871)) (node (node (lf 14563877015) (lf 17047249022) (lf 14563877015) (lf 14563877015)) (lf 139101174472861) (lf 139103322218709) (lf 3285391)) (node (lf 106113677893777) (lf 55531042086981) (lf 125909316706469) (lf 3227987))) (node (node (node (lf 9739988966106397196292) (lf 139648178307096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736881380318609451) (lf 647239) (lf 9298240007368015970476)) (node (node (lf 10537345171) (lf 138550679928886) (lf 10537345171) (lf 10537345171)) (lf 3691405347) (lf 123709622493385) (lf 1144052860663447770)) (node (node (lf 1286173) (lf 15302516836) (lf 1286173) (lf 1286173)) (lf 69823350956079) (lf 69825364418591) (lf 3326223)) (node (lf 12013838499) (lf 8412670172895966150788) (lf 9076870068535266394310) (lf 3244399))) (node (node (node (lf 95117487743109) (lf 16107405340) (lf 95117487743109) (lf 95117487743109)) (lf 486415151055273996) (lf 123709085524113) (lf 9372022478413690945710)) (node (node (lf 810733705035399300) (lf 12885450816) (lf 810733705035399300) (lf 810733705035399300)) (lf 12685058227) (lf 14832853203) (lf 69827243663423)) (node (node (lf 6375596055) (lf 123159664394326) (lf 6375596055) (lf 6375596055)) (lf 140200551833775) (lf 53332622934096) (lf 3211559)) (node (lf 11611185315) (lf 468414498119122952) (lf 15638257865) (lf 12214919222))))) (node (node (node (node (node (lf 155653) (lf 548871) (lf 155653) (lf 155653)) (lf 125906229436579) (lf 128107668906183) (lf 1080992019110461640)) (node (node (lf 918828892453707908) (lf 11543199788) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488486540) (lf 8855446076609906966672) (lf 132507057660081)) (node (node (lf 30238247673875) (lf 116561118134336) (lf 30238247673875) (lf 30238247673875)) (lf 34088551858214) (lf 9224371956933029675162) (lf 69826371108926)) (node (node (lf 12819095703) (lf 139652339056726) (lf 12819095703) (lf 12819095703)) (lf 35738356162593) (lf 15101272273) (lf 3195179))) (node (node (node (lf 1089541) (lf 15301927012) (lf 1089541) (lf 1089541)) (lf 10847144907794593103878) (lf 1794253) (lf 68726792478821)) (node (node (lf 3288473613) (lf 12080070708) (lf 3288473613) (lf 3288473613)) (lf 11745452199) (lf 1744981) (lf 2056403)) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9076653868811560468630) (lf 68725718556701) (lf 139654890127584)) (node (lf 53330676293649) (lf 811075) (lf 59930162520133) (lf 3342663))) (node (node (node (lf 188423) (lf 13087473688) (lf 188423) (lf 188423)) (lf 127555161342116) (lf 14027432133) (lf 132507057823949)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 132504104607917) (lf 9076798002144061571270) (lf 8389615675)) (node (node (lf 14563942553) (lf 125357748158536) (lf 14563942553) (lf 14563942553)) (lf 864795044384964764) (lf 139103053717661) (lf 3211529)) (node (lf 8265006124671624773776) (lf 117111747322053) (lf 1062975421309026468) (lf 3244381))) (node (node (node (lf 13490004101) (lf 105563585773596) (lf 13490004101) (lf 13490004101)) (lf 1417261) (lf 1827023) (lf 69826438324271)) (node (node (lf 14295670931) (lf 13422362682) (lf 14295670931) (lf 14295670931)) (lf 12148170915) (lf 1008925627905638552) (lf 8389607516)) (node (node (lf 10805813389) (lf 16912449615) (lf 10805813389) (lf 10805813389)) (lf 69823216705567) (lf 140202833862875) (lf 3195163)) (node (lf 8338730055520019054755) (lf 98531217821735768159698950) (lf 9076870067985174806694) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 13422362631) (lf 548899) (lf 548899)) (lf 12148056197) (lf 7969930299079227113608) (lf 7449960547)) (node (node (lf 647215) (lf 109962706092076) (lf 647215) (lf 647215)) (lf 3288719399) (lf 5704933395) (lf 1007715)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 279253416822489110) (lf 53332555816989) (lf 140204578693311)) (node (node (lf 35736342749213) (lf 138553498501216) (lf 35736342749213) (lf 35736342749213)) (lf 35738289045536) (lf 7181475939) (lf 3244337))) (node (node (node (lf 4630814725) (lf 1966215) (lf 4630814725) (lf 4630814725)) (lf 12282355879) (lf 1794243) (lf 68726792429613)) (node (node (lf 5435957257) (lf 109963242962996) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 5704925252) (lf 1728691)) (node (node (lf 17593863946248) (lf 15435874371) (lf 17593863946248) (lf 17593863946248)) (lf 549471593488007194) (lf 105181121517887267174711324) (lf 138554573062336)) (node (lf 106113677910173) (lf 1859779) (lf 59930162274341) (lf 3260747))) (node (node (node (lf 1237127) (lf 116558433779736) (lf 1237127) (lf 1237127)) (lf 127555161325704) (lf 15906480325) (lf 132507057627309)) (node (node (lf 5570256915) (lf 13893025846) (lf 5570256915) (lf 5570256915)) (lf 16174686353) (lf 9076798002144061472918) (lf 8255266875)) (node (node (lf 32437539397651) (lf 139651399532616) (lf 32437539397651) (lf 32437539397651)) (lf 35738356244535) (lf 53332690034775) (lf 3178765)) (node (lf 2886000675) (lf 117111478853765) (lf 61029808136231) (lf 3211615))) (node (node (node (lf 13490135177) (lf 10469629980) (lf 13490135177) (lf 13490135177)) (lf 26941055082509) (lf 53331750395921) (lf 132507192090855)) (node (node (lf 12147957893) (lf 14362001466) (lf 12147957893) (lf 12147957893)) (lf 819754100241744018) (lf 8255152219) (lf 16980599005)) (node (node (lf 2214846487) (lf 117661971955796) (lf 2214846487) (lf 2214846487)) (lf 96114251527134608856825886) (lf 122610245099679) (lf 3178785)) (node (lf 55528894275619) (lf 8486466157489704943750) (lf 7047274569) (lf 10469212167)))) (node (node (node (node (lf 1335429) (lf 1695879) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 8560262142083443753096) (lf 16040960235)) (node (node (lf 1433745) (lf 117659287601196) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 102157552558725185994768402) (lf 811059)) (node (node (lf 100615582834835) (lf 13422362691) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 53332555767885) (lf 17114833089)) (node (node (lf 35736342732825) (lf 138553766936676) (lf 35736342732825) (lf 35736342732825)) (lf 12953575601) (lf 15504023779) (lf 3277119))) (node (node (node (lf 13221568645) (lf 17046757502) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 1679437) (lf 13429788191944845393964)) (node (node (lf 2951695242168969035784) (lf 117659824472116) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416605713) (lf 14832804037) (lf 17114783927)) (node (node (lf 2147688456) (lf 16912449603) (lf 2147688456) (lf 2147688456)) (lf 139101174472885) (lf 121510733455517) (lf 3227907)) (node (lf 88521223381137) (lf 55531042054213) (lf 486445941139210276) (lf 3211601))) (node (node (node (lf 13745036271621) (lf 126454038577176) (lf 13745036271621) (lf 13745036271621)) (lf 32438613270563) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 1728659) (lf 125356540198966) (lf 1728659) (lf 1728659)) (lf 3557187619) (lf 119311441764505) (lf 16980599003)) (node (node (lf 10404369013426501148690) (lf 15033172047) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356211759) (lf 53332690001951) (lf 3244303)) (node (lf 3615787041520735256611) (lf 7822338331541218279556) (lf 495453140528185382) (lf 3178861))) (node (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (lf 216197523944275980) (lf 132505178579145) (lf 140203773452463)) (node (node (lf 14295474309) (lf 1966138) (lf 14295474309) (lf 14295474309)) (lf 3557179428) (lf 6376087579) (lf 1139548160517701820)) (node (node (lf 4228112411) (lf 16107864148) (lf 4228112411) (lf 4228112411)) (lf 140200686117047) (lf 1843297) (lf 3227941)) (node (lf 55528894275589) (lf 44535120437257) (lf 15638257893) (lf 12080021511)))) (node (node (node (node (lf 1335443) (lf 14362402902) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 876635) (lf 16846282987)) (node (node (lf 1433759) (lf 16107536428) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 14698602707) (lf 2023651)) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220161190) (lf 53332555702301) (lf 16980517089)) (node (node (lf 53330676293661) (lf 139653412798566) (lf 53330676293661) (lf 53330676293661)) (lf 1597507) (lf 15504007331) (lf 3227973))) (node (node (node (lf 1613957) (lf 100065759117336) (lf 1613957) (lf 1613957)) (lf 15637733541) (lf 6241755205) (lf 139104127639781)) (node (node (lf 11879587985) (lf 16107601972) (lf 11879587985) (lf 11879587985)) (lf 16174686383) (lf 51682885648406) (lf 2056315)) (node (node (lf 88520954929289) (lf 13893173320) (lf 88520954929289) (lf 88520954929289)) (lf 103915996946589) (lf 123709890928797) (lf 3293443)) (node (lf 106113677861009) (lf 46734412128261) (lf 130307497435301) (lf 3277139))) (node (node (node (lf 9740205138888510980100) (lf 94568469331996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 10994736881380318601250) (lf 778319) (lf 9298226494919463764140)) (node (node (lf 12147957907) (lf 139650191573046) (lf 12147957907) (lf 12147957907)) (lf 3691405331) (lf 123709622493337) (lf 2072701)) (node (node (lf 51129505521691) (lf 15435874383) (lf 51129505521691) (lf 51129505521691)) (lf 69823350956063) (lf 105784551419033653416149022) (lf 3211543)) (node (lf 15235063971) (lf 1630279) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 103915728511147) (lf 132505178546321) (lf 16175194289)) (node (node (lf 954848893111255172) (lf 13087801408) (lf 954848893111255172) (lf 954848893111255172)) (lf 12685058213) (lf 14967070931) (lf 69826438225983)) (node (node (lf 6375858207) (lf 125358687682646) (lf 6375858207) (lf 6375858207)) (lf 140200551833759) (lf 53332622934048) (lf 3227943)) (node (lf 12148056227) (lf 468418346611163144) (lf 132506789388489) (lf 475143))))) (node (node (node (node (node (lf 286725) (lf 1597447) (lf 286725) (lf 286725)) (lf 12148121765) (lf 119310502125705) (lf 7449976939)) (node (node (lf 139271) (lf 105564659515436) (lf 139271) (lf 139271)) (lf 8707709976289488437388) (lf 1728595) (lf 16175145169)) (node (node (lf 30238650343447) (lf 117660629778496) (lf 30238650343447) (lf 30238650343447)) (lf 34088551858198) (lf 1810525) (lf 17114816751)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 4362584112) (lf 8302034753247350751392) (lf 3260715))) (node (node (node (lf 2483101701) (lf 15435874311) (lf 2483101701) (lf 2483101701)) (lf 11745419427) (lf 1925325) (lf 59930565189677)) (node (node (lf 5435957261) (lf 105565196386356) (lf 5435957261) (lf 5435957261)) (lf 12819226795) (lf 51132995625029) (lf 2056371)) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 549473243359494186) (lf 68725718491165) (lf 139654890127552)) (node (lf 87045020344130017658339344) (lf 1614019) (lf 59930162520101) (lf 3162443))) (node (node (node (lf 319495) (lf 109961363914776) (lf 319495) (lf 319495)) (lf 1044931881714614408) (lf 14832771277) (lf 132507057823917)) (node (node (lf 1812127763) (lf 12214362166) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 8191327264458147414166) (lf 8523833451)) (node (node (lf 14563877001) (lf 126457259802696) (lf 14563877001) (lf 14563877001)) (lf 1135012671898681516) (lf 139103053652125) (lf 3227913)) (node (lf 1335331) (lf 125907840344261) (lf 1062977070777794724) (lf 3277149))) (node (node (node (lf 10268844169) (lf 10469531676) (lf 10268844169) (lf 10268844169)) (lf 26941055131685) (lf 1958095) (lf 69826438291503)) (node (node (lf 10537345157) (lf 647226) (lf 10537345157) (lf 10537345157)) (lf 12148170899) (lf 1008925627771322520) (lf 68727664902236)) (node (node (lf 14832345229) (lf 16913129596) (lf 14832345229) (lf 14832345229)) (lf 69823216672815) (lf 140202833862871) (lf 3244315)) (node (lf 1351717) (lf 127008023060679) (lf 1908841) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422878792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369412773) (lf 8560226109437932765320) (lf 8255299691)) (node (node (lf 9961593105864873607174) (lf 11543371820) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 6107619411) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 16107700288) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642841255) (lf 68725718605909) (lf 9408965512754617893054)) (node (node (lf 35736342749209) (lf 139653010145376) (lf 35736342749209) (lf 35736342749209)) (lf 4362469408) (lf 6778806307) (lf 3260721))) (node (node (node (lf 306264566675865605) (lf 16912449543) (lf 306264566675865605) (lf 306264566675865605)) (lf 15503581351) (lf 1925315) (lf 59930162339885)) (node (node (lf 3288604689) (lf 12080242740) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 6174711876) (lf 1126035161941164210)) (node (node (lf 2147688470) (lf 15436636262) (lf 2147688470) (lf 2147688470)) (lf 4501284809600976371738) (lf 123709890978005) (lf 3162371)) (node (lf 106113677910169) (lf 1613893) (lf 486445941139456068) (lf 3293515))) (node (node (node (lf 1368199) (lf 117657945423896) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 13758931085) (lf 139104127590605)) (node (node (lf 369322658980085779) (lf 116560447045686) (lf 369322658980085779) (lf 369322658980085779)) (lf 1466419) (lf 9076798001593970114710) (lf 8255135803)) (node (node (lf 50031738724379) (lf 14227767375) (lf 50031738724379) (lf 50031738724379)) (lf 35738356244527) (lf 69825498701915) (lf 3195149)) (node (lf 3422871587) (lf 125907571875973) (lf 495453140528414790) (lf 3277151))) (node (node (node (lf 7379382255801213173892) (lf 13892812828) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59926672416805) (lf 53331750363153) (lf 140203907735783)) (node (node (lf 14295441541) (lf 15033172026) (lf 14295441541) (lf 14295441541)) (lf 1482805) (lf 6241869851) (lf 16980598973)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (lf 96114251522628260181950494) (lf 8265145767599913156766) (lf 3211553)) (node (lf 29140078338053) (lf 1646665) (lf 7047258185) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 14227767303) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 745549) (lf 15906726115)) (node (node (lf 1695889) (lf 123156845821996) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 14430150867) (lf 679987)) (node (node (lf 118207768879251) (lf 13423370312) (lf 118207768879251) (lf 118207768879251)) (lf 135802505322663) (lf 68725987057749) (lf 17114734817)) (node (node (lf 53328528777241) (lf 139653278580836) (lf 53328528777241) (lf 53328528777241)) (lf 12953575585) (lf 15772459235) (lf 3326271))) (node (node (node (lf 1155205) (lf 85772107743256) (lf 1155205) (lf 1155205)) (lf 8486322024707295297670) (lf 5436448837) (lf 132507057873125)) (node (node (lf 14026940557) (lf 123157382692916) (lf 14026940557) (lf 14026940557)) (lf 1369121227842879504) (lf 990910679573217476) (lf 16577781975)) (node (node (lf 10805780631) (lf 16913031292) (lf 10805780631) (lf 10805780631)) (lf 106115557073053) (lf 139103053766813) (lf 3252619)) (node (lf 106113677893785) (lf 46734143692805) (lf 130307766132963) (lf 3342673))) (node (node (node (lf 40133852209157) (lf 16107372568) (lf 40133852209157) (lf 40133852209157)) (lf 58827831877675) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 123709622509721) (lf 17114816747)) (node (node (lf 86871888846994) (lf 15034081376) (lf 86871888846994) (lf 86871888846994)) (lf 35738356211743) (lf 69825498701855) (lf 3260687)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 495452590436827174) (lf 3309933))) (node (node (node (lf 9887797112474236461060) (lf 125354795368476) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 486415151055323172) (lf 132506252353741) (lf 8855513644349823500462)) (node (node (lf 14295670941) (lf 16912449594) (lf 14295670941) (lf 14295670941)) (lf 3557179428) (lf 4501428942933745877018) (lf 2089087)) (node (node (lf 6375596059) (lf 138552693194836) (lf 6375596059) (lf 6375596059)) (lf 140200686117039) (lf 53332690051105) (lf 3309861)) (node (lf 10773132750418740527108) (lf 468418346611163204) (lf 132506789404873) (lf 12080701492)))) (node (node (node (node (lf 1597587) (lf 15033171975) (lf 1597587) (lf 1597587)) (lf 56628540137507) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 927837191354318982) (lf 138550008840236) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 14430134419) (lf 2023635)) (node (node (lf 100615985488019) (lf 14228676692) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220161174) (lf 68725987057693) (lf 16980517057)) (node (node (lf 35736342700049) (lf 16913399932) (lf 35736342700049) (lf 35736342700049)) (lf 565315) (lf 15772442787) (lf 3342661))) (node (node (node (lf 13221798021) (lf 10201022488) (lf 13221798021) (lf 13221798021)) (lf 15637815463) (lf 7315497029) (lf 130307900350637)) (node (node (lf 14027071633) (lf 138550545711156) (lf 14027071633) (lf 14027071633)) (lf 12953460909) (lf 47834259308566) (lf 8523849851)) (node (node (lf 119307817394327) (lf 116561655005256) (lf 119307817394327) (lf 119307817394327)) (lf 139100905971885) (lf 139103322218653) (lf 3326211)) (node (lf 123705863905425) (lf 55531042021381) (lf 1062977070778040516) (lf 3293523))) (node (node (node (lf 9731907717) (lf 98966515908636) (lf 9731907717) (lf 9731907717)) (lf 96218878664867) (lf 909391) (lf 1957999)) (node (node (lf 14295441555) (lf 12885426234) (lf 14295441555) (lf 14295441555)) (lf 3959840803) (lf 119311307448473) (lf 68727732019293)) (node (node (lf 17594132414476) (lf 15436734566) (lf 17594132414476) (lf 17594132414476)) (lf 34638576148511) (lf 105785658228184424664121374) (lf 3227927)) (node (lf 11476983971) (lf 56630687899719) (lf 8781695141208057757862) (lf 3309935))) (node (node (node (lf 95118293049477) (lf 139648446742556) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 132506252353681) (lf 16175177961)) (node (node (lf 954862087250788484) (lf 109964048269376) (lf 954862087250788484) (lf 954862087250788484)) (lf 103366241173668) (lf 16846151899) (lf 69827176546398)) (node (node (lf 3468267126628559306774) (lf 126458199326806) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1144019871287591070) (lf 53332622835744) (lf 3260711)) (node (lf 15369281699) (lf 468418346611146760) (lf 16175145189) (lf 1105978))))) (node (node (node (node (node (lf 548869) (lf 1105987) (lf 548869) (lf 548869)) (lf 11611185285) (lf 119311039013061) (lf 7315742819)) (node (node (lf 253969) (lf 11543273516) (lf 253969) (lf 253969)) (lf 1433647) (lf 5839167571) (lf 16175145137)) (node (node (lf 47830836387863) (lf 123158187999296) (lf 47830836387863) (lf 47830836387863)) (lf 30239925518358) (lf 53332555817045) (lf 17114718399)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (lf 4362584096) (lf 1859683) (lf 3326251))) (node (node (node (lf 4630585349) (lf 15436144742) (lf 4630585349) (lf 4630585349)) (lf 12282290339) (lf 1794255) (lf 68726792478765)) (node (node (lf 2214731785) (lf 12080144436) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 50583239802948) (lf 1859795)) (node (node (lf 1253401) (lf 15301640259) (lf 1253401) (lf 1253401)) (lf 549473243359494170) (lf 105180088500219139439820828) (lf 139654889996480)) (node (lf 87046200935750735069642768) (lf 1630403) (lf 59930430971973) (lf 3195211))) (node (node (node (lf 581639) (lf 10201194520) (lf 581639) (lf 581639)) (lf 127554490237064) (lf 15906513101) (lf 139104396091597)) (node (node (lf 3422740499) (lf 13087719478) (lf 3422740499) (lf 3422740499)) (lf 12953460881) (lf 9076798002144061571222) (lf 8523833435)) (node (node (lf 972865490711134344) (lf 16107765832) (lf 972865490711134344) (lf 972865490711134344)) (lf 1135012671898615964) (lf 8265136760400524181660) (lf 3293449)) (node (lf 2617548835) (lf 112713432342661) (lf 1892455) (lf 3342685))) (node (node (node (lf 110511187435657) (lf 13087506460) (lf 110511187435657) (lf 110511187435657)) (lf 59926672416811) (lf 1712209) (lf 13503516619794991923246)) (node (node (lf 12147990681) (lf 1695802) (lf 12147990681) (lf 12147990681)) (lf 12282388643) (lf 6376104027) (lf 8389492828)) (node (node (lf 8117414157133615939724) (lf 17046683727) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216672799) (lf 123710025162911) (lf 3277083)) (node (lf 29140078338083) (lf 7896134315035445444742) (lf 7047274597) (lf 10200743943)))) (node (node (node (node (lf 1106053) (lf 1695751) (lf 1106053) (lf 1106053)) (lf 15369281669) (lf 8560262138234951729288) (lf 7449960491)) (node (node (lf 1187975) (lf 13892943916) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 5839151123) (lf 1007667)) (node (node (lf 84023517438318590189256710) (lf 138551351017536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015642841239) (lf 51133398294557) (lf 17114833137)) (node (node (lf 53328528793625) (lf 126459138850916) (lf 53328528793625) (lf 53328528793625)) (lf 106115691421873) (lf 7181492323) (lf 3326257))) (node (node (node (lf 1122437) (lf 16912539772) (lf 1122437) (lf 1122437)) (lf 15503646887) (lf 1925339) (lf 68726792233005)) (node (node (lf 5436088337) (lf 13893009460) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 14295916741) (lf 17114783975)) (node (node (lf 1677901832) (lf 1966147) (lf 1677901832) (lf 1677901832)) (lf 106115557138605) (lf 139103322218715) (lf 3187075)) (node (lf 123705863954585) (lf 46734412161093) (lf 486445941139456036) (lf 3342667))) (node (node (node (lf 1630343) (lf 123155503644696) (lf 1630343) (lf 1630343)) (lf 32438747504683) (lf 14832738445) (lf 139104127590573)) (node (node (lf 1237139) (lf 117659958689846) (lf 1237139) (lf 1237139)) (lf 3691421747) (lf 123709622509781) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 14228774996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356244511) (lf 53332690034719) (lf 3162383)) (node (lf 6644097059) (lf 125908377247941) (lf 495453140528414758) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (lf 59926672416781) (lf 12396576851988690042896) (lf 132507192058031)) (node (node (lf 14295670937) (lf 15301640250) (lf 14295670937) (lf 14295670937)) (lf 3557179428) (lf 6376087635) (lf 139105067180221)) (node (node (lf 6375612447) (lf 125358553464916) (lf 6375612447) (lf 6375612447)) (lf 106115691372719) (lf 9371954918371161129118) (lf 3277089)) (node (lf 55528894341157) (lf 44535120453701) (lf 132506789404901) (lf 11543085063)))) (node (node (node (node (lf 1204359) (lf 14228185172) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 876623) (lf 16846266603)) (node (node (lf 1302663) (lf 125355869110316) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 14698586323) (lf 67076786634802)) (node (node (lf 100615985504407) (lf 1695811) (lf 100615985504407) (lf 100615985504407)) (lf 135801968320663) (lf 53332555767837) (lf 17114734785)) (node (node (lf 35736342732817) (lf 16108011622) (lf 35736342732817) (lf 35736342732817)) (lf 12953559217) (lf 15369789603) (lf 3350935))) (node (node (node (lf 13221601413) (lf 94568200896536) (lf 13221601413) (lf 13221601413)) (lf 11879637157) (lf 6241787981) (lf 139104396091627)) (node (node (lf 11879456905) (lf 125356405981236) (lf 11879456905) (lf 11879456905)) (lf 11879702701) (lf 1761367) (lf 16577781943)) (node (node (lf 10268893321) (lf 17046683715) (lf 10268893321) (lf 10268893321)) (lf 139101174472877) (lf 123709890928845) (lf 3260675)) (node (lf 123705863938201) (lf 55530236715013) (lf 128108474425541) (lf 3195219))) (node (node (node (lf 40133852274697) (lf 138548666662936) (lf 40133852274697) (lf 40133852274697)) (lf 10994736874783114616866) (lf 663631) (lf 8855504637150434525356)) (node (node (lf 12013756563) (lf 16107618358) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 119311441666201) (lf 17114816731)) (node (node (lf 119857371898002) (lf 15301640271) (lf 119857371898002) (lf 119857371898002)) (lf 69823350956087) (lf 69825364451415) (lf 3293455)) (node (lf 11476967587) (lf 8412670170696942895236) (lf 131407143297191) (lf 3211631))) (node (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 486415151055323148) (lf 132506252353737) (lf 9372026984762365821102)) (node (node (lf 14295670917) (lf 17046683706) (lf 14295670917) (lf 14295670917)) (lf 434212) (lf 14967087323) (lf 69827243663455)) (node (node (lf 4228112407) (lf 139652204838996) (lf 4228112407) (lf 4228112407)) (lf 140200686117023) (lf 53332555735073) (lf 3326245)) (node (lf 10773348923200854310916) (lf 360328107062231048) (lf 16175145191) (lf 12214255623)))) (node (node (node (node (lf 1597603) (lf 15033491552) (lf 1597603) (lf 1597603)) (lf 56628540203047) (lf 1695949) (lf 16846250155)) (node (node (lf 1187857) (lf 139649520484396) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 14698569875) (lf 2023603)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 1107986125593821334) (lf 68725718556749) (lf 16980385985)) (node (node (lf 53328528744465) (lf 17047617662) (lf 53328528744465) (lf 53328528744465)) (lf 581699) (lf 8634112179769926238370) (lf 3211591))) (node (node (node (lf 1105927) (lf 105563317338136) (lf 1105927) (lf 1105927)) (lf 15637733513) (lf 7315628109) (lf 139104127639725)) (node (node (lf 14027202705) (lf 139650057355316) (lf 14027202705) (lf 14027202705)) (lf 11879686289) (lf 51682885550102) (lf 8389615723)) (node (node (lf 119307280507017) (lf 117661166649416) (lf 119307280507017) (lf 119307280507017)) (lf 139100905971869) (lf 139103053717709) (lf 3350935)) (node (lf 123708011454609) (lf 97926090784102505085681668) (lf 1062977070778040484) (lf 3178845))) (node (node (node (lf 10268778629) (lf 100066027552796) (lf 10268778629) (lf 10268778629)) (lf 128654538801323) (lf 1712335) (lf 69826438324327)) (node (node (lf 12147990675) (lf 548922) (lf 12147990675) (lf 12147990675)) (lf 3959840787) (lf 123709622395033) (lf 68727664902236)) (node (node (lf 50579682598938) (lf 1966159) (lf 50579682598938) (lf 50579682598938)) (lf 69823216705591) (lf 105785658223678075989245982) (lf 3277079)) (node (lf 12013854883) (lf 98530627489893313900199942) (lf 9076843046387410583718) (lf 3342703))) (node (node (node (lf 112711552966797) (lf 98967589650476) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 8855446076609906966728) (lf 16175177937)) (node (node (lf 954862087519223940) (lf 12885549120) (lf 954862087519223940) (lf 954862087519223940)) (lf 1499191) (lf 14698569883) (lf 69827176546366)) (node (node (lf 12819112095) (lf 16107880534) (lf 12819112095) (lf 12819112095)) (lf 1144019320927797406) (lf 53332488618016) (lf 3309863)) (node (lf 99517413499043) (lf 119311039013063) (lf 15638241481) (lf 12885426183))))))
set_option maxRecDepth 524288 in
private def p2480439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40c4e54b0587662c12575c33b05f92b961798a898d2a12a2504c109060926de1ee85d09347089c5044751832a15fa374c6e90d9e2c42376c751011911ce2c485cc88670eb41fc426f8d9e24e44b48a8915ca10cc4a5847304de2652239c64d041a2baa137c26f03ca2b9435286ed05f90f1e14d825e84df1b3c58d891111ee09bc2f3899b133e0f1c23986eb8e362632239c6cf1636244449c8ae510661a941c381a110b21bb44d143c78d4a1a641e3426f8d9e2c6c4888ae5127223dc41986a50d32267c37689a30e3609bc42c898d156606841c3899b078f0d241a588db045e0c6a153c19b071909be3678b1b1222267c153889f12722b9441986a51346216458489b70e36263406f887d0326145c1c6826f02c10a9e36784331296180449c8969151211cc3238ae5094620cc36886a5067a081416089a30dd62b6c13f8689078e0a9c07d801b04c12c7e19e89b8963b18044cf4b1b8d9e2b7258cc48709512c5e3528b15841a0bf2219c6cf127225a45448433132a1934588cb1115c92c4e2f785be96231a8410685bf161f17f44cf4b0b820212961a4831c886717b41d98ae50d9e24e44b48a89086624dc41889670d761a9451281e514d2227c25584ad03e207a434886950912122c58584a48f531ea420e4b0d83260e1a585c62513852c2657286a505f92c1e24384a6960b16242d64b0382361322580c1a102592bfe1d98a25944a16c257ec34b070d2bee1d98a2c95f3145c57bc3b309592bd61a4831a95e708242df4af1825a2bbe080831c95db07bc4e44aeb8d4217fc2df4ae995c622fa573c11f063d2b9636788bf0d9e2b8e14188f695c3046c18e44538bfa16fa09dc13b04810f1e1e3803508a52b7e113831a95bb1c744cf47ab8f8a1ce620e87390f552b6e03f828495b30a8c0ee826095af0f342e04ab98b2617cc55c4033957e083c0194ad585c20c7a019c2470b7e1704225803307a527b60d789ec95a7046c18f4ad18b261ad41f285f10bbd2b3e0218045060d2b3625783d295971af413c4ac98b5e1a2c3704ac7811a0db4562c7550fb61e4a10ac20f048d06060c080bb0139080610a820100412b0e1e784b49583164c1e485f10b812afe10783d10b812af62b0849b09852aee08b809c957307f42df42bb8576027255bc6350b2a16f255ac0610796103a3d2c66d045e176a397c72f0f4a1072252c697094a16b2559c5890b5d2ac61f585f907cd2abe35e86e0955b02a4053838a9557181430585ac9553121c25d4aa787f202ac1fa4aa585e21a542554aa38d920c92550c68f0e012a2e15e8a8a953f0d7c1824a9d8cbe1bf254dc68f0dc52a661e485bc952f1a843794a958d720c72549c3e509992a462cb85be951f1e9c20e4a8d8d660c72545c1f904811cfe3b0841d0e7e1eba13cc5510e01096e13982790c12096a544c6d10da610c21bac37506ee0272543c24903aa092a542c22b01392a0e160820904952a0626f81b7028d29fe0fe824694fb164c2de4a7b8c9e16fa53cc1ff14d129de2c985c094eb19042df4a7381520e32538c20514df0b041254a6d8d660dec18e4a6b845e091a534c33d05f9299e1f286b50991299635e8a638c561b82530c52314bf1b0c3714a5d8d1a1b8a52dc69b0b7d296615e82050495295e525890894ab0f242e04a538c022432528c22705ce0c7a527ca21049508961128240949b089c1204a4b8b12179c2d84a498042291e1d283a7081d291617082fc948708ac51cca3906de290634f8320947f089c1738318947b0a7c51dc17f013928e61b78318946f0ae41158248946b0ae404e4219849609240ea8218946707ec17e4a3185c60bf2517c411081e110c1ec4a158b2e2852516c487095528ae29186e694531ac42634a278a2e05823b1c7e50ec5289634884aa9447180445d4a2194420af4160890c94432214164889a943f0af41028240943b145c25647838fca1e0a50dc205112d247648e8020943311dc2084a07940e22aa50bc817129e027250ac0dd0041284e48a880d136d238647087fd0041284638889068f0b1d9c3ed8784941f17fc10682468efb1f6c3be4a0d86be1c02505c08d083a1d443f287a694130c6c18f81830249281e1068942940b0d5c1c24a03892a1322500c51713ff066c2bd49fd8b2617cc2ed49fb83260e324fcc495098d27de2a186f293eb0b84117831b0bbe17842cc82ad0ced27ce24a84c293e3188437049ef8a461b8a4f6c1bd013927ae24389e98a4612a24f3c08d00b61d3c3f187408f471e8c3acc08d0e7e1d624f2c51d0af5278e0f282ee93c301ec06049df83de0bba4eec1dd046906fe1608242836306c40df809c93b70b2412149d9864a1b84133838493af191410985be93ab0b2c032824885070b4417841d7850a0a0c0eb826093a706841c349d18696273e0cd8386939b076c2cf415f82c2057c038814b0292272e006808d0e621f943a84735801a1cce39a873293930b4417749c7859e0bc24e2c2cf05e5270e006841d0e661f843d449c1855e0e1239ec00d0e7e1cf24dfc6c30dc126f605689bb811a0ad43a787e30f1126e610282fc936f07ec1058020936b17dc1178248885b10b401049b38d260c0a4d8c109097926be085855306aa26b625d8695060926ae28d857e9353142c2a5857a934f0f2425a49a59322179c4cb49a385fa036c07581fb0041) (ReplayFast.packedGroup 6 0x205e3f4884290271fe444448059002219a3f8c7f510091fb640b891c8fcb206c3f247e3904e1f8a3f0c7ed0fc11f6e41187da8f9f20cc3e747c98fe21f223e0c80d0f81202601d8ab48f2f118454f4431902610c201fc03f0f2d0e9e02783a68737201c1cd42a3809a0a8a1f5c46107d50f9e23083e687d311841f447bd90261ef21f1c45907c50f8622c83e087bf11641ef43e3873e0f8a1f0c39f07c10f7e1cf83de88632024218401f803e10c200ac0150861007600e8430804324c401048c7924a0082454c9350041210e42180209113231c010486791f60082402c8a900411f9649080208fc724b401047e190ce00823edc92900411f3e49c80208f93222401047c1922a00823dec91900411e5e4028020885710ac01043a7874e00821cdc39b00410ea61d480208843108401043a5874a00821d5c3ab00411e563cb87948f1f1e5c3c747878f2e1e1a3c0c7970f011dde3cb87768ed31e5c3b447618f2e1d823a4c7970e91124e3e78492883b1f3c20e408d8f9e0232006c7cf00191d1e3e787468e6f1f6c39b47ad8fc21eb23bdc7e10ef51dce3f087728ebb1f843ae47a18fc21e823a9c7e50ea51eee3f28a8e81fb1f9407e47b98fca1f023a6c7e50e991d3e3f1874e8f6f1f8c3e444938f7a124a3d6c7b909251d5e3dd84928ea71edc249441d8f5a1072046c75701191d3e3a7808c8e771d4c046400d8e76003239bc7370019291e0218b088067005401947a788ba1e9a50ac3ab142928be5238a2e93cf01044f34acd8c022d4255ac3a515992ace26e8ab49563179c5594a9f874e2ac2541c2d7153d29e62fe8a82941f01ac5074221808a0882086c0430219088e022822289270e84249466988ba19a2237c45708dd0f061ce83c08ccf1174333455f88b6157a2adc45b0ab5157622d855c877f0e741df405b8082016a02cc04100b10f8e02383e287c3011c1f043df808e0f7a238c45708e104460218110821f010c087418188c606024eec2e314f10f4e1d283d280db0124036448188be1202241c45f090511fe22f847e824b012c09241238096048a151c2a313b919d62328674846b013411a456f88c615ba250c3a909410f561d283d487af0e941eb467788ca19da4e6c3ab1399167e1d5859e8ae3118c2b8456d88c615b21f5c3a707d50f9e1d383e68cf3119433c43e9874e0fa2068c0d1175d2f0647885eb11c52ebe5d78b9b85062182590c6b507ca1762562c487021212ea3aac3e51641075e3aa808c81a3080413081d717620cd45cd84a305da03441cc4369958a0da2068c33506de0dc40688b7694ef17cc53b47318d36170a130c9c702cf0a0c46041578b2616fa07ec7310019034603d816701a2055c07e842f0026081c130827c95170174120467f937e23b232ac62117190dfe35e8b8c83af075c100c28311cd075e5d8833517361b6c1bf839906de0dc45bb807b02ce03640728157084610bc21581d7004219fc3908655040209f40ee8065151519fe5d8837f066a0e645bb807b06de2e6c0b3837101b2055c21781d706e61b6c391867f16d90dfe5d8833506fe0e625c6c5150dbd0dfe5d88b9b06fe0dd45c68bbd0e422efe14188f2977b0a0c4764b8d86921b6c2b985150e46297c46088f7059e1b94181821b0a2a2eec25681e50b56090c2fe88ee86ff0cd4049809100f60dfc0b380d901ca055c211842f0856075c010809316da01945c6867f0e3211fa5ddc51515c928f605d8a3c9773165c0f14bb78d2616ba5dac11f06392ece015872d801a07dc39687e30ee12ec614188dc975f148c5a94bad890e2c6a4f0c06713c12eae28a8a5e8e67053c00687330ec91e9e20e86670f4e1f943eb478d89be11dc2c2476f8f1a1f6c3b74ba980be051a227cb6d089e00d40414ba78d72048418e40ff822603fa5d2c0230e692e8e08d84c496ab239c5aa4ba180d6046c54046e58d7a1b925cfc6450b89077e0ef86ac973b17f443c4b9b8a0a2cf25ccc5590aae282a5cacb9501192e5e40d85490989069604681a5172b1d3c3f1876a972707944e24b918c8a08242e24b8f8232159c26244cb94be2182262c4c50d3a132a562cac501191d563ed8754971b07e45438a8b04fa17e44ee4b8b91da23dc2a888ea93c311ec4f04b89840e092a1ecc3a507b12e1e03480c0970b01442084b8394be23725c0c20914ed2dfe2828b5696fb297c47b4a85863a0c6c08b8a8496f708ac18d4b798692197437f44f989f213dc2614b7786e20dbc04e4a35858e28d25bac37906f602725b9c11b028d2dc624383dd09792dbe498843096db01940604b6b8bfa18d631a8b698b2a16fa5b3ca5f16cb1b9c31588ee96c714145a94b618dc62d7e34684a696bb121c25e4b5b8c5626425acc5fb0b790856031821496af1af43714b558ffa02725a9ca9b05e12d461658b4f80d209225a6c48d0a9612e25a5c6bd0e012d263f1872d00191e6e3f0879a968f0a2c1814b4580d609225a1c10109791d163f0874496831324265849b0add2c9e59388da967f098c1a14b3d95120bc259dc6c31673147437147af8f5e107259bc05102652cd631086e696630b5c5984b33859e0c1a598c34b14112cbe34e84b4965b11b41fd4a3b863e0c741548a3a96570d241914b29870e2c9e1a588f6964b1a6418d4b23876612aa590c06b081d2c6e28a84a896231a342544b09820a)) (q (ReplayFast.packedGroup 6 0x343e68786e09a3f34cc69d86e30dce1afc3178d1e9a77142428c8d129a7302ac053857c9a6f31ec25c4d3580d21032698c35306aa1d643a787891a62142428c87af056a34ce35f86270dc134c63a787890dc61b9c35f86c1141618bc15a4c3583420e32619cc3303f630d2697c51516a5297628a8a5d163534b632f8a0a9a570f7425f4d298a1214643dd4d2785c60b944704d258a2a15ea691c6950979348621a8a0a9a3f34646894d1d867630ca68dc5091a331b043714d178dc61b8421f85090f5134561a481890731344e1c2838d198a0d4c0d18a0a9a23068c1c6454b8aa6152c5054d0f8d1616b2686c73b1a1724541784d09976e0bba683c6230f5134160f282f69a070d64680c35b141533fe0178039048d33f60ca89e499f7046c58184c50d561c2418e4cf98eba043267bc54913e533d60808189028d33ce1978a448cfb19f43794cf18de61a842df4cef8b2e17042df864d07a533b638888f6824713242618185019e048a5a0c4c509922d043558187174d1d2e3a7874b00e9338e3628ce299d7121c25c4ce995420c0a673c3b71229339624a84b499c71b1c5054ce180a20abc1204cdf8d22173266ec6c70df9336e0848a090d2a12ea66cc3dd0b991e761e0873d0f39335e0f782f699ab03b406e88e099a70ccc58a4cd185c6268a667c1950259333610581fb11c1332e2c985de999304042a4891c94eb17f453a4cc791821b0c46c4cc586aa330e0c88386998307cc17942bb85960aea65fc6c911e932f601c80fa99770eb42054cb985c20c6a65bc3df196b1e843d44cb388ee104a1eac03b07a932c634786fe95772ddc18d831d04662aea657c6b90236280a656c4670d1132ae17382e9074932a616c82db01f9329e2b289f2994b0cc44304ca386ae1c02650c5510df9327e2568bf1075e282a64ec213173d326e2d68691094d1da62cb89d6818b0c9c0628609864a0c9c304814f0ed21eba64cc50d0dc5325e42e833510fd325642d80df0f91322643b80f11911324e42f80f1102532463058696991f0d7c5e8449f893e0b9435644f5829a13d2646c52316ad322e28a86e2991321dc06f87e2990f122c2554c8585b61a5a641c16b02f215ea0b4c34f02d20e1a640c0f101be1fb263fc2df09161a5a0b4c169064d31f614787a686bb0b5c082835c98f71a442e84c798f52163439a4c778bea31d635b859b0462176a619c2fd05ca0b8c6194c7386be1bfa638c63118df10743ea46638cc61bfa636c829125e282a635c19d071931a643c833b1135319e439833b11291eae3d58526951b0dcc5464c6586620cbc42d4c6382e20c9a630c87301be03c44334c5f88ae116c2bc4c5d85ca204a62dc3a1073a129a62ccacf0fed315e5f28c0b141531564ab89271042282a629c49b0d592a4e35a8a9298a3067439d4c4f8b2e170a626c68d0d961b3460887ae989706341c3435d86ba0c12624c6b305c20dcc18d4c4792ca007c00a801d108531162a4870098870eb42e14c418da21b4c3c24b51987a2d4261fc6490ca62dba61ec6410c9a2dbe4b08b6e96a326444ac8647003e00545a84c198c92306261dc89b0c82225a61cc36706ca1bb261bc9150f5130d606f8c3381e22382618c18f185f05dc0964c2d833215fa602cc05095214a660885289857037c078881698532fec16b88c4984f141c2bd4041808601040984c2586660cfc4314c238e261c7c4c64a1194222442375cc210dd6267a610c711183f1c3c4c44c1d886e10d42564c1b867a0cfc42d4c198c9e264260bc3a907561ab260ac45708b615f2609c43d09593046254843b095514a639c87c50a51303e602874f03ae1efc3e6855b090e28b4254843b0a51303638f871d1311302e1d0839d095530260c6834f070d301e56e89110e1e243256ec71315b9301624484e709512ffe2a8811089eb1224283854d09e913ce2798bfe96b31b240bc8b5898071d3c376879901fa122c25484ab08760f02600c16d02de1c025ffc0c50e652ff622e845b0df92fee1d083a30d2d2fe6364855516b12a5e54b85c297ef19742ed4bf586a21c025f9c10102592fc6244850709512d661b18700878b0f145ac4bef878a17c42de4bed86a22c325f5c98717d32f9c4be478592021e125f3c48717a524e600a893897cb010c020812e97c715540884be186b20d6c39d4bdf88de1cbc3d84bdd8c9a18ec55a4bdb8d920d4413c4ab5915e2ad25ecc101025d2f5e18d831f03060496067812497ab06840c9887297a7145c2544bd18d9209e25e7c21715ad2f3600d801301f52f2e1d985b09793141c28987ae978f11b42348bae978b1cec3d083e0978716242e849cb802a272a5d7c54d0aaa282a066c48b020603325a8c01d0fb52c2624584a8956b007c00e80150fe11e1600f801d002a201212bc14f0f0a095a54fc08d0fba199a547c2e303fe0bf24fac2e31085272e00f801d11c124e600f801d0fc124d612a87a69263093c4e547a388b21e8c1f1492d8b8216fc22583d292531af45a58387070a1b8c0b784e70ab602b43ac87d0924b0afc15b8b5492430af41cc491d898a131c35a83e892331654356491585a60b5439a48fb80ba0302463c54d0aa21ebc39c87570e7a163434b48a9859e0c0a2eec5dd0d3617823b8cb490e6a1dc43d4862903ed222635b89f4804320ac0104867903e231a421c82f1151) (ReplayFast.packedGroup 6 0x231e22d88c69807302c6014c9f98b6327a607c45b181d301622d8c04850f30541434cef873a367a5e3c45b178d152e22d854a9733116c5cc4baf88b62eba65bc45b196d047600b811c95e717bc57940ff873a03fa668c01319dd31b600d8cd09477257c63642159b2a28ea019c215006524e62f98938934700644d14c998bfe35ea56dc64b15b51b363608c9889eb1b3427a40cd85b60332545c2bf1515325e34f8db4960b17a458240638bfe018a640c5ff1b0931963598d9096071ae45814b138b262c4a5f7c59317dd0f1632183c48f47011c3d14a418d72290261fc6b91b5119ae2fa866a94fb190453e4c3b98ca325a615c0f51901308e0738c2a8c7f18fc61f4a119846284260ccc191875272e47389ca880b013c2024797809e1e5a1f5c04f07d50fa602783e89b9f0e141c6834d03461cea6e6c4df196537061988dc09b971a6c4964ccf8212333a594c19b1651372616086889b8f0f744a54dc58a5a14dc00f4dc3876e07cc2d84dc181be28cc07887ce9b7f16242f485ae99bf337c25e4dbd845e1adc6654dbb858e3592545c2071515100e2668403098d32de2a8854d196d08562ff82149b730b9c17487f09b6f03cc07087f0999717cc6654db58d560c442664031946e08ac15c8db50062090a1f3c04f07cd36d6049806d146d2e9e5bb8ba7013936ce05b806d048d0176163805d049536c6009802f19fe00ec12585c1053a164c11a4daf8b3608a42ed4bc38bd22f0a4d1c01b134519ee11785dd0cf6090a6d6c2550c21311662284cc9b571af437f4da9893a047c2664bcb8bd216245e54da788da068c2bf4da588da15f26d1c5e9136f16244db4da19ab6345a6cfc3b1076e270a6cec55104f21a3425c4d9b863e060c18d4d9980760f4a6cbc6bd0df9128625086ac9b2b012c026831e9b2714743734d9184560de418d4d8f848600c412449a385ce268a6c6c2bf00ba2e2256fc2e715bd31ee63d84bc80c7018c1e6840c9b1708bc18f45d58b121af4505873b0c46197c308877b0baa36260e582209b0f0d6433286fe9b0b018c6c1c20f0495360628b857a9aff066c41a4d7d8c422aba6bdc20d14a935e60fd820b0f9d35de06f80f110ce28ce1718a329aeb218c17e80df05c603c44024d7386921c026b8c85f067e324e06f8d7105c6324a6b8c85f01be0bf40fd8c929adf112c1ec4d6d85ce0ba44024d6b8f1e1eba6b4c4b501c60e926b3cc390dda1554380411d85d22ddc08e809c86170b5c1af830a823b047418e4d6580d2092a6b1c055026535861738231063d357e17383a6816f090c05b824695cf1af459c4a4185d22b9a49cc593041e07f41d385de880b10141f3486d90da24e218cca41063135761ee85510b9a1a2c37e45e18d6a17e41f285e085530a9415481e298a71b5c3588c529463080c5184d5b8d7e188c3704d598c5607bc6844d5789561a442d64d55859e277a285c50b0a9a15ea6a9c1dd048131e62c58c7886430b1c15c8b77013a045c190492582361ae42698a028147249447a80a31a9b23746a4c71d11e5249649288ed1a3314745a94d078766148c5b049258ff6237c472892511ea335617b81f319aa0bc2676c5111a3133563478a9b122a1b8428885251a0d30c60f7862b15770bbc34786e0924b028c38f88dc8ffb1adc55d4153896a0eb469f40ff96921e641df40a3814623a407f88f10eca23b42f3815307da35043fd88df11ca0bdc17881e503d607cc16a8915124a03f43a18b3d0a4623d43fe883d032604cc1c680a900b51ff63fd88e500d6353467640ff81fe20f40c982f1059a0b3c1c388c1069208bc35b8bf3064503fe0a985f90146056417682f1059a0b3c460822f0d6e0c7c67f80fe8ecb145c59e40a382a60bdc0f280a311e217e43b2883d00d629ac4e388c08ecb0bc417b80a311e2064c1c3838d055e0d240a985f903ca0b3416788c1045e1adc19182450202014409440a385ee07bc44181f303d607940a983ed1a821fec46f88e50bce30c447689250ffa20f40c982f1071a0b5448a8b2b01fa1d943a180a300b634340bb8128924b35241c247fd80d6136447387fd1aa6230466a8241056e24944f68cae99ab089c66a4d4d832e35326a9c35711ee353e38a88f298630bdc0f981e502a61fec46f88e503360e1c1c68c311a9e20f26a8c0ed11c1353e035819b1a9b0e3415788f30c02092a618c28d033630c409980a91a19352e0548ac6995f045c0a34287851a15fc2bd80b102f61cea0a9c2f711c617b46a087fd03d60a1c2e383e91a8a23a40a982a711da1fec472838d070a062c0c98197107a136c4e388c1195e23ac1ee85cd0ba20a64110878b8ef61cea0a9c5ed1a821fec46f8b2b03e60bc416a89150eca1e2c59080a3810e065c051815d02c213b40a94d49870e062c0cb8d0d16570a3c14585ce850f07cc0f288f11a960abc3fd88df05e20b341678915118208bc35b8287107a064c096838702022caa143c2cf11821adc11782cd0ff623946a48349063e09041c3811700ca062c0cb8b55050e1cea6a5c385069235241784ced97c233b26a4c2cd059e23046a3c22f0d6e0c6a6a2c3b31549350e035824a9a831a4c1784d3f85de1a4c2d84d3b83d61cd2590c1ef056929f62f78a7c837306e469d466b8cd616645904d3d8cd616642ed4adb85822b6a69dc1ab01392bce2c9864515e5))) (q (q (ReplayFast.packedGroup 6 0xfa42614a858096013418c453d931a14f443e4a3d851a343251ac21b06920c6206bc0d70a0527b633685da92d306840984965874a12d24b0c7d10abd25764d8855e8c3f187c0f1480f892a203a040c081146925660408dc486430204190411d810204724aac081174d25460408b40837302040dc47fd81021ff215dc081057500560408014803b020400e401f8102007a4a7c08116ed24ee0408a3c922f02045ba437581020dd2480c08115090856040821491cf02044f641b1810206c2444c08111110276040809c915f17cc45748cb807612d2457c593127200cc6d9488f817202fc124486d89fa1ab2424c3950639203e26889a68f8f306444e8645133915062bd84370af914ce4ba887b0a8214cc62345438a8614c429f886c8f7b0d441c3463985c2334a232c6c918e5118e1f8812e88c30f7425c445f8a4a1b9a22ac551155110a62a88a0083a716340e9441f820212fa1a2c20d14e902061a2884908ca117c31c896101021a2420f89550f7a0abc61a441f868a2124230896508ca117c31c896101021a241578917101e11543908715120225a435e841f111e10a45ab838d032606740c68385140a2abc6998359119618bc50587590a1a1f1c3ef8573129e149c6a984d9083613a4273895112761bf425c83dd0ccd0d16230896508ca117c31c896101021a241a287210e2a24044b4846309b6135426f89511276253c232845f0c72258434482af0582223c35e8917101e11545ab838d0a3e14346008385140a34cc1ac88cb1416029c0578d8512ba0f742f583fa88c725944b48901055e10a622f846316ae0e3428281890b090d16230896508ca117c31c896101021a241a288cb083e10a43dec2c9120110a64478955055e245c40784551a3d107e4b080810c72117c2328dc8868b107c1cb842905820d12214c3970582039c1a3442782260c7a20fc41f0f7a22ba20fc95512ca109c214841f16a6147428a886d01d2253a3dec2e105fa28cc1058df088c3020431c896108be1194344871d0e1e25a448082af1bf1080635c8ae0810302044b2846104011aee34d81e288c31c6c4b04201810225946f787bd12b20804457846112c2232c7018955084e10a420f89cf1bd111864b088cb1c06255423084630e1e25a468386a30d321aec13c88e712a237f45414d0792c218e44658e0312aa21240d0870f12d2341c2138429083e1bcc282857b1c12273c4364e0992aa15444a888cb08c2109c2148463083e150c30084e5098a040454189ca9c070d5c38789689a0f109c214841f0682239c4e8886c92b3109c214841f12b2341c4574e018162282a4acc96112ca1c3c4b482e112ca2554230846311ce2f6c4a88c3f1c0229a23dec9551bde02044b28961111e256445787bd0342212420f84270852066c6f4c0e710d91ef64b084270852107c1c3870f0f7a25a24acc4270852107c2fe895903de27244e54d1197c20acc6884081810208044574d5388c2118c267863e9a0f0a0c4e547bd86a2272a04ac72f0f120ad2040cde912c2255431c8427012a10a420f85fd0c02256449d8e0912d2380c532888f040a354c4368d07129e03bc07b80e300da02043de824103ba0a026a9c205012a039c06f80f1067601b43de8d5304fd382638a89609c0f068c3ac4e058a2a0ecc5b04de9884e10a420f8de911ce2cec371886d0a2a03d44a74e038bfa0b0470189589bdf17944b089010bfa17dc300895912ba24ec38b87210e3a25a44aa89650d7a16244808c8b129e37bc4578dc3122e203c22a8d0b1b4137be70280e3146637ba702c32f1c0729944474e0183fe08443de4cbd866632f45224d158aa209e468a857a9bfb04042664dfb86a2273a6f4c4270852107c700465b83ca2ac231fc6b913e518e64b0865b084e18fc6f486388cb7258432d8dfd111e188421384291bd225945a8870f0de2086c701822f1bf62ac44ae4e0392d224042138429083e232c1ab830305ae272a700c6c3139537fe1598a0a9bfb1c5c4b4871d1afa25926fcc8e706a20e126fbc34b070937c606d87bc9bd70b3c1ab83028cb7223c4b08429083e37ac4b2865b1be2083445781e50c422aea6f8c429083e196c2fe8df09beb17f410689da9be71eec15882b30dd937ae4b08deb12ba109c2148b5111ce1c744808df311960d2c16b86210e1e37da6f9c6f11bd625743108df91be60b8451982fd063e00e46fa4dfb83ca07bc52288ae9bf31a7c55881e503de0bf44574df792d21b24192838504ca2ac26fac0cf0f7937ce45781ef156137c634082429bdf03dc3de4ded85b6040c1834d858bee08bc6c24deb8bee36126f1c2d71bc537a647386c313e1195e0fe81f90cad379e35b82310635379624389b09bc70d7c1814de1890a12a26efccb70b9909f612e827c9bb3230438e88d90e2e1c846ec426985a20cac17782690dc137762a483491695355e2f683b31aad376e28a84ac9bb3236c46886c91916233407a82831141375e164839898bb0b8c62e4dd58e020a6437e4dd3811a1f726e8c71d11b1324e0ac8c929b6b0d5c6d4c3511181367e31485190dcd364635e8d5b155e1b8c314850914150a966cd831b03c60a941be4bf7982e10b421586d8972b2e540d3464b84362fda31cc64b0c72311a463cbfb118d30166058c04996f0e7c65b4c6d803231b26c2c46108ca17726bdc51516ad) (ReplayFast.packedGroup 6 0x794120821b044e173c3f285911749380670088b912fa3b2e25d869505e138067498ec71d0a12ec25f868d091a116474487010dfa361c0cd835b0cbe0e342be85411c013b1e49f88710336369472a838706b23b1a762cebb1716154414188b29d773a8475d870106a2238c69588ea9d771a3436484bb11d534b604a8d2d09ae350626e896b17b623a254ec3590162338c54e8a0a9a5b025471a8d2d1d761544762897d116624fc43885eb03360e1c1a486fb0632086c6a085ce9d7734b42a880951d7622cc1418b8a9d771ae42698a5118c534b671a8ea1012a38d475d8ec51d26391c4e78e550336142c1a88359182a15f42a088e311d61fec5e0846d1a5a3572764caa105e13b1e2a08c15103221c467187590a161bf432f87ae9a031fcc45388ad1156217445983dd0bd6066c6ae865f0cca36745a68da50a823402762c4d310de066c761c7bd11d13aee04a8ebb01d2138272ece5d11453b061ee83f89d77134c757ce9f11d13a966bd8998812b025475284d71d763af42a88eaf1d7f04045544ebd9af6260275dce490eca3ae66bd88bc9d5f135c035810d044e28fc1a48eb513820922705c1a91c1504366bd8e2e812b3a9404a84d7020204342a88eab9cbe22ca086caa91d3e23aa04acea509ae128c71a82ff024e3aac7218ea70aa2121c04a835b1b02068c0cd885d0fd621ac5f082f10eba0b5408684ba9b03128c72185511b021d947234d819b02217204ac4870aa202540c881a3033621943f5886b0e021c0c3328e7e812b121c2a8857b0afa145c04a80b107153aae7558ea509ae38d417f81271d5e0d4447888a30ff623ac4728b8b090e12ec688888306821a6428284a89d6f25f42a88ea09d5f3a9403584d701b2039475a8e3d13822a1a756cacd11753aae75284d709463ab475782e705d23aaa75ac6011d6a15444bf4d5f950a357c18c4eb58c023ace3808eb18d9223ca756c4d709460c7c1138ead1d5f390c2a88a011c8d02562a8885d10ca1fac43584bb0e021c0c1c585411a221b14363866501293ab606c8eab81ca38f2752c4a309c2046c35c8e351d4a3aac1a888a30eca2182755c3e9188a12a428b885d05e20e1c2ba8aa0988b12143468c449d531bfc6c3865f175d3a9e45c876510ed3a9625184e102363a8e06c80e51d460b9c71e4ea38d720c7c1138e3c9d4323c474fc6c917e93a7610d85d09d37085c10188669d330f746754e978aea0e1a74ac86f15ce25d267cccf917c13a4e1cf83a1123e154425c4e918f761d6c7294e8f9b4e15ec2bc87010e060644234866519c53a3637986410e513a2e22a88929d1321dc743c3dd10d13a160218047097d390e45988710eca25aa34cc6991c853a0e6888aa89cff30446714d119caa394c3af875d1a2239fa740c2b3071939fe72a8703070e19940d181d69cfb1f843f887650fd938d635b8e35045e04e456a4e7b87560ab43cb4e7981b639de07588049ceb260422a89749ce7036c07589cf0fc139ae36488dc9c6b38d448389111cd639c648288dd0d923982735c22f023629046b088051bf217dc4864e359c6a399e5de88b49c6b38d445f88a31cd639765ed88b29c6b397457a83e71cce20cc71a4e6f814623ba736c0e50fe139ae117811b148235843f88df90bee22ea734cbdb114538d671a899e9ccf397472f8e659cc2398e34782f09cc3154411786b704f21bf41a4865d06361aa43cb4e5f850623aa57ac22f0d6e01ac2fc8a6b0492079415782ef070a0b3457a4e5d845e1adc08d831f059a0bc272dc05f004136960cc8da49cb3062c0cb873a9caf0b541784e5586b6330a729c10d018e0bc2675c55119d52f1622c8bc49ca30e7c6ce891e9c9f010c0238b5d103132d62a882791b3a2c1c2bc86c50d8e0f8421a8cb49c9b0b540864e4b8eca39266bd887a9c8f21c45ed88609c8b26045ed88f49c871bcc32487289c8303a46314e3f8ade133271ec7f11c770a0c4704d618d6e358271cc3b5094d38de0c8857a9c6b08bc35b85f70bbe1aa418f8d9b027e2782719c97b085221d2718cdd50f4e1bf2717c0d901ca210a716c0d901ca1f92631c0d901ca1fb2062cc63018938ae11782e10b3607ec1524e2981c603dc60b4e278e8a38961fc8aa700b1388e4928df181da0e9a2a1c6a9045e37c42a14e21913a0cd443d4e1f8236134c4928ba91a3d387601d85c0817302e43444a39875a1a2423383f4846738441198a38999708bc6fc8ccb1a3e0c7a70dc11714d9386611783209c2f08bc19082489c2b08bc18c4e1380ca051a708c1bb035a0272707c349070d29ee1048a7a9c1b12741d44e0b83660272385c6a50d460c7438584c693c30aec4da46738ce61e5a162c2c503662782704c64f0b85380e6ca8917120129fe1138a7e8387024c0e14df9845e33fa6f8c5f3006537be02f8ba9127637a601c824098fb181463e47978bc61e5c2ed4dc98bee19b42ee45998ce216642f1463b8c76170a6acc5ed1ab1363e354822f0bbe363c68f49198daa2462683c5f30b262afc2a186ac8a7f14fc6834dc5932217b44a34d8588760fd22a1c22f1a3e332a299c4a30a8614ca6afc22b0139354e63985c09a3f0ba46af4d07803a005400f886698e70f441e784311833007400f83a4974f007400f80150fc52dde2cb86ac8ca30f3c32885c496eb1c4438a899c9683012c02784c895c3)) (q (ReplayFast.packedGroup 6 0x256c43b819b0afa39541c6838701620d643a782f70f122c82143c5511d0a179c20f845907ba1504434806b050e012c089811710f20c5e30082bb15663bfa143c0dd01da1f8451f83491d91054e67a8cf90d322b6c35c869d012a22cc4be887103360e1c1c68349055e054c0358287062e3bec124428781da39f20a9c8710336179c1c38349071a162448f8ec71cae1bec2e7821b0632044c09b85890b9e086c1578819048216440f282870a0a054a67accf90d322b6c35c8e431d4e15442f3841f1d263a1422c8f0315b61ae434c8e6b00d6390c2a880951b0233d45544cf98d322b6c35c83eb012a38cc67c806b1df20f242ff840e99f31ae467c8d01116533e635c82ff024e3a0c412895b12fa251443b85511b4a066c7008e571caa33e41c34e838d723a4c77e85511d0a3a0c4348e890bd6107a73eca3f01ba1f92719c69915b61ae41f580951c863a9c7198e6b00d617fc2078a7f079a39f408981470312360440a891b129a3c0e2a0886e9d07066c60a85408d332b6c07486b91cba2f0417f81271dfa2f6c4748e8306821a642828b189dfb1ae472f4efb8c0225fa6cec55117b6107c1ee88e297830a0c4784adb812a2f040358d9d1df60fac56d88b310ba15440cd857d08ce288c2084adb95b6367477d8efd10ee3c0614180a29dfb179c7498e5f0aa2107c7428efc9dff2a1c5244efd88b2150476d4efb9b3a046c04a8bc100d6051c0e1821b15b62944711895107b63a9c779c5891d43179c2e841c383860c626cec09501b23bd40748e5d01b2397c2a88bdb11d22aa40808a5101ca23825e0cadb012a0fa44a88bc1117222ac4598d5d8bce0f742a8841e9783397c2a88bdb1d42238c5e08d5c95b73bc404a8adb1b3a3bcc1f58ef71df3263c4ab8821124e21d42a0897a9def01ac2ff8a7f0822103c1e68a491956044c0a380bd04293bce04a811b14a2060443a8e23116e1d944b74e2381ba388a0c0c06b0236051c77881c300d6046c0a3831d06321aac68f822b098e06046404d9d812a0fa44a88d9d1d5534062a88d01117136767358d9d05d20b9c76f80ed06a223826cec5511c02040418e83491b3a273c7444e6b9d4e39ac7238edf0eca3b7256dcef1012a2b6c7798d37116d3bd608d895114a203941d34ef380d603642ff8a7f01ca2922778c09701323bbe1be8a849d0715445ed88e50ff6220c74188e895b702541f4895115b63bb64bd898f1dd7250c774c5511d8b17ac6aec3dd083d2b6e6ae80e906821ca410485fd14f22b6c5cf805f07a5357604a83e912a20bfc0938d119cba397c2a88ea11cbe34445ed8bc09a23397c51a8e5f0aa2357422e8bdb0ff6220c6888ec4946b2f6c471441f883e28d24a8c11b12a13b9e35b811b12a23584772c0db1dc703ac1d34ee1849a078a752cea512e13a9e75389709dbf273c76d4edd86a223a276dcb9b10b93b6607380ef10c62f9c4814ed7879217ec2044a9d95ce21c24d4c43d01fd15060cd8551071a39541c3857d0a8226a454e4ed18d7a15445ab85190a12361c6cb8e550cbe282c0d1838d016215f274ccb4b070e066c43d4e359af6243a613c54d184d347e3558d1f160534de14188ee812b025471a89111d32260c4c68ed1117e34dc26e89771dab121c0738bd310f93b4e3eb86689da302545714ecf83f2090415b82bf01393b3611381f904820adc1be4e99931a1ae408d84d309ae29444bb83e91d32039c43e8a010a9230fc751c0eb0f9d3a664c6811b117e1d94751887c9cd722cc4558e991161070e0bf81c306f938ce719896e812b04e473580951d9a01ac06d80eb1d9e219c11382470c022622767c1fb0416219a766cd370d72294406d8ebb81d6219a735c0951ccd39161c38385015a0ac45ca4d4193c60902622c0fd0ef2088204ac13901292e2e0fd820b100902565c58095188a241469b84dd1206121c0738d40988b38d417086b909a6135c18e890307d20d2407388630a2e31142544b8b82722e2a6b7c1fb04161fb2695c1fb04161f925c5c0951c8a01ac26e8e351a560fac735855112d62e2c1a88eb501ce21c40cd851706a21b2437f83890afe25fc32e82af08ce092c344840d041608346b74e6b89ba039c7358e4717b628044744e8f95ce21ba735c96b140221c2722c0951a5634de07784e09a570b8471a86b909a6135c5288d95063a0fa40738d2b0a92133461f80eb075134ae1a48d2b0e021b244744d2b9a561c0436488f09a571c0438186c908ba218447187fb11be145c74740959c6a02544008d2b0a92154448286b90236134c26b8a5112060fa42668c3f090a0ea40728d409a57025471a890b1a6e040408d89051c8a240c26e8d2b11f9391655489049a6f025471a890b1a6e218c72289051cd6240c26e88fd0bd60f7451ac4b90d1a1a443808a350ba139ae5f389049c8b134c72289029a6f025471a890b1cd6240c26984dd120a23f446e85eb07ba2f441a48319043634da735c0951c8a24147298349147e039406c88049ca72f4446e4e459c6a242c3ff88ff0d72135c52888fd1c8a0d2418e88dd05d21b245fc8361100a1bf432f80e510c6145c6d28c9e9c8b39ac3804d4197a6218a696c1ed0e692e9617f81270e7f3aec7508e5d1d26391472a8aaf16ae1af46cb8e53087e14245fe865f0e7d025604a8e351a5a040408d8d411d89164648f881905ee) (ReplayFast.packedGroup 6 0xd5c5ab8e9719452ede1e685c4974b121c245810e968703ac0104a6b8aaa29ac56dc28b051e32c41814a6b816226ea4a8c5890bce153452583b3077229ac37f8ea90cbe25440d18a9f85660e2a535c6c50dee377a526c68f0d260b6416d8bb70dfe16c43028cee946b0d5c5a58cbf194526de2d98da700061bb41828ca90d2a38e24d9c203042e1f8a4b2c297060525465588a4b077214fe63786328a6314c429f48898322381a2d9c043008a0c22152ca4b0b65000e6d38c830dda1cec152875d0006043a2d9c3b30b662bdc2d8843f0a0e1a2c2c5858d13661ea437f82970ef6088a39fc65d0436177234cc4b71ca233ac13c845907c21b143638cb50f3e144c3dd459185c60b94355869f18ba349c1d386c9099a1524651431799462a8438186c518b2117454f42a598b62c2407e4287912e0ecc445410d8d92328a04ac10d012a03bc45f8911131a0a1c43e819b054a1adc117838d055e0e1c1a48e1515be0c6c08987cf059a017c6a042a5821a244404a80ef117e0a1c43e898d03360a94035838d055e037407682f70f9e079452642a5933603bc45f819b12960fa4492898307ba0e1c1a480dd01da0bc43e78695168628fa143c0e90129070e69986e31a521bb204ac10d12ee043414388bf012a036c4c682a510fa145c0e18b191305070e35c81c2854b039c45f4287821a2b8a0c0c2af0719043608680ef0302241c0868095050e3b9c73842878302241c04a890b050e01ac47e83e91dd2241435c8950850f0604483810d050e1ae476c8904850f025408680db0302242c483880103860fac48285511d8a23f439f890c8303043417080950302012402f806501de0a1c35b8ee7045e240456a8d9b022602747158e7a850f060408682870d7201ac02882a50b223bb418b8eb70aa23b1451a42a58d721a6c0358c6301ce26244bf8551136e25c45008876850f043406d8095030201ac1f4895100a2043414382a50b23261c4b6894112f226142f383dd07660fe2152c06b00ca012415285510b2225c4762893c8b230b8448083490b222f4447845918aa23b1434c42a580be1f9409b8a50850f01ac02f804905c2083409b82a515aa0eac11f892c83030434170809501b603bc0c086b7045e3bc46cd89e1050e17e44448a6b03f6082c1d3428785c21adc1178d9b13c2262435b822f1dce2b5408080db103203bc56d896b127e0a1c4bd4181812a04340c089650d720fac0758a2f0c0226241f580eb145e17fc3008590945f036c2078a2f141e29fc1e6804d074925960c08095021a036c77881c307d63bdc39f89890b2316445ed88f28e7f3bdc17086010e7e28bc105824a8b230fac0758efb145d070e08d895114a23b8a0c0c095021a036c2c886b90386261c4b6894112f2121c1ee80e701d6219c11384bd020206020e1c6b903862e944bf469981ce280443441c38d721a6c4b28c6303861a644c741c38386179c6ce4c63841a17f4075892c92cb1ae406d8d2b062e25ec07585fd1b9516461f48095021a036c4a88591130e25b44a0897907ba2d740808a511d75164604a83e912a23bc408680db0b2225944c88317174b265c4dbcee9128d2596170820d01d60084152c2270b2e0a922c8c0db05c2164439f824b150e082c1068d2b0fc61f6c6ae87c08e7f0aec1658117042a32ba2c8c5fd0b22263c4be869992e22bec4a245918bfa17940e183170aa2039c2c88869140224f22c8c0db0d32045c6d182bb0b211a6656a821b136d164610d824103ca2f2c6b7431792d624fc143c0e715f221c20e1ceeb12f506ce17480208353037407680208303070c0a341538d72046c5288e22821b399c04a8153021a200467a890f03022b9c43141819216200404a818107d624142a881b31d8a044c08b88fd1af60a1c48141818d720c5a086c153012a0434778859103023aac34c8d80830303a46f8818102022b6a0c0c22f0d6e38546b0831f1bde0ba43f68d7b108504360a980951b4a04340d48551030201ac5d24181835215446c081810e7e0404765473f828e03b406e818905e23a6416683490af62a1418e8a3f0a0a1a744b241a9953a2602086c0e902a6369417f81271be21544086806b0e7d04360a98da51be2043408085511d4a3a4c5548e751d0a2534768410d82a6369404a82ff024e04340a38019044e28fc0d4834912763b341248eb51a2104360868c629be33af44b54da5812a1ae408d8951062e29440c080dd1be106060c08d8190ba340657388bc8303392c74a4153812a054c400818119eb1644738418190020254485818107d624142a88ec511fa33d44318be7120603b4680806b1002051c06e8805147e05fc1434d018226045c143c287121933e606e80ed100933d62a880e912063afc0d9c5511d8a23f40358147036606a46af83491ca5060648580950d72254418b83e90d72046c04a806b028e070c10d895107b60604590cef312112b6e2a884bb0d1a398240cc22f0d6e17cc49c8a6a8d33025477885911cc9054e04a81531de2164472e822f0d6e397c2a88e6117b61a3425d81011c2a294418f8def05d223822c8c22f0d6e046c4a88a411c2a29446f783a68a8325bc45b876510e90c5e06c8ef4850f01ac18b415399f21a6456d86b907d6025467a81530aa20a1c42e8d01033601ac2be84670822180439442878aa20fac7498e85050e)))) (q (q (q (ReplayFast.packedGroup 6 0x210442386db190e12a41d786950d1a121c42887010dfe213457b89510cba211442985e1043608bc181883a94fb0d4441e43bb867e35fc1c343af89521a3438084ad075a1a643f38841108e168453e88531d52361c1d78c1d077615fc601819b038a308c41a4c83867e31be5198c22810f021c5d84749852a173a02dc4ad0afe04cc0558c1d07e611bc02d87490f6930de6998dfe985b24543d6869697c734cc5f14c25991a21ca5ffc21b00a209125f1cb5305e2143461b4bdb8912122c0a74bc780de0572591c3b909590e2e6bd8856810f021c5de4167826633841c540878006059c5268b23010e35c23a1c0a9004a3432043c51316b2068409989d305e22c041ab80870e852d660018b29850620f2591c283167a23a23adc91505dd1d0e34a82d305aa12ac01380fd16921d6c3cc83c107e60fc42be8ceb17c5021e34a82d305aa2c8c25583bd01fa1d0c3ad805b010e2ffc69c4ab58d8e15343804a4d87420e74255891a82cf010c58087e6812b33146f98d128007000c4c68911149a268404a88db02ce22fc594851d0a32142443e8967126e20c451a833b11ee227c55a8df69653000c5268b7d13412ad61588a89998a34cc6ff8d12949b000c0b388bf012a236c488898d146a0cfc594887c946b28cc503c0db1d4527060768a14861703bc45a41cf870e02b41478c011729000e001830b116a03bc0e7460b83f208a412244f58d1a39fa0e7c00312da241c04a830b116a234447682d70d920d5c491895309ea378c65186ff090e155c14b86970b92073c30582230ef230443dd48ff8416017c31dc9c1049516462ca863a89eb23441ab881d12a6049c36482d71bc62a0c37f8b59052e039c4398387064e39640a58cbe8617000c04a89c711a1000e00180ef061511ce5e8890486170c2c452809508d7271c46143d58416210a185c30b01de000a185c09502ce22841ab8c8301d2000a127c3d519c9059e4e3816680070254001824f119a240c5ed8974849f000c04a8e35024e35ec46c8357070e23d451a82d70aea281a0afc28311e9000e0af800312060d5c55a81999ae222c2001c15f000634a445288dd06be2f4453588dd067a221461282d706be1b2427a83271546093c12a814b17f20d7c36485170ffe23e447f812703320c2c087875b0ebe1eec0eb846b1859066638087ff11f223fc10d819911fa01ac486860105f6091a0ccc517178e15fc0cc8c9e862f197c308410d8bce11ca001c10d02be31bc04a8317067a0cfc1768357070e2a240c4819b0202051c723806b00050c5e1ab8127149a0c1450381010a2e164425b8e51062d164606d8a3301ce1f84438820b0b21281e1ab85b30d32321c5034a4d81ce2932637c15f06ae049c69487f3070e06440d188a30d920b5c6518575140d0c5e1ab8551062e33a2503c303140e0c1234cc5551c6d0c5e1ab8d410b6615446378699135e33ac38181a307ba0a5c18b4c8783460e2c5e4c0b10afd04360af8d29021a240c4588357156b2ab419f89cf10dd2ab651980db054b03ac3f6410d9a5204344528a6b184a145c1528b19120929ae5198e78854b135c47e82a5184a145c5358af7121129ae10680db01d620142cb89b794ea2432152c0e710c60a9439bcaf912110a965198b1505ca39da086c10d02be0d5c69482a509c20fb434c88b301ce277473942a5821a02541528205067a04e42c842a582be0d5c6a085b3021a098c69482a510ba066c28b8a01071629ac2bf42a589ae34a445588a7096e057c1ab8d41021a049c39b88b707660a9445185ed07660d5c6a085b30d92378c5fc8ca30dfe071c14b8aab136e2f1c5e483fd155a1d6239bc3410c9e082467885350a8a35bc55a410d82be34a408684e107da0d5c34c88b301ce273c438469986ae154434c8ceb0e062a842e58302821b057c69484d700070d5c09380030e6e04322c8c2fd01d61642544c35715060e1c0cd8860949b03ac34a8a3301b612a428b87e08e6f12dc1ab8127149a039c6a085b3114e21fc45588b707660a940f481f1190e1cda526c12701ce0d5c18483050d1e1bfc14b8aa10aaa153416c86931a8216cc453887f115622dc52685ed136e0ecc2d68aab0a2609b46894a4d915622dc2f68a4c80070d5c0938003021b36041c3819b10c204345444d8195060c1434a84a90a2e2182641c9cf10b9000e1ab81271b3a000c544850519060cfc1c388a3021b15d40864c839d1a33c435286d305fa2f72544c3570b66320c6c08a0715120c0a6c0c1a31b4e0e2c159888a940f3504254868d174a1bfc3af829703ad000e2d083571a8216cc25b8127041a281c6c0887f0d920b5c6fb8aa319460e1c15882530aea000a6cec35715060c141668d8111460cfc17e4d81841a228a6b8c28311d11cde39e873701fa1d7c0878089010e320c6b386c5179135be2ca8a750e51357614188e29a83117422d870299e333c42fe87289a53271c0af4d118506220a152c5ed054933d61048a5a82bf025446188cd02ce22840af8cf51101057e6da8d71033623041c480db0a2e066c46488c50fee0ac415980eb102607140af4167812a059a67acb1f01d631720a2c1450495332648a81e705dd32fe3ae810e996b33243804c6f8aa20d5c651868f0d1a1b143638303135e12e4381857d052e172c62cc6670f4e1f7c23587588a7f10e429f4bdb8d7a) (ReplayFast.packedGroup 6 0x424658873f061129be035860114dd27062ff89c114a9360630082bb150d35fe0d78cae8def00f41d240618bf601841e68dcc883f0f7420f86f699670c946d18d871b11318e07b80e3102d28be07388768bab26f404383811cea32cc6bf85d501ce21ea2eace750702021c4de8cb31afe171c37a84a30baa2c7c07583eb1b3a039c06d8c628bab0e0404389bd196635fc2e386f5163e0fac51785d50bd6179c4a145d597fa361c6c08e4f01ce21c42ea8d709967171c37a86bd163e0fac4c08a2f129217ac1ee841e945f137c3008cb3145d35fe0ac89bd05c20e0464688f506a2202c2fe8b1501d60d1c06d8769108531561058d7e9017021c37a8381163e31544054e77808e01142e84e7590ae210442387e714fa24a25d2cba50d2d1f7e3c087de9ce7260408d885686471adc11783229ce3237c3648c2898670d44430833f1865362e35b8d8a9cdb2a5435c82fd14662a1408f8039182d32c66588a089cd7005400f8c169ccb05ac600868f060905c60ba817115420c1253dc5f314f5388e1c38385015a388a517c06b145d385e35b8e1684d31b0c1344ccb8d6e332a701c6b31c051d562fc87548a531af42944e4d873a3932016c3b70059316622e8c58945f03bc5174af19b2a2bc229fc4570a7d31e61d18c789c571adc7154def801e37ba683c6b71a0d332e2f98cca8cf717dc33d4db1841e36c267dc6b919f5398600c8ece9c331adc70c4d8f8d3e363a385c6b30e151d5626b8754978b011c5e245438d3e150a5c0c5f31701379e1738de699270cc46494b8f89aa2e3a6f8c0e71be10ebe35c83ae8a6314e429845998d5e16623e3c5a10f8d39761998a3298bb0b8462e4a7b8b2629ea729c0650481394602581210139393617b8dff05e1392e65483049c8f064c09649bd937a267261bc6fb0c0a3a4455449bd925e257c4148e4712531af437f80870ae626f41c2828f125126f65ab850d0a3e1af45a586ff070a0e1c2ac828f186e26f2723c35111e5390e15b809c82af17cc0ab4e39871a06746814d1d91de083468e45298d8a1b1c346852895a71ae45694e37841a291271ac2d71411185630a859e97c72f8c1da8aa4952306345484e33852e1e9a711c16f172931460c68c50885321ec06f84289c0f072c1114e01873a0e8c2d64dff80562452016c07103e201540164df38c020aec6b2822b0485359630082bb1aca027267fc2270485239e67f8db2853b180403584df048e092c14e82bb11ce1df608c81468ebf051c11588e68def16241ee848705fe1a5c6f98bc31b0e0b4c3af877d0441107e34586f7083d37ce24382ff083e1a5c5ae85591c9937c606c8e6c9bbf0e0437a8087163e25141f584df00d628644cb4d9d89be01ac2ff8a2e9aff07ec4214b1f8d72046c6ce8a511dc9202e2e382e1010e0fac6d280e7163e202c26f806b143235fc2438e4f1a821bfc6c387010cbe155c2ac892f1136304443c8a9f141535fe2e38d7e9017244c4058943127e21a444584870dfe361c380865f153e2e6429083b9094d2a7e0cb8a9e9b4b171c1f5894909be01ac50c899c9b3b135435c811b16063bc452880eb01b60ea262ac5eb1b3a3b141ee8c550d161bde37b85cc98ab15642ab80870ae61bfc6c3865f090e03ac602848701b62bec60887db132631544ee8197153e225a6cece4f1a820b844c0897b123e039c58f88eb0b120ecc5258b0510e2224c3648c7f03e207a41368d870e6a39641c44d8181ce21a26bfc3eb12fe28663008a1898c71f842cb8c628bab21d4432887107662c141ee85570ab218a455385d49aef0e7c1d185cc9ae3121c23045d39d8a17ac1ee86fb0ba535be10587e0996700bc01d8cb2990723d419e8882984b0b84513c2fd01b60e2e10281fb04161f22043c38b19061bd41c084a3010e22d4513898b000635bc4274a2787160e0437a8003109e128c04388b5190630945138895124620744a988ed16ae147c2868385181233a61588c3699070e2c37a83810946021c45a8003109e320c6bb8bd5070d320e1c58c2586a223b2548c19d0dd9289e19e833b184a262a325cde30c961bfa1ddc20315210e2e37a83810946021c001838b1072274c1c586f50702128c04383ba87170e2c4e983810dea000c1c58d7b10ae273c6418834885310a443d438b9af60e2c37a838100060d440f2883d11ea36d40d082e119d60bf4441833f071a33a41358a269a5300dc1e94aeb840a2baa1c5c6f50702128c1c543af893a047c263438b80060ebc1c58d7b18df0d4447a442981e2210a1c5c9d307150ebe2148c6f075e34a46b7c33f1ade21ca694c429075e34a46b7cbed11d934a62148c6f19e328cc63045298a522c42584c20b03f60082214cc6f161210a41d74af19b360aec1204429867e33a40d089cf06920d446da82e1085223ac35c8af099d306843de8860993f037c07880209613327c6378b090a2e0d446198860961333a41d78c9f0342010474081a10af6154460a8b0906b60d5c5f0875d02222c02674cc9f075e0684020835906b630546748cf11a2702a409943f787ee0ff42f583e299e330d41d74ceb85c22c7a674c9bb0719338614789ba997f2cdc1224c9f93a60eba643c517143a04cc013805a98df021c45a83af180706844a8c38707770d4445143af800621540438839109e29f41dd83af0a2e31bc41a43af8fce)) (q (ReplayFast.packedGroup 6 0x83431d429d92be20a41c38385032e062c158875f0e75069e0308b8f0ae60a740d38e2b0e363ac214ec061171e15cc0d383851a820ac40e788291c463aca0d3c3511741018614e8061034e258c4168385070e02b447a86c90dfe300467041a780c20a745c785730d7a32347154061853a26f404485fd0f0e2e3c2b9838104c6069c4b1882d11ea1b240308701070a0e1c0b782b11c8a39640ac875f068e22f458a820d0d5223fc4964061834e26f40448787171e018446c8787137a02242fe806b034e0a744e38385117a0abc106824a8ebf393455241a7853a1af45fe8b8f0ae61af46468b570a1a147c1c283871a660acc1588c01034e2e543b688030f7501862fe84df00c201ac50c8d7f14fe013c15d8a490492044c3af429d937a02242fe878706920d441ab88f5053a2304441864504122a1453c8789173e017c6554789950a17f41048a7914b60194480429d86ae0d443c388c1145e239445183510ff60d641ad835111be0a723c3c9571ce91dbe4e4883c8cf707fc2e4c1ed05ed0a765ab850d0a3e33a472b8aaf1a660e347468a0b0f521e1c05081ff000a07b412d41ff99921cd2044c089171e0a740ff4211867e2ab20ffc08912ea1af4108878d171e15cc715808903fd0846044884b0f1a2e3c108829d8e3625ca108c96f123620544a6897503fe08444588e7b05ed084644889730dea0e041ea8211119a2c7c14e43d58c023afa14ec9730d7a246c4a686e116ae18a431185110f5e1e044b58205119a24f41f3867b12e223a46c38cb31b460b7411041ff92ea06de532896e81131e345c78089036e234c4c883d5053a07fa1eac1b713222e3c64681ff8e36264a0f5c2d70d920e141c382b1031639643ae8a831bc61bfc2e48ba4836f06dc0f5878d171e15cc0ff85b31a820e141c380ad07aa39943478b47172907fe0db81eb0f1a2e3c2b985b31a820e1c7328e44836f06dc0ff81cf8e362e3a0dbc1ff03d61e340e781b711361dbc3b5c9dd09eb036c5a141b78f1a07ac0e78b8f0ae613d44cb81b7128e1dac3b7c9c711751dae03585f9070a0abc12580db161106de4af8829070a0e1c57d81b689eb0e141c385d50312251c26f806b028e040454188f283ff07ac3c681cf171e26f40ff829d083f21ec4e380e711790a762b9829c87ab02b437f8c01051e1dba14ec6bd0b6635045a586ff1d960e120ffc1ff0bca179c2f68c8d1332252426f806b143237341f283ad145a26020ffc1ff042335042d98385070e065c0c58adb137507fe64689331a8216cc54f89c7070a0e1c45e82b10316075c04686ed0f9a1f7410881ff0dfd08463458ce3077218b42d641ff926615cc38081ff0cce106c2c58aab0ab60ef42438ca90d2d07fe157882f0baa25246d2860100d60a7406d8a8707a907ae3c68089171e235c38d88d9118a1fdc4648928839f2e3c42a871b108d02265c781cf01121c6c4c84089839e2e3c38d8088836f062c0cb83b30bda175415887a307ea30743d840898f1a2e3c0e78ec71a821b6c2b9892f105207fc45d8211036e265c72b8af51b8a251c1d98385070e34fc05681eb03e607bc5a4876b0f12069c04482b4836f2e3c43c81b7125e35042b9841f00d62a04080811b12fe121c55485291d56301220fc5e70b8e2e3c37a8381128e0fa420f897f0d72135408d8b031de229445d48e0c842322ec4148d41070a0e1c61b82f705e2065c0c58af503de1a3c74b899683ff1b6c17080e710f207fc54f8385070e0abc1588211132e08bc6c580db026e2c241204211831620a449784f5101507fe44d8a690422036c0ff4ec7839e255e5c7871b10a91756582826d1795073e0e7899312ae249c410878d1251073e2ea878d171e15cc6a083851d8e20b447a86c9039e1bfa765c28f1c453b1e35e8a651c571bfc1c28387051e02b4600876f856a1dbc0d345d59d8e175464689928bab3c0476582ff0dea0e0417085d5191a26646c58e2b022603ac4214ecb991a22f2763c78d108f1f9c42088471252215a6efc017001e205a3c6c78d06a22e845c74c37928e351445d4ba18e3623ca3c6cb8f0f1a14141a88b5711e928be1a888f506ae0d2417085d5191a351c5174b8f8dea0e04001808710951e361a888ef1bbe2e3c53e835111d236d44de835111ea0d6c1ab83511146028c43081b70f1a1524051886111be239435e86e10c521bf45ab850d186e2e844754ddf971e29f41a888e907da377c6da4ebf80d629c26efc35706920b842ea8d471bbd2e3e1a888ef1b6a0d44474835906b60d441a48a7d11ca237c3fd88e311ea17b41d986bd16ae1b34370851f0c46282c57d809f154e23ac1ed811b171e357a75ec2e104013aee1818305043e08745234eb7879217fc10685c10d361a842cb8e289d6b147c6384cdb8aa2336a755c65f0dfd07fe01081ff11353aa6353859b1ad13a9e1ad835913753a9607880df1d3328cc3f64c7d955e2d5c21f84e718f93a5e6c389ba9d2b040454a4e91955e2d5c699843f0f553a3631786270f5d3a0e24484a8824b049451f47b18e9e1ec42384e7f8c8616f273ec0f701c6219a3a9c55b0ea61f2a691c1091a4539ee0f581f303de0bc45578d5b19da0b543b84cb58d9232d45414e4f81c603dc4214d239a4628226b4c8cb1ad1367607b87e09b1303dc07180209963139c24684b88e7f0bf41718c2a8613) (ReplayFast.packedGroup 6 0x2da2526c6a50e1928ee1748bb4945f180410483c9173d28b605b8e43048528660808549097d26f66398e7e937308bc6e449579d1212fa494c1fd048523fe4ba862b12dd211e3d486c11a2d1e7673186e08f2307bc6df4789899e329a1dac9c503da34320fbc1f31a75073e0788c94829f073c0fb800d134223fc375400d83ee073c57481f7039e1e7443e814f0f220cec44f81cf03ee24dc4b38831001a0ed40c68788829f07dc0e7879d11b6053c47b47b189ca2b820fbc79d03ed100e266840307d11e760c983b48e670b3c16888c083ef07dc00689d31841095e16b886083ef095c0fb853d82be22f20fbc2570a7a23fc0fb88b48a7b095c251853d07da1c5445d82f116a61a3c16982d50a3e0bdc5f28aa5149a1b8401585ab0f3914f638a88bb0a7a251c0068387033a06341c282f11a8a0b4c16a8aa505ee2f944238bb28a7b0e7455244178d9a1a2c2c4858f0dc63ad437043b5801a0e1a194c05700aa3aea12bc41704ae0ca4006899d0e2a255a194c00d0f6221943f5886b070e0e14366818d033a14f443c885b10c21b0c4dd8289064a0ca434a82df05ba12ac39983ad076a0ef443488750c0232723d8c33b0f6231a447986c305c2128c63286e10c422d6c10680f1193e089c1dd85970bfe170c0f183d3084a097a3d8c8ff0f621c5463388ff0d861b84310862b130a17f41dd8c608f6323fc38a88ec882f095c170841710f6037c62a82fc882f095c47f8cf1001a105c43287eb10d60e1c1c2818d0a7a216c3b1c2e11371105e38a835d9466327a148c5971885095e4948763125200344e987b1029f1b0c00682d7185216cc182830306ba0c9c192814f070a1b3437081030522072c20b82568ec720b44b1893311b2053e16b800d060a0c0c1ae8387070a040c145819d15221d643b18c4d064e053c5ed84ed0951095e133825692af274c4c5492991fe353c47648ff801a274a423c6cd00ea34cc1588a3a8f631e8c4684789870a14f603a86cd19d100363c481cf15d21e240e7800d13421ec429e85170dd514f658c853c8f631e240e7800d134221f419f8b270f230b8406f8d7905f914f63c481cf11fe1e240e7800d134214f4378898304de0d243c88b268a7b1e240e788ff0a7a211c3d8453d8f620b843c481cf130600344d0826f069214f474a8e468a7b21f429e833f0de523fe45f81cf0f122b8a423c2e10f12073c4c183491d2a2c023d8c1cf164e1e2647f871111fe1e240d08c1e8f1324a43d8878900823054423492992520bfc47f871112a620743c48847839e211a494c8ff0e221ec446848ff8f1200340af484785e20e34168828d02da352c099480b938e23623d8c9c70f111e4e476834b11a11e461708e6c8f131e441b6871106921e2438789890f262c023c4c70f0f111e4e17086b315dd096621882588f23003445e800d0f221acc5ba898b034204b41708b0a8f2300343c6c8d90eeb0d2c47a436d8e1e22ea12cc01d1cd5022e2898b22801b073c3c9800d117e0a0c0e788f7001b003404581f79a5e2ef2045c793001a22d45d58793001a22d4456878d05fe0962006c7b10f1a0bfc0e784a305e22d4c34782d105a60b5428f82f702da2f945268aa50dc200ac2d580fd001a2d243c887750f320db41e0808b17c607da0b6c16d185d1ec63c9871511751e4e0e787b111ee0d341a7834b11b60b840e788f70d8624dc4b3883114c21b34371887d0a3e1e4c575889e8f630d243c687b110161b0c35986e30a2a298456f8c6090171c543598a6110f22b7c64f47b18f1a0bfc4728d4f11da09660d08c35051a09640bd8d2484b314540e782588f1b1e343d8834b175623423d8c78d0ff6239446f88c111da0d4c1aa81a10a2a15fc61a86cd0dc62d8405886bf1a411e8e38a88d68f2734cc6748c6b14151e3638a878991e60d2c46b476b85762e1a13ac11f152901d628f8520805309dc13a802900e9148631786e68a1f27bc34689e884b30db4287879283a709640e9429d853a04ca287c6cd0dc61b9c5b08c5b0d7e10f439c41cf839e1dac2908385070e02b40c687890a420e1c0c68193070a02b40e780870ae620b447a86c90dfe0a3c28747898d7a2d5c55786ff0a1a147c147860518ad1db64dd82b5100635aa290c1cf0ed60d441ac87fb11be23d45ab850d0a3e1e343c488a305e22a94290876d18a11e361ad8d3319d238e23c4c1cf06a223d45ab851f0a1a323443088df0ff60d641ad876b110614840ce8a0b1ab634723b6cdff05ed1dae5fe86bd12c514a663c85b08a430e3409980a900823a9a0e7c0870a422e8414181ce8a4314846198385010e0e1c0c685730e3614a23afc2dd04a62a8a287cd411816143a294c0ad1a821b6c497882911e61b2437f828f0a1d14860438bed1741143e2948c0f0e010a7605489ba83d7079452541cf8e3622ea0d3c44d1a5101860d3808900c21e1c5c786f507020a740e7892f1052257c4a3850f117608343b5889b11e60d4436483850e021bfc54f82af0562036c29085f3132e07ac32f88d7163e25fc2438c11173114866688e5b0495143e4af8829125e2cf472b89c705ee1d7c55282f10a42143c0f287a9075a0ed4347869305a629dc00689970efe17ac6c3865f0442173a0e7c1cf00c10a760d380610f0e02245c7871b11e60a7444d876b0c770a0c45d429d86a201ac2ff829d1176))) (q (q (ReplayFast.packedGroup 6 0xffe28b875083770ef439a4167933232344cd406791e206ec0b3899906660b8417e803900ce038c605406782ce06ec4cc806712e23974644871f17d506ee36181bb040a083444c8a63131d06ee36181bb02ce33cc44c86e10c5618844c7899706df17f41dd41bb991206ec53080e312e106ee64487e314c203dc4b8406791e2059c2ce8c8900ce291419989990376143c4b840678b3a322403381bb12e21ae40b382e1104e0bec01c87e31476047c520834906e20dcc4a7836f13361b24040823b04721d8c58a884907fe261c38f89990a4628a21ffc99b093a056435c85730e0215243d883af187e0ffc060808308a2109433c8689132d167603381bb02ce006c00980fb066228ca0ddc16705c223c40dd89990666303a27ec0f70fc506ee0dd84cf130e03d459d8876837706ec1e1c0f717b506ee07b80e30fc6059c07a8877092a1ae4170833305f623c44cc83c319ca2cec4c389590b3a06ec35643c382ce0ccc4cc88f10d860cbc44c80f510ee1ae427e83c3079e0fa44c78a6513361e2459c898689fb03dc07187e3092a1ae40b382e109fa266c1b98b951972078435644fd82ce0cbc44c833313320bec07b80e30fc60b8427e8a65131d13f637a84950d72165c1e486ad07d227cc27e86d90377089c30f406780ce03bc4b8406780ce13544c3816711e20b840738877167626641998be280cf059c41382e10402253c0dd86b902360c7c0a38ba901ce036c03387e310ee0fa40ea8b03090a291419989e913312e963158d0e82cf021c4c38ba50e22242c0b38971029e214c0738c05176a0d1a602c90b02ce30144b84bb59216059c4b8814f10a62e941708e0301d6024403280db0f9a1f8a0b3c90b01ea21dc60880f701de038c3f18853044e064c0b34ba592162e944cd8c1d176a21da60ec90b174a053c07a8970983303bc0444ba5974a036c4294ba59336242c5d2897100c3053c0304ba5921603dc5d280ef0fc621dc429819303f6089c0b3c853025a040418c834902cd2ed65f688f0810f242c5da8573010e25c407a88771bf623c25dac99b176a25c407a8877121630644cc80ef10a6075e0eb89ce982307ec10580e30fc52ed66088bb498331c3c4cb4c118a2a297c4784c05829e30144294c0f85fa00e45edc0e317b5302e0fd87e2980b0b845f1c2fd01b600e45edca330fc52f1617382271ca6380a5dbc0eb0fc52ed64cb870f13312ece4ad88250f171b0c1a582d71bee0e1c181832502d20a2c056878b1c0d2e9607a80e717492e9e17e82e319112e964b8814f10a52e8638d8996972b1b5c36a8ba6801b128c00680608e87064c586838d06b60d6417b8743026529ce5398132971f07dc17b4b8b8d860b4452f8d5b0dc210fc3d585a5170f13a434b4abd9a6601d436687a88ad3126c2618abd0ad2000a226c5ff176d00de01b844d07b12dd616886c90d2d0176107805c926317dc6c78d46822b127408a84c882931b241938aa30292052c498410f860e0c0c0bb810e96d31ccc1774b6587960f0c60c4b53879234142e144318862007c00a801d074a0ea425a4b4986be32d25a3c6c30d2d293e0f281ef149d2d0e57482fc967b218c52280df17152c9e35f86230dbd2c8e615886e963f0d445804b0b84be078a580c6bd16961bfc63e838495f71ad424a86ad05c635a23c3c78710950d8e16b8303064a086c770417586c60c9c0ba870095eb34cc577c6e70a321ea2575c6b306362b3448b429386c20c9414986fe95d32b8468288a493db1abc4f64ae181c62e2a25dc4bb0972042c5e2495d9a66345a3e6c2271cc11e9635985f70f49075e0d0851d16ae30d41468041167633b437386e319fa15fc60a84390d1a1afc0bd80b11416075c563839f0f9a257256dc3b30bda289213ac2e104e929a65348a44953f18ac5644673845a19ca54acd5b1a66225a514c6e30d862d9444149d98c561b9a468c62b137d16e652588ee851316e435642678d861b841928169070a0a2413389ba911b08342fe824a8f4707540ec831a88b306f47088002876b0f742f585d083870ed444087a303850ed61da84590dea23444464459876a1bd422c8715153d0ed61da8ae111a31c5444d4793887616b21dac8ff076a1e4c4e989d88f270ed446881a10f2523461a583b500822b6a22ec45d1ba619a21dac715099e12542b28a2902022ba45408aef11a220a4497895f076a22ea468c0f5025a064c43c48c983421dd41c341c391a230d415882b311921fdc46288c1198e070a446c4590fde223444988950212068454a445995de2a045748aeb08b12bbe1aa8c4a95d7068460a804114ee0e7c1d089b1123d1166491881d12f2042422c4ae9833a3a02570c89513a60d2c44149d993b223b256dc8ed11be239453b4a918b92342a22cca9108b2116c25f4a9f91ae27644794a9582620e341c380a906a60d544dd49d98d860b5c1a589d89523075c3ac87cd15221b8c3708e8d091a139c25d4a918d1a1b042ae84ba95030d4c158838491ff1bd40a78381129a2054448897515222a044b6872b152a23fc4584a9583420e3415982b113a605b41418ac691ff053c4ba88e90d862cec370886f0c4223fc2fe83bb18552a060a78a809523053c448891b102a253453b8a8592da2a0638a8972838730240e14a7783420e341598d3113a529a6071838a92af255c438463d8c7a) (ReplayFast.packedGroup 6 0x178c03343ff8bba019a1f5c5db00cd0fa62ef806686d7176403343078b8e26920e0c66d00cd02662e389cc812f171c2cf408f8b26019a027c5c707d501362e386788097171c30140498b8e0fa200cc9b500cd005e2f78066801f0ffc27e808f0132025c2448a17001e03bc3f4400f87fe003c025881b011e026404b8b3116a9003e0e08801090a20042ce804b10360ffc00c81c1011e026404b8489142e03bc6ef81090ae6013c007868f0d7a13c4504830702f60a542ae836b0f2a1f42007c0190092013400780170dc22094026861e809f0ffc00c808f0132025c2448a1701de377c025881b0212003c00b8a83009e1f3a30fc62b105637d4411459d8ea2013e0e087151055012e0478099012e122450b81c107fe013c0258495099e2d0426286b10a921b62271c7190f9d122600c800f002e1224271880106660cc4470882f14c21f82271c48907fe01340248019001e005c4708df7055e0bec120448989460064007801709c620140308489105e006400b800f03821c443e744898032005c00784e3100a053c2448c230fc112260e0859d101a003c53085231a4e2d841d984888b3b053c3f4804f00920064007801709be16743f0852310562d8423b8cba8b3b006461144e383821c844154489962a208a242c71f105d07061ff84fd07fe121400c8017001e219c3db81c10d3e1aac6938b3b105e138c244881a89c70ffc027804b099a15240a0861e8913323c30f41c18032003c00b8867090a1fe40e0879d0fda1edc28b859d05fa2c6440d84d7101a2be424444858032005c007879d0fda219c3db8517038220140018a010a9212a4027804b090a121c271881a8f6f003c00b80190fc207044248df08f3b0ffc27e80ef03830ffc04c8097011e1f8c0e082f10fe9187e00c800f002e1eda0e0c019001e005c6ef81c10fda1674272814f106507060e0861e89c71ac426643298c421e720e0c1c10032005c0078805104e0ffc04c8097011e207c1c341c1812e023c19480f503810ca600c800f002e219c1ff8ddf0ff2138c40d859d09a22034413804d0092201c408813310560b241cc8249069217dc1948066904f21243fa88530032377c007801710ce06543f0859d104e1392429c8490fea00646ef800f002e219c0d08833900201340248017106609041248601161121264e383fe90670b2441548278032128c61544e387fe00646ef859d001e005c43384b709c6128c66787e1185613f2412ca1f0f91198e558802b0b5916762ce80190cc6377c007801710ce013c025861f104a206c2628549104e1ac43a8c7511065209e1ff82ff009e0064007804b002e280c0918de10fd920961ff8019001e005c6678b1918561f8240fc34b16a91fe600c800f002e0ccc19888e1105e1ec659d87e08b3b00643318ddf0b3a1ec440d83ff0132025c0478a090fc70b5c5aa47b78e261f3a3d8c0190cc6377c1ff859d103604241ff8019001e005c470834b150620043e787171055167600c800f002e219c3d887ed029e1454400859d105d1ec6027804b098a15241ff8099012e023c50186b10db31b644194751812e023c04c83ff0db305045aa466387fe13f400c8017001e198c3f688670092012c36c8147031206d43f08517009e012c58c8b970af51b661768019002e003c33187ed10ce013c02588051be21f8450085170a922c64262881a8cc703bc30fc3ff09fb271c3fa43ff8ff2026427e86b3012e3bbc3fc84fd07fe1acc41986c90096013418c834910561ae440d82790e42207a2cec71d105513f61ff84fd05061fd227ec7f9001e31746ca4489841a208a228c0610fd90ffe04b808f01322d521fdce571cb234b417b43f380d6046c15c8a431c21029e05383fa86830d044fb43c38412382209ece11027a290a1e0caa506ef00ac17b437583ee1ea215cc4d716e509f652782ee844b017c6c141b9844e24a20d8ca9112b9019e0338bc1117102a617b81a1025a04cc1c3838d02ee02a40128a3c813714543734087887e15fa033c8f1010e261c04d890b00ce23545d98ba11331021e04d808682cf1b0428486de82831b24506409b932e026c478833313321b0c198887716721c844c3409b8136263c0b389710ea2050403388d504fa261c0ca895b1256209466780aa82cf28c407184fc8137026c2ce89988137026c1e189708137026c28a827d130d026e03388d50136059c1a4892b104e2c6425484ad12fa121434a848907720ecc1828303128a040410d81b113360ddc3588375010201a43848403049106c637f8b271c65059e36188f08283214c06d8a33176d026e04d898f0282214c06d84508283026c3a883c312e21b640c4806711aa256c49588250282261c5f484b70157145c099812d143a2fc4588857b07fe0fcc0558105004e10d41e087990f6e1d3c397855f06ca198a0a0c71f0e32059a04dc61f0282214c1e189710db20624413809b037206c443b89870a2e12b40b1c3bd00b5026e0a086d90126026c15c82251132058c0e0827d8e42265a0b1c15902c609f464442258572050436c822502b22e9a15cc1410db2081410581fb11321f8c06f82258136024c0e0871f0e322664532899a82831b644138e110572050410581fb01b61f8a0a0c0eb01b6050411287e28ea3263c43b8ba701be26ca36cc3990c3f0b244cb459d8e3a265a228ca31176d)) (q (ReplayFast.packedGroup 6 0xa0473e8a1685030cbc54741238bb60f94091423591da070c0018907066a056414188b5151e3182001c989131623b4361829d109e1b84310867f0702070c4a9892305820c2c0ac80e7116a20744a08895130a29e42fe805f00ca2e7c1218281000608d41e94281884a01fc14042358bfa0b0432881570b7e120435485970d12380c1558234912b35145c589c8903b18046a1430b931623b414e884f10e629844b6881d05a20c2a140cad905012076476898b10e629844b6829d109e0bc4185442785d2109a33fc8ed038608140f289c911690a760a7896d053a03d4733429d97aa20744a9812d0386098c1c68387051a05dc14e43c595be0d2458641c393162254516867f13161b6c39389890bfa2ef445a820d13c20f14427867f120e262c36d81c305c225c447349e1878a213c33f8907029e25b45de88b5112a262c4c489e1131a29944c285fd1cfa35f41dd49e1931619fc4838bbd116a0f14427814f12da1b6c73e8227038525e61ab8b008cff25e433f8bbd116a2624164888d162a00bc4f04979930a262c44a862b131228344bc467f977a22d4198887311da19fc4b68a61131525e638b898c8cff19fc4c588950c5626143108989177a22d42fe83bb12f1276e0fd82290bb2276a506caaf131525e65de8e7d1169219e32e8484878b26245de88b501d6036c4338a0d130a165c74d80ef078a17f449643c5977a22d407580db10ce28344c285971d36262c077896d01ce21cc4f08a150bf60f1431a801f18a627ac4bc4a0d931622543158bbd141a22d2516c9850c5619fa515c5ff15ad28a616b8b46942b2ef445a8a1501ce21ca50bc6bd13de25b250ac98b177a22d44c686bd0dc6262c29180ef12d901d635e82d706be32345418aaf0d9a01d40624a0d81ce03bc4398a2b12d91c462ce806b0e21282640f879d00d60f9a33fc67f1315208e11782c9159a235441149fd8e2e241a4f6c2990cd1255e035895703fa083c06e89008b8f165c1d54017802e023c2e349e185c60b9443349cd8c8219b24c5c9e113162734610800293d313442f749e1939a241c427898b177a22d44f48a33067e23b443989ed13c127de2cb834493db30844c549e9977a22d44e68907109e053c73e896c93c32fb44c649cd981a262a3afc69b03c20c6a0a4c75f0291272e46a8898938324c40a349b9845e164c3db8019063e01445ec49b59046019446a49b3872602044d2c1170631266e08b809c9333042454145f7846217dc5bc831a932f015c596498f81b600821f9c4950bb61ab2007c00f07e504f6007813c88b3003c22c4825801e20924c3c00f16c925f60078e0a92e3003c575495d801e2d2237bc00f0ded256e0078a2c92b3003c75b476b801e1daa40cc00f1031255e00789c092ab003c6c0494f801e35924a2c00f1ad124ee0078df29273003c77b47e9801e1fa2498c00f1c211e76007879c8467003c1194711801e1c42495c00f1c5124a60078bf68643003c190491d801e255248bc00f1955187e007861e8577003c15d490b801e305a1d2c00f07490eae00783aa8857003c2154901801e2922216c00f08590ea600783a88843003c21048f1801e2472068c00f01a12356007894e9173003c49d48af801e245a44cc00f120121de0078a14813b003c04e48498a3a2cd2040c00f010120be68f811b175113b611483fe84d31b0c3708a5f04d213b474648139186217c6ec88d68f131554600857a898713442614531801e204c62e86b3182d1146007838109c6205c37a8003084210ac216853108a1138e27188491085138e41787cf1c761fc40a7812718561f840c981d7070e04b443383490202138c470878906960c744094849905e21243e7482f9c7a003c0a78421085610b461587e117da272a3c4c82f102d138e3e784e3102e20140a787ed059a1e2407a82f10fe11e261d3869f102e053c3f687890fca1f8407c819318ba042409648538e2e0082298c57309b614c42184849801e23843678421085610b471e8713100a053c61587e1105e39ac62e883386962c32417c6b30d62204c59887e490571ae4581811b09aa38fa413c60108f634d2339c5d90b2608bc1f441b18d7a06c2033c67300cd055e0ab8066904b2bec03348239262019a3d2c7a500cd171e4f680668807171c201481f9372019a40dc5c712ad192e325806690333aa403343098612019a191c32300cd20466d780668c2b171c30a480d9b16019a403cd4700cd20066de80668ffb29ec033460b8c16019a3fcc81900cd1fd66b080668fd3386403347e393fa019a2a1c54300cd1ede6c780668f3b278403347979c2a019a119c23300cd16662cc80668f2b341c03347559702019a3a8c75500cd1c7e6fc80668e23385c03346d99996019a35bc79700cd1ad66f380668d5f22bc03346799526019a2f0c5e100cd19d649c80668ce32bcc033466b8cd6019a337cd3d00cd19b658980668c3f1ff4033460397de019a2fccc7700cd17de63a80668beb2ae403345f39582019a2f8cad100cd17be5338066845b08b403345d78bae019a114c22900cd08c6118806687cb0f9403345e38cde019a2efc67100cd166e2cd8066845f08bc03345dd8d5e019a2edc6b500cd17662fb80668b3f17cc033459d8bf2019a2c9c6b700cd15762f8806689fb17d403342a38b8e0a8a244c5c70ce908d62e38234890b) (ReplayFast.packedGroup 6 0x18945a04a3581de25dc29185170dd62682468c0ef12ee2c1c4ca83b311a2268451a833f10fa267c25685170e352d1e1998a348cdf1764117866e968b0a5c22e4b4183d2270a468ca35160e26545a0887d067623dc468889e968303bc4bb8b318a462df2587c7bb1da52c1e58380ef12ed2c1e4cf8b4113422c3c25180db041a03ac3e785970b8224b407383ad10fa148c5988b0713052d0606d899f13ee3a8a58bc1e51039272e58b89ca96630f244bb84d70bf601ac598888d0f9e0aec1dd81190c42051c04d81ae96632b8c06d88be95132a445444b2d81ca03643e74b1785ce0ba43e747f98db2044c3fc4b138bd633621e9c42507a61642584c08f0b3e083470e4afb902a2bd613388e893ff08346be81568a5f0b8470d44f990de274447444f78a9227fc2b2449b8d7214bc27b849b09f2133408d84e495e707c41db85b08a8f10bc2a345e38bc607041be41bf840a08bc2ec81be894b033c2524aef869e330a575c5c30d522c5256cc5db07ca13e2556c52b0e5e1efa507c97506662ab2019c08f041a167c507803312592b464df88e8958f18ac5584ac188ee1042133c2d7069637dc1c380ad04cd1c1e3838688957b395c0fb46d38b261b4a55cc7d90ccd259e21f86051369258e31a8d528cd7125c29689a6898712542ed83e5098613f4335482585c2164c35646e98bb612544b346d1877e1e6c3d446579032209207cc0f90da2237432b81e5041a272445240f98dd2195c07c8963041a21ce03088b088af115c439484788ae211a15bc457056d2a6622b8cd480eb115c03a414988ae05223a1c4570e850fee22b83fa8157115c055478b88ae1e2a134c45704d106c622b81b08153115c0544a9388ae2bd2544c457157929ee22b8bde84cf115c133441788ae105a53bc45714ed29a622b8e8c9387115c4e1476d88ae1db2533c4571d2114a622b852894c7115c6814a4f88ae3142524c4571c45291e22b8ce89377115c4dd409588ae025251ec457151128b622b8e449437115c671488988ae22221b4c45706d1069622b81a4942f115c6e74a1588ae3642506c4571b41282e22b8cee93fb115c6b349e788ae345a3a5c4570e95278622b8d30818b115c062460988ae18224dec45717c126e622b8c38936f115c50549b588ae31c23d5c4570f55107622b841c8e5f115c397473988ae1ce23ddc4570f751ebe22b87ae8eb3115c3ac46ed88ae1bb2046c45701191d3e22b874e8f53115c3d4473b88ae1cea3b8c4570ee1263622b8a469317115c563498788ae279a4b1c6e90cae079407c89c900c223a24a6c20106e220aa3f1c801045e29041f346d3845e1f8a368c6d301f21b44458867f12e51b4636889078e3a22ea368c6d10d42241c34a82d109560eb42de85fd11e5241e4f186568da7083432b46d18da61b4461e46ef8666291232bc6570dde1b4c3508bdd0b7e21b62fe88ba8ddf1b4c36886a10b421bbc00e801f002a0e945a885c28ddf1a8432685c3075a03e4178869505a212ac47446578d4203e432b8a7512e5195e35282fd06661a8407c86e900c226da228c785003a007c00a845081f31b443698c730d421bbc2de85c1157e19343208657041a007448380f88ddf1b443698c730d4217f44a685c30c9a1bbc00e801f002a241c58b80f981f20564436494d8bfa0834491cd051175241e06e802090db1b443698c730d4216845a885c30b7a00e42fe81fd10f22dbc070842086031a4c18085d08a0313ec43644ff89fe140435648ed81ce241c47280df01e223b440247698bfa1da2483c0e711ca039c0a780f101be205c476c33b151d239641b814f110922b659d887890d7083450d445b94ba26721c7c2e10b3e083458a8807045e0e3c1214457924623944b1845711da253222bc457120e22b222bc8e512c6248c22d84570af2147407a886a8cd711dc26c856107ca19ac4c384089313083431a4985841a17ca4b6c55d011e2a624b3c3e50985257e2b28ba287d3166c11483e88157065405549578bb226e2149c6c9052505d6364817492a701146224895884626f23b5c0910ed51cae300889488b3024c22c47238bfa2e4233fc71d0cfd15ce2b987228e4f15cc39344e18ae61382272c57309c9151e2b985468e5315cc39445858ae61caa240c5730901120e2b9848288ff15cc23f456f8ae615ba2b6c5730ad9000e2c28002837b06f400141af835e000a2b0c561000514be29780028a5b14b400144cf899e000a26ac4d50005137e26f800288fb11f400145838b06000a23cc479000511de23b80028acf159c00145638ac6000a2b2c565000516062c0800288eb11d400145378a6e000a38ac715000514ee29d80028e431c8400144db89b6000a29cc53900051c6e38d80028e331c6400144d989b2000a33fc70f0e3619fa301c64d0c0523964af870f11ca259a1f4c5db07ca0fa24a0c20902ad248e001895f11ca1c544b348e597fa1b24472490785e20b4447248ed8a2a317a45ac4dd12ad22561648b4490e7356c577464b86be192a33fc67f1761213e3de88f48cff2b8c0018b5903421ef41bac8df0342305402080a886172dd446f42b786ea31c2155c01b002603e214ec2bf056e027209dc931045604ec5214281936a00620e1c20519e5000e4c481c3000627f20e1c1c31ccd08d6131832f14d1070e4c5898d046a21cc0e18003120e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76c09f804900ee04f409d839911aa0dc41b980650ae609041258227062a012c07c83971216034c35685b50b6e2a5c06e84e1093620aa1cbc03b006a23ec23f8447088a2a5a04bc13f00ee076c09e813b0592375c38b871d11aa0dc403282410496089c18a85fd0d0a2db401a8097064301244928320812f0124270892901a630fc415842f012e140209fc13f0592207209fc00f09ba0e5c4d9822712fe04fc22d439789ba003c0358077027a0e041cc824106920dcc113857312fe0e5c5e88d4c872f25dc5968b5080ef04ec1cb8391040201dc26e84df103a187c09c8a8c8c3f15cc19c897f08b725cc5f3887880ef04ec1c8820100ee128c27087190e4230344a38281840226744cf8b570a4625fc0a2c1db07ba2d7443c8101147e04fe072807981b2008203bc13b072208041cb81db027a049c0a2845b0226045c09f82410496086c11582270fd2012c04e87170e3a1a145b6828100ee01e4188861f0d22250c4a58a6511151a466d18ee91329187e54e898288b704ec1c8820108b613843908c0d0365116e09d8a8d072228fc10081db09b603b4190c0dd05031f943e08ee90f9d05161cb814502760e4410085fd050204e418e81b30e62303425884e086230404739894905eb0f741da869109790a062fe813b0de204e40d9ca8d0ae6136c4b9413b8d520ba4173828103660904125813b06220c341cc814706420bd42fe85c30c421bc422d882f0dc21b0c6a888e888b71bc4310845b0e322674557850f165a21f222dc6f108b50bd60ed87e905c20b9c38882cd0f62297417a86010e3a264c4a48e2f15f221ea17ac1db009615cc19b833911760bd430f81ef1135187e30f88748f63076c173871105d21ec4417871d009613744b9482f92ea03b442147e98e42137c02547b19c821ec40768e8f12ed1ec63d888e08e23076c38b87190e26012c00784dd0d3e23a4720886f167625d234fca5d1c5e26045f3887a864300ec48b40a3814621820d9c69f064208f435481b30076170417082c911760b2416683811442277c4c8461f801e137c5f3897a83670b2417381b285030b8417482e700be1fc403288e100d61f040ed869f050219fc38b87211086272c77486c30fca1b8c0a985150fd90a0617482e71cb508ce45b89c911dd076e3f482810e22251c2c9822f0fd223cc119882f100e187c18f834906e60194089899f04821b2437f865d0d6e076c01c83aa905f1fa411782e905ce008402f8de8846708bc569811b14822c1c1738543046625cc0108991105e039426a8af910f12c1e569811b0466387a577c8010ff21b4c36c8543100e0f9c03282ad1ca12b162e88750908f1b8c2f685190dc2188c4238abd13cd2ae60bd89e4955727244794aa189320ea250bc52310f109be0a784a304de03e404441e793922bbc0f387351436285a515c4a300c1286e15982b10e75283e14589ba935b1c6c43c47a781d61f823a0c67f10f10ff61fe805906be23d402c835f1af623a2381c9c7036b06d4381473f87de15e20dac1b507fa01641af8ae711e906d602c835f10c201641af83570e8206d425180e3199a1cfa0daca0f00b21e9c4d686f906be0d5c3a083fd069215446eb82c9036a34547528ac50a2a215a507c05906be0d5c46e49ad80b20d7c1fe85511b2e23d23d3c05906be23ca3a0cca511b91c0e02c835f11451a36047859f157e13b421545cb841e28aa2d9caab0af512ee295857a87fb01641af83571a990f8619988dc8217283c42540a58c821bca02cccdb0aa212dc2d98e93135a09e43818aa102161a3436386c50cba0c0c25c821b052e0f6c2e583ff18b217942bc80a50e9e023425d8a1b0e821dfc21d83fd00b2001411140a58aa209e436385b3096e3a4c38186c5135a042c5508303052e1a3425c85cb18b215e410d865d07b60ffc2f283e11a720ff421d87a681430284052857c955702bc2bc43e18aa209e4381868d0d8a12e41f087a115712a9e07180f7084128465478a0781c6367249bc8a11926217a423cabb0c460bbc69f8ce7108d23de33f8728906701ac4a54615813222fa303c2f7117d151e2ff8a5489531afc37086070c0a2c4a219c3dd00a210ca04cc833013212a442c814f12ee03dc07184e301ea21f40c98b0d06922fcc51f40999222370404c88f71341026643e891110660b842548b070c721bbc1998e5d12ee32f413780d3019e20345088be713061ae4356861501321bcc212854691ef23dc488491d8d7223545bd891c906720cc55389111b8223de43e88f7167624da419c9a1095221645038977160e244446d8aab067e23dc419887c960f0ccc555c0e3146603dc3e74aa791b623dc2548a0712ee2a9c07a887c954f0d2c5868858946b37f40964a07895221640a78a07180e2682503c4a910b2053c4888dc1166221f249bc721133d23461ee8589076635c45ae8da30b9a2a9c0bc829715561172254c8d1129601ac51a83ad16aa12a44cf88318c0211dc20944a981de25dc5838995146a0ef41dc80e710fa145c58e89a1164e24dc4188a071d0612a40e2848b1385116615c811b08b12c76077897711a2252c5aa80e710fa145c51a83ad00d62d1c488819b0afe119c58e841296ab23444a580ef12ee137c26b8ed513052d465f3887c88b3116410a4b4985c208bc6cd879c946b039c43e80ef12ee28d42564b418c5a) (ReplayFast.packedGroup 6 0x3c09b8144801f01dc0ed807906420084007811b0d722b4c520804903520c6452886ab099a00e426a8373085615ba010c1d900ee034c0d481010226008409c80390fca121c22a8b1b0f9e1c4c421413980f20c8404082490272180403b81fd03f2076401080d3035204042f281e505020dcc4cf845512fd04e603b81fd03b2008406981a9020201e41908081049217940ed81e500961c5c09c8b5d08aa371a09cc97b15fe24fa010c07906420204124807703b600840fe833900f20c840408021049218044bf81d9090e01e419080810492180403b81fb03fa076c0f28719046616244cf88bb16ea23ca010c07701a600e40d4811303b601e41908081049207640f287e502721f6c5e580208273076403b80390226040403c8321010209240ed85ff16e21f02069c31501a604e406d8392862b01e40ec84a30e56138439040d380f20c84040824903b2128c03b81db03fa034c39584e10fd1034e03b81fd03f201e41908081049217940ec81db03ca012c26f828106920dcc069897e85030c640808280827301dc01c81388503226c4bf8991153e115456e899c841711f402541398fca01e41908081049207640ed813902022d741ee80218f82180401041398fca0c641a483730f9e23845e8844480f304e403b807903b6046c027822702261bdc080823b0436103c01c87e505ea1f0209cc13900f308ac498822703b2128c03b8147007201e446a8373061a0a0410580d90dee0e9c216842b08420ea44a68b6f0e42209c270420b80ee0794105871d1555082e03b81e50416267450b8ae4841701dc0f28721177601dc0f2820a85030c54186837300ee00e4113828101b624a438e80208503228c45d87210e3a2eac45e420b939223d203cc20b151a01e2105c077045624c411b839905f600e411381e505d21fc44e488e080f301dc1158931046e0e6417d81d900f2082c22d813b0e42303414088aa88b722fc6bd82c7920e22f203cc201045624c403b82370732089c163807908b611fe38e887880f301e45d68e2c88b7392443e42c780ee08ac4988039044e04ec3908c0d05021f0406c8868841701dc115893103b20794105813b0e42303414089490a462b92105c1e50a2e2b920ecc1d908b6082c16387ed01b622c403b81e5139223a2105c45b00ee00e4105445b80ee07544d98a8686430dc44d2420b81ba082c16480208417076c10580dd08b6136c51b893100ee0794124821b08fe02441b8839905f61fc41908e03059a0bca23fc0dd03b6054c3f2842b085a1f042b682f502020c8438b83730d662a342448a4c88b7082c06e81db02a628dc49881a9195e04040408a8704921f043f2821b05e9082e0ed8153009e037451b893109ba2acc657890101022a1a0ecc1d90c02082c0778393924601da188ca4b0b72272445b420b83b218044b941d980ee08ec1058311072600e403b823b03b61fb40ec81fd15a6012c4b5871712ee3ba4390439383b60ba40898a41151a25ac4bb8ee90e4225ca188c0dd058e0c441c988530f9d0e4e0ed807703ca07f40fd804b0e2e181a188c2c701ba076c0248925041601dc18887e503f207f4449804b12f6299438e8980862303741888393088b1c84010439380ee076c0fe83398e42012a188cee903b50b1e01c8076847f31ec5a28cde841701dc49e80dd058e1f04105823e858f01dc0fd823f915601dc11cc1e51392238a0d9cbd109b506a652189c0828b01dc11c806511aa0c6209fc0dd01da1f9209ec8bb0bfa22da09dc06b09be051a069c99f17a223ca03cc3391c5d01de0ed813b00ee034c1158931028a013c03c813d027e260a0a2c11b1c26247209fc71719f625fa09ec07900ee034c1158931044e04ec09e813f022605143e0894b01da1c64389893d14ba25220a2c07701a608ac09d893100f204f409f8137022e02041898399013a044c0ed84b7044e20740a287190e2606a434f8972828b12dc02781b30f9d04fe5468833028d04f603c81db00ee034c1158931044e086c09d83ed0bd60bd40218101151a051c5d48065047e1f3c46a889901ba25dc6e588d1132901e60ed80d3043604f403c8101022e04dc040824b0bca04fc1ee8c7a827f034c1158079022e0274089813d044e076c0a280ed027d051625b804f074a10b421584210f82209c5b7413f80ee034c1158079026e045c040824b0bca24c41898399013a044c0ed813d096e013c37a8227043604fc49e87ed103a051209fc1130202049c63d8aa908aa2c642a48c0d0a0a000c23c87c10622039409f4079827a01dc069822b1262089c0a38ba900d601e43e080dd01b224f4434894717ce1c8203cc0d3045624c403b814700ca235409e86f503b6089c09d80791dd21c8414081a912e506ce07681458076102c30f8478827b01dc069822b1262089c09d813d028e2ea4032891d0fca38b406e887112d632344c0871d12fd04f6069822b1262089c0898117023604dc040809d0fca092c01a88fb0d0a25fa069c9b30482019446a81370631025e4a4871d128d01e67748c0c80ef04f403b809709aa1c8426d8c0d0b06034c1cc88d500ca2db41208227006a26744bf807912e627ac43c413f93d63a1a069c097181a137c39084d5027602041c98117036626744a3897f13d6051204bc13b03b604fc04b82c71366380c48e822709c203b41904097812e)) (q (ReplayFast.packedGroup 6 0x2ec28b80770eca006c09d84d300c2046c35c8143099a05fc27b88be82ff13dc04c414380361aac24e86b902362944351890b027f03ac07280bb007e0d2476f8076827700fc09d81891c1e01da09dc03f0036046c0a38ba900d6019468f8ad3045608bc09f809c817700fc00d86b90236135405d8d1f15a608ac11780bd042a027409d813f830e01245d140bd80ca06f40a340bb8036135401f86b902362ea46f781bd061a085201fc01b0d72046c10086ab007e135468f84c71752159c0de8d5e807f006c08d87970632086c10086b914763af403b8a51007e16242f385d107b6325c2a480bb140202f43f880e510b902f601f801b02361e5c2f385890632086c10086ab0ba20f6c58184d70352351405dc01b04021aac01f811b0f2e179c2c48319043601dc75e81530b4217441ed8b0309ae049c04486b9147629443f688b112ee0394140886e807f00fc00d811b02a60c6411582010d523af403582b909ae25f468f85cb0a8100fe03b801b02361e5c75e81530632080435486b9147629440248c970a9200fc3f688b101ca0c54437403f817603941cd803f0fe223841d2842d085610843ed8bab1cae0f0462381e707861f2205dca0110ba21843f088751756083c43d8a75177d01de00d86b902362944007813f00ee20140728039007603b44318903017623f405e84d5028608cc024817f14ba080418c890f0d52325c57c89090b2217041e18a750b8608f41a183970c9a357c2b587848467003c119417f8692003c00d86b90236294403b880501ca218c0768903017a135428b8143017600d402f804902fe13342a48b110e0215e44888467115e243416580c082ff003c26a823710c502f6007801b0d72046c5288077100a02ec076890301ca218c02f8147017a37bc0bf822b045e027402481bd160608de28b8de0817b046c10087970d56012458140bb807600e402f811b001e0ae426b80bd121232042ff844d117202ec2098d5f0d06111c24181ae817b017c15c803b0ea2135c01c811b0b1202f410083190d56086c58183db1d4102f602f8def117205fc10d822b049602742f280bd081604561ed85d080ef006c00786b902360ba4520849d1476086c117807700d60ae426b8459042a22e408a870b017a0f6c59085ff04960a242094077801e006c06e890301b2218c520822f04361ae424e82e9023623f40248b03099a13542a4851700ee29744878af9121203e435685870ba21cfc50e42338db21cda09fc6b9023629440078e78817f37c442e401b86421acc05f801b05ce089c11988eb12fe2bc40f28d2b088902fe05f83210d6604fc21382330dee25fc12382198d0e090209fc0bf027e02fc1d4832100220ba40898a6d043203741eb893b12fd086605f83a906420ba410c844308961acc089831d047608dc383897e8433004406e83d8827f0e9401d80bf843225fc2ec8601027e224c19082bf017e22cc07580db0fc902fe1908281017d0afe0fc81d8827f08644bf8601127e17641d4897b07260f3409f82bf12d504fe1d4897b043225fc2ec8601072604fc1e6c3210d66109c0ec81e51a5611144754393927e089c15f813f12d50afe19082ff160a2f2c31581ef130222cc36780db081e14c210cc3210dea003c4828393079a380c0488065080e08643e682bf1b1a092c3f2820507f508661908e030752224c24482190022116a10cc3211c0602444bf82bb00ca1f9406d821889130c847018065150e0b2c4bf445b80ca02444bf82bb049634ac45983a919ae25ea207c0eb19ae22ca203c3211c060244504897e879b0ba417387e5079a224c09c82c112fd0f361d4897b05c222cc16689de872725fc19083931c0625c4413804f045d0e4e03583210d520b8417482e70f4a22cc3f2804f01da103c4b584df0eca0e4a1d4c321075201ac2ff87f914fe013c4bf83cd104e380c35482e90b961f921e6c3210d6601ac3fc804f127217fc53f83cd122e101c3f28e0318ca044c04882cb063a253c2dd8706888b272445943a986421acc1d4801b05ce089c0fe823315e225fa1d4c3e710020c8437a800f120a0ea43f280db07f7028c45943a9864203ac45983e710020a041c9c0e510e102fe716887080c7320405f80628643260c72f88b3001e241407783208673019404e432180c225aa140c0491cbe054c14083158eca23a459d823912e90a0626a895e847319fc5df423380be019411987e483b70a5c4a940a382260ba403b80a315c61acc18e834901b20bc434982d305a239dc46f888310c20e1c1c282b107f5028e13180c301ba028c14185a10ff6237c47482f705e20b4c1e0872c8147036414180a311dd06a60ed80db035108ce1738e0283b7034c4a341d985ce2f141658e0281a7034c0d4cd5d1155034e50980d30bfa06a4170800f11fa049c07780eb01121f0404c82270d662bc20d4c2e1001e23f4093806503b1034e00788fd024e357445582e10352019406981d99c0630644a541a9828a03ac3e04145844e07ec123413980be2e2203bc5e50bd6179c4a38943004201dc3e0820f044a00ec34085c480ef17ac4a385e712861794069800f11fa036c17481131156037403b894b14da0aec11c824a81a7019402f80210f820ba4701894b001e23f406e807680f308ac04e407780c224f2010c2e7044e07f45dc81b905360b0431a825e801f) (ReplayFast.packedGroup 6 0x1a417482e70f922b6c107889680d3012c03486f5006e0924251831d063e0dc40a48893001e08bc27280490285052601b888b1dd208ba034c0371116164c35c8ee9112500de12480691126121c01b8281039e06bc18c81d51a222f4c0a441af839e079417b887f019e0e2a08ac039019e1f22034c037039e1ae451d87a300721f2201bc04b110623540e7824909460a2444d847b050621fc435820d047e06bc0348601159a162401b840d04360452144c0d300950a0602587211135073e0e78a4500961bbc44e88830d86092417689ef1875092644d804b1a2221fc44881bd0666227444180f510b62cec390423f8bca23540698dbb0bce21aa069c22f0b3a034a11ec593045e150c18d423b899e339211bc3df041717342e88297044108061778d3f1a120b4c16a83771351076e6d181db1625012e688804a817b125434e82e101de268c495404b910a21fc0258891017a082c10042338e36226a112c59d07d1082e41b80e301ee138c0de888304162c3460d42158b2e151a105c34906a22b7c359889e840321fc0258891037a03d41a341bd946606f205ec0ef10fd012e43f88e5009602f411381eb81d6036c3e440bd910a128c030889f0d662394213852f071624ec44d404b90fe222c47282e1110a006c25b83e71456227c6328e0301d6019451382fb01b61f24113814503b202f40258bb904be227c359801b096e128c17087ef085e1b540f585eb11a2225c2ca80db094107ae1178598834b15343638c271baa16cc3c481a4839f344443f41bd81c603dc3e4414990fe073c42d4071819204243d6406f80e201bc16b8148836717fc12541af91aa0e5423d876a82ff047c2678a028287132426284fb0add04f6267865681a70dc446a8081169d030627f8502817f25c41f340798c0201e205ec59b0b322c2a051c87913a223ca04ecdf7054e2182041cc1b10f5019e1f38484807f11dc001403d845e164c00d84b71c0622bc354831900ce266a008c011024e00fc04488bf007a01de38a88ba807f004445b803d003612dc07680dd01d21fc405f80bd022e04d43e6887f007e01dc04e808315be1acc06988be8107028c26d817f0182113c041800308461c242b840a388f2082a04ec03f017e03b406e87f1044e06ca03bc0bf017a045c03b403f817a045c07680dd0fe2089c00d84b7013a00fc2c9859b0d6a0ab435b403f807a004445b80bf01da03743f880bd022e1f3443f80e905ce380c45f809d0146299445e8539044e136c007813d11320d0c14f824103ca0c441d684b50d4600fa09ec03d002222dc05f80ed01ba1fc405e81170f9a21fc1738e03117e027453288bd0a72089c26d869b165e0eb40f582410536078a05ec0bf01da03743f882e7007a136c00888b7017a051c70181af117e1f3443f80d394ca22f438d88ba817f03b406e87f105ce071400888b7114e006c17f805100d6019409b88ab1c061fd445f85890bd20f747628557178617341fc86650cbe0ec411080b78f021eba01fc67d1175004601f80110b4200f445d813d01a6045c0d78ba909b61c540c3403f807e168445d813d00421fc406e887280f301ac26f8ac0807f00f445f86b3007e089c3f882e9022629b4701831d00ca06f405f8159117611f415d8a7900f2020c06040798b4222ec09e82bb0c861c1a01fc8bf0d66109c3f882e714a207f42cb80b718ca380c5dc85ff00f2097c30c8425123220242e1403d807e044c08b803d10da034c45d40b785ce07f405b8e0281a70aec01082250fe101de3ce88ba807b006c01e8076814708ac12482bb117500f601e803f02261acc06988af15be028a069c0d3003600fc08b84b70286282445d414380ca22dc00d803d007e044c25b804f028622ac6d1821b036709240bfc2cb1175050e03284dd156610443f88227111d034e511801b0bca1bd445b803f022e04043f984b7115622ec50482bb1b460f7410d8cdf097e19742a4855301a6027c032823f0482181432d40d38d6622bc5268e0280f3045c089806515161f343f8403d916200fc0938079011200f418980d2807b00fc00d810102fe044c56f87f11176050c0498127007e22c400d8079011222fc45b81170fe612dc504804f0bce23444558827007a253a069c8bf007e006c03c88b7022e044c3f984b7061e22ec4b88a0901a617a44684143807e22c403c81170286027203cc1170226040400d84b7036601ac2ff87f914fe013c3f8820f00c601e412341b3896e0f9c4558b71100105fe45886b308aa22fa0a1c01b1162121c25b8127011222dc45f86b318ca1aa416688a300ce162434b86c3027f0db445e403f807e28fc05f813f1162145c00d8b19116104fe00d803f147e03b43f882e9063a1acc03b413b9b6e217201fc03f044e006c05f813b17ce22c209dc03f044e046e06e80a381da1fc201fc03f01461fc421386b301ba061a051ca510d66006c03bce69117d00fe00d803f115e37bc25b80ed1d5a138201fcdef0692006c0c388bf0366228a00dc01b02361ae409d84d7007e01241178ad514a229041d3871f0bb22b4c16682f1117500fe00d813b09a604fc01f8a4101b608bc08d86b9028613342a484d7069201dc0bf81871d92028a0c3c8b100c222fa0bfc01b007e046c35c81430e12133209fc01b02361ae409d84d314a204fc3f6817f0fc223841418df082ff))) (q (q (ReplayFast.packedGroup 6 0x72c139877f0ef61e0412d8697039a03f416a80c7013a1ebc10c819103461cea10cc2190afd02762c48625013a184212dc58904b6124c3dd80c90c4a184466b809d956209946998969013909ce2f685891cee08441ce83b3076209dc01485cd07de072c2e783b703a21a5c12d87bb0c4a18443c88ab104ca34cc61a809c83971ee40e587bb0d7e1b14295857f0af20644444896084b713bc274857883a307346548220839713c4275857882cf153466e40298bda08441ce83b102ce09dc1db83b30b1239dc014841b051606440d181a1014211743a587830a9a1b1c380838306a2072c0f7809c8397162412d827303a2072c34b8bc309d21cfa145c211070e02ce2f6828b0836162473b829f0ef602cc22e86fb0df20d5c2bd857d09d20fbc34b8bc3039a082a059c5ed0b12153c059857b0afa13ac27483ef0d2e07345e1429f8fb226f4334428b9b4e11b410cc4e70af902ce0bd83550afa0fbc10540a18322068c37640298bda08441ce83b102ce0ecc2c48e77043218942f685891cee08441ce83b30762059c10c860f0cbe09dc1db8ab103d202843a687b90a56369c01480b303220a2c2bd40b39b4e39dc1ce80fd0cbe1d6439d87d10ef6157c2bd857907060fbc1058ca91c9603240be40a19cee1de43e5829f0abe1bb405082b3034611b469c80b2853f0644662820b07de15f4145c17b070d08663dd873904321f5c3e282b30cd214ac34c89b682cf098c2d0862b14ca059c54a8b0e84ef08441d8839d0b1217b473b83dd1b4617345a6829704ee18ac51e8ab108ae07a43bd820a84ef17b46d1858907ba173414b8b4d04220edc1d883b3073a39dc13b82b3050e071c55886250e721ebc2a587c5111212ea143c3dd0b9a0a5c5a68e7702f226bc04a86ed01fa32a4247817c82f30f742e682971cee082c4a9877f091e023425e817908c109de2f68da30b120f742e68297169a08441db83b107660e7473b82190c4a183c558827703d20a1c4a9848f02fa031c25e4287935e0e340d1874a84331eec39c87af0fae1f1444486690a560e246d38a62842316242f68e770b6216b40f781f103d209b431586250c5a0864143819b03420ae43dd80fd0922084404e83dd1699084628384a6813b0a7c04e883b140a0a2a04ec211013a217a108c0e912ea084445842b98346064473b86ed055b0a241c2429f8036212c14dc839052b03d441a428b90aa215c387885885130a643a442878b1217b42d685b1050309b41c64271852a0882118c20b1c4a1d1c3bf42198c5617b42c4839f073a24bc49985b107ea07bc13688a7043215dc387838901320d4446f42198bda16241ce85b103de229c10c8c5b10ca03d448d42198bda369c31285891cee066c2bf857b04320e7c1ce8d77178616c414b826d071205ec37d845c843318b431285890bda08641f785b104e2058210cc5891cee2f0c2e68297175e19a422e87d70a9e1eea0f0c4cf12b9063e54986e103fe1a3c0f682ee80cf166c11885930bf2019a08fc18f023e22941f0886301de038c07b8ae105f220fc402890d180e1c6c36481950432230c381835f120a12541b18a83028204cc34d859b03c204042a480510806091a10cc83f032a0864028812b020228fc52883490d7211ca10cc22704320512124cbb1114908fe0fe821484672efc45d41f792d60ff4466418f831e240c0dec71d12e506d645081b51165063e0c781bd0e3a03d445d41bd831e0a0c6a4418f81ea229408fc67f1219012e364864a806f047c448803700962272082c18f06ce0412062c0c5150500de01b88850e3a226a08fc89b037a00dc08f41bd9a2221fc0de887f006e221461d8333113a2cec44141eb8d7a2abc311862905de2d5c55e85a5170e1ea20eac0b114f5074e26c866a82fb18346484171859e2ccc45481770dda1cec3c180fd03ee074a082c10502e215540be40ad877e009c0994037910602b444e803711021fbc13341b380d606ca056c037110208cc4e8885b015a271c0ea40ad806e220411989d110b607ac1a582d70702221c3f7889111ca0c0c1458249112e08fc1a582d71cae0bbc662838703ee02b439d42498702239401b888105ae221c3f785a1047e0bbc0e383c11cae1cb211fc0e710fd083e0a7808883d700dc6fb888083ab03d443f41cf8d86211a0ddc5ed0e062ebc1b2854d0dfe1ea414b86650f4237b418183e305b21cd4505805507f106be59386df0c521eba0a1c05500ae263208fc721110904560e0870c821f1afc36087a88097012c4df888280d31524001404b8096188c44b889b00d220dc3108037110204542fe83bb03d5012e08f84a300d200dc44086cd110e012c4da85a1011222143f787a902861d7444d8837035e1c8439583fd1636086c245810e835f047c25180690d9a221c02589b50b420224442889b050e05266ed8720823f047c28a889f113601a441b88870fde1b340258ddb16362c643d489b5075a0ecc1de85a70b46122c44987a111161cd41ef8ac5006e220410d821d0382178208fc11f113d050e34a82d905b606ec255411f8e2a226a034c12711ca226c3908d7b113e01a444d4115938e21fa034c1270e2e2392025c51f182500de140804b1a2221fc0e78037113e1acc1b987a305c204545464037910600dc08081cf03ca09244e4887f0716047c7454037806e222c0e781e50492) (ReplayFast.packedGroup 6 0x2f446b80590e32267c0698d890465034e051800f00b20d0c1558e5d03f6070c10a899d06ee00da05ec0a3017a22ec02c8393065e00dc4798359133a1b0c38c899f06be29944c8820d1b120be42cb8362817b0c1c479405991e602f44b980a301a6267c1af836d00b2058c42a830711760d741c4899c82c70d0c43c8517125e20a40ca80ab02c628721b6c8f312e6028c1a18879181a0db21c4c3431159034e05188f3068621e4069871306cf2cec4ce430785ae0bc2069c719014502f61b389730146235c183833d017a26441c4821b01a61c4c4ce8a5d0e31034e2c4834310f223cc051800f10aa267c36480d3181a145c0ca8af70b9e1744045857b0cbe32da069c34301a621e21c4c34310f223cc4b980a311ae003c14188bb1892267c3648389197a034a1c4c8f3014631244cf86c9068621e4520897f06da033c60683190aa235ca1b3c34311e625cc05188d7001e0cf414188bb101a0d9c0678cbc86cf0d0c1b68878867b23cc170863a860f25cc46b88f3068621e41b680a311e618e431d40d393de267205ecdc5060e034c40340a3921a0d0c19e88f3072a02f405188d6817b0d0c43c819b071221540eb899d06ce2efc45d82e10d661b3c05e86ad071636221cac90d068621e419e89730a2e028c46b814f10aa2c6400d43679bf6267a19ec90d177e22ec19e836710aa053c4b98393946636221b3c0eb06cd0cf6486833d12e60184375834310f223cc1b6ca6113390cf64868bbf11760d0c43c88f310520e2442a836d067a267413388d71b122c341a4835115be1acc4cf438b977e22ec1708e0f0ebd0e265df80ef11750db61a183470dd624341a1887917da23ca1a1c3430465016e5dd85150266009402d434386da0d0c486436d86da21540a780f512e50dde5ad8aae86db039c11943679466263a1aece5d09e90d6672e8d8886870cc41ae43378bfe22d2199c01b11850c861cf83a30ba10c563ac87b48627086c1ff43119bc61bfc10d8866861f062c41f430d867a00da16ac85505861c7441f42cb8e3a2152161c18b057f21643878854847b034c11e42bb8bce00a40f782008427084c01b4295842e157456b418b8f0e20f41418839052a20f41a889cf0572215c35e87e71082065c0c58a7d14921c020cbc6bd1b0e0d64580418b831629f41c3418b8572215c35e86e30a222abc21f8621057600dc3c387e71082062c0cb8759136e21543e886230c0a214437e855b145e25042548844857720f415c885714ca214442a85fd0f0e26fc141862110720eec63142b98e362152156c9dd006d031e35c80c6853f125424c8aa107ce19d410a428b8c8a00da128c5390de5093e00888a0826b198412886108007093c23a813500050a1e2fe8cf4818b031428c8b56818b0d7c16b86c3137e346c0624277803e005400e83a684e7053c428426b93ae00da132c59b075508261048036815f0e141598d33145a1d646768a6908be1eba053c0af014d01a60c4806884b71fcc452821184ce228a0f0c3570d7a2abc5a58a0516ae0e1c600862f09ce291a0edcd1b150228f428c852083a30b5c1af8aa2839b37542d986ec83972e7c01b417d8fc608bc3574179829e20e20b9c2c3006d041e5198a0681970cdc01b40bb892a078204ec2831cdd02661ee8461097e123408389b680ef162404c809d1b4617b41c682b300ee07a41368e0102f101de2f6838d05660e1c04c8da30b1202741ee85cd00522b1c525839d02f2071403b87150e3626840be88d880ef02642f680bb02e6032c6c4807682fb1bec76240cb8b12026404e8da30bda07bc4e282ef14960e34169839d056605e203bc0990bda162404e8da30052229c03b88bb071a0acc0bc81e9158e1c6c0be407780520e1c03b80ca82fb162449988bd03de271417782d505a6076a0b9c02902e62a144bb4173805229940ae40bb8b1239dc251806111a1026604c85d50719026601485890bda0fb473b809d071a0e1c15980bb013225fc0b9898306a223aa0b9c0290e29026601483ed009202643588565150a031e26789f2813300a41f680cb02e602644bb88bf15da031a0b9c02907da29941a880c702bb25cc38d8974818f012426788c10d722fcc50140bb809202ec063815d02e6233c1a588ea82e71354358856513e62a120aec0cb1b52236a065cd5506ae1852063c83b10aa0d5c38a885881770d2417f80c70176212c42680cb0d7227cc2b2815d10b220e44de81ef0eb5057656f8c628197212c267884c818f231405d88408167189431687ba813b17b457940298052273c06382b10052066c2f6821107620e742c4809d019639540bd81730afa0fbc2e680b3156218943dd87d713d902ce135815c813b17b42c4821901660272065c5890bda39dc108839d076e031c15882b30e761dec37680290336072c0e887590fa20ec44db8625156207a413582210e6a0a1c1ab855f0afa0fbc2e6817d019605720e5c5890bda39dc06382b305621d643e88029033608445e18da30b9e0fbc145857d0df6157a063c2a7005102761f785cc805317b401482b10b120ab2014c21107620ecc1ce85890bda39dc01485cd0b9e0fbc04e8779014215fc10c80c70a561f1439c8625156207a411080a1071a331415986ec818f18ac5648a3d03d2088204ec5ed0422162401485cd07e20fbc2e78277076e0ec41d9839d1cee)) (q (ReplayFast.packedGroup 6 0x1f0c699852a82ef05dc43c41d990f213ac0bb870f0dc221ea0bbc17101a221d4315870f10f505c6068887510c60034432817703b221ec6ad8861137e1b0c31486e310f21eac2738bf502e107664d681779db60034437817701de20d20bbc0d110ea218c01185890bce1fac0d089d3186a04b414481771a2626ea0c1cabd040105ae5278a7281a303440b5828b10f105ae0688863001a21bc0b5885d006a0e9c43c416f955e1af437f8b4b09ce259a0b5c16b05ee0794229887882d7218c006886f0b2e00d476d4107831a26ea068c16b10be218c068885d020e003443788650fd603bc01a883514ee21ec4fb887882d7218c068885d020e003443780ef006a20d40d0813300a22e740a2410790f2041c0b8416999621eac21b8d84820f218c4d6887b001a21945ab8a6709ce2d2c1a8886081a3218c43287eb01a2041c1c281691522293c1a6886082d321e441a85fd001a21bc07680dd0fc200844e3885e82a72a4439d40d190f219fc43d886310ca1fac1c3838d02a60ac4159875901a1054e1a78860820f218c006802310de21943f589c710be041c0c6816b02de20d40a983371035041e5488a1a81a309a443040b3851619b2011c0231db500d607780e301ee138c631402390c600344378107004621e42ec8861040e1b6c01a885f0b260b84403822f101a19bc5a481830bc614cc1f583ff103213042024083892a27a201ac00d10de03bc1a58835070e068438d402390f21fac04181bf10be099c430400d8166218c0a78835004621e401a887b0fd6003443e80d110be1e2c43040d18bb208bc4ea803c816721e4059871710f902ce01a887b1af6028202dc05b03120342050c72110f100d601a847f10c500d62518061034a21f2011c0a1006a218c011834b10c1028601a886300460e1c1c289c70142095c18140a1806a218c0a78835055e05a40d18879004633143f5821b043e02844dd80b3048620742fe88690baa21d20b8c71510f9008e01a8863029e20d40b8885d004607ec06d8d6e804700d4431814f106a217c0b8885d0946018443e802310f603ac13780db0a62076443c40b390ba21940f2820d10ea2ac45f880b2834b1c3c43c417180461d0443d4169806a218c2518061004621ec610887c8047008c0a4c9bf10c1008e265803510c618840a7883510ca1fac011862b10f221d4544885d01b617f407583bb0fc1008e4328417006a218c36e886105062174286851f0c42053c41a8c7f02921a5416e81690956008c1d683bd10ea084c2e180db189e0eaa0b4c85d106a143428f862110ca1fac4e1862310ea084c07584ab01b60a443f04149806a218c0a7883510ca05a434b8609090e0d241a588711d7a217a01ac03508fe21ec5578170806b2e6c42e847f10f600d405e862b10ea21e431082fb0bfa17141d68148806b21e431081a5006a21d45cd885d09460a6407d82e516290a6601c803b15d500d60d2862108fe21ec3158b9b10ba04ac0b9885d0946085401a80fb05ca0bf20d2c47f10f605c435e8b9b10ba0e0443287eb024e0a6443a85890c4618a407580db0fc2071443087210a2a376c63f83bd03490a6651880db0f4d05c643e871710f1059e319841d0fa902363c482b7156a15340b38299039a16cc04680fd06d21f740b8821d0ccd0ade3d489150f121eec0e682b715ca231a0d2c1a5138507fe1648956831f2b8c30a4059831e34cc0ff805913cd0fa61c3816d851a04cc0b6805713750f6672b8b8f021d0c4e32e831287af12c42e0410f941a367c08743d58516072c2de803910ed007e42b814f12e9005600f8014879b19542e143c7842607e42e143c3918623340a7883a84e709cc4b7401d877a289200ac01d002a0f062718816876f03bc631427384e62422143ca6111da218a01bc287006d04e609c8036876729bc01b43a9942200da0dfc1bf006d098e13188fe874f1da401b4341868200da14ec29d006d08d611a8036872f250401b43958eaa00da1c9ca8f006d0e3e305803687171f3401b43898ec600da1bbc95b006d0db631e803686cf1c8c01b436387aa00da1aec7fd006d0d666758036868f398401b43438ca200da162c2c5006d0cf6338803686772a2c01b433599e600da197c921006d034606880368657098c1e3430994f200da183ca59006d0be653880368583287c01b407b80f600da12ec25d006d09ee13d8036857b098c32c407d80fa00da155c2bd006d097e131825e80ff01fc01b42858ca600da13fc27f006d08561428036840f098c1a342058c9200da0fcc64f006d070e103803682c707e401b415b858200da095c205006d044619a803681a70cec01b40bd865e00da051cd2307b60c2202cc62f03fe043a02ac23311e60d0c43c805500b2028c1ac836680ab028c05e88d7001e215402c88f3068621e4497882901a6251c19e8719133e1b245df88bb06b208d41c98d8905f6267401b81c5044e1b8c2888525155e34cc5ad8a69071e2ee43b08781049a01540ba829315460cac4db82210ba6052c0ad8057022204aa02ac059017a235c06980a3128e0cf438c8bbf117636241c982fb06b226744cf88f3001e215411388e70bca2abc3108235006e2d6c62783ad068621e436486e30a4a24bc2888d330f761ecc3cf8a690f020e3c0e288290d260b7c105873d07ba01544bf83f7123a027c23840d38146) (ReplayFast.packedGroup 6 0xf4c2c241138056005c02f803b031e1acc70180630692273c072c0e50019018e00d84b7009e0c6c56f831d0436040408987ed05ea018c49e403d8076098c0c740178076063c01e80550056167c047803b031e246c40a8017067a1e9410d88cd036e0acc387897504c6212c4f088a9064506de6fb88e882a7063c01ec71500a900ae0158055007a00ec0c7815303b61c520a9c055007602fe387818e8057015401e803b031e00ac00d884b0e1e098a015c0550076063c25b802b0f4a08bc40f86a9017d00ae02a896f007a00ec0c7891b0bce017c014802b0e1e25d2015c62b174a2b244ec8d1b04de00ac103405f80aa00ec169403d92de054c425803d00aa00ec0c781e100be06dc466405f82b6162400d829d0fda017c0e182410766086c1da893c853b1acc0b182e7044e2f146cd829c83c3015401d818f036e2334359801b05d2109c701821b11d21c3c38a89750d862ce46d1800d058a24f20dbc03b031e271c45880e709f21c5201ec153109600ec0c7803d119a20540db805f03c200ec0c7803d119a015415288150cfe2bd44ba41b78076063c01e88cd00aa056c2ec824b05f207940db42a581b622c209cc15b0bb204e20f0c7ed11d2099c4e38975055a22c20dbc9c5116100f62ee822f007a109c048806506760e2c3f641538076063c0a98197850225d20a9c05511d200ec0c7871513a625bc01d818f0e2a068448d8815069e0d3461a8d5b1a3602266cf8d13136d00ee0f08089036e00ec48d8197011100ee04482df07b2205448d803b02a62a444de4153902a246c152803b02a60e1a16fc2a5033a3b0a0b7c6bd0dc21b8c21f816f06b626f43a782df15221efc3e9838d0642064c293416f8d7a1b8c1c3816f02a706340a941e187b2022201dc38101121b6c37a872511620a9409385a10d7a246c40a85fd041a1b8431083bb0b7e171452d86a903c22334615803b001a03ec2528b0c83c31af4371835703c205ba191c8b101d622c410680db0fda165c1dd892d0d0206ca152c089102a0a9457a88cc854b062c04482a50646022435e86e10dc610fc48d8197102a189c159801b17323aba152cedd0709057638d8054811323a41a8815d13a60e0437a897502ba23dc45887290316022406d89f705490f6619188e906a2246c40a8387032e06740c689bb07090c8e47486c90dc60d4448d80890b4205ba190c415083618c216fc153137508860e984d9079211dc2fd8ed7156e09dc44a86a705bd05b636182d117f505ae14188de822b1b6c0a7838107b2200c48d892f02d6274c0d0838d055e0a346188115080205b44894115869224bc1d0839f123e3a4c25e84b91362063c0808549118a1acc11081150d4a0c8a110c4190016179c6bb832113da1f7c110440187460e7426883ff0bce292c6bb83210b5a079432e821b0c421804344824508ce1c9c200857d0d6233da1ffc4d1092a13f437483e50bde1524080857d0262119c5c243d982d6068402083d882d705ac1ff82d111bd0ffe0b58bfb0d86237a0b5c2f102d60bda169c715031d05ae34786e115360b4c6ad8c311cae07cc5f28b8f0ee2139c1fe818f032e2d2c0b589bc87f70fec0c743fd85da0fee38a823287ef356c37186e10c5216945c387aa87eb15940c743f18e4226421f7c6a516490efe15b87211af625ba1deca6111dd0c5618a846e875f18946d642038b2e080c52a43a98a0212c41d743a793e219b21b7c9810e0623621b4c53500190c4634e86a70d920c421a5c22711cd0b7e29b8ac285bb007c487402d85be0b74016873484a7094c12a89c2866b204427685db07cd0aee3ff88f90b12179c52b85ad03e22d0215bc909041e25ba14fc58b0c4a16ba0edc8cd12ea205448d81da8533228412d88bc852318dc02a42818e1e015207ac0f5001909be6768d330c56276454f86e10a4a07c434586d10b5909a60738af90019095e2c385890ce508ee532890e843f2bb461888f483b31474074c0e900190446088800c82fb20041f384b7003605f20d2c8010b3e08bc04785930f2a2afc14f40a18a760032011c857130238d447a400d90f2218405087eb10ca003443a81a510fa05c442e8a6502561fac432800d10ea069443e817110ba1b2401186e114ca18840b98c3b066a09fc42f824d03a105c616881ea82932724068cabd021d003643c800d014321ec38e8022801b00340508022801b0524011800d10de2e6c068885c8293052443c862103b221f410f885d06de05c210fc8650fd606c20ecc879034b1c5c011417785c62dda02cce570b9201620b8c00d140e21ba068cc3b0751008e01180d110ea05dc43e817114ca26b443d402390c605dc43e817101a221d401185890bce00a40d2883503420764331821f05620acc72a89870265087e43181a5186a20d20ecc863034a20d40d0817101a221d40118029001a18b40ec80ad0502292a0ecc0d110ea05c4312862d10c605dc43e88650f321cbc363854d17ea21820d2c0d110ea008c43181710fd6003415d885d01de21ba0bbc17101a221d40bb89d9034a21ea0bbc1d902ee087c282817101a221d401185890bce003443788650fd616bc2d6866303d20eb421d820704761eac29383ed10e21f0c7438b130ef61cd4105860d091e321210fc17101a221d401185890bce218c0068865005216bc2d681f1040f10ec1df86d10f36)))) (q (q (q (ReplayFast.packedGroup 6 0x22ac2f583dd159636ac380865d0cbe19942ac80af116e16241b480a7070e1c8445240af824e1fcc45385fd0e422294057836702b60a2c51c427984f205721b4c5590aae2e643ac86290f2606ba1a6c4b7009e09e403c8054831f1aa45e78346803f25241a48857003e020445e878d031e1a6c11c8c99007d04362d0803f0692043442b801f010222f418cc78d0472063e56f8034821b168401f8349069a368c1ee821b021a19743c6823907de0c6450c818e869b006c3c6434785ca27d2039c46900e50d0614a899c867f23d44e888d8865b0e040a78107065a0b8c01a426784ce264a19ec82104cf099c469432d8102228c19682330e3606841c38351017d0cb604088bd065a228c1998db911410cce3f98266865b020445e8381029e041c451832d167603ca196c08111460cb41a883fa865b0e040a78107161a03ca116c905010222ca0f7ca331c9d032e0f780cb055607944a482e90c02090c10d822d03560e641a4837111522362116c21b1292253c49d822d11b216242e8870307bd00fe01f853d007e04fc17382330e36062c6fd88a2831703a4601818a85cf19fc119403f807e03d409f403f807e0b9c4e7815c85cf0b9c01f8db506a20d241ac82e1100e238c477802902b90b9e01f813f02ba0b9c077818b03420e3402a82af0c02028401a42e7807e057409f838105ce03bc18742e79b6a274a0c2cad9030900fe01f8c6f070900fe01f894913260cb41ab835105ce0e0c03b88d919060e22196c13f01de04fc1c38857032603d20a1c035026604b40e28142807f04fc01f832d109d02860fd8cfe807f03bc42b88f506a23a7c1c389d30a9226740c484d9014200fa196c193064b03bc42b42e786920d5c0b5c16b11b10b362598d988553062c13bc14f002d0996133883c84c717641178242802b00543c2425d811e2092123c2810d4209bc131827706d5048e268812283bf166c0ef41858106061437440738c5a146c03983b1088102d605a8480824b1c6c119409181222432049c6c9065a13cc380409195d2045c0ad809100270b9c113801304820c6c6cd806d01260b32048c15b044e2ba41738013022e1a6c35c81e304ba09040368091059a049208bcae905fe03bc19980ed19f222946b68227048e0cf408b88fd063e1fd411c8ee9064a02a2123ccf9044e2ba413288fd00d6294c123426599f2089c0768d6d05fe0ccc25b80dd15d20fb41f38341067e164c4038265090a078c33982a90c3a0b0a1a0ccf9044e03b46b68ae90472294409b8af112190cfe17f83331dd2243438d8021121e2994484432599f2089c0768d6d15d2237436182d1022e0c6418f83490d36078c1268324822f045c09b838a867b089c26e806b068e090408b8caf11720c6219dc495099e097c1fa820f11e10cc626b804e85f315240808678858b03840798804824712540914185830a0b120acc2f902b101fe03f8214865303c406f880482b30da43c240e587b60f946f2890481b3039406c880482ab056459f40fb82b203ea069c15902a90036069800c835706ac006407b80f600320b2c165001901f603e800c81e703cc00640f181e20032191c33f00190c86198800c81b3036400640e181c2003206fc0df0019039e073800c80ff01fc00642f98a8a003217ac6f50e510ba637a857285bf1bd439342cd8dea0df2162c6f50add013637a804c85871bd433b418f8e1a063a15cc5df031d0ab61bc818e854b0dec0c7429d86e6063a0e0c1c1031d0a5638b818e85131c140c742818bba063a137c6d7031d098e36a818e84bf1ac40c742398d66063a107c4d113f1081e367818e81333a1404c41cd8f120732001c4db0005078617385f683b7162433141c385d20ea208fc4a3023d06de36583ae83670e7436841358b1e04d20d6c08f052900862fe8020832f08340d9410b8216041a0c6c5fd131100c60078030806f0a2c01b416f8d7228ea0b5c2e1100d032e0658e20827f083c00b406180c2005a083c017120502a60ae890e8103020411c815e810302040b5814f0152168409f8bbf17ca0bc414182f7138e1a3c34981e5074e17ac083838d070a06740c6828902de262a083c13f01520bc43478bbf05ee07941d385eb0dc21a4c5f2826d1656065c0ce8106832f0bc434786e105ee09b45f283e9027f04fc6ae41878ac6063a09fc14f002e2d8c05484d9134e1a9c1948b52815302a408accd71a6d044e35c81210ace131a054cd37027e061c0898115105a24cc054418787fa04fe1418d37022a23d469b8115027e1c6c5df413f831e0e040d087bd11ee23d2089c14f002e049c36782c3022608145df4113868200340408c21031e0a0c46f87fb0e85020617882d106e9019600b814f00760ae2031c4251129017e04081ad0ef9010e021804516661fda01dc05f0076057c02a80170e1e28ac0c7405f830e00ec09f403d8c8e015201dca5d002f00ec0c78197002e2bec466402b8502063a00bc065002e1fb4015800d01be0662015c05f11d200ec031818e802f005c015803d03322f340698a30807b005c42588e900560a0c01e88b114620cfc5e6406580be23a401d818f033203c400680639676065a00bc017059a0b8417888b0802f017c1c0803b031e1acc00b802b1c06018c1a4811300ca273c720800c80cb380c0328c650d660a7411381fd14fe2ee457885ff04be) (ReplayFast.packedGroup 6 0x15f410c817b136d034601480d0813725240eb8844812b007c0a98017001601dc000819b017e026c2ec81c102720434310862d0c561894416893311b20e341578689012a119c10c413985020b845a4880703020a9419c410d82a601dc05f89cf1b261e3204dc029129202263158d92803f054c00b80770002066c0158089013618ac00f40d19b2604344e7409b8336364c00fc3ed003d022600b8153000201dc005802b00aa18041f6819b00d603bc0838517013618b4315882d01120a045a488d90afe0e341c383550271026e035802b00aa18040cd851701a20a045a4809a82730ac415983148137026c19f40898a2e15fc2568467075a0222068c5e719360eb42bf84670113104c198840c801700040a9801700aa00ac044800b10ae020445e4085864629aa03bc055017e00040a9801700aa0214068807710ae068409c801f803e0e1a09cc081117a06840148387021b0d243ba816a80ef18ac005809b00cf03d4083400b8c5600ec251810d00ee0fb408780670b12179c56386e10dce07c436086bf0a32002a087c83b01022282033c067186220e203bc10d021e02040d08299115601dc033410f90723564422410d9aaa096a068c0850002005c0738089843e0042042c0010482005a008c01105310006015800080b70c3453540478772326a000c15300b60004040814f020e011c45e80f51192236411c83c50069011e02d8001029e041c0a981a10102005c02a81d701ea1fcc45380471142019c2c485e7114630d46ad8d1b18122cac04440678472075c0a781070bb207044088286808f02040a78273020d000602d8153002e00044168857008e128c02a808511b2006c07788bd00ce179c0688949040207941d940d18b1220b40868b13070e0e1414781a3032226ea033c01b096e08e40e08067045e04e42138842810b02144e888f4810b107c42b40478002215c02d8153002e041c01d80e700aa0d8c57c89488003016c0a9801703aa00042f2804701a2021441c40d18fce09ec12f4085808e02142d4876e810b26fc41e40478bce1794074819b0a3a01540e0815b03f6364a000c1d500aa000402386230c52021442087e7108a18040688149153220ec13d883881a3128c14d87e710820344100408580aa000402386290c46043c042814901de093a0a4c19b071a273c146851d198a346c5e4876c810b066c1c689cf051a147402a8d1b15360bbc0f280850766244a042c7af15321e3c04282b4821f0764073814914be2a6c17781e50766238a023c4a3008e043c41c8d9301e9043e25180471b260842023cabb0dce1b840f985190a121a2c35f800b836616b2000c2b70c4618a4005800105361f9c42081cf1079000615b86230c52002c0738000801714740cd82a7139e27946d38d1b051a001e0bd876c80030adc02a815b0292098c17d8001073e001c005839d074623141fc823100a20062000c10f05c61d1402380011c4a16ac17b42fb8dba0b3c5678bfb05c5098e6d386290c46015452f86e315361a2c1778dc303ca16ac17d826311be043a131c15b0e8a3894460801b07ba098a17dcd1b198a2b3c1a68353136e1cec1cf8e26856f26fc41e81d90dcd0756083803b056e188c3148bab1c0a0754073883c83ab145462d819b054e15fc68d81d4856f026c083421181ce05263f98211049d016e0a98017121e0adc02d8149055a03d213ec2cf04f90b8e36e884680b7016c0a941fb8afe1884656405b820e288402d81fb11490ade487883f0292039c156c51d170505260a488a4853b2a1c37b4149921e23e43ff814911b9033e06f80ce850f038407984e284e703d413942858bce162473b8a99073e001c005839d0462244a139c7f30421087610e89c284bf099441d418184720602120c90f0c5626fc46e418184560602103c8f911ba0b4436183f7139107ee14388dc8253237c3fd89b6819f03c41e0407f9a6619ec3d4401791de005c45b82d1002e0bc445b4039850a01fa00bc9910072264c00b871d121100e600b890907e209044698039040e291201cc24111a60b8400b8909007204a414e8239063a1e8c06787da82531b6c17482fb03f604a41df424191de005c48483f1002e24244938b3b1322031414a4207802e24241908b3b11dd04a609480e300721f6a094c0e305fa03dc17187da802f04a41208207002e097c4c9852316cd097e1038381056e09ca103c24101de21440c98207055a234a103c20701de0c6c07b823918da038c3ed420781de214418d8241040e0fd40eb82731325081e18d825f092a0904077885103260cb401a833d099e13440eb8993040e1ab42cd804914690cf612f849503262fcc263431b863603bc428431b807e04a41208927104227ec5ab85250a222c341ad8a468227044c49d42ad95fa23ba139c0bf1321099e0d089d3137e346c1c6828d069e189c31782b3136d09061c0837083030ab418d412987020dc4095827306e61b6c41088ef04ce0b84077803510a2089c0c981810482014419e831f020204a219ec7bd047109ee09582e1071200d411380a106ee09ec35d8d9a84e70dcc00b8273077a0032139c38104e630941b9833d11dd0dce1c08993061a0dcc13980eb01b60e4c3ed437393260c341c9803486e3039c07a8272869b22a4507838484f319fc48740af82e22372053c27900aa22f43f988a7069a)) (q (ReplayFast.packedGroup 6 0x49c000801703523b141428da31626011414b86fb1491004e00e8001019a002c02a815b061e004c1f684770c02009c02780e500d202dc187822d021e0d5c05140698002128c03440e580022414461899911b9013e300847707da0004187800b02b6128c261804f00d301a405bc10b01e901a600080170bce162435e810f19460d5c6d5865d0cbe1a2431086df0b5a076c273843b0365013e00080170986162425b84a31186013c45280f511ba1af41af82d701c9013e46188f9002e179c00085891cee0212013c0550026180426c847700020334187800b02b6007417f802700d2020413d88b3114e013c02b406980aa00740668013004e0bfc30084d908ee002c0ad84a311f2241402781bf01fe2292027c0010d7a005c2c485e7009e10241d68a4b0b5a188431186290d1219746d585cf0dfa071c2ab80b704e1009e26c800b092a009c0958112804f136423b8001061e009c0408b7f114603f40348e9e804f005c00088f90ffe02bc452401380020334187801d0026042401380f48213128c0844027804e042e6da8b0c804f230c01388dc821303fc048c8a311420ccc4524013819a0074005805502b6004c00581bf094603fc00088a5114e015e58f88a28027015c00080490946133c24a86b90c7e15242c08b4b0026000407f80908027002c000812b00262512048c8a306a2229202bc0170bce00042c4830f1cee1af425180ff021203d43718ced1ab614940488d8703262fb4586835b025204cc02b88e28123002c07180f7000202444024109802e179c2c480010d7a08b445180fd114a229c0ce8d871d3e356c1b440ff80020c3c00b8081013a081a07ec9511149039e01a880481cb1a5c0ba83270e02052c0a68752819b1c8402a40bb8002005c46287f702e2230200ec01d00a9022e05e81ee8113000400b8085859e07aa01cc05500b6041c00080390d7a049c04a808511622ce404d40858002246c40a86bd002e0214423893c810b000409f80170c0201ac13e406f82de377461f405b807235ec000403980aa00e44ba871d020d00e6000813f010a01540058017144202241f6805b00721c7445e806f15f202f40958621085203c410a827f03ba01ec03682c080b7002c00b805b0e3a09a445e40898016015404480390e3a252445e8601017a04ac183802f068e0bf201cc00b14420154000890f114a0c3c186820502560854033803918820594379408980b61c744a483631179016e487805b11490216084805480e709e402a406f9aae005a020cdbb123900b600888a4804723d41af80bb0045009e4cc80bb1209007e4dc8b4a8017005c0a3800b00a9007600e800080170004005801d807e1c84054400b80aa00740058089002d002e0428115003e0074013800b0e3a276c72789748017002c0ca8001002e16242f38e770a161c74499897511b223d45fc8041005a2522020c0f70592180405080e31085002e16481950002005c38180410a161c74499897511ea1b246f181d1043609540718c550016090c4a485d900e6053a013c115003e000401f8107121e009c46182e1023e2d0a013c001007e23e400f8107003a02140ca8115002e1c0c482802707fe23f4039806f11b9009e0008195002e142c38189050ffe23e408380e301ee04b40998805020601440e282bb004e03f404588fd1416015c31286c5026a27f2045c3ad07da1804268841301fe119c4d54085822a007c0858085064a39741db4085800200fc08a801f0216243c187811f14d501be0a082d703a211942a682931269007e00e8067003a0004573801f00de0b2c42b406f803e007408a8001002e0b2400780eb0e3a236457c870312922604300806b09ae2a1c06d8900803f0004251813f002e08ec00e801f00cf0654643401f822a0004251813f061e29ac00084a3027e007408a83e10002128c09f87ff11f2145c00b8e7915f223f4300806b028a230c381835f120a007c0c4806f02c1011e06f80f11d3100760868047003a045421483211465011e38e801d822a000401f890f0646021400e8b3d102500760338017003a176402381e903e2022a049c04b11b9022e0008703120a176c00b81050ffe23e41948bf1011608942cd88fd0096355c31280cc808f007400080170e0624140238adb11f9011e07288dd06be0504541831105f100760008017020a1ffc47c85890bce011c00e81e903e223741af8ab50125007600b80010bce011c2c487ff11f20a7c00e88dd0d920d7c63f8de3156a0872066c73913861d9c0a880cc81271b2416b835f18fe2a0c1298092810b0214073871d10ad039e0738114810b000401f8115121e0214187402d9dd201cc0b580010d92005c3d4802d0d2e0a4c3d689b702962f1a0b5c65f036d053e2c487a90e7200b434b8757019204b20a4cae70001045600b8115028f18ac09ccaaf0001045608a8001007e0b1c45240478a2618b4023410d8002299400b410982121c740af4109800200fc13c40d181be03c41c987ec8137039c07a884a8107040408480831165025600788cc80ef1c7402a4029852a0152005c601166e092a000c055052a002c03b800102a6005c0158089121d007e03584d7028e39e408c89548017007c0a9800b00ee00040cd801700aa0254015809b005217640e080d10c4218b43158625105a24cc15382af05620acc34489cf08ce) (ReplayFast.packedGroup 6 0x14048800d01ea006c00e8001130a023c2cf8abf041a005c2e083e7079e038c16683a5027a0a2419a401d800214741068b3502ad006e093800104260a04047859f157e0e541a1836d002a09bc24b849f02ee0e9200bc0010502023c2cf820d02ae17041b583cf03820ae415e400d800a0244005c9ff0001001602a8005052a01545738720800b015449b829500aa1c8406280f51145000e2d080018006003400588f9003a246c00288a707460e841858000800b02f407180f707260e6a001c001007e00145738002801b003401c8016801b00345d8800d00ee000c000800515ce057a006c017004e005c077800d058d005e00b809d0009005e00e801b020e002c45880bd0712005a00dc01700362294005800d06b2243a00dc077002e00040018005001608d468040178036005c00e81bd020d005e000801f061e006c00588a5061a04ac01280170bce1624452800b02560004461830d121a288401182051562076c2d6827f049a0a8c02188fd076201143628316808b005c2f38589000600140ca80010a16007400587a90ee601c40fa81c9038e1a5c2e786f90605010e005812b000600140ca8601197d0096000800311861c0c48281230006002c4868a21040a176410a8025089202d2012c00b040a0004344865d0049008e00086db00461814012c46511b9008e0018005032a0004285800b02ce14fc043401f80ee006e00e800b001a25d4487808b1179003600281490005001600e8005020e000c000800d0db600fc17a867f01ea2292006c00500020b7c001400580ee00144998005003a246c07a88a702da237a004c0f50275001603b8001000601a4002800b003e00744ba8111055623d4364800d1a2a260435c80430012197c37f834915be006a004c01700d2007c00280430b12000c000800b02220ba401288f50d9200744ba82ab001a34544c086b9010600240118ab10b5a079421a83b10af225242a4820f024224ea011c00b0556000c00b81110c4214fc21e857f149606240f2832f00460852012c5e70bda208c4a440098016044400f8001000601a4002801d12ea03d445e800d0106005c47a82d119820ba436482ab105a0bfc397841d0f521eec3e9877f0f42073431988c70012255c17985890bce032c5ba85ad04160324231400d80d2005c002801f003a25d407a88bd0002000c47a82d119821b2441682ff008616242f38b7509d200342958aad0f86197c3bd85cf0dfe328413880091859003621f8792800b00740028815003e000400b88e9001a002c0888388800b007c0128045002e000400180690d7a0e0417f804f0dbe18a43108b27001616242f38e7700aa05cc0b88111010634540d787a90f7623ac3c087a1039a125435c8549000a01ec48a80c300121a5c179820b019207941ed812f042a1334028807d02420e2c47040058b1200146e18236809f005c00085890bce39dc35e86e100061464284801d002e188c17181830f510116034801f0087000400181ff05d1009600f800b046a000435e8003002e044402782e90086228c5fc8045004a01e4372862900a6020e001800b0002153455a857b0692062419740798002000c4518025008a2fe4284851900a701a4001800b022226dc04f819f11aa0cbc0d58bf31abd010e00085930bb2078409d401f80f2007c29e800b0115007e021804f003e24da027c0f50fe5007e0348053004a007c02740259ab6005a00fc0030a32142400b858900021af400e87a90f761e6c3d0801f00e21a5c16c82db0e6a358c00b85e70002000c381801d07be02b41808a4b004a04c2029c0690086000400180170d7a013c284851900a617b409c86231c6215d407a812d010622aa038c0710259007e0018001033e15d400f40538006013c28485190002005c38186bd003a04e43118e310f5215d43cd87a107c6014c05689970375014e3d787810eee000435e80171c62021402986930b62009409940538002014c1b289651b55014e0008003002e041450a8053026502160008003002e1af400e800b010a07d400481c9118d021600080170b6214a4349858d020637b411183650609010e1c080430112204a03dc0170002000c0b886bd00161b945938629011901e60058111003a01e406888b080f300744ba881501122332034c01d013601a4594883880d303a401cc0390005016e07980e1102d013e5ab8000803b128c02d8002801b05c44584003800200740068003027e033445287ff11f202bc00b400d8002000c09f80cd009e002c095800d1ae9013e0668003000204fc054800100063234083404586c219946d5402380f6235200dc0e101e6210a00cc02311b1004e5ab89fb02d1000e02a800b002e056c00984db00061804035807910620f6c1d683cb00320e3c06e83a4803316242f38a4b03ca3a7412240038032004c02a801d003603bc000800307ce013c2ec804501760d5c6f583131b55013e00086bd009e271c05d404f849e22cc1ab80a6808b000412788a712f1000e0008b7f000615246da8b4a8007125426d800311e1009e07788a48037033400c88c30026007407787ff11f2000400b80851149006600984db001601540ad80190c0201ac1d980dd053a20c200cc013003612dc00580ef05fe033402a815b003a005c1f38257022e093c01385d90b26006411787b7026e0c7a013c01b05fe))) (q (q (ReplayFast.packedGroup 6 0x5e00b8153000a0034083808b1a5e0b7200bc00505520924006c00d0017005c0ae800a8037033c194400b802e054c00b80050016033400d400b801600ca031c32100c500560218014811705e4452403d8552022c1e14033802e054c0028033053201845d84033819a005e00b803d0125005e0498017020a009c04d8105011e009c04180050066036c11481330749026e0028107011e01d416e4093802e001401d80919186022e4e388a480eb020c02983ad0c4214545af8b8c80c7022451982e501360e9202bcccf000500760888b3b11d1005e0148017003a00f6047809100a90076002801d0076230c38189050bb6023c0828092803b01dc00b401b80c2243a00bc017003600140fb836f0a2a1b94310801c803700f446c80550bb6023c2ec801a807b00f431080050d7a2e34568403d802e007601380fe802f001400b8621003a2abc0af401d91620dfc45e4017827e001473880170e66278c07f4017916222f445080751145005604581a70429001600e801501de005c002802b817e08ca00bc063000a027c061801707ce0054076871b01ba023c082802b007a03fc05586f700ad00ae082842f0856049c114807d0055005e00a800501ba136c29c801701f2176c24a80ef01d20554128803d0ac2140c263811901a5027e00a80ef013d00f601e829108a1027e002809f05ce06d204fc005002a134c056849500c603bc04f867f05e9027e450895d1145018e03b800480570b0c1508242802f0504002c01d002e054c00b8015000a0bb4015899d022a018a015c00505da00ac11980638502005404781c10bb2018c1b583eb048e0f9c24a83f303be0374175402b802a04d40ec8b34803b007400a4005802a03bc0024017802a005c00ec161022a0052002c8a70009005e0898933118a005407788a7003a24ba00ac015002e04c40e08054802b005c01580151082005c04f8081001a23e204fc0151266229c5578621125e009c0654015802e0054015c0f9029d005600b802b000a005c04080b30b2608bc0988105002a040c0a7809f0c3635f42c9808f026a015c05783e68167003448740af838602ba015c00d061d005e00b80b3126600ac0598017126605740598841118a005c49980f9011e1c0c48f83f3065a23e438e892e816702cc01580d4803f007c0a440d5802e215c0028081121e0d04059c12b01660572061c539026a04bc26c810b052210c2059c12b0166030c03b830e8187009c0f280c305ee2282061c1e50e062714013808f01f222cc1f9832d00ee2292059c12b0212015200fc14501f20c3425986f2802f005c46283a3074228a446f40178db6001400f8016807f00fc02a40178166044c00b80fd0502023c08280871b66020c114807115420e9406183e70bae0cec12380d50d59030e0828281011e0b4c09d836a802f02cc08980fd0502023c08280871b66030c114826f092e005c296818701ae10aa059c005027a1fdc02c81470165016668d8058816702cc46b413d938e0012089c0050226202a056c185015904ee082808f01fe020c30980710579030e04180c3015d00765c9801c8257044c4ce811311b204ac0b280188257176404787031302176c00d4113800a005400fc1e516d100766be80ca802b2abc31080fe800b001400f801d0029039e07b80e6802b005408940e781c6039a089c07b026a03f42ce8157027604ac5508167154e185c15e401581de005403dc5930279005604785d900f6018c012815702260054071842a80f701a403d80828003171c0004169831e00020b3c25d0001018e031800082cb0884000416195de00020abc203000105465b58000816702cc000414f834a00020a6c3cd0001052e1ea800082930f1c0004147841200020a2c1f9000105061ae8000806f00dc000413f872e000209ec17d000104ee0d68000804300840004139847e000209bc197000104d64b6800082672c2400040f981f20002052c0a5000104c63698000825f074c00041298a8e0002093c68d0001048e4b1800082430634000411f8ff20002019c0330001045619b800082272adc000410d93ee0002085c603000104264e68000820b167c00041039002000207fc1570001023e0478000815717d40004003800602aa07ec5f3000103962f8800081a306e400040cb8cda0002064c88d0001017602e800081870db400040c186ce000205ec959000102ee71b8000816f0eec00040b5925a0002057cc73000102b64078000814f1f1c00040a39bea000204fc675000102766408000813736c40004091868a0002046ccd30001022e0e5800081132c540004087957e0002042c3090001020e2e0800080fb07f4000407b842e000203cc5fb000101c61e7800080d30f4400040578b7a0002029c5bf000101462e28000809f165c000404b8b2a0002022c26b0001010e1458000807f17f400040398c820002013c20d000100961e48000804717fc000401f800a22f400e801f046600040e086d2803f015c452401d800a00360008593047a05f2002c005001a0c9445e401b809623d2006c00d000a03bc00089850002023c2cf8abf041a36cc11483b6801b001441c8299001a0a5445d400d801a1c8445d400d95ce03a2002c005117a049c006401784de061c296849701810036000808f0b3e2afc10685c10be636cc1e783d7045212bc1668944800b) (ReplayFast.packedGroup 6 0x230a003c003001208cc07486db000e004c4e380171186008467c4013800600b40044007800e004a00bcb39054e1a3c177826d1b25004600180110011001e28e819b1a362ce44e7838d0afe1afc058828d1b26279421c80068027000c156800f81d200260018019001e09dc0098009057e0b72009c0030032041c00b80270026148c5b086e7007e0eb402040138006005c007801904ee1f9c42a803f002609941e14019803200240a94019804a006416a88568033003c00c801f004a1f9c420819b0a3a008c4228b391a360e342bf89cf0d7e0ac41598469157226da011c0170032009c4248022803f009400b801f10ae006459d883c804b002402a80bf001e0064012801703ae00fc014819b1266252415382af056200d40a180a111b100a60318016804b003c00b801f0032075c0cd8009070e0d2418c401981ea005e00780170076009200bc025003200a442080170fce016441c4029802e003c04088a70fe6099c4514017802e009600483fa802f005c00cc0290031008e01280228053002401540238046014200bc017001e075c68c8838803700142f580468033012c42b40178466005c021803f002a016a00bc2330086003c01f8015050d004e001802705c2048400c8016801f000c486800905a6000c4868009107e003c00981070036143c4878039007e00a40138051075a2872014c0030026041c004883f001e006c3b288a48037000c01f801b180e009c019890e8037000c48688a5007a19fc02540138006243400482d30012006c0018013180e243a00dc003001e0024603890f01ea00f2007c003121a003c0048c07121e0b4c009c0030559003e001800f020e243401f80c1002e0eb455288a4801f000c4868043007e0054162400980aa000c00782a9002602a40838c8d0011006600d804f044e028419581e28013000c004803f001e0aa400980a9155e188405b801a802f005c02240138006003c00982dd0552041c18780090242019c00180f90646056405240138006003c6bd8106801f000c00781650e360024013803f002600a400c4013801200fc00940298696039a009c003155e188405b80e6801f000c004830f0052004c001803f005e003c00181a11266039c07a8157129204b415381010562273c0a18349147e2362017c003003e0b7a009c003005200244878003001f043407340098006002408382a91762022a004c003061e0024025871b001e000c187808103162fb4451400f80060c3c004804d009500260018005061e00a40b2800f0bd61af4251802f00ba00240408b7f1b0e229c3f98d330dc218bc018822d07ba004c1598b99013100c6002803f02ca012435c8495018e133c0bf88cb0ac20f0400080308013000c0028165001e017401f88f90ffe22945578b570c5e141402f822d07ba32c4004405f800a000c0b280490d72125406384cf02fe232c2b08ae90002048a02ec003000a00fc0b2800f0bd6012402180c1006e051c0ad8015075a01a402983a50b0e05fc1168ec117fe0ed201ec00311f21ffc02c88a4805f000c01e8003061e00bc025871b00060c3c017804b00ba043c1ab8081139e062a02ec003009b19fc452404b800622f4040890e808f00140608433010900be001830f0db60a64040846a8053000c36d82de801f000c455808111f9000e0668029001e011c170804b000602341744003800a011c38e8003005e3ba44c0402f801e1c7402382e101460b240648089044e00bc1c882751085011e02a8295009a011c6e888d6808f013402340038006025a023c00f00aa1c7402380a2809b0334025c6bd15ce003c19080df1466009c17e80f501e21aa459183a50299003e02a800f0e4100c603e8122803b07b44e4400f805201dc007801d1a5e057a00eceb9001f01dc0074015809e058c029400f8006015400782c912ea205448d88b100b2007400a400f8096000c007805d00aa00fc1648031009a017c14187fa80bf0a0c46f81b111e90136002814701820214021815100d201b402680b880bb001401f8055059203440018049117a22ac77488b300de1fc402e80870d522472025c077009500560a38055007e0052025c261117a1af459c88a1114e0314451401f803e038c07b8000800701dc00180548013395c03f40038e42012c001898100ca002202bc02500d5000e001805700be003c40588bc80d701e40a540578006045402b805f89ae01ac02f813680af00a46bd88b1012a01544e282c9162d000e004805700062604032c07500c62f9c4ba405780ea018c00480650012018c01180271b76147402b805501460b24115809d01f604745ab823880c704e4031869b0d421aa44954075809614f2020c62100a1000e02588570a7a24cc41684b70012008c020816911b202f4001897480830b840118027008101964258a611079015e59d88e91182237c3fd805680c7009c094404b80aa002457382948013002406640478436378c47a400980120c8405d83210046009c03180890d52020a019c075002f037c02780f107550026004800d8a7a322c34786c305e2228a004c009001a0c84023400d80120662005c6a10d52012c12c4009827203cc00480e11c7500160058005006601ea002c00b00660014006801700ca092200bc00b0066005c005807b85c2164c117807b01ca2f5a00bc00b002e00ce0b0806b023d)) (q (ReplayFast.packedGroup 3 0x2d5c169401180060242007c03b000a01840a9400d8e3600ec026400b801a001e0028003020d001600280ef0011001600280070022002411980dd0946002c41780211015002e004803f01ba03b400082f10d1e1b8417b862103ca014a002c0050249001e004800300262292002c00901de08cc002867f0466001400780170032273c1ab80be800b001400b8007117a20b44998e5711ea00740f340058466001433f8009000e029c01f8015023500160028009000608cc02b8049000e029c4a4803f006e03040a3805300e2002c00d898109a615a200cc24f0011005e001800700e62292003c00901de001a009c9c7022e) (q (ReplayFast.packedGroup 1 0x400280530d0204dc004400b81d60022003c0db0011001600280b4800700140018055001a00140078003000e0024008800b121e015401080d90a46) (ReplayFast.packedGroup 0 0x550006001c013803f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480439 : (runProg 6 (evenMask 217) (s2480439,get4 s2480439 0) p2480439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3910,(R u1 Z3 1),(R u1 Z3 1)⟩,Z897,Z1851,(R u84 Z2692 84)⟩,⟨⟨(R Z295 u69 69),Z4000,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1125,Z2059,(R u128 Z2900 128)⟩,⟨⟨Z493,Z4069,Z493,Z493⟩,Z1355,(R u101 Z2322 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u71 Z740 71),Z4145,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1606,(R u128 Z2464 128),Z3506⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3927,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z938 u20 20),(R u101 Z1890 101),Z2753⟩,⟨⟨(R u7 Z336 7),Z4017,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1165 71),Z2112,(R u121 Z2939 121)⟩,⟨⟨Z538,Z4088,Z538,Z538⟩,(R Z1392 u92 92),Z2347,(R u128 Z3310 128)⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3946,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u84 Z1017 84) u92 92),(R Z1931 u166 166),Z2790⟩,⟨⟨Z386,(R Z4034 u93 93),Z386,Z386⟩,(R u84 Z1221 84),Z2205,(R u57 Z3111 57)⟩,⟨⟨(R u74 Z583 74),Z4107,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1546,Z2373,Z3351⟩,⟨Z806,Z1735,(R Z2591 u122 122),Z3743⟩⟩,⟨⟨⟨Z182,(R Z3964 u93 93),Z182,Z182⟩,(R (R Z1075 u69 69) u93 93),(R u101 (R u71 Z1997 71) 101),Z2819⟩,⟨⟨(R u74 Z473 74),(R Z4052 u93 93),(R u74 Z473 74),(R u74 Z473 74)⟩,(R u121 Z1265 121),(R Z2270 u124 124),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R Z4125 u56 56),(R (R (R Z678 u10 10) u30 30) u142 142),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,Z1568,Z2409,Z3430⟩,⟨(R u65 Z853 65),Z1788,Z2645,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3914,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z903 84),Z1865,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z314 7),Z4004,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1132 7),(R u57 Z2070 57),Z2908⟩,⟨⟨Z503,Z4073,Z503,Z503⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2332,(R u128 Z3247 128)⟩,⟨⟨Z758,(R Z4149 u56 56),Z758,Z758⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3931 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z947 84),(R u101 Z1896 101),Z2770⟩,⟨⟨(R u7 Z340 7),Z4021,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z4092,(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,(R (R Z1471 u30 30) u157 157),Z2353,(R u128 (R Z3315 u124 124) 128)⟩,⟨Z785,(R u101 (R u65 Z1703 65) 101),Z2554,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1935 101),Z2794⟩,⟨⟨(R u1 Z402 1),Z4039,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u84 Z1226 84),Z2220,(R u57 Z3118 57)⟩,⟨⟨Z602,Z4112,Z602,Z602⟩,Z1553,Z2382,Z3359⟩,⟨(R u1 Z819 1),Z1752,Z2607,Z3750⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3968,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1083,Z2022,(R Z2830 u56 56)⟩,⟨⟨(R u74 Z479 74),(R Z4056 u93 93),(R u74 Z479 74),(R u74 Z479 74)⟩,(R u121 Z1277 121),(R u37 Z2281 37),(R u128 Z3186 128)⟩,⟨⟨(R u7 Z707 7),Z4131,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1574,Z2420,Z3449⟩,⟨Z871,Z1814,Z2650,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3919,(R u65 Z21 65),(R u65 Z21 65)⟩,Z907,Z1869,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z320 71),Z4008,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1141 7),(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,Z1381,Z2339,(R u128 Z3293 128)⟩,⟨⟨Z768,(R Z4154 u56 56),Z768,Z768⟩,(R u128 Z1636 128),(R u57 Z2503 57),Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,Z958,(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z344 7),Z4025,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1184,(R u74 Z2158 74),(R u121 Z3037 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4096 u56 56),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1538,Z2361,Z3319⟩,⟨Z794,Z1724,(R (R Z2565 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,Z1027,(R u101 Z1941 101),Z2798⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4043,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u57 Z1242 57),Z2251,(R u121 Z3136 121)⟩,⟨⟨(R Z623 u5 5),Z4117,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1557,Z2388,Z3384⟩,⟨(R u1 Z828 1),Z1758,(R (R Z2618 u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨Z264,Z3972,Z264,Z264⟩,Z1095,(R Z2035 u56 56),Z2843⟩,⟨⟨(R u74 Z483 74),(R Z4060 u93 93),(R u74 Z483 74),(R u74 Z483 74)⟩,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),(R u128 Z3199 128)⟩,⟨⟨(R u7 Z716 7),Z4135,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1585,Z2434,Z3488⟩,⟨Z883,Z1822,Z2676,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z915,(R u37 Z1883 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z328 71),Z4012,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1149 7),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨⟨Z526,Z4084,Z526,Z526⟩,(R Z1388 u92 92),Z2343,(R u128 Z3300 128)⟩,⟨⟨Z773,Z4160,Z773,Z773⟩,(R Z1653 u92 92),(R u121 Z2525 121),Z3632⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3942,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u84 Z999 84),(R u37 Z1908 37),Z2783⟩,⟨⟨(R u71 Z367 71),Z4029,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1213 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨⟨(R u74 Z576 74),Z4102,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1542,Z2367,Z3324⟩,⟨Z798,Z1729,Z2577,Z3701⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3959,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1047 u5 5),(R u37 (R u7 Z1971 7) 37),Z2803⟩,⟨⟨(R u74 Z467 74),Z4048,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u57 Z1250 57),Z2260,(R Z3155 u93 93)⟩,⟨⟨Z652,Z4121,Z652,Z652⟩,Z1562,Z2401,Z3390⟩,⟨(R u65 Z845 65),Z1763,Z2641,Z3821⟩⟩,⟨⟨⟨Z285,(R Z3976 u56 56),Z285,Z285⟩,(R (R Z1102 u30 30) u150 150),Z2055,Z2858⟩,⟨⟨(R u74 Z487 74),Z4065,(R u74 Z487 74),(R u74 Z487 74)⟩,(R u74 Z1320 74),(R u101 Z2307 101),Z3226⟩,⟨⟨(R u7 Z723 7),Z4140,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1597,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u84 Z891 84),(R (R Z1842 u44 44) u164 164),(R u84 Z2683 84),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3911,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,Z1852,(R Z2694 u124 124)⟩,⟨⟨(R Z298 u69 69),(R Z4001 u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1126,Z2061,Z2901⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2325,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u71 Z748 71),Z4146,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1614,(R u128 Z2478 128),Z3519⟩⟩,⟨⟨⟨Z35,Z3928,Z35,Z35⟩,(R Z940 u20 20),(R u101 Z1891 101),Z2758⟩,⟨⟨(R u7 Z337 7),(R Z4018 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1167 71),Z2117,(R u121 Z2940 121)⟩,⟨⟨Z540,Z4089,Z540,Z540⟩,Z1393,Z2348,(R u128 (R Z3311 u124 124) 128)⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),Z2547,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1932 101),Z2791⟩,⟨⟨Z387,Z4035,Z387,Z387⟩,Z1223,Z2217,(R u57 Z3112 57)⟩,⟨⟨(R u74 Z585 74),Z4108,(R u74 Z585 74),(R u74 Z585 74)⟩,(R Z1547 u93 93),Z2374,Z3352⟩,⟨Z808,Z1749,(R Z2592 u122 122),Z3745⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3965,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1076,(R u101 (R u71 Z1999 71) 101),Z2821⟩,⟨⟨(R u74 Z476 74),(R Z4053 u93 93),(R u74 Z476 74),(R u74 Z476 74)⟩,(R u121 Z1270 121),(R Z2272 u124 124),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u74 Z689 74),Z4128,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1569,Z2411,Z3443⟩,⟨Z859,Z1791,Z2646,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3915,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z904 84),Z1866,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z316 7),Z4005,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1135 7),(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,(R (R Z1367 u59 59) u155 155),Z2333,Z3253⟩,⟨⟨Z761,Z4151,Z761,Z761⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2493 57),Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3932 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z948 84),(R u101 Z1898 101),Z2771⟩,⟨⟨(R u7 Z341 7),Z4022,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z568 u10 10) u44 44) u140 140),Z4093,(R (R (R Z568 u10 10) u44 44) u140 140),(R (R (R Z568 u10 10) u44 44) u140 140)⟩,(R (R Z1472 u30 30) u157 157),Z2354,(R u128 (R Z3316 u124 124) 128)⟩,⟨Z787,(R u101 (R u65 Z1704 65) 101),Z2560,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3951,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1937 101),Z2795⟩,⟨⟨(R u1 Z405 1),Z4040,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u84 Z1227 84),Z2221,(R u57 Z3123 57)⟩,⟨⟨Z605,Z4113,Z605,Z605⟩,Z1554,Z2383,Z3372⟩,⟨(R u1 Z823 1),Z1753,Z2613,Z3752⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3969,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1088,Z2026,Z2833⟩,⟨⟨(R u74 Z480 74),(R Z4057 u93 93),(R u74 Z480 74),(R u74 Z480 74)⟩,(R Z1282 u93 93),(R u37 Z2284 37),(R u128 Z3187 128)⟩,⟨⟨(R u7 Z710 7),Z4132,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1577,Z2421,Z3469⟩,⟨Z873,Z1817,(R u60 Z2655 60),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3920,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,Z1870,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),Z4009,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),Z2086,(R u57 Z2927 57)⟩,⟨⟨Z522,Z4079,Z522,Z522⟩,Z1384,Z2340,(R u128 Z3294 128)⟩,⟨⟨Z770,Z4156,Z770,Z770⟩,(R u128 Z1641 128),(R u121 Z2516 121),Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z961,Z1905,(R Z2777 u56 56)⟩,⟨⟨(R Z360 u136 136),Z4026,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1196,(R u74 Z2161 74),(R u121 Z3038 121)⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4099,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,Z1539,Z2362,Z3321⟩,⟨Z795,Z1726,(R (R Z2567 u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨Z152,Z3955,Z152,Z152⟩,Z1028,Z1957,Z2799⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4044,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u57 Z1244 57),Z2253,(R u121 Z3137 121)⟩,⟨⟨(R Z625 u5 5),Z4118,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1558,Z2389,Z3385⟩,⟨(R Z833 u145 145),Z1760,(R (R Z2619 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨Z267,Z3973,Z267,Z267⟩,(R (R Z1097 u30 30) u150 150),Z2049,Z2850⟩,⟨⟨(R u74 Z484 74),(R (R Z4061 u56 56) u93 93),(R u74 Z484 74),(R u74 Z484 74)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2291 37),(R Z3209 u122 122)⟩,⟨⟨(R u7 Z719 7),(R Z4136 u56 56),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1586,Z2435,Z3491⟩,⟨Z884,Z1831,(R u84 Z2677 84),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3924,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u37 Z1885 37),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z330 71),(R Z4013 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1158 71),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,(R Z1389 u92 92),Z2344,(R u128 Z3304 128)⟩,⟨⟨Z774,Z4161,Z774,Z774⟩,Z1659,(R u121 Z2529 121),Z3635⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3943,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u84 Z1000 84),(R u37 Z1910 37),Z2784⟩,⟨⟨(R u71 Z368 71),(R Z4030 u56 56),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1215 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨Z577,Z4104,Z577,Z577⟩,Z1543,Z2368,Z3325⟩,⟨Z801,Z1730,Z2586,Z3703⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3961,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1973 7) 37),Z2804⟩,⟨⟨(R u74 Z469 74),Z4049,(R u74 Z469 74),(R u74 Z469 74)⟩,(R u57 Z1251 57),Z2262,Z3158⟩,⟨⟨Z656,Z4122,Z656,Z656⟩,Z1563,Z2404,Z3424⟩,⟨(R u65 Z847 65),Z1765,Z2642,Z3823⟩⟩,⟨⟨⟨Z287,Z3978,Z287,Z287⟩,Z1104,Z2056,(R u128 Z2894 128)⟩,⟨⟨(R u74 Z488 74),Z4066,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u74 Z1331 74),(R u101 Z2313 101),Z3231⟩,⟨⟨(R u7 Z725 7),Z4141,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1598,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩,⟨(R u84 Z892 84),(R (R Z1843 u44 44) u164 164),Z2685,(R Z3907 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3912,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z901 84),Z1853,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z303 7),Z4002,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1128,Z2064,(R u128 Z2902 128)⟩,⟨⟨Z499,Z4071,Z499,Z499⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,(R u128 Z3239 128)⟩,⟨⟨(R u71 Z749 71),Z4147,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2483,Z3522⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z944 84),(R u101 Z1892 101),Z2760⟩,⟨⟨(R u7 Z338 7),Z4019,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1169 71),Z2122,(R u121 Z2941 121)⟩,⟨⟨Z541,Z4090,Z541,Z541⟩,(R (R Z1469 u30 30) u157 157),Z2349,(R u128 (R Z3312 u124 124) 128)⟩,⟨Z779,(R u101 (R u65 Z1692 65) 101),Z2548,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1019 84),(R u101 Z1933 101),Z2792⟩,⟨⟨(R u1 Z398 1),Z4036,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1224,Z2218,(R u57 Z3116 57)⟩,⟨⟨(R u74 Z587 74),Z4109,(R u74 Z587 74),(R u74 Z587 74)⟩,(R Z1548 u93 93),Z2375,Z3353⟩,⟨Z811,Z1750,(R Z2593 u122 122),Z3746⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3966,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1077,(R u101 (R u71 Z2000 71) 101),Z2824⟩,⟨⟨(R u74 Z477 74),(R Z4054 u93 93),(R u74 Z477 74),(R u74 Z477 74)⟩,(R u121 Z1271 121),(R Z2275 u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨(R u74 Z696 74),Z4129,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1571,Z2414,Z3445⟩,⟨Z864,Z1799,Z2647,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z905 84),Z1867,(R u37 Z2714 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4006,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z514,(R Z4075 u56 56),Z514,Z514⟩,Z1378,Z2335,Z3263⟩,⟨⟨Z764,Z4152,Z764,Z764⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3548⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3935,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u84 Z950 84),(R u101 Z1899 101),Z2772⟩,⟨⟨(R u7 Z342 7),Z4023,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4094,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,(R Z1473 u157 157),Z2356,Z3317⟩,⟨Z790,Z1712,(R (R Z2562 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3952,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1023,(R u101 Z1938 101),Z2796⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4041,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1235,Z2222,(R u57 Z3124 57)⟩,⟨⟨Z609,Z4114,Z609,Z609⟩,Z1555,Z2385,Z3373⟩,⟨(R u1 Z825 1),Z1754,(R (R Z2615 u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨Z189,Z3970,Z189,Z189⟩,Z1089,Z2029,Z2837⟩,⟨⟨(R u74 Z481 74),(R Z4058 u93 93),(R u74 Z481 74),(R u74 Z481 74)⟩,Z1288,(R u37 Z2285 37),(R u128 Z3188 128)⟩,⟨⟨(R u7 Z713 7),Z4133,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1579,Z2430,Z3470⟩,⟨Z881,Z1818,(R u60 Z2661 60),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3921,(R u65 Z23 65),(R u65 Z23 65)⟩,Z909,(R u37 Z1875 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z322 71),Z4010,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1146 7),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨Z523,Z4080,Z523,Z523⟩,Z1385,Z2341,(R u128 Z3298 128)⟩,⟨⟨Z771,Z4157,Z771,Z771⟩,(R u128 Z1642 128),(R u121 Z2519 121),Z3612⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3939,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z969,(R u37 Z1906 37),Z2780⟩,⟨⟨(R u71 Z364 71),Z4027,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1205 u20 20) u56 56),(R Z2164 u122 122),(R u121 Z3039 121)⟩,⟨⟨(R u74 Z573 74),Z4100,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1540,Z2365,Z3322⟩,⟨Z796,Z1727,Z2568,Z3696⟩⟩,⟨⟨⟨Z156,(R Z3956 u56 56),Z156,Z156⟩,Z1032,Z1958,Z2800⟩,⟨⟨(R u65 Z427 65),Z4045,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1245 57),Z2256,(R u121 Z3142 121)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4119,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1559,Z2392,Z3386⟩,⟨(R u65 Z840 65),Z1761,(R (R Z2620 u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3974,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1098 u30 30) u150 150),Z2051,Z2855⟩,⟨⟨(R u74 Z485 74),(R Z4063 u93 93),(R u74 Z485 74),(R u74 Z485 74)⟩,(R (R (R (R Z1313 u10 10) u30 30) u58 58) u154 154),(R Z2299 u173 173),Z3211⟩,⟨⟨(R u7 Z720 7),Z4138,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1588,Z2439,Z3495⟩,⟨(R Z885 u20 20),(R (R Z1839 u44 44) u164 164),Z2679,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3925,(R u65 Z32 65),(R u65 Z32 65)⟩,Z932,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4015,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,(R Z1390 u92 92),Z2345,(R u128 Z3305 128)⟩,⟨⟨Z775,(R Z4163 u56 56),Z775,Z775⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121),Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3944 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1003 84),(R u37 Z1911 37),Z2786⟩,⟨⟨(R u71 Z369 71),Z4032,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1219 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨⟨Z579,Z4105,Z579,Z579⟩,Z1544,Z2371,Z3327⟩,⟨Z802,Z1732,(R Z2588 u122 122),Z3704⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3962,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1050,(R u37 (R u7 Z1974 7) 37),Z2806⟩,⟨⟨(R u74 Z470 74),(R Z4050 u93 93),(R u74 Z470 74),(R u74 Z470 74)⟩,(R u57 Z1253 57),Z2264,Z3166⟩,⟨⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z4123,(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,Z1565,Z2406,Z3425⟩,⟨(R u65 Z849 65),Z1773,Z2643,Z3824⟩⟩,⟨⟨⟨Z290,Z3979,Z290,Z290⟩,Z1123,Z2057,(R u128 Z2896 128)⟩,⟨⟨(R u74 Z490 74),Z4067,(R u74 Z490 74),(R u74 Z490 74)⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2316 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z728 u143 143),Z4142,(R Z728 u143 143),(R Z728 u143 143)⟩,(R Z1603 u93 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u84 Z894 84),(R (R Z1844 u44 44) u164 164),(R u84 Z2686 84),(R Z3908 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3913,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z902 84),Z1855,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z304 7),Z4003,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,(R u57 Z2067 57),(R u128 Z2903 128)⟩,⟨⟨Z500,Z4072,Z500,Z500⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2330,(R u128 Z3246 128)⟩,⟨⟨(R u71 Z751 71),Z4148,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2488,Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z945 84),(R u101 Z1895 101),Z2762⟩,⟨⟨(R u7 Z339 7),Z4020,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨⟨Z546,Z4091,Z546,Z546⟩,(R (R Z1470 u30 30) u157 157),Z2351,(R u128 (R Z3313 u124 124) 128)⟩,⟨Z780,(R u101 (R u65 Z1698 65) 101),Z2553,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1934 101),Z2793⟩,⟨⟨(R u1 Z401 1),Z4037,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u84 Z1225 84),Z2219,(R u57 Z3117 57)⟩,⟨⟨(R Z597 u92 92),(R Z4110 u56 56),(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1550 u93 93),Z2377,Z3357⟩,⟨(R u1 Z814 1),Z1751,Z2594,Z3749⟩⟩,⟨⟨⟨Z185,Z3967,Z185,Z185⟩,Z1080,Z2011,(R Z2829 u56 56)⟩,⟨⟨(R u74 Z478 74),(R Z4055 u93 93),(R u74 Z478 74),(R u74 Z478 74)⟩,(R u121 Z1276 121),(R u37 Z2278 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z702,Z4130,Z702,Z702⟩,Z1572,Z2415,Z3446⟩,⟨Z869,Z1813,(R u60 Z2649 60),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3918,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z906 84),Z1868,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z319 71),Z4007,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨Z515,Z4077,Z515,Z515⟩,Z1379,Z2336,(R u128 Z3292 128)⟩,⟨⟨Z765,Z4153,Z765,Z765⟩,Z1634,(R u57 Z2499 57),Z3551⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3936,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u84 Z952 84),(R u101 Z1901 101),Z2773⟩,⟨⟨(R u7 Z343 7),Z4024,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,(R u74 Z2152 74),(R u121 Z3036 121)⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R Z4095 u56 56),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,Z1537,Z2358,Z3318⟩,⟨Z791,Z1723,(R (R Z2563 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3953,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1025,(R u101 Z1940 101),Z2797⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4042,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u57 Z1239 57),Z2250,(R u121 Z3132 121)⟩,⟨⟨(R Z621 u5 5),Z4115,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1556,Z2386,Z3382⟩,⟨(R u1 Z827 1),Z1755,(R (R Z2616 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨Z261,Z3971,Z261,Z261⟩,Z1092,(R Z2034 u56 56),Z2839⟩,⟨⟨(R u74 Z482 74),(R Z4059 u93 93),(R u74 Z482 74),(R u74 Z482 74)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2287 37),Z3193⟩,⟨⟨(R u7 Z714 7),Z4134,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1584,Z2432,Z3472⟩,⟨Z882,Z1819,Z2674,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z910,(R u37 Z1880 37),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z327 71),Z4011,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),(R u121 Z2096 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z525,Z4082,Z525,Z525⟩,Z1387,Z2342,(R u128 Z3299 128)⟩,⟨⟨Z772,(R Z4158 u56 56),Z772,Z772⟩,(R u128 Z1647 128),(R u121 Z2523 121),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z997 84),(R u37 Z1907 37),Z2781⟩,⟨⟨(R u71 Z366 71),Z4028,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1209 84),Z2170,(R u121 Z3040 121)⟩,⟨⟨(R u74 Z574 74),Z4101,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1541,Z2366,Z3323⟩,⟨Z797,Z1728,Z2570,Z3699⟩⟩,⟨⟨⟨Z159,Z3958,Z159,Z159⟩,(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),Z2802⟩,⟨⟨(R u65 Z430 65),(R Z4046 u56 56),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1248 57),Z2258,(R u121 Z3143 121)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4120,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1560,Z2394,Z3388⟩,⟨(R u65 Z843 65),Z1762,Z2639,Z3820⟩⟩,⟨⟨⟨Z284,Z3975,Z284,Z284⟩,(R (R Z1100 u30 30) u150 150),Z2054,Z2856⟩,⟨⟨(R u74 Z486 74),(R Z4064 u93 93),(R u74 Z486 74),(R u74 Z486 74)⟩,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R u101 Z2304 101),Z3225⟩,⟨⟨(R u7 Z722 7),Z4139,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1589,Z2450,Z3496⟩,⟨(R Z887 u20 20),(R (R Z1840 u44 44) u164 164),(R u84 Z2680 84),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3926,(R u65 Z33 65),(R u65 Z33 65)⟩,Z935,(R u101 Z1889 101),(R u101 Z2746 101)⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,(R u71 Z1163 71),(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨⟨Z535,Z4087,Z535,Z535⟩,(R Z1391 u92 92),Z2346,(R u128 Z3306 128)⟩,⟨⟨Z776,(R Z4164 u56 56),Z776,Z776⟩,(R u37 (R u1 Z1672 1) 37),Z2537,Z3644⟩⟩,⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u84 Z1006 84),(R u37 Z1913 37),Z2788⟩,⟨⟨(R u71 Z370 71),Z4033,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1220 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3110 57)⟩,⟨⟨Z581,Z4106,Z581,Z581⟩,Z1545,Z2372,Z3328⟩,⟨Z804,Z1734,(R Z2589 u122 122),Z3742⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3963,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z1073 u69 69) u93 93),(R u101 (R u71 Z1988 71) 101),Z2817⟩,⟨⟨(R u74 Z472 74),(R Z4051 u93 93),(R u74 Z472 74),(R u74 Z472 74)⟩,(R u57 Z1254 57),Z2267,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R Z4124 u56 56),(R (R (R Z675 u10 10) u30 30) u142 142),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,Z1566,Z2408,Z3427⟩,⟨(R u65 Z851 65),Z1787,Z2644,Z3825⟩⟩,⟨⟨⟨Z293,Z3999,Z293,Z293⟩,Z1124,Z2058,(R u128 Z2899 128)⟩,⟨⟨(R u74 Z491 74),Z4068,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1341,(R u101 Z2320 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R u71 Z739 71),(R Z4143 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1605 u93 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3505⟩,⟨Z895,Z1849,(R u84 Z2689 84),Z3909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480439 ok2480439)
