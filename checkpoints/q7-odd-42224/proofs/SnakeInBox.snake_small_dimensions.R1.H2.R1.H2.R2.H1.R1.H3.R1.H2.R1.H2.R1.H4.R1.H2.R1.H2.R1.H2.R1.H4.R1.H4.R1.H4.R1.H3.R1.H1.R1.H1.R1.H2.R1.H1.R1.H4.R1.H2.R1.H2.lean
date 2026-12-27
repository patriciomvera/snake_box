import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2290109 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139650862661696) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 1827023) (lf 8523833451)) (node (node (lf 1302673) (lf 983140) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 6376087579) (lf 3326235)) (node (lf 100615582834835) (lf 1423172670513840156) (lf 9445746396616225063072) (lf 3219847)) (node (lf 3468267126628559306774) (lf 127008023060679) (lf 13429734148749316948012) (lf 117658213859356))) (node (node (node (lf 4630585349) (lf 1597560) (lf 4630585349) (lf 4630585349)) (lf 96768164659336) (lf 132505178579089) (lf 69827176415294)) (node (lf 5436088337) (lf 16174686381) (lf 14832853149) (lf 3326257)) (node (lf 84122774184073) (lf 96114251522628260181950494) (lf 1892455) (lf 1597575)) (node (lf 53330676293663) (lf 119311039013063) (lf 69826438324271) (lf 117659287601196))) (node (node (node (lf 1122439) (lf 14362992726) (lf 1122439) (lf 1122439)) (lf 128654538793122) (lf 51132995624981) (lf 17248821441)) (node (lf 10134659219) (lf 417813) (lf 140202833862875) (lf 3342663)) (node (lf 10404369013426501148690) (lf 141300197744817) (lf 66528037642343) (lf 16107233392)) (node (lf 123705863954585) (lf 1695949) (lf 9372026984762365821102) (lf 123157516910646))) (node (node (node (lf 13490135177) (lf 16107044948) (lf 13490135177) (lf 13490135177)) (lf 3288719399) (lf 999917878962077846) (lf 3326217)) (node (lf 86321931657363) (lf 104465886920854) (lf 53332555735073) (lf 3211615)) (node (lf 720662262378037388) (lf 55530505183301) (lf 7449960547) (lf 123155503644696)) (node (lf 6644097059) (lf 7315628109) (lf 141303419363561) (lf 15435874362)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597524) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503515811) (lf 62127843418185) (lf 8255135803)) (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 14967070875) (lf 3326241)) (node (lf 118209782161559) (lf 35738356211743) (lf 7181492323) (lf 10469212167)) (node (lf 14966595743) (lf 1646665) (lf 16175177933) (lf 131951865233436))) (node (node (node (lf 13221568645) (lf 13893173320) (lf 13221568645) (lf 13221568645)) (lf 127555161342088) (lf 132506252353681) (lf 140754603065534)) (node (lf 10805715085) (lf 16174817457) (lf 1008927827197264028) (lf 3309885)) (node (lf 119307280507017) (lf 140200686117039) (lf 468430992672604198) (lf 1695879)) (node (lf 53330676293661) (lf 128107668971721) (lf 110621361574202983892762670) (lf 131952938975276))) (node (node (node (lf 1122313) (lf 15435874383) (lf 1122313) (lf 1122313)) (lf 59926672416805) (lf 50583239802900) (lf 3187075)) (node (lf 1220629) (lf 34638307680279) (lf 140202833862815) (lf 3260747)) (node (lf 119857371898002) (lf 140750441922720) (lf 62129454227529) (lf 17046757502)) (node (lf 123705863938201) (lf 1794255) (lf 62129856946257) (lf 12214796342))) (node (node (node (lf 95118293082253) (lf 14362116182) (lf 95118293082253) (lf 95118293082253)) (lf 4228243499) (lf 122060220711062) (lf 3244303)) (node (lf 1237015) (lf 8254873643) (lf 53332488618016) (lf 3318163)) (node (lf 990878240020267148) (lf 55530236715013) (lf 16040960235) (lf 10201530392)) (node (lf 11476983971) (lf 14027432077) (lf 9445818464107210014928) (lf 12885450816)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 53331750363153) (lf 17181802716)) (node (lf 1187857) (lf 11216124826914795126800) (lf 53332555816989) (lf 3227943)) (node (lf 6715326495144419672198) (lf 34638576148527) (lf 55531981545509) (lf 12214255623)) (node (lf 12819095703) (lf 57729796874311) (lf 1957999) (lf 11543199788))) (node (node (node (lf 11074183301) (lf 13422592072) (lf 11074183301) (lf 11074183301)) (lf 10994520702001000833058) (lf 8855446076609906966672) (lf 17249067249)) (node (lf 11879587985) (lf 483379) (lf 69825498701911) (lf 3350935)) (node (lf 972865490711134356) (lf 864796144030826654) (lf 1071984270166769830) (lf 14362402902)) (node (lf 53330676293649) (lf 8560226109437932765320) (lf 140203907735783) (lf 105565330604086))) (node (node (node (lf 9740205138888510980100) (lf 983119) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 792728653582860428) (lf 1761367) (lf 3260675)) (node (lf 5704425491) (lf 30239925518358) (lf 140202699579551) (lf 3342673)) (node (lf 6241361947) (lf 565315) (lf 132506789404873) (lf 10201022488)) (node (lf 106113677861009) (lf 1925339) (lf 508967238281003088) (lf 1597498))) (node (node (node (lf 918828891648401540) (lf 139652339056726) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 123709622395033) (lf 3211543)) (node (lf 30238650343447) (lf 4362559517) (lf 123709890961617) (lf 3178861)) (node (lf 2214846487) (lf 97926090784102505085681668) (lf 1941613) (lf 10469457948)) (node (lf 6778298373) (lf 14832738445) (lf 9445818463007429755056) (lf 13893107776)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 11208532105) (lf 101553901283135817486237712) (lf 69827243532351)) (node (lf 2214731785) (lf 16174686383) (lf 53332555702301) (lf 3244331)) (node (lf 17593863946260) (lf 69823216705567) (lf 486445941139456036) (lf 12885426183)) (node (lf 18144022470681) (lf 360328107062231048) (lf 69826572574823) (lf 109962706092076))) (node (node (node (lf 73735) (lf 139651399532616) (lf 73735) (lf 73735)) (lf 129204227498147) (lf 6107619411) (lf 141304358904001)) (node (lf 1543675923) (lf 3691405331) (lf 69825364418591) (lf 3211591)) (node (lf 1269787) (lf 4362592305) (lf 1908841) (lf 1106020)) (node (lf 88521357631641) (lf 745549) (lf 140203773485231) (lf 12214460470))) (node (node (node (lf 13490004101) (lf 14362001492) (lf 13490004101) (lf 13490004101)) (lf 1062944631225090188) (lf 51682885648406) (lf 3350935)) (node (lf 46730922074117) (lf 104465886920854) (lf 1843297) (lf 3195229)) (node (lf 3394345040695296950284) (lf 1614019) (lf 131957033582792) (lf 109961363914776)) (node (lf 8264866511433774596240) (lf 6241787981) (lf 508966138500743216) (lf 688186))) (node (node (node (lf 253959) (lf 15033368672) (lf 253959) (lf 253959)) (lf 11745452199) (lf 123159866572952) (lf 3162395)) (node (lf 47832447049751) (lf 532525) (lf 8302034753247350751392) (lf 3309935)) (node (lf 6375596059) (lf 56630687899719) (lf 62129722662989) (lf 109961632350236)) (node (lf 94569074278532) (lf 778319) (lf 811091) (lf 12885721152))))) (node (node (node (node (node (lf 286727) (lf 13422362691) (lf 286727) (lf 286727)) (lf 10846928735012479320070) (lf 1958095) (lf 8523833435)) (node (node (lf 1433745) (lf 17046683748) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 4501428942933745877018) (lf 3178785)) (node (lf 118207768879251) (lf 1564735) (lf 6913040483) (lf 3277179)) (node (lf 10805829787) (lf 7896134315035445444742) (lf 16175177963) (lf 123155772080156))) (node (node (node (lf 4630683653) (lf 17046683715) (lf 4630683653) (lf 4630683653)) (lf 127555161342116) (lf 132506252353737) (lf 69826371108926)) (node (lf 5436219409) (lf 106114751766673) (lf 15101305037) (lf 3178813)) (node (lf 119307280507029) (lf 106115691372719) (lf 61029808136231) (lf 13422362631)) (node (lf 18143888220177) (lf 114912455614601) (lf 69826438291503) (lf 123156845821996))) (node (node (node (lf 1237127) (lf 15033172047) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 46734814781461) (lf 141303419248833)) (node (lf 10403094675) (lf 303125) (lf 123710025195679) (lf 3162443)) (node (lf 87421711769747) (lf 141300197744801) (lf 62129454243913) (lf 983047)) (node (lf 123708011454623) (lf 1679555) (lf 9372026984762097385646) (lf 12214632502))) (node (node (node (lf 7379382255801213173892) (lf 983124) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 122060287959190) (lf 3326221)) (node (lf 86321931657349) (lf 104465886920854) (lf 53332622934096) (lf 3244383)) (node (lf 8117288054694580748428) (lf 42336097181701) (lf 8255299691) (lf 10201366552)) (node (lf 3615787041520735256611) (lf 14027432133) (lf 132507192074417) (lf 16107044922)))) (node (node (node (node (lf 1106053) (lf 14362001475) (lf 1106053) (lf 1106053)) (lf 12282355879) (lf 62128917192781) (lf 13946306040904549089338)) (node (node (lf 1695903) (lf 16107110512) (lf 1695903) (lf 1695903)) (lf 62125695672337) (lf 122060556427418) (lf 3178789)) (node (lf 100615985488019) (lf 69823350956087) (lf 106993846205060452603936802) (lf 10470088732)) (node (lf 10671579287) (lf 44535120453701) (lf 16175177901) (lf 10469965852))) (node (node (node (lf 10000375941) (lf 13422461000) (lf 10000375941) (lf 10000375941)) (lf 127555161325704) (lf 8855446076609906966728) (lf 140754602934462)) (node (lf 14026940557) (lf 16174686353) (lf 1826911) (lf 3326269)) (node (lf 119307280490633) (lf 140200686117023) (lf 131407143297191) (lf 688135)) (node (lf 35736342700049) (lf 128107668906121) (lf 132507192090855) (lf 11543707692))) (node (node (node (lf 40133852209157) (lf 15436734566) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 46734747664404) (lf 3195139)) (node (lf 1677893651) (lf 34638307581975) (lf 140202699612375) (lf 3293515)) (node (lf 1286173) (lf 1153027620231053472) (lf 66527500738633) (lf 85772107743256)) (node (lf 106113677893777) (lf 1925327) (lf 62129856946225) (lf 139650191573046))) (node (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 7449468971) (lf 123709622509769) (lf 3260687)) (node (lf 17044108140563) (lf 8254873627) (lf 123710025212121) (lf 3342687)) (node (lf 990879889489035404) (lf 55531042086981) (lf 15906726059) (lf 139648178307096)) (node (lf 1351717) (lf 15906480325) (lf 9445818464107210014896) (lf 13087801408)))) (node (node (node (node (lf 1204359) (lf 819267) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 62127843385361) (lf 2089087)) (node (lf 1140957193) (lf 11879702701) (lf 51133398294557) (lf 3309863)) (node (lf 1253401) (lf 34638576148511) (lf 57731139018789) (lf 12214919222)) (node (lf 14966579351) (lf 44535120453641) (lf 62129856929895) (lf 105564659515436))) (node (node (node (lf 13221798021) (lf 126457259802696) (lf 13221798021) (lf 13221798021)) (lf 10994736874783114616866) (lf 5839167571) (lf 17249067233)) (node (lf 14027071633) (lf 417827) (lf 53332690001951) (lf 3178821)) (node (lf 972861642219094152) (lf 1144019871287591070) (lf 127558852591782) (lf 15033171975)) (node (lf 87045020344130017658339344) (lf 8560262138234951729288) (lf 132507192058031) (lf 12214362166))) (node (node (node (lf 9740205143286557491204) (lf 1695864) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1062946280693907620) (lf 47834326425623) (lf 3285391)) (node (lf 1946361877) (lf 34088551759894) (lf 8265145767599913156766) (lf 3227987)) (node (lf 2214830101) (lf 581699) (lf 16175145191) (lf 105563317338136)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 508967238281003056) (lf 13422362682))) (node (node (node (lf 918828892453707908) (lf 15033204832) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 123159866687688) (lf 3227927)) (node (lf 47832447000599) (lf 483373) (lf 141302345441489) (lf 3211631)) (node (lf 4228128799) (lf 97926681079912863791333380) (lf 62129722712165) (lf 105563585773596)) (node (lf 10773348923200854310916) (lf 15906480269) (lf 1007715) (lf 12885590080)))) (node (node (node (node (lf 1597603) (lf 16107044931) (lf 1597603) (lf 1597603)) (lf 15637733541) (lf 123709085556937) (lf 69826438225983)) (node (lf 3288473609) (lf 132504104607919) (lf 12839366271999406604316) (lf 3309867)) (node (lf 13745371906056) (lf 69823216672815) (lf 468429893160960036) (lf 12886007872)) (node (lf 53328528793629) (lf 468414498119122952) (lf 62129856897071) (lf 11543371820))) (node (node (node (lf 188423) (lf 688207) (lf 188423) (lf 188423)) (lf 95669055742114) (lf 5839151123) (lf 141304358772929)) (node (lf 1812111379) (lf 3959840803) (lf 105784551419033653416149022) (lf 3227975)) (node (lf 10404224882845128286226) (lf 4362592289) (lf 62129454243941) (lf 15435874311)) (node (lf 106113677910173) (lf 876621) (lf 140203773452463) (lf 13893025846))) (node (node (node (lf 10268844169) (lf 15033172052) (lf 10268844169) (lf 10268844169)) (lf 1062946280693858444) (lf 47834259308566) (lf 3178761)) (node (lf 5704458261) (lf 12752183462) (lf 53332690051153) (lf 3277149)) (node (lf 121506572230797) (lf 1630403) (lf 1925227) (lf 13892780056)) (node (lf 1335331) (lf 7315529805) (lf 132507192107241) (lf 14362001466))) (node (node (node (lf 385055) (lf 139653010145376) (lf 385055) (lf 385055)) (lf 12819226795) (lf 1794139) (lf 3195163)) (node (lf 84022336846697872777953286) (lf 532509) (lf 9445746397716005191840) (lf 3342703)) (node (lf 4228112407) (lf 98530627489893313900199942) (lf 62129722662957) (lf 10469629980)) (node (lf 1368103) (lf 909391) (lf 811059) (lf 126456722931776))))) (node (node (node (node (node (lf 286739) (lf 13423370312) (lf 286739) (lf 286739)) (lf 10847144907794593103878) (lf 1712209) (lf 8523833403)) (node (node (lf 1302663) (lf 131956831289446) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 14967087323) (lf 3211553)) (node (lf 100615985504407) (lf 69823350956091) (lf 7181475939) (lf 10200743943)) (node (lf 10805829783) (lf 8486430125394151096454) (lf 132507057873069) (lf 10469802012))) (node (node (node (lf 4630814725) (lf 17047249022) (lf 4630814725) (lf 4630814725)) (lf 1044931881714614408) (lf 123709085524113) (lf 141304358887615)) (node (lf 2951695242168969035784) (lf 132504104607917) (lf 15101304989) (lf 3244349)) (node (lf 88520954929289) (lf 106115691372703) (lf 495453140528414790) (lf 13422878792)) (node (lf 53328528777241) (lf 128107668906183) (lf 110620845065368920025317422) (lf 11543543852))) (node (node (node (lf 1368199) (lf 819279) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 51132995510293) (lf 1157564758318907584)) (node (lf 10403111059) (lf 3355738132) (lf 140202833862871) (lf 3195211)) (node (lf 120407194837147) (lf 106115624206496) (lf 66527500755017) (lf 1106040)) (node (lf 88521223381137) (lf 1794253) (lf 9372022478413690945710) (lf 126456051843126))) (node (node (node (lf 9887797121271134789636) (lf 17046683732) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449485359) (lf 118761685827734) (lf 3162383)) (node (lf 83572884127876) (lf 4228341803) (lf 53332622934048) (lf 3277151)) (node (lf 990879889489084564) (lf 55531042054213) (lf 7449960491) (lf 126454038577176)) (node (lf 11208532131) (lf 14832771277) (lf 132507057856721) (lf 983098)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 53331750395921) (lf 2105581)) (node (node (lf 1695919) (lf 139654083887216) (lf 1695919) (lf 1695919)) (lf 62126769446929) (lf 1810525) (lf 3309861)) (node (lf 118209782145171) (lf 69823350956079) (lf 59930162520133) (lf 11543085063)) (node (lf 12819095707) (lf 57729259987013) (lf 15906480301) (lf 139648446742556))) (node (node (node (lf 11074117765) (lf 117661166649416) (lf 11074117765) (lf 11074117765)) (lf 1400875) (lf 8265082710607389065360) (lf 1153061708313116862)) (node (lf 10805715081) (lf 132504104607889) (lf 53332690034775) (lf 3277119)) (node (lf 720660063086346376) (lf 140200551833775) (lf 130857454854342) (lf 1106004)) (node (lf 53328528744465) (lf 8560262142083443769540) (lf 140203907735787) (lf 139649520484396))) (node (node (node (lf 40133852274697) (lf 16107044943) (lf 40133852274697) (lf 40133852274697)) (lf 3984712917445207425036) (lf 414377900465750036) (lf 3227907)) (node (lf 46730922074131) (lf 34088551858214) (lf 122610245099679) (lf 3342667)) (node (lf 18143888236565) (lf 1153027620231053472) (lf 66528037642313) (lf 94568200896536)) (node (lf 123705863938193) (lf 1794243) (lf 62129856716849) (lf 12885426234))) (node (node (node (lf 112711552966797) (lf 131955757547606) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 123709622509721) (lf 3293455)) (node (lf 30238247673875) (lf 4501284809600976371738) (lf 123710025212113) (lf 3228003)) (node (lf 1302559) (lf 46734412128261) (lf 16040943787) (lf 94568469331996)) (node (lf 6778298403) (lf 13758931085) (lf 9445818464107209818288) (lf 109964048269376)))) (node (node (node (node (lf 1335431) (lf 1597540) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 62128917192721) (lf 69827243663455)) (node (lf 2214731789) (lf 106114751783085) (lf 53332555767885) (lf 3326247)) (node (lf 18143619768341) (lf 69823216705591) (lf 59930162274341) (lf 475143)) (node (lf 14966841503) (lf 44535120437257) (lf 69826572574827) (lf 11543273516))) (node (node (node (lf 7231862348606289805445) (lf 131954818023496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318609451) (lf 6107603027) (lf 17249067201)) (node (lf 14027202705) (lf 417811) (lf 69825498701855) (lf 3195205)) (node (lf 972865490711134344) (lf 1144019320927797406) (lf 1071984270166769830) (lf 15033491552)) (node (lf 87046200935750735069642768) (lf 8560262142083443769480) (lf 140203907735727) (lf 13087719478))) (node (node (node (lf 9731907717) (lf 17046683727) (lf 9731907717) (lf 9731907717)) (lf 8707655931444491223180) (lf 52232641372183) (lf 3293443)) (node (lf 46731190542357) (lf 279253416822489110) (lf 9371954918371161129118) (lf 3277139)) (node (lf 6241394717) (lf 680003) (lf 15638257865) (lf 10201096216)) (node (lf 123708011454617) (lf 1679437) (lf 508967238280806448) (lf 647226))) (node (node (node (lf 253969) (lf 126458870415456) (lf 253969) (lf 253969)) (lf 12819243183) (lf 123159866687640) (lf 3277079)) (node (lf 30238650327059) (lf 483357) (lf 123709622460577) (lf 3244399)) (node (lf 6375612447) (lf 112163408068740) (lf 62129722712109) (lf 10469531676)) (node (lf 11611185315) (lf 663631) (lf 1007699) (lf 117660629778496)))) (node (node (node (node (lf 873787397950718084) (lf 16107724912) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637815461) (lf 132505178579145) (lf 69827176546398)) (node (lf 5435957257) (lf 12953460909) (lf 12839352759550854397980) (lf 3178801)) (node (lf 17593863946248) (lf 69823216672799) (lf 486444291670442020) (lf 1597447)) (node (lf 35736342749209) (lf 468418346611163144) (lf 69826572574767) (lf 13892943916))) (node (node (node (lf 319495) (lf 1695828) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 102157552558725185994768402) (lf 17248952545)) (node (lf 1812127763) (lf 3959840787) (lf 105785658223678075989245982) (lf 3260743)) (node (lf 10404368998033204142098) (lf 4362477601) (lf 66527500755045) (lf 15436144742)) (node (lf 123705863954589) (lf 876635) (lf 9372026984762366017742) (lf 12214501430))) (node (node (node (lf 110511187435657) (lf 819284) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 51682885550102) (lf 3211529)) (node (lf 5704491029) (lf 12752183446) (lf 53332690051105) (lf 3342685)) (node (lf 121506840682637) (lf 1613893) (lf 7449976939) (lf 10201235480)) (node (lf 2617548835) (lf 6241755205) (lf 132507192107217) (lf 15033172026))) (node (node (node (lf 9961593105864873607174) (lf 15435874404) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 6376104027) (lf 3244315)) (node (lf 84023517438318590189256710) (lf 4362444829) (lf 9445746397716005126304) (lf 3252619)) (node (lf 6375596055) (lf 98531217785703672605851654) (lf 62129722466349) (lf 13892812828)) (node (lf 30239724199971) (lf 1712335) (lf 679987) (lf 131954281152576))))) (node (node (node (node (node (lf 548899) (lf 688195) (lf 548899) (lf 548899)) (lf 12282290339) (lf 53331750395977) (lf 8255266875)) (node (node (lf 1433735) (lf 15436021862) (lf 1433735) (lf 1433735)) (lf 62126769446959) (lf 14832853147) (lf 3277089)) (node (lf 118208171548823) (lf 35738356211759) (lf 6778806307) (lf 10201653272)) (node (lf 12819112095) (lf 8486466157489704943750) (lf 15906726061) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 13422420040) (lf 11074084997) (lf 11074084997)) (lf 127554490237064) (lf 132505178546321) (lf 140754603065566)) (node (lf 9731940489) (lf 12953460881) (lf 14832738461) (lf 3277117)) (node (lf 119307817394327) (lf 140200686117047) (lf 495453140528414758) (lf 1105999)) (node (lf 53328528777233) (lf 128107668906181) (lf 110621361578709332567638062) (lf 126455380754476))) (node (node (node (lf 1630343) (lf 1695844) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 50583239802948) (lf 3162371)) (node (lf 84672462880915) (lf 1499191) (lf 123710025162911) (lf 3244363)) (node (lf 120407060603027) (lf 140750441922736) (lf 66528037642341) (lf 17046683655)) (node (lf 106113677893785) (lf 1925325) (lf 1974385) (lf 131953610063926))) (node (node (node (lf 95117487743109) (lf 123159664394326) (lf 95117487743109) (lf 95117487743109)) (lf 3154468903) (lf 999917878962077846) (lf 3211535)) (node (lf 85771907383428) (lf 8254906427) (lf 53332622835744) (lf 3293535)) (node (lf 990879889489084556) (lf 46734143692805) (lf 4501501009324950700074) (lf 131951596797976)) (node (lf 11476967587) (lf 15906513101) (lf 132507057660081) (lf 17046683706)))) (node (node (node (node (lf 1335429) (lf 15033172035) (lf 1335429) (lf 1335429)) (lf 15503646887) (lf 62128917192777) (lf 1941725)) (node (node (lf 927837191354318982) (lf 17046683768) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215908654132681342992) (lf 53332555817045) (lf 3211559)) (node (lf 118209782210711) (lf 69823350956063) (lf 59930162520101) (lf 11543830572)) (node (lf 14966579355) (lf 40136939708425) (lf 1080994218401956012) (lf 100067101294636))) (node (node (node (lf 13221601413) (lf 123158724870216) (lf 13221601413) (lf 13221601413)) (lf 58827831877675) (lf 8855378520966094717072) (lf 140203706269886)) (node (lf 11879456905) (lf 450611) (lf 69825498701915) (lf 3326271)) (node (lf 7969714099905612644488) (lf 140200551833759) (lf 130857454854310) (lf 14362001415)) (node (lf 53330676293657) (lf 7969930299079227113608) (lf 132507192090799) (lf 12214288438))) (node (node (node (lf 9739988966106397196292) (lf 16107823216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 130304007577741) (lf 50583239688212) (lf 3252619)) (node (lf 46731190509587) (lf 34088551858198) (lf 140202699612319) (lf 3178833)) (node (lf 51129505521691) (lf 140750441808032) (lf 13282160193960349040712) (lf 100065759117336)) (node (lf 123708011454621) (lf 1925315) (lf 62129722499121) (lf 548922))) (node (node (node (lf 918820095555379332) (lf 14362280022) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 119311441666201) (lf 3326223)) (node (lf 47830433718291) (lf 532539) (lf 123710025179297) (lf 3228009)) (node (lf 2214846491) (lf 55531042021381) (lf 130857723322538) (lf 100066027552796)) (node (lf 6778363941) (lf 15906611405) (lf 9445818464106941382832) (lf 12885549120)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 11879637157) (lf 101553310987325458780586000) (lf 69827243663423)) (node (lf 5435957261) (lf 12953460911) (lf 53332555767837) (lf 3195179)) (node (lf 18143619751945) (lf 69823216705583) (lf 486445941139456068) (lf 1105978)) (node (lf 1318945) (lf 468418346611163204) (lf 62129856929839) (lf 13087637548))) (node (node (node (lf 1105927) (lf 13422755912) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 5704933395) (lf 141304358904033)) (node (lf 7674638256168252833928) (lf 3959873587) (lf 69825364451415) (lf 3227973)) (node (lf 972865490711117960) (lf 1581121) (lf 130857387475110) (lf 819207)) (node (lf 87046201075363972919820304) (lf 8560262142083443753096) (lf 140203773485287) (lf 109963377180726))) (node (node (node (lf 10268778629) (lf 17047347326) (lf 10268778629) (lf 10268778629)) (lf 1062946280693907596) (lf 51682885648454) (lf 3326211)) (node (lf 1677893637) (lf 105015642742935) (lf 9371950412022486253726) (lf 3178845)) (node (lf 6241361941) (lf 811075) (lf 16175145161) (lf 13087473688)) (node (lf 123708011454609) (lf 5436448837) (lf 508967238012370992) (lf 1695802))) (node (node (node (lf 385041) (lf 131956428636256) (lf 385041) (lf 385041)) (lf 16040468655) (lf 119311374549144) (lf 3326231)) (node (lf 47832446984211) (lf 3959791645) (lf 9445746397716005191888) (lf 3285391)) (node (lf 2080595991) (lf 1630279) (lf 59930565189677) (lf 13087506460)) (node (lf 11611185285) (lf 647239) (lf 1007667) (lf 123158187999296)))) (node (node (node (node (lf 2483101701) (lf 983107) (lf 2483101701) (lf 2483101701)) (lf 15637717129) (lf 132506252353741) (lf 69827176546366)) (node (lf 3288604689) (lf 11879686289) (lf 15101305051) (lf 3309873)) (node (lf 17593863929864) (lf 96111964126363120197550110) (lf 486445941139210276) (lf 1105987)) (node (lf 53328528793625) (lf 468418346611146760) (lf 69826438324327) (lf 11543412780))) (node (node (node (lf 581639) (lf 14362001487) (lf 581639) (lf 581639)) (lf 128654404575394) (lf 51132995625029) (lf 17248952513)) (node (lf 3025491222364862709779) (lf 417829) (lf 123710025195735) (lf 3293511)) (node (lf 10404369013426501156891) (lf 35738289045536) (lf 57731273498697) (lf 16107044871)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 117659958689846))) (node (node (node (lf 13490069641) (lf 15435874388) (lf 13490069641) (lf 13490069641)) (lf 3288719403) (lf 122060287959238) (lf 3227913)) (node (lf 5704425477) (lf 12282282134) (lf 53332689952801) (lf 3162463)) (node (lf 121506572181645) (lf 46734412161093) (lf 8255283307) (lf 117657945423896)) (node (lf 2886000675) (lf 7315497029) (lf 132507192107185) (lf 819258))) (node (node (node (lf 1187975) (lf 16107044964) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 8255168603) (lf 3277083)) (node (lf 84023517546408279781031942) (lf 368669) (lf 9445746397715736690848) (lf 3187075)) (node (lf 6375858207) (lf 98531217821735768159698950) (lf 59930162339885) (lf 10469670940)) (node (lf 56628540137507) (lf 1695943) (lf 67076786634802) (lf 12885884992))))))
set_option maxRecDepth 524288 in
private def p2290109 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe044d349438cea19ae335807c8d5b00244a18670863f1ab418f464b8c96002251ac055044128ce2cc861e946308e412948eb895618ba058c0b111d51a2e08682dc8c8f00240f986470dfe1a2a459c13d001222cc33e46c5877e169436287010de528be02b8134945b043c16e4a2b87de0fc412b4a298b6a17b2513c1f704412896021804505b127563eb89d4944707ac1294a2187ca0fbc2f64a1f81b6267250ec05b0259286e0748468943312e425b88c49243248414a46898886111a32cc3bf0cb21a22341c68300f9285e271838b08ad06ce03e81b30d07199437f8682942b16442f54a138106020419a4a1181b61daa507c5990fc128362db8628924318ec49044678702119a505c0e902611ab6356807c8cd71bdc3354a0983d615c412d4a0781b607ac4ce4a058fba1f9c25887da94070abc166437586b20dd2500c5510b6217ba4ffc197069527f602f80b6852b242c0478295069527ee0c880c68a1b14342ff44438bf2110c28d49f98322023a4fbc48508bd27d607482e093e7018409b49f186920d3c0c888e493df0c94191808e93db131422f49eb81ba1d2a4f4c2a711c9279e16b822093cb0cb4197808e93c7042409a49e180b602da4efc0dd13152776219845a93b70b6c105808f020a0b724ecc20f05c1275e10782de93ab1c5c04749d381d212ac231423d8ada08f24e8c3650a9a236a4e7c20d0b6614ba4e6c2ab1397017c11449c9887212b422b49c780d207140b549c58dfe191c00446b78dfa1ada4e1c2610ba5270606d80dd036526fe03082288cbf1bf432f49bd86ee115a4ddc5b10a5926e614e8346936f0fc403746cd8d9a0efa4dac2af05a126ce06d8864936310441ce49ad935a082c16f49af84160b6a4d6c08f030e0b724d5c0db023d26a61b2844a934f01841d949a5870214b24d1c5f50891268607880ed116d260e1b28982933f103c1cf499d858a17f4224499b895611a24ccc0f3059d265e1bc8528932b0a8c14a808e914f0a3c453807c9327069427446678cce01f24c8c379131f140c292418f831e05224b4c58d12d1263610782da931710cc224498986060b724c3c10d05bd1b1e36383be930b10cc22349838a06145a4c0c10908c925fe26e811892fb0d942a4851e831706bc08c40c5818a062a4bbc0dd12ed25ee1b288db91b6146a4bcc36511c125de24b897586ca113a4b9c10905b925c606481eb058925be06d844a87e7071c30883f302d525b615485f0824b0494110496b840e0b6a364c29d04b5194e1df86530d9125a6036825a8317062c0a449678be614624b2c10905bd258e01d803d05a125860e882a70699257e03e83210d5b19ac37b86ac92bb0624058808e92b716b44acc5830bd1255e2d5852c92ab12fc22f4953820a023a4a8c4c10c4d0a6614c808e929f155c2f8494d855a0a6c047494b884e023a361c0b104ee023a324c6490d860efa4a4c5990962188a4a3c5030a31251616782cd01ee08040ff88b692871c043254941851a10542ec493f870e15541c1493d8136026419f493b8aba158428b4939831e122426a49378866116249ac39b013a0e5a499c5030a4d24c62fb8620925f071c0e487f6925b0a7448b492b862a0b3a47ec1d511f924a613f8228924f16642e84925870211a2491c6c5077d2486264862a923f15543fd491d8f5e0bcc3c7491b8c662466262862a922f07d411046598cb21b3248ac4b10c41244e25281c9084611c4280491185f2243e1778790921b18d41a4890b86520cac0474909845207941154907891a13a2482c2990451240e150858b0be124062d886288d7b1bdc35e48ff8702119247ec641069d23ee1a78187068d23e647987f891ef081c16f48f5855e0b12479c5030a7a146a478c3270c5123be00e88ed86b20d6c1d948e9841623a2475c275030e023a474c32305b1239e14b820b0451239614b808e91c70ed41d983e306e92386219844a91bf0e0429948dd8ce219ee380867a91b717e422548d991b20a7415087fc91b31e4c15487a891af125c22746978e021a5a46ac29d04412026404801c91a71cb441e808e8fa31f4438b801c91a318cc3fb48cf8ff2075443948cd88de21ba465c2a90bdd232618a8620918f166c2c988c580fa0efc33387010d89230e0c580c50221230625884e4917f083c29948bd855206fc1a648bb80fa014433286ff0cb522e6034825a913b1b04337c07d0cb219ba414c1c303ae023a401c35d08951bc612d825703ce09022c0c62b0b021edc193864f8fda193617787d28b0318ac41b88310c4e16c4419830310561c944148805070a16b42e382af0b0220b445884688b030abc29e8503060620a440288030e4610cc16782cd0bfe03dc0ff864d0ae2157c2c082c501ba184444e87788b0307bc0f885150012111c32383e10c921bc42c0464d904e200c39185190a2e07c41b580090c9a193c36387d30c0e18241df48b7801201f432587010ccd22d600488b38c9e1932458c0e9059d22be0408083066122b61b588ab80120efc32686fd0d8d195e00486590cad22a615085ea914f199437f869c914b073c1a548a38b6a18a2450c553041e08a21e7c3cf0039227e2fd82cc913b128425383d2913708042cd8526913303e42598309112f11642fe82ce912b102c24c84e89127224c43e854110fd224e2a3853d110922463e185470f8d) (q (ReplayFast.packedGroup 6 0x1aec46284b906f52b9e573834495ff0adc57d4afd862a187a57dc31505d916862d0861e95f3165430f4af787ea0fe42714af586aa0d442234af392c61c42578c3f507f61742577ca73154a2312401c0c910052bb623584fa95d7013408f4ae98b261492573c8b913dd2b962fa86070c122abc3664ae386260b3a544ca7d15122b862bc86d295bf0334075811895bb1bcc2d44adb864e0b7256cc5790ae614543668657086e0334225483d89561882392c83d0e492b5e51e85890ff92b562c5858d15a7213c00d801100320072520c87f108e162400d801114812b462c5887e959f0a141a54acd863a0c6c3334acb82f60462564c1a709d1294e2ec8a53082a199a54eca9d08922b1e557849a8b2f192c45a86670b2e1b1a3d9ca91056e1eca562c48f09c92b0e01d803902392b0631a864110f523464688800957f18cc3188876957b0fd41fd85d695770f641eb844e8d5300243544ab98d9a192432b86b3156f0aec3968372956b0fd41fc84e69567215431a87ee9563102c24a84e2955f11241ee844a8937194c36d849a8daf2a74332866b0dae1b9425d843311c211241ee849a955b192c3474aab8c8218fc43b4aa982aa1122553ca9d09752a961aa835108952a8e55088010c621ff2550c6350c7e223254fc605152e29dc08c419d833a05f408c4a9d886a11f42244a9b896203fa241c435091e12bc2414a99886610dc356c6ad01fd2a562408a9494ef18140be8a76952f05cc0ba8620836f1a0c0db4a95817a22ca549c3fb07f21872548c35506ae17fa547c605096a29da529c5d90ba6102c5294a8d8c0a0c5c545c59d0c3d2a2653e851f06d61b4a543c5910a5d2a162bc86c695070c143104a818b32187253fc4e70b9a188a53ec5730a0a146253dc435091e112253cc5950ae6174a53bc3190c411c96008872494eb0d3c1a48325132928f63f88a3c9033004440c4a73807600e408d4a7186ee16442964a6f883219243674a6d8af21762535c605060a2452534c0e90235299e2b485be8e031eec00d801100321c02532c0d5092e1122531c605122929863028a3294bf09dc2df4a5d86ca146a52dc65714b3123c24a86cc94af18a42b885910ba5295631382810c55101e2088407148d294e2ca86d294a30ddc1cb4a4f8caa1aec1be481d80222072526c18d032a122a525c58b0c212036008880c949315c43084a47895e12d44624a45886e03b405f4a438f3a1ea42c4882580222092520c0190dd928fe21b8448947b006c00c80110dfd282e2bd897c93e301f437c85a4927f102c462492389560ddc23048dd8aca2276004869b0465209600c801b0dcd208605e813d11ba03f240ec01b00321f4240cc01b00321bba392c01b0e4920564cc8a37060612ac3154811890222ca406c01b00321c0a404c3f7113a0dfa144c2890bb120160fd8a0b05a11fae33786ea8f6b0a741a2479780ba109c05b477785660ad445a475780aa02da3a4c5050bfd1cd625784b10d9a194c33486570e5b141c2ff4729855e0b3a392c0190e1500763a0801c8e3b1cd43ab47078e0e1c72381c7450e051c0638987008dff1c6c37f470b8e5a202237ec7310df91bde39e86f68ddf1c2c37746ed8e721bb2374c7490dd11b9e38786e68dbf1c9436f472187fe24fa1e9c72907a51ac601b86b086b7011c1ad438787fe0e1a1c1c3ff07050e161ff838486ff0fdc1bf437d87ee0df21bdc3f706f50dfe1a9837e86fb0d4c1be437b86a60dea1e9c72107a5006e00d83d2802300441e9401980320f4a00ec81d00391d5e408801c8e3b1d5c00e470390420072380c7b500391bfe3f5801c8dfb203400e46f790320072377c77700391bb640a801c8dd3209400e46e78f2e007236fc80500391ac638e801c879b0f3400e435b86b600721e1c3c300390d661ac801c8d5f1ac435746ab8d621aaa350c6b10d411a5635886948d031ac434046778d6219da331c6b10cc519863588660877f1ba41df407d8dd201f2004c6e900111b6637486e68d7f1ba435f46518dee1942285c6fd0a1510f637e843c8dab1bf437746918dfa1a42339c6fd0ce51aee37e86ba8da71c04491464b8e02192a365c7010db11ad638086b48ccb1bfc33246798dfe19e2336c6ff0dbd182e381860a8a171bb4285443d8da610f2334c6d508790efe36583be80fb19b403e46658cca01f232ac66900f9002632a80088ca3194400449d1808627c24d0c03b134123b606d89d08d8b0fec36248e391da238a45dc03911750fce25383f2939b155c4e6495b8c62256a51dc53d128d24fe1ad893e92570adc4954203807a080a07dc03b01f5081601e8204887b0d5421e450b86ae142a2d3c3fb0b4d10661fa841886e70d441b945a587f616922d4c3fb0b5112f61fc84bc89770fe425d437186a20dc2028c03900a1014e01c8052809f00e4027437f807e0dfa1bec03f06f90dee01f837a882f0fd420b40ff807603fa07ec03b01f9273e2a989ce8d87100c361495d88022572031c04100c510be1fe842e885b0ff4216443187fa10c2215c3fd0855044602181108b7f100c2df4215808a085226ac40109a916f620185bc8b83100c2e045c38806170a26bc40109ad134e20084d2870f0d6c1c3438386b60e0a2e2c4030b890e161ad8384847b09f411e4939880224e2461c043118528e62cc8932946f10cc0798458934f) (ReplayFast.packedGroup 6 0x22d43f387e30126225424886c70a0a0e4a248c491095e13921c9c6c70cd218042ff4371965a1d440ac87dd034a034c31d811f0092046407482fb0f9a0bfc3c8829d06e21f4c4eb87e10a061c5c0f58221045607ec2ac85290c7e0e4c4838a4a8e2f2cb43a8815917221f721b8c7e505f61f3417f879116e21f9c596875102b21f740d280d30c76047c024829d0fae1c5c38a87cf07122e8c3f18895141e15543f0850306e216640f58527169707ec110437181a623cc16280210bfa0acc15a8a6506e12cb617d87cd05fe1e4414e87d70e2e2cb45cc806116d22e6c5d187e3141e15543f085031741283e1148b4b041e283a5d1c29d0c7e162c2ab85f1084e27bc1a34ba1853a166429381fb044224b40fb8b9f8fa22e7608082de97371f9c5b8c63516e12da63f285390a7a2da41144b9982b21f743e989770fb12cb63d787d9055e0bec3e6811305fe1e4414e81590fba037424b88d7131623d41b2836f03d607b43e9844900c217d421b822103f62cb25cbc40f09c52d9609182de9607141458148fd854e0a5c4f7808f11db041417041598fca056429c854b0a8e1f4c3f18423142a23b20acc8fd02b21d4247ec2fb0f9a0664476c2ff0f21066614e88fc82b30bec3e6864101a62e5c0f781ed03e21e443ec88ed05f61f343ec80d3033205643ed48ed8fae1c543e787d5091a128c24f8449089e207421b843506d62d920acc2fb0f9a19043ec87e50fae1c543e787d50c22292c2c685870fc6207447684bf0fa611ac0ac89550fce0ddc1c08b5f0fc12e5e16285fb0bfa1f6428c8449172b15c45c9c48d0c212e4606982c50bfa29943ec4901892212bc27146cf970224044a683290d9d0dc64e286b306e12e3e2bd8790971b16ec19486289717041409a4b8384ca09842934b4f841e25924ddc5531375285631e8902940b07b445a494b8396252a4dec5ab134924662d5852e8c7714e43f2863b0fbe151c2a5853d0fc61f4c3f089cf0fb20bec48887710b160a8448c85ab0bd62694296863d0c621f6c502837716a12466150858b0fae1c5c3788a0100da01a4308881d011e18c40a287e70916246425584cd169e1f6c4de853294031f5c2508b82923317d421987db070226942998591041e187c18587ae8c771f9431d87e10a7a1f7a31dc63b03f6083c3d78a0306061f7c3e687e50a8e19fe3f1863f05520d1a31dc7cd0cfe1e4417f877112321f9431f863a923314e43f289190fa61f7c2a387e30552280450a85ef0b6627344ea4a158fae1c5c21389cf011d28060dd834e8cff1f3429c87e50fae0a7450081f70fbe151c2a587e30fa618fc2c58903083a109c33f85eb0b5616cc40e86f1094201ba500c7cd053a14e4111494b8376023a48cc7e50a961f7a367ca011702252a33fc7e5149618ee3f184178a8e1f7a0ccc4330fae1c5c4c58a6502aa1f74320811901d203cc14e87af11d220a41a741598fae1c5c17f81590f2213f4212863a82b31f5c38b8197105207545b883290ea21ebc48c87db01e6034c08c414f85f61f3414e82af0fca1f6406a87150f9e1f5459588f503d607b404987e31496162c24682530892113c11685f50bf210dc21a836506d6145432b86cd0fa605062b385571429024e06a88f503da0abc595854711da053c4e286510cb61b3c33f8b8b0892113c21a836b0a2a024c0d281a30332105c2cb85d08127047c08c805101e2024c0a08158971703540aa8493023e2b645c4c051170f026c04e85d8829f035421b80ed148a11240a78118970b071c1a74b718e2e23c65b888f09707129c40e4b71864e0d241a38b710d852e062d88627032a18a25bfc09d0132139a5bec14509152dee02f83b096f30de44ee4b778a6607ec5014b75832e04b25b9c4b3095a231258dc4ab16352dc60c282dc96df0d943e94b6d819204da5b5c4b715012da610787e096cf16742ca88c496cb156c4554b6383ee01ac12d856b84a215ac120433385020cca5b0c0b901f52d7e29d8599131d28e629d8a38932316644c84b2786fa2722476c54d06ca23b40f6896f0bf210d45934b5d89be175a5adca330be614925acc5cd127e180430f4b57803e047a5aac2db0606188a5a9c40f09cd2d163008b4496a310cc22b4b4f83f6083c3d7830b169b24c41664b4b845207ec10787e112661f7a5a4c30d050e0cfa542c57315092d1e2cc8a330c4618045234b458c0623125a1c361072d2d060748460967f0a141104b3d8c06187249fc415127d2cee07989990bfa116213bc5f10bd209dc2e24b3986ee117259bc4b109c5299e2fa8b1891cb0ca453348b9966a22e44f781bb11ca0d1a59ac1cb16670a9c1a74b31850216fa597c1a502312c6e58d8626965b2a444b182d1059a19440bd867501f92cae0f882c485330aac14c4b29855e0c2c1674b2795b2145a592c37b16471aec3634b218ae622aa4a9c9ef05b60b741098952963f16e43144b1d8616188258dc5910a492c66258861c94e3115c538861c962f113c53d835f11892c5628b85f9088d248606d84488c7718ec4858920962715842ff48c78bb2174c20a840b118d22e64f7834885470a8c45c4b11886e112a587c17102fa139215dc2bb0e590af615e8b0d886e17fa585c5110bfd2c2615b80f115c52c1e2fc8528960b16b43134b038d8e141c45a4aed898a2bb2545c6d3159a2a2c4624b018d8e))) (q (ReplayFast.packedGroup 6 0xa644504917946a0a7c48b8702983b16443904c1b8bd202d605a85ea8cb319640da4c19975e21043eb4c1780ba023a517c057145e04cc058803104412e960fd837717493056345870293db11ac4f64c138c66189a390c5370e4214ba608c5871019303e5f48c0d85f60bbc3b84c0b85de1f42604c7f3180f0bbc3ec4bf78942129c3804be98f9a0bd43b948f18c6a23c2491c0e912452f1625084a710192ec65d8887f0a9620d25d8c54d0a8e20c25c8c20b011d27b61c089ec95cf004400c801b0df92b5e00c801100361c72564c0190036004437b4a7580361b7a50dc7fd0b062b5a4f7c589083a17a24f4c043008e11924f2c85b094a1dfa4edc1fb06060b624e8c4e908fa12f2045c08b17ed02be04580ae932b022c4f4499181162fa24a9c08b17610a560458294929b022c57348fd811623f24a5c08b178922e604588b8921b022c4a546cf81161b3a485c08b12a50a66045829890af022c53a40118116004200cc08b0031212e04589948037022c00d4847811627ba058c08b0161210604589e49053022c48547f1811627423ebc08b13b51eee04589908f3b022c4a64487811620a2201c08b1219023e045808e87ff05840b584870291043e04589e90682043a1ecc4e507b2139a1e0c6bb06f5055e146833e81171f5c04582ef0fe1022e0458b9110ad023620a8ac88117055c18183c107fe023404584030c261f5c19a8a61180e212a3bec6ab06011d6e0fd89f482af055c3eb44018cae1b020abc8470f760ffc20082b702ae1df43ad8999059e286c420477d85ea0bcc3be879d17f7071c3da484787822fec42b898d1096166416d81fb16d2211a603c20f0a6d2fd61bc845682af10042018303062a2fd442b415382ae054c2724c05838e0d12601c4b1126d2aa60a98aa890a717d454043fd8a0e078a1e5c0e908b90f26252861087830f041e483cb10a60ff20c5c0db0315214e177881c8d3b192434e8290909f06c433743fd90a6213c1fe84030fe20aa431f85ec97b307dc5ec4be7856e2f9a600c3650a3d214e42983c915a9214e306879d109e0ff42018c010fe20aa42f788470aa6214c4254c0185f21e725ffc2af06160b32429c85317fb15c40f78a3a97f71004201862e97f30ae407682d097ef129c250801a97eb18d43164b918c6a2e422e1c2810b852fce42e80db0ec52fc61b287b693a7274c3104bef95ea03443254bed81b61da25f5c2af13312fa62c68587003505a60b28169015201c25f3c31505990a560b3806905292f960a782c482b3036c5958159058903360668a3e97c717242ce84e909c606b45234b59923a2d645e94be184f609425efc54b06ca0e4a5eec2a906952f6e2c1861097b301ac12d4bd78c4209c430e4bd580fa1be25acc63f094a129c5ac84a10e021f0c5ea81eb03de1e3c1548253054615b42f685eb0aae10b25eac63f0f7a12345ea891d054a2e125eaca1f0e9d2dce154834e96b30fbc25089f98b061c02057c041069e0d2413a80af13f11a0e34181b4950f07ec5434b2585de1f9239aca910e692c5e1fa8b58953b2a9454e4b0186a62c0255ec353164926b61aa89ac948b0334522473587f21cd255cc35115712a2e5498a8a8b9b0fd42e64a3194622c5a36bc3f90dad231e55e88c6953b0fe454e4b0187f22c022cbc3fb0b2d101e1fc840696cf0fec5b3493f87ea24fa5b5c3f916e528661fc8a18948f0fe45234b2587f22c925b1c00f16c52a663018b6a8d9f18c436749ad80762a624c8cbaf135914ee29d8990948b0ae45224a35853e28d24c1c53f1305228e31c88a28907180c2414809807e2022521cad5148526f62a889bc95ab161c56a48d195822342568cad10f492f4e31f8a4a904b1e74412481d8fae2072406c85310191c860238720870f011c1c34385808e0e125e6c85700222f32574c435086e195c36086cd06f62ba25e8c48509ad2f3e1bc8838979b215c00d80190dd117362e785cc9797161c30845d58142027c2ea49a981b626a251ac1f714690e9623483a508c5016602c8a269793009c11181f50e05237e107855511bd2c9625884af16492f1e1818a6285c312344ba410f821e0b820acc1ed02b10e0e0238382978b27bc516808e9787129c3084b9983de15ec5cc4bc1841214ba41ec83d08d12efe086846894bb14fc2818a5c977b10440d884e89777104427349978a7e140c4cb4bb9896224542fa8456976f0b7c0c882da976b06542344bb381d22772117c593045e159a5d8c34f068e0ca44a54b3f83d62cfa5d7c043008a0b7a5d6c20b065a0b6a013c223004e08a25d5c29f00aa2ea60fb822a960f2c1c22d41a983522e9e24b84e487d70fac1ba4ba58b2214c25aac4b1147216640fd8b5497470c5453048a38652228a5d0cacd0cce2e6e25a86209733140c29d85189723100c200862696e315a42e24b698a0614ec2934b2d80c208aa518c35506a21132507c05f0455173649f85cd0acd241e260862a8423084416f402980520dd2465c0dd01a61d7240cc883107225dc43247178efa2062334c63f1195161642985890b06203229ac555070214d2061c0c3091512462c28a308727112c1b8c5f90a2d056628a8ad9086a112a0a7c5fb0a31024e0ac87dd05f61f343f287150f9e1f5417f8791165a1d4406981a502320dc43d782af029e23d407680f3165618d431f81ed0ca2) (q (ReplayFast.packedGroup 6 0xc6c5d38495091e111458188f30a3a0df42bb8b22923f12c450186231682148c48f4b418962280c3118b410a461fea645c7ff0e321fa43f7846f0fda1fe40f7854b06ca23d4600851b0d12037c068857f091e2c0a621c7ff0fd21fbc3fc81ef06ca310a487c90f0f25310e2a58c42991303ec3d88c8785de1eba641c4b1172d32064e9872898df12c41858b1d0bee17d43008603059a226422b862309ce09bc291840d927e169436286fb081a19ba0d4c599035131b65b38b450c3d318e31186210b3a2ac45a24a7f94fe0cfa62ccb450bfd315e219843701f928fe0688a3e974b160c3924b41940631445d28622962f0ddc5a0469f814601f458b869f0521238e47180330765213e0d0884e85a700ec01e82d294b7141c2828a5a988723cc44f4ba789ca31b4271440188020df25b0c36b130a29ae1f0851e8d0702843414a2f813e320244fc3650a3e1a2428d83e1091e17cc2828507113e1b1c30f826f0d2208124f8c4511772314448a83f706fa18043018b610d7212543694989963a24c4311860115e60fec4f848538f4a0d943cc469d86160c143d743cb86ca23ca199ca5d110503ee07d8c748353149c2f98a808267214c22c40fb8f2e03ec0d487ff0e3604cc34e8c58826703ec3fd83330fea04cc3b98b4f0fe504ce25883cb0fda018462b8132879715141bc83ca8267322447b813301c61bfa199c0fb0212260464183850ee6018409a819708c61fcc2558ba6835303ec0d48baf0d3a083c3908bb706660b6a34ec20f021226044c389d911ee28bc1ad41a981f62624535878b0d3a218c08481a908c529ae6418c6310dd262607d8a6b188631bc34ec98900c21a72637c10913020b7c1bb81fb191d310e17d878494d703ec6418b91096229ac6378061188603a449b87d89887310c09a4c6f94d631f42588c6f0a7a0f2c1bc87d29907320c0708c8a98e701040994c5f8a8a32323ddc557190d1a7662f84b118e60bec3bf893701d204d43dd82dd032e0244181869c835312ac0d44c8f98e6140c29e8528991b0de425883ca9313317c17d898899170424641898111ee038c1ad4c89820203840994c6394d61f924c4c77f18c631421e5c3cb1311321e21383b4990b05ec22c4c83821204cc09880ad0f75320605184e698ff12bc5624c7d85de1f7a63dc2fb0f1903ee07d8c7498f307d41108293053e023a63bc88d17321eb263ac80118e30bbc3f3414386e6111a063c143018d313e47b8c0b1222311e0058057107a0a4c0fb8bb584160882541c6050c3d03ee07d879798aa1fda094c64b0d1e080a07dc0fb02521e5c25584b10fea042423789db870a11a23cbc1290f2e03a408487f3126e1fd24c4c4570bea17e431089db0a511e5e09489890f2d20f602b80e315051e5e31086050f9904a641e80fb176a03a4021810902020414093812908e6216442f84b108b217d43108a81060621842ab82990456242438587d7005a1e5a5dac83d176a11bc42c8a6b0fb12ed641e8bb5188d1a7617d869d0f01311e17d877e976b03ec1c2883d176a11ca613c05b038a04b25dac8f7188a2ed2541c12d133706e4613483d907a266c23780e9150612c45c8c2ef0fb52a0e49b8a830fb5266e4cd883c941328945c882d8933711bc03082df040e266c62f84b10352313a34ec4b10eea1dec4a486210c460cfc1ec82f90c02180c2d1869c9337311c09680e101c6302a41ec0fb18e2266c064847302120b74181838518ea20f4224844b092e0d943c2483d8bea20f24cdc0fb18e211cc084838514121e2c4cd81a8988317cc30a8526941311cc08482dd05be081c07d838518822ebc6388c5d00ae04b40cb87bb016202a46398a0918eb0bec3bc4c7385f61e1a504cc73092e1e1417c836511e6260c504876c98e7266c2724c7188e6042463880e101c60b7c1038c0a98e311cc1c28bb498df1f84541c60515052ed60848baf05ba0b7c623827f025a016c5da808e98db02840d94c6b86761392634c35306aa202c258845698cf300c3d04c6581321a0a5e6c4a71799318e3c383790ef1318601d803f08b9317e17d8780982f010460b4c5d85f61bba62dc3ff031a05825a7c49713bd03ee07d87f710022d3c62cc7f50962083c16f8c5781d224dc3f940fb81f6315617787dc98a7024c3ef40fb85de1f9c5a78c09041e1484163811308e60e24030855501f608a4149829f0a66011c5db808e9777069c5dd46dd8dba1bec24e83bd0b491afe35f869298a312c45a84a4f87ee293a5dcc3531772202a397c03b007e27743974b61896224545dc898509c61804301837d07ae2c8a07dc2f90f421e543cd84b1086624dc22b837d0d721b0435d867716c213941ec848f0da6180458c89150ac20c3c2ff82b501f52d8621981a106762d8448a8a7b155e18043634c4f8f0229ac3b84c4d89aa11a2344c3650d1225d2625c1a109c9312610785530a65311e0938c42988b0384071870a988707143dd4c41821a031c49c8bbe987f23dc37b4c3d92c2306261acc350c5530ee3ac8365133d23c61938a2511e130a6008801b185130e610788fc986f01a41ff4c3589a2023a619c1d1108e0b72618c2ad0be130be10788fd045130b60e881bf011d22a62a988a89857132c3134bc5978a1e2a614c0190e0d309e0e2808e984b004400c801b0dd9308e0e2812d1843038c0708702983f) (ReplayFast.packedGroup 6 0x17d43684b9b807231925adc15907252c5e4a18b17059d2d36369868f04091b6636c820494eb00640088a749683128c2c68610964b077c1024ac786a20d5c28b410b8bde17c42c185c4818f042c0634a0f8aae0a64507808e889b25ac60a437186e2113254cc107026902c64ec80b1026928c602d8136945714fc4404a2186a60d5c292499188662fd22a1c3790b32150c54c85d70ba614941ed84130a122312144c28917cd24f6309833705210966012844e8117057c250808b132208e412c46d98db21a4a378ca2b07e2288413e86f08da32b1c4d1431987320e7c2a2837e862f235c08f802108310a4649e86d101f603fc3fb87f30ea6036c38c87e90fde1f343028315062e0c643fc81ed03e228c432586710cce06b408f829102312aee13685269537163451e493d81fe1fcc07d875301b60b1415887cc8da303fc3fb87f301f62c9449e86d1092e1d4c06d8a7b0ffa07ac38c87e9057e1f3430282f3151e18843c988d909ba162c129811f0ff208b400f81ed146222cc17646d181f61d4c3fb80db0ffa07ac38c87e90892113c06682bf0bea009431084b5083206943e682f30f2623642c582530ff208b40f682ed116a19f454d4419889e13a408f809d15760e5420c80510cc21b42518c2bd0a2226c24d4c6a5060122b60f688ac927b03fc3fb87f301f61d4c59289a9092a036c53d87cd14c629843fa87fb127a07ec1078a030f6126a606d8a7b0e321fa43f78449131617d43fa86210c3e28cc25584b50b3a16543fd840d09d206b451889a90fda046c0748924964b03fc07d87530fee2c943f9493d8e321fa43028a610c42187c49e87fb09ba164429a811f009a1fb259fc36f0eed24f630f893d0c412ca62058596964b036c38c87e9143e0b1447a85f70bfa0acc15a8931122a25bc25a84dd1356046401086ac96232dfc08e4af781b623d254dc435086e04f24d4c01f01b6112422785f5086a187c2ce8b6706be22ea4c4c36b089d251624a840b09d124f625a8b668d8b29ec455468d8bfa0acc15a89a90317192c32e805081ff315407d89f1131203fc60482ef01f612542478751035e26ac06d80490fbe062c1858bff11ea0cfc0fd8b3e831706bc55a80db031626ac3468a5b058a07b449e830f135a25bc362851116fe18642ff493d81b60b140f68a5b035e2ad40c589ab127a1b142fa8b9b13591b164d4896f00a2144432e85ff0d3f1804369468d8bfa0acc15a89a912de0dbc325865d0ce2014403a829195362dfa07fc2f901f627c44c486c5128a03fc163830b17fe2ca4591869f035e1d7451f868d05211a7e3628af70d3d0a461578af70ec6296c14840ff81f61b1417787510fb206bc4d5818b01b6033450f892109d2007c4c5844f135a2aec07f839503da19c435a8372950f007c53fc1ed135929ae30184af0c4127c61aa8351100e25bc3aa498f87ba29aa4c4c03b0e56062c38249458c0612bc635862081f703ec63a49438b322d6a48fc1f50412089207dc0fb0f2d19362a5893a85132a1c30f41f38a9215ec207828881f7302407d8c8903e62c44326489f8a7a263a427c54b0d11193638c87e90fde044c50187290c9a12c45a78c51122a03e4311891f1682148c300826f0fda14e45d38a590ff21a5444f81dd0409193639480e914061c643f487ef02261fd4427864d1286125c06e8a3f11ea235c012894492870abc38c87e90fde1fe452d894501a210dc51f89b111ea14442ff86050c020c043558a588c9b0abc0ee81ff0c9a1fec47f87ec909f1fd439480e914060abc38c87e90fde044c62187ed0ff207bc52d88f501a225140ff88ff0ff51a7e19f869f09d11a3618584b10d1a2d32362c4b518951a7e130869e8523251407e81fd128503ee644830b01f62ffc1488bb917221a361858b1d05a612c463789f11132314431181b106f209bc63189888523322459480e917fe0c2c16981f302261144640846305f2181430086030956188c137868d164a1f3c3118b1d14b21b14350884f0b320cfc51782908d8b12543118b1d14b21b144278a7e964b0c2c58e8bff16520b4c57a8a3f161e03f44a2867503fa19ac591c1b1067e028c274468d81be1a3447a4a5b81be2caa4f8c30b096227c462886231262148c16641f3981232240f98a5b08e61fd4628891f16230c543e64a5b8e321fa43f782af0226114423787ed0c9a1fe41b281ed03e226c44a2892b0f9926c60688b10928b195c328864b0cea03f403d8075161e2e843008a588c9b1ffc38c87e90fde0b1406f80d10ff2152c1b2868914b6146a0f9c1f308e60e24644830b055e258c5dc8b1d128a23d4346864c928b0c2c58e8bb907120abc4b180df0c9b2e4463789f1113206c44a241f3964a11bc2288c89164626c4346864d17fe2ca412181130d7a07cc068843708960d9463e46bd85862a92346c1f118f907ce0ee830b163a0b4c35e80090a961a340f949b186162c745ff8b2908de114415782ef058a037c06889b10fa52c761fd83f90c4526c612181130c761af41a883570a36204a35ec30b05a61af403d8075096a06845878b1d16a60cfc30082910d42296235ec0fd0ce219d4339864b0d7a07f40ff837f0caa24f44d84b2396461fcc17c879e964732241578113121e0be43f787e90e321ffc64584730fea0e242588b4f18a224dc07c80f70ff207bc16280df123e)))) (q (q (ReplayFast.packedGroup 6 0xa1c0ab836d0f5d0f9e31984a507ce18422e7c03905de1ebc3ed88af1331173617789110d0a1f743f187df01b622bc3188a4b14b6123420c40eb8b9a03ac0be8b5309ce173c1c98be50042062e0f6818a8b9b29ec56186650cce173432d8a8912f2014600f805086db2b0c01c811306da036c39489ab140623d44f880f101da077400f88b693f31254247844513f12d265a68b490c512d6e0f081dd0a312d360358be116c52d260358b6304fa094256ac04708d21cc2521cad51486160c3d44b0181b62d6a576c4cb08c5015602a81f700692b861b788aa9313109c4a746d18c0e1824368497d83de25f248dc49513110f9e48d84c507ce061c6098281066122be15782b10f5d0f9e48d84c515da22bc60984fd0bba0f9a29bc4cb0a6d0f9e1f3842e94af29042c1887e8fd7061c19843218122014201cc03900ef276463840398676036c3f5843315c22c044ec830302260ce417789ab023227c44c588e101e6123401089110c761f544af87df0fc601dc31980390fb901de52b861080730c8403b8271007205642e9495f8c62292a3f5c33b1722276406d830316920ce417c82ef15861fac5658119156a03a45a687af0c761f8c357841512be09c413682e3041e1f845b487de969b171c318862b0c5212ac26585ad09ca290c5c947eb96922b0c17782f906720c0c4ec891b01b60c1c184836d11ea26ac53d801f169a18ec3f186af0fd6105445d4b4d8b8e18c420c862b0c52123426585ad148618425a4c303123631523f5cb53009a1faa475c41509d11abe2eb84e70b2223aa190c33b12be0c8420a89410d5e13a42b98a58967710142ec47eb8fd612f232fc4350891173603e869b0cd61b9432a865f023e29ec2e684bd04622d4c00080508b9b19ac3728a7b023e2a9425e84e716a622ec010844b0bea17e42e64b0188a21cba570c17f19092b2e0b98aca944b2d4441f42558ad215b412a49fd853227f21b6c843035e2ad206cc0d906d928862558a36846b08d41fe4a15813626aa4fccb030a351b5e58e8aa5174e1b5c3104619894a18624ecc93d00f60cdc60786859222129417787e30c3318f452543578c3e188413786d6860b0cdc604807b127a0c1443f863d05f61e142528a4b05f21e92182c685127a1a7c17d89d905f20c14211861906ae1db24ecc63d061a152c1b289d30ae21844246844f088e0b0c22149d386ca244e2a58bb90eb70b0c1c943058c7a1de418287988d3f01ec34ec2ef0fc51a1603d893d0ece18f417d874b094a292c17c874c8d07004c00587068cb3292c48846198c7a244a30ac2cd059e08040ff89a08b9712c459d40bd819602f408c430d927a218c03d830d111514de23488c30915105e2848524879318144e9892a86af155c50a430f80660d62186c63d05f20bec3d5878b060b162c1e4419d8b1227e207fc03f007a14a203dc07b01fe036c17d819c81ff01ec309833706060c3c18683050d3a1f3c38a87d501b603fc17d8a2509b20ce419d863b01d226ac5d3835713b21f821abc5991502175c04e86d6836b1f3c30287b283570d441ab88130a8e146a0cec07b14e62a9403d8157163a24f426c819c82eb305c1d7407b80f60bbc1ed407b835624f426c82fb163a05d403b807b050e2a345a4859d036a1f3c3ef861f0ba61a1453c861882eb24f40d58bef02ea136415787290cb22ffc0fd8b1d05a60bbc3e787e10fbe14dc146841702fa03e431086230fb617cc2c885cb0a6a2dbc28b4537927a06ac5f7817509b20bec15787290cb20bbc3f08bff03f62c74169833f0c2a1a0c5cd85d70b221c8429b853506ee0e743e946598b3229844a1862308aa12ac3ad87da82eb05d4643441780fa19bc33586930dd619d420b8c57040a00140ee81e101fa2d8462c46198c062b8230ac171152e17dc167436d86da113a0bcc17902ee24c416744b98b2a2d321b8c36b0af20dc220bc5990c3228ca0bacbef05f624f426c81ab066e303c17787150faa1f3c1ed8175051a0a1c20b87e10c2a1f6c60084b9096e199c36b82c315121f7a20bc7cf0fca1f5458087de87b7105c3f2417583560cfc17787cf0faa1c5449e8337181e2fbc17d84d90cb21f8430a87db180212e425b817500ee16740da85d70ba6187c34283db0d3d05d60ba8a209803083c60e86228c2b083c0848987189d05d60ba86150d06175a510c20f0c3e16444b287208cb32c742cc8a330bae174c51086230c02180c1ed80a102ea19625f7c2ef0ea12c062cc85031466250c31186010c061b441618519079615e45804ae988662ba25f1c0df17dd2ee62a58c00845f15d411749a78aaa269a1f2c3e507ce18425d0cb1d18d91a362ca8be2807300e4346440d87f61032580c03f16011a0e1fa868296070d5c581422f8c0e08ba41ec00b1079293e00a8c78934f11bc4d34a1d807e293a3ddc05f0f75150e0e88a1c89f3016c11041ab860a0c2c3d782fb17420c1418181ab0a8226343f041ab860a1d443b8893d03921294187830d06721c543e787d5060626344b987e10fb616642eb81ab0a86101454087d3095611c427c4ba1860a1f9258bcb99110106765d38621033a2e82512c0db067604623adc46d162d186631189430bee180c1678455097506ae2cc83030be61864293875b0265055e0d581568faf28943eb4ba78c02180c3684ba18c3e18842ce86d68da3) (q (ReplayFast.packedGroup 6 0x1d9401c87fb01b6022c43a873d04720d3c1a382c5032e121c0f589ab04fe0124110409d811621d4154809d018508e615887e0813701840848c330d65022e04d848d1736022c25383f107de1e1c42f82ff01ba1e9c4ce81eb0d91022e1b98b9b057e1d9404d8787038e128456487e105e61e9c2c386890606022c14e8bd9069e1bdc31a80e111121814531862110d612ac3e2810313b5022e2c382bf0eca071c04d85a10e7a005c11c808b0ade316c2e1806910511a263c387e105e61e9c15f876517f62e6a045c85f091a0324071899d0dee07ac04544b983de2f9215fc0c30136129c2508ac90ab6217c24685a1110a212440b873b10fa221c50f82bf07d90dc602d8c188137221c42f85a1110a224c43e8689013612541b8409b90fa1684449888509721a2434681ed03e229ec42488170e76026c1c989b11641026e1b9878709b2184c148887d0b42224c04d88851092205c39d83650a2a144441987e11682232421987650f8a21aa464c605151a2a3c15e83df14a606b450a47c5838e018423781368d1b16844428a7b11b60dac60046898b4221f444983730f0e12e426c86130522026c424873b01b6034406f8765038e059409c84830586110c4fc844706d62c0c5a087e0897312e43b2888906e61e1c04d873d1736071c31a816b0c2223243d389c7049e20a41a544b99112168444983730f0e21f425c888900721fec06d86350c2215c45f281ef0f4e2f2c2c68ac9099630ac472862a87bf195434688c48337103c4808c83096212642738bbb03362d9c34485d6824f30b409388e88137221c2d088930136030e1b987868137026c444885f1326030c25c83df0ec912e6435873d00721fec31a87e111720ac440a87c48187026c444899307be217c3b280390ff60a7444480c90fc20ac416281eb0c6a18445e58b490b1a039456484cb01850f7e5b787fb053a18d45c2409b90be03242d0888514f6264c12184d91092205c39d861305222dc45ff84b110d60f7c4a28ae109d2125c3c3887d180207b449e87c5055e026c3b28bfb0fc20c0c3028a8d17ce12e430f409b823e05642ec85d101362d9a49ec4d9127a032453d85a1110a212440b873b0fc20ac45468c110eca047c0ac8a530136229a608c10901c2038c61f4c019092205c39d8a7d11b61b1c1b7877705892b862d0888510be2dc45ff80c914f6212440b873b082a136c51f87e1151a24fc32a887d0d1b03ac53e43df95c206b442f85a1110a03245ff84dd089e137c5b884d9127a29ec4c982431092205c39d87e1151a229c52985d707be1a32570c85f0b4222140648bff09ba113c51f84df16e2136449e8a7b1092205c39d876518021e1c07180e10fc21bdc54681db0366027c52985d710fa15741ef8ae09803217c0648bff09ba113c4d1819716e21364309829114f6264c0d384d9127a090c2d088851092205c39d87b50606187c2ce8b67114e0f7c5294bff89b2184c148899317fe065c3f086050c420c0c3da4bff8b42221442f8ab116e2032453d88170e76139c20a8b670c3a18143f04b71951e1f82503c2051405278e5b386890ba5264e3d388c985e61f82359c46f13c516863f086b31066155c5b787fb0b420aa417a82f30f0e1e9c5c28a4b0b161d9424684a1094e17ac42f8ac90ada281c12946b396de1fec2d082a910fa1f8417a82f30f0e1e9c5c28a4b0eca123442f866d81b625d2324c829186916865b7863f0ff50f5e21380830aae17bc5b88988872b18e461e437385ea1f820ecc60511910226041808903b102760e78643069d008624b80d5023e046446b8a7b134613944c98395013a03c401083d706e61acc33686650c9212f418d85a097c30a5c1a34993892e264a5eac34f06920c944ca4b9b8fc20bbc3fd44f9840e13e460c4b7d8202309c60c4b6f85de1f822b5c84b011e01a42b582a28803116422b80ef08012d362a885ab0bd52556083812e8d8b01842aa822687db151c06d8a1f03e207b4580836b147e1b121bac45f12aa132c07d418f8912063a017c02f07da0dd25a0c2b10c0a17fa59dc10308c92cc616882cd02f603f257ec1e50e412a1e54387929587181457e4a9b8ae22f62543c5871535293e0f581ef11b208aa502c291100127562588a36920f109c2f745939662241a124c2490bad105e2c98416916f09fc110458f81b61fca25bc3c507a2163a22dc433115e12dc36388ab0d7603dc1be845a915f10cc49b845701ee100238ac45908ae03e450e46898c3a188c1318b448d0b081c52745cf86ca152c46d80d101be27e434445cd808631ca2d3c33b03650c4e18984cf82fa1ca21b1c1d3185a03ea025c04b06c60e7a204c40908262e821f3c3fb17aa169a1b6c58d18210cb6431803993b200e463840eb83e2281201cc337181e00e40d78c55122218cc2528b410d0a2f2c308857105de0cf40cb863b103a130459d84fc80730db401c811307ce173417780ea85c7133c5be415784160cb417140eb8072244412189d90e2a1f3c3ea863b0fba036c08c833f02ae26ac14380eb0fbd17364888633094a2d045e582ef103a1304483833f09160cb41978285028e27545b18069039a039462d43e785de1a14488836d058e1f743f180db0c62292c08c848d0fbe287c4908b0f150e26aa1b6c33706da06bc2e783e718a90db619b85cd0b9e0f9c1778039067e) (ReplayFast.packedGroup 6 0x91c449815910e5224e2cc8539055e1ccc40788430ba6174405188730a06296c44d8615063a229a123c24b048e174a444c29d110f1e8c209c1ef10e50c4e62a87f715562344189859908261f0456187dc910b0bfc3d146bf81d21ca2209cc550fee2344555831310b6104c433843310e6140c5a087dc88ab0d04476871a88271f74530830312e50c4e43c831303f6083c3e0839b97ce1f72189c88510e61fdc42d88870f82222435f882f06ca1f7454682f303b224ac3d18313053a0884024839b073e11542098808911307ac47a80c901ba1e0c497888901d204b40248061105e0d944e9839f0fba1724561488992561f72443c85b0e66203c1f485c50122016c16f822101d204243ee81eb10ce2a3453e8b61143224da442c54710e5189610782df05b60424312855890fb083c35f4875907a21ae082808e90bf2df45d68c191052020461b485781e624aa425c3e900ba16aa424c223041a023a423c9b101be2c0a3d3c33711b21e9a420c2a713c120ce38d83448017002c5ea409b8016026a093c00b024d192600586488ad7002c2b5436380160d8a414c00b13350c3e005830e902f002c4fe40b1801602c23fdc00b141d171600585c48fc3002c61645b7801616da2d5c00b0b55043e005810e8f4f002c4a9479d801625323c3c00b11f91d96005894a8e8b002c45c4741801624321ffc00b07fd0fa600583e88533002c14c473d8016215a39dc00b10950d660058358879b002c1e64739801623ba1e7c00b079d0f0e00583c28e63002c423472780162102390c00b10511b0e00586c28e3f002c3ce471d80162572201c00b0805023e005808e8e37002c4ca46ad80761ab2389c7b10ede2d643e3470f896a2a5c27240d381a62cba37bc0390e151b9e4c0810908da3132367c557084e2dea316c5b5065218b2290c365072d002e005874487af14841eb408b969a022a364c9bb01151b1657e808a8d7f1b1404542898512022a359c957011502c6058808a82171484085468d9782022a341c91f01151866624808a8423084404545c59872022a2dfc98d011516f64f6808a8b7722a404545b7983e022a2d9ca0d011516c64d3808a8b5730bc045459393ae022a2acc7210115119e233808a8aab237c0454553924a022a29ac535011515465c6808a84ef148413b453396ee022a298c9a5011514be4de808a8a5b2464045452b9702022a1ffc6cf01150fbe538808a87d3242c04543d3939e022a1c3c8bf01150e1647f808a8427084c045420d841a022a1c0c52b01150826104808a86e70e04045435f8b66022a18cc5bb01150a562db808a849f16ac045420f841e022a113c553011508562aa808a835f154404541998a4216fa0c5c52104290456298808a813b14bc04540878a66022a042c52d011501fe29085bc80a316c404540478a420e1a022c5210b89010e2908558803f14841c240159142022a009c29d0695002e00a800b00261f44021871b003e0bd43774043802a002c0098c0a803f010c00f8641039e005400580130fa20a541638087010a01fc023804505e60ffc373806d094a184430c8bcb07a605941278489069613f427d8335006e02741d485328087005400580130fa2007c07282ef0e360bcc0cc86e680830d7c18c403787d210ba00fc041002a004c005870b003e0a5406e88f505fe00da020c0150026002c00f82fb0dfd00de0f580510dcd007e00f80150016004c1b9401f803e002c00980150dde071c14a8041008600dc0f588f5019204b201bc03700a3011402088d4806f0a543878037019223d40f78738806f002c00980150dde007c0e38041008604b200fc295055e1a3400a868307de002c009871d00a21c2c23c8389052a26ac06d88f5003e0464076871f006e04542558b7f03161ce208ac04315a9014600a868300a2045400580130e3a069437781af0e36067c0d68197052a0fbc022804111ea07ac385847901ca164c11382950e3e1c9c2aa808b0e72296c30a4593852a005434188f501da1c9c01b800b00260c0c2c986b30caa0c6c37486bf0e8218e45ee46bf8a8e1ce2359c71f006e03ac39c459386060a5447a868d0b2618d41a58629050a0aa414e85910e821c3c12585d28b270214021859315a9014614a83ef059e0b4423c80150016004c38e8683035a067c13681af07121c2c39380370cca196c3358687052a270408d805111e91a361f7845108e91a261be86bf040917362a385d68b8706b458843ef87de27a4398459392721354242816481af035c59543ef80fe021c04288d3002a0fbc34185930b43036c4c54593802a0fbc341800b00261c744f487310b26021c042807f01b6234a2c9c295010e021403f88d3097328dc079897e890f03c40cf811887df010402181350b9a0054009800b01ce071c1b9cc0b0dfd0a565d7871282932764385409d8b0e027400d8011003205243148a5f114a0dcc3e841498032004400d83d310520cac3e8814903ae0a541b9c2f50e2d02762c989508117022c43a8b6f0ff6190404e8b6f0ff6022c43a81d5069e0a744c942bf83de2ee2118c61f04c62b0c2b38699046109fe21f85ff0c022e9c4558151148908e64ce844f0cbe28fc0f888ac813b217c04e876500721fec045864110e9030e288843f0bfd027643e876500721fec44380db013a221444980c3053a1e9c2bd84b88187))) (q (ReplayFast.packedGroup 6 0x22261488b02863f0a4418f41b3852206ca443c29115d105661488158910b0a44453487b8522296243cc291168d21de1488ae490e70a4456c485b8522294a0dbc291036d21561488acc90a30a44462484d85222ae2422c2911511210e1488aee877f0a441df46538522194a369c2910da51b3614886cc8cdf0a44337466b852219aa333c2910ccd01f6148807c8ccb0a4433246c785221b1a32ac2910ca9210614889a0907f0a4445d483b81b60b12417cbed10c51b9e4b983250dcd209e20f85008ef70fdc3bd4149947a006400d80110291205e21283ae8dc70a4437186e10d761b4c1bd84168fdf070c04747d5884a075c04447b988521c823cdc4fb016613da3bdc4a30c21191621185f087c7082443343b3876a0ecc1f180108c87023c38f864186be17ba2e7c47103aa14022d3caf113c500860d2802082e705cc2d345218a42173a094c03d025118f62bd897c8c6f020440b46338aae210a2eac46f0ba918b60e8884089b318e4316436381060d8a07dc63f01f511ce26c847288f3136423c447589b211d2254c4d9095113fe26c8644885b1364216443189b210c2215c4d90855135626c84d489a71364269408989fe022227ec4fd011113ee27d808889ef13dc04445018a0202220e9c1d30111075e0eb8088837b06f404441c1838202220e1c1c3011112fe25f8088893f127c04441d583aa0222277c4ef011111b6236808888d711ac044447188e20222278c4f1011113d627a8088885310a404444f389e60222212c4250111108e211808889db13b404444c7898e0222264c4c90111130e26180888983130404444c5898a022220fc41f0111128e25180888837106c04446318c6e02220e4c1c9011107360e68088894b129404444eb89d602222dec64301110fee31e808887f318cc04441cf839e02221fbc64101110fd6127895881f718c431e80fa85230a443f782ef0fa90a463ea885107ee1ee42de8089108a0a44290882705e61e6c14e833707ea21341ff885b10a90fd61fc83fb07ea151c56184e30ba22acc5ca43f78522148441383f907ee155441d45bd85221484413821507f20fdc2de877b0fde20bc54987b90bea083c22b8867107d1dee290882707f20fdc3bd846b107720fc5a8883a8ef721442908827108a21dc439877a90ef073c3bdc77b05ea1f52439c64107f60fd425285010c22108c2b8884d0a8e1742433c373010d16f641d83f907ee2894290882710aa0a442de485b963a2ad431f830313fd148641d885107ee0fd4422854b0a410a4642882910a062112425c71b069d0a46422853d0521210e15489be905f0c2c58e429187ee0fec2924289862a0a2207dca0501f600e4148886481f703ec182876a90230a7c149808e824b1f84105812511d1203e20980148fef228c32447dd801a038c0358c5a8f83155c59647a383a228c23cbc1d10e411e0e10a884a8b2704242c94761841e2734399c7310b7d1b660e3834c8daf228c04745d586e62cea2dcc0510c4d15ae1438307067d0e56127856e8643089c31f82a90b06093c2f543138fc204d213fc31b0b3a270c501423997ce24ac10280ed155908c62e38abf02ab01441138154811302243cb41558c52189c2f58c1b032a09d4393833082832e4c4ce4089872a216c0aa808902821f043a283128347083c00a82df009229a20a0c0db028106160888191030a0d2a0a0c2a90e66203c42188f503d621cc0f787a317a6162c24682530472113c4d1822d0a0a0d9428a8141105d022643c839502aa216c43b81a30f8208c4044830306561c8419487dd01221c6c15780db0e66203c42182f305ea1e8c3c188730a8e2c0447a8a5b06ca07ac30a882f0ad6085402f868284631f0443c887b0e66203c421827f10e624842fc80db134628fc47a82af0a8e07bc0ac81ed047203ac2ca823114f109fe06d88f5055e1ccc4078843091a1844439854703de296c0f68b010f460dac28885870b1a09fc23d8ad6811302244338a210c55022606d88f503d6044c314862b09a2132c38d8321069616e40448ad712d2221a190c2af01b61ccc40788430696065c439815911ea296c4d5811913a607b407980ed10ce192c324865d0641068e43b839510b6044c19b815503460c9c2ea83468347068c43d45d58e8a1e0c14e8884872b05543b08395053a1e8c17987dc84970aa4125834706461f82209c5bf00b61cc21cdc73106990e565c283138f060bd43ee42ad864e0e52125c349069e0ab439842478562037c06e80d1113a2044176415598aa1fdc55588d110b60c4c0aa87c103471fdc3b080db0346046408d839b01322a5c3ee873310860bd454681b68347036c39980e911d21f7417a8a8d05e629dc3c187a30e820a741a283030e62024436b415586261d8442d80db18aa1fdc55588d1055e23d41238049023626ac07880f301da0e6c36c83150636036c1cd88f50e66210c0aa861d154e1b9433585d50346092c444415581b623d4399880f10861654209888902aa08e4439441381b6104c47a48898e66203c18086a501d621ca36cca330c3e1884166859d154e077436c439b901e210c2fa8aa9174d091e1898c5511a2091c0fd839a848f216c3b080db10f223d40f582af0fee2aac4688733101e210c4448225048e0854439882f02b22f7a123c53910b61d8406d88f5055e1ccc40788430b32) (q (ReplayFast.packedGroup 6 0x1e2221dc20f0ab110361e785c10ab10f862e2880f07c1066e20681ab033620643c6419b88761cac3bf882b0336216221dcc030f0220b44bb8868881b223c3c5883710c621bc2588497172d0f8610787e30b2616fc1818327111a181430f85910ab10f760308783108e25ac02388170e6107060e981c1011d0f6e212808e8733189c315872705021faa1c8c187011d0e3e2358384871b2954047438b89fa13ec211847686cf0f1420f84fd032a135a0d3c1a70e9603cc495877086171df436642d18b7a2f7204cc0f3086625bc06d89dd11ea046c08c8025071e026441f424d88e227ca0d3c11300ea069c3c480fb049a07545b9424d860a1dca0d3c77f0e121dd403a84330ee22e8c0ec892b15862f9c5a08a8d01ee16540f08a9d040a037c5564153887603dc22c41338d761b1a08bcb51130a0e2c2714095852e1f8203ac07506060c2c18a80950265025e0508433088e285c38a402b82ca00ac0b34095812a045c04b807506360c7418a830b060612c430985c706ce255c0508415091a139c2ec81a70ae209340a98750859317fc07b8888849b13fc30841538ee22fec3c8857b0fbd025608b809700ea0c5418583030a7202540f587510f9a054c1ed87e282a718fc15488bd12c22122099c67f0f99025608b809700ea0c6c18e830b096211446348c610266025458c85f30bea180c300845702a60284164837d0d721b4c1ee83e10a3a0932164c0a106ee14e422883890822152c1c684e7032e093432986db0592238423980c9010e20143b1424d892a21720a9ca1d11260e4422e40958962025c29c80750c2e0c7418d81330b221264168809502a6151c1f7843310b9054e2588c6108a231a429c85a50dea1bcc37d86bb0daa1b2c3378153049a0e6422983ee873302845bf8b5113920e641ee82c8849b02842a7837d16a2115c4e482c90bf20f841ee851c82a71bec33786f50d7610342088b26814325a4272409580ea12c4630811706360c74185809509ca138c05081530365025603a830b063a0c6c2588c610b2a185c09985610bfe10cc2b280970aba0eec18a809502a6093204ac31b063a025433786dd02a7054c47a424d8dba1aac3378957049a0c0224cc1fb05962ce408a4367896231842288c6906ce287438a89c914ce16545b3893f08bb0f64271849903650d9e2588c6108a231a40cd81b316a50b2627184e7034e127208bc4b101e611741bb807502660b440fd809708b217d458c8591022a14e418d831d18c2170c03e86f90d26287421c85f908a231a410281dd05922d4c4ae811711e90b2629c85a50aba1464113887e812f01d4258809701e604cc22c845d05a217d42918b18826717f4164845881f31d443e687e30ee20aa431f8b84812f01d418a830b060612c404b81330a820b2c0d440978ea21f343f182a90c7e1b64629877080eb172c258845105a631a444b89150c4624c407c85f50c0618042c882cd08ae07ec13783770a460454206853909c601d4332807d0e2a224c32d869307ba0e7c0278001040901d625889150c060b4c2288c690c46180444b80f912620b3413785f508ae148c20684e309ce07ec2c88377022a14e407b807516fe069c1cf83dd0ca61b1c36d849d088a0d9c45a81dd11e9025604a809709cd25a605084e280eb01d4258845118d2245431189570bea180c3008457081a0df427186b90d761b4c37a83e10bb216924aec40f172e2d9c1ee839e92b316f40ea834c92af12c451745a38b22024438487750c7e002c05980ad0bda19a42db85710aae140c2d1859f0ef2145c1b08a4692a7181448a87810c4212bc30f8591151e1c243ba8a33041e2a342ca8ba11012103429a8b430ef124361fb800b121a070c38d834692a30aa44a885bd068d25462de890c836f04640db811a929f0dac451494d90e6176459485d2926b03ec2e38747126a25344478c7110022194308848d094a220c29081ef11b22e145088974929b24d42b8858b11061eb40f788651772223a49acc7510ca220c49a87ad03de1d141548b850f962bdc3b54935907224d42c182a510ca1f9c1588557170a17ac3b5856d144620ea49dc4231275252e400803910c924ee0e484710a0124d607d893514961eb417987e6926b12845e6476587a6023a2e4c731135e1d921cdc5bd07350f9e1bc850306ca26444ee89970a4a260c49a839702fa09bc49d85c907cd24161068904927b089c107852c818f04040708c27018e023a49cc0e301c21ba233ec605056e227445a8afb0cfa120417a813c925f0a642f649258a8a0de429241cd839a023a48fc49f09461c921ebc2ab07ad24663988346921b1cc40eb800a92170cac38d49018542253a47fc2330d321a4459240a984b6094c05488bf830e22fa47ec1c303ae023a477c589174923962ab85ea91bf108c1da48d588520222469c1cf06950e6e21484f50735232621485ec918b0bcc3ec48bf84f6023a322c5570c8922ee262862a9173017c11248ad8dea1692455c49f09460522423c10903aa04d402e873112e5190e2de81d70386190a318c4c50c622c120dbc099036d0a46148884683370a440cd4021852200821efc29107bd116e148845a91530a4454243ed85220fb20b9c29102e5229e1488a6e89370a4424d46d185221b42452c29113f1228e14888aa8c2b0a4430a48a185222e9a449c2911689) (ReplayFast.packedGroup 6 0x1c2c0f5836511b6261406480dd091a271c377421b8436083c5ce8916843711c441b886301021a1410d80e91846147210dcb79018d039e10d810101021a14073820f146a302a073c21b020204dc040868500ce1bb40738c4518b9039e09b821b02020a7c06380e700d208fc05b84250261019e14f8066847f29744cb81eb1695019e5d58067016e1094126421d80c211c446f421b80b6074c09a41e796ea1392063c1e7043600c43e6821b021223dc01882f3181e1e4c0638c470dfd086e177810911ee244460680c7188e1f4210bc383070d079e0188b910fe9058e0b181e5983231c2063c9650416031a0b1c05b0202058c1b1812d01c231ea0b1c16301c230320b1cb7d181904c6018864e824f0a4c5da409580ae2ea203fc7270c5500ce2a2853d106100c621d81e512ca07942d2871b00660254093831301d2040410b81e700fe00c41e686fd1806086c374407f824e04dc0e381e708ba00cc10b8313020203a40f28163012a07ac03f8633055a10340fb82d70f020bfc3d0407f824e1e8c0988095062604040f3830f042e058c02381e50b4a1c6c1148043075e10c41e283c7078607dc03f821b8c6a158203fc32300fe08fc14141e783ca169438d822903ce155c04a81f50066085c093831301d214e40b181eb12d60c0c193821b18ee0874601886c83cf02540f38033042e049c18980e903ca169438d82290a72058c0f58043055a092c2f082dd026e032419989dd18062f3a199c86912f620b216ec7e106860a0a125c1e50b4a1c6c11481630496010a16bc2d718be0cca16bcc031071085e09381e50b4a1c6c114816303aa085c02182ad0a8625642de84d7090a1cc42148500842f0254093821703ea153c01981d5026e0324470835d07b9085e04a812703aa04dc01883130202058c02381e50b4a1c6c01981eb061e1bb452e86df075e109427f412783ca049c5ce8216824f049c0f285a50e3608a404a8163001e07d416b8633055a11cc1f0839b0b7a1cc44f08367170a01ca16bc09503ea07942d2871b0452058c021847112d60c0c193821b082631dc53189490fc5085e09381e50b4a1c6c1148163012a085c27f82d7075211cc126c4290085085e37e812703ca00cc0b18095042e03a409189dd06f21b7c12681f918061ba431a873c842f1bf40b182d906060c9c37487d114c629844a8801c83cb025410582170fc2114c0f242d7805a1d5a0f2c20b0fc2081c0fd845d012a058c29d813500620b741818731064e002c0f280e112720c3c1ad83cf079a0f0c22a86e715a62544367847283cb0c0c0fd845d02c6079422a863f08ad0796193809b8f1a0bd43f3403381360794019870b020214ec070877f05ea1f62019c09b11ce1f8404a8163006600c4016853b02620414084871b011e011c114875705ae258427984730d9e164a0f2c09503ca1e1c48445a5864a23b222bc7e305ef0bd43c4421d8b320bda10dc88310fe29843ef409b82c6025410e809b0aae164c10d885910c2217422b845d012a07ac0b18a3b0af61e7c0fa87d90e1623c40808865178e0b6222bc163012a08742ab859303aa06a4080870b03ea115a2c9c1f708af218442e8b990f3d087604a821b043a11740b1882b0b26115c018802d008614ec156810910ca216462f81d512b204dc398839b13c1115e04a845d043608740b1870b03ea25940218859055a219462f81d512b216f439887450852115c316459388ba058c080898705b22b6c42c830310ca1f6462f860512a228cc4304561864e18ac1a684d303a9153e3d082f30fb5150e0ea89590b7a2354398431391d20c4a22ec51d012a22040b1845d106e150c61081e503ea18cc3d58b991115150e28e81c702c6220422e8837013621bc030853b049a041438d8c050e620c9c16b89cd111e2d54445453b91d21f84096451d8f16126617a87e488bb126408488e908ba23dc3f287e1025a3084215449982c61264074886f16f2218a27fc7310689126647487e108ba04d4437849915b6223c0b18951111614ec440449d85e61eaa24cc38908e5117604a821900b61cc416c4459919a20da22ac54108a9115e039836787e20d9a22ac599146608ae2f98526835301842388134812b08ac04a800a824b12c40d44095812a0492229c2d7068908ae115845304161f8422a843b02691156229820b0fc2041416b883282631f843d1886b0261114e22a82210877016c39887d688570bd43c5422b84560fda209c86d10e229843ed422b882608ac15385c908e508ae31f81630826049c1a2873100b6010c115441388260aa43e0441388260a9c1a087d68827026c0308163024e0cdc0898345165a08841818731064e0b5c29c81fb040e150c215843b08262524531814b01f110ee4328939087510ae436842b10e110ee5a7878c885728e44344413896206a44308b4f0f11103637e86df18be1ba21f4c48509a50f864ac84710085058e10785c502c6104c1104163882616ac29c81eb041e16fc4b28303064e058c0fa86c50b221e0c1f0845908a60bde30f89670c0a2e3a0b1c20f12ca16fc19382df02020c0c1f481d1010616ac29c81eb0b8a203c3c1840d006200b40fb8757026e101421d85910b820f1c1e8842b018a13c40b182f70ba2115c22cc88315061f7a22bc4530af6187c302879088a720e44328a0b0f590bde3f187a905ee))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c45183010a222914175824a8183042c18789110f26043c3c7825d0942184425b80c106060a5c3a68791038e0c541a587ad0bbe18a2060c25d061e128430884b70f4a03043a6810704ba0c3c48887930942184425b87a501821d34141893a81830f140a5879f12221e4c087878f0f2a1c3408982a901822bb423187ad064e12fa060c9110f26043c4618185001a03040b4425d821e1e3c15783130e9a0a5c458825c852f0c3c488879306060a5c25281cf09f60d2c263871a852f1e7c06d810f0f1e0abc48887a502961e5438682970f5a0c5418e83010d4a1a8c33c82c514f604fc52280ea852f0c0c087878f061e24443c987a50f3e036c16c862b0c5213442c8871b0696065c3a081190aa20b2c499425d8f3e0c4c3a6830f021e1e3c15789110f261e940a587950e1a0a5c0cb81cf0e821ca4193825d0f5a0ca441d862b03e207b4255884116fe26aa14bc3130e9a0c3c4888793021e1e3c14b82f1094a1eb43088a43070a2e8c3c84297821e1e3c18789110f261e943cf82af02961e5438683270f5a20ec0f883850c2a02443908649052e0d2a193c0db055e0b3c06b82c5123629ec07681ed01d6228c35286010602188412a861e862724443c981c706260a0c0d44313861e041e08389110f26071c425430f92221e4c18786350f590c3e4888793061e18fc3d4430f8f220c4c3c88605061e043c144878e861f0c3c22883891222043c3c787950e1a14e410a87a50b32140c44d832716be0c741bd821f0d7615cc2bc88a9157a180c54043278b3228cc2fb8943059e248c3114313821e2e8c3c7430f92220fdc3c9420d841a26fa16cc9110f260b643d542f188d6131445d87d50e4102e60cf831d01710b7e4888793032e073c08c80d50ed90b7647e84fb0a0213241ed42db8b8e236447242d98a7a151c1ff87a885af150446342d18ac62c4a12cc2150a6108d651f864b17c6096447a4181961e0c24167417b855e26d4501817b0cce195434b864b01d608d20bcc1b111d502e60788179096a060204bcc5709c2137c04b8449017203f2156c6bf02590a7e3cf810f0f1e1eac15c8303038e2e141fb80fb0f521ca4074829f025a0ab43cc42b98606043c3c787ab055e1e7c0648b8507ee03ec3d48729059a23d414f81fb03d61e6411082ad8a9a103c0248853073d0a7e0748283838e043c3c787ab00c204d423787a100ea1eb431a8b35080509ce137854b0c9a101c1cf8397009a148c404425597ce09bc49580ed056e035c58488f503ba19f42cf8238849b0c0c168421f8ba6087c2e840c381860e4a125c2b91619049628a88f481cf12e44c5405d886611c4041805d01ce200c09b410f821e049448787910e62072c17a876c824b243c092800b121e043c19387910e620244181863f0f5a18143cf890f066e1e5438687a90c42187c5468a8f095e2d9c33589450d0e270448d87a4824b243c1fb800b121d043e087810b82161db2087c90f11e21eb43cf824b0e9a036c09282d901d204640cb8345069224340878c66824b243c0928347069209cc3a0412583f61eac48788f10f5a03ec1fb87a90416083c3a08541024a0d143d08a2d0e35092e018890e814f083c10a80a6847f16f4322421f8146221210ec63909b223f427e421b83f624cc10742178a4a14a4137820283cb08541f14157895e180c63f8bd701421c3c0d9410b85ea1e42080c43309620fba02dc63f021500ce02d803302ae086c0f287e502020c9c31a89b909390406445820b111e166430282170606040410e844d163221ba10ec2f30f562d8c215410187ee04043f7834c8437055c02d82db06060c9c3f281e5042f222c530888e83cb1f9407d87450855066e2ad88a28203075c1fb834c806700cc3b4810100b60aa414e888b162e1eaa0b1c4c309f9055e01981010ed1016e019876900b6040619687fe815f083c10a85bf014f0c94398871b1395016e033805b0e660a741078a3505be04044c38703122e07d405680a704b618340574101841e0b6c19382df01d2020c2e38101042a14e414e8157044207ac2ac85c10ada15a414e8257121a01a40cd415781060a7410f80a70ab209542e04101853a083c5e48229130e0b6c398805f0706021a033c20f00661da4445822700b60a8419687ff0ec22f244c3821680b71eac02bc2f30fc901562ab821c806700cc3d5845d05f21ffa019c0550066016c381805703ee049c0e08863018e015438181f70066015c0938829169e1e2a02dc45d0ffe0c3444780330202055c414878b05e21f92019c05508ba1ffc186888f0066040460c87e500b6308c178878a80ab11743ff830d111e0dc40b140338e06015c0fb81270066019c3c58c2100d621d409b8055074e2eaa019c70300ae11743ff830d111e306448b81fb041e20dc063837908a211743ff830d111e30645d5853900ae00cc239813501d22c1a033c45d0ffe0c344478c19018e07dc43e805700ce2d3c4314163802e081c48b8c188263130424f84fc81cf023c60b81d3102e04d41bb8bb2806700cc0e48c0c806700cc089830503c900ce06380810d0a039c238821b047e00cc098837902c607ec2948b070bf214240748bf5025a032417d8a9d188a1dfa0b1c13101021a1414f8113146a08840f5830502c61c2c1e586ec847f0204342829f018e083c2db8b9d146a08845d886ed0dbe) (q (ReplayFast.packedGroup 6 0x42c3bf405b87ee075423684fb069202242518a13085e1fc42334027803a1dbc18a81a70c0a0adc0138ba31256280c0ec8a8f151a2b0c17984af0b2a208417681df11fd009e0d38781062a181415b87750e1228cc05c892b059a076456180ed03f616442ca85350ef209cc1b2836906c21cd200ec0310e960bcc04c829d11e224343c6860500b616fc00e802680b7151c18187310122254a013ca390b322d7c54081fb16320ddc2558223004e1e045df81f50ddd007629c890d064e2a3c302805b003a21fc39b87850b3229845468b19060621a44b5868b0dda0bcc02cc3370132087c14e8a9a803b016c02183890a720ac448683270c0a2a4419b850305e62d0404c829d06861e241a6859f003a21b4258891508720c0c1a281970376072c1ec84e71412229c07485c2803b0a7402c830306460c94398862116c6017c2558685074a043400e4059853a0d144b5868b0e8200741058058869b140c29c821b0a4a2c6430e861f06ee21b4255830308be261c4b583ab144e00721a1c50301fe2a3c3028599151a2d7c1898b19043e0dec35d88a880b70c9c48688f10c7e0aa40058745068e0c0c19183250e6202cc02d853906661dc43c286050c42168c30f433385ea314a193c8f10fce0c9c49a82f50f190c9e193845111e222343f382b110461d1c018876b121a0b1c01985411106140c06b89b3058a07b44328a7b0216246c44385ff10ee181c34a86c70782085a193c8f100621dac43887e7056226cc16288230e8e220c28180d703da219421985ff10ee0bac32b80ef017d0c7663b888285c30b842744313895e2cf2187cbbd08220b8623e84e685bf06840d8866685bb123c22342d9888e10dc21a88a2839b09c455d41558a56014411381550e3617aa033c0670f9106f60de81cc85972e1c02740b5816a10b215cc26f10810a7e01887b6852f151c12e42898ed601d43af428389fa065419a427f8b320dec36086bb04fe249c2e980a3081619bc18e887884ff15d42be8abd167a1b1a12fc0330f9109760f7851e821f1814144409981321e7a079c3f711a5026607980db0f5602643cc89110f26043c3d4863f0f4a05bc2b8819b85c21842087c10f0f1e0abc04c87990f5603cc3ca870d0f4a042e0ac816e81e703cc08589110f261d340e3819b050a0d120cdc9110f26066c31a87ad0c7e1ea404c87990f5615343cf810f0f1e0fdc20785d70b2a176415787950e1a1e94429852114b615e44d882c303da093653d88a281e7042c488879301e61d340cd8341053d066e04c879f0f561e643d28853122615c4308848d12ea0b0c42740f381e602643cc87ab0f4a24443c983f70216129430885710f3e05be06d8bde81e70c0c3d280990f321eac087878f0f3e042c0a589110f261e5438680db064e25d45ef87ad091a15c431a8610818307b40cd409981821e84087878f0f561e7c0b7807504be1eac087878f01821e843cf825d02de01d4488879307ee184c308857101e61ea425b827f049a1d345f5831d0131093623881d509f6140426b8405032a2b3c2ec40f38f5603043d0810f0f1e05bc03a89110f260fdc3cf842301e6173c3a640f3821e1e3c488879317d603cc16f824c84bb1eac06087a1021e1e3c0b780750f4a24443c983f70a72151c29e87a908460aa4321834e82df05bc06087a10f3e097412fc48d094a277c3b6425d84ba05bc48887930f5a18d43cf810f0f1e0abc06087a1102a1d3423881d50a020b7420d8329163e209212ec16f12221e4c3d68635093e130430884b7084608720b7c9110f261eb431a879f01821e84087878f055e1e9416c8b4f0eda20543a6816f0c22097417184b70e3e2e1212ec57112221e4c0e38635148609742c885690ba6209414283f305720d2a12ec6270c520cac269416f92221e4c3cf810f0f1e03043d087ad0f4a2d3c3b68635055e20543a681c70866123425384a113162094064816f0a0617fc030810f0f1e1e4417382ac82df18d42d9829506560fa43134107895a22ba060c0c1021500860d2849701b60abc0108a1f0172035c0f688d714f6033420c84e910e622d4289841504fe1952060c0c10f3e11bc3a6846b12221e4c08386350c7e1eb43d4870d0f2a1eac087878f1222052c3d280db14f602e4157832704ce151c0ac891b06360c0410f86a70b2a194a083c14b01821e7c237874d08d62444087878f0f2a1c343d2810702de0b6412e416f81b6043c3c782af12221e4c3ca870d107607c40f6891b14f605bc06689a301d61a941808b091166099c12f87ac84cf0c54193425f855e18ac181872114060b3c176809104ce21020b7c10f0f1e0abc41d81ed03e2036c3ca870d091a18442b883930a2210fc2ff8283017b228c3668a450d020bac05e816f027d041e087878f0f56036c3d2814b055e1e5438684ab020e0f141ea8bc30ae2290c2a38487107607c40f68a7b0726144412f843f0bfe0a0c45186cd148a1a04175813e8507181c3c8425f81b6151c1c9851114f607b40f883ed019a268c0508597129a0f7c12f8566820f1e940a5810f0f1e0abc3ca870d020e123425088250ab6296c06d883b03da197c066891b1145041e488810f0f1e1e543868611020e132c12ec7ad064e0c543c841078ae2036c087878f055e1eac48887950e1a2094521855b0a8e0fb441d8495091e21ec0f881ed0d56) (ReplayFast.packedGroup 6 0x21fa14ac29511e909be15880410ece09bc162829581b62182137c33700821d9c17988d901321d140f582c304de18343ce426f832e1d0408c80e911d106a6020876710c200e43fe81a904de1e9a0d4c613154104ae2468234817b036c2fa860108962abc01280bc821b22841ab40419116010434e87fd00621f1c157810d01920a2c446807510da0b140f581a90606280c0fd8295044204ac1e487e2852b1a7413788d883531a743fe8bfb04de0262086c88b0d3a1ff401881c710c20fdc252828b170a184408688d910fe15c40d481ef177220d2020c69d0ffa071c02083f7094a2e141a48165031a1c6a020c04104df0bcc3f1404191161a743fe80310f8e0a2c446807510da1f1441a8861055e071c089814b10361cfc04c8bfb06060ab43948a0314d601243f1860515862a3c0ec826f10420bb40ef8565080e08cc34c869b0d7601041df428f8d3a1ff2145c635004d09461378271140505fe0bf84ce829b094404c413b818e1ec205dc435095e180c1dc861d0b3a120c387832514f60b745cb80a109ca195435a867b0046053405d88b5156e04ea144c60115f109fe21a8c570cee1b3212cc9d109cd0926281859916be226c189837b04fe1b0435d86a1115217442e98415051d08be111874f062a18140a8861305121c143aa822f0ece151c51981d9151a2a3c30f8a6b095616442ca893f04b21d743ac847906ca294422f422f84461d3c18a860502a2184c1448c8103b212ac0a8847904461d3c18a86050c260a24495861f01d216441d28469074219a2111c76900b30544382875517de1d4c3ae82950ece1d44111805907ae08bc3b58a8d151e1d8c2df83030e6229ac04888450ccd08be5f787530ea218d43a283dc80b32fbc3a98327052a1d9c0a8854117de1d4c3a887050eaa18145468a8f0b320da45308a8106261d7c181868b12d61c1c02c822f127e0d8c2eb857d0516291a02cc7510e0a0162111cbef0ea61d440a882950ece1d743828755044615041ed8a8d151e16641b48a6106261d7c181868b12d61c1c124805980b20f7617a874a84931504117893f04920d8a1edc75d064e088e0a8822307af153405787588447083c0f5876303de026414e8223044208540248c3a852b1d8c5f787530c7e1d740a882a90e8a1d443a58497001623c41a3876b06061cc43028295015a18843ac8479002a12ac258884f003e1d7c0f589e708c10a5631f83d70ec1054614a815085e30adc2ff429587f20fdc3b58283860a1d4a0a8c76905061d9c38287550eba1d8c1ed874f055e0a543b582f107c20f743af81510c2215c41f482c307db0abc2a38a5b14fa2d8451d85190a0e116a1f4c433058a228458588e082a31d7421982af14b61c143aa88cb13be0b144708aaf092605440f685110bfe180445183e381ee02fa1f0c4a507c50f76178875908d60a543b58bef0ea60f843a581cf09f612ac0ec8750879b12fc27d42f18ec61d741b282f10c22123425289eb089d0bc63b483650ae2244a14acbef0ea60abc3b482830ece1d8c2a3875d07d2189c3158281060623f416780e907ba1d7c17884690eb20ddc00f8365072e0a5420283cd09f90f765f7875307d218ac3a882f30132189c14088fd0e4211441ee849f02621e6c212847687d30abc3ae876314b61da414187670e0a1d5425584c1098a1d7c1f483dd01310fa62a3857b03de2e6431e85190a0e22ba1eec3dd07c71d2c1f0c2f50ea10f762528bcb0c22163461443db921a2fbc3a9428387f60f543b583050ea60f6c5e980990c2215c43b181ef0eba1da4141842317721d62141c3fb07b618443b483d50ed60c143a98bd301321d8c0f7857114760fec1ed83d50ed60c143a98227055225441e9864305060d2a1edc4a50e96232c1e685830eba12341ea876b060a1d4c1fd82a90c8a1d644ba876287ab0fec1ea83db079a256c2768b0487b70fec3b183db0ae216242c58583013230a426085b90a061da429e81ef0a310f6e1fd861087ab0fec1ea827b8b0616b42b78b050c5209ec264808f053223221eac3fb07aa0f6c31385db0c210f6e1fd84ab098a1304264875f185216243ae843307b601442f1864517ea1d621edc41f125d0f5624684a50e961d741e6863113be1d7a1e6c49f094630a21e0c1af0a610ebe2c1858902910eae18881fd140509962ec82650ba10d36211834c8753292c04c42a5854a162c0548346874f108c2e7439f8036004400c835a873700e43b143858ebe00e442c437980920e7a1b4c60509622a020c5c90903150d9e25184a50e2d0d8e49f85d0845f1424117434d838202221a1c5870ade09ec198432597ae028433343238e7a026213ac37916362642139c2a5013108f613a8628804f009c3f0832917c1069e3d887f5100201d43ff410d86920d3c509819104ea023a02fc23d047609e404e401d803a1e2a02dc50306ca0dac443401d803a1e12013c34912160d3a00ec01d0ede009c3c6805b0e9618d415b87750e120bcc06b8099053a1dfc41d81eb00be042c0cb877906960c0c39082cd012207ec30a82151171017e2a3883b03da036c384877502b2035c02f89ab023203b4325865d1711017e3ba870900bd016e31a82f301320a744dc8797069d009e013801d0ede069c3c083150c260adc3ba87090b8e07645308ac30956164402d874b059a07ec29a877900bf))) (q (ReplayFast.packedGroup 6 0x74c16c84fd037a2fa20e9c30f07f616e413d82fd00720544238846d03a6160427e813109460adc40682758a8a09d461242fd861e09ec1fd82fd03a6247c27e42fd84f60fec17e891f0c210bf6187808307f609ec2c4828f068604c40de82fd00390c3e604827b06a600e40a8846d061e123424f836713be0ada187c3fb061d0d4e1fd827b05b20c3e1cc84fc85b3127c2518a3c84f70fec13d42b988a61fb215bc49f09462b9a12ec3fb0b12128c2f68827047a1c720f9c36f06ca07cc18741c986a62d44405414d882207dc0a6407b8f621ef403d87c6834f0c343ff413d856e12ec370867b0da604f42b28afa81f316c43df40af85fe016c4ec80af04ba07243f680f90ffa140c0d785f300b6041c3fa81a70962083c04e85910c3903e602d89d9015e09740e487ed0ffa1c643f481ef022603e416382af11ea069c52d80d1020e14f44798a3b114a0dac2bb824502ae228c0ff83fc820f11bc03085570a5e0dcc0838375076503e64ec813b022610cc4ec8b4101f1097600e89d90ffa129449d87ed06ca152c524825c83930d942a589d90e321fa40f789b10796097446d851b0aee15fc06f82910be6141c16c847d116a18745eb88ac81e70bfc00e40af81f6010204dc1c9003902262808bd10111016e4478333015e0abc15c876b01362234441854710ca20ec06d8747104605641c98511021620e40f7803910020a740f881ed079a007407987e706061b444cc87290bfe21c4074805b071d0f3604d888d079a151c44143cd815e0ae43b5809b111a0f34411874710ca220c08dc487055e0b1406b810b02b207b40d183ef108220fc08d43ef835a2e1c4d5411f835a2e1c08f43cd857226cc3b5431d893e0f3215ccc71063a200446882b8864f11bc083431d91060c7463a430f83da0abc07586570c961954360868f0612060444c8a0310f60dec20b820483630abc52d8547136210940f686570eb615cc2bc887b05b1013e2a383650a42267c4d881ed01d6192c32e804f03620c3c4548940863b0c9c00e809b0082151c432831d10720d9431e899f00920fba18ec327003a219405782af0136010452d854710461d1c1c4806107de07bc18e857b04ba0b1453e851906ba0dac06885070b6203c443843ef838e02bc1f7830314060ab40fd835712710c9e43280af055e026c0208a5b0a8e208c3a380dd092e2d3c46b881911ea1124438835d03da016c2d842b98fce0bcc14e8b8505ea00720f9c515034502be3e581f305720c9c05742b98572252c3b542b988c21f2a0f9c7cb0066220c41c87cb10461d1c0f98337088e1f9c04d82b10082042c43241f3910620e42a582b90f961d1c4008467008207cc432881906ca00e4290801d133e1dac0f58049018e049c2288979105211cc5b64467926a3032193c3270f950ae63e582b90ed611860188c7480bb11c40308b8b00b90ae63e5890d1295099e06e8a7a84c3073c00e41a384a2174c13082631405055644285d8803b00743bf410d8cde1baa083c21500c207942ea873881e3041c45140d9850e2d742b540a986ba16c204cc72901e2280c0ee8289021a29ac05e8a8b0c3e125406c82b8803b303c3b8878501321dd4384833705e6007414e87890c7e0e8414780a90642106c0aa874b0e2e1e3406d849f0346099c3b7445d8c0e1d2222dc5f30c12253c28d40998132303a145c3650586113a137c4ad158908b6137864480bb0174047409988b61e243c2877101521d2c116863f056220ec0f581ef01320c8a116c77108b61e2411682f3074108b622d87890ee208b4179828e845b12343c2845b0f1202a43a582a90c7e08b406d844f13160d943c0877913121fda116c78508b61e24054874b0ede1234066877116120adc15485030eea1c243c6860517ce17fc0ff84350c0a0adc06b883b05e622cc0f58afb045a094a054c2a90ee218fc01882f3051e0e841e4828b069e284c45f80a904ae07dc4db445b803a1dc20d1c2a90345115e28084fd097e11da22ac2ff074105f60be84bc813724d404d43d3803e0f4a229c759007220aa0c5c18b04511136382871100621c62223c80100621daa1a1c01b068510ee15b8b0f15c5033e21b80cf089110e614e834e854b0a9442e442b86de016a212ca7d0a3e236c28d8579114a141c16c439b86ee0dcc62887f48687006400886f70e0d09d62818274854b0e6c3fc4099854a0262121c3430131025604a809880bf090c02f4127824e026218ec2430639106e37880988833240404c40a981520262209c85f013110464088098881b1f7404c44078d060262201c5bb0131004e009809887e71a1404c4169848605a21f7cbfb01310db61b6809887d3257c04c43e197b202621eec24312210f6e3ce809887af124404c43c993720262151c2a301310efe3da8098874b1cec04c43a197a602621b1c9c701310d5e4968098864b090c48e42f792060262034c069013108de11b809885270a4c04c4073848601ca150c587013101ae0358098853b0a7404c4071848601c211dc2430475095e12b809880db01b404c42958b1a02620fcc24303f1094e129809884b7096c04c428f8b1602620fbc1f7013107d60fa809884df0a8404c402180ea008212ac5031249010602087e283530a040cc404185ee0a3c3f180410ece06a4446881b0e7e09bc3e38ac303b20a5417982c304aa) (q (ReplayFast.packedGroup 6 0x2294221836b02f217fc23f885082ef22443e1851b14fa110c1b585ff08fe194c305416b85f6007425582f902d2010417787af05f20bbc2558a0306720c1c50183030c5e16443ef80050002001c001854703da173453e841502f505a607d83e90b72189c2d6862b17ee0c0c0ff8a0282c70c1402d415593ba031a0a4c1f5040e13e45db8410806b07dc01a414582ee2082088c2951785042619b88cf07ee0d3c079c7df05e60a72031c7df06662fcc158801d016a0b143a281eb0c1a0a741ed83e105461d04031812681770fbc0aa40b585e61f7a057c48f0175027601887c280e302d42f4405582d60072015c4271861009e250801c802f005c02a849f004e115400e4027804e01541fd849f002e0e841e281cf00e2108c27e84c309121c7c015834b12a2284a038c3fb00aa127c00b81cf0c2201c41d083c5004e115c21485e700560d2c2448145028e1cc41c5833502220f4c2344071802e075400b8055093e0fec308834f0e3e179c0b1402b82ce00ac038407f8fbe21a442b87c2802f0fec02a849f004e016c0d385c700fe01cc3f98109002e009c02d80730f621fcc03f8151033a0954147408985e61f32039c9d9180d005e00b819d05f20a3a00bc3fb00aa127c1d4809d0fe6009c02d83fb00aa127c03f8089034e05241e285c7015e054423b819d084615c41188539047a14f410780f309861224277808f0c6e22e401681f900e6005c072816881e7009c02d83fb00aa127c03f81a70fe6171c0578151013a06742b882310292022423b8423047a0e2c0de80f281130fec02a849f0752060c013805b034e0fec02a849f033a15c4116842309ee03cc02a84c3004e016c1fd807f030602740d38149045a108c04481bd046208f629c853d0c8108b603f82131056152c118421380fe27640b787ec833b0fec02a849f0c21060e0a8802700b6069c1fd8055093e171c03f83050fe6042605783a8813b015425f809d02a204242368462813b015424f802700b6069c1fd818307520274235807f18120f7430887ed0ae205ba04ec055093e12fc1fd84fb09ee117c0de8423003e0d7c10986110bca02720c1c3fb00aa127c00e82ff075105261fd8055093e052430885e709fa130c14c414980aa127c14c81830312122a02ac02700b601541d7814882eb089c2f8414980aa009c02d83fb029222ac3084149804e016c02a81a707f605240ce824f0b8e05d42014149804e016c02a81a707f6171c0a48583047e05242c183fb045a08f20a4c23d0846009c02d805507f605242c4855704ed08fe0ba82f90fe505d602d817500fd08f6013805b00aa0fec11f81490b12067402a802700b608fc0a4858913b208f403f423f804e016c1fd858300fe06744ec823d8fda009c02d81a706ca0fec2e38175047a007406e8611091a113a11ec3fb094a0ea20cec7f305f627943084175815e07bc098815080ff1fe44ec885c80ab0fec03f853900aa161415481750be220dc20f880d14560c8202ac07f0b8e08f4190823f0b122904477801b002200641ad828f0a961b7c30c8055033a054412ac1ef15ed08fe11e8321055201fc29c83fb02ea17c420f8c250a9629d211ec07f07f6171c2a2853d14ae05d4418407f80fe08f4199801c847b0fec2528bda843b0d941b5836f109905d6154864480ff01fc2c2877b101904c606d814080ff01fc3bd83fb055201fc098815107f60aa43228a750c2212341b3891f184a03544ba413183aa0d3a03fc5c7051e290403f8151026205d40ce81d383de0abc10e41758b12004400d801906b61862098c5c714822ff4147407f8b1223bc00d801100320d641ad85c714820a3c2b881ef1772251c53a8423035e11c41d6402787f6171c13d807f004e15c42c4828f0262074c2608585148205d40f7823102a20e9c53a8bb9118908c60f7814f043b20ec46241d3826201fc1fd821d0f7218aa0bac5890b8e29042a5853d07fe29d2098c027051e09ec24f82ff06cd009e03f813107f6009a098c07f07f608c40ba88fd026208740e984c90e3e08fa098c23107f601fc0ba88fd026209ec2518367184a0bd4049423180fe10a439083fb0c56132436b41d3843a1404262847682eb0a6c514407f87f601fc0e981750946107c413825504ba08f40c4871d098a164402881c1011e17c402383d50f7614e415282b90a06184c11887190fe60f9c3fa4231870a2494196417585b2074c03f827b07f628f400d801100320d0c392835906b609d425584c509922b9c0ba8a75132208c20bac423047a05d2118c1d3046108f62da823d0bd909d612a83fb0b7209ec16c880d0e4a004400d801906b628f41a1807f0c4e117c2da82b7069a09d453a425580fe0fec12a42d980fe0fec16c41d383a601fc1fd82d90b09074e17e828f03de074c2b88a3b05fb162403f827b07f6309416cc4c1093e095627d879b0731074e2c4827b07f616e4260801b002200641ad86c880ff171c03f84c103a60a3c17c8a1a83a70fec03f84eb0c2101fe13d83fb0b72074c20f8429084613c403f82d908da160431586270b2216d4047818d09162034573825518490b661fd82d90b22189a16cc3fb03a613c42dc8423003e107c13d82d90ffe1fe451e87ed0a06249429b87f485b30fec2dc81d30846007c278841f04f60d0c29b81d307f613c427a838a83a70fec13d830f0106) (ReplayFast.packedGroup 6 0x19c31f81af015a004429681f2802306bc31f8189083a00441278583010217ac13c823b04e506260d7863f07ea062400841f38022079e20e81898b1205d2056c0670c7e0f3c1ad83590e060f0c05683c106be186436782a9064e023c0c28469032a06241a540ad802e2b9c03a86190e0102ae15481ca80cf02ac056806703ce15c414788c5057e02d20f3c0ab078a18fc0e782ff03cd027604e876283cf09cc00b863f02ea10b4059834e80cf18fc00b85c71102218c03381e112ee073a0f0c2a90c7e0a3c17f81e1039620ba0f0c28f03de23d20e7c0270c2102b631f80ab106220ac1548227002e171c1e2834f068e061c0e78497015a020c140842d0cd102b619b87e1011e1d640568a4f143d073e0d88764839706741a740ab864202aa0bac22712d902ae31f80ab039629d2055c63f01561c944778174815718fc2e380ab14ae05d461240ab802e18fc0e7880d0036006400886b1044e0aa429081eb03de0a3c17b825b015610b20e7c63f039716240bac1cb04e60f940ba41cb8c7e162417f8199833218420e4c1af120d048630282ed152a1882082c10502420fca0e3c2910a2d011e2378046832712ac0748552830711940c98182837f06640df41c583ea07dc37f406d80da096a0d4c05b035206020dfc027147906f607180e10dfd058611380848297052c254406f829601ba00ec161003905960b2801c8377129400e41b9837200720dbc1bb003901a6034801c82bb057400e415f82be0072035c06b0039038e071801c8363072c00e41a1838a00720cec1c700390386070801c80db01b400e4199894e00720adc15b0039051e0a3801c831f184c19a41838c261352022c6130089016e313805a830318ac02d417f8c52016a0bdc32b00b505e6194805a82ef0cbc02d416b8996016a0b4c31900b5059e2d6805a80a3014402d41638c72016a0aac63500b5054e6308400829317e4443414394e606da09fc3c7083504ae2a6899e824b0d5413f4123886a0b7208bc57b052d04461a088b6821b089c48240a18002163a04bc2ab131102062c18394806f02ac01b407d802e010203bc26b11b900e6260805a80030004603803917dd000617d801d05de0be403e81c500d202040418113066e1f9403b8a0106c6059c07180e1031e302c0008017060a016c1fc84fb0c4e18ac091819904220cc203ec11302c60bbc17d801d05f21f9403b800114020fe4088881d05c613041c640778542301c0008017094a1a7c308804f87f2016a01ec6351746016a003c4510712018422c8b2d0e3606fc54c400185f20002001c03b007a26d43884001800e000c6038001012e013c64384e503420abc579803905860cec2248a030e52315c0ee82350ce1013e0008003000e025c603807700721234247849507d2010417787af0fbe0abc0f681f10a8e2bcc02781b10a2a144421f8941034607cc0a980a114061ca407a866f00fa2144360869305a20dec292820481430ce418485d305a2214204bc6bd180d001e001800105de0be43d782af11ea2bcc3e78c0701a2037c1578039000e139405084e303020cec5018729012e08d433882df01fa080408b88ae812f07f40ff86550ce6025a003cc0700ee123422283e90fbe06c40204003980e01dc00080390446000c003848d09ca26740cb80c9018e24dc07483710259001e60382f900ee00e411182ef0f9e0fa43ef80410a8e2ac40038a7d0a42031c49b80e90fa6018406c80c901be034445281e681b329ec16288db167e1b1a001c00105f2301c01c807704460bec00e80c708a2318449b81c9000612344c580c90825000e07482ef180e01dc17d801d07d2010401c8223029207ac3ef81f1009e1f4c0308127105220f409680e10fa1000617784ab180e0bec00e80770002010407d8b0514021962000cc0700720004111800705f2000a003c03b007e0552001c2ef0fbe0bbc0008003180e001c2fe82c10891001e60382ef00ee000401c82230006036420584df0a8e28fc0bc87cf0956296c0868007050e0cfc181827104da18ac5b48624821b301c01c8001044612cc063400787be0ef400340d98a8e05e417d801d0f9e12ac274819703420cf42e685d90b2215742bc862f081a0364428843514f611fc16e82c10a1903662cd8149041e2e7a003c66710a2192c21a847f0e59000e60380770072088c3e7848f092a137426d87df0a8e031c21984b300060a1c1468b6b07be15cc15a82d10ba1000e19f83030d5d0006603807705de000400180410f5e0abc57987cf180e01dc30987df055e05fc17d85470362296c00380d902f22504222812481b30abc32a86670cd622d433d82350dca10dc068848f097a04fc1f1400784a20362001cc0700ee000425582fb021a05fc157800715e6280c1838002821b03ec00e82f907d2189c2d68bf6800f00f403b84ab01f616e40bf82010007000c00380770c260d5421a8433097a0be4370812b07d1001e03b82c308920be424683e880070abc07d82c505f20fa4246862b17c60c0c591866680030acc0038003180e0bbc25582fb003a184c17c8169008205ac0ee81e1058a05dc0bf81fd021a17fc0c183bb0ac6157c31d8001000605ec4a085d10caa136c20786b70285043621a8433088212f40bc810c8307001c001847f0c1619ac329849502f105ee15980050002001c00181b114fa)))) (q (q (ReplayFast.packedGroup 6 0x140c15781ed03fe078c17282cc80cb2514281889b029211742ff860905ce1b8c45182cf01ea24fc12c403d8e321fa43ff8753055e296c05687ed007a125c5a780dd089e02a43fa403d8e321fa43ff8753055e296c05687ed042a018401e80c9037a076c0f2868d080e1fd42c88285115e262c26d85cc80a70dac58a403d8ea61f3438c87e90ffe151c1578a5b015a1fb410a8061007a065c0298099044a0a14208816d00ca1fd4219845d014a09441d585d709be22ba052c547036610542e685d90b2216a42bc81150de60ddc4e486d281331c643f487ff0a8e1d4c1578a5b015a1fb40f581f711ea29f4221832701a222943fa843b16c203c415d83ab0c1206cc49f8845013e2b742e64053832e1c643f487ff0a8e1d4c1578a5b015a1fb40fd8805136a0b34237817106220b9c3fa81b3086603dc20a809f08ba0aec2ec857901e100f638c87e90ffe151c3a982af14b602b43f6894500a600f40f581f711ea29f419380d1114a1fd421d84e904de03c41d5893e80a71d4c38c87e90ffe0abc52d80ad0fda0184142841102da06e402982cf136a0c4417380650fea10cc4ee82bb0d110196237895480a71ffc3a989450e321fa41578a5b015a1fb4074812f08de1fd4219826f01ee117407886cd0756198c330866f127e019402980a4807b251410a8061055e296c2e38719007a08940fd89b5059a03a417380990fea10cc13782c8813311bc1b983b5013204ba056c54706ca14844d88123025607b407589c51152196c16540a780d61c0a04ec1070fe90266059843080b705fc02d81950485022e0b3817f00b605dc269406f837e1842036c1ed085500de01b8ac100de006c560806d02fd01fe43785a110c500e601c800e80c70a74031406d86920d1c0e186c280c709841a5405d83fe228a01bc001006d013e0e0805d018d00e62a38040806f02240078c09006e1d4c199804f01b61ffc00b80410a8e06ec3088571150e0a840b78be50072122c0d487ed03d6016c0c0818d042a05a42c88411011e22e410d8330806f0ccc00b804f0376026c3088a87054200e424581a900b6060427d84fd031a05a42388037066201541078b6480a30144201404b829e20ea012c3650a96071c5ef400f801e00043fc400f811602d442e800f02aa012c31f887f0fbe044c01287c301b60a74031806d068a065c0d881b7023203a4504406d860629840534063804a018c3e1404b813a009605a885d001e0fdc0aa80250c7e21fc409873701b623d43ef831517ce24ac04c81dd01da06b45ab8646807b0a540364025801e2204157863f10fe21743ef83f702aa01d4302831517ce00f44958a8f151a29ac144814505da077c11986990ce6142c15e80fc801f003c3e187df06660bcc038400f90ba02d40078881015a012c3b180b9004a15c419b828f15a201fc3ef8ba3042a043a056c08b10ba02b43e180b500e102b605a82c71102012c3b1800f004a15c419b828f15a20a8414a8c250c1e1f7c584807f015a21a40b581a90916230c2a940ad81b6039a03fc73710622ec420781a30175012e3ef82f50189003e05a8109004a0a8414a8c25093e003c084890d0f861d8c02587df00fe181418a846b1901012e00b8109004a0a8414a8c2517e624343e188810ec621fc47a847b0ae2204c39b88311762068c3ef83330c0a0c5442b892b16122f9c0ec8ac3081203b40ee813d0096191a007c0390302122c526801b02f21f7c0eb82f5028e01a402a80e5001e09040a64025804a042401280ad07a20f1c308814b018b03cc0e5408584e60f5c129825b046e05740af815b00d201ac047834b13f60f3a012c85d0ec62fcc05683d1078e03145c98a1f03d618440a580b50fbe021450f844f004a03340ae806910261cdc14e800b0c8e0d2c3e181dd17ce006a062c08b016f06ec30840ad815a30940458198815b073c045c2f50fbd00760ce8055025a007401380c4810f050c54b811880ef01dc0904085853a096a040c9f5023901c619181b703620e9448c406f83ae2cca033c2a70035017e00081a700be1fd400b8075127a1ec202fc52f049e0f1c00b858301f6089c038402d84ae094c016806e805f2ec402088810a9220da015c37b113d00a610687e0803705ec0bc808e802318fc006805102fe05ec38f8179011e072402d801102d60e0c0b040118c7e0034028817f02f61c7c0bc808f00220c841cf81608023162421085ec801b019c0d7863f001a00ac15485eb069e0d1c1af81870e62063a006c00d00ce18fc154834f068e061c0d7801b0bde0e8c086801080370d7c1c089cd011d004621385e711f6023a006c067035e02141af800d0fc218fc5b9400d80ce06bc042835f010e18fc154800d043223ec3fd400d802e019c0d7863f00220f14042801b0bba00a423a861905520d7c2c8847b0712171c1d883eb005e00340c28469095613340478091016e065c0da861d09ce0f6430088a68037004431f8017039e18440ba848d080a126400d84e880530eb401483b48037069400cc763045e1d42008c067035e18fc00d801100be1acc00c405f8036019c0d7863f015a0e044f7839f0b060204045805f04e502b600d801100ce06bc31f852d0033079c00c401b80ce18fc0d78189003614b4056401b835e07a41c0808113de006a0c4c067035e0214033863f049e02b60f3801a8023) (q (ReplayFast.packedGroup 6 0xc414e819d068a0de404440298002006c03987ff053a003c0f08023874218fc09f8067079210e40e888bf0059001e41b800110c6008c00d80730ffe0a740898061042a02544df8007080e00a412f81fb10de1c0c157834506060b54074812d169e0382011c837003601cc3ff80010046011c46684b1150218143f24047803601cc24c87ff0062000400d819d00ce0efc41b8061026e04d40c8803503ea04440c74023808220dc01982730aae18fc00880610139002633386550c961a441028bf880030004007804703de282c4624001918a014c004800f03de000402385c700ae00e42bd804b02a2008c14f87ec8047003c023857b00ae171c01c81ef009605440008325017e00c400781ef008e171c02b8039003615ec011804b0505008e10a820f027621f4238806111c608a41bb8bb301610026462800f008e171c02b803903de15ec00d85190a0e23d408b802303462b1c15789631732036c06883ed001219443498675040a2cc2029c06b001e014c02e87b703de00c446287d30eb20ac441d405d80a623140078057008e15ec0f780010b8e00e4563851914fa17ec047805d1076088a02ec71100ba1d3a047c00f008e171c02b803903de15ec00d811706ba2b1c51d8113089a02bc42286b906fa31440474053918a003c023857b00ae171c01c801b158e014c16381ef055e23d40018a5b01a202bc05a406b80021fb40078057008e15ec0f78a3b0002085403587b1041e3024023801b00ae171c01c800f0af6259c08088670fe901ae0078057008e15ec00d81ef1476000403a806b0fea16c41ae8116817f003c5cc8046800f0dcc3b4845100360c343ff88cd000e018447140bb8c0a0bc2055c0d5034a125c18b408b83b2064c495404785fe011a029c4950afe014a015c24b0c96228c35c859f0055017606d891b0155011e020801700ba011c020801b0176022c006801b0002017c14187b101f6089c0df86110ae230241c3839b0425022e00d8041001a01ae00d800f03a60a0a02ec041002e02ec0078047008200040f7806b00ba1c4c46281ef011502ae06d80d8811718fc02d822280bb000446282af001e07bc41d805c80d7006c007828301f6016c60440478082005c05d80470082006c006801b000201ac3d8813b0f9a2f1c2df406b8e32003c0f7801b00ea1fd408387ed0a422312023c0410002011c018871300d616f4055406b82260004462805d801e07bc00d853d11e60d44035850301fe28ec2bb857f055e23d40688445048a055c04588a2808f0004604801b002e03ec3f48719001e044c0f78a3b0ae215fc2bb88f914ba0d743f6855700c2011c202805d02762e4c59b405d801e006c29e806b0a060abc47a80d1088611142ff84e302ae017462040bb85fe006c18687ff00820aa400781ef0c7e072c05040b5829e146457988888167085459640a9823203b442088b5023e105417088a880370ccc00d409f85621ddc4d44067853a072a013c0030079006e0138155004e019c14e801a80cf0bfc02b8067001e07bc04f8027002200e4020857b0a3217ec17988c510761d4200dc347069e06c400d40a5892e0354067824c813f015c04f800f004e05540f780a500b62312052c2f30ea1028612f882f11e9027e0078b99013d019e0338026813f009c02082a902c60bfc0e5409d81120d1a033c19d02aa0d2403381ca811f031c07c408b83fe078a023c3b7008e0ec2044c9290315016e51d85710261009e013808905f2009a028c09d0fd900de10a8866804b0d940918b15092a0092013c001004d00d607180e10e05009e01b800f006a0104551828f00a2009c19987530ffe1fa438c86110f9a302424680a1037e0ac441d806b14f6246c06680c0804f0104551805b0f6204ec2288027169e3022013c28f0c2206fc013808a80b70104163805b05ea1f3202dc28f154618440df816700b500d6604800f006e023c01a404d8a8e0d94207812302560e5c026837f10121aec45482648133125c5a780d311ae287c0668b0f06de07b4356408f8e321fa43ff803d01b6246c53d8547011e140c03587cd056220ec08581ed0292248422e85ff10f61b4c45182eb0d2a1ae405f821701de0dea047c7190fd21ffc01e87b101b6246c53d85470f9a0ac441d80d702b2042c0f683ef0fda15543fa84331316054c22e84db09660994421403d81b6151c08d4035806e1ffc00787e90e321d4c01e87b1027610cc5a780650fda018403680350f9901ae1b781f111e500d6035800f0ffe151c01a406b837a041447b40358562003c52d87ff0a0617fc22e87e90e320ba4175808f0132076c0f681e311f207ec1ae8b9d0dfe01ac01a408f81a202fc16280e903d604b409381a10372023a04cc609013d01b61078b9d038a21f2032c97901be02b201ec7ff0a8e1fa438c803d00ca125c06e8449089e01b447a40658ffe151c3a9803d0a06226c38c87e9055e296c0568065019206f447a8a7b1236076c0a487cd08ba17fc225865311461b4c17585150dca02fc07a82d701ee05f4517866680cb00f43a987190fd21ffc1578a5b015a1fb403087cd0a061ffc2a382af14b61fa438c809900ca10cc22e85ff0c120b9c16780f7013f228c22d82c3123501963ff85470a06226c3f687530fd21c643fa846f00ca065c09780e9059e0b9c0b985ff082a027c53681488133) (ReplayFast.packedGroup 6 0xc5b383df0c3e073418d874f01f21eda00bc017058e006c003800f001a01cc000844d003a1fa4141813b00ca1fb43e6836900d9007600b800700b200c400bc01b000e003c00685470b8e01cc00180170fd201ec03a82af14b61fd405687ed0492022c3e640178036001c007800d0a8e000c00080170c0a2a3454787b3015e007401181eb03da007c3a7819d077e0c0c53082890c4200845f880348047006c00180170c0a1ecc00e82b1058900760068007001e151c00d80af0c0a034406f82c314fa110c10e8424802f000c00b801d0f5e007e00781f1001a001c00d854714f6246c5528073003e00a44d8851104950076007800d000e006c2a38a7b12362a94039800114fa0c2a00bc0030586037c068800d000e006c0078547035602bc53e8073000210941b5830a800f001c006401381222e82006c00d0002004c00d807300461ffa009c02b0002003400d80730ffe0abc1638151003a098400b83f7037602dc009836d052a0c0c526818f010600b4017899910dd00be235831c805b10bc22b402b801a097a00ec499001b00741998c0904c20004006401d80020ccc016801b00e606ec007807d0e321fa401587b1005e054404d80c7003a10cc3e680c901a2037c5a0860505622a340b280550a0a141c44e813900d20bb418187d6805f00b400d8073005601f401787cc8083003c00081590bfa25bc1b7809e805f006c039802d01b6003c2a383330fd2228438c82b1151a2a7c52d883b02b2021c0f68393135a2c2a015c01b00e600b403e87190fd200ac3e6892b005e006c039802d00fa0c541448a7703b22a34302800f0a8e1c643f483330002010458a836b024a0aec1238a9c8083006c039802d00fa0c5414481d9001e151c3f4833308fa126c1b5875b131d00be00785730af2006c000860512560c5454681d914ee049415d80bb048e143c47a402b8036003c2a38073005a0abc52d87190fd2036c0ac8393005e0dac32f802a805b01f44868001004600b40a8402f8666006c00780db00960abc45080c2805b006c0078547066601cc00081b5005e181454683f7016e018c2b8830314660a243108041162a0dac1b7802d01b6012c4908a9f14fe021a016c60517ce0b4c11c81df00590106199800f08fa126c1b580db072500be007854700360ccc039800107ee02dc06d80630ae20a54150830106060e4c40e86a705120dac23d8652805b0764016848115fd00b642b8b091256076456180ed027900ae00780cd0a8e007c50f402383aa0032010c29d0165007e00781ed003603ac32588a3115216541448a790ba2028c42a401d8036003c03987e9181200043d8813b12f223843f6836f00c2013c149820b024e08a40f58215058a28e42fb82b3056a28cc13681288033000400d800f0a06166444d821e802b2b2c56f8289114500361fb84388017010400d80070002005460483a10c7e003424680190016007c23c801d10b201d446087bd032e0c8a00ec9f70306117a005cc090c7e00041d0848d051e006c03982db0832164420287d909d22b0c0cb800b0f790066139828f0045005600380410036003c0398001003a00544bb8019005a000400d800f05060a3c07d80db03350066007897706ca0104089844d005615c400c80310e25006609d80fb1726261200ac01d0002006c03988d9000e010400a8021003202ac016c71301f601c2014c00100361804302830a8043000446c804100361fb4141828f01f6036c05582db0052050200ac0010036005401887b70c7e00341e480610aae022200ac01b001e00043f687b102760a3c07d80610aae12c416d80150452164429e81fb0456187200ec00700820b1c001801d005615c4010402b801e152c0124021801e0b1c001852101f61844246828a803b006c000807311b200744f8802b00220b1c00d800300020a0c02f828f01f60084037402b855e003c00d8a5b058e000c03a8503005a006406d80211076246c53d81ed017a00aa00cc019003500b6163801b0006000400787ed05060a3c07d802100b60b6c014c611037e07ac2b68252803b006c03a8073003a0044028401d855e003c00d8a5b058e000c03a800100e62364281801d0052181417a8be715860c543d982bd12562a3c0ff807680530b1c00088d90fa601842ab808901f60d1a00ec00f0a7a140c00d807300021fb43fa828f01f601842ab846f05b6164444f852706ee07ec4718224800f006c03987ff000e207c3a1886304be1da400e8011008200a406d802d091e12543f28a8f158607645b384dd15d500b6336800e805320dc10a87e504be001c3b48863003627544378373062a14ca00ec01d0082010c12f401d8002006c03987ff000e1da414e828f074218fc5c9807f003a007c23c80a113ee07ac12d83f102960214406401d803601cc3ff863f00020e84147829d05b6025c20c841d003a2f142d783c9072210e200ec0010036052c01683d104fa0112003c863001e001c014801b00e61ffc008804112ee006c03987ff00020a740ce834506061f9400e8605122a21ba00ec001081e0e24008802f001e0d941bc801c806b26c400d86050002003c123891b11b607c4451401d833a011c01a812d003a040c053404784120d5a014c02910c5010e3f28ba3003500a6007800706ca14fc00d80730ffe00041c4825f00520104021840f12ee))) (q (q (ReplayFast.packedGroup 4 0x1f62008c011002f00c411140118022001c01c800d0036000400a875d0f7a21840ce807510b20abc14e83bf06060a245358a0303f600dc415801700920ab44b88220802f0034207800f073a04ac1bf836102650056006800b002e044c4f8801d002e006c003800f001a005401d803f00f21cbc6018b5f0aaa01343914015803a0b1c00b801b000e003c006854700e602bc00a8497034a035453288d7011a268c44a85fd06de1c3c00f8b670c3e0c7c136826304d229e42e980a50a2a0ff200fc01b000e003c0068547151e2a3405780730002221453c8850802b0034003800f0a8e006c057801700e6000406d804112360fbc025839303da07c4288801516ce007c546821e802b003c00d800d123602bc00b819f0029007e007800d0002001c00d8547004a1f4c057801d00e6169c5b384b1043e174c3ed8b830aa9007600b8007001e003400f801d004e1c4200fc017022627c200ec017000e003c00680db007a02640078017001a001c01e801b0a8e036c48d80af00e601041f7804b072614443d78605151a2a3c15e83de802f006c003800f001a151c00b8497011a2bd4067807304ce037448d89a30e1e0074163844d07be2a34049401d800e003c2a38017001a006c24b80dd13461c3c227835d089217e448d8b4f12ee099c0468af5019e) (ReplayFast.packedGroup 3 0x2440d68b870e620202003c00d00360c0c3988a6b0025000e0038011001a006c0078337002a002c2a3872b0f7a02e415780d7003a00640d1800317ce2d6c11c40038036003c008800d0016151c00a87bd003a068c19b80b90e56006415780d7002e000c0f681ad00110076008800f002a006c00682af01ae1cac2bc85730fb218140ec892b01da1cd2001c01b001e0044006800b0a8e000c19b80170f5e02e400c800f03e207b400d800d0a8e000405c81a30152002410f80cb082a192c273868f0c36281a00bc00f0002053c5f2851901ae0c0406585070d51002e005800c8023005c008800d003600543de800b1746)) (q (ReplayFast.packedGroup 2 0x1cac006801b001e000c16383370002002c2a387d9151e2a340038503147216641b48b410626087c4548691087a001410140078016006c00a80030fb200345468a8f0e56004c0018015041e002c00d87d9001e00440068547151a2a3c000872b066e0024442885b0772001a009c00f0af2001e00385be8013) (ReplayFast.packedGroup 0 0xccc00a8c09002a201c0018033002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2290109 : (runProg 6 (evenMask 217) (s2290109,get4 s2290109 0) p2290109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h64 h84 h92 h93 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2290109 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4078,(R u1 Z6 1),(R u1 Z6 1)⟩,Z935,(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4155 u114 114) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),(R u37 Z2291 37),Z3449⟩,⟨Z522,(R (R u30 Z1524 30) u62 62),Z2487,Z3868⟩,⟨(R Z728 u143 143),Z1799,(R Z2777 u62 62),Z3972⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4098 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u84 Z1017 84) u92 92),Z2053,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z343 7),(R u84 Z1221 84),(R u126 Z2365 126),Z3551⟩,⟨Z574,Z1579,Z2594,Z3914⟩,⟨Z768,Z1849,Z2821,Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4117,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1075 u69 69) u93 93),Z2124,(R u126 Z3306 126)⟩,⟨(R u65 Z415 65),(R u30 (R u26 Z1294 26) 30),Z2411,Z3651⟩,⟨(R Z625 u5 5),Z1641,Z2652,Z3932⟩,⟨Z791,(R u101 Z1889 101),Z2856,Z4043⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4136 u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1135 7),(R Z2218 u105 105),Z3359⟩,⟨Z467,(R (R Z1392 u92 92) u123 123),Z2450,Z3752⟩,⟨(R Z699 u94 94),Z1724,(R u37 Z2712 37),Z3953⟩,⟨(R u1 Z827 1),(R u37 Z1913 37),Z2890,(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4086 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z947 84),Z2023,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z330 71),Z4161,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1197,(R u101 Z2317 101),Z3475⟩,⟨Z529,Z1559,(R u57 Z2499 57),Z3897⟩,⟨(R u71 Z740 71),Z1818,(R u126 Z2793 126),Z3976⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1021 84) u92 92),Z2057,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z362 71),(R u84 Z1226 84),(R Z2377 u106 106),Z3603⟩,⟨Z581,Z1588,(R (R Z2618 u59 59) u179 179),Z3920⟩,⟨Z774,Z1861,Z2832,Z4013⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,Z1089,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3318⟩,⟨Z440,Z1353,Z2418,Z3666⟩,⟨(R (R Z651 u69 69) u93 93),(R (R Z1655 u92 92) u94 94),Z2659,Z3938⟩,⟨Z797,(R u101 Z1895 101),Z2862,(R Z4047 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z4141 u114 114),Z287,Z287⟩,(R u7 Z1143 7),(R (R Z2222 u105 105) u123 123),Z3385⟩,⟨Z493,(R u30 Z1456 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756⟩,⟨(R Z703 u94 94),Z1728,(R u101 Z2729 101),(R Z3957 u124 124)⟩,⟨(R u65 Z849 65),(R u101 Z1935 101),Z2906,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,Z2029,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨Z334,(R Z1205 u20 20),Z2333,Z3501⟩,⟨Z540,Z1564,Z2551,Z3905⟩,⟨(R u71 Z748 71),Z1824,Z2806,(R Z4001 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4108 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1044 u5 5),Z2061,(R u126 Z3292 126)⟩,⟨(R u71 Z368 71),(R u57 (R u26 Z1242 26) 57),Z2388,Z3613⟩,⟨(R Z595 u92 92),(R Z1600 u93 93),(R Z2643 u113 113),Z3924⟩,⟨Z778,Z1867,Z2837,Z4035⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4126 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1123 u94 94),Z2170,Z3323⟩,⟨(R u26 Z450 26),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2427,Z3696⟩,⟨(R u30 Z662 30),(R u37 (R u1 Z1666 1) 37),Z2679,(R Z3944 u93 93)⟩,⟨Z801,(R u101 Z1901 101),(R (R Z2880 u64 64) u184 184),(R Z4052 u93 93)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4146,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1149 7),Z2267,Z3424⟩,⟨Z499,(R u30 Z1503 30),Z2472,Z3810⟩,⟨(R u7 Z710 7),Z1734,Z2753,(R Z3964 u93 93)⟩,⟨(R u26 Z884 26),(R u101 Z1940 101),Z2911,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z999 84),Z2034,Z3227⟩,⟨(R u7 Z339 7),(R u84 Z1215 84),Z2344,Z3521⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1569,(R (R Z2563 u58 58) u178 178),Z3909⟩,⟨Z759,(R (R Z1840 u44 44) u164 164),Z2811,Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4113,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1056,(R u57 Z2076 57),Z3299⟩,⟨(R u1 Z389 1),(R u57 Z1251 57),Z2401,Z3644⟩,⟨Z599,(R u30 Z1608 30),Z2647,(R Z3928 u114 114)⟩,⟨Z785,(R u37 Z1875 37),Z2847,Z4039⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4132 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1127 u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z455,(R (R Z1388 u89 89) u92 92),Z2435,Z3743⟩,⟨(R Z674 u142 142),(R u101 (R u65 Z1692 65) 101),(R (R Z2694 u114 114) u124 124),Z3948⟩,⟨Z806,(R u37 Z1907 37),(R (R Z2885 u64 64) u184 184),(R (R Z4056 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z4150 u124 124),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1167 71),(R (R Z2275 u106 106) u124 124),Z3441⟩,⟨Z512,(R u30 (R u26 Z1511 26) 30),Z2483,Z3824⟩,⟨(R u7 Z720 7),Z1773,Z2765,Z3968⟩,⟨(R (R Z915 u90 90) u114 114),(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57),(R Z4073 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4079,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z938 u20 20),(R u101 (R u71 Z2000 71) 101),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z321 71),(R Z4157 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,(R Z2299 u173 173),Z3469⟩,⟨Z523,Z1553,(R u57 Z2490 57),Z3870⟩,⟨(R u71 Z733 71),Z1813,(R u126 Z2781 126),Z3973⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4101,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u84 Z1018 84) u92 92),Z2054,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z344 7),Z1222,(R u126 Z2369 126),Z3598⟩,⟨Z576,Z1584,Z2613,Z3915⟩,⟨Z769,Z1851,Z2824,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4118,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,Z2126,Z3310⟩,⟨(R u65 Z418 65),(R u30 (R u26 Z1305 26) 30),Z2412,Z3661⟩,⟨Z626,Z1642,Z2653,(R Z3933 u124 124)⟩,⟨Z794,(R u101 Z1890 101),Z2857,(R Z4044 u114 114)⟩⟩,⟨⟨⟨Z189,(R (R Z4137 u106 106) u124 124),Z189,Z189⟩,(R u7 Z1137 7),(R (R Z2219 u105 105) u123 123),Z3380⟩,⟨Z477,(R (R Z1393 u89 89) u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3753⟩,⟨Z700,Z1725,(R u37 Z2714 37),(R Z3954 u114 114)⟩,⟨(R Z833 u145 145),(R u101 Z1932 101),Z2892,(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z948 84),Z2025,(R Z3129 u62 62)⟩,⟨⟨(R u71 Z331 71),(R Z4162 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1198,(R (R Z2325 u105 105) u125 125),Z3488⟩,⟨Z531,Z1560,Z2511,Z3898⟩,⟨(R u71 Z742 71),Z1819,(R u126 Z2794 126),(R Z3977 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4105 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u84 Z1022 84) u92 92),Z2058,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z364 71),(R u84 Z1227 84),Z2382,Z3604⟩,⟨Z587,Z1589,Z2639,(R Z3921 u106 106)⟩,⟨Z775,Z1864,Z2833,(R Z4014 u124 124)⟩⟩,⟨⟨⟨Z156,Z4123,Z156,Z156⟩,(R u30 Z1094 30),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319⟩,⟨(R u26 Z443 26),Z1358,Z2420,Z3668⟩,⟨Z652,(R Z1656 u94 94),Z2661,Z3939⟩,⟨Z798,(R u101 Z1896 101),Z2863,Z4049⟩⟩,⟨⟨⟨Z290,Z4142,Z290,Z290⟩,(R u7 Z1145 7),Z2254,Z3386⟩,⟨Z494,(R u30 Z1457 30),Z2462,Z3757⟩,⟨(R Z704 u94 94),Z1729,(R u101 Z2736 101),Z3959⟩,⟨Z864,(R u101 Z1937 101),Z2907,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4091 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,Z2030,Z3211⟩,⟨(R u7 Z335 7),(R u84 Z1209 84),Z2336,Z3505⟩,⟨Z546,Z1565,Z2557,Z3906⟩,⟨(R u71 Z749 71),Z1825,Z2807,Z4002⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4109,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1046 u5 5),(R u57 Z2067 57),(R u126 Z3293 126)⟩,⟨(R u71 Z369 71),(R u57 (R u26 Z1244 26) 57),Z2389,Z3632⟩,⟨(R Z596 u92 92),(R Z1603 u93 93),(R (R Z2644 u113 113) u123 123),Z3925⟩,⟨Z779,Z1868,Z2839,Z4036⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4127 u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,(R Z1124 u94 94),Z2185,Z3324⟩,⟨(R u26 Z452 26),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2430,Z3701⟩,⟨(R u30 Z664 30),(R u37 (R u1 Z1672 1) 37),(R u84 Z2680 84),Z3945⟩,⟨Z802,(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u64 64) u184 184),(R Z4053 u93 93)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4147 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1161 71),(R (R Z2270 u106 106) u124 124),Z3425⟩,⟨Z503,(R u30 (R u26 Z1505 26) 30),Z2478,Z3820⟩,⟨(R u7 Z713 7),Z1735,Z2754,Z3965⟩,⟨(R Z887 u20 20),(R u101 Z1941 101),(R u57 Z2923 57),(R Z4070 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4095,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1000 84),Z2048,Z3231⟩,⟨(R u7 Z340 7),Z1217,(R Z2353 u62 62),Z3524⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1571,(R (R Z2565 u58 58) u178 178),Z3910⟩,⟨Z762,(R (R Z1842 u44 44) u164 164),Z2813,Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4114 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1070 u69 69) u93 93),(R u57 Z2080 57),Z3300⟩,⟨(R u1 Z392 1),(R u57 Z1253 57),Z2404,Z3645⟩,⟨(R Z620 u5 5),(R u30 Z1609 30),Z2648,Z3929⟩,⟨Z787,(R u37 Z1876 37),Z2850,Z4040⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4133 u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1128 u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u26 Z456 26),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2437,Z3746⟩,⟨Z687,(R u101 (R u65 Z1698 65) 101),Z2700,Z3950⟩,⟨Z811,(R u37 Z1908 37),Z2886,(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4152,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1169 71),Z2276,Z3443⟩,⟨Z514,(R u30 (R u26 Z1512 26) 30),Z2484,Z3825⟩,⟨(R u7 Z722 7),Z1787,Z2766,Z3969⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z940 u20 20),Z2011,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z327 71),Z4158,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,(R u101 Z2304 101),Z3470⟩,⟨Z525,Z1557,(R u57 Z2493 57),Z3895⟩,⟨(R u71 Z736 71),Z1814,Z2783,(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1019 84),Z2055,Z3246⟩,⟨(R Z360 u136 136),Z1223,(R u126 Z2371 126),Z3601⟩,⟨Z577,Z1585,(R (R Z2615 u59 59) u179 179),Z3916⟩,⟨Z771,Z1852,Z2829,(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4120 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1085 30),Z2135,(R Z3315 u124 124)⟩,⟨(R u65 Z424 65),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2414,Z3663⟩,⟨Z629,(R (R Z1653 u92 92) u94 94),Z2655,(R Z3934 u124 124)⟩,⟨Z795,(R u101 Z1891 101),Z2858,Z4045⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4139 u106 106),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u7 Z1139 7),(R (R Z2220 u105 105) u123 123),Z3382⟩,⟨(R (R Z490 u90 90) u106 106),(R u30 Z1449 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3754⟩,⟨(R Z701 u94 94),Z1726,(R u37 Z2716 37),Z3955⟩,⟨(R u65 Z840 65),(R u101 Z1933 101),Z2897,(R (R Z4062 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z950 84),Z2026,(R u126 (R u122 Z3195 122) 126)⟩,⟨⟨(R u71 Z332 71),Z4164,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1202,Z2329,Z3495⟩,⟨Z535,Z1562,Z2547,Z3901⟩,⟨(R u71 Z745 71),Z1821,(R u126 Z2799 126),Z3979⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4106,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1023,Z2059,(R Z3262 u123 123)⟩,⟨(R u71 Z365 71),Z1228,Z2383,Z3610⟩,⟨(R Z593 u92 92),Z1597,(R (R Z2641 u113 113) u123 123),(R Z3922 u106 106)⟩,⟨Z776,Z1865,Z2834,Z4016⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,(R Z1099 u150 150),(R (R Z2142 u58 58) u170 170),Z3321⟩,⟨Z444,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2421,Z3670⟩,⟨Z653,(R Z1657 u92 92),Z2664,Z3941⟩,⟨Z799,(R u101 Z1898 101),Z2869,(R Z4050 u93 93)⟩⟩,⟨⟨⟨Z293,Z4143,Z293,Z293⟩,(R u7 Z1146 7),Z2256,Z3388⟩,⟨Z496,(R Z1473 u157 157),Z2463,Z3769⟩,⟨Z705,Z1730,(R u101 Z2742 101),Z3961⟩,⟨(R u26 Z873 26),(R u101 Z1938 101),Z2909,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4092 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z2031,Z3225⟩,⟨(R u7 Z336 7),Z1210,Z2340,Z3506⟩,⟨Z547,Z1566,Z2560,(R Z3907 u93 93)⟩,⟨(R u71 Z751 71),Z1831,Z2808,Z4003⟩⟩,⟨⟨⟨Z87,Z4110,Z87,Z87⟩,(R Z1047 u5 5),(R u57 Z2070 57),(R u126 Z3294 126)⟩,⟨(R u71 Z370 71),(R u57 (R u26 Z1245 26) 57),Z2392,Z3633⟩,⟨(R Z597 u92 92),(R Z1605 u93 93),(R Z2645 u123 123),Z3926⟩,⟨Z780,Z1869,Z2841,Z4037⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4130,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1125,Z2188,Z3325⟩,⟨Z453,(R (R Z1367 u59 59) u155 155),Z2432,Z3703⟩,⟨(R u30 Z668 30),(R u37 (R u1 Z1677 1) 37),(R u84 Z2683 84),Z3946⟩,⟨Z803,Z1905,(R (R Z2883 u64 64) u184 184),(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4148,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1163 71),(R (R Z2272 u106 106) u124 124),Z3427⟩,⟨Z505,(R u30 (R u26 Z1506 26) 30),Z2479,Z3821⟩,⟨(R u7 Z714 7),(R (R Z1763 u106 106) u114 114),Z2757,Z3966⟩,⟨(R u84 Z891 84),(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4096,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1009 84),Z2049,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z341 7),(R u84 Z1219 84),(R Z2354 u62 62),Z3545⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1572,(R (R Z2566 u58 58) u178 178),Z3912⟩,⟨Z764,(R (R Z1843 u44 44) u164 164),Z2815,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4115 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),Z2086,(R u126 Z3304 126)⟩,⟨(R u1 Z398 1),(R u57 Z1254 57),Z2408,Z3647⟩,⟨(R Z621 u5 5),(R u30 Z1620 30),Z2649,Z3930⟩,⟨Z788,(R u37 Z1885 37),Z2853,(R Z4041 u106 106)⟩⟩,⟨⟨⟨Z185,(R (R Z4134 u106 106) u114 114),Z185,Z185⟩,Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352⟩,⟨(R u26 Z459 26),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2439,Z3749⟩,⟨Z693,Z1712,(R u37 Z2703 37),(R Z3951 u106 106)⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),Z2888,(R Z4058 u93 93)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4153 u114 114),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),(R u37 Z2278 37),Z3445⟩,⟨Z515,(R u30 Z1514 30),Z2485,Z3854⟩,⟨(R u7 Z723 7),Z1788,Z2769,Z3970⟩,⟨Z928,(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4085 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z945 84),Z2022,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z328 71),(R Z4159 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1191,(R u101 Z2311 101),Z3472⟩,⟨Z526,Z1558,(R u57 Z2497 57),Z3896⟩,⟨(R u71 Z739 71),Z1817,(R u126 Z2788 126),Z3975⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1020 84) u92 92),Z2056,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z361 71),(R u84 Z1225 84),(R u126 Z2375 126),Z3602⟩,⟨Z579,Z1586,(R (R Z2616 u59 59) u179 179),Z3919⟩,⟨Z773,Z1858,Z2830,Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4121 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1087 30),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨(R (R Z436 u89 89) u105 105),Z1341,Z2415,Z3665⟩,⟨Z632,(R (R Z1654 u92 92) u94 94),Z2658,Z3937⟩,⟨Z796,(R u101 Z1892 101),Z2859,Z4046⟩⟩,⟨⟨⟨Z285,Z4140,Z285,Z285⟩,(R u7 Z1141 7),(R Z2221 u123 123),Z3384⟩,⟨(R (R Z491 u90 90) u106 106),(R u30 Z1451 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3755⟩,⟨(R Z702 u94 94),Z1727,(R Z2722 u181 181),Z3956⟩,⟨(R u65 Z843 65),(R u101 Z1934 101),Z2901,(R Z4064 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4089,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z952 84),Z2028,(R u126 (R u122 Z3201 122) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4166 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1203 u20 20),Z2330,Z3500⟩,⟨Z538,Z1563,Z2548,Z3902⟩,⟨(R u71 Z746 71),Z1822,(R Z2802 u114 114),Z4000⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4107,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1032,Z2060,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z366 71),(R u57 (R u26 Z1239 26) 57),Z2385,Z3612⟩,⟨Z594,Z1598,(R (R Z2642 u113 113) u123 123),Z3923⟩,⟨Z777,Z1866,Z2836,(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4125,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1118,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322⟩,⟨Z447,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2424,Z3689⟩,⟨Z656,(R (R Z1658 u92 92) u94 94),(R Z2670 u20 20),Z3943⟩,⟨Z800,(R u101 Z1899 101),Z2875,(R Z4051 u93 93)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4144 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1148 7),Z2258,Z3390⟩,⟨Z497,(R u30 (R u26 Z1501 26) 30),Z2468,Z3795⟩,⟨(R u7 Z707 7),Z1732,(R (R Z2748 u113 113) u125 125),Z3963⟩,⟨(R u26 Z882 26),(R u101 Z1939 101),Z2910,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4093,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z997 84),Z2033,Z3226⟩,⟨(R u7 Z338 7),(R u84 Z1213 84),Z2342,Z3519⟩,⟨Z557,Z1568,(R (R Z2562 u58 58) u178 178),(R Z3908 u93 93)⟩,⟨Z758,(R (R Z1839 u44 44) u164 164),Z2810,Z4004⟩⟩,⟨⟨⟨Z88,(R Z4111 u124 124),Z88,Z88⟩,Z1053,(R u57 Z2074 57),Z3298⟩,⟨Z386,(R u57 Z1248 57),Z2394,Z3635⟩,⟨(R Z598 u92 92),Z1606,(R (R Z2646 u113 113) u123 123),(R Z3927 u114 114)⟩,⟨Z782,Z1870,Z2843,Z4038⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4131,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1126 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u26 Z454 26),Z1384,Z2434,Z3742⟩,⟨(R u30 Z671 30),(R u37 (R u1 Z1678 1) 37),(R u84 Z2692 84),Z3947⟩,⟨Z804,(R u37 Z1906 37),(R (R Z2884 u64 64) u184 184),(R Z4055 u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4149,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1165 71),(R (R Z2273 u106 106) u124 124),Z3430⟩,⟨Z509,(R u30 Z1508 30),Z2482,Z3823⟩,⟨(R u7 Z716 7),Z1765,Z2760,Z3967⟩,⟨(R u84 Z902 84),(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4097 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1012 84),Z2051,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z342 7),(R u84 Z1220 84),(R u126 Z2358 126),Z3550⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1574,(R (R Z2567 u58 58) u178 178),Z3913⟩,⟨Z765,(R (R Z1844 u44 44) u164 164),Z2817,(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1074 u69 69) u93 93),Z2122,(R u126 Z3305 126)⟩,⟨(R Z410 u137 137),(R u30 (R u26 Z1293 26) 30),Z2409,Z3649⟩,⟨(R Z623 u5 5),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2650,Z3931⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),Z2855,Z4042⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4135 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1132 7),(R (R Z2217 u105 105) u123 123),Z3353⟩,⟨(R u26 Z460 26),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2444,Z3750⟩,⟨Z696,Z1723,(R u37 Z2708 37),Z3952⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),Z2889,(R (R Z4059 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4154 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),(R u37 Z2290 37),Z3446⟩,⟨Z519,(R u30 (R u26 Z1517 26) 30),Z2486,Z3866⟩,⟨(R u7 Z725 7),Z1791,Z2772,(R Z3971 u106 106)⟩,⟨Z932,(R u101 (R u71 Z1997 71) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4076 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2290109 ok2290109)
